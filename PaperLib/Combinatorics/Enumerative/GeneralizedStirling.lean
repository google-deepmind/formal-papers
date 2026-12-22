module

public import PaperLib.Combinatorics.Enumerative.DegenerateStirling
public import PaperLib.Combinatorics.Enumerative.StirlingGenerating

import Mathlib.Analysis.Complex.TaylorSeries
import TauCeti.Analysis.Analytic.TaylorSeries

/-!
# Hsu--Shiue Generalized Stirling Numbers and Generating Functions

This module develops the algebraic, finite-difference, formal power-series, and complex-analytic
theory of the unified three-parameter generalized Stirling numbers $S_{n,k}(\alpha,\beta; r)$ of
Hsu and Shiue and their scaled counterparts $\hat S_{n,k}(\alpha,\beta; r) = \beta^k k!\,
S_{n,k}(\alpha,\beta; r)$ over arbitrary commutative rings, commutative $\mathbb{Q}$-algebras,
and $\mathbb{C}$.

## Main declarations

- `Combinatorics.generalizedStirling`, `Combinatorics.scaledGeneralizedStirling`: recursive GKP
  definitions of $S_{n,k}(\alpha,\beta; r)$ and $\hat S_{n,k}(\alpha,\beta; r)$ with boundary,
  diagonal, vanishing, and `RingHom` APIs.
- `Combinatorics.degenerateDescPochhammer_eq_sum_generalizedStirling`,
  `Combinatorics.degenerateDescFactorial_eq_sum_generalizedStirling`,
  `Combinatorics.eq_generalizedStirling_of_degenerateDescPochhammer_eq`,
  `Combinatorics.degenerateDescFactorial_add_eq_sum_scaledGeneralizedStirling`: polynomial and
  binomial basis expansions and uniqueness over any nontrivial commutative ring.
- `Combinatorics.generalizedStirling_mul_matrix`, `Combinatorics.generalizedStirling_mul_inv`,
  `Combinatorics.generalizedStirling_homogeneity`,
  `Combinatorics.scaledGeneralizedStirling_homogeneity`,
  `Combinatorics.generalizedStirling_decomposition`: matrix multiplication, inversion,
  homogeneity, classical specializations, and the Spivey--Pan decomposition.
- `Combinatorics.scaledGeneralizedStirling_eq_sum_choose`,
  `Combinatorics.scaledGeneralizedStirling_add_alpha`,
  `Combinatorics.scaledGeneralizedStirling_add_beta`,
  `Combinatorics.generalizedStirling_eq_sum_newton_alpha`,
  `Combinatorics.generalizedStirling_eq_sum_newton_beta`: finite-difference formula,
  parameter-$r$ difference equations, and Newton shift formulas.
- `PowerSeries.stirlingVerticalEGF`, `PowerSeries.stirlingVerticalEGF_eq`,
  `PowerSeries.bivarStirlingEGF`, `PowerSeries.one_sub_mul_bivarStirlingEGF`,
  `PowerSeries.derivative_bivarStirlingEGF`, `PowerSeries.bivarStirlingEGF_add_alpha`,
  `PowerSeries.X_mul_bivarStirlingEGF_add_beta`: formal vertical and bivariate EGFs, formal PDE,
  and difference identities over any commutative $\mathbb{Q}$-algebra.
- `Complex.hasSum_scaledGeneralizedStirling_div_factorial_vertical`,
  `Complex.hasSum_scaledGeneralizedStirling_div_factorial`,
  `Complex.hasSum_bivarStirling_div_factorial`: convergent complex vertical, iterated bivariate,
  and analytic row-polynomial generating series.

## References

* Robert S. Maier, *Boson Operator Ordering Identities from Generalized Stirling and Eulerian
  Numbers*, arXiv:2308.10332 (2023) (source licensed under CC BY 4.0).
-/

public section

open Finset Polynomial
open scoped PowerSeries

private lemma factorial_mul_choose_eq_descPochhammer {R : Type*} [CommRing R] [BinomialRing R]
    (x : R) (n : ℕ) :
    (n.factorial : R) * Ring.choose x n = (descPochhammer R n).eval x := by
  rw [← nsmul_eq_mul, ← Ring.descPochhammer_eq_factorial_smul_choose]
  induction n with
  | zero => simp
  | succ n ih =>
    rw [descPochhammer_succ_right, descPochhammer_succ_right, Polynomial.smeval_mul,
      Polynomial.eval_mul, ih, Polynomial.smeval_sub, Polynomial.smeval_X,
      Polynomial.smeval_natCast]
    simp

/-! ### Core definitions, boundaries, and recurrences -/

namespace Combinatorics

section Core

variable {R : Type*} [CommRing R]

/-- The Hsu--Shiue three-parameter generalized Stirling number $S_{n,k}(\alpha, \beta; r)$ in a
commutative ring $R$, defined recursively by the triangular GKP recurrence. -/
@[expose] def generalizedStirling (α β r : R) : ℕ → ℕ → R
  | 0, 0 => 1
  | 0, _ + 1 => 0
  | n + 1, 0 => (r - (n : R) * α) * generalizedStirling α β r n 0
  | n + 1, k + 1 =>
    (-(n : R) * α + ((k + 1 : ℕ) : R) * β + r) * generalizedStirling α β r n (k + 1) +
      generalizedStirling α β r n k

/-- Pattern-matching characterization of `Combinatorics.generalizedStirling`. -/
theorem generalizedStirling_def (α β r : R) (n k : ℕ) :
    generalizedStirling α β r n k =
      match n, k with
      | 0, 0 => 1
      | 0, _ + 1 => 0
      | n + 1, 0 => (r - (n : R) * α) * generalizedStirling α β r n 0
      | n + 1, k + 1 =>
        (-(n : R) * α + ((k + 1 : ℕ) : R) * β + r) * generalizedStirling α β r n (k + 1) +
          generalizedStirling α β r n k := by
  cases n <;> cases k <;> rfl

/-- Base apex value $S_{0,0}(\alpha, \beta; r) = 1$. -/
theorem generalizedStirling_zero_zero (α β r : R) : generalizedStirling α β r 0 0 = 1 := rfl

@[simp, grind =] theorem generalizedStirling_zero_succ (α β r : R) (k : ℕ) :
    generalizedStirling α β r 0 (k + 1) = 0 := rfl

/-- Left-column recurrence
$S_{n+1,0}(\alpha, \beta; r) = (r - n\alpha) S_{n,0}(\alpha, \beta; r)$. -/
theorem generalizedStirling_succ_zero (α β r : R) (n : ℕ) :
    generalizedStirling α β r (n + 1) 0 =
      (r - (n : R) * α) * generalizedStirling α β r n 0 := rfl

@[simp, grind =] theorem generalizedStirling_zero_right (α β r : R) (n : ℕ) :
    generalizedStirling α β r n 0 = degenerateDescFactorial α r n := by
  induction n with
  | zero => simp [generalizedStirling_zero_zero]
  | succ n ih => rw [generalizedStirling_succ_zero, ih, degenerateDescFactorial_succ, mul_comm]

/-- Triangular recurrence
$S_{n+1,k+1}(\alpha, \beta; r) = (-n\alpha + (k+1)\beta + r) S_{n,k+1}(\alpha, \beta; r) +
S_{n,k}(\alpha, \beta; r)$. -/
theorem generalizedStirling_succ_succ (α β r : R) (n k : ℕ) :
    generalizedStirling α β r (n + 1) (k + 1) =
      (-(n : R) * α + ((k + 1 : ℕ) : R) * β + r) * generalizedStirling α β r n (k + 1) +
        generalizedStirling α β r n k := rfl

/-- Generalized Stirling numbers vanish above the main diagonal ($n < k$). -/
theorem generalizedStirling_eq_zero_of_lt (α β r : R) {n k : ℕ} (h : n < k) :
    generalizedStirling α β r n k = 0 := by
  induction n generalizing k with
  | zero => obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_lt h; simp
  | succ n ih =>
    cases k with
    | zero => omega
    | succ k =>
      rw [generalizedStirling_succ_succ, ih (Nat.lt_of_succ_lt h), ih (Nat.lt_of_succ_lt_succ h)]
      ring

@[simp, grind =] theorem generalizedStirling_self (α β r : R) (n : ℕ) :
    generalizedStirling α β r n n = 1 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [generalizedStirling_succ_succ, generalizedStirling_eq_zero_of_lt α β r n.lt_succ_self, ih]
    ring

/-- The scaled generalized Stirling number
$\hat S_{n,k}(\alpha, \beta; r) = \beta^k k!\, S_{n,k}(\alpha, \beta; r)$ in a commutative ring
$R$. -/
@[expose] def scaledGeneralizedStirling (α β r : R) (n k : ℕ) : R :=
  β ^ k * (k.factorial : R) * generalizedStirling α β r n k

/-- Unfolding identity for `Combinatorics.scaledGeneralizedStirling`. -/
theorem scaledGeneralizedStirling_def (α β r : R) (n k : ℕ) :
    scaledGeneralizedStirling α β r n k =
      β ^ k * (k.factorial : R) * generalizedStirling α β r n k := rfl

/-- Base apex value $\hat S_{0,0}(\alpha, \beta; r) = 1$. -/
theorem scaledGeneralizedStirling_zero_zero (α β r : R) :
    scaledGeneralizedStirling α β r 0 0 = 1 := by simp [scaledGeneralizedStirling_def]

@[simp, grind =] theorem scaledGeneralizedStirling_zero_succ (α β r : R) (k : ℕ) :
    scaledGeneralizedStirling α β r 0 (k + 1) = 0 := by simp [scaledGeneralizedStirling_def]

/-- Left-column recurrence
$\hat S_{n+1,0}(\alpha, \beta; r) = (r - n\alpha) \hat S_{n,0}(\alpha, \beta; r)$. -/
theorem scaledGeneralizedStirling_succ_zero (α β r : R) (n : ℕ) :
    scaledGeneralizedStirling α β r (n + 1) 0 =
      (r - (n : R) * α) * scaledGeneralizedStirling α β r n 0 := by
  simp only [scaledGeneralizedStirling_def, pow_zero, Nat.factorial_zero, Nat.cast_one, mul_one,
    one_mul, generalizedStirling_succ_zero]

@[simp, grind =] theorem scaledGeneralizedStirling_zero_right (α β r : R) (n : ℕ) :
    scaledGeneralizedStirling α β r n 0 = degenerateDescFactorial α r n := by
  simp [scaledGeneralizedStirling_def]

/-- Triangular recurrence
$\hat S_{n+1,k+1}(\alpha, \beta; r) = (-n\alpha + (k+1)\beta + r) \hat S_{n,k+1}(\alpha, \beta; r)
+ \beta (k + 1) \hat S_{n,k}(\alpha, \beta; r)$. -/
theorem scaledGeneralizedStirling_succ_succ (α β r : R) (n k : ℕ) :
    scaledGeneralizedStirling α β r (n + 1) (k + 1) =
      (-(n : R) * α + ((k + 1 : ℕ) : R) * β + r) *
          scaledGeneralizedStirling α β r n (k + 1) +
        β * ((k + 1 : ℕ) : R) * scaledGeneralizedStirling α β r n k := by
  simp only [scaledGeneralizedStirling_def, generalizedStirling_succ_succ, pow_succ,
    Nat.factorial_succ]
  push_cast; ring

/-- Scaled generalized Stirling numbers vanish above the main diagonal ($n < k$). -/
theorem scaledGeneralizedStirling_eq_zero_of_lt (α β r : R) {n k : ℕ} (h : n < k) :
    scaledGeneralizedStirling α β r n k = 0 := by
  rw [scaledGeneralizedStirling_def, generalizedStirling_eq_zero_of_lt α β r h, mul_zero]

@[simp, grind =] theorem scaledGeneralizedStirling_self (α β r : R) (n : ℕ) :
    scaledGeneralizedStirling α β r n n = β ^ n * (n.factorial : R) := by
  simp [scaledGeneralizedStirling_def]

@[simp, grind =] theorem scaledGeneralizedStirling_zero_snd (α r : R) (n k : ℕ) :
    scaledGeneralizedStirling α (0 : R) r n k =
      if k = 0 then degenerateDescFactorial α r n else 0 := by
  cases k <;> simp [scaledGeneralizedStirling_def]

end Core

end Combinatorics

namespace RingHom

open Combinatorics

/-- Ring homomorphisms preserve Hsu--Shiue generalized Stirling numbers. -/
theorem map_generalizedStirling {A B : Type*} [CommRing A] [CommRing B] (f : A →+* B)
    (α β r : A) (n k : ℕ) :
    f (generalizedStirling α β r n k) = generalizedStirling (f α) (f β) (f r) n k := by
  induction n generalizing k with
  | zero => cases k <;> simp
  | succ n ih =>
    cases k with
    | zero => simp only [generalizedStirling_succ_zero, map_mul, map_sub, map_natCast, ih 0]
    | succ k =>
      simp only [generalizedStirling_succ_succ, map_add, map_mul, map_neg, map_natCast,
        ih (k + 1), ih k]

/-- Ring homomorphisms preserve scaled generalized Stirling numbers. -/
theorem map_scaledGeneralizedStirling {A B : Type*} [CommRing A] [CommRing B] (f : A →+* B)
    (α β r : A) (n k : ℕ) :
    f (scaledGeneralizedStirling α β r n k) =
      scaledGeneralizedStirling (f α) (f β) (f r) n k := by
  simp only [scaledGeneralizedStirling_def, map_mul, map_pow, map_natCast,
    f.map_generalizedStirling]

end RingHom

/-! ### Basis expansions, uniqueness, matrix multiplication, homogeneity, and decomposition -/

namespace Combinatorics

section BasisAndMatrix

variable {R : Type*} [CommRing R]

private lemma sum_range_succ_eq_sum_Ico {M : Type*} [AddCommMonoid M] (f : ℕ → M) {k n : ℕ}
    (hf : ∀ j < k, f j = 0) :
    ∑ j ∈ Finset.range (n + 1), f j = ∑ j ∈ Finset.Ico k (n + 1), f j :=
  (Finset.sum_subset (fun j hj ↦ Finset.mem_range.mpr (Finset.mem_Ico.mp hj).2)
    fun j hj hnot ↦ hf j (by
      have hjn := Finset.mem_range.mp hj
      simp only [Finset.mem_Ico] at hnot
      omega)).symm

private lemma generalizedStirling_eq_of_rec (α β r : R) (f : ℕ → ℕ → R)
    (h00 : f 0 0 = 1) (h0s : ∀ k, f 0 (k + 1) = 0)
    (hs0 : ∀ n, f (n + 1) 0 = (r - (n : R) * α) * f n 0)
    (hss : ∀ n k,
      f (n + 1) (k + 1) =
        (-(n : R) * α + ((k + 1 : ℕ) : R) * β + r) * f n (k + 1) + f n k) :
    ∀ n k, generalizedStirling α β r n k = f n k
  | 0, 0 => h00.symm
  | 0, k + 1 => (h0s k).symm
  | n + 1, 0 => by
    rw [generalizedStirling_succ_zero, generalizedStirling_eq_of_rec α β r f h00 h0s hs0 hss n 0,
      hs0]
  | n + 1, k + 1 => by
    rw [generalizedStirling_succ_succ,
      generalizedStirling_eq_of_rec α β r f h00 h0s hs0 hss n (k + 1),
      generalizedStirling_eq_of_rec α β r f h00 h0s hs0 hss n k, hss]

private lemma degenerateDescPochhammer_comp_mul_sub (α β r : R) (n k : ℕ) :
    (degenerateDescPochhammer R β k).comp (X - C r) * (X - C ((n : R) * α)) =
      (degenerateDescPochhammer R β (k + 1)).comp (X - C r) +
        C (-(n : R) * α + (k : R) * β + r) *
          (degenerateDescPochhammer R β k).comp (X - C r) := by
  rw [degenerateDescPochhammer_succ, mul_comp, sub_comp, X_comp, C_comp]
  have hlin : (X - C ((n : R) * α)) =
      (X - C r - C ((k : R) * β)) + C (-(n : R) * α + (k : R) * β + r) := by
    simp only [map_add, map_neg, map_mul, map_natCast]; ring
  rw [hlin, mul_add, mul_comm ((degenerateDescPochhammer R β k).comp (X - C r)) (C _)]

/-- Basis expansion of degenerate falling Pochhammer polynomials in $R[X]$:
$(X)_{n,\alpha} = \sum_{k=0}^{n} S_{n,k}(\alpha,\beta; r)\, (X - r)_{k,\beta}$. -/
theorem degenerateDescPochhammer_eq_sum_generalizedStirling (α β r : R) (n : ℕ) :
    degenerateDescPochhammer R α n =
      ∑ k ∈ Finset.range (n + 1),
        C (generalizedStirling α β r n k) *
          (degenerateDescPochhammer R β k).comp (X - C r) := by
  induction n with
  | zero => simp
  | succ n ih =>
    let Q : ℕ → R[X] := fun k ↦ (degenerateDescPochhammer R β k).comp (X - C r)
    have hcomp : ∀ k, Q k * (X - C ((n : R) * α)) =
        Q (k + 1) + C (-(n : R) * α + (k : R) * β + r) * Q k :=
      fun k ↦ degenerateDescPochhammer_comp_mul_sub α β r n k
    change degenerateDescPochhammer R α (n + 1) =
      ∑ k ∈ Finset.range (n + 2), C (generalizedStirling α β r (n + 1) k) * Q k
    change degenerateDescPochhammer R α n =
      ∑ k ∈ Finset.range (n + 1), C (generalizedStirling α β r n k) * Q k at ih
    rw [degenerateDescPochhammer_succ, ih, Finset.sum_mul]
    simp_rw [mul_assoc, hcomp, mul_add, Finset.sum_add_distrib, ← mul_assoc, ← map_mul]
    rw [Finset.sum_range_succ _ n, Finset.sum_range_succ' _ n,
      Finset.sum_range_succ', Finset.sum_range_succ _ n]
    have hbot : C (generalizedStirling α β r n 0 * (-(n : R) * α + (0 : ℕ) * β + r)) * Q 0 =
        C (generalizedStirling α β r (n + 1) 0) * Q 0 := by
      rw [generalizedStirling_succ_zero]; congr 2; simp only [Nat.cast_zero, zero_mul, add_zero]
      ring
    have hdiag : C (generalizedStirling α β r n n) * Q (n + 1) =
        C (generalizedStirling α β r (n + 1) (n + 1)) * Q (n + 1) := by simp
    have hmid :
        (∑ k ∈ Finset.range n, C (generalizedStirling α β r n k) * Q (k + 1)) +
          ∑ k ∈ Finset.range n,
            C (generalizedStirling α β r n (k + 1) *
              (-(n : R) * α + ((k + 1 : ℕ) : R) * β + r)) * Q (k + 1) =
          ∑ k ∈ Finset.range n, C (generalizedStirling α β r (n + 1) (k + 1)) * Q (k + 1) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [generalizedStirling_succ_succ, map_add, add_mul, map_mul, add_comm]
      congr 1
      simp only [map_add, map_neg, map_mul, map_natCast]; ring
    linear_combination hbot + hdiag + hmid

/-- Evaluation basis expansion
$(x)_{n,\alpha} = \sum_{k=0}^{n} S_{n,k}(\alpha,\beta; r)\, (x - r)_{k,\beta}$ in any
commutative ring $R$. -/
theorem degenerateDescFactorial_eq_sum_generalizedStirling (α β r x : R) (n : ℕ) :
    degenerateDescFactorial α x n =
      ∑ k ∈ Finset.range (n + 1),
        generalizedStirling α β r n k * degenerateDescFactorial β (x - r) k := by
  have h := congrArg (Polynomial.eval x)
    (degenerateDescPochhammer_eq_sum_generalizedStirling (R := R) α β r n)
  simpa [Polynomial.eval_finsetSum, Polynomial.eval_comp] using h

private lemma natDegree_degenerateDescPochhammer_comp [Nontrivial R] (β r : R) (k : ℕ) :
    ((degenerateDescPochhammer R β k).comp (X - C r)).natDegree = k := by
  have hmul : (degenerateDescPochhammer R β k).leadingCoeff *
      (X - C r).leadingCoeff ^ (degenerateDescPochhammer R β k).natDegree ≠ 0 := by
    simp [(monic_degenerateDescPochhammer β k).leadingCoeff,
      (Polynomial.monic_X_sub_C r).leadingCoeff]
  rw [Polynomial.natDegree_comp_eq_of_mul_ne_zero hmul, natDegree_degenerateDescPochhammer,
    Polynomial.natDegree_X_sub_C, mul_one]

private lemma eq_of_sum_C_mul_degenerateDescPochhammer_comp [Nontrivial R] (β r : R) :
    ∀ (N : ℕ) (a b : ℕ → R),
      ∑ k ∈ Finset.range N, C (a k) * (degenerateDescPochhammer R β k).comp (X - C r) =
        ∑ k ∈ Finset.range N, C (b k) * (degenerateDescPochhammer R β k).comp (X - C r) →
      ∀ k < N, a k = b k
  | 0, _, _, _, k, hk => absurd hk (Nat.not_lt_zero k)
  | N + 1, a, b, h, k, hk => by
    let Q : ℕ → R[X] := fun j ↦ (degenerateDescPochhammer R β j).comp (X - C r)
    have hcoeff := congrArg (fun p : R[X] ↦ p.coeff N) h
    have hlow : ∀ c : ℕ → R, ∑ j ∈ Finset.range N, (C (c j) * Q j).coeff N = 0 := fun c ↦
      Finset.sum_eq_zero fun j hj ↦ by
        rw [Polynomial.coeff_C_mul, Polynomial.coeff_eq_zero_of_natDegree_lt, mul_zero]
        rw [natDegree_degenerateDescPochhammer_comp]
        exact Finset.mem_range.mp hj
    have htop : (Q N).coeff N = 1 := by
      have hdeg := natDegree_degenerateDescPochhammer_comp (R := R) β r N
      have hmon := (monic_degenerateDescPochhammer β N).comp_X_sub_C r
      simpa [Polynomial.leadingCoeff, hdeg] using hmon.leadingCoeff
    simp only [Finset.sum_range_succ, Polynomial.coeff_add, Polynomial.finsetSum_coeff] at hcoeff
    change ∑ j ∈ Finset.range N, (C (a j) * Q j).coeff N + (C (a N) * Q N).coeff N =
        ∑ j ∈ Finset.range N, (C (b j) * Q j).coeff N + (C (b N) * Q N).coeff N at hcoeff
    rw [hlow a, hlow b, zero_add, zero_add, Polynomial.coeff_C_mul, Polynomial.coeff_C_mul, htop,
      mul_one, mul_one] at hcoeff
    rcases Nat.lt_succ_iff_lt_or_eq.mp hk with hlt | rfl
    · rw [Finset.sum_range_succ, Finset.sum_range_succ, hcoeff] at h
      exact eq_of_sum_C_mul_degenerateDescPochhammer_comp β r N a b (add_right_cancel h) k hlt
    · exact hcoeff

/-- Uniqueness of generalized Stirling coefficients in the polynomial basis expansion over any
nontrivial commutative ring $R$. -/
theorem eq_generalizedStirling_of_degenerateDescPochhammer_eq [Nontrivial R] (α β r : R) (n : ℕ)
    (c : ℕ → R)
    (h : degenerateDescPochhammer R α n =
      ∑ k ∈ Finset.range (n + 1), C (c k) * (degenerateDescPochhammer R β k).comp (X - C r)) :
    ∀ k ≤ n, c k = generalizedStirling α β r n k := by
  intro k hk
  have heq := h.symm.trans (degenerateDescPochhammer_eq_sum_generalizedStirling (R := R) α β r n)
  exact eq_of_sum_C_mul_degenerateDescPochhammer_comp β r (n + 1) c
    (generalizedStirling α β r n) heq k (Nat.lt_succ_of_le hk)

/-- Scaled generalized Stirling expansion for nonnegative integer arguments over any commutative
ring $R$: $(\beta m + r)_{n,\alpha} = \sum_{k=0}^{n} \hat S_{n,k}(\alpha,\beta; r) \binom{m}{k}$.
-/
theorem degenerateDescFactorial_natCast_add_eq_sum_scaledGeneralizedStirling (α β r : R)
    (m n : ℕ) :
    degenerateDescFactorial α (β * (m : R) + r) n =
      ∑ k ∈ Finset.range (n + 1), scaledGeneralizedStirling α β r n k * (m.choose k : R) := by
  rw [degenerateDescFactorial_eq_sum_generalizedStirling α β r (β * (m : R) + r) n]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hpow := pow_mul_degenerateDescFactorial β (1 : R) (m : R) k
  rw [mul_one] at hpow
  have hdesc : (descPochhammer R k).eval (m : R) = ((k.factorial * m.choose k : ℕ) : R) := by
    rw [descPochhammer_eval_eq_descFactorial, Nat.descFactorial_eq_factorial_mul_choose]
  rw [show β * (m : R) + r - r = β * (m : R) by ring, ← hpow, degenerateDescFactorial_one_left,
    hdesc, Nat.cast_mul, scaledGeneralizedStirling_def]
  ring

/-- Scaled generalized Stirling binomial-basis expansion
$(\beta x + r)_{n,\alpha} = \sum_{k=0}^{n} \hat S_{n,k}(\alpha,\beta; r) \binom{x}{k}$ over any
commutative binomial ring $R$. -/
theorem degenerateDescFactorial_add_eq_sum_scaledGeneralizedStirling [BinomialRing R]
    (α β r x : R) (n : ℕ) :
    degenerateDescFactorial α (β * x + r) n =
      ∑ k ∈ Finset.range (n + 1), scaledGeneralizedStirling α β r n k * Ring.choose x k := by
  rw [degenerateDescFactorial_eq_sum_generalizedStirling α β r (β * x + r) n]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hpow := pow_mul_degenerateDescFactorial β (1 : R) x k
  rw [mul_one] at hpow
  rw [show β * x + r - r = β * x by ring, ← hpow, degenerateDescFactorial_one_left,
    ← factorial_mul_choose_eq_descPochhammer, scaledGeneralizedStirling_def]
  ring

private lemma comp_sub_C_comp_sub_C (p : R[X]) (r₁ r₂ : R) :
    (p.comp (X - C r₁)).comp (X - C r₂) = p.comp (X - C (r₁ + r₂)) := by
  rw [Polynomial.comp_assoc, sub_comp, X_comp, C_comp, map_add]; congr 1; ring

/-- Matrix multiplication identity
$\mathcal{S}(\alpha, \beta; r_1)\, \mathcal{S}(\beta, \gamma; r_2) =
\mathcal{S}(\alpha, \gamma; r_1 + r_2)$ over any commutative ring $R$. -/
theorem generalizedStirling_mul_matrix (α β γ r₁ r₂ : R) (n k : ℕ) :
    ∑ j ∈ Finset.range (n + 1),
        generalizedStirling α β r₁ n j * generalizedStirling β γ r₂ j k =
      generalizedStirling α γ (r₁ + r₂) n k := by
  by_cases hkn : k ≤ n
  · rcases subsingleton_or_nontrivial R with hsub | hnt
    · exact Subsingleton.elim _ _
    · have hexp :
          degenerateDescPochhammer R α n =
            ∑ m ∈ Finset.range (n + 1),
              C (∑ j ∈ Finset.range (n + 1),
                  generalizedStirling α β r₁ n j * generalizedStirling β γ r₂ j m) *
                (degenerateDescPochhammer R γ m).comp (X - C (r₁ + r₂)) := by
        calc
          degenerateDescPochhammer R α n
              = ∑ j ∈ Finset.range (n + 1),
                  C (generalizedStirling α β r₁ n j) *
                    ∑ m ∈ Finset.range (n + 1),
                      C (generalizedStirling β γ r₂ j m) *
                        (degenerateDescPochhammer R γ m).comp (X - C (r₁ + r₂)) := by
            rw [degenerateDescPochhammer_eq_sum_generalizedStirling (R := R) α β r₁ n]
            refine Finset.sum_congr rfl fun j hj ↦ ?_
            have hjn : j ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
            congr 1
            rw [degenerateDescPochhammer_eq_sum_generalizedStirling (R := R) β γ r₂ j,
              Polynomial.sum_comp]
            have hsub' :
                ∑ m ∈ Finset.range (j + 1),
                    C (generalizedStirling β γ r₂ j m) *
                      (degenerateDescPochhammer R γ m).comp (X - C (r₁ + r₂)) =
                  ∑ m ∈ Finset.range (n + 1),
                    C (generalizedStirling β γ r₂ j m) *
                      (degenerateDescPochhammer R γ m).comp (X - C (r₁ + r₂)) := by
              refine Finset.sum_subset (Finset.range_mono (by omega)) fun m _ hm ↦ ?_
              have hjm : j < m := by simp only [Finset.mem_range, not_lt] at hm; omega
              simp [generalizedStirling_eq_zero_of_lt β γ r₂ hjm]
            rw [← hsub']
            refine Finset.sum_congr rfl fun m _ ↦ ?_
            rw [Polynomial.mul_comp, C_comp, comp_sub_C_comp_sub_C, add_comm r₂ r₁]
          _ = ∑ m ∈ Finset.range (n + 1),
                C (∑ j ∈ Finset.range (n + 1),
                    generalizedStirling α β r₁ n j * generalizedStirling β γ r₂ j m) *
                  (degenerateDescPochhammer R γ m).comp (X - C (r₁ + r₂)) := by
            simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun m _ ↦ ?_
            simp_rw [map_sum, Finset.sum_mul]
            exact Finset.sum_congr rfl fun j _ ↦ by rw [map_mul]; ring
      exact eq_generalizedStirling_of_degenerateDescPochhammer_eq α γ (r₁ + r₂) n _ hexp k hkn
  · have hnk : n < k := by omega
    rw [generalizedStirling_eq_zero_of_lt α γ (r₁ + r₂) hnk]
    refine Finset.sum_eq_zero fun j hj ↦ ?_
    have hjk : j < k := lt_of_le_of_lt (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)) hnk
    rw [generalizedStirling_eq_zero_of_lt β γ r₂ hjk, mul_zero]

/-- Diagonal-parameter vanishing $S_{n,k}(\alpha, \alpha; 0) = \delta_{n,k}$ over any commutative
ring $R$. -/
@[simp, grind =] theorem generalizedStirling_same_same_zero (α : R) (n k : ℕ) :
    generalizedStirling α α 0 n k = if n = k then 1 else 0 := by
  refine generalizedStirling_eq_of_rec α α 0 (fun n k ↦ if n = k then 1 else 0)
    (by simp) (fun k ↦ by simp) (fun n ↦ by by_cases hn : n = 0 <;> simp [hn])
    (fun n k ↦ ?_) n k
  by_cases hnk : n = k
  · subst hnk; simp
  · by_cases hnk1 : n = k + 1
    · subst hnk1; simp; ring
    · simp [hnk, hnk1]

/-- Matrix inversion identity
$\mathcal{S}(\alpha, \beta; r)\, \mathcal{S}(\beta, \alpha; -r) = I$ over any commutative ring
$R$. -/
theorem generalizedStirling_mul_inv (α β r : R) (n k : ℕ) :
    ∑ j ∈ Finset.range (n + 1),
        generalizedStirling α β r n j * generalizedStirling β α (-r) j k =
      if n = k then 1 else 0 := by
  rw [generalizedStirling_mul_matrix, add_neg_cancel, generalizedStirling_same_same_zero]

/-- Homogeneity $S_{n,k}(\lambda\alpha, \lambda\beta; \lambda r) = \lambda^{n-k}
S_{n,k}(\alpha, \beta; r)$ over any commutative ring $R$. -/
theorem generalizedStirling_homogeneity (lam α β r : R) (n k : ℕ) :
    generalizedStirling (lam * α) (lam * β) (lam * r) n k =
      lam ^ (n - k) * generalizedStirling α β r n k := by
  refine generalizedStirling_eq_of_rec (lam * α) (lam * β) (lam * r)
    (fun n k ↦ lam ^ (n - k) * generalizedStirling α β r n k)
    (by simp) (fun k ↦ by simp)
    (fun n ↦ by simp only [generalizedStirling_succ_zero, Nat.sub_zero, pow_succ']; ring)
    (fun n k ↦ ?_) n k
  rcases lt_trichotomy n k with hlt | rfl | hgt
  · rw [generalizedStirling_eq_zero_of_lt α β r (Nat.succ_lt_succ hlt),
      generalizedStirling_eq_zero_of_lt α β r (Nat.lt_succ_of_lt hlt),
      generalizedStirling_eq_zero_of_lt α β r hlt]; simp
  · simp [generalizedStirling_eq_zero_of_lt α β r n.lt_succ_self]
  · have hsub : n - k = (n - (k + 1)) + 1 := by omega
    rw [generalizedStirling_succ_succ, Nat.succ_sub_succ_eq_sub, mul_add]
    have hpow : lam ^ (n - k) = lam * lam ^ (n - (k + 1)) := by rw [hsub, pow_succ']
    rw [hpow]; ring

/-- Homogeneity $\hat S_{n,k}(\lambda\alpha, \lambda\beta; \lambda r) = \lambda^n
\hat S_{n,k}(\alpha, \beta; r)$ over any commutative ring $R$. -/
theorem scaledGeneralizedStirling_homogeneity (lam α β r : R) (n k : ℕ) :
    scaledGeneralizedStirling (lam * α) (lam * β) (lam * r) n k =
      lam ^ n * scaledGeneralizedStirling α β r n k := by
  by_cases hkn : k ≤ n
  · rw [scaledGeneralizedStirling_def, scaledGeneralizedStirling_def,
      generalizedStirling_homogeneity, mul_pow]
    have hpow : lam ^ k * lam ^ (n - k) = lam ^ n := by rw [← pow_add, Nat.add_sub_of_le hkn]
    linear_combination generalizedStirling α β r n k * β ^ k * (k.factorial : R) * hpow
  · have hnk : n < k := by omega
    rw [scaledGeneralizedStirling_eq_zero_of_lt _ _ _ hnk,
      scaledGeneralizedStirling_eq_zero_of_lt _ _ _ hnk, mul_zero]

/-- Classical specialization $S_{n,k}(0, 1; 0) = \genfrac{\{}{\}}{0pt}{}{n}{k}$ (Stirling numbers
of the second kind). -/
@[simp, grind =] theorem generalizedStirling_stirlingSecond (n k : ℕ) :
    generalizedStirling (0 : R) 1 0 n k = (Nat.stirlingSecond n k : R) := by
  refine generalizedStirling_eq_of_rec (0 : R) 1 0 (fun n k ↦ (Nat.stirlingSecond n k : R))
    (by simp) (fun k ↦ by simp) (fun n ↦ by cases n <;> simp) (fun n k ↦ ?_) n k
  rw [Nat.stirlingSecond_succ_succ]; push_cast; ring

/-- Classical specialization $S_{n,k}(-1, 0; 0) = \genfrac{[}{]}{0pt}{}{n}{k}$ (unsigned Stirling
numbers of the first kind). -/
@[simp, grind =] theorem generalizedStirling_stirlingFirst (n k : ℕ) :
    generalizedStirling (-1 : R) 0 0 n k = (Nat.stirlingFirst n k : R) := by
  refine generalizedStirling_eq_of_rec (-1 : R) 0 0 (fun n k ↦ (Nat.stirlingFirst n k : R))
    (by simp) (fun k ↦ by simp) (fun n ↦ by cases n <;> simp) (fun n k ↦ ?_) n k
  rw [Nat.stirlingFirst_succ_succ]; push_cast; ring

/-- Classical specialization $S_{n,k}(1, 0; 0) = s(n, k)$ (signed Stirling numbers of the first
kind). -/
@[simp, grind =] theorem generalizedStirling_signedStirlingFirst (n k : ℕ) :
    generalizedStirling (1 : R) 0 0 n k = (Nat.signedStirlingFirst n k : R) := by
  refine generalizedStirling_eq_of_rec (1 : R) 0 0 (fun n k ↦ (Nat.signedStirlingFirst n k : R))
    (by simp) (fun k ↦ by simp) (fun n ↦ by cases n <;> simp) (fun n k ↦ ?_) n k
  rw [Nat.signedStirlingFirst_succ_succ]; push_cast; ring

/-- Classical specialization $S_{n,k}(0, 0; 1) = \binom{n}{k}$. -/
@[simp, grind =] theorem generalizedStirling_choose (n k : ℕ) :
    generalizedStirling (0 : R) 0 1 n k = (n.choose k : R) := by
  refine generalizedStirling_eq_of_rec (0 : R) 0 1 (fun n k ↦ (n.choose k : R))
    (by simp) (fun k ↦ by simp) (fun n ↦ by simp) (fun n k ↦ ?_) n k
  rw [Nat.choose_succ_succ]; push_cast; ring

/-- Classical specialization $S_{n,k}(-1, 1; 0) = L(n, k)$ (unsigned Lah numbers). -/
@[simp, grind =] theorem generalizedStirling_lahNumber (n k : ℕ) :
    generalizedStirling (-1 : R) 1 0 n k = (Nat.lahNumber n k : R) := by
  refine generalizedStirling_eq_of_rec (-1 : R) 1 0 (fun n k ↦ (Nat.lahNumber n k : R))
    (by simp) (fun k ↦ by simp) (fun n ↦ by cases n <;> simp) (fun n k ↦ ?_) n k
  rw [Nat.lahNumber_succ_succ]; push_cast; ring

/-- Equal-step specialization $S_{n,k}(\beta, \beta; r) = \binom{n}{k} (r)_{n-k,\beta}$. -/
theorem generalizedStirling_same (β r : R) (n k : ℕ) :
    generalizedStirling β β r n k = (n.choose k : R) * degenerateDescFactorial β r (n - k) := by
  refine generalizedStirling_eq_of_rec β β r
    (fun n k ↦ (n.choose k : R) * degenerateDescFactorial β r (n - k))
    (by simp) (fun k ↦ by simp)
    (fun n ↦ by simp [degenerateDescFactorial_succ, mul_comm]) (fun n k ↦ ?_) n k
  rcases lt_trichotomy n k with hlt | rfl | hgt
  · simp [Nat.choose_eq_zero_of_lt hlt, Nat.choose_eq_zero_of_lt (Nat.lt_succ_of_lt hlt),
      Nat.choose_eq_zero_of_lt (Nat.succ_lt_succ hlt)]
  · simp
  · have hsub : n - k = (n - (k + 1)) + 1 := by omega
    have hd : degenerateDescFactorial β r (n - k) =
        degenerateDescFactorial β r (n - (k + 1)) * (r - ((n - (k + 1) : ℕ) : R) * β) := by
      rw [hsub, degenerateDescFactorial_succ]
    have hcast : ((n - (k + 1) : ℕ) : R) = (n : R) - ((k : R) + 1) := by
      rw [Nat.cast_sub (by omega)]; push_cast; ring
    rw [Nat.succ_sub_succ_eq_sub, Nat.choose_succ_succ, Nat.cast_add, add_mul, hd, hcast]
    push_cast; ring

/-- Spivey--Pan decomposition formula:
$S_{n,k}(\alpha, \beta; r) = \sum_{j=k}^{n} \sum_{p=k}^{j} (-\alpha)^{n-j}
\genfrac{[}{]}{0pt}{}{n}{j} r^{j-p} \binom{j}{p} \beta^{p-k} \genfrac{\{}{\}}{0pt}{}{p}{k}$. -/
theorem generalizedStirling_decomposition (α β r : R) (n k : ℕ) :
    generalizedStirling α β r n k =
      ∑ j ∈ Finset.Icc k n, ∑ p ∈ Finset.Icc k j,
        (-α) ^ (n - j) * (Nat.stirlingFirst n j : R) * r ^ (j - p) * (j.choose p : R) *
          β ^ (p - k) * (Nat.stirlingSecond p k : R) := by
  have ha : ∀ j, generalizedStirling α 0 0 n j =
      (-α) ^ (n - j) * (Nat.stirlingFirst n j : R) := fun j ↦ by
    simpa [mul_neg_one, neg_neg, mul_zero] using
      generalizedStirling_homogeneity (-α) (-1 : R) 0 0 n j
  have hr : ∀ j p, generalizedStirling 0 0 r j p = r ^ (j - p) * (j.choose p : R) := fun j p ↦ by
    simpa [mul_zero, mul_one] using generalizedStirling_homogeneity r (0 : R) 0 1 j p
  have hb : ∀ p, generalizedStirling 0 β 0 p k =
      β ^ (p - k) * (Nat.stirlingSecond p k : R) := fun p ↦ by
    simpa [mul_zero, mul_one] using generalizedStirling_homogeneity β (0 : R) 1 0 p k
  have h1 : generalizedStirling α β r n k = ∑ p ∈ Finset.range (n + 1),
      generalizedStirling α 0 r n p * generalizedStirling 0 β 0 p k := by
    simpa [add_zero] using (generalizedStirling_mul_matrix α 0 β r 0 n k).symm
  have h2 : ∀ p, generalizedStirling α 0 r n p = ∑ j ∈ Finset.range (n + 1),
      generalizedStirling α 0 0 n j * generalizedStirling 0 0 r j p := fun p ↦ by
    simpa [zero_add] using (generalizedStirling_mul_matrix α 0 0 0 r n p).symm
  rw [h1]; simp_rw [h2, Finset.sum_mul, ha, hr, hb]; rw [Finset.sum_comm]
  rw [sum_range_succ_eq_sum_Ico (k := k) _ fun j hjk ↦ Finset.sum_eq_zero fun p _ ↦ by
    by_cases hjp : j < p
    · simp [Nat.choose_eq_zero_of_lt hjp]
    · simp [Nat.stirlingSecond_eq_zero_of_lt (by omega : p < k)]]
  rw [show Finset.Ico k (n + 1) = Finset.Icc k n from Finset.Ico_succ_right_eq_Icc k n]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hjn : j ≤ n := (Finset.mem_Icc.mp hj).2
  refine (Finset.sum_subset (fun p hp ↦ Finset.mem_range.mpr (by
    have := (Finset.mem_Icc.mp hp).2; omega)) fun p _ hnot ↦ ?_).symm.trans
    (Finset.sum_congr rfl fun p _ ↦ by ring)
  simp only [Finset.mem_Icc, not_and, not_le] at hnot
  by_cases hpk : p < k
  · simp [Nat.stirlingSecond_eq_zero_of_lt hpk]
  · simp [Nat.choose_eq_zero_of_lt (hnot (by omega))]

end BasisAndMatrix

/-! ### Finite-difference formula, parameter shifts, and Newton formulas -/

section FiniteDiffAndNewton

variable {R : Type*} [CommRing R]

private lemma sum_neg_one_pow_mul_choose_mul_choose (k j : ℕ) :
    ∑ x ∈ Finset.range (k + 1),
        (-1 : R) ^ (k - x) * (k.choose x : R) * (x.choose j : R) =
      if k = j then 1 else 0 := by
  rcases lt_trichotomy k j with hlt | rfl | hgt
  · rw [ite_eq_right hlt.ne]
    refine Finset.sum_eq_zero fun x hx ↦ ?_
    simp [Nat.choose_eq_zero_of_lt
      (lt_of_le_of_lt (Nat.lt_succ_iff.mp (Finset.mem_range.mp hx)) hlt)]
  · rw [ite_eq_left rfl, Finset.sum_range_succ]
    have hlow :
        ∑ x ∈ Finset.range k, (-1 : R) ^ (k - x) * (k.choose x : R) * (x.choose k : R) = 0 :=
      Finset.sum_eq_zero fun x hx ↦ by simp [Nat.choose_eq_zero_of_lt (Finset.mem_range.mp hx)]
    simp [hlow]
  · rw [ite_eq_right hgt.ne',
      sum_range_succ_eq_sum_Ico (k := j) _ fun x (hxj : x < j) ↦ by
        rw [Nat.choose_eq_zero_of_lt hxj, Nat.cast_zero, mul_zero],
      Finset.sum_Ico_eq_sum_range]
    have hterm : ∀ t ∈ Finset.range (k + 1 - j),
        (-1 : R) ^ (k - (j + t)) * (k.choose (j + t) : R) * ((j + t).choose j : R) =
          (k.choose j : R) * ((-1 : R) ^ (k - j - t) * ((k - j).choose t : R)) := by
      intro t ht
      have ht' : t ≤ k - j := by have := Finset.mem_range.mp ht; omega
      have hch : (k.choose (j + t) : R) * ((j + t).choose j : R) =
          (k.choose j : R) * ((k - j).choose t : R) := by
        rw [← Nat.cast_mul, ← Nat.cast_mul]; congr 1
        simpa [Nat.add_sub_cancel_left] using Nat.choose_mul (n := k) (k := j + t) (s := j)
          (by omega)
      rw [show k - (j + t) = k - j - t by omega, mul_assoc, hch]; ring
    rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum, show k + 1 - j = (k - j) + 1 by omega]
    have hbin : ∑ t ∈ Finset.range ((k - j) + 1),
        (-1 : R) ^ (k - j - t) * ((k - j).choose t : R) = (1 + (-1 : R)) ^ (k - j) := by
      rw [add_pow]; exact Finset.sum_congr rfl fun t _ ↦ by simp [mul_comm]
    rw [hbin, add_neg_cancel, zero_pow (by omega : k - j ≠ 0), mul_zero]

/-- Finite-difference formula for the scaled generalized Stirling numbers:
$\hat S_{n,k}(\alpha,\beta; r) = \sum_{x=0}^{k} (-1)^{k - x} \binom{k}{x}
(\beta x + r)_{n,\alpha}$. -/
theorem scaledGeneralizedStirling_eq_sum_choose (α β r : R) (n k : ℕ) :
    scaledGeneralizedStirling α β r n k =
      ∑ x ∈ Finset.range (k + 1),
        (-1 : R) ^ (k - x) * (k.choose x : R) *
          degenerateDescFactorial α (β * (x : R) + r) n := by
  simp_rw [degenerateDescFactorial_natCast_add_eq_sum_scaledGeneralizedStirling, Finset.mul_sum]
  rw [Finset.sum_comm]
  have hinner :
      ∑ j ∈ Finset.range (n + 1), ∑ x ∈ Finset.range (k + 1),
          (-1 : R) ^ (k - x) * (k.choose x : R) *
            (scaledGeneralizedStirling α β r n j * (x.choose j : R)) =
        ∑ j ∈ Finset.range (n + 1),
          scaledGeneralizedStirling α β r n j * (if k = j then 1 else 0) :=
    Finset.sum_congr rfl fun j _ ↦ by
      rw [← sum_neg_one_pow_mul_choose_mul_choose k j, Finset.mul_sum]
      exact Finset.sum_congr rfl fun x _ ↦ by ring
  rw [hinner]
  simp_rw [mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_range]
  split_ifs with hk
  · rfl
  · exact scaledGeneralizedStirling_eq_zero_of_lt α β r (by omega)

private lemma degenerateDescFactorial_self_self (a : R) :
    ∀ m : ℕ, 2 ≤ m → degenerateDescFactorial a a m = 0
  | 0, hm => by omega
  | 1, hm => by omega
  | m + 2, _ => by
    rw [degenerateDescFactorial_def, Finset.prod_range_succ', Finset.prod_range_succ']; simp

/-- Forward difference in $r$ by step $\alpha$ for unmodified generalized Stirling numbers:
$S_{n+1,k}(\alpha, \beta; r + \alpha) - S_{n+1,k}(\alpha, \beta; r) = \alpha (n + 1)
S_{n,k}(\alpha, \beta; r)$. -/
theorem generalizedStirling_add_alpha (α β r : R) (n k : ℕ) :
    generalizedStirling α β (r + α) (n + 1) k - generalizedStirling α β r (n + 1) k =
      α * (n + 1 : R) * generalizedStirling α β r n k := by
  have hmul := generalizedStirling_mul_matrix α α β α r (n + 1) k
  rw [add_comm α r] at hmul
  rw [← hmul, Finset.sum_range_succ, Finset.sum_range_succ]
  have hlow : ∑ j ∈ Finset.range n,
      (generalizedStirling α α α (n + 1) j * generalizedStirling α β r j k) = 0 :=
    Finset.sum_eq_zero fun j hj ↦ by
      have hjn : 2 ≤ n + 1 - j := by have := Finset.mem_range.mp hj; omega
      rw [generalizedStirling_same, degenerateDescFactorial_self_self α _ hjn, mul_zero, zero_mul]
  rw [hlow, zero_add]
  simp only [generalizedStirling_same, Nat.choose_self, Nat.cast_one, Nat.sub_self,
    degenerateDescFactorial_zero, mul_one, one_mul, Nat.choose_succ_self_right,
    Nat.add_sub_cancel_left, degenerateDescFactorial_one]
  push_cast; ring

/-- Forward difference in $r$ by step $\beta$ for unmodified generalized Stirling numbers:
$S_{n,k}(\alpha, \beta; r + \beta) - S_{n,k}(\alpha, \beta; r) = \beta (k + 1)
S_{n,k+1}(\alpha, \beta; r)$. -/
theorem generalizedStirling_add_beta (α β r : R) (n k : ℕ) :
    generalizedStirling α β (r + β) n k - generalizedStirling α β r n k =
      β * ((k + 1 : ℕ) : R) * generalizedStirling α β r n (k + 1) := by
  have hmul := generalizedStirling_mul_matrix α β β r β n k
  by_cases hkn : k + 1 ≤ n
  · rw [← hmul, sum_range_succ_eq_sum_Ico (k := k) _ fun j hjk ↦ by
      rw [generalizedStirling_eq_zero_of_lt β β β hjk, mul_zero]]
    rw [Finset.sum_eq_sum_Ico_succ_bot (by omega : k < n + 1),
      Finset.sum_eq_sum_Ico_succ_bot (by omega : k + 1 < n + 1)]
    have hrest :
        ∑ j ∈ Finset.Ico (k + 2) (n + 1),
            generalizedStirling α β r n j * generalizedStirling β β β j k = 0 :=
      Finset.sum_eq_zero fun j hj ↦ by
        have h2 : 2 ≤ j - k := by have := (Finset.mem_Ico.mp hj).1; omega
        rw [generalizedStirling_same, degenerateDescFactorial_self_self β _ h2, mul_zero,
          mul_zero]
    rw [hrest, add_zero, generalizedStirling_self, mul_one, generalizedStirling_same,
      Nat.add_sub_cancel_left, degenerateDescFactorial_one, Nat.choose_succ_self_right]
    ring
  · have hnk : n ≤ k := by omega
    rcases eq_or_lt_of_le hnk with rfl | hlt
    · simp [generalizedStirling_eq_zero_of_lt α β r n.lt_succ_self]
    · simp [generalizedStirling_eq_zero_of_lt α β (r + β) hlt,
        generalizedStirling_eq_zero_of_lt α β r hlt,
        generalizedStirling_eq_zero_of_lt α β r (Nat.lt_succ_of_lt hlt)]

/-- Forward difference in $r$ by step $\alpha$ for scaled generalized Stirling numbers:
$\hat S_{n+1,k}(\alpha,\beta; r + \alpha) - \hat S_{n+1,k}(\alpha,\beta; r) = \alpha (n + 1)
\hat S_{n,k}(\alpha,\beta; r)$. -/
theorem scaledGeneralizedStirling_add_alpha (α β r : R) (n k : ℕ) :
    scaledGeneralizedStirling α β (r + α) (n + 1) k -
        scaledGeneralizedStirling α β r (n + 1) k =
      α * (n + 1 : R) * scaledGeneralizedStirling α β r n k := by
  simp only [scaledGeneralizedStirling_def]
  have h := congrArg (fun x ↦ β ^ k * (k.factorial : R) * x)
    (generalizedStirling_add_alpha α β r n k)
  linear_combination h

/-- Forward difference in $r$ by step $\beta$ for scaled generalized Stirling numbers:
$\hat S_{n,k}(\alpha,\beta; r + \beta) - \hat S_{n,k}(\alpha,\beta; r) =
\hat S_{n,k+1}(\alpha,\beta; r)$. -/
theorem scaledGeneralizedStirling_add_beta (α β r : R) (n k : ℕ) :
    scaledGeneralizedStirling α β (r + β) n k - scaledGeneralizedStirling α β r n k =
      scaledGeneralizedStirling α β r n (k + 1) := by
  simp only [scaledGeneralizedStirling_def, pow_succ, Nat.factorial_succ]
  have h := congrArg (fun x ↦ β ^ k * (k.factorial : R) * x)
    (generalizedStirling_add_beta α β r n k)
  push_cast at h ⊢
  linear_combination h

/-- Newton shift-from-$0$ formula along $\alpha$ for unmodified generalized Stirling numbers:
$S_{n,k}(\alpha,\beta; r) = \sum_{m=0}^{n-k} \binom{n}{m} S_{n-m,k}(\alpha,\beta; 0)\,
(r)_{m,\alpha}$. -/
theorem generalizedStirling_eq_sum_newton_alpha (α β r : R) (n k : ℕ) :
    generalizedStirling α β r n k =
      ∑ m ∈ Finset.range (n - k + 1),
        (n.choose m : R) * generalizedStirling α β 0 (n - m) k *
          degenerateDescFactorial α r m := by
  have hmul := generalizedStirling_mul_matrix α α β r 0 n k
  rw [add_zero] at hmul
  by_cases hkn : k ≤ n
  · rw [← hmul, sum_range_succ_eq_sum_Ico _ fun j hjk ↦ by
      rw [generalizedStirling_eq_zero_of_lt α β 0 hjk, mul_zero],
      Finset.sum_Ico_eq_sum_range, show n + 1 - k = (n - k) + 1 by omega,
      ← Finset.sum_range_reflect]
    refine Finset.sum_congr rfl fun m hm ↦ ?_
    have hmnk : m ≤ n - k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
    have hid : k + (n - k + 1 - 1 - m) = n - m := by omega
    rw [hid, generalizedStirling_same, show n - (n - m) = m by omega,
      Nat.choose_symm (by omega : m ≤ n)]
    ring
  · have hnk : n < k := by omega
    rw [show n - k + 1 = 1 by omega, Finset.range_one, Finset.sum_singleton,
      generalizedStirling_eq_zero_of_lt α β r hnk]
    simp [generalizedStirling_eq_zero_of_lt α β 0 hnk]

/-- Newton shift-from-$0$ formula along $\beta$ for unmodified generalized Stirling numbers:
$S_{n,k}(\alpha,\beta; r) = \sum_{m=0}^{n-k} \binom{k + m}{m} S_{n,k+m}(\alpha,\beta; 0)\,
(r)_{m,\beta}$. -/
theorem generalizedStirling_eq_sum_newton_beta (α β r : R) (n k : ℕ) :
    generalizedStirling α β r n k =
      ∑ m ∈ Finset.range (n - k + 1),
        ((k + m).choose m : R) * generalizedStirling α β 0 n (k + m) *
          degenerateDescFactorial β r m := by
  have hmul := generalizedStirling_mul_matrix α β β 0 r n k
  rw [zero_add] at hmul
  by_cases hkn : k ≤ n
  · rw [← hmul, sum_range_succ_eq_sum_Ico _ fun j hjk ↦ by
      rw [generalizedStirling_eq_zero_of_lt β β r hjk, mul_zero],
      Finset.sum_Ico_eq_sum_range, show n + 1 - k = n - k + 1 by omega]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [generalizedStirling_same, Nat.add_sub_cancel_left, Nat.choose_symm_add]; ring
  · have hnk : n < k := by omega
    rw [show n - k + 1 = 1 by omega, Finset.range_one, Finset.sum_singleton,
      generalizedStirling_eq_zero_of_lt α β r hnk]
    simp [generalizedStirling_eq_zero_of_lt α β 0 hnk]

/-- Newton shift-from-$0$ formula along $\alpha$ for scaled generalized Stirling numbers:
$\hat S_{n,k}(\alpha,\beta; r) = \sum_{m=0}^{n-k} \binom{n}{m}
\hat S_{n-m,k}(\alpha,\beta; 0)\, (r)_{m,\alpha}$. -/
theorem scaledGeneralizedStirling_eq_sum_newton_alpha (α β r : R) (n k : ℕ) :
    scaledGeneralizedStirling α β r n k =
      ∑ m ∈ Finset.range (n - k + 1),
        (n.choose m : R) * scaledGeneralizedStirling α β 0 (n - m) k *
          degenerateDescFactorial α r m := by
  simp only [scaledGeneralizedStirling_def]
  rw [generalizedStirling_eq_sum_newton_alpha α β r n k, Finset.mul_sum]
  exact Finset.sum_congr rfl fun m _ ↦ by ring

/-- Newton shift-from-$0$ formula along $\beta$ for scaled generalized Stirling numbers over a
field $K$ of characteristic zero with $\beta \ne 0$:
$\hat S_{n,k}(\alpha,\beta; r) = \sum_{m=0}^{n-k} \frac{1}{\beta^m m!}
\hat S_{n,k+m}(\alpha,\beta; 0)\, (r)_{m,\beta}$. -/
theorem scaledGeneralizedStirling_eq_sum_newton_beta {K : Type*} [Field K] [CharZero K]
    {α β r : K} (hβ : β ≠ 0) (n k : ℕ) :
    scaledGeneralizedStirling α β r n k =
      ∑ m ∈ Finset.range (n - k + 1),
        (β ^ m * (m.factorial : K))⁻¹ * scaledGeneralizedStirling α β 0 n (k + m) *
          degenerateDescFactorial β r m := by
  rw [scaledGeneralizedStirling_def, generalizedStirling_eq_sum_newton_beta α β r n k,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [scaledGeneralizedStirling_def]
  have hm0 : (m.factorial : K) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
  have hk0 : (k.factorial : K) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
  have hbm0 : β ^ m ≠ 0 := pow_ne_zero m hβ
  have hch : ((k + m).choose m : K) * (m.factorial : K) * (k.factorial : K) =
      ((k + m).factorial : K) := by
    have hnat := Nat.choose_mul_factorial_mul_factorial (Nat.le_add_left m k)
    rw [Nat.add_sub_cancel_right] at hnat
    exact_mod_cast hnat
  rw [pow_add]
  field_simp [hm0, hk0, hbm0]
  linear_combination generalizedStirling α β 0 n (k + m) * degenerateDescFactorial β r m * hch

end FiniteDiffAndNewton

end Combinatorics

/-! ### Formal vertical and bivariate exponential generating series -/

namespace PowerSeries

section FormalEGF

variable {R : Type*} [CommRing R] [Algebra ℚ R]

/-- The $k$-th vertical formal exponential generating series
$\sum_{n=0}^{\infty} \frac{\hat S_{n,k}(\alpha,\beta; r)}{n!} X^n \in R\llbracket X \rrbracket$
of the scaled generalized Stirling numbers over a commutative $\mathbb{Q}$-algebra $R$. -/
@[expose] def stirlingVerticalEGF (α β r : R) (k : ℕ) : R⟦X⟧ :=
  PowerSeries.mk fun n ↦ (n.factorial : ℚ)⁻¹ • Combinatorics.scaledGeneralizedStirling α β r n k

/-- Unfolding identity for `PowerSeries.stirlingVerticalEGF`. -/
theorem stirlingVerticalEGF_def (α β r : R) (k : ℕ) :
    stirlingVerticalEGF α β r k =
      PowerSeries.mk fun n ↦
        (n.factorial : ℚ)⁻¹ • Combinatorics.scaledGeneralizedStirling α β r n k := rfl

@[simp, grind =] theorem coeff_stirlingVerticalEGF (α β r : R) (k n : ℕ) :
    coeff n (stirlingVerticalEGF α β r k) =
      (n.factorial : ℚ)⁻¹ • Combinatorics.scaledGeneralizedStirling α β r n k := coeff_mk _ _

@[simp] theorem constantCoeff_stirlingVerticalEGF (α β r : R) (k : ℕ) :
    constantCoeff (stirlingVerticalEGF α β r k) = if k = 0 then 1 else 0 := by
  rw [← coeff_zero_eq_constantCoeff_apply, coeff_stirlingVerticalEGF]
  cases k <;> simp

@[simp] theorem map_stirlingVerticalEGF {S : Type*} [CommRing S] [Algebra ℚ S]
    (f : R →+* S) (α β r : R) (k : ℕ) :
    map f (stirlingVerticalEGF α β r k) = stirlingVerticalEGF (f α) (f β) (f r) k := by
  ext n
  simp [Algebra.smul_def, RingHom.map_rat_algebraMap, RingHom.map_scaledGeneralizedStirling]

/-- Specialization at column $k = 0$: `stirlingVerticalEGF α β r 0 = degExp α r`. -/
@[simp] theorem stirlingVerticalEGF_zero (α β r : R) :
    stirlingVerticalEGF α β r 0 = degExp α r := by
  ext n; simp

private lemma degExp_natCast_mul (α β : R) (j : ℕ) :
    degExp α (β * (j : R)) = (degExp α β) ^ j := by
  induction j with
  | zero => simp
  | succ j ih => rw [Nat.cast_add, Nat.cast_one, mul_add, mul_one, degExp_add, ih, pow_succ]

/-- Closed product formula for the vertical generating series:
$\sum_{n=0}^{\infty} \frac{\hat S_{n,k}(\alpha,\beta; r)}{n!} X^n =
e_\alpha^r(X)\, \bigl(e_\alpha^\beta(X) - 1\bigr)^k$
for all parameters $\alpha, \beta, r$ in any commutative $\mathbb{Q}$-algebra $R$. -/
theorem stirlingVerticalEGF_eq (α β r : R) (k : ℕ) :
    stirlingVerticalEGF α β r k = degExp α r * (degExp α β - 1) ^ k := by
  have hpow : degExp α r * (degExp α β - 1) ^ k =
      ∑ j ∈ Finset.range (k + 1),
        C ((-1 : R) ^ (k - j) * (k.choose j : R)) * degExp α (β * (j : R) + r) := by
    rw [sub_eq_add_neg, add_pow, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [add_comm (β * (j : R)) r, degExp_add, degExp_natCast_mul]
    have hneg : (-1 : R⟦X⟧) ^ (k - j) = C ((-1 : R) ^ (k - j)) := by simp
    have hch : (k.choose j : R⟦X⟧) = C (k.choose j : R) := by simp
    rw [hneg, hch, map_mul]; ring
  rw [hpow]
  ext n
  rw [coeff_stirlingVerticalEGF, map_sum, Algebra.smul_def,
    Combinatorics.scaledGeneralizedStirling_eq_sum_choose, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [coeff_C_mul, coeff_degExp, Algebra.smul_def]; ring

/-- Binomial-series representation $e_\alpha^x(X) = (1 + \alpha X)^{x/\alpha}$ over any
characteristic-zero field $K$ when $\alpha \ne 0$. -/
theorem degExp_eq_rescale_binomialSeries {K : Type*} [Field K] [CharZero K]
    {α : K} (hα : α ≠ 0) (x : K) :
    degExp α x = rescale α (binomialSeries K (x / α)) := by
  ext n
  rw [coeff_degExp, coeff_rescale, Algebra.smul_def, binomialSeries_coeff, smul_eq_mul, mul_one]
  have hn0 : (n.factorial : K) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  have hch := factorial_mul_choose_eq_descPochhammer (x / α) n
  have hscale : α ^ n * (descPochhammer K n).eval (x / α) = degenerateDescFactorial α x n := by
    have h := pow_mul_degenerateDescFactorial α (1 : K) (x / α) n
    rw [mul_one, mul_div_cancel₀ x hα, degenerateDescFactorial_one_left] at h
    exact h
  rw [eq_ratCast, Rat.cast_inv, Rat.cast_natCast, ← hscale, ← hch]
  field_simp [hn0]

/-- Binomial-series form of `PowerSeries.stirlingVerticalEGF` when $\alpha \ne 0$ in a
characteristic-zero field $K$. -/
theorem stirlingVerticalEGF_eq_binomialSeries {K : Type*} [Field K] [CharZero K]
    {α : K} (hα : α ≠ 0) (β r : K) (k : ℕ) :
    stirlingVerticalEGF α β r k =
      rescale α (binomialSeries K (r / α) * (binomialSeries K (β / α) - 1) ^ k) := by
  rw [stirlingVerticalEGF_eq, degExp_eq_rescale_binomialSeries hα r,
    degExp_eq_rescale_binomialSeries hα β, map_mul, map_pow, map_sub, map_one]

/-- The bivariate exponential generating series
$\hat S(t, z) = \sum_{n=0}^{\infty} \left(\sum_{k=0}^{n} \hat S_{n,k}(\alpha,\beta; r) t^k\right)
\frac{z^n}{n!} \in (R\llbracket X \rrbracket)\llbracket X \rrbracket$, where the inner variable
`X` represents $t$ and the outer variable `X` represents $z$. -/
@[expose] noncomputable def bivarStirlingEGF (α β r : R) : (R⟦X⟧)⟦X⟧ :=
  PowerSeries.mk fun n ↦
    (n.factorial : ℚ)⁻¹ •
      ∑ k ∈ Finset.range (n + 1),
        (C (Combinatorics.scaledGeneralizedStirling α β r n k) : R⟦X⟧) * (X : R⟦X⟧) ^ k

/-- Unfolding identity for `PowerSeries.bivarStirlingEGF`. -/
theorem bivarStirlingEGF_def (α β r : R) :
    bivarStirlingEGF α β r =
      PowerSeries.mk fun n ↦
        (n.factorial : ℚ)⁻¹ •
          ∑ k ∈ Finset.range (n + 1),
            (C (Combinatorics.scaledGeneralizedStirling α β r n k) : R⟦X⟧) * (X : R⟦X⟧) ^ k :=
  rfl

@[simp, grind =] theorem coeff_bivarStirlingEGF (α β r : R) (n : ℕ) :
    coeff n (bivarStirlingEGF α β r) =
      (n.factorial : ℚ)⁻¹ •
        ∑ k ∈ Finset.range (n + 1),
          (C (Combinatorics.scaledGeneralizedStirling α β r n k) : R⟦X⟧) * (X : R⟦X⟧) ^ k :=
  coeff_mk _ _

theorem coeff_coeff_bivarStirlingEGF (α β r : R) (n k : ℕ) :
    coeff k (coeff n (bivarStirlingEGF α β r)) = coeff n (stirlingVerticalEGF α β r k) := by
  rw [coeff_bivarStirlingEGF, coeff_stirlingVerticalEGF, coeff_smul, map_sum]
  simp_rw [coeff_C_mul, coeff_X_pow, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq,
    Finset.mem_range]
  split_ifs with hkn
  · rfl
  · rw [Combinatorics.scaledGeneralizedStirling_eq_zero_of_lt α β r (by omega), smul_zero]

@[simp] theorem constantCoeff_bivarStirlingEGF (α β r : R) :
    constantCoeff (bivarStirlingEGF α β r) = 1 := by
  rw [← coeff_zero_eq_constantCoeff_apply]
  ext k
  rw [coeff_coeff_bivarStirlingEGF]
  cases k <;> simp

theorem map_bivarStirlingEGF {S : Type*} [CommRing S] [Algebra ℚ S] (f : R →+* S)
    (α β r : R) :
    map (map f) (bivarStirlingEGF α β r) = bivarStirlingEGF (f α) (f β) (f r) := by
  ext n k
  rw [coeff_map, coeff_map, coeff_coeff_bivarStirlingEGF, coeff_coeff_bivarStirlingEGF,
    ← coeff_map, map_stirlingVerticalEGF]

omit [Algebra ℚ R] in
private lemma coeff_coeff_map_C_mul (u : R⟦X⟧) (S : (R⟦X⟧)⟦X⟧) (n k : ℕ) :
    coeff k (coeff n (map (C : R →+* R⟦X⟧) u * S)) =
      ∑ ij ∈ Finset.antidiagonal n, coeff ij.1 u * coeff k (coeff ij.2 S) := by
  rw [coeff_mul, map_sum]
  exact Finset.sum_congr rfl fun ij _ ↦ by rw [coeff_map, coeff_C_mul]

/-- Bivariate exponential generating equation
$\bigl(1 - t (e_\alpha^\beta(z) - 1)\bigr) \hat S(t, z) = e_\alpha^r(z)$
in $(R\llbracket X \rrbracket)\llbracket X \rrbracket$ over any commutative $\mathbb{Q}$-algebra
$R$. -/
theorem one_sub_mul_bivarStirlingEGF (α β r : R) :
    (1 - C (X : R⟦X⟧) * (map (C : R →+* R⟦X⟧) (degExp α β) - 1)) *
        bivarStirlingEGF α β r =
      map (C : R →+* R⟦X⟧) (degExp α r) := by
  ext n k
  have hmul :
      (1 - C (X : R⟦X⟧) * (map (C : R →+* R⟦X⟧) (degExp α β) - 1)) *
          bivarStirlingEGF α β r =
        bivarStirlingEGF α β r -
          C (X : R⟦X⟧) * (map (C : R →+* R⟦X⟧) (degExp α β - 1) * bivarStirlingEGF α β r) := by
    rw [map_sub, map_one]; ring
  rw [hmul, map_sub, map_sub, coeff_C_mul, coeff_map]
  cases k with
  | zero =>
    rw [coeff_zero_X_mul, sub_zero, coeff_coeff_bivarStirlingEGF, stirlingVerticalEGF_zero,
      coeff_C]
    simp
  | succ k =>
    rw [coeff_succ_X_mul, coeff_coeff_bivarStirlingEGF, coeff_coeff_map_C_mul]
    simp_rw [coeff_coeff_bivarStirlingEGF]
    have hprod :
        ∑ ij ∈ Finset.antidiagonal n,
            coeff ij.1 (degExp α β - 1) * coeff ij.2 (stirlingVerticalEGF α β r k) =
          coeff n (stirlingVerticalEGF α β r (k + 1)) := by
      rw [← coeff_mul, stirlingVerticalEGF_eq, stirlingVerticalEGF_eq, pow_succ']
      congr 1; ring
    rw [hprod, sub_self, coeff_C, ite_eq_right (Nat.succ_ne_zero k)]

omit [Algebra ℚ R] in
private lemma coeff_X_mul_derivative {A : Type*} [CommRing A] (f : A⟦X⟧) (n : ℕ) :
    coeff n ((X : A⟦X⟧) * d⁄dX f) = (n : A) * coeff n f := by
  cases n with
  | zero => simp
  | succ n => rw [coeff_succ_X_mul, coeff_derivative]; push_cast; ring

private lemma rat_factorial_succ_smul (n : ℕ) (x : R) :
    ((n + 1).factorial : ℚ)⁻¹ • (x * ((n : R) + 1)) = (n.factorial : ℚ)⁻¹ • x := by
  have hmul : x * ((n : R) + 1) = ((n + 1 : ℕ) : ℚ) • x := by
    rw [mul_comm, ← Nat.cast_succ, ← nsmul_eq_mul, ← Nat.cast_smul_eq_nsmul ℚ]
  rw [hmul, smul_smul, Nat.factorial_succ]
  congr 1; push_cast
  have hn0 : (n.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  field_simp [hn0]

/-- Formal partial differential equation satisfied by `PowerSeries.bivarStirlingEGF` in
$(R\llbracket X \rrbracket)\llbracket X \rrbracket$:
$\frac{\partial \hat S}{\partial z} = -\alpha z \frac{\partial \hat S}{\partial z} +
\beta (1 + t) t \frac{\partial \hat S}{\partial t} + (r + \beta t) \hat S$. -/
theorem derivative_bivarStirlingEGF (α β r : R) :
    d⁄dX (bivarStirlingEGF α β r) =
      -(C (C α : R⟦X⟧) * (X : (R⟦X⟧)⟦X⟧)) * d⁄dX (bivarStirlingEGF α β r) +
        C (C β * (1 + (X : R⟦X⟧)) * (X : R⟦X⟧)) *
          PowerSeries.mk (fun n ↦ d⁄dX (coeff n (bivarStirlingEGF α β r))) +
        C (C r + C β * (X : R⟦X⟧)) * bivarStirlingEGF α β r := by
  ext n k
  set S := bivarStirlingEGF α β r
  have hnat_mul : ∀ (f : R⟦X⟧) (m : ℕ), coeff k (f * (m : R⟦X⟧)) = coeff k f * (m : R) :=
    fun f m ↦ by rw [← map_natCast (C : R →+* R⟦X⟧), coeff_mul_C]
  have hnat_succ : ∀ (f : R⟦X⟧),
      coeff k (f * ((n : R⟦X⟧) + 1)) = coeff k f * ((n : R) + 1) := fun f ↦ by
    rw [mul_add, mul_one, map_add, hnat_mul]; ring
  have hlhs : coeff k (coeff n (d⁄dX S)) =
      (n.factorial : ℚ)⁻¹ • Combinatorics.scaledGeneralizedStirling α β r (n + 1) k := by
    rw [coeff_derivative, hnat_succ, coeff_coeff_bivarStirlingEGF, coeff_stirlingVerticalEGF,
      smul_mul_assoc, rat_factorial_succ_smul]
  have ht1 : coeff k (coeff n (-(C (C α : R⟦X⟧) * (X : (R⟦X⟧)⟦X⟧)) * d⁄dX S)) =
      (n.factorial : ℚ)⁻¹ •
        (-(n : R) * α * Combinatorics.scaledGeneralizedStirling α β r n k) := by
    rw [neg_mul, map_neg, map_neg, mul_assoc, coeff_C_mul, coeff_X_mul_derivative,
      mul_comm (n : R⟦X⟧), ← mul_assoc, hnat_mul, coeff_C_mul, coeff_coeff_bivarStirlingEGF,
      coeff_stirlingVerticalEGF]
    simp only [mul_smul_comm, smul_mul_assoc, ← smul_neg]
    congr 1; ring
  have hsplit : C β * (1 + (X : R⟦X⟧)) * (X : R⟦X⟧) * d⁄dX (coeff n S) =
      C β * ((X : R⟦X⟧) * d⁄dX (coeff n S)) +
        C β * ((X : R⟦X⟧) * ((X : R⟦X⟧) * d⁄dX (coeff n S))) := by ring
  rw [map_add, map_add, map_add, map_add, hlhs, ht1, coeff_C_mul, coeff_mk, hsplit, map_add,
    coeff_C_mul, coeff_C_mul, coeff_C_mul, add_mul, map_add, coeff_C_mul,
    mul_assoc (C β) (X : R⟦X⟧), coeff_C_mul]
  cases k with
  | zero =>
    simp only [coeff_zero_X_mul, mul_zero, add_zero]
    rw [coeff_coeff_bivarStirlingEGF, coeff_stirlingVerticalEGF,
      Combinatorics.scaledGeneralizedStirling_succ_zero]
    simp only [mul_smul_comm, ← smul_add]
    congr 1; ring
  | succ k =>
    dsimp only [S]
    rw [coeff_succ_X_mul, coeff_succ_X_mul, coeff_succ_X_mul, coeff_derivative,
      coeff_X_mul_derivative]
    simp_rw [coeff_coeff_bivarStirlingEGF, coeff_stirlingVerticalEGF]
    rw [Combinatorics.scaledGeneralizedStirling_succ_succ]
    simp only [mul_smul_comm, smul_mul_assoc, ← smul_add]
    congr 1; push_cast; ring

/-- Forward difference in $r$ by step $\alpha$ for the bivariate EGF:
$\hat S(t, z; r + \alpha) - \hat S(t, z; r) = \alpha z \hat S(t, z; r)$. -/
theorem bivarStirlingEGF_add_alpha (α β r : R) :
    bivarStirlingEGF α β (r + α) - bivarStirlingEGF α β r =
      C (C α : R⟦X⟧) * (X : (R⟦X⟧)⟦X⟧) * bivarStirlingEGF α β r := by
  ext n k
  cases n with
  | zero =>
    rw [map_sub, map_sub, coeff_coeff_bivarStirlingEGF, coeff_coeff_bivarStirlingEGF,
      mul_assoc (C (C α : R⟦X⟧)) (X : (R⟦X⟧)⟦X⟧), coeff_C_mul, coeff_zero_X_mul, mul_zero,
      map_zero, coeff_stirlingVerticalEGF, coeff_stirlingVerticalEGF]
    cases k <;> simp
  | succ n =>
    rw [map_sub, map_sub, coeff_coeff_bivarStirlingEGF, coeff_coeff_bivarStirlingEGF,
      coeff_stirlingVerticalEGF, coeff_stirlingVerticalEGF, ← smul_sub,
      Combinatorics.scaledGeneralizedStirling_add_alpha,
      mul_assoc (C (C α : R⟦X⟧)) (X : (R⟦X⟧)⟦X⟧), coeff_C_mul, coeff_succ_X_mul, coeff_C_mul,
      coeff_coeff_bivarStirlingEGF, coeff_stirlingVerticalEGF, mul_smul_comm,
      mul_right_comm α ((n : R) + 1), rat_factorial_succ_smul]

/-- Forward difference in $r$ by step $\beta$ for the bivariate EGF:
$t \bigl(\hat S(t, z; r + \beta) - \hat S(t, z; r)\bigr) = \hat S(t, z; r) - e_\alpha^r(z)$. -/
theorem X_mul_bivarStirlingEGF_add_beta (α β r : R) :
    C (X : R⟦X⟧) * (bivarStirlingEGF α β (r + β) - bivarStirlingEGF α β r) =
      bivarStirlingEGF α β r - map (C : R →+* R⟦X⟧) (degExp α r) := by
  ext n k
  cases k with
  | zero =>
    rw [coeff_C_mul, coeff_zero_X_mul, map_sub, map_sub, coeff_coeff_bivarStirlingEGF,
      stirlingVerticalEGF_zero, coeff_map, coeff_C]; simp
  | succ k =>
    rw [coeff_C_mul, map_sub, coeff_succ_X_mul, map_sub, coeff_coeff_bivarStirlingEGF,
      coeff_coeff_bivarStirlingEGF, coeff_stirlingVerticalEGF, coeff_stirlingVerticalEGF,
      ← smul_sub, Combinatorics.scaledGeneralizedStirling_add_beta, map_sub, map_sub,
      coeff_coeff_bivarStirlingEGF, coeff_stirlingVerticalEGF, coeff_map, coeff_C,
      ite_eq_right (Nat.succ_ne_zero k), sub_zero]

end FormalEGF

end PowerSeries

/-! ### Complex analytic vertical and bivariate generating series -/

namespace Complex

open scoped Topology

/-- Complex convergent Taylor series for the degenerate falling factorial:
$\sum_{n=0}^{\infty} (r)_{n,\alpha} \frac{z^n}{n!} = (1 + \alpha z)^{r/\alpha}$ for $\alpha \ne 0$
and $\lVert \alpha z \rVert < 1$. -/
theorem hasSum_degenerateDescFactorial_div_factorial {α r z : ℂ} (hα : α ≠ 0)
    (hz : ‖α * z‖ < 1) :
    HasSum (fun n : ℕ ↦ degenerateDescFactorial α r n * z ^ n / (n.factorial : ℂ))
      ((1 + α * z) ^ (r / α)) := by
  refine (Complex.hasSum_choose_mul_pow (r / α) hz).congr_fun fun n ↦ ?_
  have hn0 : (n.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  have hch := factorial_mul_choose_eq_descPochhammer (r / α) n
  have hscale : α ^ n * (descPochhammer ℂ n).eval (r / α) = degenerateDescFactorial α r n := by
    have h := pow_mul_degenerateDescFactorial α (1 : ℂ) (r / α) n
    rw [mul_one, mul_div_cancel₀ r hα, degenerateDescFactorial_one_left] at h
    exact h
  rw [mul_pow, ← hscale, ← hch]
  field_simp [hn0]

/-- Vertical complex convergent exponential generating series
$\sum_{n=0}^{\infty} \hat S_{n,k}(\alpha,\beta; r) \frac{z^n}{n!} =
(1 + \alpha z)^{r/\alpha} \bigl((1 + \alpha z)^{\beta/\alpha} - 1\bigr)^k$
for $\alpha \ne 0$ and $\lVert \alpha z \rVert < 1$. -/
theorem hasSum_scaledGeneralizedStirling_div_factorial_vertical {α β r z : ℂ} (k : ℕ)
    (hα : α ≠ 0) (hz : ‖α * z‖ < 1) :
    HasSum
      (fun n : ℕ ↦
        Combinatorics.scaledGeneralizedStirling α β r n k * z ^ n / (n.factorial : ℂ))
      ((1 + α * z) ^ (r / α) * ((1 + α * z) ^ (β / α) - 1) ^ k) := by
  have hw0 : 1 + α * z ≠ 0 := Complex.slitPlane_ne_zero (Complex.mem_slitPlane_of_norm_lt_one hz)
  have hterm :
      (fun n : ℕ ↦
          Combinatorics.scaledGeneralizedStirling α β r n k * z ^ n / (n.factorial : ℂ)) =
        fun n : ℕ ↦
          ∑ j ∈ Finset.range (k + 1),
            ((-1 : ℂ) ^ (k - j) * (k.choose j : ℂ)) *
              (degenerateDescFactorial α (β * (j : ℂ) + r) n * z ^ n / (n.factorial : ℂ)) := by
    ext n
    rw [Combinatorics.scaledGeneralizedStirling_eq_sum_choose, Finset.sum_mul, Finset.sum_div]
    exact Finset.sum_congr rfl fun j _ ↦ by ring
  rw [hterm]
  have hpow :
      (1 + α * z) ^ (r / α) * ((1 + α * z) ^ (β / α) - 1) ^ k =
        ∑ j ∈ Finset.range (k + 1),
          ((-1 : ℂ) ^ (k - j) * (k.choose j : ℂ)) *
            (1 + α * z) ^ ((β * (j : ℂ) + r) / α) := by
    rw [sub_eq_add_neg, add_pow ((1 + α * z) ^ (β / α)) (-1) k, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hexp : (β * (j : ℂ) + r) / α = r / α + (j : ℕ) * (β / α) := by ring
    rw [hexp, Complex.cpow_add _ _ hw0, Complex.cpow_nat_mul]
    ring
  rw [hpow]
  exact hasSum_sum fun j _ ↦
    (hasSum_degenerateDescFactorial_div_factorial (r := β * (j : ℂ) + r) hα hz).mul_left
      ((-1 : ℂ) ^ (k - j) * (k.choose j : ℂ))

/-- Iterated bivariate complex convergent generating series:
$\sum_{k=0}^{\infty} t^k \sum_{n=0}^{\infty} \hat S_{n,k}(\alpha,\beta; r) \frac{z^n}{n!} =
\frac{(1 + \alpha z)^{r/\alpha}}{1 - t\bigl((1 + \alpha z)^{\beta/\alpha} - 1\bigr)}$
whenever $\alpha \ne 0$, $\lVert \alpha z \rVert < 1$, and
$\lVert t ((1 + \alpha z)^{\beta/\alpha} - 1) \rVert < 1$. -/
theorem hasSum_scaledGeneralizedStirling_div_factorial {α β r t z : ℂ} (hα : α ≠ 0)
    (hz : ‖α * z‖ < 1) (ht : ‖t * ((1 + α * z) ^ (β / α) - 1)‖ < 1) :
    HasSum
      (fun k : ℕ ↦
        t ^ k * ∑' n : ℕ,
          Combinatorics.scaledGeneralizedStirling α β r n k * z ^ n / (n.factorial : ℂ))
      ((1 + α * z) ^ (r / α) / (1 - t * ((1 + α * z) ^ (β / α) - 1))) := by
  have hgeom := (hasSum_geometric_of_norm_lt_one ht).mul_left ((1 + α * z) ^ (r / α))
  rw [← div_eq_mul_inv] at hgeom
  refine hgeom.congr_fun fun k ↦ ?_
  rw [(hasSum_scaledGeneralizedStirling_div_factorial_vertical k hα hz).tsum_eq, mul_pow]
  ring

/-- Analytic row-polynomial convergent generating series:
$\sum_{n=0}^{\infty} \left(\sum_{k=0}^{n} \hat S_{n,k}(\alpha,\beta; r) t^k\right)
\frac{z^n}{n!} = \frac{(1 + \alpha z)^{r/\alpha}}{1 - t\bigl((1 + \alpha z)^{\beta/\alpha} -
1\bigr)}$ whenever $\alpha \ne 0$, $\lVert z \rVert < R$, $\lVert \alpha \rVert R \le 1$, and
$1 - t\bigl((1 + \alpha w)^{\beta/\alpha} - 1\bigr) \ne 0$ throughout the open ball
$\lVert w \rVert < R$. -/
theorem hasSum_bivarStirling_div_factorial {α β r t z : ℂ} {R : ℝ} (hα : α ≠ 0)
    (hzR : ‖z‖ < R) (hR : ‖α‖ * R ≤ 1)
    (hden : ∀ w ∈ Metric.ball (0 : ℂ) R, 1 - t * ((1 + α * w) ^ (β / α) - 1) ≠ 0) :
    HasSum
      (fun n : ℕ ↦
        (∑ k ∈ Finset.range (n + 1),
          Combinatorics.scaledGeneralizedStirling α β r n k * t ^ k) * z ^ n / (n.factorial : ℂ))
      ((1 + α * z) ^ (r / α) / (1 - t * ((1 + α * z) ^ (β / α) - 1))) := by
  have hR0 : 0 < R := lt_of_le_of_lt (norm_nonneg z) hzR
  have hball_norm : ∀ w ∈ Metric.ball (0 : ℂ) R, ‖α * w‖ < 1 := fun w hw ↦ by
    rw [Metric.mem_ball, dist_zero_right] at hw
    rw [norm_mul]
    exact lt_of_lt_of_le (mul_lt_mul_of_pos_left hw (norm_pos_iff.mpr hα)) hR
  have hball_slit : ∀ w ∈ Metric.ball (0 : ℂ) R, 1 + α * w ∈ Complex.slitPlane :=
    fun w hw ↦ Complex.mem_slitPlane_of_norm_lt_one (hball_norm w hw)
  let g₁ : ℂ → ℂ := fun w ↦ (1 + α * w) ^ (r / α)
  let g₂ : ℂ → ℂ := fun w ↦ 1 - t * ((1 + α * w) ^ (β / α) - 1)
  let f : ℂ → ℂ := fun w ↦ g₁ w / g₂ w
  have hf_diff : DifferentiableOn ℂ f (Metric.ball (0 : ℂ) R) := by
    have hlin : DifferentiableOn ℂ (fun w : ℂ ↦ 1 + α * w) (Metric.ball (0 : ℂ) R) := by fun_prop
    exact (hlin.cpow_const hball_slit).div
      ((differentiableOn_const 1).sub
        ((differentiableOn_const t).mul ((hlin.cpow_const hball_slit).sub
          (differentiableOn_const 1)))) hden
  have hpow_an : ∀ a : ℂ, AnalyticAt ℂ (fun w : ℂ ↦ (1 + α * w) ^ a) 0 := fun a ↦
    (by fun_prop : AnalyticAt ℂ (fun w : ℂ ↦ 1 + α * w) 0).cpow analyticAt_const (by simp)
  have hg1_an : AnalyticAt ℂ g₁ 0 := hpow_an (r / α)
  have hg2_an : AnalyticAt ℂ g₂ 0 :=
    analyticAt_const.sub (analyticAt_const.mul ((hpow_an (β / α)).sub analyticAt_const))
  have hf_an : AnalyticAt ℂ f 0 :=
    hg1_an.div hg2_an (hden 0 (Metric.mem_ball_self hR0))
  have hpow_ts : ∀ x : ℂ,
      TauCeti.taylorSeries (fun w : ℂ ↦ (1 + α * w) ^ (x / α)) 0 = PowerSeries.degExp α x := by
    intro x
    let u : ℂ →L[ℂ] ℂ := α • ContinuousLinearMap.id ℂ ℂ
    have hu0 : u 0 = 0 := map_zero u
    have hfps0 : HasFPowerSeriesAt (fun w : ℂ ↦ (1 + w) ^ (x / α))
        (_root_.binomialSeries ℂ (x / α)) (u 0) := by
      rw [hu0]; exact Complex.one_add_cpow_hasFPowerSeriesAt_zero (a := x / α)
    have hfps : HasFPowerSeriesAt (fun w : ℂ ↦ (1 + α * w) ^ (x / α))
        ((_root_.binomialSeries ℂ (x / α)).compContinuousLinearMap u) 0 := by
      simpa [Function.comp_def, u] using hfps0.compContinuousLinearMap (u := u) (x := (0 : ℂ))
    ext n
    rw [hfps.coeff_taylorSeries, FormalMultilinearSeries.coeff,
      FormalMultilinearSeries.compContinuousLinearMap_apply]
    simp only [u, _root_.binomialSeries_apply, List.prod_ofFn,
      PowerSeries.degExp_eq_rescale_binomialSeries hα x, PowerSeries.coeff_rescale]
    simp [smul_eq_mul, mul_comm]
  have hg2_mul : g₂ * f =ᶠ[𝓝 0] g₁ := by
    filter_upwards [Metric.ball_mem_nhds (0 : ℂ) hR0] with w hw
    exact mul_div_cancel₀ _ (hden w hw)
  have hts_eq :
      TauCeti.taylorSeries g₂ 0 * TauCeti.taylorSeries f 0 = PowerSeries.degExp α r := by
    rw [← TauCeti.taylorSeries_mul hg2_an hf_an, TauCeti.taylorSeries_congr hg2_mul, hpow_ts r]
  have hg2_ts :
      TauCeti.taylorSeries g₂ 0 = 1 - PowerSeries.C t * (PowerSeries.degExp α β - 1) := by
    have hg2_fun : g₂ = (fun _ : ℂ ↦ (1 : ℂ)) +
        (fun _ : ℂ ↦ -t) * ((fun w : ℂ ↦ (1 + α * w) ^ (β / α)) + fun _ : ℂ ↦ (-1 : ℂ)) := by
      ext w; simp [g₂, sub_eq_add_neg]
    rw [hg2_fun, TauCeti.taylorSeries_add analyticAt_const (analyticAt_const.mul
      ((hpow_an (β / α)).add analyticAt_const)), TauCeti.taylorSeries_const,
      TauCeti.taylorSeries_mul analyticAt_const ((hpow_an (β / α)).add analyticAt_const),
      TauCeti.taylorSeries_const, TauCeti.taylorSeries_add (hpow_an (β / α)) analyticAt_const,
      TauCeti.taylorSeries_const, hpow_ts β]
    simp only [map_neg, map_one]; ring
  let St : ℂ⟦X⟧ := PowerSeries.mk fun n ↦ (n.factorial : ℂ)⁻¹ *
    ∑ k ∈ Finset.range (n + 1), Combinatorics.scaledGeneralizedStirling α β r n k * t ^ k
  have hSt_eq : (1 - PowerSeries.C t * (PowerSeries.degExp α β - 1)) * St =
      PowerSeries.degExp α r := by
    ext n
    have hcoeff_le : ∀ m ≤ n, PowerSeries.coeff m St =
        ∑ k ∈ Finset.range (n + 1),
          PowerSeries.coeff m (PowerSeries.stirlingVerticalEGF α β r k) * t ^ k := fun m hmn ↦ by
      rw [PowerSeries.coeff_mk, Finset.mul_sum]
      simp only [PowerSeries.coeff_stirlingVerticalEGF, Rat.smul_def, Rat.cast_inv,
        Rat.cast_natCast, mul_assoc]
      refine Finset.sum_subset (Finset.range_mono (Nat.succ_le_succ hmn)) fun k hk hnot ↦ ?_
      have hmk : m < k := by simp only [Finset.mem_range, not_lt] at hk hnot; omega
      rw [Combinatorics.scaledGeneralizedStirling_eq_zero_of_lt α β r hmk, zero_mul, mul_zero]
    rw [sub_mul, one_mul, mul_assoc (PowerSeries.C t), map_sub, hcoeff_le n le_rfl,
      PowerSeries.coeff_C_mul, PowerSeries.coeff_mul]
    have hsum_anti :
        ∑ ij ∈ Finset.antidiagonal n,
            PowerSeries.coeff ij.1 (PowerSeries.degExp α β - 1) * PowerSeries.coeff ij.2 St =
          ∑ k ∈ Finset.range (n + 1),
            PowerSeries.coeff n (PowerSeries.stirlingVerticalEGF α β r (k + 1)) * t ^ k := by
      calc
        ∑ ij ∈ Finset.antidiagonal n,
            PowerSeries.coeff ij.1 (PowerSeries.degExp α β - 1) * PowerSeries.coeff ij.2 St
            = ∑ ij ∈ Finset.antidiagonal n, ∑ k ∈ Finset.range (n + 1),
                (PowerSeries.coeff ij.1 (PowerSeries.degExp α β - 1) *
                  PowerSeries.coeff ij.2 (PowerSeries.stirlingVerticalEGF α β r k)) * t ^ k := by
          refine Finset.sum_congr rfl fun ij hij ↦ ?_
          have h2 : ij.2 ≤ n := by
            rw [← Finset.mem_antidiagonal.mp hij]; exact Nat.le_add_left _ _
          rw [hcoeff_le ij.2 h2, Finset.mul_sum]
          exact Finset.sum_congr rfl fun k _ ↦ by ring
        _ = ∑ k ∈ Finset.range (n + 1),
              PowerSeries.coeff n ((PowerSeries.degExp α β - 1) *
                PowerSeries.stirlingVerticalEGF α β r k) * t ^ k := by
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun k _ ↦ by rw [← Finset.sum_mul, PowerSeries.coeff_mul]
        _ = ∑ k ∈ Finset.range (n + 1),
              PowerSeries.coeff n (PowerSeries.stirlingVerticalEGF α β r (k + 1)) * t ^ k := by
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          rw [PowerSeries.stirlingVerticalEGF_eq, PowerSeries.stirlingVerticalEGF_eq, pow_succ']
          ring_nf
    rw [hsum_anti, Finset.mul_sum]
    have hshift :
        ∑ k ∈ Finset.range (n + 1),
            t * (PowerSeries.coeff n (PowerSeries.stirlingVerticalEGF α β r (k + 1)) * t ^ k) =
          ∑ k ∈ Finset.range (n + 1),
            PowerSeries.coeff n (PowerSeries.stirlingVerticalEGF α β r (k + 1)) * t ^ (k + 1) :=
      Finset.sum_congr rfl fun k _ ↦ by rw [pow_succ']; ring
    rw [hshift, Finset.sum_range_succ', Finset.sum_range_succ _ n]
    have htop0 : PowerSeries.coeff n (PowerSeries.stirlingVerticalEGF α β r (n + 1)) = 0 := by
      rw [PowerSeries.coeff_stirlingVerticalEGF,
        Combinatorics.scaledGeneralizedStirling_eq_zero_of_lt α β r n.lt_succ_self, smul_zero]
    rw [htop0, zero_mul, add_zero, pow_zero, mul_one, PowerSeries.stirlingVerticalEGF_zero,
      add_sub_cancel_left]
  have hunit : IsUnit (1 - PowerSeries.C t * (PowerSeries.degExp α β - 1)) :=
    PowerSeries.isUnit_iff_constantCoeff.mpr (by simp)
  have hts_f : TauCeti.taylorSeries f 0 = St := by
    rw [hg2_ts, ← hSt_eq] at hts_eq
    exact hunit.mul_left_cancel hts_eq
  refine (Complex.hasSum_taylorSeries_on_ball hf_diff (mem_ball_zero_iff.mpr hzR)).congr_fun
    fun n ↦ ?_
  have hcoeff : (n.factorial : ℂ)⁻¹ * iteratedDeriv n f 0 =
      PowerSeries.coeff n (TauCeti.taylorSeries f 0) := by
    rw [hf_an.hasFPowerSeriesAt.coeff_taylorSeries, FormalMultilinearSeries.coeff_ofScalars,
      div_eq_inv_mul]
  rw [sub_zero, smul_eq_mul, smul_eq_mul, mul_left_comm, hcoeff, hts_f, PowerSeries.coeff_mk]
  ring

end Complex

/-! ### Non-vacuity witness -/

namespace Combinatorics

/- Non-vacuity witness on $\mathbb{Q}$ and $\mathbb{Q}\llbracket X \rrbracket$: exhibits concrete
evaluations of `generalizedStirling` and `scaledGeneralizedStirling` at parameters $(1, 2, 1)$
and $(0, 1, 0)$, strict separation between these parameter triples on numbers and formal
generating series, and nontriviality of the ambient rings. -/
example :
    Nontrivial ℚ ∧ Nontrivial (ℚ⟦X⟧)⟦X⟧ ∧
      generalizedStirling (1 : ℚ) 2 1 3 1 = 3 ∧
      scaledGeneralizedStirling (1 : ℚ) 2 1 3 1 = 6 ∧
      generalizedStirling (0 : ℚ) 1 0 3 1 = 1 ∧
      PowerSeries.stirlingVerticalEGF (1 : ℚ) 2 1 1 ≠
        PowerSeries.stirlingVerticalEGF (0 : ℚ) 1 0 1 ∧
      PowerSeries.bivarStirlingEGF (1 : ℚ) 2 1 ≠
        PowerSeries.bivarStirlingEGF (0 : ℚ) 1 0 := by
  have h1 : generalizedStirling (1 : ℚ) 2 1 3 1 = 3 := by
    simp only [generalizedStirling_succ_succ, generalizedStirling_succ_zero,
      generalizedStirling_zero_zero, generalizedStirling_zero_succ]
    norm_num
  have h2 : scaledGeneralizedStirling (1 : ℚ) 2 1 3 1 = 6 := by
    rw [scaledGeneralizedStirling_def, h1]; norm_num
  have h3 : generalizedStirling (0 : ℚ) 1 0 3 1 = 1 := by simp [Nat.stirlingSecond]
  refine ⟨inferInstance, inferInstance, h1, h2, h3, fun heq ↦ ?_, fun heq ↦ ?_⟩
  · have hc := congrArg (PowerSeries.coeff 3) heq
    rw [PowerSeries.coeff_stirlingVerticalEGF, PowerSeries.coeff_stirlingVerticalEGF, h2,
      scaledGeneralizedStirling_def, h3] at hc
    norm_num at hc
  · have hc := congrArg (fun S ↦ PowerSeries.coeff 1 (PowerSeries.coeff 3 S)) heq
    rw [PowerSeries.coeff_coeff_bivarStirlingEGF, PowerSeries.coeff_coeff_bivarStirlingEGF,
      PowerSeries.coeff_stirlingVerticalEGF, PowerSeries.coeff_stirlingVerticalEGF, h2,
      scaledGeneralizedStirling_def, h3] at hc
    norm_num at hc

end Combinatorics
