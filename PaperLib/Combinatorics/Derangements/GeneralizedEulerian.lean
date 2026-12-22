module

public import PaperLib.Combinatorics.Derangements.EulerianSeries
public import PaperLib.Combinatorics.Enumerative.GeneralizedStirling
public import Mathlib.RingTheory.PowerSeries.Substitution

import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Data.Nat.Choose.Vandermonde

/-!
# Three-Parameter Generalized Eulerian Numbers, Worpitzky Basis, and Generating Functions

This module develops the algebraic, finite-difference, formal power-series, and complex-analytic
theory of the three-parameter generalized Eulerian numbers $E_{n,k}(\alpha, \beta; r)$ and their
row polynomials $A_n(X; \alpha, \beta, r) \in R[X]$ over commutative rings, binomial rings,
commutative $\mathbb{Q}$-algebras, and $\mathbb{C}$, under standard Lean axioms.

## Main declarations

- `Combinatorics.generalizedEulerian`, `RingHom.map_generalizedEulerian`,
  `Combinatorics.generalizedEulerian_homogeneity`, `Combinatorics.generalizedEulerian_sub`,
  `Combinatorics.sum_generalizedEulerian`: recurrence definition, boundary/diagonal closed forms,
  functoriality, homogeneity, reflection symmetry, row sums, and `Nat.eulerianNumber` bridges.
- `Combinatorics.generalizedEulerianPoly`, `Combinatorics.generalizedEulerianPoly_succ`,
  `Combinatorics.generalizedEulerian_eq_sum_choose`,
  `PowerSeries.one_sub_X_pow_mul_mk_degenerateDescFactorial`,
  `PowerSeries.generalizedEulerianPoly_mul_invOneSubPow`: row polynomials, differential
  recurrence, alternating summation formula, and Worpitzky formal power series.
- `Combinatorics.degenerateDescFactorial_natCast_add_eq_sum_generalizedEulerian`,
  `Combinatorics.degenerateDescFactorial_add_eq_sum_generalizedEulerian`,
  `Combinatorics.C_mul_degenerateDescPochhammer_eq_sum_generalizedEulerian`,
  `Combinatorics.mul_degenerateDescFactorial_eq_sum_generalizedEulerian`: integer, binomial-ring,
  and unscaled polynomial Worpitzky expansions and coefficient uniqueness theorems.
- `Combinatorics.generalizedEulerian_eq_sum_scaledGeneralizedStirling`,
  `Combinatorics.scaledGeneralizedStirling_eq_sum_generalizedEulerian`: binomial transform duality
  with `Combinatorics.scaledGeneralizedStirling` on numbers and polynomials.
- `Combinatorics.generalizedEulerian_add_alpha`, `Combinatorics.generalizedEulerian_add_beta`,
  `PowerSeries.bivarEulerianEGF`, `PowerSeries.one_sub_mul_bivarEulerianEGF`,
  `PowerSeries.bivarEulerianEGF_eq_rescale_map_subst_bivarStirlingEGF`,
  `PowerSeries.derivative_bivarEulerianEGF`, `Complex.hasSum_bivarEulerian_div_factorial`,
  `Complex.hasSum_bivarEulerian_one_div_factorial`: $r$-shift equations, formal and complex
  bivariate exponential generating functions, and formal PDE.

## References

* Robert S. Maier, *Boson Operator Ordering Identities from Generalized Stirling and Eulerian
  Numbers*, arXiv:2308.10332 (2023) (source licensed under CC BY 4.0).
-/

public section

open Finset Polynomial
open scoped PowerSeries

private lemma sum_range_eq_of_eq_zero {M : Type*} [AddCommMonoid M] (f : ℕ → M) (a b : ℕ)
    (ha : ∀ i, a ≤ i → i < b → f i = 0) (hb : ∀ i, b ≤ i → i < a → f i = 0) :
    ∑ i ∈ Finset.range a, f i = ∑ i ∈ Finset.range b, f i := by
  rcases le_or_gt a b with h | h
  · exact Finset.sum_subset (Finset.range_mono h) fun i hi hnot ↦
      ha i (by simp only [Finset.mem_range, not_lt] at hnot; exact hnot) (Finset.mem_range.mp hi)
  · exact (Finset.sum_subset (Finset.range_mono (Nat.le_of_lt h)) fun i hi hnot ↦
      hb i (by simp only [Finset.mem_range, not_lt] at hnot; exact hnot)
        (Finset.mem_range.mp hi)).symm

/-! ### Core definition, boundaries, functoriality, homogeneity, and symmetry -/

namespace Combinatorics

section Core

variable {R : Type*} [CommRing R]

/-- The three-parameter generalized Eulerian number $E_{n,k}(\alpha, \beta; r)$ in a commutative
ring $R$, defined recursively by its triangular recurrence. -/
def generalizedEulerian (α β r : R) : ℕ → ℕ → R
  | 0, 0 => 1
  | 0, _ + 1 => 0
  | n + 1, 0 => (r - (n : R) * α) * generalizedEulerian α β r n 0
  | n + 1, k + 1 =>
    (-(n : R) * α + ((k + 1 : ℕ) : R) * β + r) * generalizedEulerian α β r n (k + 1) +
      ((α + β) * (n : R) - β * (k : R) + (β - r)) * generalizedEulerian α β r n k

/-- Pattern-matching characterization of `Combinatorics.generalizedEulerian`. -/
theorem generalizedEulerian_def (α β r : R) (n k : ℕ) :
    generalizedEulerian α β r n k =
      match n, k with
      | 0, 0 => 1
      | 0, _ + 1 => 0
      | n + 1, 0 => (r - (n : R) * α) * generalizedEulerian α β r n 0
      | n + 1, k + 1 =>
        (-(n : R) * α + ((k + 1 : ℕ) : R) * β + r) * generalizedEulerian α β r n (k + 1) +
          ((α + β) * (n : R) - β * (k : R) + (β - r)) * generalizedEulerian α β r n k := by
  cases n <;> cases k <;> rfl

/-- Base apex value $E_{0,0}(\alpha, \beta; r) = 1$. -/
@[grind =] theorem generalizedEulerian_zero_zero (α β r : R) :
    generalizedEulerian α β r 0 0 = 1 := by rfl

/-- Row-zero vanishing $E_{0,k+1}(\alpha, \beta; r) = 0$. -/
@[simp, grind =] theorem generalizedEulerian_zero_succ (α β r : R) (k : ℕ) :
    generalizedEulerian α β r 0 (k + 1) = 0 := by rfl

/-- Left-column recurrence $E_{n+1,0}(\alpha, \beta; r) = (r - n\alpha) E_{n,0}(\alpha, \beta; r)$.
-/
theorem generalizedEulerian_succ_zero (α β r : R) (n : ℕ) :
    generalizedEulerian α β r (n + 1) 0 =
      (r - (n : R) * α) * generalizedEulerian α β r n 0 := by rfl

/-- Left-column closed form $E_{n,0}(\alpha, \beta; r) = (r)_{n,\alpha}$. -/
@[simp, grind =] theorem generalizedEulerian_zero_right (α β r : R) (n : ℕ) :
    generalizedEulerian α β r n 0 = degenerateDescFactorial α r n := by
  induction n with
  | zero => rw [generalizedEulerian_zero_zero, degenerateDescFactorial_zero]
  | succ n ih => rw [generalizedEulerian_succ_zero, ih, degenerateDescFactorial_succ, mul_comm]

/-- Triangular recurrence for `Combinatorics.generalizedEulerian`. -/
theorem generalizedEulerian_succ_succ (α β r : R) (n k : ℕ) :
    generalizedEulerian α β r (n + 1) (k + 1) =
      (-(n : R) * α + ((k + 1 : ℕ) : R) * β + r) * generalizedEulerian α β r n (k + 1) +
        ((α + β) * (n : R) - β * (k : R) + (β - r)) * generalizedEulerian α β r n k := by rfl

/-- Generalized Eulerian numbers vanish strictly above the main diagonal ($n < k$). -/
theorem generalizedEulerian_eq_zero_of_lt (α β r : R) {n k : ℕ} (h : n < k) :
    generalizedEulerian α β r n k = 0 := by
  induction n generalizing k with
  | zero => obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_lt h; simp
  | succ n ih =>
    cases k with
    | zero => omega
    | succ k =>
      rw [generalizedEulerian_succ_succ, ih (Nat.lt_of_succ_lt h), ih (Nat.lt_of_succ_lt_succ h)]
      ring

/-- Main-diagonal closed form $E_{n,n}(\alpha, \beta; r) = (\beta - r)_{n, -\alpha}$. -/
@[simp, grind =] theorem generalizedEulerian_self (α β r : R) (n : ℕ) :
    generalizedEulerian α β r n n = degenerateDescFactorial (-α) (β - r) n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [generalizedEulerian_succ_succ, generalizedEulerian_eq_zero_of_lt α β r n.lt_succ_self, ih,
      degenerateDescFactorial_succ]; ring

end Core
end Combinatorics

namespace RingHom
open Combinatorics

/-- Ring homomorphisms preserve three-parameter generalized Eulerian numbers. -/
theorem map_generalizedEulerian {A B : Type*} [CommRing A] [CommRing B] (f : A →+* B)
    (α β r : A) (n k : ℕ) :
    f (generalizedEulerian α β r n k) = generalizedEulerian (f α) (f β) (f r) n k := by
  induction n generalizing k with
  | zero => cases k <;> simp
  | succ n ih =>
    cases k with
    | zero => simp only [generalizedEulerian_succ_zero, map_mul, map_sub, map_natCast, ih 0]
    | succ k =>
      simp only [generalizedEulerian_succ_succ, map_add, map_sub, map_mul, map_neg, map_natCast,
        ih (k + 1), ih k]

end RingHom

namespace Combinatorics

section SymmetriesAndSpecializations

variable {R : Type*} [CommRing R]

private lemma generalizedEulerian_eq_of_rec (α β r : R) (f : ℕ → ℕ → R)
    (h00 : f 0 0 = 1) (h0s : ∀ k, f 0 (k + 1) = 0)
    (hs0 : ∀ n, f (n + 1) 0 = (r - (n : R) * α) * f n 0)
    (hss : ∀ n k, f (n + 1) (k + 1) =
      (-(n : R) * α + ((k + 1 : ℕ) : R) * β + r) * f n (k + 1) +
        ((α + β) * (n : R) - β * (k : R) + (β - r)) * f n k) :
    ∀ n k, generalizedEulerian α β r n k = f n k
  | 0, 0 => h00.symm
  | 0, k + 1 => (h0s k).symm
  | n + 1, 0 => by
    rw [generalizedEulerian_succ_zero, generalizedEulerian_eq_of_rec α β r f h00 h0s hs0 hss n 0,
      hs0]
  | n + 1, k + 1 => by
    rw [generalizedEulerian_succ_succ,
      generalizedEulerian_eq_of_rec α β r f h00 h0s hs0 hss n (k + 1),
      generalizedEulerian_eq_of_rec α β r f h00 h0s hs0 hss n k, hss]

/-- Homogeneity scaling $E_{n,k}(\lambda\alpha, \lambda\beta; \lambda r) = \lambda^n
E_{n,k}(\alpha, \beta; r)$ for all $n, k \in \mathbb{N}$. -/
theorem generalizedEulerian_homogeneity (lam α β r : R) (n k : ℕ) :
    generalizedEulerian (lam * α) (lam * β) (lam * r) n k =
      lam ^ n * generalizedEulerian α β r n k := by
  induction n generalizing k with
  | zero => cases k <;> simp
  | succ n ih =>
    cases k with
    | zero =>
      rw [generalizedEulerian_succ_zero, generalizedEulerian_succ_zero, ih 0, pow_succ]; ring
    | succ k =>
      rw [generalizedEulerian_succ_succ, generalizedEulerian_succ_succ, ih (k + 1), ih k, pow_succ]
      ring

/-- Reflection symmetry $E_{n, n-k}(\alpha, \beta; r) = E_{n, k}(-\alpha, \beta; \beta - r)$ for
$k \le n$. -/
theorem generalizedEulerian_sub {n k : ℕ} (hk : k ≤ n) (α β r : R) :
    generalizedEulerian α β r n (n - k) = generalizedEulerian (-α) β (β - r) n k := by
  induction n generalizing k with
  | zero => obtain rfl : k = 0 := Nat.eq_zero_of_le_zero hk; simp
  | succ n ih =>
    cases k with
    | zero => simp
    | succ j =>
      rcases eq_or_lt_of_le (Nat.le_of_succ_le_succ hk) with rfl | hjlt
      · simp
      · have hj0 : j ≤ n := Nat.le_of_lt hjlt
        rw [show n + 1 - (j + 1) = (n - (j + 1)) + 1 by omega, generalizedEulerian_succ_succ,
          generalizedEulerian_succ_succ, show (n - (j + 1)) + 1 = n - j by omega,
          ih hj0, ih hjlt, Nat.cast_sub hj0, Nat.cast_sub hjlt]; ring

/-- Row-sum identity $\sum_{k=0}^{n} E_{n,k}(\alpha, \beta; r) = \beta^n n!$, independent of
$\alpha$ and $r$. -/
theorem sum_generalizedEulerian (α β r : R) (n : ℕ) :
    ∑ k ∈ Finset.range (n + 1), generalizedEulerian α β r n k = β ^ n * (n.factorial : R) := by
  induction n with
  | zero => simp
  | succ n ih =>
    let a (k : ℕ) : R := (-(n : R) * α + (k : R) * β + r) * generalizedEulerian α β r n k
    let b (k : ℕ) : R := ((α + β) * (n : R) - β * (k : R) + (β - r)) * generalizedEulerian α β r n k
    rw [Finset.sum_range_succ' _ (n + 1), generalizedEulerian_succ_zero]
    simp_rw [generalizedEulerian_succ_succ, Finset.sum_add_distrib]
    change (∑ k ∈ Finset.range (n + 1), a (k + 1) + ∑ k ∈ Finset.range (n + 1), b k) + _ = _
    rw [Finset.sum_range_succ (fun k ↦ a (k + 1)) n,
      show a (n + 1) = 0 by dsimp [a]; rw [generalizedEulerian_eq_zero_of_lt α β r n.lt_succ_self,
        mul_zero],
      add_zero, add_right_comm]
    have hfirst : ∑ k ∈ Finset.range n, a (k + 1) +
        (r - (n : R) * α) * generalizedEulerian α β r n 0 = ∑ k ∈ Finset.range (n + 1), a k := by
      rw [Finset.sum_range_succ' a n]; dsimp [a]; simp; ring
    have hcomb : ∑ k ∈ Finset.range (n + 1), (a k + b k) =
        (β * ((n + 1 : ℕ) : R)) * ∑ k ∈ Finset.range (n + 1), generalizedEulerian α β r n k := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun k _ ↦ by dsimp [a, b]; push_cast; ring
    rw [hfirst, ← Finset.sum_add_distrib, hcomb, ih, pow_succ, Nat.factorial_succ]; push_cast; ring

/-- Specialization at $\beta = 0$: $E_{n,k}(\alpha, 0; r) = (-1)^k \binom{n}{k} (r)_{n,\alpha}$. -/
@[simp, grind =] theorem generalizedEulerian_zero_snd (α r : R) (n k : ℕ) :
    generalizedEulerian α (0 : R) r n k =
      (-1 : R) ^ k * (n.choose k : R) * degenerateDescFactorial α r n := by
  refine generalizedEulerian_eq_of_rec α 0 r
    (fun m j ↦ (-1 : R) ^ j * (m.choose j : R) * degenerateDescFactorial α r m)
    (by simp) (fun _ ↦ by simp) (fun m ↦ by simp [degenerateDescFactorial_succ, mul_comm])
    (fun m j ↦ ?_) n k
  rw [Nat.choose_succ_succ, Nat.cast_add, degenerateDescFactorial_succ, pow_succ]; ring

/-- Classical Hirzebruch Eulerian specialization $E_{n,k}(0, 1; 1) = E(n, k)$. -/
theorem generalizedEulerian_zero_one_one (n k : ℕ) :
    generalizedEulerian (0 : R) 1 1 n k = (n.eulerianNumber k : R) := by
  refine generalizedEulerian_eq_of_rec (0 : R) 1 1 (fun m j ↦ (m.eulerianNumber j : R))
    (by simp) (fun _ ↦ by simp) (fun _ ↦ by simp) (fun m j ↦ ?_) n k
  cases m with
  | zero => cases j <;> simp [Nat.eulerianNumber_succ_succ]
  | succ m =>
    rw [Nat.eulerianNumber_succ_succ, Nat.cast_add, Nat.cast_mul, Nat.cast_mul]
    rcases le_or_gt j (m + 1) with hle | hgt
    · rw [Nat.cast_sub hle]; push_cast; ring
    · rw [Nat.eulerianNumber_eq_zero_of_le (Nat.succ_pos m) (Nat.le_of_lt hgt),
        Nat.eulerianNumber_eq_zero_of_le (Nat.succ_pos m) (by omega)]; simp

/-- Classical shifted Eulerian specialization at $(\alpha, \beta, r) = (0, 1, 0)$, column $k = 0$:
$E_{n,0}(0, 1; 0) = \mathbf{1}_{n=0}$. -/
theorem generalizedEulerian_zero_one_zero_zero (n : ℕ) :
    generalizedEulerian (0 : R) 1 0 n 0 = if n = 0 then 1 else 0 := by cases n <;> simp

/-- Classical shifted Eulerian specialization at $(\alpha, \beta, r) = (0, 1, 0)$, column $k + 1$:
for $1 \le n$, $E_{n, k+1}(0, 1; 0) = E(n, k)$. -/
theorem generalizedEulerian_zero_one_zero_succ {n : ℕ} (hn : 1 ≤ n) (k : ℕ) :
    generalizedEulerian (0 : R) 1 0 n (k + 1) = (n.eulerianNumber k : R) := by
  rcases lt_or_ge k n with hlt | hge
  · rw [← show n - (n - 1 - k) = k + 1 by omega, generalizedEulerian_sub (by omega) (0 : R) 1 0,
      neg_zero, sub_zero, generalizedEulerian_zero_one_one, Nat.eulerianNumber_sub hn hlt]
  · rw [generalizedEulerian_eq_zero_of_lt (0 : R) 1 0 (by omega),
      Nat.eulerianNumber_eq_zero_of_le hn hge, Nat.cast_zero]

end SymmetriesAndSpecializations

/-! ### Row polynomials, differential recurrence, alternating sum, and Worpitzky series -/

section RowPolyAndSum

variable {R : Type*} [CommRing R]

/-- The $n$-th generalized Eulerian row polynomial
$A_n(X; \alpha, \beta, r) = \sum_{k=0}^{n} E_{n,k}(\alpha, \beta; r) X^k \in R[X]$. -/
noncomputable def generalizedEulerianPoly (α β r : R) (n : ℕ) : R[X] :=
  ∑ k ∈ Finset.range (n + 1), C (generalizedEulerian α β r n k) * X ^ k

/-- Unfolding identity for `Combinatorics.generalizedEulerianPoly`. -/
theorem generalizedEulerianPoly_def (α β r : R) (n : ℕ) :
    generalizedEulerianPoly α β r n =
      ∑ k ∈ Finset.range (n + 1), C (generalizedEulerian α β r n k) * X ^ k := by rfl

/-- Coefficient extraction `[X^k] A_n(X; α, β, r) = E_{n,k}(α, β; r)` for all $n, k \in \mathbb{N}$.
-/
@[simp, grind =] theorem coeff_generalizedEulerianPoly (α β r : R) (n k : ℕ) :
    (generalizedEulerianPoly α β r n).coeff k = generalizedEulerian α β r n k := by
  rw [generalizedEulerianPoly_def, Polynomial.finsetSum_coeff]
  simp_rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, mul_ite, mul_one, mul_zero]
  rw [Finset.sum_ite_eq]; split_ifs with hlt
  · rfl
  · simp only [Finset.mem_range, not_lt] at hlt
    exact (generalizedEulerian_eq_zero_of_lt α β r hlt).symm

/-- Row-zero polynomial $A_0(X; \alpha, \beta, r) = 1$. -/
@[simp] theorem generalizedEulerianPoly_zero (α β r : R) :
    generalizedEulerianPoly α β r 0 = 1 := by simp [generalizedEulerianPoly_def]

/-- Degree bound $\deg A_n(X; \alpha, \beta, r) \le n$. -/
theorem natDegree_generalizedEulerianPoly_le (α β r : R) (n : ℕ) :
    (generalizedEulerianPoly α β r n).natDegree ≤ n := by
  rw [Polynomial.natDegree_le_iff_coeff_eq_zero]; intro k hk
  rw [coeff_generalizedEulerianPoly, generalizedEulerian_eq_zero_of_lt α β r hk]

/-- Evaluation at $X = 0$: $A_n(0; \alpha, \beta, r) = (r)_{n,\alpha}$. -/
@[simp] theorem eval_zero_generalizedEulerianPoly (α β r : R) (n : ℕ) :
    (generalizedEulerianPoly α β r n).eval 0 = degenerateDescFactorial α r n := by
  rw [← Polynomial.coeff_zero_eq_eval_zero, coeff_generalizedEulerianPoly,
    generalizedEulerian_zero_right]

/-- Evaluation at $X = 1$: $A_n(1; \alpha, \beta, r) = \beta^n n!$. -/
@[simp] theorem eval_one_generalizedEulerianPoly (α β r : R) (n : ℕ) :
    (generalizedEulerianPoly α β r n).eval 1 = β ^ n * (n.factorial : R) := by
  rw [generalizedEulerianPoly_def, Polynomial.eval_finsetSum]; simp [sum_generalizedEulerian]

/-- Base-change naturality of `Combinatorics.generalizedEulerianPoly` under ring homomorphisms. -/
theorem map_generalizedEulerianPoly {S : Type*} [CommRing S] (f : R →+* S) (α β r : R) (n : ℕ) :
    (generalizedEulerianPoly α β r n).map f = generalizedEulerianPoly (f α) (f β) (f r) n := by
  ext k; rw [Polynomial.coeff_map, coeff_generalizedEulerianPoly, coeff_generalizedEulerianPoly,
    f.map_generalizedEulerian]

/-- Differential-recurrence relation for generalized Eulerian row polynomials in $R[X]$. -/
theorem generalizedEulerianPoly_succ (α β r : R) (n : ℕ) :
    generalizedEulerianPoly α β r (n + 1) =
      (C (r - (n : R) * α) + C ((α + β) * (n : R) + β - r) * X) *
          generalizedEulerianPoly α β r n +
        C β * X * (1 - X) * Polynomial.derivative (generalizedEulerianPoly α β r n) := by
  ext k
  let P := generalizedEulerianPoly α β r n
  have hXd (p : R[X]) (m : ℕ) : (X * Polynomial.derivative p).coeff m = (m : R) * p.coeff m := by
    cases m with
    | zero => simp
    | succ m => rw [Polynomial.coeff_X_mul, Polynomial.coeff_derivative]; push_cast; ring
  have hsplit : (C (r - (n : R) * α) + C ((α + β) * (n : R) + β - r) * X) * P +
      C β * X * (1 - X) * Polynomial.derivative P =
      C (r - (n : R) * α) * P + C ((α + β) * (n : R) + β - r) * (X * P) +
        C β * (X * Polynomial.derivative P) - C β * (X * (X * Polynomial.derivative P)) := by ring
  rw [coeff_generalizedEulerianPoly, hsplit, Polynomial.coeff_sub, Polynomial.coeff_add,
    Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_C_mul, Polynomial.coeff_C_mul,
    Polynomial.coeff_C_mul, hXd]
  dsimp only [P]; rw [coeff_generalizedEulerianPoly]
  cases k with
  | zero => simp [degenerateDescFactorial_succ, mul_comm]
  | succ k =>
    rw [Polynomial.coeff_X_mul, Polynomial.coeff_X_mul, hXd, coeff_generalizedEulerianPoly,
      generalizedEulerian_succ_succ]; ring

/-- Bridge to `Polynomial.hirzebruchEulerianPoly` at $(\alpha, \beta, r) = (0, 1, 1)$ for $1 \le n$.
-/
theorem generalizedEulerianPoly_zero_one_one {n : ℕ} (hn : 1 ≤ n) :
    generalizedEulerianPoly (0 : R) 1 1 n = Polynomial.hirzebruchEulerianPoly R n := by
  ext k; rw [coeff_generalizedEulerianPoly, Polynomial.coeff_hirzebruchEulerianPoly_of_pos R hn,
    generalizedEulerian_zero_one_one]

/-- Bridge to `X * Polynomial.hirzebruchEulerianPoly` at $(\alpha, \beta, r) = (0, 1, 0)$ for
$1 \le n$. -/
theorem generalizedEulerianPoly_zero_one_zero {n : ℕ} (hn : 1 ≤ n) :
    generalizedEulerianPoly (0 : R) 1 0 n = X * Polynomial.hirzebruchEulerianPoly R n := by
  ext k; cases k with
  | zero =>
    rw [coeff_generalizedEulerianPoly, generalizedEulerian_zero_one_zero_zero,
      ite_eq_right_iff.mpr (by omega), Polynomial.coeff_X_mul_zero]
  | succ k =>
    rw [coeff_generalizedEulerianPoly, generalizedEulerian_zero_one_zero_succ hn,
      Polynomial.coeff_X_mul, Polynomial.coeff_hirzebruchEulerianPoly_of_pos R hn]

private lemma cast_succ_mul_choose_eq (m p : ℕ) :
    (((p + 1 : ℕ) : R) * (m.choose (p + 1) : R)) = ((m : R) - (p : R)) * (m.choose p : R) := by
  rcases le_or_gt p m with hle | hgt
  · have hc2 := congrArg (Nat.cast : ℕ → R) (Nat.choose_succ_right_eq m p)
    rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_sub hle] at hc2; linear_combination hc2
  · rw [Nat.choose_eq_zero_of_lt hgt, Nat.choose_eq_zero_of_lt (by omega)]; simp

/-- Explicit alternating-binomial summation formula for generalized Eulerian numbers over any
commutative ring $R$, valid unconditionally for all $n, k \in \mathbb{N}$:
$E_{n,k}(\alpha, \beta; r) = \sum_{x=0}^{k} (-1)^{k-x} \binom{n+1}{k-x} (\beta x + r)_{n,\alpha}$.
-/
theorem generalizedEulerian_eq_sum_choose (α β r : R) (n k : ℕ) :
    generalizedEulerian α β r n k =
      ∑ x ∈ Finset.range (k + 1),
        (-1 : R) ^ (k - x) * ((n + 1).choose (k - x) : R) *
          degenerateDescFactorial α (β * (x : R) + r) n := by
  refine generalizedEulerian_eq_of_rec α β r
    (fun m j ↦ ∑ x ∈ Finset.range (j + 1),
      (-1 : R) ^ (j - x) * ((m + 1).choose (j - x) : R) *
        degenerateDescFactorial α (β * (x : R) + r) m)
    (by simp) (fun k ↦ ?_) (fun m ↦ by simp [degenerateDescFactorial_succ, mul_comm])
    (fun m j ↦ ?_) n k
  · simp_rw [degenerateDescFactorial_zero, mul_one]
    rw [Finset.sum_range_succ _ (k + 1), tsub_self, pow_zero, Nat.choose_zero_right, Nat.cast_one,
      mul_one, Finset.sum_range_succ _ k, show k + 1 - k = 1 by omega, pow_one,
      Nat.choose_one_right, Nat.cast_one, mul_one, Finset.sum_eq_zero fun x hx ↦ by
        rw [Nat.choose_eq_zero_of_lt (by rw [Finset.mem_range] at hx; omega), Nat.cast_zero,
          mul_zero]]; ring
  · rw [Finset.sum_range_succ _ (j + 1), Finset.sum_range_succ _ (j + 1)]
    simp only [tsub_self, pow_zero, Nat.choose_zero_right, Nat.cast_one, one_mul]
    have htop : (-(m : R) * α + ((j + 1 : ℕ) : R) * β + r) *
        degenerateDescFactorial α (β * ((j + 1 : ℕ) : R) + r) m =
        degenerateDescFactorial α (β * ((j + 1 : ℕ) : R) + r) (m + 1) := by
      rw [degenerateDescFactorial_succ]; ring
    rw [mul_add, htop, add_right_comm _ (degenerateDescFactorial α (β * ((j + 1 : ℕ) : R) + r)
      (m + 1)), Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    congr 1; refine Finset.sum_congr rfl fun x hx ↦ ?_
    have hxj : x ≤ j := Nat.lt_succ_iff.mp (Finset.mem_range.mp hx)
    set p : ℕ := j - x
    have hxp : (j : R) = (x : R) + (p : R) := by
      rw [← Nat.cast_add]; exact congrArg Nat.cast (by omega)
    rw [show j + 1 - x = p + 1 by omega, pow_succ (-1 : R) p, degenerateDescFactorial_succ,
      Nat.choose_succ_succ (m + 1) p, Nat.cast_add]
    have habs := cast_succ_mul_choose_eq (R := R) (m + 1) p
    push_cast at habs ⊢; rw [hxp]
    linear_combination (-1 : R) ^ p * β * degenerateDescFactorial α (β * (x : R) + r) m * habs

end RowPolyAndSum
end Combinatorics

namespace PowerSeries
section WorpitzkySeries

variable {R : Type*} [CommRing R]

private lemma coeff_one_sub_X_pow_eq (m i : ℕ) :
    coeff i ((1 - PowerSeries.X : R⟦X⟧) ^ m) = (-1 : R) ^ i * (m.choose i : R) := by
  have hcoe : (1 - PowerSeries.X : R⟦X⟧) ^ m = (((1 - Polynomial.X : R[X]) ^ m : R[X]) : R⟦X⟧) := by
    simp
  have hbin : (1 - Polynomial.X : R[X]) ^ m = ∑ j ∈ Finset.range (m + 1),
      Polynomial.C ((-1 : R) ^ j * (m.choose j : R)) * Polynomial.X ^ j := by
    rw [sub_eq_add_neg, add_comm, add_pow]; refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [one_pow, mul_one, neg_eq_neg_one_mul, mul_pow, ← Polynomial.C_eq_natCast, ← Polynomial.C_1,
      ← Polynomial.C_neg, ← Polynomial.C_pow, Polynomial.C_mul]; ring
  rw [hcoe, Polynomial.coeff_coe, hbin, Polynomial.finsetSum_coeff]
  simp_rw [Polynomial.coeff_C_mul_X_pow]; rw [Finset.sum_ite_eq]; split_ifs with hlt
  · rfl
  · simp only [Finset.mem_range, not_lt] at hlt
    rw [Nat.choose_eq_zero_of_lt hlt, Nat.cast_zero, mul_zero]

/-- Generalized Worpitzky formal power-series identity over any commutative ring $R$:
$(1 - X)^{n + 1} \sum_{j = 0}^{\infty} (\beta j + r)_{n,\alpha} X^j = A_n(X; \alpha, \beta, r)$. -/
theorem one_sub_X_pow_mul_mk_degenerateDescFactorial (α β r : R) (n : ℕ) :
    (1 - PowerSeries.X) ^ (n + 1) *
        PowerSeries.mk (fun j : ℕ ↦ degenerateDescFactorial α (β * (j : R) + r) n) =
      (Combinatorics.generalizedEulerianPoly α β r n : R⟦X⟧) := by
  ext k
  rw [Polynomial.coeff_coe, Combinatorics.coeff_generalizedEulerianPoly,
    Combinatorics.generalizedEulerian_eq_sum_choose, coeff_mul, ← Finset.Nat.sum_antidiagonal_swap]
  dsimp only [Prod.fst_swap, Prod.snd_swap]
  rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun x y ↦
    coeff y ((1 - PowerSeries.X : R⟦X⟧) ^ (n + 1)) *
      coeff x (PowerSeries.mk fun j : ℕ ↦ degenerateDescFactorial α (β * (j : R) + r) n))]
  exact Finset.sum_congr rfl fun x _ ↦ by rw [coeff_one_sub_X_pow_eq, coeff_mk, mul_assoc]

/-- Inverse-factor Worpitzky formal power-series identity in $R\llbracket X \rrbracket$:
$A_n(X; \alpha, \beta, r) (1 - X)^{-(n + 1)} = \sum_{j = 0}^{\infty} (\beta j + r)_{n,\alpha} X^j$.
-/
theorem generalizedEulerianPoly_mul_invOneSubPow (α β r : R) (n : ℕ) :
    (Combinatorics.generalizedEulerianPoly α β r n : R⟦X⟧) *
        (PowerSeries.invOneSubPow R (n + 1) : R⟦X⟧) =
      PowerSeries.mk (fun j : ℕ ↦ degenerateDescFactorial α (β * (j : R) + r) n) := by
  let F : R⟦X⟧ := PowerSeries.mk (fun j : ℕ ↦ degenerateDescFactorial α (β * (j : R) + r) n)
  rw [← one_sub_X_pow_mul_mk_degenerateDescFactorial α β r n]
  calc (1 - PowerSeries.X) ^ (n + 1) * F * (PowerSeries.invOneSubPow R (n + 1) : R⟦X⟧)
    _ = F * ((PowerSeries.invOneSubPow R (n + 1) : R⟦X⟧) * (1 - PowerSeries.X) ^ (n + 1)) := by ring
    _ = F := by
      rw [invOneSubPow_val_succ_eq_mk_add_choose, mk_add_choose_mul_one_sub_pow_eq_one, mul_one]

end WorpitzkySeries
end PowerSeries

/-! ### Generalized Worpitzky expansions, uniqueness, and Stirling binomial duality -/

namespace Combinatorics
section WorpitzkyAndDuality

variable {R : Type*} [CommRing R]

/-- Nonnegative-integer generalized Worpitzky identity over any commutative ring $R$:
$(\beta m + r)_{n,\alpha} = \sum_{k=0}^{n} E_{n,k}(\alpha, \beta; r) \binom{m + n - k}{n}$. -/
theorem degenerateDescFactorial_natCast_add_eq_sum_generalizedEulerian (α β r : R) (m n : ℕ) :
    degenerateDescFactorial α (β * (m : R) + r) n =
      ∑ k ∈ Finset.range (n + 1),
        generalizedEulerian α β r n k * ((m + (n - k)).choose n : R) := by
  have h := congrArg (PowerSeries.coeff m)
    (PowerSeries.generalizedEulerianPoly_mul_invOneSubPow α β r n).symm
  rw [PowerSeries.coeff_mk, PowerSeries.invOneSubPow_val_succ_eq_mk_add_choose,
    PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun k j ↦
      PowerSeries.coeff k (generalizedEulerianPoly α β r n : R⟦X⟧) *
        PowerSeries.coeff j (PowerSeries.mk fun j ↦ ((n + j).choose n : R)))] at h
  simp_rw [Polynomial.coeff_coe, coeff_generalizedEulerianPoly, PowerSeries.coeff_mk] at h
  rw [h]; trans ∑ k ∈ Finset.range (m + 1),
      generalizedEulerian α β r n k * ((m + (n - k)).choose n : R)
  · refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hkm : k ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    rcases le_or_gt k n with hkn | hnk
    · rw [show n + (m - k) = m + (n - k) by omega]
    · rw [generalizedEulerian_eq_zero_of_lt α β r hnk, zero_mul, zero_mul]
  · exact sum_range_eq_of_eq_zero _ (m + 1) (n + 1)
      (fun k hmk hkn ↦ by rw [Nat.choose_eq_zero_of_lt (by omega), Nat.cast_zero, mul_zero])
      (fun k hnk _ ↦ by rw [generalizedEulerian_eq_zero_of_lt α β r hnk, zero_mul])

private lemma sum_neg_one_pow_choose_mul_shifted_choose {n j k : ℕ} (hj : j ≤ n) :
    ∑ x ∈ Finset.range (k + 1),
        (-1 : R) ^ (k - x) * ((n + 1).choose (k - x) : R) * ((x + (n - j)).choose n : R) =
      if k = j then 1 else 0 := by
  let S : R⟦X⟧ := PowerSeries.mk fun x ↦ ((x + (n - j)).choose n : R)
  let I : R⟦X⟧ := PowerSeries.invOneSubPow R (n + 1)
  have hS : S = (PowerSeries.X : R⟦X⟧) ^ j * I := by
    rw [show I = _ from PowerSeries.invOneSubPow_val_succ_eq_mk_add_choose R n]; ext x
    rw [PowerSeries.coeff_mk, PowerSeries.coeff_X_pow_mul']; split_ifs with hxj
    · rw [PowerSeries.coeff_mk, show n + (x - j) = x + (n - j) by omega]
    · rw [Nat.choose_eq_zero_of_lt (by omega), Nat.cast_zero]
  have hprod : (1 - PowerSeries.X : R⟦X⟧) ^ (n + 1) * S = (PowerSeries.X : R⟦X⟧) ^ j := by
    rw [hS]; calc (1 - PowerSeries.X : R⟦X⟧) ^ (n + 1) * ((PowerSeries.X : R⟦X⟧) ^ j * I)
      _ = (PowerSeries.X : R⟦X⟧) ^ j * (I * (1 - PowerSeries.X) ^ (n + 1)) := by ring
      _ = (PowerSeries.X : R⟦X⟧) ^ j := by
        rw [show I = _ from PowerSeries.invOneSubPow_val_succ_eq_mk_add_choose R n,
          PowerSeries.mk_add_choose_mul_one_sub_pow_eq_one, mul_one]
  have hcoeff := congrArg (PowerSeries.coeff k) hprod
  rw [PowerSeries.coeff_X_pow, PowerSeries.coeff_mul, ← Finset.Nat.sum_antidiagonal_swap] at hcoeff
  dsimp only [Prod.fst_swap, Prod.snd_swap] at hcoeff
  rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun x y ↦
    PowerSeries.coeff y ((1 - PowerSeries.X : R⟦X⟧) ^ (n + 1)) * PowerSeries.coeff x S)] at hcoeff
  rw [← hcoeff]; exact Finset.sum_congr rfl fun x _ ↦ by
    rw [PowerSeries.coeff_one_sub_X_pow_eq, PowerSeries.coeff_mk, mul_assoc]

/-- Uniqueness of generalized Eulerian coefficients in the integer Worpitzky expansion. -/
theorem eq_generalizedEulerian_of_natCast_worpitzky (α β r : R) (n : ℕ) (c : ℕ → R)
    (h : ∀ m ≤ n, degenerateDescFactorial α (β * (m : R) + r) n =
      ∑ j ∈ Finset.range (n + 1), c j * ((m + (n - j)).choose n : R)) :
    ∀ k ≤ n, c k = generalizedEulerian α β r n k := by
  intro k hk; symm; rw [generalizedEulerian_eq_sum_choose]
  trans ∑ x ∈ Finset.range (k + 1), (-1 : R) ^ (k - x) * ((n + 1).choose (k - x) : R) *
      ∑ j ∈ Finset.range (n + 1), c j * ((x + (n - j)).choose n : R)
  · exact Finset.sum_congr rfl fun x hx ↦ by
      rw [h x (le_trans (Nat.lt_succ_iff.mp (Finset.mem_range.mp hx)) hk)]
  simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
  trans ∑ j ∈ Finset.range (n + 1), c j * (if k = j then 1 else 0)
  · refine Finset.sum_congr rfl fun j hj ↦ ?_
    rw [← sum_neg_one_pow_choose_mul_shifted_choose (R := R)
      (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)), Finset.mul_sum]
    exact Finset.sum_congr rfl fun x _ ↦ by ring
  · simp_rw [mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_range]
    exact ite_eq_left_iff.mpr fun hnot ↦ absurd (Nat.lt_succ_of_le hk) hnot

private lemma sum_neg_one_pow_choose_mul_choose_le {n j : ℕ} (hj : j ≤ n) (k : ℕ) :
    ∑ x ∈ Finset.range (k + 1),
        (-1 : R) ^ (k - x) * ((n + 1).choose (k - x) : R) * (x.choose j : R) =
      if j ≤ k then (-1 : R) ^ (k - j) * ((n - j).choose (k - j) : R) else 0 := by
  let T : R⟦X⟧ := PowerSeries.mk fun x ↦ (x.choose j : R)
  let I : R⟦X⟧ := PowerSeries.invOneSubPow R (j + 1)
  have hT : T = (PowerSeries.X : R⟦X⟧) ^ j * I := by
    rw [show I = _ from PowerSeries.invOneSubPow_val_succ_eq_mk_add_choose R j]; ext x
    rw [PowerSeries.coeff_mk, PowerSeries.coeff_X_pow_mul']; split_ifs with hxj
    · rw [PowerSeries.coeff_mk, show j + (x - j) = x by omega]
    · rw [Nat.choose_eq_zero_of_lt (by omega), Nat.cast_zero]
  have hprod : (1 - PowerSeries.X : R⟦X⟧) ^ (n + 1) * T =
      (PowerSeries.X : R⟦X⟧) ^ j * (1 - PowerSeries.X : R⟦X⟧) ^ (n - j) := by
    rw [hT, show n + 1 = (n - j) + (j + 1) by omega, pow_add]
    calc (1 - PowerSeries.X : R⟦X⟧) ^ (n - j) * (1 - PowerSeries.X) ^ (j + 1) *
          ((PowerSeries.X : R⟦X⟧) ^ j * I)
      _ = (PowerSeries.X : R⟦X⟧) ^ j * (1 - PowerSeries.X) ^ (n - j) *
            (I * (1 - PowerSeries.X) ^ (j + 1)) := by ring
      _ = (PowerSeries.X : R⟦X⟧) ^ j * (1 - PowerSeries.X) ^ (n - j) := by
        rw [show I = _ from PowerSeries.invOneSubPow_val_succ_eq_mk_add_choose R j,
          PowerSeries.mk_add_choose_mul_one_sub_pow_eq_one, mul_one]
  have hcoeff := congrArg (PowerSeries.coeff k) hprod
  rw [PowerSeries.coeff_X_pow_mul', PowerSeries.coeff_mul,
    ← Finset.Nat.sum_antidiagonal_swap] at hcoeff
  dsimp only [Prod.fst_swap, Prod.snd_swap] at hcoeff
  rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun x y ↦
    PowerSeries.coeff y ((1 - PowerSeries.X : R⟦X⟧) ^ (n + 1)) * PowerSeries.coeff x T)] at hcoeff
  have hrhs : (if j ≤ k then PowerSeries.coeff (k - j) ((1 - PowerSeries.X : R⟦X⟧) ^ (n - j))
      else 0) = if j ≤ k then (-1 : R) ^ (k - j) * ((n - j).choose (k - j) : R) else 0 := by
    split_ifs <;> simp [PowerSeries.coeff_one_sub_X_pow_eq]
  rw [← hrhs, ← hcoeff]; exact Finset.sum_congr rfl fun x _ ↦ by
    rw [PowerSeries.coeff_one_sub_X_pow_eq, PowerSeries.coeff_mk, mul_assoc]

private lemma generalizedEulerian_eq_sum_scaledGeneralizedStirling_choose (α β r : R) (n k : ℕ) :
    generalizedEulerian α β r n k = ∑ j ∈ Finset.range (k + 1),
      (-1 : R) ^ (k - j) * ((n - j).choose (k - j) : R) * scaledGeneralizedStirling α β r n j := by
  rw [generalizedEulerian_eq_sum_choose]
  simp_rw [degenerateDescFactorial_natCast_add_eq_sum_scaledGeneralizedStirling, Finset.mul_sum]
  rw [Finset.sum_comm]
  let g (j : ℕ) : R := if j ≤ k then
      (-1 : R) ^ (k - j) * ((n - j).choose (k - j) : R) * scaledGeneralizedStirling α β r n j
    else 0
  trans ∑ j ∈ Finset.range (n + 1), g j
  · refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hch := congrArg (· * scaledGeneralizedStirling α β r n j)
      (sum_neg_one_pow_choose_mul_choose_le (R := R)
        (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)) k)
    rw [Finset.sum_mul] at hch; dsimp only [g]; split_ifs at hch ⊢
    · rw [← hch]; exact Finset.sum_congr rfl fun x _ ↦ by ring
    · rw [zero_mul] at hch; rw [← hch]; exact Finset.sum_congr rfl fun x _ ↦ by ring
  · rw [sum_range_eq_of_eq_zero g (n + 1) (k + 1)
      (fun j hnj _ ↦ by
        dsimp only [g]; split_ifs
        · rw [scaledGeneralizedStirling_eq_zero_of_lt α β r hnj, mul_zero]
        · rfl)
      (fun j hkj _ ↦ by dsimp only [g]; exact ite_eq_right_iff.mpr fun hle ↦ by omega)]
    exact Finset.sum_congr rfl fun j hj ↦ by
      dsimp only [g]
      exact ite_eq_left_iff.mpr fun hnot ↦ absurd (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)) hnot

/-- Binomial transform expressing generalized Eulerian numbers in terms of
`Combinatorics.scaledGeneralizedStirling` for $k \le n$. -/
theorem generalizedEulerian_eq_sum_scaledGeneralizedStirling {n k : ℕ} (hk : k ≤ n) (α β r : R) :
    generalizedEulerian α β r n k = ∑ j ∈ Finset.range (k + 1),
      (-1 : R) ^ (k - j) * ((n - j).choose (n - k) : R) * scaledGeneralizedStirling α β r n j := by
  rw [generalizedEulerian_eq_sum_scaledGeneralizedStirling_choose]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hjk : j ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  rw [Nat.choose_symm_of_eq_add (show n - j = (n - k) + (k - j) by omega)]

private lemma sum_choose_mul_neg_one_pow_choose {N K : ℕ} (_hKN : K ≤ N) :
    ∑ p ∈ Finset.range (K + 1),
        (-1 : R) ^ p * ((N - p).choose (K - p) : R) * (N.choose p : R) =
      if K = 0 then 1 else 0 := by
  have hterm : ∀ p ∈ Finset.range (K + 1),
      (-1 : R) ^ p * ((N - p).choose (K - p) : R) * (N.choose p : R) =
        (N.choose K : R) * ((-1 : R) ^ p * (K.choose p : R)) := fun p hp ↦ by
    have hmul := congrArg (Nat.cast : ℕ → R)
      (Nat.choose_mul (n := N) (Nat.lt_succ_iff.mp (Finset.mem_range.mp hp)))
    rw [Nat.cast_mul, Nat.cast_mul] at hmul; linear_combination (-1 : R) ^ p * hmul.symm
  rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum]
  have halt := congrArg (Int.cast : ℤ → R) (Int.alternating_sum_range_choose (n := K))
  push_cast at halt; rw [halt]; split_ifs with hK0 <;> simp [hK0]

/-- Inverse binomial transform expressing `Combinatorics.scaledGeneralizedStirling` in terms of
generalized Eulerian numbers for $k \le n$. -/
theorem scaledGeneralizedStirling_eq_sum_generalizedEulerian {n k : ℕ} (hk : k ≤ n) (α β r : R) :
    scaledGeneralizedStirling α β r n k =
      ∑ j ∈ Finset.range (k + 1), ((n - j).choose (n - k) : R) * generalizedEulerian α β r n j := by
  symm
  let F (i j : ℕ) : R := if i ≤ j then ((n - j).choose (k - j) : R) *
      ((-1 : R) ^ (j - i) * ((n - i).choose (j - i) : R) * scaledGeneralizedStirling α β r n i)
    else 0
  trans ∑ j ∈ Finset.range (k + 1), ∑ i ∈ Finset.range (k + 1), F i j
  · refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hjk : j ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    rw [Nat.choose_symm_of_eq_add (show n - j = (n - k) + (k - j) by omega),
      generalizedEulerian_eq_sum_scaledGeneralizedStirling_choose, Finset.mul_sum,
      ← sum_range_eq_of_eq_zero (fun i ↦ F i j) (j + 1) (k + 1)
        (fun i hij _ ↦ by dsimp only [F]; exact ite_eq_right_iff.mpr fun hle ↦ by omega)
        (fun _ hki hij ↦ by omega)]
    exact Finset.sum_congr rfl fun i hi ↦ by
      dsimp only [F]
      rw [ite_eq_left_iff.mpr fun hnot ↦ absurd (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)) hnot]
  rw [Finset.sum_comm]
  trans ∑ i ∈ Finset.range (k + 1), if i = k then scaledGeneralizedStirling α β r n i else 0
  · refine Finset.sum_congr rfl fun i hi ↦ ?_
    have hik : i ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    rw [show k + 1 = i + (k - i + 1) by omega, Finset.sum_range_add,
      Finset.sum_eq_zero fun j hj ↦ by
        dsimp only [F]; exact ite_eq_right_iff.mpr fun hle ↦ by rw [Finset.mem_range] at hj; omega,
      zero_add]
    have htop : ∑ p ∈ Finset.range (k - i + 1), F i (i + p) =
        (∑ p ∈ Finset.range (k - i + 1),
          (-1 : R) ^ p * ((n - i - p).choose (k - i - p) : R) * ((n - i).choose p : R)) *
          scaledGeneralizedStirling α β r n i := by
      rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun p _ ↦ ?_
      dsimp only [F]
      rw [ite_eq_left_iff.mpr fun hnot ↦ absurd (Nat.le_add_right i p) hnot,
        show i + p - i = p by omega, show n - (i + p) = n - i - p by omega,
        show k - (i + p) = k - i - p by omega]; ring
    rw [htop, sum_choose_mul_neg_one_pow_choose (R := R) (show k - i ≤ n - i by omega)]
    split_ifs with h1 h2
    · exact one_mul _
    · omega
    · omega
    · exact zero_mul _
  · rw [Finset.sum_ite_eq', ite_eq_left_iff.mpr fun hnot ↦
      absurd (Finset.mem_range.mpr (Nat.lt_succ_self k)) hnot]

/-- Polynomial Möbius transform expressing `generalizedEulerianPoly` in terms of
`scaledGeneralizedStirling`. -/
theorem generalizedEulerianPoly_eq_sum_scaledGeneralizedStirling (α β r : R) (n : ℕ) :
    generalizedEulerianPoly α β r n = ∑ j ∈ Finset.range (n + 1),
      C (scaledGeneralizedStirling α β r n j) * X ^ j * (1 - X) ^ (n - j) := by
  ext k
  rw [coeff_generalizedEulerianPoly, generalizedEulerian_eq_sum_scaledGeneralizedStirling_choose,
    Polynomial.finsetSum_coeff]
  let g (j : ℕ) : R :=
    (C (scaledGeneralizedStirling α β r n j) * X ^ j * (1 - X) ^ (n - j)).coeff k
  have hg (j : ℕ) : g j = if j ≤ k then
      (-1 : R) ^ (k - j) * ((n - j).choose (k - j) : R) * scaledGeneralizedStirling α β r n j
    else 0 := by
    dsimp only [g]; rw [mul_assoc, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow_mul']
    split_ifs with hjk
    · have hcoe : ((1 - X : R[X]) ^ (n - j)).coeff (k - j) =
          PowerSeries.coeff (k - j) ((1 - PowerSeries.X : R⟦X⟧) ^ (n - j)) := by
        rw [← Polynomial.coeff_coe]; simp
      rw [hcoe, PowerSeries.coeff_one_sub_X_pow_eq]; ring
    · rw [mul_zero]
  change _ = ∑ j ∈ Finset.range (n + 1), g j
  rw [← sum_range_eq_of_eq_zero g (k + 1) (n + 1)
    (fun j hkj _ ↦ by rw [hg]; exact ite_eq_right_iff.mpr fun hle ↦ by omega)
    (fun j hnj _ ↦ by
      rw [hg]; split_ifs
      · rw [scaledGeneralizedStirling_eq_zero_of_lt α β r hnj, mul_zero]
      · rfl)]
  exact Finset.sum_congr rfl fun j hj ↦ by
    rw [hg, ite_eq_left_iff.mpr fun hnot ↦
      absurd (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)) hnot]

/-- Inverse polynomial Möbius transform expressing the row polynomial of
`scaledGeneralizedStirling` in terms of `generalizedEulerian`. -/
theorem sum_scaledGeneralizedStirling_eq_sum_generalizedEulerian (α β r : R) (n : ℕ) :
    ∑ j ∈ Finset.range (n + 1), C (scaledGeneralizedStirling α β r n j) * X ^ j =
      ∑ k ∈ Finset.range (n + 1),
        C (generalizedEulerian α β r n k) * X ^ k * (1 + X) ^ (n - k) := by
  ext m; rw [Polynomial.finsetSum_coeff, Polynomial.finsetSum_coeff]
  simp_rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, mul_ite, mul_one, mul_zero]
  rw [Finset.sum_ite_eq]; rcases le_or_gt m n with hmn | hnm
  · rw [ite_eq_left_iff.mpr fun hnot ↦ absurd (Finset.mem_range.mpr (Nat.lt_succ_of_le hmn)) hnot,
      scaledGeneralizedStirling_eq_sum_generalizedEulerian hmn]
    let g (k : ℕ) : R := (C (generalizedEulerian α β r n k) * X ^ k * (1 + X) ^ (n - k)).coeff m
    change _ = ∑ k ∈ Finset.range (n + 1), g k
    rw [← sum_range_eq_of_eq_zero g (m + 1) (n + 1)
      (fun k hmk _ ↦ by
        dsimp only [g]; rw [mul_assoc, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow_mul',
          ite_eq_right_iff.mpr (by omega), mul_zero])
      (fun _ hnk hkm ↦ by omega)]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hkm : k ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    dsimp only [g]; rw [mul_assoc, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow_mul',
      ite_eq_left_iff.mpr fun hnot ↦ absurd hkm hnot, add_comm (1 : R[X]) X,
      Polynomial.coeff_X_add_one_pow,
      Nat.choose_symm_of_eq_add (show n - k = (n - m) + (m - k) by omega), mul_comm]
  · rw [ite_eq_right_iff.mpr fun hmem ↦ by simp only [Finset.mem_range] at hmem; omega]
    symm; refine Finset.sum_eq_zero fun k hk ↦ ?_
    have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    rw [mul_assoc, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow_mul',
      ite_eq_left_iff.mpr fun hnot ↦ absurd (le_trans hkn (Nat.le_of_lt hnm)) hnot,
      add_comm (1 : R[X]) X, Polynomial.coeff_X_add_one_pow,
      Nat.choose_eq_zero_of_lt (by omega), Nat.cast_zero, mul_zero]

/-- Generalized Worpitzky expansion over any commutative binomial ring $R$:
$(\beta x + r)_{n,\alpha} = \sum_{k=0}^{n} E_{n,k}(\alpha, \beta; r) \binom{x + n - k}{n}$. -/
theorem degenerateDescFactorial_add_eq_sum_generalizedEulerian [BinomialRing R]
    (α β r x : R) (n : ℕ) :
    degenerateDescFactorial α (β * x + r) n = ∑ k ∈ Finset.range (n + 1),
      generalizedEulerian α β r n k * Ring.choose (x + ((n - k : ℕ) : R)) n := by
  rw [degenerateDescFactorial_add_eq_sum_scaledGeneralizedStirling]
  let F (k j : ℕ) : R := if k ≤ j then
      generalizedEulerian α β r n k * (((n - k).choose (n - j) : R) * Ring.choose x j) else 0
  trans ∑ j ∈ Finset.range (n + 1), ∑ k ∈ Finset.range (n + 1), F k j
  · refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hjn : j ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    rw [scaledGeneralizedStirling_eq_sum_generalizedEulerian hjn, Finset.sum_mul,
      ← sum_range_eq_of_eq_zero (fun k ↦ F k j) (j + 1) (n + 1)
        (fun k hjk _ ↦ by dsimp only [F]; exact ite_eq_right_iff.mpr fun hle ↦ by omega)
        (fun _ hnk hkj ↦ by omega)]
    exact Finset.sum_congr rfl fun k hk ↦ by
      dsimp only [F]
      rw [ite_eq_left_iff.mpr fun hnot ↦ absurd (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)) hnot]
      ring
  rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  have hvand : Ring.choose (x + ((n - k : ℕ) : R)) n = ∑ j ∈ Finset.range (n + 1),
      if k ≤ j then ((n - k).choose (n - j) : R) * Ring.choose x j else 0 := by
    rw [add_comm x, Ring.add_choose_eq n (Commute.all _ _), ← Finset.Nat.sum_antidiagonal_swap]
    dsimp only [Prod.fst_swap, Prod.snd_swap]
    rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun j m ↦
      Ring.choose ((n - k : ℕ) : R) m * Ring.choose x j)]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hjn : j ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    rw [Ring.choose_natCast]; split_ifs with hkj
    · rfl
    · rw [Nat.choose_eq_zero_of_lt (by omega), Nat.cast_zero, zero_mul]
  rw [hvand, Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ ↦ by dsimp only [F]; split_ifs <;> ring

/-- Uniqueness of generalized Eulerian coefficients in the binomial-ring Worpitzky expansion. -/
theorem eq_generalizedEulerian_of_binomial_worpitzky [BinomialRing R] (α β r : R) (n : ℕ)
    (c : ℕ → R) (h : ∀ x : R, degenerateDescFactorial α (β * x + r) n =
      ∑ j ∈ Finset.range (n + 1), c j * Ring.choose (x + ((n - j : ℕ) : R)) n) :
    ∀ k ≤ n, c k = generalizedEulerian α β r n k :=
  eq_generalizedEulerian_of_natCast_worpitzky α β r n c fun m _ ↦ by
    rw [h (m : R)]; exact Finset.sum_congr rfl fun j _ ↦ by rw [← Nat.cast_add, Ring.choose_natCast]

private lemma degenerateDescPochhammer_comp_add_eq (β : R) (p : R[X]) (n : ℕ) :
    (degenerateDescPochhammer R β (n + 1)).comp (p + C β) =
      (p + C β) * (degenerateDescPochhammer R β n).comp p := by
  induction n with
  | zero => simp [degenerateDescPochhammer_one]
  | succ n ih =>
    rw [degenerateDescPochhammer_succ, mul_comp, sub_comp, X_comp, C_comp, ih,
      degenerateDescPochhammer_succ, mul_comp, sub_comp, X_comp, C_comp]
    have hlin : p + C β - C (((n + 1 : ℕ) : R) * β) = p - C ((n : R) * β) := by
      simp only [Nat.cast_add, Nat.cast_one, add_mul, one_mul, map_add]; ring
    rw [hlin, mul_assoc]

/-- Unscaled polynomial generalized Worpitzky identity in $R[X]$ over any commutative ring $R$:
$\beta^n n!\, (X)_{n,\alpha} = \sum_{k=0}^{n} E_{n,k}(\alpha, \beta; r)\,
(X - r + \beta (n - k))_{n,\beta}$. -/
theorem C_mul_degenerateDescPochhammer_eq_sum_generalizedEulerian (α β r : R) (n : ℕ) :
    C (β ^ n * (n.factorial : R)) * degenerateDescPochhammer R α n =
      ∑ k ∈ Finset.range (n + 1), C (generalizedEulerian α β r n k) *
        (degenerateDescPochhammer R β n).comp (X - C r + C (β * ((n - k : ℕ) : R))) := by
  induction n with
  | zero => simp
  | succ n ih =>
    let W (m k : ℕ) : R[X] :=
      (degenerateDescPochhammer R β m).comp (X - C r + C (β * ((m - k : ℕ) : R)))
    let u (j : ℕ) : R := (-(n : R) * α + (j : R) * β + r) * generalizedEulerian α β r n j
    let v (j : ℕ) : R := ((α + β) * (n : R) - β * (j : R) + (β - r)) * generalizedEulerian α β r n j
    have hW_left (j : ℕ) (hj : j ≤ n) :
        W (n + 1) j = (X - C r + C (β * (((n + 1) - j : ℕ) : R))) * W n j := by
      dsimp only [W]; rw [show X - C r + C (β * (((n + 1) - j : ℕ) : R)) =
          (X - C r + C (β * ((n - j : ℕ) : R))) + C β by
            rw [show n + 1 - j = (n - j) + 1 by omega, Nat.cast_add, Nat.cast_one, mul_add, mul_one,
              map_add, add_assoc], degenerateDescPochhammer_comp_add_eq]
    have hW_right (j : ℕ) (hj : j ≤ n) :
        W (n + 1) (j + 1) = (X - C r - C (β * (j : R))) * W n j := by
      dsimp only [W]; rw [Nat.succ_sub_succ, degenerateDescPochhammer_succ, mul_comp, sub_comp,
        X_comp, C_comp, mul_comm]; congr 1; rw [Nat.cast_sub hj]; simp only [map_sub, map_mul]; ring
    have hstep (j : ℕ) (hj : j ≤ n) :
        C (β * ((n + 1 : ℕ) : R)) * (X - C ((n : R) * α)) * W n j =
          C (-(n : R) * α + (j : R) * β + r) * W (n + 1) j +
            C ((α + β) * (n : R) - β * (j : R) + (β - r)) * W (n + 1) (j + 1) := by
      rw [hW_left j hj, hW_right j hj, ← mul_assoc, ← mul_assoc, ← add_mul]; congr 1
      rw [show n + 1 - j = (n - j) + 1 by omega]; push_cast [Nat.cast_sub hj]
      simp only [map_add, map_sub, map_mul, map_neg, map_one]; ring
    have hlhs : C (β ^ (n + 1) * ((n + 1).factorial : R)) * degenerateDescPochhammer R α (n + 1) =
        (C (β ^ n * (n.factorial : R)) * degenerateDescPochhammer R α n) *
          (C (β * ((n + 1 : ℕ) : R)) * (X - C ((n : R) * α))) := by
      rw [pow_succ, Nat.factorial_succ, Nat.cast_mul, degenerateDescPochhammer_succ]
      simp only [map_mul]; ring
    change _ = ∑ k ∈ Finset.range (n + 2), C (generalizedEulerian α β r (n + 1) k) * W (n + 1) k
    change _ = ∑ j ∈ Finset.range (n + 1), C (generalizedEulerian α β r n j) * W n j at ih
    rw [hlhs, ih, Finset.sum_mul]
    trans ∑ j ∈ Finset.range (n + 1), (C (u j) * W (n + 1) j + C (v j) * W (n + 1) (j + 1))
    · refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hs := congrArg (C (generalizedEulerian α β r n j) * ·)
        (hstep j (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)))
      dsimp only [u, v]
      rw [show C (generalizedEulerian α β r n j) * W n j *
            (C (β * ((n + 1 : ℕ) : R)) * (X - C ((n : R) * α))) =
          C (generalizedEulerian α β r n j) *
            (C (β * ((n + 1 : ℕ) : R)) * (X - C ((n : R) * α)) * W n j) by ring,
        hs, mul_add, ← mul_assoc, ← mul_assoc, ← map_mul, ← map_mul,
        mul_comm (generalizedEulerian α β r n j), mul_comm (generalizedEulerian α β r n j)]
    rw [Finset.sum_add_distrib, Finset.sum_range_succ' (fun j ↦ C (u j) * W (n + 1) j) n,
      Finset.sum_range_succ (fun j ↦ C (v j) * W (n + 1) (j + 1)) n,
      Finset.sum_range_succ' _ (n + 1), Finset.sum_range_succ _ n]
    have hbot : C (u 0) * W (n + 1) 0 = C (generalizedEulerian α β r (n + 1) 0) * W (n + 1) 0 := by
      dsimp only [u]; rw [generalizedEulerian_succ_zero]; congr 2; simp; ring
    have htop : C (v n) * W (n + 1) (n + 1) =
        C (generalizedEulerian α β r (n + 1) (n + 1)) * W (n + 1) (n + 1) := by
      dsimp only [v]
      rw [generalizedEulerian_succ_succ, generalizedEulerian_eq_zero_of_lt α β r n.lt_succ_self]
      congr 2; ring
    have hmid : (∑ j ∈ Finset.range n, C (u (j + 1)) * W (n + 1) (j + 1)) +
        ∑ j ∈ Finset.range n, C (v j) * W (n + 1) (j + 1) =
        ∑ j ∈ Finset.range n,
          C (generalizedEulerian α β r (n + 1) (j + 1)) * W (n + 1) (j + 1) := by
      rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun j _ ↦ ?_
      dsimp only [u, v]; rw [generalizedEulerian_succ_succ]
      simp only [map_add, map_sub, map_mul, map_neg, map_natCast]; ring
    linear_combination hbot + htop + hmid

/-- Evaluated unscaled generalized Worpitzky identity over any commutative ring $R$. -/
theorem mul_degenerateDescFactorial_eq_sum_generalizedEulerian (α β r x : R) (n : ℕ) :
    β ^ n * (n.factorial : R) * degenerateDescFactorial α x n =
      ∑ k ∈ Finset.range (n + 1), generalizedEulerian α β r n k *
        degenerateDescFactorial β (x - r + β * ((n - k : ℕ) : R)) n := by
  simpa [Polynomial.eval_finsetSum, Polynomial.eval_comp] using congrArg (Polynomial.eval x)
    (C_mul_degenerateDescPochhammer_eq_sum_generalizedEulerian (R := R) α β r n)

/-- Uniqueness of generalized Eulerian coefficients in the unscaled polynomial Worpitzky expansion
over any field $K$ of characteristic zero when $\beta \ne 0$. -/
theorem eq_generalizedEulerian_of_degenerateDescPochhammer_eq {K : Type*} [Field K] [CharZero K]
    {α β r : K} (hβ : β ≠ 0) (n : ℕ) (c : ℕ → K)
    (h : C (β ^ n * (n.factorial : K)) * degenerateDescPochhammer K α n =
      ∑ j ∈ Finset.range (n + 1),
        C (c j) * (degenerateDescPochhammer K β n).comp (X - C r + C (β * ((n - j : ℕ) : K)))) :
    ∀ k ≤ n, c k = generalizedEulerian α β r n k := by
  refine eq_generalizedEulerian_of_natCast_worpitzky α β r n c fun m _ ↦ ?_
  have heval := congrArg (Polynomial.eval (β * (m : K) + r)) h
  simp only [Polynomial.eval_mul, Polynomial.eval_C, eval_degenerateDescPochhammer,
    Polynomial.eval_finsetSum, Polynomial.eval_comp, Polynomial.eval_add, Polynomial.eval_sub,
    Polynomial.eval_X] at heval
  have hrhs : ∑ j ∈ Finset.range (n + 1),
        c j * degenerateDescFactorial β (β * (m : K) + r - r + β * ((n - j : ℕ) : K)) n =
      (β ^ n * (n.factorial : K)) *
        ∑ j ∈ Finset.range (n + 1), c j * ((m + (n - j)).choose n : K) := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hpow := pow_mul_degenerateDescFactorial β (1 : K) ((m + (n - j) : ℕ) : K) n
    rw [mul_one] at hpow
    rw [show β * (m : K) + r - r + β * ((n - j : ℕ) : K) = β * ((m + (n - j) : ℕ) : K) by
        push_cast; ring, ← hpow, degenerateDescFactorial_one_left,
      descPochhammer_eval_eq_descFactorial, Nat.descFactorial_eq_factorial_mul_choose, Nat.cast_mul]
    ring
  rw [hrhs] at heval
  exact mul_left_cancel₀
    (mul_ne_zero (pow_ne_zero n hβ) (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n))) heval

end WorpitzkyAndDuality

/-! ### Parameter-`r` forward difference equations -/

section DifferenceEquations

variable {R : Type*} [CommRing R]

private lemma degenerateDescFactorial_add_self_sub (α y : R) (n : ℕ) :
    degenerateDescFactorial α (y + α) (n + 1) - degenerateDescFactorial α y (n + 1) =
      α * ((n + 1 : ℕ) : R) * degenerateDescFactorial α y n := by
  have hshift : degenerateDescFactorial α (y + α) (n + 1) =
      (y + α) * degenerateDescFactorial α y n := by
    simpa [Polynomial.eval_comp] using congrArg (Polynomial.eval y)
      (degenerateDescPochhammer_comp_add_eq (R := R) α X n)
  rw [hshift, degenerateDescFactorial_succ]; push_cast; ring

/-- Forward difference in $r$ by step $\alpha$ at column $k = 0$. -/
theorem generalizedEulerian_add_alpha_zero (α β r : R) (n : ℕ) :
    generalizedEulerian α β (r + α) (n + 1) 0 - generalizedEulerian α β r (n + 1) 0 =
      α * (n + 1 : R) * generalizedEulerian α β r n 0 := by
  simp only [generalizedEulerian_zero_right]
  have h := degenerateDescFactorial_add_self_sub α r n; push_cast at h ⊢; exact h

/-- Forward difference in $r$ by step $\alpha$ for generalized Eulerian numbers. -/
theorem generalizedEulerian_add_alpha (α β r : R) (n k : ℕ) :
    generalizedEulerian α β (r + α) (n + 1) (k + 1) -
        generalizedEulerian α β r (n + 1) (k + 1) =
      α * (n + 1 : R) *
        (generalizedEulerian α β r n (k + 1) - generalizedEulerian α β r n k) := by
  rw [generalizedEulerian_eq_sum_choose α β (r + α) (n + 1) (k + 1),
    generalizedEulerian_eq_sum_choose α β r (n + 1) (k + 1), ← Finset.sum_sub_distrib]
  trans α * (n + 1 : R) * ∑ x ∈ Finset.range (k + 2),
      (-1 : R) ^ (k + 1 - x) * ((n + 2).choose (k + 1 - x) : R) *
        degenerateDescFactorial α (β * (x : R) + r) n
  · rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [← add_assoc (β * (x : R)) r α, ← mul_sub,
      degenerateDescFactorial_add_self_sub α (β * (x : R) + r) n]; push_cast; ring
  congr 1
  rw [generalizedEulerian_eq_sum_choose α β r n (k + 1),
    generalizedEulerian_eq_sum_choose α β r n k, Finset.sum_range_succ _ (k + 1),
    Finset.sum_range_succ _ (k + 1), tsub_self, pow_zero, Nat.choose_zero_right,
    Nat.choose_zero_right, Nat.cast_one, one_mul, one_mul, add_sub_right_comm,
    ← Finset.sum_sub_distrib]
  congr 1; refine Finset.sum_congr rfl fun x hx ↦ ?_
  have hxk : x ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hx)
  rw [show k + 1 - x = (k - x) + 1 by omega, Nat.choose_succ_succ (n + 1) (k - x), Nat.cast_add,
    pow_succ (-1 : R) (k - x)]; ring

/-- Polynomial forward-difference equation in $r$ by step $\alpha$. -/
theorem generalizedEulerianPoly_add_alpha (α β r : R) (n : ℕ) :
    generalizedEulerianPoly α β (r + α) (n + 1) - generalizedEulerianPoly α β r (n + 1) =
      C (α * (n + 1 : R)) * (1 - X) * generalizedEulerianPoly α β r n := by
  ext k; rw [Polynomial.coeff_sub, coeff_generalizedEulerianPoly, coeff_generalizedEulerianPoly,
    show C (α * (n + 1 : R)) * (1 - X) * generalizedEulerianPoly α β r n =
      C (α * (n + 1 : R)) * generalizedEulerianPoly α β r n -
        C (α * (n + 1 : R)) * (X * generalizedEulerianPoly α β r n) by ring,
    Polynomial.coeff_sub, Polynomial.coeff_C_mul, Polynomial.coeff_C_mul,
    coeff_generalizedEulerianPoly]
  cases k with
  | zero =>
    rw [Polynomial.coeff_X_mul_zero, mul_zero, sub_zero]
    simpa [generalizedEulerian_zero_right] using generalizedEulerian_add_alpha_zero α β r n
  | succ k =>
    rw [Polynomial.coeff_X_mul, coeff_generalizedEulerianPoly, ← mul_sub]
    exact generalizedEulerian_add_alpha α β r n k

/-- Direct shift identity in $r$ by step $\beta$ for generalized Eulerian numbers. -/
theorem generalizedEulerian_add_beta_eq (α β r : R) (n k : ℕ) :
    generalizedEulerian α β (r + β) n k = generalizedEulerian α β r n (k + 1) +
      (-1 : R) ^ k * ((n + 1).choose (k + 1) : R) * degenerateDescFactorial α r n := by
  rw [generalizedEulerian_eq_sum_choose α β (r + β) n k,
    generalizedEulerian_eq_sum_choose α β r n (k + 1), Finset.sum_range_succ' _ (k + 1)]
  have hshift : ∑ x ∈ Finset.range (k + 1),
        (-1 : R) ^ (k + 1 - (x + 1)) * ((n + 1).choose (k + 1 - (x + 1)) : R) *
          degenerateDescFactorial α (β * ((x + 1 : ℕ) : R) + r) n =
      ∑ x ∈ Finset.range (k + 1), (-1 : R) ^ (k - x) * ((n + 1).choose (k - x) : R) *
        degenerateDescFactorial α (β * (x : R) + (r + β)) n :=
    Finset.sum_congr rfl fun x _ ↦ by rw [Nat.succ_sub_succ]; congr 2; push_cast; ring
  rw [hshift]; simp only [Nat.cast_zero, mul_zero, zero_add, tsub_zero, pow_succ]; ring

/-- Forward difference in $r$ by step $\beta$ for generalized Eulerian numbers. -/
theorem generalizedEulerian_add_beta (α β r : R) (n k : ℕ) :
    generalizedEulerian α β (r + β) n k - generalizedEulerian α β r n k =
      (generalizedEulerian α β r n (k + 1) - generalizedEulerian α β r n k) +
        (-1 : R) ^ k * ((n + 1).choose (k + 1) : R) * degenerateDescFactorial α r n := by
  rw [generalizedEulerian_add_beta_eq]; ring

/-- Polynomial shift identity in $r$ by step $\beta$:
$A_n(X; \alpha, \beta, r) - X\, A_n(X; \alpha, \beta, r + \beta) = (r)_{n,\alpha} (1 - X)^{n+1}$. -/
theorem generalizedEulerianPoly_sub_X_mul_add_beta (α β r : R) (n : ℕ) :
    generalizedEulerianPoly α β r n - X * generalizedEulerianPoly α β (r + β) n =
      C (degenerateDescFactorial α r n) * (1 - X) ^ (n + 1) := by
  ext k
  have hcoe : ((1 - X : R[X]) ^ (n + 1)).coeff k =
      PowerSeries.coeff k ((1 - PowerSeries.X : R⟦X⟧) ^ (n + 1)) := by
    rw [← Polynomial.coeff_coe]; simp
  rw [Polynomial.coeff_sub, coeff_generalizedEulerianPoly, Polynomial.coeff_C_mul, hcoe,
    PowerSeries.coeff_one_sub_X_pow_eq]
  cases k with
  | zero =>
    rw [Polynomial.coeff_X_mul_zero, sub_zero, generalizedEulerian_zero_right, pow_zero,
      Nat.choose_zero_right, Nat.cast_one, one_mul, mul_one]
  | succ k =>
    rw [Polynomial.coeff_X_mul, coeff_generalizedEulerianPoly, generalizedEulerian_add_beta_eq,
      pow_succ (-1 : R) k]; ring

end DifferenceEquations
end Combinatorics

/-! ### Formal bivariate exponential generating function -/

namespace PowerSeries
section FormalEGF

variable {R : Type*} [CommRing R] [Algebra ℚ R]

private lemma rescale_C_eq {A : Type*} [CommRing A] (a b : A) :
    rescale a (C b) = C b := by ext n; rw [coeff_rescale, coeff_C]; split_ifs with h <;> simp [h]

/-- The bivariate exponential generating series $E(t, z; \alpha, \beta, r) \in
(R\llbracket X \rrbracket)\llbracket X \rrbracket$, with inner variable $t$ and outer variable $z$.
-/
noncomputable def bivarEulerianEGF (α β r : R) : (R⟦X⟧)⟦X⟧ :=
  PowerSeries.mk fun n ↦
    (n.factorial : ℚ)⁻¹ • (Combinatorics.generalizedEulerianPoly α β r n : R⟦X⟧)

/-- Unfolding identity for `PowerSeries.bivarEulerianEGF`. -/
theorem bivarEulerianEGF_def (α β r : R) :
    bivarEulerianEGF α β r = PowerSeries.mk fun n ↦
      (n.factorial : ℚ)⁻¹ • (Combinatorics.generalizedEulerianPoly α β r n : R⟦X⟧) := by rfl

/-- Outer degree-$n$ coefficient of `PowerSeries.bivarEulerianEGF`. -/
@[simp, grind =] theorem coeff_bivarEulerianEGF (α β r : R) (n : ℕ) :
    coeff n (bivarEulerianEGF α β r) =
      (n.factorial : ℚ)⁻¹ • (Combinatorics.generalizedEulerianPoly α β r n : R⟦X⟧) := by
  rw [bivarEulerianEGF_def, coeff_mk]

/-- Bidegree-$(k, n)$ coefficient of `PowerSeries.bivarEulerianEGF`. -/
@[grind =] theorem coeff_coeff_bivarEulerianEGF (α β r : R) (n k : ℕ) :
    coeff k (coeff n (bivarEulerianEGF α β r)) =
      (n.factorial : ℚ)⁻¹ • Combinatorics.generalizedEulerian α β r n k := by
  rw [coeff_bivarEulerianEGF, coeff_smul, Polynomial.coeff_coe,
    Combinatorics.coeff_generalizedEulerianPoly]

/-- Constant term in $z$ of `PowerSeries.bivarEulerianEGF`. -/
@[simp] theorem constantCoeff_bivarEulerianEGF (α β r : R) :
    constantCoeff (bivarEulerianEGF α β r) = 1 := by
  rw [← coeff_zero_eq_constantCoeff_apply, coeff_bivarEulerianEGF]; simp

/-- Base-change naturality of `PowerSeries.bivarEulerianEGF` on commutative $\mathbb{Q}$-algebras.
-/
theorem map_bivarEulerianEGF {S : Type*} [CommRing S] [Algebra ℚ S] (f : R →+* S) (α β r : R) :
    map (map f) (bivarEulerianEGF α β r) = bivarEulerianEGF (f α) (f β) (f r) := by
  ext n k; rw [coeff_map, coeff_map, coeff_coeff_bivarEulerianEGF, coeff_coeff_bivarEulerianEGF,
    Algebra.smul_def, Algebra.smul_def, map_mul, RingHom.map_rat_algebraMap,
    f.map_generalizedEulerian]

/-- Closed-form equation $\bigl(1 - t\, e_\alpha^\beta((1 - t) z)\bigr) E(t, z) =
(1 - t) e_\alpha^r((1 - t) z)$ in $(R\llbracket X \rrbracket)\llbracket X \rrbracket$. -/
theorem one_sub_mul_bivarEulerianEGF (α β r : R) :
    (1 - C (X : R⟦X⟧) * rescale (1 - X : R⟦X⟧) (map (C : R →+* R⟦X⟧) (degExp α β))) *
        bivarEulerianEGF α β r =
      C (1 - X : R⟦X⟧) * rescale (1 - X : R⟦X⟧) (map (C : R →+* R⟦X⟧) (degExp α r)) := by
  let M₀ : (R⟦X⟧)⟦X⟧ := PowerSeries.mk fun n ↦
    PowerSeries.mk fun x ↦ (n.factorial : ℚ)⁻¹ • degenerateDescFactorial α (β * (x : R) + r) n
  let Dβ := map (C : R →+* R⟦X⟧) (degExp α β)
  have hM0_eq : (1 - C (X : R⟦X⟧) * Dβ) * M₀ = map (C : R →+* R⟦X⟧) (degExp α r) := by
    ext n x
    rw [show (1 - C (X : R⟦X⟧) * Dβ) * M₀ = M₀ - C (X : R⟦X⟧) * (Dβ * M₀) by ring,
      map_sub, map_sub, coeff_C_mul, coeff_map, coeff_C]
    cases x with
    | zero =>
      rw [coeff_zero_X_mul, sub_zero, coeff_mk, coeff_mk, coeff_degExp,
        ite_eq_left_iff.mpr fun hnot ↦ absurd rfl hnot]; simp
    | succ x =>
      rw [coeff_succ_X_mul, coeff_mk, coeff_mk, coeff_mul, map_sum,
        ite_eq_right_iff.mpr fun h ↦ absurd h (Nat.succ_ne_zero x)]
      have hconv : ∑ ij ∈ Finset.antidiagonal n, coeff x (coeff ij.1 Dβ * coeff ij.2 M₀) =
          coeff n (degExp α β * degExp α (β * (x : R) + r)) := by
        rw [coeff_mul]; exact Finset.sum_congr rfl fun ij _ ↦ by
          dsimp only [Dβ]
          rw [coeff_map, coeff_C_mul, coeff_mk, coeff_mk, coeff_degExp, coeff_degExp]
      rw [hconv, ← degExp_add, coeff_degExp,
        show β + (β * (x : R) + r) = β * ((x + 1 : ℕ) : R) + r by push_cast; ring, sub_self]
  have hres := congrArg (rescale (1 - X : R⟦X⟧)) hM0_eq
  simp only [map_mul, map_sub, map_one, rescale_C_eq] at hres
  have hE : C (1 - X : R⟦X⟧) * rescale (1 - X : R⟦X⟧) M₀ = bivarEulerianEGF α β r := by
    ext1 n
    rw [coeff_C_mul, coeff_rescale, coeff_mk, coeff_bivarEulerianEGF, ← mul_assoc, ← pow_succ',
      ← one_sub_X_pow_mul_mk_degenerateDescFactorial α β r n, ← mul_smul_comm]; congr 1
  calc (1 - C (X : R⟦X⟧) * rescale (1 - X : R⟦X⟧) Dβ) * bivarEulerianEGF α β r
    _ = C (1 - X : R⟦X⟧) *
          ((1 - C (X : R⟦X⟧) * rescale (1 - X : R⟦X⟧) Dβ) * rescale (1 - X : R⟦X⟧) M₀) := by
        rw [← hE]; ring
    _ = C (1 - X : R⟦X⟧) * rescale (1 - X : R⟦X⟧) (map (C : R →+* R⟦X⟧) (degExp α r)) := by
        rw [hres]

/-- Formal Möbius substitution bridge $E(t, z) = \hat S\bigl(\frac{t}{1 - t}, (1 - t) z\bigr)$. -/
theorem bivarEulerianEGF_eq_rescale_map_subst_bivarStirlingEGF (α β r : R) :
    bivarEulerianEGF α β r = rescale (1 - X : R⟦X⟧)
      (PowerSeries.mk fun n ↦
        subst ((X : R⟦X⟧) * (invOneSubPow R 1 : R⟦X⟧)) (coeff n (bivarStirlingEGF α β r))) := by
  let v : R⟦X⟧ := (X : R⟦X⟧) * (invOneSubPow R 1 : R⟦X⟧)
  have hv : HasSubst v := HasSubst.X'.mul_left
  have hv_mul : (1 - X : R⟦X⟧) * v = (X : R⟦X⟧) := by
    dsimp only [v]
    rw [invOneSubPow_val_succ_eq_mk_add_choose, ← mul_assoc, mul_comm (1 - X : R⟦X⟧) (X : R⟦X⟧),
      mul_assoc]
    have h1 := mk_add_choose_mul_one_sub_pow_eq_one (S := R) 0
    rw [pow_one] at h1; rw [mul_comm (1 - X : R⟦X⟧), h1, mul_one]
  ext1 n; rw [coeff_bivarEulerianEGF, coeff_rescale, coeff_mk, coeff_bivarStirlingEGF,
    subst_smul hv, mul_smul_comm]; congr 1
  have hcoe_sum : ((∑ j ∈ Finset.range (n + 1),
        Polynomial.C (Combinatorics.scaledGeneralizedStirling α β r n j) * Polynomial.X ^ j *
          (1 - Polynomial.X) ^ (n - j) : R[X]) : R⟦X⟧) =
      ∑ j ∈ Finset.range (n + 1), C (Combinatorics.scaledGeneralizedStirling α β r n j) *
        (X : R⟦X⟧) ^ j * (1 - (X : R⟦X⟧)) ^ (n - j) := by
    ext1 k; rw [Polynomial.coeff_coe, Polynomial.finsetSum_coeff, map_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_; rw [← Polynomial.coeff_coe]
    simp only [Polynomial.coe_mul, Polynomial.coe_pow, Polynomial.coe_sub, Polynomial.coe_one,
      Polynomial.coe_X, Polynomial.coe_C]
  rw [← coe_substAlgHom hv, map_sum,
    Combinatorics.generalizedEulerianPoly_eq_sum_scaledGeneralizedStirling, hcoe_sum,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hjn : j ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  have hexp : (1 - X : R⟦X⟧) ^ n = (1 - X : R⟦X⟧) ^ (n - j) * (1 - X : R⟦X⟧) ^ j := by
    rw [← pow_add, Nat.sub_add_cancel hjn]
  have hvj : (1 - X : R⟦X⟧) ^ j * v ^ j = (X : R⟦X⟧) ^ j := by rw [← mul_pow, hv_mul]
  let c : R⟦X⟧ := C (Combinatorics.scaledGeneralizedStirling α β r n j)
  rw [map_mul, map_pow, substAlgHom_X, coe_substAlgHom hv, subst_C, hexp]
  change c * X ^ j * (1 - X) ^ (n - j) = (1 - X : R⟦X⟧) ^ (n - j) * (1 - X) ^ j * (c * v ^ j)
  rw [← hvj]; ring

private lemma coeff_X_mul_derivative_aux {A : Type*} [CommRing A] (f : A⟦X⟧) (n : ℕ) :
    coeff n ((X : A⟦X⟧) * d⁄dX f) = (n : A) * coeff n f := by
  cases n with
  | zero => simp
  | succ n => rw [coeff_succ_X_mul, coeff_derivative]; push_cast; ring

private lemma rat_factorial_succ_smul_aux (n : ℕ) (x : R⟦X⟧) :
    ((n + 1).factorial : ℚ)⁻¹ • (x * ((n : R⟦X⟧) + 1)) = (n.factorial : ℚ)⁻¹ • x := by
  have hmul : x * ((n : R⟦X⟧) + 1) = ((n + 1 : ℕ) : ℚ) • x := by
    rw [mul_comm, ← Nat.cast_succ, ← nsmul_eq_mul, ← Nat.cast_smul_eq_nsmul ℚ]
  rw [hmul, smul_smul, Nat.factorial_succ]; congr 1; push_cast
  have hn0 : (n.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  field_simp [hn0]

/-- Formal partial differential equation satisfied by `PowerSeries.bivarEulerianEGF`. -/
theorem derivative_bivarEulerianEGF (α β r : R) :
    d⁄dX (bivarEulerianEGF α β r) =
      C (C (α + β) * (X : R⟦X⟧) - C α) * (X : (R⟦X⟧)⟦X⟧) * d⁄dX (bivarEulerianEGF α β r) +
        C (C β * (X : R⟦X⟧) * (1 - (X : R⟦X⟧))) *
          PowerSeries.mk (fun n ↦ d⁄dX (coeff n (bivarEulerianEGF α β r))) +
        C (C r + C (β - r) * (X : R⟦X⟧)) * bivarEulerianEGF α β r := by
  ext1 n
  have hd : d⁄dX ((n.factorial : ℚ)⁻¹ • (Combinatorics.generalizedEulerianPoly α β r n : R⟦X⟧)) =
      (n.factorial : ℚ)⁻¹ • d⁄dX (Combinatorics.generalizedEulerianPoly α β r n : R⟦X⟧) := by
    ext1 k; rw [coeff_derivative, coeff_smul, coeff_smul, coeff_derivative, smul_mul_assoc]
  have hcd (p : R[X]) : ((Polynomial.derivative p : R[X]) : R⟦X⟧) = d⁄dX (p : R⟦X⟧) := by
    ext1 k; rw [Polynomial.coeff_coe, Polynomial.coeff_derivative, coeff_derivative,
      Polynomial.coeff_coe]
  rw [coeff_derivative, coeff_bivarEulerianEGF, smul_mul_assoc, rat_factorial_succ_smul_aux,
    map_add, map_add, mul_assoc (C (C (α + β) * X - C α)), coeff_C_mul,
    coeff_X_mul_derivative_aux, coeff_C_mul, coeff_mk, coeff_C_mul, coeff_bivarEulerianEGF, hd]
  simp only [mul_smul_comm, ← smul_add]; congr 1
  have hn : (C (n : R) : R⟦X⟧) = (n : R⟦X⟧) := map_natCast C n
  have hsucc := congrArg (fun p : R[X] ↦ (p : R⟦X⟧))
    (Combinatorics.generalizedEulerianPoly_succ α β r n)
  simp only [Polynomial.coe_add, Polynomial.coe_sub, Polynomial.coe_mul, Polynomial.coe_one,
    Polynomial.coe_X, Polynomial.coe_C, hcd, map_add, map_sub, map_mul, hn] at hsucc ⊢
  rw [hsucc]; ring

/-- Forward difference in $r$ by step $\alpha$ for `PowerSeries.bivarEulerianEGF`:
$E(t, z; r + \alpha) - E(t, z; r) = \alpha (1 - t) z\, E(t, z; r)$. -/
theorem bivarEulerianEGF_add_alpha (α β r : R) :
    bivarEulerianEGF α β (r + α) - bivarEulerianEGF α β r =
      C (C α * (1 - (X : R⟦X⟧))) * (X : (R⟦X⟧)⟦X⟧) * bivarEulerianEGF α β r := by
  ext1 n; cases n with
  | zero =>
    rw [map_sub, mul_assoc, coeff_C_mul, coeff_zero_X_mul, mul_zero, coeff_bivarEulerianEGF,
      coeff_bivarEulerianEGF]; simp
  | succ n =>
    rw [map_sub, coeff_bivarEulerianEGF, coeff_bivarEulerianEGF, ← smul_sub,
      ← Polynomial.coe_sub, Combinatorics.generalizedEulerianPoly_add_alpha,
      mul_assoc (C (C α * (1 - (X : R⟦X⟧)))), coeff_C_mul, coeff_succ_X_mul,
      coeff_bivarEulerianEGF, mul_smul_comm]
    have hn1 : (C ((n : R) + 1) : R⟦X⟧) = (n : R⟦X⟧) + 1 := by
      rw [map_add, map_natCast, map_one]
    have hcoe : ((Polynomial.C (α * (n + 1 : R)) * (1 - Polynomial.X) *
          Combinatorics.generalizedEulerianPoly α β r n : R[X]) : R⟦X⟧) =
        (C α * (1 - (X : R⟦X⟧)) * (Combinatorics.generalizedEulerianPoly α β r n : R⟦X⟧)) *
          ((n : R⟦X⟧) + 1) := by
      rw [Polynomial.coe_mul, Polynomial.coe_mul, Polynomial.coe_C, Polynomial.coe_sub,
        Polynomial.coe_one, Polynomial.coe_X, map_mul, hn1]; ring
    rw [hcoe, rat_factorial_succ_smul_aux]

/-- Shift identity in $r$ by step $\beta$ for `PowerSeries.bivarEulerianEGF`:
$E(t, z; r) - t\, E(t, z; r + \beta) = (1 - t)\, e_\alpha^r((1 - t) z)$. -/
theorem bivarEulerianEGF_sub_X_mul_add_beta (α β r : R) :
    bivarEulerianEGF α β r - C (X : R⟦X⟧) * bivarEulerianEGF α β (r + β) =
      C (1 - X : R⟦X⟧) * rescale (1 - X : R⟦X⟧) (map (C : R →+* R⟦X⟧) (degExp α r)) := by
  ext1 n
  rw [map_sub, coeff_C_mul, coeff_bivarEulerianEGF, coeff_bivarEulerianEGF, mul_smul_comm,
    ← smul_sub, coeff_C_mul, coeff_rescale, coeff_map, coeff_degExp]
  have hpoly : (Combinatorics.generalizedEulerianPoly α β r n : R⟦X⟧) -
        (X : R⟦X⟧) * (Combinatorics.generalizedEulerianPoly α β (r + β) n : R⟦X⟧) =
      C (degenerateDescFactorial α r n) * (1 - (X : R⟦X⟧)) ^ (n + 1) := by
    simpa only [Polynomial.coe_sub, Polynomial.coe_mul, Polynomial.coe_X, Polynomial.coe_C,
      Polynomial.coe_pow, Polynomial.coe_one] using
      congrArg (fun p : R[X] ↦ (p : R⟦X⟧))
        (Combinatorics.generalizedEulerianPoly_sub_X_mul_add_beta α β r n)
  rw [hpoly, ← mul_assoc, ← pow_succ', Algebra.smul_def, Algebra.smul_def,
    IsScalarTower.algebraMap_apply ℚ R R⟦X⟧, ← C_eq_algebraMap, map_mul]; ring

end FormalEGF
end PowerSeries

/-! ### Complex analytic bivariate generating series -/

namespace Complex

/-- Analytic row-polynomial convergent generating series for generalized Eulerian numbers
whenever $\alpha \ne 0$, $\lVert z \rVert < R$, $\lVert \alpha (1 - t) \rVert R \le 1$, and
$1 - t (1 + \alpha w - \alpha t w)^{\beta/\alpha} \ne 0$ for $\lVert w \rVert < R$. -/
theorem hasSum_bivarEulerian_div_factorial {α β r t z : ℂ} {R : ℝ} (hα : α ≠ 0)
    (hzR : ‖z‖ < R) (hR : ‖α * (1 - t)‖ * R ≤ 1)
    (hden : ∀ w ∈ Metric.ball (0 : ℂ) R, 1 - t * (1 + α * w - α * t * w) ^ (β / α) ≠ 0) :
    HasSum
      (fun n : ℕ ↦ (∑ k ∈ Finset.range (n + 1),
        Combinatorics.generalizedEulerian α β r n k * t ^ k) * z ^ n / (n.factorial : ℂ))
      ((1 - t) * (1 + α * z - α * t * z) ^ (r / α) /
        (1 - t * (1 + α * z - α * t * z) ^ (β / α))) := by
  have hR0 : 0 < R := lt_of_le_of_lt (norm_nonneg z) hzR
  have ht1 : 1 - t ≠ 0 := by simpa using hden 0 (Metric.mem_ball_self hR0)
  have ht_pos : 0 < ‖1 - t‖ := norm_pos_iff.mpr ht1
  have hz' : ‖(1 - t) * z‖ < ‖1 - t‖ * R := by
    rw [norm_mul]; exact mul_lt_mul_of_pos_left hzR ht_pos
  have hR' : ‖α‖ * (‖1 - t‖ * R) ≤ 1 := by rw [← mul_assoc, ← norm_mul]; exact hR
  have hden' : ∀ w' ∈ Metric.ball (0 : ℂ) (‖1 - t‖ * R),
      1 - (t / (1 - t)) * ((1 + α * w') ^ (β / α) - 1) ≠ 0 := by
    intro w' hw' hzero; rw [Metric.mem_ball, dist_zero_right] at hw'
    let w : ℂ := w' / (1 - t)
    have hw : w ∈ Metric.ball (0 : ℂ) R := by
      rw [Metric.mem_ball, dist_zero_right, norm_div]; exact (div_lt_iff₀' ht_pos).mpr hw'
    have hmul0 := congrArg ((1 - t) * ·) hzero
    have hsimp : (1 - t) * (1 - t / (1 - t) * ((1 + α * w') ^ (β / α) - 1)) =
        1 - t * (1 + α * w - α * t * w) ^ (β / α) := by
      have hexp : 1 + α * w' = 1 + α * w - α * t * w := by rw [← mul_div_cancel₀ w' ht1]; ring
      rw [hexp]; field_simp [ht1]; ring
    rw [hsimp, mul_zero] at hmul0; exact hden w hw hmul0
  have hSt := Complex.hasSum_bivarStirling_div_factorial (α := α) (β := β) (r := r)
    (t := t / (1 - t)) (z := (1 - t) * z) (R := ‖1 - t‖ * R) hα hz' hR' hden'
  have hval : (1 + α * ((1 - t) * z)) ^ (r / α) /
        (1 - t / (1 - t) * ((1 + α * ((1 - t) * z)) ^ (β / α) - 1)) =
      (1 - t) * (1 + α * z - α * t * z) ^ (r / α) /
        (1 - t * (1 + α * z - α * t * z) ^ (β / α)) := by
    have hexp : 1 + α * ((1 - t) * z) = 1 + α * z - α * t * z := by ring
    have hd : 1 - t * (1 + α * z - α * t * z) ^ (β / α) ≠ 0 :=
      hden z (by simpa [Metric.mem_ball] using hzR)
    have hd' : 1 - t / (1 - t) * ((1 + α * z - α * t * z) ^ (β / α) - 1) ≠ 0 := by
      rw [← hexp]; exact hden' ((1 - t) * z) (by simpa [Metric.mem_ball] using hz')
    rw [hexp]; field_simp [ht1, hd, hd']; ring
  rw [hval] at hSt; refine hSt.congr_fun fun n ↦ ?_
  have hpoly := congrArg (Polynomial.eval t)
    (Combinatorics.generalizedEulerianPoly_eq_sum_scaledGeneralizedStirling α β r n)
  rw [Combinatorics.generalizedEulerianPoly_def, Polynomial.eval_finsetSum,
    Polynomial.eval_finsetSum] at hpoly
  simp only [Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_sub, Polynomial.eval_one,
    Polynomial.eval_X, Polynomial.eval_C] at hpoly
  refine congrArg (· / (n.factorial : ℂ)) ?_
  rw [mul_pow, ← mul_assoc]
  refine congrArg (· * z ^ n) ?_
  rw [hpoly, Finset.sum_mul]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hjn : j ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  have hexp : (1 - t) ^ n = (1 - t) ^ j * (1 - t) ^ (n - j) := by
    rw [← pow_add, Nat.add_sub_of_le hjn]
  have hdiv : (t / (1 - t)) ^ j * (1 - t) ^ j = t ^ j := by
    rw [← mul_pow, div_mul_cancel₀ t ht1]
  rw [hexp, ← hdiv]; ring

/-- Removable-singularity evaluation of the complex bivariate Eulerian series at $t = 1$ when
$\lVert \beta z \rVert < 1$. -/
theorem hasSum_bivarEulerian_one_div_factorial {α β r z : ℂ} (hz : ‖β * z‖ < 1) :
    HasSum
      (fun n : ℕ ↦ (∑ k ∈ Finset.range (n + 1), Combinatorics.generalizedEulerian α β r n k) *
        z ^ n / (n.factorial : ℂ))
      ((1 - β * z)⁻¹) := by
  refine (hasSum_geometric_of_norm_lt_one hz).congr_fun fun n ↦ ?_
  have hn0 : (n.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  rw [Combinatorics.sum_generalizedEulerian, mul_pow]; field_simp [hn0]

end Complex

/-! ### Non-vacuity witness -/

namespace Combinatorics

/-- Non-vacuity witness on $\mathbb{Q}$ and $(\mathbb{Q}\llbracket X \rrbracket)\llbracket X
\rrbracket$: exhibits concrete evaluations and strict parameter separation on numbers, row
polynomials, and bivariate formal EGFs. -/
theorem exists_generalizedEulerian_witness :
    Nontrivial ℚ ∧ Nontrivial (ℚ⟦X⟧)⟦X⟧ ∧
      generalizedEulerian (1 : ℚ) 2 1 2 1 = 6 ∧
      generalizedEulerian (0 : ℚ) 1 1 3 1 = 4 ∧
      generalizedEulerianPoly (1 : ℚ) 2 1 2 ≠ generalizedEulerianPoly (0 : ℚ) 1 1 2 ∧
      PowerSeries.bivarEulerianEGF (1 : ℚ) 2 1 ≠ PowerSeries.bivarEulerianEGF (0 : ℚ) 1 1 := by
  have h1 : generalizedEulerian (1 : ℚ) 2 1 2 1 = 6 := by
    simp only [generalizedEulerian_succ_succ, generalizedEulerian_succ_zero,
      generalizedEulerian_zero_zero, generalizedEulerian_zero_succ]; norm_num
  have h2 : generalizedEulerian (0 : ℚ) 1 1 3 1 = 4 := by
    simp only [generalizedEulerian_succ_succ, generalizedEulerian_succ_zero,
      generalizedEulerian_zero_zero, generalizedEulerian_zero_succ]; norm_num
  have h011 : generalizedEulerian (0 : ℚ) 1 1 2 1 = 1 := by
    simp only [generalizedEulerian_succ_succ, generalizedEulerian_succ_zero,
      generalizedEulerian_zero_zero, generalizedEulerian_zero_succ]; norm_num
  refine ⟨inferInstance, inferInstance, h1, h2, fun heq ↦ ?_, fun heq ↦ ?_⟩
  · have hc := congrArg (fun p : ℚ[X] ↦ p.coeff 1) heq
    simp only [coeff_generalizedEulerianPoly] at hc; rw [h1, h011] at hc; norm_num at hc
  · have hc := congrArg (fun S ↦ PowerSeries.coeff 1 (PowerSeries.coeff 2 S)) heq
    simp only [PowerSeries.coeff_coeff_bivarEulerianEGF] at hc
    rw [h1, h011] at hc; norm_num [Algebra.smul_def] at hc

end Combinatorics
