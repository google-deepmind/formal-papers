module

public import PaperLib.Combinatorics.Enumerative.DegenerateBell
public import PaperLib.Combinatorics.Enumerative.RStirling

import PaperLib.Combinatorics.Enumerative.StirlingGenerating
import Mathlib.Analysis.Normed.Group.InfiniteSum
import Mathlib.Topology.Algebra.InfiniteSum.Real

/-!
# Degenerate $r$-Stirling Numbers of the Second Kind and Degenerate $r$-Bell Polynomials

Algebraic, polynomial, formal power-series, and real-analytic theory of Carlitz--Broder degenerate
$r$-Stirling numbers of the second kind $S_{2, \lambda}^{(r)}(n + r, k + r)$ and degenerate
$r$-Bell polynomials $\mathrm{Bel}_{n, \lambda}^{(r)}(x)$ over commutative rings and commutative
$\mathbb{Q}$-algebras.

## Main declarations

- `PaperLib.degenerateRStirlingSecondAux`, `PaperLib.degenerateRStirlingSecondAux_def`,
  `PaperLib.degenerateRStirlingSecondAux_zero_zero`,
  `PaperLib.degenerateRStirlingSecondAux_zero_succ`,
  `PaperLib.degenerateRStirlingSecondAux_succ_zero`,
  `PaperLib.degenerateRStirlingSecondAux_succ_succ`,
  `PaperLib.degenerateRStirlingSecondAux_eq_zero_of_lt`,
  `PaperLib.degenerateRStirlingSecondAux_self`,
  `PaperLib.degenerateRStirlingSecondAux_zero_right`,
  `PaperLib.degenerateRStirlingSecondAux_zero_left`,
  `PaperLib.degenerateRStirlingSecondAux_zero_lam`,
  `PaperLib.RingHom.map_degenerateRStirlingSecondAux`:
  shifted degenerate $r$-Stirling numbers of the second kind, boundary evaluations, triangular
  recurrence, specializations, and ring homomorphism naturality.
- `PaperLib.degenerateDescFactorial_add_nat_eq_sum_degenerateRStirlingSecondAux`,
  `PaperLib.degenerateRStirlingSecondAux_eq_sum_degenerateStirlingSecond`,
  `PaperLib.factorial_mul_degenerateRStirlingSecondAux_eq_sum`: shifted falling-factorial basis
  expansion, convolution identity with `degenerateStirlingSecond`, and alternating binomial
  difference formula.
- `PaperLib.degenerateRStirlingSecond`, `PaperLib.degenerateRStirlingSecond_def`,
  `PaperLib.degenerateRStirlingSecond_add_add`,
  `PaperLib.degenerateRStirlingSecond_eq_zero_of_lt_left`,
  `PaperLib.degenerateRStirlingSecond_eq_zero_of_lt_right`,
  `PaperLib.degenerateRStirlingSecond_eq_zero_of_lt`,
  `PaperLib.degenerateRStirlingSecond_self_self`,
  `PaperLib.degenerateRStirlingSecond_zero_left`,
  `PaperLib.degenerateRStirlingSecond_zero_lam`,
  `PaperLib.RingHom.map_degenerateRStirlingSecond`:
  unshifted degenerate $r$-Stirling numbers of the second kind.
- `PaperLib.Polynomial.degenerateRBell`, `PaperLib.Polynomial.degenerateRBell_def`,
  `PaperLib.Polynomial.eval_degenerateRBell`, `PaperLib.Polynomial.coeff_degenerateRBell`,
  `PaperLib.degenerateRBellPoly`, `PaperLib.degenerateRBellPoly_def`,
  `PaperLib.degenerateRBellPoly_zero`, `PaperLib.degenerateRBellPoly_zero_left`,
  `PaperLib.degenerateRBellPoly_zero_lam`, `PaperLib.RingHom.map_degenerateRBellPoly`:
  degenerate $r$-Bell polynomials over commutative rings.
- `PaperLib.PowerSeries.degRStirlingSecondPow`, `PaperLib.PowerSeries.degRStirlingSecondPow_def`,
  `PaperLib.PowerSeries.coeff_degRStirlingSecondPow`,
  `PaperLib.PowerSeries.constantCoeff_degRStirlingSecondPow`,
  `PaperLib.PowerSeries.map_degRStirlingSecondPow`,
  `PaperLib.PowerSeries.degRStirlingSecondPow_zero_left`,
  `PaperLib.PowerSeries.degExp_one_sub_one_pow_mul_degExp`,
  `PaperLib.PowerSeries.degExp_mul_exp_C_mul_degExp_sub_one`: formal exponential generating series
  over commutative $\mathbb{Q}$-algebras.
- `PaperLib.Real.hasSum_degenerateRStirlingSecond_div_factorial`,
  `PaperLib.Real.hasSum_degenerateRBellPoly`, `PaperLib.Real.tsum_degenerateRBellPoly`:
  convergent real exponential generating functions.

## References

* Taekyun Kim, Dae San Kim, *Probabilistic degenerate r-Stirling numbers of the second and
  probabilistic degenerate r-Bell polynomials*, arXiv:2405.13323 (2024) (source licensed under
  CC BY 4.0).
-/

public section

open Finset
open scoped PowerSeries

namespace PaperLib

open Polynomial

/-! ### Shifted and guarded degenerate $r$-Stirling numbers of the second kind -/

section DegenerateRStirlingSecond

variable {A : Type*} [CommRing A]

/-- Shifted degenerate $r$-Stirling number of the second kind
$S_{2, \lambda}^{(r)}(n + r, k + r)$ over a commutative ring $A$, defined recursively by
$S_{2, \lambda}^{(r)}(r, r) = 1$, $S_{2, \lambda}^{(r)}(r, k + 1 + r) = 0$,
$S_{2, \lambda}^{(r)}(n + 1 + r, r) = (r - n\lambda)\, S_{2, \lambda}^{(r)}(n + r, r)$, and
$S_{2, \lambda}^{(r)}(n + 1 + r, k + 1 + r) =
(k + 1 + r - n\lambda)\, S_{2, \lambda}^{(r)}(n + r, k + 1 + r) +
S_{2, \lambda}^{(r)}(n + r, k + r)$. -/
def degenerateRStirlingSecondAux (lam : A) (r : ℕ) : ℕ → ℕ → A
  | 0, 0 => 1
  | 0, _ + 1 => 0
  | n + 1, 0 => ((r : A) - (n : A) * lam) * degenerateRStirlingSecondAux lam r n 0
  | n + 1, k + 1 =>
      ((k + 1 + r : A) - (n : A) * lam) * degenerateRStirlingSecondAux lam r n (k + 1) +
        degenerateRStirlingSecondAux lam r n k

/-- Pattern-matching characterization of `degenerateRStirlingSecondAux`. -/
theorem degenerateRStirlingSecondAux_def (lam : A) (r n k : ℕ) :
    degenerateRStirlingSecondAux lam r n k =
      match n, k with
      | 0, 0 => 1
      | 0, _ + 1 => 0
      | n + 1, 0 => ((r : A) - (n : A) * lam) * degenerateRStirlingSecondAux lam r n 0
      | n + 1, k + 1 =>
          ((k + 1 + r : A) - (n : A) * lam) * degenerateRStirlingSecondAux lam r n (k + 1) +
            degenerateRStirlingSecondAux lam r n k := by
  cases n <;> cases k <;> rfl

/-- Base value $S_{2, \lambda}^{(r)}(r, r) = 1$. -/
@[grind =] theorem degenerateRStirlingSecondAux_zero_zero (lam : A) (r : ℕ) :
    degenerateRStirlingSecondAux lam r 0 0 = 1 := by
  rfl

@[simp, grind =] theorem degenerateRStirlingSecondAux_zero_succ (lam : A) (r k : ℕ) :
    degenerateRStirlingSecondAux lam r 0 (k + 1) = 0 := by
  rfl

@[simp, grind =] theorem degenerateRStirlingSecondAux_succ_zero (lam : A) (r n : ℕ) :
    degenerateRStirlingSecondAux lam r (n + 1) 0 =
      ((r : A) - (n : A) * lam) * degenerateRStirlingSecondAux lam r n 0 := by
  rfl

@[simp, grind =] theorem degenerateRStirlingSecondAux_succ_succ (lam : A) (r n k : ℕ) :
    degenerateRStirlingSecondAux lam r (n + 1) (k + 1) =
      ((k + 1 + r : A) - (n : A) * lam) * degenerateRStirlingSecondAux lam r n (k + 1) +
        degenerateRStirlingSecondAux lam r n k := by
  rfl

/-- Vanishing of `degenerateRStirlingSecondAux lam r n k` above the diagonal ($n < k$). -/
theorem degenerateRStirlingSecondAux_eq_zero_of_lt (lam : A) (r : ℕ) :
    ∀ {n k : ℕ}, n < k → degenerateRStirlingSecondAux lam r n k = 0
  | _, 0, h => absurd h (Nat.not_lt_zero _)
  | 0, k + 1, _ => degenerateRStirlingSecondAux_zero_succ lam r k
  | n + 1, k + 1, h => by
    rw [degenerateRStirlingSecondAux_succ_succ,
      degenerateRStirlingSecondAux_eq_zero_of_lt lam r (Nat.lt_of_succ_lt_succ h),
      degenerateRStirlingSecondAux_eq_zero_of_lt lam r (Nat.lt_of_succ_lt h), mul_zero, add_zero]

@[simp, grind =] theorem degenerateRStirlingSecondAux_self (lam : A) (r n : ℕ) :
    degenerateRStirlingSecondAux lam r n n = 1 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [degenerateRStirlingSecondAux_succ_succ,
      degenerateRStirlingSecondAux_eq_zero_of_lt lam r n.lt_succ_self, mul_zero, zero_add, ih]

@[simp, grind =] theorem degenerateRStirlingSecondAux_zero_right (lam : A) (r n : ℕ) :
    degenerateRStirlingSecondAux lam r n 0 = degenerateDescFactorial lam (r : A) n := by
  induction n with
  | zero => simp
  | succ n ih => rw [degenerateRStirlingSecondAux_succ_zero, ih, degenerateDescFactorial_succ,
      mul_comm]

@[simp, grind =] theorem degenerateRStirlingSecondAux_zero_left (lam : A) (n k : ℕ) :
    degenerateRStirlingSecondAux lam 0 n k = degenerateStirlingSecond lam n k := by
  induction n generalizing k with
  | zero => cases k <;> simp
  | succ n ih =>
    cases k with
    | zero =>
      rw [degenerateRStirlingSecondAux_succ_zero, degenerateRStirlingSecondAux_zero_right]
      cases n <;> simp
    | succ k =>
      rw [degenerateRStirlingSecondAux_succ_succ, ih (k + 1), ih k,
        degenerateStirlingSecond_succ_succ]
      push_cast
      ring

@[simp, grind =] theorem degenerateRStirlingSecondAux_zero_lam (r n k : ℕ) :
    degenerateRStirlingSecondAux (0 : A) r n k = (Nat.rStirlingSecond r (n + r) (k + r) : A) := by
  rw [Nat.rStirlingSecond_add_add]
  induction n generalizing k with
  | zero => cases k <;> simp
  | succ n ih =>
    cases k with
    | zero =>
      rw [degenerateRStirlingSecondAux_succ_zero, ih 0, Nat.rStirlingSecondAux_succ_zero]
      simp
    | succ k =>
      rw [degenerateRStirlingSecondAux_succ_succ, ih (k + 1), ih k,
        Nat.rStirlingSecondAux_succ_succ]
      push_cast
      ring

/-- Ring homomorphisms preserve shifted degenerate $r$-Stirling numbers of the second kind. -/
theorem RingHom.map_degenerateRStirlingSecondAux {B : Type*} [CommRing B] (f : A →+* B)
    (lam : A) (r n k : ℕ) :
    f (degenerateRStirlingSecondAux lam r n k) = degenerateRStirlingSecondAux (f lam) r n k := by
  induction n generalizing k with
  | zero => cases k <;> simp
  | succ n ih =>
    cases k with
    | zero =>
      rw [degenerateRStirlingSecondAux_succ_zero, degenerateRStirlingSecondAux_succ_zero, map_mul,
        ih 0]
      simp
    | succ k => simp [ih (k + 1), ih k]

/-- Shifted falling Pochhammer basis expansion
$(x + r)_{n, \lambda} = \sum_{k=0}^{n} S_{2, \lambda}^{(r)}(n + r, k + r)\, (x)_{k}$
over any commutative ring $A$. -/
theorem degenerateDescFactorial_add_nat_eq_sum_degenerateRStirlingSecondAux (lam x : A) (r n : ℕ) :
    degenerateDescFactorial lam (x + (r : A)) n =
      ∑ k ∈ Finset.range (n + 1),
        degenerateRStirlingSecondAux lam r n k * (descPochhammer A k).eval x := by
  induction n with
  | zero => simp
  | succ n ih =>
    let s := degenerateRStirlingSecondAux lam r
    have hsplit : ∀ k ∈ Finset.range (n + 1),
        s n k * (descPochhammer A k).eval x * (x + (r : A) - (n : A) * lam) =
          s n k * (descPochhammer A (k + 1)).eval x +
            ((k + r : A) - (n : A) * lam) * s n k * (descPochhammer A k).eval x := by
      intro k _
      rw [descPochhammer_succ_right, _root_.Polynomial.eval_mul, _root_.Polynomial.eval_sub,
        _root_.Polynomial.eval_X, _root_.Polynomial.eval_natCast]
      ring
    rw [degenerateDescFactorial_succ, ih, Finset.sum_mul]
    change ∑ k ∈ Finset.range (n + 1),
        s n k * (descPochhammer A k).eval x * (x + (r : A) - (n : A) * lam) =
      ∑ k ∈ Finset.range (n + 2), s (n + 1) k * (descPochhammer A k).eval x
    rw [Finset.sum_congr rfl hsplit, Finset.sum_add_distrib, Finset.sum_range_succ _ n,
      Finset.sum_range_succ' _ n, Finset.sum_range_succ _ (n + 1), Finset.sum_range_succ' _ n]
    have htop : s (n + 1) (n + 1) * (descPochhammer A (n + 1)).eval x =
        s n n * (descPochhammer A (n + 1)).eval x := by
      dsimp only [s]
      rw [degenerateRStirlingSecondAux_self, degenerateRStirlingSecondAux_self]
    have hbot : (((0 : ℕ) : A) + (r : A) - (n : A) * lam) * s n 0 * (descPochhammer A 0).eval x =
        s (n + 1) 0 * (descPochhammer A 0).eval x := by
      dsimp only [s]
      rw [degenerateRStirlingSecondAux_succ_zero]
      simp
    have hmid :
        (∑ k ∈ Finset.range n, s n k * (descPochhammer A (k + 1)).eval x) +
          ∑ k ∈ Finset.range n,
            (((k + 1 : ℕ) + r : A) - (n : A) * lam) * s n (k + 1) *
              (descPochhammer A (k + 1)).eval x =
          ∑ k ∈ Finset.range n, s (n + 1) (k + 1) * (descPochhammer A (k + 1)).eval x := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      dsimp only [s]
      rw [degenerateRStirlingSecondAux_succ_succ]
      push_cast
      ring
    rw [htop, hbot, ← hmid]
    ring

/-- Convolution identity
$S_{2, \lambda}^{(r)}(n + r, k + r) =
\sum_{m=0}^{n} \binom{n}{m} (r)_{n - m, \lambda}\, S_{2, \lambda}(m, k)$
over any commutative ring $A$. -/
theorem degenerateRStirlingSecondAux_eq_sum_degenerateStirlingSecond (lam : A) (r n k : ℕ) :
    degenerateRStirlingSecondAux lam r n k =
      ∑ m ∈ Finset.range (n + 1),
        (n.choose m : A) * degenerateDescFactorial lam (r : A) (n - m) *
          degenerateStirlingSecond lam m k := by
  induction n generalizing k with
  | zero => cases k <;> simp
  | succ n ih =>
    let fr := degenerateDescFactorial lam (r : A)
    let st := fun m ↦ degenerateStirlingSecond lam m k
    have hpas :
        ∑ m ∈ Finset.range (n + 1), ((n + 1).choose (m + 1) : A) * fr (n - m) * st (m + 1) =
          (∑ m ∈ Finset.range (n + 1), (n.choose (m + 1) : A) * fr (n - m) * st (m + 1)) +
            ∑ m ∈ Finset.range (n + 1), (n.choose m : A) * fr (n - m) * st (m + 1) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      rw [Nat.choose_succ_succ n m, Nat.cast_add]
      ring
    have hshift :
        ((n + 1).choose 0 : A) * fr (n + 1) * st 0 +
            ∑ m ∈ Finset.range (n + 1), (n.choose (m + 1) : A) * fr (n - m) * st (m + 1) =
          ∑ m ∈ Finset.range (n + 1),
            (n.choose m : A) * fr (n - m) * st m * ((r : A) - ((n - m : ℕ) : A) * lam) := by
      rw [Finset.sum_range_succ' (fun m ↦
        (n.choose m : A) * fr (n - m) * st m * ((r : A) - ((n - m : ℕ) : A) * lam)) n]
      have htop :
          ((n + 1).choose 0 : A) * fr (n + 1) * st 0 =
            (n.choose 0 : A) * fr (n - 0) * st 0 * ((r : A) - ((n - 0 : ℕ) : A) * lam) := by
        dsimp only [fr]
        rw [Nat.sub_zero, degenerateDescFactorial_succ]
        simp
        ring
      have hrest :
          ∑ m ∈ Finset.range (n + 1), (n.choose (m + 1) : A) * fr (n - m) * st (m + 1) =
            ∑ m ∈ Finset.range n,
              (n.choose (m + 1) : A) * fr (n - (m + 1)) * st (m + 1) *
                ((r : A) - ((n - (m + 1) : ℕ) : A) * lam) := by
        rw [Finset.sum_range_succ _ n, Nat.choose_eq_zero_of_lt n.lt_succ_self, Nat.cast_zero,
          zero_mul, zero_mul, add_zero]
        refine Finset.sum_congr rfl fun m hm ↦ ?_
        have hmn : m < n := Finset.mem_range.mp hm
        rw [show n - m = (n - (m + 1)) + 1 by omega]
        dsimp only [fr]
        rw [degenerateDescFactorial_succ]
        ring
      rw [htop, hrest, add_comm]
    change degenerateRStirlingSecondAux lam r (n + 1) k =
      ∑ m ∈ Finset.range (n + 2), ((n + 1).choose m : A) * fr (n + 1 - m) * st m
    rw [Finset.sum_range_succ' (fun m ↦ ((n + 1).choose m : A) * fr (n + 1 - m) * st m) (n + 1)]
    simp only [Nat.sub_zero, Nat.succ_sub_succ_eq_sub]
    rw [hpas, add_comm ((∑ m ∈ Finset.range (n + 1), _) + _), ← add_assoc, hshift]
    cases k with
    | zero =>
      have hsum_ih :
          ∑ m ∈ Finset.range (n + 1),
              (n.choose m : A) * fr (n - m) * degenerateStirlingSecond lam m 0 = fr n := by
        rw [Finset.sum_eq_single 0]
        · simp
        · intro m _ hm0
          obtain ⟨m', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm0
          rw [degenerateStirlingSecond_succ_zero, mul_zero]
        · intro hmem
          exact absurd (Finset.mem_range.mpr (Nat.zero_lt_succ n)) hmem
      have hsum0 :
          ∑ m ∈ Finset.range (n + 1),
              (n.choose m : A) * fr (n - m) * st m * ((r : A) - ((n - m : ℕ) : A) * lam) =
            fr n * ((r : A) - (n : A) * lam) := by
        rw [Finset.sum_eq_single 0]
        · dsimp only [st]
          simp
        · intro m _ hm0
          obtain ⟨m', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm0
          dsimp only [st]
          rw [degenerateStirlingSecond_succ_zero, mul_zero, zero_mul]
        · intro hmem
          exact absurd (Finset.mem_range.mpr (Nat.zero_lt_succ n)) hmem
      have hsum1 :
          ∑ m ∈ Finset.range (n + 1), (n.choose m : A) * fr (n - m) * st (m + 1) = 0 := by
        refine Finset.sum_eq_zero fun m _ ↦ ?_
        dsimp only [st]
        rw [degenerateStirlingSecond_succ_zero, mul_zero]
      rw [hsum0, hsum1, degenerateRStirlingSecondAux_succ_zero, ih 0, hsum_ih]
      dsimp only [fr]
      ring
    | succ k =>
      have hst_succ : ∀ m, st (m + 1) =
          degenerateStirlingSecond lam m k +
            ((k + 1 : A) - (m : A) * lam) * st m := fun m ↦
        degenerateStirlingSecond_succ_succ lam m k
      have hB : ∑ m ∈ Finset.range (n + 1), (n.choose m : A) * fr (n - m) * st (m + 1) =
          (∑ m ∈ Finset.range (n + 1),
              (n.choose m : A) * fr (n - m) * degenerateStirlingSecond lam m k) +
            ∑ m ∈ Finset.range (n + 1),
              (n.choose m : A) * fr (n - m) * st m * ((k + 1 : A) - (m : A) * lam) := by
        simp_rw [hst_succ, mul_add, Finset.sum_add_distrib]
        congr 1
        exact Finset.sum_congr rfl fun m _ ↦ by ring
      have hcombine :
          (∑ m ∈ Finset.range (n + 1),
              (n.choose m : A) * fr (n - m) * st m * ((r : A) - ((n - m : ℕ) : A) * lam)) +
            ∑ m ∈ Finset.range (n + 1),
              (n.choose m : A) * fr (n - m) * st m * ((k + 1 : A) - (m : A) * lam) =
            ((k + 1 + r : A) - (n : A) * lam) *
              ∑ m ∈ Finset.range (n + 1), (n.choose m : A) * fr (n - m) * st m := by
        rw [← Finset.sum_add_distrib, Finset.mul_sum]
        refine Finset.sum_congr rfl fun m hm ↦ ?_
        have hmn : m ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
        have hcast : ((n - m : ℕ) : A) + (m : A) = (n : A) := by
          rw [← Nat.cast_add, Nat.sub_add_cancel hmn]
        linear_combination -(n.choose m : A) * fr (n - m) * st m * lam * hcast
      dsimp only [st, fr] at hshift hB hcombine ⊢
      rw [hB, degenerateRStirlingSecondAux_succ_succ, ih (k + 1), ih k]
      linear_combination -hcombine

/-- Factorial-cleared alternating-difference formula
$k!\, S_{2, \lambda}^{(r)}(n + r, k + r) =
\sum_{j=0}^{k} \binom{k}{j} (-1)^{k - j} (j + r)_{n, \lambda}$
over any commutative ring $A$. -/
theorem factorial_mul_degenerateRStirlingSecondAux_eq_sum (lam : A) (r n k : ℕ) :
    (k.factorial : A) * degenerateRStirlingSecondAux lam r n k =
      ∑ j ∈ Finset.range (k + 1),
        (k.choose j : A) * (-1 : A) ^ (k - j) *
          degenerateDescFactorial lam ((j + r : ℕ) : A) n := by
  symm
  calc ∑ j ∈ Finset.range (k + 1),
        (k.choose j : A) * (-1 : A) ^ (k - j) * degenerateDescFactorial lam ((j + r : ℕ) : A) n
      = ∑ j ∈ Finset.range (k + 1), (k.choose j : A) * (-1 : A) ^ (k - j) *
          ∑ m ∈ Finset.range (n + 1),
            (n.choose m : A) * degenerateDescFactorial lam (j : A) m *
              degenerateDescFactorial lam (r : A) (n - m) := by
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [Nat.cast_add, degenerateDescFactorial_add]
    _ = ∑ m ∈ Finset.range (n + 1),
          (n.choose m : A) * degenerateDescFactorial lam (r : A) (n - m) *
            ∑ j ∈ Finset.range (k + 1),
              (k.choose j : A) * (-1 : A) ^ (k - j) * degenerateDescFactorial lam (j : A) m := by
        simp_rw [Finset.mul_sum]
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun m _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
    _ = ∑ m ∈ Finset.range (n + 1),
          (n.choose m : A) * degenerateDescFactorial lam (r : A) (n - m) *
            ((k.factorial : A) * degenerateStirlingSecond lam m k) := by
        refine Finset.sum_congr rfl fun m _ ↦ ?_
        rw [factorial_mul_degenerateStirlingSecond_eq_sum]
    _ = (k.factorial : A) * degenerateRStirlingSecondAux lam r n k := by
        rw [degenerateRStirlingSecondAux_eq_sum_degenerateStirlingSecond, Finset.mul_sum]
        exact Finset.sum_congr rfl fun _ _ ↦ by ring

/-- The degenerate $r$-Stirling number of the second kind $S_{2, \lambda}^{(r)}(n, k)$ over a
commutative ring $A$ (vanishing when $n < r$ or $k < r$). -/
def degenerateRStirlingSecond (lam : A) (r n k : ℕ) : A :=
  if r ≤ n ∧ r ≤ k then degenerateRStirlingSecondAux lam r (n - r) (k - r) else 0

/-- Definitional unfolding of `degenerateRStirlingSecond`. -/
theorem degenerateRStirlingSecond_def (lam : A) (r n k : ℕ) :
    degenerateRStirlingSecond lam r n k =
      if r ≤ n ∧ r ≤ k then degenerateRStirlingSecondAux lam r (n - r) (k - r) else 0 := by
  rfl

@[simp, grind =] theorem degenerateRStirlingSecond_add_add (lam : A) (r n k : ℕ) :
    degenerateRStirlingSecond lam r (n + r) (k + r) = degenerateRStirlingSecondAux lam r n k := by
  rw [degenerateRStirlingSecond_def]
  split_ifs with h
  · rw [Nat.add_sub_cancel, Nat.add_sub_cancel]
  · exact absurd ⟨Nat.le_add_left r n, Nat.le_add_left r k⟩ h

/-- Vanishing of `degenerateRStirlingSecond lam r n k` when $n < r$. -/
theorem degenerateRStirlingSecond_eq_zero_of_lt_left (lam : A) {r n k : ℕ} (h : n < r) :
    degenerateRStirlingSecond lam r n k = 0 := by
  rw [degenerateRStirlingSecond_def]
  split_ifs with hle
  · exact absurd hle.1 (Nat.not_le_of_gt h)
  · rfl

/-- Vanishing of `degenerateRStirlingSecond lam r n k` when $k < r$. -/
theorem degenerateRStirlingSecond_eq_zero_of_lt_right (lam : A) {r n k : ℕ} (h : k < r) :
    degenerateRStirlingSecond lam r n k = 0 := by
  rw [degenerateRStirlingSecond_def]
  split_ifs with hle
  · exact absurd hle.2 (Nat.not_le_of_gt h)
  · rfl

/-- Vanishing of `degenerateRStirlingSecond lam r n k` above the diagonal ($n < k$). -/
theorem degenerateRStirlingSecond_eq_zero_of_lt (lam : A) (r : ℕ) {n k : ℕ} (h : n < k) :
    degenerateRStirlingSecond lam r n k = 0 := by
  rw [degenerateRStirlingSecond_def]
  split_ifs with hle
  · exact degenerateRStirlingSecondAux_eq_zero_of_lt lam r (by omega)
  · rfl

@[simp, grind =] theorem degenerateRStirlingSecond_self_self (lam : A) (r : ℕ) :
    degenerateRStirlingSecond lam r r r = 1 := by
  simpa using degenerateRStirlingSecond_add_add lam r 0 0

@[simp, grind =] theorem degenerateRStirlingSecond_zero_left (lam : A) (n k : ℕ) :
    degenerateRStirlingSecond lam 0 n k = degenerateStirlingSecond lam n k := by
  simpa using degenerateRStirlingSecond_add_add lam 0 n k

@[simp, grind =] theorem degenerateRStirlingSecond_zero_lam (r n k : ℕ) :
    degenerateRStirlingSecond (0 : A) r n k = (Nat.rStirlingSecond r n k : A) := by
  by_cases h : r ≤ n ∧ r ≤ k
  · obtain ⟨a, rfl⟩ := Nat.exists_eq_add_of_le' h.1
    obtain ⟨b, rfl⟩ := Nat.exists_eq_add_of_le' h.2
    simp
  · simp [degenerateRStirlingSecond_def, Nat.rStirlingSecond_def, h]

/-- Ring homomorphisms preserve `degenerateRStirlingSecond`. -/
theorem RingHom.map_degenerateRStirlingSecond {B : Type*} [CommRing B] (f : A →+* B)
    (lam : A) (r n k : ℕ) :
    f (degenerateRStirlingSecond lam r n k) = degenerateRStirlingSecond (f lam) r n k := by
  rw [degenerateRStirlingSecond_def, degenerateRStirlingSecond_def]
  split_ifs
  · exact RingHom.map_degenerateRStirlingSecondAux f lam r (n - r) (k - r)
  · exact map_zero f

end DegenerateRStirlingSecond

/-! ### Degenerate $r$-Bell polynomials -/

section DegenerateRBell

variable (A : Type*) [CommRing A]

/-- The degenerate $r$-Bell polynomial
$\mathrm{Bel}_{n, \lambda}^{(r)}(X) = \sum_{k=0}^{n} S_{2, \lambda}^{(r)}(n + r, k + r)\, X^k \in
A[X]$ over a commutative ring $A$. -/
noncomputable def Polynomial.degenerateRBell (lam : A) (r n : ℕ) : A[X] :=
  ∑ k ∈ Finset.range (n + 1), C (degenerateRStirlingSecondAux lam r n k) * X ^ k

/-- Unfolding identity for `PaperLib.Polynomial.degenerateRBell`. -/
theorem Polynomial.degenerateRBell_def (lam : A) (r n : ℕ) :
    Polynomial.degenerateRBell A lam r n =
      ∑ k ∈ Finset.range (n + 1), C (degenerateRStirlingSecondAux lam r n k) * X ^ k := by
  rfl

variable {A}

/-- The degenerate $r$-Bell polynomial
$\mathrm{Bel}_{n, \lambda}^{(r)}(x) = \sum_{k=0}^{n} S_{2, \lambda}^{(r)}(n + r, k + r)\, x^k$
in a commutative ring $A$. -/
def degenerateRBellPoly (lam : A) (r : ℕ) (x : A) (n : ℕ) : A :=
  ∑ k ∈ Finset.range (n + 1), degenerateRStirlingSecondAux lam r n k * x ^ k

/-- Unfolding identity for `degenerateRBellPoly`. -/
theorem degenerateRBellPoly_def (lam : A) (r : ℕ) (x : A) (n : ℕ) :
    degenerateRBellPoly lam r x n =
      ∑ k ∈ Finset.range (n + 1), degenerateRStirlingSecondAux lam r n k * x ^ k := by
  rfl

@[simp, grind =] theorem Polynomial.eval_degenerateRBell (lam : A) (r : ℕ) (x : A) (n : ℕ) :
    (Polynomial.degenerateRBell A lam r n).eval x = degenerateRBellPoly lam r x n := by
  simp [Polynomial.degenerateRBell_def, degenerateRBellPoly_def, _root_.Polynomial.eval_finsetSum]

@[simp, grind =] theorem Polynomial.coeff_degenerateRBell (lam : A) (r n k : ℕ) :
    (Polynomial.degenerateRBell A lam r n).coeff k = degenerateRStirlingSecondAux lam r n k := by
  rw [Polynomial.degenerateRBell_def, finsetSum_coeff]
  simp_rw [coeff_C_mul, coeff_X_pow, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq,
    Finset.mem_range]
  split_ifs with hk
  · rfl
  · exact (degenerateRStirlingSecondAux_eq_zero_of_lt lam r (by omega)).symm

@[simp, grind =] theorem degenerateRBellPoly_zero (lam : A) (r : ℕ) (x : A) :
    degenerateRBellPoly lam r x 0 = 1 := by
  simp [degenerateRBellPoly_def]

@[simp, grind =] theorem degenerateRBellPoly_zero_left (lam : A) (x : A) (n : ℕ) :
    degenerateRBellPoly lam 0 x n = degenerateBellPoly lam x n := by
  simp [degenerateRBellPoly_def, degenerateBellPoly_def]

@[simp, grind =] theorem degenerateRBellPoly_zero_lam (r : ℕ) (x : A) (n : ℕ) :
    degenerateRBellPoly (0 : A) r x n =
      ∑ k ∈ Finset.range (n + 1), (Nat.rStirlingSecond r (n + r) (k + r) : A) * x ^ k := by
  simp [degenerateRBellPoly_def]

/-- Ring homomorphisms preserve degenerate $r$-Bell polynomials. -/
theorem RingHom.map_degenerateRBellPoly {B : Type*} [CommRing B] (f : A →+* B)
    (lam : A) (r : ℕ) (x : A) (n : ℕ) :
    f (degenerateRBellPoly lam r x n) = degenerateRBellPoly (f lam) r (f x) n := by
  simp [degenerateRBellPoly_def, RingHom.map_degenerateRStirlingSecondAux]

end DegenerateRBell

end PaperLib

/-! ### Formal power-series generating identities -/

namespace PaperLib.PowerSeries

open _root_.PowerSeries

section DegRStirlingGenerating

variable (R : Type*) [CommRing R] [Algebra ℚ R]

/-- The $k$-th formal exponential generating series
$\sum_{n=0}^{\infty} \frac{S_{2, \lambda}^{(r)}(n + r, k + r)}{n!} X^n \in R\llbracket X \rrbracket$
of the degenerate $r$-Stirling numbers of the second kind over a commutative
$\mathbb{Q}$-algebra $R$. -/
def degRStirlingSecondPow (lam : R) (r k : ℕ) : R⟦X⟧ :=
  _root_.PowerSeries.mk fun n ↦
    algebraMap ℚ R (1 / (n.factorial : ℚ)) * degenerateRStirlingSecondAux lam r n k

variable {R}

/-- Unfolding identity for `PaperLib.PowerSeries.degRStirlingSecondPow`. -/
theorem degRStirlingSecondPow_def (lam : R) (r k : ℕ) :
    degRStirlingSecondPow R lam r k =
      _root_.PowerSeries.mk fun n ↦
        algebraMap ℚ R (1 / (n.factorial : ℚ)) * degenerateRStirlingSecondAux lam r n k := by
  rfl

@[simp, grind =] theorem coeff_degRStirlingSecondPow (lam : R) (r k n : ℕ) :
    coeff n (degRStirlingSecondPow R lam r k) =
      algebraMap ℚ R (1 / (n.factorial : ℚ)) * degenerateRStirlingSecondAux lam r n k := by
  exact coeff_mk _ _

@[simp] theorem constantCoeff_degRStirlingSecondPow (lam : R) (r k : ℕ) :
    constantCoeff (degRStirlingSecondPow R lam r k) = if k = 0 then 1 else 0 := by
  rw [← coeff_zero_eq_constantCoeff_apply, coeff_degRStirlingSecondPow]
  cases k <;> simp

@[simp] theorem map_degRStirlingSecondPow {S : Type*} [CommRing S] [Algebra ℚ S]
    (f : R →+* S) (lam : R) (r k : ℕ) :
    map f (degRStirlingSecondPow R lam r k) = degRStirlingSecondPow S (f lam) r k := by
  ext n
  simp [RingHom.map_rat_algebraMap, PaperLib.RingHom.map_degenerateRStirlingSecondAux]

@[simp] theorem degRStirlingSecondPow_zero_left (lam : R) (k : ℕ) :
    degRStirlingSecondPow R lam 0 k = degStirlingSecondPow R lam k := by
  ext n
  simp

private lemma inv_factorial_mul_inv_factorial_eq {n m : ℕ} (hm : m ≤ n) :
    algebraMap ℚ R (m.factorial : ℚ)⁻¹ * algebraMap ℚ R ((n - m).factorial : ℚ)⁻¹ =
      algebraMap ℚ R (n.factorial : ℚ)⁻¹ * (n.choose m : R) := by
  rw [← map_natCast (algebraMap ℚ R) (n.choose m), ← map_mul, ← map_mul]
  congr 1
  have hch : (n.choose m : ℚ) * (m.factorial : ℚ) * ((n - m).factorial : ℚ) =
      (n.factorial : ℚ) := by
    exact_mod_cast Nat.choose_mul_factorial_mul_factorial hm
  have hm0 : (m.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
  have hnm0 : ((n - m).factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (n - m))
  have hn0 : (n.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  field_simp [hm0, hnm0, hn0]
  linarith

/-- Exponential generating identity
$(e_\lambda(X) - 1)^k e_\lambda^r(X) =
k!\, \sum_{n=0}^{\infty} \frac{S_{2, \lambda}^{(r)}(n + r, k + r)}{n!} X^n$
over any commutative $\mathbb{Q}$-algebra $R$. -/
theorem degExp_one_sub_one_pow_mul_degExp (lam : R) (r k : ℕ) :
    (degExp lam 1 - 1) ^ k * degExp lam (r : R) =
      (k.factorial : R) • degRStirlingSecondPow R lam r k := by
  rw [degExp_one_sub_one_pow, smul_mul_assoc]
  congr 1
  ext n
  rw [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, coeff_degRStirlingSecondPow,
    degenerateRStirlingSecondAux_eq_sum_degenerateStirlingSecond, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m hm ↦ ?_
  have hmn : m ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
  rw [coeff_degStirlingSecondPow, coeff_degExp, Algebra.smul_def, one_div, one_div]
  have hq := inv_factorial_mul_inv_factorial_eq (R := R) hmn
  linear_combination
    degenerateStirlingSecond lam m k * degenerateDescFactorial lam (r : R) (n - m) * hq

/-- Formal exponential generating identity
$e_\lambda^r(X)\, \exp\!\bigl(x (e_\lambda(X) - 1)\bigr) =
\sum_{n=0}^{\infty} \mathrm{Bel}_{n, \lambda}^{(r)}(x) \frac{X^n}{n!}$
over any commutative $\mathbb{Q}$-algebra $R$. -/
theorem degExp_mul_exp_C_mul_degExp_sub_one (lam : R) (r : ℕ) (x : R) :
    degExp lam (r : R) * (exp R).subst (C x * (degExp lam 1 - 1)) =
      _root_.PowerSeries.mk fun n ↦
        algebraMap ℚ R (1 / (n.factorial : ℚ)) * degenerateRBellPoly lam r x n := by
  let u : R⟦X⟧ := C x * (degExp lam 1 - 1)
  ext n
  rw [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, coeff_mk]
  have hterm : ∀ m ∈ Finset.range (n + 1),
      coeff m (degExp lam (r : R)) * coeff (n - m) ((exp R).subst u) =
        algebraMap ℚ R (1 / (n.factorial : ℚ)) *
          ((n.choose m : R) * degenerateDescFactorial lam (r : R) m *
            degenerateBellPoly lam x (n - m)) := by
    intro m hm
    have hmn : m ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
    rw [coeff_degExp, Algebra.smul_def, exp_C_mul_degExp_sub_one, coeff_mk, one_div, one_div]
    have hq := inv_factorial_mul_inv_factorial_eq (R := R) hmn
    linear_combination degenerateDescFactorial lam (r : R) m * degenerateBellPoly lam x (n - m) * hq
  rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum]
  congr 1
  simp only [degenerateBellPoly_def, degenerateRBellPoly_def,
    degenerateRStirlingSecondAux_eq_sum_degenerateStirlingSecond]
  calc ∑ m ∈ Finset.range (n + 1),
        (n.choose m : R) * degenerateDescFactorial lam (r : R) m *
          ∑ k ∈ Finset.range (n - m + 1), degenerateStirlingSecond lam (n - m) k * x ^ k
      = ∑ m ∈ Finset.range (n + 1),
          (n.choose m : R) * degenerateDescFactorial lam (r : R) m *
            ∑ k ∈ Finset.range (n + 1), degenerateStirlingSecond lam (n - m) k * x ^ k := by
        refine Finset.sum_congr rfl fun m _ ↦ congrArg _ ?_
        refine Finset.sum_subset (Finset.range_mono (by omega)) fun k _ hk ↦ ?_
        have hlt : n - m < k := by simp only [Finset.mem_range, not_lt] at hk; omega
        rw [degenerateStirlingSecond_eq_zero_of_lt lam hlt, zero_mul]
    _ = ∑ k ∈ Finset.range (n + 1),
          (∑ m ∈ Finset.range (n + 1),
            (n.choose m : R) * degenerateDescFactorial lam (r : R) m *
              degenerateStirlingSecond lam (n - m) k) * x ^ k := by
        simp_rw [Finset.mul_sum, Finset.sum_mul]
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun m _ ↦ by ring
    _ = ∑ k ∈ Finset.range (n + 1),
          (∑ m ∈ Finset.range (n + 1),
            (n.choose m : R) * degenerateDescFactorial lam (r : R) (n - m) *
              degenerateStirlingSecond lam m k) * x ^ k := by
        refine Finset.sum_congr rfl fun k _ ↦ congrArg (· * x ^ k) ?_
        rw [← Finset.sum_range_reflect (fun m ↦
          (n.choose m : R) * degenerateDescFactorial lam (r : R) (n - m) *
            degenerateStirlingSecond lam m k) (n + 1)]
        refine Finset.sum_congr rfl fun m hm ↦ ?_
        have hmn : m ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
        rw [Nat.add_sub_cancel, Nat.choose_symm hmn, Nat.sub_sub_self hmn]

end DegRStirlingGenerating

end PaperLib.PowerSeries

/-! ### Convergent real exponential generating functions -/

namespace PaperLib.Real

private lemma degenerateRStirlingSecondAux_nonneg_of_nonpos {lam : ℝ} (hlam : lam ≤ 0)
    (r n k : ℕ) :
    0 ≤ degenerateRStirlingSecondAux lam r n k := by
  induction n generalizing k with
  | zero => cases k <;> simp
  | succ n ih =>
    cases k with
    | zero =>
      rw [degenerateRStirlingSecondAux_succ_zero]
      have h1 : (n : ℝ) * lam ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg n) hlam
      have h2 : (0 : ℝ) ≤ (r : ℝ) := Nat.cast_nonneg r
      exact mul_nonneg (by linarith) (ih 0)
    | succ k =>
      rw [degenerateRStirlingSecondAux_succ_succ]
      refine add_nonneg (mul_nonneg ?_ (ih (k + 1))) (ih k)
      have h1 : (n : ℝ) * lam ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg n) hlam
      have h2 : (0 : ℝ) ≤ (k : ℝ) + 1 + (r : ℝ) := by positivity
      linarith

private lemma abs_degenerateRStirlingSecondAux_le (lam : ℝ) (r n k : ℕ) :
    |degenerateRStirlingSecondAux lam r n k| ≤ degenerateRStirlingSecondAux (-|lam|) r n k := by
  induction n generalizing k with
  | zero => cases k <;> simp
  | succ n ih =>
    have hmul_nonpos : (n : ℝ) * (-|lam|) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg n) (neg_nonpos.mpr (abs_nonneg lam))
    cases k with
    | zero =>
      rw [degenerateRStirlingSecondAux_succ_zero, degenerateRStirlingSecondAux_succ_zero, abs_mul]
      have hfac : 0 ≤ (r : ℝ) - (n : ℝ) * (-|lam|) := by
        have hr : (0 : ℝ) ≤ (r : ℝ) := Nat.cast_nonneg r
        linarith
      refine mul_le_mul ?_ (ih 0) (abs_nonneg _) hfac
      calc |(r : ℝ) - (n : ℝ) * lam|
          ≤ |(r : ℝ)| + |((n : ℝ) * lam)| := abs_sub _ _
        _ = (r : ℝ) - (n : ℝ) * (-|lam|) := by
          rw [abs_of_nonneg (Nat.cast_nonneg r), abs_mul, abs_of_nonneg (Nat.cast_nonneg n)]
          ring
    | succ k =>
      rw [degenerateRStirlingSecondAux_succ_succ, degenerateRStirlingSecondAux_succ_succ]
      refine le_trans (abs_add_le _ _) (add_le_add ?_ (ih k))
      rw [abs_mul]
      have hfac : 0 ≤ (k + 1 + r : ℝ) - (n : ℝ) * (-|lam|) := by
        have hkr : (0 : ℝ) ≤ (k + 1 + r : ℝ) := by positivity
        linarith
      refine mul_le_mul ?_ (ih (k + 1)) (abs_nonneg _) hfac
      calc |(k + 1 + r : ℝ) - (n : ℝ) * lam|
          ≤ |(k + 1 + r : ℝ)| + |((n : ℝ) * lam)| := abs_sub _ _
        _ = (k + 1 + r : ℝ) - (n : ℝ) * (-|lam|) := by
          rw [abs_of_nonneg (by positivity), abs_mul, abs_of_nonneg (Nat.cast_nonneg n)]
          ring

/-- Convergent real exponential generating series
$\sum_{n=0}^{\infty} S_{2, \lambda}^{(r)}(n + r, k + r) \frac{t^n}{n!} =
\frac{(e_\lambda(t) - 1)^k e_\lambda^r(t)}{k!}$
for all $\lambda, t \in \mathbb{R}$ satisfying $|\lambda t| < 1$. -/
theorem hasSum_degenerateRStirlingSecond_div_factorial (lam : ℝ) (r k : ℕ) {t : ℝ}
    (ht : |lam * t| < 1) :
    HasSum
      (fun n : ℕ ↦ degenerateRStirlingSecondAux lam r n k * (t ^ n / (n.factorial : ℝ)))
      ((_root_.Real.degenerateExp lam 1 t - 1) ^ k * _root_.Real.degenerateExp lam (r : ℝ) t /
        (k.factorial : ℝ)) := by
  have hpos : 0 < 1 + lam * t := by linarith [(abs_lt.mp ht).1]
  have hdegpow : ∀ j : ℕ,
      (_root_.Real.degenerateExp lam 1 t) ^ j = _root_.Real.degenerateExp lam (j : ℝ) t := by
    intro j
    induction j with
    | zero => simp
    | succ j ih => rw [pow_succ, ih, ← _root_.Real.degenerateExp_add _ _ _ hpos, Nat.cast_succ]
  have hbin : (_root_.Real.degenerateExp lam 1 t - 1) ^ k *
        _root_.Real.degenerateExp lam (r : ℝ) t =
      ∑ j ∈ Finset.range (k + 1),
        ((k.choose j : ℝ) * (-1 : ℝ) ^ (k - j)) *
          _root_.Real.degenerateExp lam ((j + r : ℕ) : ℝ) t := by
    rw [sub_eq_add_neg, add_pow, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Nat.cast_add, _root_.Real.degenerateExp_add _ _ _ hpos, hdegpow]
    ring
  have hsum : HasSum (fun n : ℕ ↦ ∑ j ∈ Finset.range (k + 1),
        ((k.choose j : ℝ) * (-1 : ℝ) ^ (k - j)) *
          (degenerateDescFactorial lam ((j + r : ℕ) : ℝ) n * (t ^ n / (n.factorial : ℝ))))
      ((_root_.Real.degenerateExp lam 1 t - 1) ^ k * _root_.Real.degenerateExp lam (r : ℝ) t) := by
    rw [hbin]
    exact hasSum_sum fun j _ ↦ (_root_.Real.hasSum_degenerateExp ht).mul_left _
  have hterm : (fun n : ℕ ↦ ∑ j ∈ Finset.range (k + 1),
        ((k.choose j : ℝ) * (-1 : ℝ) ^ (k - j)) *
          (degenerateDescFactorial lam ((j + r : ℕ) : ℝ) n * (t ^ n / (n.factorial : ℝ)))) =
      fun n : ℕ ↦ (k.factorial : ℝ) *
        (degenerateRStirlingSecondAux lam r n k * (t ^ n / (n.factorial : ℝ))) := by
    funext n
    simp_rw [← mul_assoc]
    rw [← Finset.sum_mul, ← factorial_mul_degenerateRStirlingSecondAux_eq_sum lam r n k, mul_assoc]
  rw [hterm] at hsum
  have hk0 : (k.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
  simpa [mul_div_cancel_left₀ _ hk0] using hsum.div_const (k.factorial : ℝ)

/-- Convergent real exponential generating series
$\sum_{n=0}^{\infty} \mathrm{Bel}_{n, \lambda}^{(r)}(x) \frac{t^n}{n!} =
e_\lambda^r(t)\, \exp\!\bigl(x (e_\lambda(t) - 1)\bigr)$
for all $\lambda, x, t \in \mathbb{R}$ satisfying $|\lambda t| < 1$. -/
theorem hasSum_degenerateRBellPoly {lam : ℝ} (r : ℕ) (x : ℝ) {t : ℝ} (ht : |lam * t| < 1) :
    HasSum (fun n : ℕ ↦ degenerateRBellPoly lam r x n * (t ^ n / (n.factorial : ℝ)))
      (_root_.Real.degenerateExp lam (r : ℝ) t *
        _root_.Real.exp (x * (_root_.Real.degenerateExp lam 1 t - 1))) := by
  let mu : ℝ := -|lam|
  let f : ℕ × ℕ → ℝ := fun p ↦
    x ^ p.1 * (degenerateRStirlingSecondAux lam r p.2 p.1 * (t ^ p.2 / (p.2.factorial : ℝ)))
  let g : ℕ × ℕ → ℝ := fun p ↦
    |x| ^ p.1 * (degenerateRStirlingSecondAux mu r p.2 p.1 * (|t| ^ p.2 / (p.2.factorial : ℝ)))
  have hmu : |(mu * |t|)| < 1 := by simpa [mu, abs_mul] using ht
  have hg_nonneg : ∀ p : ℕ × ℕ, 0 ≤ g p := fun p ↦
    mul_nonneg (pow_nonneg (abs_nonneg x) _)
      (mul_nonneg
        (degenerateRStirlingSecondAux_nonneg_of_nonpos (neg_nonpos.mpr (abs_nonneg lam)) _ _ _)
        (div_nonneg (pow_nonneg (abs_nonneg t) _) (Nat.cast_nonneg _)))
  have hg_col : ∀ k : ℕ, HasSum (fun n ↦ g (k, n))
      (|x| ^ k * ((_root_.Real.degenerateExp mu 1 |t| - 1) ^ k *
        _root_.Real.degenerateExp mu (r : ℝ) |t| / (k.factorial : ℝ))) := fun k ↦
    (hasSum_degenerateRStirlingSecond_div_factorial mu r k hmu).mul_left (|x| ^ k)
  have hg_outer : HasSum (fun k : ℕ ↦ ∑' n, g (k, n))
      (_root_.Real.degenerateExp mu (r : ℝ) |t| *
        _root_.Real.exp (|x| * (_root_.Real.degenerateExp mu 1 |t| - 1))) := by
    have hexp :=
      (NormedSpace.expSeries_div_hasSum_exp
        (|x| * (_root_.Real.degenerateExp mu 1 |t| - 1))).mul_left
        (_root_.Real.degenerateExp mu (r : ℝ) |t|)
    rw [← _root_.Real.exp_eq_exp_ℝ] at hexp
    exact hexp.congr_fun fun k ↦ by rw [(hg_col k).tsum_eq, mul_pow]; ring
  have hg_sum : Summable g :=
    (summable_prod_of_nonneg hg_nonneg).mpr ⟨fun k ↦ (hg_col k).summable, hg_outer.summable⟩
  have hf_bound : ∀ p : ℕ × ℕ, ‖f p‖ ≤ g p := fun p ↦ by
    have hfac_abs : |(p.2.factorial : ℝ)| = (p.2.factorial : ℝ) := abs_of_nonneg (Nat.cast_nonneg _)
    rw [_root_.Real.norm_eq_abs, abs_mul, abs_mul, abs_pow, abs_div, abs_pow, hfac_abs]
    exact mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right (abs_degenerateRStirlingSecondAux_le lam r p.2 p.1)
        (by positivity))
      (pow_nonneg (abs_nonneg x) _)
  have hf_sum : Summable f := Summable.of_norm_bounded hg_sum hf_bound
  have hf_col : ∀ k : ℕ, HasSum (fun n ↦ f (k, n))
      (x ^ k * ((_root_.Real.degenerateExp lam 1 t - 1) ^ k *
        _root_.Real.degenerateExp lam (r : ℝ) t / (k.factorial : ℝ))) := fun k ↦
    (hasSum_degenerateRStirlingSecond_div_factorial lam r k ht).mul_left (x ^ k)
  have hf_outer : HasSum (fun k : ℕ ↦ ∑' n, f (k, n))
      (_root_.Real.degenerateExp lam (r : ℝ) t *
        _root_.Real.exp (x * (_root_.Real.degenerateExp lam 1 t - 1))) := by
    have hexp :=
      (NormedSpace.expSeries_div_hasSum_exp
        (x * (_root_.Real.degenerateExp lam 1 t - 1))).mul_left
        (_root_.Real.degenerateExp lam (r : ℝ) t)
    rw [← _root_.Real.exp_eq_exp_ℝ] at hexp
    exact hexp.congr_fun fun k ↦ by rw [(hf_col k).tsum_eq, mul_pow]; ring
  have hrow : ∀ n : ℕ, ∑' k : ℕ, f (k, n) =
      degenerateRBellPoly lam r x n * (t ^ n / (n.factorial : ℝ)) := fun n ↦ by
    rw [tsum_eq_sum (s := Finset.range (n + 1))]
    · rw [degenerateRBellPoly_def, Finset.sum_mul]
      exact Finset.sum_congr rfl fun k _ ↦ by dsimp only [f]; ring
    · intro k hk
      rw [Finset.mem_range, not_lt] at hk
      dsimp only [f]
      rw [degenerateRStirlingSecondAux_eq_zero_of_lt lam r (Nat.lt_of_succ_le hk), zero_mul,
        mul_zero]
  have hcomm : ∑' n : ℕ, ∑' k : ℕ, f (k, n) = ∑' k : ℕ, ∑' n : ℕ, f (k, n) :=
    hf_sum.tsum_comm' (fun k ↦ (hf_col k).summable) (fun n ↦ hf_sum.prod_symm.prod_factor n)
  have htarget : HasSum (fun n : ℕ ↦ ∑' k : ℕ, f (k, n))
      (_root_.Real.degenerateExp lam (r : ℝ) t *
        _root_.Real.exp (x * (_root_.Real.degenerateExp lam 1 t - 1))) := by
    have hprod := (hf_sum.prod_symm.prod).hasSum
    simp only [Prod.swap_prod_mk] at hprod
    rw [hcomm, hf_outer.tsum_eq] at hprod
    exact hprod
  exact htarget.congr_fun fun n ↦ (hrow n).symm

/-- `tsum` form
$e_\lambda^r(t)\, \exp\!\bigl(x (e_\lambda(t) - 1)\bigr) =
\sum_{n=0}^{\infty} \mathrm{Bel}_{n, \lambda}^{(r)}(x) \frac{t^n}{n!}$
for all $\lambda, x, t \in \mathbb{R}$ satisfying $|\lambda t| < 1$. -/
theorem tsum_degenerateRBellPoly {lam : ℝ} (r : ℕ) (x : ℝ) {t : ℝ} (ht : |lam * t| < 1) :
    _root_.Real.degenerateExp lam (r : ℝ) t *
        _root_.Real.exp (x * (_root_.Real.degenerateExp lam 1 t - 1)) =
      ∑' n : ℕ, degenerateRBellPoly lam r x n * (t ^ n / (n.factorial : ℝ)) :=
  (hasSum_degenerateRBellPoly r x ht).tsum_eq.symm

end PaperLib.Real

/-! ### Non-vacuity and separation witnesses -/

namespace PaperLib

private theorem exists_degenerateRStirling_witness :
    Nontrivial ℚ ∧ Nontrivial ℚ⟦X⟧ ∧
      degenerateRStirlingSecondAux (3 : ℚ) 2 1 0 = 2 ∧
      degenerateRStirlingSecondAux (3 : ℚ) 2 2 1 = 2 ∧
      degenerateRBellPoly (3 : ℚ) 2 1 2 = 1 ∧
      degenerateRStirlingSecondAux (3 : ℚ) 2 2 1 ≠
        degenerateRStirlingSecondAux (0 : ℚ) 2 2 1 ∧
      PaperLib.PowerSeries.degRStirlingSecondPow (ℚ) 3 2 1 ≠
        PaperLib.PowerSeries.degRStirlingSecondPow (ℚ) 0 2 1 := by
  have h10 : degenerateRStirlingSecondAux (3 : ℚ) 2 1 0 = 2 := by
    rw [degenerateRStirlingSecondAux_succ_zero, degenerateRStirlingSecondAux_zero_zero]
    norm_num
  have h11 : degenerateRStirlingSecondAux (3 : ℚ) 2 1 1 = 1 :=
    degenerateRStirlingSecondAux_self (3 : ℚ) 2 1
  have h20 : degenerateRStirlingSecondAux (3 : ℚ) 2 2 0 = -2 := by
    rw [degenerateRStirlingSecondAux_succ_zero, h10]
    norm_num
  have h21 : degenerateRStirlingSecondAux (3 : ℚ) 2 2 1 = 2 := by
    rw [degenerateRStirlingSecondAux_succ_succ, h11, h10]
    norm_num
  have h22 : degenerateRStirlingSecondAux (3 : ℚ) 2 2 2 = 1 :=
    degenerateRStirlingSecondAux_self (3 : ℚ) 2 2
  have hbell : degenerateRBellPoly (3 : ℚ) 2 1 2 = 1 := by
    rw [degenerateRBellPoly_def, Finset.sum_range_succ, Finset.sum_range_succ,
      Finset.sum_range_one, h20, h21, h22]
    norm_num
  have h0_10 : degenerateRStirlingSecondAux (0 : ℚ) 2 1 0 = 2 := by
    rw [degenerateRStirlingSecondAux_succ_zero, degenerateRStirlingSecondAux_zero_zero]
    norm_num
  have h0_21 : degenerateRStirlingSecondAux (0 : ℚ) 2 2 1 = 5 := by
    rw [degenerateRStirlingSecondAux_succ_succ, degenerateRStirlingSecondAux_self, h0_10]
    norm_num
  refine ⟨inferInstance, inferInstance, h10, h21, hbell, ?_, fun heq ↦ ?_⟩
  · rw [h21, h0_21]; norm_num
  · have h2 := congrArg (_root_.PowerSeries.coeff 2) heq
    rw [PaperLib.PowerSeries.coeff_degRStirlingSecondPow,
      PaperLib.PowerSeries.coeff_degRStirlingSecondPow, h21, h0_21] at h2
    norm_num at h2

end PaperLib
