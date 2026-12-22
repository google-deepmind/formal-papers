module

public import PaperLib.Combinatorics.Enumerative.RStirling
public import PaperLib.Combinatorics.Enumerative.StirlingGenerating
public import Mathlib.Algebra.Group.ForwardDiff

import Mathlib.Data.Nat.Choose.Vandermonde

/-!
# Carlitz's Weighted Stirling Numbers and Rahmani's Stirling-First Connection

This module develops Carlitz's weighted Stirling polynomials and numbers of the second kind
$S(n, i, x)$ over general semirings, commutative rings, and characteristic-zero fields, their
specialization to Broder's $r$-Stirling numbers $\genfrac{\{}{\}}{0pt}{}{n + r}{i + r}_r$ at
natural-number weights, their falling-Pochhammer, iterated forward-difference, and alternating-sum
characterizations, Rahmani's signed Stirling-first connection identities, alternating
factorial-binomial Stirling sums, and formal and complex exponential generating series.

## Main declarations

- `Polynomial.weightedStirlingSecond`, `weightedStirlingSecond`, `weightedStirlingSecond_succ_left`,
  `weightedStirlingSecond_add`, `Nat.rStirlingSecond_add_eq_sum_choose`,
  `weightedStirlingSecond_natCast_eq_rStirlingSecond`, `add_pow_eq_sum_weightedStirlingSecond`,
  `add_natCast_pow_eq_sum_weightedStirlingSecond`: Carlitz's weighted Stirling polynomials and
  numbers of the second kind, triangular recurrence, binomial addition, $r$-Stirling bridge, and
  falling Pochhammer expansions.
- `factorial_mul_weightedStirlingSecond_eq_alternating_sum`,
  `factorial_mul_weightedStirlingSecond_eq_fwdDiff_iter`,
  `weightedStirlingSecond_eq_alternating_sum`, `weightedStirlingSecond_eq_fwdDiff_iter`:
  Carlitz's alternating-sum and iterated forward-difference characterizations.
- `Nat.sum_signedStirlingFirst_mul_stirlingSecond_of_lt`,
  `Nat.sum_signedStirlingFirst_mul_stirlingSecond_add`,
  `Nat.sum_neg_one_pow_factorial_mul_choose_mul_stirlingSecond`: Rahmani's connection identity and
  the alternating factorial-binomial Stirling sum.
- `PowerSeries.weightedStirlingSecondSeries`, `PowerSeries.weightedStirlingSecondSeries_eq`,
  `Complex.hasSum_weightedStirlingSecond_div_factorial`,
  `Complex.hasSum_weightedStirlingSecond_add_div_factorial`,
  `Real.hasSum_weightedStirlingSecond_div_factorial`: formal, complex, and real exponential
  generating series.

## References

* Mohamed Amine Boutiche, Mohamed Mechacha, Mourad Rahmani, *Recurrences for values of the
  Hurwitz type poly-Bernoulli numbers and polynomials*, arXiv:2310.02762 (2023) (source licensed
  under CC BY 4.0).
-/

open Finset
open scoped Polynomial fwdDiff

/-! ### Carlitz's weighted Stirling polynomials and numbers of the second kind -/

namespace Polynomial

/-- Carlitz's weighted Stirling polynomial of the second kind
$S(n, i, X) = \sum_{m=0}^{n} \binom{n}{m} \genfrac{\{}{\}}{0pt}{}{m}{i} X^{n - m} \in R[X]$
over a semiring `R`. -/
@[expose] public noncomputable def weightedStirlingSecond (R : Type*) [Semiring R] (n i : ℕ) :
    R[X] :=
  ∑ m ∈ Finset.range (n + 1),
    Polynomial.C ((n.choose m * Nat.stirlingSecond m i : ℕ) : R) * Polynomial.X ^ (n - m)

/-- Definitional expansion of `Polynomial.weightedStirlingSecond`. -/
public theorem weightedStirlingSecond_def (R : Type*) [Semiring R] (n i : ℕ) :
    Polynomial.weightedStirlingSecond R n i =
      ∑ m ∈ Finset.range (n + 1),
        Polynomial.C ((n.choose m * Nat.stirlingSecond m i : ℕ) : R) * Polynomial.X ^ (n - m) :=
  rfl

/-- Ring homomorphisms preserve `Polynomial.weightedStirlingSecond`. -/
@[simp]
public theorem map_weightedStirlingSecond {R S : Type*} [Semiring R] [Semiring S] (f : R →+* S)
    (n i : ℕ) :
    (Polynomial.weightedStirlingSecond R n i).map f = Polynomial.weightedStirlingSecond S n i := by
  simp [weightedStirlingSecond_def, Polynomial.map_sum]

end Polynomial

/-- Carlitz's weighted Stirling number of the second kind $S(n, i, x) \in R$ at weight $x \in R$,
defined by evaluating `Polynomial.weightedStirlingSecond R n i` at `x`. -/
@[expose] public noncomputable def weightedStirlingSecond {R : Type*} [Semiring R] (n i : ℕ)
    (x : R) : R :=
  (Polynomial.weightedStirlingSecond R n i).eval x

/-- Evaluating `Polynomial.weightedStirlingSecond R n i` at `x` gives
`weightedStirlingSecond n i x`. -/
@[simp, grind =]
public theorem Polynomial.eval_weightedStirlingSecond {R : Type*} [Semiring R] (n i : ℕ) (x : R) :
    (Polynomial.weightedStirlingSecond R n i).eval x = _root_.weightedStirlingSecond n i x :=
  rfl

/-- Binomial-sum expansion
$S(n, i, x) = \sum_{m=0}^{n} \binom{n}{m} \genfrac{\{}{\}}{0pt}{}{m}{i} x^{n - m}$ of
`weightedStirlingSecond` over any semiring `R`. -/
public theorem weightedStirlingSecond_def {R : Type*} [Semiring R] (n i : ℕ) (x : R) :
    weightedStirlingSecond n i x = ∑ m ∈ Finset.range (n + 1),
      (n.choose m : R) * (Nat.stirlingSecond m i : R) * x ^ (n - m) := by
  rw [weightedStirlingSecond, Polynomial.weightedStirlingSecond_def, Polynomial.eval_finsetSum]
  exact Finset.sum_congr rfl fun m _ ↦ by
    rw [Polynomial.eval_C_mul, Polynomial.eval_X_pow, Nat.cast_mul, mul_assoc]

/-- Ring homomorphisms preserve `weightedStirlingSecond`. -/
public theorem RingHom.map_weightedStirlingSecond {R S : Type*} [Semiring R] [Semiring S]
    (f : R →+* S) (n i : ℕ) (x : R) :
    f (weightedStirlingSecond n i x) = weightedStirlingSecond n i (f x) := by
  simp only [weightedStirlingSecond_def, map_sum, map_mul, map_natCast, map_pow]

section WeightedStirlingSemiring
variable {R : Type*} [Semiring R]

/-- Carlitz's weighted Stirling numbers vanish above the main diagonal ($n < i$). -/
public theorem weightedStirlingSecond_eq_zero_of_lt {n i : ℕ} (h : n < i) (x : R) :
    weightedStirlingSecond n i x = 0 := by
  rw [weightedStirlingSecond_def]
  exact Finset.sum_eq_zero fun m hm ↦ by
    simp [Nat.stirlingSecond_eq_zero_of_lt
      (lt_of_le_of_lt (Nat.lt_succ_iff.1 (Finset.mem_range.1 hm)) h)]

/-- Zero-column evaluation $S(n, 0, x) = x^n$. -/
@[simp, grind =]
public theorem weightedStirlingSecond_zero_right (n : ℕ) (x : R) :
    weightedStirlingSecond n 0 x = x ^ n := by
  rw [weightedStirlingSecond_def, Finset.sum_range_succ']; simp

/-- Main-diagonal evaluation $S(n, n, x) = 1$. -/
@[simp, grind =]
public theorem weightedStirlingSecond_self (n : ℕ) (x : R) :
    weightedStirlingSecond n n x = 1 := by
  rw [weightedStirlingSecond_def, Finset.sum_range_succ, Finset.sum_eq_zero fun m hm ↦ by
    simp [Nat.stirlingSecond_eq_zero_of_lt (Finset.mem_range.1 hm)]]
  simp [Nat.stirlingSecond_self]

/-- At $x = 0$, $S(n, i, 0) = \genfrac{\{}{\}}{0pt}{}{n}{i}$. -/
@[simp, grind =]
public theorem weightedStirlingSecond_zero_eval (n i : ℕ) :
    weightedStirlingSecond n i (0 : R) = (Nat.stirlingSecond n i : R) := by
  rw [weightedStirlingSecond_def, Finset.sum_range_succ, Finset.sum_eq_zero fun m hm ↦ by
    simp [zero_pow (by have := Finset.mem_range.1 hm; omega : n - m ≠ 0)]]
  simp

/-- Successor-indexed triangular recurrence
$S(n + 1, i + 1, x) = S(n, i, x) + (x + i + 1)\, S(n, i + 1, x)$ over any semiring `R`. -/
public theorem weightedStirlingSecond_succ_succ (n i : ℕ) (x : R) :
    weightedStirlingSecond (n + 1) (i + 1) x =
      weightedStirlingSecond n i x + (x + (i + 1 : R)) * weightedStirlingSecond n (i + 1) x := by
  rw [weightedStirlingSecond_def (n + 1) (i + 1) x, Finset.sum_range_succ']
  simp only [Nat.stirlingSecond_zero_succ, Nat.cast_zero, mul_zero, zero_mul, add_zero,
    Nat.succ_sub_succ_eq_sub]
  have hsplit : ∑ m ∈ Finset.range (n + 1),
        ((n + 1).choose (m + 1) : R) * (Nat.stirlingSecond (m + 1) (i + 1) : R) * x ^ (n - m) =
      (∑ m ∈ Finset.range (n + 1),
          (n.choose m : R) * (Nat.stirlingSecond (m + 1) (i + 1) : R) * x ^ (n - m)) +
        ∑ m ∈ Finset.range (n + 1),
          (n.choose (m + 1) : R) * (Nat.stirlingSecond (m + 1) (i + 1) : R) * x ^ (n - m) := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun m _ ↦ by
      rw [Nat.choose_succ_succ n m, Nat.cast_add, add_mul, add_mul]
  have h1 : ∑ m ∈ Finset.range (n + 1),
        (n.choose m : R) * (Nat.stirlingSecond (m + 1) (i + 1) : R) * x ^ (n - m) =
      weightedStirlingSecond n i x + (i + 1 : R) * weightedStirlingSecond n (i + 1) x := by
    rw [weightedStirlingSecond_def, weightedStirlingSecond_def, Finset.mul_sum,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [Nat.stirlingSecond_succ_succ, Nat.cast_add, mul_add, add_mul, add_comm]
    congr 1
    have hnat := Nat.mul_left_comm (n.choose m) (i + 1) (Nat.stirlingSecond m (i + 1))
    simpa only [Nat.cast_mul, Nat.cast_add, Nat.cast_one, mul_assoc] using
      congrArg (fun k : ℕ ↦ (k : R) * x ^ (n - m)) hnat
  have h2 : ∑ m ∈ Finset.range (n + 1),
        (n.choose (m + 1) : R) * (Nat.stirlingSecond (m + 1) (i + 1) : R) * x ^ (n - m) =
      x * weightedStirlingSecond n (i + 1) x := by
    rw [Finset.sum_range_succ _ n, Nat.choose_succ_self n, Nat.cast_zero, zero_mul, zero_mul,
      add_zero, weightedStirlingSecond_def, Finset.mul_sum, Finset.sum_range_succ' _ n]
    simp only [Nat.stirlingSecond_zero_succ, Nat.cast_zero, mul_zero, zero_mul, add_zero]
    refine Finset.sum_congr rfl fun m hm ↦ ?_
    have hmn : m < n := Finset.mem_range.1 hm
    rw [show n - m = n - (m + 1) + 1 by omega, pow_succ', ← mul_assoc _ x, ← Nat.cast_mul,
      (Nat.cast_commute _ x).eq, Nat.cast_mul]
    simp only [mul_assoc]
  rw [hsplit, h1, h2, add_assoc, ← add_mul (i + 1 : R) x, add_comm (i + 1 : R) x]

/-- Triangular recurrence $S(n + 1, i, x) = S(n, i - 1, x) + (x + i)\, S(n, i, x)$ for $1 \le i$
over any semiring `R`. -/
public theorem weightedStirlingSecond_succ_left {n i : ℕ} (hi : 1 ≤ i) (x : R) :
    weightedStirlingSecond (n + 1) i x =
      weightedStirlingSecond n (i - 1) x + (x + (i : R)) * weightedStirlingSecond n i x := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' hi
  simpa [Nat.cast_add, Nat.cast_one] using weightedStirlingSecond_succ_succ n j x

end WeightedStirlingSemiring

/-- Binomial-Stirling expansion
$\genfrac{\{}{\}}{0pt}{}{n + r}{i + r}_r = \sum_{m=0}^{n} \binom{n}{m}
\genfrac{\{}{\}}{0pt}{}{m}{i} r^{n - m}$ for Broder's $r$-Stirling numbers of the second kind. -/
public theorem Nat.rStirlingSecond_add_eq_sum_choose (r n i : ℕ) :
    Nat.rStirlingSecond r (n + r) (i + r) =
      ∑ m ∈ Finset.range (n + 1), n.choose m * Nat.stirlingSecond m i * r ^ (n - m) := by
  suffices h : Nat.rStirlingSecond r (n + r) (i + r) = weightedStirlingSecond n i r by
    rw [h, weightedStirlingSecond_def]; simp
  induction n generalizing i with
  | zero =>
    rcases i with _ | i
    · simp
    · rw [zero_add, Nat.rStirlingSecond_eq_zero_of_lt (by omega : r < i + 1 + r),
        weightedStirlingSecond_eq_zero_of_lt (Nat.succ_pos i)]
  | succ n ih =>
    rcases i with _ | i
    · rw [zero_add, Nat.rStirlingSecond_self_left_eq_pow (Nat.le_add_left r (n + 1)),
        Nat.add_sub_cancel, weightedStirlingSecond_zero_right]
    · rw [show n + 1 + r = (n + r) + 1 by omega, show i + 1 + r = (i + r) + 1 by omega,
        Nat.rStirlingSecond_succ_succ (Nat.le_add_left r n), weightedStirlingSecond_succ_succ,
        ← ih i, ← ih (i + 1)]
      simp only [Nat.cast_id]
      ring_nf

section WeightedStirlingSpecializations
variable {R : Type*} [Semiring R]

/-- At natural-number weights $x = r$, Carlitz's weighted Stirling numbers coincide with Broder's
$r$-Stirling numbers: $S(n, i, r) = \genfrac{\{}{\}}{0pt}{}{n + r}{i + r}_r$. -/
public theorem weightedStirlingSecond_natCast_eq_rStirlingSecond (n i r : ℕ) :
    weightedStirlingSecond n i (r : R) = (Nat.rStirlingSecond r (n + r) (i + r) : R) := by
  rw [Nat.rStirlingSecond_add_eq_sum_choose, weightedStirlingSecond_def, Nat.cast_sum]
  exact Finset.sum_congr rfl fun m _ ↦ by push_cast; rfl

/-- At $x = 1$, $S(n, i, 1) = \genfrac{\{}{\}}{0pt}{}{n + 1}{i + 1}$. -/
@[simp, grind =]
public theorem weightedStirlingSecond_one_eval (n i : ℕ) :
    weightedStirlingSecond n i (1 : R) = (Nat.stirlingSecond (n + 1) (i + 1) : R) := by
  simpa [Nat.rStirlingSecond_one_left (Nat.succ_pos n) (Nat.succ_pos i)] using
    weightedStirlingSecond_natCast_eq_rStirlingSecond (R := R) n i 1

end WeightedStirlingSpecializations

section WeightedStirlingCommSemiring
variable {R : Type*} [CommSemiring R]

/-- Binomial addition theorem
$S(n, i, x + y) = \sum_{m=0}^{n} \binom{n}{m} S(m, i, x)\, y^{n - m}$ over any commutative
semiring `R`. -/
public theorem weightedStirlingSecond_add (n i : ℕ) (x y : R) :
    weightedStirlingSecond n i (x + y) =
      ∑ m ∈ Finset.range (n + 1),
        (n.choose m : R) * weightedStirlingSecond m i x * y ^ (n - m) := by
  let S₁ : Finset (Σ _ : ℕ, ℕ) := (Finset.range (n + 1)).sigma fun k ↦ Finset.range (n - k + 1)
  let S₂ : Finset (Σ _ : ℕ, ℕ) := (Finset.range (n + 1)).sigma fun m ↦ Finset.range (m + 1)
  let f₁ : (Σ _ : ℕ, ℕ) → R := fun p ↦ (n.choose p.1 : R) * (Nat.stirlingSecond p.1 i : R) *
    (x ^ p.2 * y ^ (n - p.1 - p.2) * ((n - p.1).choose p.2 : R))
  let f₂ : (Σ _ : ℕ, ℕ) → R := fun p ↦ (n.choose p.1 : R) *
    ((p.1.choose p.2 : R) * (Nat.stirlingSecond p.2 i : R) * x ^ (p.1 - p.2)) * y ^ (n - p.1)
  simp_rw [weightedStirlingSecond_def, add_pow, Finset.mul_sum, Finset.sum_mul]
  refine (Finset.sum_sigma (s := Finset.range (n + 1))
    (t := fun k ↦ Finset.range (n - k + 1)) f₁).symm.trans
    ((Finset.sum_bij (s := S₁) (t := S₂)
      (fun (p : Σ _ : ℕ, ℕ) _ ↦ (⟨p.1 + p.2, p.1⟩ : Σ _ : ℕ, ℕ)) ?_ ?_ ?_ ?_).trans
      (Finset.sum_sigma (s := Finset.range (n + 1)) (t := fun m ↦ Finset.range (m + 1)) f₂))
  · rintro ⟨k, j⟩ hp; obtain ⟨hk, hj⟩ := Finset.mem_sigma.1 hp; dsimp only [S₁, S₂] at hk hj ⊢
    have := Finset.mem_range.1 hk; have := Finset.mem_range.1 hj
    exact Finset.mem_sigma.2 ⟨Finset.mem_range.2 (by dsimp only; omega),
      Finset.mem_range.2 (by dsimp only; omega)⟩
  · rintro ⟨k₁, j₁⟩ _ ⟨k₂, j₂⟩ _ hEq; obtain ⟨hsum, hk⟩ := Sigma.mk.inj_iff.1 hEq
    obtain rfl : k₁ = k₂ := eq_of_heq hk; exact Sigma.ext rfl (heq_of_eq (Nat.add_left_cancel hsum))
  · rintro ⟨m, k⟩ hp; obtain ⟨hm, hk⟩ := Finset.mem_sigma.1 hp; dsimp only [S₁, S₂] at hm hk ⊢
    have hmn : m ≤ n := Nat.lt_succ_iff.1 (Finset.mem_range.1 hm)
    have hkm : k ≤ m := Nat.lt_succ_iff.1 (Finset.mem_range.1 hk)
    exact ⟨⟨k, m - k⟩, Finset.mem_sigma.2 ⟨Finset.mem_range.2 (by dsimp only; omega),
      Finset.mem_range.2 (by dsimp only; omega)⟩, Sigma.ext (Nat.add_sub_of_le hkm) HEq.rfl⟩
  · rintro ⟨k, j⟩ hp; obtain ⟨hk, hj⟩ := Finset.mem_sigma.1 hp; dsimp only [f₁, f₂] at hk hj ⊢
    have hkn : k ≤ n := Nat.lt_succ_iff.1 (Finset.mem_range.1 hk)
    have hjnk : j ≤ n - k := Nat.lt_succ_iff.1 (Finset.mem_range.1 hj)
    have hcm : n.choose (k + j) * (k + j).choose k = n.choose k * (n - k).choose j := by
      simpa [Nat.add_sub_cancel_left] using Nat.choose_mul (Nat.le_add_right k j) (n := n)
    have hcast : ((n.choose k : R) * ((n - k).choose j : R)) =
        (n.choose (k + j) : R) * ((k + j).choose k : R) := by
      simpa only [Nat.cast_mul] using congrArg (Nat.cast (R := R)) hcm.symm
    rw [show n - k - j = n - (k + j) by omega, Nat.add_sub_cancel_left]
    calc
      (n.choose k : R) * (Nat.stirlingSecond k i : R) *
          (x ^ j * y ^ (n - (k + j)) * ((n - k).choose j : R))
          = ((n.choose k : R) * ((n - k).choose j : R)) *
              (Nat.stirlingSecond k i : R) * x ^ j * y ^ (n - (k + j)) := by ring
      _ = ((n.choose (k + j) : R) * ((k + j).choose k : R)) *
              (Nat.stirlingSecond k i : R) * x ^ j * y ^ (n - (k + j)) := by rw [hcast]
      _ = (n.choose (k + j) : R) *
            (((k + j).choose k : R) * (Nat.stirlingSecond k i : R) * x ^ j) *
            y ^ (n - (k + j)) := by ring

end WeightedStirlingCommSemiring

/-! ### Falling Pochhammer expansions and Carlitz's forward-difference formulas -/

section WeightedStirlingCommRing
variable {R : Type*} [CommRing R]

/-- Shifted monomial expansion $(x + y)^n = \sum_{l=0}^{n} S(n, l, x)\, y^{\underline{l}}$ in the
falling Pochhammer basis over any commutative ring `R`. -/
public theorem add_pow_eq_sum_weightedStirlingSecond (n : ℕ) (x y : R) :
    (x + y) ^ n =
      ∑ l ∈ Finset.range (n + 1), weightedStirlingSecond n l x * (descPochhammer R l).eval y := by
  have hy_pow : ∀ m ∈ Finset.range (n + 1), y ^ m =
      ∑ l ∈ Finset.range (n + 1), (Nat.stirlingSecond m l : R) * (descPochhammer R l).eval y := by
    intro m hm
    have hmn : m ≤ n := Nat.lt_succ_iff.1 (Finset.mem_range.1 hm)
    have hp := congrArg (Polynomial.eval y) (X_pow_eq_sum_stirlingSecond_descPochhammer R m)
    simp only [Polynomial.smul_eq_C_mul, Polynomial.eval_pow, Polynomial.eval_X,
      Polynomial.eval_finsetSum, Polynomial.eval_C_mul] at hp
    rw [hp]
    refine Finset.sum_subset (Finset.range_mono (Nat.succ_le_succ hmn)) fun l _ hml ↦ ?_
    simp [Nat.stirlingSecond_eq_zero_of_lt
      (by simp only [Finset.mem_range, not_lt] at hml; omega : m < l)]
  calc
    (x + y) ^ n = ∑ m ∈ Finset.range (n + 1), y ^ m * x ^ (n - m) * (n.choose m : R) := by
          rw [add_comm, add_pow]
    _ = ∑ m ∈ Finset.range (n + 1),
          (∑ l ∈ Finset.range (n + 1), (Nat.stirlingSecond m l : R) * (descPochhammer R l).eval y) *
            x ^ (n - m) * (n.choose m : R) := Finset.sum_congr rfl fun m hm ↦ by rw [hy_pow m hm]
    _ = ∑ l ∈ Finset.range (n + 1),
          weightedStirlingSecond n l x * (descPochhammer R l).eval y := by
          simp_rw [weightedStirlingSecond_def, Finset.sum_mul]; rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring

private lemma eval_descPochhammer_natCast (l m : ℕ) :
    (descPochhammer R l).eval (m : R) = (l.factorial : R) * (m.choose l : R) := by
  have hint : (descPochhammer ℤ l).eval (m : ℤ) = (m.descFactorial l : ℤ) := by
    induction l with
    | zero => simp
    | succ l ih =>
      rw [descPochhammer_succ_right, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X,
        Polynomial.eval_natCast, ih]
      rcases le_or_gt (l + 1) m with hlm | hml
      · rw [Nat.descFactorial_succ, Nat.cast_mul, Nat.cast_sub (by omega : l ≤ m)]; ring
      · rw [Nat.descFactorial_eq_zero_iff_lt.2 hml]
        rcases eq_or_lt_of_le (Nat.le_of_lt_succ hml) with rfl | hlt
        · simp
        · simp [Nat.descFactorial_eq_zero_iff_lt.2 hlt]
  have hmap := Polynomial.eval_map_apply (Int.castRingHom R) (m : ℤ) (p := descPochhammer ℤ l)
  rw [descPochhammer_map] at hmap
  simpa [hint, Nat.descFactorial_eq_factorial_mul_choose] using hmap

/-- Shifted monomial binomial expansion
$(x + m)^n = \sum_{l=0}^{n} l! \binom{m}{l} S(n, l, x)$ at natural-number shifts $m \in \mathbb{N}$
over any commutative ring `R`. -/
public theorem add_natCast_pow_eq_sum_weightedStirlingSecond (n m : ℕ) (x : R) :
    (x + (m : R)) ^ n =
      ∑ l ∈ Finset.range (n + 1),
        (l.factorial : R) * (m.choose l : R) * weightedStirlingSecond n l x := by
  rw [add_pow_eq_sum_weightedStirlingSecond]
  exact Finset.sum_congr rfl fun l _ ↦ by rw [eval_descPochhammer_natCast]; ring

/-- Carlitz's alternating-sum formula
$i!\, S(n, i, x) = \sum_{j=0}^{i} (-1)^{i - j} \binom{i}{j} (x + j)^n$ over any commutative ring
`R`. -/
public theorem factorial_mul_weightedStirlingSecond_eq_alternating_sum (n i : ℕ) (x : R) :
    (i.factorial : R) * weightedStirlingSecond n i x =
      ∑ j ∈ Finset.range (i + 1), (-1 : R) ^ (i - j) * (i.choose j : R) * (x + (j : R)) ^ n := by
  have hstirl (m : ℕ) :
      ∑ j ∈ Finset.range (i + 1), (-1 : R) ^ (i - j) * (i.choose j : R) * (j : R) ^ m =
        (i.factorial : R) * (Nat.stirlingSecond m i : R) := by
    have hz := congrArg (Int.castRingHom R)
      (Nat.factorial_mul_stirlingSecond_eq_alternating_sum m i)
    simpa [map_sum] using hz.symm
  symm; calc
    ∑ j ∈ Finset.range (i + 1), (-1 : R) ^ (i - j) * (i.choose j : R) * (x + (j : R)) ^ n
        = ∑ j ∈ Finset.range (i + 1), (-1 : R) ^ (i - j) * (i.choose j : R) *
            ∑ m ∈ Finset.range (n + 1), (j : R) ^ m * x ^ (n - m) * (n.choose m : R) :=
          Finset.sum_congr rfl fun j _ ↦ by rw [add_comm x (j : R), add_pow]
    _ = ∑ m ∈ Finset.range (n + 1), (n.choose m : R) *
          (∑ j ∈ Finset.range (i + 1), (-1 : R) ^ (i - j) * (i.choose j : R) * (j : R) ^ m) *
          x ^ (n - m) := by
          simp_rw [Finset.mul_sum, Finset.sum_mul]; rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
    _ = (i.factorial : R) * weightedStirlingSecond n i x := by
          rw [weightedStirlingSecond_def, Finset.mul_sum]
          exact Finset.sum_congr rfl fun m _ ↦ by rw [hstirl m]; ring

/-- Carlitz's forward-difference formula $i!\, S(n, i, x) = (\Delta_1^i (t \mapsto t^n))(x)$ over
any commutative ring `R`. -/
theorem factorial_mul_weightedStirlingSecond_eq_fwdDiff_iter (n i : ℕ) (x : R) :
    (i.factorial : R) * weightedStirlingSecond n i x = (Δ_[1]^[i] (fun t : R ↦ t ^ n)) x := by
  rw [factorial_mul_weightedStirlingSecond_eq_alternating_sum, fwdDiff_iter_eq_sum_shift]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp only [nsmul_one, zsmul_eq_mul, Int.cast_mul, Int.cast_pow, Int.cast_neg, Int.cast_one,
    Int.cast_natCast]

end WeightedStirlingCommRing

section WeightedStirlingField
variable {K : Type*} [Field K] [CharZero K]

/-- Carlitz's alternating-sum formula
$S(n, i, x) = \frac{1}{i!} \sum_{j=0}^{i} (-1)^{i - j} \binom{i}{j} (x + j)^n$ over any field `K`
of characteristic zero. -/
theorem weightedStirlingSecond_eq_alternating_sum (n i : ℕ) (x : K) :
    weightedStirlingSecond n i x = (1 / (i.factorial : K)) *
      ∑ j ∈ Finset.range (i + 1), (-1 : K) ^ (i - j) * (i.choose j : K) * (x + (j : K)) ^ n := by
  rw [← factorial_mul_weightedStirlingSecond_eq_alternating_sum, ← mul_assoc,
    one_div_mul_cancel (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero i)), one_mul]

/-- Carlitz's forward-difference formula $S(n, i, x) = \frac{1}{i!} (\Delta_1^i (t \mapsto t^n))(x)$
over any field `K` of characteristic zero. -/
theorem weightedStirlingSecond_eq_fwdDiff_iter (n i : ℕ) (x : K) :
    weightedStirlingSecond n i x =
      (1 / (i.factorial : K)) * (Δ_[1]^[i] (fun t : K ↦ t ^ n)) x := by
  rw [← factorial_mul_weightedStirlingSecond_eq_fwdDiff_iter, ← mul_assoc,
    one_div_mul_cancel (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero i)), one_mul]

end WeightedStirlingField

/-! ### Rahmani's connection identity and binomial-weighted Stirling sums -/

namespace Nat

private lemma eq_of_sum_zsmul_descPochhammer_eq_local :
    ∀ (N : ℕ) (a b : ℕ → ℤ),
      ∑ j ∈ Finset.range N, a j • descPochhammer ℤ j =
        ∑ j ∈ Finset.range N, b j • descPochhammer ℤ j → ∀ k < N, a k = b k
  | 0, _, _, _, k, hk => absurd hk (Nat.not_lt_zero k)
  | N + 1, a, b, h, k, hk => by
    have hcoeff := congrArg (fun p : ℤ[X] ↦ p.coeff N) h
    simp only [Finset.sum_range_succ, Polynomial.coeff_add, Polynomial.finsetSum_coeff,
      AddMonoidAlgebra.coeff_smul_apply, coeff_descPochhammer, signedStirlingFirst_self,
      smul_eq_mul, Int.cast_id, mul_one] at hcoeff
    have hlow (c : ℕ → ℤ) : ∑ j ∈ Finset.range N, c j * signedStirlingFirst j N = 0 :=
      Finset.sum_eq_zero fun j hj ↦ by
        rw [signedStirlingFirst_eq_zero_of_lt (Finset.mem_range.1 hj), mul_zero]
    rw [hlow a, hlow b, zero_add, zero_add] at hcoeff
    rcases Nat.lt_succ_iff_lt_or_eq.1 hk with hlt | rfl
    · rw [Finset.sum_range_succ, Finset.sum_range_succ, hcoeff] at h
      exact eq_of_sum_zsmul_descPochhammer_eq_local N a b (add_right_cancel h) k hlt
    · exact hcoeff

private lemma descPochhammer_int_add_eq_mul_comp_sub (m l : ℕ) :
    descPochhammer ℤ (l + m) =
      descPochhammer ℤ m * (descPochhammer ℤ l).comp (Polynomial.X - (m : ℤ[X])) := by
  induction l with
  | zero => simp
  | succ l ih =>
    rw [Nat.succ_add, descPochhammer_succ_right, ih, descPochhammer_succ_right,
      Polynomial.mul_comp, Polynomial.sub_comp, Polynomial.X_comp, Polynomial.natCast_comp]
    push_cast; ring

private lemma rahmani_pochhammer_expansion (m n : ℕ) :
    ∑ j ∈ Finset.range (n + m + 1),
        (∑ i ∈ Finset.range (m + 1),
          signedStirlingFirst m i * (stirlingSecond (n + i) j : ℤ)) • descPochhammer ℤ j =
      ∑ j ∈ Finset.range (n + m + 1),
        (if j < m then (0 : ℤ) else (rStirlingSecond m (n + m) j : ℤ)) • descPochhammer ℤ j := by
  have hlhs : ∑ j ∈ Finset.range (n + m + 1),
        (∑ i ∈ Finset.range (m + 1),
          signedStirlingFirst m i * (stirlingSecond (n + i) j : ℤ)) • descPochhammer ℤ j =
      (Polynomial.X : ℤ[X]) ^ n * descPochhammer ℤ m := by
    calc
      ∑ j ∈ Finset.range (n + m + 1),
          (∑ i ∈ Finset.range (m + 1),
            signedStirlingFirst m i * (stirlingSecond (n + i) j : ℤ)) • descPochhammer ℤ j
          = ∑ i ∈ Finset.range (m + 1), signedStirlingFirst m i •
              ∑ j ∈ Finset.range (n + m + 1),
                (stirlingSecond (n + i) j : ℤ) • descPochhammer ℤ j := by
            simp_rw [Finset.sum_smul, Finset.smul_sum, smul_smul]; exact Finset.sum_comm
      _ = ∑ i ∈ Finset.range (m + 1),
            signedStirlingFirst m i • (Polynomial.X : ℤ[X]) ^ (n + i) := by
            refine Finset.sum_congr rfl fun i hi ↦ congrArg (signedStirlingFirst m i • ·) ?_
            rw [X_pow_eq_sum_stirlingSecond_descPochhammer ℤ (n + i)]
            refine (Finset.sum_subset
              (Finset.range_mono (by have := Finset.mem_range.1 hi; omega)) fun j _ hj ↦ ?_).symm
            simp [stirlingSecond_eq_zero_of_lt
              (by simp only [Finset.mem_range, not_lt] at hj; omega : n + i < j)]
      _ = (Polynomial.X : ℤ[X]) ^ n * descPochhammer ℤ m := by
            rw [descPochhammer_eq_sum_signedStirlingFirst ℤ m, Finset.mul_sum]
            exact Finset.sum_congr rfl fun i _ ↦ by rw [pow_add, mul_smul_comm]
  have hX : (Polynomial.X : ℤ[X]) ^ n = ∑ l ∈ Finset.range (n + 1),
      (rStirlingSecond m (n + m) (l + m) : ℤ) •
        (descPochhammer ℤ l).comp (Polynomial.X - (m : ℤ[X])) := by
    have hp := add_pow_eq_sum_weightedStirlingSecond n (m : ℤ[X]) (Polynomial.X - (m : ℤ[X]))
    rw [add_sub_cancel] at hp
    refine hp.trans (Finset.sum_congr rfl fun l _ ↦ ?_)
    have hw : weightedStirlingSecond n l (m : ℤ[X]) =
        ((rStirlingSecond m (n + m) (l + m) : ℤ) : ℤ[X]) := by
      simpa using weightedStirlingSecond_natCast_eq_rStirlingSecond (R := ℤ[X]) n l m
    have hcomp : (descPochhammer ℤ[X] l).eval (Polynomial.X - (m : ℤ[X])) =
        (descPochhammer ℤ l).comp (Polynomial.X - (m : ℤ[X])) := by
      rw [← descPochhammer_map (Polynomial.C (R := ℤ)), Polynomial.eval_map]; rfl
    rw [hw, hcomp, zsmul_eq_mul]
  refine hlhs.trans ?_
  rw [hX, Finset.sum_mul, Finset.sum_congr rfl fun l _ ↦ by
    rw [smul_mul_assoc, mul_comm _ (descPochhammer ℤ m), ← descPochhammer_int_add_eq_mul_comp_sub]]
  symm
  rw [show n + m + 1 = m + (n + 1) by omega, Finset.sum_range_add,
    Finset.sum_eq_zero fun j hj ↦ by simp [Finset.mem_range.1 hj], zero_add]
  exact Finset.sum_congr rfl fun l _ ↦ by rw [ite_eq_right (by omega), add_comm m l]

/-- Rahmani's vanishing identity
$\sum_{i=0}^{m} s(m, i) \genfrac{\{}{\}}{0pt}{}{n + i}{j} = 0$ for $j < m$. -/
theorem sum_signedStirlingFirst_mul_stirlingSecond_of_lt {n m j : ℕ} (hj : j < m) :
    ∑ i ∈ Finset.range (m + 1),
      Nat.signedStirlingFirst m i * (Nat.stirlingSecond (n + i) j : ℤ) = 0 := by
  simpa [hj] using eq_of_sum_zsmul_descPochhammer_eq_local (n + m + 1) _ _
    (rahmani_pochhammer_expansion m n) j (by omega)

/-- Rahmani's connection identity
$\sum_{i=0}^{m} s(m, i) \genfrac{\{}{\}}{0pt}{}{n + i}{l + m} =
\genfrac{\{}{\}}{0pt}{}{n + m}{l + m}_m$ expressing Broder's $r$-Stirling numbers in terms of
classical Stirling numbers of both kinds. -/
theorem sum_signedStirlingFirst_mul_stirlingSecond_add (m n l : ℕ) :
    ∑ i ∈ Finset.range (m + 1),
        Nat.signedStirlingFirst m i * (Nat.stirlingSecond (n + i) (l + m) : ℤ) =
      (Nat.rStirlingSecond m (n + m) (l + m) : ℤ) := by
  rcases le_or_gt l n with hln | hnl
  · simpa [show ¬ l + m < m by omega] using eq_of_sum_zsmul_descPochhammer_eq_local (n + m + 1) _ _
      (rahmani_pochhammer_expansion m n) (l + m) (by omega)
  · rw [rStirlingSecond_eq_zero_of_lt (by omega : n + m < l + m), Nat.cast_zero]
    exact Finset.sum_eq_zero fun i hi ↦ by
      simp [stirlingSecond_eq_zero_of_lt (by have := Finset.mem_range.1 hi; omega : n + i < l + m)]

private lemma eq_of_sum_mul_choose_eq (r : ℕ) (a b : ℕ → ℤ)
    (h : ∀ m : ℕ, ∑ l ∈ Finset.range (r + 1), a l * (m.choose l : ℤ) =
      ∑ l ∈ Finset.range (r + 1), b l * (m.choose l : ℤ)) : ∀ l ≤ r, a l = b l := by
  intro l; refine Nat.strong_induction_on l fun m ih hmr ↦ ?_
  have hm := h m
  have hsplit (c : ℕ → ℤ) : ∑ k ∈ Finset.range (r + 1), c k * (m.choose k : ℤ) =
      (∑ k ∈ Finset.range m, c k * (m.choose k : ℤ)) + c m := by
    have hhigh : ∑ k ∈ Finset.range (r - m), c (m + 1 + k) * (m.choose (m + 1 + k) : ℤ) = 0 :=
      Finset.sum_eq_zero fun k _ ↦ by
        rw [Nat.choose_eq_zero_of_lt (by omega : m < m + 1 + k), Nat.cast_zero, mul_zero]
    rw [show r + 1 = (m + 1) + (r - m) by omega, Finset.sum_range_add, hhigh, add_zero,
      Finset.sum_range_succ, Nat.choose_self, Nat.cast_one, mul_one]
  rw [hsplit a, hsplit b] at hm
  have hlow : ∑ k ∈ Finset.range m, a k * (m.choose k : ℤ) =
      ∑ k ∈ Finset.range m, b k * (m.choose k : ℤ) :=
    Finset.sum_congr rfl fun k hk ↦ by
      rw [ih k (Finset.mem_range.1 hk) (le_trans (Finset.mem_range.1 hk).le hmr)]
  exact add_left_cancel (hlow ▸ hm)

private lemma eval_descPochhammer_neg_succ (m i : ℕ) :
    (descPochhammer ℤ i).eval (-(m : ℤ) - 1) =
      (-1 : ℤ) ^ i * (i.factorial : ℤ) * ((m + i).choose i : ℤ) := by
  induction i with
  | zero => simp
  | succ i ih =>
    have habs : (m + i + 1) * (m + i).choose i = (i + 1) * (m + (i + 1)).choose (i + 1) := by
      simpa [add_assoc, mul_comm] using Nat.add_one_mul_choose_eq (m + i) i
    have hint : ((m : ℤ) + (i : ℤ) + 1) * ((i.factorial : ℤ) * ((m + i).choose i : ℤ)) =
        ((i + 1).factorial : ℤ) * ((m + (i + 1)).choose (i + 1) : ℤ) := by
      exact_mod_cast (by rw [← mul_left_comm, habs, Nat.factorial_succ]; ring :
        (m + i + 1) * (i.factorial * (m + i).choose i) =
          (i + 1).factorial * (m + (i + 1)).choose (i + 1))
    rw [descPochhammer_succ_right, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X,
      Polynomial.eval_natCast, ih]
    calc
      (-1 : ℤ) ^ i * (i.factorial : ℤ) * ((m + i).choose i : ℤ) * (-(m : ℤ) - 1 - (i : ℤ))
          = (-1 : ℤ) ^ (i + 1) *
              (((m : ℤ) + (i : ℤ) + 1) * ((i.factorial : ℤ) * ((m + i).choose i : ℤ))) := by
            rw [pow_succ]; ring
      _ = (-1 : ℤ) ^ (i + 1) * ((i + 1).factorial : ℤ) * ((m + (i + 1)).choose (i + 1) : ℤ) := by
            rw [hint, mul_assoc]

/-- Alternating factorial-binomial Stirling identity
$\sum_{i=0}^{r} (-1)^{r - i} i! \binom{i}{l} \genfrac{\{}{\}}{0pt}{}{r}{i} =
l! \genfrac{\{}{\}}{0pt}{}{r + 1}{l + 1}$ for all $r, l \in \mathbb{N}$. -/
theorem sum_neg_one_pow_factorial_mul_choose_mul_stirlingSecond (r l : ℕ) :
    ∑ i ∈ Finset.range (r + 1),
        (-1 : ℤ) ^ (r - i) * (i.factorial : ℤ) * (i.choose l : ℤ) * (Nat.stirlingSecond r i : ℤ) =
      (l.factorial : ℤ) * (Nat.stirlingSecond (r + 1) (l + 1) : ℤ) := by
  rcases le_or_gt l r with hlr | hrl
  · refine eq_of_sum_mul_choose_eq r
      (fun k ↦ ∑ i ∈ Finset.range (r + 1),
        (-1 : ℤ) ^ (r - i) * (i.factorial : ℤ) * (i.choose k : ℤ) * (stirlingSecond r i : ℤ))
      (fun k ↦ (k.factorial : ℤ) * (stirlingSecond (r + 1) (k + 1) : ℤ)) (fun m ↦ ?_) l hlr
    have h1 : ((1 : ℤ) + (m : ℤ)) ^ r = ∑ k ∈ Finset.range (r + 1),
        ((k.factorial : ℤ) * (stirlingSecond (r + 1) (k + 1) : ℤ)) * (m.choose k : ℤ) := by
      rw [add_natCast_pow_eq_sum_weightedStirlingSecond r m (1 : ℤ)]
      exact Finset.sum_congr rfl fun k _ ↦ by rw [weightedStirlingSecond_one_eval]; ring
    have hp := congrArg (fun p : ℤ[X] ↦ (-1 : ℤ) ^ r * p.eval (-(m : ℤ) - 1))
      (X_pow_eq_sum_stirlingSecond_descPochhammer ℤ r)
    simp only [Polynomial.smul_eq_C_mul, Polynomial.eval_pow, Polynomial.eval_X,
      Polynomial.eval_finsetSum, Polynomial.eval_C_mul] at hp
    rw [show (-1 : ℤ) ^ r * (-(m : ℤ) - 1) ^ r = ((1 : ℤ) + (m : ℤ)) ^ r by
      rw [← mul_pow]; congr 1; ring, Finset.mul_sum] at hp
    have hchu (i : ℕ) (hir : i ≤ r) : ((m + i).choose i : ℤ) =
        ∑ k ∈ Finset.range (r + 1), (i.choose k : ℤ) * (m.choose k : ℤ) := by
      have hv : (m + i).choose i = ∑ k ∈ Finset.range (i + 1), i.choose k * m.choose k := by
        rw [Nat.add_choose_eq, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
        exact Finset.sum_congr rfl fun k hk ↦ by
          rw [Nat.choose_symm (Finset.mem_range_succ_iff.mp hk), mul_comm]
      rw [hv, Nat.cast_sum]
      refine (Finset.sum_subset (Finset.range_mono (Nat.succ_le_succ hir)) fun k _ hki ↦ ?_).trans
        (Finset.sum_congr rfl fun _ _ ↦ by push_cast; rfl)
      have hlt : i < k := by simp only [Finset.mem_range, not_lt] at hki; omega
      rw [Nat.choose_eq_zero_of_lt hlt, zero_mul, Nat.cast_zero]
    refine (hp.trans ?_).symm.trans h1
    calc
      ∑ i ∈ Finset.range (r + 1),
          (-1 : ℤ) ^ r * ((stirlingSecond r i : ℤ) * (descPochhammer ℤ i).eval (-(m : ℤ) - 1))
          = ∑ i ∈ Finset.range (r + 1),
              (-1 : ℤ) ^ (r - i) * (i.factorial : ℤ) * (stirlingSecond r i : ℤ) *
                ∑ k ∈ Finset.range (r + 1), (i.choose k : ℤ) * (m.choose k : ℤ) := by
            refine Finset.sum_congr rfl fun i hi ↦ ?_
            have hir : i ≤ r := Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)
            have hsign : (-1 : ℤ) ^ r * (-1 : ℤ) ^ i = (-1 : ℤ) ^ (r - i) := by
              rw [show (-1 : ℤ) ^ r = (-1 : ℤ) ^ (r - i) * (-1 : ℤ) ^ i by
                rw [← pow_add, Nat.sub_add_cancel hir], mul_assoc, ← mul_pow]; simp
            rw [eval_descPochhammer_neg_succ, hchu i hir]
            linear_combination (i.factorial : ℤ) * (stirlingSecond r i : ℤ) *
              (∑ k ∈ Finset.range (r + 1), (i.choose k : ℤ) * (m.choose k : ℤ)) * hsign
      _ = ∑ k ∈ Finset.range (r + 1),
            (∑ i ∈ Finset.range (r + 1), (-1 : ℤ) ^ (r - i) * (i.factorial : ℤ) *
              (i.choose k : ℤ) * (stirlingSecond r i : ℤ)) * (m.choose k : ℤ) := by
            simp_rw [Finset.mul_sum, Finset.sum_mul]; rw [Finset.sum_comm]
            exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
  · rw [stirlingSecond_eq_zero_of_lt (Nat.succ_lt_succ hrl), Nat.cast_zero, mul_zero]
    exact Finset.sum_eq_zero fun i hi ↦ by
      rw [Nat.choose_eq_zero_of_lt
        (lt_of_le_of_lt (Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)) hrl), Nat.cast_zero]; ring

end Nat

/-! ### Formal and complex exponential generating series -/

namespace PowerSeries
section WeightedStirlingSeries
variable (R : Type*) [CommRing R] [Algebra ℚ R]

/-- Formal exponential generating series
$\sum_{n=0}^{\infty} \frac{S(n, i, x)}{n!} X^n \in R\llbracket X \rrbracket$ of Carlitz's weighted
Stirling numbers of the second kind over a commutative $\mathbb{Q}$-algebra `R`. -/
noncomputable def weightedStirlingSecondSeries (i : ℕ) (x : R) : R⟦X⟧ :=
  PowerSeries.mk fun n ↦ algebraMap ℚ R (1 / (n.factorial : ℚ)) * weightedStirlingSecond n i x

variable {R}

/-- Definitional unfolding of `PowerSeries.weightedStirlingSecondSeries`. -/
theorem weightedStirlingSecondSeries_def (i : ℕ) (x : R) :
    weightedStirlingSecondSeries R i x =
      PowerSeries.mk fun n ↦
        algebraMap ℚ R (1 / (n.factorial : ℚ)) * weightedStirlingSecond n i x :=
  rfl

/-- Coefficient of $X^n$ in `PowerSeries.weightedStirlingSecondSeries R i x`. -/
@[simp, grind =]
theorem coeff_weightedStirlingSecondSeries (i : ℕ) (x : R) (n : ℕ) :
    coeff n (weightedStirlingSecondSeries R i x) =
      algebraMap ℚ R (1 / (n.factorial : ℚ)) * weightedStirlingSecond n i x :=
  coeff_mk _ _

/-- Constant term of `PowerSeries.weightedStirlingSecondSeries R i x`. -/
@[simp]
theorem constantCoeff_weightedStirlingSecondSeries (i : ℕ) (x : R) :
    constantCoeff (weightedStirlingSecondSeries R i x) = if i = 0 then 1 else 0 := by
  rw [← coeff_zero_eq_constantCoeff_apply, coeff_weightedStirlingSecondSeries]
  rcases i with _ | i <;> simp [weightedStirlingSecond_eq_zero_of_lt]

/-- Ring homomorphisms between commutative $\mathbb{Q}$-algebras preserve
`PowerSeries.weightedStirlingSecondSeries`. -/
@[simp]
theorem map_weightedStirlingSecondSeries {S : Type*} [CommRing S] [Algebra ℚ S] (f : R →+* S)
    (i : ℕ) (x : R) :
    map f (weightedStirlingSecondSeries R i x) = weightedStirlingSecondSeries S i (f x) := by
  ext n; simp [RingHom.map_rat_algebraMap, RingHom.map_weightedStirlingSecond]

/-- Factorization `weightedStirlingSecondSeries R i x = rescale x (exp R) * stirlingSecondPow R i`
in $R\llbracket X \rrbracket$. -/
theorem weightedStirlingSecondSeries_eq_mul_stirlingSecondPow (i : ℕ) (x : R) :
    weightedStirlingSecondSeries R i x = rescale x (exp R) * stirlingSecondPow R i := by
  ext n
  rw [coeff_weightedStirlingSecondSeries, mul_comm (rescale x (exp R)), coeff_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ
      (fun m k ↦ coeff m (stirlingSecondPow R i) * coeff k (rescale x (exp R))) n,
    weightedStirlingSecond_def, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m hm ↦ ?_
  have hmn : m ≤ n := Nat.lt_succ_iff.1 (Finset.mem_range.1 hm)
  have hchq : ((n.choose m : ℚ) * (m.factorial : ℚ) * ((n - m).factorial : ℚ)) =
      (n.factorial : ℚ) := by exact_mod_cast Nat.choose_mul_factorial_mul_factorial hmn
  have hm0 : (m.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
  have hnm0 : ((n - m).factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (n - m))
  have hn0 : (n.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  have hq : ((Nat.stirlingSecond m i : ℚ) / (m.factorial : ℚ)) * (1 / ((n - m).factorial : ℚ)) =
      (1 / (n.factorial : ℚ)) * (n.choose m : ℚ) * (Nat.stirlingSecond m i : ℚ) := by
    field_simp [hm0, hnm0, hn0]
    linear_combination (Nat.stirlingSecond m i : ℚ) * hchq.symm
  rw [coeff_stirlingSecondPow, coeff_rescale, coeff_exp, ← map_natCast (algebraMap ℚ R),
    ← map_natCast (algebraMap ℚ R), ← mul_assoc, ← mul_assoc, ← map_mul, ← map_mul, ← hq, map_mul]
  ring

/-- Formal exponential generating series identity
$\sum_{n=0}^{\infty} \frac{S(n, i, x)}{n!} X^n = \frac{1}{i!} e^{x X} (e^X - 1)^i$ in
$R\llbracket X \rrbracket$ over any commutative $\mathbb{Q}$-algebra `R`. -/
theorem weightedStirlingSecondSeries_eq (i : ℕ) (x : R) :
    weightedStirlingSecondSeries R i x = algebraMap ℚ R (1 / (i.factorial : ℚ)) •
      (PowerSeries.rescale x (PowerSeries.exp R) * (PowerSeries.exp R - 1) ^ i) := by
  rw [weightedStirlingSecondSeries_eq_mul_stirlingSecondPow,
    stirlingSecondPow_eq_inv_factorial_smul_exp_sub_one_pow, mul_smul_comm]

end WeightedStirlingSeries
end PowerSeries

namespace Complex

/-- Complex exponential generating series
$\sum_{n=0}^{\infty} S(n, i, x) \frac{z^n}{n!} = \frac{1}{i!} e^{x z} (e^z - 1)^i$ for all
$i \in \mathbb{N}$ and $x, z \in \mathbb{C}$. -/
theorem hasSum_weightedStirlingSecond_div_factorial (i : ℕ) (x z : ℂ) :
    HasSum (fun n : ℕ ↦ weightedStirlingSecond n i x * z ^ n / (n.factorial : ℂ))
      ((1 / (i.factorial : ℂ)) * Complex.exp (x * z) * (Complex.exp z - 1) ^ i) := by
  have hj_sum : ∀ j ∈ Finset.range (i + 1), HasSum
      (fun n : ℕ ↦
        (-1 : ℂ) ^ (i - j) * (i.choose j : ℂ) * (((x + (j : ℂ)) * z) ^ n / (n.factorial : ℂ)))
      ((-1 : ℂ) ^ (i - j) * (i.choose j : ℂ) * Complex.exp ((x + (j : ℂ)) * z)) := fun j _ ↦ by
    have hexp : HasSum (fun n : ℕ ↦ ((x + (j : ℂ)) * z) ^ n / (n.factorial : ℂ))
        (Complex.exp ((x + (j : ℂ)) * z)) := by
      rw [Complex.exp_eq_exp_ℂ]; exact NormedSpace.expSeries_div_hasSum_exp ((x + (j : ℂ)) * z)
    exact hexp.mul_left _
  have hterm (n : ℕ) : weightedStirlingSecond n i x * z ^ n / (n.factorial : ℂ) =
      (1 / (i.factorial : ℂ)) * ∑ j ∈ Finset.range (i + 1),
        (-1 : ℂ) ^ (i - j) * (i.choose j : ℂ) * (((x + (j : ℂ)) * z) ^ n / (n.factorial : ℂ)) := by
    rw [weightedStirlingSecond_eq_alternating_sum n i x, mul_assoc, mul_div_assoc, Finset.sum_mul,
      Finset.sum_div]; congr 1
    exact Finset.sum_congr rfl fun j _ ↦ by simp only [mul_pow]; ring
  refine (((hasSum_sum hj_sum).mul_left (1 / (i.factorial : ℂ))).congr_fun hterm).trans_eq ?_
  have hsum_exp : ∑ j ∈ Finset.range (i + 1),
        (-1 : ℂ) ^ (i - j) * (i.choose j : ℂ) * Complex.exp ((x + (j : ℂ)) * z) =
      Complex.exp (x * z) * (Complex.exp z - 1) ^ i := by
    symm; rw [sub_eq_add_neg, add_pow, Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ ↦ by rw [add_mul, Complex.exp_add, exp_natCast_mul]; ring
  rw [hsum_exp, mul_assoc]

/-- Shifted complex exponential generating series
$\sum_{n=0}^{\infty} S(n + i, i, x) \frac{z^{n + i}}{(n + i)!} = \frac{1}{i!} e^{x z} (e^z - 1)^i$
for all $i \in \mathbb{N}$ and $x, z \in \mathbb{C}$. -/
theorem hasSum_weightedStirlingSecond_add_div_factorial (i : ℕ) (x z : ℂ) :
    HasSum
      (fun n : ℕ ↦ weightedStirlingSecond (n + i) i x * z ^ (n + i) / ((n + i).factorial : ℂ))
      ((1 / (i.factorial : ℂ)) * Complex.exp (x * z) * (Complex.exp z - 1) ^ i) := by
  have h0 : ∑ k ∈ Finset.range i, weightedStirlingSecond k i x * z ^ k / (k.factorial : ℂ) = 0 :=
    Finset.sum_eq_zero fun k hk ↦ by
      simp [weightedStirlingSecond_eq_zero_of_lt (Finset.mem_range.1 hk)]
  simpa [h0] using (hasSum_nat_add_iff' i).2 (hasSum_weightedStirlingSecond_div_factorial i x z)

end Complex

namespace Real

/-- Real exponential generating series
$\sum_{n=0}^{\infty} S(n, i, x) \frac{t^n}{n!} = \frac{1}{i!} e^{x t} (e^t - 1)^i$ for all
$i \in \mathbb{N}$ and $x, t \in \mathbb{R}$. -/
theorem hasSum_weightedStirlingSecond_div_factorial (i : ℕ) (x t : ℝ) :
    HasSum (fun n : ℕ ↦ weightedStirlingSecond n i x * t ^ n / (n.factorial : ℝ))
      ((1 / (i.factorial : ℝ)) * Real.exp (x * t) * (Real.exp t - 1) ^ i) := by
  have hC := Complex.hasSum_re
    (Complex.hasSum_weightedStirlingSecond_div_factorial i (x : ℂ) (t : ℂ))
  refine (hC.congr_fun fun n ↦ ?_).trans_eq ?_
  · have hcast : weightedStirlingSecond n i (x : ℂ) = ((weightedStirlingSecond n i x : ℝ) : ℂ) := by
      simpa using (RingHom.map_weightedStirlingSecond Complex.ofRealHom n i x).symm
    have hterm : weightedStirlingSecond n i (x : ℂ) * (t : ℂ) ^ n / (n.factorial : ℂ) =
        ((weightedStirlingSecond n i x * t ^ n / (n.factorial : ℝ) : ℝ) : ℂ) := by
      rw [hcast]; push_cast; rfl
    rw [hterm, Complex.ofReal_re]
  · have hlim : (1 / (i.factorial : ℂ)) * Complex.exp ((x : ℂ) * (t : ℂ)) *
          (Complex.exp (t : ℂ) - 1) ^ i =
        (((1 / (i.factorial : ℝ)) * Real.exp (x * t) * (Real.exp t - 1) ^ i : ℝ) : ℂ) := by
      rw [← Complex.ofReal_mul, ← Complex.ofReal_exp, ← Complex.ofReal_exp]; push_cast; rfl
    rw [hlim, Complex.ofReal_re]

end Real

/-! ### Non-vacuity witnesses -/

/-- Non-vacuity witness verifying concrete nontrivial values of Broder's $r$-Stirling numbers
($\genfrac{\{}{\}}{0pt}{}{4}{3}_2 = 5$), Carlitz's weighted Stirling numbers at integer and
negative rational weights ($S(2, 1, 2) = 5$ and $S(2, 1, -1/2) = 0$), and Rahmani's signed
Stirling-first sum. -/
theorem exists_weightedStirling_witness :
    Nat.rStirlingSecond 2 4 3 = 5 ∧
      weightedStirlingSecond 2 1 (2 : ℚ) = 5 ∧
      weightedStirlingSecond 2 1 (-1 / 2 : ℚ) = 0 ∧
      ∑ i ∈ Finset.range 3,
        Nat.signedStirlingFirst 2 i * (Nat.stirlingSecond (2 + i) 3 : ℤ) = 5 := by
  refine ⟨Nat.rStirlingSecond_two_four_three, ?_, ?_, ?_⟩
  · rw [show (2 : ℚ) = ((2 : ℕ) : ℚ) by norm_num, weightedStirlingSecond_natCast_eq_rStirlingSecond]
    exact_mod_cast Nat.rStirlingSecond_two_four_three
  · rw [weightedStirlingSecond_def]; simp [Finset.sum_range_succ, Nat.stirlingSecond]; norm_num
  · simpa [Nat.rStirlingSecond_two_four_three] using
      Nat.sum_signedStirlingFirst_mul_stirlingSecond_add 2 2 1
