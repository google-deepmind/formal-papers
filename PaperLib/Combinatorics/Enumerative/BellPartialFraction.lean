module

public import PaperLib.Combinatorics.Enumerative.ExponentialBell

import Mathlib.Algebra.Polynomial.Taylor

/-!
# Complete Bell Polynomials in Confluent Partial Fractions

This module develops the algebraic theory of confluent partial fraction decompositions via complete
exponential Bell polynomials over arbitrary fields of characteristic zero, together with the
multiplicative sequence-addition law of complete Bell generating series over commutative
$\mathbb{Q}$-algebras, Lagrange's simple-pole partial fraction identity, the global asymptotic
residue coefficient-extraction formula, and Euler's finite-difference power-sum identity.

## Main declarations

- `Combinatorics.completeBellSeries_zero`, `Combinatorics.completeBellPoly_pow_mul`,
  `Combinatorics.derivative_completeBellSeries`, `Combinatorics.completeBellSeries_add`,
  `Combinatorics.completeBellSeries_nsmul`, `Combinatorics.completeBellSeries_sum`,
  `Combinatorics.completeBellPoly_factorial_mul_pow`:
  formal differential equation, multiplicativity on finite sequence sums, and
  factorial-geometric evaluation of complete Bell polynomials over commutative
  $\mathbb{Q}$-algebras.
- `Combinatorics.confluentNodeSeq`, `Combinatorics.deletedInvProd`,
  `Combinatorics.bellRecipTaylorPoly`: auxiliary node-power-sum sequence
  $x_l^{(m)}(S, \alpha, j)$, deleted inverse nodal product $g_j(x)$, and reciprocal Bell Taylor
  polynomial $T_j(X)$.
- `Combinatorics.inv_prod_X_add_C_sub_pow_eq_completeBellSeries`,
  `Combinatorics.coeff_inv_prod_X_add_C_sub_pow`,
  `Combinatorics.X_sub_C_pow_dvd_one_sub_bellRecipTaylorPoly_mul`,
  `Combinatorics.X_sub_C_pow_dvd_one_sub_sum_completeBellPoly_mul`: formal reciprocal expansion in
  $K\llbracket X \rrbracket$ and modulo-$(X - \alpha_j)^m$ polynomial congruence in $K[X]$.
- `Combinatorics.eq_sum_completeBellPoly_mul_prod_erase`,
  `Combinatorics.eval_div_prod_pow_eq_sum_completeBellPoly`,
  `Combinatorics.eval_div_prod_sub_pow_eq_sum_completeBellPoly`,
  `Combinatorics.eq_sum_eval_div_prod_erase_mul`,
  `Combinatorics.eval_div_prod_sub_eq_sum_eval_div`: cleared-denominator and rational confluent
  partial fraction decompositions over characteristic-zero fields, together with Lagrange's
  simple-pole specialization ($m = 1$).
- `Combinatorics.sum_completeBellPoly_iterate_derivative_eq_coeff`,
  `Combinatorics.sum_completeBellPoly_iterate_derivative_eq_zero`,
  `Combinatorics.sum_completeBellPoly_iterate_derivative_eq_leadingCoeff`,
  `Combinatorics.sum_eval_div_prod_erase_sub_eq_coeff`,
  `Combinatorics.euler_alternating_sum_pow_eq`,
  `Combinatorics.euler_alternating_sum_pow_eq_zero`,
  `Combinatorics.euler_alternating_sum_pow_self`: global asymptotic residue extraction at degree
  $|S| m - 1$, simple-pole residue identity, and Euler's alternating binomial power-sum formula.
- `Combinatorics.exists_confluent_bellPartialFraction_benchmark`,
  `Combinatorics.sum_completeBellPoly_self_prod_pow_eq_zero`: double-pole confluent benchmark and
  sharpness counterexample at $\deg(Q) = \deg(P)$.

## References

- E. T. Bell, *Exponential polynomials*, Ann. of Math. **35** (1934), no. 2, 258–277.
- L. Comtet, *Advanced Combinatorics*, Reidel, Dordrecht, 1974.
- C. A. Charalambides, *Enumerative Combinatorics*, Chapman and Hall/CRC, 2018.
-/

public section

namespace Combinatorics

/-! ### Multiplicativity and factorial-geometric evaluation of complete Bell series -/

section BellSeriesMultiplicativity

variable {R : Type*} [CommRing R] [Algebra ℚ R]

omit [Algebra ℚ R] in
@[simp, grind =]
theorem completeBellPoly_succ_zero_seq (n : ℕ) :
    completeBellPoly (n + 1) (0 : ℕ → R) = 0 := by
  rw [completeBellPoly_succ]
  refine Finset.sum_eq_zero fun k hk ↦ ?_
  have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
  have hzero : (0 : ℕ → R) = fun m ↦ (0 : R) * (0 : ℕ → R) m := by ext; simp
  rw [hzero, incompleteBellPoly_smul, zero_pow (Nat.ne_of_gt hk1), zero_mul]

/-- The complete Bell generating series of the zero sequence equals `1`. -/
@[simp, grind =]
theorem completeBellSeries_zero : PowerSeries.completeBellSeries (0 : ℕ → R) = 1 := by
  ext n; cases n <;> simp

omit [Algebra ℚ R] in
/-- Weight homogeneity for complete Bell polynomials: $B_n(r^m x_m) = r^n B_n(x)$. -/
theorem completeBellPoly_pow_mul (n : ℕ) (r : R) (x : ℕ → R) :
    completeBellPoly n (fun m ↦ r ^ m * x m) = r ^ n * completeBellPoly n x := by
  rw [completeBellPoly_def, completeBellPoly_def, Finset.mul_sum]
  exact Finset.sum_congr rfl fun k _ ↦ incompleteBellPoly_pow_mul n k r x

/-- Formal differential equation for the complete Bell generating series:
$\frac{\mathrm{d}}{\mathrm{d}X} \mathscr{B}_x(X) =
  \bigl(\frac{\mathrm{d}}{\mathrm{d}X} E_x(X)\bigr) \mathscr{B}_x(X)$. -/
theorem derivative_completeBellSeries (x : ℕ → R) :
    PowerSeries.derivative (R := R) (PowerSeries.completeBellSeries x) =
      PowerSeries.derivative (R := R) (PowerSeries.expGenSeries x) *
        PowerSeries.completeBellSeries x := by
  ext n
  rw [PowerSeries.coeff_derivative, PowerSeries.coeff_completeBellSeries,
    completeBellPoly_succ_eq_sum_choose, PowerSeries.coeff_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  have hn1 : ((n : R) + 1) = algebraMap ℚ R ((n : ℚ) + 1) := by simp
  have hL :
      algebraMap ℚ R (((n + 1).factorial : ℚ)⁻¹) *
          (∑ j ∈ Finset.range (n + 1),
            (n.choose j : R) * x (j + 1) * completeBellPoly (n - j) x) * ((n : R) + 1) =
        algebraMap ℚ R ((n.factorial : ℚ)⁻¹) *
          ∑ j ∈ Finset.range (n + 1),
            (n.choose j : R) * x (j + 1) * completeBellPoly (n - j) x := by
    rw [mul_right_comm, hn1, ← map_mul, Nat.factorial_succ]; congr 2
    push_cast; field_simp
  rw [hL, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hjn : j ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  rw [PowerSeries.coeff_derivative, PowerSeries.coeff_expGenSeries_succ,
    PowerSeries.coeff_completeBellSeries]
  have hj1 : ((j : R) + 1) = algebraMap ℚ R ((j : ℚ) + 1) := by simp
  have hch_q : (n.factorial : ℚ)⁻¹ * (n.choose j : ℚ) =
      ((j + 1).factorial : ℚ)⁻¹ * ((j : ℚ) + 1) * ((n - j).factorial : ℚ)⁻¹ := by
    have hchq : (n.choose j : ℚ) * (j.factorial : ℚ) * ((n - j).factorial : ℚ) =
        (n.factorial : ℚ) := by exact_mod_cast Nat.choose_mul_factorial_mul_factorial hjn
    have hn0 : (n.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
    have hj0 : (j.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero j)
    have hnj0 : ((n - j).factorial : ℚ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (n - j))
    rw [Nat.factorial_succ j]; push_cast; field_simp; linarith
  calc
    algebraMap ℚ R ((n.factorial : ℚ)⁻¹) *
        ((n.choose j : R) * x (j + 1) * completeBellPoly (n - j) x)
      = algebraMap ℚ R ((n.factorial : ℚ)⁻¹ * (n.choose j : ℚ)) *
          (x (j + 1) * completeBellPoly (n - j) x) := by rw [map_mul, map_natCast]; ring
    _ = algebraMap ℚ R (((j + 1).factorial : ℚ)⁻¹) * x (j + 1) * ((j : R) + 1) *
          (algebraMap ℚ R (((n - j).factorial : ℚ)⁻¹) * completeBellPoly (n - j) x) := by
          rw [hch_q, hj1, map_mul, map_mul]; ring

private lemma eq_of_derivative_eq_mul {A f g : PowerSeries R}
    (hf : PowerSeries.derivative (R := R) f = A * f)
    (hg : PowerSeries.derivative (R := R) g = A * g)
    (hc : PowerSeries.constantCoeff f = PowerSeries.constantCoeff g) : f = g := by
  suffices ∀ n, PowerSeries.coeff n f = PowerSeries.coeff n g from PowerSeries.ext this
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    cases n with
    | zero => simpa using hc
    | succ m =>
      have h1 := congrArg (PowerSeries.coeff m) hf
      have h2 := congrArg (PowerSeries.coeff m) hg
      rw [PowerSeries.coeff_derivative, PowerSeries.coeff_mul] at h1 h2
      have hsum :
          ∑ p ∈ Finset.antidiagonal m, PowerSeries.coeff p.1 A * PowerSeries.coeff p.2 f =
            ∑ p ∈ Finset.antidiagonal m, PowerSeries.coeff p.1 A * PowerSeries.coeff p.2 g :=
        Finset.sum_congr rfl fun p hp ↦ by
          have hp2 : p.2 < m + 1 := by have := Finset.mem_antidiagonal.mp hp; omega
          rw [ih p.2 hp2]
      have heq : PowerSeries.coeff (m + 1) f * ((m : R) + 1) =
          PowerSeries.coeff (m + 1) g * ((m : R) + 1) := h1.trans (hsum.trans h2.symm)
      have hm_inv : ((m : R) + 1) * algebraMap ℚ R (((m : ℚ) + 1)⁻¹) = 1 := by
        have hm0 : ((m : ℚ) + 1) ≠ 0 := by positivity
        rw [show ((m : R) + 1) = algebraMap ℚ R ((m : ℚ) + 1) by simp, ← map_mul,
          mul_inv_cancel₀ hm0, map_one]
      have hmul := congrArg (fun z ↦ z * algebraMap ℚ R (((m : ℚ) + 1)⁻¹)) heq
      rw [mul_assoc, mul_assoc, hm_inv, mul_one, mul_one] at hmul
      exact hmul

/-- Sequence addition converts into formal power series multiplication of complete Bell series:
$\mathscr{B}_{x + y}(X) = \mathscr{B}_x(X) \mathscr{B}_y(X)$. -/
theorem completeBellSeries_add (x y : ℕ → R) :
    PowerSeries.completeBellSeries (x + y) =
      PowerSeries.completeBellSeries x * PowerSeries.completeBellSeries y := by
  refine eq_of_derivative_eq_mul (derivative_completeBellSeries (x + y)) ?_ (by simp)
  rw [Derivation.leibniz, derivative_completeBellSeries x, derivative_completeBellSeries y,
    PowerSeries.expGenSeries_add, map_add]
  simp only [smul_eq_mul]; ring

/-- Natural-number scalar multiple of a sequence raises `PowerSeries.completeBellSeries` to the
$m$-th power. -/
theorem completeBellSeries_nsmul (m : ℕ) (x : ℕ → R) :
    PowerSeries.completeBellSeries (m • x) = PowerSeries.completeBellSeries x ^ m := by
  induction m with
  | zero => simp
  | succ m ih => rw [succ_nsmul, completeBellSeries_add, ih, pow_succ]

/-- Complete Bell generating series of a finite sum of sequences equals the finite product of
their complete Bell generating series. -/
theorem completeBellSeries_sum {ι : Type*} (s : Finset ι) (f : ι → ℕ → R) :
    PowerSeries.completeBellSeries (fun l ↦ ∑ i ∈ s, f i l) =
      ∏ i ∈ s, PowerSeries.completeBellSeries (f i) := by
  induction s using Finset.cons_induction with
  | empty => rw [Finset.prod_empty]; exact completeBellSeries_zero
  | cons a s ha ih =>
    have hfun : (fun l ↦ ∑ i ∈ Finset.cons a s ha, f i l) =
        f a + fun l ↦ ∑ i ∈ s, f i l := by ext l; simp [Pi.add_apply]
    rw [hfun, completeBellSeries_add, ih, Finset.prod_cons]

omit [Algebra ℚ R] in
/-- Explicit evaluation of $B_n$ on the factorial-geometric sequence $l \mapsto (l - 1)!\,u^l$
($l \ge 1$): $B_n(0! u, 1! u^2, \dots) = n!\,u^n$. -/
theorem completeBellPoly_factorial_mul_pow (n : ℕ) (u : R) :
    completeBellPoly n (fun | 0 => 0 | l + 1 => (l.factorial : R) * u ^ (l + 1)) =
      (n.factorial : R) * u ^ n := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    cases n with
    | zero => simp
    | succ m =>
      rw [completeBellPoly_succ_eq_sum_choose]
      have hterm : ∀ j ∈ Finset.range (m + 1),
          (m.choose j : R) * ((j.factorial : R) * u ^ (j + 1)) *
              completeBellPoly (m - j)
                (fun | 0 => 0 | l + 1 => (l.factorial : R) * u ^ (l + 1)) =
            (m.factorial : R) * u ^ (m + 1) := by
        intro j hj
        have hjm : j ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
        rw [ih (m - j) (by omega)]
        have hch : (m.choose j : R) * (j.factorial : R) * ((m - j).factorial : R) =
            (m.factorial : R) := by
          have h := congrArg (Nat.cast : ℕ → R) (Nat.choose_mul_factorial_mul_factorial hjm)
          simpa only [Nat.cast_mul] using h
        have hpow : u ^ (j + 1) * u ^ (m - j) = u ^ (m + 1) := by
          rw [← pow_add, show j + 1 + (m - j) = m + 1 by omega]
        calc
          (m.choose j : R) * ((j.factorial : R) * u ^ (j + 1)) *
              (((m - j).factorial : R) * u ^ (m - j))
            = ((m.choose j : R) * (j.factorial : R) * ((m - j).factorial : R)) *
                (u ^ (j + 1) * u ^ (m - j)) := by ring
          _ = (m.factorial : R) * u ^ (m + 1) := by rw [hch, hpow]
      rw [Finset.sum_congr rfl hterm, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
        Nat.factorial_succ]
      push_cast; ring

/-- Complete Bell generating series of $l \mapsto (l - 1)!\,u^l$ ($l \ge 1$) equals the geometric
series $\sum_{n = 0}^{\infty} u^n X^n$. -/
theorem completeBellSeries_factorial_mul_pow (u : R) :
    PowerSeries.completeBellSeries (fun | 0 => 0 | l + 1 => (l.factorial : R) * u ^ (l + 1)) =
      PowerSeries.mk (fun n ↦ u ^ n) := by
  ext n
  rw [PowerSeries.coeff_completeBellSeries, completeBellPoly_factorial_mul_pow,
    PowerSeries.coeff_mk, ← mul_assoc,
    show (n.factorial : R) = algebraMap ℚ R (n.factorial : ℚ) by simp, ← map_mul,
    inv_mul_cancel₀ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)), map_one, one_mul]

/-- Reciprocal identity $(1 + u X)\,\mathscr{B}_{y^{(u)}}(-X) = 1$ in $R\llbracket X \rrbracket$
for $y^{(u)}_{l + 1} = l!\,u^{l + 1}$. -/
theorem one_add_C_mul_X_mul_evalNegHom_completeBellSeries (u : R) :
    (1 + PowerSeries.C u * PowerSeries.X) *
        PowerSeries.evalNegHom (PowerSeries.completeBellSeries
          (fun | 0 => 0 | l + 1 => (l.factorial : R) * u ^ (l + 1))) = 1 := by
  rw [completeBellSeries_factorial_mul_pow]
  ext n
  cases n with
  | zero =>
    rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
      Finset.sum_range_one]
    simp [PowerSeries.evalNegHom, PowerSeries.coeff_rescale]
  | succ n =>
    rw [add_mul, one_mul, map_add, mul_assoc, PowerSeries.coeff_C_mul,
      PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_one, ite_eq_right (Nat.succ_ne_zero n)]
    simp only [PowerSeries.evalNegHom, PowerSeries.coeff_rescale, PowerSeries.coeff_mk, pow_succ]
    ring

end BellSeriesMultiplicativity

/-! ### Confluent node sequences, deleted inverse products, and reciprocal Taylor congruence -/

section ConfluentNodeDefs

variable {K ι : Type*} [Field K] [DecidableEq ι]

/-- Auxiliary confluent node-power-sum sequence $x_l^{(m)}(S, \alpha, j)$ associated to a finite
set $S$ of nodes $\alpha : \iota \to K$, a distinguished index $j$, and multiplicity $m$:
$x_0^{(m)} = 0$ and
$x_l^{(m)} = m (l - 1)! \sum_{i \in S \setminus \{j\}} (\alpha_j - \alpha_i)^{-l}$ for $l \ge 1$. -/
@[expose] def confluentNodeSeq (S : Finset ι) (α : ι → K) (j : ι) (m : ℕ) : ℕ → K
  | 0 => 0
  | l + 1 => (m : K) * (l.factorial : K) * ∑ i ∈ S.erase j, ((α j - α i) ^ (l + 1))⁻¹

/-- Definitional unfolding of `Combinatorics.confluentNodeSeq`. -/
theorem confluentNodeSeq_def (S : Finset ι) (α : ι → K) (j : ι) (m l : ℕ) :
    confluentNodeSeq S α j m l =
      match l with
      | 0 => 0
      | r + 1 => (m : K) * (r.factorial : K) * ∑ i ∈ S.erase j, ((α j - α i) ^ (r + 1))⁻¹ := by
  cases l <;> rfl

@[simp, grind =]
theorem confluentNodeSeq_zero (S : Finset ι) (α : ι → K) (j : ι) (m : ℕ) :
    confluentNodeSeq S α j m 0 = 0 := rfl

@[simp, grind =]
theorem confluentNodeSeq_succ (S : Finset ι) (α : ι → K) (j : ι) (m l : ℕ) :
    confluentNodeSeq S α j m (l + 1) =
      (m : K) * (l.factorial : K) * ∑ i ∈ S.erase j, ((α j - α i) ^ (l + 1))⁻¹ := rfl

/-- Positive-index formula $x_l^{(m)}(S, \alpha, j) =
m (l - 1)! \sum_{i \in S \setminus \{j\}} \frac{1}{(\alpha_j - \alpha_i)^l}$ for $l \ge 1$. -/
theorem confluentNodeSeq_of_pos (S : Finset ι) (α : ι → K) (j : ι) (m : ℕ) {l : ℕ}
    (hl : 1 ≤ l) :
    confluentNodeSeq S α j m l =
      (m : K) * ((l - 1).factorial : K) * ∑ i ∈ S.erase j, 1 / (α j - α i) ^ l := by
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le' hl; simp [one_div]

@[simp, grind =]
theorem confluentNodeSeq_empty (α : ι → K) (j : ι) (m l : ℕ) :
    confluentNodeSeq (∅ : Finset ι) α j m l = 0 := by cases l <;> simp

@[simp, grind =]
theorem confluentNodeSeq_singleton (α : ι → K) (j : ι) (m l : ℕ) :
    confluentNodeSeq ({j} : Finset ι) α j m l = 0 := by cases l <;> simp

@[simp, grind =]
theorem confluentNodeSeq_zero_mul (S : Finset ι) (α : ι → K) (j : ι) (l : ℕ) :
    confluentNodeSeq S α j 0 l = 0 := by cases l <;> simp

/-- Field homomorphisms preserve `Combinatorics.confluentNodeSeq`. -/
theorem map_confluentNodeSeq {L : Type*} [Field L] (f : K →+* L) (S : Finset ι) (α : ι → K)
    (j : ι) (m l : ℕ) :
    f (confluentNodeSeq S α j m l) = confluentNodeSeq S (f ∘ α) j m l := by
  cases l with | zero => simp | succ l => simp [Function.comp_apply]

/-- Deleted inverse nodal product
$g_j(x) = \prod_{i \in S \setminus \{j\}} ((x - \alpha_i)^m)^{-1}$. -/
@[expose] def deletedInvProd (S : Finset ι) (α : ι → K) (j : ι) (m : ℕ) (x : K) : K :=
  ∏ i ∈ S.erase j, ((x - α i) ^ m)⁻¹

/-- Definitional unfolding of `Combinatorics.deletedInvProd`. -/
theorem deletedInvProd_def (S : Finset ι) (α : ι → K) (j : ι) (m : ℕ) (x : K) :
    deletedInvProd S α j m x = ∏ i ∈ S.erase j, ((x - α i) ^ m)⁻¹ := rfl

@[simp, grind =]
theorem deletedInvProd_empty (α : ι → K) (j : ι) (m : ℕ) (x : K) :
    deletedInvProd (∅ : Finset ι) α j m x = 1 := by simp [deletedInvProd_def]

@[simp, grind =]
theorem deletedInvProd_singleton (α : ι → K) (j : ι) (m : ℕ) (x : K) :
    deletedInvProd ({j} : Finset ι) α j m x = 1 := by simp [deletedInvProd_def]

@[simp, grind =]
theorem deletedInvProd_zero_mul (S : Finset ι) (α : ι → K) (j : ι) (x : K) :
    deletedInvProd S α j 0 x = 1 := by simp [deletedInvProd_def]

/-- Inverse-of-product representation
$g_j(x) = \bigl(\prod_{i \in S \setminus \{j\}} (x - \alpha_i)^m\bigr)^{-1}$. -/
theorem deletedInvProd_eq_inv_prod (S : Finset ι) (α : ι → K) (j : ι) (m : ℕ) (x : K) :
    deletedInvProd S α j m x = (∏ i ∈ S.erase j, (x - α i) ^ m)⁻¹ := by
  rw [deletedInvProd_def, Finset.prod_inv_distrib]

/-- Negative integer-power representation
$g_j(x) = \prod_{i \in S \setminus \{j\}} (x - \alpha_i)^{-m}$. -/
theorem deletedInvProd_eq_prod_zpow (S : Finset ι) (α : ι → K) (j : ι) (m : ℕ) (x : K) :
    deletedInvProd S α j m x = ∏ i ∈ S.erase j, (x - α i) ^ (-(m : ℤ)) := by
  simp [deletedInvProd_def]

/-- Simple-pole ($m = 1$) specialization of `Combinatorics.deletedInvProd`. -/
@[simp, grind =]
theorem deletedInvProd_one (S : Finset ι) (α : ι → K) (j : ι) (x : K) :
    deletedInvProd S α j 1 x = (∏ i ∈ S.erase j, (x - α i))⁻¹ := by
  simp [deletedInvProd_eq_inv_prod]

/-- Nonvanishing of `deletedInvProd S α j m x` away from the remaining nodes. -/
theorem deletedInvProd_ne_zero {S : Finset ι} {α : ι → K} {j : ι} (m : ℕ) {x : K}
    (hx : ∀ i ∈ S.erase j, x ≠ α i) :
    deletedInvProd S α j m x ≠ 0 := by
  rw [deletedInvProd_eq_inv_prod]
  exact inv_ne_zero (Finset.prod_ne_zero_iff.mpr fun i hi ↦
    pow_ne_zero m (sub_ne_zero.mpr (hx i hi)))

/-- Cancellation law $g_j(x) \prod_{i \in S \setminus \{j\}} (x - \alpha_i)^m = 1$ away from the
remaining nodes. -/
theorem deletedInvProd_mul_prod_eq_one {S : Finset ι} {α : ι → K} {j : ι} (m : ℕ) {x : K}
    (hx : ∀ i ∈ S.erase j, x ≠ α i) :
    deletedInvProd S α j m x * ∏ i ∈ S.erase j, (x - α i) ^ m = 1 := by
  rw [deletedInvProd_eq_inv_prod]
  exact inv_mul_cancel₀ (Finset.prod_ne_zero_iff.mpr fun i hi ↦
    pow_ne_zero m (sub_ne_zero.mpr (hx i hi)))

/-- Field homomorphisms preserve `Combinatorics.deletedInvProd`. -/
theorem map_deletedInvProd {L : Type*} [Field L] (f : K →+* L) (S : Finset ι) (α : ι → K)
    (j : ι) (m : ℕ) (x : K) :
    f (deletedInvProd S α j m x) = deletedInvProd S (f ∘ α) j m (f x) := by
  simp [deletedInvProd_def, Function.comp_apply]

end ConfluentNodeDefs

section ReciprocalTaylorBell

variable {K ι : Type*} [Field K] [DecidableEq ι]

/-- Order-$m$ reciprocal Bell Taylor polynomial at $\alpha_j$:
$$T_j(X) = \sum_{k = 0}^{m - 1}
  \frac{(-1)^k g_j(\alpha_j) B_k(x^{(m)}(S, \alpha, j))}{k!} (X - \alpha_j)^k.$$ -/
@[expose] noncomputable def bellRecipTaylorPoly (S : Finset ι) (α : ι → K) (j : ι) (m : ℕ) :
    Polynomial K :=
  ∑ k ∈ Finset.range m,
    Polynomial.C
      ((-1 : K) ^ k * deletedInvProd S α j m (α j) *
        completeBellPoly k (confluentNodeSeq S α j m) / (k.factorial : K)) *
      (Polynomial.X - Polynomial.C (α j)) ^ k

/-- Definitional unfolding of `Combinatorics.bellRecipTaylorPoly`. -/
theorem bellRecipTaylorPoly_def (S : Finset ι) (α : ι → K) (j : ι) (m : ℕ) :
    bellRecipTaylorPoly S α j m =
      ∑ k ∈ Finset.range m,
        Polynomial.C
          ((-1 : K) ^ k * deletedInvProd S α j m (α j) *
            completeBellPoly k (confluentNodeSeq S α j m) / (k.factorial : K)) *
          (Polynomial.X - Polynomial.C (α j)) ^ k := rfl

@[simp, grind =]
theorem bellRecipTaylorPoly_zero (S : Finset ι) (α : ι → K) (j : ι) :
    bellRecipTaylorPoly S α j 0 = 0 := by simp [bellRecipTaylorPoly_def]

@[simp, grind =]
theorem bellRecipTaylorPoly_one (S : Finset ι) (α : ι → K) (j : ι) :
    bellRecipTaylorPoly S α j 1 = Polynomial.C (deletedInvProd S α j 1 (α j)) := by
  simp [bellRecipTaylorPoly_def]

private lemma degree_C_mul_X_sub_C_pow_le_local {F : Type*} [Field F] (c a : F) (k : ℕ) :
    (Polynomial.C c * (Polynomial.X - Polynomial.C a) ^ k).degree ≤ (k : WithBot ℕ) := by
  by_cases hc : c = 0
  · subst hc; simp
  · rw [Polynomial.degree_C_mul hc]; simp [Polynomial.degree_X_sub_C]

/-- Degree bound $\deg(T_j) < m$ for `Combinatorics.bellRecipTaylorPoly`. -/
theorem degree_bellRecipTaylorPoly_lt (S : Finset ι) (α : ι → K) (j : ι) (m : ℕ) :
    (bellRecipTaylorPoly S α j m).degree < (m : WithBot ℕ) := by
  rw [bellRecipTaylorPoly_def]
  have hbot : (⊥ : WithBot ℕ) < (m : WithBot ℕ) := WithBot.bot_lt_coe m
  refine (Polynomial.degree_sum_le _ _).trans_lt ((Finset.sup_lt_iff hbot).mpr fun k hk ↦ ?_)
  exact (degree_C_mul_X_sub_C_pow_le_local _ (α j) k).trans_lt
    (Nat.cast_lt.mpr (Finset.mem_range.mp hk))

variable [CharZero K]

/-- Formal power series reciprocal identity in $K\llbracket X \rrbracket$: for
$\alpha_j \ne \alpha_i$ ($i \in S \setminus \{j\}$), the inverse of
$\prod_{i \in S \setminus \{j\}} (\alpha_j - \alpha_i + X)^m$ equals
$g_j(\alpha_j) \mathscr{B}_{x^{(m)}(S, \alpha, j)}(-X)$. -/
theorem inv_prod_X_add_C_sub_pow_eq_completeBellSeries {S : Finset ι} {α : ι → K} {j : ι}
    (m : ℕ) (hα : ∀ i ∈ S.erase j, α j ≠ α i) :
    (∏ i ∈ S.erase j, (PowerSeries.C (α j - α i) + PowerSeries.X) ^ m)⁻¹ =
      PowerSeries.C (deletedInvProd S α j m (α j)) *
        PowerSeries.evalNegHom
          (PowerSeries.completeBellSeries (confluentNodeSeq S α j m)) := by
  let Φ : PowerSeries K := ∏ i ∈ S.erase j, (PowerSeries.C (α j - α i) + PowerSeries.X) ^ m
  let g : K → ℕ → K := fun u ↦ fun | 0 => 0 | r + 1 => (r.factorial : K) * u ^ (r + 1)
  have hconst : PowerSeries.constantCoeff Φ ≠ 0 := by
    simp only [Φ, map_prod, map_pow, map_add, PowerSeries.constantCoeff_C,
      PowerSeries.constantCoeff_X, add_zero]
    exact Finset.prod_ne_zero_iff.mpr fun i hi ↦ pow_ne_zero m (sub_ne_zero.mpr (hα i hi))
  rw [PowerSeries.inv_eq_iff_mul_eq_one hconst]
  have hseq :
      confluentNodeSeq S α j m =
        fun l ↦ ∑ i ∈ S.erase j, (m • g ((α j - α i)⁻¹)) l := by
    ext l
    cases l with
    | zero => simp [g]
    | succ r =>
      simp only [confluentNodeSeq_succ, g, Pi.smul_apply, nsmul_eq_mul, Finset.mul_sum, inv_pow]
      exact Finset.sum_congr rfl fun i _ ↦ by ring
  have hbell :
      PowerSeries.evalNegHom (PowerSeries.completeBellSeries (confluentNodeSeq S α j m)) =
        ∏ i ∈ S.erase j,
          PowerSeries.evalNegHom (PowerSeries.completeBellSeries (g ((α j - α i)⁻¹))) ^ m := by
    rw [hseq, completeBellSeries_sum, map_prod]
    exact Finset.prod_congr rfl fun i _ ↦ by rw [completeBellSeries_nsmul, map_pow]
  have hΦ :
      Φ = PowerSeries.C (∏ i ∈ S.erase j, (α j - α i) ^ m) *
          ∏ i ∈ S.erase j, (1 + PowerSeries.C ((α j - α i)⁻¹) * PowerSeries.X) ^ m := by
    rw [map_prod, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i hi ↦ ?_
    have hne : α j - α i ≠ 0 := sub_ne_zero.mpr (hα i hi)
    have hlin : PowerSeries.C (α j - α i) + PowerSeries.X =
        PowerSeries.C (α j - α i) * (1 + PowerSeries.C ((α j - α i)⁻¹) * PowerSeries.X) := by
      rw [mul_add, mul_one, ← mul_assoc, ← map_mul, mul_inv_cancel₀ hne, map_one, one_mul]
    rw [hlin, mul_pow, map_pow]
  rw [hbell, hΦ]
  calc
    PowerSeries.C (deletedInvProd S α j m (α j)) *
        (∏ i ∈ S.erase j,
          PowerSeries.evalNegHom (PowerSeries.completeBellSeries (g ((α j - α i)⁻¹))) ^ m) *
        (PowerSeries.C (∏ i ∈ S.erase j, (α j - α i) ^ m) *
          ∏ i ∈ S.erase j, (1 + PowerSeries.C ((α j - α i)⁻¹) * PowerSeries.X) ^ m)
      = PowerSeries.C (deletedInvProd S α j m (α j) * ∏ i ∈ S.erase j, (α j - α i) ^ m) *
          ∏ i ∈ S.erase j,
            ((1 + PowerSeries.C ((α j - α i)⁻¹) * PowerSeries.X) *
              PowerSeries.evalNegHom
                (PowerSeries.completeBellSeries (g ((α j - α i)⁻¹)))) ^ m := by
          rw [mul_mul_mul_comm, ← map_mul, ← Finset.prod_mul_distrib]
          congr 1
          exact Finset.prod_congr rfl fun i _ ↦ by rw [← mul_pow, mul_comm]
    _ = 1 := by
          rw [deletedInvProd_mul_prod_eq_one m hα, map_one, one_mul]
          refine Finset.prod_eq_one fun i _ ↦ ?_
          rw [one_add_C_mul_X_mul_evalNegHom_completeBellSeries, one_pow]

/-- Explicit $k$-th Taylor coefficient of
$\bigl(\prod_{i \in S \setminus \{j\}} (\alpha_j - \alpha_i + X)^m\bigr)^{-1}$ in
$K\llbracket X \rrbracket$ via complete Bell polynomials. -/
theorem coeff_inv_prod_X_add_C_sub_pow {S : Finset ι} {α : ι → K} {j : ι} (m k : ℕ)
    (hα : ∀ i ∈ S.erase j, α j ≠ α i) :
    PowerSeries.coeff k
        (∏ i ∈ S.erase j, (PowerSeries.C (α j - α i) + PowerSeries.X) ^ m)⁻¹ =
      (-1 : K) ^ k * deletedInvProd S α j m (α j) *
        completeBellPoly k (confluentNodeSeq S α j m) / (k.factorial : K) := by
  rw [inv_prod_X_add_C_sub_pow_eq_completeBellSeries m hα, PowerSeries.coeff_C_mul]
  simp only [PowerSeries.evalNegHom, PowerSeries.coeff_rescale,
    PowerSeries.coeff_completeBellSeries, eq_ratCast, Rat.cast_inv, Rat.cast_natCast]
  ring

/-- Polynomial Taylor congruence modulo $(X - \alpha_j)^m$:
$$(X - \alpha_j)^m \;\Big|\;
  \Bigl(1 - T_j(X) \prod_{i \in S \setminus \{j\}} (X - \alpha_i)^m\Bigr)$$
in $K[X]$ whenever $\alpha_j \ne \alpha_i$ for all $i \in S \setminus \{j\}$. -/
theorem X_sub_C_pow_dvd_one_sub_bellRecipTaylorPoly_mul {S : Finset ι} {α : ι → K} {j : ι}
    (m : ℕ) (hα : ∀ i ∈ S.erase j, α j ≠ α i) :
    (Polynomial.X - Polynomial.C (α j)) ^ m ∣
      (1 - bellRecipTaylorPoly S α j m *
        ∏ i ∈ S.erase j, (Polynomial.X - Polynomial.C (α i)) ^ m) := by
  rw [Polynomial.X_sub_C_pow_dvd_iff, Polynomial.X_pow_dvd_iff]
  intro n hnm
  let Φ : PowerSeries K := ∏ i ∈ S.erase j, (PowerSeries.C (α j - α i) + PowerSeries.X) ^ m
  let Ttilde : Polynomial K :=
    ∑ k ∈ Finset.range m, Polynomial.C (PowerSeries.coeff k Φ⁻¹) * Polynomial.X ^ k
  let Rtilde : Polynomial K :=
    ∏ i ∈ S.erase j, (Polynomial.C (α j - α i) + Polynomial.X) ^ m
  have hcompT :
      (bellRecipTaylorPoly S α j m).comp (Polynomial.X + Polynomial.C (α j)) = Ttilde := by
    rw [bellRecipTaylorPoly_def, Polynomial.sum_comp]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Polynomial.mul_comp, Polynomial.C_comp, Polynomial.pow_comp, Polynomial.sub_comp,
      Polynomial.X_comp, Polynomial.C_comp, add_sub_cancel_right,
      coeff_inv_prod_X_add_C_sub_pow m k hα]
  have hcompR :
      (∏ i ∈ S.erase j, (Polynomial.X - Polynomial.C (α i)) ^ m).comp
          (Polynomial.X + Polynomial.C (α j)) = Rtilde := by
    rw [Polynomial.prod_comp]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    rw [Polynomial.pow_comp, Polynomial.sub_comp, Polynomial.X_comp, Polynomial.C_comp]
    congr 1
    rw [add_sub_assoc, ← Polynomial.C_sub, add_comm]
  have hcomp :
      (1 - bellRecipTaylorPoly S α j m *
          ∏ i ∈ S.erase j, (Polynomial.X - Polynomial.C (α i)) ^ m).comp
        (Polynomial.X + Polynomial.C (α j)) = 1 - Ttilde * Rtilde := by
    rw [Polynomial.sub_comp, Polynomial.one_comp, Polynomial.mul_comp, hcompT, hcompR]
  rw [hcomp, ← Polynomial.coeff_coe]
  have hcoeR : (Rtilde : PowerSeries K) = Φ := by
    rw [← Polynomial.coeToPowerSeries.ringHom_apply, map_prod]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    rw [map_pow, map_add, Polynomial.coeToPowerSeries.ringHom_apply,
      Polynomial.coeToPowerSeries.ringHom_apply, Polynomial.coe_C, Polynomial.coe_X]
  have hcoeffT :
      ∀ k < m, PowerSeries.coeff k (Ttilde : PowerSeries K) = PowerSeries.coeff k Φ⁻¹ := by
    intro k hk
    rw [Polynomial.coeff_coe]
    simp only [Ttilde, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
      mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_range, hk, ↓reduceIte]
  have hconst : PowerSeries.constantCoeff Φ ≠ 0 := by
    simp only [Φ, map_prod, map_pow, map_add, PowerSeries.constantCoeff_C,
      PowerSeries.constantCoeff_X, add_zero]
    exact Finset.prod_ne_zero_iff.mpr fun i hi ↦ pow_ne_zero m (sub_ne_zero.mpr (hα i hi))
  rw [Polynomial.coe_sub, Polynomial.coe_one, Polynomial.coe_mul, hcoeR, map_sub,
    PowerSeries.coeff_mul]
  have hsum :
      ∑ p ∈ Finset.antidiagonal n,
          PowerSeries.coeff p.1 (Ttilde : PowerSeries K) * PowerSeries.coeff p.2 Φ =
        ∑ p ∈ Finset.antidiagonal n,
          PowerSeries.coeff p.1 Φ⁻¹ * PowerSeries.coeff p.2 Φ :=
    Finset.sum_congr rfl fun p hp ↦ by
      have hp1 : p.1 < m := by have := Finset.mem_antidiagonal.mp hp; omega
      rw [hcoeffT p.1 hp1]
  rw [hsum, ← PowerSeries.coeff_mul, PowerSeries.inv_mul_cancel Φ hconst, sub_self]

/-- Unfolded sum form of `Combinatorics.X_sub_C_pow_dvd_one_sub_bellRecipTaylorPoly_mul`. -/
theorem X_sub_C_pow_dvd_one_sub_sum_completeBellPoly_mul {S : Finset ι} {α : ι → K} {j : ι}
    (m : ℕ) (hα : ∀ i ∈ S.erase j, α j ≠ α i) :
    (Polynomial.X - Polynomial.C (α j)) ^ m ∣
      (1 - (∑ k ∈ Finset.range m,
          Polynomial.C
            ((-1 : K) ^ k * deletedInvProd S α j m (α j) *
              completeBellPoly k (confluentNodeSeq S α j m) / (k.factorial : K)) *
            (Polynomial.X - Polynomial.C (α j)) ^ k) *
        ∏ i ∈ S.erase j, (Polynomial.X - Polynomial.C (α i)) ^ m) :=
  X_sub_C_pow_dvd_one_sub_bellRecipTaylorPoly_mul m hα

end ReciprocalTaylorBell

/-! ### Confluent partial fraction decomposition and Lagrange simple-pole specialization -/

section PolyMonicHelpers

variable {K ι : Type*} [Field K]

private lemma monic_prod_X_sub_C_pow (S : Finset ι) (α : ι → K) (m : ℕ) :
    (∏ i ∈ S, (Polynomial.X - Polynomial.C (α i)) ^ m).Monic :=
  Polynomial.monic_prod_of_monic S _ fun i _ ↦ (Polynomial.monic_X_sub_C (α i)).pow m

private lemma degree_prod_X_sub_C_pow (S : Finset ι) (α : ι → K) (m : ℕ) :
    (∏ i ∈ S, (Polynomial.X - Polynomial.C (α i)) ^ m).degree =
      ((S.card * m : ℕ) : WithBot ℕ) := by
  classical
  induction S using Finset.cons_induction with
  | empty => simp
  | cons a s ha ih =>
    rw [Finset.prod_cons, Finset.card_cons,
      ((Polynomial.monic_X_sub_C (α a)).pow m).degree_mul_comm,
      Polynomial.Monic.degree_mul ((Polynomial.monic_X_sub_C (α a)).pow m), ih]
    simp [Polynomial.degree_X_sub_C, add_mul, add_comm]

private lemma coeff_monic_of_degree_eq {P : Polynomial K} (hP : P.Monic) {d : ℕ}
    (hd : P.degree = (d : WithBot ℕ)) : P.coeff d = 1 := by
  have hnd : P.natDegree = d := Polynomial.natDegree_eq_of_degree_eq_some hd
  rw [← hnd, Polynomial.coeff_natDegree]
  exact hP.leadingCoeff

private lemma eval_finset_sum_local (s : Finset ι) (f : ι → Polynomial K) (x : K) :
    (∑ i ∈ s, f i).eval x = ∑ i ∈ s, (f i).eval x := by
  rw [← Polynomial.coe_evalRingHom, map_sum]

private lemma sum_div_local (s : Finset ι) (f : ι → K) (d : K) :
    (∑ i ∈ s, f i) / d = ∑ i ∈ s, f i / d := by
  simp_rw [div_eq_mul_inv, Finset.sum_mul]

end PolyMonicHelpers

section ConfluentPartialFraction

variable {K ι : Type*} [Field K] [CharZero K] [DecidableEq ι]

/-- Polynomial Taylor congruence modulo $(X - a)^m$ over a characteristic-zero field:
$(X - a)^m$ divides $Q(X) - \sum_{i = 0}^{m - 1} \frac{Q^{(i)}(a)}{i!} (X - a)^i$. -/
theorem X_sub_C_pow_dvd_sub_sum_taylor (Q : Polynomial K) (a : K) (m : ℕ) :
    (Polynomial.X - Polynomial.C a) ^ m ∣
      (Q - ∑ i ∈ Finset.range m,
        Polynomial.C ((Polynomial.derivative^[i] Q).eval a / (i.factorial : K)) *
          (Polynomial.X - Polynomial.C a) ^ i) := by
  rw [Polynomial.X_sub_C_pow_dvd_iff, Polynomial.X_pow_dvd_iff]
  intro n hnm
  have hcomp :
      (Q - ∑ i ∈ Finset.range m,
          Polynomial.C ((Polynomial.derivative^[i] Q).eval a / (i.factorial : K)) *
            (Polynomial.X - Polynomial.C a) ^ i).comp (Polynomial.X + Polynomial.C a) =
        Polynomial.taylor a Q -
          ∑ i ∈ Finset.range m,
            Polynomial.C ((Polynomial.derivative^[i] Q).eval a / (i.factorial : K)) *
              Polynomial.X ^ i := by
    rw [Polynomial.sub_comp, ← Polynomial.taylor_apply, Polynomial.sum_comp]
    congr 1
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Polynomial.mul_comp, Polynomial.C_comp, Polynomial.pow_comp, Polynomial.sub_comp,
      Polynomial.X_comp, Polynomial.C_comp, add_sub_cancel_right]
  rw [hcomp, Polynomial.coeff_sub, Polynomial.taylor_coeff]
  simp only [Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
    mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_range, hnm, ↓reduceIte]
  have hderiv :
      (Polynomial.derivative^[n] Q).eval a =
        (n.factorial : K) * (Polynomial.hasseDeriv n Q).eval a := by
    rw [← Polynomial.factorial_smul_hasseDeriv]; simp
  have hn0 : (n.factorial : K) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  rw [hderiv, mul_div_cancel_left₀ _ hn0, sub_self]

/-- Cleared-denominator polynomial identity for confluent partial fractions via complete Bell
polynomials: for distinct nodes $\{\alpha_i\}_{i \in S}$, $m \in \mathbb{N}$, and
$\deg(Q) < \deg(P)$,
$$Q(X) = \sum_{j \in S} \Bigl(\prod_{a \in S \setminus \{j\}} (X - \alpha_a)^m\Bigr)
  \sum_{i = 0}^{m - 1} \sum_{k = 0}^{m - 1 - i}
    \frac{(-1)^k g_j(\alpha_j) B_k(x^{(m)}(S, \alpha, j)) Q^{(i)}(\alpha_j)}{i!\,k!}
    (X - \alpha_j)^{i + k}.$$ -/
theorem eq_sum_completeBellPoly_mul_prod_erase {S : Finset ι} {α : ι → K}
    (hα : Set.InjOn α S) {m : ℕ} {Q : Polynomial K}
    (hdeg : Q.degree < (∏ i ∈ S, (Polynomial.X - Polynomial.C (α i)) ^ m).degree) :
    Q = ∑ j ∈ S,
      (∏ a ∈ S.erase j, (Polynomial.X - Polynomial.C (α a)) ^ m) *
        ∑ i ∈ Finset.range m, ∑ k ∈ Finset.range (m - i),
          Polynomial.C
            ((-1 : K) ^ k * deletedInvProd S α j m (α j) *
              completeBellPoly k (confluentNodeSeq S α j m) *
              (Polynomial.derivative^[i] Q).eval (α j) /
              ((i.factorial : K) * (k.factorial : K))) *
            (Polynomial.X - Polynomial.C (α j)) ^ (i + k) := by
  let R : ι → Polynomial K := fun j ↦ ∏ a ∈ S.erase j, (Polynomial.X - Polynomial.C (α a)) ^ m
  let N : ι → Polynomial K := fun j ↦
    ∑ i ∈ Finset.range m, ∑ k ∈ Finset.range (m - i),
      Polynomial.C
        ((-1 : K) ^ k * deletedInvProd S α j m (α j) *
          completeBellPoly k (confluentNodeSeq S α j m) *
          (Polynomial.derivative^[i] Q).eval (α j) /
          ((i.factorial : K) * (k.factorial : K))) *
        (Polynomial.X - Polynomial.C (α j)) ^ (i + k)
  let F : Polynomial K := ∑ j ∈ S, R j * N j
  suffices hsub : Q - F = 0 from sub_eq_zero.mp hsub
  have hdvd_each : ∀ j₀ ∈ S, (Polynomial.X - Polynomial.C (α j₀)) ^ m ∣ (Q - F) := by
    intro j₀ hj₀
    have hα_ne : ∀ a ∈ S.erase j₀, α j₀ ≠ α a := by
      intro a ha heq
      rcases Finset.mem_erase.mp ha with ⟨haj₀, haS⟩
      exact haj₀ (hα haS hj₀ heq.symm)
    have hF_split : F = R j₀ * N j₀ + ∑ j ∈ S.erase j₀, R j * N j := by
      simpa [F] using (Finset.add_sum_erase S (fun j ↦ R j * N j) hj₀).symm
    have hdvd_rest :
        (Polynomial.X - Polynomial.C (α j₀)) ^ m ∣ ∑ j ∈ S.erase j₀, R j * N j := by
      refine Finset.dvd_sum fun j hj ↦ dvd_mul_of_dvd_left ?_ (N j)
      rcases Finset.mem_erase.mp hj with ⟨hjj₀, _⟩
      exact Finset.dvd_prod_of_mem _ (Finset.mem_erase.mpr ⟨Ne.symm hjj₀, hj₀⟩)
    let U : Polynomial K :=
      ∑ i ∈ Finset.range m,
        Polynomial.C ((Polynomial.derivative^[i] Q).eval (α j₀) / (i.factorial : K)) *
          (Polynomial.X - Polynomial.C (α j₀)) ^ i
    let T : Polynomial K := bellRecipTaylorPoly S α j₀ m
    have hdvd_UT_N : (Polynomial.X - Polynomial.C (α j₀)) ^ m ∣ (U * T - N j₀) := by
      have hUT :
          U * T = N j₀ +
            ∑ i ∈ Finset.range m, ∑ k ∈ Finset.Ico (m - i) m,
              Polynomial.C
                ((-1 : K) ^ k * deletedInvProd S α j₀ m (α j₀) *
                  completeBellPoly k (confluentNodeSeq S α j₀ m) *
                  (Polynomial.derivative^[i] Q).eval (α j₀) /
                  ((i.factorial : K) * (k.factorial : K))) *
                (Polynomial.X - Polynomial.C (α j₀)) ^ (i + k) := by
        simp only [U, T, bellRecipTaylorPoly_def, N, Finset.sum_mul]
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [Finset.mul_sum, ← Finset.sum_range_add_sum_Ico _ (Nat.sub_le m i)]
        congr 1 <;>
        · refine Finset.sum_congr rfl fun k _ ↦ ?_
          rw [mul_mul_mul_comm, ← Polynomial.C_mul, ← pow_add]; congr 2; ring
      rw [hUT, add_sub_cancel_left]
      refine Finset.dvd_sum fun i _ ↦ Finset.dvd_sum fun k hk ↦ ?_
      have hik : m ≤ i + k := by have := (Finset.mem_Ico.mp hk).1; omega
      exact dvd_mul_of_dvd_right (pow_dvd_pow _ hik) _
    have hdecomp :
        Q - F = (Q - U) + U * (1 - T * R j₀) + R j₀ * (U * T - N j₀) -
          ∑ j ∈ S.erase j₀, R j * N j := by rw [hF_split]; ring
    rw [hdecomp]
    refine dvd_sub (dvd_add (dvd_add (X_sub_C_pow_dvd_sub_sum_taylor Q (α j₀) m) ?_) ?_) hdvd_rest
    · exact dvd_mul_of_dvd_right (X_sub_C_pow_dvd_one_sub_bellRecipTaylorPoly_mul m hα_ne) U
    · exact dvd_mul_of_dvd_right hdvd_UT_N (R j₀)
  have hdvd_prod :
      (∏ j ∈ S, (Polynomial.X - Polynomial.C (α j)) ^ m) ∣ (Q - F) := by
    refine Finset.prod_dvd_of_coprime (fun a ha b hb hab ↦ ?_) hdvd_each
    have hne : α a ≠ α b := fun heq ↦ hab (hα ha hb heq)
    exact (Polynomial.isCoprime_X_sub_C_of_isUnit_sub (sub_ne_zero.mpr hne).isUnit).pow
  have hdeg_F : F.degree < (∏ i ∈ S, (Polynomial.X - Polynomial.C (α i)) ^ m).degree := by
    rw [degree_prod_X_sub_C_pow]
    have hbotS : (⊥ : WithBot ℕ) < ((S.card * m : ℕ) : WithBot ℕ) :=
      WithBot.bot_lt_coe (S.card * m)
    refine (Polynomial.degree_sum_le S _).trans_lt ((Finset.sup_lt_iff hbotS).mpr fun j hj ↦ ?_)
    have hbotM : (⊥ : WithBot ℕ) < (m : WithBot ℕ) := WithBot.bot_lt_coe m
    have hdeg_N : (N j).degree < (m : WithBot ℕ) := by
      refine (Polynomial.degree_sum_le _ _).trans_lt ((Finset.sup_lt_iff hbotM).mpr fun i hi ↦ ?_)
      refine (Polynomial.degree_sum_le _ _).trans_lt ((Finset.sup_lt_iff hbotM).mpr fun k hk ↦ ?_)
      have hik : i + k < m := by
        have h1 := Finset.mem_range.mp hi
        have h2 := Finset.mem_range.mp hk
        omega
      exact (degree_C_mul_X_sub_C_pow_le_local _ (α j) (i + k)).trans_lt (Nat.cast_lt.mpr hik)
    have hcard : (S.erase j).card * m + m = S.card * m := by
      have hpos : 1 ≤ S.card := Finset.card_pos.mpr ⟨j, hj⟩
      rw [Finset.card_erase_of_mem hj]
      calc
        (S.card - 1) * m + m = (S.card - 1 + 1) * m := by ring
        _ = S.card * m := by rw [Nat.sub_add_cancel hpos]
    calc
      (R j * N j).degree
        ≤ (R j).degree + (N j).degree := Polynomial.degree_mul_le _ _
      _ = (((S.erase j).card * m : ℕ) : WithBot ℕ) + (N j).degree := by
            rw [degree_prod_X_sub_C_pow]
      _ < (((S.erase j).card * m : ℕ) : WithBot ℕ) + (m : WithBot ℕ) :=
            WithBot.add_lt_add_left WithBot.coe_ne_bot hdeg_N
      _ = ((S.card * m : ℕ) : WithBot ℕ) := by exact_mod_cast hcard
  have hdeg_sub :
      (Q - F).degree < (∏ i ∈ S, (Polynomial.X - Polynomial.C (α i)) ^ m).degree :=
    (Polynomial.degree_sub_le Q F).trans_lt (max_lt hdeg hdeg_F)
  exact Polynomial.eq_zero_of_dvd_of_degree_lt hdvd_prod hdeg_sub

/-- Rational confluent partial fraction decomposition over any field $K$ of characteristic zero
via complete Bell polynomials: for $\alpha$ injective on $S$, $m \in \mathbb{N}$,
$P(X) = \prod_{i \in S} (X - \alpha_i)^m$, $\deg(Q) < \deg(P)$, and $x \in K$ avoiding all poles
$\alpha_i$ ($i \in S$),
$$\frac{Q(x)}{P(x)} = \sum_{j \in S} \sum_{i = 0}^{m - 1} \sum_{k = 0}^{m - 1 - i}
  \frac{(-1)^k g_j(\alpha_j) B_k(x^{(m)}(S, \alpha, j)) Q^{(i)}(\alpha_j)}
       {i!\,k!\,(x - \alpha_j)^{m - i - k}}.$$ -/
theorem eval_div_prod_pow_eq_sum_completeBellPoly {S : Finset ι} {α : ι → K}
    (hα : Set.InjOn α S) {m : ℕ} {Q : Polynomial K}
    (hdeg : Q.degree < (∏ i ∈ S, (Polynomial.X - Polynomial.C (α i)) ^ m).degree)
    {x : K} (hx : ∀ i ∈ S, x ≠ α i) :
    Q.eval x / (∏ i ∈ S, (Polynomial.X - Polynomial.C (α i)) ^ m).eval x =
      ∑ j ∈ S, ∑ i ∈ Finset.range m, ∑ k ∈ Finset.range (m - i),
        (-1 : K) ^ k * deletedInvProd S α j m (α j) *
          completeBellPoly k (confluentNodeSeq S α j m) *
          (Polynomial.derivative^[i] Q).eval (α j) /
          ((i.factorial : K) * (k.factorial : K) * (x - α j) ^ (m - i - k)) := by
  let P : Polynomial K := ∏ i ∈ S, (Polynomial.X - Polynomial.C (α i)) ^ m
  have hPx : P.eval x = ∏ i ∈ S, (x - α i) ^ m := by simp [P, Polynomial.eval_prod]
  have hQ := congrArg (Polynomial.eval x) (eq_sum_completeBellPoly_mul_prod_erase hα hdeg)
  rw [hQ, hPx, eval_finset_sum_local, sum_div_local]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  rw [Polynomial.eval_mul, Polynomial.eval_prod, eval_finset_sum_local, Finset.mul_sum,
    sum_div_local]
  have hprod_split :
      ∏ a ∈ S, (x - α a) ^ m = (x - α j) ^ m * ∏ a ∈ S.erase j, (x - α a) ^ m :=
    (Finset.mul_prod_erase S (fun a ↦ (x - α a) ^ m) hj).symm
  have hR_ne : (∏ a ∈ S.erase j, (x - α a) ^ m) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun a ha ↦
      pow_ne_zero m (sub_ne_zero.mpr (hx a (Finset.mem_of_mem_erase ha)))
  have hxj_ne : x - α j ≠ 0 := sub_ne_zero.mpr (hx j hj)
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  rw [eval_finset_sum_local, Finset.mul_sum, sum_div_local]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hik : i + k ≤ m := by
    have h1 := Finset.mem_range.mp hi
    have h2 := Finset.mem_range.mp hk
    omega
  have hpow_split : (x - α j) ^ m = (x - α j) ^ (i + k) * (x - α j) ^ (m - i - k) := by
    rw [← pow_add, show i + k + (m - i - k) = m by omega]
  have h_eval_R :
      (∏ a ∈ S.erase j, ((Polynomial.X - Polynomial.C (α a)) ^ m).eval x) =
        ∏ a ∈ S.erase j, (x - α a) ^ m := by simp
  rw [h_eval_R, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_sub,
    Polynomial.eval_X, Polynomial.eval_C, hprod_split, hpow_split]
  have hpow_ik_ne : (x - α j) ^ (i + k) ≠ 0 := pow_ne_zero _ hxj_ne
  have hpow_rem_ne : (x - α j) ^ (m - i - k) ≠ 0 := pow_ne_zero _ hxj_ne
  have hi_ne : (i.factorial : K) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero i)
  have hk_ne : (k.factorial : K) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
  field_simp

/-- Variant of `Combinatorics.eval_div_prod_pow_eq_sum_completeBellPoly` with the denominator
evaluated directly as $\prod_{i \in S} (x - \alpha_i)^m$. -/
theorem eval_div_prod_sub_pow_eq_sum_completeBellPoly {S : Finset ι} {α : ι → K}
    (hα : Set.InjOn α S) {m : ℕ} {Q : Polynomial K}
    (hdeg : Q.degree < ((S.card * m : ℕ) : WithBot ℕ)) {x : K} (hx : ∀ i ∈ S, x ≠ α i) :
    Q.eval x / (∏ i ∈ S, (x - α i) ^ m) =
      ∑ j ∈ S, ∑ i ∈ Finset.range m, ∑ k ∈ Finset.range (m - i),
        (-1 : K) ^ k * deletedInvProd S α j m (α j) *
          completeBellPoly k (confluentNodeSeq S α j m) *
          (Polynomial.derivative^[i] Q).eval (α j) /
          ((i.factorial : K) * (k.factorial : K) * (x - α j) ^ (m - i - k)) := by
  have hdeg' : Q.degree < (∏ i ∈ S, (Polynomial.X - Polynomial.C (α i)) ^ m).degree := by
    rwa [degree_prod_X_sub_C_pow]
  have hPx : (∏ i ∈ S, (Polynomial.X - Polynomial.C (α i)) ^ m).eval x =
      ∏ i ∈ S, (x - α i) ^ m := by simp [Polynomial.eval_prod]
  rw [← hPx]
  exact eval_div_prod_pow_eq_sum_completeBellPoly hα hdeg' hx

/-- Cleared-denominator Lagrange partial fraction identity ($m = 1$ specialization):
$Q(X) = \sum_{j \in S} \frac{Q(\alpha_j)}{\prod_{i \in S \setminus \{j\}} (\alpha_j - \alpha_i)}
\prod_{i \in S \setminus \{j\}} (X - \alpha_i)$ when
$\deg(Q) < \deg(\prod_{i \in S} (X - \alpha_i))$. -/
theorem eq_sum_eval_div_prod_erase_mul {S : Finset ι} {α : ι → K} (hα : Set.InjOn α S)
    {Q : Polynomial K}
    (hdeg : Q.degree < (∏ i ∈ S, (Polynomial.X - Polynomial.C (α i))).degree) :
    Q = ∑ j ∈ S,
      Polynomial.C (Q.eval (α j) / ∏ i ∈ S.erase j, (α j - α i)) *
        ∏ i ∈ S.erase j, (Polynomial.X - Polynomial.C (α i)) := by
  have hdeg1 : Q.degree < (∏ i ∈ S, (Polynomial.X - Polynomial.C (α i)) ^ 1).degree := by
    simpa using hdeg
  have hmain := eq_sum_completeBellPoly_mul_prod_erase hα hdeg1
  conv_lhs => rw [hmain]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp only [Finset.range_one, Finset.sum_singleton, Nat.sub_zero, add_zero, pow_zero, pow_one,
    one_mul, mul_one, deletedInvProd_one, completeBellPoly_zero, Function.iterate_zero, id_eq,
    Nat.factorial_zero, Nat.cast_one, div_eq_mul_inv]
  rw [mul_comm]
  congr 2
  ring

/-- Simple-pole Lagrange partial fraction identity ($m = 1$ specialization):
$$\frac{Q(x)}{\prod_{i \in S} (x - \alpha_i)} =
  \sum_{j \in S} \frac{Q(\alpha_j)}
    {\bigl(\prod_{i \in S \setminus \{j\}} (\alpha_j - \alpha_i)\bigr)(x - \alpha_j)}.$$ -/
theorem eval_div_prod_sub_eq_sum_eval_div {S : Finset ι} {α : ι → K} (hα : Set.InjOn α S)
    {Q : Polynomial K}
    (hdeg : Q.degree < (∏ i ∈ S, (Polynomial.X - Polynomial.C (α i))).degree)
    {x : K} (hx : ∀ i ∈ S, x ≠ α i) :
    Q.eval x / (∏ i ∈ S, (x - α i)) =
      ∑ j ∈ S, Q.eval (α j) / ((∏ i ∈ S.erase j, (α j - α i)) * (x - α j)) := by
  have hdeg1 : Q.degree < ((S.card * 1 : ℕ) : WithBot ℕ) := by
    have h1 : (∏ i ∈ S, (Polynomial.X - Polynomial.C (α i))).degree =
        ((S.card * 1 : ℕ) : WithBot ℕ) := by simpa using degree_prod_X_sub_C_pow S α 1
    rwa [← h1]
  have hmain := eval_div_prod_sub_pow_eq_sum_completeBellPoly hα hdeg1 hx
  simpa [div_eq_mul_inv, mul_assoc, mul_left_comm, mul_comm] using hmain

end ConfluentPartialFraction

/-! ### Asymptotic residue identity and Euler's finite-difference formula -/

section AsymptoticResidue

variable {K ι : Type*} [Field K] [CharZero K] [DecidableEq ι]

/-- Global asymptotic residue / top-degree coefficient identity via complete Bell polynomials:
for $|S| \ge 1$, $m \ge 1$, $\alpha$ injective on $S$, and $\deg(Q) < |S|\,m$,
$$\sum_{j \in S} \sum_{i = 0}^{m - 1}
  \frac{(-1)^{m - 1 - i} g_j(\alpha_j) B_{m - 1 - i}(x^{(m)}(S, \alpha, j)) Q^{(i)}(\alpha_j)}
       {i!\,(m - 1 - i)!}
  = [X^{|S| m - 1}]\,Q(X).$$ -/
theorem sum_completeBellPoly_iterate_derivative_eq_coeff {S : Finset ι} (hS : 1 ≤ S.card)
    {α : ι → K} (hα : Set.InjOn α S) {m : ℕ} (hm : 1 ≤ m) {Q : Polynomial K}
    (hdeg : Q.degree < ((S.card * m : ℕ) : WithBot ℕ)) :
    (∑ j ∈ S, ∑ i ∈ Finset.range m,
      (-1 : K) ^ (m - 1 - i) * deletedInvProd S α j m (α j) *
        completeBellPoly (m - 1 - i) (confluentNodeSeq S α j m) *
        (Polynomial.derivative^[i] Q).eval (α j) /
        ((i.factorial : K) * ((m - 1 - i).factorial : K))) =
      Q.coeff (S.card * m - 1) := by
  have hdeg' : Q.degree < (∏ i ∈ S, (Polynomial.X - Polynomial.C (α i)) ^ m).degree := by
    rwa [degree_prod_X_sub_C_pow]
  have hsm : S.card * m - 1 + 1 = S.card * m := Nat.sub_add_cancel (Nat.mul_pos hS hm)
  have hQ := congrArg (fun P : Polynomial K ↦ P.coeff (S.card * m - 1))
    (eq_sum_completeBellPoly_mul_prod_erase hα hdeg')
  rw [Polynomial.finsetSum_coeff] at hQ
  rw [hQ]; symm
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  rw [Finset.mul_sum, Polynomial.finsetSum_coeff]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  have him : i < m := Finset.mem_range.mp hi
  rw [Finset.mul_sum, Polynomial.finsetSum_coeff]
  let Rj : Polynomial K := ∏ a ∈ S.erase j, (Polynomial.X - Polynomial.C (α a)) ^ m
  have hRj_monic : Rj.Monic := monic_prod_X_sub_C_pow (S.erase j) α m
  have hRj_deg : Rj.degree = (((S.card - 1) * m : ℕ) : WithBot ℕ) := by
    rw [degree_prod_X_sub_C_pow, Finset.card_erase_of_mem hj]
  have htop_mem : m - 1 - i ∈ Finset.range (m - i) := by rw [Finset.mem_range]; omega
  rw [Finset.sum_eq_single (m - 1 - i)]
  · have hM_monic : (Rj * (Polynomial.X - Polynomial.C (α j)) ^ (i + (m - 1 - i))).Monic :=
      hRj_monic.mul ((Polynomial.monic_X_sub_C (α j)).pow _)
    have hM_deg :
        (Rj * (Polynomial.X - Polynomial.C (α j)) ^ (i + (m - 1 - i))).degree =
          ((S.card * m - 1 : ℕ) : WithBot ℕ) := by
      rw [((Polynomial.monic_X_sub_C (α j)).pow _).degree_mul, hRj_deg]
      simp only [Polynomial.degree_pow, Polynomial.degree_X_sub_C, nsmul_eq_mul, mul_one]
      have h2 : (S.card - 1) * m + m = S.card * m := by
        calc
          (S.card - 1) * m + m = (S.card - 1 + 1) * m := by ring
          _ = S.card * m := by rw [Nat.sub_add_cancel hS]
      have hd_eq : (S.card - 1) * m + (i + (m - 1 - i)) = S.card * m - 1 := by omega
      exact_mod_cast hd_eq
    rw [mul_left_comm Rj (Polynomial.C _), Polynomial.coeff_C_mul,
      coeff_monic_of_degree_eq hM_monic hM_deg, mul_one]
  · intro k hk hkne
    have hkm : k < m - 1 - i := by have := Finset.mem_range.mp hk; omega
    rw [mul_left_comm Rj (Polynomial.C _), Polynomial.coeff_C_mul]
    have hdeg_lt :
        (Rj * (Polynomial.X - Polynomial.C (α j)) ^ (i + k)).degree <
          ((S.card * m - 1 : ℕ) : WithBot ℕ) := by
      rw [((Polynomial.monic_X_sub_C (α j)).pow _).degree_mul, hRj_deg]
      simp only [Polynomial.degree_pow, Polynomial.degree_X_sub_C, nsmul_eq_mul, mul_one]
      have h2 : (S.card - 1) * m + m = S.card * m := by
        calc
          (S.card - 1) * m + m = (S.card - 1 + 1) * m := by ring
          _ = S.card * m := by rw [Nat.sub_add_cancel hS]
      have hlt_nat : (S.card - 1) * m + (i + k) < S.card * m - 1 := by omega
      exact_mod_cast hlt_nat
    rw [Polynomial.coeff_eq_zero_of_degree_lt hdeg_lt, mul_zero]
  · intro hnot; exact absurd htop_mem hnot

/-- Vanishing of the asymptotic confluent Bell residue sum when $\deg(Q) < |S|\,m - 1$. -/
theorem sum_completeBellPoly_iterate_derivative_eq_zero {S : Finset ι} (hS : 1 ≤ S.card)
    {α : ι → K} (hα : Set.InjOn α S) {m : ℕ} (hm : 1 ≤ m) {Q : Polynomial K}
    (hdeg : Q.degree < ((S.card * m - 1 : ℕ) : WithBot ℕ)) :
    (∑ j ∈ S, ∑ i ∈ Finset.range m,
      (-1 : K) ^ (m - 1 - i) * deletedInvProd S α j m (α j) *
        completeBellPoly (m - 1 - i) (confluentNodeSeq S α j m) *
        (Polynomial.derivative^[i] Q).eval (α j) /
        ((i.factorial : K) * ((m - 1 - i).factorial : K))) = 0 := by
  have hpos : 1 ≤ S.card * m := Nat.mul_pos hS hm
  have hlt : ((S.card * m - 1 : ℕ) : WithBot ℕ) < ((S.card * m : ℕ) : WithBot ℕ) :=
    Nat.cast_lt.mpr (by omega)
  rw [sum_completeBellPoly_iterate_derivative_eq_coeff hS hα hm (hdeg.trans hlt)]
  exact Polynomial.coeff_eq_zero_of_degree_lt hdeg

/-- Leading-coefficient evaluation of the asymptotic confluent Bell residue sum when
$\deg(Q) = |S|\,m - 1$. -/
theorem sum_completeBellPoly_iterate_derivative_eq_leadingCoeff {S : Finset ι} (hS : 1 ≤ S.card)
    {α : ι → K} (hα : Set.InjOn α S) {m : ℕ} (hm : 1 ≤ m) {Q : Polynomial K}
    (hdeg : Q.degree = ((S.card * m - 1 : ℕ) : WithBot ℕ)) :
    (∑ j ∈ S, ∑ i ∈ Finset.range m,
      (-1 : K) ^ (m - 1 - i) * deletedInvProd S α j m (α j) *
        completeBellPoly (m - 1 - i) (confluentNodeSeq S α j m) *
        (Polynomial.derivative^[i] Q).eval (α j) /
        ((i.factorial : K) * ((m - 1 - i).factorial : K))) = Q.leadingCoeff := by
  have hpos : 1 ≤ S.card * m := Nat.mul_pos hS hm
  have hlt : Q.degree < ((S.card * m : ℕ) : WithBot ℕ) := by
    rw [hdeg]; exact Nat.cast_lt.mpr (by omega)
  rw [sum_completeBellPoly_iterate_derivative_eq_coeff hS hα hm hlt]
  have hnd : Q.natDegree = S.card * m - 1 := Polynomial.natDegree_eq_of_degree_eq_some hdeg
  rw [← hnd, Polynomial.coeff_natDegree]

/-- Simple-pole ($m = 1$) Lagrange residue identity: for $|S| \ge 1$, $\alpha$ injective on $S$,
and $\deg(Q) < |S|$,
$$\sum_{j \in S} \frac{Q(\alpha_j)}{\prod_{i \in S \setminus \{j\}} (\alpha_j - \alpha_i)} =
  [X^{|S| - 1}]\,Q(X).$$ -/
theorem sum_eval_div_prod_erase_sub_eq_coeff {S : Finset ι} (hS : 1 ≤ S.card) {α : ι → K}
    (hα : Set.InjOn α S) {Q : Polynomial K} (hdeg : Q.degree < (S.card : WithBot ℕ)) :
    (∑ j ∈ S, Q.eval (α j) / ∏ i ∈ S.erase j, (α j - α i)) = Q.coeff (S.card - 1) := by
  have hdeg1 : Q.degree < ((S.card * 1 : ℕ) : WithBot ℕ) := by simpa using hdeg
  have hmain := sum_completeBellPoly_iterate_derivative_eq_coeff hS hα le_rfl hdeg1
  simpa [div_eq_mul_inv, mul_comm] using hmain

/-- Vanishing of the simple-pole residue sum when $\deg(Q) < |S| - 1$. -/
theorem sum_eval_div_prod_erase_sub_eq_zero {S : Finset ι} (hS : 1 ≤ S.card) {α : ι → K}
    (hα : Set.InjOn α S) {Q : Polynomial K}
    (hdeg : Q.degree < ((S.card - 1 : ℕ) : WithBot ℕ)) :
    (∑ j ∈ S, Q.eval (α j) / ∏ i ∈ S.erase j, (α j - α i)) = 0 := by
  have hlt : ((S.card - 1 : ℕ) : WithBot ℕ) < (S.card : WithBot ℕ) :=
    Nat.cast_lt.mpr (by omega)
  rw [sum_eval_div_prod_erase_sub_eq_coeff hS hα (hdeg.trans hlt)]
  exact Polynomial.coeff_eq_zero_of_degree_lt hdeg

/-- Leading-coefficient evaluation of the simple-pole residue sum when $\deg(Q) = |S| - 1$. -/
theorem sum_eval_div_prod_erase_sub_eq_leadingCoeff {S : Finset ι} (hS : 1 ≤ S.card) {α : ι → K}
    (hα : Set.InjOn α S) {Q : Polynomial K}
    (hdeg : Q.degree = ((S.card - 1 : ℕ) : WithBot ℕ)) :
    (∑ j ∈ S, Q.eval (α j) / ∏ i ∈ S.erase j, (α j - α i)) = Q.leadingCoeff := by
  have hlt : Q.degree < (S.card : WithBot ℕ) := by
    rw [hdeg]; exact Nat.cast_lt.mpr (by omega)
  rw [sum_eval_div_prod_erase_sub_eq_coeff hS hα hlt]
  have hnd : Q.natDegree = S.card - 1 := Polynomial.natDegree_eq_of_degree_eq_some hdeg
  rw [← hnd, Polynomial.coeff_natDegree]

end AsymptoticResidue

section EulerFiniteDifference

private lemma prod_erase_range_sub_rat {n j : ℕ} (hj : j ≤ n) :
    (∏ i ∈ (Finset.range (n + 1)).erase j, ((j : ℚ) - (i : ℚ))) =
      (-1 : ℚ) ^ (n - j) * (j.factorial : ℚ) * ((n - j).factorial : ℚ) := by
  have hdisj : Disjoint (Finset.range j) (Finset.Ico (j + 1) (n + 1)) :=
    Finset.disjoint_left.mpr fun x hx1 hx2 ↦ by
      rw [Finset.mem_range] at hx1; rw [Finset.mem_Ico] at hx2; omega
  have hpart :
      (Finset.range (n + 1)).erase j =
        Finset.disjUnion (Finset.range j) (Finset.Ico (j + 1) (n + 1)) hdisj := by
    ext x
    rw [Finset.mem_erase, Finset.mem_disjUnion, Finset.mem_range, Finset.mem_range, Finset.mem_Ico]
    omega
  rw [hpart, Finset.prod_disjUnion]
  have hleft : (∏ i ∈ Finset.range j, ((j : ℚ) - (i : ℚ))) = (j.factorial : ℚ) := by
    rw [← Finset.prod_range_reflect (fun i ↦ (j : ℚ) - (i : ℚ)) j]
    have hcongr :
        (∏ i ∈ Finset.range j, ((j : ℚ) - ((j - 1 - i : ℕ) : ℚ))) =
          ∏ i ∈ Finset.range j, ((i + 1 : ℕ) : ℚ) := by
      refine Finset.prod_congr rfl fun i hi ↦ ?_
      have hij : i < j := Finset.mem_range.mp hi
      have hcast : ((j - 1 - i : ℕ) : ℚ) + ((i + 1 : ℕ) : ℚ) = (j : ℚ) := by
        exact_mod_cast (by omega : j - 1 - i + (i + 1) = j)
      linarith
    rw [hcongr, ← Nat.cast_prod, Finset.prod_range_add_one_eq_factorial]
  have hright :
      (∏ i ∈ Finset.Ico (j + 1) (n + 1), ((j : ℚ) - (i : ℚ))) =
        (-1 : ℚ) ^ (n - j) * ((n - j).factorial : ℚ) := by
    rw [Finset.prod_Ico_eq_prod_range, show n + 1 - (j + 1) = n - j by omega]
    have hcongr :
        (∏ k ∈ Finset.range (n - j), ((j : ℚ) - ((j + 1 + k : ℕ) : ℚ))) =
          ∏ k ∈ Finset.range (n - j), ((-1 : ℚ) * ((k + 1 : ℕ) : ℚ)) :=
      Finset.prod_congr rfl fun k _ ↦ by push_cast; ring
    rw [hcongr, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_range, ← Nat.cast_prod,
      Finset.prod_range_add_one_eq_factorial]
  rw [hleft, hright]; ring

private lemma euler_alternating_sum_pow_rat {n l : ℕ} (hln : l ≤ n) :
    (∑ j ∈ Finset.range (n + 1), (n.choose j : ℚ) * (-1 : ℚ) ^ j * (j : ℚ) ^ l) =
      if l < n then 0 else (-1 : ℚ) ^ n * (n.factorial : ℚ) := by
  have hS : 1 ≤ (Finset.range (n + 1)).card := by simp
  have hinj : Set.InjOn (fun j : ℕ ↦ (j : ℚ)) (Finset.range (n + 1)) :=
    Nat.cast_injective.injOn
  have hdeg : (Polynomial.X ^ l : Polynomial ℚ).degree <
      ((Finset.range (n + 1)).card : WithBot ℕ) := by
    rw [Finset.card_range, Polynomial.degree_X_pow]
    exact Nat.cast_lt.mpr (Nat.lt_succ_of_le hln)
  have hres := sum_eval_div_prod_erase_sub_eq_coeff hS hinj hdeg
  rw [Finset.card_range, Nat.add_sub_cancel, Polynomial.coeff_X_pow] at hres
  have hmul := congrArg (fun z : ℚ ↦ (-1 : ℚ) ^ n * (n.factorial : ℚ) * z) hres
  rw [Finset.mul_sum] at hmul
  have hterms :
      (∑ j ∈ Finset.range (n + 1),
        (-1 : ℚ) ^ n * (n.factorial : ℚ) *
          ((Polynomial.X ^ l : Polynomial ℚ).eval (j : ℚ) /
            ∏ i ∈ (Finset.range (n + 1)).erase j, ((j : ℚ) - (i : ℚ)))) =
        ∑ j ∈ Finset.range (n + 1), (n.choose j : ℚ) * (-1 : ℚ) ^ j * (j : ℚ) ^ l := by
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hjn : j ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    rw [Polynomial.eval_pow, Polynomial.eval_X, prod_erase_range_sub_rat hjn]
    have hch : (n.choose j : ℚ) * (j.factorial : ℚ) * ((n - j).factorial : ℚ) =
        (n.factorial : ℚ) := by exact_mod_cast Nat.choose_mul_factorial_mul_factorial hjn
    have hj0 : (j.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero j)
    have hnj0 : ((n - j).factorial : ℚ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (n - j))
    have hsign_ne : (-1 : ℚ) ^ (n - j) ≠ 0 := pow_ne_zero _ (by norm_num)
    have hd_ne : (-1 : ℚ) ^ (n - j) * (j.factorial : ℚ) * ((n - j).factorial : ℚ) ≠ 0 :=
      mul_ne_zero (mul_ne_zero hsign_ne hj0) hnj0
    have hpow1 : (-1 : ℚ) ^ (n - j) * (-1 : ℚ) ^ j = (-1 : ℚ) ^ n := by
      rw [← pow_add, Nat.sub_add_cancel hjn]
    rw [← mul_div_assoc, div_eq_iff hd_ne]
    calc
      (-1 : ℚ) ^ n * (n.factorial : ℚ) * (j : ℚ) ^ l
        = ((-1 : ℚ) ^ (n - j) * (-1 : ℚ) ^ j) *
            ((n.choose j : ℚ) * (j.factorial : ℚ) * ((n - j).factorial : ℚ)) *
            (j : ℚ) ^ l := by rw [hpow1, hch]
      _ = (n.choose j : ℚ) * (-1 : ℚ) ^ j * (j : ℚ) ^ l *
            ((-1 : ℚ) ^ (n - j) * (j.factorial : ℚ) * ((n - j).factorial : ℚ)) := by ring
  rw [hterms] at hmul
  rw [hmul]
  by_cases hlt : l < n
  · have hne : n ≠ l := ne_of_gt hlt
    simp [hlt, hne]
  · have heq : l = n := le_antisymm hln (Nat.le_of_not_lt hlt)
    subst heq; simp

/-- Euler's finite-difference formula over an arbitrary ring $R$: for $0 \le l \le n$,
$$\sum_{j = 0}^{n} \binom{n}{j} (-1)^j j^l =
  \begin{cases} 0, & 0 \le l < n, \\ (-1)^n n!, & l = n. \end{cases}$$ -/
theorem euler_alternating_sum_pow_eq {R : Type*} [Ring R] {n l : ℕ} (hln : l ≤ n) :
    (∑ j ∈ Finset.range (n + 1), (n.choose j : R) * (-1 : R) ^ j * (j : R) ^ l) =
      if l < n then 0 else (-1 : R) ^ n * (n.factorial : R) := by
  have hZ :
      (∑ j ∈ Finset.range (n + 1), (n.choose j : ℤ) * (-1 : ℤ) ^ j * (j : ℤ) ^ l) =
        if l < n then 0 else (-1 : ℤ) ^ n * (n.factorial : ℤ) := by
    apply Int.cast_injective (α := ℚ)
    have hrat := euler_alternating_sum_pow_rat hln
    push_cast
    split_ifs at hrat ⊢ <;> simpa using hrat
  have hmap := congrArg (Int.castRingHom R) hZ
  simpa only [map_sum, map_mul, map_pow, map_neg, map_one, map_natCast,
    apply_ite (Int.castRingHom R), map_zero] using hmap

/-- Vanishing case of Euler's finite-difference formula:
$\sum_{j = 0}^{n} \binom{n}{j} (-1)^j j^l = 0$ whenever $l < n$. -/
theorem euler_alternating_sum_pow_eq_zero {R : Type*} [Ring R] {n l : ℕ} (hln : l < n) :
    (∑ j ∈ Finset.range (n + 1), (n.choose j : R) * (-1 : R) ^ j * (j : R) ^ l) = 0 := by
  simp [euler_alternating_sum_pow_eq hln.le, hln]

/-- Diagonal case of Euler's finite-difference formula:
$\sum_{j = 0}^{n} \binom{n}{j} (-1)^j j^n = (-1)^n n!$ for all $n \in \mathbb{N}$. -/
theorem euler_alternating_sum_pow_self {R : Type*} [Ring R] (n : ℕ) :
    (∑ j ∈ Finset.range (n + 1), (n.choose j : R) * (-1 : R) ^ j * (j : R) ^ n) =
      (-1 : R) ^ n * (n.factorial : R) := by
  simp [euler_alternating_sum_pow_eq le_rfl]

end EulerFiniteDifference

/-! ### Confluent double-pole benchmarks and sharpness of the degree bound -/

section BenchmarksAndSharpness

/-- Sharpness of $\deg(Q) < \deg(P)$ in `Combinatorics.eval_div_prod_pow_eq_sum_completeBellPoly`:
when $Q(X) = P(X) = \prod_{i \in S} (X - \alpha_i)^m$ ($\deg(Q) = \deg(P)$) and $m \ge 1$, every
derivative $Q^{(i)}(\alpha_j)$ ($0 \le i < m$, $j \in S$) vanishes, so the confluent partial
fraction sum vanishes identically even though $P(x) / P(x) = 1$ away from the poles. -/
theorem sum_completeBellPoly_self_prod_pow_eq_zero {K ι : Type*} [Field K] [DecidableEq ι]
    (S : Finset ι) (α : ι → K) (m : ℕ) (x : K) :
    (∑ j ∈ S, ∑ i ∈ Finset.range m, ∑ k ∈ Finset.range (m - i),
      (-1 : K) ^ k * deletedInvProd S α j m (α j) *
        completeBellPoly k (confluentNodeSeq S α j m) *
        (Polynomial.derivative^[i] (∏ a ∈ S, (Polynomial.X - Polynomial.C (α a)) ^ m)).eval
          (α j) /
        ((i.factorial : K) * (k.factorial : K) * (x - α j) ^ (m - i - k))) = 0 := by
  refine Finset.sum_eq_zero fun j hj ↦ Finset.sum_eq_zero fun i hi ↦ ?_
  have him : i < m := Finset.mem_range.mp hi
  have hdvd_P :
      (Polynomial.X - Polynomial.C (α j)) ^ m ∣
        ∏ a ∈ S, (Polynomial.X - Polynomial.C (α a)) ^ m :=
    Finset.dvd_prod_of_mem _ hj
  obtain ⟨R, hR⟩ := Polynomial.pow_sub_dvd_iterate_derivative_of_pow_dvd i hdvd_P
  have heval :
      (Polynomial.derivative^[i] (∏ a ∈ S, (Polynomial.X - Polynomial.C (α a)) ^ m)).eval
        (α j) = 0 := by
    rw [hR, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_sub, Polynomial.eval_X,
      Polynomial.eval_C, sub_self, zero_pow (by omega), zero_mul]
  simp [heval]

/-- Sharpness of the exponent bound $l \le n$ in `Combinatorics.euler_alternating_sum_pow_eq`:
at $n = 1$ and $l = 2 > n$, the alternating sum equals $-1 \ne 0$. -/
theorem euler_alternating_sum_pow_counterexample_gt :
    (∑ j ∈ Finset.range 2, ((1 : ℕ).choose j : ℤ) * (-1 : ℤ) ^ j * (j : ℤ) ^ 2) = -1 := by
  decide

/-- Non-vacuity and double-pole ($m = 2$, $S = \{0, 1\}$) confluent benchmark over `ℚ`: verifies
nontrivial confluent node invariants $g_1(1) = 1$, $x_1^{(2)} = 2$, $x_2^{(2)} = 2$, $B_1 = 2$,
$B_2 = 6$, the confluent partial fraction value $\frac{5}{4}$ for $Q(X) = X^2 + 1$ at $x = 2$,
and both asymptotic residue branches ($0$ for $X^2 + 1$ and $1$ for $X^3$). -/
theorem exists_confluent_bellPartialFraction_benchmark :
    let S : Finset ℕ := {0, 1}
    let α : ℕ → ℚ := fun i ↦ (i : ℚ)
    deletedInvProd S α 1 2 1 = 1 ∧
      confluentNodeSeq S α 1 2 1 = 2 ∧
      confluentNodeSeq S α 1 2 2 = 2 ∧
      completeBellPoly 1 (confluentNodeSeq S α 1 2) = 2 ∧
      completeBellPoly 2 (confluentNodeSeq S α 1 2) = 6 ∧
      (∑ j ∈ S, ∑ i ∈ Finset.range 2, ∑ k ∈ Finset.range (2 - i),
        (-1 : ℚ) ^ k * deletedInvProd S α j 2 (α j) *
          completeBellPoly k (confluentNodeSeq S α j 2) *
          (Polynomial.derivative^[i] (Polynomial.X ^ 2 + 1 : Polynomial ℚ)).eval (α j) /
          ((i.factorial : ℚ) * (k.factorial : ℚ) * ((2 : ℚ) - α j) ^ (2 - i - k))) = 5 / 4 ∧
      (∑ j ∈ S, ∑ i ∈ Finset.range 2,
        (-1 : ℚ) ^ (2 - 1 - i) * deletedInvProd S α j 2 (α j) *
          completeBellPoly (2 - 1 - i) (confluentNodeSeq S α j 2) *
          (Polynomial.derivative^[i] (Polynomial.X ^ 2 + 1 : Polynomial ℚ)).eval (α j) /
          ((i.factorial : ℚ) * ((2 - 1 - i).factorial : ℚ))) = 0 ∧
      (∑ j ∈ S, ∑ i ∈ Finset.range 2,
        (-1 : ℚ) ^ (2 - 1 - i) * deletedInvProd S α j 2 (α j) *
          completeBellPoly (2 - 1 - i) (confluentNodeSeq S α j 2) *
          (Polynomial.derivative^[i] (Polynomial.X ^ 3 : Polynomial ℚ)).eval (α j) /
          ((i.factorial : ℚ) * ((2 - 1 - i).factorial : ℚ))) = 1 := by
  dsimp only
  have hS_card : ({0, 1} : Finset ℕ).card = 2 := by decide
  have hS_pos : 1 ≤ ({0, 1} : Finset ℕ).card := by rw [hS_card]; decide
  have hinj : Set.InjOn (fun i : ℕ ↦ (i : ℚ)) ({0, 1} : Finset ℕ) := Nat.cast_injective.injOn
  have herase1 : ({0, 1} : Finset ℕ).erase 1 = {0} := by decide
  have hd : deletedInvProd ({0, 1} : Finset ℕ) (fun i : ℕ ↦ (i : ℚ)) 1 2 1 = 1 := by
    rw [deletedInvProd_def, herase1, Finset.prod_singleton]; norm_num
  have hx1 : confluentNodeSeq ({0, 1} : Finset ℕ) (fun i : ℕ ↦ (i : ℚ)) 1 2 1 = 2 := by
    rw [confluentNodeSeq_succ, herase1, Finset.sum_singleton]; norm_num [Nat.factorial]
  have hx2 : confluentNodeSeq ({0, 1} : Finset ℕ) (fun i : ℕ ↦ (i : ℚ)) 1 2 2 = 2 := by
    rw [confluentNodeSeq_succ, herase1, Finset.sum_singleton]; norm_num [Nat.factorial]
  have hB1 : completeBellPoly 1
      (confluentNodeSeq ({0, 1} : Finset ℕ) (fun i : ℕ ↦ (i : ℚ)) 1 2) = 2 := by
    rw [completeBellPoly_one, hx1]
  have hB2 : completeBellPoly 2
      (confluentNodeSeq ({0, 1} : Finset ℕ) (fun i : ℕ ↦ (i : ℚ)) 1 2) = 6 := by
    rw [completeBellPoly_two, hx1, hx2]; norm_num
  have hdeg2 : (Polynomial.X ^ 2 + 1 : Polynomial ℚ).degree ≤ ((2 : ℕ) : WithBot ℕ) :=
    (Polynomial.degree_add_le _ _).trans (max_le (by simp) (by simp))
  have hdeg_Q1 :
      (Polynomial.X ^ 2 + 1 : Polynomial ℚ).degree <
        ((({0, 1} : Finset ℕ).card * 2 : ℕ) : WithBot ℕ) := by
    rw [hS_card]; exact hdeg2.trans_lt (Nat.cast_lt.mpr (by decide))
  have hdeg_Q1_sub :
      (Polynomial.X ^ 2 + 1 : Polynomial ℚ).degree <
        ((({0, 1} : Finset ℕ).card * 2 - 1 : ℕ) : WithBot ℕ) := by
    rw [hS_card]; exact hdeg2.trans_lt (Nat.cast_lt.mpr (by decide))
  have hdeg_Q3 :
      (Polynomial.X ^ 3 : Polynomial ℚ).degree =
        ((({0, 1} : Finset ℕ).card * 2 - 1 : ℕ) : WithBot ℕ) := by
    rw [hS_card, Polynomial.degree_X_pow]
  refine ⟨hd, hx1, hx2, hB1, hB2, ?_, ?_, ?_⟩
  · have hx_ne : ∀ i ∈ ({0, 1} : Finset ℕ), (2 : ℚ) ≠ (i : ℚ) := by
      intro i hi; fin_cases hi <;> norm_num
    rw [← eval_div_prod_sub_pow_eq_sum_completeBellPoly hinj hdeg_Q1 hx_ne,
      Finset.prod_pair (by decide)]
    norm_num
  · exact sum_completeBellPoly_iterate_derivative_eq_zero hS_pos hinj (by decide : 1 ≤ 2)
      hdeg_Q1_sub
  · rw [sum_completeBellPoly_iterate_derivative_eq_leadingCoeff hS_pos hinj (by decide : 1 ≤ 2)
      hdeg_Q3]
    exact (Polynomial.monic_X_pow 3).leadingCoeff

end BenchmarksAndSharpness

end Combinatorics
