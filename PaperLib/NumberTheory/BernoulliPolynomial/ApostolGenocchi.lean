module

public import PaperLib.Combinatorics.Analytic.CompositionalEgf
public import PaperLib.Combinatorics.Enumerative.FelPolynomial.Basic
public import PaperLib.NumberTheory.BernoulliPolynomial.EulerGenerating
public import PaperLib.NumberTheory.BernoulliPolynomial.Genocchi
public import Mathlib.Data.Nat.Choose.Multinomial
public import Mathlib.RingTheory.PowerSeries.Inverse

import TauCeti.RingTheory.PowerSeries.Rescale
import TauCeti.RingTheory.PowerSeries.Substitution

/-!
# Higher-Order Apostol–Bernoulli, Apostol–Euler, and Apostol–Genocchi Polynomials

This module develops generalized multinomial coefficients, Nörlund higher-order Bernoulli and Euler
generating series, numbers, and polynomials over commutative $\mathbb{Q}$-algebras (using the
divided exponential series from `PaperLib.Combinatorics.Enumerative.FelPolynomial.Basic`), and
higher-order Apostol–Genocchi and Apostol–Bernoulli generating kernels, numbers, and Appell
polynomials over characteristic-zero fields, together with the formal Riccati differential
equation, lowering-order recurrence, and Raabe-type odd and even multiplication theorems.

## Main declarations

- `Bernoulli.genMultinomial`, `Bernoulli.multiIndexBox`, `Bernoulli.multiIndexWeight`,
  `Bernoulli.one_add_sum_pow_eq_sum_multiIndexBox`: generalized multinomials, bounded multi-index
  simplex, weighted index sum, and bounded multinomial expansion
- `PowerSeries.norlundBernoulli`, `norlundBernoulliNumber`, `Polynomial.norlundBernoulli`,
  `PowerSeries.norlundBernoulliPoly`, `PowerSeries.norlundEuler`, `norlundEulerNumber`,
  `Polynomial.norlundEuler`, `PowerSeries.norlundEulerPoly`: Nörlund higher-order Bernoulli and
  Euler series, numbers, and polynomials over commutative $\mathbb{Q}$-algebras
- `PowerSeries.apostolGenocchiKernel`, `apostolGenocchiNumber`, `Polynomial.apostolGenocchi`,
  `PowerSeries.apostolGenocchiPoly`, `PowerSeries.apostolBernoulliKernel`,
  `higherOrderApostolBernoulliNumber`, `Polynomial.higherOrderApostolBernoulli`,
  `PowerSeries.higherOrderApostolBernoulliPoly`: higher-order Apostol–Genocchi and
  Apostol–Bernoulli kernels, numbers, and polynomials over characteristic-zero fields
- `PowerSeries.riccati_apostolGenocchiKernel`, `apostolGenocchiNumber_succ_order`: formal Riccati
  differential equation and lowering-order recurrence for higher-order Apostol–Genocchi numbers
- `PowerSeries.mul_apostolGenocchiKernel_of_odd`, `PowerSeries.mul_apostolGenocchiKernel_of_even`,
  `Polynomial.aeval_apostolGenocchi_mul_of_odd`,
  `Polynomial.aeval_apostolGenocchi_mul_of_odd_tsum`,
  `Polynomial.aeval_apostolGenocchi_mul_of_even`,
  `Polynomial.aeval_apostolGenocchi_mul_of_even_tsum`: Raabe-type odd and even multiplication
  theorems for higher-order Apostol–Genocchi polynomials

## References

* Hassan Jolany, Hesam Sharifi, *Some Results for the Apostol-Genocchi Polynomials of Higher
  Order*, arXiv:1104.1501 (2011) (source licensed under CC BY 3.0).
-/

public section

open Finset Polynomial
open scoped PowerSeries

/-! ### 1. Generalized multinomials, bounded multi-index simplex, and weighted sums -/

namespace Bernoulli

section GenMultinomial

variable {R : Type*} [CommRing R] [Algebra ℚ R]

private lemma inv_factorial_mul_factorial (k : ℕ) :
    algebraMap ℚ R (1 / (k.factorial : ℚ)) * (k.factorial : R) = 1 := by
  have hkf : (k.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
  rw [← map_natCast (algebraMap ℚ R) k.factorial, ← map_mul, one_div_mul_cancel hkf, map_one]

private lemma descPochhammer_eval_eq_smeval {A : Type*} [CommRing A] (a : A) (k : ℕ) :
    (descPochhammer A k).eval a = (descPochhammer ℤ k).smeval a := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [descPochhammer_succ_right, descPochhammer_succ_right, Polynomial.eval_mul,
      Polynomial.smeval_mul, ih]
    simp [Polynomial.smeval_sub, Polynomial.smeval_X, Polynomial.smeval_natCast]

private lemma map_eval_descPochhammer {A B : Type*} [CommRing A] [CommRing B] (f : A →+* B)
    (a : A) (k : ℕ) : f ((descPochhammer A k).eval a) = (descPochhammer B k).eval (f a) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [descPochhammer_succ_right, descPochhammer_succ_right, Polynomial.eval_mul,
      Polynomial.eval_mul, map_mul, ih]
    simp

/-- Generalized multinomial coefficient $\binom{\alpha}{v_1, \dots, v_d} \in R$ for $\alpha \in R$
in a commutative $\mathbb{Q}$-algebra $R$ and $\mathbf{v} : \mathrm{Fin}\,d \to \mathbb{N}$. -/
@[expose]
noncomputable def genMultinomial {d : ℕ} (α : R) (v : Fin d → ℕ) : R :=
  algebraMap ℚ R ((Nat.multinomial Finset.univ v : ℚ) / ((∑ i, v i).factorial : ℚ)) *
    (descPochhammer R (∑ i, v i)).eval α

theorem genMultinomial_def {d : ℕ} (α : R) (v : Fin d → ℕ) :
    genMultinomial α v =
      algebraMap ℚ R ((Nat.multinomial Finset.univ v : ℚ) / ((∑ i, v i).factorial : ℚ)) *
        (descPochhammer R (∑ i, v i)).eval α := rfl

/-- At the zero multi-index $\mathbf{0}$, `Bernoulli.genMultinomial α 0` equals $1$. -/
@[simp, grind =]
theorem genMultinomial_zero {d : ℕ} (α : R) : genMultinomial α (0 : Fin d → ℕ) = 1 := by
  have h0 : Nat.multinomial (Finset.univ : Finset (Fin d)) (0 : Fin d → ℕ) = 1 := by
    simpa using Nat.multinomial_spec (Finset.univ : Finset (Fin d)) (0 : Fin d → ℕ)
  simp [genMultinomial_def, h0]

/-- Over a binomial ring $R$, `Bernoulli.genMultinomial α v` agrees with
`Ring.choose α (∑ i, v i) * (Nat.multinomial Finset.univ v : R)`. -/
theorem genMultinomial_eq_choose_mul [BinomialRing R] {d : ℕ} (α : R) (v : Fin d → ℕ) :
    genMultinomial α v = Ring.choose α (∑ i, v i) * (Nat.multinomial Finset.univ v : R) := by
  let s := ∑ i, v i
  change algebraMap ℚ R ((Nat.multinomial Finset.univ v : ℚ) / (s.factorial : ℚ)) *
      (descPochhammer R s).eval α = Ring.choose α s * (Nat.multinomial Finset.univ v : R)
  rw [descPochhammer_eval_eq_smeval, Ring.descPochhammer_eq_factorial_smul_choose, nsmul_eq_mul,
    div_eq_mul_one_div, map_mul, map_natCast]
  linear_combination (Nat.multinomial Finset.univ v : R) * Ring.choose α s *
    inv_factorial_mul_factorial (R := R) s

/-- At $\alpha = l \in \mathbb{N}$, `Bernoulli.genMultinomial (l : R) v` equals
`(l.choose (∑ i, v i) : R) * (Nat.multinomial Finset.univ v : R)`. -/
theorem genMultinomial_natCast {d : ℕ} (l : ℕ) (v : Fin d → ℕ) :
    genMultinomial (l : R) v =
      (l.choose (∑ i, v i) : R) * (Nat.multinomial Finset.univ v : R) := by
  let s := ∑ i, v i
  have hdesc : (descPochhammer R s).eval (l : R) = ((l.choose s * s.factorial : ℕ) : R) := by
    rw [descPochhammer_eval_eq_smeval, Polynomial.descPochhammer_smeval_eq_descFactorial,
      Nat.descFactorial_eq_factorial_mul_choose, mul_comm]
  change algebraMap ℚ R ((Nat.multinomial Finset.univ v : ℚ) / (s.factorial : ℚ)) *
      (descPochhammer R s).eval (l : R) = (l.choose s : R) * (Nat.multinomial Finset.univ v : R)
  rw [hdesc, Nat.cast_mul, div_eq_mul_one_div, map_mul, map_natCast]
  linear_combination (Nat.multinomial Finset.univ v : R) * (l.choose s : R) *
    inv_factorial_mul_factorial (R := R) s

/-- Vanishing of `Bernoulli.genMultinomial (l : R) v` when $l < \sum_i v_i$. -/
theorem genMultinomial_natCast_eq_zero_of_lt {d l : ℕ} {v : Fin d → ℕ} (h : l < ∑ i, v i) :
    genMultinomial (l : R) v = 0 := by
  rw [genMultinomial_natCast, Nat.choose_eq_zero_of_lt h, Nat.cast_zero, zero_mul]

/-- Ring homomorphisms between commutative $\mathbb{Q}$-algebras preserve
`Bernoulli.genMultinomial`. -/
@[simp, grind =]
theorem map_genMultinomial {S : Type*} [CommRing S] [Algebra ℚ S] (f : R →+* S) {d : ℕ}
    (α : R) (v : Fin d → ℕ) : f (genMultinomial α v) = genMultinomial (f α) v := by
  rw [genMultinomial_def, genMultinomial_def, map_mul, RingHom.map_rat_algebraMap,
    map_eval_descPochhammer]

end GenMultinomial

section MultiIndexBoxAndWeight

/-- The degree-bounded multi-index simplex
$\mathcal{B}_{d, l} = \{v : \mathrm{Fin}\,d \to \mathbb{N} \mid \sum_i v_i \le l\}$. -/
@[expose]
def multiIndexBox (d l : ℕ) : Finset (Fin d → ℕ) :=
  (Fintype.piFinset fun _ : Fin d ↦ Finset.range (l + 1)).filter fun v ↦ ∑ i, v i ≤ l

theorem multiIndexBox_def (d l : ℕ) :
    multiIndexBox d l =
      (Fintype.piFinset fun _ : Fin d ↦ Finset.range (l + 1)).filter fun v ↦ ∑ i, v i ≤ l := rfl

/-- Membership characterization: $v \in \mathcal{B}_{d, l} \iff \sum_i v_i \le l$. -/
@[simp, grind =]
theorem mem_multiIndexBox {d l : ℕ} {v : Fin d → ℕ} :
    v ∈ multiIndexBox d l ↔ ∑ i, v i ≤ l := by
  rw [multiIndexBox_def, mem_filter, Fintype.mem_piFinset]
  refine ⟨fun h ↦ h.2, fun h ↦ ⟨fun i ↦ mem_range.mpr ?_, h⟩⟩
  have hi : v i ≤ ∑ j, v j := Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (mem_univ i)
  omega

/-- Weighted multi-index sum $r(v) = \sum_{i=0}^{d-1} (i + 1) v_i$. -/
@[expose]
def multiIndexWeight {d : ℕ} (v : Fin d → ℕ) : ℕ :=
  ∑ i : Fin d, ((i : ℕ) + 1) * v i

theorem multiIndexWeight_def {d : ℕ} (v : Fin d → ℕ) :
    multiIndexWeight v = ∑ i : Fin d, ((i : ℕ) + 1) * v i := rfl

/-- The zero multi-index has weighted sum $0$. -/
@[simp, grind =]
theorem multiIndexWeight_zero (d : ℕ) : multiIndexWeight (0 : Fin d → ℕ) = 0 := by
  simp [multiIndexWeight_def]

/-- Single-coordinate evaluation of `Bernoulli.multiIndexWeight`. -/
@[simp, grind =]
theorem multiIndexWeight_single {d : ℕ} (i : Fin d) (k : ℕ) :
    multiIndexWeight (Pi.single i k) = ((i : ℕ) + 1) * k := by
  rw [multiIndexWeight_def, Finset.sum_eq_single i]
  · simp
  · intro j _ hj; simp [hj]
  · intro hi; exact absurd (mem_univ i) hi

/-- Bounded multinomial expansion in any commutative $\mathbb{Q}$-algebra $A$:
$\bigl(1 + \sum_{i=0}^{d-1} u_i\bigr)^l = \sum_{v \in \mathcal{B}_{d, l}}
\binom{l}{v_1, \dots, v_d} \prod_i u_i^{v_i}$. -/
theorem one_add_sum_pow_eq_sum_multiIndexBox {A : Type*} [CommRing A] [Algebra ℚ A] {d : ℕ}
    (u : Fin d → A) (l : ℕ) :
    (1 + ∑ i : Fin d, u i) ^ l =
      ∑ v ∈ multiIndexBox d l, genMultinomial (l : A) v * ∏ i : Fin d, u i ^ v i := by
  have hpart : multiIndexBox d l =
      (Finset.range (l + 1)).biUnion fun k ↦ Finset.piAntidiag Finset.univ k := by
    ext v
    simp only [mem_multiIndexBox, mem_biUnion, mem_range, mem_piAntidiag, mem_univ, imp_true_iff,
      and_true]
    change (∑ i, v i ≤ l) ↔ ∃ k < l + 1, ∑ i, v i = k
    exact ⟨fun h ↦ ⟨∑ i, v i, Nat.lt_succ_of_le h, rfl⟩, fun ⟨k, hk, hsum⟩ ↦ by omega⟩
  have hdisj : (Finset.range (l + 1) : Set ℕ).PairwiseDisjoint
      (fun k ↦ Finset.piAntidiag (Finset.univ : Finset (Fin d)) k) :=
    fun _ _ _ _ hk ↦ Finset.disjoint_left.mpr fun _ hv₁ hv₂ ↦
      hk ((mem_piAntidiag.mp hv₁).1.symm.trans (mem_piAntidiag.mp hv₂).1)
  rw [add_comm (1 : A), add_pow, hpart, Finset.sum_biUnion hdisj]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [one_pow, mul_one, mul_comm _ (l.choose k : A),
    Finset.sum_pow_eq_sum_piAntidiag Finset.univ u k, Finset.mul_sum]
  refine Finset.sum_congr rfl fun v hv ↦ ?_
  rw [genMultinomial_natCast, (mem_piAntidiag.mp hv).1, mul_assoc]

end MultiIndexBoxAndWeight

end Bernoulli

/-! ### 2. Formal binomial series extensions and Nörlund Bernoulli and Euler polynomials -/

section Norlund

namespace PowerSeries

section OneAddPowAPI

variable {R : Type*} [CommRing R] [Algebra ℚ R]

/-- Over a commutative $\mathbb{Q}$-algebra binomial ring $R$, when $g(0) = 0$, the $n$-th
coefficient of `PowerSeries.oneAddPow α g` is $\sum_{k=0}^n \binom{\alpha}{k} [X^n](g^k)$. -/
@[simp, grind =]
theorem coeff_oneAddPow [BinomialRing R] (α : R) {g : R⟦X⟧} (hg : constantCoeff g = 0) (n : ℕ) :
    coeff n (oneAddPow α g) = ∑ k ∈ Finset.range (n + 1), Ring.choose α k * coeff n (g ^ k) := by
  have hX : (mk fun k ↦ algebraMap ℚ R (1 / (k.factorial : ℚ)) *
      (descPochhammer R k).eval α) = binomialSeries R α := by
    rw [← oneAddPow_X_eq_binomialSeries α, oneAddPow_def, X_subst]
  rw [oneAddPow_def, hX, coeff_subst_eq_sum_range _ hg]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [smul_eq_mul, binomialSeries_coeff, smul_eq_mul, mul_one]

/-- When $g(0) = 0$ and $l \in \mathbb{N}$, `PowerSeries.oneAddPow (l : R) g` equals $(1 + g)^l$. -/
theorem oneAddPow_natCast (l : ℕ) {g : R⟦X⟧} (hg : constantCoeff g = 0) :
    oneAddPow (l : R) g = (1 + g) ^ l :=
  oneAddPow_nat l (.of_constantCoeff_zero' hg)

end OneAddPowAPI

section NorlundGenerating

variable {R : Type*} [CommRing R] [Algebra ℚ R]

private lemma coeff_mul_rescale_exp (f : R⟦X⟧) (x : R) (n : ℕ) :
    coeff n (f * rescale x (exp R)) =
      (n.factorial : ℚ)⁻¹ •
        ∑ k ∈ Finset.range (n + 1),
          (n.choose k : R) * ((k.factorial : R) * coeff k f) * x ^ (n - k) := by
  rw [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, Finset.smul_sum]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  rw [Finset.mem_range_succ_iff] at hk
  rw [coeff_rescale, coeff_exp, Algebra.smul_def]
  have hchoose : ((n.choose k * k.factorial : ℕ) : ℚ) / (n.factorial : ℚ) =
      1 / ((n - k).factorial : ℚ) := by
    have hn_ne : (n.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
    have hnk_ne : ((n - k).factorial : ℚ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (n - k))
    rw [div_eq_div_iff hn_ne hnk_ne, one_mul, ← Nat.cast_mul,
      Nat.choose_mul_factorial_mul_factorial hk]
  calc
    coeff k f * (x ^ (n - k) * algebraMap ℚ R (1 / ((n - k).factorial : ℚ)))
      = algebraMap ℚ R (((n.choose k * k.factorial : ℕ) : ℚ) / (n.factorial : ℚ)) *
          coeff k f * x ^ (n - k) := by rw [← hchoose]; ring
    _ = algebraMap ℚ R (n.factorial : ℚ)⁻¹ *
          ((n.choose k : R) * ((k.factorial : R) * coeff k f) * x ^ (n - k)) := by
          rw [div_eq_inv_mul, map_mul, Nat.cast_mul, map_mul, map_natCast, map_natCast]; ring

private lemma oneAddPow_neg_natCast_eq_pow {g h : R⟦X⟧} (hg0 : constantCoeff g = 0)
    (hmul : (1 + g) * h = 1) (l : ℕ) : oneAddPow (-(l : R)) g = h ^ l := by
  have hpow : h ^ l * (1 + g) ^ l = 1 := by rw [← mul_pow, mul_comm, hmul, one_pow]
  have hu : IsUnit ((1 + g) ^ l) := (isUnit_iff_constantCoeff.mpr (by simp [hg0])).pow l
  apply hu.mul_left_injective
  dsimp only
  rw [hpow, ← oneAddPow_natCast l hg0,
    ← oneAddPow_add (-(l : R)) (l : R) (.of_constantCoeff_zero' hg0), neg_add_cancel,
    oneAddPow_zero (.of_constantCoeff_zero' hg0)]

/-- Formal generating series $\mathcal{B}^{(\alpha)}(X) = \bigl(\frac{X}{\exp(X) - 1}\bigr)^{\alpha}
\in R\llbracket X \rrbracket$ of Nörlund higher-order Bernoulli numbers of order $\alpha \in R$. -/
@[expose]
noncomputable def norlundBernoulli (α : R) : R⟦X⟧ :=
  oneAddPow (-α) (PaperLib.PowerSeries.dividedExp R - 1)

theorem norlundBernoulli_def (α : R) :
    norlundBernoulli α =
      oneAddPow (-α)
        (mk fun k ↦ if k = 0 then 0 else algebraMap ℚ R (1 / ((k + 1).factorial : ℚ))) := by
  have hg : PaperLib.PowerSeries.dividedExp R - 1 =
      mk fun k ↦ if k = 0 then 0 else algebraMap ℚ R (1 / ((k + 1).factorial : ℚ)) := by
    ext (_ | k) <;> simp
  rw [norlundBernoulli, hg]

/-- Constant coefficient $[X^0]\mathcal{B}^{(\alpha)}(X) = 1$. -/
@[simp, grind =]
theorem constantCoeff_norlundBernoulli (α : R) : constantCoeff (norlundBernoulli α) = 1 :=
  constantCoeff_oneAddPow (-α) (by simp)

/-- At $\alpha = l \in \mathbb{N}$, `PowerSeries.norlundBernoulli (l : R)` equals
`bernoulliPowerSeries R ^ l`. -/
theorem norlundBernoulli_natCast (l : ℕ) :
    norlundBernoulli (l : R) = bernoulliPowerSeries R ^ l := by
  refine oneAddPow_neg_natCast_eq_pow (by simp) ?_ l
  rw [add_sub_cancel]
  exact PaperLib.PowerSeries.dividedExp_mul_bernoulliPowerSeries R

/-- Formal generating series $\mathcal{E}^{(\alpha)}(X) = \bigl(\frac{2}{\exp(X) + 1}\bigr)^{\alpha}
\in R\llbracket X \rrbracket$ of Nörlund higher-order Euler numbers of order $\alpha \in R$. -/
@[expose]
noncomputable def norlundEuler (α : R) : R⟦X⟧ :=
  oneAddPow (-α) (C (algebraMap ℚ R (1 / 2 : ℚ)) * (exp R - 1))

theorem norlundEuler_def (α : R) :
    norlundEuler α = oneAddPow (-α) (C (algebraMap ℚ R (1 / 2 : ℚ)) * (exp R - 1)) := rfl

private lemma constantCoeff_norlundEulerAux :
    constantCoeff (C (algebraMap ℚ R (1 / 2 : ℚ)) * (exp R - 1)) = 0 := by simp

/-- Constant coefficient $[X^0]\mathcal{E}^{(\alpha)}(X) = 1$. -/
@[simp, grind =]
theorem constantCoeff_norlundEuler (α : R) : constantCoeff (norlundEuler α) = 1 :=
  constantCoeff_oneAddPow (-α) constantCoeff_norlundEulerAux

/-- At $\alpha = l \in \mathbb{N}$, `PowerSeries.norlundEuler (l : R)` equals
`PowerSeries.eulerPoly (0 : R) ^ l`. -/
theorem norlundEuler_natCast (l : ℕ) :
    norlundEuler (l : R) = eulerPoly (0 : R) ^ l := by
  let g : R⟦X⟧ := C (algebraMap ℚ R (1 / 2 : ℚ)) * (exp R - 1)
  have htwo : C (algebraMap ℚ R (1 / 2 : ℚ)) * (2 : R⟦X⟧) = 1 := by
    rw [← map_ofNat C 2, ← map_mul, ← map_ofNat (algebraMap ℚ R) 2, ← map_mul]; norm_num
  have h2g : 2 * (1 + g) = exp R + 1 := by
    calc
      (2 : R⟦X⟧) * (1 + g) = 2 + (C (algebraMap ℚ R (1 / 2 : ℚ)) * 2) * (exp R - 1) := by ring
      _ = exp R + 1 := by rw [htwo]; ring
  refine oneAddPow_neg_natCast_eq_pow constantCoeff_norlundEulerAux ?_ l
  have hE := exp_add_one_mul_eulerPoly_zero R
  rw [← h2g, mul_assoc] at hE
  have hhalf := congrArg (C (algebraMap ℚ R (1 / 2 : ℚ)) * ·) hE
  rwa [← mul_assoc, htwo, one_mul] at hhalf

end NorlundGenerating

end PowerSeries

section NorlundNumbersAndPolynomials

variable {R : Type*} [CommRing R] [Algebra ℚ R]

/-- The $n$-th Nörlund higher-order Bernoulli number
$B_n^{(\alpha)} = n!\,[X^n]\mathcal{B}^{(\alpha)}(X)$ of order $\alpha \in R$. -/
@[expose]
noncomputable def norlundBernoulliNumber (α : R) (n : ℕ) : R :=
  (n.factorial : R) * PowerSeries.coeff n (PowerSeries.norlundBernoulli α)

theorem norlundBernoulliNumber_def (α : R) (n : ℕ) :
    norlundBernoulliNumber α n =
      (n.factorial : R) * PowerSeries.coeff n (PowerSeries.norlundBernoulli α) := rfl

/-- At $n = 0$, $B_0^{(\alpha)} = 1$. -/
@[simp, grind =]
theorem norlundBernoulliNumber_zero (α : R) : norlundBernoulliNumber α 0 = 1 := by
  rw [norlundBernoulliNumber_def, Nat.factorial_zero, Nat.cast_one, one_mul,
    PowerSeries.coeff_zero_eq_constantCoeff, PowerSeries.constantCoeff_norlundBernoulli]

/-- At $\alpha = 1$, $B_n^{(1)}$ coincides with the classical Bernoulli number $B_n$ in $R$. -/
@[simp, grind =]
theorem norlundBernoulliNumber_one (n : ℕ) :
    norlundBernoulliNumber (1 : R) n = algebraMap ℚ R (_root_.bernoulli n) := by
  rw [norlundBernoulliNumber_def, ← Nat.cast_one, PowerSeries.norlundBernoulli_natCast, pow_one,
    bernoulliPowerSeries, PowerSeries.coeff_mk, ← map_natCast (algebraMap ℚ R), ← map_mul,
    mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n))]

/-- The $n$-th Nörlund higher-order Bernoulli polynomial
$B_n^{(\alpha)}(X) = \sum_{k=0}^n \binom{n}{k} B_k^{(\alpha)} X^{n-k} \in R[X]$. -/
@[expose]
noncomputable def Polynomial.norlundBernoulli (α : R) (n : ℕ) : R[X] :=
  ∑ k ∈ Finset.range (n + 1), Polynomial.monomial (n - k) ((n.choose k : R) *
    norlundBernoulliNumber α k)

theorem Polynomial.norlundBernoulli_def (α : R) (n : ℕ) :
    Polynomial.norlundBernoulli α n =
      ∑ k ∈ Finset.range (n + 1), Polynomial.monomial (n - k) ((n.choose k : R) *
        norlundBernoulliNumber α k) := rfl

/-- Algebra evaluation of `Polynomial.norlundBernoulli α n` at $x \in R$. -/
@[grind =]
theorem Polynomial.aeval_norlundBernoulli (α : R) (n : ℕ) (x : R) :
    Polynomial.aeval x (Polynomial.norlundBernoulli α n) =
      ∑ k ∈ Finset.range (n + 1),
        (n.choose k : R) * norlundBernoulliNumber α k * x ^ (n - k) := by
  simp [Polynomial.norlundBernoulli_def, mul_assoc]

/-- At $n = 0$, $B_0^{(\alpha)}(X) = 1$. -/
@[simp, grind =]
theorem Polynomial.norlundBernoulli_zero (α : R) : Polynomial.norlundBernoulli α 0 = 1 := by
  simp [Polynomial.norlundBernoulli_def]

/-- At $\alpha = 1$, $B_n^{(1)}(X)$ equals `(Polynomial.bernoulli n).map (algebraMap ℚ R)`. -/
@[simp, grind =]
theorem Polynomial.norlundBernoulli_one (n : ℕ) :
    Polynomial.norlundBernoulli (1 : R) n = (Polynomial.bernoulli n).map (algebraMap ℚ R) := by
  rw [Polynomial.norlundBernoulli_def, ← Finset.sum_range_reflect, Nat.add_succ_sub_one, add_zero,
    Polynomial.bernoulli_def, Polynomial.map_sum]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  have hle : i ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  rw [Nat.sub_sub_self hle, Nat.choose_symm hle, norlundBernoulliNumber_one,
    Polynomial.map_monomial]
  congr 1
  rw [map_mul, map_natCast, mul_comm]

/-- Exponential generating series $\mathcal{B}^{(\alpha)}(x, X)$ of Nörlund Bernoulli polynomials
at $x \in R$. -/
@[expose]
noncomputable def PowerSeries.norlundBernoulliPoly (α x : R) : R⟦X⟧ :=
  PowerSeries.norlundBernoulli α * PowerSeries.rescale x (PowerSeries.exp R)

theorem PowerSeries.norlundBernoulliPoly_def (α x : R) :
    PowerSeries.norlundBernoulliPoly α x =
      PowerSeries.norlundBernoulli α * PowerSeries.rescale x (PowerSeries.exp R) := rfl

/-- Extracting $[X^n]\mathcal{B}^{(\alpha)}(x, X)$ yields $(n!)^{-1} B_n^{(\alpha)}(x)$. -/
@[simp, grind =]
theorem PowerSeries.coeff_norlundBernoulliPoly (α x : R) (n : ℕ) :
    PowerSeries.coeff n (PowerSeries.norlundBernoulliPoly α x) =
      (n.factorial : ℚ)⁻¹ • Polynomial.aeval x (Polynomial.norlundBernoulli α n) := by
  rw [PowerSeries.norlundBernoulliPoly_def, PowerSeries.coeff_mul_rescale_exp,
    Polynomial.aeval_norlundBernoulli]
  rfl

/-- The $n$-th Nörlund higher-order Euler number
$E_n^{(\alpha)} = n!\,[X^n]\mathcal{E}^{(\alpha)}(X)$ of order $\alpha \in R$. -/
@[expose]
noncomputable def norlundEulerNumber (α : R) (n : ℕ) : R :=
  (n.factorial : R) * PowerSeries.coeff n (PowerSeries.norlundEuler α)

theorem norlundEulerNumber_def (α : R) (n : ℕ) :
    norlundEulerNumber α n =
      (n.factorial : R) * PowerSeries.coeff n (PowerSeries.norlundEuler α) := rfl

/-- At $n = 0$, $E_0^{(\alpha)} = 1$. -/
@[simp, grind =]
theorem norlundEulerNumber_zero (α : R) : norlundEulerNumber α 0 = 1 := by
  rw [norlundEulerNumber_def, Nat.factorial_zero, Nat.cast_one, one_mul,
    PowerSeries.coeff_zero_eq_constantCoeff, PowerSeries.constantCoeff_norlundEuler]

/-- The $n$-th Nörlund higher-order Euler polynomial
$E_n^{(\alpha)}(X) = \sum_{k=0}^n \binom{n}{k} E_k^{(\alpha)} X^{n-k} \in R[X]$. -/
@[expose]
noncomputable def Polynomial.norlundEuler (α : R) (n : ℕ) : R[X] :=
  ∑ k ∈ Finset.range (n + 1), Polynomial.monomial (n - k) ((n.choose k : R) *
    norlundEulerNumber α k)

theorem Polynomial.norlundEuler_def (α : R) (n : ℕ) :
    Polynomial.norlundEuler α n =
      ∑ k ∈ Finset.range (n + 1), Polynomial.monomial (n - k) ((n.choose k : R) *
        norlundEulerNumber α k) := rfl

/-- Algebra evaluation of `Polynomial.norlundEuler α n` at $x \in R$. -/
@[grind =]
theorem Polynomial.aeval_norlundEuler (α : R) (n : ℕ) (x : R) :
    Polynomial.aeval x (Polynomial.norlundEuler α n) =
      ∑ k ∈ Finset.range (n + 1), (n.choose k : R) * norlundEulerNumber α k * x ^ (n - k) := by
  simp [Polynomial.norlundEuler_def, mul_assoc]

/-- At $n = 0$, $E_0^{(\alpha)}(X) = 1$. -/
@[simp, grind =]
theorem Polynomial.norlundEuler_zero (α : R) : Polynomial.norlundEuler α 0 = 1 := by
  simp [Polynomial.norlundEuler_def]

/-- Exponential generating series $\mathcal{E}^{(\alpha)}(x, X)$ of Nörlund Euler polynomials
at $x \in R$. -/
@[expose]
noncomputable def PowerSeries.norlundEulerPoly (α x : R) : R⟦X⟧ :=
  PowerSeries.norlundEuler α * PowerSeries.rescale x (PowerSeries.exp R)

theorem PowerSeries.norlundEulerPoly_def (α x : R) :
    PowerSeries.norlundEulerPoly α x =
      PowerSeries.norlundEuler α * PowerSeries.rescale x (PowerSeries.exp R) := rfl

/-- Extracting $[X^n]\mathcal{E}^{(\alpha)}(x, X)$ yields $(n!)^{-1} E_n^{(\alpha)}(x)$. -/
@[simp, grind =]
theorem PowerSeries.coeff_norlundEulerPoly (α x : R) (n : ℕ) :
    PowerSeries.coeff n (PowerSeries.norlundEulerPoly α x) =
      (n.factorial : ℚ)⁻¹ • Polynomial.aeval x (Polynomial.norlundEuler α n) := by
  rw [PowerSeries.norlundEulerPoly_def, PowerSeries.coeff_mul_rescale_exp,
    Polynomial.aeval_norlundEuler]
  rfl

/-- At $\alpha = 1$, $E_n^{(1)}(X)$ equals `(Polynomial.euler n).map (algebraMap ℚ R)`. -/
@[simp, grind =]
theorem Polynomial.norlundEuler_one (n : ℕ) :
    Polynomial.norlundEuler (1 : R) n = (Polynomial.euler n).map (algebraMap ℚ R) := by
  have hQ : Polynomial.norlundEuler (1 : ℚ) n = Polynomial.euler n := by
    apply Polynomial.funext; intro x
    have hseries : PowerSeries.norlundEulerPoly (1 : ℚ) x = PowerSeries.eulerPoly x := by
      rw [PowerSeries.norlundEulerPoly_def, ← Nat.cast_one, PowerSeries.norlundEuler_natCast,
        pow_one, ← PowerSeries.eulerPoly_eq_eulerPoly_zero_mul_rescale_exp]
    have hc := congrArg (PowerSeries.coeff n) hseries
    rw [PowerSeries.coeff_norlundEulerPoly, PowerSeries.coeff_eulerPoly, coe_aeval_eq_eval,
      smul_eq_mul] at hc
    exact mul_left_cancel₀ (inv_ne_zero (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n))) hc
  rw [← hQ, Polynomial.norlundEuler_def, Polynomial.norlundEuler_def, Polynomial.map_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [Polynomial.map_monomial]
  congr 1
  rw [map_mul, map_natCast]
  congr 1
  have h1R : (1 : R) = ((1 : ℕ) : R) := Nat.cast_one.symm
  have h1Q : (1 : ℚ) = ((1 : ℕ) : ℚ) := Nat.cast_one.symm
  rw [norlundEulerNumber_def, norlundEulerNumber_def, h1R, h1Q,
    PowerSeries.norlundEuler_natCast, PowerSeries.norlundEuler_natCast, pow_one, pow_one,
    map_mul, map_natCast]
  congr 1
  rw [← PowerSeries.coeff_map, PowerSeries.map_eulerPoly, map_zero]

end NorlundNumbersAndPolynomials

end Norlund

/-! ### 3. Apostol–Genocchi and Apostol–Bernoulli kernels, numbers, and polynomials -/

section ApostolFamilies

section Kernels

variable {K : Type*} [Field K] [CharZero K]

namespace PowerSeries

/-- For every $\lambda \in K$, $\lambda \exp(X) + 1 \neq 0$ in $K\llbracket X \rrbracket$. -/
theorem C_mul_exp_add_one_ne_zero (lam : K) : C lam * exp K + 1 ≠ 0 := by
  intro h
  rcases eq_or_ne lam 0 with rfl | hlam
  · simpa using congrArg constantCoeff h
  · have h1 := congrArg (coeff 1) h; simp [hlam] at h1

/-- Universal Apostol–Genocchi formal generating kernel $K_G(\lambda, X) \in K\llbracket X
\rrbracket$ satisfying $(\lambda \exp(X) + 1)\, K_G(\lambda, X) = 2 X$ for every $\lambda \in K$. -/
@[expose]
noncomputable def apostolGenocchiKernel (lam : K) : K⟦X⟧ :=
  @ite K⟦X⟧ (lam = -1) (Classical.propDecidable _) (-2 * bernoulliPowerSeries K)
    (2 * X * (C lam * exp K + 1)⁻¹)

theorem apostolGenocchiKernel_def (lam : K) :
    apostolGenocchiKernel lam =
      @ite K⟦X⟧ (lam = -1) (Classical.propDecidable _) (-2 * bernoulliPowerSeries K)
        (2 * X * (C lam * exp K + 1)⁻¹) := rfl

/-- Universal defining equation $(\lambda \exp(X) + 1)\, K_G(\lambda, X) = 2 X$ for all
$\lambda \in K$. -/
@[simp]
theorem mul_apostolGenocchiKernel (lam : K) :
    (C lam * exp K + 1) * apostolGenocchiKernel lam = 2 * X := by
  rw [apostolGenocchiKernel_def]
  split_ifs with h
  · subst h
    calc
      (C (-1 : K) * exp K + 1) * (-2 * bernoulliPowerSeries K)
        = 2 * (bernoulliPowerSeries K * (exp K - 1)) := by rw [map_neg, map_one]; ring
      _ = 2 * X := by rw [bernoulliPowerSeries_mul_exp_sub_one]
  · have hconst : constantCoeff (C lam * exp K + 1) ≠ 0 := by
      simp only [map_add, map_mul, constantCoeff_C, constantCoeff_exp, mul_one, map_one]
      exact fun h0 ↦ h (eq_neg_of_add_eq_zero_left h0)
    calc
      (C lam * exp K + 1) * (2 * X * (C lam * exp K + 1)⁻¹)
        = 2 * X * ((C lam * exp K + 1) * (C lam * exp K + 1)⁻¹) := by ring
      _ = 2 * X := by rw [PowerSeries.mul_inv_cancel _ hconst, mul_one]

/-- Uniqueness characterization of `PowerSeries.apostolGenocchiKernel`. -/
theorem eq_apostolGenocchiKernel_of_mul_eq {lam : K} {f : K⟦X⟧}
    (h : (C lam * exp K + 1) * f = 2 * X) : f = apostolGenocchiKernel lam :=
  mul_left_cancel₀ (C_mul_exp_add_one_ne_zero lam) (h.trans (mul_apostolGenocchiKernel lam).symm)

/-- At $\lambda = 1$, `apostolGenocchiKernel` specializes to `PowerSeries.genocchi K`. -/
@[simp]
theorem apostolGenocchiKernel_one : apostolGenocchiKernel (1 : K) = genocchi K := by
  symm; apply eq_apostolGenocchiKernel_of_mul_eq
  simpa [nsmul_eq_mul] using exp_add_one_mul_genocchi K

/-- At $\lambda = -1$, `apostolGenocchiKernel (-1)` equals
$-2\,\mathrm{bernoulliPowerSeries}\,K$. -/
theorem apostolGenocchiKernel_neg_one :
    apostolGenocchiKernel (-1 : K) = -2 * bernoulliPowerSeries K := by
  rw [apostolGenocchiKernel_def, ite_eq_left rfl]

/-- Whenever $\lambda \neq -1$, `PowerSeries.apostolGenocchiKernel lam` has zero constant term. -/
theorem constantCoeff_apostolGenocchiKernel_of_ne_neg_one {lam : K} (h : lam ≠ -1) :
    constantCoeff (apostolGenocchiKernel lam) = 0 := by
  have hm := congrArg constantCoeff (mul_apostolGenocchiKernel lam)
  simp only [map_mul, map_add, constantCoeff_C, constantCoeff_exp, mul_one, map_one,
    constantCoeff_X, mul_zero] at hm
  exact (mul_eq_zero.mp hm).resolve_left fun h0 ↦ h (eq_neg_of_add_eq_zero_left h0)

/-- Field homomorphisms preserve `PowerSeries.apostolGenocchiKernel`. -/
@[simp, grind =]
theorem map_apostolGenocchiKernel {L : Type*} [Field L] [CharZero L] (f : K →+* L) (lam : K) :
    PowerSeries.map f (apostolGenocchiKernel lam) = apostolGenocchiKernel (f lam) := by
  apply eq_apostolGenocchiKernel_of_mul_eq
  have hm := congrArg (PowerSeries.map f) (mul_apostolGenocchiKernel lam)
  have hexp : PowerSeries.map f (exp K) = exp L := by ext n; simp
  simp only [map_mul, map_add, map_C, map_one, map_ofNat, map_X, hexp] at hm
  exact hm

/-- For every $\lambda \in K$, $\lambda \exp(X) - 1 \neq 0$ in $K\llbracket X \rrbracket$. -/
theorem C_mul_exp_sub_one_ne_zero (lam : K) : C lam * exp K - 1 ≠ 0 := by
  intro h
  rcases eq_or_ne lam 0 with rfl | hlam
  · simpa using congrArg constantCoeff h
  · have h1 := congrArg (coeff 1) h; simp [hlam] at h1

/-- Universal Apostol–Bernoulli formal generating kernel $K_B(\lambda, X) \in K\llbracket X
\rrbracket$ satisfying $(\lambda \exp(X) - 1)\, K_B(\lambda, X) = X$ for every $\lambda \in K$. -/
@[expose]
noncomputable def apostolBernoulliKernel (lam : K) : K⟦X⟧ :=
  @ite K⟦X⟧ (lam = 1) (Classical.propDecidable _) (bernoulliPowerSeries K)
    (X * (C lam * exp K - 1)⁻¹)

theorem apostolBernoulliKernel_def (lam : K) :
    apostolBernoulliKernel lam =
      @ite K⟦X⟧ (lam = 1) (Classical.propDecidable _) (bernoulliPowerSeries K)
        (X * (C lam * exp K - 1)⁻¹) := rfl

/-- Universal defining equation $(\lambda \exp(X) - 1)\, K_B(\lambda, X) = X$ for all
$\lambda \in K$. -/
@[simp]
theorem mul_apostolBernoulliKernel (lam : K) :
    (C lam * exp K - 1) * apostolBernoulliKernel lam = X := by
  rw [apostolBernoulliKernel_def]
  split_ifs with h
  · subst h; simpa [mul_comm] using bernoulliPowerSeries_mul_exp_sub_one K
  · have hconst : constantCoeff (C lam * exp K - 1) ≠ 0 := by simp [sub_ne_zero, h]
    calc
      (C lam * exp K - 1) * (X * (C lam * exp K - 1)⁻¹)
        = X * ((C lam * exp K - 1) * (C lam * exp K - 1)⁻¹) := by ring
      _ = X := by rw [PowerSeries.mul_inv_cancel _ hconst, mul_one]

/-- Uniqueness characterization of `PowerSeries.apostolBernoulliKernel`. -/
theorem eq_apostolBernoulliKernel_of_mul_eq {lam : K} {f : K⟦X⟧}
    (h : (C lam * exp K - 1) * f = X) : f = apostolBernoulliKernel lam :=
  mul_left_cancel₀ (C_mul_exp_sub_one_ne_zero lam) (h.trans (mul_apostolBernoulliKernel lam).symm)

/-- At $\lambda = 1$, `apostolBernoulliKernel` specializes to `bernoulliPowerSeries K`. -/
@[simp]
theorem apostolBernoulliKernel_one : apostolBernoulliKernel (1 : K) = bernoulliPowerSeries K := by
  rw [apostolBernoulliKernel_def, ite_eq_left rfl]

/-- Field homomorphisms preserve `PowerSeries.apostolBernoulliKernel`. -/
@[simp, grind =]
theorem map_apostolBernoulliKernel {L : Type*} [Field L] [CharZero L] (f : K →+* L) (lam : K) :
    PowerSeries.map f (apostolBernoulliKernel lam) = apostolBernoulliKernel (f lam) := by
  apply eq_apostolBernoulliKernel_of_mul_eq
  have hm := congrArg (PowerSeries.map f) (mul_apostolBernoulliKernel lam)
  have hexp : PowerSeries.map f (exp K) = exp L := by ext n; simp
  simp only [map_mul, map_sub, map_C, map_one, map_X, hexp] at hm
  exact hm

end PowerSeries

end Kernels

section ApostolGenocchiAPI

variable {K : Type*} [Field K] [CharZero K]

private lemma factorial_mul_inv_mul_inv_eq_choose {n k : ℕ} (hk : k ≤ n) :
    (n.factorial : K) * (k.factorial : K)⁻¹ * ((n - k).factorial : K)⁻¹ = (n.choose k : K) := by
  have hk_ne : (k.factorial : K) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
  have hnk_ne : ((n - k).factorial : K) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (n - k))
  have hmul : (n.choose k : K) * (k.factorial : K) * ((n - k).factorial : K) =
      (n.factorial : K) := mod_cast Nat.choose_mul_factorial_mul_factorial hk
  field_simp [hk_ne, hnk_ne]
  linear_combination -hmul

/-- Order-$l$ Apostol–Genocchi number
$G_n^{(l)}(\lambda) = n!\,[X^n]\bigl(K_G(\lambda, X)^l\bigr) \in K$. -/
@[expose]
noncomputable def apostolGenocchiNumber (l : ℕ) (lam : K) (n : ℕ) : K :=
  (n.factorial : K) * PowerSeries.coeff n (PowerSeries.apostolGenocchiKernel lam ^ l)

theorem apostolGenocchiNumber_def (l : ℕ) (lam : K) (n : ℕ) :
    apostolGenocchiNumber l lam n =
      (n.factorial : K) * PowerSeries.coeff n (PowerSeries.apostolGenocchiKernel lam ^ l) := rfl

/-- Order-$l$ Apostol–Genocchi polynomial
$G_n^{(l)}(X; \lambda) = \sum_{k=0}^n \binom{n}{k} G_k^{(l)}(\lambda) X^{n-k} \in K[X]$. -/
@[expose]
noncomputable def Polynomial.apostolGenocchi (l : ℕ) (lam : K) (n : ℕ) : K[X] :=
  ∑ k ∈ Finset.range (n + 1), Polynomial.monomial (n - k) ((n.choose k : K) *
    apostolGenocchiNumber l lam k)

theorem Polynomial.apostolGenocchi_def (l : ℕ) (lam : K) (n : ℕ) :
    Polynomial.apostolGenocchi l lam n =
      ∑ k ∈ Finset.range (n + 1), Polynomial.monomial (n - k) ((n.choose k : K) *
        apostolGenocchiNumber l lam k) := rfl

/-- Exponential generating series
$\mathcal{G}^{(l)}(x, X; \lambda) = K_G(\lambda, X)^l \exp(x X) \in K\llbracket X \rrbracket$. -/
@[expose]
noncomputable def PowerSeries.apostolGenocchiPoly (l : ℕ) (lam x : K) : K⟦X⟧ :=
  PowerSeries.apostolGenocchiKernel lam ^ l * PowerSeries.rescale x (PowerSeries.exp K)

theorem PowerSeries.apostolGenocchiPoly_def (l : ℕ) (lam x : K) :
    PowerSeries.apostolGenocchiPoly l lam x =
      PowerSeries.apostolGenocchiKernel lam ^ l * PowerSeries.rescale x (PowerSeries.exp K) := rfl

/-- Algebra evaluation of `Polynomial.apostolGenocchi l lam n` at $x \in K$. -/
@[grind =]
theorem Polynomial.aeval_apostolGenocchi (l : ℕ) (lam : K) (n : ℕ) (x : K) :
    Polynomial.aeval x (Polynomial.apostolGenocchi l lam n) =
      ∑ k ∈ Finset.range (n + 1), (n.choose k : K) * apostolGenocchiNumber l lam k * x ^ (n - k) :=
  by simp [Polynomial.apostolGenocchi_def, mul_assoc]

@[grind =]
theorem Polynomial.eval_apostolGenocchi (l : ℕ) (lam : K) (n : ℕ) (x : K) :
    (Polynomial.apostolGenocchi l lam n).eval x =
      ∑ k ∈ Finset.range (n + 1), (n.choose k : K) * apostolGenocchiNumber l lam k * x ^ (n - k) :=
  by simpa using Polynomial.aeval_apostolGenocchi l lam n x

/-- Extracting $[X^n]\mathcal{G}^{(l)}(x, X; \lambda)$ yields $(n!)^{-1} G_n^{(l)}(x; \lambda)$. -/
@[simp, grind =]
theorem PowerSeries.coeff_apostolGenocchiPoly (l : ℕ) (lam x : K) (n : ℕ) :
    PowerSeries.coeff n (PowerSeries.apostolGenocchiPoly l lam x) =
      (n.factorial : K)⁻¹ * Polynomial.aeval x (Polynomial.apostolGenocchi l lam n) := by
  rw [PowerSeries.apostolGenocchiPoly_def, PowerSeries.coeff_mul_rescale_exp,
    Polynomial.aeval_apostolGenocchi, Algebra.smul_def, map_inv₀, map_natCast]
  rfl

/-- Evaluating $G_n^{(l)}(X; \lambda)$ at $0$ via `aeval` recovers $G_n^{(l)}(\lambda)$. -/
@[simp, grind =]
theorem Polynomial.aeval_apostolGenocchi_zero (l : ℕ) (lam : K) (n : ℕ) :
    Polynomial.aeval (0 : K) (Polynomial.apostolGenocchi l lam n) =
      apostolGenocchiNumber l lam n := by
  have hc := PowerSeries.coeff_apostolGenocchiPoly l lam 0 n
  rw [PowerSeries.apostolGenocchiPoly_def, PowerSeries.rescale_zero, RingHom.comp_apply,
    PowerSeries.constantCoeff_exp, map_one, mul_one] at hc
  rw [apostolGenocchiNumber_def, hc,
    mul_inv_cancel_left₀ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n))]

@[simp, grind =]
theorem Polynomial.eval_apostolGenocchi_zero (l : ℕ) (lam : K) (n : ℕ) :
    (Polynomial.apostolGenocchi l lam n).eval 0 = apostolGenocchiNumber l lam n := by
  rw [← coe_aeval_eq_eval, Polynomial.aeval_apostolGenocchi_zero]

/-- At order $l = 0$, $G_n^{(0)}(\lambda) = \delta_{n, 0}$. -/
@[simp, grind =]
theorem apostolGenocchiNumber_zero_order (lam : K) (n : ℕ) :
    apostolGenocchiNumber 0 lam n = if n = 0 then 1 else 0 := by
  rw [apostolGenocchiNumber_def, pow_zero, PowerSeries.coeff_one]
  split_ifs with h <;> simp [h]

/-- At order $l = 0$, $G_n^{(0)}(X; \lambda) = X^n$. -/
@[simp, grind =]
theorem Polynomial.apostolGenocchi_zero_order (lam : K) (n : ℕ) :
    Polynomial.apostolGenocchi 0 lam n = Polynomial.X ^ n := by
  rw [Polynomial.apostolGenocchi_def]
  simp only [apostolGenocchiNumber_zero_order, mul_ite, mul_one, mul_zero]
  rw [Finset.sum_eq_single 0]
  · simp [monomial_one_right_eq_X_pow]
  · intro k _ hk; simp [hk]
  · simp

/-- Whenever $\lambda \neq -1$ and $n < l$, $G_n^{(l)}(\lambda) = 0$. -/
theorem apostolGenocchiNumber_eq_zero_of_lt {l n : ℕ} {lam : K} (hlam : lam ≠ -1) (h : n < l) :
    apostolGenocchiNumber l lam n = 0 := by
  have hord : (l : ℕ∞) ≤ (PowerSeries.apostolGenocchiKernel lam ^ l).order :=
    PowerSeries.le_order_pow_of_constantCoeff_eq_zero l
      (PowerSeries.constantCoeff_apostolGenocchiKernel_of_ne_neg_one hlam)
  rw [apostolGenocchiNumber_def,
    PowerSeries.coeff_of_lt_order n ((Nat.cast_lt.mpr h).trans_le hord), mul_zero]

/-- At $l = 1$ and $\lambda = 1$, $G_n^{(1)}(1)$ equals the classical Genocchi number $G_n$. -/
@[simp, grind =]
theorem apostolGenocchiNumber_one_one (n : ℕ) :
    apostolGenocchiNumber 1 (1 : K) n = algebraMap ℚ K (genocchiNumber n) := by
  rw [apostolGenocchiNumber_def, pow_one, PowerSeries.apostolGenocchiKernel_one,
    PowerSeries.coeff_genocchi, ← map_natCast (algebraMap ℚ K) n.factorial, ← map_mul,
    mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n))]

/-- At $l = 1$ and $\lambda = 1$, $G_n^{(1)}(X; 1)$ equals
`(Polynomial.genocchi n).map (algebraMap ℚ K)`. -/
@[simp, grind =]
theorem Polynomial.apostolGenocchi_one_one (n : ℕ) :
    Polynomial.apostolGenocchi 1 (1 : K) n = (Polynomial.genocchi n).map (algebraMap ℚ K) := by
  rw [Polynomial.apostolGenocchi_def, Polynomial.genocchi_def, Polynomial.map_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [Polynomial.map_monomial, apostolGenocchiNumber_one_one]
  congr 1
  rw [map_mul, map_natCast]

/-- Appell order-addition and translation identity:
$G_n^{(l_1 + l_2)}(x + y; \lambda) = \sum_{k=0}^n \binom{n}{k} G_k^{(l_1)}(x; \lambda)
G_{n-k}^{(l_2)}(y; \lambda)$. -/
theorem Polynomial.aeval_apostolGenocchi_add_order (l₁ l₂ : ℕ) (lam : K) (n : ℕ) (x y : K) :
    Polynomial.aeval (x + y) (Polynomial.apostolGenocchi (l₁ + l₂) lam n) =
      ∑ k ∈ Finset.range (n + 1),
        (n.choose k : K) * Polynomial.aeval x (Polynomial.apostolGenocchi l₁ lam k) *
          Polynomial.aeval y (Polynomial.apostolGenocchi l₂ lam (n - k)) := by
  have hprod : PowerSeries.apostolGenocchiPoly (l₁ + l₂) lam (x + y) =
      PowerSeries.apostolGenocchiPoly l₁ lam x * PowerSeries.apostolGenocchiPoly l₂ lam y := by
    rw [PowerSeries.apostolGenocchiPoly_def, PowerSeries.apostolGenocchiPoly_def,
      PowerSeries.apostolGenocchiPoly_def, pow_add, ← PowerSeries.exp_mul_exp_eq_exp_add]
    ring
  have hc := congrArg (fun f ↦ (n.factorial : K) * PowerSeries.coeff n f) hprod
  rw [PowerSeries.coeff_apostolGenocchiPoly,
    mul_inv_cancel_left₀ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)), PowerSeries.coeff_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, Finset.mul_sum] at hc
  rw [hc]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  rw [Finset.mem_range_succ_iff] at hk
  rw [PowerSeries.coeff_apostolGenocchiPoly, PowerSeries.coeff_apostolGenocchiPoly]
  linear_combination Polynomial.aeval x (Polynomial.apostolGenocchi l₁ lam k) *
    Polynomial.aeval y (Polynomial.apostolGenocchi l₂ lam (n - k)) *
    factorial_mul_inv_mul_inv_eq_choose (K := K) hk

/-- Appell binomial shift identity for higher-order Apostol–Genocchi polynomials:
$G_n^{(l)}(x + y; \lambda) = \sum_{k=0}^n \binom{n}{k} G_k^{(l)}(x; \lambda) y^{n-k}$. -/
theorem Polynomial.aeval_apostolGenocchi_add (l : ℕ) (lam : K) (n : ℕ) (x y : K) :
    Polynomial.aeval (x + y) (Polynomial.apostolGenocchi l lam n) =
      ∑ k ∈ Finset.range (n + 1),
        (n.choose k : K) * Polynomial.aeval x (Polynomial.apostolGenocchi l lam k) *
          y ^ (n - k) := by
  simpa using Polynomial.aeval_apostolGenocchi_add_order l 0 lam n x y

/-- Formal derivative of `Polynomial.apostolGenocchi`:
$\frac{\mathrm{d}}{\mathrm{d}X} G_n^{(l)}(X; \lambda) = n\, G_{n-1}^{(l)}(X; \lambda)$. -/
theorem Polynomial.derivative_apostolGenocchi (l : ℕ) (lam : K) (n : ℕ) :
    Polynomial.derivative (Polynomial.apostolGenocchi l lam n) =
      (n : K[X]) * Polynomial.apostolGenocchi l lam (n - 1) := by
  cases n with
  | zero =>
    rw [Polynomial.apostolGenocchi_def, Finset.sum_range_one, Nat.sub_zero, monomial_zero_left,
      derivative_C, Nat.cast_zero, zero_mul]
  | succ m =>
    rw [Nat.add_sub_cancel, Polynomial.apostolGenocchi_def, Polynomial.apostolGenocchi_def,
      derivative_sum, Finset.sum_range_succ, Nat.sub_self, derivative_monomial, Nat.cast_zero,
      mul_zero, map_zero, add_zero, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hkm : k ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    have hch : ((m + 1).choose k : K) * ((m + 1 - k : ℕ) : K) =
        ((m + 1 : ℕ) : K) * (m.choose k : K) := by
      rw [← Nat.cast_mul, ← Nat.cast_mul, ← Nat.choose_mul_succ_eq m k, mul_comm]
    rw [derivative_monomial, show m + 1 - k - 1 = m - k by omega, ← C_eq_natCast, C_mul_monomial]
    congr 1
    linear_combination apostolGenocchiNumber l lam k * hch

/-- Twisted difference equation for order-$1$ Apostol–Genocchi polynomials:
$\lambda\, G_n^{(1)}(x + 1; \lambda) + G_n^{(1)}(x; \lambda) = 2 n x^{n-1}$. -/
theorem Polynomial.aeval_apostolGenocchi_one_add_one (lam : K) (n : ℕ) (x : K) :
    lam * Polynomial.aeval (x + 1) (Polynomial.apostolGenocchi 1 lam n) +
        Polynomial.aeval x (Polynomial.apostolGenocchi 1 lam n) =
      2 * (n : K) * x ^ (n - 1) := by
  have hseries : PowerSeries.C lam * PowerSeries.apostolGenocchiPoly 1 lam (x + 1) +
      PowerSeries.apostolGenocchiPoly 1 lam x =
      2 * PowerSeries.X * PowerSeries.rescale x (PowerSeries.exp K) := by
    have hexp : PowerSeries.rescale (x + 1) (PowerSeries.exp K) =
        PowerSeries.rescale x (PowerSeries.exp K) * PowerSeries.exp K := by
      rw [← PowerSeries.exp_mul_exp_eq_exp_add, PowerSeries.rescale_one, RingHom.id_apply]
    calc
      PowerSeries.C lam * PowerSeries.apostolGenocchiPoly 1 lam (x + 1) +
          PowerSeries.apostolGenocchiPoly 1 lam x
        = ((PowerSeries.C lam * PowerSeries.exp K + 1) * PowerSeries.apostolGenocchiKernel lam) *
            PowerSeries.rescale x (PowerSeries.exp K) := by
            rw [PowerSeries.apostolGenocchiPoly_def, PowerSeries.apostolGenocchiPoly_def, pow_one,
              hexp]; ring
      _ = 2 * PowerSeries.X * PowerSeries.rescale x (PowerSeries.exp K) := by
            rw [PowerSeries.mul_apostolGenocchiKernel]
  have hc := congrArg (fun f ↦ (n.factorial : K) * PowerSeries.coeff n f) hseries
  have hn_ne : (n.factorial : K) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  rw [map_add, PowerSeries.coeff_C_mul, PowerSeries.coeff_apostolGenocchiPoly,
    PowerSeries.coeff_apostolGenocchiPoly] at hc
  cases n with
  | zero =>
    simp only [Nat.factorial_zero, Nat.cast_one, inv_one, one_mul, mul_assoc,
      PowerSeries.coeff_zero_eq_constantCoeff, map_mul, PowerSeries.constantCoeff_X, zero_mul,
      Nat.cast_zero] at hc ⊢
    exact hc
  | succ m =>
    rw [Nat.add_sub_cancel]
    rw [mul_assoc (2 : K⟦X⟧), PowerSeries.coeff_ofNat_mul,
      PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_rescale, PowerSeries.coeff_exp,
      Algebra.algebraMap_eq_smul_one, one_div, Rat.smul_one_eq_cast, Rat.cast_inv,
      Rat.cast_natCast] at hc
    have hfac : ((m + 1).factorial : K) = ((m + 1 : ℕ) : K) * (m.factorial : K) :=
      mod_cast Nat.factorial_succ m
    have hm_ne : (m.factorial : K) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
    have hlhs : ((m + 1).factorial : K) *
        (lam * (((m + 1).factorial : K)⁻¹ *
            Polynomial.aeval (x + 1) (Polynomial.apostolGenocchi 1 lam (m + 1))) +
          (((m + 1).factorial : K)⁻¹ *
            Polynomial.aeval x (Polynomial.apostolGenocchi 1 lam (m + 1)))) =
        lam * Polynomial.aeval (x + 1) (Polynomial.apostolGenocchi 1 lam (m + 1)) +
          Polynomial.aeval x (Polynomial.apostolGenocchi 1 lam (m + 1)) := by field_simp [hn_ne]
    rw [← hlhs, hc, hfac]
    field_simp [hm_ne]

/-- Field homomorphisms preserve `apostolGenocchiNumber`. -/
@[simp, grind =]
theorem map_apostolGenocchiNumber {L : Type*} [Field L] [CharZero L] (f : K →+* L) (l : ℕ)
    (lam : K) (n : ℕ) :
    f (apostolGenocchiNumber l lam n) = apostolGenocchiNumber l (f lam) n := by
  rw [apostolGenocchiNumber_def, apostolGenocchiNumber_def, map_mul, map_natCast,
    ← PowerSeries.coeff_map, map_pow, PowerSeries.map_apostolGenocchiKernel]

/-- Field homomorphisms preserve `Polynomial.apostolGenocchi`. -/
@[simp, grind =]
theorem Polynomial.map_apostolGenocchi {L : Type*} [Field L] [CharZero L] (f : K →+* L) (l : ℕ)
    (lam : K) (n : ℕ) :
    (Polynomial.apostolGenocchi l lam n).map f = Polynomial.apostolGenocchi l (f lam) n := by
  rw [Polynomial.apostolGenocchi_def, Polynomial.apostolGenocchi_def, Polynomial.map_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [Polynomial.map_monomial, map_mul, map_natCast, map_apostolGenocchiNumber]

end ApostolGenocchiAPI

section ApostolBernoulliAPI

variable {K : Type*} [Field K] [CharZero K]

/-- Order-$l$ Apostol–Bernoulli number
$B_n^{(l)}(\lambda) = n!\,[X^n]\bigl(K_B(\lambda, X)^l\bigr) \in K$. -/
@[expose]
noncomputable def higherOrderApostolBernoulliNumber (l : ℕ) (lam : K) (n : ℕ) : K :=
  (n.factorial : K) * PowerSeries.coeff n (PowerSeries.apostolBernoulliKernel lam ^ l)

theorem higherOrderApostolBernoulliNumber_def (l : ℕ) (lam : K) (n : ℕ) :
    higherOrderApostolBernoulliNumber l lam n =
      (n.factorial : K) * PowerSeries.coeff n (PowerSeries.apostolBernoulliKernel lam ^ l) := rfl

/-- Order-$l$ Apostol–Bernoulli polynomial
$B_n^{(l)}(X; \lambda) = \sum_{k=0}^n \binom{n}{k} B_k^{(l)}(\lambda) X^{n-k} \in K[X]$. -/
@[expose]
noncomputable def Polynomial.higherOrderApostolBernoulli (l : ℕ) (lam : K) (n : ℕ) : K[X] :=
  ∑ k ∈ Finset.range (n + 1), Polynomial.monomial (n - k) ((n.choose k : K) *
    higherOrderApostolBernoulliNumber l lam k)

theorem Polynomial.higherOrderApostolBernoulli_def (l : ℕ) (lam : K) (n : ℕ) :
    Polynomial.higherOrderApostolBernoulli l lam n =
      ∑ k ∈ Finset.range (n + 1), Polynomial.monomial (n - k) ((n.choose k : K) *
        higherOrderApostolBernoulliNumber l lam k) := rfl

/-- Exponential generating series
$\mathcal{B}^{(l)}(x, X; \lambda) = K_B(\lambda, X)^l \exp(x X) \in K\llbracket X \rrbracket$. -/
@[expose]
noncomputable def PowerSeries.higherOrderApostolBernoulliPoly (l : ℕ) (lam x : K) : K⟦X⟧ :=
  PowerSeries.apostolBernoulliKernel lam ^ l * PowerSeries.rescale x (PowerSeries.exp K)

theorem PowerSeries.higherOrderApostolBernoulliPoly_def (l : ℕ) (lam x : K) :
    PowerSeries.higherOrderApostolBernoulliPoly l lam x =
      PowerSeries.apostolBernoulliKernel lam ^ l * PowerSeries.rescale x (PowerSeries.exp K) := rfl

/-- Algebra evaluation of `Polynomial.higherOrderApostolBernoulli l lam n` at $x \in K$. -/
@[grind =]
theorem Polynomial.aeval_higherOrderApostolBernoulli (l : ℕ) (lam : K) (n : ℕ) (x : K) :
    Polynomial.aeval x (Polynomial.higherOrderApostolBernoulli l lam n) =
      ∑ k ∈ Finset.range (n + 1), (n.choose k : K) * higherOrderApostolBernoulliNumber l lam k *
        x ^ (n - k) := by
  simp [Polynomial.higherOrderApostolBernoulli_def, mul_assoc]

@[grind =]
theorem Polynomial.eval_higherOrderApostolBernoulli (l : ℕ) (lam : K) (n : ℕ) (x : K) :
    (Polynomial.higherOrderApostolBernoulli l lam n).eval x =
      ∑ k ∈ Finset.range (n + 1), (n.choose k : K) * higherOrderApostolBernoulliNumber l lam k *
        x ^ (n - k) := by
  simpa using Polynomial.aeval_higherOrderApostolBernoulli l lam n x

/-- Extracting $[X^n]\mathcal{B}^{(l)}(x, X; \lambda)$ yields
$(n!)^{-1} B_n^{(l)}(x; \lambda)$. -/
@[simp, grind =]
theorem PowerSeries.coeff_higherOrderApostolBernoulliPoly (l : ℕ) (lam x : K) (n : ℕ) :
    PowerSeries.coeff n (PowerSeries.higherOrderApostolBernoulliPoly l lam x) =
      (n.factorial : K)⁻¹ *
        Polynomial.aeval x (Polynomial.higherOrderApostolBernoulli l lam n) := by
  rw [PowerSeries.higherOrderApostolBernoulliPoly_def, PowerSeries.coeff_mul_rescale_exp,
    Polynomial.aeval_higherOrderApostolBernoulli, Algebra.smul_def, map_inv₀, map_natCast]
  rfl

/-- Evaluating $B_n^{(l)}(X; \lambda)$ at $0$ via `aeval` recovers $B_n^{(l)}(\lambda)$. -/
@[simp, grind =]
theorem Polynomial.aeval_higherOrderApostolBernoulli_zero (l : ℕ) (lam : K) (n : ℕ) :
    Polynomial.aeval (0 : K) (Polynomial.higherOrderApostolBernoulli l lam n) =
      higherOrderApostolBernoulliNumber l lam n := by
  have hc := PowerSeries.coeff_higherOrderApostolBernoulliPoly l lam 0 n
  rw [PowerSeries.higherOrderApostolBernoulliPoly_def, PowerSeries.rescale_zero,
    RingHom.comp_apply, PowerSeries.constantCoeff_exp, map_one, mul_one] at hc
  rw [higherOrderApostolBernoulliNumber_def, hc,
    mul_inv_cancel_left₀ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n))]

@[simp, grind =]
theorem Polynomial.eval_higherOrderApostolBernoulli_zero (l : ℕ) (lam : K) (n : ℕ) :
    (Polynomial.higherOrderApostolBernoulli l lam n).eval 0 =
      higherOrderApostolBernoulliNumber l lam n := by
  rw [← coe_aeval_eq_eval, Polynomial.aeval_higherOrderApostolBernoulli_zero]

/-- Appell binomial shift identity for higher-order Apostol–Bernoulli polynomials:
$B_n^{(l)}(x + y; \lambda) = \sum_{k=0}^n \binom{n}{k} B_k^{(l)}(x; \lambda) y^{n-k}$. -/
theorem Polynomial.aeval_higherOrderApostolBernoulli_add (l : ℕ) (lam : K) (n : ℕ) (x y : K) :
    Polynomial.aeval (x + y) (Polynomial.higherOrderApostolBernoulli l lam n) =
      ∑ k ∈ Finset.range (n + 1),
        (n.choose k : K) * Polynomial.aeval x (Polynomial.higherOrderApostolBernoulli l lam k) *
          y ^ (n - k) := by
  have hprod : PowerSeries.higherOrderApostolBernoulliPoly l lam (x + y) =
      PowerSeries.higherOrderApostolBernoulliPoly l lam x *
        PowerSeries.rescale y (PowerSeries.exp K) := by
    rw [PowerSeries.higherOrderApostolBernoulliPoly_def,
      PowerSeries.higherOrderApostolBernoulliPoly_def, ← PowerSeries.exp_mul_exp_eq_exp_add,
      mul_assoc]
  have hc := congrArg (fun f ↦ (n.factorial : K) * PowerSeries.coeff n f) hprod
  have hn_ne : (n.factorial : K) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  rw [PowerSeries.coeff_higherOrderApostolBernoulliPoly, mul_inv_cancel_left₀ hn_ne,
    PowerSeries.coeff_mul_rescale_exp, Algebra.smul_def, map_inv₀, map_natCast,
    mul_inv_cancel_left₀ hn_ne] at hc
  rw [hc]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [PowerSeries.coeff_higherOrderApostolBernoulliPoly,
    mul_inv_cancel_left₀ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k))]

/-- At $\lambda = 1$, `higherOrderApostolBernoulliNumber l 1 n` equals
`norlundBernoulliNumber (l : K) n`. -/
theorem higherOrderApostolBernoulliNumber_one_right (l : ℕ) (n : ℕ) :
    higherOrderApostolBernoulliNumber l (1 : K) n = norlundBernoulliNumber (l : K) n := by
  rw [higherOrderApostolBernoulliNumber_def, PowerSeries.apostolBernoulliKernel_one,
    norlundBernoulliNumber_def, PowerSeries.norlundBernoulli_natCast]

/-- At $\lambda = 1$, `Polynomial.higherOrderApostolBernoulli l 1 n` equals
`Polynomial.norlundBernoulli (l : K) n`. -/
theorem Polynomial.higherOrderApostolBernoulli_one_right (l : ℕ) (n : ℕ) :
    Polynomial.higherOrderApostolBernoulli l (1 : K) n = Polynomial.norlundBernoulli (l : K) n := by
  rw [Polynomial.higherOrderApostolBernoulli_def, Polynomial.norlundBernoulli_def]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [higherOrderApostolBernoulliNumber_one_right]

/-- At $l = 1$ and $\lambda = 1$, $B_n^{(1)}(1)$ equals the classical Bernoulli number $B_n$. -/
@[simp, grind =]
theorem higherOrderApostolBernoulliNumber_one_one (n : ℕ) :
    higherOrderApostolBernoulliNumber 1 (1 : K) n = algebraMap ℚ K (_root_.bernoulli n) := by
  rw [higherOrderApostolBernoulliNumber_one_right, Nat.cast_one, norlundBernoulliNumber_one]

/-- At $l = 1$ and $\lambda = 1$, $B_n^{(1)}(X; 1)$ equals
`(Polynomial.bernoulli n).map (algebraMap ℚ K)`. -/
@[simp, grind =]
theorem Polynomial.higherOrderApostolBernoulli_one_one (n : ℕ) :
    Polynomial.higherOrderApostolBernoulli 1 (1 : K) n =
      (Polynomial.bernoulli n).map (algebraMap ℚ K) := by
  rw [Polynomial.higherOrderApostolBernoulli_one_right, Nat.cast_one,
    Polynomial.norlundBernoulli_one]

/-- Field homomorphisms preserve `higherOrderApostolBernoulliNumber`. -/
@[simp, grind =]
theorem map_higherOrderApostolBernoulliNumber {L : Type*} [Field L] [CharZero L] (f : K →+* L)
    (l : ℕ) (lam : K) (n : ℕ) :
    f (higherOrderApostolBernoulliNumber l lam n) =
      higherOrderApostolBernoulliNumber l (f lam) n := by
  rw [higherOrderApostolBernoulliNumber_def, higherOrderApostolBernoulliNumber_def, map_mul,
    map_natCast, ← PowerSeries.coeff_map, map_pow, PowerSeries.map_apostolBernoulliKernel]

/-- Field homomorphisms preserve `Polynomial.higherOrderApostolBernoulli`. -/
@[simp, grind =]
theorem Polynomial.map_higherOrderApostolBernoulli {L : Type*} [Field L] [CharZero L] (f : K →+* L)
    (l : ℕ) (lam : K) (n : ℕ) :
    (Polynomial.higherOrderApostolBernoulli l lam n).map f =
      Polynomial.higherOrderApostolBernoulli l (f lam) n := by
  rw [Polynomial.higherOrderApostolBernoulli_def, Polynomial.higherOrderApostolBernoulli_def,
    Polynomial.map_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [Polynomial.map_monomial, map_mul, map_natCast, map_higherOrderApostolBernoulliNumber]

end ApostolBernoulliAPI

end ApostolFamilies

/-! ### 4. Formal Riccati differential equation and lowering-order recurrence -/

section RiccatiAndRecurrence

variable {K : Type*} [Field K] [CharZero K]

/-- Formal Riccati differential equation for `PowerSeries.apostolGenocchiKernel`:
$2 X K_G' + 2 X K_G - 2 K_G = K_G^2$ in $K\llbracket X \rrbracket$ for every $\lambda \in K$. -/
theorem PowerSeries.riccati_apostolGenocchiKernel (lam : K) :
    2 * PowerSeries.X * d⁄dX (PowerSeries.apostolGenocchiKernel lam) +
        2 * PowerSeries.X * PowerSeries.apostolGenocchiKernel lam -
        2 * PowerSeries.apostolGenocchiKernel lam =
      PowerSeries.apostolGenocchiKernel lam ^ 2 := by
  apply mul_left_cancel₀ (PowerSeries.C_mul_exp_add_one_ne_zero lam)
  have hm := PowerSeries.mul_apostolGenocchiKernel lam
  have hd := congrArg (PowerSeries.derivative (R := K)) hm
  rw [Derivation.leibniz, map_add, Derivation.leibniz, PowerSeries.derivative_C,
    PowerSeries.derivative_exp, Derivation.map_one_eq_zero,
    ← map_ofNat PowerSeries.C 2, Derivation.leibniz, PowerSeries.derivative_C,
    PowerSeries.derivative_X, map_ofNat] at hd
  simp only [smul_eq_mul, mul_zero, add_zero, mul_one] at hd
  have hd' : (PowerSeries.C lam * PowerSeries.exp K + 1) *
      d⁄dX (PowerSeries.apostolGenocchiKernel lam) +
      PowerSeries.apostolGenocchiKernel lam * (PowerSeries.C lam * PowerSeries.exp K) =
      (2 : K⟦X⟧) := hd
  linear_combination 2 * PowerSeries.X * hd' -
    (2 + PowerSeries.apostolGenocchiKernel lam) * hm

/-- Lowering-order recurrence for higher-order Apostol–Genocchi numbers: for all $n \ge 1$,
$k \ge 1$, and $\lambda \in K$,
$G_k^{(n+1)}(\lambda) = 2 k\, G_{k-1}^{(n)}(\lambda) - \bigl(2 - \frac{2 k}{n}\bigr)
G_k^{(n)}(\lambda)$. -/
theorem apostolGenocchiNumber_succ_order {n k : ℕ} (hn : 1 ≤ n) (hk : 1 ≤ k) (lam : K) :
    apostolGenocchiNumber (n + 1) lam k =
      2 * (k : K) * apostolGenocchiNumber n lam (k - 1) -
        (2 - 2 * (k : K) / (n : K)) * apostolGenocchiNumber n lam k := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
  rw [Nat.add_sub_cancel]
  let G := PowerSeries.apostolGenocchiKernel lam
  have hpow : (n : K⟦X⟧) * G ^ (n + 1) =
      2 * PowerSeries.X * d⁄dX (G ^ n) + 2 * (n : K⟦X⟧) * PowerSeries.X * G ^ n -
        2 * (n : K⟦X⟧) * G ^ n := by
    have hric := PowerSeries.riccati_apostolGenocchiKernel lam
    have hd : d⁄dX (G ^ n) = (n : K⟦X⟧) * G ^ (n - 1) * d⁄dX G := PowerSeries.derivative_pow G n
    have hgn : G ^ (n - 1) * G = G ^ n := by rw [← pow_succ, Nat.sub_add_cancel hn]
    have hgn2 : G ^ (n - 1) * G ^ 2 = G ^ (n + 1) := by
      rw [← pow_add, show n - 1 + 2 = n + 1 by omega]
    rw [hd, ← hgn2, ← hgn]
    linear_combination -(n : K⟦X⟧) * G ^ (n - 1) * hric
  have hc := congrArg (fun f ↦ ((m + 1).factorial : K) * PowerSeries.coeff (m + 1) f) hpow
  simp only [← map_natCast PowerSeries.C n, ← map_ofNat PowerSeries.C 2, map_sub, map_add,
    mul_assoc, PowerSeries.coeff_C_mul, PowerSeries.coeff_succ_X_mul,
    PowerSeries.coeff_derivative] at hc
  have hfac : ((m + 1).factorial : K) = ((m + 1 : ℕ) : K) * (m.factorial : K) :=
    mod_cast Nat.factorial_succ m
  have hn_ne : (n : K) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have h1 : ((m + 1).factorial : K) * ((n : K) * PowerSeries.coeff (m + 1) (G ^ (n + 1))) =
      (n : K) * apostolGenocchiNumber (n + 1) lam (m + 1) := by
    rw [apostolGenocchiNumber_def]; ring
  have h2 : ((m + 1).factorial : K) * (2 * (PowerSeries.coeff (m + 1) (G ^ n) * ((m : K) + 1))) =
      2 * ((m + 1 : ℕ) : K) * apostolGenocchiNumber n lam (m + 1) := by
    rw [apostolGenocchiNumber_def, Nat.cast_add, Nat.cast_one]; ring
  have h3 : ((m + 1).factorial : K) * (2 * ((n : K) * PowerSeries.coeff m (G ^ n))) =
      2 * (n : K) * ((m + 1 : ℕ) : K) * apostolGenocchiNumber n lam m := by
    rw [apostolGenocchiNumber_def, hfac]; ring
  have h4 : ((m + 1).factorial : K) * (2 * ((n : K) * PowerSeries.coeff (m + 1) (G ^ n))) =
      2 * (n : K) * apostolGenocchiNumber n lam (m + 1) := by
    rw [apostolGenocchiNumber_def]; ring
  rw [mul_sub, mul_add, h1, h2, h3, h4] at hc
  apply mul_left_cancel₀ hn_ne
  linear_combination hc - apostolGenocchiNumber n lam (m + 1) *
    (mul_div_cancel₀ (2 * ((m + 1 : ℕ) : K)) hn_ne)

/-- Concrete evaluation $G_2^{(2)}(1) = 2$ in $\mathbb{Q}$. -/
theorem apostolGenocchiNumber_two_one_two : apostolGenocchiNumber 2 (1 : ℚ) 2 = 2 := by
  rw [apostolGenocchiNumber_succ_order le_rfl (by decide)]; norm_num

/-- Concrete evaluation $G_3^{(2)}(1) = -6$ in $\mathbb{Q}$. -/
theorem apostolGenocchiNumber_two_one_three : apostolGenocchiNumber 2 (1 : ℚ) 3 = -6 := by
  rw [apostolGenocchiNumber_succ_order le_rfl (by decide)]; norm_num

/-- Concrete evaluation $B_1^{(2)}(1) = -1$ in $\mathbb{Q}$. -/
theorem higherOrderApostolBernoulliNumber_two_one_one :
    higherOrderApostolBernoulliNumber 2 (1 : ℚ) 1 = -1 := by
  rw [higherOrderApostolBernoulliNumber_def, PowerSeries.apostolBernoulliKernel_one, sq,
    PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  simp [Finset.sum_range_succ, bernoulliPowerSeries]
  norm_num

end RiccatiAndRecurrence

/-! ### 5. Raabe-type odd and even multiplication theorems -/

section MultiplicationTheorems

private lemma geom_sum_C_neg_mul_exp {K : Type*} [Field K] [CharZero K] (lam : K) (m : ℕ) :
    (PowerSeries.C lam * PowerSeries.exp K + 1) *
        (∑ k ∈ Finset.range m, PowerSeries.C ((-lam) ^ k) *
          PowerSeries.rescale (k : K) (PowerSeries.exp K)) =
      1 - PowerSeries.C ((-lam) ^ m) * PowerSeries.exp K ^ m := by
  let y : K⟦X⟧ := -(PowerSeries.C lam * PowerSeries.exp K)
  have hterm : ∀ k : ℕ, PowerSeries.C ((-lam) ^ k) *
      PowerSeries.rescale (k : K) (PowerSeries.exp K) = y ^ k := fun k ↦ by
    rw [← PowerSeries.exp_pow_eq_rescale_exp, map_pow, map_neg, ← mul_pow, neg_mul]
  have h1 : PowerSeries.C lam * PowerSeries.exp K + 1 = 1 - y := by dsimp [y]; ring
  simp_rw [hterm, h1, mul_comm (1 - y), geom_sum_mul_neg]
  dsimp [y]
  rw [← neg_mul, mul_pow, ← map_neg, ← map_pow]

/-- Generating-kernel multiplication identity for odd $m \ge 1$:
$m\, K_G(\lambda, X) = K_G(\lambda^m, m X) \sum_{k=0}^{m-1} (-\lambda)^k \exp(k X)$. -/
theorem PowerSeries.mul_apostolGenocchiKernel_of_odd {K : Type*} [Field K] [CharZero K] {m : ℕ}
    (hm : Odd m) (lam : K) :
    (m : K) • PowerSeries.apostolGenocchiKernel lam =
      PowerSeries.rescale (m : K) (PowerSeries.apostolGenocchiKernel (lam ^ m)) *
        ∑ k ∈ Finset.range m, PowerSeries.C ((-lam) ^ k) *
          PowerSeries.rescale (k : K) (PowerSeries.exp K) := by
  apply mul_left_cancel₀ (PowerSeries.C_mul_exp_add_one_ne_zero lam)
  have hres := congrArg (PowerSeries.rescale (m : K))
    (PowerSeries.mul_apostolGenocchiKernel (lam ^ m))
  simp only [map_mul, map_add, PowerSeries.rescale_C, map_one, PowerSeries.rescale_X,
    ← PowerSeries.exp_pow_eq_rescale_exp, map_ofNat] at hres
  have hpow : (-lam) ^ m = -(lam ^ m) := by rw [neg_pow, hm.neg_one_pow, neg_one_mul]
  calc
    (PowerSeries.C lam * PowerSeries.exp K + 1) * ((m : K) • PowerSeries.apostolGenocchiKernel lam)
      = (m : K) • ((PowerSeries.C lam * PowerSeries.exp K + 1) *
          PowerSeries.apostolGenocchiKernel lam) := by rw [mul_smul_comm]
    _ = 2 * (PowerSeries.C (m : K) * PowerSeries.X) := by
          rw [PowerSeries.mul_apostolGenocchiKernel, Algebra.smul_def, PowerSeries.algebraMap_eq]
          ring
    _ = (PowerSeries.C (lam ^ m) * PowerSeries.exp K ^ m + 1) *
          PowerSeries.rescale (m : K) (PowerSeries.apostolGenocchiKernel (lam ^ m)) := hres.symm
    _ = (1 - PowerSeries.C ((-lam) ^ m) * PowerSeries.exp K ^ m) *
          PowerSeries.rescale (m : K) (PowerSeries.apostolGenocchiKernel (lam ^ m)) := by
          rw [hpow, map_neg]; ring
    _ = (PowerSeries.C lam * PowerSeries.exp K + 1) *
          (PowerSeries.rescale (m : K) (PowerSeries.apostolGenocchiKernel (lam ^ m)) *
            ∑ k ∈ Finset.range m, PowerSeries.C ((-lam) ^ k) *
              PowerSeries.rescale (k : K) (PowerSeries.exp K)) := by
          rw [← geom_sum_C_neg_mul_exp]; ring

/-- Generating-kernel multiplication identity for even $m \in \mathbb{N}$:
$m\, K_G(\lambda, X) = -2\, K_B(\lambda^m, m X) \sum_{k=0}^{m-1} (-\lambda)^k \exp(k X)$. -/
theorem PowerSeries.mul_apostolGenocchiKernel_of_even {K : Type*} [Field K] [CharZero K] {m : ℕ}
    (hm : Even m) (lam : K) :
    (m : K) • PowerSeries.apostolGenocchiKernel lam =
      PowerSeries.C (-2 : K) *
        PowerSeries.rescale (m : K) (PowerSeries.apostolBernoulliKernel (lam ^ m)) *
        ∑ k ∈ Finset.range m, PowerSeries.C ((-lam) ^ k) *
          PowerSeries.rescale (k : K) (PowerSeries.exp K) := by
  apply mul_left_cancel₀ (PowerSeries.C_mul_exp_add_one_ne_zero lam)
  have hres := congrArg (PowerSeries.rescale (m : K))
    (PowerSeries.mul_apostolBernoulliKernel (lam ^ m))
  simp only [map_mul, map_sub, PowerSeries.rescale_C, map_one, PowerSeries.rescale_X,
    ← PowerSeries.exp_pow_eq_rescale_exp] at hres
  have hpow : (-lam) ^ m = lam ^ m := by rw [neg_pow, hm.neg_one_pow, one_mul]
  calc
    (PowerSeries.C lam * PowerSeries.exp K + 1) * ((m : K) • PowerSeries.apostolGenocchiKernel lam)
      = (m : K) • ((PowerSeries.C lam * PowerSeries.exp K + 1) *
          PowerSeries.apostolGenocchiKernel lam) := by rw [mul_smul_comm]
    _ = 2 * (PowerSeries.C (m : K) * PowerSeries.X) := by
          rw [PowerSeries.mul_apostolGenocchiKernel, Algebra.smul_def, PowerSeries.algebraMap_eq]
          ring
    _ = -PowerSeries.C (-2 : K) *
          ((PowerSeries.C (lam ^ m) * PowerSeries.exp K ^ m - 1) *
            PowerSeries.rescale (m : K) (PowerSeries.apostolBernoulliKernel (lam ^ m))) := by
          rw [hres, map_neg, map_ofNat]; ring
    _ = PowerSeries.C (-2 : K) *
          PowerSeries.rescale (m : K) (PowerSeries.apostolBernoulliKernel (lam ^ m)) *
          (1 - PowerSeries.C ((-lam) ^ m) * PowerSeries.exp K ^ m) := by rw [hpow]; ring
    _ = (PowerSeries.C lam * PowerSeries.exp K + 1) *
          (PowerSeries.C (-2 : K) *
            PowerSeries.rescale (m : K) (PowerSeries.apostolBernoulliKernel (lam ^ m)) *
            ∑ k ∈ Finset.range m, PowerSeries.C ((-lam) ^ k) *
              PowerSeries.rescale (k : K) (PowerSeries.exp K)) := by
          rw [← geom_sum_C_neg_mul_exp]; ring

private lemma geom_sum_pow_eq_sum_multiIndexBox {K : Type*} [Field K] [CharZero K] {m : ℕ}
    (hm : 0 < m) (l : ℕ) (lam : K) :
    (∑ k ∈ Finset.range m, PowerSeries.C ((-lam) ^ k) *
        PowerSeries.rescale (k : K) (PowerSeries.exp K)) ^ l =
      ∑ v ∈ Bernoulli.multiIndexBox (m - 1) l,
        PowerSeries.C (Bernoulli.genMultinomial (l : K) v * (-lam) ^ Bernoulli.multiIndexWeight v) *
          PowerSeries.rescale (Bernoulli.multiIndexWeight v : K) (PowerSeries.exp K) := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le' hm
  rw [Nat.add_sub_cancel, Finset.sum_range_succ', pow_zero, map_one, one_mul, Nat.cast_zero,
    PowerSeries.rescale_zero, RingHom.comp_apply, PowerSeries.constantCoeff_exp, map_one,
    add_comm _ (1 : K⟦X⟧), ← Fin.sum_univ_eq_sum_range,
    Bernoulli.one_add_sum_pow_eq_sum_multiIndexBox]
  refine Finset.sum_congr rfl fun v _ ↦ ?_
  have hgen : Bernoulli.genMultinomial (l : K⟦X⟧) v =
      PowerSeries.C (Bernoulli.genMultinomial (l : K) v) := by
    have hm := Bernoulli.map_genMultinomial (PowerSeries.C (R := K)) (l : K) v
    rw [map_natCast] at hm
    exact hm.symm
  have hprod : (∏ i : Fin d,
      (PowerSeries.C ((-lam) ^ ((i : ℕ) + 1)) *
        PowerSeries.rescale (((i : ℕ) + 1 : ℕ) : K) (PowerSeries.exp K)) ^ v i) =
      PowerSeries.C ((-lam) ^ Bernoulli.multiIndexWeight v) *
        PowerSeries.rescale (Bernoulli.multiIndexWeight v : K) (PowerSeries.exp K) := by
    have hterm : ∀ i : Fin d,
        (PowerSeries.C ((-lam) ^ ((i : ℕ) + 1)) *
          PowerSeries.rescale (((i : ℕ) + 1 : ℕ) : K) (PowerSeries.exp K)) ^ v i =
        PowerSeries.C ((-lam) ^ (((i : ℕ) + 1) * v i)) *
          PowerSeries.exp K ^ (((i : ℕ) + 1) * v i) := fun i ↦ by
      rw [mul_pow, ← PowerSeries.exp_pow_eq_rescale_exp, ← pow_mul, ← map_pow, ← pow_mul]
    rw [Finset.prod_congr rfl fun i _ ↦ hterm i, Finset.prod_mul_distrib,
      ← map_prod (PowerSeries.C (R := K)), Finset.prod_pow_eq_pow_sum, Finset.prod_pow_eq_pow_sum,
      PowerSeries.exp_pow_eq_rescale_exp, ← Bernoulli.multiIndexWeight_def]
  rw [hgen, hprod, ← mul_assoc, ← map_mul]

private lemma rescale_exp_mul_rescale_mul_eq {K : Type*} [Field K] [CharZero K] {m : ℕ}
    (hmK : (m : K) ≠ 0) (r : ℕ) (x : K) :
    PowerSeries.rescale (r : K) (PowerSeries.exp K) *
        PowerSeries.rescale ((m : K) * x) (PowerSeries.exp K) =
      PowerSeries.rescale (m : K)
        (PowerSeries.rescale (x + (r : K) / (m : K)) (PowerSeries.exp K)) := by
  have harg : (r : K) + (m : K) * x = (x + (r : K) / (m : K)) * (m : K) := by
    field_simp [hmK]
    ring
  rw [PowerSeries.exp_mul_exp_eq_exp_add, harg, ← PowerSeries.rescale_rescale]

/-- Raabe-type odd multiplication formula for higher-order Apostol–Genocchi polynomials: for odd
$m \ge 1$,
$G_n^{(l)}(m x; \lambda) = m^{n - l} \sum_{v \in \mathcal{B}_{m-1, l}} \binom{l}{v}
(-\lambda)^{r(v)} G_n^{(l)}\bigl(x + \frac{r(v)}{m}; \lambda^m\bigr)$. -/
theorem Polynomial.aeval_apostolGenocchi_mul_of_odd {K : Type*} [Field K] [CharZero K] {m : ℕ}
    (hm : Odd m) (n l : ℕ) (x lam : K) :
    Polynomial.aeval ((m : K) * x) (Polynomial.apostolGenocchi l lam n) =
      (m : K) ^ ((n : ℤ) - (l : ℤ)) *
        ∑ v ∈ Bernoulli.multiIndexBox (m - 1) l,
          Bernoulli.genMultinomial (l : K) v * (-lam) ^ Bernoulli.multiIndexWeight v *
            Polynomial.aeval (x + (Bernoulli.multiIndexWeight v : K) / (m : K))
              (Polynomial.apostolGenocchi l (lam ^ m) n) := by
  have hm0 : 0 < m := hm.pos
  have hmK : (m : K) ≠ 0 := Nat.cast_ne_zero.mpr hm0.ne'
  have hseries : (m : K) ^ l • PowerSeries.apostolGenocchiPoly l lam ((m : K) * x) =
      ∑ v ∈ Bernoulli.multiIndexBox (m - 1) l,
        PowerSeries.C (Bernoulli.genMultinomial (l : K) v * (-lam) ^ Bernoulli.multiIndexWeight v) *
          PowerSeries.rescale (m : K)
            (PowerSeries.apostolGenocchiPoly l (lam ^ m)
              (x + (Bernoulli.multiIndexWeight v : K) / (m : K))) := by
    have hsmul : (m : K) ^ l • PowerSeries.apostolGenocchiKernel lam ^ l =
        ((m : K) • PowerSeries.apostolGenocchiKernel lam) ^ l := by
      simp [Algebra.smul_def, mul_pow]
    rw [PowerSeries.apostolGenocchiPoly_def, ← smul_mul_assoc, hsmul,
      PowerSeries.mul_apostolGenocchiKernel_of_odd hm lam, mul_pow, ← map_pow,
      geom_sum_pow_eq_sum_multiIndexBox hm0 l lam, mul_assoc, Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun v _ ↦ ?_
    rw [PowerSeries.apostolGenocchiPoly_def, map_mul (PowerSeries.rescale (m : K)),
      ← rescale_exp_mul_rescale_mul_eq hmK]
    ring
  have hc := congrArg (fun f ↦ (n.factorial : K) * PowerSeries.coeff n f) hseries
  have hn_ne : (n.factorial : K) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  rw [map_smul, smul_eq_mul, PowerSeries.coeff_apostolGenocchiPoly, mul_left_comm,
    mul_inv_cancel_left₀ hn_ne, map_sum, Finset.mul_sum] at hc
  have hrhs : (∑ v ∈ Bernoulli.multiIndexBox (m - 1) l,
      (n.factorial : K) * PowerSeries.coeff n
        (PowerSeries.C (Bernoulli.genMultinomial (l : K) v *
            (-lam) ^ Bernoulli.multiIndexWeight v) *
          PowerSeries.rescale (m : K)
            (PowerSeries.apostolGenocchiPoly l (lam ^ m)
              (x + (Bernoulli.multiIndexWeight v : K) / (m : K))))) =
      (m : K) ^ n * ∑ v ∈ Bernoulli.multiIndexBox (m - 1) l,
        Bernoulli.genMultinomial (l : K) v * (-lam) ^ Bernoulli.multiIndexWeight v *
          Polynomial.aeval (x + (Bernoulli.multiIndexWeight v : K) / (m : K))
            (Polynomial.apostolGenocchi l (lam ^ m) n) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun v _ ↦ ?_
    rw [PowerSeries.coeff_C_mul, PowerSeries.coeff_rescale, PowerSeries.coeff_apostolGenocchiPoly]
    field_simp [hn_ne]
  rw [hrhs] at hc
  rw [zpow_sub₀ hmK, zpow_natCast, zpow_natCast, div_mul_eq_mul_div,
    eq_div_iff (pow_ne_zero l hmK), mul_comm _ ((m : K) ^ l), hc]

/-- Infinite-sum (`tsum`) form of `Polynomial.aeval_apostolGenocchi_mul_of_odd`. -/
theorem Polynomial.aeval_apostolGenocchi_mul_of_odd_tsum {K : Type*} [Field K] [CharZero K]
    [TopologicalSpace K] {m : ℕ} (hm : Odd m) (n l : ℕ) (x lam : K) :
    Polynomial.aeval ((m : K) * x) (Polynomial.apostolGenocchi l lam n) =
      (m : K) ^ ((n : ℤ) - (l : ℤ)) *
        ∑' v : Fin (m - 1) → ℕ,
          Bernoulli.genMultinomial (l : K) v * (-lam) ^ Bernoulli.multiIndexWeight v *
            Polynomial.aeval (x + (Bernoulli.multiIndexWeight v : K) / (m : K))
              (Polynomial.apostolGenocchi l (lam ^ m) n) := by
  rw [Polynomial.aeval_apostolGenocchi_mul_of_odd hm n l x lam,
    tsum_eq_sum (s := Bernoulli.multiIndexBox (m - 1) l)]
  intro v hv
  rw [Bernoulli.mem_multiIndexBox, not_le] at hv
  rw [Bernoulli.genMultinomial_natCast_eq_zero_of_lt hv, zero_mul, zero_mul]

/-- Raabe-type even multiplication formula for higher-order Apostol–Genocchi polynomials: for even
$m \ge 2$,
$G_n^{(l)}(m x; \lambda) = (-2)^l m^{n - l} \sum_{v \in \mathcal{B}_{m-1, l}} \binom{l}{v}
(-\lambda)^{r(v)} B_n^{(l)}\bigl(x + \frac{r(v)}{m}; \lambda^m\bigr)$. -/
theorem Polynomial.aeval_apostolGenocchi_mul_of_even {K : Type*} [Field K] [CharZero K] {m : ℕ}
    (hm0 : 0 < m) (hm : Even m) (n l : ℕ) (x lam : K) :
    Polynomial.aeval ((m : K) * x) (Polynomial.apostolGenocchi l lam n) =
      (-2 : K) ^ l * (m : K) ^ ((n : ℤ) - (l : ℤ)) *
        ∑ v ∈ Bernoulli.multiIndexBox (m - 1) l,
          Bernoulli.genMultinomial (l : K) v * (-lam) ^ Bernoulli.multiIndexWeight v *
            Polynomial.aeval (x + (Bernoulli.multiIndexWeight v : K) / (m : K))
              (Polynomial.higherOrderApostolBernoulli l (lam ^ m) n) := by
  have hmK : (m : K) ≠ 0 := Nat.cast_ne_zero.mpr hm0.ne'
  have hseries : (m : K) ^ l • PowerSeries.apostolGenocchiPoly l lam ((m : K) * x) =
      PowerSeries.C ((-2 : K) ^ l) * ∑ v ∈ Bernoulli.multiIndexBox (m - 1) l,
        PowerSeries.C (Bernoulli.genMultinomial (l : K) v * (-lam) ^ Bernoulli.multiIndexWeight v) *
          PowerSeries.rescale (m : K)
            (PowerSeries.higherOrderApostolBernoulliPoly l (lam ^ m)
              (x + (Bernoulli.multiIndexWeight v : K) / (m : K))) := by
    have hsmul : (m : K) ^ l • PowerSeries.apostolGenocchiKernel lam ^ l =
        ((m : K) • PowerSeries.apostolGenocchiKernel lam) ^ l := by
      simp [Algebra.smul_def, mul_pow]
    rw [PowerSeries.apostolGenocchiPoly_def, ← smul_mul_assoc,
      hsmul, PowerSeries.mul_apostolGenocchiKernel_of_even hm lam, mul_pow, mul_pow, ← map_pow,
      ← map_pow, geom_sum_pow_eq_sum_multiIndexBox hm0 l lam,
      mul_assoc (PowerSeries.C ((-2 : K) ^ l)), mul_assoc (PowerSeries.C ((-2 : K) ^ l))]
    congr 1
    rw [mul_assoc, Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun v _ ↦ ?_
    rw [PowerSeries.higherOrderApostolBernoulliPoly_def, map_mul (PowerSeries.rescale (m : K)),
      ← rescale_exp_mul_rescale_mul_eq hmK]
    ring
  have hc := congrArg (fun f ↦ (n.factorial : K) * PowerSeries.coeff n f) hseries
  have hn_ne : (n.factorial : K) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  rw [map_smul, smul_eq_mul, PowerSeries.coeff_apostolGenocchiPoly, mul_left_comm,
    mul_inv_cancel_left₀ hn_ne, PowerSeries.coeff_C_mul, map_sum, mul_left_comm,
    Finset.mul_sum] at hc
  have hrhs : (∑ v ∈ Bernoulli.multiIndexBox (m - 1) l,
      (n.factorial : K) * PowerSeries.coeff n
        (PowerSeries.C (Bernoulli.genMultinomial (l : K) v *
            (-lam) ^ Bernoulli.multiIndexWeight v) *
          PowerSeries.rescale (m : K)
            (PowerSeries.higherOrderApostolBernoulliPoly l (lam ^ m)
              (x + (Bernoulli.multiIndexWeight v : K) / (m : K))))) =
      (m : K) ^ n * ∑ v ∈ Bernoulli.multiIndexBox (m - 1) l,
        Bernoulli.genMultinomial (l : K) v * (-lam) ^ Bernoulli.multiIndexWeight v *
          Polynomial.aeval (x + (Bernoulli.multiIndexWeight v : K) / (m : K))
            (Polynomial.higherOrderApostolBernoulli l (lam ^ m) n) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun v _ ↦ ?_
    rw [PowerSeries.coeff_C_mul, PowerSeries.coeff_rescale,
      PowerSeries.coeff_higherOrderApostolBernoulliPoly]
    field_simp [hn_ne]
  rw [hrhs] at hc
  have hml_ne : (m : K) ^ l ≠ 0 := pow_ne_zero l hmK
  apply mul_left_cancel₀ hml_ne
  rw [hc, zpow_sub₀ hmK, zpow_natCast, zpow_natCast]
  field_simp [hml_ne]

/-- Infinite-sum (`tsum`) form of `Polynomial.aeval_apostolGenocchi_mul_of_even`. -/
theorem Polynomial.aeval_apostolGenocchi_mul_of_even_tsum {K : Type*} [Field K] [CharZero K]
    [TopologicalSpace K] {m : ℕ} (hm0 : 0 < m) (hm : Even m) (n l : ℕ) (x lam : K) :
    Polynomial.aeval ((m : K) * x) (Polynomial.apostolGenocchi l lam n) =
      (-2 : K) ^ l * (m : K) ^ ((n : ℤ) - (l : ℤ)) *
        ∑' v : Fin (m - 1) → ℕ,
          Bernoulli.genMultinomial (l : K) v * (-lam) ^ Bernoulli.multiIndexWeight v *
            Polynomial.aeval (x + (Bernoulli.multiIndexWeight v : K) / (m : K))
              (Polynomial.higherOrderApostolBernoulli l (lam ^ m) n) := by
  rw [Polynomial.aeval_apostolGenocchi_mul_of_even hm0 hm n l x lam,
    tsum_eq_sum (s := Bernoulli.multiIndexBox (m - 1) l)]
  intro v hv
  rw [Bernoulli.mem_multiIndexBox, not_le] at hv
  rw [Bernoulli.genMultinomial_natCast_eq_zero_of_lt hv, zero_mul, zero_mul]

end MultiplicationTheorems
