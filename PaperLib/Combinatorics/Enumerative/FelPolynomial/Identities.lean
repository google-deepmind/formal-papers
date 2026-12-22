module

public import PaperLib.Combinatorics.AlternatingPerm.Basic
public import PaperLib.Combinatorics.Enumerative.FelPolynomial.Basic
public import PaperLib.NumberTheory.BernoulliPolynomial.HyperbolicGenerating
public import Mathlib.RingTheory.PowerSeries.WellKnown

import Mathlib.RingTheory.PowerSeries.Inverse
import TauCeti.RingTheory.PowerSeries.Exp.Basic
import TauCeti.RingTheory.PowerSeries.Exp.CongruencePart
import TauCeti.RingTheory.PowerSeries.Exp.Derivative
import TauCeti.RingTheory.PowerSeries.Exp.Eval
import TauCeti.RingTheory.PowerSeries.Exp.HasseDeriv
import TauCeti.RingTheory.PowerSeries.Exp.Padic.Basic
import TauCeti.RingTheory.PowerSeries.Exp.Padic.Eval
import TauCeti.RingTheory.PowerSeries.Exp.Padic.Frobenius
import TauCeti.RingTheory.PowerSeries.Exp.Padic.Integrality
import TauCeti.RingTheory.PowerSeries.Exp.Padic.Interpolation
import TauCeti.RingTheory.PowerSeries.Exp.Padic.Polynomial
import TauCeti.RingTheory.PowerSeries.Exp.Padic.Subst
import TauCeti.RingTheory.PowerSeries.Exp.Subst
import TauCeti.RingTheory.PowerSeries.Exp.Transcendental
import TauCeti.RingTheory.PowerSeries.Exp.Trunc
import TauCeti.RingTheory.PowerSeries.Exp.Ultra.Coefficient
import TauCeti.RingTheory.PowerSeries.Rescale
import TauCeti.RingTheory.PowerSeries.Substitution

/-!
# Structural Identities for Fel Polynomials: Bernoulli Umbra, Euler Zigzag, and Recurrence

This module establishes foundational symmetry, support, recurrence, and structural identities
connecting the finite-tuple and universal Fel polynomials $T_n(\sigma)$ to zero-padding
invariance, Sylvester waves for restricted partitions, and André's Euler zigzag numbers (the
Ramanujan $q$-series and Eisenstein polynomial avatar identities live in the sibling module
`PaperLib.Combinatorics.Enumerative.FelPolynomial.RamanujanSeries`):

1. **Sylvester-Wave Bernoulli Umbra Sign-Flip Duality**: for any finite tuple $x : \iota \to R$
   over a commutative $\mathbb{Q}$-algebra $R$, $\exp\bigl((\sum_i x_i) X\bigr) \prod_i
   \mathcal{B}(x_i X)$ coincides with `PaperLib.PowerSeries.felSeries
   (PaperLib.FelPolynomial.signFlipSeq fun k ↦ ∑ i, x i ^ k)`, and its $n$-th umbral coefficient
   equals `PaperLib.FelPolynomial.eval n (PaperLib.FelPolynomial.signFlipSeq fun k ↦ ∑ i, x i ^ k)`.
2. **André's Recurrence, $\sec X + \tan X$, and Odd-Index Zigzag Recursion**: peak decomposition
   of alternating permutations yields André's recurrence $2 A_{n+1} = \sum_{k=0}^n \binom{n}{k}
   A_k A_{n-k}$, $(1 + \sin X) (\cos X)^{-1} = \sum_{k \ge 0} A_k X^k / k!$, the hyperbolic
   tangent expansion $\tanh X = \sum_{j \ge 0} (-1)^j A_{2j+1} X^{2j+1} / (2j+1)!$ with the
   Bernoulli formula for $A_{2j+1}$, and the odd-index Fel recursion $T_{2n+1}(\sigma) =
   \sum_{j=0}^n (-1)^j A_{2j+1} \binom{2n+1}{2j+1} T_1(\sigma)^{2j+1} T_{2n-2j}(\sigma)$.
3. **Tuple Zero-Insertion, Singleton Formula, Even-Variable Support, and Recurrence**: padding a
   finite tuple with zeros leaves `PaperLib.PowerSeries.felGenSeries` and
   `PaperLib.FelPolynomial.tupleEval` unchanged; singleton tuples give $T_n(x_1) = x_1^n / (n + 1)$;
   `PaperLib.FelPolynomial.universal n` depends only on $\sigma_1$ and even $\sigma_{2m}$ with
   $2m \le n$; and $T_{n+1}(\sigma)$ satisfies the logarithmic-derivative recurrence over
   `Finset.Icc 1 ((n + 1) / 2)`.

## Main definitions

* `PaperLib.FelPolynomial.signFlipSeq`: the sign-flip sequence fixing indices `0` and `1` and
  negating indices `k ≥ 2`.
* `PaperLib.PowerSeries.sylvesterWaveSeries`: the Bernoulli umbral generating series
  `exp ((∑ i, x i) * X) * ∏ i, bernoulliPowerSeries (x i * X)`.
* `PaperLib.FelPolynomial.bernoulliUmbraWave`: the $n$-th Bernoulli umbral wave polynomial
  `n! * [Xⁿ] sylvesterWaveSeries x`.
* `PaperLib.PowerSeries.eulerZigzagSeries`: the exponential generating series
  `∑ A_k X^k / k! = sec X + tan X`.
* `PaperLib.PowerSeries.tanh`: the formal hyperbolic tangent series `-rescaledBernoulli R`.

## Main results

* `PaperLib.FelPolynomial.bernoulliUmbraWave_eq_sum`,
  `PaperLib.PowerSeries.sylvesterWaveSeries_eq_felSeries`,
  `PaperLib.FelPolynomial.bernoulliUmbraWave_eq_eval_signFlipSeq`,
  `PaperLib.FelPolynomial.bernoulliUmbraWave_eq_aeval_universal`: Sylvester-wave Bernoulli umbra
  sign-flip duality.
* `PaperLib.Nat.two_mul_eulerZigzag_succ`, `PaperLib.Nat.eulerZigzag_pos`,
  `PaperLib.PowerSeries.two_mul_derivative_eulerZigzagSeries`,
  `PaperLib.PowerSeries.cos_mul_eulerZigzagSeries`,
  `PaperLib.PowerSeries.one_add_sin_mul_inv_cos_eq_eulerZigzagSeries`: André's recurrence and
  secant-plus-tangent generating function.
* `PaperLib.PowerSeries.cosh_mul_tanh`, `PaperLib.PowerSeries.tanh_eq_mk_eulerZigzag`,
  `PaperLib.Nat.eulerZigzag_two_mul_add_one_eq_bernoulli`,
  `PaperLib.FelPolynomial.eval_two_mul_add_one`,
  `PaperLib.FelPolynomial.universal_two_mul_add_one`,
  `PaperLib.FelPolynomial.eval_two_mul_add_one_of_isUnit`,
  `PaperLib.FelPolynomial.eval_two_mul_add_one_div`: hyperbolic tangent expansion, Bernoulli formula
  for odd Euler zigzag numbers, and odd-index Fel recursion.
* `PaperLib.PowerSeries.felGenSeries_option_none_zero`,
  `PaperLib.PowerSeries.felGenSeries_sum_zero`, `PaperLib.PowerSeries.felGenSeries_unique`,
  `PaperLib.FelPolynomial.tupleEval_option_none_zero`, `PaperLib.FelPolynomial.tupleEval_sum_zero`,
  `PaperLib.FelPolynomial.tupleEval_unique`, `PaperLib.FelPolynomial.eval_succ_eq_add_sum_Icc`,
  `PaperLib.FelPolynomial.universal_succ_eq_add_sum_Icc`,
  `PaperLib.FelPolynomial.mem_vars_universal`: zero-padding invariance, singleton formula,
  logarithmic-derivative recurrence, and even-variable support.

## References

* B. Y. Rubinstein and L. G. Fel, *Restricted partition functions as Bernoulli and Eulerian
  polynomials of higher order*, The Ramanujan Journal **11** (2006), 331–347,
  `doi:10.1007/s11139-006-8479-5`.
* M. Beck, I. M. Gessel, and T. Komatsu, *The polynomial part of a restricted partition function
  related to the Frobenius problem*, The Electronic Journal of Combinatorics **8** (2001), N7,
  `doi:10.37236/1592`.
* L. Comtet, *Advanced Combinatorics*, D. Reidel Publishing Company, Dordrecht, 1974,
  `doi:10.1007/978-94-010-2196-8`.
* G. E. Andrews, *The Theory of Partitions*, Cambridge University Press, 1984,
  `doi:10.1017/cbo9780511608650`.
* I. G. Macdonald, *Symmetric Functions and Hall Polynomials*, 2nd ed., Oxford University Press,
  Oxford, 1995, `doi:10.1093/oso/9780198534891.001.0001`.
* Ann du Crest de Villeneuve, *From the Adler--Moser polynomials to the polynomial tau functions
  of KdV*, arXiv:1709.05632 (2017) (source licensed under CC0 1.0).
-/

public section

open scoped Nat PowerSeries

/-! ### Part 1: Sylvester-Wave Bernoulli Umbra Sign-Flip Duality -/

namespace PaperLib.FelPolynomial

section SignFlipSeq

/-- The **sign-flip sequence** negating all entries of index `k ≥ 2` while fixing indices `0` and
`1`: `signFlipSeq σ k = σ k` for `k ≤ 1` and `-σ k` for `2 ≤ k`. -/
def signFlipSeq {R : Type*} [Neg R] (σ : ℕ → R) (k : ℕ) : R :=
  if k ≤ 1 then σ k else -σ k

/-- Definitional expansion of `PaperLib.FelPolynomial.signFlipSeq`. -/
theorem signFlipSeq_def {R : Type*} [Neg R] (σ : ℕ → R) (k : ℕ) :
    signFlipSeq σ k = if k ≤ 1 then σ k else -σ k := by rw [signFlipSeq]

@[simp, grind =]
theorem signFlipSeq_zero {R : Type*} [Neg R] (σ : ℕ → R) : signFlipSeq σ 0 = σ 0 := by
  simp [signFlipSeq_def]

@[simp, grind =]
theorem signFlipSeq_one {R : Type*} [Neg R] (σ : ℕ → R) : signFlipSeq σ 1 = σ 1 := by
  simp [signFlipSeq_def]

@[simp, grind =]
theorem signFlipSeq_of_two_le {R : Type*} [Neg R] (σ : ℕ → R) {k : ℕ} (hk : 2 ≤ k) :
    signFlipSeq σ k = -σ k := by
  rw [signFlipSeq_def, ite_eq_right (by omega)]

@[simp]
theorem signFlipSeq_signFlipSeq {R : Type*} [InvolutiveNeg R] (σ : ℕ → R) :
    signFlipSeq (signFlipSeq σ) = σ := by
  ext k; by_cases hk : k ≤ 1 <;> simp [signFlipSeq_def, hk]

/-- Ring homomorphisms commute with `PaperLib.FelPolynomial.signFlipSeq`. -/
theorem comp_signFlipSeq {R S : Type*} [Ring R] [Ring S] (f : R →+* S) (σ : ℕ → R) :
    f ∘ signFlipSeq σ = signFlipSeq (f ∘ σ) := by
  ext k; by_cases hk : k ≤ 1 <;> simp [signFlipSeq_def, hk]

end SignFlipSeq

end PaperLib.FelPolynomial

namespace PaperLib.PowerSeries

open _root_.PowerSeries

section SylvesterWave

variable {R : Type*} [CommRing R] [Algebra ℚ R]

/-- The **Sylvester-wave Bernoulli umbral generating series**
`exp ((∑ i, x i) * X) * ∏ i, bernoulliPowerSeries (x i * X)` over a commutative `ℚ`-algebra `R`.
-/
noncomputable def sylvesterWaveSeries {ι : Type*} [Fintype ι] (x : ι → R) : R⟦X⟧ :=
  rescale (∑ i, x i) (exp R) * ∏ i, rescale (x i) (bernoulliPowerSeries R)

/-- Definitional expansion of `PaperLib.PowerSeries.sylvesterWaveSeries`. -/
theorem sylvesterWaveSeries_def {ι : Type*} [Fintype ι] (x : ι → R) :
    sylvesterWaveSeries x =
      rescale (∑ i, x i) (exp R) * ∏ i, rescale (x i) (bernoulliPowerSeries R) := by
  rw [sylvesterWaveSeries]

private theorem constantCoeff_rescale_bernoulliPowerSeries (c : R) :
    constantCoeff (rescale c (bernoulliPowerSeries R)) = 1 := by
  rw [constantCoeff_rescale, ← coeff_zero_eq_constantCoeff_apply]; simp [bernoulliPowerSeries]

@[simp, grind =]
theorem constantCoeff_sylvesterWaveSeries {ι : Type*} [Fintype ι] (x : ι → R) :
    constantCoeff (sylvesterWaveSeries x) = 1 := by
  rw [sylvesterWaveSeries_def, map_mul, constantCoeff_rescale, constantCoeff_exp, one_mul,
    map_prod]
  exact Finset.prod_eq_one fun i _ ↦ constantCoeff_rescale_bernoulliPowerSeries (x i)

@[simp]
theorem map_sylvesterWaveSeries {S : Type*} [CommRing S] [Algebra ℚ S] (f : R →+* S)
    {ι : Type*} [Fintype ι] (x : ι → R) :
    map f (sylvesterWaveSeries x) = sylvesterWaveSeries (f ∘ x) := by
  rw [sylvesterWaveSeries_def, sylvesterWaveSeries_def, map_mul, map_prod, ← rescale_map,
    map_exp, map_sum]
  congr 1
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  rw [← rescale_map]; congr 1; ext n; simp [bernoulliPowerSeries, RingHom.map_rat_algebraMap]

/-- Permutation invariance of `PaperLib.PowerSeries.sylvesterWaveSeries`. -/
theorem sylvesterWaveSeries_comp_equiv {ι ι' : Type*} [Fintype ι] [Fintype ι'] (e : ι' ≃ ι)
    (x : ι → R) :
    sylvesterWaveSeries (x ∘ e) = sylvesterWaveSeries x := by
  simp only [sylvesterWaveSeries_def, Function.comp_apply, Equiv.sum_comp e x,
    Equiv.prod_comp e (fun i ↦ rescale (x i) (bernoulliPowerSeries R))]

private theorem logOf_rescale_exp (c : R) : logOf (rescale c (exp R)) = C c * X := by
  let s : ℕ → R := fun n ↦ if n = 1 then c else 0
  have hmk : (mk fun n ↦ (n : ℚ)⁻¹ • s n) = C c * X := by ext (_ | _ | n) <;> simp [s]
  rw [← hmk, logOf_eq_mk_iff (by simp)]
  have hmk1 : (mk fun n ↦ s (n + 1)) = C c := by ext (_ | n) <;> simp [s]
  rw [hmk1, derivative_rescale, derivative_exp]

private theorem logOf_rescale_bernoulliPowerSeries (c : R) :
    logOf (rescale c (bernoulliPowerSeries R)) = -logOf (rescale c (dividedExp R)) := by
  have hmul : rescale c (bernoulliPowerSeries R) * rescale c (dividedExp R) = 1 := by
    rw [← map_mul, bernoulliPowerSeries_mul_dividedExp, map_one]
  have hlog := congrArg logOf hmul
  rw [logOf_mul (constantCoeff_rescale_bernoulliPowerSeries c) (by simp), logOf_one] at hlog
  linear_combination hlog

/-- **Sylvester-wave generating-series sign-flip duality**: the Bernoulli umbral generating series
`sylvesterWaveSeries x` coincides with
`felSeries (PaperLib.FelPolynomial.signFlipSeq fun k ↦ ∑ i, x i ^ k)`. -/
theorem sylvesterWaveSeries_eq_felSeries {ι : Type*} [Fintype ι] (x : ι → R) :
    sylvesterWaveSeries x = felSeries (FelPolynomial.signFlipSeq fun k ↦ ∑ i, x i ^ k) := by
  rw [← logOf_inj (constantCoeff_sylvesterWaveSeries x) (constantCoeff_felSeries _),
    logOf_felSeries, sylvesterWaveSeries_def]
  have hprod_cc : ∀ s : Finset ι,
      constantCoeff (∏ i ∈ s, rescale (x i) (bernoulliPowerSeries R)) = 1 := fun s ↦ by
    rw [map_prod]
    exact Finset.prod_eq_one fun i _ ↦ constantCoeff_rescale_bernoulliPowerSeries (x i)
  have hlog_prod : logOf (∏ i : ι, rescale (x i) (bernoulliPowerSeries R)) =
      ∑ i : ι, logOf (rescale (x i) (bernoulliPowerSeries R)) := by
    classical
    induction (Finset.univ : Finset ι) using Finset.induction_on with
    | empty => simp
    | @insert a s ha ih =>
      rw [Finset.prod_insert ha, Finset.sum_insert ha,
        logOf_mul (constantCoeff_rescale_bernoulliPowerSeries _) (hprod_cc s), ih]
  rw [logOf_mul (by simp) (hprod_cc Finset.univ), logOf_rescale_exp, hlog_prod]
  simp_rw [logOf_rescale_bernoulliPowerSeries, Finset.sum_neg_distrib]
  ext k
  rcases k with _ | _ | k
  · simp [logOf_rescale_dividedExp]
  · rw [map_add, coeff_C_mul, coeff_X, ite_eq_left rfl, mul_one, map_neg, map_sum,
      coeff_felLogSeries, ite_eq_right (by omega), FelPolynomial.signFlipSeq_one]
    simp only [logOf_rescale_dividedExp, coeff_mk, zero_add, one_ne_zero, ↓reduceIte, pow_one,
      bernoulli'_one, Nat.cast_one, Nat.factorial_one, mul_one, div_one]
    rw [← Finset.sum_mul]
    have hhalf : (1 : R) - algebraMap ℚ R 2⁻¹ = algebraMap ℚ R 2⁻¹ := by
      simpa using (show algebraMap ℚ R (1 - 2⁻¹) = algebraMap ℚ R 2⁻¹ by norm_num)
    linear_combination (∑ i : ι, x i) * hhalf
  · rw [map_add, coeff_C_mul, coeff_X, ite_eq_right (by omega), mul_zero, zero_add, map_neg,
      map_sum, coeff_felLogSeries, ite_eq_right (by omega),
      FelPolynomial.signFlipSeq_of_two_le _ (by omega : 2 ≤ k + 2)]
    simp_rw [logOf_rescale_dividedExp, coeff_mk, ite_eq_right (by omega : k + 2 ≠ 0)]
    rw [← Finset.sum_mul]; ring

end SylvesterWave

end PaperLib.PowerSeries

namespace PaperLib.FelPolynomial

section BernoulliUmbraWave

variable {R : Type*} [CommRing R] [Algebra ℚ R]

/-- The **Bernoulli umbral wave polynomial** `f_n(x) = n! · [Xⁿ] sylvesterWaveSeries x` over a
commutative `ℚ`-algebra `R`. -/
noncomputable def bernoulliUmbraWave {ι : Type*} [Fintype ι] (n : ℕ) (x : ι → R) : R :=
  algebraMap ℚ R (n ! : ℚ) * _root_.PowerSeries.coeff n (PowerSeries.sylvesterWaveSeries x)

/-- Definitional expansion of `PaperLib.FelPolynomial.bernoulliUmbraWave`. -/
theorem bernoulliUmbraWave_def {ι : Type*} [Fintype ι] (n : ℕ) (x : ι → R) :
    bernoulliUmbraWave n x =
      algebraMap ℚ R (n ! : ℚ) *
        _root_.PowerSeries.coeff n (PowerSeries.sylvesterWaveSeries x) := by
  rw [bernoulliUmbraWave]

@[simp, grind =]
theorem bernoulliUmbraWave_zero {ι : Type*} [Fintype ι] (x : ι → R) :
    bernoulliUmbraWave 0 x = 1 := by
  rw [bernoulliUmbraWave_def, _root_.PowerSeries.coeff_zero_eq_constantCoeff,
    PowerSeries.constantCoeff_sylvesterWaveSeries]; simp

/-- Explicit multinomial umbral expansion of `PaperLib.FelPolynomial.bernoulliUmbraWave`:
`f_n(x) = ∑_{k₀ + ∑_i k_i = n} (n! / (k₀! ∏_i k_i!)) (∑_i x_i)^k₀ ∏_i B_{k_i} x_i^{k_i}`. -/
theorem bernoulliUmbraWave_eq_sum {ι : Type*} [Fintype ι] [DecidableEq ι] (n : ℕ) (x : ι → R) :
    bernoulliUmbraWave n x =
      ∑ k ∈ (Fintype.piFinset fun _ : Option ι ↦ Finset.range (n + 1)).filter
          (fun k ↦ ∑ o : Option ι, k o = n),
        algebraMap ℚ R ((n ! : ℚ) / ∏ o : Option ι, ((k o)! : ℚ)) *
          (∑ i : ι, x i) ^ k none *
          ∏ i : ι, algebraMap ℚ R (bernoulli (k (some i))) * x i ^ k (some i) := by
  let g : Option ι → R⟦X⟧ := fun o ↦
    match o with
    | none => _root_.PowerSeries.rescale (∑ i, x i) (_root_.PowerSeries.exp R)
    | some i => _root_.PowerSeries.rescale (x i) (bernoulliPowerSeries R)
  have hprod : PowerSeries.sylvesterWaveSeries x = ∏ o : Option ι, g o := by
    rw [PowerSeries.sylvesterWaveSeries_def, Fintype.prod_option]
  rw [bernoulliUmbraWave_def, hprod, _root_.PowerSeries.coeff_prod, Finset.mul_sum]
  refine Finset.sum_nbij' (fun l : Option ι →₀ ℕ ↦ (l : Option ι → ℕ))
    (fun k : Option ι → ℕ ↦ Finsupp.equivFunOnFinite.symm k) ?_ ?_ ?_ ?_ ?_
  · intro l hl
    rw [Finset.mem_finsuppAntidiag] at hl
    have hsum : ∑ o' : Option ι, l o' = n := hl.1
    rw [Finset.mem_filter, Fintype.mem_piFinset]
    refine ⟨fun o ↦ Finset.mem_range.mpr ?_, hsum⟩
    have hle : l o ≤ ∑ o' : Option ι, l o' :=
      Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ o)
    omega
  · intro k hk
    rw [Finset.mem_filter] at hk
    rw [Finset.mem_finsuppAntidiag]
    exact ⟨hk.2, fun _ _ ↦ Finset.mem_univ _⟩
  · intro l _; exact Finsupp.equivFunOnFinite.symm_apply_apply l
  · intro k _; exact Finsupp.equivFunOnFinite.apply_symm_apply k
  · intro l _
    rw [Fintype.prod_option, Fintype.prod_option]
    have hg0 : _root_.PowerSeries.coeff (l none) (g none) =
        (∑ i, x i) ^ l none * algebraMap ℚ R (1 / ((l none)! : ℚ)) := by
      simp [g, _root_.PowerSeries.coeff_rescale]
    have hgi : ∀ i : ι, _root_.PowerSeries.coeff (l (some i)) (g (some i)) =
        algebraMap ℚ R (1 / ((l (some i))! : ℚ)) *
          (algebraMap ℚ R (bernoulli (l (some i))) * x i ^ l (some i)) := fun i ↦ by
      simp only [g, _root_.PowerSeries.coeff_rescale, bernoulliPowerSeries,
        _root_.PowerSeries.coeff_mk]
      rw [← mul_assoc, ← map_mul, one_div_mul_eq_div, mul_comm]
    rw [hg0, Finset.prod_congr rfl (fun i _ ↦ hgi i), Finset.prod_mul_distrib]
    have hinv : algebraMap ℚ R ((n ! : ℚ) / (((l none)! : ℚ) *
        ∏ i : ι, ((l (some i))! : ℚ))) =
        algebraMap ℚ R (n ! : ℚ) * (algebraMap ℚ R (1 / ((l none)! : ℚ)) *
          ∏ i : ι, algebraMap ℚ R (1 / ((l (some i))! : ℚ))) := by
      rw [← map_prod, ← map_mul, ← map_mul]; congr 1
      rw [Finset.prod_div_distrib, Finset.prod_const_one]; ring
    rw [hinv]; ring

/-- **Sylvester-Wave Bernoulli Umbra Sign-Flip Duality**: for every `n : ℕ` and finite tuple
`x : ι → R`, `bernoulliUmbraWave n x` equals `eval n (signFlipSeq fun k ↦ ∑ i, x i ^ k)`. -/
theorem bernoulliUmbraWave_eq_eval_signFlipSeq {ι : Type*} [Fintype ι] (n : ℕ) (x : ι → R) :
    bernoulliUmbraWave n x = eval n (signFlipSeq fun k ↦ ∑ i, x i ^ k) := by
  rw [bernoulliUmbraWave_def, PowerSeries.sylvesterWaveSeries_eq_felSeries,
    eval_eq_factorial_mul_coeff]

/-- Universal polynomial form of Sylvester-wave Bernoulli umbra sign-flip duality:
`bernoulliUmbraWave n x` is the evaluation at the power sums `k ↦ ∑ i, x i ^ k` of the
sign-flipped universal Fel polynomial `aeval (signFlipSeq X) (universal n)`. -/
theorem bernoulliUmbraWave_eq_aeval_universal {ι : Type*} [Fintype ι] (n : ℕ) (x : ι → R) :
    bernoulliUmbraWave n x =
      MvPolynomial.aeval (fun k ↦ ∑ i, x i ^ k)
        (MvPolynomial.aeval (signFlipSeq (MvPolynomial.X : ℕ → MvPolynomial ℕ ℚ))
          (universal n)) := by
  rw [bernoulliUmbraWave_eq_eval_signFlipSeq, eval_def, ← AlgHom.comp_apply]
  refine DFunLike.congr_fun ?_ (universal n)
  apply MvPolynomial.algHom_ext; intro k
  by_cases hk : k ≤ 1 <;> simp [signFlipSeq_def, hk]

end BernoulliUmbraWave

end PaperLib.FelPolynomial

/-! ### Part 2: André's Recurrence, `sec + tan`, and Odd-Index Zigzag Recursion -/

namespace PaperLib.Equiv.Perm

open _root_.Equiv (Perm)
open _root_.Equiv.Perm

section AndreRecurrence

private noncomputable def insertMaxAt {k l : ℕ} (τ : Perm (Fin (k + l))) :
    Perm (Fin (k + l + 1)) :=
  _root_.Equiv.ofBijective
    (fun i : Fin (k + l + 1) ↦
      if h1 : i.val < k then (τ ⟨i.val, by omega⟩).castSucc
      else if h2 : i.val = k then Fin.last (k + l)
      else (τ ⟨i.val - 1, by omega⟩).castSucc) <| by
    rw [Nat.bijective_iff_injective_and_card]
    refine ⟨fun i j hij ↦ ?_, rfl⟩
    dsimp only at hij
    split_ifs at hij with hi1 hj1 hj2 hj1' hj2' hi2 hj1'' hj2''
    · have h := congrArg Fin.val (τ.injective (Fin.castSucc_injective _ hij))
      exact Fin.ext h
    · exact absurd hij (Fin.castSucc_ne_last _)
    · have h := congrArg Fin.val (τ.injective (Fin.castSucc_injective _ hij))
      dsimp only at h; omega
    · exact absurd hij.symm (Fin.castSucc_ne_last _)
    · exact Fin.ext (by omega)
    · exact absurd hij.symm (Fin.castSucc_ne_last _)
    · have h := congrArg Fin.val (τ.injective (Fin.castSucc_injective _ hij))
      dsimp only at h; omega
    · exact absurd hij (Fin.castSucc_ne_last _)
    · have h := congrArg Fin.val (τ.injective (Fin.castSucc_injective _ hij))
      dsimp only at h; exact Fin.ext (by omega)

private lemma insertMaxAt_lt {k l : ℕ} (τ : Perm (Fin (k + l))) {i : ℕ} (hi : i < k) :
    insertMaxAt τ ⟨i, by omega⟩ = (τ ⟨i, by omega⟩).castSucc := by
  change (if h1 : i < k then (τ ⟨i, by omega⟩).castSucc else _) = _; simp [hi]

private lemma insertMaxAt_eq {k l : ℕ} (τ : Perm (Fin (k + l))) :
    insertMaxAt τ ⟨k, by omega⟩ = Fin.last (k + l) := by
  change (if h1 : k < k then _ else if h2 : k = k then Fin.last (k + l) else _) = _; simp

private lemma insertMaxAt_gt {k l : ℕ} (τ : Perm (Fin (k + l))) {i : ℕ} (hi1 : k < i)
    (hi2 : i < k + l + 1) :
    insertMaxAt τ ⟨i, hi2⟩ = (τ ⟨i - 1, by omega⟩).castSucc := by
  change (if h1 : i < k then _ else if h2 : i = k then _ else (τ ⟨i - 1, by omega⟩).castSucc) = _
  have h1 : ¬ i < k := by omega
  have h2 : i ≠ k := by omega
  simp [h1, h2]

private lemma insertMaxAt_injective {k l : ℕ} : Function.Injective (@insertMaxAt k l) := by
  intro τ₁ τ₂ h; ext i
  by_cases hi : i.val < k
  · have h1 := congrArg (fun σ : Perm (Fin (k + l + 1)) ↦ σ ⟨i.val, by omega⟩) h
    rw [insertMaxAt_lt _ hi, insertMaxAt_lt _ hi] at h1
    exact congrArg Fin.val (Fin.castSucc_injective _ h1)
  · have h1 := congrArg (fun σ : Perm (Fin (k + l + 1)) ↦ σ ⟨i.val + 1, by omega⟩) h
    rw [insertMaxAt_gt _ (by omega) (by omega), insertMaxAt_gt _ (by omega) (by omega)] at h1
    simpa using congrArg Fin.val (Fin.castSucc_injective _ h1)

private lemma exists_insertMaxAt {k l : ℕ} (σ : Perm (Fin (k + l + 1)))
    (hlast : (σ.symm (Fin.last (k + l))).val = k) :
    ∃ τ : Perm (Fin (k + l)), insertMaxAt τ = σ := by
  have hσk : σ ⟨k, by omega⟩ = Fin.last (k + l) := by
    have : (⟨k, by omega⟩ : Fin (k + l + 1)) = σ.symm (Fin.last (k + l)) := Fin.ext hlast.symm
    rw [this, _root_.Equiv.apply_symm_apply]
  let idx : Fin (k + l) → Fin (k + l + 1) :=
    fun i ↦ if i.val < k then ⟨i.val, by omega⟩ else ⟨i.val + 1, by omega⟩
  have hlt : ∀ i : Fin (k + l), (σ (idx i)).val < k + l := fun i ↦ by
    have hne : idx i ≠ ⟨k, by omega⟩ := by
      dsimp only [idx]; split_ifs <;> intro heq <;>
        have hv := congrArg Fin.val heq <;> dsimp only at hv <;> omega
    have hne' : σ (idx i) ≠ Fin.last (k + l) := fun heq ↦ hne (σ.injective (heq.trans hσk.symm))
    have hval : (σ (idx i)).val ≠ k + l := fun hv ↦ hne' (Fin.ext hv)
    have hle := (σ (idx i)).isLt; omega
  let f : Fin (k + l) → Fin (k + l) := fun i ↦ ⟨(σ (idx i)).val, hlt i⟩
  have hbij : Function.Bijective f := by
    rw [Nat.bijective_iff_injective_and_card]
    refine ⟨fun i j hij ↦ ?_, rfl⟩
    have hval : (σ (idx i)).val = (σ (idx j)).val := by simpa [f] using congrArg Fin.val hij
    have hidx := congrArg Fin.val (σ.injective (Fin.ext hval))
    dsimp only [idx] at hidx
    by_cases hi : i.val < k <;> by_cases hj : j.val < k <;>
      simp only [hi, hj, ↓reduceIte] at hidx <;> exact Fin.ext (by omega)
  refine ⟨_root_.Equiv.ofBijective f hbij, ?_⟩
  ext i
  by_cases hi1 : i.val < k
  · rw [show i = ⟨i.val, by omega⟩ from rfl, insertMaxAt_lt _ hi1]; simp [f, idx, hi1]
  · by_cases hi2 : i.val = k
    · rw [show i = ⟨k, by omega⟩ from Fin.ext hi2, insertMaxAt_eq, hσk]
    · rw [show i = ⟨i.val, i.isLt⟩ from rfl, insertMaxAt_gt _ (by omega) i.isLt]
      have hnot : ¬ i.val - 1 < k := by omega
      simp only [_root_.Equiv.ofBijective_apply, Fin.val_castSucc, f, idx, hnot, ↓reduceIte]
      have hsub : (⟨i.val - 1 + 1, by omega⟩ : Fin (k + l + 1)) = i := Fin.ext (by dsimp; omega)
      rw [hsub]

private lemma isAlternating_insertMaxAt_iff {k l : ℕ} (hkl : 1 ≤ k + l)
    (τ : Perm (Fin (k + l))) :
    (insertMaxAt τ).IsAlternatingPerm ↔
      (if Even k then (τ.blockStandardize 0 k (by omega)).IsDownUp
        else (τ.blockStandardize 0 k (by omega)).IsUpDown) ∧
      (τ.blockStandardize k l le_rfl).IsUpDown := by
  have hlt_k : ∀ j (hj : j + 1 < k),
      (insertMaxAt τ ⟨j, by omega⟩ < insertMaxAt τ ⟨j + 1, by omega⟩ ↔
        τ.blockStandardize 0 k (by omega) ⟨j, by omega⟩ <
          τ.blockStandardize 0 k (by omega) ⟨j + 1, hj⟩) ∧
      (insertMaxAt τ ⟨j + 1, by omega⟩ < insertMaxAt τ ⟨j, by omega⟩ ↔
        τ.blockStandardize 0 k (by omega) ⟨j + 1, hj⟩ <
          τ.blockStandardize 0 k (by omega) ⟨j, by omega⟩) := fun j hj ↦ by
    rw [insertMaxAt_lt _ (by omega), insertMaxAt_lt _ hj, Fin.castSucc_lt_castSucc_iff,
      Fin.castSucc_lt_castSucc_iff, blockStandardize_lt_iff, blockStandardize_lt_iff]; simp
  have hgt_k : ∀ j (hj : j + 1 < l),
      (insertMaxAt τ ⟨k + 1 + j, by omega⟩ < insertMaxAt τ ⟨k + 1 + j + 1, by omega⟩ ↔
        τ.blockStandardize k l le_rfl ⟨j, by omega⟩ <
          τ.blockStandardize k l le_rfl ⟨j + 1, hj⟩) ∧
      (insertMaxAt τ ⟨k + 1 + j + 1, by omega⟩ < insertMaxAt τ ⟨k + 1 + j, by omega⟩ ↔
        τ.blockStandardize k l le_rfl ⟨j + 1, hj⟩ <
          τ.blockStandardize k l le_rfl ⟨j, by omega⟩) := fun j hj ↦ by
    rw [insertMaxAt_gt _ (by omega) (by omega), insertMaxAt_gt _ (by omega) (by omega),
      Fin.castSucc_lt_castSucc_iff, Fin.castSucc_lt_castSucc_iff, blockStandardize_lt_iff,
      blockStandardize_lt_iff]
    have h1 : (⟨k + 1 + j - 1, by omega⟩ : Fin (k + l)) = ⟨k + j, by omega⟩ :=
      Fin.ext (by dsimp; omega)
    have h2 : (⟨k + 1 + j + 1 - 1, by omega⟩ : Fin (k + l)) = ⟨k + (j + 1), by omega⟩ :=
      Fin.ext (by dsimp; omega)
    rw [h1, h2]; exact ⟨Iff.rfl, Iff.rfl⟩
  -- Unified alternating check: `b = true` means `IsUpDown`, `b = false` means `IsDownUp`.
  have hcheck : ∀ b : Bool, (b = true ↔ ¬ Even k) →
      ((∀ j (hj : j + 1 < k + l + 1),
        if (Even j ↔ b = true) then insertMaxAt τ ⟨j, by omega⟩ < insertMaxAt τ ⟨j + 1, hj⟩
        else insertMaxAt τ ⟨j + 1, hj⟩ < insertMaxAt τ ⟨j, by omega⟩) ↔
      (∀ j (hj : j + 1 < k),
        if (Even j ↔ b = true) then
          τ.blockStandardize 0 k (by omega) ⟨j, by omega⟩ <
            τ.blockStandardize 0 k (by omega) ⟨j + 1, hj⟩
        else
          τ.blockStandardize 0 k (by omega) ⟨j + 1, hj⟩ <
            τ.blockStandardize 0 k (by omega) ⟨j, by omega⟩) ∧
      (τ.blockStandardize k l le_rfl).IsUpDown) := fun b hb ↦ by
    rw [isUpDown_iff]
    constructor
    · intro h
      refine ⟨fun j hj ↦ ?_, fun j hj ↦ ?_⟩
      · have h' := h j (by omega)
        by_cases hp : Even j ↔ b = true
        · rw [ite_eq_left hp] at h' ⊢; exact (hlt_k j hj).1.mp h'
        · rw [ite_eq_right hp] at h' ⊢; exact (hlt_k j hj).2.mp h'
      · have h' := h (k + 1 + j) (by omega)
        have hpar : (Even (k + 1 + j) ↔ b = true) ↔ Even j := by
          rw [hb, Nat.even_add, Nat.even_add_one]; tauto
        by_cases he : Even j
        · rw [ite_eq_left (hpar.mpr he)] at h'; rw [ite_eq_left he]; exact (hgt_k j hj).1.mp h'
        · rw [ite_eq_right (by rwa [hpar])] at h'; rw [ite_eq_right he]; exact (hgt_k j hj).2.mp h'
    · rintro ⟨hL, hR⟩ j hj
      rcases lt_trichotomy (j + 1) k with h1 | h2 | h3
      · have hLj := hL j h1
        by_cases hp : Even j ↔ b = true
        · rw [ite_eq_left hp] at hLj ⊢; exact (hlt_k j h1).1.mpr hLj
        · rw [ite_eq_right hp] at hLj ⊢; exact (hlt_k j h1).2.mpr hLj
      · have hp : Even j ↔ b = true := by
          rw [hb, ← h2, Nat.even_add_one]; tauto
        have hfin : (⟨j + 1, hj⟩ : Fin (k + l + 1)) = ⟨k, by omega⟩ := Fin.ext (by dsimp; omega)
        rw [ite_eq_left hp, hfin, insertMaxAt_eq, insertMaxAt_lt _ (by omega)]
        exact Fin.castSucc_lt_last _
      · rcases eq_or_lt_of_le (Nat.le_of_lt_succ h3) with rfl | hjk
        · have hnot : ¬ (Even k ↔ b = true) := by rw [hb]; tauto
          rw [ite_eq_right hnot, insertMaxAt_eq, insertMaxAt_gt _ (by omega) hj]
          exact Fin.castSucc_lt_last _
        · set j' := j - (k + 1)
          have hj' : j' + 1 < l := by omega
          have hj_eq : j = k + 1 + j' := by omega
          have hRj := hR j' hj'
          have hpar : (Even j ↔ b = true) ↔ Even j' := by
            rw [hj_eq, hb, Nat.even_add, Nat.even_add_one]; tauto
          have hf1 : (⟨j, by omega⟩ : Fin (k + l + 1)) = ⟨k + 1 + j', by omega⟩ :=
            Fin.ext (by dsimp; omega)
          have hf2 : (⟨j + 1, hj⟩ : Fin (k + l + 1)) = ⟨k + 1 + j' + 1, by omega⟩ :=
            Fin.ext (by dsimp; omega)
          rw [hf1, hf2]
          by_cases he : Even j'
          · rw [ite_eq_left he] at hRj; rw [ite_eq_left (hpar.mpr he)]
            exact (hgt_k j' hj').1.mpr hRj
          · rw [ite_eq_right he] at hRj; rw [ite_eq_right (by rwa [hpar])]
            exact (hgt_k j' hj').2.mpr hRj
  by_cases hk : Even k
  · have hnot_ud : ¬ (insertMaxAt τ).IsUpDown := fun h ↦ by
      rcases eq_or_ne k 0 with rfl | hk0
      · have h0 := h 0 (by omega)
        rw [ite_eq_left Even.zero, insertMaxAt_eq, insertMaxAt_gt _ (by omega) (by omega)] at h0
        exact lt_asymm h0 (Fin.castSucc_lt_last _)
      · have hprev := h (k - 1) (by omega)
        have hnot : ¬ Even (k - 1) := by
          obtain ⟨m, hm⟩ := hk; exact Nat.not_even_iff_odd.mpr ⟨m - 1, by omega⟩
        have hf : (⟨k - 1 + 1, by omega⟩ : Fin (k + l + 1)) = ⟨k, by omega⟩ :=
          Fin.ext (by dsimp; omega)
        rw [ite_eq_right hnot, hf, insertMaxAt_eq, insertMaxAt_lt _ (by omega)] at hprev
        exact lt_asymm hprev (Fin.castSucc_lt_last _)
    rw [isAlternatingPerm_iff, ite_eq_left hk, or_iff_right hnot_ud, isDownUp_iff, isDownUp_iff]
    simpa only [Bool.false_eq_true, iff_false, ite_not] using hcheck false (by simp [hk])
  · have hnot_du : ¬ (insertMaxAt τ).IsDownUp := fun h ↦ by
      obtain ⟨m, hm⟩ := Nat.not_even_iff_odd.mp hk
      have hprev := h (k - 1) (by omega)
      have hf : (⟨k - 1 + 1, by omega⟩ : Fin (k + l + 1)) = ⟨k, by omega⟩ :=
        Fin.ext (by dsimp; omega)
      rw [ite_eq_left ⟨m, by omega⟩, hf, insertMaxAt_eq, insertMaxAt_lt _ (by omega)] at hprev
      exact lt_asymm hprev (Fin.castSucc_lt_last _)
    rw [isAlternatingPerm_iff, ite_eq_right hk, or_iff_left hnot_du, isUpDown_iff, isUpDown_iff]
    simpa using hcheck true (by simp [hk])

private lemma card_alternatingPerms_filter_maxPos {n k : ℕ} (hn : 1 ≤ n) (hk : k ≤ n) :
    ((alternatingPerms (n + 1)).filter fun σ ↦ (σ.symm (Fin.last n)).val = k).card =
      n.choose k * _root_.Nat.eulerZigzag k * _root_.Nat.eulerZigzag (n - k) := by
  classical
  set l := n - k
  have hkl : k + l = n := Nat.add_sub_of_le hk
  have hsubst : ∀ {a b : ℕ}, a = b →
      ((alternatingPerms (a + 1)).filter fun σ ↦ (σ.symm (Fin.last a)).val = k).card =
        ((alternatingPerms (b + 1)).filter fun σ ↦ (σ.symm (Fin.last b)).val = k).card := by
    rintro a _ rfl; rfl
  let S : Finset (Perm (Fin k)) := if Even k then downUpPerms k else upDownPerms k
  have hScard : S.card = _root_.Nat.eulerZigzag k := by
    dsimp only [S]
    split_ifs <;> simp [card_downUpPerms_eq_card_upDownPerms, _root_.Nat.eulerZigzag_def]
  rw [hsubst hkl.symm, ← hkl, ← hScard, _root_.Nat.eulerZigzag_def l,
    ← card_filter_blockStandardize_two S (upDownPerms l)]
  symm
  refine Finset.card_bij (fun τ _ ↦ insertMaxAt τ) ?_ (fun _ _ _ _ h ↦ insertMaxAt_injective h) ?_
  · intro τ hτ
    rcases (Finset.mem_filter.mp hτ).2 with ⟨h1, h2⟩
    rw [Finset.mem_filter, mem_alternatingPerms_iff, isAlternating_insertMaxAt_iff (by omega)]
    refine ⟨⟨?_, mem_upDownPerms_iff.mp h2⟩, ?_⟩
    · by_cases he : Even k <;> simp only [S, he, ↓reduceIte, mem_downUpPerms_iff,
        mem_upDownPerms_iff] at h1 ⊢ <;> exact h1
    · have hsymm : (insertMaxAt τ).symm (Fin.last (k + l)) = ⟨k, by omega⟩ := by
        rw [_root_.Equiv.symm_apply_eq]; exact (insertMaxAt_eq τ).symm
      rw [hsymm]
  · intro σ hσ
    rw [Finset.mem_filter, mem_alternatingPerms_iff] at hσ
    obtain ⟨τ, rfl⟩ := exists_insertMaxAt σ hσ.2
    have ⟨h1, h2⟩ := (isAlternating_insertMaxAt_iff (by omega) τ).mp hσ.1
    refine ⟨τ, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, mem_upDownPerms_iff.mpr h2⟩, rfl⟩
    by_cases he : Even k <;> simp only [S, he, ↓reduceIte, mem_downUpPerms_iff,
      mem_upDownPerms_iff] at h1 ⊢ <;> exact h1

end AndreRecurrence

end PaperLib.Equiv.Perm

namespace PaperLib.Nat

/-- **André's combinatorial recurrence** for the Euler zigzag numbers: for every `n ≥ 1`,
`2 * eulerZigzag (n + 1) = ∑ k ∈ range (n + 1), n.choose k * eulerZigzag k * eulerZigzag (n - k)`.
-/
theorem two_mul_eulerZigzag_succ {n : ℕ} (hn : 1 ≤ n) :
    2 * _root_.Nat.eulerZigzag (n + 1) =
      ∑ k ∈ Finset.range (n + 1),
        n.choose k * _root_.Nat.eulerZigzag k * _root_.Nat.eulerZigzag (n - k) := by
  classical
  rw [← _root_.Equiv.Perm.card_alternatingPerms_eq_two_mul_eulerZigzag (by omega : 2 ≤ n + 1)]
  rw [Finset.card_eq_sum_card_fiberwise
    (f := fun σ : _root_.Equiv.Perm (Fin (n + 1)) ↦ (σ.symm (Fin.last n)).val)
    (t := Finset.range (n + 1)) (fun σ _ ↦ Finset.mem_range.mpr (σ.symm (Fin.last n)).isLt)]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  exact PaperLib.Equiv.Perm.card_alternatingPerms_filter_maxPos hn
    (_root_.Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))

/-- Positivity of Euler zigzag numbers: `0 < Nat.eulerZigzag n` for all `n : ℕ`. -/
theorem eulerZigzag_pos (n : ℕ) : 0 < _root_.Nat.eulerZigzag n := by
  induction n using _root_.Nat.strong_induction_on with
  | ind n ih =>
    rcases n with _ | _ | m
    · simp
    · simp
    · have hrec := two_mul_eulerZigzag_succ (n := m + 1) (by omega)
      have hterm := Finset.single_le_sum
        (f := fun k ↦ (m + 1).choose k * _root_.Nat.eulerZigzag k *
          _root_.Nat.eulerZigzag (m + 1 - k))
        (fun _ _ ↦ _root_.Nat.zero_le _) (Finset.mem_range.mpr (by omega : 0 < m + 2))
      simp only [_root_.Nat.choose_zero_right, _root_.Nat.eulerZigzag_zero, mul_one, one_mul,
        _root_.Nat.sub_zero] at hterm
      have hpos := ih (m + 1) (by omega)
      have hle : 1 ≤ 2 * _root_.Nat.eulerZigzag (m + 2) := by
        calc 1 ≤ _root_.Nat.eulerZigzag (m + 1) := hpos
        _ ≤ _ := hterm
        _ = 2 * _root_.Nat.eulerZigzag (m + 2) := hrec.symm
      exact _root_.Nat.pos_of_ne_zero fun h0 ↦ by simp [h0] at hle

end PaperLib.Nat

namespace PaperLib.PowerSeries

open _root_.PowerSeries

section SecTanAndTanh

variable (R : Type*) [CommRing R] [Algebra ℚ R]

/-- The **exponential generating series of Euler zigzag numbers**
`∑_{k ≥ 0} A_k X^k / k! = sec X + tan X` over a commutative `ℚ`-algebra `R`. -/
noncomputable def eulerZigzagSeries : R⟦X⟧ :=
  mk fun k ↦ algebraMap ℚ R ((_root_.Nat.eulerZigzag k : ℚ) / (k ! : ℚ))

variable {R}

/-- Definitional expansion of `PaperLib.PowerSeries.eulerZigzagSeries`. -/
theorem eulerZigzagSeries_def :
    eulerZigzagSeries R =
      mk fun k ↦ algebraMap ℚ R ((_root_.Nat.eulerZigzag k : ℚ) / (k ! : ℚ)) := by
  rw [eulerZigzagSeries]

@[simp, grind =]
theorem coeff_eulerZigzagSeries (k : ℕ) :
    coeff k (eulerZigzagSeries R) =
      algebraMap ℚ R ((_root_.Nat.eulerZigzag k : ℚ) / (k ! : ℚ)) := by
  rw [eulerZigzagSeries_def, coeff_mk]

@[simp, grind =]
theorem constantCoeff_eulerZigzagSeries : constantCoeff (eulerZigzagSeries R) = 1 := by
  rw [← coeff_zero_eq_constantCoeff_apply, coeff_eulerZigzagSeries]; simp

@[simp]
theorem map_eulerZigzagSeries {S : Type*} [CommRing S] [Algebra ℚ S] (f : R →+* S) :
    map f (eulerZigzagSeries R) = eulerZigzagSeries S := by
  ext k; simp [RingHom.map_rat_algebraMap]

private theorem coeff_sin_eq (n : ℕ) :
    coeff n (sin R) = if Even n then 0 else algebraMap ℚ R ((-1 : ℚ) ^ (n / 2) / (n ! : ℚ)) := by
  rw [sin, coeff_mk]

private theorem coeff_cos_eq (n : ℕ) :
    coeff n (cos R) = if Even n then algebraMap ℚ R ((-1 : ℚ) ^ (n / 2) / (n ! : ℚ)) else 0 := by
  rw [cos, coeff_mk]

private theorem constantCoeff_cos_eq : constantCoeff (cos R) = 1 := by
  rw [← coeff_zero_eq_constantCoeff_apply, coeff_cos_eq]; simp

private theorem constantCoeff_sin_eq : constantCoeff (sin R) = 0 := by
  rw [← coeff_zero_eq_constantCoeff_apply, coeff_sin_eq]; simp

private theorem derivative_sin_eq : d⁄dX (sin R) = cos R := by
  ext n
  rw [coeff_derivative, coeff_sin_eq, coeff_cos_eq]
  rcases _root_.Nat.even_or_odd n with ⟨m, rfl⟩ | ⟨m, rfl⟩
  · rw [ite_eq_right (_root_.Nat.not_even_iff_odd.mpr ⟨m, by omega⟩), ite_eq_left ⟨m, rfl⟩,
      show (m + m + 1) / 2 = m by omega, show (m + m) / 2 = m by omega,
      show ((m + m : ℕ) + 1 : R) = algebraMap ℚ R ((m + m : ℕ) + 1 : ℚ) by simp, ← map_mul]
    congr 1; rw [_root_.Nat.factorial_succ, _root_.Nat.cast_mul, _root_.Nat.cast_add_one]
    have h1 : ((m + m : ℕ) : ℚ) + 1 ≠ 0 := by positivity
    have h2 : ((m + m)! : ℚ) ≠ 0 := by positivity
    field_simp
  · rw [ite_eq_left ⟨m + 1, by omega⟩, ite_eq_right (_root_.Nat.not_even_two_mul_add_one m),
      zero_mul]

private theorem derivative_cos_eq : d⁄dX (cos R) = -sin R := by
  ext n
  rw [coeff_derivative, map_neg, coeff_cos_eq, coeff_sin_eq]
  rcases _root_.Nat.even_or_odd n with ⟨m, rfl⟩ | ⟨m, rfl⟩
  · rw [ite_eq_right (_root_.Nat.not_even_iff_odd.mpr ⟨m, by omega⟩), ite_eq_left ⟨m, rfl⟩,
      zero_mul, neg_zero]
  · rw [ite_eq_left ⟨m + 1, by omega⟩, ite_eq_right (_root_.Nat.not_even_two_mul_add_one m),
      show (2 * m + 1 + 1) / 2 = m + 1 by omega, show (2 * m + 1) / 2 = m by omega,
      show ((2 * m + 1 : ℕ) + 1 : R) = algebraMap ℚ R ((2 * m + 1 : ℕ) + 1 : ℚ) by
        simp only [map_add, map_natCast, map_one], ← map_mul, ← map_neg]
    congr 1; rw [pow_succ, _root_.Nat.factorial_succ, _root_.Nat.cast_mul, _root_.Nat.cast_add_one]
    have h1 : ((2 * m + 1 : ℕ) : ℚ) + 1 ≠ 0 := by positivity
    have h2 : ((2 * m + 1)! : ℚ) ≠ 0 := by positivity
    field_simp

private theorem cos_sq_add_sin_sq_eq : cos R ^ 2 + sin R ^ 2 = 1 := by
  have : HasUniqueDiv R := .of_module_rat R
  refine derivative.ext ?_ ?_
  · rw [map_add, derivative_pow, derivative_pow, derivative_cos_eq, derivative_sin_eq,
      derivative_one]
    simp only [_root_.Nat.cast_ofNat]; ring
  · simp [constantCoeff_cos_eq, constantCoeff_sin_eq]

variable (R) in
/-- **Riccati differential equation** for the Euler zigzag exponential generating series:
`2 * d⁄dX (eulerZigzagSeries R) = eulerZigzagSeries R ^ 2 + 1`. -/
theorem two_mul_derivative_eulerZigzagSeries :
    2 * d⁄dX (eulerZigzagSeries R) = eulerZigzagSeries R ^ 2 + 1 := by
  suffices hQ : 2 * d⁄dX (eulerZigzagSeries ℚ) = eulerZigzagSeries ℚ ^ 2 + 1 by
    have hmap := congrArg (map (algebraMap ℚ R)) hQ
    have hderiv : map (algebraMap ℚ R) (d⁄dX (eulerZigzagSeries ℚ)) =
        d⁄dX (eulerZigzagSeries R) := by ext n; simp [coeff_derivative]
    simpa only [map_mul, map_ofNat, map_add, map_pow, map_one, map_eulerZigzagSeries, hderiv]
      using hmap
  ext n
  rw [← map_ofNat C 2, coeff_C_mul, coeff_derivative, coeff_eulerZigzagSeries, map_add, sq,
    coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, coeff_one]
  simp only [Algebra.algebraMap_self, RingHom.id_apply]
  rcases n with _ | n
  · norm_num
  · simp only [_root_.Nat.succ_ne_zero, ↓reduceIte, add_zero]
    have hLHS : 2 * ((_root_.Nat.eulerZigzag (n + 1 + 1) : ℚ) / ((n + 1 + 1)! : ℚ) *
        ((n + 1 : ℕ) + 1 : ℚ)) =
        (2 * _root_.Nat.eulerZigzag (n + 1 + 1) : ℚ) / ((n + 1)! : ℚ) := by
      rw [_root_.Nat.factorial_succ (n + 1), _root_.Nat.cast_mul, _root_.Nat.cast_add_one]
      have h1 : ((n + 1 : ℕ) : ℚ) + 1 ≠ 0 := by positivity
      have h2 : ((n + 1)! : ℚ) ≠ 0 := by positivity
      field_simp
    have hrec : (2 * _root_.Nat.eulerZigzag (n + 1 + 1) : ℚ) =
        ∑ k ∈ Finset.range (n + 1 + 1),
          ((n + 1).choose k : ℚ) * (_root_.Nat.eulerZigzag k : ℚ) *
            (_root_.Nat.eulerZigzag (n + 1 - k) : ℚ) := by
      exact_mod_cast PaperLib.Nat.two_mul_eulerZigzag_succ (n := n + 1) (by omega)
    rw [hLHS, hrec, Finset.sum_div]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hk_le : k ≤ n + 1 := _root_.Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    rw [coeff_eulerZigzagSeries, coeff_eulerZigzagSeries]
    simp only [Algebra.algebraMap_self, RingHom.id_apply]
    have hch : ((n + 1)! : ℚ) = ((n + 1).choose k : ℚ) * (k ! : ℚ) * ((n + 1 - k)! : ℚ) := by
      exact_mod_cast (_root_.Nat.choose_mul_factorial_mul_factorial hk_le).symm
    have h1 : (k ! : ℚ) ≠ 0 := by positivity
    have h2 : ((n + 1 - k)! : ℚ) ≠ 0 := by positivity
    have h3 : ((n + 1).choose k : ℚ) ≠ 0 := by exact_mod_cast (_root_.Nat.choose_pos hk_le).ne'
    rw [hch]; field_simp [h1, h2, h3]

private theorem eq_of_two_mul_derivative_eq_sq_add_one {F G : ℚ⟦X⟧}
    (hF0 : constantCoeff F = 1) (hG0 : constantCoeff G = 1)
    (hF : 2 * d⁄dX F = F ^ 2 + 1) (hG : 2 * d⁄dX G = G ^ 2 + 1) : F = G := by
  ext n
  induction n using _root_.Nat.strong_induction_on with
  | ind n ih =>
    rcases n with _ | n
    · simp only [coeff_zero_eq_constantCoeff, hF0, hG0]
    · have hcF := congrArg (coeff n) hF
      have hcG := congrArg (coeff n) hG
      rw [← map_ofNat C 2, coeff_C_mul, coeff_derivative, map_add, sq, coeff_mul,
        Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk] at hcF hcG
      have hsum : (∑ k ∈ Finset.range (n + 1), coeff k F * coeff (n - k) F) =
          ∑ k ∈ Finset.range (n + 1), coeff k G * coeff (n - k) G := by
        refine Finset.sum_congr rfl fun k hk ↦ ?_
        have hkn : k ≤ n := _root_.Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
        rw [ih k (by omega), ih (n - k) (by omega)]
      have heq : (2 : ℚ) * (coeff (n + 1) F * (n + 1 : ℚ)) =
          (2 : ℚ) * (coeff (n + 1) G * (n + 1 : ℚ)) := by rw [hcF, hcG, hsum]
      exact mul_left_cancel₀ (by positivity : (2 : ℚ) * (n + 1 : ℚ) ≠ 0) (by linear_combination heq)

variable (R) in
/-- **André's generating function identity** `cos X * (∑ A_k X^k / k!) = 1 + sin X` (equivalently
`sec X + tan X = ∑ A_k X^k / k!`) over any commutative `ℚ`-algebra `R`. -/
theorem cos_mul_eulerZigzagSeries : cos R * eulerZigzagSeries R = 1 + sin R := by
  suffices hQ : cos ℚ * eulerZigzagSeries ℚ = 1 + sin ℚ by
    simpa only [map_mul, map_cos, map_eulerZigzagSeries, map_add, map_one, map_sin] using
      congrArg (map (algebraMap ℚ R)) hQ
  have hunit : IsUnit (cos ℚ) :=
    isUnit_iff_constantCoeff.mpr (by rw [constantCoeff_cos_eq]; exact isUnit_one)
  let G : ℚ⟦X⟧ := (1 + sin ℚ) * Ring.inverse (cos ℚ)
  have hcosG : cos ℚ * G = 1 + sin ℚ := by
    dsimp only [G]; rw [mul_left_comm, Ring.mul_inverse_cancel _ hunit, mul_one]
  have hG0 : constantCoeff G = 1 := by
    have h := congrArg constantCoeff hcosG
    rw [map_mul, constantCoeff_cos_eq, one_mul, map_add, map_one, constantCoeff_sin_eq,
      add_zero] at h
    exact h
  have hderiv : cos ℚ * d⁄dX G - sin ℚ * G = cos ℚ := by
    have h := congrArg (derivative (R := ℚ)) hcosG
    rw [Derivation.leibniz, derivative_cos_eq, smul_eq_mul, smul_eq_mul, map_add,
      derivative_one, derivative_sin_eq, zero_add] at h
    linear_combination h
  have hODE_G : 2 * d⁄dX G = G ^ 2 + 1 := by
    have hsq : cos ℚ ^ 2 * (2 * d⁄dX G - (G ^ 2 + 1)) = 0 := by
      have h1 := cos_sq_add_sin_sq_eq (R := ℚ)
      linear_combination 2 * cos ℚ * hderiv + (sin ℚ - 1 - cos ℚ * G) * hcosG + h1
    exact sub_eq_zero.mp ((hunit.pow 2).mul_right_eq_zero.mp hsq)
  rw [eq_of_two_mul_derivative_eq_sq_add_one constantCoeff_eulerZigzagSeries hG0
    (two_mul_derivative_eulerZigzagSeries ℚ) hODE_G, hcosG]

variable (R) in
/-- **Explicit secant-plus-tangent identity**:
`(1 + sin X) * Ring.inverse (cos X) = ∑_{k ≥ 0} A_k X^k / k!` over any commutative
`ℚ`-algebra `R`. -/
theorem one_add_sin_mul_inv_cos_eq_eulerZigzagSeries :
    (1 + sin R) * Ring.inverse (cos R) = eulerZigzagSeries R := by
  have hunit : IsUnit (cos R) :=
    isUnit_iff_constantCoeff.mpr (by rw [constantCoeff_cos_eq]; exact isUnit_one)
  rw [← cos_mul_eulerZigzagSeries R, mul_comm (cos R), mul_assoc,
    Ring.mul_inverse_cancel _ hunit, mul_one]

variable (R) in
/-- Formal **hyperbolic tangent** power series `tanh X = -rescaledBernoulli X` over a commutative
`ℚ`-algebra `R`, satisfying `cosh X * tanh X = sinh X`. -/
noncomputable def tanh : R⟦X⟧ := -rescaledBernoulli R

/-- Definitional expansion of `PaperLib.PowerSeries.tanh`. -/
theorem tanh_def : tanh R = -rescaledBernoulli R := by rw [tanh]

@[simp, grind =]
theorem constantCoeff_tanh : constantCoeff (tanh R) = 0 := by
  rw [tanh_def, map_neg, constantCoeff_rescaledBernoulli, neg_zero]

@[simp]
theorem map_tanh {S : Type*} [CommRing S] [Algebra ℚ S] (f : R →+* S) :
    map f (tanh R) = tanh S := by rw [tanh_def, tanh_def, map_neg, map_rescaledBernoulli]

variable (R) in
/-- Defining hyperbolic identity `cosh R * tanh R = sinh R` in `R⟦X⟧`. -/
theorem cosh_mul_tanh : cosh R * tanh R = sinh R := by
  rw [tanh_def, mul_neg, cosh_mul_rescaledBernoulli, neg_neg]

variable (R) in
/-- **Euler zigzag expansion of `tanh`**:
`tanh R = ∑_{j ≥ 0} (-1)^j A_{2j+1} X^{2j+1} / (2j + 1)!`. -/
theorem tanh_eq_mk_eulerZigzag :
    tanh R =
      mk fun n ↦
        if Odd n then
          algebraMap ℚ R ((-1 : ℚ) ^ (n / 2) * (_root_.Nat.eulerZigzag n : ℚ) / (n ! : ℚ))
        else 0 := by
  suffices hQ : tanh ℚ =
      mk fun n ↦
        if Odd n then (-1 : ℚ) ^ (n / 2) * (_root_.Nat.eulerZigzag n : ℚ) / (n ! : ℚ) else 0 by
    have hmap := congrArg (map (algebraMap ℚ R)) hQ
    rw [map_tanh] at hmap; rw [hmap]; ext n; rw [coeff_map, coeff_mk, coeff_mk]; split_ifs <;> simp
  have hcosh_unit : IsUnit (cosh ℚ) :=
    isUnit_iff_constantCoeff.mpr (by rw [constantCoeff_cosh]; exact isUnit_one)
  refine hcosh_unit.mul_left_cancel ?_
  rw [cosh_mul_tanh]; ext n
  rcases _root_.Nat.even_or_odd n with ⟨j, rfl⟩ | ⟨j, rfl⟩
  · rw [show j + j = 2 * j by omega, coeff_sinh_two_mul, coeff_mul,
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    symm
    refine Finset.sum_eq_zero fun k hk ↦ ?_
    have hk_le : k ≤ 2 * j := _root_.Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    rcases _root_.Nat.even_or_odd k with ⟨r, rfl⟩ | hodd
    · have hnot : ¬ Odd (2 * j - (r + r)) := _root_.Nat.not_odd_iff_even.mpr ⟨j - r, by omega⟩
      simp [hnot]
    · rw [coeff_cosh, ite_eq_right (_root_.Nat.not_even_iff_odd.mpr hodd), zero_mul]
  · have hcos_eq := congrArg (coeff (2 * j + 1)) (cos_mul_eulerZigzagSeries ℚ)
    rw [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, map_add, coeff_one,
      ite_eq_right (by omega), zero_add, coeff_sin_eq,
      ite_eq_right (_root_.Nat.not_even_two_mul_add_one j),
      show (2 * j + 1) / 2 = j by omega] at hcos_eq
    simp only [Algebra.algebraMap_self, RingHom.id_apply] at hcos_eq
    rw [coeff_sinh_two_mul_add_one, coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    simp only [Algebra.algebraMap_self, RingHom.id_apply]
    have hmul := congrArg ((-1 : ℚ) ^ j * ·) hcos_eq
    have hsqj : (-1 : ℚ) ^ j * (-1 : ℚ) ^ j = 1 := by rw [← mul_pow]; norm_num
    rw [mul_div_assoc', hsqj, Finset.mul_sum] at hmul
    rw [← hmul]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hk_le : k ≤ 2 * j + 1 := _root_.Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    rcases _root_.Nat.even_or_odd k with ⟨r, rfl⟩ | ⟨r, rfl⟩
    · have h2r : r + r = 2 * r := by omega
      rw [h2r, coeff_cosh_two_mul, coeff_cos_eq, ite_eq_left (even_two_mul r),
        show (2 * r) / 2 = r by omega, coeff_eulerZigzagSeries]
      simp only [Algebra.algebraMap_self, RingHom.id_apply, coeff_mk]
      have hodd' : Odd (2 * j + 1 - 2 * r) := ⟨j - r, by omega⟩
      rw [ite_eq_left hodd', show (2 * j + 1 - 2 * r) / 2 = j - r by omega]
      have hsign : (-1 : ℚ) ^ j * (-1 : ℚ) ^ r = (-1 : ℚ) ^ (j - r) := by
        conv_lhs => rw [show j = (j - r) + r by omega, pow_add]
        have hsqr : (-1 : ℚ) ^ r * (-1 : ℚ) ^ r = 1 := by rw [← mul_pow]; norm_num
        linear_combination (-1 : ℚ) ^ (j - r) * hsqr
      calc
        (-1 : ℚ) ^ j * ((-1 : ℚ) ^ r / ((2 * r)! : ℚ) *
            ((_root_.Nat.eulerZigzag (2 * j + 1 - 2 * r) : ℚ) / ((2 * j + 1 - 2 * r)! : ℚ))) =
            ((-1 : ℚ) ^ j * (-1 : ℚ) ^ r) * (1 / ((2 * r)! : ℚ)) *
              ((_root_.Nat.eulerZigzag (2 * j + 1 - 2 * r) : ℚ) /
                ((2 * j + 1 - 2 * r)! : ℚ)) := by ring
        _ = 1 / ((2 * r)! : ℚ) * ((-1 : ℚ) ^ (j - r) *
            (_root_.Nat.eulerZigzag (2 * j + 1 - 2 * r) : ℚ) / ((2 * j + 1 - 2 * r)! : ℚ)) := by
          rw [hsign]; ring
    · rw [coeff_cosh_two_mul_add_one, coeff_cos_eq,
        ite_eq_right (_root_.Nat.not_even_two_mul_add_one r)]; ring

@[simp, grind =]
theorem coeff_tanh_two_mul (j : ℕ) : coeff (2 * j) (tanh R) = 0 := by
  rw [tanh_eq_mk_eulerZigzag, coeff_mk,
    ite_eq_right (_root_.Nat.not_odd_iff_even.mpr (even_two_mul j))]

@[simp, grind =]
theorem coeff_tanh_two_mul_add_one (j : ℕ) :
    coeff (2 * j + 1) (tanh R) =
      algebraMap ℚ R
        ((-1 : ℚ) ^ j * (_root_.Nat.eulerZigzag (2 * j + 1) : ℚ) / ((2 * j + 1)! : ℚ)) := by
  rw [tanh_eq_mk_eulerZigzag, coeff_mk, ite_eq_left (odd_two_mul_add_one j),
    show (2 * j + 1) / 2 = j by omega]

end SecTanAndTanh

end PaperLib.PowerSeries

namespace PaperLib.Nat

/-- **Bernoulli number formula for odd Euler zigzag numbers** (tangent numbers):
`A_{2j+1} = (-1)^j * (2^(2j+2) * (2^(2j+2) - 1) / (2j + 2)) * B_{2j+2}`. -/
theorem eulerZigzag_two_mul_add_one_eq_bernoulli (j : ℕ) :
    (_root_.Nat.eulerZigzag (2 * j + 1) : ℚ) =
      (-1 : ℚ) ^ j *
        ((2 : ℚ) ^ (2 * j + 2) * ((2 : ℚ) ^ (2 * j + 2) - 1) / (2 * j + 2 : ℚ)) *
        bernoulli (2 * j + 2) := by
  have h1 := PowerSeries.coeff_tanh_two_mul_add_one (R := ℚ) j
  rw [PowerSeries.tanh_def, map_neg, _root_.PowerSeries.coeff_rescaledBernoulli_two_mul_add_one]
    at h1
  simp only [Algebra.algebraMap_self, RingHom.id_apply] at h1
  have hpow4 : (4 : ℚ) ^ (j + 1) = (2 : ℚ) ^ (2 * j + 2) := by
    rw [show (4 : ℚ) = (2 : ℚ) ^ 2 by norm_num, ← pow_mul, show 2 * (j + 1) = 2 * j + 2 by omega]
  have hpow16 : (16 : ℚ) ^ (j + 1) = (2 : ℚ) ^ (2 * j + 2) * (2 : ℚ) ^ (2 * j + 2) := by
    rw [show (16 : ℚ) = (4 : ℚ) * 4 by norm_num, mul_pow, hpow4]
  have hfac : ((2 * j + 2)! : ℚ) = (2 * j + 2 : ℚ) * ((2 * j + 1)! : ℚ) := by
    rw [show 2 * j + 2 = (2 * j + 1) + 1 by omega, _root_.Nat.factorial_succ, _root_.Nat.cast_mul]
    push_cast; ring
  have hne1 : ((2 * j + 1)! : ℚ) ≠ 0 := by positivity
  have hne2 : (2 * (j : ℚ) + 2) ≠ 0 := by positivity
  have hsq : ((-1 : ℚ) ^ j) ^ 2 = 1 := by rw [← pow_mul, mul_comm, pow_mul]; norm_num
  have hmul := congrArg (fun r ↦ (-1 : ℚ) ^ j * ((2 * j + 1)! : ℚ) * r) h1
  have hLHS : (-1 : ℚ) ^ j * ((2 * j + 1)! : ℚ) *
      ((-1 : ℚ) ^ j * (_root_.Nat.eulerZigzag (2 * j + 1) : ℚ) / ((2 * j + 1)! : ℚ)) =
      (_root_.Nat.eulerZigzag (2 * j + 1) : ℚ) := by
    field_simp [hne1]
    rw [hsq, one_mul]
  rw [hpow4, hpow16, hfac] at hmul
  rw [← hLHS, ← hmul]; field_simp [hne1, hne2]; ring

end PaperLib.Nat

namespace PaperLib.FelPolynomial

section OddZigzagRecursion

private theorem evalNegHom_felSeries_eq {R : Type*} [CommRing R] [Algebra ℚ R] (σ : ℕ → R) :
    _root_.PowerSeries.C (algebraMap ℚ R (1 / 2)) *
        (PowerSeries.felSeries σ - _root_.PowerSeries.evalNegHom (PowerSeries.felSeries σ)) =
      _root_.PowerSeries.rescale (eval 1 σ) (PowerSeries.tanh R) *
        (_root_.PowerSeries.C (algebraMap ℚ R (1 / 2)) *
          (PowerSeries.felSeries σ +
            _root_.PowerSeries.evalNegHom (PowerSeries.felSeries σ))) := by
  let L : R⟦X⟧ := _root_.PowerSeries.mk fun k ↦
    if k ≤ 1 then 0 else _root_.PowerSeries.coeff k (PowerSeries.felLogSeries σ)
  let E : R⟦X⟧ := (_root_.PowerSeries.exp R).subst L
  have hL0 : _root_.PowerSeries.constantCoeff L = 0 := by
    rw [← _root_.PowerSeries.coeff_zero_eq_constantCoeff_apply]; simp [L]
  have hLeven : _root_.PowerSeries.evalNegHom L = L := by
    ext k
    rw [_root_.PowerSeries.evalNegHom, _root_.PowerSeries.coeff_rescale]
    simp only [L, _root_.PowerSeries.coeff_mk]
    by_cases hk : k ≤ 1
    · simp [hk]
    · rw [ite_eq_right hk, PowerSeries.coeff_felLogSeries, ite_eq_right (by omega)]
      rcases _root_.Nat.even_or_odd k with hev | hodd
      · rw [hev.neg_one_pow, one_mul]
      · rw [bernoulli'_eq_zero_of_odd hodd (by omega), zero_div, map_zero, zero_mul, mul_zero]
  have hE0 : _root_.PowerSeries.constantCoeff E = 1 :=
    _root_.PowerSeries.constantCoeff_subst_exp hL0
  have hEeven : _root_.PowerSeries.evalNegHom E = E := by
    have hneg_cc : _root_.PowerSeries.constantCoeff (_root_.PowerSeries.evalNegHom E) = 1 := by
      simp [_root_.PowerSeries.evalNegHom, hE0]
    rw [← _root_.PowerSeries.logOf_inj hneg_cc hE0, _root_.PowerSeries.logOf_subst_exp hL0]
    have hlog_neg : _root_.PowerSeries.logOf (_root_.PowerSeries.evalNegHom E) =
        _root_.PowerSeries.evalNegHom (_root_.PowerSeries.logOf E) := by
      have : HasUniqueDiv R := .of_module_rat R
      have hunit : IsUnit (_root_.PowerSeries.evalNegHom E) :=
        _root_.PowerSeries.isUnit_iff_constantCoeff.mpr (hneg_cc ▸ isUnit_one)
      refine _root_.PowerSeries.derivative.ext ?_ ?_
      · refine hunit.mul_right_cancel ?_
        rw [← _root_.PowerSeries.logDeriv_def, _root_.PowerSeries.logDeriv_mul _ hneg_cc,
          _root_.PowerSeries.evalNegHom, _root_.PowerSeries.derivative_rescale,
          _root_.PowerSeries.derivative_rescale]
        have hmul :=
          congrArg (_root_.PowerSeries.rescale (-1 : R)) (_root_.PowerSeries.logDeriv_mul E hE0)
        rw [map_mul, _root_.PowerSeries.logDeriv_def] at hmul
        linear_combination -_root_.PowerSeries.C (-1 : R) * hmul
      · rw [_root_.PowerSeries.constantCoeff_logOf hneg_cc, _root_.PowerSeries.evalNegHom,
          _root_.PowerSeries.constantCoeff_rescale, _root_.PowerSeries.constantCoeff_logOf hE0]
    rw [hlog_neg, _root_.PowerSeries.logOf_subst_exp hL0, hLeven]
  have hsplit : PowerSeries.felSeries σ =
      _root_.PowerSeries.rescale (eval 1 σ) (_root_.PowerSeries.exp R) * E := by
    rw [← _root_.PowerSeries.logOf_inj (PowerSeries.constantCoeff_felSeries σ) (by simp [hE0]),
      _root_.PowerSeries.logOf_mul (by simp) hE0, PowerSeries.logOf_felSeries,
      _root_.PowerSeries.logOf_subst_exp hL0, PowerSeries.logOf_rescale_exp]
    ext k
    rcases k with _ | _ | k
    · simp [L]
    · simp [L, eval_one, bernoulli'_one]
    · simp [L]
  have hneg_split : _root_.PowerSeries.evalNegHom (PowerSeries.felSeries σ) =
      _root_.PowerSeries.rescale (eval 1 σ)
        (_root_.PowerSeries.evalNegHom (_root_.PowerSeries.exp R)) * E := by
    rw [hsplit, map_mul, hEeven]; congr 1
    simp only [_root_.PowerSeries.evalNegHom, _root_.PowerSeries.rescale_rescale, mul_comm]
  have hsinh : _root_.PowerSeries.C (algebraMap ℚ R (1 / 2)) *
      (PowerSeries.felSeries σ - _root_.PowerSeries.evalNegHom (PowerSeries.felSeries σ)) =
      _root_.PowerSeries.rescale (eval 1 σ) (_root_.PowerSeries.sinh R) * E := by
    rw [hneg_split, hsplit, _root_.PowerSeries.sinh_def, map_mul, _root_.PowerSeries.rescale_C,
      map_sub]
    ring
  have hcosh : _root_.PowerSeries.C (algebraMap ℚ R (1 / 2)) *
      (PowerSeries.felSeries σ + _root_.PowerSeries.evalNegHom (PowerSeries.felSeries σ)) =
      _root_.PowerSeries.rescale (eval 1 σ) (_root_.PowerSeries.cosh R) * E := by
    rw [hneg_split, hsplit, _root_.PowerSeries.cosh_def, map_mul, _root_.PowerSeries.rescale_C,
      map_add]
    ring
  rw [hsinh, hcosh, ← mul_assoc,
    mul_comm (_root_.PowerSeries.rescale (eval 1 σ) (PowerSeries.tanh R)), ← map_mul,
    PowerSeries.cosh_mul_tanh]

/-- **Odd-index Euler zigzag recursion** for Fel polynomial evaluations over any commutative
`ℚ`-algebra `R`: for all `n : ℕ` and `σ : ℕ → R`,
`eval (2 * n + 1) σ = ∑ j ≤ n, (-1)^j A_{2j+1} * (2n+1).choose (2j+1) * T_1^{2j+1} * T_{2n-2j}`.
-/
theorem eval_two_mul_add_one {R : Type*} [CommRing R] [Algebra ℚ R] (n : ℕ) (σ : ℕ → R) :
    eval (2 * n + 1) σ =
      ∑ j ∈ Finset.range (n + 1),
        algebraMap ℚ R ((-1 : ℚ) ^ j * (_root_.Nat.eulerZigzag (2 * j + 1) : ℚ) *
          ((2 * n + 1).choose (2 * j + 1) : ℚ)) *
          eval 1 σ ^ (2 * j + 1) * eval (2 * n - 2 * j) σ := by
  have hcoeff := congrArg (_root_.PowerSeries.coeff (2 * n + 1)) (evalNegHom_felSeries_eq σ)
  have hhalf2 : algebraMap ℚ R (1 / 2) * (2 : R) = 1 := by
    simpa only [map_mul, map_ofNat] using (show algebraMap ℚ R ((1 / 2 : ℚ) * 2) = 1 by norm_num)
  have hLHS : _root_.PowerSeries.coeff (2 * n + 1) (_root_.PowerSeries.C (algebraMap ℚ R (1 / 2)) *
      (PowerSeries.felSeries σ - _root_.PowerSeries.evalNegHom (PowerSeries.felSeries σ))) =
      _root_.PowerSeries.coeff (2 * n + 1) (PowerSeries.felSeries σ) := by
    rw [_root_.PowerSeries.coeff_C_mul, map_sub, _root_.PowerSeries.evalNegHom,
      _root_.PowerSeries.coeff_rescale, (odd_two_mul_add_one n).neg_one_pow]
    linear_combination _root_.PowerSeries.coeff (2 * n + 1) (PowerSeries.felSeries σ) * hhalf2
  have heven_part : ∀ m : ℕ,
      _root_.PowerSeries.coeff (2 * m) (_root_.PowerSeries.C (algebraMap ℚ R (1 / 2)) *
        (PowerSeries.felSeries σ + _root_.PowerSeries.evalNegHom (PowerSeries.felSeries σ))) =
      _root_.PowerSeries.coeff (2 * m) (PowerSeries.felSeries σ) := fun m ↦ by
    rw [_root_.PowerSeries.coeff_C_mul, map_add, _root_.PowerSeries.evalNegHom,
      _root_.PowerSeries.coeff_rescale, (even_two_mul m).neg_one_pow]
    linear_combination _root_.PowerSeries.coeff (2 * m) (PowerSeries.felSeries σ) * hhalf2
  rw [hLHS, _root_.PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    at hcoeff
  have hsum_odd : ∀ (m : ℕ) (f : ℕ → R), (∀ r, f (2 * r) = 0) →
      (∑ k ∈ Finset.range (2 * m + 2), f k) = ∑ j ∈ Finset.range (m + 1), f (2 * j + 1) := by
    intro m f hf
    induction m with
    | zero => simp [Finset.sum_range_succ, hf 0]
    | succ m ih =>
      rw [show 2 * (m + 1) + 2 = (2 * m + 2) + 1 + 1 by omega]
      conv_lhs => rw [Finset.sum_range_succ, Finset.sum_range_succ, ih]
      conv_rhs => rw [Finset.sum_range_succ]
      rw [show 2 * m + 2 = 2 * (m + 1) by omega, hf (m + 1), add_zero,
        show 2 * m + 3 = 2 * (m + 1) + 1 by omega]
  rw [hsum_odd n _ (fun r ↦ by
    rw [_root_.PowerSeries.coeff_rescale, PowerSeries.coeff_tanh_two_mul, mul_zero, zero_mul])]
    at hcoeff
  rw [eval_eq_factorial_mul_coeff, hcoeff, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hjn : j ≤ n := _root_.Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  have hsub : 2 * n + 1 - (2 * j + 1) = 2 * (n - j) := by omega
  have hsub' : 2 * (n - j) = 2 * n - 2 * j := by omega
  rw [_root_.PowerSeries.coeff_rescale, PowerSeries.coeff_tanh_two_mul_add_one, hsub, heven_part,
    hsub', coeff_felSeries]
  have hrat : ((2 * n + 1)! : ℚ) *
      ((-1 : ℚ) ^ j * (_root_.Nat.eulerZigzag (2 * j + 1) : ℚ) / ((2 * j + 1)! : ℚ)) *
      (1 / ((2 * n - 2 * j)! : ℚ)) =
      (-1 : ℚ) ^ j * (_root_.Nat.eulerZigzag (2 * j + 1) : ℚ) *
        ((2 * n + 1).choose (2 * j + 1) : ℚ) := by
    have hch : ((2 * n + 1)! : ℚ) =
        ((2 * n + 1).choose (2 * j + 1) : ℚ) * ((2 * j + 1)! : ℚ) *
          ((2 * n + 1 - (2 * j + 1))! : ℚ) := by
      exact_mod_cast (_root_.Nat.choose_mul_factorial_mul_factorial
        (by omega : 2 * j + 1 ≤ 2 * n + 1)).symm
    rw [show 2 * n + 1 - (2 * j + 1) = 2 * n - 2 * j by omega] at hch
    have h1 : ((2 * j + 1)! : ℚ) ≠ 0 := by positivity
    have h2 : ((2 * n - 2 * j)! : ℚ) ≠ 0 := by positivity
    rw [hch]; field_simp [h1, h2]
  calc
    algebraMap ℚ R ((2 * n + 1)! : ℚ) *
        (eval 1 σ ^ (2 * j + 1) *
          algebraMap ℚ R ((-1 : ℚ) ^ j * (_root_.Nat.eulerZigzag (2 * j + 1) : ℚ) /
            ((2 * j + 1)! : ℚ)) *
          (algebraMap ℚ R (1 / ((2 * n - 2 * j)! : ℚ)) * eval (2 * n - 2 * j) σ)) =
        algebraMap ℚ R (((2 * n + 1)! : ℚ) *
          ((-1 : ℚ) ^ j * (_root_.Nat.eulerZigzag (2 * j + 1) : ℚ) / ((2 * j + 1)! : ℚ)) *
          (1 / ((2 * n - 2 * j)! : ℚ))) *
          eval 1 σ ^ (2 * j + 1) * eval (2 * n - 2 * j) σ := by simp only [map_mul]; ring
    _ = _ := by rw [hrat]

/-- **Odd-index Euler zigzag recursion** for universal Fel polynomials in `MvPolynomial ℕ ℚ`:
`T_{2n+1} = ∑ j ≤ n, (-1)^j A_{2j+1} * (2n+1).choose (2j+1) * T_1^{2j+1} * T_{2n-2j}`. -/
theorem universal_two_mul_add_one (n : ℕ) :
    universal (2 * n + 1) =
      ∑ j ∈ Finset.range (n + 1),
        ((-1 : ℚ) ^ j * (_root_.Nat.eulerZigzag (2 * j + 1) : ℚ) *
          ((2 * n + 1).choose (2 * j + 1) : ℚ)) •
          (universal 1 ^ (2 * j + 1) * universal (2 * n - 2 * j)) := by
  have h := eval_two_mul_add_one n (MvPolynomial.X : ℕ → MvPolynomial ℕ ℚ)
  have hev : ∀ m : ℕ, eval m (MvPolynomial.X : ℕ → MvPolynomial ℕ ℚ) = universal m := fun m ↦ by
    rw [eval_def, MvPolynomial.aeval_X_left, AlgHom.id_apply]
  simp_rw [hev] at h; rw [h]
  refine Finset.sum_congr rfl fun j _ ↦ by rw [Algebra.smul_def, mul_assoc]

/-- Normalized ratio form of the odd-index Euler zigzag recursion over any commutative `ℚ`-algebra
`R` when `eval 1 σ` is a unit `u : Rˣ`. -/
theorem eval_two_mul_add_one_of_isUnit {R : Type*} [CommRing R] [Algebra ℚ R] (n : ℕ)
    {σ : ℕ → R} {u : Rˣ} (hu : (u : R) = eval 1 σ) :
    (u⁻¹ : Rˣ) ^ (2 * n + 1) * eval (2 * n + 1) σ =
      ∑ j ∈ Finset.range (n + 1),
        algebraMap ℚ R ((-1 : ℚ) ^ j * (_root_.Nat.eulerZigzag (2 * j + 1) : ℚ) *
          ((2 * n + 1).choose (2 * j + 1) : ℚ)) *
          ((u⁻¹ : Rˣ) ^ (2 * n - 2 * j) * eval (2 * n - 2 * j) σ) := by
  rw [eval_two_mul_add_one, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hjn : j ≤ n := _root_.Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  rw [← hu]
  have hcancel : ((u⁻¹ : Rˣ) : R) ^ (2 * n + 1) * (u : R) ^ (2 * j + 1) =
      ((u⁻¹ : Rˣ) : R) ^ (2 * n - 2 * j) := by
    rw [show 2 * n + 1 = (2 * j + 1) + (2 * n - 2 * j) by omega, pow_add, mul_right_comm,
      ← mul_pow, Units.inv_mul, one_pow, one_mul]
  calc
    ((u⁻¹ : Rˣ) : R) ^ (2 * n + 1) *
        (algebraMap ℚ R ((-1 : ℚ) ^ j * (_root_.Nat.eulerZigzag (2 * j + 1) : ℚ) *
          ((2 * n + 1).choose (2 * j + 1) : ℚ)) * (u : R) ^ (2 * j + 1) *
          eval (2 * n - 2 * j) σ) =
        algebraMap ℚ R ((-1 : ℚ) ^ j * (_root_.Nat.eulerZigzag (2 * j + 1) : ℚ) *
          ((2 * n + 1).choose (2 * j + 1) : ℚ)) *
          ((((u⁻¹ : Rˣ) : R) ^ (2 * n + 1) * (u : R) ^ (2 * j + 1)) *
            eval (2 * n - 2 * j) σ) := by ring
    _ = _ := by rw [hcancel]

/-- Normalized ratio form of the odd-index Euler zigzag recursion over a field `K` of characteristic
zero when `eval 1 σ ≠ 0`. -/
theorem eval_two_mul_add_one_div {K : Type*} [Field K] [Algebra ℚ K] (n : ℕ) {σ : ℕ → K}
    (h1 : eval 1 σ ≠ 0) :
    eval (2 * n + 1) σ / eval 1 σ ^ (2 * n + 1) =
      ∑ j ∈ Finset.range (n + 1),
        (-1 : K) ^ j * (_root_.Nat.eulerZigzag (2 * j + 1) : K) *
          ((2 * n + 1).choose (2 * j + 1) : K) *
          (eval (2 * n - 2 * j) σ / eval 1 σ ^ (2 * n - 2 * j)) := by
  have h := eval_two_mul_add_one_of_isUnit n (Units.val_mk0 h1)
  simp only [Units.val_inv_eq_inv_val, Units.val_mk0, inv_pow, ← div_eq_inv_mul] at h
  rw [h]
  refine Finset.sum_congr rfl fun j _ ↦ by
    simp only [map_mul, map_pow, map_neg, map_one, map_natCast]

end OddZigzagRecursion

end PaperLib.FelPolynomial

/-! ### Part 3: Tuple Zero-Insertion, Singleton Formula, Even Support, and Recurrence -/

namespace PaperLib.PowerSeries

open _root_.PowerSeries

section TupleSymmetry

variable {R : Type*} [CommRing R] [Algebra ℚ R]

/-- Inserting a `0` entry via `Option.elim · 0 x` leaves `PaperLib.PowerSeries.felGenSeries`
unchanged. -/
theorem felGenSeries_option_none_zero {ι : Type*} [Fintype ι] (x : ι → R) :
    felGenSeries (fun o : Option ι ↦ o.elim 0 x) = felGenSeries x := by
  rw [felGenSeries_def, felGenSeries_def, Fintype.prod_option]
  simp [rescale_zero]

/-- Padding a finite tuple `x` with any finite tuple of zeros leaves
`PaperLib.PowerSeries.felGenSeries` unchanged. -/
theorem felGenSeries_sum_zero {ι ι' : Type*} [Fintype ι] [Fintype ι'] (x : ι → R) :
    felGenSeries (Sum.elim x (0 : ι' → R)) = felGenSeries x := by
  rw [felGenSeries_def, felGenSeries_def, Fintype.prod_sum_type]
  simp [rescale_zero]

/-- On a singleton index type `[Unique ι]`, `PaperLib.PowerSeries.felGenSeries x` reduces to
`rescale (x default) (dividedExp R)`. -/
theorem felGenSeries_unique {ι : Type*} [Fintype ι] [Unique ι] (x : ι → R) :
    felGenSeries x = rescale (x default) (dividedExp R) := by
  rw [felGenSeries_def, Fintype.prod_unique]

end TupleSymmetry

end PaperLib.PowerSeries

namespace PaperLib.FelPolynomial

section TupleSymmetryAndRecurrence

/-- Inserting a `0` entry via `Option.elim · 0 x` leaves `PaperLib.FelPolynomial.tupleEval`
unchanged. -/
theorem tupleEval_option_none_zero {ι R : Type*} [Fintype ι] [CommRing R] [Algebra ℚ R]
    (n : ℕ) (x : ι → R) :
    tupleEval n (fun o : Option ι ↦ o.elim 0 x) = tupleEval n x := by
  rw [tupleEval_def, tupleEval_def, PowerSeries.felGenSeries_option_none_zero]

/-- Padding a finite tuple `x` with any finite tuple of zeros leaves
`PaperLib.FelPolynomial.tupleEval` unchanged. -/
theorem tupleEval_sum_zero {ι ι' R : Type*} [Fintype ι] [Fintype ι'] [CommRing R]
    [Algebra ℚ R] (n : ℕ) (x : ι → R) :
    tupleEval n (Sum.elim x (0 : ι' → R)) = tupleEval n x := by
  rw [tupleEval_def, tupleEval_def, PowerSeries.felGenSeries_sum_zero]

/-- Singleton evaluation: on a `[Unique ι]` index type,
`PaperLib.FelPolynomial.tupleEval n x = algebraMap ℚ R (1 / (n + 1 : ℚ)) * (x default) ^ n`. -/
theorem tupleEval_unique {ι R : Type*} [Fintype ι] [Unique ι] [CommRing R] [Algebra ℚ R]
    (n : ℕ) (x : ι → R) :
    tupleEval n x = algebraMap ℚ R (1 / (n + 1 : ℚ)) * (x default) ^ n := by
  rw [tupleEval_def, PowerSeries.felGenSeries_unique, _root_.PowerSeries.coeff_rescale,
    PowerSeries.coeff_dividedExp, mul_left_comm, ← map_mul]
  have hrat : (n ! : ℚ) * (1 / ((n + 1)! : ℚ)) = 1 / (n + 1 : ℚ) := by
    rw [_root_.Nat.factorial_succ, _root_.Nat.cast_mul, _root_.Nat.cast_add_one]
    have h1 : (n ! : ℚ) ≠ 0 := by positivity
    have h2 : ((n : ℚ) + 1) ≠ 0 := by positivity
    field_simp
  rw [hrat, mul_comm]

/-- **Logarithmic derivative recurrence** for Fel polynomial evaluations over any commutative
`ℚ`-algebra `R`: for all `n : ℕ`, `eval (n + 1) σ` equals
`(1 / 2) * σ 1 * eval n σ + ∑ m ∈ Icc 1 ((n + 1) / 2), choose n (2m - 1) * (B_{2m} / 2m) *
σ (2m) * eval (n + 1 - 2m) σ`. -/
theorem eval_succ_eq_add_sum_Icc {R : Type*} [CommRing R] [Algebra ℚ R] (n : ℕ)
    (σ : ℕ → R) :
    eval (n + 1) σ =
      algebraMap ℚ R (1 / 2) * σ 1 * eval n σ +
        ∑ m ∈ Finset.Icc 1 ((n + 1) / 2),
          algebraMap ℚ R ((n.choose (2 * m - 1) : ℚ) * bernoulli (2 * m) / (2 * m : ℚ)) *
            σ (2 * m) * eval (n + 1 - 2 * m) σ := by
  rw [eval_succ, Finset.sum_range_succ', add_comm]
  congr 1
  · simp [bernoulli'_one]
  · classical
    have hfilter :
        (∑ m ∈ Finset.range n,
          algebraMap ℚ R ((n.choose (m + 1) : ℚ) * bernoulli' (m + 1 + 1) /
            ((m + 1 : ℕ) + 1 : ℚ)) * σ (m + 1 + 1) * eval (n - (m + 1)) σ) =
          ∑ m ∈ (Finset.range n).filter Even,
            algebraMap ℚ R ((n.choose (m + 1) : ℚ) * bernoulli' (m + 1 + 1) /
              ((m + 1 : ℕ) + 1 : ℚ)) * σ (m + 1 + 1) * eval (n - (m + 1)) σ := by
      symm
      refine Finset.sum_filter_of_ne fun m _ hm ↦ ?_
      by_contra hnot
      have hodd : Odd (m + 1 + 1) := by
        rcases _root_.Nat.even_or_odd (m + 1 + 1) with ⟨k, hk⟩ | ho
        · exact absurd ⟨k - 1, by omega⟩ hnot
        · exact ho
      simp [bernoulli'_eq_zero_of_odd hodd (by omega)] at hm
    rw [hfilter]
    refine Finset.sum_nbij' (fun m ↦ m / 2 + 1) (fun k ↦ 2 * k - 2) ?_ ?_ ?_ ?_ ?_
    · intro m hm
      rw [Finset.mem_filter, Finset.mem_range] at hm
      rw [Finset.mem_Icc]
      exact ⟨by omega, by omega⟩
    · intro k hk
      rw [Finset.mem_Icc] at hk
      rw [Finset.mem_filter, Finset.mem_range]
      exact ⟨by omega, ⟨k - 1, by omega⟩⟩
    · intro m hm
      rw [Finset.mem_filter] at hm
      obtain ⟨k, rfl⟩ := hm.2
      omega
    · intro k hk
      rw [Finset.mem_Icc] at hk
      omega
    · intro m hm
      rw [Finset.mem_filter, Finset.mem_range] at hm
      obtain ⟨k, hk⟩ := hm.2
      have hk1 : m / 2 + 1 = k + 1 := by omega
      rw [hk1]
      have hsub1 : 2 * (k + 1) - 1 = m + 1 := by omega
      have hsub2 : 2 * (k + 1) = m + 1 + 1 := by omega
      have hsub3 : n + 1 - 2 * (k + 1) = n - (m + 1) := by omega
      have hcast : ((m + 1 : ℕ) + 1 : ℚ) = (2 * (k + 1 : ℕ) : ℚ) := by
        exact_mod_cast hsub2.symm
      rw [hsub1, hsub3, hsub2, bernoulli_eq_bernoulli'_of_ne_one (by omega), hcast]

/-- **Logarithmic derivative recurrence** for universal Fel polynomials in `MvPolynomial ℕ ℚ`:
`universal (n + 1)` equals `(1 / 2) • (X 1 * universal n) + ∑ m ∈ Icc 1 ((n + 1) / 2),`
`(choose n (2m - 1) * B_{2m} / 2m) • (X (2m) * universal (n + 1 - 2m))`. -/
theorem universal_succ_eq_add_sum_Icc (n : ℕ) :
    universal (n + 1) =
      (1 / 2 : ℚ) • (MvPolynomial.X 1 * universal n) +
        ∑ m ∈ Finset.Icc 1 ((n + 1) / 2),
          ((n.choose (2 * m - 1) : ℚ) * bernoulli (2 * m) / (2 * m : ℚ)) •
            (MvPolynomial.X (2 * m) * universal (n + 1 - 2 * m)) := by
  have h := eval_succ_eq_add_sum_Icc n (MvPolynomial.X : ℕ → MvPolynomial ℕ ℚ)
  have hev : ∀ k : ℕ, eval k (MvPolynomial.X : ℕ → MvPolynomial ℕ ℚ) = universal k :=
    fun k ↦ by rw [eval_def, MvPolynomial.aeval_X_left, AlgHom.id_apply]
  simp_rw [hev] at h
  rw [h]
  simp only [Algebra.smul_def, mul_assoc]

/-- **Even-variable support** of universal Fel polynomials: every variable `σ_i` appearing in
`PaperLib.FelPolynomial.universal n` satisfies `i = 1 ∨ Even i` and `1 ≤ i ≤ n`. -/
theorem mem_vars_universal (n : ℕ) :
    ∀ i ∈ (universal n).vars, (i = 1 ∨ Even i) ∧ 1 ≤ i ∧ i ≤ n := by
  classical
  induction n using _root_.Nat.strong_induction_on with
  | ind n ih =>
    rcases n with _ | n
    · simp [universal_zero]
    · intro i hi
      rw [universal_succ_eq_add_sum_Icc] at hi
      rcases Finset.mem_union.mp (MvPolynomial.vars_add_subset _ _ hi) with h1 | h2
      · rw [Algebra.smul_def] at h1
        rcases Finset.mem_union.mp (MvPolynomial.vars_mul _ _ h1) with hc | h1'
        · simp [MvPolynomial.vars_C] at hc
        · rcases Finset.mem_union.mp (MvPolynomial.vars_mul _ _ h1') with hx | hu
          · rw [MvPolynomial.vars_X, Finset.mem_singleton] at hx
            subst hx
            exact ⟨Or.inl rfl, le_rfl, by omega⟩
          · obtain ⟨hpar, hge, hle⟩ := ih n (_root_.Nat.lt_succ_self n) i hu
            exact ⟨hpar, hge, by omega⟩
      · obtain ⟨m, hm, him⟩ := Finset.mem_biUnion.mp (MvPolynomial.vars_sum_subset _ _ h2)
        rw [Finset.mem_Icc] at hm
        rw [Algebra.smul_def] at him
        rcases Finset.mem_union.mp (MvPolynomial.vars_mul _ _ him) with hc | him'
        · simp [MvPolynomial.vars_C] at hc
        · rcases Finset.mem_union.mp (MvPolynomial.vars_mul _ _ him') with hx | hu
          · rw [MvPolynomial.vars_X, Finset.mem_singleton] at hx
            subst hx
            exact ⟨Or.inr (even_two_mul m), by omega, by omega⟩
          · obtain ⟨hpar, hge, hle⟩ := ih (n + 1 - 2 * m) (by omega) i hu
            exact ⟨hpar, hge, by omega⟩

end TupleSymmetryAndRecurrence

section Witnesses

/-- Non-vacuity witness: Sylvester-wave Bernoulli umbra duality on `(3, 5)` at degree `2`. -/
private theorem bernoulliUmbraWave_two_witness :
    bernoulliUmbraWave 2 (![3, 5] : Fin 2 → ℚ) = 79 / 6 := by
  rw [bernoulliUmbraWave_eq_eval_signFlipSeq, eval_two]
  norm_num [Fin.sum_univ_two, signFlipSeq_one, signFlipSeq_of_two_le]

/-- Non-vacuity witness: zero-padding `(3, 5)` with `Fin 3` zeros preserves `tupleEval 2`. -/
private theorem tupleEval_sum_zero_witness :
    tupleEval 2 (Sum.elim (![3, 5] : Fin 2 → ℚ) (0 : Fin 3 → ℚ)) = 113 / 6 := by
  rw [tupleEval_sum_zero, ← eval_powerSum, eval_two]
  norm_num [Fin.sum_univ_two]

/-- Non-vacuity witness: singleton evaluation on `(2)` at degree `3` gives `2^3 / 4 = 2`. -/
private theorem tupleEval_unique_witness :
    tupleEval 3 (fun _ : Fin 1 ↦ (2 : ℚ)) = 2 := by
  rw [tupleEval_unique]
  norm_num

/-- Non-vacuity witness: odd-index Euler zigzag recursion on `(1, 2)` at degree `3`. -/
private theorem eval_three_zigzag_witness :
    eval 3 (fun k ↦ (1 : ℚ) ^ k + 2 ^ k) = 21 / 4 := by
  rw [eval_two_mul_add_one 1]
  norm_num [Finset.sum_range_succ, eval_one, eval_two]

end Witnesses

end PaperLib.FelPolynomial
