module

public import Mathlib.NumberTheory.Bernoulli
public import Mathlib.RingTheory.MvPolynomial.WeightedHomogeneous
public import TauCeti.RingTheory.PowerSeries.Derivative
public import TauCeti.RingTheory.PowerSeries.Log.Basic
public import TauCeti.RingTheory.PowerSeries.Log.Eval
public import TauCeti.RingTheory.PowerSeries.Log.PiTopology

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
# Fel Polynomials and Divided Exponential Generating Series

This module develops the foundational theory of divided exponential generating series, finite-tuple
Fel polynomial evaluations, alternating subset-sum power sums, and the universal Fel polynomials
$T_n(\sigma_1, \dots, \sigma_n)$ over arbitrary commutative $\mathbb{Q}$-algebras.

Given a commutative $\mathbb{Q}$-algebra $R$, the **divided exponential series** is
$$E_{\mathrm{div}}(X) = \frac{e^X - 1}{X} = \sum_{n \ge 0} \frac{X^n}{(n + 1)!} \in R⟦X⟧.$$
Its formal logarithm has rational coefficients $\log E_{\mathrm{div}}(X) = \sum_{k \ge 1}
\frac{B_k^+}{k \cdot k!} X^k$, where $B_k^+$ are the positive-sign Bernoulli numbers
(`bernoulli'`). Replacing each $k$-th power sum in $\prod_i E_{\mathrm{div}}(x_i X)$ by an
indeterminate $\sigma_k$ defines the **universal Fel polynomial**
$T_n \in \mathbb{Q}[\sigma_1, \sigma_2, \dots]$, which is weighted homogeneous of weight $n$ when
$\sigma_k$ has weight $k$, depends only on $\sigma_1$ and even-indexed variables $\sigma_{2m}$
with $2m \le n$, and satisfies a linear differential recurrence expressing $T_{n+1}$ in terms of
$T_0, \dots, T_n$.

## Main definitions

* `PaperLib.PowerSeries.dividedExp`: the divided exponential power series `∑ X^n / (n + 1)!`.
* `PaperLib.PowerSeries.felTupleA`: the finite-set product `∏ i ∈ s, rescale (x i) (dividedExp R)`.
* `PaperLib.PowerSeries.felGenSeries`: the `Fintype`-indexed series
  `∏ i, rescale (x i) (dividedExp R)`.
* `PaperLib.PowerSeries.felShiftedGenSeries`: the shifted series
  `bernoulliPowerSeries R * felGenSeries x`.
* `PaperLib.FelPolynomial.tupleEval`: the finite-tuple Fel value
  `n! * coeff n (felGenSeries x)`.
* `PaperLib.FelPolynomial.subsetPowerSum`: the alternating nonempty subset-sum power sum
  `∑ s ≠ ∅, (-1)^(s.card - 1) * (∑ i ∈ s, x i)^n`.
* `PaperLib.PowerSeries.felLogSeries`, `PaperLib.PowerSeries.felSeries`: the universal-type
  logarithm and exponential generating series specialized at an arbitrary sequence `σ : ℕ → R`.
* `PaperLib.PowerSeries.felUniversalLog`, `PaperLib.PowerSeries.felUniversalSeries`: the universal
  generating series over `MvPolynomial ℕ ℚ`.
* `PaperLib.FelPolynomial.universal`: the universal Fel polynomial `T_n ∈ MvPolynomial ℕ ℚ`.
* `PaperLib.FelPolynomial.eval`: evaluation `MvPolynomial.aeval σ (universal n)` at a sequence
  `σ : ℕ → R`.
* `PaperLib.FelPolynomial.deltaSeq`: the shifted half-scaled sequence `k ↦ (σ k - 1) / 2^k`.

## Main results

* `PaperLib.PowerSeries.X_mul_dividedExp_eq_exp_sub_one`,
  `PaperLib.PowerSeries.bernoulliPowerSeries_mul_dividedExp`: fundamental algebraic identities for
  `dividedExp`.
* `PaperLib.FelPolynomial.subsetPowerSum_eq_zero_of_lt_card`,
  `PaperLib.FelPolynomial.subsetPowerSum_card_add`: vanishing of alternating subset-sum power sums
  below the cardinality threshold and the exact Fel identity relating
  `subsetPowerSum (card ι + p) x` to `tupleEval p x`.
* `PaperLib.PowerSeries.logOf_dividedExp`: exact logarithmic expansion of `dividedExp` via
  `bernoulli'`.
* `PaperLib.FelPolynomial.eval_powerSum`, `PaperLib.FelPolynomial.isWeightedHomogeneous_universal`,
  `PaperLib.FelPolynomial.eval_congr`: specialization to finite-tuple power sums, weighted
  homogeneity, and even-variable truncation.
* `PaperLib.PowerSeries.felSeries_sub_one`, `PaperLib.FelPolynomial.eval_deltaSeq`: the
  Bernoulli-shift and `deltaSeq` avatar identities.
* `PaperLib.FelPolynomial.eval_succ`, `PaperLib.FelPolynomial.universal_zero` through
  `PaperLib.FelPolynomial.universal_seven`, `PaperLib.FelPolynomial.eval_zero` through
  `PaperLib.FelPolynomial.eval_seven`: the differential recurrence and explicit closed forms for
  `T_0` through `T_7`.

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
* V. G. Kupriyanov, M. A. Kurkov, P. Vitale, *Lie-Poisson gauge theories and $\kappa$-Minkowski
  electrodynamics*, arXiv:2304.04857 (2023) (source licensed under CC BY 4.0).
-/

public section

open scoped Nat

namespace PaperLib.PowerSeries

open _root_.PowerSeries

section DividedExp

variable (R : Type*) [CommRing R] [Algebra ℚ R]

/-- The **divided exponential power series** `(exp X - 1) / X = ∑_{n ≥ 0} Xⁿ / (n + 1)!` over a
commutative `ℚ`-algebra `R`. -/
def dividedExp : R⟦X⟧ :=
  mk fun n ↦ algebraMap ℚ R (1 / ((n + 1)! : ℚ))

variable {R}

/-- Definitional expansion of `PaperLib.PowerSeries.dividedExp`. -/
theorem dividedExp_def :
    dividedExp R = mk fun n ↦ algebraMap ℚ R (1 / ((n + 1)! : ℚ)) := by
  rw [dividedExp]

@[simp, grind =]
theorem coeff_dividedExp (n : ℕ) :
    coeff n (dividedExp R) = algebraMap ℚ R (1 / ((n + 1)! : ℚ)) := by
  rw [dividedExp, coeff_mk]

@[simp, grind =]
theorem constantCoeff_dividedExp : constantCoeff (dividedExp R) = 1 := by
  rw [← coeff_zero_eq_constantCoeff_apply, coeff_dividedExp]
  simp

/-- The divided exponential series has constant coefficient `1`, hence is a unit in `R⟦X⟧`. -/
theorem isUnit_dividedExp : IsUnit (dividedExp R) :=
  isUnit_iff_constantCoeff.mpr (by simp)

@[simp]
theorem map_dividedExp {S : Type*} [CommRing S] [Algebra ℚ S] (f : R →+* S) :
    map f (dividedExp R) = dividedExp S := by
  ext n
  simp [RingHom.map_rat_algebraMap]

variable (R) in
/-- Multiplying the divided exponential series by `X` recovers `exp R - 1`. -/
theorem X_mul_dividedExp_eq_exp_sub_one : X * dividedExp R = exp R - 1 := by
  ext (_ | n) <;> simp [coeff_succ_X_mul]

variable (R) in
/-- The Bernoulli power series is the multiplicative inverse of the divided exponential series:
`bernoulliPowerSeries R * dividedExp R = 1`. -/
theorem bernoulliPowerSeries_mul_dividedExp : bernoulliPowerSeries R * dividedExp R = 1 := by
  refine mul_X_cancel ?_
  calc
    (bernoulliPowerSeries R * dividedExp R) * X =
        bernoulliPowerSeries R * (X * dividedExp R) := by ring
    _ = bernoulliPowerSeries R * (exp R - 1) := by rw [X_mul_dividedExp_eq_exp_sub_one]
    _ = 1 * X := by rw [bernoulliPowerSeries_mul_exp_sub_one, one_mul]

variable (R) in
/-- The divided exponential series times the Bernoulli power series equals `1`. -/
theorem dividedExp_mul_bernoulliPowerSeries : dividedExp R * bernoulliPowerSeries R = 1 := by
  rw [mul_comm, bernoulliPowerSeries_mul_dividedExp]

/-- Product of `dividedExp` with the Todd series `bernoulli'PowerSeries`:
`bernoulli'PowerSeries R * dividedExp R = exp R`. -/
theorem bernoulli'PowerSeries_mul_dividedExp :
    bernoulli'PowerSeries R * dividedExp R = exp R := by
  refine mul_X_cancel ?_
  calc
    (bernoulli'PowerSeries R * dividedExp R) * X =
        bernoulli'PowerSeries R * (X * dividedExp R) := by ring
    _ = bernoulli'PowerSeries R * (exp R - 1) := by rw [X_mul_dividedExp_eq_exp_sub_one]
    _ = exp R * X := by rw [bernoulli'PowerSeries_mul_exp_sub_one, mul_comm]

end DividedExp

section TupleSeries

variable {R : Type*} [CommRing R] [Algebra ℚ R]

/-- The generating series `∏ i ∈ s, (exp (x i * X) - 1) / (x i * X)` over a finite index set `s`.
-/
noncomputable def felTupleA {ι : Type*} (s : Finset ι) (x : ι → R) : R⟦X⟧ :=
  ∏ i ∈ s, rescale (x i) (dividedExp R)

/-- Definitional expansion of `PaperLib.PowerSeries.felTupleA`. -/
theorem felTupleA_def {ι : Type*} (s : Finset ι) (x : ι → R) :
    felTupleA s x = ∏ i ∈ s, rescale (x i) (dividedExp R) := by
  rw [felTupleA]

@[simp]
theorem felTupleA_empty {ι : Type*} (x : ι → R) : felTupleA (∅ : Finset ι) x = 1 := by
  simp [felTupleA]

@[simp]
theorem felTupleA_singleton {ι : Type*} (i : ι) (x : ι → R) :
    felTupleA {i} x = rescale (x i) (dividedExp R) := by
  simp [felTupleA]

/-- Insertion formula for `PaperLib.PowerSeries.felTupleA` when `i ∉ s`. -/
theorem felTupleA_insert {ι : Type*} [DecidableEq ι] {s : Finset ι} {i : ι} (hi : i ∉ s)
    (x : ι → R) :
    felTupleA (insert i s) x = rescale (x i) (dividedExp R) * felTupleA s x := by
  simp [felTupleA, Finset.prod_insert hi]

@[simp]
theorem constantCoeff_felTupleA {ι : Type*} (s : Finset ι) (x : ι → R) :
    constantCoeff (felTupleA s x) = 1 := by
  simp [felTupleA]

/-- The finite-set Fel generating series is a unit in `R⟦X⟧`. -/
theorem isUnit_felTupleA {ι : Type*} (s : Finset ι) (x : ι → R) : IsUnit (felTupleA s x) :=
  isUnit_iff_constantCoeff.mpr (by simp)

@[simp]
theorem map_felTupleA {S : Type*} [CommRing S] [Algebra ℚ S] (f : R →+* S) {ι : Type*}
    (s : Finset ι) (x : ι → R) :
    map f (felTupleA s x) = felTupleA s (f ∘ x) := by
  rw [felTupleA, felTupleA, map_prod]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  rw [← rescale_map, map_dividedExp]
  rfl

/-- Rescaling a tuple by `c` rescales the variable of `felTupleA s` by `c`. -/
theorem felTupleA_smul {ι : Type*} (s : Finset ι) (c : R) (x : ι → R) :
    felTupleA s (c • x) = rescale c (felTupleA s x) := by
  simp only [felTupleA, map_prod, Pi.smul_apply, smul_eq_mul]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  rw [mul_comm, rescale_rescale]

/-- The `Fintype`-indexed Fel generating series `∏ i, (exp (x i * X) - 1) / (x i * X)`. -/
noncomputable def felGenSeries {ι : Type*} [Fintype ι] (x : ι → R) : R⟦X⟧ :=
  ∏ i, rescale (x i) (dividedExp R)

/-- Definitional expansion of `PaperLib.PowerSeries.felGenSeries`. -/
theorem felGenSeries_def {ι : Type*} [Fintype ι] (x : ι → R) :
    felGenSeries x = ∏ i, rescale (x i) (dividedExp R) := by
  rw [felGenSeries]

/-- `felGenSeries x` agrees with `felTupleA Finset.univ x`. -/
theorem felGenSeries_eq_felTupleA {ι : Type*} [Fintype ι] (x : ι → R) :
    felGenSeries x = felTupleA Finset.univ x := by
  rw [felGenSeries, felTupleA]

@[simp]
theorem constantCoeff_felGenSeries {ι : Type*} [Fintype ι] (x : ι → R) :
    constantCoeff (felGenSeries x) = 1 := by
  simp [felGenSeries]

/-- The `Fintype`-indexed Fel generating series is a unit in `R⟦X⟧`. -/
theorem isUnit_felGenSeries {ι : Type*} [Fintype ι] (x : ι → R) : IsUnit (felGenSeries x) :=
  isUnit_iff_constantCoeff.mpr (by simp)

@[simp]
theorem felGenSeries_empty {ι : Type*} [Fintype ι] [IsEmpty ι] (x : ι → R) :
    felGenSeries x = 1 := by
  simp [felGenSeries]

/-- Permutation invariance of `PaperLib.PowerSeries.felGenSeries`. -/
theorem felGenSeries_comp_equiv {ι ι' : Type*} [Fintype ι] [Fintype ι'] (e : ι' ≃ ι)
    (x : ι → R) :
    felGenSeries (x ∘ e) = felGenSeries x := by
  simpa [felGenSeries] using Equiv.prod_comp e (fun i ↦ rescale (x i) (dividedExp R))

/-- Rescaling `x` by `c` rescales the variable of `felGenSeries` by `c`. -/
theorem felGenSeries_smul {ι : Type*} [Fintype ι] (c : R) (x : ι → R) :
    felGenSeries (c • x) = rescale c (felGenSeries x) := by
  simpa [felGenSeries_eq_felTupleA] using felTupleA_smul Finset.univ c x

@[simp]
theorem map_felGenSeries {S : Type*} [CommRing S] [Algebra ℚ S] (f : R →+* S) {ι : Type*}
    [Fintype ι] (x : ι → R) :
    map f (felGenSeries x) = felGenSeries (f ∘ x) := by
  simp [felGenSeries_eq_felTupleA]

/-- The Bernoulli-shifted Fel generating series `bernoulliPowerSeries R * felGenSeries x`. -/
noncomputable def felShiftedGenSeries {ι : Type*} [Fintype ι] (x : ι → R) : R⟦X⟧ :=
  bernoulliPowerSeries R * felGenSeries x

/-- Definitional expansion of `PaperLib.PowerSeries.felShiftedGenSeries`. -/
theorem felShiftedGenSeries_def {ι : Type*} [Fintype ι] (x : ι → R) :
    felShiftedGenSeries x = bernoulliPowerSeries R * felGenSeries x := by
  rw [felShiftedGenSeries]

@[simp]
theorem constantCoeff_felShiftedGenSeries {ι : Type*} [Fintype ι] (x : ι → R) :
    constantCoeff (felShiftedGenSeries x) = 1 := by
  simp [felShiftedGenSeries, bernoulliPowerSeries]

/-- Permutation invariance of `PaperLib.PowerSeries.felShiftedGenSeries`. -/
theorem felShiftedGenSeries_comp_equiv {ι ι' : Type*} [Fintype ι] [Fintype ι'] (e : ι' ≃ ι)
    (x : ι → R) :
    felShiftedGenSeries (x ∘ e) = felShiftedGenSeries x := by
  simp [felShiftedGenSeries, felGenSeries_comp_equiv]

/-- When an index `i₀` has entry `1`, the Bernoulli shift cancels the `i₀`-th divided exponential
factor in `felShiftedGenSeries`. -/
theorem felShiftedGenSeries_eq_felTupleA_erase {ι : Type*} [Fintype ι] [DecidableEq ι]
    (x : ι → R) {i₀ : ι} (hx : x i₀ = 1) :
    felShiftedGenSeries x = felTupleA (Finset.univ.erase i₀) x := by
  conv_lhs =>
    rw [felShiftedGenSeries, felGenSeries_eq_felTupleA, ← Finset.insert_erase (Finset.mem_univ i₀)]
  rw [felTupleA_insert (Finset.notMem_erase i₀ _), hx, rescale_one, RingHom.id_apply,
    ← mul_assoc, bernoulliPowerSeries_mul_dividedExp, one_mul]

end TupleSeries

end PaperLib.PowerSeries

namespace PaperLib.FelPolynomial

section TupleEval

variable {R : Type*} [CommRing R] [Algebra ℚ R]

/-- The **finite-tuple Fel polynomial evaluation** `T_n(x) = n! · [Xⁿ] ∏_i E_div(x_i X)`. -/
noncomputable def tupleEval {ι : Type*} [Fintype ι] (n : ℕ) (x : ι → R) : R :=
  algebraMap ℚ R (n ! : ℚ) * _root_.PowerSeries.coeff n (PaperLib.PowerSeries.felGenSeries x)

/-- Definitional expansion of `PaperLib.FelPolynomial.tupleEval`. -/
theorem tupleEval_def {ι : Type*} [Fintype ι] (n : ℕ) (x : ι → R) :
    tupleEval n x =
      algebraMap ℚ R (n ! : ℚ) *
        _root_.PowerSeries.coeff n (PaperLib.PowerSeries.felGenSeries x) := by
  rw [tupleEval]

@[simp, grind =]
theorem tupleEval_zero {ι : Type*} [Fintype ι] (x : ι → R) : tupleEval 0 x = 1 := by
  simp [tupleEval]

@[simp, grind =]
theorem tupleEval_of_isEmpty {ι : Type*} [Fintype ι] [IsEmpty ι] (n : ℕ) (x : ι → R) :
    tupleEval n x = if n = 0 then 1 else 0 := by
  cases n <;> simp [tupleEval]

/-- Permutation invariance of `PaperLib.FelPolynomial.tupleEval`. -/
theorem tupleEval_comp_equiv {ι ι' : Type*} [Fintype ι] [Fintype ι'] (e : ι' ≃ ι) (n : ℕ)
    (x : ι → R) :
    tupleEval n (x ∘ e) = tupleEval n x := by
  simp [tupleEval, PaperLib.PowerSeries.felGenSeries_comp_equiv]

/-- Homogeneity of `PaperLib.FelPolynomial.tupleEval` under scaling `x ↦ c • x`. -/
theorem tupleEval_smul {ι : Type*} [Fintype ι] (n : ℕ) (c : R) (x : ι → R) :
    tupleEval n (c • x) = c ^ n * tupleEval n x := by
  simp only [tupleEval, PaperLib.PowerSeries.felGenSeries_smul, _root_.PowerSeries.coeff_rescale]
  ring

/-- Functoriality of `PaperLib.FelPolynomial.tupleEval` under ring maps between commutative
`ℚ`-algebras. -/
theorem map_tupleEval {S : Type*} [CommRing S] [Algebra ℚ S] (f : R →+* S) {ι : Type*}
    [Fintype ι] (n : ℕ) (x : ι → R) :
    f (tupleEval n x) = tupleEval n (f ∘ x) := by
  simp [tupleEval, ← _root_.PowerSeries.coeff_map]

end TupleEval

section SubsetPowerSum

/-- The **alternating nonempty subset-sum power sum**
`∑_{∅ ≠ s ⊆ univ} (-1)^(s.card - 1) (∑_{i ∈ s} x_i)^n`, defined over any commutative ring `R`. -/
noncomputable def subsetPowerSum {ι R : Type*} [Fintype ι] [CommRing R] (n : ℕ) (x : ι → R) : R :=
  by classical
    exact ∑ s ∈ Finset.univ.powerset.erase ∅, (-1 : R) ^ (s.card - 1) * (∑ i ∈ s, x i) ^ n

/-- Definitional expansion of `PaperLib.FelPolynomial.subsetPowerSum`. -/
theorem subsetPowerSum_def {ι R : Type*} [Fintype ι] [DecidableEq ι] [CommRing R]
    (n : ℕ) (x : ι → R) :
    subsetPowerSum n x =
      ∑ s ∈ Finset.univ.powerset.erase ∅, (-1 : R) ^ (s.card - 1) * (∑ i ∈ s, x i) ^ n := by
  rw [subsetPowerSum]
  convert rfl

@[simp, grind =]
theorem subsetPowerSum_empty {ι R : Type*} [Fintype ι] [IsEmpty ι] [CommRing R]
    (n : ℕ) (x : ι → R) :
    subsetPowerSum n x = 0 := by
  classical
  simp [subsetPowerSum_def, Finset.univ_eq_empty]

@[simp]
theorem subsetPowerSum_zero {ι R : Type*} [Fintype ι] [CommRing R] (x : ι → R) :
    subsetPowerSum 0 x = if 0 < Fintype.card ι then 1 else 0 := by
  classical
  split_ifs with hι
  · have hne : Nonempty ι := Fintype.card_pos_iff.mp hι
    have hsum : (∑ s ∈ (Finset.univ : Finset ι).powerset, (-1 : R) ^ s.card) = 0 := by
      have hprod : (∏ _i : ι, (1 + (-1 : R))) = 0 := by
        obtain ⟨i₀⟩ := hne
        exact Finset.prod_eq_zero (Finset.mem_univ i₀) (by simp)
      rw [← hprod, Finset.prod_one_add]
      refine Finset.sum_congr rfl fun s _ ↦ ?_
      rw [Finset.prod_const]
    have hmem : (∅ : Finset ι) ∈ (Finset.univ : Finset ι).powerset :=
      Finset.mem_powerset.mpr (Finset.empty_subset _)
    rw [← Finset.add_sum_erase _ _ hmem] at hsum
    simp only [Finset.card_empty, pow_zero] at hsum
    rw [subsetPowerSum_def]
    have hneg : ∀ s ∈ (Finset.univ : Finset ι).powerset.erase ∅,
        (-1 : R) ^ (s.card - 1) * (∑ i ∈ s, x i) ^ 0 = -((-1 : R) ^ s.card) := by
      intro s hs
      have hsne : s ≠ ∅ := (Finset.mem_erase.mp hs).1
      have hpos : 0 < s.card := Finset.card_pos.mpr (Finset.ne_empty_iff_nonempty.mp hsne)
      have hp : (-1 : R) ^ s.card = -((-1 : R) ^ (s.card - 1)) := by
        simpa [Nat.sub_add_cancel hpos] using pow_succ' (-1 : R) (s.card - 1)
      rw [pow_zero, mul_one, hp, neg_neg]
    rw [Finset.sum_congr rfl hneg, Finset.sum_neg_distrib]
    linear_combination -hsum
  · have hEmp : IsEmpty ι := Fintype.card_eq_zero_iff.mp (Nat.eq_zero_of_not_pos hι)
    exact @subsetPowerSum_empty ι R _ hEmp _ 0 x

/-- Permutation invariance of `PaperLib.FelPolynomial.subsetPowerSum`. -/
theorem subsetPowerSum_comp_equiv {ι ι' R : Type*} [Fintype ι] [Fintype ι'] [CommRing R]
    (e : ι' ≃ ι) (n : ℕ) (x : ι → R) :
    subsetPowerSum n (x ∘ e) = subsetPowerSum n x := by
  classical
  simp only [subsetPowerSum_def]
  refine Finset.sum_bij (fun s _ ↦ s.map e.toEmbedding) ?_ ?_ ?_ ?_
  · intro s hs
    simp only [Finset.mem_erase, Finset.mem_powerset, Finset.subset_univ, and_true, ne_eq] at hs ⊢
    simpa [Finset.map_eq_empty] using hs
  · intro s₁ _ s₂ _ h
    exact Finset.map_injective e.toEmbedding h
  · intro t ht
    refine ⟨t.map e.symm.toEmbedding, ?_, ?_⟩
    · simp only [Finset.mem_erase, Finset.mem_powerset, Finset.subset_univ, and_true, ne_eq] at ht ⊢
      simpa [Finset.map_eq_empty] using ht
    · ext i
      simp
  · intro s _
    simp [Finset.sum_map]

/-- Functoriality of `PaperLib.FelPolynomial.subsetPowerSum` under ring homomorphisms. -/
theorem map_subsetPowerSum {ι R S : Type*} [Fintype ι] [CommRing R] [CommRing S] (f : R →+* S)
    (n : ℕ) (x : ι → R) :
    f (subsetPowerSum n x) = subsetPowerSum n (f ∘ x) := by
  classical
  simp [subsetPowerSum_def, map_sum]

end SubsetPowerSum

end PaperLib.FelPolynomial

namespace PaperLib.PowerSeries

open _root_.PowerSeries

section SubsetSumIdentities

variable {R : Type*} [CommRing R] [Algebra ℚ R]

/-- Product-of-divided-exponentials identity:
`C (∏ i, x i) * X ^ card ι * felGenSeries x = ∏ i, (exp (x i * X) - 1)`. -/
theorem prod_rescale_X_mul_felGenSeries {ι : Type*} [Fintype ι] (x : ι → R) :
    C (∏ i, x i) * X ^ Fintype.card ι * felGenSeries x = ∏ i, (rescale (x i) (exp R) - 1) := by
  have hpref : C (∏ i, x i) * X ^ Fintype.card ι = ∏ i : ι, (C (x i) * X) := by
    rw [Finset.prod_mul_distrib, map_prod, Finset.prod_const, Finset.card_univ]
  rw [hpref, felGenSeries_def, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  rw [← rescale_X (x i), ← map_mul, X_mul_dividedExp_eq_exp_sub_one, map_sub, map_one]

/-- Exponential product expansion over any finite subset `t`:
`∏ i ∈ t, (1 - exp (x i * X)) = ∑ s ⊆ t, (-1)^s.card * exp ((∑ i ∈ s, x i) * X)`. -/
private theorem prod_one_sub_rescale_exp_finset {ι : Type*} (t : Finset ι) (x : ι → R) :
    ∏ i ∈ t, (1 - rescale (x i) (exp R)) =
      ∑ s ∈ t.powerset, (-1 : R⟦X⟧) ^ s.card * rescale (∑ i ∈ s, x i) (exp R) := by
  classical
  induction t using Finset.induction_on with
  | empty => simp [rescale_zero]
  | @insert a t ha ih =>
    rw [Finset.prod_insert ha, ih, sub_mul, one_mul, Finset.mul_sum, Finset.powerset_insert,
      Finset.sum_union, Finset.sum_image]
    · have hterm : ∀ s ∈ t.powerset,
          rescale (x a) (exp R) * ((-1 : R⟦X⟧) ^ s.card * rescale (∑ i ∈ s, x i) (exp R)) =
            -((-1 : R⟦X⟧) ^ (insert a s).card * rescale (∑ i ∈ insert a s, x i) (exp R)) := by
        intro s hs
        have has : a ∉ s := fun h ↦ ha (Finset.mem_powerset.mp hs h)
        rw [Finset.card_insert_of_notMem has, Finset.sum_insert has, pow_succ,
          ← exp_mul_exp_eq_exp_add]
        ring
      rw [Finset.sum_congr rfl hterm, Finset.sum_neg_distrib, sub_neg_eq_add]
    · intro s₁ hs₁ s₂ hs₂ h
      have h₁ : a ∉ s₁ := fun h' ↦ ha (Finset.mem_powerset.mp hs₁ h')
      have h₂ : a ∉ s₂ := fun h' ↦ ha (Finset.mem_powerset.mp hs₂ h')
      have herase := congrArg (fun u : Finset ι ↦ u.erase a) h
      simpa [Finset.erase_insert h₁, Finset.erase_insert h₂] using herase
    · refine Finset.disjoint_left.mpr fun s hs₁ hs₂ ↦ ?_
      obtain ⟨s', _, rfl⟩ := Finset.mem_image.mp hs₂
      exact ha (Finset.mem_powerset.mp hs₁ (Finset.mem_insert_self a s'))

/-- Exponential product expansion:
`∏ i, (1 - exp (x i * X)) = ∑ s ⊆ univ, (-1)^s.card * exp ((∑ i ∈ s, x i) * X)`. -/
theorem prod_one_sub_rescale_exp {ι : Type*} [Fintype ι] (x : ι → R) :
    ∏ i, (1 - rescale (x i) (exp R)) =
      ∑ s ∈ Finset.univ.powerset, (-1 : R⟦X⟧) ^ s.card * rescale (∑ i ∈ s, x i) (exp R) :=
  prod_one_sub_rescale_exp_finset Finset.univ x

/-- Coefficient formula for `∏ i, (exp (x i * X) - 1)` at positive degrees `1 ≤ n`:
`[Xⁿ] ∏ i, (exp (x i * X) - 1) = (-1)^(card ι + 1) / n! * subsetPowerSum n x`. -/
theorem coeff_prod_rescale_exp_sub_one {ι : Type*} [Fintype ι] (x : ι → R) {n : ℕ}
    (hn : 1 ≤ n) :
    coeff n (∏ i, (rescale (x i) (exp R) - 1)) =
      (-1 : R) ^ (Fintype.card ι + 1) * algebraMap ℚ R (1 / (n ! : ℚ)) *
        PaperLib.FelPolynomial.subsetPowerSum n x := by
  classical
  have hflip : (∏ i : ι, (rescale (x i) (exp R) - 1)) =
      (-1 : R⟦X⟧) ^ Fintype.card ι * ∏ i, (1 - rescale (x i) (exp R)) := by
    calc
      (∏ i : ι, (rescale (x i) (exp R) - 1)) =
          ∏ i : ι, ((-1 : R⟦X⟧) * (1 - rescale (x i) (exp R))) :=
        Finset.prod_congr rfl fun i _ ↦ by ring
      _ = (-1 : R⟦X⟧) ^ Fintype.card ι * ∏ i, (1 - rescale (x i) (exp R)) := by
        rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ]
  rw [hflip, prod_one_sub_rescale_exp]
  have hneg : ((-1 : R⟦X⟧) ^ Fintype.card ι) = C ((-1 : R) ^ Fintype.card ι) := by
    rw [map_pow, map_neg, map_one]
  rw [hneg, coeff_C_mul, map_sum]
  have hmem : (∅ : Finset ι) ∈ (Finset.univ : Finset ι).powerset :=
    Finset.mem_powerset.mpr (Finset.empty_subset _)
  rw [← Finset.add_sum_erase _ _ hmem]
  have hzero : coeff n ((-1 : R⟦X⟧) ^ (∅ : Finset ι).card *
      rescale (∑ i ∈ (∅ : Finset ι), x i) (exp R)) = 0 := by
    simp only [Finset.card_empty, pow_zero, one_mul, Finset.sum_empty, rescale_zero,
      constantCoeff_exp, RingHom.coe_comp, Function.comp_apply, map_one]
    rw [coeff_one, ite_eq_right (by omega)]
  rw [hzero, zero_add, PaperLib.FelPolynomial.subsetPowerSum_def, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun s hs ↦ ?_
  have hsne : s ≠ ∅ := (Finset.mem_erase.mp hs).1
  have hspos : 0 < s.card := Finset.card_pos.mpr (Finset.ne_empty_iff_nonempty.mp hsne)
  have hpow : ((-1 : R⟦X⟧) ^ s.card) = C ((-1 : R) ^ s.card) := by rw [map_pow, map_neg, map_one]
  rw [hpow, coeff_C_mul, coeff_rescale, coeff_exp]
  have hsign : (-1 : R) ^ Fintype.card ι * (-1 : R) ^ s.card =
      (-1 : R) ^ (Fintype.card ι + 1) * (-1 : R) ^ (s.card - 1) := by
    rw [pow_succ, mul_assoc]
    congr 1
    simpa [Nat.sub_add_cancel hspos] using pow_succ' (-1 : R) (s.card - 1)
  calc
    (-1 : R) ^ Fintype.card ι *
        ((-1 : R) ^ s.card * ((∑ i ∈ s, x i) ^ n * algebraMap ℚ R (1 / (n ! : ℚ)))) =
        ((-1 : R) ^ Fintype.card ι * (-1 : R) ^ s.card) * algebraMap ℚ R (1 / (n ! : ℚ)) *
          (∑ i ∈ s, x i) ^ n := by ring
    _ = (-1 : R) ^ (Fintype.card ι + 1) * algebraMap ℚ R (1 / (n ! : ℚ)) *
        ((-1 : R) ^ (s.card - 1) * (∑ i ∈ s, x i) ^ n) := by rw [hsign]; ring

end SubsetSumIdentities

end PaperLib.PowerSeries

namespace PaperLib.FelPolynomial

section FelIdentity

/-- Over any commutative ring `R`, the alternating nonempty subset-sum power sum vanishes for all
exponents `1 ≤ n < Fintype.card ι`. -/
theorem subsetPowerSum_eq_zero_of_lt_card {ι R : Type*} [Fintype ι] [CommRing R]
    (x : ι → R) {n : ℕ} (hn₁ : 1 ≤ n) (hn₂ : n < Fintype.card ι) :
    subsetPowerSum n x = 0 := by
  have hQ : subsetPowerSum n (MvPolynomial.X : ι → MvPolynomial ι ℚ) = 0 := by
    have hprod := PaperLib.PowerSeries.prod_rescale_X_mul_felGenSeries
      (MvPolynomial.X : ι → MvPolynomial ι ℚ)
    have hcoeff : _root_.PowerSeries.coeff n
        (_root_.PowerSeries.C (∏ i, (MvPolynomial.X i : MvPolynomial ι ℚ)) *
          _root_.PowerSeries.X ^ Fintype.card ι *
          PaperLib.PowerSeries.felGenSeries (MvPolynomial.X : ι → MvPolynomial ι ℚ)) = 0 := by
      rw [mul_assoc, _root_.PowerSeries.coeff_C_mul, _root_.PowerSeries.coeff_X_pow_mul']
      simp [hn₂.not_ge]
    rw [hprod, PaperLib.PowerSeries.coeff_prod_rescale_exp_sub_one _ hn₁] at hcoeff
    have hu₁ : IsUnit ((-1 : MvPolynomial ι ℚ) ^ (Fintype.card ι + 1)) :=
      isUnit_one.neg.pow _
    have hu₂ : IsUnit (algebraMap ℚ (MvPolynomial ι ℚ) (1 / (n ! : ℚ))) :=
      IsUnit.map _ (isUnit_iff_ne_zero.mpr (by positivity))
    exact (hu₁.mul hu₂).mul_right_eq_zero.mp hcoeff
  have hZ : MvPolynomial.map (Int.castRingHom ℚ)
      (subsetPowerSum n (MvPolynomial.X : ι → MvPolynomial ι ℤ)) = 0 := by
    have hmap : MvPolynomial.map (Int.castRingHom ℚ)
        (subsetPowerSum n (MvPolynomial.X : ι → MvPolynomial ι ℤ)) =
        subsetPowerSum n (MvPolynomial.X : ι → MvPolynomial ι ℚ) := by
      rw [map_subsetPowerSum]
      congr 1
      ext i
      simp
    rwa [hmap]
  have hZ0 : subsetPowerSum n (MvPolynomial.X : ι → MvPolynomial ι ℤ) = 0 :=
    MvPolynomial.map_injective (Int.castRingHom ℚ) Int.cast_injective (by simpa using hZ)
  have hev := congrArg (MvPolynomial.eval₂Hom (Int.castRingHom R) x) hZ0
  rw [map_subsetPowerSum, map_zero] at hev
  simpa [Function.comp_def] using hev

/-- **Fel's subset-sum identity** in denominator-free form: for `0 < Fintype.card ι + p`,
`subsetPowerSum (card ι + p) x` equals
`(-1)^(card ι + 1) * ((card ι + p)! / p!) * (∏ i, x i) * tupleEval p x`. -/
theorem subsetPowerSum_card_add {ι R : Type*} [Fintype ι] [CommRing R] [Algebra ℚ R]
    {p : ℕ} (hp : 0 < Fintype.card ι + p) (x : ι → R) :
    subsetPowerSum (Fintype.card ι + p) x =
      (-1 : R) ^ (Fintype.card ι + 1) *
        algebraMap ℚ R (((Fintype.card ι + p)! : ℚ) / (p ! : ℚ)) *
        (∏ i, x i) * tupleEval p x := by
  have hprod := congrArg (_root_.PowerSeries.coeff (Fintype.card ι + p))
    (PaperLib.PowerSeries.prod_rescale_X_mul_felGenSeries x)
  rw [PaperLib.PowerSeries.coeff_prod_rescale_exp_sub_one x hp] at hprod
  have hleft : _root_.PowerSeries.coeff (Fintype.card ι + p)
      (_root_.PowerSeries.C (∏ i, x i) * _root_.PowerSeries.X ^ Fintype.card ι *
        PaperLib.PowerSeries.felGenSeries x) =
      (∏ i, x i) * _root_.PowerSeries.coeff p (PaperLib.PowerSeries.felGenSeries x) := by
    rw [mul_assoc, _root_.PowerSeries.coeff_C_mul, _root_.PowerSeries.coeff_X_pow_mul']
    simp
  rw [hleft] at hprod
  have hmul := congrArg
    (fun r ↦ (-1 : R) ^ (Fintype.card ι + 1) * algebraMap ℚ R ((Fintype.card ι + p)! : ℚ) * r)
    hprod
  have hsign : (-1 : R) ^ (Fintype.card ι + 1) * (-1 : R) ^ (Fintype.card ι + 1) = 1 := by
    rw [← mul_pow, neg_one_mul, neg_neg, one_pow]
  have hfact : algebraMap ℚ R ((Fintype.card ι + p)! : ℚ) *
      algebraMap ℚ R (1 / ((Fintype.card ι + p)! : ℚ)) = 1 := by
    rw [← map_mul, mul_one_div_cancel (by positivity), map_one]
  have hLHS : (-1 : R) ^ (Fintype.card ι + 1) * algebraMap ℚ R ((Fintype.card ι + p)! : ℚ) *
      ((-1 : R) ^ (Fintype.card ι + 1) * algebraMap ℚ R (1 / ((Fintype.card ι + p)! : ℚ)) *
        subsetPowerSum (Fintype.card ι + p) x) =
      subsetPowerSum (Fintype.card ι + p) x := by
    calc
      _ = ((-1 : R) ^ (Fintype.card ι + 1) * (-1 : R) ^ (Fintype.card ι + 1)) *
          (algebraMap ℚ R ((Fintype.card ι + p)! : ℚ) *
            algebraMap ℚ R (1 / ((Fintype.card ι + p)! : ℚ))) *
          subsetPowerSum (Fintype.card ι + p) x := by ring
      _ = subsetPowerSum (Fintype.card ι + p) x := by rw [hsign, hfact, one_mul, one_mul]
  have hcoeff : _root_.PowerSeries.coeff p (PaperLib.PowerSeries.felGenSeries x) =
      algebraMap ℚ R (1 / (p ! : ℚ)) * tupleEval p x := by
    rw [tupleEval_def, ← mul_assoc, ← map_mul, one_div_mul_cancel (by positivity), map_one, one_mul]
  have hdiv : algebraMap ℚ R ((Fintype.card ι + p)! : ℚ) * algebraMap ℚ R (1 / (p ! : ℚ)) =
      algebraMap ℚ R (((Fintype.card ι + p)! : ℚ) / (p ! : ℚ)) := by
    rw [← map_mul, mul_one_div]
  rw [← hLHS, ← hmul, hcoeff]
  calc
    (-1 : R) ^ (Fintype.card ι + 1) * algebraMap ℚ R ((Fintype.card ι + p)! : ℚ) *
        ((∏ i, x i) * (algebraMap ℚ R (1 / (p ! : ℚ)) * tupleEval p x)) =
        (-1 : R) ^ (Fintype.card ι + 1) *
          (algebraMap ℚ R ((Fintype.card ι + p)! : ℚ) * algebraMap ℚ R (1 / (p ! : ℚ))) *
          (∏ i, x i) * tupleEval p x := by ring
    _ = _ := by rw [hdiv]

/-- Fel's subset-sum identity for any `p : ℕ` when the index type `ι` is nonempty. -/
theorem subsetPowerSum_card_add_of_nonempty {ι R : Type*} [Fintype ι] [Nonempty ι]
    [CommRing R] [Algebra ℚ R] (p : ℕ) (x : ι → R) :
    subsetPowerSum (Fintype.card ι + p) x =
      (-1 : R) ^ (Fintype.card ι + 1) *
        algebraMap ℚ R (((Fintype.card ι + p)! : ℚ) / (p ! : ℚ)) *
        (∏ i, x i) * tupleEval p x :=
  subsetPowerSum_card_add (Nat.add_pos_left Fintype.card_pos p) x

/-- Solved form of Fel's subset-sum identity when `∏ i, x i` is a unit `u : Rˣ` and
`0 < Fintype.card ι + p`. -/
theorem tupleEval_eq_of_isUnit_prod {ι R : Type*} [Fintype ι] [CommRing R] [Algebra ℚ R]
    {p : ℕ} (hp : 0 < Fintype.card ι + p) {x : ι → R} {u : Rˣ} (hu : (u : R) = ∏ i, x i) :
    tupleEval p x =
      (-1 : R) ^ (Fintype.card ι + 1) *
        algebraMap ℚ R ((p ! : ℚ) / ((Fintype.card ι + p)! : ℚ)) *
        (u⁻¹ : Rˣ) * subsetPowerSum (Fintype.card ι + p) x := by
  have h := subsetPowerSum_card_add hp x
  rw [← hu] at h
  have hsign : (-1 : R) ^ (Fintype.card ι + 1) * (-1 : R) ^ (Fintype.card ι + 1) = 1 := by
    rw [← mul_pow, neg_one_mul, neg_neg, one_pow]
  have hratio : algebraMap ℚ R ((p ! : ℚ) / ((Fintype.card ι + p)! : ℚ)) *
      algebraMap ℚ R (((Fintype.card ι + p)! : ℚ) / (p ! : ℚ)) = 1 := by
    rw [← map_mul]
    have hne₁ : (p ! : ℚ) ≠ 0 := by positivity
    have hne₂ : ((Fintype.card ι + p)! : ℚ) ≠ 0 := by positivity
    field_simp [hne₁, hne₂]
    simp
  rw [h]
  symm
  calc
    (-1 : R) ^ (Fintype.card ι + 1) *
        algebraMap ℚ R ((p ! : ℚ) / ((Fintype.card ι + p)! : ℚ)) * (u⁻¹ : Rˣ) *
        ((-1 : R) ^ (Fintype.card ι + 1) *
          algebraMap ℚ R (((Fintype.card ι + p)! : ℚ) / (p ! : ℚ)) * (u : R) * tupleEval p x) =
        ((-1 : R) ^ (Fintype.card ι + 1) * (-1 : R) ^ (Fintype.card ι + 1)) *
          (algebraMap ℚ R ((p ! : ℚ) / ((Fintype.card ι + p)! : ℚ)) *
            algebraMap ℚ R (((Fintype.card ι + p)! : ℚ) / (p ! : ℚ))) *
          ((u⁻¹ : Rˣ) * (u : R)) * tupleEval p x := by ring
    _ = tupleEval p x := by rw [hsign, hratio, Units.inv_mul, one_mul, one_mul, one_mul]

/-- Solved form of Fel's subset-sum identity over a field `K` of characteristic zero when all
entries `x i` are nonzero and `0 < Fintype.card ι + p`. -/
theorem tupleEval_eq_of_field {ι K : Type*} [Fintype ι] [Field K] [Algebra ℚ K]
    {p : ℕ} (hp : 0 < Fintype.card ι + p) {x : ι → K} (hx : ∀ i, x i ≠ 0) :
    tupleEval p x =
      (-1 : K) ^ (Fintype.card ι + 1) *
        algebraMap ℚ K ((p ! : ℚ) / ((Fintype.card ι + p)! : ℚ)) *
        (∏ i, x i)⁻¹ * subsetPowerSum (Fintype.card ι + p) x := by
  have hprod : ∏ i, x i ≠ 0 := Finset.prod_ne_zero_iff.mpr fun i _ ↦ hx i
  exact tupleEval_eq_of_isUnit_prod hp (Units.val_mk0 hprod)

end FelIdentity

end PaperLib.FelPolynomial

namespace PaperLib.PowerSeries

open _root_.PowerSeries

section UniversalSeries

variable {R : Type*} [CommRing R] [Algebra ℚ R]

private theorem derivative_dividedExp_mul_X :
    d⁄dX (dividedExp R) * X = exp R - dividedExp R := by
  have h := congrArg (_root_.PowerSeries.derivative (R := R)) (X_mul_dividedExp_eq_exp_sub_one R)
  rw [Derivation.leibniz, derivative_X, smul_eq_mul, smul_eq_mul, mul_one, map_sub,
    derivative_exp, derivative_one, sub_zero] at h
  linear_combination h

/-- **Formal logarithm of the divided exponential series**:
`logOf (dividedExp R) = ∑_{n ≥ 1} (bernoulli' n / (n * n!)) Xⁿ`. -/
theorem logOf_dividedExp :
    logOf (dividedExp R) =
      mk fun n ↦ if n = 0 then 0 else algebraMap ℚ R (bernoulli' n / (n * n !)) := by
  let s : ℕ → R := fun n ↦ algebraMap ℚ R (bernoulli' n / (n ! : ℚ))
  have hmk : (mk fun n ↦ (n : ℚ)⁻¹ • s n) =
      mk fun n ↦ if n = 0 then 0 else algebraMap ℚ R (bernoulli' n / (n * n !)) := by
    ext (_ | n)
    · simp [s]
    · simp only [coeff_mk, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, s]
      rw [Algebra.smul_def, ← map_mul]
      congr 1
      ring
  rw [← hmk, logOf_eq_mk_iff (constantCoeff_dividedExp)]
  refine mul_X_cancel ?_
  have hXmk : (mk fun n ↦ s (n + 1)) * X = bernoulli'PowerSeries R - 1 := by
    ext (_ | n)
    · simp [bernoulli'PowerSeries]
    · simp [s, mul_comm _ X, coeff_succ_X_mul, bernoulli'PowerSeries]
  calc
    ((mk fun n ↦ s (n + 1)) * dividedExp R) * X =
        ((mk fun n ↦ s (n + 1)) * X) * dividedExp R := by ring
    _ = (bernoulli'PowerSeries R - 1) * dividedExp R := by rw [hXmk]
    _ = bernoulli'PowerSeries R * dividedExp R - dividedExp R := by ring
    _ = exp R - dividedExp R := by rw [bernoulli'PowerSeries_mul_dividedExp]
    _ = d⁄dX (dividedExp R) * X := derivative_dividedExp_mul_X.symm

@[simp]
theorem coeff_logOf_dividedExp (n : ℕ) :
    coeff n (logOf (dividedExp R)) =
      if n = 0 then 0 else algebraMap ℚ R (bernoulli' n / (n * n !)) := by
  rw [logOf_dividedExp, coeff_mk]

/-- Linear coefficient of `logOf (dividedExp R)` equals `1 / 2`. -/
theorem coeff_one_logOf_dividedExp :
    coeff 1 (logOf (dividedExp R)) = algebraMap ℚ R (1 / 2) := by
  simp [bernoulli'_one]

/-- Coefficient of `logOf (dividedExp R)` at degrees `n ≥ 2` in terms of `bernoulli n`. -/
theorem coeff_logOf_dividedExp_of_two_le {n : ℕ} (hn : 2 ≤ n) :
    coeff n (logOf (dividedExp R)) = algebraMap ℚ R (bernoulli n / (n * n !)) := by
  rw [coeff_logOf_dividedExp, ite_eq_right (by omega), bernoulli_eq_bernoulli'_of_ne_one (by omega)]

/-- Every odd coefficient of `logOf (dividedExp R)` beyond degree `1` vanishes. -/
theorem coeff_logOf_dividedExp_of_odd {n : ℕ} (hn : Odd n) (h1 : 1 < n) :
    coeff n (logOf (dividedExp R)) = 0 := by
  rw [coeff_logOf_dividedExp, ite_eq_right (by omega), bernoulli'_eq_zero_of_odd hn h1]
  simp

/-- Formal logarithm of a rescaled divided exponential series `dividedExp R` at `c X`. -/
theorem logOf_rescale_dividedExp (c : R) :
    logOf (rescale c (dividedExp R)) =
      mk fun n ↦ if n = 0 then 0 else c ^ n * algebraMap ℚ R (bernoulli' n / (n * n !)) := by
  let s : ℕ → R := fun n ↦ c ^ n * algebraMap ℚ R (bernoulli' n / (n ! : ℚ))
  have hmk : (mk fun n ↦ (n : ℚ)⁻¹ • s n) =
      mk fun n ↦ if n = 0 then 0 else c ^ n * algebraMap ℚ R (bernoulli' n / (n * n !)) := by
    ext (_ | n)
    · simp [s]
    · simp only [coeff_mk, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, s]
      rw [Algebra.smul_def]
      have hrat : algebraMap ℚ R (((n + 1 : ℕ) : ℚ)⁻¹) *
          algebraMap ℚ R (bernoulli' (n + 1) / ((n + 1)! : ℚ)) =
          algebraMap ℚ R (bernoulli' (n + 1) / ((n + 1 : ℕ) * (n + 1)!)) := by
        rw [← map_mul]
        congr 1
        have h1 : (((n + 1 : ℕ) : ℚ)) ≠ 0 := by positivity
        have h2 : (((n + 1)! : ℕ) : ℚ) ≠ 0 := by positivity
        field_simp
      calc
        algebraMap ℚ R (((n + 1 : ℕ) : ℚ)⁻¹) * (c ^ (n + 1) *
            algebraMap ℚ R (bernoulli' (n + 1) / ((n + 1)! : ℚ))) =
            c ^ (n + 1) * (algebraMap ℚ R (((n + 1 : ℕ) : ℚ)⁻¹) *
              algebraMap ℚ R (bernoulli' (n + 1) / ((n + 1)! : ℚ))) := by ring
        _ = c ^ (n + 1) * algebraMap ℚ R (bernoulli' (n + 1) / ((n + 1 : ℕ) * (n + 1)!)) := by
          rw [hrat]
  rw [← hmk, logOf_eq_mk_iff (by simp)]
  refine mul_X_cancel ?_
  have hXmk : (mk fun n ↦ s (n + 1)) * X = rescale c (bernoulli'PowerSeries R - 1) := by
    ext (_ | n)
    · simp [bernoulli'PowerSeries]
    · simp [s, mul_comm _ X, coeff_succ_X_mul, coeff_rescale, bernoulli'PowerSeries]
  have hrescale_deriv : d⁄dX (rescale c (dividedExp R)) * X =
      rescale c (exp R - dividedExp R) := by
    calc
      d⁄dX (rescale c (dividedExp R)) * X =
          rescale c (d⁄dX (dividedExp R)) * (C c * X) := by
        rw [derivative_rescale]; ring
      _ = rescale c (d⁄dX (dividedExp R)) * rescale c X := by rw [rescale_X]
      _ = rescale c (d⁄dX (dividedExp R) * X) := by rw [← map_mul]
      _ = rescale c (exp R - dividedExp R) := by rw [derivative_dividedExp_mul_X]
  calc
    ((mk fun n ↦ s (n + 1)) * rescale c (dividedExp R)) * X =
        ((mk fun n ↦ s (n + 1)) * X) * rescale c (dividedExp R) := by ring
    _ = rescale c (bernoulli'PowerSeries R - 1) * rescale c (dividedExp R) := by rw [hXmk]
    _ = rescale c ((bernoulli'PowerSeries R - 1) * dividedExp R) := by rw [← map_mul]
    _ = rescale c (exp R - dividedExp R) := by
      rw [sub_mul, one_mul, bernoulli'PowerSeries_mul_dividedExp]
    _ = d⁄dX (rescale c (dividedExp R)) * X := hrescale_deriv.symm

/-- The formal logarithm series `∑_{k ≥ 1} (B_k^+ / (k · k!)) σ_k X^k` specialized at a
sequence `σ : ℕ → R`. -/
noncomputable def felLogSeries (σ : ℕ → R) : R⟦X⟧ :=
  mk fun k ↦ if k = 0 then 0 else algebraMap ℚ R (bernoulli' k / (k * k !)) * σ k

/-- Definitional expansion of `PaperLib.PowerSeries.felLogSeries`. -/
theorem felLogSeries_def (σ : ℕ → R) :
    felLogSeries σ =
      mk fun k ↦ if k = 0 then 0 else algebraMap ℚ R (bernoulli' k / (k * k !)) * σ k := by
  rw [felLogSeries]

@[simp, grind =]
theorem coeff_felLogSeries (σ : ℕ → R) (k : ℕ) :
    coeff k (felLogSeries σ) =
      if k = 0 then 0 else algebraMap ℚ R (bernoulli' k / (k * k !)) * σ k := by
  rw [felLogSeries, coeff_mk]

@[simp, grind =]
theorem constantCoeff_felLogSeries (σ : ℕ → R) : constantCoeff (felLogSeries σ) = 0 := by
  rw [← coeff_zero_eq_constantCoeff_apply, coeff_felLogSeries]
  simp

@[simp]
theorem map_felLogSeries {S : Type*} [CommRing S] [Algebra ℚ S] (f : R →+* S) (σ : ℕ → R) :
    map f (felLogSeries σ) = felLogSeries (f ∘ σ) := by
  ext (_ | k) <;> simp [RingHom.map_rat_algebraMap]

/-- Rescaling the variable of `felLogSeries σ` scales `σ k` by `c ^ k`. -/
theorem rescale_felLogSeries (c : R) (σ : ℕ → R) :
    rescale c (felLogSeries σ) = felLogSeries (fun k ↦ c ^ k * σ k) := by
  ext (_ | k)
  · simp [coeff_rescale]
  · simp [coeff_rescale]
    ring

/-- The **universal-type Fel generating series** `exp (felLogSeries σ)` specialized at `σ : ℕ → R`.
-/
noncomputable def felSeries (σ : ℕ → R) : R⟦X⟧ :=
  (exp R).subst (felLogSeries σ)

/-- Definitional expansion of `PaperLib.PowerSeries.felSeries`. -/
theorem felSeries_def (σ : ℕ → R) : felSeries σ = (exp R).subst (felLogSeries σ) := by
  rw [felSeries]

@[simp, grind =]
theorem constantCoeff_felSeries (σ : ℕ → R) : constantCoeff (felSeries σ) = 1 := by
  rw [felSeries]
  exact constantCoeff_subst_exp (constantCoeff_felLogSeries σ)

@[simp]
theorem logOf_felSeries (σ : ℕ → R) : logOf (felSeries σ) = felLogSeries σ := by
  rw [felSeries]
  exact logOf_subst_exp (constantCoeff_felLogSeries σ)

@[simp]
theorem map_felSeries {S : Type*} [CommRing S] [Algebra ℚ S] (f : R →+* S) (σ : ℕ → R) :
    map f (felSeries σ) = felSeries (f ∘ σ) := by
  have hsub : HasSubst (felLogSeries σ) := HasSubst.of_constantCoeff_zero' (by simp)
  rw [felSeries, felSeries]
  refine (map_subst hsub (exp R)).trans ?_
  rw [show MvPowerSeries.map f (felLogSeries σ) = felLogSeries (f ∘ σ) from map_felLogSeries f σ]
  simp [map_exp]

/-- The **universal Fel logarithm series** in `(MvPolynomial ℕ ℚ)⟦X⟧`. -/
noncomputable def felUniversalLog : (MvPolynomial ℕ ℚ)⟦X⟧ :=
  felLogSeries MvPolynomial.X

/-- Definitional expansion of `PaperLib.PowerSeries.felUniversalLog`. -/
theorem felUniversalLog_def : felUniversalLog = felLogSeries MvPolynomial.X := by
  rw [felUniversalLog]

@[simp, grind =]
theorem constantCoeff_felUniversalLog : constantCoeff felUniversalLog = 0 := by
  rw [felUniversalLog, constantCoeff_felLogSeries]

/-- The **universal Fel generating series** in `(MvPolynomial ℕ ℚ)⟦X⟧`. -/
noncomputable def felUniversalSeries : (MvPolynomial ℕ ℚ)⟦X⟧ :=
  felSeries MvPolynomial.X

/-- Definitional expansion of `PaperLib.PowerSeries.felUniversalSeries`. -/
theorem felUniversalSeries_def : felUniversalSeries = felSeries MvPolynomial.X := by
  rw [felUniversalSeries]

@[simp, grind =]
theorem constantCoeff_felUniversalSeries : constantCoeff felUniversalSeries = 1 := by
  rw [felUniversalSeries, constantCoeff_felSeries]

@[simp]
theorem map_aeval_felUniversalSeries (σ : ℕ → R) :
    map (MvPolynomial.aeval σ : MvPolynomial ℕ ℚ →ₐ[ℚ] R) felUniversalSeries =
      felSeries σ := by
  rw [felUniversalSeries]
  convert map_felSeries (R := MvPolynomial ℕ ℚ) (S := R)
    (MvPolynomial.aeval σ : MvPolynomial ℕ ℚ →ₐ[ℚ] R) MvPolynomial.X
  ext k
  simp

/-- **Power-sum specialization**: when `σ k = ∑ i, x i ^ k`, `felSeries σ` coincides with the
finite-tuple generating series `felGenSeries x`. -/
theorem felSeries_powerSum {ι : Type*} [Fintype ι] (x : ι → R) :
    felSeries (fun k ↦ ∑ i, x i ^ k) = felGenSeries x := by
  rw [← logOf_inj (constantCoeff_felSeries _) (constantCoeff_felGenSeries x), logOf_felSeries]
  have hlog : logOf (felGenSeries x) = ∑ i : ι, logOf (rescale (x i) (dividedExp R)) := by
    rw [felGenSeries]
    classical
    induction (Finset.univ : Finset ι) using Finset.induction_on with
    | empty => simp
    | @insert a s ha ih =>
      have hprod1 : constantCoeff (∏ i ∈ s, rescale (x i) (dividedExp R)) = 1 := by simp
      rw [Finset.prod_insert ha, Finset.sum_insert ha, logOf_mul (by simp) hprod1, ih]
  rw [hlog]
  ext (_ | k)
  · simp [constantCoeff_logOf]
  · simp [logOf_rescale_dividedExp, Finset.sum_mul, mul_comm]

/-- **Bernoulli-shift identity**: shifting all power sums by `-1` multiplies `felSeries σ` by the
Bernoulli power series `bernoulliPowerSeries R`. -/
theorem felSeries_sub_one (σ : ℕ → R) :
    felSeries (fun k ↦ σ k - 1) = bernoulliPowerSeries R * felSeries σ := by
  have hB : constantCoeff (bernoulliPowerSeries R) = 1 := by simp [bernoulliPowerSeries]
  rw [← logOf_inj (constantCoeff_felSeries _) (by simp [hB]),
    logOf_mul hB (constantCoeff_felSeries σ), logOf_felSeries, logOf_felSeries]
  have hlogB : logOf (bernoulliPowerSeries R) = -felLogSeries (fun _ ↦ (1 : R)) := by
    have hmul := congrArg logOf (bernoulliPowerSeries_mul_dividedExp R)
    rw [logOf_mul hB constantCoeff_dividedExp, logOf_one] at hmul
    have hdiv : logOf (dividedExp R) = felLogSeries (fun _ ↦ (1 : R)) := by
      ext (_ | k) <;> simp [coeff_logOf_dividedExp]
    linear_combination hmul - hdiv
  rw [hlogB]
  ext (_ | k)
  · simp
  · simp
    ring

end UniversalSeries

end PaperLib.PowerSeries

namespace PaperLib.FelPolynomial

open scoped _root_.PowerSeries

section Universal

/-- The **universal Fel polynomial** `T_n ∈ ℚ[σ₁, σ₂, …]` of weight `n`, defined as `n!` times
the `Xⁿ`-coefficient of `PaperLib.PowerSeries.felUniversalSeries`. -/
noncomputable def universal (n : ℕ) : MvPolynomial ℕ ℚ :=
  (n ! : ℚ) • _root_.PowerSeries.coeff n PaperLib.PowerSeries.felUniversalSeries

/-- Definitional expansion of `PaperLib.FelPolynomial.universal`. -/
theorem universal_def (n : ℕ) :
    universal n =
      (n ! : ℚ) • _root_.PowerSeries.coeff n PaperLib.PowerSeries.felUniversalSeries := by
  rw [universal]

/-- Evaluation of the `n`-th universal Fel polynomial at a sequence `σ : ℕ → R` over any
commutative `ℚ`-algebra `R`. -/
noncomputable def eval {R : Type*} [CommRing R] [Algebra ℚ R] (n : ℕ) (σ : ℕ → R) : R :=
  MvPolynomial.aeval σ (universal n)

/-- Definitional expansion of `PaperLib.FelPolynomial.eval`. -/
theorem eval_def {R : Type*} [CommRing R] [Algebra ℚ R] (n : ℕ) (σ : ℕ → R) :
    eval n σ = MvPolynomial.aeval σ (universal n) := by
  rw [eval]

/-- Evaluating `universal n` at `MvPolynomial.X` recovers `universal n`. -/
private theorem eval_X_eq_universal (n : ℕ) :
    eval n (MvPolynomial.X : ℕ → MvPolynomial ℕ ℚ) = universal n := by
  rw [eval_def, MvPolynomial.aeval_X_left, AlgHom.id_apply]

/-- Expresses `PaperLib.FelPolynomial.eval n σ` directly in terms of
`_root_.PowerSeries.coeff n (PaperLib.PowerSeries.felSeries σ)`. -/
theorem eval_eq_factorial_mul_coeff {R : Type*} [CommRing R] [Algebra ℚ R] (n : ℕ) (σ : ℕ → R) :
    eval n σ =
      algebraMap ℚ R (n ! : ℚ) *
        _root_.PowerSeries.coeff n (PaperLib.PowerSeries.felSeries σ) := by
  rw [eval, universal, Algebra.smul_def, map_mul, (MvPolynomial.aeval σ).commutes]
  have hcoeff := congrArg (_root_.PowerSeries.coeff n)
    (PaperLib.PowerSeries.map_aeval_felUniversalSeries σ)
  rw [_root_.PowerSeries.coeff_map] at hcoeff
  exact congrArg (algebraMap ℚ R (n ! : ℚ) * ·) hcoeff

/-- Expresses `_root_.PowerSeries.coeff n (PaperLib.PowerSeries.felSeries σ)` in terms of
`PaperLib.FelPolynomial.eval n σ`. -/
theorem coeff_felSeries {R : Type*} [CommRing R] [Algebra ℚ R] (n : ℕ) (σ : ℕ → R) :
    _root_.PowerSeries.coeff n (PaperLib.PowerSeries.felSeries σ) =
      algebraMap ℚ R (1 / (n ! : ℚ)) * eval n σ := by
  rw [eval_eq_factorial_mul_coeff, ← mul_assoc, ← map_mul, one_div_mul_cancel (by positivity),
    map_one, one_mul]

/-- **Tuple power-sum specialization**: evaluating `T_n` at the power sums `k ↦ ∑ i, x i ^ k`
recovers `PaperLib.FelPolynomial.tupleEval n x`. -/
theorem eval_powerSum {ι R : Type*} [Fintype ι] [CommRing R] [Algebra ℚ R]
    (n : ℕ) (x : ι → R) :
    eval n (fun k ↦ ∑ i, x i ^ k) = tupleEval n x := by
  rw [eval_eq_factorial_mul_coeff, PaperLib.PowerSeries.felSeries_powerSum, tupleEval_def]

/-- Functoriality of `PaperLib.FelPolynomial.eval` under ring homomorphisms between commutative
`ℚ`-algebras. -/
theorem map_eval {R S : Type*} [CommRing R] [Algebra ℚ R] [CommRing S] [Algebra ℚ S]
    (f : R →+* S) (n : ℕ) (σ : ℕ → R) :
    f (eval n σ) = eval n (f ∘ σ) := by
  simp [eval_eq_factorial_mul_coeff, ← _root_.PowerSeries.coeff_map]

private theorem isWeightedHomogeneous_coeff_pow_universalLog (d n : ℕ) :
    MvPolynomial.IsWeightedHomogeneous id
      (_root_.PowerSeries.coeff n (PaperLib.PowerSeries.felUniversalLog ^ d)) n := by
  induction d generalizing n with
  | zero =>
    cases n with
    | zero => simpa using MvPolynomial.isWeightedHomogeneous_one ℚ (id : ℕ → ℕ)
    | succ n =>
      simpa using MvPolynomial.isWeightedHomogeneous_zero ℚ (id : ℕ → ℕ) (n + 1)
  | succ d ih =>
    rw [pow_succ, _root_.PowerSeries.coeff_mul]
    refine (MvPolynomial.weightedHomogeneousSubmodule ℚ id n).sum_mem fun p hp ↦ ?_
    have hlog : MvPolynomial.IsWeightedHomogeneous id
        (_root_.PowerSeries.coeff p.2 PaperLib.PowerSeries.felUniversalLog) p.2 := by
      cases p.2 with
      | zero =>
        simpa [PaperLib.PowerSeries.felUniversalLog_def] using
          MvPolynomial.isWeightedHomogeneous_zero ℚ (id : ℕ → ℕ) 0
      | succ k =>
        rw [PaperLib.PowerSeries.felUniversalLog_def, PaperLib.PowerSeries.coeff_felLogSeries,
          ite_eq_right (by omega), ← Algebra.smul_def]
        exact (MvPolynomial.weightedHomogeneousSubmodule ℚ id (k + 1)).smul_mem _
          (MvPolynomial.isWeightedHomogeneous_X ℚ id (k + 1))
    have hmul := (ih p.1).mul hlog
    rwa [Finset.HasAntidiagonal.mem_antidiagonal.mp hp] at hmul

/-- **Weighted homogeneity**: `PaperLib.FelPolynomial.universal n` is weighted homogeneous of
degree `n` when each variable `σ_k` has weight `k`. -/
theorem isWeightedHomogeneous_universal (n : ℕ) :
    MvPolynomial.IsWeightedHomogeneous id (universal n) n := by
  rw [universal, PaperLib.PowerSeries.felUniversalSeries_def, PaperLib.PowerSeries.felSeries_def,
    ← PaperLib.PowerSeries.felUniversalLog_def,
    _root_.PowerSeries.coeff_subst_eq_sum_range _
      PaperLib.PowerSeries.constantCoeff_felUniversalLog]
  refine (MvPolynomial.weightedHomogeneousSubmodule ℚ id n).smul_mem _
    ((MvPolynomial.weightedHomogeneousSubmodule ℚ id n).sum_mem fun d _ ↦ ?_)
  rw [_root_.PowerSeries.coeff_exp, smul_eq_mul, ← Algebra.smul_def]
  exact (MvPolynomial.weightedHomogeneousSubmodule ℚ id n).smul_mem _
    (isWeightedHomogeneous_coeff_pow_universalLog d n)

/-- Weighted homogeneity of `PaperLib.FelPolynomial.eval`: scaling `σ k ↦ c ^ k * σ k` multiplies
`eval n σ` by `c ^ n`. -/
theorem eval_pow_mul {R : Type*} [CommRing R] [Algebra ℚ R] (n : ℕ) (c : R) (σ : ℕ → R) :
    eval n (fun k ↦ c ^ k * σ k) = c ^ n * eval n σ := by
  have hhom := isWeightedHomogeneous_universal n
  classical
  simp only [eval, MvPolynomial.aeval_def, MvPolynomial.eval₂_eq]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun d hd ↦ ?_
  have hd_wt : Finsupp.weight id d = n := hhom (MvPolynomial.mem_support_iff.mp hd)
  have hprod : (∏ k ∈ d.support, (c ^ k * σ k) ^ d k) =
      c ^ n * ∏ k ∈ d.support, σ k ^ d k := by
    simp_rw [mul_pow, Finset.prod_mul_distrib, ← pow_mul, Finset.prod_pow_eq_pow_sum]
    congr 2
    rw [← hd_wt, Finsupp.weight_apply, Finsupp.sum]
    refine Finset.sum_congr rfl fun k _ ↦ by simp [mul_comm]
  rw [hprod]
  ring

/-- **Even-variable dependence & truncation**: `PaperLib.FelPolynomial.eval n σ` depends only on
`σ 1` and the even-indexed entries `σ k` with `2 ≤ k ≤ n`. -/
theorem eval_congr {R : Type*} [CommRing R] [Algebra ℚ R] {n : ℕ} {σ₁ σ₂ : ℕ → R}
    (h1 : σ₁ 1 = σ₂ 1) (heven : ∀ k, 2 ≤ k → k ≤ n → Even k → σ₁ k = σ₂ k) :
    eval n σ₁ = eval n σ₂ := by
  have hdvd : _root_.PowerSeries.X ^ (n + 1) ∣
      PaperLib.PowerSeries.felLogSeries σ₁ - PaperLib.PowerSeries.felLogSeries σ₂ := by
    rw [_root_.PowerSeries.X_pow_dvd_iff]
    intro k hk
    rw [map_sub, PaperLib.PowerSeries.coeff_felLogSeries, PaperLib.PowerSeries.coeff_felLogSeries]
    rcases Nat.lt_trichotomy k 1 with hk0 | rfl | hk2
    · have : k = 0 := by omega
      simp [this]
    · simp [h1]
    · have hk2' : 2 ≤ k := hk2
      have hkn : k ≤ n := by omega
      rcases Nat.even_or_odd k with he | ho
      · simp [heven k hk2' hkn he]
      · simp [bernoulli'_eq_zero_of_odd ho hk2]
  have hsub := _root_.PowerSeries.X_pow_dvd_subst_sub_subst
    (PaperLib.PowerSeries.constantCoeff_felLogSeries σ₁) hdvd (_root_.PowerSeries.exp R)
  have hcoeff : _root_.PowerSeries.coeff n (PaperLib.PowerSeries.felSeries σ₁) =
      _root_.PowerSeries.coeff n (PaperLib.PowerSeries.felSeries σ₂) := by
    rw [← sub_eq_zero, ← map_sub, PaperLib.PowerSeries.felSeries_def,
      PaperLib.PowerSeries.felSeries_def]
    exact _root_.PowerSeries.X_pow_dvd_iff.mp hsub n (Nat.lt_succ_self n)
  rw [eval_eq_factorial_mul_coeff, eval_eq_factorial_mul_coeff, hcoeff]

/-- The shifted half-scaled sequence `δ_k(σ) = (σ_k - 1) / 2^k`. -/
noncomputable def deltaSeq {R : Type*} [CommRing R] [Algebra ℚ R] (σ : ℕ → R) (k : ℕ) : R :=
  algebraMap ℚ R (1 / (2 : ℚ) ^ k) * (σ k - 1)

/-- Definitional expansion of `PaperLib.FelPolynomial.deltaSeq`. -/
theorem deltaSeq_def {R : Type*} [CommRing R] [Algebra ℚ R] (σ : ℕ → R) (k : ℕ) :
    deltaSeq σ k = algebraMap ℚ R (1 / (2 : ℚ) ^ k) * (σ k - 1) := by
  rw [deltaSeq]

/-- Evaluating `T_n` at `deltaSeq σ` rescales `eval n (fun k ↦ σ k - 1)` by `2⁻ⁿ`. -/
theorem eval_deltaSeq_eq_inv_two_pow_mul {R : Type*} [CommRing R] [Algebra ℚ R]
    (n : ℕ) (σ : ℕ → R) :
    eval n (deltaSeq σ) = algebraMap ℚ R (1 / (2 : ℚ) ^ n) * eval n (fun k ↦ σ k - 1) := by
  have hseq : deltaSeq σ = fun k ↦ (algebraMap ℚ R (1 / 2)) ^ k * (σ k - 1) := by
    ext k
    rw [deltaSeq, ← map_pow, one_div, one_div, inv_pow]
  rw [hseq, eval_pow_mul, ← map_pow, one_div, inv_pow, ← one_div]

/-- **Shifted generating identity for `deltaSeq`**:
`eval n (deltaSeq σ) = (n! / 2ⁿ) * [Xⁿ] (bernoulliPowerSeries R * felSeries σ)`. -/
theorem eval_deltaSeq {R : Type*} [CommRing R] [Algebra ℚ R] (n : ℕ) (σ : ℕ → R) :
    eval n (deltaSeq σ) =
      algebraMap ℚ R ((n ! : ℚ) / (2 : ℚ) ^ n) *
        _root_.PowerSeries.coeff n (bernoulliPowerSeries R * PaperLib.PowerSeries.felSeries σ) := by
  rw [eval_deltaSeq_eq_inv_two_pow_mul, eval_eq_factorial_mul_coeff,
    ← PaperLib.PowerSeries.felSeries_sub_one, ← mul_assoc, ← map_mul, one_div_mul_eq_div]

/-- For finite-tuple power sums `σ_k = ∑ i, x_i^k`, `eval n (deltaSeq σ)` equals `(n! / 2ⁿ)` times
the `Xⁿ`-coefficient of `felShiftedGenSeries x`. -/
theorem eval_deltaSeq_powerSum {ι R : Type*} [Fintype ι] [CommRing R] [Algebra ℚ R]
    (n : ℕ) (x : ι → R) :
    eval n (deltaSeq (fun k ↦ ∑ i, x i ^ k)) =
      algebraMap ℚ R ((n ! : ℚ) / (2 : ℚ) ^ n) *
        _root_.PowerSeries.coeff n (PaperLib.PowerSeries.felShiftedGenSeries x) := by
  rw [eval_deltaSeq, PaperLib.PowerSeries.felSeries_powerSum,
    PaperLib.PowerSeries.felShiftedGenSeries_def]

end Universal

section RecurrenceAndLowDegree

/-- **Differential recurrence for Fel polynomials**: for every `n : ℕ` and `σ : ℕ → R`,
`eval (n + 1) σ` equals
`∑ m ∈ range (n + 1), (n.choose m * bernoulli' (m + 1) / (m + 1)) * σ (m + 1) * eval (n - m) σ`. -/
theorem eval_succ {R : Type*} [CommRing R] [Algebra ℚ R] (n : ℕ) (σ : ℕ → R) :
    eval (n + 1) σ =
      ∑ m ∈ Finset.range (n + 1),
        algebraMap ℚ R ((n.choose m : ℚ) * bernoulli' (m + 1) / (m + 1)) *
          σ (m + 1) * eval (n - m) σ := by
  have hsub : _root_.PowerSeries.HasSubst (PaperLib.PowerSeries.felLogSeries σ) :=
    _root_.PowerSeries.HasSubst.of_constantCoeff_zero'
      (PaperLib.PowerSeries.constantCoeff_felLogSeries σ)
  have hderiv : d⁄dX (PaperLib.PowerSeries.felSeries σ) =
      d⁄dX (PaperLib.PowerSeries.felLogSeries σ) * PaperLib.PowerSeries.felSeries σ := by
    rw [PaperLib.PowerSeries.felSeries_def, _root_.PowerSeries.derivative_subst hsub,
      _root_.PowerSeries.derivative_exp, mul_comm]
  have hcoeff := congrArg (_root_.PowerSeries.coeff n) hderiv
  rw [_root_.PowerSeries.coeff_derivative, coeff_felSeries, _root_.PowerSeries.coeff_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk] at hcoeff
  have hLHS : algebraMap ℚ R (1 / ((n + 1)! : ℚ)) * eval (n + 1) σ * (n + 1 : R) =
      algebraMap ℚ R (1 / (n ! : ℚ)) * eval (n + 1) σ := by
    have hcast : (n + 1 : R) = algebraMap ℚ R (n + 1 : ℚ) := by simp
    rw [hcast, mul_right_comm, ← map_mul, Nat.factorial_succ, Nat.cast_mul, Nat.cast_add_one]
    congr 2
    have h1 : (n ! : ℚ) ≠ 0 := by positivity
    have h2 : ((n : ℚ) + 1) ≠ 0 := by positivity
    field_simp
  rw [hLHS] at hcoeff
  have hmul := congrArg (algebraMap ℚ R (n ! : ℚ) * ·) hcoeff
  have hcancel : algebraMap ℚ R (n ! : ℚ) *
      (algebraMap ℚ R (1 / (n ! : ℚ)) * eval (n + 1) σ) = eval (n + 1) σ := by
    rw [← mul_assoc, ← map_mul, mul_one_div_cancel (by positivity), map_one, one_mul]
  rw [hcancel, Finset.mul_sum] at hmul
  rw [hmul]
  refine Finset.sum_congr rfl fun m hm ↦ ?_
  dsimp only
  have hm_le : m ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
  rw [_root_.PowerSeries.coeff_derivative, PaperLib.PowerSeries.coeff_felLogSeries,
    ite_eq_right (by omega), coeff_felSeries]
  have hcast : (m + 1 : R) = algebraMap ℚ R (m + 1 : ℚ) := by simp
  have hrat : (n ! : ℚ) * (bernoulli' (m + 1) / ((m + 1 : ℚ) * ((m + 1)! : ℚ)) *
      (m + 1 : ℚ) * (1 / ((n - m)! : ℚ))) =
      (n.choose m : ℚ) * bernoulli' (m + 1) / (m + 1) := by
    have hch : (n ! : ℚ) = (n.choose m : ℚ) * (m ! : ℚ) * ((n - m)! : ℚ) := by
      have h := congrArg (Nat.cast (R := ℚ)) (Nat.choose_mul_factorial_mul_factorial hm_le)
      push_cast at h
      linarith
    have hm1 : ((m : ℚ) + 1) ≠ 0 := by positivity
    have hm2 : (m ! : ℚ) ≠ 0 := by positivity
    have hm3 : ((n - m)! : ℚ) ≠ 0 := by positivity
    rw [hch, Nat.factorial_succ, Nat.cast_mul, Nat.cast_add_one]
    field_simp
  calc
    algebraMap ℚ R (n ! : ℚ) *
        (algebraMap ℚ R (bernoulli' (m + 1) / (((m + 1 : ℕ) : ℚ) * ((m + 1)! : ℚ))) *
          σ (m + 1) * (m + 1 : R) *
          (algebraMap ℚ R (1 / ((n - m)! : ℚ)) * eval (n - m) σ)) =
        algebraMap ℚ R ((n ! : ℚ) *
          (bernoulli' (m + 1) / ((m + 1 : ℚ) * ((m + 1)! : ℚ)) * (m + 1 : ℚ) *
            (1 / ((n - m)! : ℚ)))) * σ (m + 1) * eval (n - m) σ := by
      rw [hcast]
      simp only [map_mul, Nat.cast_add_one]
      ring
    _ = _ := by rw [hrat]

private theorem bernoulli'_five : bernoulli' 5 = 0 :=
  bernoulli'_eq_zero_of_odd (by decide) (by decide)

private theorem bernoulli'_six : bernoulli' 6 = 1 / 42 := by
  rw [bernoulli'_def]
  norm_num [Finset.sum_range_succ, Nat.choose, bernoulli'_five]

private theorem bernoulli'_seven : bernoulli' 7 = 0 :=
  bernoulli'_eq_zero_of_odd (by decide) (by decide)

private theorem mul_rat_eq_of_smul_eq {D : ℚ} (hD : D ≠ 0) {a b : MvPolynomial ℕ ℚ}
    (h : D • a = D • b) : a = b := by
  simpa [smul_smul, inv_mul_cancel₀ hD] using congrArg (D⁻¹ • ·) h

private theorem eval_X_succ (n : ℕ) :
    universal (n + 1) =
      ∑ m ∈ Finset.range (n + 1),
        ((n.choose m : ℚ) * bernoulli' (m + 1) / (m + 1)) •
          (MvPolynomial.X (m + 1) * universal (n - m)) := by
  rw [← eval_X_eq_universal, eval_succ]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [eval_X_eq_universal, Algebra.smul_def, mul_assoc]

/-- Closed form for `universal 0`: `T_0 = 1`. -/
@[simp]
theorem universal_zero : universal 0 = 1 := by
  rw [universal, _root_.PowerSeries.coeff_zero_eq_constantCoeff,
    PaperLib.PowerSeries.constantCoeff_felUniversalSeries, Nat.factorial_zero, Nat.cast_one,
    one_smul]

/-- Closed form for `eval 0`: `eval 0 σ = 1`. -/
@[simp]
theorem eval_zero {R : Type*} [CommRing R] [Algebra ℚ R] (σ : ℕ → R) : eval 0 σ = 1 := by
  simp [eval]

/-- Closed form for `universal 1`: `T_1 = (1 / 2) σ_1`. -/
theorem universal_one : universal 1 = (1 / 2 : ℚ) • MvPolynomial.X 1 := by
  rw [eval_X_succ]
  simp [bernoulli'_one]

/-- Closed form for `eval 1`: `eval 1 σ = (1 / 2) σ_1`. -/
theorem eval_one {R : Type*} [CommRing R] [Algebra ℚ R] (σ : ℕ → R) :
    eval 1 σ = algebraMap ℚ R (1 / 2) * σ 1 := by
  rw [eval_def, universal_one, map_smul, MvPolynomial.aeval_X, Algebra.smul_def]

/-- Closed form for `universal 2`: `T_2 = (1 / 12) (3 σ_1^2 + σ_2)`. -/
theorem universal_two :
    universal 2 =
      (1 / 12 : ℚ) • ((3 : MvPolynomial ℕ ℚ) * MvPolynomial.X 1 ^ 2 + MvPolynomial.X 2) := by
  refine mul_rat_eq_of_smul_eq (by norm_num : (12 : ℚ) ≠ 0) ?_
  rw [eval_X_succ]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Nat.reduceAdd, Nat.reduceSub,
    Nat.choose_zero_right, Nat.choose_self, universal_one, universal_zero, bernoulli'_one,
    bernoulli'_two, smul_add, mul_smul_comm, smul_smul]
  norm_num
  simp only [Algebra.smul_def, map_ofNat]
  ring

/-- Closed form for `eval 2`. -/
theorem eval_two {R : Type*} [CommRing R] [Algebra ℚ R] (σ : ℕ → R) :
    eval 2 σ = algebraMap ℚ R (1 / 12) * (3 * σ 1 ^ 2 + σ 2) := by
  rw [eval_def, universal_two, map_smul, map_add, map_mul, map_ofNat, map_pow,
    MvPolynomial.aeval_X, MvPolynomial.aeval_X, Algebra.smul_def]

/-- Closed form for `universal 3`: `T_3 = (1 / 8) (σ_1^3 + σ_1 σ_2)`. -/
theorem universal_three :
    universal 3 =
      (1 / 8 : ℚ) • (MvPolynomial.X 1 ^ 3 + MvPolynomial.X 1 * MvPolynomial.X 2) := by
  refine mul_rat_eq_of_smul_eq (by norm_num : (24 : ℚ) ≠ 0) ?_
  rw [eval_X_succ]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Nat.reduceAdd, Nat.reduceSub,
    Nat.choose_zero_right, Nat.choose_one_right, Nat.choose_self, universal_two, universal_one,
    universal_zero, bernoulli'_one, bernoulli'_two, bernoulli'_three, mul_add, smul_add,
    mul_smul_comm, smul_smul]
  norm_num
  simp only [Algebra.smul_def, map_ofNat]
  ring

/-- Closed form for `eval 3`. -/
theorem eval_three {R : Type*} [CommRing R] [Algebra ℚ R] (σ : ℕ → R) :
    eval 3 σ = algebraMap ℚ R (1 / 8) * (σ 1 ^ 3 + σ 1 * σ 2) := by
  rw [eval_def, universal_three, map_smul, map_add, map_pow, map_mul,
    MvPolynomial.aeval_X, MvPolynomial.aeval_X, Algebra.smul_def]

/-- Closed form for `universal 4`. -/
theorem universal_four :
    universal 4 =
      (1 / 240 : ℚ) •
        ((15 : MvPolynomial ℕ ℚ) * MvPolynomial.X 1 ^ 4 +
          30 * MvPolynomial.X 1 ^ 2 * MvPolynomial.X 2 +
          5 * MvPolynomial.X 2 ^ 2 - 2 * MvPolynomial.X 4) := by
  refine mul_rat_eq_of_smul_eq (by norm_num : (240 : ℚ) ≠ 0) ?_
  rw [eval_X_succ]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Nat.reduceAdd, Nat.reduceSub,
    Nat.choose_zero_right, Nat.choose_one_right, Nat.choose_self, universal_three, universal_two,
    universal_one, universal_zero, bernoulli'_one, bernoulli'_two, bernoulli'_three,
    bernoulli'_four, mul_add, smul_add, smul_sub, mul_smul_comm, smul_smul]
  norm_num [Nat.choose]
  simp only [Algebra.smul_def, map_ofNat]
  ring

/-- Closed form for `eval 4`. -/
theorem eval_four {R : Type*} [CommRing R] [Algebra ℚ R] (σ : ℕ → R) :
    eval 4 σ =
      algebraMap ℚ R (1 / 240) *
        (15 * σ 1 ^ 4 + 30 * σ 1 ^ 2 * σ 2 + 5 * σ 2 ^ 2 - 2 * σ 4) := by
  rw [eval_def, universal_four]
  simp only [Algebra.smul_def, map_mul, map_sub, map_add, map_pow, map_ofNat,
    MvPolynomial.aeval_X, (MvPolynomial.aeval σ).commutes]

/-- Closed form for `universal 5`. -/
theorem universal_five :
    universal 5 =
      (1 / 96 : ℚ) •
        ((3 : MvPolynomial ℕ ℚ) * MvPolynomial.X 1 ^ 5 +
          10 * MvPolynomial.X 1 ^ 3 * MvPolynomial.X 2 +
          5 * MvPolynomial.X 1 * MvPolynomial.X 2 ^ 2 -
          2 * MvPolynomial.X 1 * MvPolynomial.X 4) := by
  refine mul_rat_eq_of_smul_eq (by norm_num : (480 : ℚ) ≠ 0) ?_
  rw [eval_X_succ]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Nat.reduceAdd, Nat.reduceSub,
    Nat.choose_zero_right, Nat.choose_one_right, Nat.choose_self, universal_four, universal_three,
    universal_two, universal_one, universal_zero, bernoulli'_one, bernoulli'_two, bernoulli'_three,
    bernoulli'_four, bernoulli'_five, mul_add, mul_sub, smul_add, smul_sub, mul_smul_comm,
    smul_smul]
  norm_num [Nat.choose]
  simp only [Algebra.smul_def, map_ofNat]
  ring

/-- Closed form for `eval 5`. -/
theorem eval_five {R : Type*} [CommRing R] [Algebra ℚ R] (σ : ℕ → R) :
    eval 5 σ =
      algebraMap ℚ R (1 / 96) *
        (3 * σ 1 ^ 5 + 10 * σ 1 ^ 3 * σ 2 + 5 * σ 1 * σ 2 ^ 2 - 2 * σ 1 * σ 4) := by
  rw [eval_def, universal_five]
  simp only [Algebra.smul_def, map_mul, map_sub, map_add, map_pow, map_ofNat,
    MvPolynomial.aeval_X, (MvPolynomial.aeval σ).commutes]

/-- Closed form for `universal 6`. -/
theorem universal_six :
    universal 6 =
      (1 / 4032 : ℚ) •
        ((63 : MvPolynomial ℕ ℚ) * MvPolynomial.X 1 ^ 6 +
          315 * MvPolynomial.X 1 ^ 4 * MvPolynomial.X 2 +
          315 * MvPolynomial.X 1 ^ 2 * MvPolynomial.X 2 ^ 2 +
          35 * MvPolynomial.X 2 ^ 3 -
          126 * MvPolynomial.X 1 ^ 2 * MvPolynomial.X 4 -
          42 * MvPolynomial.X 2 * MvPolynomial.X 4 +
          16 * MvPolynomial.X 6) := by
  refine mul_rat_eq_of_smul_eq (by norm_num : (4032 : ℚ) ≠ 0) ?_
  rw [eval_X_succ]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Nat.reduceAdd, Nat.reduceSub,
    Nat.choose_zero_right, Nat.choose_one_right, Nat.choose_self, universal_five, universal_four,
    universal_three, universal_two, universal_one, universal_zero, bernoulli'_one, bernoulli'_two,
    bernoulli'_three, bernoulli'_four, bernoulli'_five, bernoulli'_six, mul_add, mul_sub,
    smul_add, smul_sub, mul_smul_comm, smul_smul]
  norm_num [Nat.choose]
  simp only [Algebra.smul_def, map_ofNat]
  ring

/-- Closed form for `eval 6`. -/
theorem eval_six {R : Type*} [CommRing R] [Algebra ℚ R] (σ : ℕ → R) :
    eval 6 σ =
      algebraMap ℚ R (1 / 4032) *
        (63 * σ 1 ^ 6 + 315 * σ 1 ^ 4 * σ 2 + 315 * σ 1 ^ 2 * σ 2 ^ 2 + 35 * σ 2 ^ 3 -
          126 * σ 1 ^ 2 * σ 4 - 42 * σ 2 * σ 4 + 16 * σ 6) := by
  rw [eval_def, universal_six]
  simp only [Algebra.smul_def, map_mul, map_sub, map_add, map_pow, map_ofNat,
    MvPolynomial.aeval_X, (MvPolynomial.aeval σ).commutes]

/-- Closed form for `universal 7`. -/
theorem universal_seven :
    universal 7 =
      (1 / 1152 : ℚ) •
        ((9 : MvPolynomial ℕ ℚ) * MvPolynomial.X 1 ^ 7 +
          63 * MvPolynomial.X 1 ^ 5 * MvPolynomial.X 2 +
          105 * MvPolynomial.X 1 ^ 3 * MvPolynomial.X 2 ^ 2 +
          35 * MvPolynomial.X 1 * MvPolynomial.X 2 ^ 3 -
          42 * MvPolynomial.X 1 ^ 3 * MvPolynomial.X 4 -
          42 * MvPolynomial.X 1 * MvPolynomial.X 2 * MvPolynomial.X 4 +
          16 * MvPolynomial.X 1 * MvPolynomial.X 6) := by
  refine mul_rat_eq_of_smul_eq (by norm_num : (8064 : ℚ) ≠ 0) ?_
  rw [eval_X_succ]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Nat.reduceAdd, Nat.reduceSub,
    Nat.choose_zero_right, Nat.choose_one_right, Nat.choose_self, universal_six, universal_five,
    universal_four, universal_three, universal_two, universal_one, universal_zero, bernoulli'_one,
    bernoulli'_two, bernoulli'_three, bernoulli'_four, bernoulli'_five, bernoulli'_six,
    bernoulli'_seven, mul_add, mul_sub, smul_add, smul_sub, mul_smul_comm, smul_smul]
  norm_num [Nat.choose]
  simp only [Algebra.smul_def, map_ofNat]
  ring

/-- Closed form for `eval 7`. -/
theorem eval_seven {R : Type*} [CommRing R] [Algebra ℚ R] (σ : ℕ → R) :
    eval 7 σ =
      algebraMap ℚ R (1 / 1152) *
        (9 * σ 1 ^ 7 + 63 * σ 1 ^ 5 * σ 2 + 105 * σ 1 ^ 3 * σ 2 ^ 2 + 35 * σ 1 * σ 2 ^ 3 -
          42 * σ 1 ^ 3 * σ 4 - 42 * σ 1 * σ 2 * σ 4 + 16 * σ 1 * σ 6) := by
  rw [eval_def, universal_seven]
  simp only [Algebra.smul_def, map_mul, map_sub, map_add, map_pow, map_ofNat,
    MvPolynomial.aeval_X, (MvPolynomial.aeval σ).commutes]

end RecurrenceAndLowDegree

section Witnesses

/-- Non-vacuity witness: evaluating `T_2` at the power sums of `(3, 5)` gives `113 / 6`. -/
private theorem eval_two_witness : eval 2 (fun k ↦ (3 : ℚ) ^ k + 5 ^ k) = 113 / 6 := by
  rw [eval_two]
  norm_num

/-- Non-vacuity witness: `tupleEval 2 ![3, 5]` agrees with `eval 2` and equals `113 / 6`. -/
private theorem tupleEval_two_witness : tupleEval 2 (![3, 5] : Fin 2 → ℚ) = 113 / 6 := by
  have h : (fun k ↦ ∑ i : Fin 2, (![3, 5] : Fin 2 → ℚ) i ^ k) =
      fun k ↦ (3 : ℚ) ^ k + 5 ^ k := by
    ext k
    simp [Fin.sum_univ_two]
  rw [← eval_powerSum, h, eval_two_witness]

/-- Non-vacuity witness: Fel's identity on `(3, 5)` at `p = 2` matches `subsetPowerSum 4 ![3, 5]`.
-/
private theorem subsetPowerSum_four_witness :
    subsetPowerSum 4 (![3, 5] : Fin 2 → ℚ) = -3390 := by
  have h := subsetPowerSum_card_add_of_nonempty 2 (![3, 5] : Fin 2 → ℚ)
  rw [Fintype.card_fin, tupleEval_two_witness] at h
  rw [h, Fin.prod_univ_two]
  norm_num [Nat.factorial]

/-- Non-vacuity witness: `deltaSeq` evaluation on `(3, 5)` at degree `2`. -/
private theorem eval_deltaSeq_two_witness :
    eval 2 (deltaSeq (fun k ↦ (3 : ℚ) ^ k + 5 ^ k)) = 15 / 4 := by
  rw [eval_deltaSeq_eq_inv_two_pow_mul, eval_two]
  norm_num

/-- Non-triviality witness: `universal 4` is nonzero in `MvPolynomial ℕ ℚ`. -/
theorem universal_four_ne_zero : universal 4 ≠ 0 := by
  intro h
  have hev := congrArg (MvPolynomial.aeval fun k ↦ (1 : ℚ) ^ k) h
  rw [map_zero, ← eval_def, eval_four] at hev
  norm_num at hev

end Witnesses

end PaperLib.FelPolynomial
