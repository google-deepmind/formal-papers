module

public import PaperLib.Combinatorics.Enumerative.FelPolynomial.Basic
public import PaperLib.NumberTheory.BernoulliPolynomial.GeneratingKernel
public import PaperLib.NumberTheory.Bernoulli.Norlund
public import Mathlib.NumberTheory.BernoulliPolynomials
public import TauCeti.Analysis.Analytic.TaylorSeries
public import TauCeti.RingTheory.PowerSeries.Log.Basic
public import TauCeti.RingTheory.PowerSeries.Log.Eval
public import TauCeti.RingTheory.PowerSeries.Log.PiTopology

import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Mathlib.Basic.Real.Basic
import Mathlib.RingTheory.PowerSeries.Derivative
import Mathlib.RingTheory.PowerSeries.Inverse
import TauCeti.Analysis.Calculus.Deriv.Second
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

/-!
# Bernoulli–Barnes Polynomials, Formal Logarithms, and Analytic Generating Kernel

This module develops the multivariable Bernoulli–Barnes exponential generating power series over
arbitrary commutative $\mathbb{Q}$-algebras (bridged to
`PaperLib.PowerSeries.norlundBernoulliSeries`),
the Bernoulli–Barnes polynomials $B_n(x \mid \omega)$ (bridged to
`PaperLib.Polynomial.weightedNorlundBernoulli`) together with their algebraic, differential, and
low-degree
formulas, formal logarithm identities for the classical Bernoulli generating series via
`PaperLib.PowerSeries.dividedExp`, and the complex analytic generating kernel bridge via
`TauCeti.taylorSeries` and `iteratedDeriv`.

## Main declarations

- `PowerSeries.bernoulliBarnesSeries`,
  `PowerSeries.bernoulliBarnesSeries_eq_smul_norlundBernoulliSeries`,
  `PowerSeries.bernoulliBarnesSeries_def`, `PowerSeries.constantCoeff_bernoulliBarnesSeries`,
  `PowerSeries.map_bernoulliBarnesSeries`, `PowerSeries.bernoulliBarnesSeries_add`,
  `PowerSeries.bernoulliBarnesSeries_eq_rescale_mul_zero`,
  `PowerSeries.bernoulliBarnesSeries_empty`, `PowerSeries.bernoulliBarnesSeries_unique_one`,
  `PowerSeries.bernoulliBarnesSeries_mul_prod`: exponential generating power series of the
  Bernoulli–Barnes polynomials over commutative $\mathbb{Q}$-algebras
- `PowerSeries.logOf_bernoulliPowerSeries`, `PowerSeries.logOf_exp_sub_one_div_X`: formal
  logarithm formulas for `_root_.bernoulliPowerSeries` and `PaperLib.PowerSeries.dividedExp`
- `Polynomial.bernoulliBarnes`, `Polynomial.bernoulliBarnes_eq_C_mul_weightedNorlundBernoulli`,
  `Polynomial.bernoulliBarnes_def`, `Polynomial.coeff_bernoulliBarnes`,
  `Polynomial.eval_bernoulliBarnes`, `PowerSeries.coeff_bernoulliBarnesSeries`,
  `Polynomial.map_bernoulliBarnes`, `Polynomial.aeval_bernoulliBarnes`,
  `Polynomial.derivative_bernoulliBarnes_succ`, `Polynomial.eval_add_bernoulliBarnes`,
  `Polynomial.bernoulliBarnes_empty`, `Polynomial.bernoulliBarnes_unique_one`,
  `Polynomial.leadingCoeff_bernoulliBarnes`, `Polynomial.natDegree_bernoulliBarnes`,
  `Polynomial.bernoulliBarnes_ne_zero`: Bernoulli–Barnes polynomials and structural identities
- `Polynomial.bernoulliBarnes_zero`, `Polynomial.bernoulliBarnes_one`,
  `Polynomial.bernoulliBarnes_two`, `Polynomial.bernoulliBarnes_three`,
  `Polynomial.bernoulliBarnes_finTwo_two`, `Polynomial.bernoulliBarnes_finTwo_three_eval_one`:
  low-degree closed forms and concrete `Fin 2` witnesses
- `Bernoulli.bernoulliBarnesGenKernel`, `Bernoulli.bernoulliBarnesGenKernel_def`,
  `Bernoulli.bernoulliBarnesGenKernel_zero`, `Bernoulli.bernoulliBarnesGenKernel_of_ne_zero`,
  `Bernoulli.analyticAt_bernoulliBarnesGenKernel`,
  `Bernoulli.analyticAt_bernoulliBarnesGenKernel_zero`,
  `Bernoulli.taylorSeries_bernoulliBarnesGenKernel_zero`,
  `Bernoulli.iteratedDeriv_bernoulliBarnesGenKernel_zero`,
  `Bernoulli.bernoulliBarnesGenKernel_finTwo_one_ne_zero`: complex analytic generating kernel,
  Taylor series identification, iterated derivatives at $0$, and active-domain witness

## References

* Feihu Liu, Guoce Xin, Chen Zhang, *Three Simple Reduction Formulas for the Denumerant
  Functions*, arXiv:2404.13989 (2024) (source licensed under CC BY 4.0).
-/

public section

namespace PowerSeries

section GeneratingSeries

open PaperLib.PowerSeries

private lemma constantCoeff_bernoulliPowerSeries {R : Type*} [CommRing R] [Algebra ℚ R] :
    PowerSeries.constantCoeff (_root_.bernoulliPowerSeries R) = 1 := by
  rw [← coeff_zero_eq_constantCoeff, _root_.bernoulliPowerSeries, coeff_mk]
  simp

/-- Exponential generating power series
$e^{x X} \prod_{i \in \iota} \frac{X}{e^{\omega_i X} - 1} \in R\llbracket X \rrbracket$
of the Bernoulli–Barnes polynomials for unit parameters $\omega : \iota \to R^\times$ and
$x \in R$, realized as the $\prod_{i \in \iota} \omega_i^{-1}$ scalar normalization of
`PaperLib.PowerSeries.norlundBernoulliSeries`. -/
noncomputable def bernoulliBarnesSeries {R ι : Type*} [CommRing R] [Algebra ℚ R] [Fintype ι]
    (ω : ι → Rˣ) (x : R) : R⟦X⟧ :=
  (∏ i : ι, (↑(ω i)⁻¹ : R)) • PaperLib.PowerSeries.norlundBernoulliSeries x (fun i ↦ (ω i : R))

/-- Canonical bridge to `PaperLib.PowerSeries.norlundBernoulliSeries`:
`PowerSeries.bernoulliBarnesSeries ω x` equals
`(∏ i, (ω i : R)⁻¹) • PaperLib.PowerSeries.norlundBernoulliSeries x (fun i ↦ (ω i : R))`. -/
theorem bernoulliBarnesSeries_eq_smul_norlundBernoulliSeries {R ι : Type*} [CommRing R]
    [Algebra ℚ R] [Fintype ι] (ω : ι → Rˣ) (x : R) :
    bernoulliBarnesSeries ω x =
      (∏ i : ι, (↑(ω i)⁻¹ : R)) •
        PaperLib.PowerSeries.norlundBernoulliSeries x (fun i ↦ (ω i : R)) := by
  rw [bernoulliBarnesSeries]

/-- Definitional product formula for `PowerSeries.bernoulliBarnesSeries`. -/
theorem bernoulliBarnesSeries_def {R ι : Type*} [CommRing R] [Algebra ℚ R] [Fintype ι]
    (ω : ι → Rˣ) (x : R) :
    bernoulliBarnesSeries ω x =
      PowerSeries.rescale x (PowerSeries.exp R) *
        ∏ i : ι,
          (↑(ω i)⁻¹ : R) • PowerSeries.rescale (ω i : R) (_root_.bernoulliPowerSeries R) := by
  rw [bernoulliBarnesSeries_eq_smul_norlundBernoulliSeries, norlundBernoulliSeries_def,
    smul_eq_C_mul, mul_left_comm]
  congr 1
  rw [map_prod, ← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun i _ ↦ (PowerSeries.smul_eq_C_mul _ _).symm

/-- Constant term of `PowerSeries.bernoulliBarnesSeries ω x`:
$[X^0] G_{\omega}(x, X) = \prod_{i \in \iota} \omega_i^{-1}$. -/
@[simp]
theorem constantCoeff_bernoulliBarnesSeries {R ι : Type*} [CommRing R] [Algebra ℚ R] [Fintype ι]
    (ω : ι → Rˣ) (x : R) :
    PowerSeries.constantCoeff (bernoulliBarnesSeries ω x) = ∏ i : ι, (↑(ω i)⁻¹ : R) := by
  rw [bernoulliBarnesSeries_eq_smul_norlundBernoulliSeries, smul_eq_C_mul, map_mul,
    constantCoeff_C, constantCoeff_norlundBernoulliSeries, mul_one]

/-- Ring homomorphisms between commutative $\mathbb{Q}$-algebras preserve
`PowerSeries.bernoulliBarnesSeries`. -/
@[simp]
theorem map_bernoulliBarnesSeries {R S ι : Type*} [CommRing R] [Algebra ℚ R] [CommRing S]
    [Algebra ℚ S] [Fintype ι] (f : R →+* S) (ω : ι → Rˣ) (x : R) :
    PowerSeries.map f (bernoulliBarnesSeries ω x) =
      bernoulliBarnesSeries (fun i ↦ Units.map f.toMonoidHom (ω i)) (f x) := by
  rw [bernoulliBarnesSeries_eq_smul_norlundBernoulliSeries,
    bernoulliBarnesSeries_eq_smul_norlundBernoulliSeries, smul_eq_C_mul, smul_eq_C_mul,
    map_mul, map_C, map_prod, map_norlundBernoulliSeries]
  rfl

/-- Additive shift identity for `PowerSeries.bernoulliBarnesSeries`:
$G_\omega(x + y, X) = e^{y X} G_\omega(x, X)$. -/
theorem bernoulliBarnesSeries_add {R ι : Type*} [CommRing R] [Algebra ℚ R] [Fintype ι]
    (ω : ι → Rˣ) (x y : R) :
    bernoulliBarnesSeries ω (x + y) =
      PowerSeries.rescale y (PowerSeries.exp R) * bernoulliBarnesSeries ω x := by
  rw [bernoulliBarnesSeries_eq_smul_norlundBernoulliSeries,
    bernoulliBarnesSeries_eq_smul_norlundBernoulliSeries, norlundBernoulliSeries_add,
    mul_smul_comm]

/-- Multiplicative factorization of `PowerSeries.bernoulliBarnesSeries` from $x = 0$:
$G_\omega(x, X) = e^{x X} G_\omega(0, X)$. -/
theorem bernoulliBarnesSeries_eq_rescale_mul_zero {R ι : Type*} [CommRing R] [Algebra ℚ R]
    [Fintype ι] (ω : ι → Rˣ) (x : R) :
    bernoulliBarnesSeries ω x =
      PowerSeries.rescale x (PowerSeries.exp R) * bernoulliBarnesSeries ω 0 := by
  simpa only [zero_add] using bernoulliBarnesSeries_add ω 0 x

/-- Empty-index specialization of `PowerSeries.bernoulliBarnesSeries`:
for `[IsEmpty ι]`, $G_\omega(x, X) = e^{x X}$. -/
theorem bernoulliBarnesSeries_empty {R ι : Type*} [CommRing R] [Algebra ℚ R] [Fintype ι]
    [IsEmpty ι] (ω : ι → Rˣ) (x : R) :
    bernoulliBarnesSeries ω x = PowerSeries.rescale x (PowerSeries.exp R) := by
  rw [bernoulliBarnesSeries_eq_smul_norlundBernoulliSeries, Fintype.prod_empty, one_smul,
    norlundBernoulliSeries_isEmpty]

/-- Single-parameter unit specialization of `PowerSeries.bernoulliBarnesSeries`:
for `[Unique ι]` and $\omega \equiv 1$, $G_1(x, X) = e^{x X} B(X)$. -/
theorem bernoulliBarnesSeries_unique_one {R ι : Type*} [CommRing R] [Algebra ℚ R] [Fintype ι]
    [Unique ι] (x : R) :
    bernoulliBarnesSeries (fun _ : ι ↦ (1 : Rˣ)) x =
      PowerSeries.rescale x (PowerSeries.exp R) * _root_.bernoulliPowerSeries R := by
  let e : Fin 1 ≃ ι :=
    { toFun := fun _ ↦ default
      invFun := fun _ ↦ 0
      left_inv := fun _ ↦ Subsingleton.elim _ _
      right_inv := fun _ ↦ Subsingleton.elim _ _ }
  rw [bernoulliBarnesSeries_eq_smul_norlundBernoulliSeries, Fintype.prod_unique, inv_one,
    Units.val_one, one_smul, ← norlundBernoulliSeries_comp_equiv e x (fun _ : ι ↦ (1 : R)),
    show ((fun _ : ι ↦ (1 : R)) ∘ e) = (fun _ : Fin 1 ↦ (1 : R)) from rfl,
    norlundBernoulliSeries_finOne_one, bernoulliPoly_eq_mul_exp, mul_comm]

/-- Clearing denominators in `PowerSeries.bernoulliBarnesSeries`:
$G_\omega(x, X) \prod_{i \in \iota} (e^{\omega_i X} - 1) = X^{\lvert \iota \rvert} e^{x X}$. -/
theorem bernoulliBarnesSeries_mul_prod {R ι : Type*} [CommRing R] [Algebra ℚ R] [Fintype ι]
    (ω : ι → Rˣ) (x : R) :
    bernoulliBarnesSeries ω x *
        ∏ i : ι, (PowerSeries.rescale (ω i : R) (PowerSeries.exp R) - 1) =
      PowerSeries.X ^ Fintype.card ι * PowerSeries.rescale x (PowerSeries.exp R) := by
  rw [bernoulliBarnesSeries_eq_smul_norlundBernoulliSeries, smul_mul_assoc,
    norlundBernoulliSeries_mul_prod_exp_sub_one, smul_eq_C_mul, ← mul_assoc, ← mul_assoc,
    ← map_mul, ← Finset.prod_mul_distrib]
  have hprod : (∏ i : ι, (↑(ω i)⁻¹ : R) * (ω i : R)) = 1 :=
    Finset.prod_eq_one fun i _ ↦ Units.inv_mul (ω i)
  rw [hprod, map_one, one_mul, mul_comm]

end GeneratingSeries

section FormalLog

/-- Formal logarithm of the divided exponential series `PaperLib.PowerSeries.dividedExp`:
$\log\bigl(\mathrm{dividedExp}(R)\bigr) = -\log\bigl(B(X)\bigr)$ over any commutative
$\mathbb{Q}$-algebra $R$. -/
theorem logOf_exp_sub_one_div_X {R : Type*} [CommRing R] [Algebra ℚ R] :
    PowerSeries.logOf (PaperLib.PowerSeries.dividedExp R) =
      -PowerSeries.logOf (_root_.bernoulliPowerSeries R) := by
  have hsum := logOf_mul (PaperLib.PowerSeries.constantCoeff_dividedExp (R := R))
    (constantCoeff_bernoulliPowerSeries (R := R))
  rw [PaperLib.PowerSeries.dividedExp_mul_bernoulliPowerSeries, logOf_one] at hsum
  exact eq_neg_of_add_eq_zero_left hsum.symm

/-- Formal logarithm of the classical Bernoulli exponential generating series:
$\log\bigl(B(X)\bigr) = -\sum_{n=1}^\infty \frac{B'_n}{n! \cdot n} X^n$ over any commutative
$\mathbb{Q}$-algebra $R$. -/
theorem logOf_bernoulliPowerSeries {R : Type*} [CommRing R] [Algebra ℚ R] :
    PowerSeries.logOf (_root_.bernoulliPowerSeries R) =
      PowerSeries.mk fun n ↦
        if n = 0 then 0 else -algebraMap ℚ R (_root_.bernoulli' n / ((n.factorial : ℚ) * n)) := by
  have hneg : PowerSeries.logOf (_root_.bernoulliPowerSeries R) =
      -PowerSeries.logOf (PaperLib.PowerSeries.dividedExp R) := by
    rw [logOf_exp_sub_one_div_X, neg_neg]
  rw [hneg, PaperLib.PowerSeries.logOf_dividedExp]
  ext n
  cases n with
  | zero => simp
  | succ k =>
    simp only [map_neg, coeff_mk, Nat.succ_ne_zero, ↓reduceIte, mul_comm ((k + 1 : ℕ) : ℚ)]

end FormalLog

end PowerSeries

namespace Polynomial

section DefinitionAndBridge

open PaperLib.Polynomial

/-- The $n$-th Bernoulli–Barnes polynomial $B_n(X \mid \omega) \in R[X]$ for unit parameters
$\omega : \iota \to R^\times$ over a commutative $\mathbb{Q}$-algebra $R$, realized as the
$\prod_{i \in \iota} \omega_i^{-1}$ scalar multiple of
`PaperLib.Polynomial.weightedNorlundBernoulli`. -/
noncomputable def bernoulliBarnes {R ι : Type*} [CommRing R] [Algebra ℚ R] [Fintype ι]
    (ω : ι → Rˣ) (n : ℕ) : R[X] :=
  Polynomial.C (∏ i : ι, (↑(ω i)⁻¹ : R)) *
    PaperLib.Polynomial.weightedNorlundBernoulli n (fun i ↦ (ω i : R))

/-- Canonical bridge to `PaperLib.Polynomial.weightedNorlundBernoulli`:
`Polynomial.bernoulliBarnes ω n` equals
`Polynomial.C (∏ i, (ω i : R)⁻¹) *
PaperLib.Polynomial.weightedNorlundBernoulli n (fun i ↦ (ω i : R))`. -/
theorem bernoulliBarnes_eq_C_mul_weightedNorlundBernoulli {R ι : Type*} [CommRing R]
    [Algebra ℚ R] [Fintype ι] (ω : ι → Rˣ) (n : ℕ) :
    bernoulliBarnes ω n =
      Polynomial.C (∏ i : ι, (↑(ω i)⁻¹ : R)) *
        PaperLib.Polynomial.weightedNorlundBernoulli n (fun i ↦ (ω i : R)) := by
  rw [bernoulliBarnes]

/-- Definitional formula for `Polynomial.bernoulliBarnes`. -/
theorem bernoulliBarnes_def {R ι : Type*} [CommRing R] [Algebra ℚ R] [Fintype ι]
    (ω : ι → Rˣ) (n : ℕ) :
    bernoulliBarnes ω n =
      ∑ j ∈ Finset.range (n + 1), Polynomial.monomial j
        ((n.choose j : R) * (((n - j).factorial : ℚ) •
          PowerSeries.coeff (n - j) (PowerSeries.bernoulliBarnesSeries ω 0))) := by
  rw [bernoulliBarnes_eq_C_mul_weightedNorlundBernoulli,
    PaperLib.Polynomial.weightedNorlundBernoulli_def, Finset.mul_sum, ← Finset.sum_range_reflect]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hj_le : j ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  rw [Nat.add_succ_sub_one, add_zero, Nat.sub_sub_self hj_le, C_mul_monomial]
  congr 1
  rw [Nat.choose_symm hj_le, PowerSeries.bernoulliBarnesSeries_eq_smul_norlundBernoulliSeries,
    PowerSeries.coeff_smul, smul_eq_mul, Algebra.smul_def]
  ring

/-- Coefficient of $X^j$ in `Polynomial.bernoulliBarnes ω n`. -/
@[simp]
theorem coeff_bernoulliBarnes {R ι : Type*} [CommRing R] [Algebra ℚ R] [Fintype ι]
    (ω : ι → Rˣ) (n j : ℕ) :
    (bernoulliBarnes ω n).coeff j = if j ≤ n then
      (n.choose j : R) * (((n - j).factorial : ℚ) •
        PowerSeries.coeff (n - j) (PowerSeries.bernoulliBarnesSeries ω 0)) else 0 := by
  rw [bernoulliBarnes_def, finsetSum_coeff]
  simp only [coeff_monomial_apply]
  split_ifs with h
  · rw [Finset.sum_eq_single j]
    · simp
    · intro b _ hbj
      exact ite_eq_right hbj.symm
    · intro hj
      exact False.elim (hj (Finset.mem_range_succ_iff.mpr h))
  · refine Finset.sum_eq_zero fun b hb ↦ ?_
    rw [Finset.mem_range_succ_iff] at hb
    exact ite_eq_right (by omega)

/-- Evaluating `Polynomial.bernoulliBarnes ω n` at $x \in R$ extracts $n!$ times the $n$-th
coefficient of `PowerSeries.bernoulliBarnesSeries ω x`. -/
@[simp]
theorem eval_bernoulliBarnes {R ι : Type*} [CommRing R] [Algebra ℚ R] [Fintype ι]
    (ω : ι → Rˣ) (n : ℕ) (x : R) :
    (bernoulliBarnes ω n).eval x =
      (n.factorial : ℚ) • PowerSeries.coeff n (PowerSeries.bernoulliBarnesSeries ω x) := by
  rw [bernoulliBarnes_eq_C_mul_weightedNorlundBernoulli, eval_mul, eval_C,
    eval_weightedNorlundBernoulli, PowerSeries.bernoulliBarnesSeries_eq_smul_norlundBernoulliSeries,
    PowerSeries.coeff_smul, smul_eq_mul, Algebra.smul_def]
  ring

end DefinitionAndBridge

end Polynomial

namespace PowerSeries

/-- Coefficient formula for `PowerSeries.bernoulliBarnesSeries`:
$[X^n] G_\omega(x, X) = \frac{1}{n!} B_n(x \mid \omega)$. -/
theorem coeff_bernoulliBarnesSeries {R ι : Type*} [CommRing R] [Algebra ℚ R] [Fintype ι]
    (ω : ι → Rˣ) (x : R) (n : ℕ) :
    PowerSeries.coeff n (bernoulliBarnesSeries ω x) =
      (n.factorial : ℚ)⁻¹ • (Polynomial.bernoulliBarnes ω n).eval x := by
  rw [Polynomial.eval_bernoulliBarnes, smul_smul,
    inv_mul_cancel₀ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)), one_smul]

end PowerSeries

namespace Polynomial

section StructuralIdentities

open PaperLib.Polynomial

/-- Ring homomorphisms between commutative $\mathbb{Q}$-algebras preserve
`Polynomial.bernoulliBarnes`. -/
@[simp]
theorem map_bernoulliBarnes {R S ι : Type*} [CommRing R] [Algebra ℚ R] [CommRing S]
    [Algebra ℚ S] [Fintype ι] (f : R →+* S) (ω : ι → Rˣ) (n : ℕ) :
    (bernoulliBarnes ω n).map f =
      bernoulliBarnes (fun i ↦ Units.map f.toMonoidHom (ω i)) n := by
  rw [bernoulliBarnes_eq_C_mul_weightedNorlundBernoulli,
    bernoulliBarnes_eq_C_mul_weightedNorlundBernoulli,
    Polynomial.map_mul, Polynomial.map_C, map_prod, map_weightedNorlundBernoulli]
  rfl

/-- Algebra evaluation of `Polynomial.bernoulliBarnes ω n` at $x \in S$ agrees with evaluating
the mapped Bernoulli–Barnes polynomial over $S$. -/
theorem aeval_bernoulliBarnes {R S ι : Type*} [CommRing R] [Algebra ℚ R] [CommRing S]
    [Algebra ℚ S] [Algebra R S] [Fintype ι] (ω : ι → Rˣ) (n : ℕ) (x : S) :
    Polynomial.aeval x (bernoulliBarnes ω n) =
      (bernoulliBarnes (fun i ↦ Units.map (algebraMap R S).toMonoidHom (ω i)) n).eval x := by
  rw [← eval_map_algebraMap, map_bernoulliBarnes]

/-- Derivative identity for `Polynomial.bernoulliBarnes`:
$\frac{d}{dX} B_{n+1}(X \mid \omega) = (n + 1) B_n(X \mid \omega)$. -/
theorem derivative_bernoulliBarnes_succ {R ι : Type*} [CommRing R] [Algebra ℚ R] [Fintype ι]
    (ω : ι → Rˣ) (n : ℕ) :
    (bernoulliBarnes ω (n + 1)).derivative = ((n + 1 : ℕ) : R[X]) * bernoulliBarnes ω n := by
  rw [bernoulliBarnes_eq_C_mul_weightedNorlundBernoulli,
    bernoulliBarnes_eq_C_mul_weightedNorlundBernoulli, derivative_C_mul,
    derivative_weightedNorlundBernoulli_add_one, map_natCast]
  ring

/-- Translation identity for `Polynomial.bernoulliBarnes`:
$B_n(x + y \mid \omega) = \sum_{j=0}^n \binom{n}{j} B_j(x \mid \omega) y^{n - j}$. -/
theorem eval_add_bernoulliBarnes {R ι : Type*} [CommRing R] [Algebra ℚ R] [Fintype ι]
    (ω : ι → Rˣ) (n : ℕ) (x y : R) :
    (bernoulliBarnes ω n).eval (x + y) =
      ∑ j ∈ Finset.range (n + 1),
        (n.choose j : R) * (bernoulliBarnes ω j).eval x * y ^ (n - j) := by
  rw [bernoulliBarnes_eq_C_mul_weightedNorlundBernoulli, eval_mul, eval_C,
    eval_weightedNorlundBernoulli_add, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [bernoulliBarnes_eq_C_mul_weightedNorlundBernoulli, eval_mul, eval_C]
  ring

/-- Empty-index specialization of `Polynomial.bernoulliBarnes`:
for `[IsEmpty ι]`, $B_n(X \mid \omega) = X^n$. -/
theorem bernoulliBarnes_empty {R ι : Type*} [CommRing R] [Algebra ℚ R] [Fintype ι] [IsEmpty ι]
    (ω : ι → Rˣ) (n : ℕ) :
    bernoulliBarnes ω n = Polynomial.X ^ n := by
  rw [bernoulliBarnes_eq_C_mul_weightedNorlundBernoulli, Fintype.prod_empty, map_one, one_mul,
    weightedNorlundBernoulli_isEmpty]

/-- Single-parameter unit specialization of `Polynomial.bernoulliBarnes`:
for `[Unique ι]` and $\omega \equiv 1$, $B_n(X \mid 1)$ coincides with the classical Bernoulli
polynomial `Polynomial.bernoulli n` mapped into $R[X]$. -/
theorem bernoulliBarnes_unique_one {R ι : Type*} [CommRing R] [Algebra ℚ R] [Fintype ι]
    [Unique ι] (n : ℕ) :
    bernoulliBarnes (fun _ : ι ↦ (1 : Rˣ)) n = (Polynomial.bernoulli n).map (algebraMap ℚ R) := by
  let e : Fin 1 ≃ ι :=
    { toFun := fun _ ↦ default
      invFun := fun _ ↦ 0
      left_inv := fun _ ↦ Subsingleton.elim _ _
      right_inv := fun _ ↦ Subsingleton.elim _ _ }
  rw [bernoulliBarnes_eq_C_mul_weightedNorlundBernoulli, Fintype.prod_unique, inv_one,
    Units.val_one, map_one, one_mul,
    ← weightedNorlundBernoulli_comp_equiv e n (fun _ : ι ↦ (1 : R)),
    show ((fun _ : ι ↦ (1 : R)) ∘ e) = (fun _ : Fin 1 ↦ (1 : R)) from rfl,
    weightedNorlundBernoulli_finOne_one]

private lemma isUnit_prod_units_inv {R ι : Type*} [CommRing R] [Fintype ι] (ω : ι → Rˣ) :
    IsUnit (∏ i : ι, (↑(ω i)⁻¹ : R)) := by
  have h : (∏ i : ι, (↑(ω i)⁻¹ : R)) = (Units.coeHom R) (∏ i : ι, (ω i)⁻¹) := by
    rw [map_prod]
    rfl
  rw [h]
  exact Units.isUnit _

/-- Leading coefficient of `Polynomial.bernoulliBarnes ω n`:
$\mathrm{lc}\bigl(B_n(X \mid \omega)\bigr) = \prod_{i \in \iota} \omega_i^{-1}$. -/
theorem leadingCoeff_bernoulliBarnes {R ι : Type*} [CommRing R] [Algebra ℚ R] [Fintype ι]
    (ω : ι → Rˣ) (n : ℕ) :
    (bernoulliBarnes ω n).leadingCoeff = ∏ i : ι, (↑(ω i)⁻¹ : R) := by
  have hdeg : (bernoulliBarnes ω n).natDegree ≤ n :=
    Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun m hm ↦ by
      rw [coeff_bernoulliBarnes, ite_eq_right (not_le.mpr hm)]
  have htop : (bernoulliBarnes ω n).coeff n = ∏ i : ι, (↑(ω i)⁻¹ : R) := by
    rw [coeff_bernoulliBarnes]
    simp only [le_rfl, ↓reduceIte, Nat.choose_self, Nat.cast_one, one_mul, Nat.sub_self,
      Nat.factorial_zero, one_smul, PowerSeries.coeff_zero_eq_constantCoeff_apply,
      PowerSeries.constantCoeff_bernoulliBarnesSeries]
  by_cases hR : Nontrivial R
  · have hne : (∏ i : ι, (↑(ω i)⁻¹ : R)) ≠ 0 := (isUnit_prod_units_inv ω).ne_zero
    have hnat : (bernoulliBarnes ω n).natDegree = n :=
      le_antisymm hdeg (Polynomial.le_natDegree_of_ne_zero (htop ▸ hne))
    rw [Polynomial.leadingCoeff, hnat, htop]
  · rw [not_nontrivial_iff_subsingleton] at hR
    exact Subsingleton.elim _ _

/-- Exact degree of `Polynomial.bernoulliBarnes ω n` over any nontrivial commutative
$\mathbb{Q}$-algebra: $\deg B_n(X \mid \omega) = n$. -/
theorem natDegree_bernoulliBarnes {R ι : Type*} [CommRing R] [Algebra ℚ R] [Nontrivial R]
    [Fintype ι] (ω : ι → Rˣ) (n : ℕ) :
    (bernoulliBarnes ω n).natDegree = n := by
  refine le_antisymm ?_ ?_
  · refine Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun m hm ↦ ?_
    rw [coeff_bernoulliBarnes, ite_eq_right (not_le.mpr hm)]
  · refine Polynomial.le_natDegree_of_ne_zero ?_
    rw [coeff_bernoulliBarnes]
    simp only [le_rfl, ↓reduceIte, Nat.choose_self, Nat.cast_one, one_mul, Nat.sub_self,
      Nat.factorial_zero, one_smul, PowerSeries.coeff_zero_eq_constantCoeff_apply,
      PowerSeries.constantCoeff_bernoulliBarnesSeries]
    exact (isUnit_prod_units_inv ω).ne_zero

/-- Nonvanishing of `Polynomial.bernoulliBarnes ω n` over every nontrivial commutative
$\mathbb{Q}$-algebra $R$ and every parameter tuple $\omega : \iota \to R^\times$. -/
theorem bernoulliBarnes_ne_zero {R ι : Type*} [CommRing R] [Algebra ℚ R] [Nontrivial R]
    [Fintype ι] (ω : ι → Rˣ) (n : ℕ) :
    bernoulliBarnes ω n ≠ 0 := by
  intro h
  have hlc := leadingCoeff_bernoulliBarnes ω n
  rw [h, leadingCoeff_zero] at hlc
  exact (isUnit_prod_units_inv ω).ne_zero hlc.symm

end StructuralIdentities

section LowDegreeAndWitnesses

open PaperLib.Polynomial

private lemma bernoulliBarnesSeries_zero_eq_prod {R ι : Type*} [CommRing R] [Algebra ℚ R]
    [Fintype ι] (ω : ι → Rˣ) :
    PowerSeries.bernoulliBarnesSeries ω 0 =
      PowerSeries.C (∏ i : ι, (↑(ω i)⁻¹ : R)) *
        ∏ i : ι, PowerSeries.rescale (ω i : R) (_root_.bernoulliPowerSeries R) := by
  rw [PowerSeries.bernoulliBarnesSeries_eq_smul_norlundBernoulliSeries,
    PaperLib.PowerSeries.norlundBernoulliSeries_def, PowerSeries.rescale_zero_apply,
    PowerSeries.constantCoeff_exp, map_one, one_mul, PowerSeries.smul_eq_C_mul]

private lemma coeff_prod_rescale_bernoulli_zero {R ι : Type*} [CommRing R] [Algebra ℚ R]
    [Fintype ι] (ω : ι → Rˣ) :
    PowerSeries.coeff 0
        (∏ i : ι, PowerSeries.rescale (ω i : R) (_root_.bernoulliPowerSeries R)) =
      1 := by
  rw [PowerSeries.coeff_zero_eq_constantCoeff_apply, map_prod]
  refine Finset.prod_eq_one fun i _ ↦ ?_
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_rescale, pow_zero,
    one_mul, _root_.bernoulliPowerSeries, PowerSeries.coeff_mk]
  simp

private lemma logOf_prod_rescale_bernoulli {R ι : Type*} [CommRing R] [Algebra ℚ R]
    [Fintype ι] (ω : ι → Rˣ) :
    PowerSeries.logOf
        (∏ i : ι, PowerSeries.rescale (ω i : R) (_root_.bernoulliPowerSeries R)) =
      PowerSeries.mk fun n ↦
        if n = 0 then 0
        else -algebraMap ℚ R (_root_.bernoulli' n / ((n.factorial : ℚ) * n)) *
          ∑ i : ι, (ω i : R) ^ n := by
  have h1 : ∀ i ∈ (Finset.univ : Finset ι),
      PowerSeries.constantCoeff
        (PowerSeries.rescale (ω i : R) (_root_.bernoulliPowerSeries R)) = 1 := by
    intro i _
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_rescale, pow_zero,
      one_mul, _root_.bernoulliPowerSeries, PowerSeries.coeff_mk]
    simp
  rw [PowerSeries.logOf_prod h1]
  have hB1 : PowerSeries.constantCoeff (_root_.bernoulliPowerSeries R) = 1 := by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, _root_.bernoulliPowerSeries,
      PowerSeries.coeff_mk]
    simp
  ext n
  rw [map_sum, PowerSeries.coeff_mk]
  cases n with
  | zero =>
    simp only [↓reduceIte]
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    rw [PowerSeries.logOf_rescale _ hB1, PowerSeries.coeff_rescale, pow_zero, one_mul,
      PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.constantCoeff_logOf hB1]
  | succ k =>
    simp only [Nat.succ_ne_zero, ↓reduceIte, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [PowerSeries.logOf_rescale _ hB1, PowerSeries.coeff_rescale,
      PowerSeries.logOf_bernoulliPowerSeries, PowerSeries.coeff_mk,
      ite_eq_right (Nat.succ_ne_zero k), mul_comm]

private lemma coeff_prod_rescale_bernoulli_low {R ι : Type*} [CommRing R] [Algebra ℚ R]
    [Fintype ι] (ω : ι → Rˣ) :
    PowerSeries.coeff 0 (∏ i : ι, PowerSeries.rescale (ω i : R) (_root_.bernoulliPowerSeries R)) =
      1 ∧
    PowerSeries.coeff 1 (∏ i : ι, PowerSeries.rescale (ω i : R) (_root_.bernoulliPowerSeries R)) =
      -algebraMap ℚ R (1 / 2 : ℚ) * ∑ i : ι, (ω i : R) ∧
    ((2 : ℕ).factorial : ℚ) • PowerSeries.coeff 2
        (∏ i : ι, PowerSeries.rescale (ω i : R) (_root_.bernoulliPowerSeries R)) =
      algebraMap ℚ R (1 / 4 : ℚ) * (∑ i : ι, (ω i : R)) ^ 2 -
        algebraMap ℚ R (1 / 12 : ℚ) * ∑ i : ι, (ω i : R) ^ 2 ∧
    ((3 : ℕ).factorial : ℚ) • PowerSeries.coeff 3
        (∏ i : ι, PowerSeries.rescale (ω i : R) (_root_.bernoulliPowerSeries R)) =
      -algebraMap ℚ R (1 / 8 : ℚ) *
        ((∑ i : ι, (ω i : R)) ^ 3 - (∑ i : ι, (ω i : R)) * ∑ i : ι, (ω i : R) ^ 2) := by
  set F : PowerSeries R :=
    ∏ i : ι, PowerSeries.rescale (ω i : R) (_root_.bernoulliPowerSeries R)
  set p₁ : R := ∑ i : ι, (ω i : R)
  set p₂ : R := ∑ i : ι, (ω i : R) ^ 2
  have hF0 : PowerSeries.constantCoeff F = 1 := by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply]
    exact coeff_prod_rescale_bernoulli_zero ω
  have hlog := PowerSeries.logDeriv_mul F hF0
  rw [PowerSeries.logDeriv_def, logOf_prod_rescale_bernoulli ω] at hlog
  set L : PowerSeries R := PowerSeries.derivative (PowerSeries.mk fun n ↦
    if n = 0 then 0
    else -algebraMap ℚ R (_root_.bernoulli' n / ((n.factorial : ℚ) * n)) *
      ∑ i : ι, (ω i : R) ^ n)
  have hL0 : PowerSeries.coeff 0 L = -algebraMap ℚ R (1 / 2 : ℚ) * p₁ := by
    rw [PowerSeries.coeff_derivative, PowerSeries.coeff_mk]
    have h10 : (0 + 1 : ℕ) ≠ 0 := by decide
    rw [ite_eq_right h10]
    simp [p₁]
  have hL1 : PowerSeries.coeff 1 L = -algebraMap ℚ R (1 / 12 : ℚ) * p₂ := by
    rw [PowerSeries.coeff_derivative, PowerSeries.coeff_mk]
    have h20 : (1 + 1 : ℕ) ≠ 0 := by decide
    rw [ite_eq_right h20, show (1 + 1 : ℕ) = 2 by rfl, _root_.bernoulli'_two,
      Nat.factorial_two, Nat.cast_ofNat, Nat.cast_one]
    have hq : ((6⁻¹ : ℚ) / (2 * 2) * 2) = 1 / 12 := by norm_num
    have h11 : ((1 : R) + 1) = algebraMap ℚ R 2 := by
      rw [map_ofNat]; norm_num
    rw [h11, neg_mul, neg_mul, mul_assoc, mul_comm (∑ i : ι, (ω i : R) ^ 2) _,
      ← mul_assoc, ← map_mul, hq, ← neg_mul]
  have hL2 : PowerSeries.coeff 2 L = 0 := by
    rw [PowerSeries.coeff_derivative, PowerSeries.coeff_mk]
    have h30 : (2 + 1 : ℕ) ≠ 0 := by decide
    rw [ite_eq_right h30]
    change -(algebraMap ℚ R (_root_.bernoulli' 3 / ((3 : ℕ).factorial * (3 : ℕ)))) *
        (∑ i : ι, (ω i : R) ^ 3) * ((2 : R) + 1) = 0
    rw [_root_.bernoulli'_three, zero_div, map_zero, neg_zero, zero_mul, zero_mul]
  have hc0 : PowerSeries.coeff 0 F = 1 := coeff_prod_rescale_bernoulli_zero ω
  have hd0 := congr_arg (PowerSeries.coeff 0) hlog
  change PowerSeries.coeff 0 (L * F) = PowerSeries.coeff 0 (PowerSeries.derivative F) at hd0
  rw [PowerSeries.coeff_mul, Finset.Nat.antidiagonal_zero, Finset.sum_singleton,
    hL0, hc0, mul_one, PowerSeries.coeff_derivative, zero_add, Nat.cast_zero, zero_add,
    mul_one] at hd0
  have hc1 : PowerSeries.coeff 1 F = -algebraMap ℚ R (1 / 2 : ℚ) * p₁ := hd0.symm
  have hd1 := congr_arg (PowerSeries.coeff 1) hlog
  change PowerSeries.coeff 1 (L * F) = PowerSeries.coeff 1 (PowerSeries.derivative F) at hd1
  have had1 : Finset.HasAntidiagonal.antidiagonal (1 : ℕ) = {(0, 1), (1, 0)} := rfl
  rw [PowerSeries.coeff_mul, had1, Finset.sum_insert (by decide), Finset.sum_singleton,
    hL0, hL1, hc0, hc1, mul_one, PowerSeries.coeff_derivative] at hd1
  have hc2_two : ((2 : ℕ).factorial : ℚ) • PowerSeries.coeff 2 F =
      algebraMap ℚ R (1 / 4 : ℚ) * p₁ ^ 2 - algebraMap ℚ R (1 / 12 : ℚ) * p₂ := by
    rw [show (1 + 1 : ℕ) = 2 by rfl, Nat.cast_one, one_add_one_eq_two] at hd1
    rw [Algebra.smul_def, Nat.factorial_two, Nat.cast_ofNat, map_ofNat, mul_comm, ← hd1]
    have h14 : algebraMap ℚ R (1 / 2 : ℚ) * algebraMap ℚ R (1 / 2 : ℚ) =
        algebraMap ℚ R (1 / 4 : ℚ) := by
      rw [← map_mul]; norm_num
    linear_combination p₁ ^ 2 * h14
  have hc2 : PowerSeries.coeff 2 F =
      algebraMap ℚ R (1 / 8 : ℚ) * p₁ ^ 2 - algebraMap ℚ R (1 / 24 : ℚ) * p₂ := by
    have h := congr_arg (algebraMap ℚ R (1 / 2 : ℚ) * ·) hc2_two
    rw [Algebra.smul_def, ← mul_assoc, ← map_mul] at h
    have h1 : ((1 / 2 : ℚ) * ((2 : ℕ).factorial : ℚ)) = 1 := by norm_num
    have h18 : (1 / 2 : ℚ) * (1 / 4 : ℚ) = 1 / 8 := by norm_num
    have h124 : (1 / 2 : ℚ) * (1 / 12 : ℚ) = 1 / 24 := by norm_num
    rw [h1, map_one, one_mul, mul_sub, ← mul_assoc, ← mul_assoc, ← map_mul, ← map_mul,
      h18, h124] at h
    exact h
  have hd2 := congr_arg (PowerSeries.coeff 2) hlog
  change PowerSeries.coeff 2 (L * F) = PowerSeries.coeff 2 (PowerSeries.derivative F) at hd2
  have had2 : Finset.HasAntidiagonal.antidiagonal (2 : ℕ) = {(0, 2), (1, 1), (2, 0)} := rfl
  rw [PowerSeries.coeff_mul, had2, Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_singleton] at hd2
  simp only [hL0, hL1, hL2, hc0, hc1, hc2, zero_mul, add_zero] at hd2
  rw [PowerSeries.coeff_derivative] at hd2
  have hc3_six : ((3 : ℕ).factorial : ℚ) • PowerSeries.coeff 3 F =
      -algebraMap ℚ R (1 / 8 : ℚ) * (p₁ ^ 3 - p₁ * p₂) := by
    rw [show (2 + 1 : ℕ) = 3 by rfl, Nat.cast_ofNat] at hd2
    have hsm : ((3 : ℕ).factorial : ℚ) • PowerSeries.coeff 3 F =
        (2 : R) * (PowerSeries.coeff 3 F * ((2 : R) + 1)) := by
      rw [Algebra.smul_def, show (3 : ℕ).factorial = 6 by decide, Nat.cast_ofNat, map_ofNat]
      ring
    rw [hsm, ← hd2]
    have h2 : (algebraMap ℚ R (2 : ℚ) : R) = 2 := map_ofNat (algebraMap ℚ R) 2
    have h18 : algebraMap ℚ R (1 / 2 : ℚ) * algebraMap ℚ R (1 / 8 : ℚ) * 2 =
        algebraMap ℚ R (1 / 8 : ℚ) := by
      rw [← h2, ← map_mul, ← map_mul]; norm_num
    have h124 : algebraMap ℚ R (1 / 2 : ℚ) * algebraMap ℚ R (1 / 24 : ℚ) * 2 =
        algebraMap ℚ R (1 / 24 : ℚ) := by
      rw [← h2, ← map_mul, ← map_mul]; norm_num
    have h112 : algebraMap ℚ R (1 / 12 : ℚ) * algebraMap ℚ R (1 / 2 : ℚ) * 2 =
        algebraMap ℚ R (1 / 12 : ℚ) := by
      rw [← h2, ← map_mul, ← map_mul]; norm_num
    have hsplit : algebraMap ℚ R (1 / 24 : ℚ) + algebraMap ℚ R (1 / 12 : ℚ) =
        algebraMap ℚ R (1 / 8 : ℚ) := by
      rw [← map_add]; norm_num
    linear_combination -p₁ ^ 3 * h18 + (p₁ * p₂) * (h124 + h112 + hsplit)
  exact ⟨hc0, hc1, hc2_two, hc3_six⟩

/-- Explicit degree-$0$ Bernoulli–Barnes polynomial:
$B_0(X \mid \omega) = \prod_{i \in \iota} \omega_i^{-1}$. -/
@[simp]
theorem bernoulliBarnes_zero {R ι : Type*} [CommRing R] [Algebra ℚ R] [Fintype ι]
    (ω : ι → Rˣ) :
    bernoulliBarnes ω 0 = Polynomial.C (∏ i : ι, (↑(ω i)⁻¹ : R)) := by
  rw [bernoulliBarnes_eq_C_mul_weightedNorlundBernoulli, weightedNorlundBernoulli_zero, mul_one]

/-- Explicit degree-$1$ Bernoulli–Barnes polynomial:
$B_1(X \mid \omega) = \bigl(\prod_i \omega_i^{-1}\bigr)
\bigl(X - \frac{1}{2}\sum_i \omega_i\bigr)$. -/
theorem bernoulliBarnes_one {R ι : Type*} [CommRing R] [Algebra ℚ R] [Fintype ι]
    (ω : ι → Rˣ) :
    bernoulliBarnes ω 1 =
      Polynomial.C (∏ i : ι, (↑(ω i)⁻¹ : R)) *
        (Polynomial.X - Polynomial.C (algebraMap ℚ R (1 / 2 : ℚ) * ∑ i : ι, (ω i : R))) := by
  rw [bernoulliBarnes_eq_C_mul_weightedNorlundBernoulli, weightedNorlundBernoulli_one]

/-- Explicit degree-$2$ Bernoulli–Barnes polynomial:
$B_2(X \mid \omega) = \bigl(\prod_{i} \omega_i^{-1}\bigr)\bigl(X^2 - (\sum_i \omega_i) X +
\frac{1}{4}(\sum_i \omega_i)^2 - \frac{1}{12}\sum_i \omega_i^2\bigr)$. -/
theorem bernoulliBarnes_two {R ι : Type*} [CommRing R] [Algebra ℚ R] [Fintype ι]
    (ω : ι → Rˣ) :
    bernoulliBarnes ω 2 =
      Polynomial.C (∏ i : ι, (↑(ω i)⁻¹ : R)) *
        (Polynomial.X ^ 2 - Polynomial.C (∑ i : ι, (ω i : R)) * Polynomial.X +
          Polynomial.C (algebraMap ℚ R (1 / 4 : ℚ) * (∑ i : ι, (ω i : R)) ^ 2 -
            algebraMap ℚ R (1 / 12 : ℚ) * ∑ i : ι, (ω i : R) ^ 2)) := by
  have hlow := coeff_prod_rescale_bernoulli_low ω
  rw [bernoulliBarnes_def, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
  simp only [Nat.sub_zero, Nat.choose_zero_right, Nat.cast_one, one_mul,
    show 2 - 1 = 1 by rfl, Nat.factorial_one, one_smul, Nat.sub_self, Nat.factorial_zero,
    Nat.choose_self, bernoulliBarnesSeries_zero_eq_prod, PowerSeries.coeff_C_mul,
    ← C_mul_X_pow_eq_monomial, pow_zero, pow_one]
  rw [← mul_smul_comm, hlow.1, hlow.2.1, hlow.2.2.1, mul_one]
  have hChalf : (2 : R[X]) * Polynomial.C (algebraMap ℚ R (1 / 2 : ℚ)) = 1 := by
    have hhalf : (2 : R) * algebraMap ℚ R (1 / 2 : ℚ) = 1 := by
      rw [← map_ofNat (algebraMap ℚ R) 2, ← map_mul]
      norm_num
    have hC := congr_arg Polynomial.C hhalf
    rwa [map_mul, map_ofNat, map_one] at hC
  have hc2 : (2 : ℕ).choose 1 = 2 := by decide
  rw [hc2, Nat.cast_ofNat]
  simp only [neg_mul, map_mul, map_ofNat, map_neg, map_sub, mul_one]
  linear_combination
    -C (∏ i : ι, (↑(ω i)⁻¹ : R)) * C (∑ i : ι, (ω i : R)) * X * hChalf

/-- Explicit degree-$3$ Bernoulli–Barnes polynomial:
$B_3(X \mid \omega) = \bigl(\prod_{i} \omega_i^{-1}\bigr)\bigl(X^3 - \frac{3}{2}(\sum_i \omega_i)
X^2 + (\frac{3}{4}(\sum_i \omega_i)^2 - \frac{1}{4}\sum_i \omega_i^2) X -
\frac{1}{8}((\sum_i \omega_i)^3 - (\sum_i \omega_i)(\sum_i \omega_i^2))\bigr)$. -/
theorem bernoulliBarnes_three {R ι : Type*} [CommRing R] [Algebra ℚ R] [Fintype ι]
    (ω : ι → Rˣ) :
    bernoulliBarnes ω 3 =
      Polynomial.C (∏ i : ι, (↑(ω i)⁻¹ : R)) *
        (Polynomial.X ^ 3 -
          Polynomial.C (algebraMap ℚ R (3 / 2 : ℚ) * ∑ i : ι, (ω i : R)) * Polynomial.X ^ 2 +
          Polynomial.C (algebraMap ℚ R (3 / 4 : ℚ) * (∑ i : ι, (ω i : R)) ^ 2 -
            algebraMap ℚ R (1 / 4 : ℚ) * ∑ i : ι, (ω i : R) ^ 2) * Polynomial.X -
          Polynomial.C (algebraMap ℚ R (1 / 8 : ℚ) *
            ((∑ i : ι, (ω i : R)) ^ 3 -
              (∑ i : ι, (ω i : R)) * ∑ i : ι, (ω i : R) ^ 2))) := by
  have hlow := coeff_prod_rescale_bernoulli_low ω
  rw [bernoulliBarnes_def, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
    Finset.sum_range_one]
  simp only [Nat.choose_zero_right, Nat.cast_one, one_mul, one_smul,
    Nat.sub_self, Nat.factorial_zero, Nat.choose_self, bernoulliBarnesSeries_zero_eq_prod,
    PowerSeries.coeff_C_mul, ← C_mul_X_pow_eq_monomial, pow_zero, pow_one]
  rw [show 3 - 0 = 3 by rfl, show 3 - 1 = 2 by rfl, show 3 - 2 = 1 by rfl,
    Nat.factorial_one, Nat.cast_one, one_smul, ← mul_smul_comm, ← mul_smul_comm,
    hlow.1, hlow.2.1, hlow.2.2.1, hlow.2.2.2, mul_one]
  have hc31 : (3 : ℕ).choose 1 = 3 := by decide
  have hc32 : (3 : ℕ).choose 2 = 3 := by decide
  rw [hc31, hc32, Nat.cast_ofNat]
  set p₁ : R := ∑ i : ι, (ω i : R)
  set p₂ : R := ∑ i : ι, (ω i : R) ^ 2
  have h3half : (3 : R) * (algebraMap ℚ R (1 / 2 : ℚ) * p₁) =
      algebraMap ℚ R (3 / 2 : ℚ) * p₁ := by
    rw [← map_ofNat (algebraMap ℚ R) 3, ← mul_assoc, ← map_mul]
    norm_num
  have h3quar : (3 : R) * (algebraMap ℚ R (1 / 4 : ℚ) * p₁ ^ 2 -
      algebraMap ℚ R (1 / 12 : ℚ) * p₂) =
      algebraMap ℚ R (3 / 4 : ℚ) * p₁ ^ 2 - algebraMap ℚ R (1 / 4 : ℚ) * p₂ := by
    rw [← map_ofNat (algebraMap ℚ R) 3, mul_sub, ← mul_assoc, ← mul_assoc,
      ← map_mul, ← map_mul]
    norm_num
  rw [← h3half, ← h3quar]
  simp only [neg_mul, map_neg, map_mul, map_sub, map_ofNat, map_one]
  ring

/-- Explicit `Fin 2` evaluation check: for $\omega = (1, 2)$ over $\mathbb{Q}$,
$B_2(X \mid (1, 2)) = \frac{1}{2} X^2 - \frac{3}{2} X + \frac{11}{12}$. -/
theorem bernoulliBarnes_finTwo_two :
    bernoulliBarnes ![1, Units.mk0 (2 : ℚ) (by norm_num)] 2 =
      Polynomial.C (1 / 2 : ℚ) * Polynomial.X ^ 2 -
        Polynomial.C (3 / 2 : ℚ) * Polynomial.X + Polynomial.C (11 / 12 : ℚ) := by
  let ω : Fin 2 → ℚˣ := ![1, Units.mk0 (2 : ℚ) (by norm_num)]
  have hP : (∏ i : Fin 2, (↑(ω i)⁻¹ : ℚ)) = 1 / 2 := by simp [ω]
  have hp1 : (∑ i : Fin 2, (ω i : ℚ)) = 3 := by simp [ω]; norm_num
  have hp2 : (∑ i : Fin 2, (ω i : ℚ) ^ 2) = 5 := by simp [ω]; norm_num
  change bernoulliBarnes ω 2 = _
  rw [bernoulliBarnes_two, hP, hp1, hp2]
  simp only [Algebra.algebraMap_self, RingHom.id_apply]
  rw [show (1 / 4 : ℚ) * 3 ^ 2 - 1 / 12 * 5 = 11 / 6 by norm_num,
    mul_add, mul_sub, ← mul_assoc, ← C_mul, ← C_mul]
  norm_num

/-- Concrete `Fin 2` evaluation witness: $B_3(1 \mid (1, 2)) = \frac{1}{4}$. -/
theorem bernoulliBarnes_finTwo_three_eval_one :
    (bernoulliBarnes ![1, Units.mk0 (2 : ℚ) (by norm_num)] 3).eval 1 = 1 / 4 := by
  rw [bernoulliBarnes_three]
  simp only [Fin.prod_univ_two, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
    Algebra.algebraMap_self, RingHom.id_apply, eval_mul, eval_sub, eval_add, eval_C, eval_pow,
    eval_X]
  norm_num

end LowDegreeAndWitnesses

end Polynomial

namespace Bernoulli

section ComplexKernel

open Complex Topology

/-- Complex analytic Bernoulli–Barnes generating kernel
$K_\omega(x, s) = e^{x s} \prod_{i \in \iota} \omega_i^{-1} g(0, \omega_i s)$ for
$\omega : \iota \to \mathbb{C}^\times$ and $x, s \in \mathbb{C}$, defined via the
removable-singularity kernel `Bernoulli.bernoulliGenKernel`. -/
noncomputable def bernoulliBarnesGenKernel {ι : Type*} [Fintype ι] (ω : ι → ℂˣ)
    (x s : ℂ) : ℂ :=
  Complex.exp (x * s) * ∏ i : ι, (ω i : ℂ)⁻¹ * bernoulliGenKernel 0 ((ω i : ℂ) * s)

/-- Definitional formula for `Bernoulli.bernoulliBarnesGenKernel`. -/
theorem bernoulliBarnesGenKernel_def {ι : Type*} [Fintype ι] (ω : ι → ℂˣ) (x s : ℂ) :
    bernoulliBarnesGenKernel ω x s =
      Complex.exp (x * s) * ∏ i : ι, (ω i : ℂ)⁻¹ * bernoulliGenKernel 0 ((ω i : ℂ) * s) := by
  rw [bernoulliBarnesGenKernel]

/-- At $s = 0$, `Bernoulli.bernoulliBarnesGenKernel ω x 0` evaluates to
$\prod_{i \in \iota} \omega_i^{-1}$. -/
@[simp, grind =]
theorem bernoulliBarnesGenKernel_zero {ι : Type*} [Fintype ι] (ω : ι → ℂˣ) (x : ℂ) :
    bernoulliBarnesGenKernel ω x 0 = ∏ i : ι, (ω i : ℂ)⁻¹ := by
  simp [bernoulliBarnesGenKernel_def]

/-- Away from $s = 0$ and away from the exponential poles $e^{\omega_i s} = 1$,
$K_\omega(x, s) =
\frac{s^{\lvert \iota \rvert} e^{x s}}{\prod_{i \in \iota} (e^{\omega_i s} - 1)}$. -/
theorem bernoulliBarnesGenKernel_of_ne_zero {ι : Type*} [Fintype ι] (ω : ι → ℂˣ) (x : ℂ)
    {s : ℂ} (hs : s ≠ 0) (hω : ∀ i : ι, Complex.exp ((ω i : ℂ) * s) - 1 ≠ 0) :
    bernoulliBarnesGenKernel ω x s =
      s ^ Fintype.card ι * Complex.exp (x * s) /
        ∏ i : ι, (Complex.exp ((ω i : ℂ) * s) - 1) := by
  have hprod_ne : (∏ i : ι, (Complex.exp ((ω i : ℂ) * s) - 1)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun i _ ↦ hω i
  refine eq_div_of_mul_eq hprod_ne ?_
  rw [bernoulliBarnesGenKernel_def, mul_assoc, ← Finset.prod_mul_distrib]
  have hprod : (∏ i : ι,
      ((ω i : ℂ)⁻¹ * bernoulliGenKernel 0 ((ω i : ℂ) * s)) *
        (Complex.exp ((ω i : ℂ) * s) - 1)) = s ^ Fintype.card ι := by
    calc (∏ i : ι,
          ((ω i : ℂ)⁻¹ * bernoulliGenKernel 0 ((ω i : ℂ) * s)) *
            (Complex.exp ((ω i : ℂ) * s) - 1))
        = ∏ _i : ι, s := by
          refine Finset.prod_congr rfl fun i _ ↦ ?_
          have hne : (ω i : ℂ) * s ≠ 0 := mul_ne_zero (Units.ne_zero (ω i)) hs
          rw [bernoulliGenKernel_of_ne_zero 0 hne, zero_mul, Complex.exp_zero, mul_one,
            mul_div_assoc', div_mul_cancel₀ _ (hω i),
            inv_mul_cancel_left₀ (Units.ne_zero (ω i))]
      _ = s ^ Fintype.card ι := by
          rw [Finset.prod_const, Finset.card_univ]
  rw [hprod, mul_comm]

private lemma analyticAt_bernoulliGenKernel_comp_mul {a x : ℂ}
    (ha : ‖a * x‖ < 2 * Real.pi) :
    AnalyticAt ℂ (fun s : ℂ ↦ bernoulliGenKernel 0 (a * s)) x :=
  (analyticAt_bernoulliGenKernel 0 ha).comp (analyticAt_const.mul analyticAt_id)

/-- For every $x \in \mathbb{C}$, $s \mapsto K_\omega(x, s)$ is complex analytic at every $s$
satisfying $\|\omega_i s\| < 2\pi$ for all $i \in \iota$. -/
theorem analyticAt_bernoulliBarnesGenKernel {ι : Type*} [Fintype ι] (ω : ι → ℂˣ) (x : ℂ)
    {s : ℂ} (hs : ∀ i : ι, ‖(ω i : ℂ) * s‖ < 2 * Real.pi) :
    AnalyticAt ℂ (bernoulliBarnesGenKernel ω x) s := by
  have hexp : AnalyticAt ℂ (fun z : ℂ ↦ Complex.exp (x * z)) s :=
    (Complex.differentiable_exp.analyticAt _).comp (analyticAt_const.mul analyticAt_id)
  have hprod : AnalyticAt ℂ
      (fun z : ℂ ↦ ∏ i : ι, (ω i : ℂ)⁻¹ * bernoulliGenKernel 0 ((ω i : ℂ) * z)) s :=
    Finset.analyticAt_fun_prod Finset.univ fun i _ ↦
      analyticAt_const.mul (analyticAt_bernoulliGenKernel_comp_mul (hs i))
  exact hexp.mul hprod

/-- For every $x \in \mathbb{C}$, $s \mapsto K_\omega(x, s)$ is complex analytic at $s = 0$. -/
theorem analyticAt_bernoulliBarnesGenKernel_zero {ι : Type*} [Fintype ι] (ω : ι → ℂˣ) (x : ℂ) :
    AnalyticAt ℂ (bernoulliBarnesGenKernel ω x) 0 :=
  analyticAt_bernoulliBarnesGenKernel ω x fun i ↦ by simp [Real.pi_pos]

private lemma coeff_taylorSeries_zero_eq_inv_factorial_mul_iteratedDeriv {f : ℂ → ℂ}
    (hf : AnalyticAt ℂ f 0) (n : ℕ) :
    PowerSeries.coeff n (TauCeti.taylorSeries f 0) =
      (n.factorial : ℂ)⁻¹ * iteratedDeriv n f 0 := by
  have hcoeff := hf.hasFPowerSeriesAt.coeff_taylorSeries n
  rw [FormalMultilinearSeries.coeff_ofScalars, div_eq_inv_mul] at hcoeff
  exact hcoeff

private lemma taylorSeries_comp_mul_zero {f : ℂ → ℂ} (hf : AnalyticAt ℂ f 0) (c : ℂ) :
    TauCeti.taylorSeries (fun s : ℂ ↦ f (c * s)) 0 =
      PowerSeries.rescale c (TauCeti.taylorSeries f 0) := by
  have hf0 : AnalyticAt ℂ f (c * (0 : ℂ)) := by simpa only [mul_zero] using hf
  have hfc : AnalyticAt ℂ (fun s : ℂ ↦ f (c * s)) 0 :=
    hf0.comp (analyticAt_const.mul analyticAt_id)
  ext n
  rw [coeff_taylorSeries_zero_eq_inv_factorial_mul_iteratedDeriv hfc n,
    PowerSeries.coeff_rescale,
    coeff_taylorSeries_zero_eq_inv_factorial_mul_iteratedDeriv hf n]
  have hid := congr_fun (TauCeti.iteratedDeriv_comp_mul_left n c f) 0
  simp only [mul_zero, smul_eq_mul] at hid
  rw [hid]
  ring

private lemma taylorSeries_exp_zero :
    TauCeti.taylorSeries Complex.exp 0 = PowerSeries.exp ℂ := by
  ext n
  rw [coeff_taylorSeries_zero_eq_inv_factorial_mul_iteratedDeriv
      (Complex.differentiable_exp.analyticAt 0) n,
    PowerSeries.coeff_exp, iteratedDeriv_eq_iterate, Complex.iter_deriv_exp,
    Complex.exp_zero, mul_one, Algebra.algebraMap_eq_smul_one, Rat.smul_one_eq_cast,
    Rat.cast_div, Rat.cast_one, Rat.cast_natCast, one_div]

private lemma taylorSeries_bernoulliGenKernel_zero :
    TauCeti.taylorSeries (bernoulliGenKernel 0) 0 = _root_.bernoulliPowerSeries ℂ := by
  have ha : AnalyticAt ℂ (bernoulliGenKernel 0) 0 :=
    analyticAt_bernoulliGenKernel 0 (by simp [Real.pi_pos])
  ext n
  have hev : Polynomial.aeval (0 : ℂ) (Polynomial.bernoulli n) =
      ((_root_.bernoulli n : ℚ) : ℂ) := by
    rw [← map_zero (algebraMap ℚ ℂ), Polynomial.aeval_algebraMap_apply_eq_algebraMap_eval,
      Polynomial.bernoulli_eval_zero, Algebra.algebraMap_eq_smul_one, Rat.smul_one_eq_cast]
  rw [coeff_taylorSeries_zero_eq_inv_factorial_mul_iteratedDeriv ha n,
    iteratedDeriv_bernoulliGenKernel_zero, hev, _root_.bernoulliPowerSeries, PowerSeries.coeff_mk,
    Algebra.algebraMap_eq_smul_one, Rat.smul_one_eq_cast, Rat.cast_div, Rat.cast_natCast,
    div_eq_inv_mul, mul_comm]

private lemma taylorSeries_prod_zero {ι : Type*} (s : Finset ι) (f : ι → ℂ → ℂ)
    (hf : ∀ i ∈ s, AnalyticAt ℂ (f i) 0) :
    TauCeti.taylorSeries (fun z : ℂ ↦ ∏ i ∈ s, f i z) 0 =
      ∏ i ∈ s, TauCeti.taylorSeries (f i) 0 := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.prod_empty]
    exact TauCeti.taylorSeries_const (1 : ℂ)
  | @insert a s ha ih =>
    have ha' : AnalyticAt ℂ (f a) 0 := hf a (Finset.mem_insert_self a s)
    have hs' : ∀ i ∈ s, AnalyticAt ℂ (f i) 0 := fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    have hprod : AnalyticAt ℂ (fun z : ℂ ↦ ∏ i ∈ s, f i z) 0 :=
      Finset.analyticAt_fun_prod s hs'
    have hfun : (fun z : ℂ ↦ ∏ i ∈ insert a s, f i z) =
        (f a) * fun z : ℂ ↦ ∏ i ∈ s, f i z := by
      ext z
      exact Finset.prod_insert ha
    rw [hfun, TauCeti.taylorSeries_mul ha' hprod, Finset.prod_insert ha, ih hs']

/-- Taylor series identification at $s = 0$ for `Bernoulli.bernoulliBarnesGenKernel`:
$\mathrm{taylorSeries}(K_\omega(x, \cdot), 0) = G_\omega(x, X)$ in
$\mathbb{C}\llbracket X \rrbracket$. -/
theorem taylorSeries_bernoulliBarnesGenKernel_zero {ι : Type*} [Fintype ι]
    (ω : ι → ℂˣ) (x : ℂ) :
    TauCeti.taylorSeries (bernoulliBarnesGenKernel ω x) 0 =
      PowerSeries.bernoulliBarnesSeries ω x := by
  have hexp : AnalyticAt ℂ (fun s : ℂ ↦ Complex.exp (x * s)) 0 :=
    (Complex.differentiable_exp.analyticAt _).comp (analyticAt_const.mul analyticAt_id)
  have hprod_mem : ∀ i ∈ (Finset.univ : Finset ι),
      AnalyticAt ℂ (fun s : ℂ ↦ (ω i : ℂ)⁻¹ * bernoulliGenKernel 0 ((ω i : ℂ) * s)) 0 :=
    fun i _ ↦ analyticAt_const.mul
      (analyticAt_bernoulliGenKernel_comp_mul (by simp [Real.pi_pos]))
  have hprod : AnalyticAt ℂ
      (fun s : ℂ ↦ ∏ i : ι, (ω i : ℂ)⁻¹ * bernoulliGenKernel 0 ((ω i : ℂ) * s)) 0 :=
    Finset.analyticAt_fun_prod Finset.univ hprod_mem
  have hfun : bernoulliBarnesGenKernel ω x =
      (fun s : ℂ ↦ Complex.exp (x * s)) *
        fun s : ℂ ↦ ∏ i : ι, (ω i : ℂ)⁻¹ * bernoulliGenKernel 0 ((ω i : ℂ) * s) := rfl
  rw [hfun, TauCeti.taylorSeries_mul hexp hprod, taylorSeries_prod_zero Finset.univ _ hprod_mem,
    taylorSeries_comp_mul_zero (Complex.differentiable_exp.analyticAt 0) x, taylorSeries_exp_zero,
    PowerSeries.bernoulliBarnesSeries_def]
  congr 1
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  have hb : AnalyticAt ℂ (fun s : ℂ ↦ bernoulliGenKernel 0 ((ω i : ℂ) * s)) 0 :=
    analyticAt_bernoulliGenKernel_comp_mul (by simp [Real.pi_pos])
  have hmul_fn : (fun s : ℂ ↦ (ω i : ℂ)⁻¹ * bernoulliGenKernel 0 ((ω i : ℂ) * s)) =
      (fun _ : ℂ ↦ (ω i : ℂ)⁻¹) * fun s : ℂ ↦ bernoulliGenKernel 0 ((ω i : ℂ) * s) := rfl
  rw [hmul_fn, TauCeti.taylorSeries_mul analyticAt_const hb, TauCeti.taylorSeries_const,
    taylorSeries_comp_mul_zero (analyticAt_bernoulliGenKernel 0 (by simp [Real.pi_pos]))
      (ω i : ℂ),
    taylorSeries_bernoulliGenKernel_zero, ← PowerSeries.smul_eq_C_mul,
    Units.val_inv_eq_inv_val]

/-- At $s = 0$, the $n$-th complex derivative of $s \mapsto K_\omega(x, s)$ equals
$B_n(x \mid \omega)$ for every $n \in \mathbb{N}$ and $x \in \mathbb{C}$. -/
theorem iteratedDeriv_bernoulliBarnesGenKernel_zero {ι : Type*} [Fintype ι]
    (ω : ι → ℂˣ) (x : ℂ) (n : ℕ) :
    iteratedDeriv n (bernoulliBarnesGenKernel ω x) 0 =
      (Polynomial.bernoulliBarnes ω n).eval x := by
  have hcoeff := coeff_taylorSeries_zero_eq_inv_factorial_mul_iteratedDeriv
    (analyticAt_bernoulliBarnesGenKernel_zero ω x) n
  rw [taylorSeries_bernoulliBarnesGenKernel_zero, PowerSeries.coeff_bernoulliBarnesSeries,
    Algebra.smul_def, map_inv₀, map_natCast] at hcoeff
  exact mul_left_cancel₀ (inv_ne_zero (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)))
    hcoeff.symm

/-- Active-domain evaluation witness for `Bernoulli.bernoulliBarnesGenKernel`: for
$\omega = (1, 2)$ and $x = 0, s = 1$, $K_\omega(0, 1) = \frac{1}{(e - 1)(e^2 - 1)} \ne 0$. -/
theorem bernoulliBarnesGenKernel_finTwo_one_ne_zero :
    let ω : Fin 2 → ℂˣ := ![1, Units.mk0 (2 : ℂ) (by norm_num)]
    bernoulliBarnesGenKernel ω 0 1 =
      1 / ((Complex.exp 1 - 1) * (Complex.exp 2 - 1)) ∧
    bernoulliBarnesGenKernel ω 0 1 ≠ 0 := by
  intro ω
  have h1ne : Complex.exp ((ω 0 : ℂ) * 1) - 1 ≠ 0 := by
    refine exp_sub_one_ne_zero_of_norm_lt_two_pi (by simp [ω]) ?_
    simp [ω]
    linarith [Real.pi_gt_three]
  have h2ne : Complex.exp ((ω 1 : ℂ) * 1) - 1 ≠ 0 := by
    refine exp_sub_one_ne_zero_of_norm_lt_two_pi (by simp [ω]) ?_
    simp only [ω, Matrix.cons_val_one, Matrix.cons_val_zero, Units.val_mk0, mul_one,
      Complex.norm_ofNat]
    linarith [Real.pi_gt_three]
  have hω : ∀ i : Fin 2, Complex.exp ((ω i : ℂ) * 1) - 1 ≠ 0 :=
    Fin.forall_fin_two.mpr ⟨h1ne, h2ne⟩
  have hval := bernoulliBarnesGenKernel_of_ne_zero ω 0 one_ne_zero hω
  simp only [Fintype.card_fin, one_pow, Complex.exp_zero, mul_one, Fin.prod_univ_two,
    ω, Matrix.cons_val_zero, Matrix.cons_val_one, Units.val_one, Units.val_mk0] at hval
  refine ⟨hval, ?_⟩
  rw [hval]
  refine div_ne_zero one_ne_zero (mul_ne_zero ?_ ?_)
  · simpa [ω] using h1ne
  · simpa [ω] using h2ne

end ComplexKernel

end Bernoulli

end
