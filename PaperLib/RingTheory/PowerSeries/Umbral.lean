/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Combinatorics.Enumerative.Stirling
public import Mathlib.RingTheory.Polynomial.Pochhammer
public import Mathlib.RingTheory.PowerSeries.Exp
public import TauCeti.RingTheory.PowerSeries.Derivative
public import TauCeti.RingTheory.PowerSeries.Subst.Inv

import Mathlib.RingTheory.PowerSeries.Log
import PaperLib.Combinatorics.Enumerative.StirlingGenerating
import TauCeti.RingTheory.PowerSeries.Rescale
import TauCeti.RingTheory.PowerSeries.Substitution

/-!
# Formal Umbral Algebra and Sheffer Sequences

This module develops formal umbral calculus and Sheffer polynomial sequences over arbitrary
commutative rings and commutative `ℚ`-algebras, without integral-domain or binomial-ring axioms.
All results are proved under standard Lean axioms.

## Main definitions

- `PaperLib.PowerSeries.divX`: formal shift $f \mapsto \sum_{n \ge 0} f_{n + 1} X^n$ on
  $R\llbracket X \rrbracket$.
- `PaperLib.PowerSeries.Umbral.umbralOp`: umbral operator
  $R\llbracket X \rrbracket \to_R \mathrm{End}_R(R[X])$ sending
  $f \mapsto (p \mapsto \sum_k f_k\, p^{(k)})$.
- `PaperLib.PowerSeries.Umbral.umbralEval`, `PaperLib.PowerSeries.Umbral.umbralDualEquiv`:
  umbral pairing $(f, p) \mapsto (\mathrm{op}(f)(p))(0)$ and linear duality equivalence
  $R\llbracket X \rrbracket \simeq_R (R[X] \to_R R)$ over `ℚ`-algebras.
- `PaperLib.PowerSeries.Umbral.IsInvertibleSeries`, `PaperLib.PowerSeries.Umbral.IsDeltaSeries`,
  `PaperLib.PowerSeries.Umbral.IsShefferSeq`: invertible series, delta series, and Sheffer
  sequences $s_n \sim (g, f)$.
- `PaperLib.PowerSeries.Umbral.appellSeq`, `PaperLib.PowerSeries.Umbral.shefferSeq`: explicit
  Appell and Sheffer polynomial sequences.

## Main results

- `PaperLib.PowerSeries.Umbral.umbralOp_derivative`,
  `PaperLib.PowerSeries.Umbral.umbralOp_rescale_exp`: Pincherle derivative and Taylor shift laws.
- `PaperLib.PowerSeries.Umbral.eq_sum_umbralEval_X_pow`,
  `PaperLib.PowerSeries.Umbral.series_eq_mk_umbralEval`: polynomial and power-series Taylor
  expansions via umbral duality.
- `PaperLib.PowerSeries.Umbral.isShefferSeq_shefferSeq`,
  `PaperLib.PowerSeries.Umbral.isShefferSeq_unique`: existence and uniqueness of Sheffer sequences.
- `PaperLib.PowerSeries.Umbral.isShefferSeq_iff_generating`,
  `PaperLib.PowerSeries.Umbral.IsShefferSeq.op_delta_eq`,
  `PaperLib.PowerSeries.Umbral.IsShefferSeq.eq_sum_umbralEval`,
  `PaperLib.PowerSeries.Umbral.IsShefferSeq.comp_add_C`,
  `PaperLib.PowerSeries.Umbral.IsShefferSeq.eval_add`,
  `PaperLib.PowerSeries.Umbral.IsShefferSeq.succ_eq_sub_logDeriv`: generating characterization,
  delta lowering, basis expansion, Sheffer binomial identity, and Roman's recurrence.
- `PaperLib.PowerSeries.Umbral.lagrange_inversion_coeff`,
  `PaperLib.PowerSeries.Umbral.shefferSeq_transfer`,
  `PaperLib.PowerSeries.Umbral.IsShefferSeq.connection_eq_sum`: formal Lagrange inversion,
  Steffensen's Sheffer transfer formula, and connection constants.
- `PaperLib.PowerSeries.Umbral.coeff_divX_exp_sub_one_pow`,
  `PaperLib.PowerSeries.Umbral.isShefferSeq_descPochhammer`,
  `PaperLib.PowerSeries.Umbral.isShefferSeq_ascPochhammer`: Stirling power coefficients and
  falling/rising Pochhammer Sheffer sequences.

## References

- S. Roman, *The Umbral Calculus*, Pure and Applied Mathematics 111, Academic Press, 1984
  (reprinted Dover Publications, 2005), `ISBN 978-0-486-44139-9`.
- L. Comtet, *Advanced Combinatorics*, D. Reidel Publishing Co., Dordrecht, 1974,
  `doi:10.1007/978-94-010-2196-8`.
- R. P. Stanley, *Enumerative Combinatorics*, Vol. 2, Cambridge University Press, 1999,
  `doi:10.1017/cbo9780511609589`.
- R. P. Stanley, *Enumerative Combinatorics*, Vol. 1, Cambridge University Press, 1997,
  `doi:10.1017/cbo9780511805967`.
* Dae San Kim, Taekyun Kim, Takao Komatsu, *Barnes' multiple Bernoulli and poly-Bernoulli
  mixed-type polynomials*, arXiv:1312.7171 (2013) (source licensed under CC BY 3.0).
-/

public section

open Finset _root_.PowerSeries
open scoped Polynomial _root_.PowerSeries

namespace PaperLib.PowerSeries

/-! ### Formal power series division by `X` -/

section DivX
variable {R : Type*} [Semiring R]

/-- Formal shift $\mathrm{divX}(f) = \sum_{n \ge 0} f_{n + 1} X^n$ discarding the constant term. -/
@[expose] noncomputable def divX (f : R⟦X⟧) : R⟦X⟧ := mk fun n ↦ coeff (n + 1) f

/-- Definitional unfolding of `PaperLib.PowerSeries.divX`. -/
theorem divX_def (f : R⟦X⟧) : divX f = mk fun n ↦ coeff (n + 1) f := rfl

/-- Coefficient of $X^n$ in `PaperLib.PowerSeries.divX f`. -/
@[simp, grind =]
theorem coeff_divX (f : R⟦X⟧) (n : ℕ) : coeff n (divX f) = coeff (n + 1) f := coeff_mk _ _

/-- Constant term of `PaperLib.PowerSeries.divX f`. -/
theorem constantCoeff_divX (f : R⟦X⟧) : constantCoeff (divX f) = coeff 1 f := by
  rw [← coeff_zero_eq_constantCoeff_apply, coeff_divX, zero_add]

/-- Decomposition $X \cdot \mathrm{divX}(f) + C(\epsilon(f)) = f$. -/
theorem X_mul_divX_add_C (f : R⟦X⟧) : X * divX f + C (constantCoeff f) = f := by
  ext (_ | n) <;> simp [coeff_succ_X_mul]

/-- Decomposition $\mathrm{divX}(f) \cdot X + C(\epsilon(f)) = f$. -/
theorem divX_mul_X_add_C (f : R⟦X⟧) : divX f * X + C (constantCoeff f) = f := by
  ext (_ | n) <;> simp [coeff_succ_mul_X]

/-- Factorization $X \cdot \mathrm{divX}(f) = f$ when $\epsilon(f) = 0$. -/
theorem X_mul_divX_eq_self {f : R⟦X⟧} (hf : constantCoeff f = 0) : X * divX f = f :=
  by simpa [hf] using X_mul_divX_add_C f

/-- Factorization $\mathrm{divX}(f) \cdot X = f$ when $\epsilon(f) = 0$. -/
theorem divX_mul_X_eq_self {f : R⟦X⟧} (hf : constantCoeff f = 0) : divX f * X = f :=
  by simpa [hf] using divX_mul_X_add_C f

@[simp] theorem divX_X_mul (f : R⟦X⟧) : divX (X * f) = f := by ext n; simp [coeff_succ_X_mul]

@[simp] theorem divX_mul_X (f : R⟦X⟧) : divX (f * X) = f := by ext n; simp [coeff_succ_mul_X]

@[simp] theorem divX_C (r : R) : divX (C r) = 0 := by ext n; simp

@[simp] theorem divX_zero : divX (0 : R⟦X⟧) = 0 := by ext n; simp

@[simp] theorem divX_one : divX (1 : R⟦X⟧) = 0 := by rw [← map_one C, divX_C]

@[simp] theorem divX_X : divX (X : R⟦X⟧) = 1 := by simpa using divX_X_mul (1 : R⟦X⟧)

@[simp] theorem divX_add (f g : R⟦X⟧) : divX (f + g) = divX f + divX g := by ext n; simp

@[simp] theorem divX_smul (r : R) (f : R⟦X⟧) : divX (r • f) = r • divX f := by ext n; simp

@[simp] theorem divX_sub {S : Type*} [Ring S] (f g : S⟦X⟧) : divX (f - g) = divX f - divX g := by
  ext n; simp

@[simp] theorem divX_neg {S : Type*} [Ring S] (f : S⟦X⟧) : divX (-f) = -divX f := by ext n; simp
end DivX

/-! ### Rational factorial and unit helpers -/

section Helpers

private lemma rat_div_factorial_mul_factorial {R : Type*} [CommRing R] [Algebra ℚ R] (n k : ℕ) :
    algebraMap ℚ R ((n.factorial : ℚ) / (k.factorial : ℚ)) * (k.factorial : R) =
      (n.factorial : R) := by
  simpa [map_mul, map_natCast] using congrArg (algebraMap ℚ R)
    (div_mul_cancel₀ (n.factorial : ℚ) (by positivity : (k.factorial : ℚ) ≠ 0))

private lemma rat_inv_factorial_mul_factorial {R : Type*} [CommRing R] [Algebra ℚ R] (n : ℕ) :
    algebraMap ℚ R (1 / (n.factorial : ℚ)) * (n.factorial : R) = 1 := by
  simpa using rat_div_factorial_mul_factorial (R := R) 0 n

private lemma rat_inv_factorial_mul_descFactorial {R : Type*} [CommRing R] [Algebra ℚ R] (n k : ℕ) :
    algebraMap ℚ R (1 / (k.factorial : ℚ)) * (n.descFactorial k : R) = (n.choose k : R) := by
  rw [Nat.descFactorial_eq_factorial_mul_choose, Nat.cast_mul, ← mul_assoc,
    rat_inv_factorial_mul_factorial, one_mul]

private lemma rat_choose_mul_fac {j k : ℕ} (hjk : j ≤ k) :
    (k.choose j : ℚ) * j.factorial * (k - j).factorial = k.factorial := by
  exact_mod_cast Nat.choose_mul_factorial_mul_factorial hjk

private lemma rat_inv_factorial_mul_choose_mul_factorial {R : Type*} [CommRing R] [Algebra ℚ R]
    {j k : ℕ} (hjk : j ≤ k) :
    algebraMap ℚ R (1 / (k.factorial : ℚ)) * ((k.choose j : R) * ((k - j).factorial : R)) =
      algebraMap ℚ R (1 / (j.factorial : ℚ)) := by
  simpa only [map_mul, map_natCast] using congrArg (algebraMap ℚ R) (by
    field_simp; linarith [rat_choose_mul_fac hjk] :
    (1 : ℚ) / k.factorial * ((k.choose j : ℚ) * (k - j).factorial) = 1 / j.factorial)

private lemma rat_factorial_mul_inv_sub {R : Type*} [CommRing R] [Algebra ℚ R]
    {k n : ℕ} (hkn : k ≤ n) :
    (n.factorial : R) * algebraMap ℚ R (1 / ((n - k).factorial : ℚ)) =
      (n.choose k : R) * (k.factorial : R) := by
  simpa only [map_mul, map_natCast] using congrArg (algebraMap ℚ R) (by
    field_simp; linarith [rat_choose_mul_fac hkn] :
    (n.factorial : ℚ) * (1 / ((n - k).factorial : ℚ)) = (n.choose k : ℚ) * k.factorial)

private lemma eq_zero_of_natCast_succ_mul_eq_zero {R : Type*} [CommRing R] [Algebra ℚ R]
    {n : ℕ} {a : R} (h : ((n + 1 : ℕ) : R) * a = 0) : a = 0 :=
  ((Ne.isUnit (by positivity : ((n + 1 : ℕ) : ℚ) ≠ 0)).map
    (algebraMap ℚ R)).mul_right_eq_zero.mp (by simpa [map_natCast] using h)

end Helpers

/-! ### Umbral operator algebra and dual pairing -/

namespace Umbral

section UmbralOp

private lemma umbralOpFun_eq_sum_of_natDegree_lt {R : Type*} [CommRing R] (f : R⟦X⟧) (p : R[X])
    {N : ℕ} (hN : p.natDegree < N) :
    ∑ k ∈ range (p.natDegree + 1), coeff k f • (Polynomial.derivative^[k] p) =
      ∑ k ∈ range N, coeff k f • (Polynomial.derivative^[k] p) :=
  Finset.sum_subset (Finset.range_mono (by omega)) fun k _ hk ↦ by
    rw [Polynomial.iterate_derivative_eq_zero (by simp only [mem_range, not_lt] at hk; omega),
      smul_zero]

private lemma umbralOpFun_natDegree_le {R : Type*} [CommRing R] (f : R⟦X⟧) (p : R[X]) :
    (∑ k ∈ range (p.natDegree + 1), coeff k f • (Polynomial.derivative^[k] p)).natDegree ≤
      p.natDegree :=
  Polynomial.natDegree_sum_le_of_forall_le _ _ fun _ _ ↦ (Polynomial.natDegree_smul_le _ _).trans
    ((Polynomial.natDegree_iterate_derivative p _).trans (Nat.sub_le _ _))

/-- The umbral operator algebra homomorphism $R\llbracket X \rrbracket \to_R \mathrm{End}_R(R[X])$
sending $f = \sum_{k \ge 0} f_k X^k$ to $p \mapsto \sum_{k = 0}^{\deg p} f_k\, p^{(k)}$. -/
@[expose] noncomputable def umbralOp (R : Type*) [CommRing R] : R⟦X⟧ →ₐ[R] Module.End R R[X] where
  toFun f :=
    { toFun := fun p ↦ ∑ k ∈ range (p.natDegree + 1), coeff k f • (Polynomial.derivative^[k] p)
      map_add' := fun p q ↦ by
        rw [umbralOpFun_eq_sum_of_natDegree_lt f _
            (Nat.lt_succ_of_le (Polynomial.natDegree_add_le p q)),
          umbralOpFun_eq_sum_of_natDegree_lt f p (Nat.lt_succ_of_le (le_max_left _ _)),
          umbralOpFun_eq_sum_of_natDegree_lt f q (Nat.lt_succ_of_le (le_max_right _ _)),
          ← sum_add_distrib]
        exact sum_congr rfl fun k _ ↦ by rw [iterate_map_add Polynomial.derivative, smul_add]
      map_smul' := fun c p ↦ by
        rw [umbralOpFun_eq_sum_of_natDegree_lt f _
          (Nat.lt_succ_of_le (Polynomial.natDegree_smul_le c p)), RingHom.id_apply, smul_sum]
        exact sum_congr rfl fun k _ ↦ by rw [Polynomial.iterate_derivative_smul, smul_comm] }
  map_one' := LinearMap.ext fun p ↦ by simp [Module.End.one_eq_id, coeff_one]
  map_mul' f g := LinearMap.ext fun p ↦ by
    simp only [LinearMap.coe_mk, AddHom.coe_mk, Module.End.mul_eq_comp, LinearMap.comp_apply]
    set N := p.natDegree + 1
    rw [umbralOpFun_eq_sum_of_natDegree_lt f _ (Nat.lt_succ_of_le (umbralOpFun_natDegree_le g p))]
    simp_rw [Polynomial.iterate_derivative_sum, smul_sum, Polynomial.iterate_derivative_smul,
      smul_smul, ← Function.iterate_add_apply]
    have hfib : ∑ k ∈ range N, coeff k (f * g) • (Polynomial.derivative^[k] p) =
        ∑ ij ∈ (range N ×ˢ range N).filter (fun ij ↦ ij.1 + ij.2 < N),
          (coeff ij.1 f * coeff ij.2 g) • (Polynomial.derivative^[ij.1 + ij.2] p) := by
      rw [← sum_fiberwise_of_maps_to (t := range N) (g := fun ij : ℕ × ℕ ↦ ij.1 + ij.2)
        (fun _ hij ↦ mem_range.mpr (mem_filter.mp hij).2)]
      refine sum_congr rfl fun k hk ↦ ?_; rw [coeff_mul, sum_smul]
      refine sum_bij (fun ij _ ↦ ij) (fun ij hij ↦ by
          simp only [mem_filter, mem_product, mem_range,
            HasAntidiagonal.mem_antidiagonal] at hk hij ⊢
          omega)
        (fun _ _ _ _ h ↦ h) (fun ij hij ↦ ⟨ij, mem_antidiagonal.mpr (mem_filter.mp hij).2, rfl⟩)
        fun ij hij ↦ by rw [mem_antidiagonal.mp hij]
    rw [hfib, sum_filter_of_ne (fun ij _ hne ↦ by
      by_contra hlt
      exact hne (by rw [Polynomial.iterate_derivative_eq_zero (by omega), smul_zero])), sum_product]
  map_zero' := LinearMap.ext fun _ ↦ by simp
  map_add' _ _ := LinearMap.ext fun _ ↦ by simp [sum_add_distrib, add_smul]
  commutes' r := LinearMap.ext fun p ↦ by
    simp [Algebra.algebraMap_eq_smul_one, Module.End.one_eq_id, sum_range_succ']

section UmbralOpLemmas
variable {R : Type*} [CommRing R]

/-- Definitional unfolding of `PaperLib.PowerSeries.Umbral.umbralOp` as a function on `R[X]`. -/
theorem umbralOp_def (f : R⟦X⟧) : ⇑(umbralOp R f) =
    fun p : R[X] ↦ ∑ k ∈ range (p.natDegree + 1), coeff k f • (Polynomial.derivative^[k] p) := rfl

/-- Application formula for `PaperLib.PowerSeries.Umbral.umbralOp`. -/
@[grind =]
theorem umbralOp_apply (f : R⟦X⟧) (p : R[X]) : umbralOp R f p =
    ∑ k ∈ range (p.natDegree + 1), coeff k f • (Polynomial.derivative^[k] p) := rfl

private theorem umbralOp_eq_sum_of_natDegree_lt (f : R⟦X⟧) (p : R[X]) {N : ℕ}
    (hN : p.natDegree < N) :
    umbralOp R f p = ∑ k ∈ range N, coeff k f • (Polynomial.derivative^[k] p) :=
  umbralOpFun_eq_sum_of_natDegree_lt f p hN

/-- Coefficient formula for `PaperLib.PowerSeries.Umbral.umbralOp f p`. -/
theorem coeff_umbralOp (f : R⟦X⟧) (p : R[X]) (m : ℕ) : (umbralOp R f p).coeff m =
    ∑ k ∈ range (p.natDegree + 1), coeff k f * ((m + k).descFactorial k • p.coeff (m + k)) := by
  simp [umbralOp_apply, Polynomial.coeff_iterate_derivative]

/-- The indeterminate $X \in R\llbracket X \rrbracket$ acts on $R[X]$ by differentiation. -/
theorem umbralOp_X (p : R[X]) : umbralOp R X p = Polynomial.derivative p := by
  rw [umbralOp_eq_sum_of_natDegree_lt X p (by omega : p.natDegree < p.natDegree + 2),
    sum_eq_single 1 (fun _ _ hne ↦ by simp [coeff_X, hne])
      (fun h1 ↦ absurd (mem_range.mpr (by omega)) h1)]; simp

/-- Powers $X^k \in R\llbracket X \rrbracket$ act on $R[X]$ by iterated differentiation. -/
theorem umbralOp_X_pow (k : ℕ) (p : R[X]) :
    umbralOp R (X ^ k) p = Polynomial.derivative^[k] p := by
  rw [map_pow]; induction k generalizing p with | zero => simp | succ _ ih =>
    rw [pow_succ', Module.End.mul_eq_comp, LinearMap.comp_apply, ih, umbralOp_X,
      Function.iterate_succ_apply']

/-- Vanishing criterion for `PaperLib.PowerSeries.Umbral.umbralOp` when coefficients vanish up to
`p.natDegree`. -/
theorem umbralOp_eq_zero_of_coeff_eq_zero {f : R⟦X⟧} {p : R[X]}
    (h : ∀ k ≤ p.natDegree, coeff k f = 0) : umbralOp R f p = 0 :=
  umbralOp_apply f p ▸ sum_eq_zero fun k hk ↦ by
    rw [h k (Nat.lt_succ_iff.mp (mem_range.mp hk)), zero_smul]

/-- **Pincherle derivative identity**: differentiating a formal power series corresponds to the
commutator $[\mathrm{umbralOp}(f), \cdot \cdot X]$ on $R[X]$. -/
theorem umbralOp_derivative (f : R⟦X⟧) (p : R[X]) :
    umbralOp R (d⁄dX f) p = umbralOp R f (Polynomial.X * p) - Polynomial.X * umbralOp R f p := by
  let N := p.natDegree + 1
  have hNXp : (Polynomial.X * p).natDegree < N + 1 := (Polynomial.natDegree_mul_le.trans
    (Nat.add_le_add_right Polynomial.natDegree_X_le _)).trans_lt (by omega)
  rw [umbralOp_eq_sum_of_natDegree_lt f (Polynomial.X * p) hNXp,
    umbralOp_eq_sum_of_natDegree_lt f p (by omega : p.natDegree < N + 1),
    umbralOp_eq_sum_of_natDegree_lt (d⁄dX f) p (by omega : p.natDegree < N),
    mul_sum, ← sum_sub_distrib]
  conv_rhs => rw [sum_range_succ']
  rw [show coeff 0 f • Polynomial.derivative^[0] (Polynomial.X * p) -
      Polynomial.X * (coeff 0 f • Polynomial.derivative^[0] p) = 0 by simp, add_zero]
  refine sum_congr rfl fun k _ ↦ ?_
  rw [mul_comm Polynomial.X p, Polynomial.iterate_derivative_mul_X, coeff_derivative]
  simp only [Polynomial.smul_eq_C_mul, ← Nat.cast_smul_eq_nsmul R, map_mul, map_add,
    map_natCast, map_one]; push_cast; ring
end UmbralOpLemmas

section UmbralShift
variable {R : Type*} [CommRing R] [Algebra ℚ R]

/-- Shift-operator identity $\mathrm{umbralOp}(e^{y X})(p)(X) = p(X + y)$ over any commutative
$\mathbb{Q}$-algebra $R$. -/
theorem umbralOp_rescale_exp (y : R) (p : R[X]) :
    umbralOp R (rescale y (exp R)) p = p.comp (Polynomial.X + Polynomial.C y) := by
  conv_lhs => rw [p.as_sum_range, map_sum]
  conv_rhs => rw [p.as_sum_range, Polynomial.sum_comp]
  refine sum_congr rfl fun n _ ↦ ?_
  simp only [← Polynomial.C_mul_X_pow_eq_monomial, ← Polynomial.smul_eq_C_mul,
    Polynomial.smul_comp, map_smul, Polynomial.X_pow_comp, add_comm Polynomial.X]
  congr 1
  rw [umbralOp_eq_sum_of_natDegree_lt _ _ (Nat.lt_succ_of_le (Polynomial.natDegree_X_pow_le n)),
    (Commute.all (Polynomial.C y) Polynomial.X).add_pow]
  refine sum_congr rfl fun k _ ↦ ?_
  rw [Polynomial.iterate_derivative_X_pow_eq_smul, coeff_rescale, coeff_exp, smul_smul, mul_assoc,
    rat_inv_factorial_mul_descFactorial, Polynomial.smul_eq_C_mul, map_mul, Polynomial.C_pow,
    map_natCast]; ring

/-- Unit-shift identity $\mathrm{umbralOp}(e^X)(p)(X) = p(X + 1)$. -/
theorem umbralOp_exp (p : R[X]) : umbralOp R (exp R) p = p.comp (Polynomial.X + 1) := by
  simpa using umbralOp_rescale_exp (1 : R) p

/-- Negative unit-shift identity $\mathrm{umbralOp}(e^{-X})(p)(X) = p(X - 1)$. -/
theorem umbralOp_evalNegHom_exp (p : R[X]) :
    umbralOp R (evalNegHom (exp R)) p = p.comp (Polynomial.X - 1) := by
  change umbralOp R (rescale (-1 : R) (exp R)) p = _
  rw [umbralOp_rescale_exp, map_neg, map_one, sub_eq_add_neg]
end UmbralShift
end UmbralOp

section UmbralEval

/-- The umbral evaluation bilinear pairing $R\llbracket X \rrbracket \to_R (R[X] \to_R R)$
sending $(f, p)$ to $\bigl(\mathrm{umbralOp}(f)(p)\bigr)(0)$. -/
@[expose] noncomputable def umbralEval (R : Type*) [CommRing R] : R⟦X⟧ →ₗ[R] R[X] →ₗ[R] R where
  toFun f := (Polynomial.leval 0).comp (umbralOp R f)
  map_add' _ _ := by ext; simp
  map_smul' _ _ := by ext; simp

section UmbralEvalLemmas
variable {R : Type*} [CommRing R]

/-- Definitional unfolding of `PaperLib.PowerSeries.Umbral.umbralEval` as a linear functional on
$R[X]$. -/
theorem umbralEval_def (f : R⟦X⟧) : umbralEval R f = (Polynomial.leval 0).comp (umbralOp R f) := rfl

/-- Evaluation formula $\langle f \mid p \rangle = (\mathrm{umbralOp}(f)(p))(0)$. -/
@[grind =]
theorem umbralEval_apply (f : R⟦X⟧) (p : R[X]) : umbralEval R f p = (umbralOp R f p).eval 0 := rfl

/-- Multiplicative adjointness `umbralEval R (f * g) p = umbralEval R f (umbralOp R g p)`. -/
theorem umbralEval_mul (f g : R⟦X⟧) (p : R[X]) :
    umbralEval R (f * g) p = umbralEval R f (umbralOp R g p) := by
  rw [umbralEval_apply, umbralEval_apply, map_mul, Module.End.mul_eq_comp, LinearMap.comp_apply]

/-- Symmetry `umbralEval R f (umbralOp R g p) = umbralEval R g (umbralOp R f p)`. -/
theorem umbralEval_mul_comm (f g : R⟦X⟧) (p : R[X]) :
    umbralEval R f (umbralOp R g p) = umbralEval R g (umbralOp R f p) := by
  rw [← umbralEval_mul, mul_comm, umbralEval_mul]

/-- Monomial pairing $\langle f \mid X^n \rangle = n!\, f_n$. -/
@[simp, grind =]
theorem umbralEval_X_pow (f : R⟦X⟧) (n : ℕ) :
    umbralEval R f (Polynomial.X ^ n) = (n.factorial : R) * coeff n f := by
  rw [umbralEval_apply, umbralOp_eq_sum_of_natDegree_lt f _
    (Nat.lt_succ_of_le (Polynomial.natDegree_X_pow_le n)), Polynomial.eval_finsetSum]
  simp only [Polynomial.smul_eq_C_mul, Polynomial.eval_mul, Polynomial.eval_C,
    Polynomial.iterate_derivative_X_pow_eq_smul, Polynomial.eval_pow, Polynomial.eval_X,
    zero_pow_eq]
  rw [sum_eq_single n (fun k hk _ ↦ by simp [show n - k ≠ 0 by have := mem_range.mp hk; omega])
    (fun hn ↦ absurd (mem_range.mpr (Nat.lt_succ_self n)) hn)]
  simp [Nat.descFactorial_self, mul_comm]

/-- Power-monomial pairing $\langle X^k \mid p \rangle = k!\, [X^k] p$. -/
theorem umbralEval_X_pow_left (k : ℕ) (p : R[X]) :
    umbralEval R (X ^ k) p = (k.factorial : R) * p.coeff k := by
  rw [umbralEval_apply, umbralOp_X_pow, ← Polynomial.coeff_zero_eq_eval_zero,
    Polynomial.coeff_iterate_derivative, zero_add, Nat.descFactorial_self, nsmul_eq_mul]

/-- Adjoint of Pincherle differentiation `⟨f' | p⟩ = ⟨f | X * p⟩`. -/
theorem umbralEval_derivative (f : R⟦X⟧) (p : R[X]) :
    umbralEval R (d⁄dX f) p = umbralEval R f (Polynomial.X * p) := by
  rw [umbralEval_apply, umbralEval_apply, umbralOp_derivative, Polynomial.eval_sub,
    Polynomial.eval_mul, Polynomial.eval_X, zero_mul, sub_zero]

/-- Shift-exponential evaluation `umbralEval R (rescale y (exp R)) p = p.eval y`. -/
theorem umbralEval_rescale_exp [Algebra ℚ R] (y : R) (p : R[X]) :
    umbralEval R (rescale y (exp R)) p = p.eval y := by
  rw [umbralEval_apply, umbralOp_rescale_exp, Polynomial.eval_comp]; simp

/-- Vanishing criterion for `PaperLib.PowerSeries.Umbral.umbralEval` when coefficients vanish up
to `natDegree`. -/
theorem umbralEval_eq_zero_of_coeff_eq_zero {f : R⟦X⟧} {p : R[X]}
    (h : ∀ k ≤ p.natDegree, coeff k f = 0) : umbralEval R f p = 0 := by
  rw [umbralEval_apply, umbralOp_eq_zero_of_coeff_eq_zero h, Polynomial.eval_zero]
end UmbralEvalLemmas

/-- Biorthogonality $\langle X^k \mid X^n \rangle = n!\, \delta_{n, k}$. -/
theorem umbralEval_X_pow_X_pow (R : Type*) [CommRing R] (k n : ℕ) :
    umbralEval R (X ^ k) (Polynomial.X ^ n) = if n = k then (n.factorial : R) else 0 := by
  simp [coeff_X_pow]

section UmbralDuality
variable (R : Type*) [CommRing R] [Algebra ℚ R]

/-- **Umbral duality equivalence**: $R\llbracket X \rrbracket \simeq_R (R[X] \to_R R)$ via
`PaperLib.PowerSeries.Umbral.umbralEval R` over any commutative $\mathbb{Q}$-algebra $R$. -/
@[expose] noncomputable def umbralDualEquiv : R⟦X⟧ ≃ₗ[R] (R[X] →ₗ[R] R) where
  toFun := umbralEval R
  map_add' := (umbralEval R).map_add
  map_smul' := (umbralEval R).map_smul
  invFun L := mk fun k ↦ algebraMap ℚ R (1 / (k.factorial : ℚ)) * L (Polynomial.X ^ k)
  left_inv f := by
    ext k; rw [coeff_mk, umbralEval_X_pow, ← mul_assoc, rat_inv_factorial_mul_factorial, one_mul]
  right_inv L := by
    ext n; simp only [LinearMap.coe_comp, Function.comp_apply,
      Polynomial.monomial_one_right_eq_X_pow, umbralEval_X_pow, coeff_mk]
    rw [← mul_assoc, mul_comm (n.factorial : R), rat_inv_factorial_mul_factorial, one_mul]

variable {R}

/-- Forward evaluation of `PaperLib.PowerSeries.Umbral.umbralDualEquiv`. -/
@[simp] theorem umbralDualEquiv_apply (f : R⟦X⟧) : umbralDualEquiv R f = umbralEval R f := rfl

/-- Inverse evaluation of `PaperLib.PowerSeries.Umbral.umbralDualEquiv`. -/
@[simp] theorem umbralDualEquiv_symm_apply (L : R[X] →ₗ[R] R) : (umbralDualEquiv R).symm L =
    mk fun k ↦ algebraMap ℚ R (1 / (k.factorial : ℚ)) * L (Polynomial.X ^ k) := rfl

/-- Polynomial Taylor expansion `p = ∑_{k=0}^{deg p} (⟨X^k | p⟩ / k!) X^k`. -/
theorem eq_sum_umbralEval_X_pow (p : R[X]) : p = ∑ k ∈ range (p.natDegree + 1),
    (algebraMap ℚ R (1 / (k.factorial : ℚ)) * umbralEval R (X ^ k) p) • Polynomial.X ^ k := by
  conv_lhs => rw [p.as_sum_range]
  refine sum_congr rfl fun k _ ↦ ?_
  rw [umbralEval_X_pow_left, ← mul_assoc, rat_inv_factorial_mul_factorial, one_mul,
    Polynomial.smul_eq_C_mul, Polynomial.C_mul_X_pow_eq_monomial]

/-- Series expansion $f = \sum_{k \ge 0} \frac{\langle f \mid X^k \rangle}{k!} X^k$. -/
theorem series_eq_mk_umbralEval (f : R⟦X⟧) :
    f = mk fun k ↦ algebraMap ℚ R (1 / (k.factorial : ℚ)) * umbralEval R f (Polynomial.X ^ k) :=
  ((umbralDualEquiv R).left_inv f).symm
end UmbralDuality
end UmbralEval

/-! ### Invertible series, delta series, Appell sequences, and Sheffer sequences -/

section ShefferDefs

/-- A formal power series is an *invertible series* if its constant term is a unit in `R`. -/
@[expose] def IsInvertibleSeries {R : Type*} [CommRing R] (g : R⟦X⟧) : Prop :=
  IsUnit (constantCoeff g)

/-- Definitional unfolding of `PaperLib.PowerSeries.Umbral.IsInvertibleSeries`. -/
theorem isInvertibleSeries_def {R : Type*} [CommRing R] (g : R⟦X⟧) :
    IsInvertibleSeries g = IsUnit (constantCoeff g) := rfl

/-- A formal power series is invertible in the umbral sense iff it is a unit in `R⟦X⟧`. -/
@[simp] theorem isInvertibleSeries_iff {R : Type*} [CommRing R] (g : R⟦X⟧) :
    IsInvertibleSeries g ↔ IsUnit g := isUnit_iff_constantCoeff.symm

/-- The constant series `1` is an invertible series. -/
theorem isInvertibleSeries_one {R : Type*} [CommRing R] : IsInvertibleSeries (1 : R⟦X⟧) := by
  simp [IsInvertibleSeries]

/-- A series `f` is a *delta series* if `constantCoeff f = 0` and `coeff 1 f` is a unit. -/
@[expose] def IsDeltaSeries {R : Type*} [CommRing R] (f : R⟦X⟧) : Prop :=
  constantCoeff f = 0 ∧ IsUnit (coeff 1 f)

/-- Definitional unfolding of `PaperLib.PowerSeries.Umbral.IsDeltaSeries`. -/
theorem isDeltaSeries_def {R : Type*} [CommRing R] (f : R⟦X⟧) :
    IsDeltaSeries f = (constantCoeff f = 0 ∧ IsUnit (coeff 1 f)) := rfl

/-- A series `f` is a delta series iff `f = X * u` for some unit `u : R⟦X⟧ˣ`. -/
theorem isDeltaSeries_iff {R : Type*} [CommRing R] (f : R⟦X⟧) :
    IsDeltaSeries f ↔ ∃ u : R⟦X⟧ˣ, f = (X : R⟦X⟧) * (u : R⟦X⟧) := by
  refine ⟨fun ⟨h0, h1⟩ ↦ ?_, fun ⟨u, h⟩ ↦ by
    rw [h]; exact ⟨by simp, by simpa [coeff_succ_X_mul] using isUnit_iff_constantCoeff.mp u.isUnit⟩⟩
  obtain ⟨u, hu⟩ := (isUnit_iff_constantCoeff.mpr (by simpa [constantCoeff_divX] using h1) :
    IsUnit (divX f))
  exact ⟨u, by rw [hu, X_mul_divX_eq_self h0]⟩

/-- The indeterminate `X` is a delta series. -/
theorem isDeltaSeries_X {R : Type*} [CommRing R] : IsDeltaSeries (X : R⟦X⟧) := by
  simp [IsDeltaSeries]

/-- `exp R - 1` is a delta series over any commutative `ℚ`-algebra `R`. -/
theorem isDeltaSeries_exp_sub_one {R : Type*} [CommRing R] [Algebra ℚ R] :
    IsDeltaSeries (exp R - 1) := by simp [IsDeltaSeries]

/-- `1 - evalNegHom (exp R)` is a delta series over any commutative `ℚ`-algebra `R`. -/
theorem isDeltaSeries_one_sub_evalNegHom_exp {R : Type*} [CommRing R] [Algebra ℚ R] :
    IsDeltaSeries (1 - evalNegHom (exp R)) := by
  change IsDeltaSeries (1 - rescale (-1 : R) (exp R))
  exact ⟨by simp, by rw [map_sub, coeff_one, coeff_rescale, coeff_exp]; norm_num⟩

private lemma isDeltaSeries_of_subst_eq_X {R : Type*} [CommRing R] {f fInv : R⟦X⟧}
    (hfInv0 : constantCoeff fInv = 0) (hfInv : f.subst fInv = X) : IsDeltaSeries f := by
  have hc := congrArg constantCoeff hfInv
  rw [constantCoeff_eq, constantCoeff_subst_of_constantCoeff_zero hfInv0, Algebra.algebraMap_self,
    RingHom.id_apply, constantCoeff_X] at hc
  have hd : constantCoeff ((d⁄dX f).subst fInv) * constantCoeff (d⁄dX fInv) = 1 := by
    rw [← map_mul, ← derivative_subst (.of_constantCoeff_zero' hfInv0), hfInv, derivative_X,
      map_one]
  rw [constantCoeff_eq, constantCoeff_subst_of_constantCoeff_zero hfInv0, Algebra.algebraMap_self,
    RingHom.id_apply, ← coeff_zero_eq_constantCoeff_apply, coeff_derivative] at hd
  exact ⟨hc, .of_mul_eq_one _ (by simpa using hd)⟩

private lemma pow_eq_X_pow_mul_divX_pow {R : Type*} [CommRing R] {f : R⟦X⟧}
    (hf : constantCoeff f = 0) (n : ℕ) : f ^ n = X ^ n * (divX f) ^ n := by
  rw [← mul_pow, X_mul_divX_eq_self hf]

/-- A sequence `s : ℕ → R[X]` is *Sheffer* for `(g, f)` if `g` is invertible, `f` is a delta
series, `(s n).natDegree = n`, and `umbralEval R (g * f ^ k) (s n) = n! * δ_{n, k}`. -/
@[expose] def IsShefferSeq {R : Type*} [CommRing R] (g f : R⟦X⟧) (s : ℕ → R[X]) : Prop :=
  IsInvertibleSeries g ∧ IsDeltaSeries f ∧ (∀ n, (s n).natDegree = n) ∧
    (∀ n k, umbralEval R (g * f ^ k) (s n) = if n = k then (n.factorial : R) else 0)

/-- Definitional unfolding of `PaperLib.PowerSeries.Umbral.IsShefferSeq`. -/
theorem isShefferSeq_def {R : Type*} [CommRing R] (g f : R⟦X⟧) (s : ℕ → R[X]) :
    IsShefferSeq g f s = (IsInvertibleSeries g ∧ IsDeltaSeries f ∧ (∀ n, (s n).natDegree = n) ∧
      (∀ n k, umbralEval R (g * f ^ k) (s n) = if n = k then (n.factorial : R) else 0)) := rfl

/-- Any ring admitting a Sheffer sequence is nontrivial (since `natDegree (s 1) = 1`). -/
theorem IsShefferSeq.nontrivial {R : Type*} [CommRing R] {g f : R⟦X⟧} {s : ℕ → R[X]}
    (hs : IsShefferSeq g f s) : Nontrivial R := by
  have h1 := hs.2.2.1 1; contrapose! h1
  rw [Subsingleton.eq_zero (s 1), Polynomial.natDegree_zero]; omega

/-- The explicit Appell polynomial sequence attached to `gInv = g⁻¹`. -/
@[expose] noncomputable def appellSeq {R : Type*} [CommRing R] (gInv : R⟦X⟧) (n : ℕ) : R[X] :=
  ∑ j ∈ range (n + 1), Polynomial.C ((n.choose j : R) * ((n - j).factorial : R) *
    coeff (n - j) gInv) * Polynomial.X ^ j

/-- Definitional unfolding of `PaperLib.PowerSeries.Umbral.appellSeq`. -/
theorem appellSeq_def {R : Type*} [CommRing R] (gInv : R⟦X⟧) (n : ℕ) : appellSeq gInv n =
    ∑ j ∈ range (n + 1), Polynomial.C ((n.choose j : R) * ((n - j).factorial : R) *
      coeff (n - j) gInv) * Polynomial.X ^ j := rfl

/-- Coefficient of `X ^ j` in `PaperLib.PowerSeries.Umbral.appellSeq gInv n`. -/
@[simp, grind =]
theorem coeff_appellSeq {R : Type*} [CommRing R] (gInv : R⟦X⟧) (n j : ℕ) :
    (appellSeq gInv n).coeff j =
      if j ≤ n then (n.choose j : R) * ((n - j).factorial : R) * coeff (n - j) gInv else 0 := by
  rw [appellSeq_def, Polynomial.finsetSum_coeff]
  simp only [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, mul_ite, mul_one, mul_zero]
  rw [sum_ite_eq]; simp [mem_range]

/-- Constant term evaluation `(appellSeq gInv n).eval 0 = n! * coeff n gInv`. -/
@[simp, grind =]
theorem eval_appellSeq_zero {R : Type*} [CommRing R] (gInv : R⟦X⟧) (n : ℕ) :
    (appellSeq gInv n).eval 0 = (n.factorial : R) * coeff n gInv := by
  simp [← Polynomial.coeff_zero_eq_eval_zero]

/-- Expresses `PaperLib.PowerSeries.Umbral.appellSeq gInv n` as
`umbralOp R gInv (Polynomial.X ^ n)`. -/
theorem appellSeq_eq_umbralOp {R : Type*} [CommRing R] (gInv : R⟦X⟧) (n : ℕ) :
    appellSeq gInv n = umbralOp R gInv (Polynomial.X ^ n) := by
  ext j; rw [coeff_appellSeq, umbralOp_eq_sum_of_natDegree_lt gInv _
    (Nat.lt_succ_of_le (Polynomial.natDegree_X_pow_le n)), Polynomial.finsetSum_coeff]
  simp_rw [AddMonoidAlgebra.coeff_smul_apply, smul_eq_mul, Polynomial.coeff_iterate_derivative,
    Polynomial.coeff_X_pow, nsmul_eq_mul]
  by_cases hj : j ≤ n
  · rw [ite_eq_left hj, sum_eq_single (n - j) (fun k _ hne ↦ by simp [show j + k ≠ n by omega])
      (fun h ↦ absurd (mem_range.mpr (by omega)) h), Nat.add_sub_cancel' hj, ite_eq_left rfl,
      mul_one, Nat.descFactorial_eq_factorial_mul_choose, Nat.choose_symm hj]; push_cast; ring
  · rw [ite_eq_right hj]; exact (sum_eq_zero fun k _ ↦ by simp [show j + k ≠ n by omega]).symm

/-- If `g * gInv = 1` over a nontrivial commutative ring, `appellSeq gInv` is Sheffer for
`(g, X)`. -/
theorem isShefferSeq_appellSeq {R : Type*} [CommRing R] [Nontrivial R] {g gInv : R⟦X⟧}
    (hg : g * gInv = 1) : IsShefferSeq g X (appellSeq gInv) := by
  have hgInv_u := isUnit_iff_constantCoeff.mp (.of_mul_eq_one g (mul_comm g gInv ▸ hg))
  refine ⟨(isInvertibleSeries_iff g).mpr (.of_mul_eq_one gInv hg), isDeltaSeries_X, fun n ↦ ?_,
    fun n k ↦ by rw [appellSeq_eq_umbralOp, mul_comm g, ← umbralEval_mul, mul_assoc, hg, mul_one,
      umbralEval_X_pow_X_pow]⟩
  refine Polynomial.natDegree_eq_of_le_of_coeff_ne_zero
    (Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun j hj ↦ by simp [Nat.not_le.mpr hj]) ?_
  simpa [coeff_zero_eq_constantCoeff] using hgInv_u.ne_zero

/-- Exponential generating series for `PaperLib.PowerSeries.Umbral.appellSeq` over any commutative
`ℚ`-algebra. -/
theorem generating_appellSeq {R : Type*} [CommRing R] [Algebra ℚ R] (gInv : R⟦X⟧) (y : R) :
    gInv * rescale y (exp R) =
      mk fun k ↦ algebraMap ℚ R (1 / (k.factorial : ℚ)) * (appellSeq gInv k).eval y := by
  ext k
  have hdeg : (appellSeq gInv k).natDegree < k + 1 := Nat.lt_succ_of_le (appellSeq_eq_umbralOp
    gInv k ▸ (umbralOpFun_natDegree_le gInv _).trans (Polynomial.natDegree_X_pow_le k))
  rw [mul_comm, coeff_mk, coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
    Polynomial.eval_eq_sum_range' hdeg, mul_sum]
  refine sum_congr rfl fun j hj ↦ ?_
  have hjk : j ≤ k := Nat.lt_succ_iff.mp (mem_range.mp hj)
  dsimp only; rw [coeff_appellSeq, ite_eq_left hjk, coeff_rescale, coeff_exp,
    ← rat_inv_factorial_mul_choose_mul_factorial hjk]; ring

/-- Canonical Sheffer sequence for `(g, f)` over a commutative `ℚ`-algebra `R`. -/
@[expose] noncomputable def shefferSeq {R : Type*} [CommRing R] [Algebra ℚ R]
    (g f : R⟦X⟧) (hg : IsInvertibleSeries g) (hf : IsDeltaSeries f) (n : ℕ) : R[X] :=
  ∑ k ∈ range (n + 1), Polynomial.C (algebraMap ℚ R ((n.factorial : ℚ) / (k.factorial : ℚ)) *
    coeff n ((invOfUnit g hg.unit).subst (f.substInvOfIsUnit hf.2) *
      (f.substInvOfIsUnit hf.2) ^ k)) * Polynomial.X ^ k

/-- Definitional unfolding of `PaperLib.PowerSeries.Umbral.shefferSeq`. -/
theorem shefferSeq_def {R : Type*} [CommRing R] [Algebra ℚ R]
    (g f : R⟦X⟧) (hg : IsInvertibleSeries g) (hf : IsDeltaSeries f) (n : ℕ) :
    shefferSeq g f hg hf n = ∑ k ∈ range (n + 1),
      Polynomial.C (algebraMap ℚ R ((n.factorial : ℚ) / (k.factorial : ℚ)) *
        coeff n ((invOfUnit g hg.unit).subst (f.substInvOfIsUnit hf.2) *
          (f.substInvOfIsUnit hf.2) ^ k)) * Polynomial.X ^ k := rfl

/-- Coefficient of `X ^ k` in `PaperLib.PowerSeries.Umbral.shefferSeq g f hg hf n`. -/
@[simp, grind =]
theorem coeff_shefferSeq {R : Type*} [CommRing R] [Algebra ℚ R]
    (g f : R⟦X⟧) (hg : IsInvertibleSeries g) (hf : IsDeltaSeries f) (n k : ℕ) :
    (shefferSeq g f hg hf n).coeff k = if k ≤ n then
      algebraMap ℚ R ((n.factorial : ℚ) / (k.factorial : ℚ)) *
        coeff n ((invOfUnit g hg.unit).subst (f.substInvOfIsUnit hf.2) *
          (f.substInvOfIsUnit hf.2) ^ k) else 0 := by
  rw [shefferSeq_def, Polynomial.finsetSum_coeff]
  simp only [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, mul_ite, mul_one, mul_zero]
  rw [sum_ite_eq]; simp [mem_range]

/-- General umbral evaluation against `PaperLib.PowerSeries.Umbral.shefferSeq`. -/
theorem umbralEval_shefferSeq {R : Type*} [CommRing R] [Algebra ℚ R]
    {g f : R⟦X⟧} (hg : IsInvertibleSeries g) (hf : IsDeltaSeries f) (h : R⟦X⟧) (n : ℕ) :
    umbralEval R h (shefferSeq g f hg hf n) = (n.factorial : R) *
      coeff n ((invOfUnit g hg.unit * h).subst (f.substInvOfIsUnit hf.2)) := by
  let gInv := invOfUnit g hg.unit; let fInv := f.substInvOfIsUnit hf.2
  have hfInv0 := constantCoeff_substInvOfIsUnit f hf.2
  have hsub : HasSubst fInv := .substInvOfIsUnit f hf.2
  rw [shefferSeq_def, map_sum]
  simp_rw [← Polynomial.smul_eq_C_mul, map_smul, umbralEval_X_pow, smul_eq_mul, mul_assoc,
    mul_left_comm (coeff n _), ← mul_assoc (algebraMap ℚ R _), rat_div_factorial_mul_factorial,
    ← mul_sum]
  congr 1; change _ = coeff n ((gInv * h).subst fInv)
  rw [subst_mul hsub, coeff_mul]; simp_rw [coeff_mul, sum_mul]; rw [sum_comm]
  refine sum_congr rfl fun ij hij ↦ ?_
  rw [coeff_subst' hsub h ij.2, finsum_eq_sum_of_support_subset _ (s := range (n + 1))
    (fun k hk ↦ by
      simp only [Function.mem_support, smul_eq_mul, coe_range, Set.mem_Iio] at hk ⊢
      by_contra hkn; have := mem_antidiagonal.mp hij
      exact hk (by rw [X_pow_dvd_iff.mp (pow_dvd_pow_of_dvd (X_dvd_iff.mpr hfInv0) k) ij.2
        (by omega), mul_zero])), mul_sum]
  exact sum_congr rfl fun _ _ ↦ by simp only [smul_eq_mul]; ring

/-- `PaperLib.PowerSeries.Umbral.shefferSeq g f hg hf` is a Sheffer sequence for `(g, f)`. -/
theorem isShefferSeq_shefferSeq {R : Type*} [CommRing R] [Algebra ℚ R] [Nontrivial R]
    {g f : R⟦X⟧} (hg : IsInvertibleSeries g) (hf : IsDeltaSeries f) :
    IsShefferSeq g f (shefferSeq g f hg hf) := by
  let gInv := invOfUnit g hg.unit; let fInv := f.substInvOfIsUnit hf.2
  have hfInv0 := constantCoeff_substInvOfIsUnit f hf.2
  refine ⟨hg, hf, fun n ↦ ?_, fun n k ↦ ?_⟩
  · refine Polynomial.natDegree_eq_of_le_of_coeff_ne_zero
      (Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun k hk ↦ by simp [Nat.not_le.mpr hk]) ?_
    rw [coeff_shefferSeq, ite_eq_left le_rfl,
      div_self (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)), map_one, one_mul,
      pow_eq_X_pow_mul_divX_pow hfInv0 n, mul_left_comm, coeff_X_pow_mul', ite_eq_left le_rfl,
      Nat.sub_self, coeff_zero_eq_constantCoeff_apply, map_mul, map_pow, constantCoeff_eq,
      constantCoeff_subst_of_constantCoeff_zero hfInv0, Algebra.algebraMap_self, RingHom.id_apply,
      constantCoeff_divX]
    exact ((constantCoeff_invOfUnit g hg.unit ▸ Units.isUnit _).mul
      ((coeff_one_substInvOfIsUnit f hf.2 ▸ Units.isUnit _).pow n)).ne_zero
  · rw [umbralEval_shefferSeq hg hf, show (gInv * (g * f ^ k)).subst fInv = X ^ k by
      rw [← mul_assoc, invOfUnit_mul g hg.unit hg.unit_spec.symm, one_mul,
        subst_pow (.substInvOfIsUnit f hf.2), subst_substInvOfIsUnit_right f hf.1 hf.2],
      coeff_X_pow, mul_ite, mul_one, mul_zero, eq_comm]

/-- A polynomial over a `ℚ`-algebra vanishes iff all `umbralEval R (g * f ^ k) q = 0`. -/
theorem umbralEval_mul_pow_eq_zero_iff {R : Type*} [CommRing R] [Algebra ℚ R]
    {g f : R⟦X⟧} (hg : IsInvertibleSeries g) (hf : IsDeltaSeries f) (q : R[X]) :
    (∀ k, umbralEval R (g * f ^ k) q = 0) ↔ q = 0 := by
  refine ⟨fun hq ↦ ?_, by rintro rfl _; simp⟩
  by_contra hne; let n := q.natDegree; have h0 := hq n
  have hfac : g * f ^ n = X ^ n * (g * (divX f) ^ n) := by
    rw [pow_eq_X_pow_mul_divX_pow hf.1 n]; ring
  have hderiv : Polynomial.derivative^[n] q = Polynomial.C ((n.factorial : R) * q.coeff n) := by
    ext (_ | m)
    · simp [Polynomial.coeff_iterate_derivative, Nat.descFactorial_self]
    · simp [Polynomial.coeff_iterate_derivative,
        Polynomial.coeff_eq_zero_of_natDegree_lt (by omega : n < m + 1 + n)]
  rw [hfac, mul_comm (X ^ n), umbralEval_mul, umbralOp_X_pow, hderiv, umbralEval_apply,
    umbralOp_apply, Polynomial.natDegree_C, zero_add, sum_range_one, Function.iterate_zero_apply,
    coeff_zero_eq_constantCoeff_apply, Polynomial.smul_eq_C_mul, ← Polynomial.C_mul,
    Polynomial.eval_C, ← mul_assoc] at h0
  have hcu : IsUnit (constantCoeff (g * (divX f) ^ n)) := by
    rw [map_mul, map_pow, constantCoeff_divX]; exact hg.mul (hf.2.pow n)
  have hfac_u : IsUnit (n.factorial : R) := by
    simpa [map_natCast] using (Ne.isUnit (by positivity : (n.factorial : ℚ) ≠ 0)).map
      (algebraMap ℚ R)
  exact (Polynomial.leadingCoeff_ne_zero.mpr hne) ((hcu.mul hfac_u).mul_right_eq_zero.mp h0)

/-- Uniqueness of Sheffer sequences over any commutative `ℚ`-algebra `R`. -/
theorem isShefferSeq_unique {R : Type*} [CommRing R] [Algebra ℚ R] {g f : R⟦X⟧}
    {s t : ℕ → R[X]} (hs : IsShefferSeq g f s) (ht : IsShefferSeq g f t) : s = t := by
  ext1 n; rw [← sub_eq_zero, ← umbralEval_mul_pow_eq_zero_iff hs.1 hs.2.1]
  exact fun k ↦ by rw [map_sub, hs.2.2.2 n k, ht.2.2.2 n k, sub_self]

/-- Every Sheffer sequence over a commutative `ℚ`-algebra equals
`PaperLib.PowerSeries.Umbral.shefferSeq`. -/
theorem IsShefferSeq.eq_shefferSeq {R : Type*} [CommRing R] [Algebra ℚ R] {g f : R⟦X⟧}
    {s : ℕ → R[X]} (hs : IsShefferSeq g f s) : s = shefferSeq g f hs.1 hs.2.1 :=
  have : Nontrivial R := hs.nontrivial
  isShefferSeq_unique hs (isShefferSeq_shefferSeq hs.1 hs.2.1)
end ShefferDefs

/-! ### Characterizations, binomial identities, and Roman's recurrence -/

section ShefferChar
variable {R : Type*} [CommRing R] [Algebra ℚ R]

private lemma invOfUnit_eq_of_mul_eq_one {S : Type*} [CommRing S] {g gInv : S⟦X⟧}
    (hg : IsInvertibleSeries g) (hgInv : g * gInv = 1) : invOfUnit g hg.unit = gInv := by
  rw [← mul_one (invOfUnit g hg.unit), ← hgInv, ← mul_assoc,
    invOfUnit_mul g hg.unit hg.unit_spec.symm, one_mul]

private lemma subst_rescale_exp (y : R) {fInv : R⟦X⟧} (hfInv0 : constantCoeff fInv = 0) :
    (rescale y (exp R)).subst fInv = (exp R).subst (C y * fInv) := by
  have hsub : HasSubst fInv := .of_constantCoeff_zero' hfInv0
  rw [rescale_eq_subst, subst_comp_subst_apply (.smul_X' y) hsub, smul_eq_C_mul, subst_mul hsub,
    subst_C, subst_X hsub]; rfl

private lemma eq_zero_of_eval_natCast_eq_zero :
    ∀ (N : ℕ) (p : R[X]), p.natDegree ≤ N → (∀ m : ℕ, p.eval (m : R) = 0) → p = 0
  | 0, p, hdeg, hp => by
    have hp0 := Polynomial.eq_C_of_natDegree_le_zero hdeg
    have hc0 := hp 0; rw [hp0, Polynomial.eval_C] at hc0; rw [hp0, hc0, map_zero]
  | N + 1, p, hdeg, hp => by
    let q : R[X] := p.comp (Polynomial.X + 1) - p
    have hqeval : ∀ m : ℕ, q.eval (m : R) = 0 := fun m ↦ by
      simp only [q, Polynomial.eval_sub, Polynomial.eval_comp, Polynomial.eval_add,
        Polynomial.eval_X, Polynomial.eval_one, ← Nat.cast_succ, hp (m + 1), hp m, sub_self]
    have hqop : q = umbralOp R (divX (exp R - 1)) (Polynomial.derivative p) := by
      rw [← umbralOp_X, ← LinearMap.comp_apply, ← Module.End.mul_eq_comp, ← map_mul,
        divX_mul_X_eq_self (by simp), map_sub, map_one, Module.End.one_eq_id, LinearMap.sub_apply,
        LinearMap.id_apply, umbralOp_exp]
    have hq0 : q = 0 := eq_zero_of_eval_natCast_eq_zero N q (hqop ▸ (umbralOpFun_natDegree_le _
      _).trans ((Polynomial.natDegree_derivative_le p).trans (by omega))) hqeval
    obtain ⟨w, hw⟩ := (isUnit_iff_constantCoeff.mpr (by simp [constantCoeff_divX]) :
      IsUnit (divX (exp R - 1) : R⟦X⟧)).exists_left_inv
    have hderiv0 : Polynomial.derivative p = 0 := by
      have h := congrArg (umbralOp R w) (hqop.symm.trans hq0)
      rwa [← LinearMap.comp_apply, ← Module.End.mul_eq_comp, ← map_mul, hw, map_one,
        Module.End.one_eq_id, LinearMap.id_apply, map_zero] at h
    ext (_ | k)
    · simpa [Polynomial.coeff_zero_eq_eval_zero] using hp 0
    · refine eq_zero_of_natCast_succ_mul_eq_zero (n := k) ?_
      simpa [Polynomial.coeff_derivative, Nat.cast_add, Nat.cast_one, mul_comm] using
        congrArg (fun f : R[X] ↦ f.coeff k) hderiv0

private lemma poly_eq_zero_of_eval_natCast (p : R[X]) (hp : ∀ m : ℕ, p.eval (m : R) = 0) :
    p = 0 := eq_zero_of_eval_natCast_eq_zero p.natDegree p le_rfl hp

private lemma map_evalRingHom_shefferGen (a fInv : R⟦X⟧) (hfInv0 : constantCoeff fInv = 0)
    (y : R) :
    (map Polynomial.C a * (exp R[X]).subst (C Polynomial.X * map Polynomial.C fInv)).map
        (Polynomial.evalRingHom y) = a * (exp R).subst (C y * fInv) := by
  have hsubP : HasSubst (C Polynomial.X * map Polynomial.C fInv : R[X]⟦X⟧) :=
    .of_constantCoeff_zero' (by
      rw [map_mul]; nth_rw 2 [← coeff_zero_eq_constantCoeff_apply]
      rw [coeff_map, coeff_zero_eq_constantCoeff_apply, hfInv0, map_zero, mul_zero])
  have hC (s : R⟦X⟧) : (map Polynomial.C s).map (Polynomial.evalRingHom y) = s := by ext; simp
  have hexp : ((exp R[X]).subst (C Polynomial.X * map Polynomial.C fInv)).map
      (Polynomial.evalRingHom y) = (exp R).subst (C y * fInv) := by
    change MvPowerSeries.map (Polynomial.evalRingHom y) _ = _; rw [map_subst hsubP (exp R[X])]
    change (_root_.PowerSeries.map _ (exp R[X])).subst (_root_.PowerSeries.map _ _) = _
    rw [map_exp, map_mul, _root_.PowerSeries.map_C, Polynomial.coe_evalRingHom,
      Polynomial.eval_X, hC]
  exact (map_mul _ _ _).trans (congrArg₂ (· * ·) (hC a) hexp)

/-- Polynomial-variable generating identity for `umbralOp R h (shefferSeq g f hg hf)`. -/
theorem generating_umbralOp_shefferSeq {g f gInv fInv h : R⟦X⟧}
    (hg : IsInvertibleSeries g) (hf : IsDeltaSeries f) (hgInv : g * gInv = 1)
    (hfInv0 : constantCoeff fInv = 0) (hfInv : f.subst fInv = X) :
    map Polynomial.C ((gInv * h).subst fInv : R⟦X⟧) *
        (exp R[X]).subst (C Polynomial.X * map Polynomial.C fInv) =
      mk fun k ↦ algebraMap ℚ R[X] (1 / (k.factorial : ℚ)) *
        umbralOp R h (shefferSeq g f hg hf k) := by
  have hsub : HasSubst fInv := .of_constantCoeff_zero' hfInv0
  refine _root_.PowerSeries.ext fun k ↦
    sub_eq_zero.mp (poly_eq_zero_of_eval_natCast _ fun m ↦ ?_)
  have hev := congrArg (coeff k)
    (map_evalRingHom_shefferGen ((gInv * h).subst fInv) fInv hfInv0 (m : R))
  rw [coeff_map, Polynomial.coe_evalRingHom] at hev
  rw [Polynomial.eval_sub, sub_eq_zero, hev, coeff_mk, Polynomial.eval_mul,
    Polynomial.algebraMap_apply, Polynomial.eval_C, ← umbralEval_rescale_exp (m : R),
    umbralEval_mul_comm, ← umbralEval_mul, umbralEval_shefferSeq hg hf,
    invOfUnit_eq_of_mul_eq_one hg hgInv,
    ← eq_substInvOfIsUnit_of_subst_eq_X f hf.1 hf.2 hsub hfInv, subst_mul hsub,
    subst_mul hsub, subst_mul hsub, subst_rescale_exp (m : R) hfInv0,
    ← mul_assoc (gInv.subst fInv), ← mul_assoc, rat_inv_factorial_mul_factorial, one_mul]

/-- Polynomial-variable exponential generating identity for any Sheffer sequence `s ~ (g, f)`. -/
theorem IsShefferSeq.generating_poly {g f gInv fInv : R⟦X⟧} {s : ℕ → R[X]}
    (hs : IsShefferSeq g f s) (hgInv : g * gInv = 1)
    (hfInv0 : constantCoeff fInv = 0) (hfInv : f.subst fInv = X) :
    map Polynomial.C (gInv.subst fInv : R⟦X⟧) *
        (exp R[X]).subst (C Polynomial.X * map Polynomial.C fInv) =
      mk fun k ↦ algebraMap ℚ R[X] (1 / (k.factorial : ℚ)) * s k := by
  simpa only [mul_one, map_one, Module.End.one_eq_id, LinearMap.id_apply, ← hs.eq_shefferSeq]
    using generating_umbralOp_shefferSeq hs.1 hs.2.1 hgInv hfInv0 hfInv (h := 1)

/-- Scalar exponential generating identity for any Sheffer sequence `s ~ (g, f)`. -/
theorem IsShefferSeq.generating {g f gInv fInv : R⟦X⟧} {s : ℕ → R[X]}
    (hs : IsShefferSeq g f s) (hgInv : g * gInv = 1)
    (hfInv0 : constantCoeff fInv = 0) (hfInv : f.subst fInv = X) (y : R) :
    gInv.subst fInv * (exp R).subst (C y * fInv) =
      mk fun k ↦ algebraMap ℚ R (1 / (k.factorial : ℚ)) * (s k).eval y := by
  have h := congrArg (_root_.PowerSeries.map (Polynomial.evalRingHom y))
    (hs.generating_poly hgInv hfInv0 hfInv)
  rw [map_evalRingHom_shefferGen _ fInv hfInv0 y] at h; refine h.trans ?_; ext k
  rw [coeff_map, coeff_mk, coeff_mk, map_mul, Polynomial.coe_evalRingHom,
    Polynomial.algebraMap_apply, Polynomial.eval_C]

/-- **Generating-function characterization of Sheffer sequences**: `s ~ (g, f)` iff
`g⁻¹(f⁻¹(t)) * exp(y * f⁻¹(t)) = ∑ s_k(y) t^k / k!` for all `y : R`. -/
theorem isShefferSeq_iff_generating [Nontrivial R] {g f gInv fInv : R⟦X⟧}
    (hgInv : g * gInv = 1) (hfInv0 : constantCoeff fInv = 0) (hfInv : f.subst fInv = X)
    (s : ℕ → R[X]) :
    IsShefferSeq g f s ↔
      ∀ y : R, gInv.subst fInv * (exp R).subst (C y * fInv) =
        mk fun k ↦ algebraMap ℚ R (1 / (k.factorial : ℚ)) * (s k).eval y := by
  refine ⟨fun hs y ↦ hs.generating hgInv hfInv0 hfInv y, fun hgen ↦ ?_⟩
  have hg : IsInvertibleSeries g := (isInvertibleSeries_iff g).mpr (.of_mul_eq_one gInv hgInv)
  have hf := isDeltaSeries_of_subst_eq_X hfInv0 hfInv
  suffices hseq : s = shefferSeq g f hg hf by rw [hseq]; exact isShefferSeq_shefferSeq hg hf
  ext1 k; refine sub_eq_zero.mp (poly_eq_zero_of_eval_natCast _ fun m ↦ ?_)
  have h1 := congrArg (fun φ ↦ (k.factorial : R) * coeff k φ)
    (((isShefferSeq_shefferSeq hg hf).generating hgInv hfInv0 hfInv (m : R)).symm.trans
      (hgen (m : R)))
  simp only [coeff_mk, ← mul_assoc, mul_comm (k.factorial : R) (algebraMap ℚ R _),
    rat_inv_factorial_mul_factorial, one_mul] at h1
  rw [Polynomial.eval_sub, sub_eq_zero, h1]

/-- Delta-operator lowering identity `umbralOp R f (s n) = n • s (n - 1)` for `s ~ (g, f)`. -/
theorem IsShefferSeq.op_delta_eq {g f : R⟦X⟧} {s : ℕ → R[X]} (hs : IsShefferSeq g f s)
    (n : ℕ) : umbralOp R f (s n) = (n : R) • s (n - 1) := by
  rw [← sub_eq_zero, ← umbralEval_mul_pow_eq_zero_iff hs.1 hs.2.1]; intro k
  rw [map_sub, map_smul, smul_eq_mul, ← umbralEval_mul (g * f ^ k) f, mul_assoc g, ← pow_succ,
    hs.2.2.2 n (k + 1), hs.2.2.2 (n - 1) k]
  cases n with | zero => simp | succ m => by_cases hmk : m = k <;> simp [hmk, Nat.factorial_succ]

/-- Sheffer expansion of any polynomial `p` in a Sheffer basis `s ~ (g, f)`. -/
theorem IsShefferSeq.eq_sum_umbralEval {g f : R⟦X⟧} {s : ℕ → R[X]}
    (hs : IsShefferSeq g f s) (p : R[X]) :
    p = ∑ k ∈ range (p.natDegree + 1),
      (algebraMap ℚ R (1 / (k.factorial : ℚ)) * umbralEval R (g * f ^ k) p) • s k := by
  rw [← sub_eq_zero, ← umbralEval_mul_pow_eq_zero_iff hs.1 hs.2.1]; intro m
  rw [map_sub, map_sum]; simp_rw [map_smul, smul_eq_mul, hs.2.2.2]
  by_cases hm : m ≤ p.natDegree
  · rw [sum_eq_single m (fun _ _ hkm ↦ by rw [ite_eq_right hkm, mul_zero])
      (fun h ↦ absurd (mem_range.mpr (Nat.lt_succ_of_le hm)) h), ite_eq_left rfl,
      mul_right_comm, rat_inv_factorial_mul_factorial, one_mul, sub_self]
  · rw [umbralEval_eq_zero_of_coeff_eq_zero fun j hj ↦ X_pow_dvd_iff.mp
        (dvd_mul_of_dvd_right (pow_dvd_pow_of_dvd (X_dvd_iff.mpr hs.2.1.1) m) g) j (by omega),
      sum_eq_zero fun k hk ↦ by rw [ite_eq_right (by have := mem_range.mp hk; omega), mul_zero],
      sub_zero]

/-- **Sheffer binomial identity (polynomial form)** for `s ~ (g, f)` and `p ~ (1, f)`. -/
theorem IsShefferSeq.comp_add_C {g f : R⟦X⟧} {s p : ℕ → R[X]}
    (hs : IsShefferSeq g f s) (hp : IsShefferSeq 1 f p) (n : ℕ) (y : R) :
    (s n).comp (Polynomial.X + Polynomial.C y) =
      ∑ k ∈ range (n + 1), ((n.choose k : R) * (p (n - k)).eval y) • s k := by
  let fInv := f.substInvOfIsUnit hs.2.1.2
  have hfInv0 := constantCoeff_substInvOfIsUnit f hs.2.1.2
  have hfInv : f.subst fInv = X := subst_substInvOfIsUnit_right f hs.2.1.1 hs.2.1.2
  have hsub : HasSubst fInv := .of_constantCoeff_zero' hfInv0
  have hpgen := hp.generating (mul_one 1) hfInv0 hfInv y; rw [subst_one, one_mul] at hpgen
  rw [← sub_eq_zero, ← umbralEval_mul_pow_eq_zero_iff hs.1 hs.2.1]; intro k
  rw [map_sub, ← umbralOp_rescale_exp, ← umbralEval_mul, map_sum]
  simp_rw [map_smul, smul_eq_mul, hs.2.2.2]
  have hlhs : umbralEval R (g * f ^ k * rescale y (exp R)) (s n) =
      (n.factorial : R) * coeff n (X ^ k * (exp R).subst (C y * fInv)) := by
    rw [hs.eq_shefferSeq, umbralEval_shefferSeq hs.1 hs.2.1]; congr 2
    rw [← mul_assoc (invOfUnit g hs.1.unit), ← mul_assoc (invOfUnit g hs.1.unit),
      invOfUnit_mul g hs.1.unit hs.1.unit_spec.symm, one_mul, subst_mul hsub, subst_pow hsub,
      hfInv, subst_rescale_exp y hfInv0]
  rw [hlhs, coeff_X_pow_mul']
  by_cases hkn : k ≤ n
  · rw [ite_eq_left hkn, hpgen, coeff_mk, sum_eq_single k (fun _ _ hjk ↦ by simp [hjk])
        (fun h ↦ absurd (mem_range.mpr (Nat.lt_succ_of_le hkn)) h),
      ite_eq_left rfl, ← mul_assoc, rat_factorial_mul_inv_sub hkn]; ring
  · rw [ite_eq_right hkn, mul_zero, zero_sub, neg_eq_zero]
    exact sum_eq_zero fun j hj ↦ by rw [ite_eq_right (by have := mem_range.mp hj; omega), mul_zero]

/-- **Sheffer binomial identity (evaluation form)** for `s ~ (g, f)` and `p ~ (1, f)`. -/
theorem IsShefferSeq.eval_add {g f : R⟦X⟧} {s p : ℕ → R[X]}
    (hs : IsShefferSeq g f s) (hp : IsShefferSeq 1 f p) (n : ℕ) (x y : R) :
    (s n).eval (x + y) =
      ∑ k ∈ range (n + 1), (n.choose k : R) * (s k).eval x * (p (n - k)).eval y := by
  have h := congrArg (Polynomial.eval x) (hs.comp_add_C hp n y)
  simp only [Polynomial.eval_comp, Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_C,
    Polynomial.eval_finsetSum, Polynomial.eval_smul, smul_eq_mul] at h
  exact h.trans (sum_congr rfl fun k _ ↦ by ring)

/-- **Roman's recurrence** for a Sheffer sequence `s ~ (g, f)`:
`s (n + 1) = X * umbralOp R dfInv (s n) - umbralOp R (g⁻¹ g') (umbralOp R dfInv (s n))`. -/
theorem IsShefferSeq.succ_eq_sub_logDeriv {g f gInv dfInv : R⟦X⟧} {s : ℕ → R[X]}
    (hs : IsShefferSeq g f s) (hgInv : g * gInv = 1) (hfInv : d⁄dX f * dfInv = 1) (n : ℕ) :
    s (n + 1) = Polynomial.X * umbralOp R dfInv (s n) -
      umbralOp R (gInv * d⁄dX g) (umbralOp R dfInv (s n)) := by
  rw [← sub_eq_zero, ← umbralEval_mul_pow_eq_zero_iff hs.1 hs.2.1]; intro k
  have hcancel : g * f ^ k * (gInv * d⁄dX g) = d⁄dX g * f ^ k := by
    rw [mul_assoc, mul_left_comm (f ^ k), ← mul_assoc g, hgInv, one_mul, mul_comm]
  rw [map_sub, hs.2.2.2 (n + 1) k, map_sub, ← umbralEval_mul, ← umbralEval_derivative, hcancel]
  cases k with | zero => simp | succ m => ?_
  have hderiv : d⁄dX (g * f ^ (m + 1)) =
      d⁄dX g * f ^ (m + 1) + ((m + 1 : ℕ) : R) • (g * f ^ m * d⁄dX f) := by
    simp [Derivation.leibniz, Algebra.smul_def]; ring
  rw [hderiv, map_add, LinearMap.add_apply, map_smul, LinearMap.smul_apply, smul_eq_mul,
    add_sub_cancel_left, ← umbralEval_mul, mul_assoc (g * f ^ m), hfInv, mul_one, hs.2.2.2 n m]
  by_cases hnm : n = m <;> simp [hnm, Nat.factorial_succ]

/-- **Appell recurrence**: for `s ~ (g, X)`, `s (n + 1) = X * s n - op(g⁻¹ g')(s n)`. -/
theorem IsShefferSeq.succ_eq_sub_logDeriv_appell {g gInv : R⟦X⟧} {s : ℕ → R[X]}
    (hs : IsShefferSeq g X s) (hgInv : g * gInv = 1) (n : ℕ) :
    s (n + 1) = Polynomial.X * s n - umbralOp R (gInv * d⁄dX g) (s n) := by
  have h := hs.succ_eq_sub_logDeriv hgInv (by rw [derivative_X, mul_one]) n
  rwa [map_one, Module.End.one_eq_id, LinearMap.id_apply] at h
end ShefferChar

/-! ### Lagrange inversion, Sheffer transfer, connection constants, and Pochhammer sequences -/

section TransferAndPochhammer

/-- **Formal Lagrange inversion** over `R`: if `f = X * u` (`u : R⟦X⟧ˣ`) and `f(f⁻¹(X)) = X`
with `constantCoeff f⁻¹ = 0`, then `n • [X^n](f⁻¹)^k = k • [X^{n-k}] u⁻ⁿ` for `1 ≤ k ≤ n`. -/
theorem lagrange_inversion_coeff {R : Type*} [CommRing R] {f fInv : R⟦X⟧} {u : R⟦X⟧ˣ}
    (hf : f = (X : R⟦X⟧) * (u : R⟦X⟧)) (hfInv0 : constantCoeff fInv = 0)
    (hfInv : f.subst fInv = X) {k n : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n) :
    n • coeff n (fInv ^ k) = k • coeff (n - k) ((↑u⁻¹ : R⟦X⟧) ^ n) := by
  have hn1 : 1 ≤ n := hk.trans hkn
  have hfd := isDeltaSeries_of_subst_eq_X hfInv0 hfInv
  have hf_sub : HasSubst f := .of_constantCoeff_zero' hfd.1
  have hleft := subst_eq_X_of_subst_eq_X f hfd.1 hfd.2 (.of_constantCoeff_zero' hfInv0) hfInv
  -- Step 1: Truncate `fInv ^ k` at degree `n` and evaluate `d/dX (P(f)) * u⁻ⁿ` at `[X^{n-1}]`.
  let P : R[X] := trunc (n + 1) (fInv ^ k)
  have hcongr : ∀ j ≤ n, coeff j ((P : R⟦X⟧).subst f) = coeff j (X ^ k) := fun j hj ↦ by
    obtain ⟨Q, hQ⟩ : X ^ (n + 1) ∣ fInv ^ k - (P : R⟦X⟧) :=
      X_pow_dvd_iff.mpr fun m hm ↦ by simp [P, Polynomial.coeff_coe, coeff_trunc, hm]
    have hc0 : coeff j ((fInv ^ k).subst f - (P : R⟦X⟧).subst f) = 0 := by
      rw [← subst_sub hf_sub, hQ, subst_mul hf_sub, subst_pow hf_sub, subst_X hf_sub, hf,
        mul_pow, mul_assoc, coeff_X_pow_mul', ite_eq_right (by omega)]
    rw [map_sub, sub_eq_zero, subst_pow hf_sub, hleft] at hc0; exact hc0.symm
  have hrhs : coeff (n - 1) (d⁄dX ((P : R⟦X⟧).subst f) * (↑u⁻¹ : R⟦X⟧) ^ n) =
      k • coeff (n - k) ((↑u⁻¹ : R⟦X⟧) ^ n) := by
    rw [coeff_mul, sum_congr rfl (fun ij hij ↦ by
        rw [coeff_derivative, hcongr (ij.1 + 1) (by have := mem_antidiagonal.mp hij; omega),
          ← coeff_derivative, derivative_pow, derivative_X, mul_one]),
      ← coeff_mul, ← nsmul_eq_mul, smul_mul_assoc, map_nsmul, coeff_X_pow_mul',
      ite_eq_left (by omega), show n - 1 - (k - 1) = n - k by omega]
  -- Step 2: Show `[X^{n-1}] (d/dX (f^{r+1}) * u⁻ⁿ)` vanishes unless `r = n - 1`.
  have hdf : d⁄dX f = (u : R⟦X⟧) + X * d⁄dX (u : R⟦X⟧) := by
    rw [hf, Derivation.leibniz, derivative_X, smul_eq_mul, smul_eq_mul, mul_one, add_comm]
  have hu_inv (m : ℕ) (hm : m ≤ n) : (u : R⟦X⟧) ^ m * (↑u⁻¹ : R⟦X⟧) ^ n =
      (↑u⁻¹ : R⟦X⟧) ^ (n - m) := by
    conv_lhs => rw [← Nat.add_sub_cancel' hm, pow_add]
    rw [← mul_assoc, ← mul_pow, Units.mul_inv, one_pow, one_mul]
  have hterm : ∀ r ∈ range n, coeff (n - 1) (d⁄dX (f ^ (r + 1)) * (↑u⁻¹ : R⟦X⟧) ^ n) =
      if r = n - 1 then (n : R) else 0 := fun r hr ↦ by
    have hrn : r < n := mem_range.mp hr
    rw [show d⁄dX (f ^ (r + 1)) * (↑u⁻¹ : R⟦X⟧) ^ n = (r + 1 : ℕ) • (X ^ r *
        ((↑u⁻¹ : R⟦X⟧) ^ (n - 1 - r) + X * ((↑u⁻¹ : R⟦X⟧) ^ (n - r) * d⁄dX (u : R⟦X⟧)))) by
      rw [← show n - (r + 1) = n - 1 - r by omega, ← hu_inv (r + 1) hrn, ← hu_inv r hrn.le,
        derivative_pow, Nat.add_sub_cancel, hdf, hf, mul_pow, nsmul_eq_mul,
        pow_succ (u : R⟦X⟧) r]; ring, map_nsmul, coeff_X_pow_mul', ite_eq_left (by omega)]
    split_ifs with hr_top
    · subst hr_top; rw [Nat.sub_self, show n - (n - 1) = 1 by omega, pow_zero, map_add,
        coeff_zero_X_mul, add_zero, coeff_one, ite_eq_left rfl, nsmul_eq_mul, mul_one,
        Nat.sub_add_cancel hn1]
    · have htau :=
        nsmul_coeff_val_inv_pow_succ_add_coeff_X_mul_val_inv_pow_add_two_mul_derivative_eq_zero
          u 1 (n - 2 - r)
      simp only [one_smul, one_mul, show n - 2 - r + 1 = n - 1 - r by omega,
        show n - 2 - r + 2 = n - r by omega] at htau
      rw [map_add, htau, smul_zero]
  -- Step 3: Expand `P(f)` termwise and equate `[X^{n-1}]` coefficients.
  have hP_subst : (P : R⟦X⟧).subst f = ∑ m ∈ range (n + 1), C (coeff m (fInv ^ k)) * f ^ m := by
    have hP_sum : (P : R⟦X⟧) = ∑ m ∈ range (n + 1), C (coeff m (fInv ^ k)) * X ^ m := by
      ext j; rw [Polynomial.coeff_coe, coeff_trunc, map_sum]; simp [coeff_C_mul, coeff_X_pow]
    rw [hP_sum, ← coe_substAlgHom hf_sub, map_sum]
    exact sum_congr rfl fun m _ ↦ by
      rw [coe_substAlgHom hf_sub, subst_mul hf_sub, subst_pow hf_sub, subst_X hf_sub, subst_C]; rfl
  have hlhs : coeff (n - 1) (d⁄dX ((P : R⟦X⟧).subst f) * (↑u⁻¹ : R⟦X⟧) ^ n) =
      n • coeff n (fInv ^ k) := by
    rw [hP_subst, map_sum, sum_mul, map_sum, sum_range_succ']
    simp only [pow_zero, mul_one, derivative_C, zero_mul, map_zero, add_zero]
    simp_rw [← smul_eq_C_mul, Derivation.map_smul, smul_mul_assoc, map_smul]
    rw [sum_eq_single (n - 1) (fun r hr hne ↦ by rw [hterm r hr, ite_eq_right hne, smul_zero])
      (fun h ↦ absurd (mem_range.mpr (Nat.sub_lt hn1 zero_lt_one)) h),
      hterm (n - 1) (mem_range.mpr (Nat.sub_lt hn1 zero_lt_one)), ite_eq_left rfl,
      Nat.sub_add_cancel hn1, smul_eq_mul, nsmul_eq_mul, mul_comm]
  exact hlhs.symm.trans hrhs

private lemma coeff_shefferSeq_one {R : Type*} [CommRing R] [Algebra ℚ R]
    {φ : R⟦X⟧} {v : R⟦X⟧ˣ} (hφ : φ = (X : R⟦X⟧) * (v : R⟦X⟧))
    (h1 : IsInvertibleSeries (1 : R⟦X⟧)) (hδ : IsDeltaSeries φ) {m n : ℕ}
    (hm : 1 ≤ m) (hmn : m ≤ n) :
    (shefferSeq 1 φ h1 hδ n).coeff m =
      algebraMap ℚ R (((n - 1).factorial : ℚ) / ((m - 1).factorial : ℚ)) *
        coeff (n - m) ((↑v⁻¹ : R⟦X⟧) ^ n) := by
  have hlag := lagrange_inversion_coeff hφ (constantCoeff_substInvOfIsUnit φ hδ.2)
    (subst_substInvOfIsUnit_right φ hδ.1 hδ.2) hm hmn
  simp only [nsmul_eq_mul] at hlag
  obtain ⟨m', rfl⟩ := Nat.exists_eq_add_of_le' hm
  obtain ⟨n', rfl⟩ := Nat.exists_eq_add_of_le' (hm.trans hmn)
  rw [coeff_shefferSeq, ite_eq_left hmn, invOfUnit_eq_of_mul_eq_one h1 (mul_one 1),
    subst_one, one_mul,
    show ((n' + 1).factorial : ℚ) / ((m' + 1).factorial : ℚ) =
      (n'.factorial : ℚ) / (m'.factorial : ℚ) / ((m' + 1 : ℕ) : ℚ) * ((n' + 1 : ℕ) : ℚ) by
    rw [Nat.factorial_succ m', Nat.factorial_succ n']; push_cast; field_simp]
  simp only [Nat.add_sub_cancel] at hlag ⊢
  rw [map_mul, map_natCast, mul_assoc, hlag, ← mul_assoc, ← map_natCast (algebraMap ℚ R) (m' + 1),
    ← map_mul, div_mul_cancel₀ _ (by positivity)]

/-- **Sheffer transfer formula**: for `p ~ (1, f)` and `q ~ (1, g)` with `f = X * u_f`,
`g = X * u_g`, for `n ≥ 1`, `q n = X * umbralOp R ((u_f * u_g⁻¹)^n) ((p n).divX)`. -/
theorem shefferSeq_transfer {R : Type*} [CommRing R] [Algebra ℚ R] {f g : R⟦X⟧}
    {p q : ℕ → R[X]} (hp : IsShefferSeq 1 f p) (hq : IsShefferSeq 1 g q)
    {u_f u_g : R⟦X⟧ˣ} (hf : f = (X : R⟦X⟧) * (u_f : R⟦X⟧))
    (hg : g = (X : R⟦X⟧) * (u_g : R⟦X⟧)) {n : ℕ} (hn : 1 ≤ n) :
    q n = Polynomial.X * umbralOp R (((u_f : R⟦X⟧) * (↑u_g⁻¹ : R⟦X⟧)) ^ n) ((p n).divX) := by
  let W : R⟦X⟧ := ((u_f : R⟦X⟧) * (↑u_g⁻¹ : R⟦X⟧)) ^ n
  let pn := shefferSeq 1 f hp.1 hp.2.1 n
  rw [hp.eq_shefferSeq, hq.eq_shefferSeq]; ext (_ | r)
  · -- Step 1: Constant terms vanish since `n ≥ 1`.
    rw [coeff_shefferSeq, ite_eq_left (Nat.zero_le n), pow_zero, mul_one,
      invOfUnit_eq_of_mul_eq_one hq.1 (mul_one 1), subst_one,
      coeff_one, ite_eq_right (by omega), mul_zero, Polynomial.coeff_X_mul_zero]
  · -- Step 2: Compare coefficients of `X ^ (r + 1)` via Lagrange inversion and convolution.
    rw [Polynomial.coeff_X_mul]
    have hdeg_divX : pn.divX.natDegree < n := (Polynomial.natDegree_le_iff_coeff_eq_zero.mpr
      fun m hm ↦ by rw [Polynomial.coeff_divX, coeff_shefferSeq, ite_eq_right (by omega)]).trans_lt
      (by omega : n - 1 < n)
    by_cases hrn : r + 1 ≤ n
    · rw [coeff_shefferSeq_one hg hq.1 hq.2.1 (by omega) hrn,
        umbralOp_eq_sum_of_natDegree_lt W _ hdeg_divX, Polynomial.finsetSum_coeff]
      simp_rw [AddMonoidAlgebra.coeff_smul_apply, smul_eq_mul, Polynomial.coeff_iterate_derivative,
        Polynomial.coeff_divX, nsmul_eq_mul]
      have hrange : ∑ j ∈ range n, coeff j W * ((r + j).descFactorial j * pn.coeff (r + j + 1)) =
          ∑ j ∈ range (n - (r + 1) + 1),
            coeff j W * ((r + j).descFactorial j * pn.coeff (r + j + 1)) :=
        (sum_subset (range_mono (by omega)) fun j _ hjn ↦ by
          rw [mem_range] at hjn; simp [pn, show ¬r + j + 1 ≤ n by omega]).symm
      have hterm : ∀ j ∈ range (n - (r + 1) + 1),
            coeff j W * ((r + j).descFactorial j * pn.coeff (r + j + 1)) =
            algebraMap ℚ R (((n - 1).factorial : ℚ) / (r.factorial : ℚ)) *
              (coeff j W * coeff (n - (r + 1) - j) ((↑u_f⁻¹ : R⟦X⟧) ^ n)) := fun j hj ↦ by
        rw [coeff_shefferSeq_one hf hp.1 hp.2.1 (by omega) (by have := mem_range.mp hj; omega)]
        have hr_eq : algebraMap ℚ R (((n - 1).factorial : ℚ) / ((r + j).factorial : ℚ)) *
            ((r + j).descFactorial j : R) =
            algebraMap ℚ R (((n - 1).factorial : ℚ) / (r.factorial : ℚ)) := by
          have hfac : (r.factorial : ℚ) * (r + j).descFactorial j = (r + j).factorial := by
            exact_mod_cast Nat.add_sub_cancel r j ▸
              Nat.factorial_mul_descFactorial (Nat.le_add_left j r)
          have hq : ((n - 1).factorial : ℚ) / (r + j).factorial * (r + j).descFactorial j =
              (n - 1).factorial / r.factorial := by field_simp; rw [mul_comm, hfac]
          simpa only [map_mul, map_natCast] using congrArg (algebraMap ℚ R) hq
        rw [Nat.add_sub_cancel, show n - (r + j + 1) = n - (r + 1) - j by omega, ← hr_eq]; ring
      have hW : W * (↑u_f⁻¹ : R⟦X⟧) ^ n = (↑u_g⁻¹ : R⟦X⟧) ^ n := by
        simp only [W, mul_pow]; rw [mul_right_comm, ← mul_pow, Units.mul_inv, one_pow, one_mul]
      rw [hrange, sum_congr rfl hterm, ← mul_sum, Nat.add_sub_cancel]; symm
      rw [← hW, coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    · rw [coeff_shefferSeq, ite_eq_right hrn]
      exact (Polynomial.coeff_eq_zero_of_natDegree_lt
        ((umbralOpFun_natDegree_le W _).trans_lt (hdeg_divX.trans_le (by omega)))).symm

/-- **Connection constants formula**: for `s ~ (g, f)` and `r ~ (h, l)` with `g * gInv = 1`,
`constantCoeff fInv = 0`, and `f.subst fInv = X`, expresses `s n` in terms of `r k`. -/
theorem IsShefferSeq.connection_eq_sum {R : Type*} [CommRing R] [Algebra ℚ R]
    {g f h l gInv fInv : R⟦X⟧} {s r : ℕ → R[X]}
    (hs : IsShefferSeq g f s) (hr : IsShefferSeq h l r)
    (hgInv : g * gInv = 1) (hfInv0 : constantCoeff fInv = 0) (hfInv : f.subst fInv = X)
    (n : ℕ) : s n = ∑ k ∈ range (n + 1),
      (algebraMap ℚ R ((n.factorial : ℚ) / (k.factorial : ℚ)) *
        coeff n ((gInv * h * l ^ k).subst fInv)) • r k := by
  have hexp := hr.eq_sum_umbralEval (s n); rw [hs.2.2.1 n] at hexp
  refine hexp.trans (sum_congr rfl fun k _ ↦ ?_); congr 1
  rw [hs.eq_shefferSeq, umbralEval_shefferSeq hs.1 hs.2.1, invOfUnit_eq_of_mul_eq_one hs.1 hgInv,
    ← eq_substInvOfIsUnit_of_subst_eq_X f hs.2.1.1 hs.2.1.2 (.of_constantCoeff_zero' hfInv0) hfInv,
    mul_assoc gInv h (l ^ k), ← mul_assoc (algebraMap ℚ R _),
    ← map_natCast (algebraMap ℚ R) n.factorial, ← map_mul, one_div, inv_mul_eq_div]

/-- Coefficient formula for `(divX (exp R - 1)) ^ s` via Stirling numbers of the second kind. -/
theorem coeff_divX_exp_sub_one_pow {R : Type*} [CommRing R] [Algebra ℚ R] (s l : ℕ) :
    coeff l ((divX (exp R - 1)) ^ s) = algebraMap ℚ R
      ((s.factorial : ℚ) * (Nat.stirlingSecond (l + s) s : ℚ) / ((l + s).factorial : ℚ)) := by
  have h1 := congrArg (coeff (l + s)) (pow_eq_X_pow_mul_divX_pow (f := exp R - 1) (by simp) s)
  rw [coeff_X_pow_mul', ite_eq_left (Nat.le_add_left s l), Nat.add_sub_cancel,
    exp_sub_one_pow_eq_factorial_smul_stirlingSecondPow, coeff_smul, smul_eq_mul,
    coeff_stirlingSecondPow] at h1
  rw [← h1, ← map_natCast (algebraMap ℚ R) s.factorial, ← map_mul, mul_div_assoc']

private lemma eq_zero_of_one_add_X_mul_derivative_eq_C_mul {R : Type*} [CommRing R] [Algebra ℚ R]
    {H : R⟦X⟧} {y : R} (hd : (1 + X) * d⁄dX H = C y * H) (hc : constantCoeff H = 0) :
    H = 0 := by
  ext n; rw [map_zero]; induction n with
  | zero => simpa [coeff_zero_eq_constantCoeff_apply] using hc
  | succ n ih =>
    have hcoeff := congrArg (coeff n) hd
    rw [add_mul, one_mul, map_add, coeff_C_mul, ih, mul_zero,
      show coeff n (X * d⁄dX H) = 0 by cases n <;> simp [coeff_derivative, ih],
      add_zero, coeff_derivative] at hcoeff
    exact eq_zero_of_natCast_succ_mul_eq_zero (n := n) (by simpa [mul_comm] using hcoeff)

private lemma subst_exp_C_mul_log_eq_descPochhammer {R : Type*} [CommRing R] [Algebra ℚ R]
    (y : R) :
    (exp R).subst (C y * log R) =
      mk fun k ↦ algebraMap ℚ R (1 / (k.factorial : ℚ)) * (descPochhammer R k).eval y := by
  let F : R⟦X⟧ := (exp R).subst (C y * log R)
  let G : R⟦X⟧ := mk fun k ↦ algebraMap ℚ R (1 / (k.factorial : ℚ)) * (descPochhammer R k).eval y
  have hF_deriv : (1 + X) * d⁄dX F = C y * F := by
    dsimp [F]; rw [derivative_subst HasSubst.log.mul_right, derivative_exp, Derivation.leibniz,
      derivative_C, smul_zero, add_zero, smul_eq_mul]
    calc (1 + X) * ((exp R).subst (C y * log R) * (C y * d⁄dX (log R)))
        = C y * (exp R).subst (C y * log R) * (d⁄dX (log R) * (1 + X)) := by ring
      _ = C y * (exp R).subst (C y * log R) := by rw [derivative_log_mul_one_add_X, mul_one]
  have hG_deriv : (1 + X) * d⁄dX G = C y * G := by
    ext (_ | m)
    · rw [add_mul, one_mul, map_add, coeff_zero_X_mul, add_zero, coeff_derivative, coeff_C_mul]
      simp [G]
    · rw [add_mul, one_mul, map_add, coeff_succ_X_mul, coeff_derivative, coeff_derivative,
        coeff_C_mul]
      simp only [G, coeff_mk]; nth_rw 1 [descPochhammer_succ_eval]
      have hrat := congrArg (algebraMap ℚ R) (by
        rw [Nat.factorial_succ (m + 1)]; push_cast; field_simp :
        (1 : ℚ) / (m + 1 + 1).factorial * ((m + 1 + 1 : ℕ) : ℚ) = 1 / (m + 1).factorial)
      simp only [map_mul, Nat.cast_add, Nat.cast_one] at hrat; push_cast at hrat ⊢
      rw [← hrat]; ring
  have hdiff_c : constantCoeff (F - G) = 0 := by
    rw [map_sub, constantCoeff_eq, constantCoeff_subst_of_constantCoeff_zero
      (by simp [← constantCoeff_eq]), constantCoeff_exp, map_one,
      ← coeff_zero_eq_constantCoeff_apply]; simp [G]
  exact sub_eq_zero.mp (eq_zero_of_one_add_X_mul_derivative_eq_C_mul
    (by rw [map_sub, mul_sub, hF_deriv, hG_deriv, mul_sub]) hdiff_c)

/-- `descPochhammer R` is the Sheffer sequence for `(1, exp R - 1)`. -/
theorem isShefferSeq_descPochhammer {R : Type*} [CommRing R] [Algebra ℚ R] [Nontrivial R] :
    IsShefferSeq 1 (exp R - 1) (descPochhammer R) := by
  have hfInv : (exp R - 1).subst (log R) = X := by
    rw [subst_sub HasSubst.log, subst_exp_log R, subst_one, add_sub_cancel_left]
  refine (isShefferSeq_iff_generating (mul_one 1) constantCoeff_log hfInv
    (descPochhammer R)).mpr fun y ↦ ?_
  rw [subst_one, one_mul, subst_exp_C_mul_log_eq_descPochhammer]

/-- `ascPochhammer R` is the Sheffer sequence for `(1, 1 - evalNegHom (exp R))`. -/
theorem isShefferSeq_ascPochhammer {R : Type*} [CommRing R] [Algebra ℚ R] [Nontrivial R] :
    IsShefferSeq 1 (1 - evalNegHom (exp R)) (ascPochhammer R) := by
  let fInv : R⟦X⟧ := -((log R).subst (-X))
  have hnegX0 : MvPowerSeries.constantCoeff (-X : R⟦X⟧) = 0 := by simp [← constantCoeff_eq]
  have hfInv0 : constantCoeff fInv = 0 := by
    rw [map_neg, constantCoeff_eq, constantCoeff_subst_of_constantCoeff_zero hnegX0,
      constantCoeff_log, map_zero, neg_zero]
  have hnegX : HasSubst (-X : R⟦X⟧) := .of_constantCoeff_zero' hnegX0
  have hsub_fInv : HasSubst fInv := .of_constantCoeff_zero' hfInv0
  have hfInv : (1 - evalNegHom (exp R)).subst fInv = X := by
    change (1 - rescale (-1 : R) (exp R)).subst fInv = X
    rw [rescale_eq_subst, neg_one_smul, subst_sub hsub_fInv, subst_one,
      subst_comp_subst_apply hnegX hsub_fInv, ← coe_substAlgHom hsub_fInv, map_neg,
      coe_substAlgHom hsub_fInv, subst_X hsub_fInv,
      show -fInv = (log R).subst (-X) from neg_neg _,
      ← subst_comp_subst_apply HasSubst.log hnegX, subst_exp_log R, subst_add hnegX,
      subst_one, subst_X hnegX]; ring
  refine (isShefferSeq_iff_generating (mul_one 1) hfInv0 hfInv (ascPochhammer R)).mpr fun y ↦ ?_
  rw [subst_one, one_mul, show C y * fInv = (C (-y) * log R).subst (-X) by
      dsimp [fInv]; rw [subst_mul hnegX, subst_C, map_neg, neg_mul, mul_neg]; rfl,
    ← subst_comp_subst_apply HasSubst.log.mul_right hnegX,
    subst_exp_C_mul_log_eq_descPochhammer (-y), ← neg_one_smul R X, ← rescale_eq_subst]
  ext k; have h := ascPochhammer_eval_neg_eq_descPochhammer R (-y) k
  rw [coeff_rescale, coeff_mk, coeff_mk]; rw [neg_neg] at h; rw [h]; ring
end TransferAndPochhammer

/-! ### Non-vacuity and separation witnesses -/

section NonVacuity

/-- Pincherle non-commutativity witness on `ℚ[X]` for `umbralOp ℚ (exp ℚ)`. -/
private theorem exists_umbral_noncomm_witness : ∃ p : ℚ[X],
      umbralOp ℚ (exp ℚ) (Polynomial.X * p) ≠ Polynomial.X * umbralOp ℚ (exp ℚ) p ∧
        umbralOp ℚ (exp ℚ) (Polynomial.X * p) - Polynomial.X * umbralOp ℚ (exp ℚ) p =
          umbralOp ℚ (d⁄dX (exp ℚ)) p := by
  refine ⟨Polynomial.X, fun heq ↦ ?_, (umbralOp_derivative (exp ℚ) Polynomial.X).symm⟩
  have h0 := congrArg (Polynomial.eval 0) heq; rw [umbralOp_exp, umbralOp_exp] at h0; simp at h0

/-- Joint non-vacuity and separation witness for Sheffer sequences over `ℚ × ℚ` and `ℚ`,
separating `(X ^ ·)`, `descPochhammer ℚ`, and `ascPochhammer ℚ` at degree `2`. -/
private theorem exists_sheffer_separation_witness :
    (∃ a b : ℚ × ℚ, a ≠ 0 ∧ b ≠ 0 ∧ a * b = 0) ∧
      IsShefferSeq (1 : (ℚ × ℚ)⟦X⟧) (exp (ℚ × ℚ) - 1) (descPochhammer (ℚ × ℚ)) ∧
      IsShefferSeq (1 : ℚ⟦X⟧) X (fun n ↦ (Polynomial.X : ℚ[X]) ^ n) ∧
      IsShefferSeq (1 : ℚ⟦X⟧) (exp ℚ - 1) (descPochhammer ℚ) ∧
      IsShefferSeq (1 : ℚ⟦X⟧) (1 - evalNegHom (exp ℚ)) (ascPochhammer ℚ) ∧
      ((Polynomial.X : ℚ[X]) ^ 2 ≠ descPochhammer ℚ 2 ∧
        (Polynomial.X : ℚ[X]) ^ 2 ≠ ascPochhammer ℚ 2 ∧
        descPochhammer ℚ 2 ≠ ascPochhammer ℚ 2) ∧
      ¬ IsInvertibleSeries (X : ℚ⟦X⟧) ∧
      ¬ IsDeltaSeries (1 : ℚ⟦X⟧) ∧
      ¬ IsDeltaSeries ((X : ℚ⟦X⟧) ^ 2) := by
  have happ : appellSeq (1 : ℚ⟦X⟧) = fun n ↦ (Polynomial.X : ℚ[X]) ^ n := by
    ext n j; by_cases hjn : j = n <;> by_cases hle : j ≤ n <;>
      simp [hjn, hle, coeff_one, show j ≤ n → j ≠ n → n - j ≠ 0 by omega]
  refine ⟨⟨(1, 0), (0, 1), by simp⟩, isShefferSeq_descPochhammer,
    by simpa [happ] using isShefferSeq_appellSeq (g := (1 : ℚ⟦X⟧)) (gInv := 1) (mul_one 1),
    isShefferSeq_descPochhammer, isShefferSeq_ascPochhammer,
    ⟨fun h ↦ by simpa [descPochhammer_succ_right] using congrArg (Polynomial.eval 1) h,
     fun h ↦ by simpa [ascPochhammer_succ_right] using congrArg (Polynomial.eval 1) h,
     fun h ↦ by
       have h1 := congrArg (Polynomial.eval (1 : ℚ)) h
       norm_num [descPochhammer_succ_right, ascPochhammer_succ_right] at h1⟩,
    ?_, ?_, ?_⟩ <;> simp [IsInvertibleSeries, IsDeltaSeries, coeff_X_pow]

end NonVacuity

end Umbral

end PaperLib.PowerSeries
