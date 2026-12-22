module

public import PaperLib.Combinatorics.Enumerative.FelPolynomial.Identities
public import PaperLib.NumberTheory.BernoulliPolynomial.DilcherConvolution

import Mathlib.Algebra.Polynomial.AlgebraMap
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

/-!
# Nörlund–Bernoulli Polynomials of Higher Order

This module develops the algebraic and formal power-series theory of Nörlund's generalized
Bernoulli polynomials $B_n^{(m)}(s, \mathbf{d})$ of higher order with parameters
$\mathbf{d} = (d_i)_{i \in \iota}$ over arbitrary commutative $\mathbb{Q}$-algebras $R$:

* **Exponential generating series (`PaperLib.PowerSeries.norlundBernoulliSeries`)**:
  $G(s, \mathbf{d}; X) = \exp(s X) \prod_{i \in \iota} \mathcal{B}(d_i X)$ in
  $R\llbracket X \rrbracket$, satisfying
  $G(s, \mathbf{d}; X) \prod_{i \in \iota} (e^{d_i X} - 1) =
  (\prod_{i \in \iota} d_i) X^{|\iota|} e^{s X}$, scale equivariance, index permutation
  invariance, concatenation factorization, parameter-block sign reversal, reflection symmetry,
  and Nörlund's multiplication identity.
* **Nörlund–Bernoulli polynomials (`PaperLib.Polynomial.weightedNorlundBernoulli`)**:
  the polynomial $B_n^{(m)}(X, \mathbf{d}) \in R[X]$ of degree $n$ with generating series
  $\sum_{n \ge 0} B_n^{(m)}(s, \mathbf{d}) \frac{X^n}{n!} = G(s, \mathbf{d}; X)$, bridging to
  classical `Polynomial.bernoulli` when $|\iota| = 1$ with $d_0 = 1$ and to
  `PaperLib.FelPolynomial.bernoulliUmbraWave` at $s = \sum_i d_i$.
* **Fundamental structural identities**:
  Appell binomial addition $B_n^{(m)}(x + y, \mathbf{d}) =
  \sum_{k=0}^n \binom{n}{k} B_k^{(m)}(x, \mathbf{d}) y^{n-k}$, formal differentiation,
  umbral concatenation and single-step recursion, parameter-block reversal, reflection symmetry
  $B_n^{(|\iota|)}(\sum_i d_i - s, \mathbf{d}) = (-1)^n B_n^{(|\iota|)}(s, \mathbf{d})$, and
  Nörlund's multiplication theorem (both denominator-free and $m_i$-divided forms).

## Main declarations

* `PaperLib.PowerSeries.norlundBernoulliSeries`: the formal exponential generating series
  $\exp(s X) \prod_{i \in \iota} \mathcal{B}(d_i X) \in R\llbracket X \rrbracket$.
* `PaperLib.PowerSeries.norlundBernoulliSeries_mul_prod_exp_sub_one`: the defining generating
  relation
  $G(s, \mathbf{d}; X) \prod_{i \in \iota} (e^{d_i X} - 1) =
  (\prod_{i \in \iota} d_i) X^{|\iota|} e^{s X}$.
* `PaperLib.PowerSeries.norlundBernoulliSeries_sumElim_neg`,
  `PaperLib.PowerSeries.norlundBernoulliSeries_sum_sub`,
  `PaperLib.PowerSeries.norlundBernoulliSeries_neg`,
  `PaperLib.PowerSeries.norlundBernoulliSeries_add_sub`: parameter-block sign reversal,
  reflection symmetry, simultaneous negation, and shift-difference for `norlundBernoulliSeries`.
* `PaperLib.Polynomial.weightedNorlundBernoulli`: the higher-order Nörlund–Bernoulli polynomial
  $B_n^{(|\iota|)}(X, \mathbf{d}) \in R[X]$.
* `PaperLib.Polynomial.eval_weightedNorlundBernoulli`,
  `PaperLib.PowerSeries.coeff_norlundBernoulliSeries`:
  bidirectional bridge between polynomial evaluation and generating-series coefficients.
* `PaperLib.Polynomial.weightedNorlundBernoulli_comp_X_add_C`,
  `PaperLib.Polynomial.eval_weightedNorlundBernoulli_add`: Appell addition formula.
* `PaperLib.Polynomial.eval_weightedNorlundBernoulli_sum_elim_add`,
  `PaperLib.Polynomial.eval_weightedNorlundBernoulli_split_pred`,
  `PaperLib.Polynomial.eval_weightedNorlundBernoulli_option_elim`,
  `PaperLib.Polynomial.eval_weightedNorlundBernoulli_succ_add_sub`: concatenation and recursive
  expansion formulas.
* `PaperLib.Polynomial.eval_weightedNorlundBernoulli_sumElim_neg`,
  `PaperLib.Polynomial.eval_weightedNorlundBernoulli_sum_sub`,
  `PaperLib.Polynomial.eval_weightedNorlundBernoulli_neg`: parameter-block sign reversal,
  reflection law, and simultaneous negation for `weightedNorlundBernoulli`.
* `PaperLib.Polynomial.sum_eval_weightedNorlundBernoulli_add_mul`,
  `PaperLib.Polynomial.sum_eval_weightedNorlundBernoulli_add_ratInv`,
  `PaperLib.Polynomial.sum_eval_weightedNorlundBernoulli_add_div`: Nörlund's multiplication
  theorem.

## References

* Boris Y. Rubinstein, *On the Sylvester waves in partition function*, arXiv:2512.20398 (2025)
  (source licensed under CC BY 4.0).
-/

public section

open scoped Nat PowerSeries

section GeneratingSeries

open PowerSeries

namespace PaperLib.PowerSeries

private lemma rescale_neg_one_bernoulliPowerSeries (R : Type*) [CommRing R] [Algebra ℚ R] :
    rescale (-1 : R) (bernoulliPowerSeries R) = exp R * bernoulliPowerSeries R := by
  let G := bernoulliPowerSeries R
  let E := exp R
  have hres := congrArg (rescale (-1 : R)) (bernoulliPowerSeries_mul_exp_sub_one R)
  rw [map_mul, map_sub, map_one, rescale_X, map_neg, map_one] at hres
  have hexp_inv : E * rescale (-1 : R) E = 1 := by
    have h1 := exp_mul_exp_eq_exp_add (A := R) (1 : R) (-1 : R)
    simpa [rescale_one, rescale_zero] using h1
  have hmul : rescale (-1 : R) G * (E - 1) = X * E := by
    linear_combination -E * hres + rescale (-1 : R) G * hexp_inv
  change rescale (-1 : R) G = E * G
  rw [← X_mul_inj]
  linear_combination G * hmul - rescale (-1 : R) G * bernoulliPowerSeries_mul_exp_sub_one R

variable {ι R : Type*} [Fintype ι] [CommRing R] [Algebra ℚ R]

/-- The **Nörlund–Bernoulli formal exponential generating series**
$\exp(s X) \prod_{i \in \iota} \mathcal{B}(d_i X) \in R\llbracket X \rrbracket$ for parameters
`d : ι → R` and argument `s : R` over a commutative $\mathbb{Q}$-algebra `R`. -/
noncomputable def norlundBernoulliSeries (s : R) (d : ι → R) : R⟦X⟧ :=
  rescale s (exp R) * ∏ i, rescale (d i) (bernoulliPowerSeries R)

/-- Definitional expansion of `PaperLib.PowerSeries.norlundBernoulliSeries`. -/
theorem norlundBernoulliSeries_def (s : R) (d : ι → R) :
    norlundBernoulliSeries s d =
      rescale s (exp R) * ∏ i, rescale (d i) (bernoulliPowerSeries R) := by
  rw [norlundBernoulliSeries]

private theorem constantCoeff_bernoulliPowerSeries_eq_one :
    constantCoeff (bernoulliPowerSeries R) = 1 := by
  rw [← coeff_zero_eq_constantCoeff_apply, bernoulliPowerSeries, coeff_mk]
  simp

@[simp, grind =]
theorem constantCoeff_norlundBernoulliSeries (s : R) (d : ι → R) :
    constantCoeff (norlundBernoulliSeries s d) = 1 := by
  rw [norlundBernoulliSeries_def, map_mul, constantCoeff_rescale, constantCoeff_exp, one_mul,
    map_prod]
  exact Finset.prod_eq_one fun i _ ↦ by
    rw [constantCoeff_rescale, constantCoeff_bernoulliPowerSeries_eq_one]

@[simp]
theorem map_norlundBernoulliSeries {S : Type*} [CommRing S] [Algebra ℚ S] (f : R →+* S)
    (s : R) (d : ι → R) :
    map f (norlundBernoulliSeries s d) = norlundBernoulliSeries (f s) (f ∘ d) := by
  rw [norlundBernoulliSeries_def, norlundBernoulliSeries_def, map_mul, map_prod,
    ← rescale_map, map_exp]
  congr 1
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  rw [← rescale_map]
  congr 1
  ext n
  simp [bernoulliPowerSeries, RingHom.map_rat_algebraMap]

/-- For an empty parameter family, `norlundBernoulliSeries` reduces to `exp (s X)`. -/
theorem norlundBernoulliSeries_isEmpty [IsEmpty ι] (s : R) (d : ι → R) :
    norlundBernoulliSeries s d = rescale s (exp R) := by
  simp [norlundBernoulliSeries_def]

/-- Re-indexing the parameter family by an equivalence leaves `norlundBernoulliSeries`
invariant. -/
theorem norlundBernoulliSeries_comp_equiv {ι' : Type*} [Fintype ι'] (e : ι' ≃ ι)
    (s : R) (d : ι → R) :
    norlundBernoulliSeries s (d ∘ e) = norlundBernoulliSeries s d := by
  simp only [norlundBernoulliSeries_def, Function.comp_apply,
    Equiv.prod_comp e (fun i ↦ rescale (d i) (bernoulliPowerSeries R))]

/-- Scaling both `s` and `d` by `c : R` rescales the formal variable `X` by `c`. -/
theorem norlundBernoulliSeries_smul (c s : R) (d : ι → R) :
    norlundBernoulliSeries (c * s) (c • d) = rescale c (norlundBernoulliSeries s d) := by
  rw [norlundBernoulliSeries_def, norlundBernoulliSeries_def, map_mul, map_prod,
    mul_comm c s, rescale_mul, RingHom.comp_apply]
  congr 1
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  simp only [Pi.smul_apply, smul_eq_mul, mul_comm c (d i), rescale_mul, RingHom.comp_apply]

/-- Additive splitting of the shift variable in `norlundBernoulliSeries`:
$G(x + y, \mathbf{d}; X) = \exp(y X)\, G(x, \mathbf{d}; X)$. -/
theorem norlundBernoulliSeries_add (x y : R) (d : ι → R) :
    norlundBernoulliSeries (x + y) d = rescale y (exp R) * norlundBernoulliSeries x d := by
  rw [norlundBernoulliSeries_def, norlundBernoulliSeries_def, ← exp_mul_exp_eq_exp_add]
  ring

/-- Concatenation factorization of `norlundBernoulliSeries` across `Sum.elim`. -/
theorem norlundBernoulliSeries_sum_elim {ι₁ ι₂ : Type*} [Fintype ι₁] [Fintype ι₂]
    (x y : R) (d₁ : ι₁ → R) (d₂ : ι₂ → R) :
    norlundBernoulliSeries (x + y) (Sum.elim d₁ d₂) =
      norlundBernoulliSeries x d₁ * norlundBernoulliSeries y d₂ := by
  rw [norlundBernoulliSeries_def, norlundBernoulliSeries_def, norlundBernoulliSeries_def,
    ← exp_mul_exp_eq_exp_add, Fintype.prod_sum_type]
  simp only [Sum.elim_inl, Sum.elim_inr]
  ring

/-- For a single parameter equal to `1`, `norlundBernoulliSeries` reduces to `bernoulliPoly`. -/
theorem norlundBernoulliSeries_finOne_one (s : R) :
    norlundBernoulliSeries s (fun _ : Fin 1 ↦ (1 : R)) = bernoulliPoly s := by
  rw [norlundBernoulliSeries_def, Fin.prod_univ_one, rescale_one, RingHom.id_apply,
    bernoulliPoly_eq_mul_exp, mul_comm]

/-- Specialization at $s = \sum_i d_i$ coincides with `PaperLib.PowerSeries.sylvesterWaveSeries d`.
-/
theorem norlundBernoulliSeries_sum_eq_sylvesterWaveSeries (d : ι → R) :
    norlundBernoulliSeries (∑ i, d i) d = PaperLib.PowerSeries.sylvesterWaveSeries d := by
  rw [norlundBernoulliSeries_def, PaperLib.PowerSeries.sylvesterWaveSeries_def]

/-- Product of `norlundBernoulliSeries` with the divided exponential factors recovers `exp (s X)`.
-/
theorem norlundBernoulliSeries_mul_prod_rescale_dividedExp (s : R) (d : ι → R) :
    norlundBernoulliSeries s d * ∏ i, rescale (d i) (PaperLib.PowerSeries.dividedExp R) =
      rescale s (exp R) := by
  rw [norlundBernoulliSeries_def, mul_assoc, ← Finset.prod_mul_distrib]
  have hprod : (∏ i : ι, rescale (d i) (bernoulliPowerSeries R) *
      rescale (d i) (PaperLib.PowerSeries.dividedExp R)) = 1 := by
    refine Finset.prod_eq_one fun i _ ↦ ?_
    rw [← map_mul, PaperLib.PowerSeries.bernoulliPowerSeries_mul_dividedExp, map_one]
  rw [hprod, mul_one]

/-- **Nörlund generating-function identity**:
`norlundBernoulliSeries s d * ∏ i, (exp (d_i X) - 1) = (∏ i, d_i) * X ^ |ι| * exp (s X)`. -/
theorem norlundBernoulliSeries_mul_prod_exp_sub_one (s : R) (d : ι → R) :
    norlundBernoulliSeries s d * ∏ i, (rescale (d i) (exp R) - 1) =
      C (∏ i, d i) * X ^ Fintype.card ι * rescale s (exp R) := by
  have hfac : (∏ i : ι, (rescale (d i) (exp R) - 1)) =
      (C (∏ i, d i) * X ^ Fintype.card ι) *
        ∏ i, rescale (d i) (PaperLib.PowerSeries.dividedExp R) := by
    have hpref : C (∏ i, d i) * X ^ Fintype.card ι = ∏ i : ι, (C (d i) * X) := by
      rw [Finset.prod_mul_distrib, map_prod, Finset.prod_const, Finset.card_univ]
    rw [hpref, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    rw [← rescale_X (d i), ← map_mul, PaperLib.PowerSeries.X_mul_dividedExp_eq_exp_sub_one,
      map_sub, map_one]
  calc
    norlundBernoulliSeries s d * ∏ i, (rescale (d i) (exp R) - 1) =
        (C (∏ i, d i) * X ^ Fintype.card ι) *
          (norlundBernoulliSeries s d *
            ∏ i, rescale (d i) (PaperLib.PowerSeries.dividedExp R)) := by
      rw [hfac]; ring
    _ = C (∏ i, d i) * X ^ Fintype.card ι * rescale s (exp R) := by
      rw [norlundBernoulliSeries_mul_prod_rescale_dividedExp]

/-- Uniqueness of the generating series satisfying the Nörlund functional equation over a domain
when all parameters `d i` are nonzero. -/
theorem eq_norlundBernoulliSeries_of_mul_prod_exp_sub_one [IsDomain R] {s : R} {d : ι → R}
    (hd : ∀ i, d i ≠ 0) {G : R⟦X⟧}
    (hG : G * ∏ i, (rescale (d i) (exp R) - 1) =
      C (∏ i, d i) * X ^ Fintype.card ι * rescale s (exp R)) :
    G = norlundBernoulliSeries s d := by
  have hsub : (G - norlundBernoulliSeries s d) * ∏ i, (rescale (d i) (exp R) - 1) = 0 := by
    rw [sub_mul, hG, norlundBernoulliSeries_mul_prod_exp_sub_one, sub_self]
  have hprod_ne : (∏ i : ι, (rescale (d i) (exp R) - 1)) ≠ 0 := by
    rw [Finset.prod_ne_zero_iff]
    intro i _ h0
    have hc1 := congrArg (coeff 1) h0
    simp only [map_sub, coeff_rescale, coeff_exp, coeff_one, map_zero] at hc1
    exact hd i (by simpa using hc1)
  exact sub_eq_zero.mp ((mul_eq_zero.mp hsub).resolve_right hprod_ne)

private theorem geom_sum_rescale_exp_mul_sub_one (S : Type*) [CommRing S] [Algebra ℚ S]
    (m : ℕ) (a : S) :
    (∑ r ∈ Finset.range m, rescale ((r : S) * a) (exp S)) * (rescale a (exp S) - 1) =
      rescale ((m : S) * a) (exp S) - 1 := by
  induction m with
  | zero => simp [rescale_zero]
  | succ m ih =>
    rw [Finset.sum_range_succ, add_mul, ih]
    have hm : rescale ((m : S) * a) (exp S) * rescale a (exp S) =
        rescale (((m + 1 : ℕ) : S) * a) (exp S) := by
      rw [exp_mul_exp_eq_exp_add]
      rw [show (m : S) * a + a = ((m + 1 : ℕ) : S) * a by push_cast; ring]
    rw [mul_sub_one, hm]
    ring

private theorem sum_rescale_exp_mul_bernoulli_universal (m : ℕ) :
    (∑ r ∈ Finset.range m, rescale ((r : Polynomial ℚ) * Polynomial.X) (exp (Polynomial ℚ))) *
        rescale ((m : Polynomial ℚ) * Polynomial.X) (bernoulliPowerSeries (Polynomial ℚ)) =
      C (m : Polynomial ℚ) * rescale Polynomial.X (bernoulliPowerSeries (Polynomial ℚ)) := by
  let U : Polynomial ℚ := Polynomial.X
  have hU_ne : U ≠ 0 := Polynomial.X_ne_zero
  let R := Polynomial ℚ
  have h1 : rescale ((m : R) * U) (exp R) - 1 =
      C (m : R) * (C U * X) * rescale ((m : R) * U) (PaperLib.PowerSeries.dividedExp R) := by
    have hmU := congrArg (rescale ((m : R) * U))
      (PaperLib.PowerSeries.X_mul_dividedExp_eq_exp_sub_one R)
    rw [map_sub, map_one, map_mul, rescale_X, map_mul] at hmU
    linear_combination -hmU
  have h2 : rescale U (exp R) - 1 =
      (C U * X) * rescale U (PaperLib.PowerSeries.dividedExp R) := by
    rw [← rescale_X U, ← map_mul, PaperLib.PowerSeries.X_mul_dividedExp_eq_exp_sub_one,
      map_sub, map_one]
  have hinv_m :
      rescale ((m : R) * U) (PaperLib.PowerSeries.dividedExp R) *
        rescale ((m : R) * U) (bernoulliPowerSeries R) = 1 := by
    rw [← map_mul, mul_comm (PaperLib.PowerSeries.dividedExp R),
      PaperLib.PowerSeries.bernoulliPowerSeries_mul_dividedExp, map_one]
  have hinv_1 :
      rescale U (PaperLib.PowerSeries.dividedExp R) * rescale U (bernoulliPowerSeries R) = 1 := by
    rw [← map_mul, mul_comm (PaperLib.PowerSeries.dividedExp R),
      PaperLib.PowerSeries.bernoulliPowerSeries_mul_dividedExp, map_one]
  have hgeom := geom_sum_rescale_exp_mul_sub_one R m U
  have hmul : (∑ r ∈ Finset.range m, rescale ((r : R) * U) (exp R)) *
      rescale ((m : R) * U) (bernoulliPowerSeries R) * (C U * X) *
      rescale U (PaperLib.PowerSeries.dividedExp R) =
      C (m : R) * rescale U (bernoulliPowerSeries R) * (C U * X) *
      rescale U (PaperLib.PowerSeries.dividedExp R) := by
    calc
      (∑ r ∈ Finset.range m, rescale ((r : R) * U) (exp R)) *
          rescale ((m : R) * U) (bernoulliPowerSeries R) * (C U * X) *
          rescale U (PaperLib.PowerSeries.dividedExp R) =
          (∑ r ∈ Finset.range m, rescale ((r : R) * U) (exp R)) *
            ((C U * X) * rescale U (PaperLib.PowerSeries.dividedExp R)) *
            rescale ((m : R) * U) (bernoulliPowerSeries R) := by ring
      _ = (rescale ((m : R) * U) (exp R) - 1) *
            rescale ((m : R) * U) (bernoulliPowerSeries R) := by rw [← h2, hgeom]
      _ = C (m : R) * (C U * X) *
            (rescale ((m : R) * U) (PaperLib.PowerSeries.dividedExp R) *
              rescale ((m : R) * U) (bernoulliPowerSeries R)) := by rw [h1]; ring
      _ = C (m : R) * (C U * X) *
            (rescale U (PaperLib.PowerSeries.dividedExp R) *
              rescale U (bernoulliPowerSeries R)) := by
        rw [hinv_m, hinv_1]
      _ = C (m : R) * rescale U (bernoulliPowerSeries R) *
            (C U * X) * rescale U (PaperLib.PowerSeries.dividedExp R) := by ring
  have hunit : IsUnit (rescale U (PaperLib.PowerSeries.dividedExp R)) :=
    isUnit_iff_constantCoeff.mpr
      (by rw [constantCoeff_rescale, PaperLib.PowerSeries.constantCoeff_dividedExp]
          exact isUnit_one)
  have hstep := hunit.mul_left_inj.mp hmul
  have hCX : C U * X ≠ (0 : R⟦X⟧) := by
    intro h0
    have hc1 := congrArg (coeff 1) h0
    simp only [coeff_C_mul, coeff_X, map_zero] at hc1
    exact hU_ne (by simpa using hc1)
  have hstep' : ((∑ r ∈ Finset.range m, rescale ((r : R) * U) (exp R)) *
      rescale ((m : R) * U) (bernoulliPowerSeries R) -
      C (m : R) * rescale U (bernoulliPowerSeries R)) * (C U * X) = 0 := by
    rw [sub_mul, hstep, sub_self]
  exact sub_eq_zero.mp ((mul_eq_zero.mp hstep').resolve_right hCX)

/-- One-factor Nörlund multiplication identity in $R\llbracket X \rrbracket$ for arbitrary `m : ℕ`
and `a : R`. -/
theorem sum_rescale_exp_mul_bernoulli (m : ℕ) (a : R) :
    (∑ r ∈ Finset.range m, rescale ((r : R) * a) (exp R)) *
        rescale ((m : R) * a) (bernoulliPowerSeries R) =
      C (m : R) * rescale a (bernoulliPowerSeries R) := by
  let evalAlg : Polynomial ℚ →ₐ[ℚ] R := Polynomial.aeval a
  let evalHom : Polynomial ℚ →+* R := evalAlg.toRingHom
  have hmap := congrArg (map evalHom) (sum_rescale_exp_mul_bernoulli_universal m)
  rw [map_mul, map_sum, map_mul, map_C, ← rescale_map, ← rescale_map] at hmap
  have hB : map evalHom (bernoulliPowerSeries (Polynomial ℚ)) = bernoulliPowerSeries R := by
    ext n
    simp only [coeff_map, bernoulliPowerSeries, coeff_mk]
    change evalAlg (Polynomial.C (_root_.bernoulli n / (n ! : ℚ))) = _
    rw [← Polynomial.algebraMap_eq, evalAlg.commutes]
  have hX : evalHom Polynomial.X = a := by simp [evalHom, evalAlg]
  have hsum : (∑ x ∈ Finset.range m, map evalHom (rescale ((x : Polynomial ℚ) * Polynomial.X)
      (exp (Polynomial ℚ)))) = ∑ r ∈ Finset.range m, rescale ((r : R) * a) (exp R) := by
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [← rescale_map, map_exp, map_mul, map_natCast, hX]
  rw [hsum, map_mul, map_natCast, hX, hB] at hmap
  exact hmap

/-- **Generating-series form of Nörlund's multiplication theorem**: for any `s : R`, `d : ι → R`,
and `m : ι → ℕ`, summing `norlundBernoulliSeries (s + ∑ i, r i * d i) (fun i ↦ m i * d i)` over
`r : (i : ι) → Fin (m i)` equals `(∏ i, m i) * norlundBernoulliSeries s d`. -/
theorem sum_norlundBernoulliSeries_add_mul [DecidableEq ι] (s : R) (d : ι → R) (m : ι → ℕ) :
    ∑ r : (i : ι) → Fin (m i),
        norlundBernoulliSeries (s + ∑ i, (r i : R) * d i) (fun i ↦ (m i : R) * d i) =
      C (∏ i, (m i : R)) * norlundBernoulliSeries s d := by
  have hterm : ∀ r : (i : ι) → Fin (m i),
      norlundBernoulliSeries (s + ∑ i, (r i : R) * d i) (fun i ↦ (m i : R) * d i) =
        rescale s (exp R) * ∏ i, (rescale ((r i : R) * d i) (exp R) *
          rescale ((m i : R) * d i) (bernoulliPowerSeries R)) := fun r ↦ by
    rw [norlundBernoulliSeries_def, ← exp_mul_exp_eq_exp_add]
    have hexp_sum : rescale (∑ i : ι, (r i : R) * d i) (exp R) =
        ∏ i : ι, rescale ((r i : R) * d i) (exp R) := by
      induction (Finset.univ : Finset ι) using Finset.induction_on with
      | empty => simp [rescale_zero]
      | @insert a t ha ih =>
        rw [Finset.sum_insert ha, Finset.prod_insert ha, ← exp_mul_exp_eq_exp_add, ih]
    rw [hexp_sum, Finset.prod_mul_distrib, mul_assoc]
  simp_rw [hterm, ← Finset.mul_sum]
  have hpi : (∑ r : (i : ι) → Fin (m i), ∏ i : ι,
      rescale ((r i : R) * d i) (exp R) * rescale ((m i : R) * d i) (bernoulliPowerSeries R)) =
      ∏ i : ι, ∑ k : Fin (m i),
        rescale ((k : R) * d i) (exp R) * rescale ((m i : R) * d i) (bernoulliPowerSeries R) :=
    (Fintype.prod_sum (fun (i : ι) (k : Fin (m i)) ↦
      rescale ((k : R) * d i) (exp R) * rescale ((m i : R) * d i) (bernoulliPowerSeries R))).symm
  rw [hpi]
  have hfac : ∀ i : ι, (∑ k : Fin (m i),
      rescale ((k : R) * d i) (exp R) * rescale ((m i : R) * d i) (bernoulliPowerSeries R)) =
      C (m i : R) * rescale (d i) (bernoulliPowerSeries R) := fun i ↦ by
    rw [← Finset.sum_mul,
      Fin.sum_univ_eq_sum_range (fun k ↦ rescale ((k : R) * d i) (exp R)) (m i),
      sum_rescale_exp_mul_bernoulli]
  rw [Finset.prod_congr rfl fun i _ ↦ hfac i, Finset.prod_mul_distrib, map_prod,
    norlundBernoulliSeries_def]
  ring

private lemma rescale_neg_bernoulliPowerSeries (d : R) :
    rescale (-d) (bernoulliPowerSeries R) =
      rescale d (exp R) * rescale d (bernoulliPowerSeries R) := by
  rw [show -d = (-1 : R) * d by ring, ← rescale_rescale, rescale_neg_one_bernoulliPowerSeries,
    map_mul]

omit [Fintype ι] in
private lemma prod_rescale_exp (s : Finset ι) (d : ι → R) :
    ∏ i ∈ s, rescale (d i) (exp R) = rescale (∑ i ∈ s, d i) (exp R) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [rescale_zero]
  | @insert a t ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha, ih, exp_mul_exp_eq_exp_add]

/-- Reversing the sign of the second parameter block in `norlundBernoulliSeries` shifts
the evaluation variable by the sum of the reversed parameters. -/
theorem norlundBernoulliSeries_sumElim_neg {ι₁ ι₂ : Type*} [Fintype ι₁] [Fintype ι₂]
    (s : R) (d₁ : ι₁ → R) (d₂ : ι₂ → R) :
    norlundBernoulliSeries s (Sum.elim d₁ (-d₂)) =
      norlundBernoulliSeries (s + ∑ j, d₂ j) (Sum.elim d₁ d₂) := by
  rw [norlundBernoulliSeries_def, norlundBernoulliSeries_def, Fintype.prod_sum_type,
    Fintype.prod_sum_type]
  simp only [Sum.elim_inl, Sum.elim_inr, Pi.neg_apply, rescale_neg_bernoulliPowerSeries,
    Finset.prod_mul_distrib, prod_rescale_exp, ← exp_mul_exp_eq_exp_add]
  ring

/-- Reflection identity for `norlundBernoulliSeries`:
$G(\sum_i d_i - s, \mathbf{d}; X) = G(s, \mathbf{d}; -X)$. -/
theorem norlundBernoulliSeries_sum_sub (s : R) (d : ι → R) :
    norlundBernoulliSeries (∑ i, d i - s) d =
      rescale (-1 : R) (norlundBernoulliSeries s d) := by
  rw [norlundBernoulliSeries_def, norlundBernoulliSeries_def, map_mul, map_prod]
  have h1 : rescale (-1 : R) (rescale s (exp R)) = rescale (-s) (exp R) := by
    rw [rescale_rescale, mul_neg_one]
  have h2 : (∏ i : ι, rescale (-1 : R) (rescale (d i) (bernoulliPowerSeries R))) =
      rescale (∑ i, d i) (exp R) * ∏ i : ι, rescale (d i) (bernoulliPowerSeries R) := by
    have hfac : ∀ i : ι, rescale (-1 : R) (rescale (d i) (bernoulliPowerSeries R)) =
        rescale (d i) (exp R) * rescale (d i) (bernoulliPowerSeries R) := fun i ↦ by
      rw [rescale_rescale, mul_neg_one, rescale_neg_bernoulliPowerSeries]
    rw [Finset.prod_congr rfl fun i _ ↦ hfac i, Finset.prod_mul_distrib, prod_rescale_exp]
  rw [h1, h2, ← mul_assoc, exp_mul_exp_eq_exp_add, add_comm (-s), ← sub_eq_add_neg]

/-- Simultaneous negation symmetry for `norlundBernoulliSeries`:
$G(-s, -\mathbf{d}; X) = G(s, \mathbf{d}; -X)$. -/
theorem norlundBernoulliSeries_neg (s : R) (d : ι → R) :
    norlundBernoulliSeries (-s) (-d) = rescale (-1 : R) (norlundBernoulliSeries s d) := by
  rw [norlundBernoulliSeries_def, norlundBernoulliSeries_def, map_mul, map_prod,
    rescale_rescale, mul_neg_one]
  congr 1
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  rw [Pi.neg_apply, rescale_rescale, mul_neg_one]

/-- Rank-reduction factorization of `norlundBernoulliSeries` along `Fin.succAbove i`. -/
theorem norlundBernoulliSeries_succAbove {r : ℕ} (s : R) (d : Fin (r + 1) → R)
    (i : Fin (r + 1)) :
    norlundBernoulliSeries s d =
      norlundBernoulliSeries s (d ∘ Fin.succAbove i) *
        rescale (d i) (bernoulliPowerSeries R) := by
  rw [norlundBernoulliSeries_def, norlundBernoulliSeries_def, Fin.prod_univ_succAbove _ i]
  dsimp only [Function.comp_apply]
  ring

/-- Shift-difference identity for `norlundBernoulliSeries`:
$G(s + d_i, \mathbf{d}; X) - G(s, \mathbf{d}; X) =
d_i X \, G(s, \mathbf{d} \circ \mathrm{succAbove}(i); X)$. -/
theorem norlundBernoulliSeries_add_sub {r : ℕ} (s : R) (d : Fin (r + 1) → R)
    (i : Fin (r + 1)) :
    norlundBernoulliSeries (s + d i) d - norlundBernoulliSeries s d =
      C (d i) * X * norlundBernoulliSeries s (d ∘ Fin.succAbove i) := by
  rw [norlundBernoulliSeries_add, norlundBernoulliSeries_succAbove s d i]
  have hfac : (rescale (d i) (exp R) - 1) * rescale (d i) (bernoulliPowerSeries R) =
      C (d i) * X := by
    rw [← rescale_X (d i), ← bernoulliPowerSeries_mul_exp_sub_one R, map_mul, map_sub, map_one]
    ring
  calc
    rescale (d i) (exp R) *
        (norlundBernoulliSeries s (d ∘ Fin.succAbove i) * rescale (d i) (bernoulliPowerSeries R)) -
        norlundBernoulliSeries s (d ∘ Fin.succAbove i) * rescale (d i) (bernoulliPowerSeries R)
      = norlundBernoulliSeries s (d ∘ Fin.succAbove i) *
          ((rescale (d i) (exp R) - 1) * rescale (d i) (bernoulliPowerSeries R)) := by ring
    _ = C (d i) * X * norlundBernoulliSeries s (d ∘ Fin.succAbove i) := by rw [hfac]; ring

end PaperLib.PowerSeries

end GeneratingSeries

section NorlundPolynomial

open Polynomial

namespace PaperLib.Polynomial

variable {ι R : Type*} [Fintype ι] [CommRing R] [Algebra ℚ R]

/-- The **higher-order Nörlund–Bernoulli polynomial** $B_n^{(|\iota|)}(X, \mathbf{d}) \in R[X]$
defined by $B_n^{(|\iota|)}(X, \mathbf{d}) =
\sum_{j=0}^n \binom{n}{j} B_j^{(|\iota|)}(0, \mathbf{d}) X^{n-j}$
over any commutative $\mathbb{Q}$-algebra `R`. -/
noncomputable def weightedNorlundBernoulli (n : ℕ) (d : ι → R) : R[X] :=
  ∑ j ∈ Finset.range (n + 1),
    monomial (n - j)
      (algebraMap ℚ R (j ! : ℚ) *
        _root_.PowerSeries.coeff j (PaperLib.PowerSeries.norlundBernoulliSeries (0 : R) d) *
        (n.choose j : R))

/-- Definitional expansion of `PaperLib.Polynomial.weightedNorlundBernoulli`. -/
theorem weightedNorlundBernoulli_def (n : ℕ) (d : ι → R) :
    weightedNorlundBernoulli n d =
      ∑ j ∈ Finset.range (n + 1),
        monomial (n - j)
          (algebraMap ℚ R (j ! : ℚ) *
            _root_.PowerSeries.coeff j (PaperLib.PowerSeries.norlundBernoulliSeries (0 : R) d) *
            (n.choose j : R)) := by
  rw [weightedNorlundBernoulli]

private theorem factorial_mul_coeff_norlundBernoulliSeries_add (n : ℕ) (x y : R) (d : ι → R) :
    algebraMap ℚ R (n ! : ℚ) *
        _root_.PowerSeries.coeff n (PaperLib.PowerSeries.norlundBernoulliSeries (x + y) d) =
      ∑ j ∈ Finset.range (n + 1),
        (n.choose j : R) *
          (algebraMap ℚ R (j ! : ℚ) *
            _root_.PowerSeries.coeff j (PaperLib.PowerSeries.norlundBernoulliSeries x d)) *
          y ^ (n - j) := by
  rw [PaperLib.PowerSeries.norlundBernoulliSeries_add,
    mul_comm (_root_.PowerSeries.rescale y (_root_.PowerSeries.exp R)),
    _root_.PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hj_le : j ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  rw [_root_.PowerSeries.coeff_rescale, _root_.PowerSeries.coeff_exp]
  have hch : (n.choose j : R) = algebraMap ℚ R (n ! : ℚ) * algebraMap ℚ R (1 / (j ! : ℚ)) *
      algebraMap ℚ R (1 / ((n - j)! : ℚ)) := by
    rw [← map_natCast (algebraMap ℚ R), ← map_mul, ← map_mul, Nat.cast_choose ℚ hj_le]
    congr 1; ring
  have hj_fac : algebraMap ℚ R (1 / (j ! : ℚ)) * algebraMap ℚ R (j ! : ℚ) = 1 := by
    rw [← map_mul, one_div_mul_cancel (by positivity), map_one]
  rw [hch]
  calc
    algebraMap ℚ R (n ! : ℚ) *
        (_root_.PowerSeries.coeff j (PaperLib.PowerSeries.norlundBernoulliSeries x d) *
          (y ^ (n - j) * algebraMap ℚ R (1 / ((n - j)! : ℚ)))) =
        (algebraMap ℚ R (n ! : ℚ) * (1 : R) * algebraMap ℚ R (1 / ((n - j)! : ℚ))) *
          _root_.PowerSeries.coeff j (PaperLib.PowerSeries.norlundBernoulliSeries x d) *
          y ^ (n - j) := by
      ring
    _ = algebraMap ℚ R (n ! : ℚ) * algebraMap ℚ R (1 / (j ! : ℚ)) *
          algebraMap ℚ R (1 / ((n - j)! : ℚ)) *
          (algebraMap ℚ R (j ! : ℚ) *
            _root_.PowerSeries.coeff j (PaperLib.PowerSeries.norlundBernoulliSeries x d)) *
          y ^ (n - j) := by
      rw [← hj_fac]; ring

/-- Evaluating `PaperLib.Polynomial.weightedNorlundBernoulli n d` at `s : R` yields
$n! \cdot [X^n] G(s, \mathbf{d}; X)$. -/
theorem eval_weightedNorlundBernoulli (n : ℕ) (s : R) (d : ι → R) :
    (weightedNorlundBernoulli n d).eval s =
      algebraMap ℚ R (n ! : ℚ) *
        _root_.PowerSeries.coeff n (PaperLib.PowerSeries.norlundBernoulliSeries s d) := by
  have hadd := factorial_mul_coeff_norlundBernoulliSeries_add n 0 s d
  rw [zero_add] at hadd
  rw [hadd, weightedNorlundBernoulli_def, eval_finsetSum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [eval_monomial]
  ring

end PaperLib.Polynomial

namespace PaperLib.PowerSeries

variable {ι R : Type*} [Fintype ι] [CommRing R] [Algebra ℚ R]

/-- Extracting the $n$-th coefficient of `PaperLib.PowerSeries.norlundBernoulliSeries s d` yields
$B_n^{(|\iota|)}(s, \mathbf{d}) / n!$. -/
theorem coeff_norlundBernoulliSeries (n : ℕ) (s : R) (d : ι → R) :
    _root_.PowerSeries.coeff n (norlundBernoulliSeries s d) =
      algebraMap ℚ R (1 / (n ! : ℚ)) *
        (PaperLib.Polynomial.weightedNorlundBernoulli n d).eval s := by
  rw [PaperLib.Polynomial.eval_weightedNorlundBernoulli, ← mul_assoc, ← map_mul,
    one_div_mul_cancel (by positivity), map_one, one_mul]

end PaperLib.PowerSeries

namespace PaperLib.Polynomial

variable {ι R : Type*} [Fintype ι] [CommRing R] [Algebra ℚ R]

/-- Ring homomorphisms between commutative $\mathbb{Q}$-algebras commute with
`PaperLib.Polynomial.weightedNorlundBernoulli`. -/
@[simp]
theorem map_weightedNorlundBernoulli {S : Type*} [CommRing S] [Algebra ℚ S] (f : R →+* S)
    (n : ℕ) (d : ι → R) :
    (weightedNorlundBernoulli n d).map f = weightedNorlundBernoulli n (f ∘ d) := by
  rw [weightedNorlundBernoulli_def, weightedNorlundBernoulli_def, Polynomial.map_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [map_monomial]
  simp only [map_mul, map_natCast, ← PowerSeries.coeff_map,
    PowerSeries.map_norlundBernoulliSeries, map_zero]

/-- Algebra evaluation of a rational Nörlund–Bernoulli polynomial agrees with evaluation over `R`.
-/
theorem aeval_weightedNorlundBernoulli_ratCast (n : ℕ) (s : R) (d : ι → ℚ) :
    aeval s (weightedNorlundBernoulli n d) =
      (weightedNorlundBernoulli n (fun i ↦ algebraMap ℚ R (d i))).eval s := by
  rw [aeval_def, ← eval_map, map_weightedNorlundBernoulli]
  rfl

/-- At degree `0`, `PaperLib.Polynomial.weightedNorlundBernoulli 0 d` is identically `1`. -/
@[simp, grind =]
theorem weightedNorlundBernoulli_zero (d : ι → R) : weightedNorlundBernoulli 0 d = 1 := by
  rw [weightedNorlundBernoulli_def, Finset.range_one, Finset.sum_singleton]
  simp only [Nat.sub_zero, Nat.factorial_zero, Nat.cast_one, map_one,
    Nat.choose_zero_right, mul_one, PowerSeries.coeff_zero_eq_constantCoeff,
    PowerSeries.constantCoeff_norlundBernoulliSeries, monomial_zero_left]

omit [Algebra ℚ R] in
private theorem coeff_one_prod_of_constantCoeff_one {κ : Type*} (S : Finset κ)
    (f : κ → R⟦X⟧) (hf : ∀ i ∈ S, PowerSeries.constantCoeff (f i) = 1) :
    PowerSeries.coeff 1 (∏ i ∈ S, f i) = ∑ i ∈ S, PowerSeries.coeff 1 (f i) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert a t ha ih =>
    have hf_t : ∀ i ∈ t, PowerSeries.constantCoeff (f i) = 1 := fun i hi ↦
      hf i (Finset.mem_insert_of_mem hi)
    have hprod_cc : PowerSeries.constantCoeff (∏ i ∈ t, f i) = 1 := by
      rw [map_prod]
      exact Finset.prod_eq_one hf_t
    rw [Finset.prod_insert ha, Finset.sum_insert ha, PowerSeries.coeff_mul,
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, Finset.sum_range_succ,
      Finset.range_one, Finset.sum_singleton]
    dsimp only
    rw [Nat.sub_zero, Nat.sub_self, PowerSeries.coeff_zero_eq_constantCoeff_apply,
      PowerSeries.coeff_zero_eq_constantCoeff_apply, hf a (Finset.mem_insert_self a t),
      hprod_cc, ih hf_t]
    ring

/-- At degree `1`, `PaperLib.Polynomial.weightedNorlundBernoulli 1 d` equals
$X - \frac{1}{2} \sum_i d_i$. -/
theorem weightedNorlundBernoulli_one (d : ι → R) :
    weightedNorlundBernoulli 1 d = X - C (algebraMap ℚ R (1 / 2) * ∑ i, d i) := by
  rw [weightedNorlundBernoulli_def, Finset.sum_range_succ, Finset.range_one, Finset.sum_singleton]
  have hc0 : PowerSeries.coeff 0 (PowerSeries.norlundBernoulliSeries (0 : R) d) = 1 := by
    rw [PowerSeries.coeff_zero_eq_constantCoeff, PowerSeries.constantCoeff_norlundBernoulliSeries]
  have hc1 : PowerSeries.coeff 1 (PowerSeries.norlundBernoulliSeries (0 : R) d) =
      -(algebraMap ℚ R (1 / 2) * ∑ i, d i) := by
    rw [PowerSeries.norlundBernoulliSeries_def, PowerSeries.rescale_zero_apply,
      PowerSeries.constantCoeff_exp, map_one, one_mul,
      coeff_one_prod_of_constantCoeff_one Finset.univ
        (fun i ↦ PowerSeries.rescale (d i) (bernoulliPowerSeries R))]
    · simp only [PowerSeries.coeff_rescale, pow_one, bernoulliPowerSeries, PowerSeries.coeff_mk,
        Nat.factorial_one, Nat.cast_one, div_one, _root_.bernoulli_one, ← Finset.sum_mul]
      rw [map_neg, ← one_div]
      ring
    · intro i _
      rw [PowerSeries.constantCoeff_rescale, ← PowerSeries.coeff_zero_eq_constantCoeff_apply,
        bernoulliPowerSeries, PowerSeries.coeff_mk]
      simp
  simp only [Nat.factorial_zero, Nat.cast_one, map_one, hc0, one_mul, Nat.choose_zero_right,
    Nat.sub_zero, monomial_one_right_eq_X_pow, pow_one, Nat.factorial_one, hc1,
    Nat.choose_self, Nat.sub_self, mul_one, monomial_zero_left, map_neg, sub_eq_add_neg]

/-- For an empty parameter family, `PaperLib.Polynomial.weightedNorlundBernoulli n d` equals
$X^n$. -/
theorem weightedNorlundBernoulli_isEmpty [IsEmpty ι] (n : ℕ) (d : ι → R) :
    weightedNorlundBernoulli n d = X ^ n := by
  ext k
  rw [weightedNorlundBernoulli_def, finsetSum_coeff]
  have hcoeff0 : ∀ j, PowerSeries.coeff j (PowerSeries.norlundBernoulliSeries (0 : R) d) =
      if j = 0 then 1 else 0 := fun j ↦ by
    rw [PowerSeries.norlundBernoulliSeries_isEmpty, PowerSeries.rescale_zero_apply,
      PowerSeries.constantCoeff_exp, map_one, PowerSeries.coeff_one]
  simp_rw [hcoeff0, coeff_monomial_apply, coeff_X_pow]
  rcases eq_or_ne k n with rfl | hkn
  · rw [ite_eq_left (rfl : k = k), Finset.sum_eq_single 0]
    · simp
    · intro j _ hj0; simp [hj0]
    · simp
  · rw [ite_eq_right (fun h ↦ absurd h hkn)]
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    rcases eq_or_ne j 0 with rfl | hj0
    · rw [Nat.sub_zero, ite_eq_right hkn]
    · simp [hj0]

/-- For a single parameter equal to `1`, `PaperLib.Polynomial.weightedNorlundBernoulli n` equals
`Polynomial.bernoulli n`. -/
theorem weightedNorlundBernoulli_finOne_one (n : ℕ) :
    weightedNorlundBernoulli n (fun _ : Fin 1 ↦ (1 : R)) =
      (Polynomial.bernoulli n).map (algebraMap ℚ R) := by
  rw [weightedNorlundBernoulli_def, Polynomial.bernoulli, Polynomial.map_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hc : PowerSeries.coeff j
      (PowerSeries.norlundBernoulliSeries (0 : R) (fun _ : Fin 1 ↦ (1 : R))) =
      algebraMap ℚ R (_root_.bernoulli j / (j ! : ℚ)) := by
    rw [PowerSeries.norlundBernoulliSeries_def, PowerSeries.rescale_zero_apply,
      PowerSeries.constantCoeff_exp, map_one, one_mul, Fin.prod_univ_one, PowerSeries.rescale_one,
      RingHom.id_apply, bernoulliPowerSeries, PowerSeries.coeff_mk]
  rw [hc, map_monomial]
  congr 1
  rw [← map_natCast (algebraMap ℚ R), ← map_mul, ← map_mul, mul_div_cancel₀ _ (by positivity)]

/-- Singleton scaling evaluation: for a 1-element parameter `a : R`,
$B_n^{(1)}(a x, (a)) = a^n B_n(x)$. -/
theorem eval_weightedNorlundBernoulli_finOne_mul (n : ℕ) (a x : R) :
    (weightedNorlundBernoulli n (fun _ : Fin 1 ↦ a)).eval (a * x) =
      a ^ n * aeval x (Polynomial.bernoulli n) := by
  have h1 : (fun _ : Fin 1 ↦ a) = a • (fun _ : Fin 1 ↦ (1 : R)) := by ext; simp
  rw [eval_weightedNorlundBernoulli, h1, PowerSeries.norlundBernoulliSeries_smul,
    PowerSeries.coeff_rescale, mul_left_comm, ← eval_weightedNorlundBernoulli,
    weightedNorlundBernoulli_finOne_one, eval_map, ← aeval_def]

/-- Singleton evaluation over a field `K` of characteristic zero: for `a ≠ 0`,
$B_n^{(1)}(s, (a)) = a^n B_n(s / a)$. -/
theorem eval_weightedNorlundBernoulli_finOne {K : Type*} [Field K] [Algebra ℚ K] (n : ℕ) {a : K}
    (ha : a ≠ 0) (s : K) :
    (weightedNorlundBernoulli n (fun _ : Fin 1 ↦ a)).eval s =
      a ^ n * aeval (s / a) (Polynomial.bernoulli n) := by
  have hs : s = a * (s / a) := (mul_div_cancel₀ s ha).symm
  conv_lhs => rw [hs]
  exact eval_weightedNorlundBernoulli_finOne_mul n a (s / a)

/-- Permutation invariance of `PaperLib.Polynomial.weightedNorlundBernoulli`. -/
theorem weightedNorlundBernoulli_comp_equiv {ι' : Type*} [Fintype ι'] (e : ι' ≃ ι)
    (n : ℕ) (d : ι → R) :
    weightedNorlundBernoulli n (d ∘ e) = weightedNorlundBernoulli n d := by
  simp only [weightedNorlundBernoulli_def, PowerSeries.norlundBernoulliSeries_comp_equiv]

/-- Homogeneity under simultaneous scaling of `s` and `d`:
$B_n^{(|\iota|)}(c s, c\mathbf{d}) = c^n B_n^{(|\iota|)}(s, \mathbf{d})$. -/
theorem eval_weightedNorlundBernoulli_smul (n : ℕ) (c s : R) (d : ι → R) :
    (weightedNorlundBernoulli n (c • d)).eval (c * s) =
      c ^ n * (weightedNorlundBernoulli n d).eval s := by
  rw [eval_weightedNorlundBernoulli, PowerSeries.norlundBernoulliSeries_smul,
    PowerSeries.coeff_rescale, eval_weightedNorlundBernoulli]
  ring

/-- Bridge to `PaperLib.FelPolynomial.bernoulliUmbraWave`: evaluating
$B_n^{(|\iota|)}(X, \mathbf{d})$ at $\sum_i d_i$ gives
`PaperLib.FelPolynomial.bernoulliUmbraWave n d`. -/
theorem eval_weightedNorlundBernoulli_sum_eq_bernoulliUmbraWave (n : ℕ) (d : ι → R) :
    (weightedNorlundBernoulli n d).eval (∑ i, d i) =
      PaperLib.FelPolynomial.bernoulliUmbraWave n d := by
  rw [eval_weightedNorlundBernoulli, PowerSeries.norlundBernoulliSeries_sum_eq_sylvesterWaveSeries,
    PaperLib.FelPolynomial.bernoulliUmbraWave_def]

/-- Formal derivative identity:
$\frac{\mathrm{d}}{\mathrm{d}X} B_{n+1}^{(|\iota|)}(X, \mathbf{d}) =
(n + 1) B_n^{(|\iota|)}(X, \mathbf{d})$. -/
theorem derivative_weightedNorlundBernoulli_add_one (n : ℕ) (d : ι → R) :
    (weightedNorlundBernoulli (n + 1) d).derivative =
      C ((n + 1 : ℕ) : R) * weightedNorlundBernoulli n d := by
  rw [weightedNorlundBernoulli_def, derivative_sum, Finset.sum_range_succ, Nat.sub_self,
    monomial_zero_left, derivative_C, add_zero, weightedNorlundBernoulli_def, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hj_le : j ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  rw [derivative_monomial, C_mul_monomial, Nat.sub_add_comm hj_le, Nat.add_sub_cancel]
  congr 1
  have hch : (((n + 1).choose j : ℕ) : R) * ((n - j + 1 : ℕ) : R) =
      ((n + 1 : ℕ) : R) * ((n.choose j : ℕ) : R) := by
    have hnat : (n + 1).choose j * (n - j + 1) = (n + 1) * n.choose j := by
      have h1 := Nat.choose_mul_succ_eq n j
      have hsub : n - j + 1 = n + 1 - j := by omega
      rw [hsub]
      linarith
    have hcast := congrArg (Nat.cast (R := R)) hnat
    simp only [Nat.cast_mul] at hcast
    exact hcast
  rw [mul_assoc, hch]
  ring

/-- **Appell addition identity** (evaluation form, ascending index):
$B_n^{(|\iota|)}(x + y, \mathbf{d}) =
\sum_{k=0}^n \binom{n}{k} B_k^{(|\iota|)}(x, \mathbf{d}) y^{n-k}$. -/
theorem eval_weightedNorlundBernoulli_add (n : ℕ) (x y : R) (d : ι → R) :
    (weightedNorlundBernoulli n d).eval (x + y) =
      ∑ k ∈ Finset.range (n + 1),
        (n.choose k : R) * (weightedNorlundBernoulli k d).eval x * y ^ (n - k) := by
  rw [eval_weightedNorlundBernoulli, factorial_mul_coeff_norlundBernoulliSeries_add]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [← eval_weightedNorlundBernoulli]

/-- **Appell addition identity** (evaluation form, reflected index):
$B_n^{(|\iota|)}(x + y, \mathbf{d}) =
\sum_{p=0}^n \binom{n}{p} B_{n-p}^{(|\iota|)}(x, \mathbf{d}) y^p$. -/
theorem eval_weightedNorlundBernoulli_add' (n : ℕ) (x y : R) (d : ι → R) :
    (weightedNorlundBernoulli n d).eval (x + y) =
      ∑ p ∈ Finset.range (n + 1),
        (n.choose p : R) * (weightedNorlundBernoulli (n - p) d).eval x * y ^ p := by
  rw [eval_weightedNorlundBernoulli_add, ← Finset.sum_range_reflect]
  refine Finset.sum_congr rfl fun p hp ↦ ?_
  have hp_le : p ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hp)
  rw [Nat.add_succ_sub_one, add_zero, Nat.choose_symm hp_le, Nat.sub_sub_self hp_le]

/-- **Appell addition identity** in $R[X]$:
$B_n^{(|\iota|)}(X + y, \mathbf{d}) =
\sum_{k=0}^n \binom{n}{k} y^{n-k} B_k^{(|\iota|)}(X, \mathbf{d})$. -/
theorem weightedNorlundBernoulli_comp_X_add_C (n : ℕ) (y : R) (d : ι → R) :
    (weightedNorlundBernoulli n d).comp (X + C y) =
      ∑ k ∈ Finset.range (n + 1),
        C ((n.choose k : R) * y ^ (n - k)) * weightedNorlundBernoulli k d := by
  have hmap : ∀ T : R[X], (T.map (C : R →+* R[X])).eval (X : R[X]) = T := fun T ↦ by
    induction T using Polynomial.induction_on' with
    | add p q hp hq => rw [Polynomial.map_add, eval_add, hp, hq]
    | monomial k a => rw [map_monomial, eval_monomial, C_mul_X_pow_eq_monomial]
  have hm_map : ∀ k,
      weightedNorlundBernoulli k (fun i ↦ C (d i)) = (weightedNorlundBernoulli k d).map C :=
    fun k ↦ (map_weightedNorlundBernoulli (C : R →+* R[X]) k d).symm
  have hev := eval_weightedNorlundBernoulli_add n (X : R[X]) (C y : R[X]) (fun i ↦ C (d i))
  have hleft : (weightedNorlundBernoulli n (fun i ↦ C (d i))).eval (X + C y : R[X]) =
      (weightedNorlundBernoulli n d).comp (X + C y) := by
    rw [hm_map n, eval_map]
    induction weightedNorlundBernoulli n d using Polynomial.induction_on' with
    | add p q hp hq => rw [eval₂_add, add_comp, hp, hq]
    | monomial k a => rw [eval₂_monomial, monomial_comp]
  have hright : ∀ k, (weightedNorlundBernoulli k (fun i ↦ C (d i))).eval (X : R[X]) =
      weightedNorlundBernoulli k d := fun k ↦ by
    rw [hm_map k, hmap]
  rw [hleft] at hev
  rw [hev]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [hright k, ← C_eq_natCast, ← C_pow, mul_right_comm, ← C_mul]

/-- Monomial expansion at zero:
$B_n^{(|\iota|)}(x, \mathbf{d}) =
\sum_{k=0}^n \binom{n}{k} B_k^{(|\iota|)}(0, \mathbf{d}) x^{n-k}$. -/
theorem eval_weightedNorlundBernoulli_eq_sum_eval_zero (n : ℕ) (x : R) (d : ι → R) :
    (weightedNorlundBernoulli n d).eval x =
      ∑ k ∈ Finset.range (n + 1),
        (n.choose k : R) * (weightedNorlundBernoulli k d).eval 0 * x ^ (n - k) := by
  simpa using eval_weightedNorlundBernoulli_add n 0 x d

/-- **Concatenation formula** with split argument:
$B_n^{(|\iota_1| + |\iota_2|)}(x + y, \mathbf{d}_1 \sqcup \mathbf{d}_2) =
\sum_{k=0}^n \binom{n}{k} B_k^{(|\iota_1|)}(x, \mathbf{d}_1)
B_{n-k}^{(|\iota_2|)}(y, \mathbf{d}_2)$. -/
theorem eval_weightedNorlundBernoulli_sum_elim_add {ι₁ ι₂ : Type*} [Fintype ι₁] [Fintype ι₂]
    (n : ℕ) (x y : R) (d₁ : ι₁ → R) (d₂ : ι₂ → R) :
    (weightedNorlundBernoulli n (Sum.elim d₁ d₂)).eval (x + y) =
      ∑ k ∈ Finset.range (n + 1),
        (n.choose k : R) * (weightedNorlundBernoulli k d₁).eval x *
          (weightedNorlundBernoulli (n - k) d₂).eval y := by
  rw [eval_weightedNorlundBernoulli, PowerSeries.norlundBernoulliSeries_sum_elim,
    PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hk_le : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  rw [PowerSeries.coeff_norlundBernoulliSeries, PowerSeries.coeff_norlundBernoulliSeries]
  have hch : (n.choose k : R) = algebraMap ℚ R (n ! : ℚ) * algebraMap ℚ R (1 / (k ! : ℚ)) *
      algebraMap ℚ R (1 / ((n - k)! : ℚ)) := by
    rw [← map_natCast (algebraMap ℚ R), ← map_mul, ← map_mul, Nat.cast_choose ℚ hk_le]
    congr 1; ring
  rw [hch]; ring

/-- Concatenation formula at a single argument `s : R` (`y = 0`):
$B_n^{(|\iota_1| + |\iota_2|)}(s, \mathbf{d}_1 \sqcup \mathbf{d}_2) =
\sum_{k=0}^n \binom{n}{k} B_k^{(|\iota_1|)}(s, \mathbf{d}_1)
B_{n-k}^{(|\iota_2|)}(0, \mathbf{d}_2)$. -/
theorem eval_weightedNorlundBernoulli_sum_elim {ι₁ ι₂ : Type*} [Fintype ι₁] [Fintype ι₂]
    (n : ℕ) (s : R) (d₁ : ι₁ → R) (d₂ : ι₂ → R) :
    (weightedNorlundBernoulli n (Sum.elim d₁ d₂)).eval s =
      ∑ k ∈ Finset.range (n + 1),
        (n.choose k : R) * (weightedNorlundBernoulli k d₁).eval s *
          (weightedNorlundBernoulli (n - k) d₂).eval 0 := by
  simpa using eval_weightedNorlundBernoulli_sum_elim_add n s 0 d₁ d₂

/-- Splitting `ι` along a decidable predicate `p : ι → Prop` expresses
$B_n^{(|\iota|)}(x + y, \mathbf{d})$ as a binomial convolution over `{i : ι // p i}` and
`{i : ι // ¬ p i}`. -/
theorem eval_weightedNorlundBernoulli_split_pred (p : ι → Prop) [DecidablePred p]
    (n : ℕ) (x y : R) (d : ι → R) :
    (weightedNorlundBernoulli n d).eval (x + y) =
      ∑ k ∈ Finset.range (n + 1),
        (n.choose k : R) * (weightedNorlundBernoulli k (fun i : {i : ι // p i} ↦ d i.val)).eval x *
          (weightedNorlundBernoulli (n - k) (fun i : {i : ι // ¬ p i} ↦ d i.val)).eval y := by
  let e : {i : ι // p i} ⊕ {i : ι // ¬ p i} ≃ ι := Equiv.sumCompl p
  have hcomp : d ∘ e = Sum.elim (fun i : {i : ι // p i} ↦ d i.val)
      (fun i : {i : ι // ¬ p i} ↦ d i.val) := by
    ext (i | i) <;> rfl
  rw [← weightedNorlundBernoulli_comp_equiv e n d, hcomp,
    eval_weightedNorlundBernoulli_sum_elim_add]

/-- Single-parameter recursion for Nörlund–Bernoulli polynomials:
$B_n^{(|\iota| + 1)}(s, (a, \mathbf{d})) =
\sum_{k=0}^n \binom{n}{k} a^k B_k B_{n-k}^{(|\iota|)}(s, \mathbf{d})$. -/
theorem eval_weightedNorlundBernoulli_option_elim (n : ℕ) (s a : R) (d : ι → R) :
    (weightedNorlundBernoulli n (fun i ↦ Option.elim i a d)).eval s =
      ∑ k ∈ Finset.range (n + 1),
        (n.choose k : R) * a ^ k * algebraMap ℚ R (_root_.bernoulli k) *
          (weightedNorlundBernoulli (n - k) d).eval s := by
  let e : Fin 1 ⊕ ι ≃ Option ι :=
    { toFun := Sum.elim (fun _ ↦ none) some
      invFun := fun x ↦ match x with
        | none => Sum.inl 0
        | some i => Sum.inr i
      left_inv := fun x ↦ by
        rcases x with i | i
        · simp [Subsingleton.elim i 0]
        · rfl
      right_inv := fun x ↦ by rcases x with _ | i <;> rfl }
  have hcomp : (fun i ↦ Option.elim i a d) ∘ e = Sum.elim (fun _ : Fin 1 ↦ a) d := by
    ext (i | i) <;> rfl
  rw [← weightedNorlundBernoulli_comp_equiv e n (fun i ↦ Option.elim i a d), hcomp,
    ← zero_add s, eval_weightedNorlundBernoulli_sum_elim_add]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have h0 := eval_weightedNorlundBernoulli_finOne_mul k a (0 : R)
  rw [mul_zero] at h0
  have hb0 : aeval (0 : R) (Polynomial.bernoulli k) = algebraMap ℚ R (_root_.bernoulli k) := by
    rw [aeval_def, ← Polynomial.bernoulli_eval_zero,
      show (Polynomial.bernoulli k).eval 0 =
        (Polynomial.bernoulli k).eval₂ (RingHom.id ℚ) 0 from rfl,
      Polynomial.hom_eval₂, RingHom.comp_id, map_zero]
  rw [h0, zero_add, hb0]
  ring

/-- **Nörlund's multiplication theorem** (denominator-free form over an arbitrary commutative
$\mathbb{Q}$-algebra `R`): for any `s : R`, `d : ι → R`, and `m : ι → ℕ`,
$$\sum_{\mathbf{r} \in \prod_i \mathrm{Fin}(m_i)} B_k^{(|\iota|)}\!\left(s + \sum_i r_i d_i,
(m_i d_i)_i\right) = \left(\prod_i m_i\right) B_k^{(|\iota|)}(s, \mathbf{d}).$$ -/
theorem sum_eval_weightedNorlundBernoulli_add_mul [DecidableEq ι] (k : ℕ) (s : R) (d : ι → R)
    (m : ι → ℕ) :
    ∑ r : (i : ι) → Fin (m i),
        (weightedNorlundBernoulli k (fun i ↦ (m i : R) * d i)).eval (s + ∑ i, (r i : R) * d i) =
      (∏ i, (m i : R)) * (weightedNorlundBernoulli k d).eval s := by
  simp_rw [eval_weightedNorlundBernoulli, ← Finset.mul_sum, ← map_sum]
  rw [PowerSeries.sum_norlundBernoulliSeries_add_mul, PowerSeries.coeff_C_mul]
  ring

/-- **Nörlund's multiplication theorem** over any commutative $\mathbb{Q}$-algebra `R` with
positive integer multipliers `hm : ∀ i, 0 < m i`, written with `algebraMap ℚ R (1 / m i)`. -/
theorem sum_eval_weightedNorlundBernoulli_add_ratInv [DecidableEq ι] (k : ℕ) (s : R) (d : ι → R)
    {m : ι → ℕ} (hm : ∀ i, 0 < m i) :
    ∑ r : (i : ι) → Fin (m i),
        (weightedNorlundBernoulli k d).eval
          (s + ∑ i, (r i : R) * (algebraMap ℚ R (1 / (m i : ℚ)) * d i)) =
      (∏ i, (m i : R)) *
        (weightedNorlundBernoulli k (fun i ↦ algebraMap ℚ R (1 / (m i : ℚ)) * d i)).eval s := by
  let d' : ι → R := fun i ↦ algebraMap ℚ R (1 / (m i : ℚ)) * d i
  have hd : (fun i ↦ (m i : R) * d' i) = d := by
    ext i
    have hm_ne : (m i : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (hm i).ne'
    have hmul : (m i : R) * algebraMap ℚ R (1 / (m i : ℚ)) = 1 := by
      rw [← map_natCast (algebraMap ℚ R), ← map_mul, mul_one_div_cancel hm_ne, map_one]
    rw [← mul_assoc, hmul, one_mul]
  have h := sum_eval_weightedNorlundBernoulli_add_mul k s d' m
  rwa [hd] at h

/-- **Nörlund's multiplication theorem** over a field `K` of characteristic zero:
$$\sum_{\mathbf{r} \in \prod_i \mathrm{Fin}(m_i)} B_k^{(|\iota|)}\!\left(s +
\sum_i \frac{r_i d_i}{m_i}, \mathbf{d}\right) = \left(\prod_i m_i\right)
B_k^{(|\iota|)}\!\left(s, \left(\frac{d_i}{m_i}\right)_i\right).$$ -/
theorem sum_eval_weightedNorlundBernoulli_add_div [DecidableEq ι] {K : Type*} [Field K]
    [Algebra ℚ K] (k : ℕ) (s : K) (d : ι → K) {m : ι → ℕ} (hm : ∀ i, 0 < m i) :
    ∑ r : (i : ι) → Fin (m i),
        (weightedNorlundBernoulli k d).eval (s + ∑ i, (r i : K) * d i / (m i : K)) =
      (∏ i, (m i : K)) * (weightedNorlundBernoulli k (fun i ↦ d i / (m i : K))).eval s := by
  have h := sum_eval_weightedNorlundBernoulli_add_ratInv k s d hm
  have hdiv : ∀ i, algebraMap ℚ K (1 / (m i : ℚ)) * d i = d i / (m i : K) := fun i ↦ by
    simp [div_eq_mul_inv, mul_comm]
  simp_rw [hdiv] at h
  rw [← h]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  exact congrArg (fun x ↦ (weightedNorlundBernoulli k d).eval (s + x))
    (Finset.sum_congr rfl fun i _ ↦ by ring)

/-- Two-block denominator-free Nörlund multiplication theorem, keeping parameters indexed by `ι₁`
fixed and scaling `ι₂` by `m : ι₂ → ℕ`. -/
theorem sum_eval_weightedNorlundBernoulli_sum_elim_add_mul {ι₁ ι₂ : Type*} [Fintype ι₁] [Fintype ι₂]
    [DecidableEq ι₂] (k : ℕ) (s : R) (d₁ : ι₁ → R) (d₂ : ι₂ → R) (m : ι₂ → ℕ) :
    ∑ r : (i : ι₂) → Fin (m i),
        (weightedNorlundBernoulli k (Sum.elim d₁ (fun i ↦ (m i : R) * d₂ i))).eval
          (s + ∑ i, (r i : R) * d₂ i) =
      (∏ i, (m i : R)) * (weightedNorlundBernoulli k (Sum.elim d₁ d₂)).eval s := by
  classical
  let m' : ι₁ ⊕ ι₂ → ℕ := Sum.elim (fun _ ↦ 1) m
  let d' : ι₁ ⊕ ι₂ → R := Sum.elim d₁ d₂
  let e : ((i : ι₁ ⊕ ι₂) → Fin (m' i)) ≃ ((i : ι₂) → Fin (m i)) :=
    { toFun := fun f i ↦ f (Sum.inr i)
      invFun := fun g x ↦ match x with
        | Sum.inl _ => ⟨0, Nat.zero_lt_one⟩
        | Sum.inr i => g i
      left_inv := fun f ↦ by
        ext (i | i)
        · have hlt := (f (Sum.inl i)).isLt
          dsimp only [m', Sum.elim_inl] at hlt
          have hval : (f (Sum.inl i)).val = 0 := by omega
          exact hval.symm
        · rfl
      right_inv := fun g ↦ rfl }
  have hfull := sum_eval_weightedNorlundBernoulli_add_mul k s d' m'
  have hm_eq : (fun x ↦ (m' x : R) * d' x) = Sum.elim d₁ (fun i ↦ (m i : R) * d₂ i) := by
    ext (i | i) <;> simp [m', d']
  have hprod : (∏ x : ι₁ ⊕ ι₂, (m' x : R)) = ∏ i : ι₂, (m i : R) := by
    simp [m', Fintype.prod_sum_type]
  have hsum_eq : ∀ f : (i : ι₁ ⊕ ι₂) → Fin (m' i),
      ∑ x : ι₁ ⊕ ι₂, (f x : R) * d' x = ∑ i : ι₂, (e f i : R) * d₂ i := fun f ↦ by
    rw [Fintype.sum_sum_type]
    have hzero : ∑ i : ι₁, (f (Sum.inl i) : R) * d' (Sum.inl i) = 0 :=
      Finset.sum_eq_zero fun i _ ↦ by
        have hlt := (f (Sum.inl i)).isLt
        dsimp only [m', Sum.elim_inl] at hlt
        have hz : ((f (Sum.inl i) : Fin (m' (Sum.inl i))) : ℕ) = 0 := by omega
        rw [hz, Nat.cast_zero, zero_mul]
    rw [hzero, zero_add]
    rfl
  rw [hm_eq, hprod] at hfull
  dsimp only [d'] at hfull
  rw [← Fintype.sum_equiv e
    (fun f ↦ (weightedNorlundBernoulli k (Sum.elim d₁ (fun i ↦ (m i : R) * d₂ i))).eval
      (s + ∑ x, (f x : R) * d' x))
    (fun g ↦ (weightedNorlundBernoulli k (Sum.elim d₁ (fun i ↦ (m i : R) * d₂ i))).eval
      (s + ∑ i, (g i : R) * d₂ i))
    (fun f ↦ congrArg (fun z ↦
      (weightedNorlundBernoulli k (Sum.elim d₁ (fun i ↦ (m i : R) * d₂ i))).eval (s + z))
      (hsum_eq f))]
  exact hfull

/-- Two-block divided Nörlund multiplication theorem over a field `K` of characteristic zero:
$$\sum_{\mathbf{r} \in \prod_{i \in \iota_2} \mathrm{Fin}(m_i)}
B_k^{(|\iota_1| + |\iota_2|)}\!\left(s + \sum_{i \in \iota_2} \frac{r_i d_{2,i}}{m_i},
\mathbf{d}_1 \sqcup \mathbf{d}_2\right) = \left(\prod_{i \in \iota_2} m_i\right)
B_k^{(|\iota_1| + |\iota_2|)}\!\left(s, \mathbf{d}_1 \sqcup
\left(\frac{d_{2,i}}{m_i}\right)_i\right).$$ -/
theorem sum_eval_weightedNorlundBernoulli_sum_elim_add_div {ι₁ ι₂ : Type*} [Fintype ι₁] [Fintype ι₂]
    [DecidableEq ι₂] {K : Type*} [Field K] [Algebra ℚ K]
    (k : ℕ) (s : K) (d₁ : ι₁ → K) (d₂ : ι₂ → K) {m : ι₂ → ℕ} (hm : ∀ i, 0 < m i) :
    ∑ r : (i : ι₂) → Fin (m i),
        (weightedNorlundBernoulli k (Sum.elim d₁ d₂)).eval (s + ∑ i, (r i : K) * d₂ i / (m i : K)) =
      (∏ i, (m i : K)) *
        (weightedNorlundBernoulli k (Sum.elim d₁ (fun i ↦ d₂ i / (m i : K)))).eval s := by
  let d₂' : ι₂ → K := fun i ↦ d₂ i / (m i : K)
  have hd₂ : (fun i ↦ (m i : K) * d₂' i) = d₂ := by
    ext i
    have hm_ne : (m i : K) ≠ 0 := by
      rw [← map_natCast (algebraMap ℚ K), ← (algebraMap ℚ K).map_zero]
      exact (RingHom.injective (algebraMap ℚ K)).ne (Nat.cast_ne_zero.mpr (hm i).ne')
    exact mul_div_cancel₀ (d₂ i) hm_ne
  have h := sum_eval_weightedNorlundBernoulli_sum_elim_add_mul k s d₁ d₂' m
  rw [hd₂] at h
  rw [← h]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  exact congrArg (fun x ↦ (weightedNorlundBernoulli k (Sum.elim d₁ d₂)).eval (s + x))
    (Finset.sum_congr rfl fun i _ ↦ by dsimp only [d₂']; ring)

/-- Reversing the sign of the second parameter block in
`PaperLib.Polynomial.weightedNorlundBernoulli` shifts the evaluation point by the sum of the
reversed parameters. -/
theorem eval_weightedNorlundBernoulli_sumElim_neg {ι₁ ι₂ : Type*} [Fintype ι₁] [Fintype ι₂]
    (n : ℕ) (s : R) (d₁ : ι₁ → R) (d₂ : ι₂ → R) :
    (weightedNorlundBernoulli n (Sum.elim d₁ (-d₂))).eval s =
      (weightedNorlundBernoulli n (Sum.elim d₁ d₂)).eval (s + ∑ j, d₂ j) := by
  rw [eval_weightedNorlundBernoulli, PowerSeries.norlundBernoulliSeries_sumElim_neg,
    eval_weightedNorlundBernoulli]

/-- Reflection law for `PaperLib.Polynomial.weightedNorlundBernoulli`:
$B_n^{(|\iota|)}(\sum_i d_i - s, \mathbf{d}) =
(-1)^n B_n^{(|\iota|)}(s, \mathbf{d})$. -/
theorem eval_weightedNorlundBernoulli_sum_sub (n : ℕ) (s : R) (d : ι → R) :
    (weightedNorlundBernoulli n d).eval (∑ i, d i - s) =
      (-1 : R) ^ n * (weightedNorlundBernoulli n d).eval s := by
  rw [eval_weightedNorlundBernoulli, PowerSeries.norlundBernoulliSeries_sum_sub,
    PowerSeries.coeff_rescale, eval_weightedNorlundBernoulli]
  ring

/-- Simultaneous negation symmetry for `PaperLib.Polynomial.weightedNorlundBernoulli`:
$B_n^{(|\iota|)}(-s, -\mathbf{d}) = (-1)^n B_n^{(|\iota|)}(s, \mathbf{d})$. -/
theorem eval_weightedNorlundBernoulli_neg (n : ℕ) (s : R) (d : ι → R) :
    (weightedNorlundBernoulli n (-d)).eval (-s) =
      (-1 : R) ^ n * (weightedNorlundBernoulli n d).eval s := by
  rw [eval_weightedNorlundBernoulli, PowerSeries.norlundBernoulliSeries_neg,
    PowerSeries.coeff_rescale, eval_weightedNorlundBernoulli]
  ring

/-- Shift-difference identity for `PaperLib.Polynomial.weightedNorlundBernoulli`:
$B_{n+1}^{(r+1)}(s + d_i, \mathbf{d}) - B_{n+1}^{(r+1)}(s, \mathbf{d}) =
(n + 1) d_i \, B_n^{(r)}(s, \mathbf{d} \circ \mathrm{succAbove}(i))$. -/
theorem eval_weightedNorlundBernoulli_succ_add_sub {r : ℕ} (n : ℕ) (s : R)
    (d : Fin (r + 1) → R) (i : Fin (r + 1)) :
    (weightedNorlundBernoulli (n + 1) d).eval (s + d i) -
        (weightedNorlundBernoulli (n + 1) d).eval s =
      ((n + 1 : ℕ) : R) * d i *
        (weightedNorlundBernoulli n (d ∘ Fin.succAbove i)).eval s := by
  rw [eval_weightedNorlundBernoulli, eval_weightedNorlundBernoulli,
    eval_weightedNorlundBernoulli, ← mul_sub, ← map_sub,
    PowerSeries.norlundBernoulliSeries_add_sub, mul_assoc, PowerSeries.coeff_C_mul,
    PowerSeries.coeff_succ_X_mul, Nat.factorial_succ, Nat.cast_mul, map_mul, map_natCast]
  ring

end PaperLib.Polynomial

end NorlundPolynomial

section Witnesses

open Polynomial

namespace PaperLib.Polynomial

/-- Concrete evaluation witness: $B_2^{(2)}(5, (2, 3)) = 31 / 6$. -/
private theorem weightedNorlundBernoulli_two_finTwo_witness :
    (weightedNorlundBernoulli 2 (![2, 3] : Fin 2 → ℚ)).eval 5 = 31 / 6 := by
  let e : Option (Fin 1) ≃ Fin 2 :=
    { toFun := fun x ↦ match x with
        | none => 0
        | some _ => 1
      invFun := fun i ↦ if i = 0 then none else some 0
      left_inv := fun x ↦ by
        rcases x with _ | x
        · rfl
        · simp [Subsingleton.elim x 0]
      right_inv := fun i ↦ by fin_cases i <;> rfl }
  have heq : (fun x ↦ Option.elim x (2 : ℚ) (fun _ : Fin 1 ↦ (3 : ℚ))) ∘ e.symm =
      (![2, 3] : Fin 2 → ℚ) := by
    ext i; fin_cases i <;> rfl
  have hsplit := eval_weightedNorlundBernoulli_option_elim 2 (5 : ℚ) (2 : ℚ)
    (fun _ : Fin 1 ↦ (3 : ℚ))
  rw [← weightedNorlundBernoulli_comp_equiv e.symm 2
    (fun x ↦ Option.elim x (2 : ℚ) (fun _ : Fin 1 ↦ (3 : ℚ))), heq] at hsplit
  rw [hsplit]
  have hfin : ∀ k, (weightedNorlundBernoulli k (fun _ : Fin 1 ↦ (3 : ℚ))).eval 5 =
      (3 : ℚ) ^ k * (Polynomial.bernoulli k).eval (5 / 3) := fun k ↦ by
    simpa [aeval_def, Algebra.algebraMap_self, eval₂_id] using
      eval_weightedNorlundBernoulli_finOne k (by norm_num : (3 : ℚ) ≠ 0) 5
  have hb2 : (Polynomial.bernoulli 2).eval (5 / 3 : ℚ) = (5 / 3) ^ 2 - (5 / 3) + 1 / 6 := by
    rw [Polynomial.bernoulli_def]
    simp [Finset.sum_range_succ]
    ring
  have hb1 : (Polynomial.bernoulli 1).eval (5 / 3 : ℚ) = 5 / 3 - 1 / 2 := by
    rw [Polynomial.bernoulli_def]
    simp [Finset.sum_range_succ]
    ring
  have hb0 : (Polynomial.bernoulli 0).eval (5 / 3 : ℚ) = 1 := by simp
  simp only [Finset.sum_range_succ, Finset.range_one, Finset.sum_singleton, hfin,
    Algebra.algebraMap_self, RingHom.id_apply, _root_.bernoulli_zero, _root_.bernoulli_one,
    _root_.bernoulli_two, hb0, hb1, hb2, Nat.choose_zero_right, Nat.choose_one_right,
    Nat.choose_self]
  norm_num

/-- Concrete non-vacuity witness for Nörlund's multiplication theorem on $\mathbf{d} = (2, 3)$
with multipliers $\mathbf{m} = (2, 3)$ at degree $k = 2$ and $s = 5$:
$\sum_{r_0=0}^1 \sum_{r_1=0}^2 B_2^{(2)}(5 + 2 r_0 + 3 r_1, (4, 9)) =
6 B_2^{(2)}(5, (2, 3)) = 31$. -/
private theorem weightedNorlundBernoulli_mul_witness :
    ∑ r : (i : Fin 2) → Fin (![2, 3] i),
        (weightedNorlundBernoulli 2 (fun i ↦
          ((![2, 3] : Fin 2 → ℕ) i : ℚ) * (![2, 3] : Fin 2 → ℚ) i)).eval
          (5 + ∑ i, (r i : ℚ) * (![2, 3] : Fin 2 → ℚ) i) = 31 := by
  rw [sum_eval_weightedNorlundBernoulli_add_mul, Fin.prod_univ_two,
    weightedNorlundBernoulli_two_finTwo_witness]
  norm_num

/-- Concrete non-vacuity witness for parameter-block reversal and reflection on
$\mathbf{d} = (2, 3)$ at degree $n = 1$ and $s = 1$. -/
private theorem weightedNorlundBernoulli_reversal_reflection_witness :
    (weightedNorlundBernoulli 1
        (Sum.elim (fun _ : Fin 1 ↦ (2 : ℚ)) (-(fun _ : Fin 1 ↦ (3 : ℚ))))).eval 1 = 3 / 2 ∧
      (weightedNorlundBernoulli 1 (![2, 3] : Fin 2 → ℚ)).eval
        (∑ i, (![2, 3] : Fin 2 → ℚ) i - 1) = 3 / 2 := by
  refine ⟨?_, ?_⟩
  · rw [eval_weightedNorlundBernoulli_sumElim_neg, weightedNorlundBernoulli_one]
    simp only [eval_sub, eval_X, eval_C, Fintype.sum_sum_type, Fin.sum_univ_one,
      Sum.elim_inl, Sum.elim_inr, Algebra.algebraMap_self, RingHom.id_apply]
    norm_num
  · rw [eval_weightedNorlundBernoulli_sum_sub, weightedNorlundBernoulli_one]
    simp only [eval_sub, eval_X, eval_C, Fin.sum_univ_two, Algebra.algebraMap_self,
      RingHom.id_apply, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one]
    norm_num

end PaperLib.Polynomial

end Witnesses
