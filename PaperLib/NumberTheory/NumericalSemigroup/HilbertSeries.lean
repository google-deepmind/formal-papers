module

public import PaperLib.Combinatorics.Enumerative.FelPolynomial.Basic
public import TauCeti.NumberTheory.NumericalSemigroup.Basic

import Mathlib.RingTheory.PowerSeries.WellKnown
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
# Hilbert Series, Gap Polynomials, and Alternating Syzygy Power Sums of Numerical Semigroups

This module develops the formal Hilbert series `H_S(z) = ∑_{s ∈ S} z^s`, gap polynomial
`Φ_S(z) = ∑_{g ∉ S} z^g`, gap power sums `G_r(S) = ∑_{g ∉ S} g^r`, Hilbert denominator
`P_d(z) = ∏_i (1 - z^{d_i})`, and Hilbert numerator `Q_S(z) = P_d(z) H_S(z)` for numerical
semigroups `S : AddSubmonoid ℕ` (`S.IsNumericalSemigroup`). It establishes the fundamental
identities relating `H_S`, `Φ_S`, and `Q_S`, introduces the alternating syzygy power sums
`C_r(S)` and normalized Fel coefficients `K_p(S)`, proves the exponential specialization identity
for `1 - Q_S(e^t)` in `ℚ⟦X⟧` in terms of `PaperLib.PowerSeries.felGenSeries` and
`PaperLib.PowerSeries.felShiftedGenSeries`, deduces Fel's low-degree syzygy identities (`C_0 = 1`,
`C_r = 0` for `1 ≤ r ≤ m - 2`, and `C_{m-1} = (-1)^m (m - 1)! ∏_i d_i`), and computes the Hilbert
numerator, alternating syzygy power sums, and Fel coefficients for two-generator numerical
semigroups `⟨a, b⟩`.

## Main declarations

- `AddSubmonoid.hilbertSeries`, `AddSubmonoid.gapPolynomial`, `AddSubmonoid.gapPowerSum`:
  ordinary generating series `∑_{s ∈ S} X^s`, finite gap polynomial `∑_{g ∉ S} X^g`, and gap
  power sums `∑_{g ∉ S} g^r`.
- `AddSubmonoid.hilbertSeries_add_coe_gapPolynomial`, `AddSubmonoid.one_sub_X_mul_hilbertSeries`,
  `AddSubmonoid.hilbertDenominator`, `AddSubmonoid.hilbertNumerator`,
  `AddSubmonoid.coe_hilbertNumerator_eq_mul_hilbertSeries`,
  `AddSubmonoid.one_sub_X_mul_hilbertNumerator`: fundamental Hilbert series / gap polynomial
  identities, denominator polynomial `∏ i, (1 - X^{d_i})`, and Hilbert numerator polynomial
  `Q_S ∈ ℤ[X]` satisfying `(Q_S : R⟦X⟧) = P_d * H_S`.
- `AddSubmonoid.alternatingSyzygyPowerSum`, `AddSubmonoid.felSyzygyCoeff`,
  `AddSubmonoid.alternatingSyzygyPowerSum_eq_sum_resolution`: alternating syzygy degree power
  sums `C_r(S)`, normalized Fel syzygy coefficients `K_p(S)`, and compatibility with graded
  free-resolution Betti data.
- `Polynomial.expSubst`, `PowerSeries.one_sub_rescale_exp`,
  `AddSubmonoid.one_sub_hilbertNumerator_exp_eq`: exponential specialization `P ↦ P(e^X)` and the
  rational power series identity for `1 - Q_S(e^X)`.
- `AddSubmonoid.alternatingSyzygyPowerSum_top_fin_one`,
  `AddSubmonoid.alternatingSyzygyPowerSum_zero`,
  `AddSubmonoid.alternatingSyzygyPowerSum_eq_zero_of_le`,
  `AddSubmonoid.alternatingSyzygyPowerSum_card_sub_one`: low-degree alternating syzygy power sum
  identities.
- `AddSubmonoid.hilbertNumerator_closure_pair`,
  `AddSubmonoid.alternatingSyzygyPowerSum_closure_pair`,
  `AddSubmonoid.felSyzygyCoeff_closure_pair`: explicit formulas for coprime two-generator
  semigroups `⟨a, b⟩`, together with concrete `⟨3, 5⟩` and `⟨2, 4⟩` witnesses.
-/

@[expose] public section

open scoped PowerSeries

namespace Polynomial

/-- Exponential specialization `P ↦ P(e^X)` as an `R`-algebra homomorphism `R[X] →ₐ[R] R⟦X⟧`
over any commutative `ℚ`-algebra `R`. -/
noncomputable def expSubst (R : Type*) [CommRing R] [Algebra ℚ R] : Polynomial R →ₐ[R] R⟦X⟧ :=
  Polynomial.aeval (PowerSeries.exp R)

/-- Definitional unfolding of `Polynomial.expSubst`. -/
theorem expSubst_def (R : Type*) [CommRing R] [Algebra ℚ R] :
    expSubst R = Polynomial.aeval (PowerSeries.exp R) := rfl

/-- Exponential specialization maps the polynomial indeterminate `X` to `PowerSeries.exp R`. -/
@[simp, grind =]
theorem expSubst_X (R : Type*) [CommRing R] [Algebra ℚ R] :
    expSubst R Polynomial.X = PowerSeries.exp R := by
  simp [expSubst_def]

/-- Coefficient formula for exponential specialization:
`coeff n (expSubst R F) = (∑ k, c_k k^n) / n!`. -/
theorem coeff_expSubst {R : Type*} [CommRing R] [Algebra ℚ R] (F : Polynomial R) (n : ℕ) :
    PowerSeries.coeff n (expSubst R F) =
      (F.sum fun k c ↦ c * (k : R) ^ n) * algebraMap ℚ R (1 / (Nat.factorial n : ℚ)) := by
  nth_rw 1 [F.as_sum_support_C_mul_X_pow]
  simp only [map_sum, map_mul, map_pow, expSubst_def, aeval_C, aeval_X,
    Algebra.algebraMap_self_apply, PowerSeries.algebraMap_apply,
    PowerSeries.exp_pow_eq_rescale_exp, PowerSeries.coeff_C_mul, PowerSeries.coeff_rescale,
    PowerSeries.coeff_exp]
  rw [Polynomial.sum_def, Finset.sum_mul]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  ring

end Polynomial

namespace PowerSeries

/-- Rescaled identity `1 - e^{a X} = -(a * X * dividedExp(a X))` in `R⟦X⟧`. -/
theorem one_sub_rescale_exp (R : Type*) [CommRing R] [Algebra ℚ R] (a : R) :
    1 - rescale a (exp R) = -(C a * X * rescale a (PaperLib.PowerSeries.dividedExp R)) := by
  have h : (1 : R⟦X⟧) - exp R = -(X * PaperLib.PowerSeries.dividedExp R) := by
    rw [PaperLib.PowerSeries.X_mul_dividedExp_eq_exp_sub_one]
    ring
  have hr := congrArg (rescale a) h
  simpa [map_sub, map_one, map_neg, map_mul, rescale_X] using hr

end PowerSeries

namespace AddSubmonoid

section HilbertSeriesAndGapPolynomial

variable (S : AddSubmonoid ℕ) (R : Type*) [Semiring R]

/-- The formal Hilbert series `H_S(X) = ∑_{s ∈ S} X^s` of an additive submonoid `S ≤ ℕ` over a
semiring `R`. -/
noncomputable def hilbertSeries : R⟦X⟧ :=
  PowerSeries.mk (Set.indicator (S : Set ℕ) fun _ ↦ (1 : R))

/-- Definitional unfolding of `AddSubmonoid.hilbertSeries`. -/
theorem hilbertSeries_def :
    S.hilbertSeries R = PowerSeries.mk (Set.indicator (S : Set ℕ) fun _ ↦ (1 : R)) := rfl

variable {S R}

/-- For `n ∈ S`, the `n`-th coefficient of `S.hilbertSeries R` is `1`. -/
@[simp, grind =]
theorem coeff_hilbertSeries_of_mem {n : ℕ} (hn : n ∈ S) :
    PowerSeries.coeff n (S.hilbertSeries R) = 1 := by
  rw [hilbertSeries_def, PowerSeries.coeff_mk, Set.indicator_of_mem hn]

/-- For `n ∉ S`, the `n`-th coefficient of `S.hilbertSeries R` is `0`. -/
@[simp, grind =]
theorem coeff_hilbertSeries_of_notMem {n : ℕ} (hn : n ∉ S) :
    PowerSeries.coeff n (S.hilbertSeries R) = 0 := by
  rw [hilbertSeries_def, PowerSeries.coeff_mk, Set.indicator_of_notMem hn]

/-- Coefficient formula for `S.hilbertSeries R` when membership in `S` is decidable. -/
theorem coeff_hilbertSeries (n : ℕ) [Decidable (n ∈ S)] :
    PowerSeries.coeff n (S.hilbertSeries R) = if n ∈ S then 1 else 0 := by
  by_cases hn : n ∈ S
  · simp [hn]
  · simp [hn]

variable (S R)

/-- Since `0 ∈ S`, the constant coefficient of `S.hilbertSeries R` is `1`. -/
@[simp, grind =]
theorem constantCoeff_hilbertSeries : PowerSeries.constantCoeff (S.hilbertSeries R) = 1 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, coeff_hilbertSeries_of_mem S.zero_mem]

/-- The Hilbert series of `⊤ : AddSubmonoid ℕ` is `∑_{n ≥ 0} X^n = PowerSeries.mk 1`. -/
@[simp, grind =]
theorem hilbertSeries_top : (⊤ : AddSubmonoid ℕ).hilbertSeries R = PowerSeries.mk 1 := by
  ext n
  simp

/-- Base change commutes with `hilbertSeries`. -/
theorem map_hilbertSeries {A : Type*} [Semiring A] (f : R →+* A) :
    PowerSeries.map f (S.hilbertSeries R) = S.hilbertSeries A := by
  ext n
  by_cases hn : n ∈ S
  · simp [hn]
  · simp [hn]

/-- The gap polynomial `Φ_S(X) = ∑_{g ∉ S} X^g` of a numerical semigroup `S`, guarded to `0` when
`S` is not a numerical semigroup. -/
noncomputable def gapPolynomial : Polynomial R :=
  by classical exact
    if h : S.IsNumericalSemigroup then
      ∑ g ∈ h.finite_numericalGaps.toFinset, Polynomial.X ^ g
    else 0

/-- Definitional unfolding of `AddSubmonoid.gapPolynomial` on a numerical semigroup. -/
theorem gapPolynomial_of_isNumericalSemigroup {S : AddSubmonoid ℕ} (hS : S.IsNumericalSemigroup) :
    S.gapPolynomial R = ∑ g ∈ hS.finite_numericalGaps.toFinset, Polynomial.X ^ g := by
  classical
  simp [gapPolynomial, hS]

/-- Definitional unfolding of `AddSubmonoid.gapPolynomial` when `S` is not a numerical
semigroup. -/
theorem gapPolynomial_of_not_isNumericalSemigroup {S : AddSubmonoid ℕ}
    (hS : ¬ S.IsNumericalSemigroup) :
    S.gapPolynomial R = 0 := by
  classical
  simp [gapPolynomial, hS]

/-- Definitional characterization of `AddSubmonoid.gapPolynomial`. -/
theorem gapPolynomial_def :
    S.gapPolynomial R =
      @dite _ S.IsNumericalSemigroup (Classical.propDecidable _)
        (fun h ↦ ∑ g ∈ h.finite_numericalGaps.toFinset, Polynomial.X ^ g) (fun _ ↦ 0) :=
  rfl

variable {S R}

/-- For a numerical semigroup `S`, the `n`-th coefficient of `S.gapPolynomial R` is `0` if
`n ∈ S` and `1` if `n ∉ S`. -/
@[simp, grind =]
theorem coeff_gapPolynomial (hS : S.IsNumericalSemigroup) (n : ℕ) [Decidable (n ∈ S)] :
    (S.gapPolynomial R).coeff n = if n ∈ S then 0 else 1 := by
  rw [gapPolynomial_of_isNumericalSemigroup R hS, ← Polynomial.lcoeff_apply, map_sum]
  simp only [Polynomial.lcoeff_apply, Polynomial.coeff_X_pow]
  by_cases hn : n ∈ S
  · simp [hn]
  · have hmem : n ∈ hS.finite_numericalGaps.toFinset := by simpa [mem_numericalGaps] using hn
    simp [hn, hmem]

/-- For a numerical semigroup `S` and `n ∈ S`, the `n`-th coefficient of `S.gapPolynomial R` is
`0`. -/
theorem coeff_gapPolynomial_of_mem (hS : S.IsNumericalSemigroup) {n : ℕ} (hn : n ∈ S) :
    (S.gapPolynomial R).coeff n = 0 := by
  classical
  simp [coeff_gapPolynomial hS, hn]

/-- For a numerical semigroup `S` and gap `n ∉ S`, the `n`-th coefficient of `S.gapPolynomial R`
is `1`. -/
theorem coeff_gapPolynomial_of_notMem (hS : S.IsNumericalSemigroup) {n : ℕ} (hn : n ∉ S) :
    (S.gapPolynomial R).coeff n = 1 := by
  classical
  simp [coeff_gapPolynomial hS, hn]

variable (R)

/-- The gap polynomial of `⊤ : AddSubmonoid ℕ` is `0`. -/
@[simp]
theorem gapPolynomial_top : (⊤ : AddSubmonoid ℕ).gapPolynomial R = 0 := by
  rw [gapPolynomial_of_isNumericalSemigroup R isNumericalSemigroup_top]
  simp

variable {R}

/-- Evaluating the gap polynomial of a numerical semigroup `S` at `1` gives `S.numericalGenus`. -/
theorem eval_one_gapPolynomial (hS : S.IsNumericalSemigroup) :
    (S.gapPolynomial R).eval 1 = (S.numericalGenus : R) := by
  let evalOne : Polynomial R →+ R :=
    { toFun := Polynomial.eval 1
      map_zero' := Polynomial.eval_zero
      map_add' := fun p q ↦ Polynomial.eval_add }
  rw [gapPolynomial_of_isNumericalSemigroup R hS]
  change evalOne (∑ g ∈ hS.finite_numericalGaps.toFinset, Polynomial.X ^ g) = _
  rw [map_sum]
  simp [evalOne, Polynomial.eval_X_pow, numericalGenus_def,
    Set.ncard_eq_toFinset_card _ hS.finite_numericalGaps]

/-- Base change commutes with `gapPolynomial`. -/
theorem map_gapPolynomial {A : Type*} [Semiring A] (f : R →+* A) (S : AddSubmonoid ℕ) :
    (S.gapPolynomial R).map f = S.gapPolynomial A := by
  by_cases hS : S.IsNumericalSemigroup
  · simp [gapPolynomial_of_isNumericalSemigroup, hS, Polynomial.map_sum]
  · simp [gapPolynomial_of_not_isNumericalSemigroup, hS]

/-- The `r`-th gap power sum `G_r(S) = ∑_{g ∉ S} g^r` of a numerical semigroup `S`, guarded to `0`
when `S` is not a numerical semigroup. -/
noncomputable def gapPowerSum (S : AddSubmonoid ℕ) (r : ℕ) : ℕ :=
  by classical exact
    if h : S.IsNumericalSemigroup then
      ∑ g ∈ h.finite_numericalGaps.toFinset, g ^ r
    else 0

/-- Definitional characterization of `AddSubmonoid.gapPowerSum`. -/
theorem gapPowerSum_def (S : AddSubmonoid ℕ) (r : ℕ) :
    S.gapPowerSum r =
      @dite _ S.IsNumericalSemigroup (Classical.propDecidable _)
        (fun h ↦ ∑ g ∈ h.finite_numericalGaps.toFinset, g ^ r) (fun _ ↦ 0) :=
  rfl

/-- Unfolding `S.gapPowerSum r` as a finite sum over `S.numericalGaps` when `S` is a numerical
semigroup. -/
theorem gapPowerSum_eq_sum (hS : S.IsNumericalSemigroup) (r : ℕ) :
    S.gapPowerSum r = ∑ g ∈ hS.finite_numericalGaps.toFinset, g ^ r := by
  classical
  simp [gapPowerSum, hS]

/-- When `S` is not a numerical semigroup, `S.gapPowerSum r` defaults to `0`. -/
theorem gapPowerSum_of_not_isNumericalSemigroup (hS : ¬ S.IsNumericalSemigroup) (r : ℕ) :
    S.gapPowerSum r = 0 := by
  classical
  simp [gapPowerSum, hS]

/-- The `0`-th gap power sum `G_0(S)` of a numerical semigroup `S` equals its genus
`S.numericalGenus`. -/
@[simp, grind =]
theorem gapPowerSum_zero (hS : S.IsNumericalSemigroup) :
    S.gapPowerSum 0 = S.numericalGenus := by
  rw [gapPowerSum_eq_sum hS, numericalGenus_def,
    Set.ncard_eq_toFinset_card _ hS.finite_numericalGaps]
  simp

/-- Every gap power sum of `⊤ : AddSubmonoid ℕ` vanishes. -/
@[simp, grind =]
theorem gapPowerSum_top (r : ℕ) : (⊤ : AddSubmonoid ℕ).gapPowerSum r = 0 := by
  rw [gapPowerSum_eq_sum isNumericalSemigroup_top]
  simp

end HilbertSeriesAndGapPolynomial

section HilbertNumerator

section RingIdentities

variable {R : Type*} [CommRing R] {S : AddSubmonoid ℕ}

/-- Fundamental partition identity in `R⟦X⟧`: `H_S(X) + Φ_S(X) = 1 / (1 - X)` for every
numerical semigroup `S`. -/
theorem hilbertSeries_add_coe_gapPolynomial (hS : S.IsNumericalSemigroup) :
    S.hilbertSeries R + (S.gapPolynomial R : R⟦X⟧) = PowerSeries.mk 1 := by
  ext n
  by_cases hn : n ∈ S
  · simp [hn, coeff_gapPolynomial_of_mem hS hn]
  · simp [hn, coeff_gapPolynomial_of_notMem hS hn]

/-- Multiplying by `1 - X`: `(1 - X) * H_S(X) = 1 - (1 - X) * Φ_S(X)` in `R⟦X⟧`. -/
theorem one_sub_X_mul_hilbertSeries (hS : S.IsNumericalSemigroup) :
    (1 - PowerSeries.X) * S.hilbertSeries R =
      1 - (1 - PowerSeries.X) * (S.gapPolynomial R : R⟦X⟧) := by
  calc
    (1 - PowerSeries.X) * S.hilbertSeries R
      = (1 - PowerSeries.X) * (PowerSeries.mk 1 - (S.gapPolynomial R : R⟦X⟧)) := by
        rw [← hilbertSeries_add_coe_gapPolynomial (R := R) hS, add_sub_cancel_right]
    _ = (1 - PowerSeries.X) * PowerSeries.mk 1 -
        (1 - PowerSeries.X) * (S.gapPolynomial R : R⟦X⟧) := by ring
    _ = 1 - (1 - PowerSeries.X) * (S.gapPolynomial R : R⟦X⟧) := by
        rw [mul_comm (1 - PowerSeries.X), PowerSeries.mk_one_mul_one_sub_eq_one]

variable (R)

/-- The Hilbert denominator polynomial `P_d(X) = ∏ i, (1 - X^{d i})` associated to a finite
family of degrees `d : ι → ℕ`. -/
noncomputable def hilbertDenominator {ι : Type*} [Fintype ι] (d : ι → ℕ) : Polynomial R :=
  ∏ i, (1 - Polynomial.X ^ d i)

/-- Definitional unfolding of `AddSubmonoid.hilbertDenominator`. -/
theorem hilbertDenominator_def {ι : Type*} [Fintype ι] (d : ι → ℕ) :
    hilbertDenominator R d = ∏ i, (1 - Polynomial.X ^ d i) := rfl

/-- Coercion of `hilbertDenominator R d` into `R⟦X⟧`. -/
theorem coe_hilbertDenominator {ι : Type*} [Fintype ι] (d : ι → ℕ) :
    ((hilbertDenominator R d : Polynomial R) : R⟦X⟧) = ∏ i, (1 - PowerSeries.X ^ d i) := by
  rw [hilbertDenominator_def, ← Polynomial.coeToPowerSeries.ringHom_apply, map_prod]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  simp

/-- Base change commutes with `hilbertDenominator`. -/
theorem map_hilbertDenominator {A : Type*} [CommRing A] (f : R →+* A) {ι : Type*} [Fintype ι]
    (d : ι → ℕ) :
    (hilbertDenominator R d).map f = hilbertDenominator A d := by
  simp [hilbertDenominator_def, Polynomial.map_prod]

/-- For a nonempty family `d : ι → ℕ`, `(hilbertDenominator R d).eval 1 = 0`. -/
theorem eval_one_hilbertDenominator {ι : Type*} [Fintype ι] [Nonempty ι] (d : ι → ℕ) :
    (hilbertDenominator R d).eval 1 = 0 := by
  obtain ⟨i₀⟩ := ‹Nonempty ι›
  rw [hilbertDenominator_def, Polynomial.eval_prod]
  exact Finset.prod_eq_zero (Finset.mem_univ i₀) (by simp)

/-- For a nonempty family `d : ι → ℕ`, `X - 1` divides `hilbertDenominator R d`. -/
theorem X_sub_one_dvd_hilbertDenominator {ι : Type*} [Fintype ι] [Nonempty ι] (d : ι → ℕ) :
    Polynomial.X - 1 ∣ hilbertDenominator R d :=
  Polynomial.dvd_iff_isRoot.mpr (eval_one_hilbertDenominator R d)

/-- For a nonempty family `d : ι → ℕ`, `1 - X` divides `hilbertDenominator R d`. -/
theorem one_sub_X_dvd_hilbertDenominator {ι : Type*} [Fintype ι] [Nonempty ι] (d : ι → ℕ) :
    1 - Polynomial.X ∣ hilbertDenominator R d := by
  rw [← neg_sub Polynomial.X 1, neg_dvd]
  exact X_sub_one_dvd_hilbertDenominator R d

end RingIdentities

variable {S : AddSubmonoid ℕ}

/-- The Hilbert numerator polynomial `Q_S(X) ∈ ℤ[X]` of a numerical semigroup `S` with respect to
a degree family `d : ι → ℕ`, defined so that
`(1 - X) * Q_S(X) = P_d(X) * (1 - (1 - X) * Φ_S(X))` and `(Q_S : R⟦X⟧) = P_d * H_S`. -/
noncomputable def hilbertNumerator (S : AddSubmonoid ℕ) {ι : Type*} [Fintype ι]
    (d : ι → ℕ) : Polynomial ℤ :=
  -(hilbertDenominator ℤ d /ₘ (Polynomial.X - 1)) - hilbertDenominator ℤ d * S.gapPolynomial ℤ

/-- Definitional unfolding of `AddSubmonoid.hilbertNumerator`. -/
theorem hilbertNumerator_def (S : AddSubmonoid ℕ) {ι : Type*} [Fintype ι] (d : ι → ℕ) :
    S.hilbertNumerator d =
      -(hilbertDenominator ℤ d /ₘ (Polynomial.X - 1)) -
        hilbertDenominator ℤ d * S.gapPolynomial ℤ :=
  rfl

/-- Polynomial relation `Q_S + P_d * Φ_S = -(P_d /ₘ (X - 1))`. -/
theorem hilbertNumerator_add_mul_gapPolynomial (S : AddSubmonoid ℕ) {ι : Type*} [Fintype ι]
    (d : ι → ℕ) :
    S.hilbertNumerator d + hilbertDenominator ℤ d * S.gapPolynomial ℤ =
      -(hilbertDenominator ℤ d /ₘ (Polynomial.X - 1)) := by
  rw [hilbertNumerator_def, sub_add_cancel]

/-- Polynomial identity `(1 - X) * Q_S(X) = P_d(X) * (1 - (1 - X) * Φ_S(X))` in `ℤ[X]`. -/
theorem one_sub_X_mul_hilbertNumerator (S : AddSubmonoid ℕ) {ι : Type*} [Fintype ι] [Nonempty ι]
    (d : ι → ℕ) :
    (1 - Polynomial.X) * S.hilbertNumerator d =
      hilbertDenominator ℤ d * (1 - (1 - Polynomial.X) * S.gapPolynomial ℤ) := by
  have hmul : (Polynomial.X - 1) * (hilbertDenominator ℤ d /ₘ (Polynomial.X - 1)) =
      hilbertDenominator ℤ d :=
    (Polynomial.mul_divByMonic_eq_iff_isRoot (R := ℤ)).mpr (eval_one_hilbertDenominator ℤ d)
  have hq : (1 - Polynomial.X) * (-(hilbertDenominator ℤ d /ₘ (Polynomial.X - 1))) =
      hilbertDenominator ℤ d := by
    calc
      (1 - Polynomial.X) * (-(hilbertDenominator ℤ d /ₘ (Polynomial.X - 1)))
        = (Polynomial.X - 1) * (hilbertDenominator ℤ d /ₘ (Polynomial.X - 1)) := by ring
      _ = hilbertDenominator ℤ d := hmul
  rw [hilbertNumerator_def, mul_sub, hq]
  ring

/-- In `ℤ⟦X⟧`, the Hilbert numerator satisfies `Q_S(X) = P_d(X) * H_S(X)`. -/
theorem coe_hilbertNumerator_eq_mul_hilbertSeries (hS : S.IsNumericalSemigroup) {ι : Type*}
    [Fintype ι] [Nonempty ι] (d : ι → ℕ) :
    ((S.hilbertNumerator d : Polynomial ℤ) : ℤ⟦X⟧) =
      (hilbertDenominator ℤ d : ℤ⟦X⟧) * S.hilbertSeries ℤ := by
  have hunit : IsUnit ((1 : ℤ⟦X⟧) - PowerSeries.X) :=
    PowerSeries.isUnit_iff_constantCoeff.mpr (by simp)
  apply hunit.mul_left_cancel
  have hpoly := congrArg (Polynomial.toPowerSeries (R := ℤ))
    (one_sub_X_mul_hilbertNumerator S d)
  simp only [Polynomial.coe_mul, Polynomial.coe_sub, Polynomial.coe_one, Polynomial.coe_X] at hpoly
  rw [hpoly, ← one_sub_X_mul_hilbertSeries (R := ℤ) hS]
  ring

/-- Over any commutative ring `R`, `Q_S(X)` mapped to `R[X]` satisfies `Q_S(X) = P_d(X) * H_S(X)`
in `R⟦X⟧`. -/
theorem coe_map_hilbertNumerator_eq_mul_hilbertSeries (R : Type*) [CommRing R]
    (hS : S.IsNumericalSemigroup) {ι : Type*} [Fintype ι] [Nonempty ι] (d : ι → ℕ) :
    (((S.hilbertNumerator d).map (Int.castRingHom R) : Polynomial R) : R⟦X⟧) =
      (hilbertDenominator R d : R⟦X⟧) * S.hilbertSeries R := by
  have h := congrArg (PowerSeries.map (Int.castRingHom R))
    (coe_hilbertNumerator_eq_mul_hilbertSeries hS d)
  rw [map_mul, ← Polynomial.polynomial_map_coe, ← Polynomial.polynomial_map_coe,
    map_hilbertDenominator, map_hilbertSeries] at h
  exact h

/-- Uniqueness characterization of `S.hilbertNumerator d`: any `Q : ℤ[X]` coercing to
`P_d * H_S` in `ℤ⟦X⟧` equals `S.hilbertNumerator d`. -/
theorem eq_hilbertNumerator_of_coe_eq (hS : S.IsNumericalSemigroup) {ι : Type*} [Fintype ι]
    [Nonempty ι] {d : ι → ℕ} {Q : Polynomial ℤ}
    (hQ : (Q : ℤ⟦X⟧) = (hilbertDenominator ℤ d : ℤ⟦X⟧) * S.hilbertSeries ℤ) :
    Q = S.hilbertNumerator d :=
  Polynomial.coe_injective ℤ (hQ.trans (coe_hilbertNumerator_eq_mul_hilbertSeries hS d).symm)

/-- When all degrees `d i` are positive, `(S.hilbertNumerator d).coeff 0 = 1`. -/
theorem coeff_zero_hilbertNumerator (hS : S.IsNumericalSemigroup) {ι : Type*} [Fintype ι]
    [Nonempty ι] {d : ι → ℕ} (hd : ∀ i, 0 < d i) :
    (S.hilbertNumerator d).coeff 0 = 1 := by
  have h0 := congrArg (PowerSeries.coeff 0) (coe_hilbertNumerator_eq_mul_hilbertSeries hS d)
  rw [Polynomial.coeff_coe, PowerSeries.coeff_zero_eq_constantCoeff_apply, map_mul,
    constantCoeff_hilbertSeries, mul_one, Polynomial.constantCoeff_coe, hilbertDenominator_def,
    Polynomial.coeff_zero_prod] at h0
  have hprod : ∏ i, (1 - Polynomial.X ^ d i : Polynomial ℤ).coeff 0 = 1 := by
    refine Finset.prod_eq_one fun i _ ↦ ?_
    have h0d : 0 ≠ d i := (hd i).ne
    simp [h0d]
  rw [hprod] at h0
  exact h0

/-- When all degrees `d i` are positive, `(S.hilbertNumerator d).eval 0 = 1`. -/
theorem eval_zero_hilbertNumerator (hS : S.IsNumericalSemigroup) {ι : Type*} [Fintype ι]
    [Nonempty ι] {d : ι → ℕ} (hd : ∀ i, 0 < d i) :
    (S.hilbertNumerator d).eval 0 = 1 := by
  rw [← Polynomial.coeff_zero_eq_eval_zero, coeff_zero_hilbertNumerator hS hd]

/-- When `1 < Fintype.card ι`, `(S.hilbertNumerator d).eval 1 = 0`. -/
theorem eval_one_hilbertNumerator (S : AddSubmonoid ℕ) {ι : Type*} [Fintype ι]
    (hc : 1 < Fintype.card ι) (d : ι → ℕ) :
    (S.hilbertNumerator d).eval 1 = 0 := by
  classical
  have hne : Nonempty ι := Fintype.card_pos_iff.mp (by omega)
  obtain ⟨i, j, hij⟩ := Fintype.one_lt_card_iff.mp hc
  have hdvd_one_sub : ∀ k, 1 - Polynomial.X ∣ (1 - Polynomial.X ^ d k : Polynomial ℤ) := by
    intro k
    have : (1 - Polynomial.X ^ d k : Polynomial ℤ) = 1 ^ d k - Polynomial.X ^ d k := by simp
    rw [this]
    exact sub_dvd_pow_sub_pow 1 Polynomial.X (d k)
  have hdvd2 : (1 - Polynomial.X) ^ 2 ∣ hilbertDenominator ℤ d := by
    rw [sq, hilbertDenominator_def]
    have h1 := Finset.mul_prod_erase Finset.univ
      (fun k ↦ (1 - Polynomial.X ^ d k : Polynomial ℤ)) (Finset.mem_univ i)
    have h2 := Finset.mul_prod_erase (Finset.univ.erase i)
      (fun k ↦ (1 - Polynomial.X ^ d k : Polynomial ℤ))
      (Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ j⟩)
    rw [← h1, ← h2, ← mul_assoc]
    exact dvd_mul_of_dvd_left (mul_dvd_mul (hdvd_one_sub i) (hdvd_one_sub j)) _
  obtain ⟨P, hP⟩ := hdvd2
  have hmul := one_sub_X_mul_hilbertNumerator S d
  rw [hP] at hmul
  have hnz : (1 - Polynomial.X : Polynomial ℤ) ≠ 0 := by
    intro h0
    have := congrArg (Polynomial.eval 0) h0
    simp at this
  have hQ : S.hilbertNumerator d =
      (1 - Polynomial.X) * P * (1 - (1 - Polynomial.X) * S.gapPolynomial ℤ) := by
    apply mul_left_cancel₀ hnz
    calc
      (1 - Polynomial.X) * S.hilbertNumerator d
        = (1 - Polynomial.X) ^ 2 * P * (1 - (1 - Polynomial.X) * S.gapPolynomial ℤ) := hmul
      _ = (1 - Polynomial.X) *
          ((1 - Polynomial.X) * P * (1 - (1 - Polynomial.X) * S.gapPolynomial ℤ)) := by ring
  rw [hQ]
  simp

/-- For `S = ⊤` and a single generator of degree `1`, the Hilbert numerator is `1`. -/
@[simp]
theorem hilbertNumerator_top_fin_one :
    (⊤ : AddSubmonoid ℕ).hilbertNumerator (fun _ : Fin 1 ↦ 1) = 1 := by
  apply (eq_hilbertNumerator_of_coe_eq isNumericalSemigroup_top (Q := 1) _).symm
  rw [coe_hilbertDenominator, hilbertSeries_top, Fin.prod_univ_one, pow_one, mul_comm,
    PowerSeries.mk_one_mul_one_sub_eq_one, Polynomial.coe_one]

end HilbertNumerator

section AlternatingSyzygyPowerSums

/-- The `r`-th alternating syzygy power sum `C_r(S) = ∑_{n ≥ 0} n^r [z^n](1 - Q_S(z))`. -/
noncomputable def alternatingSyzygyPowerSum (S : AddSubmonoid ℕ) {ι : Type*} [Fintype ι]
    (d : ι → ℕ) (r : ℕ) : ℤ :=
  (1 - S.hilbertNumerator d).sum fun n c ↦ c * (n : ℤ) ^ r

/-- Definitional unfolding of `AddSubmonoid.alternatingSyzygyPowerSum`. -/
theorem alternatingSyzygyPowerSum_def (S : AddSubmonoid ℕ) {ι : Type*} [Fintype ι]
    (d : ι → ℕ) (r : ℕ) :
    S.alternatingSyzygyPowerSum d r =
      (1 - S.hilbertNumerator d).sum fun n c ↦ c * (n : ℤ) ^ r := rfl

/-- Support-sum form of `alternatingSyzygyPowerSum`. -/
theorem alternatingSyzygyPowerSum_eq_sum_support (S : AddSubmonoid ℕ) {ι : Type*} [Fintype ι]
    (d : ι → ℕ) (r : ℕ) :
    S.alternatingSyzygyPowerSum d r =
      ∑ n ∈ (1 - S.hilbertNumerator d).support,
        (1 - S.hilbertNumerator d).coeff n * (n : ℤ) ^ r := by
  rw [alternatingSyzygyPowerSum_def, Polynomial.sum_def]

/-- Range-sum form of `alternatingSyzygyPowerSum` for any strict upper bound `N` on
`(1 - S.hilbertNumerator d).natDegree`. -/
theorem alternatingSyzygyPowerSum_eq_sum_range (S : AddSubmonoid ℕ) {ι : Type*} [Fintype ι]
    (d : ι → ℕ) (r : ℕ) {N : ℕ} (hN : (1 - S.hilbertNumerator d).natDegree < N) :
    S.alternatingSyzygyPowerSum d r =
      ∑ n ∈ Finset.range N, (1 - S.hilbertNumerator d).coeff n * (n : ℤ) ^ r := by
  rw [alternatingSyzygyPowerSum_eq_sum_support]
  refine Finset.sum_subset (fun n hn ↦ Finset.mem_range.mpr ?_) (fun n _ hn ↦ ?_)
  · exact (Polynomial.le_natDegree_of_mem_supp _ hn).trans_lt hN
  · rw [Polynomial.notMem_support_iff.mp hn, zero_mul]

/-- Graded-syzygy resolution bridge: if `1 - Q_S(X)` is written as an alternating sum of
graded Betti monomials `∑_{i=1}^{m-1} (-1)^{i-1} ∑_{j=0}^{β_i - 1} X^{C_{i,j}}`, then
`C_r(S) = ∑_{i=1}^{m-1} (-1)^{i-1} ∑_{j=0}^{β_i - 1} C_{i,j}^r`. -/
theorem alternatingSyzygyPowerSum_eq_sum_resolution (S : AddSubmonoid ℕ) {ι : Type*} [Fintype ι]
    (d : ι → ℕ) (r m : ℕ) (β : ℕ → ℕ) (C : ℕ → ℕ → ℕ)
    (hres : 1 - S.hilbertNumerator d =
      ∑ i ∈ Finset.Icc 1 (m - 1),
        (-1 : Polynomial ℤ) ^ (i - 1) * ∑ j ∈ Finset.range (β i), Polynomial.X ^ C i j) :
    S.alternatingSyzygyPowerSum d r =
      ∑ i ∈ Finset.Icc 1 (m - 1),
        (-1 : ℤ) ^ (i - 1) * ∑ j ∈ Finset.range (β i), (C i j : ℤ) ^ r := by
  let N : ℕ :=
    max ((1 - S.hilbertNumerator d).natDegree + 1)
      ((Finset.Icc 1 (m - 1)).sup (fun i ↦ (Finset.range (β i)).sup (fun j ↦ C i j)) + 1)
  have hN1 : (1 - S.hilbertNumerator d).natDegree < N := by omega
  rw [alternatingSyzygyPowerSum_eq_sum_range S d r hN1, hres]
  have hcoeff_sum : ∀ (n : ℕ) (s : Finset ℕ) (f : ℕ → Polynomial ℤ),
      (∑ k ∈ s, f k).coeff n = ∑ k ∈ s, (f k).coeff n := fun n s f ↦ by
    rw [← Polynomial.lcoeff_apply, map_sum]
    rfl
  simp_rw [hcoeff_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  have hpow : (-1 : Polynomial ℤ) ^ (i - 1) = Polynomial.C ((-1 : ℤ) ^ (i - 1)) := by simp
  simp_rw [hpow, Polynomial.coeff_C_mul, hcoeff_sum, Polynomial.coeff_X_pow, Finset.mul_sum,
    Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hlt : C i j < N := by
    have hsup1 : C i j ≤ (Finset.range (β i)).sup (fun j ↦ C i j) := Finset.le_sup hj
    have hsup2 : (Finset.range (β i)).sup (fun j ↦ C i j) ≤
        (Finset.Icc 1 (m - 1)).sup (fun i ↦ (Finset.range (β i)).sup (fun j ↦ C i j)) :=
      Finset.le_sup (f := fun i ↦ (Finset.range (β i)).sup (fun j ↦ C i j)) hi
    omega
  have hsum_single :
      (∑ n ∈ Finset.range N,
        (-1 : ℤ) ^ (i - 1) * (if n = C i j then (1 : ℤ) else 0) * (n : ℤ) ^ r) =
      (-1 : ℤ) ^ (i - 1) * (C i j : ℤ) ^ r := by
    rw [Finset.sum_eq_single (C i j)]
    · simp
    · intro n _ hne
      simp [hne]
    · intro hnot
      exact absurd (Finset.mem_range.mpr hlt) hnot
  simpa [mul_assoc] using hsum_single

/-- Fel's normalized syzygy coefficient `K_p(S)` for a family of generator degrees `d : ι → ℕ`
with `m = Fintype.card ι`:
`K_p(S) = C_{m+p}(S) / ((-1)^m * (∏ i, d i) * ((m + p)! / p!))`. -/
noncomputable def felSyzygyCoeff (S : AddSubmonoid ℕ) {ι : Type*} [Fintype ι]
    (d : ι → ℕ) (p : ℕ) : ℚ :=
  (S.alternatingSyzygyPowerSum d (Fintype.card ι + p) : ℚ) /
    ((-1 : ℚ) ^ Fintype.card ι * (∏ i, (d i : ℚ)) *
      ((Nat.factorial (Fintype.card ι + p) : ℚ) / (Nat.factorial p : ℚ)))

/-- Definitional unfolding of `AddSubmonoid.felSyzygyCoeff`. -/
theorem felSyzygyCoeff_def (S : AddSubmonoid ℕ) {ι : Type*} [Fintype ι] (d : ι → ℕ) (p : ℕ) :
    S.felSyzygyCoeff d p =
      (S.alternatingSyzygyPowerSum d (Fintype.card ι + p) : ℚ) /
        ((-1 : ℚ) ^ Fintype.card ι * (∏ i, (d i : ℚ)) *
          ((Nat.factorial (Fintype.card ι + p) : ℚ) / (Nat.factorial p : ℚ))) :=
  rfl

/-- Multiplicative relation between `alternatingSyzygyPowerSum` and `felSyzygyCoeff` when every
degree `d i` is positive. -/
theorem alternatingSyzygyPowerSum_add_eq_felSyzygyCoeff (S : AddSubmonoid ℕ) {ι : Type*}
    [Fintype ι] {d : ι → ℕ} (hd : ∀ i, 0 < d i) (p : ℕ) :
    (S.alternatingSyzygyPowerSum d (Fintype.card ι + p) : ℚ) =
      (-1 : ℚ) ^ Fintype.card ι * (∏ i, (d i : ℚ)) *
        ((Nat.factorial (Fintype.card ι + p) : ℚ) / (Nat.factorial p : ℚ)) *
        S.felSyzygyCoeff d p := by
  rw [felSyzygyCoeff_def]
  have hprod_ne : (∏ i, (d i : ℚ)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun i _ ↦ Nat.cast_ne_zero.mpr (hd i).ne'
  have hfact1 : (Nat.factorial (Fintype.card ι + p) : ℚ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hfact2 : (Nat.factorial p : ℚ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hden : (-1 : ℚ) ^ Fintype.card ι * (∏ i, (d i : ℚ)) *
      ((Nat.factorial (Fintype.card ι + p) : ℚ) / (Nat.factorial p : ℚ)) ≠ 0 := by
    refine mul_ne_zero (mul_ne_zero (pow_ne_zero _ (by norm_num)) hprod_ne)
      (div_ne_zero hfact1 hfact2)
  field_simp [hden]

end AlternatingSyzygyPowerSums

section ExponentialSpecialization

/-- Coefficient extraction for `1 - Q_S(e^X)`:
`coeff n (1 - Q_S(e^X)) = C_n(S) / n!`. -/
theorem coeff_one_sub_hilbertNumerator_exp (S : AddSubmonoid ℕ) {ι : Type*} [Fintype ι]
    (d : ι → ℕ) (n : ℕ) :
    PowerSeries.coeff n
        (1 - Polynomial.expSubst ℚ ((S.hilbertNumerator d).map (Int.castRingHom ℚ))) =
      (S.alternatingSyzygyPowerSum d n : ℚ) / (Nat.factorial n : ℚ) := by
  have hsub : (1 : ℚ⟦X⟧) -
      Polynomial.expSubst ℚ ((S.hilbertNumerator d).map (Int.castRingHom ℚ)) =
      Polynomial.expSubst ℚ ((1 - S.hilbertNumerator d).map (Int.castRingHom ℚ)) := by
    simp [map_sub, map_one, Polynomial.map_sub, Polynomial.map_one]
  rw [hsub, Polynomial.coeff_expSubst, Algebra.algebraMap_self, RingHom.id_apply,
    one_div, ← div_eq_mul_inv]
  congr 1
  rw [alternatingSyzygyPowerSum_def, Polynomial.sum_def, Polynomial.sum_def]
  have hsupp : ((1 - S.hilbertNumerator d).map (Int.castRingHom ℚ)).support =
      (1 - S.hilbertNumerator d).support :=
    Polynomial.support_map_of_injective _ Int.cast_injective
  rw [hsupp, Int.cast_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  simp only [Polynomial.coeff_map, eq_intCast, Int.cast_mul, Int.cast_pow, Int.cast_natCast]

/-- Coefficient extraction for the gap polynomial exponential specialization `Φ_S(e^X)`:
`coeff n (Φ_S(e^X)) = G_n(S) / n!`. -/
theorem coeff_gapPolynomial_exp {S : AddSubmonoid ℕ} (hS : S.IsNumericalSemigroup) (n : ℕ) :
    PowerSeries.coeff n (Polynomial.expSubst ℚ (S.gapPolynomial ℚ)) =
      (S.gapPowerSum n : ℚ) / (Nat.factorial n : ℚ) := by
  rw [Polynomial.coeff_expSubst, Algebra.algebraMap_self, RingHom.id_apply, one_div,
    ← div_eq_mul_inv]
  congr 1
  rw [← map_gapPolynomial (Int.castRingHom ℚ) S, Polynomial.sum_def,
    Polynomial.support_map_of_injective _ Int.cast_injective]
  have hgap : (S.gapPolynomial ℤ).sum (fun k c ↦ c * (k : ℤ) ^ n) = (S.gapPowerSum n : ℤ) := by
    rw [gapPolynomial_of_isNumericalSemigroup ℤ hS, gapPowerSum_eq_sum hS, Polynomial.sum_def]
    have hcoeff_sum : ∀ (k : ℕ),
        (∑ g ∈ hS.finite_numericalGaps.toFinset, (Polynomial.X : Polynomial ℤ) ^ g).coeff k =
          ∑ g ∈ hS.finite_numericalGaps.toFinset, ((Polynomial.X : Polynomial ℤ) ^ g).coeff k := by
      intro k
      rw [← Polynomial.lcoeff_apply, map_sum]
      rfl
    have hsupp :
        (∑ g ∈ hS.finite_numericalGaps.toFinset, (Polynomial.X : Polynomial ℤ) ^ g).support =
          hS.finite_numericalGaps.toFinset := by
      ext k
      simp only [Polynomial.mem_support_iff, hcoeff_sum, Polynomial.coeff_X_pow]
      by_cases hk : k ∈ hS.finite_numericalGaps.toFinset
      · simp [hk]
      · simp [hk]
    rw [hsupp, Nat.cast_sum]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    rw [hcoeff_sum]
    simp [Polynomial.coeff_X_pow, hk]
  rw [← Int.cast_natCast (S.gapPowerSum n), ← hgap, Polynomial.sum_def, Int.cast_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  simp only [Polynomial.coeff_map, eq_intCast, Int.cast_mul, Int.cast_pow, Int.cast_natCast]

/-- Exponential specialization of the Hilbert denominator `P_d(e^X)` in `ℚ⟦X⟧`. -/
theorem expSubst_hilbertDenominator {ι : Type*} [Fintype ι] (d : ι → ℕ) :
    Polynomial.expSubst ℚ (hilbertDenominator ℚ d) =
      (-1 : ℚ⟦X⟧) ^ Fintype.card ι * PowerSeries.C (∏ i, (d i : ℚ)) *
        PowerSeries.X ^ Fintype.card ι *
        PaperLib.PowerSeries.felGenSeries (fun i ↦ (d i : ℚ)) := by
  rw [hilbertDenominator_def, map_prod]
  have hflip :
      (∏ i : ι, Polynomial.expSubst ℚ (1 - Polynomial.X ^ d i)) =
        (-1 : ℚ⟦X⟧) ^ Fintype.card ι *
          ∏ i : ι, (PowerSeries.rescale (d i : ℚ) (PowerSeries.exp ℚ) - 1) := by
    have hterm : ∀ i : ι,
        Polynomial.expSubst ℚ (1 - Polynomial.X ^ d i) =
          (-1 : ℚ⟦X⟧) * (PowerSeries.rescale (d i : ℚ) (PowerSeries.exp ℚ) - 1) := by
      intro i
      simp only [map_sub, map_one, map_pow, Polynomial.expSubst_X,
        PowerSeries.exp_pow_eq_rescale_exp]
      ring
    simp_rw [hterm, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ]
  rw [hflip, ← PaperLib.PowerSeries.prod_rescale_X_mul_felGenSeries]
  ring

/-- Fundamental exponential specialization identity in `ℚ⟦X⟧` for any nonempty family
`d : ι → ℕ`:
`1 - Q_S(e^X) = 1 + (-1)^m π_m (X^{m-1} felShiftedGenSeries d + X^m felGenSeries d * Φ_S(e^X))`.
-/
theorem one_sub_hilbertNumerator_exp_eq (S : AddSubmonoid ℕ) {ι : Type*} [Fintype ι] [Nonempty ι]
    (d : ι → ℕ) :
    1 - Polynomial.expSubst ℚ ((S.hilbertNumerator d).map (Int.castRingHom ℚ)) =
      1 + (-1 : ℚ⟦X⟧) ^ Fintype.card ι * PowerSeries.C (∏ i, (d i : ℚ)) *
        (PowerSeries.X ^ (Fintype.card ι - 1) *
          PaperLib.PowerSeries.felShiftedGenSeries (fun i ↦ (d i : ℚ)) +
          PowerSeries.X ^ Fintype.card ι *
            PaperLib.PowerSeries.felGenSeries (fun i ↦ (d i : ℚ)) *
            Polynomial.expSubst ℚ (S.gapPolynomial ℚ)) := by
  have hm_pos : 1 ≤ Fintype.card ι := Fintype.card_pos
  have hmul : (1 - Polynomial.X) * (1 - S.hilbertNumerator d) =
      (1 - Polynomial.X) - hilbertDenominator ℤ d +
        (1 - Polynomial.X) * hilbertDenominator ℤ d * S.gapPolynomial ℤ := by
    have h := one_sub_X_mul_hilbertNumerator S d
    linear_combination -h
  have hq := congrArg (Polynomial.expSubst ℚ ∘ Polynomial.map (Int.castRingHom ℚ)) hmul
  simp only [Function.comp_apply, Polynomial.map_mul, Polynomial.map_sub, Polynomial.map_add,
    Polynomial.map_one, Polynomial.map_X, map_hilbertDenominator, map_gapPolynomial,
    map_mul, map_sub, map_add, map_one, Polynomial.expSubst_X] at hq
  rw [expSubst_hilbertDenominator] at hq
  have hexp : (1 : ℚ⟦X⟧) - PowerSeries.exp ℚ =
      -(PowerSeries.X * PaperLib.PowerSeries.dividedExp ℚ) := by
    rw [PaperLib.PowerSeries.X_mul_dividedExp_eq_exp_sub_one]
    ring
  rw [hexp] at hq
  have hXpow : (PowerSeries.X : ℚ⟦X⟧) ^ Fintype.card ι =
      PowerSeries.X * PowerSeries.X ^ (Fintype.card ι - 1) := by
    conv_lhs => rw [← Nat.sub_add_cancel hm_pos, pow_add, pow_one, mul_comm]
  apply PowerSeries.X_mul_cancel
  have hB := PaperLib.PowerSeries.dividedExp_mul_bernoulliPowerSeries ℚ
  have hShifted : PaperLib.PowerSeries.felShiftedGenSeries (fun i ↦ (d i : ℚ)) =
      bernoulliPowerSeries ℚ * PaperLib.PowerSeries.felGenSeries (fun i ↦ (d i : ℚ)) :=
    PaperLib.PowerSeries.felShiftedGenSeries_def _
  have hmult := congrArg (· * (-bernoulliPowerSeries ℚ)) hq
  have hLHS :
      -(PowerSeries.X * PaperLib.PowerSeries.dividedExp ℚ) *
          (1 - Polynomial.expSubst ℚ ((S.hilbertNumerator d).map (Int.castRingHom ℚ))) *
          (-bernoulliPowerSeries ℚ) =
        PowerSeries.X *
          (1 - Polynomial.expSubst ℚ ((S.hilbertNumerator d).map (Int.castRingHom ℚ))) := by
    calc
      -(PowerSeries.X * PaperLib.PowerSeries.dividedExp ℚ) *
          (1 - Polynomial.expSubst ℚ ((S.hilbertNumerator d).map (Int.castRingHom ℚ))) *
          (-bernoulliPowerSeries ℚ)
        = PowerSeries.X * (PaperLib.PowerSeries.dividedExp ℚ * bernoulliPowerSeries ℚ) *
            (1 - Polynomial.expSubst ℚ ((S.hilbertNumerator d).map (Int.castRingHom ℚ))) := by
          ring
      _ = PowerSeries.X *
            (1 - Polynomial.expSubst ℚ ((S.hilbertNumerator d).map (Int.castRingHom ℚ))) := by
          rw [hB, mul_one]
  have hRHS :
      (-(PowerSeries.X * PaperLib.PowerSeries.dividedExp ℚ) -
          (-1 : ℚ⟦X⟧) ^ Fintype.card ι * PowerSeries.C (∏ i, (d i : ℚ)) *
            PowerSeries.X ^ Fintype.card ι *
            PaperLib.PowerSeries.felGenSeries (fun i ↦ (d i : ℚ)) +
          -(PowerSeries.X * PaperLib.PowerSeries.dividedExp ℚ) *
            ((-1 : ℚ⟦X⟧) ^ Fintype.card ι * PowerSeries.C (∏ i, (d i : ℚ)) *
              PowerSeries.X ^ Fintype.card ι *
              PaperLib.PowerSeries.felGenSeries (fun i ↦ (d i : ℚ))) *
            Polynomial.expSubst ℚ (S.gapPolynomial ℚ)) *
          (-bernoulliPowerSeries ℚ) =
        PowerSeries.X *
          (1 + (-1 : ℚ⟦X⟧) ^ Fintype.card ι * PowerSeries.C (∏ i, (d i : ℚ)) *
            (PowerSeries.X ^ (Fintype.card ι - 1) *
              PaperLib.PowerSeries.felShiftedGenSeries (fun i ↦ (d i : ℚ)) +
              PowerSeries.X ^ Fintype.card ι *
                PaperLib.PowerSeries.felGenSeries (fun i ↦ (d i : ℚ)) *
                Polynomial.expSubst ℚ (S.gapPolynomial ℚ))) := by
    calc
      (-(PowerSeries.X * PaperLib.PowerSeries.dividedExp ℚ) -
          (-1 : ℚ⟦X⟧) ^ Fintype.card ι * PowerSeries.C (∏ i, (d i : ℚ)) *
            PowerSeries.X ^ Fintype.card ι *
            PaperLib.PowerSeries.felGenSeries (fun i ↦ (d i : ℚ)) +
          -(PowerSeries.X * PaperLib.PowerSeries.dividedExp ℚ) *
            ((-1 : ℚ⟦X⟧) ^ Fintype.card ι * PowerSeries.C (∏ i, (d i : ℚ)) *
              PowerSeries.X ^ Fintype.card ι *
              PaperLib.PowerSeries.felGenSeries (fun i ↦ (d i : ℚ))) *
            Polynomial.expSubst ℚ (S.gapPolynomial ℚ)) *
          (-bernoulliPowerSeries ℚ)
        = PowerSeries.X * (PaperLib.PowerSeries.dividedExp ℚ * bernoulliPowerSeries ℚ) +
            (-1 : ℚ⟦X⟧) ^ Fintype.card ι * PowerSeries.C (∏ i, (d i : ℚ)) *
              (PowerSeries.X ^ Fintype.card ι *
                (bernoulliPowerSeries ℚ *
                  PaperLib.PowerSeries.felGenSeries (fun i ↦ (d i : ℚ)))) +
            PowerSeries.X * (PaperLib.PowerSeries.dividedExp ℚ * bernoulliPowerSeries ℚ) *
              ((-1 : ℚ⟦X⟧) ^ Fintype.card ι * PowerSeries.C (∏ i, (d i : ℚ)) *
                PowerSeries.X ^ Fintype.card ι *
                PaperLib.PowerSeries.felGenSeries (fun i ↦ (d i : ℚ)) *
                Polynomial.expSubst ℚ (S.gapPolynomial ℚ)) := by ring
      _ = PowerSeries.X +
            (-1 : ℚ⟦X⟧) ^ Fintype.card ι * PowerSeries.C (∏ i, (d i : ℚ)) *
              (PowerSeries.X * PowerSeries.X ^ (Fintype.card ι - 1) *
                PaperLib.PowerSeries.felShiftedGenSeries (fun i ↦ (d i : ℚ))) +
            PowerSeries.X *
              ((-1 : ℚ⟦X⟧) ^ Fintype.card ι * PowerSeries.C (∏ i, (d i : ℚ)) *
                PowerSeries.X ^ Fintype.card ι *
                PaperLib.PowerSeries.felGenSeries (fun i ↦ (d i : ℚ)) *
                Polynomial.expSubst ℚ (S.gapPolynomial ℚ)) := by
          rw [hB, mul_one, hXpow, ← hShifted]
      _ = PowerSeries.X *
            (1 + (-1 : ℚ⟦X⟧) ^ Fintype.card ι * PowerSeries.C (∏ i, (d i : ℚ)) *
              (PowerSeries.X ^ (Fintype.card ι - 1) *
                PaperLib.PowerSeries.felShiftedGenSeries (fun i ↦ (d i : ℚ)) +
                PowerSeries.X ^ Fintype.card ι *
                  PaperLib.PowerSeries.felGenSeries (fun i ↦ (d i : ℚ)) *
                  Polynomial.expSubst ℚ (S.gapPolynomial ℚ))) := by ring
  exact hLHS.symm.trans (hmult.trans hRHS)

end ExponentialSpecialization

section LowDegreeSyzygies

/-- For `S = ⊤` with a single generator of degree `1`, all alternating syzygy power sums vanish.
-/
@[simp]
theorem alternatingSyzygyPowerSum_top_fin_one (r : ℕ) :
    (⊤ : AddSubmonoid ℕ).alternatingSyzygyPowerSum (fun _ : Fin 1 ↦ 1) r = 0 := by
  simp [alternatingSyzygyPowerSum_def]

private lemma coeff_X_pow_mul_lt {k n : ℕ} (hk : n < k) (f : ℚ⟦X⟧) :
    PowerSeries.coeff n (PowerSeries.X ^ k * f) = 0 := by
  have h := PowerSeries.coeff_X_pow_mul' (R := ℚ) f k n
  simpa [hk.not_ge] using h

private lemma coeff_bernoulli_term_eq_zero_of_lt {ι : Type*} [Fintype ι] (d : ι → ℕ) {r : ℕ}
    (hr : r < Fintype.card ι - 1) :
    PowerSeries.coeff r
        ((-1 : ℚ⟦X⟧) ^ Fintype.card ι * PowerSeries.C (∏ i, (d i : ℚ)) *
          (PowerSeries.X ^ (Fintype.card ι - 1) *
            PaperLib.PowerSeries.felShiftedGenSeries (fun i ↦ (d i : ℚ)))) = 0 := by
  have hassoc :
      (-1 : ℚ⟦X⟧) ^ Fintype.card ι * PowerSeries.C (∏ i, (d i : ℚ)) *
          (PowerSeries.X ^ (Fintype.card ι - 1) *
            PaperLib.PowerSeries.felShiftedGenSeries (fun i ↦ (d i : ℚ))) =
        PowerSeries.X ^ (Fintype.card ι - 1) *
          ((-1 : ℚ⟦X⟧) ^ Fintype.card ι * PowerSeries.C (∏ i, (d i : ℚ)) *
            PaperLib.PowerSeries.felShiftedGenSeries (fun i ↦ (d i : ℚ))) := by ring
  rw [hassoc, coeff_X_pow_mul_lt hr]

private lemma coeff_gap_term_eq_zero_of_lt (S : AddSubmonoid ℕ) {ι : Type*} [Fintype ι]
    (d : ι → ℕ) {r : ℕ} (hr : r < Fintype.card ι) :
    PowerSeries.coeff r
        ((-1 : ℚ⟦X⟧) ^ Fintype.card ι * PowerSeries.C (∏ i, (d i : ℚ)) *
          (PowerSeries.X ^ Fintype.card ι *
            PaperLib.PowerSeries.felGenSeries (fun i ↦ (d i : ℚ)) *
            Polynomial.expSubst ℚ (S.gapPolynomial ℚ))) = 0 := by
  have hassoc :
      (-1 : ℚ⟦X⟧) ^ Fintype.card ι * PowerSeries.C (∏ i, (d i : ℚ)) *
          (PowerSeries.X ^ Fintype.card ι *
            PaperLib.PowerSeries.felGenSeries (fun i ↦ (d i : ℚ)) *
            Polynomial.expSubst ℚ (S.gapPolynomial ℚ)) =
        PowerSeries.X ^ Fintype.card ι *
          ((-1 : ℚ⟦X⟧) ^ Fintype.card ι * PowerSeries.C (∏ i, (d i : ℚ)) *
            PaperLib.PowerSeries.felGenSeries (fun i ↦ (d i : ℚ)) *
            Polynomial.expSubst ℚ (S.gapPolynomial ℚ)) := by ring
  rw [hassoc, coeff_X_pow_mul_lt hr]

/-- **Fel's `C_0` identity**: whenever `2 ≤ Fintype.card ι`, `S.alternatingSyzygyPowerSum d 0 = 1`.
-/
theorem alternatingSyzygyPowerSum_zero (S : AddSubmonoid ℕ) {ι : Type*} [Fintype ι]
    (hm : 2 ≤ Fintype.card ι) (d : ι → ℕ) :
    S.alternatingSyzygyPowerSum d 0 = 1 := by
  have hne : Nonempty ι := Fintype.card_pos_iff.mp (by omega)
  have hc := congrArg (PowerSeries.coeff 0) (one_sub_hilbertNumerator_exp_eq S d)
  rw [coeff_one_sub_hilbertNumerator_exp] at hc
  simp only [Nat.factorial_zero, Nat.cast_one, div_one, map_add, PowerSeries.coeff_one,
    ↓reduceIte, mul_add] at hc
  rw [coeff_bernoulli_term_eq_zero_of_lt d (by omega),
    coeff_gap_term_eq_zero_of_lt S d (by omega), add_zero, add_zero] at hc
  exact Int.cast_injective hc

/-- **Fel's vanishing identity**: for `1 ≤ r ≤ Fintype.card ι - 2`,
`S.alternatingSyzygyPowerSum d r = 0`. -/
theorem alternatingSyzygyPowerSum_eq_zero_of_le (S : AddSubmonoid ℕ) {ι : Type*} [Fintype ι]
    {d : ι → ℕ} {r : ℕ} (hr1 : 1 ≤ r) (hr2 : r ≤ Fintype.card ι - 2) :
    S.alternatingSyzygyPowerSum d r = 0 := by
  have hm : 3 ≤ Fintype.card ι := by omega
  have hne : Nonempty ι := Fintype.card_pos_iff.mp (by omega)
  have hc := congrArg (PowerSeries.coeff r) (one_sub_hilbertNumerator_exp_eq S d)
  rw [coeff_one_sub_hilbertNumerator_exp] at hc
  have hr0 : r ≠ 0 := by omega
  simp only [map_add, PowerSeries.coeff_one, hr0, ↓reduceIte, zero_add, mul_add] at hc
  rw [coeff_bernoulli_term_eq_zero_of_lt d (by omega),
    coeff_gap_term_eq_zero_of_lt S d (by omega), add_zero] at hc
  have hfact : (Nat.factorial r : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero r)
  have hzero : (S.alternatingSyzygyPowerSum d r : ℚ) = 0 :=
    (div_eq_zero_iff.mp hc).resolve_right hfact
  simpa using hzero

/-- **Fel's `C_{m-1}` identity**: whenever `2 ≤ Fintype.card ι`,
`S.alternatingSyzygyPowerSum d (Fintype.card ι - 1) = (-1)^m * (m - 1)! * ∏ i, d i`. -/
theorem alternatingSyzygyPowerSum_card_sub_one (S : AddSubmonoid ℕ) {ι : Type*} [Fintype ι]
    (hm : 2 ≤ Fintype.card ι) (d : ι → ℕ) :
    S.alternatingSyzygyPowerSum d (Fintype.card ι - 1) =
      (-1 : ℤ) ^ Fintype.card ι * (Nat.factorial (Fintype.card ι - 1) : ℤ) * ∏ i, (d i : ℤ) := by
  have hne : Nonempty ι := Fintype.card_pos_iff.mp (by omega)
  have hc := congrArg (PowerSeries.coeff (Fintype.card ι - 1))
    (one_sub_hilbertNumerator_exp_eq S d)
  rw [coeff_one_sub_hilbertNumerator_exp] at hc
  have hr0 : Fintype.card ι - 1 ≠ 0 := by omega
  simp only [map_add, PowerSeries.coeff_one, hr0, ↓reduceIte, zero_add, mul_add] at hc
  have h1 : PowerSeries.coeff (Fintype.card ι - 1)
      ((-1 : ℚ⟦X⟧) ^ Fintype.card ι * PowerSeries.C (∏ i, (d i : ℚ)) *
        (PowerSeries.X ^ (Fintype.card ι - 1) *
          PaperLib.PowerSeries.felShiftedGenSeries (fun i ↦ (d i : ℚ)))) =
      (-1 : ℚ) ^ Fintype.card ι * ∏ i, (d i : ℚ) := by
    have hCneg : (-1 : ℚ⟦X⟧) ^ Fintype.card ι = PowerSeries.C ((-1 : ℚ) ^ Fintype.card ι) := by
      simp [map_pow]
    have hassoc :
        (-1 : ℚ⟦X⟧) ^ Fintype.card ι * PowerSeries.C (∏ i, (d i : ℚ)) *
            (PowerSeries.X ^ (Fintype.card ι - 1) *
              PaperLib.PowerSeries.felShiftedGenSeries (fun i ↦ (d i : ℚ))) =
          PowerSeries.X ^ (Fintype.card ι - 1) *
            (PowerSeries.C ((-1 : ℚ) ^ Fintype.card ι * ∏ i, (d i : ℚ)) *
              PaperLib.PowerSeries.felShiftedGenSeries (fun i ↦ (d i : ℚ))) := by
      rw [hCneg, map_mul]
      ring
    rw [hassoc, PowerSeries.coeff_X_pow_mul']
    simp
  rw [h1, coeff_gap_term_eq_zero_of_lt S d (by omega), add_zero] at hc
  have hfact : (Nat.factorial (Fintype.card ι - 1) : ℚ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hq : (S.alternatingSyzygyPowerSum d (Fintype.card ι - 1) : ℚ) =
      (-1 : ℚ) ^ Fintype.card ι * (Nat.factorial (Fintype.card ι - 1) : ℚ) *
        ∏ i, (d i : ℚ) := by
    rw [div_eq_iff hfact] at hc
    linarith
  apply Int.cast_injective (α := ℚ)
  simpa [Int.cast_prod] using hq

end LowDegreeSyzygies

section TwoGeneratorSemigroup

private lemma modEq_cancel_right_of_coprime {a b x y : ℕ} (hab : a.Coprime b)
    (h : x * b ≡ y * b [MOD a]) : x ≡ y [MOD a] := by
  rw [mul_comm x b, mul_comm y b] at h
  exact Nat.ModEq.cancel_left_of_coprime hab h

private lemma exists_unique_modEq_closure_pair {a b : ℕ} (ha : 0 < a) (hab : a.Coprime b)
    (n : ℕ) :
    ∃! r ∈ Finset.range a, r * b ≡ n [MOD a] := by
  have : NeZero a := ⟨ha.ne'⟩
  have hu : IsUnit (b : ZMod a) := (ZMod.isUnit_iff_coprime b a).mpr hab.symm
  let u := hu.unit
  let r₀ : ℕ := ((n : ZMod a) * ((u⁻¹ : Units (ZMod a)) : ZMod a)).val
  have hr₀_lt : r₀ < a := ZMod.val_lt _
  have hr₀_mod : r₀ * b ≡ n [MOD a] := by
    rw [← ZMod.natCast_eq_natCast_iff]
    push_cast [r₀]
    rw [ZMod.natCast_zmod_val, mul_assoc]
    have hmul : ((u⁻¹ : Units (ZMod a)) : ZMod a) * (b : ZMod a) = 1 := by
      change ((u⁻¹ : Units (ZMod a)) : ZMod a) * (u : ZMod a) = 1
      rw [← Units.val_mul, inv_mul_cancel, Units.val_one]
    rw [hmul, mul_one]
  refine ⟨r₀, ⟨Finset.mem_range.mpr hr₀_lt, hr₀_mod⟩, ?_⟩
  rintro r ⟨hr_mem, hr_mod⟩
  rw [Finset.mem_range] at hr_mem
  have hmod : r * b ≡ r₀ * b [MOD a] := hr_mod.trans hr₀_mod.symm
  exact (modEq_cancel_right_of_coprime hab hmod).eq_of_lt_of_lt hr_mem hr₀_lt

private lemma mem_closure_pair_iff_le_of_modEq {a b r n : ℕ} (hab : a.Coprime b) (hr : r < a)
    (hmod : r * b ≡ n [MOD a]) :
    n ∈ closure ({a, b} : Set ℕ) ↔ r * b ≤ n := by
  rw [mem_closure_pair]
  simp only [smul_eq_mul]
  constructor
  · rintro ⟨x, y, rfl⟩
    have ha0 : 0 < a := by omega
    have hy_mod : (y % a) * b ≡ r * b [MOD a] := by
      calc
        (y % a) * b ≡ y * b [MOD a] := (Nat.mod_modEq y a).mul_right b
        _ ≡ x * a + y * b [MOD a] := by
          rw [Nat.ModEq, Nat.add_mod, Nat.mul_mod_left, zero_add, Nat.mod_mod]
        _ ≡ r * b [MOD a] := hmod.symm
    have hy_eq : y % a = r :=
      (modEq_cancel_right_of_coprime hab hy_mod).eq_of_lt_of_lt (Nat.mod_lt y ha0) hr
    have hy_de : y = a * (y / a) + r := by
      rw [← hy_eq]
      exact (Nat.div_add_mod y a).symm
    calc
      r * b ≤ (x + (y / a) * b) * a + r * b := Nat.le_add_left _ _
      _ = x * a + y * b := by
        conv_rhs => rw [hy_de]
        ring
  · intro hle
    have hdvd : a ∣ n - r * b := (Nat.modEq_iff_dvd' hle).mp hmod
    obtain ⟨k, hk⟩ := hdvd
    refine ⟨k, r, ?_⟩
    rw [mul_comm k a, ← hk]
    omega

private lemma one_sub_X_pow_mul_hilbertSeries_closure_pair {a b : ℕ} (ha : 0 < a) (hb : 0 < b)
    (hab : a.Coprime b) :
    (1 - PowerSeries.X ^ a) * (closure ({a, b} : Set ℕ)).hilbertSeries ℤ =
      ∑ r ∈ Finset.range a, PowerSeries.X ^ (r * b) := by
  ext n
  classical
  obtain ⟨r, ⟨hr_mem, hr_mod⟩, hr_uniq⟩ := exists_unique_modEq_closure_pair ha hab n
  rw [Finset.mem_range] at hr_mem
  have hRHS : PowerSeries.coeff n (∑ k ∈ Finset.range a, (PowerSeries.X : ℤ⟦X⟧) ^ (k * b)) =
      if n = r * b then 1 else 0 := by
    rw [map_sum]
    simp only [PowerSeries.coeff_X_pow]
    by_cases hnr : n = r * b
    · simp only [hnr, ↓reduceIte]
      rw [Finset.sum_eq_single r]
      · simp
      · intro k hk hne
        have hkb : r * b ≠ k * b := fun heq ↦ hne (Nat.eq_of_mul_eq_mul_right hb heq).symm
        simp [hkb]
      · intro hnot
        exact absurd (Finset.mem_range.mpr hr_mem) hnot
    · simp only [hnr, ↓reduceIte]
      refine Finset.sum_eq_zero fun k hk ↦ ?_
      have hne : n ≠ k * b := by
        intro heq
        have hkmod : k * b ≡ n [MOD a] := by rw [← heq]
        have hkeq : k = r := hr_uniq k ⟨hk, hkmod⟩
        exact hnr (heq.trans (congrArg (· * b) hkeq))
      simp [hne]
  rw [hRHS, sub_mul, one_mul, map_sub, PowerSeries.coeff_X_pow_mul']
  have hmem_n : n ∈ closure ({a, b} : Set ℕ) ↔ r * b ≤ n :=
    mem_closure_pair_iff_le_of_modEq hab hr_mem hr_mod
  by_cases hna : a ≤ n
  · simp only [hna, ↓reduceIte]
    have hr_mod' : r * b ≡ n - a [MOD a] := by
      have hna_mod : n - a + a = n := Nat.sub_add_cancel hna
      have h1 : n - a ≡ n [MOD a] := by
        calc
          n - a ≡ n - a + a [MOD a] := by
            rw [Nat.ModEq, Nat.add_mod_right]
          _ = n := hna_mod
      exact hr_mod.trans h1.symm
    have hmem_na : n - a ∈ closure ({a, b} : Set ℕ) ↔ r * b ≤ n - a :=
      mem_closure_pair_iff_le_of_modEq hab hr_mem hr_mod'
    rw [coeff_hilbertSeries, coeff_hilbertSeries, hmem_n, hmem_na]
    by_cases hle1 : r * b ≤ n
    · by_cases hle2 : r * b ≤ n - a
      · have hne : n ≠ r * b := by omega
        simp only [hle1, hle2, hne, ↓reduceIte]
        norm_num
      · have heq : n = r * b := by
          have hdvd : a ∣ n - r * b := (Nat.modEq_iff_dvd' hle1).mp hr_mod
          obtain ⟨k, hk⟩ := hdvd
          rcases eq_or_ne k 0 with rfl | hk0
          · omega
          · have hk1 : 1 ≤ k := Nat.pos_of_ne_zero hk0
            have hge : a ≤ n - r * b := by
              rw [hk]
              exact Nat.le_mul_of_pos_right a hk1
            omega
        simp only [hle1, hle2, ↓reduceIte]
        simp [heq]
    · have hle2 : ¬ r * b ≤ n - a := by omega
      have hne : n ≠ r * b := by omega
      simp only [hle1, hle2, hne, ↓reduceIte]
      norm_num
  · simp only [hna, ↓reduceIte, sub_zero, coeff_hilbertSeries, hmem_n]
    have hnlt : n < a := Nat.lt_of_not_ge hna
    have hle_iff : r * b ≤ n ↔ n = r * b := by
      constructor
      · intro hle
        have hdvd : a ∣ n - r * b := (Nat.modEq_iff_dvd' hle).mp hr_mod
        have hlt : n - r * b < a := by omega
        have hzero : n - r * b = 0 := Nat.eq_zero_of_dvd_of_lt hdvd hlt
        omega
      · intro heq
        omega
    simp [hle_iff]

/-- For positive coprime integers `a, b`, the Hilbert numerator of `closure {a, b}` with respect
to `![a, b]` is `1 - X^(a * b)`. -/
theorem hilbertNumerator_closure_pair {a b : ℕ} (ha : 0 < a) (hb : 0 < b) (hab : a.Coprime b) :
    (closure ({a, b} : Set ℕ)).hilbertNumerator ![a, b] = 1 - Polynomial.X ^ (a * b) := by
  have hS : (closure ({a, b} : Set ℕ)).IsNumericalSemigroup :=
    (isNumericalSemigroup_closure_pair_iff a b).mpr hab
  refine (eq_hilbertNumerator_of_coe_eq hS ?_).symm
  rw [coe_hilbertDenominator]
  have hprod : (∏ i : Fin 2, (1 - PowerSeries.X ^ (![a, b] i) : ℤ⟦X⟧)) =
      (1 - PowerSeries.X ^ b) * (1 - PowerSeries.X ^ a) := by
    rw [Fin.prod_univ_two]
    simp [mul_comm]
  rw [hprod, mul_assoc, one_sub_X_pow_mul_hilbertSeries_closure_pair ha hb hab]
  have hgeom : (1 - PowerSeries.X ^ b : ℤ⟦X⟧) * ∑ r ∈ Finset.range a, PowerSeries.X ^ (r * b) =
      1 - PowerSeries.X ^ (a * b) := by
    have hterm : ∀ r : ℕ, (1 - PowerSeries.X ^ b : ℤ⟦X⟧) * PowerSeries.X ^ (r * b) =
        PowerSeries.X ^ (r * b) - PowerSeries.X ^ ((r + 1) * b) := by
      intro r
      rw [sub_mul, one_mul, add_mul, one_mul, pow_add, mul_comm (PowerSeries.X ^ b)]
    rw [Finset.mul_sum]
    simp_rw [hterm]
    have htel := Finset.sum_range_sub' (fun r ↦ (PowerSeries.X : ℤ⟦X⟧) ^ (r * b)) a
    simpa [zero_mul, pow_zero] using htel
  rw [hgeom]
  simp

/-- For positive coprime integers `a, b`, the `n`-th alternating syzygy power sum of
`closure {a, b}` with respect to `![a, b]` equals `(a * b)^n`. -/
theorem alternatingSyzygyPowerSum_closure_pair {a b : ℕ} (ha : 0 < a) (hb : 0 < b)
    (hab : a.Coprime b) (n : ℕ) :
    (closure ({a, b} : Set ℕ)).alternatingSyzygyPowerSum ![a, b] n = ((a * b : ℕ) : ℤ) ^ n := by
  have hdeg : (1 - (closure ({a, b} : Set ℕ)).hilbertNumerator ![a, b]).natDegree < a * b + 1 := by
    rw [hilbertNumerator_closure_pair ha hb hab, sub_sub_cancel, Polynomial.natDegree_X_pow]
    omega
  rw [alternatingSyzygyPowerSum_eq_sum_range _ _ _ hdeg,
    hilbertNumerator_closure_pair ha hb hab, sub_sub_cancel]
  rw [Finset.sum_eq_single (a * b)]
  · simp
  · intro k _ hne
    simp [Polynomial.coeff_X_pow, hne]
  · intro hnot
    exact absurd (Finset.mem_range.mpr (Nat.lt_succ_self _)) hnot

/-- For positive coprime integers `a, b`, Fel's coefficient `K_p` of `closure {a, b}` with
respect to `![a, b]` equals `(a * b)^(p + 1) / ((p + 1) * (p + 2))`. -/
theorem felSyzygyCoeff_closure_pair {a b : ℕ} (ha : 0 < a) (hb : 0 < b) (hab : a.Coprime b)
    (p : ℕ) :
    (closure ({a, b} : Set ℕ)).felSyzygyCoeff ![a, b] p =
      ((a * b : ℚ) ^ (p + 1)) / (((p + 1 : ℚ) * (p + 2 : ℚ))) := by
  rw [felSyzygyCoeff_def, alternatingSyzygyPowerSum_closure_pair ha hb hab]
  have hcard : Fintype.card (Fin 2) = 2 := Fintype.card_fin 2
  have hprod : (∏ i : Fin 2, (![a, b] i : ℚ)) = (a : ℚ) * (b : ℚ) := by
    rw [Fin.prod_univ_two]
    simp
  have hfact : (Nat.factorial (2 + p) : ℚ) / (Nat.factorial p : ℚ) =
      ((p + 1 : ℚ) * (p + 2 : ℚ)) := by
    have h2 : 2 + p = p + 1 + 1 := by omega
    rw [h2, Nat.factorial_succ, Nat.factorial_succ]
    have hfp : (Nat.factorial p : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero p)
    push_cast
    field_simp [hfp]
    ring
  have ha0 : (a : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr ha.ne'
  have hb0 : (b : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hb.ne'
  have hp1 : (p + 1 : ℚ) ≠ 0 := by positivity
  have hp2 : (p + 2 : ℚ) ≠ 0 := by positivity
  rw [hcard, hprod, hfact]
  push_cast
  rw [show 2 + p = (p + 1) + 1 by omega, pow_succ]
  field_simp [ha0, hb0, hp1, hp2]

section Witnesses

/-- Concrete witness on the nontrivial numerical semigroup `⟨3, 5⟩`: its Hilbert numerator is
`1 - X^15`. -/
example : (closure ({3, 5} : Set ℕ)).hilbertNumerator ![3, 5] = 1 - Polynomial.X ^ 15 :=
  hilbertNumerator_closure_pair (a := 3) (b := 5) (by decide) (by decide) (by decide)

/-- Concrete witness on `⟨3, 5⟩`: `C_n(⟨3, 5⟩) = 15^n`. -/
example (n : ℕ) :
    (closure ({3, 5} : Set ℕ)).alternatingSyzygyPowerSum ![3, 5] n = (15 : ℤ) ^ n :=
  alternatingSyzygyPowerSum_closure_pair (a := 3) (b := 5) (by decide) (by decide) (by decide) n

/-- Concrete witness on `⟨3, 5⟩`: `K_p(⟨3, 5⟩) = 15^{p+1} / ((p + 1)(p + 2))`. -/
example (p : ℕ) :
    (closure ({3, 5} : Set ℕ)).felSyzygyCoeff ![3, 5] p =
      (15 : ℚ) ^ (p + 1) / (((p + 1 : ℚ) * (p + 2 : ℚ))) := by
  rw [felSyzygyCoeff_closure_pair (a := 3) (b := 5) (by decide) (by decide) (by decide) p]
  norm_num

/-- Concrete non-numerical witness on `[Nontrivial]` `AddSubmonoid ℕ`: `⟨2, 4⟩` is not a numerical
semigroup and its guarded gap invariants vanish. -/
example :
    ¬ (closure ({2, 4} : Set ℕ)).IsNumericalSemigroup ∧
      (closure ({2, 4} : Set ℕ)).gapPolynomial ℤ = 0 ∧
      (closure ({2, 4} : Set ℕ)).gapPowerSum 0 = 0 := by
  have hnot : ¬ (closure ({2, 4} : Set ℕ)).IsNumericalSemigroup := by
    rw [isNumericalSemigroup_closure_pair_iff]
    decide
  exact ⟨hnot, gapPolynomial_of_not_isNumericalSemigroup ℤ hnot,
    gapPowerSum_of_not_isNumericalSemigroup hnot 0⟩

end Witnesses

end TwoGeneratorSemigroup

end AddSubmonoid
