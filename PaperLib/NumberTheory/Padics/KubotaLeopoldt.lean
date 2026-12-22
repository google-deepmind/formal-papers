module

public import Mathlib.NumberTheory.Bernoulli
public import TauCeti.NumberTheory.Padics.Measure.InverseWeight
public import TauCeti.NumberTheory.Padics.Measure.Units.Pseudomeasure

import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed
import TauCeti.NumberTheory.Padics.Measure.Norm
import TauCeti.NumberTheory.Padics.Measure.RootAveraging.Rational
import TauCeti.NumberTheory.Padics.Measure.Topology.Amice
import TauCeti.NumberTheory.Padics.UnitsDecomposition.Basic
import TauCeti.RingTheory.RootsOfUnity.Orthogonality

/-!
# Mazur's Bernoulli Measures, Kummer Congruences, and the Kubota-Leopoldt Zeta Pseudo-Measure

For a prime `p` and an auxiliary unit `c : ℤ_[p]ˣ`, Mazur's regularization cancels the simple pole
of `1 / ((1 + X) - 1)` by passing to the integral Amice power series
`F_c(X) = N_c(X) D_c(X)⁻¹ ∈ ℤ_[p]⟦X⟧`, where `(1 + X)^c - 1 = X D_c(X)` and
`D_c(X) - c = X N_c(X)`. Transporting `F_c` across the integral Amice equivalence yields Mazur's
regularized Bernoulli measure `μ_{1, c} ∈ D(ℤ_[p], ℤ_[p])`, whose ordinary moments interpolate
`(1 - c^(k + 1)) B_{k + 1} / (k + 1)`, which is fixed by Cartier's `ψ`-operator, and whose unit
restriction removes the Euler factor at `p`.

Weighting `μ_{1, c}` by the continuous inverse coordinate on `ℤ_[p]ˣ` and restricting intrinsically
to `ℤ_[p]ˣ` produces the Kubota-Leopoldt numerator measure `λ_c ∈ D(ℤ_[p]ˣ, ℤ_[p])`. The symmetry
`(δ_a - 1) * λ_c = (δ_c - 1) * λ_a` and Lipschitz continuity of integration on `ℤ_[p]ˣ` yield both
generalized and classical Kummer congruences for Bernoulli numbers, as well as the canonical
Kubota-Leopoldt `p`-adic zeta pseudo-measure `ζ_p ∈ unitsPseudomeasures p` interpolating
`(1 - p^(k - 1)) (-B_k / k)` at positive power characters `u ↦ u ^ k`.

## Main declarations

* `AbstractMeasure.mazurBinomialQuotient`, `AbstractMeasure.mazurBinomialRemainder`: the shifted
  binomial quotient and remainder series `D_c(X), N_c(X) ∈ ℤ_[p]⟦X⟧`.
* `AbstractMeasure.mazurBernoulliSeries`, `AbstractMeasure.mazurBernoulliMeasure`: Mazur's
  regularized Bernoulli Amice series `F_c(X)` and measure `μ_{1, c} ∈ D(ℤ_[p], ℤ_[p])`.
* `AbstractMeasure.mazurBernoulliMeasure_ordinaryMoment`,
  `AbstractMeasure.psiMeasure_mazurBernoulliMeasure`,
  `AbstractMeasure.restrictUnits_mazurBernoulliMeasure_unitsPowCharacter`: power moments,
  `ψ`-invariance, and Euler-factor-removed unit moments of `μ_{1, c}`.
* `AbstractMeasure.kubotaLeopoldtNumerator`: the shifted numerator measure
  `λ_c = restrictUnits (inverseWeight μ_{1, c}) ∈ D(ℤ_[p]ˣ, ℤ_[p])`.
* `AbstractMeasure.kubotaLeopoldtNumerator_unitsPowCharacter`,
  `AbstractMeasure.dirac_sub_one_mul_kubotaLeopoldtNumerator_comm`,
  `AbstractMeasure.norm_sub_mul_bernoulli_div_le`,
  `AbstractMeasure.norm_one_sub_p_pow_mul_bernoulli_div_sub_le`: positive moments, convolution
  symmetry, and Kummer congruences for Bernoulli numbers.
* `AbstractMeasure.oneAddPUnit`, `AbstractMeasure.kubotaLeopoldtZetaRaw`,
  `AbstractMeasure.kubotaLeopoldtZeta`: the canonical unit `1 + p ∈ ℤ_[p]ˣ` and the
  Kubota-Leopoldt `p`-adic zeta pseudo-measure `ζ_p ∈ unitsPseudomeasures p`.
* `AbstractMeasure.numerator_kubotaLeopoldtZeta`,
  `AbstractMeasure.coe_kubotaLeopoldtZeta_eq_mk'`,
  `AbstractMeasure.unitCharacterEval_unitsPowCharacter_kubotaLeopoldtZeta`: auxiliary-unit
  independence and positive-integer special-value interpolation of `ζ_p`.

## References

* Guo-Shuai Mao, Zhi-Wei Sun, *Proof of a conjectural supercongruence modulo $p^5$*,
  arXiv:2109.09877 (2021) (source licensed under CC BY 4.0).
-/

public noncomputable section

open PowerSeries TauCeti ContinuousMonoidHom PadicInt
open scoped AbstractMeasure nonZeroDivisors PowerSeries.WithPiTopology

namespace AbstractMeasure

section MazurBernoulli

variable {p : ℕ} [Fact p.Prime]

/-- The shifted binomial quotient series `D_c(X) = ∑_{n=0}^∞ (c choose (n + 1)) X^n ∈ ℤ_[p]⟦X⟧`
satisfying `X * D_c(X) = (1 + X)^c - 1` and `D_c(0) = c`. -/
def mazurBinomialQuotient (c : ℤ_[p]ˣ) : ℤ_[p]⟦X⟧ :=
  PowerSeries.mk fun n ↦ Ring.choose (c : ℤ_[p]) (n + 1)

/-- Definitional unfolding of `AbstractMeasure.mazurBinomialQuotient`. -/
theorem mazurBinomialQuotient_def (c : ℤ_[p]ˣ) :
    mazurBinomialQuotient c = PowerSeries.mk fun n ↦ Ring.choose (c : ℤ_[p]) (n + 1) :=
  (rfl)

/-- The `n`-th coefficient of `mazurBinomialQuotient c` is `Ring.choose (c : ℤ_[p]) (n + 1)`. -/
@[simp, grind =]
theorem coeff_mazurBinomialQuotient (c : ℤ_[p]ˣ) (n : ℕ) :
    coeff n (mazurBinomialQuotient c) = Ring.choose (c : ℤ_[p]) (n + 1) :=
  coeff_mk n _

/-- The constant coefficient of `mazurBinomialQuotient c` equals `(c : ℤ_[p])`. -/
@[simp, grind =]
theorem constantCoeff_mazurBinomialQuotient (c : ℤ_[p]ˣ) :
    constantCoeff (mazurBinomialQuotient c) = (c : ℤ_[p]) := by
  rw [← coeff_zero_eq_constantCoeff_apply, coeff_mazurBinomialQuotient, zero_add,
    Ring.choose_one_right]

/-- Multiplying `mazurBinomialQuotient c` by `X` recovers `(1 + X)^c - 1`. -/
theorem mul_X_mazurBinomialQuotient (c : ℤ_[p]ˣ) :
    X * mazurBinomialQuotient c = binomialSeries ℤ_[p] (c : ℤ_[p]) - 1 := by
  ext (_ | n) <;> simp [coeff_succ_X_mul]

/-- For `c : ℤ_[p]ˣ`, `mazurBinomialQuotient c` has unit constant term `c` and is therefore a unit
in `ℤ_[p]⟦X⟧`. -/
theorem isUnit_mazurBinomialQuotient (c : ℤ_[p]ˣ) : IsUnit (mazurBinomialQuotient c) := by
  rw [PowerSeries.isUnit_iff_constantCoeff, constantCoeff_mazurBinomialQuotient]
  exact c.isUnit

/-- The shifted binomial remainder series `N_c(X) = ∑_{n=0}^∞ (c choose (n + 2)) X^n ∈ ℤ_[p]⟦X⟧`
satisfying `X * N_c(X) = D_c(X) - c`. -/
def mazurBinomialRemainder (c : ℤ_[p]ˣ) : ℤ_[p]⟦X⟧ :=
  PowerSeries.mk fun n ↦ Ring.choose (c : ℤ_[p]) (n + 2)

/-- Definitional unfolding of `AbstractMeasure.mazurBinomialRemainder`. -/
theorem mazurBinomialRemainder_def (c : ℤ_[p]ˣ) :
    mazurBinomialRemainder c = PowerSeries.mk fun n ↦ Ring.choose (c : ℤ_[p]) (n + 2) :=
  (rfl)

/-- The `n`-th coefficient of `mazurBinomialRemainder c` is `Ring.choose (c : ℤ_[p]) (n + 2)`. -/
@[simp, grind =]
theorem coeff_mazurBinomialRemainder (c : ℤ_[p]ˣ) (n : ℕ) :
    coeff n (mazurBinomialRemainder c) = Ring.choose (c : ℤ_[p]) (n + 2) :=
  coeff_mk n _

/-- The constant coefficient of `mazurBinomialRemainder c` equals `Ring.choose (c : ℤ_[p]) 2`. -/
@[simp, grind =]
theorem constantCoeff_mazurBinomialRemainder (c : ℤ_[p]ˣ) :
    constantCoeff (mazurBinomialRemainder c) = Ring.choose (c : ℤ_[p]) 2 := by
  rw [← coeff_zero_eq_constantCoeff_apply, coeff_mazurBinomialRemainder, zero_add]

/-- Multiplying `mazurBinomialRemainder c` by `X` recovers `D_c(X) - c`. -/
theorem mul_X_mazurBinomialRemainder (c : ℤ_[p]ˣ) :
    X * mazurBinomialRemainder c = mazurBinomialQuotient c - C (c : ℤ_[p]) := by
  ext (_ | n) <;> simp [coeff_succ_X_mul]

/-- Mazur's regularized Bernoulli series `F_c(X) = N_c(X) D_c(X)⁻¹ ∈ ℤ_[p]⟦X⟧`. -/
def mazurBernoulliSeries (c : ℤ_[p]ˣ) : ℤ_[p]⟦X⟧ :=
  mazurBinomialRemainder c * ↑(isUnit_mazurBinomialQuotient c).unit⁻¹

/-- Definitional unfolding of `AbstractMeasure.mazurBernoulliSeries`. -/
theorem mazurBernoulliSeries_def (c : ℤ_[p]ˣ) :
    mazurBernoulliSeries c = mazurBinomialRemainder c * ↑(isUnit_mazurBinomialQuotient c).unit⁻¹ :=
  (rfl)

/-- Clearing the denominator of `mazurBernoulliSeries c` by `mazurBinomialQuotient c` recovers
`mazurBinomialRemainder c`. -/
theorem mazurBinomialQuotient_mul_mazurBernoulliSeries (c : ℤ_[p]ˣ) :
    mazurBinomialQuotient c * mazurBernoulliSeries c = mazurBinomialRemainder c := by
  rw [mazurBernoulliSeries_def, mul_comm (mazurBinomialQuotient c), mul_assoc,
    IsUnit.val_inv_mul, mul_one]

/-- Functional identity `X ((1 + X)^c - 1) F_c(X) = (1 + X)^c - 1 - c X` in `ℤ_[p]⟦X⟧`. -/
theorem mul_binomialSeries_sub_one_mazurBernoulliSeries (c : ℤ_[p]ˣ) :
    X * (binomialSeries ℤ_[p] (c : ℤ_[p]) - 1) * mazurBernoulliSeries c =
      binomialSeries ℤ_[p] (c : ℤ_[p]) - 1 - C (c : ℤ_[p]) * X := by
  calc
    X * (binomialSeries ℤ_[p] (c : ℤ_[p]) - 1) * mazurBernoulliSeries c =
        X * (X * (mazurBinomialQuotient c * mazurBernoulliSeries c)) := by
      rw [← mul_X_mazurBinomialQuotient]; ring
    _ = X * (X * mazurBinomialRemainder c) := by
      rw [mazurBinomialQuotient_mul_mazurBernoulliSeries]
    _ = X * mazurBinomialQuotient c - C (c : ℤ_[p]) * X := by
      rw [mul_X_mazurBinomialRemainder]; ring
    _ = binomialSeries ℤ_[p] (c : ℤ_[p]) - 1 - C (c : ℤ_[p]) * X := by
      rw [mul_X_mazurBinomialQuotient]

/-- Mazur's regularized Bernoulli measure `μ_{1, c} ∈ D(ℤ_[p], ℤ_[p])`, defined as the unique
`ℤ_[p]`-valued measure on `ℤ_[p]` whose Amice transform is `mazurBernoulliSeries c`. -/
def mazurBernoulliMeasure (c : ℤ_[p]ˣ) : D(ℤ_[p], ℤ_[p]) :=
  amiceTransformEquiv.symm (mazurBernoulliSeries c)

/-- Definitional unfolding of `AbstractMeasure.mazurBernoulliMeasure`. -/
theorem mazurBernoulliMeasure_def (c : ℤ_[p]ˣ) :
    mazurBernoulliMeasure c = amiceTransformEquiv.symm (mazurBernoulliSeries c) :=
  (rfl)

/-- The Amice transform of `mazurBernoulliMeasure c` equals `mazurBernoulliSeries c`. -/
@[simp, grind =]
theorem amiceTransform_mazurBernoulliMeasure (c : ℤ_[p]ˣ) :
    (mazurBernoulliMeasure c).amiceTransform = mazurBernoulliSeries c := by
  rw [mazurBernoulliMeasure_def, ← amiceTransformEquiv_apply, LinearEquiv.apply_symm_apply]

/-! ### Power moments, `ψ`-invariance, and unit moments of `μ_{1, c}` -/

private lemma subst_exp_sub_one_map_binomialSeries (a : ℤ_[p]) :
    (PowerSeries.map (algebraMap ℤ_[p] ℚ_[p]) (binomialSeries ℤ_[p] a)).subst
        (exp ℚ_[p] - 1) =
      rescale (a : ℚ_[p]) (exp ℚ_[p]) := by
  ext k
  have h := ordinaryMoment_eq_factorial_coeff (dirac ℤ_[p] a) k
  rw [amiceTransform_dirac] at h
  have hleft : ((dirac ℤ_[p] a (ContinuousMap.id ℤ_[p] ^ k) : ℤ_[p]) : ℚ_[p]) =
      (a : ℚ_[p]) ^ k := by simp
  rw [hleft] at h
  have hfact : (k.factorial : ℚ_[p]) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
  apply mul_left_cancel₀ hfact
  rw [← h, coeff_rescale, coeff_exp, map_div₀, map_one, map_natCast, mul_comm (k.factorial : ℚ_[p]),
    mul_assoc, one_div_mul_cancel hfact, mul_one]

private lemma coeff_subst_exp_sub_one_mazurBernoulliSeries (c : ℤ_[p]ˣ) (k : ℕ) :
    coeff k ((PowerSeries.map (algebraMap ℤ_[p] ℚ_[p]) (mazurBernoulliSeries c)).subst
        (exp ℚ_[p] - 1)) =
      (1 - ((c : ℤ_[p]) : ℚ_[p]) ^ (k + 1)) * (bernoulli (k + 1) : ℚ_[p]) /
        (k + 1).factorial := by
  have hs : HasSubst (exp ℚ_[p] - 1) := HasSubst.exp_sub_one
  have h1 := congrArg (fun S ↦ substAlgHom hs (PowerSeries.map (algebraMap ℤ_[p] ℚ_[p]) S))
    (mul_binomialSeries_sub_one_mazurBernoulliSeries c)
  have hC : substAlgHom hs (PowerSeries.map (algebraMap ℤ_[p] ℚ_[p]) (C (c : ℤ_[p]))) =
      C ((c : ℤ_[p]) : ℚ_[p]) := by
    rw [map_C, PadicInt.algebraMap_apply, ← algebraMap_eq, AlgHom.commutes, algebraMap_eq]
  simp only [map_mul, map_sub, map_one, map_X, hC,
    coe_substAlgHom hs, subst_X hs, subst_exp_sub_one_map_binomialSeries] at h1
  set F : ℚ_[p]⟦X⟧ := (PowerSeries.map (algebraMap ℤ_[p] ℚ_[p]) (mazurBernoulliSeries c)).subst
    (exp ℚ_[p] - 1)
  set B := bernoulliPowerSeries ℚ_[p]
  set cQ : ℚ_[p] := ((c : ℤ_[p]) : ℚ_[p])
  have hB : B * (exp ℚ_[p] - 1) = X := bernoulliPowerSeries_mul_exp_sub_one ℚ_[p]
  have hBc : rescale cQ B * (rescale cQ (exp ℚ_[p]) - 1) = C cQ * X := by
    simpa [map_mul, map_sub, rescale_X] using congrArg (rescale cQ) hB
  have h2 : C cQ * (X * (X * F)) = C cQ * (X * (B - rescale cQ B)) := calc
    C cQ * (X * (X * F)) =
        (B * (exp ℚ_[p] - 1)) * (rescale cQ B * (rescale cQ (exp ℚ_[p]) - 1)) * F := by
      rw [hB, hBc]; ring
    _ = B * rescale cQ B * ((exp ℚ_[p] - 1) * (rescale cQ (exp ℚ_[p]) - 1) * F) := by ring
    _ = B * (rescale cQ B * (rescale cQ (exp ℚ_[p]) - 1)) -
        C cQ * (B * (exp ℚ_[p] - 1)) * rescale cQ B := by rw [h1]; ring
    _ = C cQ * (X * (B - rescale cQ B)) := by rw [hB, hBc]; ring
  have hcoeff := congrArg (coeff (k + 2)) h2
  simp only [coeff_C_mul, coeff_succ_X_mul, map_sub, coeff_rescale] at hcoeff
  have h3 := mul_left_cancel₀ (PadicInt.coe_ne_zero.mpr c.ne_zero) hcoeff
  change coeff k F = _
  rw [h3]
  simp only [B, bernoulliPowerSeries, coeff_mk, map_div₀, eq_ratCast, Rat.cast_natCast]
  ring

/-- For every `c : ℤ_[p]ˣ` and `k : ℕ`, the `k`-th ordinary moment of Mazur's Bernoulli measure
`μ_{1, c}` equals `(1 - c^(k + 1)) B_{k + 1} / (k + 1)` in `ℚ_[p]`. -/
theorem mazurBernoulliMeasure_ordinaryMoment (c : ℤ_[p]ˣ) (k : ℕ) :
    (mazurBernoulliMeasure c (ContinuousMap.id ℤ_[p] ^ k) : ℚ_[p]) =
      (1 - ((c : ℤ_[p]) : ℚ_[p]) ^ (k + 1)) * (bernoulli (k + 1) : ℚ_[p]) / (k + 1) := by
  rw [ordinaryMoment_eq_factorial_coeff, amiceTransform_mazurBernoulliMeasure,
    coeff_subst_exp_sub_one_mazurBernoulliSeries, Nat.factorial_succ]
  have hfact : (k.factorial : ℚ_[p]) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
  push_cast
  field_simp

/-- Integrality of regularized Bernoulli values: for every `c : ℤ_[p]ˣ` and `k : ℕ`,
`‖(1 - c^(k + 1)) B_{k + 1} / (k + 1)‖ ≤ 1` in `ℚ_[p]`. -/
theorem norm_one_sub_pow_mul_bernoulli_div_le_one (c : ℤ_[p]ˣ) (k : ℕ) :
    ‖(1 - ((c : ℤ_[p]) : ℚ_[p]) ^ (k + 1)) * (bernoulli (k + 1) : ℚ_[p]) / (k + 1)‖ ≤ 1 := by
  rw [← mazurBernoulliMeasure_ordinaryMoment]
  exact (mazurBernoulliMeasure c (ContinuousMap.id ℤ_[p] ^ k)).norm_le_one

/-- The total mass of Mazur's Bernoulli measure `μ_{1, c}` equals `(c - 1) / 2` in `ℚ_[p]`. -/
theorem coe_mazurBernoulliMeasure_one (c : ℤ_[p]ˣ) :
    (mazurBernoulliMeasure c 1 : ℚ_[p]) = (((c : ℤ_[p]) : ℚ_[p]) - 1) / 2 := by
  have h := mazurBernoulliMeasure_ordinaryMoment c 0
  simp only [pow_zero, zero_add, pow_one, bernoulli_one, Nat.cast_zero] at h
  rw [h]; push_cast; ring

/-- In `ℤ_[p]`, twice the total mass of `μ_{1, c}` equals `c - 1`. -/
theorem two_mul_mazurBernoulliMeasure_one (c : ℤ_[p]ˣ) :
    2 * mazurBernoulliMeasure c 1 = (c : ℤ_[p]) - 1 := by
  apply PadicInt.coe_inj.mp
  have h2 : ((2 : ℤ_[p]) : ℚ_[p]) = 2 := by norm_cast
  rw [PadicInt.coe_mul, h2, PadicInt.coe_sub, PadicInt.coe_one, coe_mazurBernoulliMeasure_one]
  ring

private lemma one_add_X_pow_sub_one_ne_zero {m : ℕ} (hm : 1 ≤ m) :
    ((1 + X : ℂ_[p]⟦X⟧) ^ m - 1) ≠ 0 := by
  intro h
  have h1 := congrArg (coeff 1) h
  have hright : (1 + X : ℂ_[p]⟦X⟧) ^ m =
      (((1 : Polynomial ℂ_[p]) + Polynomial.X) ^ m : Polynomial ℂ_[p]) := by simp
  rw [map_sub, hright, Polynomial.coeff_coe, Polynomial.coeff_one_add_X_pow,
    Nat.choose_one_right, coeff_one, ite_eq_right one_ne_zero, sub_zero, map_zero] at h1
  exact Nat.cast_ne_zero.mpr (by omega) h1

private lemma sum_inv_root_mul_sub_one {ξ : ℂ_[p]} (hξ : IsPrimitiveRoot ξ p)
    (Y : ℂ_[p]⟦X⟧)
    (hY : algebraMap (ℂ_[p]⟦X⟧) (FractionRing (ℂ_[p]⟦X⟧)) (Y ^ p - 1) ≠ 0) :
    ∑ i : Fin p,
        1 / algebraMap (ℂ_[p]⟦X⟧) (FractionRing (ℂ_[p]⟦X⟧)) (C (ξ ^ (i : ℕ)) * Y - 1) =
      (p : FractionRing (ℂ_[p]⟦X⟧)) /
        algebraMap (ℂ_[p]⟦X⟧) (FractionRing (ℂ_[p]⟦X⟧)) (Y ^ p - 1) := by
  have hp_pos : 0 < p := (Fact.out : p.Prime).pos
  have hgeom (i : Fin p) :
      (∑ j ∈ Finset.range p, (C (ξ ^ (i : ℕ)) * Y) ^ j) * (C (ξ ^ (i : ℕ)) * Y - 1) =
        Y ^ p - 1 := by
    rw [geom_sum_mul, mul_pow, ← map_pow, ← pow_mul, mul_comm (i : ℕ) p, pow_mul,
      hξ.pow_eq_one, one_pow, map_one, one_mul]
  let f := algebraMap (ℂ_[p]⟦X⟧) (FractionRing (ℂ_[p]⟦X⟧))
  have hterm (i : Fin p) :
      1 / f (C (ξ ^ (i : ℕ)) * Y - 1) =
        f (∑ j ∈ Finset.range p, (C (ξ ^ (i : ℕ)) * Y) ^ j) / f (Y ^ p - 1) := by
    have hmul : f (∑ j ∈ Finset.range p, (C (ξ ^ (i : ℕ)) * Y) ^ j) *
        f (C (ξ ^ (i : ℕ)) * Y - 1) = f (Y ^ p - 1) := by rw [← map_mul, hgeom]
    rw [div_eq_div_iff (right_ne_zero_of_mul (hmul.symm ▸ hY)) hY, one_mul, hmul]
  have hsum_lhs : (∑ i : Fin p, 1 / f (C (ξ ^ (i : ℕ)) * Y - 1)) =
      (∑ i : Fin p, f (∑ j ∈ Finset.range p, (C (ξ ^ (i : ℕ)) * Y) ^ j) / f (Y ^ p - 1)) :=
    Finset.sum_congr rfl fun i _ ↦ hterm i
  rw [hsum_lhs, ← Finset.sum_div, ← map_sum]
  congr 1
  have hsum : (∑ i : Fin p, ∑ j ∈ Finset.range p, (C (ξ ^ (i : ℕ)) * Y) ^ j) =
      (p : ℂ_[p]⟦X⟧) := by
    rw [Finset.sum_comm]
    calc
      (∑ j ∈ Finset.range p, ∑ i : Fin p, (C (ξ ^ (i : ℕ)) * Y) ^ j) =
          ∑ j ∈ Finset.range p, C (∑ i : Fin p, (ξ ^ (i : ℕ)) ^ j) * Y ^ j :=
        Finset.sum_congr rfl fun _ _ ↦ by
          simp only [mul_pow, ← map_pow, ← Finset.sum_mul, ← map_sum]
      _ = ∑ j ∈ Finset.range p, (if j = 0 then (p : ℂ_[p]⟦X⟧) else 0) := by
        refine Finset.sum_congr rfl fun j hj ↦ ?_
        have hsum_root : ∑ i : Fin p, (ξ ^ (i : ℕ)) ^ j = if p ∣ j then (p : ℂ_[p]) else 0 := by
          simpa only [← pow_mul, Nat.mul_comm] using hξ.sum_pow_pow_eq j
        rw [hsum_root]
        rcases eq_or_ne j 0 with rfl | hj0
        · simp
        · simp [hj0, Nat.not_dvd_of_pos_of_lt (Nat.pos_of_ne_zero hj0) (Finset.mem_range.mp hj)]
      _ = (p : ℂ_[p]⟦X⟧) := by simp [hp_pos]
  rw [hsum, map_natCast]

private lemma shiftedChoosePoly_coe {m : ℕ} (k : ℕ) :
    ((∑ n ∈ Finset.range m, Polynomial.monomial n (m.choose (n + (k + 1)) : ℤ_[p]) :
      Polynomial ℤ_[p]) : ℤ_[p]⟦X⟧) =
      PowerSeries.mk fun n ↦ Ring.choose (m : ℤ_[p]) (n + (k + 1)) := by
  ext n
  rw [Polynomial.coeff_coe, coeff_mk, Ring.choose_natCast, Polynomial.finsetSum_coeff]
  simp only [Polynomial.coeff_monomial_apply, Finset.sum_ite_eq, Finset.mem_range]
  split_ifs with hlt
  · rfl
  · rw [Nat.choose_eq_zero_of_lt (by omega), Nat.cast_zero]

private lemma psiSeries_mazurBernoulliSeries_of_val_eq_natCast
    {c : ℤ_[p]ˣ} {m : ℕ} (hm : 1 ≤ m) (hc : (c : ℤ_[p]) = m) :
    psiSeries p (mazurBernoulliSeries c) = mazurBernoulliSeries c := by
  let j : ℤ_[p] →+* ℂ_[p] := (algebraMap ℚ_[p] ℂ_[p]).comp PadicInt.Coe.ringHom
  have hp : p.Prime := Fact.out
  have hcop : m.Coprime p :=
    (hp.coprime_iff_not_dvd.mpr (PadicInt.isUnit_natCast_iff.mp (hc ▸ c.isUnit))).symm
  let Q : Polynomial ℤ_[p] :=
    ∑ n ∈ Finset.range m, Polynomial.monomial n (m.choose (n + 1) : ℤ_[p])
  let P : Polynomial ℤ_[p] :=
    ∑ n ∈ Finset.range m, Polynomial.monomial n (m.choose (n + 2) : ℤ_[p])
  have hQ_coe : (Q : ℤ_[p]⟦X⟧) = mazurBinomialQuotient c := by
    simpa only [Q, mazurBinomialQuotient_def, hc, zero_add] using shiftedChoosePoly_coe 0
  have hP_coe : (P : ℤ_[p]⟦X⟧) = mazurBinomialRemainder c := by
    simpa only [P, mazurBinomialRemainder_def, hc] using shiftedChoosePoly_coe 1
  have hQ0 : IsUnit (Q.coeff 0) := by
    rw [← Polynomial.coeff_coe, coeff_zero_eq_constantCoeff_apply, hQ_coe,
      constantCoeff_mazurBinomialQuotient]
    exact c.isUnit
  have hQF : (Q : ℤ_[p]⟦X⟧) * mazurBernoulliSeries c = (P : ℤ_[p]⟦X⟧) := by
    rw [hQ_coe, hP_coe, mazurBinomialQuotient_mul_mazurBernoulliSeries]
  have hXQ : Polynomial.X * Q = (1 + Polynomial.X) ^ m - 1 := by
    apply Polynomial.coe_injective; push_cast
    rw [hQ_coe, mul_X_mazurBinomialQuotient, hc, binomialSeries_nat]
  have hXP : Polynomial.X * P = Q - Polynomial.C (m : ℤ_[p]) := by
    apply Polynomial.coe_injective; push_cast
    rw [hP_coe, hQ_coe, mul_X_mazurBinomialRemainder, hc]
  have : NeZero (p : ℂ_[p]) := ⟨Nat.cast_ne_zero.mpr hp.ne_zero⟩
  obtain ⟨ζ, hζ⟩ := HasEnoughRootsOfUnity.exists_isPrimitiveRoot ℂ_[p] p
  have havg := hζ.mul_map_subst_psiSeries_eq_sum_div P Q hQ0 (mazurBernoulliSeries c) hQF
  set κ : ℤ_[p] →+* ℂ_[p]⟦X⟧ := C.comp j
  set ι : ℂ_[p]⟦X⟧ →+* FractionRing (ℂ_[p]⟦X⟧) :=
    algebraMap (ℂ_[p]⟦X⟧) (FractionRing (ℂ_[p]⟦X⟧))
  have hYp : ι ((1 + X : ℂ_[p]⟦X⟧) ^ p - 1) ≠ 0 := by
    rw [← map_zero ι]
    exact (IsFractionRing.injective (ℂ_[p]⟦X⟧) (FractionRing (ℂ_[p]⟦X⟧))).ne
      (one_add_X_pow_sub_one_ne_zero hp.one_lt.le)
  have hYmp : ι (((1 + X : ℂ_[p]⟦X⟧) ^ m) ^ p - 1) ≠ 0 := by
    rw [← pow_mul, ← map_zero ι]
    exact (IsFractionRing.injective (ℂ_[p]⟦X⟧) (FractionRing (ℂ_[p]⟦X⟧))).ne
      (one_add_X_pow_sub_one_ne_zero (Nat.mul_pos hm hp.pos))
  have hterm (i : Fin p) :
      ι (P.eval₂ κ (C (ζ ^ (i : ℕ)) * (1 + X) - 1)) /
          ι (Q.eval₂ κ (C (ζ ^ (i : ℕ)) * (1 + X) - 1)) =
        1 / ι (C (ζ ^ (i : ℕ)) * (1 + X) - 1) -
          ι (C (m : ℂ_[p])) /
            ι (C ((ζ ^ m) ^ (i : ℕ)) * (1 + X) ^ m - 1) := by
    set T : ℂ_[p]⟦X⟧ := C (ζ ^ (i : ℕ)) * (1 + X) - 1
    have hTQ : T * Q.eval₂ κ T = C ((ζ ^ m) ^ (i : ℕ)) * (1 + X) ^ m - 1 := by
      have h := congrArg (Polynomial.eval₂ κ T) hXQ
      simp only [Polynomial.eval₂_mul, Polynomial.eval₂_sub, Polynomial.eval₂_pow,
        Polynomial.eval₂_add, Polynomial.eval₂_one, Polynomial.eval₂_X] at h
      have h1T : 1 + T = C (ζ ^ (i : ℕ)) * (1 + X) := by simp [T]
      rw [h, h1T, mul_pow, ← map_pow, ← pow_mul, mul_comm (i : ℕ) m, pow_mul]
    have hTP : T * P.eval₂ κ T = Q.eval₂ κ T - C (m : ℂ_[p]) := by
      simpa [κ, j, Polynomial.eval₂_mul, Polynomial.eval₂_sub, Polynomial.eval₂_X,
        Polynomial.eval₂_C] using congrArg (Polynomial.eval₂ κ T) hXP
    have hTm_ne : ι (C ((ζ ^ m) ^ (i : ℕ)) * (1 + X) ^ m - 1) ≠ 0 := by
      have hgeom : (∑ k ∈ Finset.range p, (C ((ζ ^ m) ^ (i : ℕ)) * (1 + X) ^ m) ^ k) *
          (C ((ζ ^ m) ^ (i : ℕ)) * (1 + X) ^ m - 1) = ((1 + X) ^ m) ^ p - 1 := by
        rw [geom_sum_mul, mul_pow, ← map_pow, ← pow_mul, mul_comm (i : ℕ) p, pow_mul,
          (hζ.pow_of_coprime m hcop).pow_eq_one, one_pow, map_one, one_mul]
      have hmul : ι (∑ k ∈ Finset.range p, (C ((ζ ^ m) ^ (i : ℕ)) * (1 + X) ^ m) ^ k) *
          ι (C ((ζ ^ m) ^ (i : ℕ)) * (1 + X) ^ m - 1) = ι (((1 + X) ^ m) ^ p - 1) := by
        rw [← map_mul, hgeom]
      exact right_ne_zero_of_mul (hmul.symm ▸ hYmp)
    have hTQ_iota : ι T * ι (Q.eval₂ κ T) = ι (C ((ζ ^ m) ^ (i : ℕ)) * (1 + X) ^ m - 1) := by
      rw [← map_mul, hTQ]
    have hT_ne : ι T ≠ 0 := left_ne_zero_of_mul (hTQ_iota.symm ▸ hTm_ne)
    have hQ_ne : ι (Q.eval₂ κ T) ≠ 0 := right_ne_zero_of_mul (hTQ_iota.symm ▸ hTm_ne)
    have hTP_iota : ι T * ι (P.eval₂ κ T) = ι (Q.eval₂ κ T) - ι (C (m : ℂ_[p])) := by
      rw [← map_mul, hTP, map_sub]
    rw [← hTQ_iota, div_sub_div _ _ hT_ne (mul_ne_zero hT_ne hQ_ne),
      div_eq_div_iff hQ_ne (mul_ne_zero hT_ne (mul_ne_zero hT_ne hQ_ne))]
    calc
      ι (P.eval₂ κ T) * (ι T * (ι T * ι (Q.eval₂ κ T))) =
          (ι T * ι (P.eval₂ κ T)) * (ι T * ι (Q.eval₂ κ T)) := by ring
      _ = (ι (Q.eval₂ κ T) - ι (C (m : ℂ_[p]))) * (ι T * ι (Q.eval₂ κ T)) := by rw [hTP_iota]
      _ = (1 * (ι T * ι (Q.eval₂ κ T)) - ι T * ι (C (m : ℂ_[p]))) * ι (Q.eval₂ κ T) := by ring
  simp_rw [hterm, Finset.sum_sub_distrib, div_eq_mul_one_div (ι (C (m : ℂ_[p]))),
    ← Finset.mul_sum] at havg
  rw [sum_inv_root_mul_sub_one hζ (1 + X) hYp,
    sum_inv_root_mul_sub_one (hζ.pow_of_coprime m hcop) ((1 + X) ^ m) hYmp] at havg
  have hb : HasSubst ((1 + X : ℤ_[p]⟦X⟧) ^ p - 1) :=
    HasSubst.of_constantCoeff_zero' (by simp)
  have hF_rel := congrArg (fun S ↦ PowerSeries.map j (substAlgHom hb S))
    (mul_binomialSeries_sub_one_mazurBernoulliSeries c)
  have hC_sub : PowerSeries.map j ((C (m : ℤ_[p])).subst ((1 + X : ℤ_[p]⟦X⟧) ^ p - 1)) =
      C (m : ℂ_[p]) := by
    rw [← coe_substAlgHom hb, ← algebraMap_eq, AlgHom.commutes, algebraMap_eq, map_C, map_natCast]
  rw [hc, binomialSeries_nat] at hF_rel
  simp only [map_mul, map_sub, map_one, map_pow, map_add,
    coe_substAlgHom hb, subst_X hb, map_X, hC_sub] at hF_rel
  have h1X : (1 : ℂ_[p]⟦X⟧) + ((1 + X) ^ p - 1) = (1 + X) ^ p := by ring
  rw [h1X, ← pow_mul, mul_comm p m, pow_mul] at hF_rel
  have hF_iota :
      ι ((1 + X) ^ p - 1) * ι (((1 + X) ^ m) ^ p - 1) *
          ι (PowerSeries.map j ((mazurBernoulliSeries c).subst ((1 + X) ^ p - 1))) =
        ι (((1 + X) ^ m) ^ p - 1) - ι (C (m : ℂ_[p])) * ι ((1 + X) ^ p - 1) := by
    rw [← map_mul, ← map_mul, hF_rel, map_sub, map_mul]
  have hF_div : ι (PowerSeries.map j ((mazurBernoulliSeries c).subst ((1 + X) ^ p - 1))) =
      1 / ι ((1 + X) ^ p - 1) - ι (C (m : ℂ_[p])) / ι (((1 + X) ^ m) ^ p - 1) := by
    rw [div_sub_div _ _ hYp hYmp, eq_div_iff (mul_ne_zero hYp hYmp)]
    linear_combination hF_iota
  have havg2 :
      (p : FractionRing (ℂ_[p]⟦X⟧)) *
          ι (PowerSeries.map j ((psiSeries p (mazurBernoulliSeries c)).subst ((1 + X) ^ p - 1))) =
        (p : FractionRing (ℂ_[p]⟦X⟧)) *
          ι (PowerSeries.map j ((mazurBernoulliSeries c).subst ((1 + X) ^ p - 1))) := by
    rw [havg, hF_div]; ring
  have hp_ne : (p : FractionRing (ℂ_[p]⟦X⟧)) ≠ 0 := by
    intro hp0
    rw [← map_natCast ι, ← map_zero ι] at hp0
    have hp0' := IsFractionRing.injective (ℂ_[p]⟦X⟧) (FractionRing (ℂ_[p]⟦X⟧)) hp0
    have hp0'' : (p : ℂ_[p]) = 0 := by simpa using congrArg constantCoeff hp0'
    exact (Nat.cast_ne_zero.mpr hp.ne_zero) hp0''
  have h2 := IsFractionRing.injective (ℂ_[p]⟦X⟧) (FractionRing (ℂ_[p]⟦X⟧))
    (mul_left_cancel₀ hp_ne havg2)
  have hj_inj : Function.Injective j :=
    (algebraMap ℚ_[p] ℂ_[p]).injective.comp fun _ _ h ↦ PadicInt.coe_inj.mp h
  simpa only [psiSeries_phi] using congrArg (psiSeries p) (PowerSeries.map_injective j hj_inj h2)

private lemma continuous_mazurBernoulliSeries :
    Continuous (mazurBernoulliSeries (p := p)) := by
  have hval_inv : Continuous fun c : ℤ_[p]ˣ ↦ ((c⁻¹ : ℤ_[p]ˣ) : ℤ_[p]) :=
    (PadicInt.continuous_inverse.comp Units.continuous_val).congr fun c ↦ Ring.inverse_unit c
  have hQ_coeff (d : ℕ) : Continuous fun c : ℤ_[p]ˣ ↦ coeff d (mazurBinomialQuotient c) :=
    ((PadicInt.continuous_choose (d + 1)).comp Units.continuous_val).congr fun c ↦
      (coeff_mazurBinomialQuotient c d).symm
  have hR_coeff (d : ℕ) : Continuous fun c : ℤ_[p]ˣ ↦ coeff d (mazurBinomialRemainder c) :=
    ((PadicInt.continuous_choose (d + 2)).comp Units.continuous_val).congr fun c ↦
      (coeff_mazurBinomialRemainder c d).symm
  have hinv_coeff : ∀ d, Continuous fun c : ℤ_[p]ˣ ↦
      coeff d (invOfUnit (mazurBinomialQuotient c) c) := by
    intro d
    induction d using Nat.strong_induction_on with
    | _ d ih =>
      rcases eq_or_ne d 0 with rfl | hd
      · exact hval_inv.congr fun c ↦ by rw [coeff_invOfUnit, ite_eq_left rfl]
      · have hsum : Continuous fun c : ℤ_[p]ˣ ↦
            ∑ x ∈ Finset.antidiagonal d,
              if x.2 < d then
                coeff x.1 (mazurBinomialQuotient c) *
                  coeff x.2 (invOfUnit (mazurBinomialQuotient c) c)
              else 0 :=
          continuous_finsetSum _ fun x _ ↦ by
            split_ifs with hx
            · exact (hQ_coeff x.1).mul (ih x.2 hx)
            · exact continuous_const
        exact (hval_inv.neg.mul hsum).congr fun c ↦ by
          change -((c⁻¹ : ℤ_[p]ˣ) : ℤ_[p]) * _ = _; rw [coeff_invOfUnit, ite_eq_right hd]
  have heq (c : ℤ_[p]ˣ) :
      (↑(isUnit_mazurBinomialQuotient c).unit⁻¹ : ℤ_[p]⟦X⟧) =
        invOfUnit (mazurBinomialQuotient c) c :=
    (isUnit_mazurBinomialQuotient c).mul_left_cancel <| by
      rw [IsUnit.mul_val_inv, mul_invOfUnit _ _ (constantCoeff_mazurBinomialQuotient c)]
  refine continuous_iff_continuousAt.mpr fun c ↦
    (WithPiTopology.tendsto_iff_coeff_tendsto _ _ _ _).mpr fun d ↦ ?_
  refine ((continuous_finsetSum (Finset.antidiagonal d) fun x _ ↦
    (hR_coeff x.1).mul (hinv_coeff x.2)).congr fun b ↦ ?_).continuousAt
  rw [mazurBernoulliSeries_def, heq, coeff_mul]; rfl

/-- Mazur's regularized Bernoulli series is fixed by Cartier's `ψ`-operator on `ℤ_[p]⟦X⟧`. -/
@[simp, grind =]
theorem psiSeries_mazurBernoulliSeries (c : ℤ_[p]ˣ) :
    psiSeries p (mazurBernoulliSeries c) = mazurBernoulliSeries c := by
  let u : ℕ → ℤ_[p]ˣ := fun n ↦
    have hpdvd : (p : ℤ_[p]) ∣ (c : ℤ_[p]) - ((c : ℤ_[p]).appr (n + 1) : ℤ_[p]) :=
      (dvd_pow_self _ (Nat.succ_ne_zero n)).trans (PadicInt.dvd_sub_appr (c : ℤ_[p]) (n + 1))
    have hu : IsUnit (((c : ℤ_[p]).appr (n + 1) : ℕ) : ℤ_[p]) := by
      by_contra hnu
      have hpa := PadicInt.not_isUnit_iff_dvd.mp hnu
      exact PadicInt.not_isUnit_iff_dvd.mpr (by simpa using dvd_add hpdvd hpa) c.isUnit
    hu.unit
  have hu_val (n : ℕ) : ((u n : ℤ_[p]) : ℤ_[p]) = ((c : ℤ_[p]).appr (n + 1) : ℤ_[p]) :=
    IsUnit.unit_spec _
  have hu_pos (n : ℕ) : 1 ≤ (c : ℤ_[p]).appr (n + 1) := by
    by_contra! h0
    have hval := hu_val n
    rw [show (c : ℤ_[p]).appr (n + 1) = 0 by omega, Nat.cast_zero] at hval
    exact (u n).ne_zero hval
  have htend : Filter.Tendsto u Filter.atTop (nhds c) := by
    rw [Units.isOpenEmbedding_val.isEmbedding.tendsto_nhds_iff]
    simpa [Function.comp_def, hu_val] using
      (PadicInt.tendsto_appr (c : ℤ_[p])).comp (Filter.tendsto_add_atTop_nat 1)
  have h1 : Filter.Tendsto (fun n ↦ psiSeries p (mazurBernoulliSeries (u n))) Filter.atTop
      (nhds (psiSeries p (mazurBernoulliSeries c))) :=
    (continuous_psiSeries.comp continuous_mazurBernoulliSeries).continuousAt.tendsto.comp htend
  have h2 : Filter.Tendsto (fun n ↦ mazurBernoulliSeries (u n)) Filter.atTop
      (nhds (mazurBernoulliSeries c)) :=
    continuous_mazurBernoulliSeries.continuousAt.tendsto.comp htend
  exact tendsto_nhds_unique (h1.congr fun n ↦
    psiSeries_mazurBernoulliSeries_of_val_eq_natCast (hu_pos n) (hu_val n)) h2

/-- Mazur's Bernoulli measure `μ_{1, c}` is fixed by Cartier's `ψ`-operator on `D(ℤ_[p], ℤ_[p])`. -/
@[simp, grind =]
theorem psiMeasure_mazurBernoulliMeasure (c : ℤ_[p]ˣ) :
    psiMeasure (mazurBernoulliMeasure c) = mazurBernoulliMeasure c := by
  apply injective_amiceTransform
  rw [← psiSeries_amiceTransform, amiceTransform_mazurBernoulliMeasure,
    psiSeries_mazurBernoulliSeries]

/-- The ambient unit restriction of `μ_{1, c}` equals `(1 - φ) μ_{1, c}`. -/
theorem unitRestriction_mazurBernoulliMeasure (c : ℤ_[p]ˣ) :
    unitRestriction (mazurBernoulliMeasure c) =
      mazurBernoulliMeasure c - phiMeasure (mazurBernoulliMeasure c) := by
  rw [unitRestriction_eq_id_sub_phiMeasure_comp_psiMeasure, LinearMap.sub_apply,
    LinearMap.id_apply, LinearMap.comp_apply, psiMeasure_mazurBernoulliMeasure]

private lemma phiMeasure_ordinaryMoment (μ : D(ℤ_[p], ℤ_[p])) (k : ℕ) :
    phiMeasure μ (ContinuousMap.id ℤ_[p] ^ k) =
      (p : ℤ_[p]) ^ k * μ (ContinuousMap.id ℤ_[p] ^ k) := by
  rw [phiMeasure_apply]
  have h : (ContinuousMap.id ℤ_[p] ^ k).comp (ContinuousMap.mulLeft (p : ℤ_[p])) =
      (p : ℤ_[p]) ^ k • (ContinuousMap.id ℤ_[p] ^ k) := by ext x; simp [mul_pow]
  rw [h, map_smul, smul_eq_mul]

private lemma restrictUnits_apply_unitsPowCharacter (μ : D(ℤ_[p], ℤ_[p])) (k : ℕ) :
    restrictUnits μ (unitsPowCharacter p k).toContinuousMap =
      unitRestriction μ (ContinuousMap.id ℤ_[p] ^ k) := by
  rw [← map_unitsVal_restrictUnits, map_apply]; congr 1; ext u; simp

/-- Integrating the power character `u ↦ u ^ k` against the intrinsic unit restriction of
`μ_{1, c}` removes the Euler factor at `p`, yielding
`(1 - p^k) (1 - c^(k + 1)) B_{k + 1} / (k + 1)` in `ℚ_[p]`. -/
theorem restrictUnits_mazurBernoulliMeasure_unitsPowCharacter (c : ℤ_[p]ˣ) (k : ℕ) :
    (restrictUnits (mazurBernoulliMeasure c) (unitsPowCharacter p k).toContinuousMap : ℚ_[p]) =
      (1 - (p : ℚ_[p]) ^ k) * (1 - ((c : ℤ_[p]) : ℚ_[p]) ^ (k + 1)) *
        (bernoulli (k + 1) : ℚ_[p]) / (k + 1) := by
  have hsub :
      (mazurBernoulliMeasure c - phiMeasure (mazurBernoulliMeasure c))
          (ContinuousMap.id ℤ_[p] ^ k) =
        mazurBernoulliMeasure c (ContinuousMap.id ℤ_[p] ^ k) -
          phiMeasure (mazurBernoulliMeasure c) (ContinuousMap.id ℤ_[p] ^ k) := by
    simp [← coe_toCLMEquiv]
  rw [restrictUnits_apply_unitsPowCharacter, unitRestriction_mazurBernoulliMeasure, hsub,
    phiMeasure_ordinaryMoment]
  push_cast
  rw [mazurBernoulliMeasure_ordinaryMoment]
  ring

/-! ### Shifted numerator measures and Kummer's congruences -/

/-- The Kubota-Leopoldt numerator measure `λ_c = restrictUnits (inverseWeight μ_{1, c})` in the
unit-group convolution algebra `D(ℤ_[p]ˣ, ℤ_[p])`. -/
def kubotaLeopoldtNumerator (c : ℤ_[p]ˣ) : D(ℤ_[p]ˣ, ℤ_[p]) :=
  restrictUnits (inverseWeight (mazurBernoulliMeasure c))

/-- Definitional unfolding of `AbstractMeasure.kubotaLeopoldtNumerator`. -/
theorem kubotaLeopoldtNumerator_def (c : ℤ_[p]ˣ) :
    kubotaLeopoldtNumerator c = restrictUnits (inverseWeight (mazurBernoulliMeasure c)) :=
  (rfl)

private lemma restrictUnits_inverseWeight_apply_unitsPowCharacter
    (μ : D(ℤ_[p], ℤ_[p])) {k : ℕ} (hk : 1 ≤ k) :
    restrictUnits (inverseWeight μ) (unitsPowCharacter p k).toContinuousMap =
      restrictUnits μ (unitsPowCharacter p (k - 1)).toContinuousMap := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero (by omega : k ≠ 0)
  rw [Nat.add_sub_cancel, restrictUnits_apply_unitsPowCharacter,
    restrictUnits_apply_unitsPowCharacter]
  have h1 : unitRestriction (inverseWeight μ) = inverseWeight μ :=
    (unitRestriction_eq_self_iff_restrictMultiples_eq_zero _).mpr
      (restrictMultiples_inverseWeight μ)
  rw [h1, inverseWeight_apply, unitRestriction_apply]
  congr 1; ext x
  by_cases hx : (p : ℤ_[p]) ∣ x
  · simp [hx]
  · lift x to ℤ_[p]ˣ using not_not.mp (mt PadicInt.not_isUnit_iff_dvd.mp hx)
    simp [hx, pow_succ', ← mul_assoc]

/-- For every `c : ℤ_[p]ˣ` and every `k ≥ 1`, evaluating `kubotaLeopoldtNumerator c` on the
positive power character `u ↦ u ^ k` yields `(c^k - 1) (1 - p^(k - 1)) (-B_k / k)` in `ℚ_[p]`. -/
theorem kubotaLeopoldtNumerator_unitsPowCharacter (c : ℤ_[p]ˣ) {k : ℕ} (hk : 1 ≤ k) :
    (kubotaLeopoldtNumerator c (unitsPowCharacter p k).toContinuousMap : ℚ_[p]) =
      (((c : ℤ_[p]) : ℚ_[p]) ^ k - 1) * (1 - (p : ℚ_[p]) ^ (k - 1)) *
        (-(bernoulli k : ℚ_[p]) / k) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero (by omega : k ≠ 0)
  rw [kubotaLeopoldtNumerator_def, restrictUnits_inverseWeight_apply_unitsPowCharacter _ hk,
    Nat.add_sub_cancel, restrictUnits_mazurBernoulliMeasure_unitsPowCharacter]
  push_cast; ring

/-- Convolution symmetry `(δ_a - 1) * λ_c = (δ_c - 1) * λ_a` in `D(ℤ_[p]ˣ, ℤ_[p])` for all
`a, c : ℤ_[p]ˣ`. -/
theorem dirac_sub_one_mul_kubotaLeopoldtNumerator_comm (a c : ℤ_[p]ˣ) :
    (dirac ℤ_[p] a - 1) * kubotaLeopoldtNumerator c =
      (dirac ℤ_[p] c - 1) * kubotaLeopoldtNumerator a := by
  apply sub_eq_zero.mp
  refine units_eq_zero_of_positive_moments _ fun k hk ↦ ?_
  rw [smul_eq_mul, mul_one, ← characterIntegralAlgHom_apply, map_sub, map_mul, map_mul, map_sub,
    map_sub, map_one, characterIntegralAlgHom_dirac, characterIntegralAlgHom_dirac,
    characterIntegralAlgHom_apply, characterIntegralAlgHom_apply, sub_eq_zero]
  apply PadicInt.coe_inj.mp
  push_cast
  rw [kubotaLeopoldtNumerator_unitsPowCharacter c hk,
    kubotaLeopoldtNumerator_unitsPowCharacter a hk]
  simp only [unitsPowCharacter_apply]; push_cast; ring

private lemma norm_unitsPowCharacter_sub_le
    {n k k' : ℕ} (hmod : k ≡ k' [MOD (p ^ n).totient]) (u : ℤ_[p]ˣ) :
    ‖unitsPowCharacter p k u - unitsPowCharacter p k' u‖ ≤ (p : ℝ) ^ (-(n : ℤ)) := by
  wlog hle : k ≤ k' generalizing k k'
  · rw [norm_sub_rev]; exact this hmod.symm (by omega)
  obtain ⟨q, rfl⟩ : ∃ q, k' = k + (p ^ n).totient * q :=
    ⟨(k' - k) / (p ^ n).totient, (Nat.add_sub_of_le hle).symm.trans
      (by rw [Nat.mul_div_cancel' ((Nat.modEq_iff_dvd' hle).mp hmod)])⟩
  have hmem : u ^ ((p ^ n).totient * q) ∈ unitsPrincipal p n := by
    rw [mem_unitsPrincipal_iff_toZModPow, Units.val_pow_eq_pow_val, map_pow]
    let v : (ZMod (p ^ n))ˣ := u.map (PadicInt.toZModPow n).toMonoidHom
    have hv : (v : ZMod (p ^ n)) = PadicInt.toZModPow n (u : ℤ_[p]) := rfl
    rw [← hv, pow_mul, ← Units.val_pow_eq_pow_val, ← ZMod.card_units_eq_totient,
      pow_card_eq_one, Units.val_one, one_pow]
  rw [mem_unitsPrincipal_iff_norm] at hmem
  have hsub : unitsPowCharacter p k u - unitsPowCharacter p (k + (p ^ n).totient * q) u =
      -(u : ℤ_[p]) ^ k * (((u ^ ((p ^ n).totient * q) : ℤ_[p]ˣ) : ℤ_[p]) - 1) := by
    simp only [unitsPowCharacter_apply, Units.val_pow_eq_pow_val, pow_add]; ring
  rwa [hsub, norm_mul, norm_neg, norm_pow, isUnit_iff.mp u.isUnit, one_pow, one_mul]

/-- Generalized Kummer congruence with auxiliary unit `c : ℤ_[p]ˣ`: for every `n : ℕ` and
`k, k' ≥ 1` with `k ≡ k' [MOD φ(p^n)]`, the regularized Euler-modified Bernoulli values at `k` and
`k'` agree modulo `p^n`. -/
theorem norm_sub_mul_bernoulli_div_le
    {n k k' : ℕ} (hk : 1 ≤ k) (hk' : 1 ≤ k')
    (hmod : k ≡ k' [MOD (p ^ n).totient]) (c : ℤ_[p]ˣ) :
    ‖(((c : ℤ_[p]) : ℚ_[p]) ^ k - 1) * (1 - (p : ℚ_[p]) ^ (k - 1)) * (bernoulli k : ℚ_[p]) / k -
      (((c : ℤ_[p]) : ℚ_[p]) ^ k' - 1) * (1 - (p : ℚ_[p]) ^ (k' - 1)) *
        (bernoulli k' : ℚ_[p]) / k'‖ ≤ (p : ℝ) ^ (-(n : ℤ)) := by
  have hbound : ‖(((kubotaLeopoldtNumerator c (unitsPowCharacter p k').toContinuousMap -
      kubotaLeopoldtNumerator c (unitsPowCharacter p k).toContinuousMap : ℤ_[p]) : ℚ_[p]))‖ ≤
      (p : ℝ) ^ (-(n : ℤ)) := by
    rw [PadicInt.norm_coe, ← map_sub]
    exact norm_apply_le_of_forall_norm_le (kubotaLeopoldtNumerator c)
      (f := (unitsPowCharacter p k').toContinuousMap - (unitsPowCharacter p k).toContinuousMap)
      fun u ↦ norm_unitsPowCharacter_sub_le hmod.symm u
  have heq : (((kubotaLeopoldtNumerator c (unitsPowCharacter p k').toContinuousMap -
      kubotaLeopoldtNumerator c (unitsPowCharacter p k).toContinuousMap : ℤ_[p]) : ℚ_[p])) =
      (((c : ℤ_[p]) : ℚ_[p]) ^ k - 1) * (1 - (p : ℚ_[p]) ^ (k - 1)) * (bernoulli k : ℚ_[p]) / k -
        (((c : ℤ_[p]) : ℚ_[p]) ^ k' - 1) * (1 - (p : ℚ_[p]) ^ (k' - 1)) *
          (bernoulli k' : ℚ_[p]) / k' := by
    push_cast
    rw [kubotaLeopoldtNumerator_unitsPowCharacter c hk',
      kubotaLeopoldtNumerator_unitsPowCharacter c hk]
    ring
  rwa [heq] at hbound

private lemma exists_root_of_unity_pow_sub_one_isUnit
    {k : ℕ} (hk_ndvd : ¬ (p - 1) ∣ k) :
    ∃ ω ∈ rootsOfUnity (p - 1) ℤ_[p], IsUnit (((ω : ℤ_[p]ˣ) : ℤ_[p]) ^ k - 1) := by
  have hp : p.Prime := Fact.out
  have hcard : Nat.card (rootsOfUnity (p - 1) ℤ_[p]) = p - 1 := card_rootsOfUnity_padicInt p
  have : Finite (rootsOfUnity (p - 1) ℤ_[p]) :=
    Nat.finite_of_card_ne_zero (by rw [hcard]; have := hp.two_le; omega)
  obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := rootsOfUnity (p - 1) ℤ_[p])
  have hord : orderOf g = p - 1 := by rw [orderOf_eq_card_of_forall_mem_zpowers hg, hcard]
  have hgk_ne : g ^ k ≠ 1 := fun hgk ↦ hk_ndvd (hord ▸ orderOf_dvd_iff_pow_eq_one.mpr hgk)
  refine ⟨(g : ℤ_[p]ˣ), g.property, ?_⟩
  by_contra hnu
  have hdvd : (p : ℤ_[p]) ∣ ((g : ℤ_[p]ˣ) : ℤ_[p]) ^ k - 1 := PadicInt.not_isUnit_iff_dvd.mp hnu
  have hmem1 : (g : ℤ_[p]ˣ) ^ k ∈ unitsPrincipal p 1 := by
    rw [mem_unitsPrincipal_iff, pow_one, Units.val_pow_eq_pow_val]; exact hdvd
  have hdisj := (isComplement'_rootsOfUnity_unitsPrincipal_one p).disjoint
  exact hgk_ne (Subtype.ext (Subgroup.mem_bot.mp
    (Subgroup.disjoint_def.mp hdisj (pow_mem g.property k) hmem1)))

private lemma norm_pow_sub_one_eq_one_of_isUnit {ω : ℤ_[p]ˣ} {k : ℕ}
    (h : IsUnit (((ω : ℤ_[p]ˣ) : ℤ_[p]) ^ k - 1)) :
    ‖(((ω : ℤ_[p]) : ℚ_[p]) ^ k - 1)‖ = 1 := by
  have hcoe : (((ω : ℤ_[p]) : ℚ_[p]) ^ k - 1) = ((((ω : ℤ_[p]) ^ k - 1 : ℤ_[p])) : ℚ_[p]) := by
    push_cast; rfl
  rw [hcoe]; exact isUnit_iff.mp h

private lemma pow_eq_of_mem_rootsOfUnity_of_modEq {ω : ℤ_[p]ˣ}
    (hω : ω ∈ rootsOfUnity (p - 1) ℤ_[p]) {k k' : ℕ} (hmod : k ≡ k' [MOD p - 1]) :
    ω ^ k = ω ^ k' := by
  have hpow : ω ^ (p - 1) = 1 := (mem_rootsOfUnity _ _).mp hω
  wlog hle : k ≤ k' generalizing k k'
  · exact (this hmod.symm (by omega)).symm
  obtain ⟨q, rfl⟩ : ∃ q, k' = k + (p - 1) * q :=
    ⟨(k' - k) / (p - 1), (Nat.add_sub_of_le hle).symm.trans
      (by rw [Nat.mul_div_cancel' ((Nat.modEq_iff_dvd' hle).mp hmod)])⟩
  rw [pow_add, pow_mul, hpow, one_pow, mul_one]

/-- Classical Kummer integrality: for `k ≥ 1` with `¬ (p - 1) ∣ k` (which in particular forces `p`
to be an odd prime), the Euler-modified Bernoulli value `(1 - p^(k - 1)) B_k / k` has `p`-adic norm
at most `1`. -/
theorem norm_one_sub_p_pow_mul_bernoulli_div_le_one
    {k : ℕ} (hk : 1 ≤ k) (hk_ndvd : ¬ (p - 1) ∣ k) :
    ‖(1 - (p : ℚ_[p]) ^ (k - 1)) * (bernoulli k : ℚ_[p]) / k‖ ≤ 1 := by
  obtain ⟨ω, -, hω_unit⟩ := exists_root_of_unity_pow_sub_one_isUnit hk_ndvd
  have hnorm1 := norm_pow_sub_one_eq_one_of_isUnit hω_unit
  have hmom :
      ‖(((ω : ℤ_[p]) : ℚ_[p]) ^ k - 1) *
        ((1 - (p : ℚ_[p]) ^ (k - 1)) * (bernoulli k : ℚ_[p]) / k)‖ ≤ 1 := by
    have h :
        ‖((kubotaLeopoldtNumerator ω (unitsPowCharacter p k).toContinuousMap : ℤ_[p]) : ℚ_[p])‖ ≤
          1 :=
      (kubotaLeopoldtNumerator ω (unitsPowCharacter p k).toContinuousMap).norm_le_one
    rw [kubotaLeopoldtNumerator_unitsPowCharacter ω hk] at h
    have heq :
        (((ω : ℤ_[p]) : ℚ_[p]) ^ k - 1) * (1 - (p : ℚ_[p]) ^ (k - 1)) *
          (-(bernoulli k : ℚ_[p]) / k) =
        -((((ω : ℤ_[p]) : ℚ_[p]) ^ k - 1) *
          ((1 - (p : ℚ_[p]) ^ (k - 1)) * (bernoulli k : ℚ_[p]) / k)) := by ring
    rwa [heq, norm_neg] at h
  rwa [norm_mul, hnorm1, one_mul] at hmom

/-- Classical Kummer congruences: for `n ≥ 1` and `k, k' ≥ 1` with `¬ (p - 1) ∣ k` (which forces
`p` to be an odd prime) and `k ≡ k' [MOD φ(p^n)]`, both `(1 - p^(k - 1)) B_k / k` and
`(1 - p^(k' - 1)) B_{k'} / k'` are `p`-integral and satisfy
`‖(1 - p^(k - 1)) B_k / k - (1 - p^(k' - 1)) B_{k'} / k'‖ ≤ p^(-n)`. -/
theorem norm_one_sub_p_pow_mul_bernoulli_div_sub_le
    {n k k' : ℕ} (hn : 1 ≤ n) (hk : 1 ≤ k) (hk' : 1 ≤ k')
    (hk_ndvd : ¬ (p - 1) ∣ k) (hmod : k ≡ k' [MOD (p ^ n).totient]) :
    ‖(1 - (p : ℚ_[p]) ^ (k - 1)) * (bernoulli k : ℚ_[p]) / k‖ ≤ 1 ∧
      ‖(1 - (p : ℚ_[p]) ^ (k' - 1)) * (bernoulli k' : ℚ_[p]) / k'‖ ≤ 1 ∧
      ‖(1 - (p : ℚ_[p]) ^ (k - 1)) * (bernoulli k : ℚ_[p]) / k -
        (1 - (p : ℚ_[p]) ^ (k' - 1)) * (bernoulli k' : ℚ_[p]) / k'‖ ≤
          (p : ℝ) ^ (-(n : ℤ)) := by
  have hp : p.Prime := Fact.out
  have hdvd_tot : p - 1 ∣ (p ^ n).totient := by
    rw [Nat.totient_prime_pow hp hn]; exact dvd_mul_left (p - 1) _
  have hmod_p1 : k ≡ k' [MOD p - 1] := hmod.of_dvd hdvd_tot
  have hk'_ndvd : ¬ (p - 1) ∣ k' := fun h ↦ hk_ndvd ((Nat.ModEq.dvd_iff hmod_p1 dvd_rfl).mpr h)
  refine ⟨norm_one_sub_p_pow_mul_bernoulli_div_le_one hk hk_ndvd,
    norm_one_sub_p_pow_mul_bernoulli_div_le_one hk' hk'_ndvd, ?_⟩
  obtain ⟨ω, hω_mem, hω_unit⟩ := exists_root_of_unity_pow_sub_one_isUnit hk_ndvd
  have hω_val_eq : (((ω : ℤ_[p]) : ℚ_[p]) ^ k) = (((ω : ℤ_[p]) : ℚ_[p]) ^ k') := by
    simpa only [Units.val_pow_eq_pow_val, PadicInt.coe_pow] using
      congrArg (fun u : ℤ_[p]ˣ ↦ ((u : ℤ_[p]) : ℚ_[p]))
        (pow_eq_of_mem_rootsOfUnity_of_modEq hω_mem hmod_p1)
  have hnorm1 := norm_pow_sub_one_eq_one_of_isUnit hω_unit
  have hgen := norm_sub_mul_bernoulli_div_le hk hk' hmod ω
  rw [← hω_val_eq] at hgen
  have hfactor :
      (((ω : ℤ_[p]) : ℚ_[p]) ^ k - 1) * (1 - (p : ℚ_[p]) ^ (k - 1)) * (bernoulli k : ℚ_[p]) / k -
        (((ω : ℤ_[p]) : ℚ_[p]) ^ k - 1) * (1 - (p : ℚ_[p]) ^ (k' - 1)) *
          (bernoulli k' : ℚ_[p]) / k' =
      (((ω : ℤ_[p]) : ℚ_[p]) ^ k - 1) *
        ((1 - (p : ℚ_[p]) ^ (k - 1)) * (bernoulli k : ℚ_[p]) / k -
          (1 - (p : ℚ_[p]) ^ (k' - 1)) * (bernoulli k' : ℚ_[p]) / k') := by ring
  rwa [hfactor, norm_mul, hnorm1, one_mul] at hgen

end MazurBernoulli

/-! ### The Kubota-Leopoldt `p`-adic zeta pseudo-measure and interpolation -/

section KubotaLeopoldtZeta

section Defs

variable (p : ℕ) [Fact p.Prime]

/-- The canonical topological-generator candidate `1 + p` as a unit in `ℤ_[p]ˣ`. -/
def oneAddPUnit : ℤ_[p]ˣ :=
  (PadicInt.isUnit_one_add_of_dvd (dvd_refl (p : ℤ_[p]))).unit

/-- Definitional unfolding of `AbstractMeasure.oneAddPUnit`. -/
theorem oneAddPUnit_def :
    oneAddPUnit p = (PadicInt.isUnit_one_add_of_dvd (dvd_refl (p : ℤ_[p]))).unit :=
  (rfl)

/-- The underlying `p`-adic integer of `oneAddPUnit p` is `1 + p`. -/
@[simp, grind =]
theorem val_oneAddPUnit : ((oneAddPUnit p : ℤ_[p]ˣ) : ℤ_[p]) = 1 + p :=
  IsUnit.unit_spec _

/-- The clearing factor `δ_{1 + p} - 1` is a non-zero-divisor of `D(ℤ_[p]ˣ, ℤ_[p])`. -/
theorem dirac_oneAddPUnit_sub_one_mem_nonZeroDivisors :
    dirac ℤ_[p] (oneAddPUnit p) - 1 ∈ D(ℤ_[p]ˣ, ℤ_[p])⁰ :=
  dirac_sub_one_mem_nonZeroDivisors_of_val_eq_natCast (n := 1 + p)
    (by have := (Fact.out : p.Prime).two_le; omega)
    (by rw [val_oneAddPUnit]; push_cast; rfl)

/-- The raw Kubota-Leopoldt element `λ_{1 + p} / (δ_{1 + p} - 1)` in the total quotient ring
`FractionRing D(ℤ_[p]ˣ, ℤ_[p])`. -/
def kubotaLeopoldtZetaRaw : FractionRing D(ℤ_[p]ˣ, ℤ_[p]) :=
  IsLocalization.mk' (FractionRing D(ℤ_[p]ˣ, ℤ_[p]))
    (kubotaLeopoldtNumerator (oneAddPUnit p))
    ⟨dirac ℤ_[p] (oneAddPUnit p) - 1, dirac_oneAddPUnit_sub_one_mem_nonZeroDivisors p⟩

/-- Definitional unfolding of `AbstractMeasure.kubotaLeopoldtZetaRaw`. -/
theorem kubotaLeopoldtZetaRaw_def :
    kubotaLeopoldtZetaRaw p =
      IsLocalization.mk' (FractionRing D(ℤ_[p]ˣ, ℤ_[p]))
        (kubotaLeopoldtNumerator (oneAddPUnit p))
        ⟨dirac ℤ_[p] (oneAddPUnit p) - 1, dirac_oneAddPUnit_sub_one_mem_nonZeroDivisors p⟩ :=
  (rfl)

private lemma algebraMap_kubotaLeopoldtNumerator_eq_mul (a : ℤ_[p]ˣ) :
    algebraMap D(ℤ_[p]ˣ, ℤ_[p]) (FractionRing D(ℤ_[p]ˣ, ℤ_[p])) (kubotaLeopoldtNumerator a) =
      algebraMap D(ℤ_[p]ˣ, ℤ_[p]) (FractionRing D(ℤ_[p]ˣ, ℤ_[p])) (diracHom a - 1) *
        kubotaLeopoldtZetaRaw p := by
  rw [kubotaLeopoldtZetaRaw_def, diracHom_apply, IsLocalization.mul_mk'_eq_mk'_of_mul,
    dirac_sub_one_mul_kubotaLeopoldtNumerator_comm a (oneAddPUnit p)]
  exact (IsLocalization.mk'_mul_cancel_left (M := D(ℤ_[p]ˣ, ℤ_[p])⁰)
    (S := FractionRing D(ℤ_[p]ˣ, ℤ_[p])) (kubotaLeopoldtNumerator a)
    ⟨dirac ℤ_[p] (oneAddPUnit p) - 1, dirac_oneAddPUnit_sub_one_mem_nonZeroDivisors p⟩).symm

/-- The raw quotient `kubotaLeopoldtZetaRaw p` is a pseudo-measure on `ℤ_[p]ˣ`. -/
theorem kubotaLeopoldtZetaRaw_mem_unitsPseudomeasures :
    kubotaLeopoldtZetaRaw p ∈ unitsPseudomeasures p :=
  Iwasawa.mem_pseudomeasures_iff.mpr fun a ↦
    ⟨kubotaLeopoldtNumerator a, algebraMap_kubotaLeopoldtNumerator_eq_mul p a⟩

/-- The Kubota-Leopoldt `p`-adic zeta pseudo-measure `ζ_p ∈ unitsPseudomeasures p`. -/
def kubotaLeopoldtZeta : unitsPseudomeasures p :=
  ⟨kubotaLeopoldtZetaRaw p, kubotaLeopoldtZetaRaw_mem_unitsPseudomeasures p⟩

/-- Definitional unfolding of `AbstractMeasure.kubotaLeopoldtZeta`. -/
theorem kubotaLeopoldtZeta_def :
    kubotaLeopoldtZeta p =
      ⟨kubotaLeopoldtZetaRaw p, kubotaLeopoldtZetaRaw_mem_unitsPseudomeasures p⟩ :=
  (rfl)

/-- Coercing `kubotaLeopoldtZeta p` into `FractionRing D(ℤ_[p]ˣ, ℤ_[p])` recovers
`kubotaLeopoldtZetaRaw p`. -/
@[simp, grind =]
theorem coe_kubotaLeopoldtZeta :
    (kubotaLeopoldtZeta p : FractionRing D(ℤ_[p]ˣ, ℤ_[p])) = kubotaLeopoldtZetaRaw p :=
  (rfl)

/-- For every unit `a : ℤ_[p]ˣ`, the cleared numerator `(δ_a - 1) ζ_p` equals
`kubotaLeopoldtNumerator a`. -/
@[simp, grind =]
theorem numerator_kubotaLeopoldtZeta (a : ℤ_[p]ˣ) :
    Iwasawa.numerator (diracHom (R := ℤ_[p])) (FractionRing D(ℤ_[p]ˣ, ℤ_[p])) a
      (kubotaLeopoldtZeta p) = kubotaLeopoldtNumerator a :=
  Iwasawa.numerator_eq_of_algebraMap_eq <| by
    rw [coe_kubotaLeopoldtZeta]; exact algebraMap_kubotaLeopoldtNumerator_eq_mul p a

end Defs

section Interpolation

variable {p : ℕ} [Fact p.Prime]

/-- Auxiliary-unit independence: for any unit `c : ℤ_[p]ˣ` whose clearing factor `δ_c - 1` is a
non-zero-divisor of `D(ℤ_[p]ˣ, ℤ_[p])`, `ζ_p = λ_c / (δ_c - 1)` in
`FractionRing D(ℤ_[p]ˣ, ℤ_[p])`. -/
theorem coe_kubotaLeopoldtZeta_eq_mk' {c : ℤ_[p]ˣ}
    (hc : dirac ℤ_[p] c - 1 ∈ D(ℤ_[p]ˣ, ℤ_[p])⁰) :
    (kubotaLeopoldtZeta p : FractionRing D(ℤ_[p]ˣ, ℤ_[p])) =
      IsLocalization.mk' (FractionRing D(ℤ_[p]ˣ, ℤ_[p]))
        (kubotaLeopoldtNumerator c) ⟨dirac ℤ_[p] c - 1, hc⟩ := by
  symm
  rw [IsLocalization.mk'_eq_iff_eq_mul, coe_kubotaLeopoldtZeta]
  simpa only [diracHom_apply, mul_comm] using algebraMap_kubotaLeopoldtNumerator_eq_mul p c

/-- Auxiliary-unit independence for units of infinite multiplicative order: if `¬ IsOfFinOrder c`,
then `ζ_p = λ_c / (δ_c - 1)` in `FractionRing D(ℤ_[p]ˣ, ℤ_[p])`. -/
theorem coe_kubotaLeopoldtZeta_eq_mk'_of_not_isOfFinOrder {c : ℤ_[p]ˣ}
    (hc : ¬ IsOfFinOrder c) :
    (kubotaLeopoldtZeta p : FractionRing D(ℤ_[p]ˣ, ℤ_[p])) =
      IsLocalization.mk' (FractionRing D(ℤ_[p]ˣ, ℤ_[p]))
        (kubotaLeopoldtNumerator c)
        ⟨dirac ℤ_[p] c - 1, (dirac_sub_one_mem_nonZeroDivisors_iff c).mpr hc⟩ :=
  coe_kubotaLeopoldtZeta_eq_mk' ((dirac_sub_one_mem_nonZeroDivisors_iff c).mpr hc)

/-- Kubota-Leopoldt special-value interpolation: for every positive integer `k ≥ 1`, evaluating
`kubotaLeopoldtZeta p` at the nontrivial power character `t_k : u ↦ u ^ k` yields
`(1 - p^(k - 1)) (-B_k / k)` in `ℚ_[p]`. -/
theorem unitCharacterEval_unitsPowCharacter_kubotaLeopoldtZeta
    {k : ℕ} (hk : 0 < k) :
    (unitsPowCharacter p k).unitCharacterEval (unitsPowCharacter_ne_one hk)
        (kubotaLeopoldtZeta p) =
      (1 - (p : ℚ_[p]) ^ (k - 1)) * (-(bernoulli k : ℚ_[p]) / k) := by
  have hc0 : unitsPowCharacter p k (oneAddPUnit p) ≠ 1 := by
    intro h1
    rw [unitsPowCharacter_apply, val_oneAddPUnit] at h1
    have hnat : (1 + p) ^ k = 1 := by exact_mod_cast h1
    exact (Nat.one_lt_pow hk.ne' (by have := (Fact.out : p.Prime).two_le; omega)).ne' hnat
  have hsub_ne : ((unitsPowCharacter p k (oneAddPUnit p) : ℤ_[p]) : ℚ_[p]) - 1 ≠ 0 :=
    PadicInt.coe_ne_zero.mpr (sub_ne_zero.mpr hc0)
  rw [unitCharacterEval_eq_div _ (unitsPowCharacter_ne_one hk) hc0,
    numerator_kubotaLeopoldtZeta, kubotaLeopoldtNumerator_unitsPowCharacter _ hk]
  have hpow : (((oneAddPUnit p : ℤ_[p]) : ℚ_[p]) ^ k - 1) =
      ((unitsPowCharacter p k (oneAddPUnit p) : ℤ_[p]) : ℚ_[p]) - 1 := by
    simp [unitsPowCharacter_apply]
  rw [hpow, mul_assoc, mul_div_cancel_left₀ _ hsub_ne]

variable (p) in
/-- Non-tautology witness: for every prime `p`, the Kubota-Leopoldt zeta pseudo-measure is nonzero,
taking value `0` at `k = 1` (where the Euler factor `1 - p^0` vanishes) and the nonzero value
`(1 - p) (-1 / 12)` at `k = 2`. -/
theorem kubotaLeopoldtZeta_ne_zero :
    (unitsPowCharacter p 1).unitCharacterEval (unitsPowCharacter_ne_one one_pos)
        (kubotaLeopoldtZeta p) = 0 ∧
      (unitsPowCharacter p 2).unitCharacterEval (unitsPowCharacter_ne_one two_pos)
        (kubotaLeopoldtZeta p) ≠ 0 ∧
      kubotaLeopoldtZeta p ≠ 0 := by
  have hp : p.Prime := Fact.out
  have h1 : (unitsPowCharacter p 1).unitCharacterEval (unitsPowCharacter_ne_one one_pos)
      (kubotaLeopoldtZeta p) = 0 := by
    rw [unitCharacterEval_unitsPowCharacter_kubotaLeopoldtZeta one_pos, Nat.sub_self, pow_zero,
      sub_self, zero_mul]
  have h2 : (unitsPowCharacter p 2).unitCharacterEval (unitsPowCharacter_ne_one two_pos)
      (kubotaLeopoldtZeta p) ≠ 0 := by
    rw [unitCharacterEval_unitsPowCharacter_kubotaLeopoldtZeta two_pos, bernoulli_two]
    have hp1 : (1 - (p : ℚ_[p]) ^ (2 - 1)) ≠ 0 := by
      rw [show 2 - 1 = 1 from rfl, pow_one, sub_ne_zero, ne_comm]
      exact_mod_cast hp.ne_one
    have hb2 : -(↑(6⁻¹ : ℚ) : ℚ_[p]) / (2 : ℚ_[p]) ≠ 0 := by norm_num
    simpa using mul_ne_zero hp1 hb2
  refine ⟨h1, h2, fun h0 ↦ h2 ?_⟩
  rw [h0, map_zero]

end Interpolation

end KubotaLeopoldtZeta

end AbstractMeasure
