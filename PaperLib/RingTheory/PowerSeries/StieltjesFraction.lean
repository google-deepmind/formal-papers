module

public import PaperLib.Combinatorics.LatticePath.ContinuedFraction
public import PaperLib.RingTheory.PowerSeries.ContinuedFraction

/-!
# Formal Stieltjes Continued Fractions in Power Series Rings

This module develops formal Stieltjes continued fractions (S-fractions)
$$1 / (1 - d_0 X / (1 - d_1 X / \cdots)), \qquad c_0 / (1 - c_1 X / (1 - c_2 X / \cdots))$$
in univariate formal power series rings `R⟦X⟧` over an arbitrary commutative ring `R`,
specializing the general continued-fraction theory of
`PaperLib.RingTheory.PowerSeries.ContinuedFraction` and factoring through the canonical S-fraction
`PaperLib.PowerSeries.sFraction`.

We define the normalized unit S-fraction `PowerSeries.stieltjesUnit` and general S-fraction
`PowerSeries.stieltjesFraction`, establish their constant coefficients and unconditional unitness
of `stieltjesUnit`, prove the tail-shift equations, tail-sequence uniqueness, functoriality under
`PowerSeries.map`, and low-order coefficients up to degree `2`.

We also introduce the polynomial continuant sequences `PowerSeries.sFracNum` and
`PowerSeries.sFracDen` in `R[X]`, verify their constant coefficients `1` and degree bounds
`(m + 1) / 2` and `m / 2`, bridge them to `PowerSeries.cfNum` and `PowerSeries.cfDen`, prove the
determinant identity `sFracNum d (m + 1) * sFracDen d m - sFracNum d m * sFracDen d (m + 1) =`
`-(∏ k ∈ Finset.range (m + 1), Polynomial.C (d k)) * Polynomial.X ^ (m + 1)`, and establish
order-`(m + 1)` Padé-type approximation `stieltjesUnit d * (sFracNum d m : R⟦X⟧) -`
`(sFracDen d m : R⟦X⟧)` with exact `(m + 1)`-st coefficient `∏ k ∈ Finset.range (m + 1), d k`.

## Main declarations

* `PowerSeries.stieltjesUnit`, `PowerSeries.stieltjesFraction`: formal unit and general S-fractions
  in `R⟦X⟧`.
* `PowerSeries.constantCoeff_stieltjesUnit`, `PowerSeries.isUnit_stieltjesUnit`,
  `PowerSeries.constantCoeff_stieltjesFraction`: constant-term and unit APIs.
* `PowerSeries.stieltjesUnit_mul_one_sub`, `PowerSeries.stieltjesUnit_eq_inv_one_sub`,
  `PowerSeries.stieltjesFraction_eq_C_mul_inv`, `PowerSeries.eq_stieltjesUnit_of_shift`,
  `PowerSeries.eq_stieltjesUnit_shift_of_shift`, `PowerSeries.eq_stieltjesFraction_of_shift`:
  shift equations and uniqueness characterizations.
* `PowerSeries.map_stieltjesUnit`, `PowerSeries.map_stieltjesFraction`: functoriality under
  `PowerSeries.map`.
* `PowerSeries.coeff_one_stieltjesUnit`, `PowerSeries.coeff_two_stieltjesUnit`,
  `PowerSeries.coeff_one_stieltjesFraction`, `PowerSeries.coeff_two_stieltjesFraction`:
  low-order coefficient formulas.
* `PowerSeries.sFracNum`, `PowerSeries.sFracDen`, `PowerSeries.natDegree_sFracNum_le`,
  `PowerSeries.natDegree_sFracDen_le`, `PowerSeries.coe_sFracNum_eq_cfNum`,
  `PowerSeries.coe_sFracDen_eq_cfDen`: polynomial S-fraction continuants and degree bounds.
* `PowerSeries.sFracNum_succ_mul_sFracDen_sub`,
  `PowerSeries.le_order_stieltjesUnit_mul_sFracNum_sub_sFracDen`,
  `PowerSeries.coeff_stieltjesUnit_mul_sFracNum_sub_sFracDen_eq_zero`,
  `PowerSeries.coeff_succ_stieltjesUnit_mul_sFracNum_sub_sFracDen`: continuant determinant and
  Padé approximation theorems.
* `PowerSeries.stieltjesUnit_const_one_sq`, `PowerSeries.stieltjesFraction_zero_head`: concrete
  Catalan and degenerate-head witnesses.

## References

* Thomas Scheuerle, *Direct Generation of a Somos-4 Sequence from an Algebraic Generating
  Function*, arXiv:2609.15754 (2026) (source licensed under CC BY 4.0).
-/

public section

namespace PowerSeries

open scoped Polynomial

section CommRing

variable {R : Type*} [CommRing R]

private lemma isUnit_constantCoeff_one (_k : ℕ) :
    IsUnit (constantCoeff (1 : R⟦X⟧)) := by
  rw [constantCoeff_one]
  exact isUnit_one

private lemma constantCoeff_neg_C_mul_X (d : ℕ → R) (k : ℕ) :
    constantCoeff (-(C (d k) * X)) = 0 := by
  simp

private lemma coeff_lt_one_neg_C_mul_X (d : ℕ → R) (k : ℕ) :
    ∀ i < 1, coeff i (-(C (d k) * X)) = 0 := fun i hi ↦ by
  rw [Nat.lt_one_iff.mp hi, coeff_zero_eq_constantCoeff_apply, constantCoeff_neg_C_mul_X]

/-- Formal unit Stieltjes continued fraction `1 / (1 - d₀ X / (1 - d₁ X / ...))` in `R⟦X⟧`,
defined via the canonical S-fraction `PaperLib.PowerSeries.sFraction d`. -/
noncomputable def stieltjesUnit (d : ℕ → R) : R⟦X⟧ :=
  PaperLib.PowerSeries.sFraction d

/-- Definitional expansion of `PowerSeries.stieltjesUnit`. -/
theorem stieltjesUnit_def (d : ℕ → R) :
    stieltjesUnit d = Ring.inverse (cfLimit (fun _ ↦ 1) (fun k ↦ -(C (d k) * X))) := by rfl

/-- Formal Stieltjes continued fraction `c₀ / (1 - c₁ X / (1 - c₂ X / ...))` in `R⟦X⟧`,
defined as `C (c 0) * stieltjesUnit (fun k ↦ c (k + 1))`. -/
noncomputable def stieltjesFraction (c : ℕ → R) : R⟦X⟧ :=
  C (c 0) * stieltjesUnit (fun k ↦ c (k + 1))

/-- Definitional expansion of `PowerSeries.stieltjesFraction`. -/
theorem stieltjesFraction_def (c : ℕ → R) :
    stieltjesFraction c = C (c 0) * stieltjesUnit (fun k ↦ c (k + 1)) := by rfl

/-- The constant coefficient of `PowerSeries.stieltjesUnit d` is `1`. -/
@[simp, grind =]
theorem constantCoeff_stieltjesUnit (d : ℕ → R) : constantCoeff (stieltjesUnit d) = 1 :=
  PaperLib.PowerSeries.constantCoeff_sFraction d

/-- The degree-`0` coefficient of `PowerSeries.stieltjesUnit d` is `1`. -/
theorem coeff_zero_stieltjesUnit (d : ℕ → R) : coeff 0 (stieltjesUnit d) = 1 := by
  rw [coeff_zero_eq_constantCoeff_apply, constantCoeff_stieltjesUnit]

/-- `PowerSeries.stieltjesUnit d` is unconditionally a unit in `R⟦X⟧`. -/
@[simp]
theorem isUnit_stieltjesUnit (d : ℕ → R) : IsUnit (stieltjesUnit d) :=
  PaperLib.PowerSeries.isUnit_sFraction d

/-- The constant coefficient of `PowerSeries.stieltjesFraction c` is `c 0`. -/
@[simp, grind =]
theorem constantCoeff_stieltjesFraction (c : ℕ → R) :
    constantCoeff (stieltjesFraction c) = c 0 := by
  rw [stieltjesFraction_def, map_mul, constantCoeff_C, constantCoeff_stieltjesUnit, mul_one]

/-- The degree-`0` coefficient of `PowerSeries.stieltjesFraction c` is `c 0`. -/
theorem coeff_zero_stieltjesFraction (c : ℕ → R) : coeff 0 (stieltjesFraction c) = c 0 := by
  rw [coeff_zero_eq_constantCoeff_apply, constantCoeff_stieltjesFraction]

/-- Right-shift multiplication identity for `PowerSeries.stieltjesUnit`:
`stieltjesUnit d * (1 - C (d 0) * X * stieltjesUnit (fun k ↦ d (k + 1))) = 1`. -/
theorem stieltjesUnit_mul_one_sub (d : ℕ → R) :
    stieltjesUnit d * (1 - C (d 0) * X * stieltjesUnit (fun k ↦ d (k + 1))) = 1 :=
  PaperLib.PowerSeries.sFraction_mul_one_sub d

/-- Left-shift multiplication identity for `PowerSeries.stieltjesUnit`:
`(1 - C (d 0) * X * stieltjesUnit (fun k ↦ d (k + 1))) * stieltjesUnit d = 1`. -/
theorem one_sub_mul_stieltjesUnit (d : ℕ → R) :
    (1 - C (d 0) * X * stieltjesUnit (fun k ↦ d (k + 1))) * stieltjesUnit d = 1 := by
  rw [mul_comm, stieltjesUnit_mul_one_sub]

/-- Recursive inverse identity for `PowerSeries.stieltjesUnit`:
`stieltjesUnit d = Ring.inverse (1 - C (d 0) * X * stieltjesUnit (fun k ↦ d (k + 1)))`. -/
theorem stieltjesUnit_eq_inv_one_sub (d : ℕ → R) :
    stieltjesUnit d = Ring.inverse (1 - C (d 0) * X * stieltjesUnit (fun k ↦ d (k + 1))) :=
  PaperLib.PowerSeries.sFraction_eq d

/-- Right-shift multiplication identity for `PowerSeries.stieltjesFraction`:
`stieltjesFraction c * (1 - X * stieltjesFraction (fun k ↦ c (k + 1))) = C (c 0)`. -/
theorem stieltjesFraction_mul_one_sub (c : ℕ → R) :
    stieltjesFraction c * (1 - X * stieltjesFraction (fun k ↦ c (k + 1))) = C (c 0) := by
  rw [stieltjesFraction_def, stieltjesFraction_def, mul_assoc]
  have hmul : X * (C (c 1) * stieltjesUnit (fun k ↦ c (k + 1 + 1))) =
      C (c 1) * X * stieltjesUnit (fun k ↦ c (k + 1 + 1)) := by
    ring
  rw [hmul, stieltjesUnit_mul_one_sub (fun k ↦ c (k + 1)), mul_one]

/-- Recursive shift identity for `PowerSeries.stieltjesFraction`:
`stieltjesFraction c = C (c 0) * Ring.inverse (1 - X * stieltjesFraction (fun k ↦ c (k + 1)))`. -/
theorem stieltjesFraction_eq_C_mul_inv (c : ℕ → R) :
    stieltjesFraction c =
      C (c 0) * Ring.inverse (1 - X * stieltjesFraction (fun k ↦ c (k + 1))) := by
  rw [stieltjesFraction_def, stieltjesFraction_def,
    stieltjesUnit_eq_inv_one_sub (fun k ↦ c (k + 1))]
  have hmul : X * (C (c 1) * stieltjesUnit (fun k ↦ c (k + 1 + 1))) =
      C (c 1) * X * stieltjesUnit (fun k ↦ c (k + 1 + 1)) := by
    ring
  rw [hmul]

/-- Uniqueness from the tail-shift recurrence for `PowerSeries.stieltjesUnit`: if
`g k * (1 - C (d k) * X * g (k + 1)) = 1` for all `k`, then `g 0 = stieltjesUnit d`. -/
theorem eq_stieltjesUnit_of_shift {d : ℕ → R} {g : ℕ → R⟦X⟧}
    (hg : ∀ k, g k * (1 - C (d k) * X * g (k + 1)) = 1) :
    g 0 = stieltjesUnit d :=
  PaperLib.PowerSeries.eq_sFraction_of_shift hg

/-- Tail-shift uniqueness at every index `k` for `PowerSeries.stieltjesUnit`: if
`g j * (1 - C (d j) * X * g (j + 1)) = 1` for all `j`, then
`g k = stieltjesUnit (fun j ↦ d (k + j))`. -/
theorem eq_stieltjesUnit_shift_of_shift {d : ℕ → R} {g : ℕ → R⟦X⟧}
    (hg : ∀ k, g k * (1 - C (d k) * X * g (k + 1)) = 1) (k : ℕ) :
    g k = stieltjesUnit (fun j ↦ d (k + j)) :=
  eq_stieltjesUnit_of_shift (g := fun j ↦ g (k + j)) fun j ↦ by
    simpa only [Nat.add_assoc] using hg (k + j)

/-- Tail-shift uniqueness for `PowerSeries.stieltjesFraction`: if `g 0 = C (c 0) * h 0` and
`h k * (1 - C (c (k + 1)) * X * h (k + 1)) = 1` for all `k`, then `g 0 = stieltjesFraction c`. -/
theorem eq_stieltjesFraction_of_shift {c : ℕ → R} {g h : ℕ → R⟦X⟧}
    (hg0 : g 0 = C (c 0) * h 0)
    (hh : ∀ k, h k * (1 - C (c (k + 1)) * X * h (k + 1)) = 1) :
    g 0 = stieltjesFraction c := by
  rw [hg0, eq_stieltjesUnit_of_shift hh, stieltjesFraction_def]

/-- Functoriality of `PowerSeries.stieltjesUnit` under `PowerSeries.map f` for a ring
homomorphism `f : R →+* S`. -/
theorem map_stieltjesUnit {S : Type*} [CommRing S] (f : R →+* S) (d : ℕ → R) :
    PowerSeries.map f (stieltjesUnit d) = stieltjesUnit (fun k ↦ f (d k)) :=
  PaperLib.PowerSeries.map_sFraction f d

/-- Functoriality of `PowerSeries.stieltjesFraction` under `PowerSeries.map f` for a ring
homomorphism `f : R →+* S`. -/
theorem map_stieltjesFraction {S : Type*} [CommRing S] (f : R →+* S) (c : ℕ → R) :
    PowerSeries.map f (stieltjesFraction c) = stieltjesFraction (fun k ↦ f (c k)) := by
  rw [stieltjesFraction_def, map_mul, map_C, map_stieltjesUnit, stieltjesFraction_def]

/-- The degree-`1` coefficient of `PowerSeries.stieltjesUnit d` is `d 0`. -/
theorem coeff_one_stieltjesUnit (d : ℕ → R) : coeff 1 (stieltjesUnit d) = d 0 := by
  let q : R⟦X⟧ := 1 - C (d 0) * X * stieltjesUnit (fun k ↦ d (k + 1))
  have hq0 : coeff 0 q = 1 := by
    simp [q, coeff_zero_eq_constantCoeff_apply]
  have hq1 : coeff 1 q = -d 0 := by
    rw [show q = 1 - C (d 0) * (X * stieltjesUnit (fun k ↦ d (k + 1))) by simp [q, mul_assoc],
      map_sub, coeff_one, ite_eq_right (by decide), zero_sub, coeff_C_mul, coeff_succ_X_mul,
      coeff_zero_stieltjesUnit, mul_one]
  have h := congrArg (coeff 1) (stieltjesUnit_mul_one_sub d)
  change coeff 1 (stieltjesUnit d * q) = coeff 1 (1 : R⟦X⟧) at h
  rw [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, Finset.sum_range_succ,
    Finset.range_one, Finset.sum_singleton] at h
  dsimp only at h
  rw [Nat.sub_zero, Nat.sub_self, coeff_zero_stieltjesUnit, hq1, hq0, coeff_one,
    ite_eq_right (by decide)] at h
  linear_combination h

/-- The degree-`2` coefficient of `PowerSeries.stieltjesUnit d` is `d 0 * (d 0 + d 1)`. -/
theorem coeff_two_stieltjesUnit (d : ℕ → R) :
    coeff 2 (stieltjesUnit d) = d 0 * (d 0 + d 1) := by
  let q : R⟦X⟧ := 1 - C (d 0) * X * stieltjesUnit (fun k ↦ d (k + 1))
  have hq0 : coeff 0 q = 1 := by
    simp [q, coeff_zero_eq_constantCoeff_apply]
  have hq1 : coeff 1 q = -d 0 := by
    rw [show q = 1 - C (d 0) * (X * stieltjesUnit (fun k ↦ d (k + 1))) by simp [q, mul_assoc],
      map_sub, coeff_one, ite_eq_right (by decide), zero_sub, coeff_C_mul, coeff_succ_X_mul,
      coeff_zero_stieltjesUnit, mul_one]
  have hq2 : coeff 2 q = -(d 0 * d 1) := by
    rw [show q = 1 - C (d 0) * (X * stieltjesUnit (fun k ↦ d (k + 1))) by simp [q, mul_assoc],
      map_sub, coeff_one, ite_eq_right (by decide), zero_sub, coeff_C_mul,
      show (2 : ℕ) = 1 + 1 by rfl, coeff_succ_X_mul, coeff_one_stieltjesUnit]
  have h := congrArg (coeff 2) (stieltjesUnit_mul_one_sub d)
  change coeff 2 (stieltjesUnit d * q) = coeff 2 (1 : R⟦X⟧) at h
  rw [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, Finset.sum_range_succ,
    Finset.sum_range_succ, Finset.range_one, Finset.sum_singleton] at h
  dsimp only at h
  rw [Nat.sub_zero, Nat.sub_self, show (2 : ℕ) - 1 = 1 by decide, coeff_zero_stieltjesUnit,
    coeff_one_stieltjesUnit, hq2, hq1, hq0, coeff_one, ite_eq_right (by decide)] at h
  linear_combination h

/-- The degree-`1` coefficient of `PowerSeries.stieltjesFraction c` is `c 0 * c 1`. -/
theorem coeff_one_stieltjesFraction (c : ℕ → R) : coeff 1 (stieltjesFraction c) = c 0 * c 1 := by
  rw [stieltjesFraction_def, coeff_C_mul, coeff_one_stieltjesUnit]

/-- The degree-`2` coefficient of `PowerSeries.stieltjesFraction c` is
`c 0 * c 1 * (c 1 + c 2)`. -/
theorem coeff_two_stieltjesFraction (c : ℕ → R) :
    coeff 2 (stieltjesFraction c) = c 0 * c 1 * (c 1 + c 2) := by
  rw [stieltjesFraction_def, coeff_C_mul, coeff_two_stieltjesUnit, mul_assoc]

/-- Numerator polynomial continuant sequence `P_m(X) : R[X]` associated with the Stieltjes
continued fraction `stieltjesUnit d`: `P_0 = 1`, `P_1 = 1 - d_0 X`, and
`P_{m+2} = P_{m+1} - d_{m+1} X P_m`. (In the power-series quotient `stieltjesUnit d ≈ D_m / P_m`,
this is the continuant numerator of `cfLimit (fun _ ↦ 1) (fun k ↦ -(C (d k) * X))`.) -/
noncomputable def sFracNum (d : ℕ → R) : ℕ → R[X]
  | 0 => 1
  | 1 => 1 - Polynomial.C (d 0) * Polynomial.X
  | m + 2 => sFracNum d (m + 1) - Polynomial.C (d (m + 1)) * Polynomial.X * sFracNum d m

/-- Definitional expansion of `PowerSeries.sFracNum`. -/
theorem sFracNum_def (d : ℕ → R) (m : ℕ) :
    sFracNum d m = match m with
      | 0 => 1
      | 1 => 1 - Polynomial.C (d 0) * Polynomial.X
      | k + 2 =>
        sFracNum d (k + 1) - Polynomial.C (d (k + 1)) * Polynomial.X * sFracNum d k := by
  cases m with
  | zero => rfl
  | succ m => cases m <;> rfl

/-- Base case `m = 0` of `PowerSeries.sFracNum`. -/
@[simp, grind =]
theorem sFracNum_zero (d : ℕ → R) : sFracNum d 0 = 1 := by rfl

/-- Base case `m = 1` of `PowerSeries.sFracNum`. -/
@[simp, grind =]
theorem sFracNum_one (d : ℕ → R) :
    sFracNum d 1 = 1 - Polynomial.C (d 0) * Polynomial.X := by rfl

/-- Three-term recurrence `m + 2` of `PowerSeries.sFracNum`. -/
@[simp, grind =]
theorem sFracNum_add_two (d : ℕ → R) (m : ℕ) :
    sFracNum d (m + 2) =
      sFracNum d (m + 1) - Polynomial.C (d (m + 1)) * Polynomial.X * sFracNum d m := by rfl

/-- Denominator polynomial continuant sequence `Q_m(X) : R[X]` associated with the Stieltjes
continued fraction `stieltjesUnit d`: `Q_0 = 1`, `Q_1 = 1`, and
`Q_{m+2} = Q_{m+1} - d_{m+1} X Q_m`. (In `stieltjesUnit d ≈ Q_m / P_m`, this is the continuant
denominator of `cfLimit (fun _ ↦ 1) (fun k ↦ -(C (d k) * X))`.) -/
noncomputable def sFracDen (d : ℕ → R) : ℕ → R[X]
  | 0 => 1
  | 1 => 1
  | m + 2 => sFracDen d (m + 1) - Polynomial.C (d (m + 1)) * Polynomial.X * sFracDen d m

/-- Definitional expansion of `PowerSeries.sFracDen`. -/
theorem sFracDen_def (d : ℕ → R) (m : ℕ) :
    sFracDen d m = match m with
      | 0 => 1
      | 1 => 1
      | k + 2 =>
        sFracDen d (k + 1) - Polynomial.C (d (k + 1)) * Polynomial.X * sFracDen d k := by
  cases m with
  | zero => rfl
  | succ m => cases m <;> rfl

/-- Base case `m = 0` of `PowerSeries.sFracDen`. -/
@[simp, grind =]
theorem sFracDen_zero (d : ℕ → R) : sFracDen d 0 = 1 := by rfl

/-- Base case `m = 1` of `PowerSeries.sFracDen`. -/
@[simp, grind =]
theorem sFracDen_one (d : ℕ → R) : sFracDen d 1 = 1 := by rfl

/-- Three-term recurrence `m + 2` of `PowerSeries.sFracDen`. -/
@[simp, grind =]
theorem sFracDen_add_two (d : ℕ → R) (m : ℕ) :
    sFracDen d (m + 2) =
      sFracDen d (m + 1) - Polynomial.C (d (m + 1)) * Polynomial.X * sFracDen d m := by rfl

/-- The constant term of `PowerSeries.sFracNum d m` is `1`. -/
@[simp, grind =]
theorem coeff_zero_sFracNum (d : ℕ → R) (m : ℕ) : (sFracNum d m).coeff 0 = 1 := by
  induction m using Nat.twoStepInduction with
  | zero => simp
  | one => simp
  | more m _ ih1 => simp [ih1]

/-- The constant term of `PowerSeries.sFracDen d m` is `1`. -/
@[simp, grind =]
theorem coeff_zero_sFracDen (d : ℕ → R) (m : ℕ) : (sFracDen d m).coeff 0 = 1 := by
  induction m using Nat.twoStepInduction with
  | zero => simp
  | one => simp
  | more m _ ih1 => simp [ih1]

/-- Degree bound for `PowerSeries.sFracNum d m`: `(sFracNum d m).natDegree ≤ (m + 1) / 2`. -/
theorem natDegree_sFracNum_le (d : ℕ → R) (m : ℕ) : (sFracNum d m).natDegree ≤ (m + 1) / 2 := by
  induction m using Nat.twoStepInduction with
  | zero => simp
  | one =>
    rw [sFracNum_one]
    refine (Polynomial.natDegree_sub_le _ _).trans (max_le (by simp) ?_)
    exact Polynomial.natDegree_mul_le.trans (by
      simpa using add_le_add (Polynomial.natDegree_C (d 0)).le Polynomial.natDegree_X_le)
  | more m ih0 ih1 =>
    rw [sFracNum_add_two]
    refine (Polynomial.natDegree_sub_le _ _).trans (max_le (ih1.trans (by omega)) ?_)
    have hmul : (Polynomial.C (d (m + 1)) * Polynomial.X * sFracNum d m).natDegree ≤
        (Polynomial.C (d (m + 1)) * Polynomial.X).natDegree + (sFracNum d m).natDegree :=
      Polynomial.natDegree_mul_le
    have hcx : (Polynomial.C (d (m + 1)) * Polynomial.X).natDegree ≤ 1 :=
      Polynomial.natDegree_mul_le.trans (by
        simpa using add_le_add (Polynomial.natDegree_C (d (m + 1))).le Polynomial.natDegree_X_le)
    omega

/-- Degree bound for `PowerSeries.sFracDen d m`: `(sFracDen d m).natDegree ≤ m / 2`. -/
theorem natDegree_sFracDen_le (d : ℕ → R) (m : ℕ) : (sFracDen d m).natDegree ≤ m / 2 := by
  induction m using Nat.twoStepInduction with
  | zero => simp
  | one => simp
  | more m ih0 ih1 =>
    rw [sFracDen_add_two]
    refine (Polynomial.natDegree_sub_le _ _).trans (max_le (ih1.trans (by omega)) ?_)
    have hmul : (Polynomial.C (d (m + 1)) * Polynomial.X * sFracDen d m).natDegree ≤
        (Polynomial.C (d (m + 1)) * Polynomial.X).natDegree + (sFracDen d m).natDegree :=
      Polynomial.natDegree_mul_le
    have hcx : (Polynomial.C (d (m + 1)) * Polynomial.X).natDegree ≤ 1 :=
      Polynomial.natDegree_mul_le.trans (by
        simpa using add_le_add (Polynomial.natDegree_C (d (m + 1))).le Polynomial.natDegree_X_le)
    omega

/-- Coercing `PowerSeries.sFracNum d m` to `R⟦X⟧` agrees with `PowerSeries.cfNum`. -/
theorem coe_sFracNum_eq_cfNum (d : ℕ → R) (m : ℕ) :
    (sFracNum d m : R⟦X⟧) = cfNum (fun _ ↦ 1) (fun k ↦ -(C (d k) * X)) m := by
  induction m using Nat.twoStepInduction with
  | zero => simp [cfNum_zero]
  | one =>
    simp only [sFracNum_one, Polynomial.coe_sub, Polynomial.coe_one, Polynomial.coe_mul,
      Polynomial.coe_C, Polynomial.coe_X, cfNum_one]
    ring
  | more m ih0 ih1 =>
    simp only [sFracNum_add_two, Polynomial.coe_sub, Polynomial.coe_mul, Polynomial.coe_C,
      Polynomial.coe_X, cfNum_succ_succ, ih0, ih1]
    ring

/-- Coercing `PowerSeries.sFracDen d m` to `R⟦X⟧` agrees with `PowerSeries.cfDen`. -/
theorem coe_sFracDen_eq_cfDen (d : ℕ → R) (m : ℕ) :
    (sFracDen d m : R⟦X⟧) = cfDen (fun _ ↦ 1) (fun k ↦ -(C (d k) * X)) m := by
  induction m using Nat.twoStepInduction with
  | zero => simp [cfDen_zero]
  | one => simp [cfDen_one]
  | more m ih0 ih1 =>
    simp only [sFracDen_add_two, Polynomial.coe_sub, Polynomial.coe_mul, Polynomial.coe_C,
      Polynomial.coe_X, cfDen_succ_succ, ih0, ih1]
    ring

/-- Determinant identity for S-fraction polynomial continuants:
`sFracNum d (m + 1) * sFracDen d m - sFracNum d m * sFracDen d (m + 1) =`
`-(∏ k ∈ Finset.range (m + 1), Polynomial.C (d k)) * Polynomial.X ^ (m + 1)`. -/
theorem sFracNum_succ_mul_sFracDen_sub (d : ℕ → R) (m : ℕ) :
    sFracNum d (m + 1) * sFracDen d m - sFracNum d m * sFracDen d (m + 1) =
      -(∏ k ∈ Finset.range (m + 1), Polynomial.C (d k)) * Polynomial.X ^ (m + 1) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [sFracNum_add_two, sFracDen_add_two, Finset.prod_range_succ, pow_succ]
    linear_combination Polynomial.C (d (m + 1)) * Polynomial.X * ih

/-- Order-`(m + 1)` Padé-type approximation for `PowerSeries.stieltjesUnit`:
`((m + 1 : ℕ) : ℕ∞) ≤ (stieltjesUnit d * (sFracNum d m : R⟦X⟧) - (sFracDen d m : R⟦X⟧)).order`. -/
theorem le_order_stieltjesUnit_mul_sFracNum_sub_sFracDen (d : ℕ → R) (m : ℕ) :
    ((m + 1 : ℕ) : ℕ∞) ≤
      (stieltjesUnit d * (sFracNum d m : R⟦X⟧) - (sFracDen d m : R⟦X⟧)).order := by
  let a : ℕ → R⟦X⟧ := fun _ ↦ 1
  let b : ℕ → R⟦X⟧ := fun k ↦ -(C (d k) * X)
  have ha : ∀ k, IsUnit (constantCoeff (a k)) := isUnit_constantCoeff_one (R := R)
  have hb0 : ∀ k, constantCoeff (b k) = 0 := constantCoeff_neg_C_mul_X d
  have hb1 : ∀ k, ∀ i < 1, coeff i (b k) = 0 := coeff_lt_one_neg_C_mul_X d
  have hL : IsUnit (cfLimit a b) := isUnit_cfLimit (ha 0) (hb0 0)
  have hDm : IsUnit (cfDen a b m) := isUnit_cfDen ha hb0 m
  have hord : ((m + 1 : ℕ) : ℕ∞) ≤ (cfLimit a b - cfConv a b m).order := by
    simpa only [one_mul] using le_order_cfLimit_sub_cfConv ha hb1 m
  have heq : stieltjesUnit d * (sFracNum d m : R⟦X⟧) - (sFracDen d m : R⟦X⟧) =
      -(stieltjesUnit d * cfDen a b m * (cfLimit a b - cfConv a b m)) := by
    rw [coe_sFracNum_eq_cfNum, coe_sFracDen_eq_cfDen, cfConv_eq_cfNum_mul_inv_cfDen ha hb0 m,
      stieltjesUnit_def]
    have hUL : Ring.inverse (cfLimit a b) * cfLimit a b = 1 := Ring.inverse_mul_cancel _ hL
    have hDD : cfDen a b m * Ring.inverse (cfDen a b m) = 1 := Ring.mul_inverse_cancel _ hDm
    calc
      Ring.inverse (cfLimit a b) * cfNum a b m - cfDen a b m
        = Ring.inverse (cfLimit a b) * cfNum a b m *
              (cfDen a b m * Ring.inverse (cfDen a b m)) -
            (Ring.inverse (cfLimit a b) * cfLimit a b) * cfDen a b m := by
            rw [hDD, hUL, mul_one, one_mul]
      _ = -(Ring.inverse (cfLimit a b) * cfDen a b m *
            (cfLimit a b - cfNum a b m * Ring.inverse (cfDen a b m))) := by ring
  rw [heq, order_neg]
  exact hord.trans (le_add_self.trans (le_order_mul _ _))

/-- Vanishing of coefficients of degree `k ≤ m` in
`stieltjesUnit d * (sFracNum d m : R⟦X⟧) - (sFracDen d m : R⟦X⟧)`. -/
theorem coeff_stieltjesUnit_mul_sFracNum_sub_sFracDen_eq_zero (d : ℕ → R) {m k : ℕ}
    (hk : k ≤ m) :
    coeff k (stieltjesUnit d * (sFracNum d m : R⟦X⟧) - (sFracDen d m : R⟦X⟧)) = 0 :=
  nat_le_order_iff.mp
    (le_order_stieltjesUnit_mul_sFracNum_sub_sFracDen d m) k (Nat.lt_succ_of_le hk)

/-- Exact `(m + 1)`-st Padé remainder coefficient:
`coeff (m + 1) (stieltjesUnit d * (sFracNum d m : R⟦X⟧) - (sFracDen d m : R⟦X⟧)) =`
`∏ k ∈ Finset.range (m + 1), d k`. -/
theorem coeff_succ_stieltjesUnit_mul_sFracNum_sub_sFracDen (d : ℕ → R) (m : ℕ) :
    coeff (m + 1) (stieltjesUnit d * (sFracNum d m : R⟦X⟧) - (sFracDen d m : R⟦X⟧)) =
      ∏ k ∈ Finset.range (m + 1), d k := by
  let Em : R⟦X⟧ := stieltjesUnit d * (sFracNum d m : R⟦X⟧) - (sFracDen d m : R⟦X⟧)
  let Em1 : R⟦X⟧ := stieltjesUnit d * (sFracNum d (m + 1) : R⟦X⟧) - (sFracDen d (m + 1) : R⟦X⟧)
  have hdet : ((sFracNum d (m + 1) * sFracDen d m - sFracNum d m * sFracDen d (m + 1) :
      R[X]) : R⟦X⟧) =
      -(C (∏ k ∈ Finset.range (m + 1), d k) * X ^ (m + 1)) := by
    rw [sFracNum_succ_mul_sFracDen_sub, ← map_prod Polynomial.C]
    simp only [Polynomial.coe_neg, Polynomial.coe_mul, Polynomial.coe_C, Polynomial.coe_pow,
      Polynomial.coe_X]
    ring
  have hid : (sFracDen d (m + 1) : R⟦X⟧) * Em =
      (sFracDen d m : R⟦X⟧) * Em1 +
        stieltjesUnit d * C (∏ k ∈ Finset.range (m + 1), d k) * X ^ (m + 1) := by
    have hdet' : (sFracNum d (m + 1) : R⟦X⟧) * (sFracDen d m : R⟦X⟧) -
        (sFracNum d m : R⟦X⟧) * (sFracDen d (m + 1) : R⟦X⟧) =
        -(C (∏ k ∈ Finset.range (m + 1), d k) * X ^ (m + 1)) := by
      simpa only [Polynomial.coe_sub, Polynomial.coe_mul] using hdet
    linear_combination -stieltjesUnit d * hdet'
  have hlhs : coeff (m + 1) ((sFracDen d (m + 1) : R⟦X⟧) * Em) = coeff (m + 1) Em := by
    rw [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, Finset.sum_range_succ']
    dsimp only
    rw [Nat.sub_zero, Polynomial.coeff_coe, coeff_zero_sFracDen, one_mul]
    have hzero : ∑ i ∈ Finset.range (m + 1),
        coeff (i + 1) (sFracDen d (m + 1) : R⟦X⟧) * coeff (m + 1 - (i + 1)) Em = 0 :=
      Finset.sum_eq_zero fun i _hi ↦ by
        have him : m + 1 - (i + 1) ≤ m := by omega
        rw [coeff_stieltjesUnit_mul_sFracNum_sub_sFracDen_eq_zero d him, mul_zero]
    rw [hzero, zero_add]
  have hrhs1 : coeff (m + 1) ((sFracDen d m : R⟦X⟧) * Em1) = 0 := by
    refine coeff_mul_of_lt_order ?_
    exact lt_of_lt_of_le (by exact_mod_cast Nat.lt_succ_self (m + 1))
      (le_order_stieltjesUnit_mul_sFracNum_sub_sFracDen d (m + 1))
  have hrhs2 : coeff (m + 1) (stieltjesUnit d * C (∏ k ∈ Finset.range (m + 1), d k) *
      X ^ (m + 1)) = ∏ k ∈ Finset.range (m + 1), d k := by
    have h0 : coeff (0 + (m + 1))
        (stieltjesUnit d * C (∏ k ∈ Finset.range (m + 1), d k) * X ^ (m + 1)) =
        coeff 0 (stieltjesUnit d * C (∏ k ∈ Finset.range (m + 1), d k)) :=
      coeff_mul_X_pow _ _ _
    rw [zero_add] at h0
    rw [h0, coeff_zero_eq_constantCoeff_apply, map_mul, constantCoeff_stieltjesUnit,
      constantCoeff_C, one_mul]
  have hcoeff := congrArg (coeff (m + 1)) hid
  rw [hlhs, map_add, hrhs1, zero_add, hrhs2] at hcoeff
  exact hcoeff

end CommRing

section Witnesses

/-- Concrete Catalan witness over `ℤ`: `g := stieltjesUnit (fun _ : ℕ ↦ (1 : ℤ))` satisfies
`X * g ^ 2 - g + 1 = 0` and has initial coefficients `1, 1, 2, 5`. -/
theorem stieltjesUnit_const_one_sq :
    let g : ℤ⟦X⟧ := stieltjesUnit (fun _ : ℕ ↦ (1 : ℤ))
    X * g ^ 2 - g + 1 = 0 ∧
      coeff 0 g = 1 ∧ coeff 1 g = 1 ∧ coeff 2 g = 2 ∧ coeff 3 g = 5 := by
  intro g
  have hshift : g * (1 - X * g) = 1 := by
    simpa [g, map_one, one_mul] using stieltjesUnit_mul_one_sub (fun _ : ℕ ↦ (1 : ℤ))
  have hquad : X * g ^ 2 - g + 1 = 0 := by
    linear_combination -hshift
  have hc0 : coeff 0 g = 1 := coeff_zero_stieltjesUnit _
  have hc1 : coeff 1 g = 1 := coeff_one_stieltjesUnit _
  have hc2 : coeff 2 g = 2 := by
    rw [coeff_two_stieltjesUnit]
    norm_num
  have hc3 : coeff 3 g = 5 := by
    have h3 := congrArg (coeff 3) hquad
    rw [map_add, map_sub, map_zero, coeff_one, ite_eq_right (by decide), add_zero,
      show (3 : ℕ) = 2 + 1 by rfl, coeff_succ_X_mul, sq, coeff_mul,
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, Finset.sum_range_succ,
      Finset.sum_range_succ, Finset.range_one, Finset.sum_singleton] at h3
    dsimp only at h3
    rw [Nat.sub_zero, Nat.sub_self, show (2 : ℕ) - 1 = 1 by decide, hc0, hc1, hc2] at h3
    linarith
  exact ⟨hquad, hc0, hc1, hc2, hc3⟩

/-- Degenerate-head witness over any commutative ring `R`: when `c 0 = 0`,
`PowerSeries.stieltjesFraction c = 0` for any tail sequence `c`. -/
theorem stieltjesFraction_zero_head {R : Type*} [CommRing R] {c : ℕ → R} (hc0 : c 0 = 0) :
    stieltjesFraction c = 0 := by
  rw [stieltjesFraction_def, hc0, map_zero, zero_mul]

end Witnesses

end PowerSeries
