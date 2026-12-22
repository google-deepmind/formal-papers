module

public import Mathlib.RingTheory.MvPowerSeries.Inverse
public import Mathlib.RingTheory.MvPowerSeries.Rename
public import Mathlib.RingTheory.PowerSeries.Basic

import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Algebra.MvPolynomial.Rename

/-!
# Rational Multivariate Formal Power Series

This module defines and develops the basic algebra of rational multivariate formal power series
`MvPowerSeries σ R` over commutative semirings, commutative rings, and fields, together with
geometric series for nonzero multi-indices and univariate specializations.

* **Definition and characterizations**: A series `F : MvPowerSeries σ R` is rational
  (`MvPowerSeries.IsRational`) if there exist polynomials `P Q : MvPolynomial σ R` such that
  `MvPolynomial.constantCoeff Q` is a unit in `R` and `(Q : MvPowerSeries σ R) * F = P`. Over
  commutative rings this is equivalent to `(Q : MvPowerSeries σ R)` being a unit
  (`MvPowerSeries.isRational_iff_exists_isUnit`), and over fields to `constantCoeff Q ≠ 0`
  (`MvPowerSeries.isRational_iff_exists_constantCoeff_ne_zero`).
* **Algebraic closure and functoriality**: Polynomials, constants, indeterminates, monomials,
  finite sums, finite products, powers, and scalar multiples of rational series are rational over
  any commutative semiring; negatives, differences, and unit inverses (`MvPowerSeries.invOfUnit`)
  are rational over commutative rings; totalized inverses (`F⁻¹`) are unconditionally rational over
  fields (`MvPowerSeries.IsRational.inv`). Rationality is preserved by base change
  (`MvPowerSeries.IsRational.map`) and variable renaming (`MvPowerSeries.IsRational.rename`,
  `MvPowerSeries.IsRational.renameEquiv`).
* **Geometric series**: For any nonzero multi-index `a : σ →₀ ℕ`, the ray series
  `MvPowerSeries.geomMonomial a` (`fun d ↦ if ∃ k : ℕ, d = k • a then 1 else 0`) satisfies
  `(1 - MvPolynomial.monomial a (1 : R)) * geomMonomial a = 1` and is therefore rational
  (`MvPowerSeries.isRational_geomMonomial`).
* **Univariate bridges**: Over a `[Unique σ]` index type, `MvPowerSeries.uniqueAlgEquiv` identifies
  `MvPowerSeries σ R ≃ₐ[R] PowerSeries R` and transports rationality to univariate denominator-unit
  relations (`MvPowerSeries.IsRational.toPowerSeries`). Over any `[Finite ι]` index type, the
  diagonal specialization `MvPowerSeries.diagPowerSeries : MvPowerSeries ι R →ₐ[R] PowerSeries R`
  sums coefficients of each total degree and preserves rationality
  (`MvPowerSeries.IsRational.diagPowerSeries`).

## Main declarations

* `MvPowerSeries.IsRational`, `MvPowerSeries.isRational_def`,
  `MvPowerSeries.IsRational.exists_constantCoeff_ne_zero`,
  `MvPowerSeries.IsRational.exists_ne_zero`,
  `MvPowerSeries.isRational_iff_exists_isUnit`,
  `MvPowerSeries.isRational_iff_exists_constantCoeff_ne_zero`
* `MvPowerSeries.isRational_mvPolynomial`, `MvPowerSeries.isRational_zero`,
  `MvPowerSeries.isRational_one`, `MvPowerSeries.isRational_C`, `MvPowerSeries.isRational_X`,
  `MvPowerSeries.isRational_monomial`, `MvPowerSeries.IsRational.add`,
  `MvPowerSeries.IsRational.mul`, `MvPowerSeries.IsRational.smul`, `MvPowerSeries.IsRational.pow`,
  `MvPowerSeries.isRational_sum`, `MvPowerSeries.isRational_prod`, `MvPowerSeries.IsRational.neg`,
  `MvPowerSeries.IsRational.sub`, `MvPowerSeries.IsRational.invOfUnit`,
  `MvPowerSeries.IsRational.inv`, `MvPowerSeries.IsRational.map`,
  `MvPowerSeries.IsRational.rename`, `MvPowerSeries.IsRational.renameEquiv`
* `MvPowerSeries.geomMonomial`, `MvPowerSeries.geomMonomial_def`,
  `MvPowerSeries.coeff_geomMonomial`, `MvPowerSeries.one_sub_monomial_mul_geomMonomial`,
  `MvPowerSeries.isRational_geomMonomial`
* `MvPowerSeries.uniqueAlgEquiv`, `MvPowerSeries.coeff_uniqueAlgEquiv`,
  `MvPowerSeries.coeff_uniqueAlgEquiv_symm`, `MvPowerSeries.uniqueAlgEquiv_C`,
  `MvPowerSeries.uniqueAlgEquiv_X`, `MvPowerSeries.uniqueAlgEquiv_monomial`,
  `MvPowerSeries.constantCoeff_uniqueAlgEquiv`, `MvPowerSeries.uniqueAlgEquiv_coe`,
  `MvPowerSeries.IsRational.toPowerSeries`, `MvPowerSeries.IsRational.toPowerSeries_ne_zero`
* `MvPowerSeries.diagPowerSeries`, `MvPowerSeries.diagPowerSeries_def`,
  `MvPowerSeries.diagPowerSeries_C`, `MvPowerSeries.diagPowerSeries_X`,
  `MvPowerSeries.diagPowerSeries_monomial`, `MvPowerSeries.constantCoeff_diagPowerSeries`,
  `MvPowerSeries.diagPowerSeries_coe`, `MvPowerSeries.coeff_diagPowerSeries`,
  `MvPowerSeries.coeff_diagPowerSeries_eq_sum_finsuppAntidiag`,
  `MvPowerSeries.IsRational.diagPowerSeries`, `MvPowerSeries.IsRational.diagPowerSeries_ne_zero`

## References

* Yusuke Nakamura, *Rationality of the multivariate growth series for algebraic sets of
  virtually abelian groups*, arXiv:2408.10521 (2024) (source licensed under CC BY 4.0).
-/

@[expose] public section

noncomputable section

namespace MvPowerSeries

open scoped Polynomial

/-! ### Definition and characterizations of rationality -/

section Definition

variable {σ R : Type*} [CommSemiring R]

/-- A multivariate formal power series `F : MvPowerSeries σ R` is *rational* if there exist
multivariate polynomials `P Q : MvPolynomial σ R` such that `MvPolynomial.constantCoeff Q` is a
unit in `R` and `(Q : MvPowerSeries σ R) * F = (P : MvPowerSeries σ R)`. -/
def IsRational (F : MvPowerSeries σ R) : Prop :=
  ∃ (P Q : MvPolynomial σ R),
    IsUnit (MvPolynomial.constantCoeff Q) ∧
      (Q : MvPowerSeries σ R) * F = (P : MvPowerSeries σ R)

/-- Unfolding characterization of `MvPowerSeries.IsRational`. -/
theorem isRational_def {F : MvPowerSeries σ R} :
    F.IsRational ↔ ∃ (P Q : MvPolynomial σ R),
      IsUnit (MvPolynomial.constantCoeff Q) ∧
        (Q : MvPowerSeries σ R) * F = (P : MvPowerSeries σ R) :=
  Iff.rfl

/-- Over a nontrivial commutative semiring, a rational formal power series admits a polynomial
denominator with nonzero constant coefficient. -/
theorem IsRational.exists_constantCoeff_ne_zero [Nontrivial R] {F : MvPowerSeries σ R}
    (hF : F.IsRational) :
    ∃ (P Q : MvPolynomial σ R),
      MvPolynomial.constantCoeff Q ≠ 0 ∧ (Q : MvPowerSeries σ R) * F = (P : MvPowerSeries σ R) := by
  obtain ⟨P, Q, hQ, hPQ⟩ := hF
  exact ⟨P, Q, hQ.ne_zero, hPQ⟩

/-- Over a nontrivial commutative semiring, a rational formal power series admits a nonzero
polynomial denominator. -/
theorem IsRational.exists_ne_zero [Nontrivial R] {F : MvPowerSeries σ R} (hF : F.IsRational) :
    ∃ (P Q : MvPolynomial σ R), Q ≠ 0 ∧ (Q : MvPowerSeries σ R) * F = (P : MvPowerSeries σ R) := by
  obtain ⟨P, Q, hQ, hPQ⟩ := hF.exists_constantCoeff_ne_zero
  refine ⟨P, Q, fun h0 ↦ hQ ?_, hPQ⟩
  simp [h0]

end Definition

section Characterizations

variable {σ R K : Type*}

/-- Over a commutative ring, rationality of `F` is equivalent to the existence of polynomials
`P, Q` such that `(Q : MvPowerSeries σ R)` is a unit and `Q * F = P`. -/
theorem isRational_iff_exists_isUnit [CommRing R] {F : MvPowerSeries σ R} :
    F.IsRational ↔ ∃ (P Q : MvPolynomial σ R),
      IsUnit (Q : MvPowerSeries σ R) ∧ (Q : MvPowerSeries σ R) * F = (P : MvPowerSeries σ R) := by
  simp only [isRational_def, MvPowerSeries.isUnit_iff_constantCoeff]
  rfl

/-- Over a field, rationality of `F` is equivalent to the existence of polynomials `P, Q` such
that `MvPolynomial.constantCoeff Q ≠ 0` and `Q * F = P`. -/
theorem isRational_iff_exists_constantCoeff_ne_zero [Field K] {F : MvPowerSeries σ K} :
    F.IsRational ↔ ∃ (P Q : MvPolynomial σ K),
      MvPolynomial.constantCoeff Q ≠ 0 ∧ (Q : MvPowerSeries σ K) * F = (P : MvPowerSeries σ K) := by
  simp only [isRational_def, isUnit_iff_ne_zero]

end Characterizations

/-! ### Algebraic closure, base change, and variable renaming -/

section ClosureSemiring

variable {σ R : Type*} [CommSemiring R]

/-- Every multivariate polynomial is rational as a multivariate formal power series. -/
theorem isRational_mvPolynomial (P : MvPolynomial σ R) :
    (P : MvPowerSeries σ R).IsRational :=
  ⟨P, 1, by simp, by simp⟩

/-- The zero power series is rational. -/
theorem isRational_zero : (0 : MvPowerSeries σ R).IsRational := by
  simpa using isRational_mvPolynomial (σ := σ) (R := R) 0

/-- The unit power series `1` is rational. -/
theorem isRational_one : (1 : MvPowerSeries σ R).IsRational := by
  simpa using isRational_mvPolynomial (σ := σ) (R := R) 1

/-- Every constant power series `C r` is rational. -/
theorem isRational_C (r : R) : (C r : MvPowerSeries σ R).IsRational := by
  simpa using isRational_mvPolynomial (σ := σ) (MvPolynomial.C r)

/-- Every indeterminate `X s` is rational. -/
theorem isRational_X (s : σ) : (X s : MvPowerSeries σ R).IsRational := by
  simpa using isRational_mvPolynomial (MvPolynomial.X (R := R) s)

/-- Every monomial power series `monomial d r` is rational. -/
theorem isRational_monomial (d : σ →₀ ℕ) (r : R) :
    (monomial d r : MvPowerSeries σ R).IsRational := by
  simpa using isRational_mvPolynomial (MvPolynomial.monomial d r)

/-- Rational multivariate formal power series are closed under addition. -/
theorem IsRational.add {F G : MvPowerSeries σ R} (hF : F.IsRational) (hG : G.IsRational) :
    (F + G).IsRational := by
  obtain ⟨P₁, Q₁, hQ₁, h₁⟩ := hF
  obtain ⟨P₂, Q₂, hQ₂, h₂⟩ := hG
  refine ⟨Q₂ * P₁ + Q₁ * P₂, Q₁ * Q₂, ?_, ?_⟩
  · simpa [map_mul] using hQ₁.mul hQ₂
  · push_cast
    calc
      ((Q₁ : MvPowerSeries σ R) * Q₂) * (F + G)
        = (Q₂ : MvPowerSeries σ R) * ((Q₁ : MvPowerSeries σ R) * F) +
            (Q₁ : MvPowerSeries σ R) * ((Q₂ : MvPowerSeries σ R) * G) := by ring
      _ = (Q₂ : MvPowerSeries σ R) * P₁ + (Q₁ : MvPowerSeries σ R) * P₂ := by rw [h₁, h₂]

/-- Rational multivariate formal power series are closed under multiplication. -/
theorem IsRational.mul {F G : MvPowerSeries σ R} (hF : F.IsRational) (hG : G.IsRational) :
    (F * G).IsRational := by
  obtain ⟨P₁, Q₁, hQ₁, h₁⟩ := hF
  obtain ⟨P₂, Q₂, hQ₂, h₂⟩ := hG
  refine ⟨P₁ * P₂, Q₁ * Q₂, ?_, ?_⟩
  · simpa [map_mul] using hQ₁.mul hQ₂
  · push_cast
    calc
      ((Q₁ : MvPowerSeries σ R) * Q₂) * (F * G)
        = ((Q₁ : MvPowerSeries σ R) * F) * ((Q₂ : MvPowerSeries σ R) * G) := by ring
      _ = (P₁ : MvPowerSeries σ R) * P₂ := by rw [h₁, h₂]

/-- Rational multivariate formal power series are closed under scalar multiplication by `R`. -/
theorem IsRational.smul (r : R) {F : MvPowerSeries σ R} (hF : F.IsRational) :
    (r • F).IsRational := by
  obtain ⟨P, Q, hQ, hPQ⟩ := hF
  refine ⟨r • P, Q, hQ, ?_⟩
  rw [MvPolynomial.coe_smul, mul_smul_comm, hPQ]

/-- Natural powers of a rational multivariate formal power series are rational. -/
theorem IsRational.pow {F : MvPowerSeries σ R} (hF : F.IsRational) (n : ℕ) :
    (F ^ n).IsRational := by
  obtain ⟨P, Q, hQ, hPQ⟩ := hF
  refine ⟨P ^ n, Q ^ n, ?_, ?_⟩
  · simpa [map_pow] using hQ.pow n
  · push_cast
    rw [← mul_pow, hPQ]

/-- Finite sums of rational multivariate formal power series are rational. -/
theorem isRational_sum {ι : Type*} (s : Finset ι) {f : ι → MvPowerSeries σ R}
    (hf : ∀ i ∈ s, (f i).IsRational) : (∑ i ∈ s, f i).IsRational := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using isRational_zero
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi]
    exact (hf i (Finset.mem_insert_self i s)).add
      (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))

/-- Finite products of rational multivariate formal power series are rational. -/
theorem isRational_prod {ι : Type*} (s : Finset ι) {f : ι → MvPowerSeries σ R}
    (hf : ∀ i ∈ s, (f i).IsRational) : (∏ i ∈ s, f i).IsRational := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using isRational_one
  | @insert i s hi ih =>
    rw [Finset.prod_insert hi]
    exact (hf i (Finset.mem_insert_self i s)).mul
      (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))

/-- Applying a coefficient semiring homomorphism preserves rationality. -/
theorem IsRational.map {S : Type*} [CommSemiring S] (φ : R →+* S) {F : MvPowerSeries σ R}
    (hF : F.IsRational) : (MvPowerSeries.map φ F).IsRational := by
  obtain ⟨P, Q, hQ, hPQ⟩ := hF
  refine ⟨MvPolynomial.map φ P, MvPolynomial.map φ Q, ?_, ?_⟩
  · rw [MvPolynomial.constantCoeff_map]
    exact hQ.map φ
  · have hcoe (A : MvPolynomial σ R) :
        ((MvPolynomial.map φ A : MvPolynomial σ S) : MvPowerSeries σ S) =
          MvPowerSeries.map φ (A : MvPowerSeries σ R) := by
      ext d
      simp [MvPolynomial.coeff_map]
    rw [hcoe Q, hcoe P, ← map_mul, hPQ]

/-- Renaming variables along a map with finite fibers preserves rationality. -/
theorem IsRational.rename {τ : Type*} (f : σ → τ) [Filter.TendstoCofinite f]
    {F : MvPowerSeries σ R} (hF : F.IsRational) : (MvPowerSeries.rename f F).IsRational := by
  obtain ⟨P, Q, hQ, hPQ⟩ := hF
  refine ⟨MvPolynomial.rename f P, MvPolynomial.rename f Q, ?_, ?_⟩
  · simpa [MvPolynomial.constantCoeff_rename] using hQ
  · rw [← MvPowerSeries.rename_coe, ← MvPowerSeries.rename_coe, ← map_mul, hPQ]

/-- Renaming variables along an equivalence preserves rationality. -/
theorem IsRational.renameEquiv {τ : Type*} (e : σ ≃ τ) {F : MvPowerSeries σ R}
    (hF : F.IsRational) : (MvPowerSeries.renameEquiv R e F).IsRational :=
  hF.rename e

end ClosureSemiring

section ClosureRing

variable {σ R : Type*} [CommRing R]

/-- Rational multivariate formal power series over a commutative ring are closed under negation. -/
theorem IsRational.neg {F : MvPowerSeries σ R} (hF : F.IsRational) : (-F).IsRational := by
  obtain ⟨P, Q, hQ, hPQ⟩ := hF
  refine ⟨-P, Q, hQ, ?_⟩
  rw [← MvPolynomial.coeToMvPowerSeries.ringHom_apply (φ := -P), map_neg,
    MvPolynomial.coeToMvPowerSeries.ringHom_apply, mul_neg, hPQ]

/-- Rational multivariate formal power series over a commutative ring are closed under
subtraction. -/
theorem IsRational.sub {F G : MvPowerSeries σ R} (hF : F.IsRational) (hG : G.IsRational) :
    (F - G).IsRational := by
  rw [sub_eq_add_neg]
  exact hF.add hG.neg

/-- Over a commutative ring, the unit inverse `MvPowerSeries.invOfUnit F u` of a rational series
whose constant coefficient equals `u` is rational. -/
theorem IsRational.invOfUnit {F : MvPowerSeries σ R} (hF : F.IsRational) (u : Rˣ)
    (hu : constantCoeff F = u) : (F.invOfUnit u).IsRational := by
  obtain ⟨P, Q, hQ, hPQ⟩ := hF
  refine ⟨Q, P, ?_, ?_⟩
  · have hPconst : MvPolynomial.constantCoeff P = MvPolynomial.constantCoeff Q * (u : R) := by
      have hc := congrArg constantCoeff hPQ
      rw [map_mul, hu] at hc
      exact hc.symm
    rw [hPconst]
    exact hQ.mul u.isUnit
  · calc
      (P : MvPowerSeries σ R) * F.invOfUnit u
        = ((Q : MvPowerSeries σ R) * F) * F.invOfUnit u := by rw [hPQ]
      _ = (Q : MvPowerSeries σ R) * (F * F.invOfUnit u) := by ring
      _ = (Q : MvPowerSeries σ R) := by rw [mul_invOfUnit F u hu, mul_one]

end ClosureRing

section ClosureField

variable {σ K : Type*} [Field K]

/-- Over a field, the totalized formal inverse `F⁻¹` of a rational power series is rational
(note that `F⁻¹ = 0` when `constantCoeff F = 0`, which is rational). -/
theorem IsRational.inv {F : MvPowerSeries σ K} (hF : F.IsRational) : F⁻¹.IsRational := by
  by_cases h0 : constantCoeff F = 0
  · rw [MvPowerSeries.inv_eq_zero.mpr h0]
    exact isRational_zero
  · have hinv : F⁻¹ = F.invOfUnit (Units.mk0 _ h0) :=
      (invOfUnit_eq F h0).symm
    rw [hinv]
    exact hF.invOfUnit (Units.mk0 _ h0) rfl

end ClosureField

/-! ### Geometric series for nonzero multi-indices -/

section Geometric

variable {σ R : Type*}

/-- The geometric formal power series `∑ k : ℕ, X ^ (k • a)` associated to `a : σ →₀ ℕ`. -/
def geomMonomial [CommSemiring R] (a : σ →₀ ℕ) : MvPowerSeries σ R :=
  fun d ↦ by classical exact if ∃ k : ℕ, d = k • a then 1 else 0

/-- Unfolding formula for `MvPowerSeries.geomMonomial`. -/
theorem geomMonomial_def [CommSemiring R] (a : σ →₀ ℕ) :
    geomMonomial (R := R) a = fun d ↦ by classical exact if ∃ k : ℕ, d = k • a then 1 else 0 :=
  rfl

/-- Coefficient evaluation of `MvPowerSeries.geomMonomial`. -/
@[simp]
theorem coeff_geomMonomial [CommSemiring R] (a d : σ →₀ ℕ) :
    coeff d (geomMonomial (R := R) a) =
      (by classical exact if ∃ k : ℕ, d = k • a then 1 else 0) :=
  rfl

/-- For any nonzero multi-index `a : σ →₀ ℕ`, multiplying the ray geometric series
`geomMonomial a` by `1 - monomial a 1` yields `1`. -/
theorem one_sub_monomial_mul_geomMonomial [CommRing R] {a : σ →₀ ℕ} (ha : a ≠ 0) :
    ((1 - MvPolynomial.monomial a (1 : R) : MvPolynomial σ R) : MvPowerSeries σ R) *
        geomMonomial (R := R) a =
      1 := by
  classical
  ext d
  have hcoe :
      ((1 - MvPolynomial.monomial a (1 : R) : MvPolynomial σ R) : MvPowerSeries σ R) =
        1 - monomial a (1 : R) := by
    rw [← MvPolynomial.coeToMvPowerSeries.ringHom_apply, map_sub, map_one,
      MvPolynomial.coeToMvPowerSeries.ringHom_apply, MvPolynomial.coe_monomial]
  rw [hcoe, sub_mul, one_mul, map_sub, coeff_monomial_mul, one_mul, coeff_geomMonomial,
    coeff_geomMonomial, coeff_one]
  change (if ∃ k : ℕ, d = k • a then (1 : R) else 0) -
      (if a ≤ d then if ∃ k : ℕ, d - a = k • a then (1 : R) else 0 else 0) =
    if d = 0 then 1 else 0
  by_cases hd0 : d = 0
  · subst hd0
    have hle : ¬ a ≤ 0 := fun h ↦ ha (nonpos_iff_eq_zero.mp h)
    have hex : ∃ k : ℕ, (0 : σ →₀ ℕ) = k • a := ⟨0, by simp⟩
    simp [hle, hex]
  · simp only [hd0, ↓reduceIte]
    by_cases hex : ∃ k : ℕ, d = k • a
    · obtain ⟨k, rfl⟩ := hex
      cases k with
      | zero => exact False.elim (hd0 (by simp))
      | succ m =>
        have hle : a ≤ (m + 1) • a := by
          rw [add_nsmul, one_nsmul]
          exact le_add_self
        have hsub : (m + 1) • a - a = m • a := by
          rw [add_nsmul, one_nsmul, add_tsub_cancel_right]
        have hex' : ∃ k : ℕ, m • a = k • a := ⟨m, rfl⟩
        simp [hle, hsub, hex', show ∃ k : ℕ, (m + 1) • a = k • a from ⟨m + 1, rfl⟩]
    · have hex' : ∀ h : a ≤ d, ¬ ∃ k : ℕ, d - a = k • a := by
        intro hle ⟨k, hk⟩
        apply hex
        refine ⟨k + 1, ?_⟩
        rw [add_nsmul, one_nsmul, ← hk, tsub_add_cancel_of_le hle]
      by_cases hle : a ≤ d
      · simp [hex, hle, hex' hle]
      · simp [hex, hle]

/-- For any nonzero multi-index `a : σ →₀ ℕ`, `MvPowerSeries.geomMonomial a` is rational. -/
theorem isRational_geomMonomial [CommRing R] {a : σ →₀ ℕ} (ha : a ≠ 0) :
    (geomMonomial (R := R) a).IsRational := by
  refine ⟨1, 1 - MvPolynomial.monomial a (1 : R), ?_, ?_⟩
  · classical
    rw [map_sub, map_one, MvPolynomial.constantCoeff_monomial, ite_eq_right ha, sub_zero]
    exact isUnit_one
  · simpa only [MvPolynomial.coe_one] using one_sub_monomial_mul_geomMonomial (R := R) ha

end Geometric

/-! ### Univariate bridges: single-variable equivalence and diagonal specialization -/

section UniqueEquiv

variable (σ R : Type*) [CommSemiring R] [Unique σ]

/-- The `R`-algebra isomorphism identifying multivariate formal power series in a `[Unique σ]`
variable with univariate formal power series `PowerSeries R`. -/
def uniqueAlgEquiv : MvPowerSeries σ R ≃ₐ[R] PowerSeries R :=
  renameEquiv R (Equiv.ofUnique σ Unit)

variable {σ R}

/-- Unfolding formula for `MvPowerSeries.uniqueAlgEquiv`. -/
theorem uniqueAlgEquiv_def :
    uniqueAlgEquiv σ R = renameEquiv R (Equiv.ofUnique σ Unit) :=
  rfl

@[simp]
theorem coeff_uniqueAlgEquiv (F : MvPowerSeries σ R) (n : ℕ) :
    (uniqueAlgEquiv σ R F).coeff n = F.coeff (Finsupp.single default n) := by
  let e := Equiv.ofUnique σ Unit
  have hsingle : Finsupp.embDomain e.toEmbedding (Finsupp.single default n) =
      Finsupp.single () n := by
    rw [Finsupp.embDomain_single]
  change MvPowerSeries.coeff (Finsupp.single () n) (rename e F) = _
  rw [← hsingle]
  exact coeff_embDomain_rename e.toEmbedding F (Finsupp.single default n)

@[simp]
theorem coeff_uniqueAlgEquiv_symm (f : PowerSeries R) (d : σ →₀ ℕ) :
    ((uniqueAlgEquiv σ R).symm f).coeff d = f.coeff (d default) := by
  rw [Finsupp.unique_single d, ← coeff_uniqueAlgEquiv, AlgEquiv.apply_symm_apply,
    Finsupp.single_eq_same]

@[simp]
theorem uniqueAlgEquiv_C (r : R) :
    uniqueAlgEquiv σ R (C r) = PowerSeries.C r := by
  ext n
  simp [PowerSeries.coeff_C, coeff_C, Finsupp.single_eq_zero]

@[simp]
theorem uniqueAlgEquiv_X (i : σ) :
    uniqueAlgEquiv σ R (X i) = PowerSeries.X := by
  classical
  ext n
  have hi : i = default := Unique.eq_default i
  simp [PowerSeries.coeff_X, coeff_X, hi]

@[simp]
theorem uniqueAlgEquiv_monomial (d : σ →₀ ℕ) (r : R) :
    uniqueAlgEquiv σ R (monomial d r) = PowerSeries.monomial (d default) r := by
  classical
  ext n
  simp [PowerSeries.coeff_monomial, coeff_uniqueAlgEquiv, coeff_monomial,
    Finsupp.ext_iff, Unique.forall_iff, eq_comm]

@[simp]
theorem constantCoeff_uniqueAlgEquiv (F : MvPowerSeries σ R) :
    PowerSeries.constantCoeff (uniqueAlgEquiv σ R F) = constantCoeff F := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, coeff_uniqueAlgEquiv,
    Finsupp.single_zero, coeff_zero_eq_constantCoeff_apply]

@[simp]
theorem uniqueAlgEquiv_coe (P : MvPolynomial σ R) :
    uniqueAlgEquiv σ R (P : MvPowerSeries σ R) =
      ((MvPolynomial.uniqueAlgEquiv R σ P : R[X]) : PowerSeries R) := by
  ext n
  rw [coeff_uniqueAlgEquiv, MvPolynomial.coeff_coe, Polynomial.coeff_coe,
    MvPolynomial.coeff_uniqueAlgEquiv]

/-- A rational power series in one `[Unique σ]` variable maps via `uniqueAlgEquiv` to a
univariate formal power series `f : PowerSeries R` admitting polynomials `p q : R[X]` with
`IsUnit (q.coeff 0)` and `(q : PowerSeries R) * f = p`. -/
theorem IsRational.toPowerSeries {F : MvPowerSeries σ R} (hF : F.IsRational) :
    ∃ p q : R[X], IsUnit (q.coeff 0) ∧ (q : PowerSeries R) * uniqueAlgEquiv σ R F = p := by
  obtain ⟨P, Q, hQ, hPQ⟩ := hF
  refine ⟨MvPolynomial.uniqueAlgEquiv R σ P, MvPolynomial.uniqueAlgEquiv R σ Q, ?_, ?_⟩
  · rw [MvPolynomial.coeff_uniqueAlgEquiv, Finsupp.single_zero, ← MvPolynomial.constantCoeff_eq]
    exact hQ
  · have hmul := congrArg (uniqueAlgEquiv σ R) hPQ
    simpa [map_mul, uniqueAlgEquiv_coe] using hmul

/-- Over a nontrivial commutative semiring, a rational power series in one `[Unique σ]` variable
maps via `uniqueAlgEquiv` to a univariate formal power series satisfying `q * f = p` with
`q.coeff 0 ≠ 0`. -/
theorem IsRational.toPowerSeries_ne_zero [Nontrivial R] {F : MvPowerSeries σ R}
    (hF : F.IsRational) :
    ∃ p q : R[X], q.coeff 0 ≠ 0 ∧ (q : PowerSeries R) * uniqueAlgEquiv σ R F = p := by
  obtain ⟨p, q, hq, hpq⟩ := hF.toPowerSeries
  exact ⟨p, q, hq.ne_zero, hpq⟩

end UniqueEquiv

section DiagPowerSeries

variable {ι R : Type*} [Finite ι] [CommSemiring R]

/-- The diagonal specialization `R`-algebra homomorphism `MvPowerSeries ι R →ₐ[R] PowerSeries R`
sending every indeterminate `X i` to `PowerSeries.X`, defined for any finite variable type `ι`. -/
def diagPowerSeries : MvPowerSeries ι R →ₐ[R] PowerSeries R :=
  rename (fun _ : ι ↦ ())

/-- Unfolding formula for `MvPowerSeries.diagPowerSeries`. -/
theorem diagPowerSeries_def :
    (diagPowerSeries : MvPowerSeries ι R →ₐ[R] PowerSeries R) = rename (fun _ : ι ↦ ()) :=
  rfl

@[simp]
theorem diagPowerSeries_C (r : R) :
    diagPowerSeries (C r : MvPowerSeries ι R) = PowerSeries.C r := by
  simp [diagPowerSeries_def, PowerSeries.C_apply]

@[simp]
theorem diagPowerSeries_X (i : ι) :
    diagPowerSeries (X i : MvPowerSeries ι R) = PowerSeries.X := by
  simp [diagPowerSeries_def, PowerSeries.X_apply]

@[simp]
theorem diagPowerSeries_monomial (d : ι →₀ ℕ) (r : R) :
    diagPowerSeries (monomial d r) = PowerSeries.monomial (d.sum fun _ k ↦ k) r := by
  have hmap : Finsupp.mapDomain (fun _ : ι ↦ ()) d =
      Finsupp.single () (d.sum fun _ k ↦ k) := by
    refine Finsupp.ext fun _ ↦ ?_
    simp [Finsupp.mapDomain, Finsupp.sum]
  rw [diagPowerSeries_def, rename_monomial, hmap, PowerSeries.monomial]

@[simp]
theorem constantCoeff_diagPowerSeries (F : MvPowerSeries ι R) :
    PowerSeries.constantCoeff (diagPowerSeries F) = constantCoeff F := by
  simp [diagPowerSeries_def, PowerSeries.constantCoeff_eq]

@[simp]
theorem diagPowerSeries_coe (P : MvPolynomial ι R) :
    diagPowerSeries (P : MvPowerSeries ι R) =
      ((MvPolynomial.aeval (fun _ : ι ↦ (Polynomial.X : R[X])) P : R[X]) : PowerSeries R) := by
  have h :
      (diagPowerSeries.comp (MvPolynomial.coeToMvPowerSeries.algHom (σ := ι) (R := R) R)) =
        (Polynomial.coeToPowerSeries.algHom (R := R) R).comp
          (MvPolynomial.aeval (fun _ : ι ↦ (Polynomial.X : R[X]))) := by
    apply MvPolynomial.algHom_ext
    intro i
    simp
  simpa using AlgHom.congr_fun h P

omit [Finite ι] in
private theorem mapDomain_const_unit_eq_single_iff (e : ι →₀ ℕ) (n : ℕ) :
    Finsupp.mapDomain (fun _ : ι ↦ ()) e = Finsupp.single () n ↔
      e.sum (fun _ k ↦ k) = n := by
  have hmap : Finsupp.mapDomain (fun _ : ι ↦ ()) e =
      Finsupp.single () (e.sum fun _ k ↦ k) := by
    refine Finsupp.ext fun _ ↦ ?_
    simp [Finsupp.mapDomain, Finsupp.sum]
  rw [hmap]
  constructor
  · intro h
    simpa using congrArg (fun f : Unit →₀ ℕ ↦ f ()) h
  · intro h
    rw [h]

/-- Coefficient formula for `diagPowerSeries`: the `n`-th coefficient is the sum of `coeff e F`
over all multi-indices `e` of total degree `n`. -/
theorem coeff_diagPowerSeries (F : MvPowerSeries ι R) (n : ℕ) :
    (diagPowerSeries F).coeff n =
      ∑ e ∈ (Finsupp.finite_of_degree_eq (σ := ι) n).toFinset, coeff e F := by
  change (rename (fun _ : ι ↦ ()) F).coeff (Finsupp.single () n) = _
  rw [coeff_rename]
  refine Finset.sum_congr ?_ fun _ _ ↦ rfl
  ext e
  simp only [Set.Finite.mem_toFinset, Set.mem_preimage, Set.mem_singleton_iff,
    Set.mem_ofPred_eq, mapDomain_const_unit_eq_single_iff, Finsupp.degree_eq_weight_one]
  simp [Finsupp.weight_apply]

/-- Diagonal specialization preserves rationality: if `F : MvPowerSeries ι R` is rational, then
there exist univariate polynomials `p q : R[X]` such that `IsUnit (q.coeff 0)` and
`(q : PowerSeries R) * MvPowerSeries.diagPowerSeries F = p`. -/
theorem IsRational.diagPowerSeries {F : MvPowerSeries ι R} (hF : F.IsRational) :
    ∃ p q : R[X], IsUnit (q.coeff 0) ∧
      (q : PowerSeries R) * MvPowerSeries.diagPowerSeries F = p := by
  obtain ⟨P, Q, hQ, hPQ⟩ := hF
  let φ : MvPolynomial ι R →ₐ[R] R[X] :=
    MvPolynomial.aeval (fun _ : ι ↦ (Polynomial.X : R[X]))
  refine ⟨φ P, φ Q, ?_, ?_⟩
  · have hc : (φ Q).coeff 0 = MvPolynomial.constantCoeff Q := by
      rw [← Polynomial.constantCoeff_coe, ← diagPowerSeries_coe, constantCoeff_diagPowerSeries]
      rfl
    rw [hc]
    exact hQ
  · have hmul := congrArg (MvPowerSeries.diagPowerSeries (ι := ι) (R := R)) hPQ
    simpa [map_mul, diagPowerSeries_coe, φ] using hmul

/-- Over a nontrivial commutative semiring, diagonal specialization of a rational series satisfies
`q * MvPowerSeries.diagPowerSeries F = p` with `q.coeff 0 ≠ 0`. -/
theorem IsRational.diagPowerSeries_ne_zero [Nontrivial R] {F : MvPowerSeries ι R}
    (hF : F.IsRational) :
    ∃ p q : R[X], q.coeff 0 ≠ 0 ∧
      (q : PowerSeries R) * MvPowerSeries.diagPowerSeries F = p := by
  obtain ⟨p, q, hq, hpq⟩ := hF.diagPowerSeries
  exact ⟨p, q, hq.ne_zero, hpq⟩

end DiagPowerSeries

section DiagPowerSeriesFintype

variable {ι R : Type*} [Fintype ι] [DecidableEq ι] [CommSemiring R]

/-- Over a `[Fintype ι]` index type, the `n`-th coefficient of `diagPowerSeries F` is the sum of
`coeff e F` over `Finset.finsuppAntidiag Finset.univ n` (i.e., `e.sum (fun _ k ↦ k) = n`). -/
theorem coeff_diagPowerSeries_eq_sum_finsuppAntidiag (F : MvPowerSeries ι R) (n : ℕ) :
    (diagPowerSeries F).coeff n =
      ∑ e ∈ Finset.finsuppAntidiag (Finset.univ : Finset ι) n, coeff e F := by
  rw [coeff_diagPowerSeries]
  refine Finset.sum_congr ?_ fun _ _ ↦ rfl
  ext e
  simp [Finsupp.sum_fintype, Finsupp.degree_eq_weight_one, Finsupp.weight_apply]

end DiagPowerSeriesFintype

end MvPowerSeries

end
