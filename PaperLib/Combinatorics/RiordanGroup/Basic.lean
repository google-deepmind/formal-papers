module

public import Mathlib.RingTheory.PowerSeries.Inverse
public import TauCeti.RingTheory.PowerSeries.Coordinate.Basic
import TauCeti.RingTheory.PowerSeries.Order
import TauCeti.RingTheory.PowerSeries.Substitution

/-!
# Proper Riordan Arrays and the Riordan Group

This module defines proper Riordan arrays over an arbitrary commutative ring `R` using
`TauCeti.FormalCoordinate R` as the formal power series coordinate carrier, establishes the
infinite lower-triangular matrix representation and the Fundamental Theorem of Riordan Arrays
(FTRA), constructs the Riordan group `Group (RiordanArray R)`, and develops the basic structural
homomorphisms and scalar center.

A proper Riordan array $D = (d, h)$ over $R$ consists of a series
$d(X) \in R\llbracket X \rrbracket$ with unit constant coefficient and a formal coordinate
$h(X) = h_1 X + h_2 X^2 + \cdots$ ($h_1 \in R^\times$). Its $(n, k)$-entry is
$[X^n]\, d(X)\, h(X)^k$. Multiplication is given by
$(d_1, h_1) \cdot (d_2, h_2) = (d_1 \cdot (d_2 \circ h_1),\, h_2 \circ h_1)$, which matches
matrix multiplication of the underlying lower-triangular arrays by the Fundamental Theorem of
Riordan Arrays.

## Main declarations

* `RiordanArray`: the structure of proper Riordan arrays `(d, h)` over a commutative ring `R`.
* `RiordanArray.dUnit`, `RiordanArray.val_dUnit`: the invertible series corresponding to `D.d`.
* `RiordanArray.entry`, `RiordanArray.entry_eq_zero_of_lt`, `RiordanArray.entry_diag`,
  `RiordanArray.entry_zero_col`, `RiordanArray.ext_entry`: the infinite lower-triangular matrix
  entries `[X^n](d * h^k)` and entrywise extensionality.
* `RiordanArray.ftra_coeff`: the Fundamental Theorem of Riordan Arrays,
  `∑ k ∈ Finset.range (n + 1), D.entry n k * coeff k f = coeff n (D.d * f.subst D.h.toPowerSeries)`.
* `RiordanArray.instGroup`, `RiordanArray.d_one`, `RiordanArray.h_one`, `RiordanArray.d_mul`,
  `RiordanArray.h_mul`, `RiordanArray.d_inv`, `RiordanArray.h_inv`, `RiordanArray.entry_one`,
  `RiordanArray.entry_mul`, `RiordanArray.entry_mul_Icc`: the Riordan group structure and
  matrix multiplication law.
* `RiordanArray.hHom`, `RiordanArray.constantCoeffHom`, `RiordanArray.scalarArray`,
  `RiordanArray.scalarArrayHom`, `RiordanArray.scalarArray_mem_center`,
  `RiordanArray.center_eq_range_scalarArrayHom`: structural homomorphisms, base change
  `RiordanArray.map`, and the scalar center.

## References

* Tian-Xiao He, Yuanziyi Zhang, *Centralizers of the Riordan Group*, arXiv:2105.07262 (2021)
  (source licensed under CC BY 4.0).
-/

@[expose] public section

open PowerSeries
open scoped BigOperators

/-- A proper **Riordan array** `(d, h)` over a commutative ring `R`, consisting of a formal power
series `d` with invertible constant coefficient and a formal coordinate
`h = h₁ X + h₂ X² + ⋯` (`h₁ ∈ Rˣ`). -/
@[ext]
structure RiordanArray (R : Type*) [CommRing R] where
  /-- The zeroth-column generating series `d(X)`. -/
  d : R⟦X⟧
  /-- The constant coefficient of `d` is a unit, making the Riordan array proper. -/
  isUnit_constantCoeff_d : IsUnit (constantCoeff d)
  /-- The formal coordinate `h(X)` governing column shifts. -/
  h : TauCeti.FormalCoordinate R

namespace RiordanArray

variable {R : Type*} [CommRing R]

/-! ### Units, Matrix Entries, and the Fundamental Theorem -/

/-- The power series `D.d` bundled as a unit of `R⟦X⟧`. -/
noncomputable def dUnit (D : RiordanArray R) : R⟦X⟧ˣ :=
  (isUnit_iff_constantCoeff.mpr D.isUnit_constantCoeff_d).unit

/-- Unfolding identity for `RiordanArray.dUnit`. -/
theorem dUnit_def (D : RiordanArray R) :
    D.dUnit = (isUnit_iff_constantCoeff.mpr D.isUnit_constantCoeff_d).unit :=
  rfl

/-- The underlying power series of `D.dUnit` is `D.d`. -/
@[simp, grind =]
theorem val_dUnit (D : RiordanArray R) : (D.dUnit : R⟦X⟧) = D.d := by
  rw [dUnit_def, IsUnit.unit_spec]

/-- The `(n, k)` matrix entry of a proper Riordan array `D = (d, h)`, defined as
`[Xⁿ](d(X) * h(X)^k)`. -/
noncomputable def entry (D : RiordanArray R) (n k : ℕ) : R :=
  coeff n (D.d * D.h.toPowerSeries ^ k)

/-- Unfolding identity for `RiordanArray.entry`. -/
theorem entry_def (D : RiordanArray R) (n k : ℕ) :
    D.entry n k = coeff n (D.d * D.h.toPowerSeries ^ k) :=
  rfl

/-- A proper Riordan array is lower triangular: `D.entry n k = 0` whenever `n < k`. -/
theorem entry_eq_zero_of_lt {D : RiordanArray R} {n k : ℕ} (hnk : n < k) :
    D.entry n k = 0 := by
  rw [entry_def]
  refine coeff_of_lt_order n ?_
  have hk : (k : ℕ∞) ≤ (D.h.toPowerSeries ^ k).order :=
    le_order_pow_of_constantCoeff_eq_zero k D.h.constantCoeff_toPowerSeries
  calc
    (n : ℕ∞) < (k : ℕ∞) := Nat.cast_lt.mpr hnk
    _ ≤ (D.h.toPowerSeries ^ k).order := hk
    _ ≤ D.d.order + (D.h.toPowerSeries ^ k).order := le_add_self
    _ ≤ (D.d * D.h.toPowerSeries ^ k).order := le_order_mul _ _

/-- The diagonal entry `D.entry k k` equals `d(0) * h₁^k`. -/
theorem entry_diag (D : RiordanArray R) (k : ℕ) :
    D.entry k k = constantCoeff D.d * coeff 1 D.h.toPowerSeries ^ k := by
  obtain ⟨b, hb⟩ := X_dvd_iff.mpr D.h.constantCoeff_toPowerSeries
  have hb0 : constantCoeff b = coeff 1 D.h.toPowerSeries := by
    rw [hb, coeff_succ_X_mul 0 b, coeff_zero_eq_constantCoeff_apply]
  conv_lhs =>
    rw [entry_def, hb, mul_pow, ← mul_assoc, mul_comm D.d (X ^ k), mul_assoc,
      coeff_X_pow_mul', ite_eq_left le_rfl, Nat.sub_self, coeff_zero_eq_constantCoeff_apply,
      map_mul, map_pow, hb0]

/-- The zeroth column of `D` consists of the coefficients of `D.d`. -/
@[simp, grind =]
theorem entry_zero_col (D : RiordanArray R) (n : ℕ) : D.entry n 0 = coeff n D.d := by
  rw [entry_def, pow_zero, mul_one]

/-- The `(0, 0)`-entry of `D` is the constant coefficient of `D.d`. -/
@[grind =]
theorem entry_zero_zero (D : RiordanArray R) : D.entry 0 0 = constantCoeff D.d := by
  rw [entry_zero_col, coeff_zero_eq_constantCoeff_apply]

/-- A proper Riordan array is uniquely determined by its infinite matrix of entries. -/
theorem ext_entry {D₁ D₂ : RiordanArray R} (h : ∀ n k, D₁.entry n k = D₂.entry n k) :
    D₁ = D₂ := by
  have hd : D₁.d = D₂.d := PowerSeries.ext fun n ↦ by
    simpa only [entry_zero_col] using h n 0
  have hd1 : D₁.d * D₁.h.toPowerSeries = D₁.d * D₂.h.toPowerSeries := PowerSeries.ext fun n ↦ by
    have h1 := h n 1
    simpa only [entry_def, pow_one, hd] using h1
  have hh : D₁.h = D₂.h := TauCeti.FormalCoordinate.ext <| by
    have := congrArg (((D₁.dUnit⁻¹ : R⟦X⟧ˣ) : R⟦X⟧) * ·) hd1
    simpa only [← mul_assoc, ← val_dUnit D₁, Units.inv_mul, Units.val_one, one_mul] using this
  exact RiordanArray.ext hd hh

/-- **Fundamental Theorem of Riordan Arrays (FTRA)**: multiplying the infinite lower-triangular
matrix `[D.entry n k]` against the coefficient vector of `f` extracts `[Xⁿ](d(X) * f(h(X)))`. -/
theorem ftra_coeff (D : RiordanArray R) (f : R⟦X⟧) (n : ℕ) :
    ∑ k ∈ Finset.range (n + 1), D.entry n k * coeff k f =
      coeff n (D.d * f.subst D.h.toPowerSeries) := by
  rw [coeff_mul]
  have hsub : ∀ p ∈ Finset.antidiagonal n,
      coeff p.2 (f.subst D.h.toPowerSeries) =
        ∑ k ∈ Finset.range (n + 1), coeff k f * coeff p.2 (D.h.toPowerSeries ^ k) := by
    intro p hp
    have hp2 : p.2 ≤ n := (Finset.mem_antidiagonal.mp hp) ▸ Nat.le_add_left p.2 p.1
    rw [coeff_subst_eq_sum_range f D.h.constantCoeff_toPowerSeries p.2]
    refine Finset.sum_subset (Finset.range_mono (Nat.succ_le_succ hp2)) fun k hk hkn ↦ ?_
    simp only [Finset.mem_range, not_lt] at hk hkn
    have hlt : (p.2 : ℕ∞) < (D.h.toPowerSeries ^ k).order :=
      (Nat.cast_lt.mpr hkn).trans_le
        (le_order_pow_of_constantCoeff_eq_zero k D.h.constantCoeff_toPowerSeries)
    rw [coeff_of_lt_order p.2 hlt, smul_zero]
  trans ∑ p ∈ Finset.antidiagonal n,
      ∑ k ∈ Finset.range (n + 1), (coeff p.1 D.d * coeff p.2 (D.h.toPowerSeries ^ k)) * coeff k f
  · rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [← Finset.sum_mul, entry_def, coeff_mul]
  · refine Finset.sum_congr rfl fun p hp ↦ ?_
    rw [hsub p hp, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    ring

/-! ### The Riordan Group -/

noncomputable instance : One (RiordanArray R) where
  one := ⟨1, isUnit_one, 1⟩

noncomputable instance : Mul (RiordanArray R) where
  mul D₁ D₂ :=
    { d := D₁.d * D₂.d.subst D₁.h.toPowerSeries
      isUnit_constantCoeff_d := by
        rw [map_mul, TauCeti.FormalCoordinate.constantCoeff_subst_toPowerSeries]
        exact D₁.isUnit_constantCoeff_d.mul D₂.isUnit_constantCoeff_d
      h := D₂.h * D₁.h }

noncomputable instance : Inv (RiordanArray R) where
  inv D :=
    { d := (↑(D.dUnit⁻¹) : R⟦X⟧).subst D.h⁻¹.toPowerSeries
      isUnit_constantCoeff_d := by
        rw [TauCeti.FormalCoordinate.constantCoeff_subst_toPowerSeries]
        exact isUnit_constantCoeff _ (D.dUnit⁻¹).isUnit
      h := D.h⁻¹ }

@[simp]
theorem d_one : (1 : RiordanArray R).d = 1 :=
  rfl

@[simp]
theorem h_one : (1 : RiordanArray R).h = 1 :=
  rfl

@[simp]
theorem d_mul (D₁ D₂ : RiordanArray R) :
    (D₁ * D₂).d = D₁.d * D₂.d.subst D₁.h.toPowerSeries :=
  rfl

@[simp]
theorem h_mul (D₁ D₂ : RiordanArray R) : (D₁ * D₂).h = D₂.h * D₁.h :=
  rfl

@[simp]
theorem d_inv (D : RiordanArray R) :
    D⁻¹.d = (↑(D.dUnit⁻¹) : R⟦X⟧).subst D.h⁻¹.toPowerSeries :=
  rfl

@[simp]
theorem h_inv (D : RiordanArray R) : D⁻¹.h = D.h⁻¹ :=
  rfl

/-- Proper Riordan arrays over `R` form a group under
`(d₁, h₁) * (d₂, h₂) = (d₁ · d₂(h₁), h₂(h₁))`. -/
noncomputable instance instGroup : Group (RiordanArray R) where
  mul_assoc D₁ D₂ D₃ := by
    ext1
    · simp only [d_mul, h_mul]
      rw [subst_mul D₁.h.hasSubst, ← TauCeti.FormalCoordinate.subst_subst D₂.h D₁.h D₃.d,
        mul_assoc]
    · simp only [h_mul, mul_assoc]
  one_mul D := by
    ext1
    · simp only [d_mul, d_one, h_one, TauCeti.FormalCoordinate.toPowerSeries_one, X_subst, one_mul]
    · simp only [h_mul, h_one, mul_one]
  mul_one D := by
    ext1
    · simp only [d_mul, d_one, subst_one, mul_one]
    · simp only [h_mul, h_one, one_mul]
  inv_mul_cancel D := by
    ext1
    · simp only [d_mul, d_inv, h_inv, d_one]
      rw [← subst_mul D.h⁻¹.hasSubst, ← val_dUnit D, Units.inv_mul]
      simp
    · simp only [h_mul, h_inv, h_one, mul_inv_cancel]

/-- Matrix entries of the identity Riordan array `(1, X)`. -/
@[simp]
theorem entry_one (n k : ℕ) : (1 : RiordanArray R).entry n k = if n = k then 1 else 0 := by
  rw [entry_def, d_one, h_one, TauCeti.FormalCoordinate.toPowerSeries_one, one_mul, coeff_X_pow]

/-- Riordan group multiplication agrees with infinite lower-triangular matrix multiplication. -/
@[simp]
theorem entry_mul (D₁ D₂ : RiordanArray R) (n k : ℕ) :
    (D₁ * D₂).entry n k = ∑ j ∈ Finset.range (n + 1), D₁.entry n j * D₂.entry j k := by
  rw [entry_def, d_mul, h_mul, TauCeti.FormalCoordinate.toPowerSeries_mul,
    ← subst_pow D₁.h.hasSubst, mul_assoc, ← subst_mul D₁.h.hasSubst,
    ← ftra_coeff D₁ (D₂.d * D₂.h.toPowerSeries ^ k) n]
  rfl

/-- Matrix multiplication of Riordan arrays restricted to `j ∈ [k, n]`. -/
theorem entry_mul_Icc (D₁ D₂ : RiordanArray R) (n k : ℕ) :
    (D₁ * D₂).entry n k = ∑ j ∈ Finset.Icc k n, D₁.entry n j * D₂.entry j k := by
  rw [entry_mul]
  by_cases hkn : k ≤ n
  · refine (Finset.sum_subset (fun j hj ↦ ?_) fun j hj hjn ↦ ?_).symm
    · simp only [Finset.mem_Icc] at hj
      exact Finset.mem_range.mpr (Nat.lt_succ_of_le hj.2)
    · simp only [Finset.mem_range, Finset.mem_Icc] at hj hjn
      rw [entry_eq_zero_of_lt (by omega : j < k), mul_zero]
  · rw [Finset.Icc_eq_empty hkn, Finset.sum_empty]
    refine Finset.sum_eq_zero fun j hj ↦ ?_
    have hjlt : j < k := lt_of_le_of_lt (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj))
      (not_le.mp hkn)
    rw [entry_eq_zero_of_lt hjlt, mul_zero]

/-! ### Structural Homomorphisms, Base Change, and Scalar Center -/

/-- Projection `D ↦ h` as a group homomorphism from `RiordanArray R` to the opposite group
`(TauCeti.FormalCoordinate R)ᵐᵒᵖ`. -/
noncomputable def hHom : RiordanArray R →* (TauCeti.FormalCoordinate R)ᵐᵒᵖ where
  toFun D := .op D.h
  map_one' := rfl
  map_mul' _ _ := rfl

@[simp]
theorem hHom_apply (D : RiordanArray R) : hHom D = .op D.h :=
  rfl

/-- Projection `D ↦ d(0)` to the unit group `Rˣ`. -/
noncomputable def constantCoeffHom : RiordanArray R →* Rˣ where
  toFun D := D.isUnit_constantCoeff_d.unit
  map_one' := Units.ext <| by simp [d_one]
  map_mul' D₁ D₂ := Units.ext <| by
    simp [d_mul, TauCeti.FormalCoordinate.constantCoeff_subst_toPowerSeries]

@[simp]
theorem val_constantCoeffHom (D : RiordanArray R) :
    (constantCoeffHom D : R) = constantCoeff D.d :=
  IsUnit.unit_spec _

/-- The scalar Riordan array `(c, X)` associated with a unit `c ∈ Rˣ`, representing `c` times
the identity matrix. -/
noncomputable def scalarArray (c : Rˣ) : RiordanArray R where
  d := C (c : R)
  isUnit_constantCoeff_d := by simpa only [constantCoeff_C] using c.isUnit
  h := 1

@[simp]
theorem d_scalarArray (c : Rˣ) : (scalarArray c).d = C (c : R) :=
  rfl

@[simp]
theorem h_scalarArray (c : Rˣ) : (scalarArray c).h = 1 :=
  rfl

@[simp]
theorem entry_scalarArray (c : Rˣ) (n k : ℕ) :
    (scalarArray c).entry n k = if n = k then (c : R) else 0 := by
  rw [entry_def, d_scalarArray, h_scalarArray, TauCeti.FormalCoordinate.toPowerSeries_one,
    coeff_C_mul_X_pow]

/-- `scalarArray` is injective. -/
theorem scalarArray_injective : Function.Injective (scalarArray (R := R)) := by
  intro c₁ c₂ h
  have := congrArg (fun D ↦ constantCoeff D.d) h
  simpa only [d_scalarArray, constantCoeff_C, Units.ext_iff] using this

/-- Embedding `Rˣ →* RiordanArray R` sending `c` to the scalar matrix `(c, X)`. -/
noncomputable def scalarArrayHom : Rˣ →* RiordanArray R where
  toFun := scalarArray
  map_one' := by
    ext1 <;> simp
  map_mul' c₁ c₂ := by
    ext1
    · simp [subst_C, ← C_apply]
    · simp

@[simp]
theorem scalarArrayHom_apply (c : Rˣ) : scalarArrayHom c = scalarArray c :=
  rfl

/-- Every scalar Riordan array `(c, X)` lies in the center of `RiordanArray R`. -/
theorem scalarArray_mem_center (c : Rˣ) :
    scalarArray c ∈ Subgroup.center (RiordanArray R) := by
  rw [Subgroup.mem_center_iff]
  intro D
  ext1
  · simp [subst_C, ← C_apply, mul_comm]
  · simp

/-- Over a ring with `HasUniqueDiv R`, the center of `RiordanArray R` consists precisely of the
scalar Riordan arrays `(c, X)`. -/
theorem mem_center_iff_of_hasUniqueDiv [HasUniqueDiv R] {D : RiordanArray R} :
    D ∈ Subgroup.center (RiordanArray R) ↔ ∃ c : Rˣ, D = scalarArray c := by
  refine ⟨fun hD ↦ ?_, ?_⟩
  · rw [Subgroup.mem_center_iff] at hD
    -- Commuting with `(1 + X, X)` forces `D.h = 1`.
    have hE₁ : IsUnit (constantCoeff (1 + X : R⟦X⟧)) := by
      simpa only [map_add, constantCoeff_one, constantCoeff_X, add_zero] using isUnit_one
    let E₁ : RiordanArray R := ⟨1 + X, hE₁, 1⟩
    have hd1 : (E₁ * D).d = (D * E₁).d := congrArg RiordanArray.d (hD E₁)
    simp only [d_mul, E₁, TauCeti.FormalCoordinate.toPowerSeries_one, X_subst, subst_add,
      D.h.hasSubst, subst_one, subst_X] at hd1
    rw [mul_comm (1 + X) D.d] at hd1
    have hD_h_ps : D.h.toPowerSeries = X := by
      have hmul := congrArg (((D.dUnit⁻¹ : R⟦X⟧ˣ) : R⟦X⟧) * ·) hd1
      simp only [← mul_assoc, ← val_dUnit D, Units.inv_mul, one_mul] at hmul
      exact add_left_cancel hmul.symm
    have hD_h : D.h = 1 := TauCeti.FormalCoordinate.ext hD_h_ps
    -- Commuting with `(1, X + X²)` forces `D.d(X + X²) = D.d`.
    let φ₂ : TauCeti.FormalCoordinate R :=
      TauCeti.FormalCoordinate.ofStrictCoeffs (Pi.single 1 1)
    let E₂ : RiordanArray R := ⟨1, isUnit_one, φ₂⟩
    have hφ₂ : φ₂.toPowerSeries = X + X ^ 2 := by
      simpa only [φ₂, PNat.val_ofNat, Nat.reduceAdd, map_one, one_mul] using
        TauCeti.FormalCoordinate.toPowerSeries_ofStrictCoeffs_single 1 (1 : R)
    have hd2 : (E₂ * D).d = (D * E₂).d := congrArg RiordanArray.d (hD E₂)
    simp only [d_mul, E₂, hφ₂, one_mul, subst_one, mul_one] at hd2
    -- Writing `g = D.d - C (constantCoeff D.d)`, `g(X + X²) = g` kills the lowest-order term.
    let g : R⟦X⟧ := D.d - C (constantCoeff D.d)
    have hg_subst : g.subst (X + X ^ 2) = g := by
      have hs : HasSubst (X + X ^ 2 : R⟦X⟧) := HasSubst.of_constantCoeff_zero' (by simp)
      simp only [g, subst_sub hs, subst_C, ← C_apply, hd2]
    have hg0 : g = 0 := by
      by_contra hgn
      let m := g.order.toNat
      have hm_ne : m ≠ 0 := by
        have hg_const : constantCoeff g = 0 := by simp [g]
        exact toNat_order_ne_zero hg_const hgn
      have hcoeff_m : coeff m g ≠ 0 := coeff_order hgn
      have hstep : coeff (m + 1) (g.subst (X + X ^ 2)) =
          coeff m g * coeff (m + 1) ((X + X ^ 2 : R⟦X⟧) ^ m) + coeff (m + 1) g := by
        rw [coeff_subst_eq_sum_range g (by simp) (m + 1)]
        have hlt_ord : ∀ k < m, coeff k g = 0 := fun k hk ↦
          coeff_of_lt_order k ((Nat.cast_lt.mpr hk).trans_le (by
            rw [coe_toNat_order hgn]))
        have hsum_tail :
            ∑ k ∈ Finset.range (m + 2), coeff k g • coeff (m + 1) ((X + X ^ 2 : R⟦X⟧) ^ k) =
              coeff m g * coeff (m + 1) ((X + X ^ 2 : R⟦X⟧) ^ m) +
                coeff (m + 1) g * coeff (m + 1) ((X + X ^ 2 : R⟦X⟧) ^ (m + 1)) := by
          rw [Finset.sum_range_succ, Finset.sum_range_succ, add_comm (∑ k ∈ Finset.range m, _)]
          have hzero :
              ∑ k ∈ Finset.range m, coeff k g • coeff (m + 1) ((X + X ^ 2 : R⟦X⟧) ^ k) = 0 :=
            Finset.sum_eq_zero fun k hk ↦ by rw [hlt_ord k (Finset.mem_range.mp hk), zero_smul]
          rw [hzero, add_zero, smul_eq_mul, smul_eq_mul, add_comm]
        have hpow_m1 : coeff (m + 1) ((X + X ^ 2 : R⟦X⟧) ^ (m + 1)) = 1 := by
          have hfac : (X + X ^ 2 : R⟦X⟧) = X * (1 + X) := by ring
          rw [hfac, mul_pow, coeff_X_pow_mul', ite_eq_left le_rfl, Nat.sub_self,
            coeff_zero_eq_constantCoeff_apply, map_pow, map_add, constantCoeff_one,
            constantCoeff_X, add_zero, one_pow]
        rw [hsum_tail, hpow_m1, mul_one]
      have hpow_m : coeff (m + 1) ((X + X ^ 2 : R⟦X⟧) ^ m) = (m : R) := by
        have hfac : (X + X ^ 2 : R⟦X⟧) = X * (1 + X) := by ring
        rw [hfac, mul_pow, coeff_X_pow_mul', ite_eq_left (Nat.le_succ m), Nat.add_sub_cancel_left,
          coeff_one_pow]
        simp
      have hcancel : (m : R) * coeff m g = 0 := by
        have heq := congrArg (coeff (m + 1)) hg_subst
        rw [hstep, hpow_m, add_eq_right] at heq
        rw [mul_comm, heq]
      have hnsmul : m • coeff m g = m • (0 : R) := by
        rw [nsmul_eq_mul, nsmul_zero, hcancel]
      exact hcoeff_m (nsmul_right_injective hm_ne hnsmul)
    have hD_d : D.d = C (constantCoeff D.d) := sub_eq_zero.mp hg0
    refine ⟨constantCoeffHom D, ?_⟩
    ext1
    · rw [d_scalarArray, val_constantCoeffHom]
      exact hD_d
    · simp only [h_scalarArray, hD_h]
  · rintro ⟨c, rfl⟩
    exact scalarArray_mem_center c

/-- Over a ring with `HasUniqueDiv R`, the center of `RiordanArray R` is the image of
`scalarArrayHom`. -/
theorem center_eq_range_scalarArrayHom [HasUniqueDiv R] :
    Subgroup.center (RiordanArray R) = scalarArrayHom.range := by
  ext D
  simp only [mem_center_iff_of_hasUniqueDiv, MonoidHom.mem_range, scalarArrayHom_apply]
  exact exists_congr fun c ↦ eq_comm

section Map

variable {S : Type*} [CommRing S]

/-- Base change of proper Riordan arrays along a ring homomorphism `f : R →+* S`, applying `f` to
every coefficient of `d` and `h`. -/
noncomputable def map (f : R →+* S) : RiordanArray R →* RiordanArray S where
  toFun D :=
    { d := PowerSeries.map f D.d
      isUnit_constantCoeff_d := by
        rw [← coeff_zero_eq_constantCoeff_apply, coeff_map, coeff_zero_eq_constantCoeff_apply]
        exact D.isUnit_constantCoeff_d.map f
      h := TauCeti.FormalCoordinate.map f D.h }
  map_one' := by
    ext1
    · simp only [d_one, map_one]
    · simp only [h_one, map_one]
  map_mul' D₁ D₂ := by
    ext1
    · simp only [d_mul, map_mul]
      rw [← D₁.h.substAlgEquiv_apply, TauCeti.FormalCoordinate.map_substAlgEquiv,
        TauCeti.FormalCoordinate.substAlgEquiv_apply, TauCeti.FormalCoordinate.toPowerSeries_map]
    · simp only [h_mul, map_mul]

@[simp]
theorem d_map (f : R →+* S) (D : RiordanArray R) :
    (map f D).d = PowerSeries.map f D.d :=
  rfl

@[simp]
theorem h_map (f : R →+* S) (D : RiordanArray R) :
    (map f D).h = TauCeti.FormalCoordinate.map f D.h :=
  rfl

@[simp]
theorem entry_map (f : R →+* S) (D : RiordanArray R) (n k : ℕ) :
    (map f D).entry n k = f (D.entry n k) := by
  rw [entry_def, d_map, h_map, TauCeti.FormalCoordinate.toPowerSeries_map, ← map_pow,
    ← RingHom.map_mul, coeff_map, entry_def]

@[simp]
theorem map_id : map (RingHom.id R) = MonoidHom.id (RiordanArray R) :=
  MonoidHom.ext fun D ↦ by ext1 <;> simp

theorem map_comp {T : Type*} [CommRing T] (f : R →+* S) (g : S →+* T) (D : RiordanArray R) :
    map (g.comp f) D = map g (map f D) := by
  ext1
  · simp [PowerSeries.map_comp]
  · simp [TauCeti.FormalCoordinate.map_comp]

end Map

end RiordanArray
