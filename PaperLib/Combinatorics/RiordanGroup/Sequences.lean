module

public import PaperLib.Combinatorics.RiordanGroup.Subgroups
import TauCeti.RingTheory.PowerSeries.Substitution

/-!
# $A$-Sequences and $Z$-Sequences of Proper Riordan Arrays

This module develops the Rogers--Merlini--Sprugnoli $A$-sequence and $Z$-sequence theory for
proper Riordan arrays over an arbitrary commutative ring `R`.

For a formal coordinate $h(X) \in R\llbracket X \rrbracket$, the **$A$-series**
$A_h(z) \coloneqq z / \bar h(z)$ (`TauCeti.FormalCoordinate.aSeries h`) satisfies the functional
equation $h(X) = X \cdot A_h(h(X))$, has invertible constant coefficient $h_1$, obeys the
multiplication law $A_{h_2 \circ h_1} = A_{h_2} \cdot (A_{h_1} \circ \bar h_2)$, and generates
the universal column recurrence
$$d_{n+1, k+1} = \sum_{j = 0}^{n - k} a_j\, d_{n, k + j}$$
for every proper Riordan array $D = (d, h)$. Conversely, this recurrence uniquely determines $A_h$,
and every series $A$ with unit constant coefficient arises from a unique formal coordinate.

For a proper Riordan array $D = (d, h)$, the **$Z$-series** $Z_D(z)$ (`RiordanArray.zSeries D`)
satisfies $X\, d(X)\, Z_D(h(X)) = d(X) - d_0$, equivalently
$d(X) = d_0\, (1 - X\, Z_D(h(X)))^{-1}$, and governs the zeroth-column recurrence
$$d_{n+1, 0} = \sum_{j = 0}^{n} z_j\, d_{n, j}.$$
Together, $(d_0, A, Z)$ uniquely parametrize all proper Riordan arrays over $R$ and characterize
their lower-triangular matrices.

## Main declarations

* `TauCeti.FormalCoordinate.aSeries`, `TauCeti.FormalCoordinate.constantCoeff_aSeries`,
  `TauCeti.FormalCoordinate.isUnit_constantCoeff_aSeries`,
  `TauCeti.FormalCoordinate.toPowerSeries_inv_mul_aSeries`,
  `TauCeti.FormalCoordinate.X_mul_aSeries_subst`, `TauCeti.FormalCoordinate.aSeries_one`,
  `TauCeti.FormalCoordinate.aSeries_mul`, `TauCeti.FormalCoordinate.aSeries_unique_of_subst`,
  `TauCeti.FormalCoordinate.ofASeriesEquiv`: the $A$-series $z / \bar h(z)$, its functional
  equation, composition law, uniqueness, and bijection with units-constant power series.
* `RiordanArray.aSeq_recurrence`, `RiordanArray.aSeries_unique_of_recurrence`: the $A$-sequence
  recurrence for `D.entry (n + 1) (k + 1)` and its uniqueness.
* `RiordanArray.zSeries`, `RiordanArray.X_mul_d_mul_zSeries_subst`,
  `RiordanArray.d_eq_C_mul_inv_one_sub_X_mul_zSeries`, `RiordanArray.zSeries_one`,
  `RiordanArray.zSeries_mul`, `RiordanArray.zSeq_recurrence`,
  `RiordanArray.zSeries_unique_of_recurrence`: the $Z$-series, closed form of $d(X)$,
  zeroth-column recurrence, and uniqueness.
* `RiordanArray.ofAZSequences`, `RiordanArray.entry_eq_of_recurrence`: construction from
  `(d₀, A, Z)` and characterization of lower-triangular arrays satisfying the $A$- and
  $Z$-recurrences.
* `RiordanArray.aSeries_pascalArray`, `RiordanArray.zSeries_pascalArray`: explicit evaluation
  $A = 1 + X$ and $Z = 1$ on `pascalArray`.

## References

* Tian-Xiao He, Yuanziyi Zhang, *Centralizers of the Riordan Group*, arXiv:2105.07262 (2021)
  (source licensed under CC BY 4.0).
-/

@[expose] public section

open PowerSeries
open scoped BigOperators

namespace TauCeti.FormalCoordinate

variable {R : Type*} [CommRing R]

/-! ### The $A$-Series of a Formal Coordinate -/

/-- The **$A$-series** of a formal coordinate `h`, defined by `A_h(z) = z / h⁻¹(z)` as the
multiplicative inverse of `h⁻¹.divXUnit`. -/
noncomputable def aSeries (h : FormalCoordinate R) : R⟦X⟧ :=
  ((h⁻¹.divXUnit⁻¹ : R⟦X⟧ˣ) : R⟦X⟧)

/-- Unfolding identity for `TauCeti.FormalCoordinate.aSeries`. -/
theorem aSeries_def (h : FormalCoordinate R) :
    h.aSeries = ((h⁻¹.divXUnit⁻¹ : R⟦X⟧ˣ) : R⟦X⟧) :=
  rfl

/-- The constant coefficient of `h.aSeries` equals the linear coefficient of `h`. -/
theorem constantCoeff_aSeries (h : FormalCoordinate R) :
    constantCoeff h.aSeries = coeff 1 h.toPowerSeries := by
  have hmul : constantCoeff (h⁻¹.divXUnit : R⟦X⟧) * constantCoeff h.aSeries = 1 := by
    rw [← map_mul, aSeries_def, ← Units.val_mul, mul_inv_cancel, Units.val_one, map_one]
  have hc : constantCoeff (h⁻¹.divXUnit : R⟦X⟧) = ((h.linearCoeff⁻¹ : Rˣ) : R) := by
    rw [constantCoeff_divXUnit, ← val_linearCoeff, map_inv]
  rw [hc] at hmul
  have hlin := congrArg ((h.linearCoeff : Rˣ).val * ·) hmul
  rw [← mul_assoc, ← Units.val_mul, mul_inv_cancel, Units.val_one, one_mul, mul_one] at hlin
  rw [hlin, val_linearCoeff]

/-- The constant coefficient of `h.aSeries` is a unit of `R`. -/
theorem isUnit_constantCoeff_aSeries (h : FormalCoordinate R) :
    IsUnit (constantCoeff h.aSeries) := by
  rw [constantCoeff_aSeries]
  exact h.isUnit_coeff_one

/-- `h⁻¹(z) * A_h(z) = z`. -/
theorem toPowerSeries_inv_mul_aSeries (h : FormalCoordinate R) :
    h⁻¹.toPowerSeries * h.aSeries = X := by
  rw [← X_mul_divXUnit h⁻¹, aSeries_def, mul_assoc, ← Units.val_mul, mul_inv_cancel,
    Units.val_one, mul_one]

/-- Functional equation of the $A$-series: `X * A_h(h(X)) = h(X)`. -/
theorem X_mul_aSeries_subst (h : FormalCoordinate R) :
    X * h.aSeries.subst h.toPowerSeries = h.toPowerSeries := by
  have h1 := congrArg (PowerSeries.subst h.toPowerSeries) (toPowerSeries_inv_mul_aSeries h)
  rw [subst_mul h.hasSubst, subst_X h.hasSubst, ← toPowerSeries_mul, inv_mul_cancel,
    toPowerSeries_one] at h1
  exact h1

/-- Substituting `h` into `h.aSeries` recovers `h.divXUnit`. -/
theorem aSeries_subst_toPowerSeries (h : FormalCoordinate R) :
    h.aSeries.subst h.toPowerSeries = (h.divXUnit : R⟦X⟧) :=
  eq_divXUnit_of_X_mul_eq (X_mul_aSeries_subst h)

/-- The $A$-series of the identity coordinate `X` is `1`. -/
@[simp]
theorem aSeries_one : (1 : FormalCoordinate R).aSeries = 1 := by
  rw [aSeries_def, inv_one, divXUnit_one, inv_one, Units.val_one]

/-- Composition law for $A$-series: `(h₂ * h₁).aSeries = h₂.aSeries * h₁.aSeries(h₂⁻¹)`. -/
@[simp]
theorem aSeries_mul (h₂ h₁ : FormalCoordinate R) :
    (h₂ * h₁).aSeries = h₂.aSeries * h₁.aSeries.subst h₂⁻¹.toPowerSeries := by
  have hprod : ((h₂ * h₁)⁻¹.divXUnit : R⟦X⟧) * (h₂.aSeries * h₁.aSeries.subst h₂⁻¹.toPowerSeries) =
      1 := by
    rw [mul_inv_rev, divXUnit_mul]
    calc
      (h₂⁻¹.divXUnit : R⟦X⟧) * (h₁⁻¹.divXUnit : R⟦X⟧).subst h₂⁻¹.toPowerSeries *
          (h₂.aSeries * h₁.aSeries.subst h₂⁻¹.toPowerSeries)
          = ((h₂⁻¹.divXUnit : R⟦X⟧) * h₂.aSeries) *
              (((h₁⁻¹.divXUnit : R⟦X⟧) * h₁.aSeries).subst h₂⁻¹.toPowerSeries) := by
                rw [subst_mul h₂⁻¹.hasSubst]; ring
      _ = 1 * (1 : R⟦X⟧).subst h₂⁻¹.toPowerSeries := by
            rw [aSeries_def, aSeries_def, ← Units.val_mul, mul_inv_cancel,
              ← Units.val_mul, mul_inv_cancel, Units.val_one]
      _ = 1 := by simp
  have hcancel := congrArg ((h₂ * h₁).aSeries * ·) hprod
  rw [mul_one, ← mul_assoc, aSeries_def (h₂ * h₁), ← Units.val_mul, inv_mul_cancel,
    Units.val_one, one_mul] at hcancel
  exact hcancel.symm

/-- `A_{h⁻¹}(X) * A_h(h(X)) = 1`. -/
theorem aSeries_inv_mul_aSeries_subst (h : FormalCoordinate R) :
    h⁻¹.aSeries * h.aSeries.subst h.toPowerSeries = 1 := by
  have hmul := aSeries_mul h⁻¹ h
  rw [inv_mul_cancel, inv_inv, aSeries_one] at hmul
  exact hmul.symm

/-- Uniqueness of the $A$-series from the functional equation `X * A(h(X)) = h(X)`. -/
theorem aSeries_unique_of_subst {h : FormalCoordinate R} {A : R⟦X⟧}
    (hA : X * A.subst h.toPowerSeries = h.toPowerSeries) : A = h.aSeries := by
  have heq : A.subst h.toPowerSeries = h.aSeries.subst h.toPowerSeries :=
    X_mul_cancel (hA.trans (X_mul_aSeries_subst h).symm)
  have hsub := congrArg (PowerSeries.subst h⁻¹.toPowerSeries) heq
  rw [subst_subst h h⁻¹ A, subst_subst h h⁻¹ h.aSeries, mul_inv_cancel, toPowerSeries_one,
    X_subst, X_subst] at hsub
  exact hsub

/-- Bijection between power series with unit constant coefficient and formal coordinates over `R`,
associating to `A` the unique coordinate `h` with `h.aSeries = A`. -/
noncomputable def ofASeriesEquiv :
    {A : R⟦X⟧ // IsUnit (constantCoeff A)} ≃ FormalCoordinate R where
  toFun A :=
    let u := (isUnit_iff_constantCoeff.mpr A.property).unit
    { toPowerSeries := X * ((u⁻¹ : R⟦X⟧ˣ) : R⟦X⟧)
      constantCoeff_toPowerSeries := by simp
      isUnit_coeff_one := by
        rw [coeff_succ_X_mul 0, coeff_zero_eq_constantCoeff_apply]
        exact isUnit_constantCoeff _ (u⁻¹).isUnit }⁻¹
  invFun h := ⟨h.aSeries, isUnit_constantCoeff_aSeries h⟩
  left_inv A := Subtype.ext <| by
    dsimp only
    let u := (isUnit_iff_constantCoeff.mpr A.property).unit
    let k : FormalCoordinate R :=
      { toPowerSeries := X * ((u⁻¹ : R⟦X⟧ˣ) : R⟦X⟧)
        constantCoeff_toPowerSeries := by simp
        isUnit_coeff_one := by
          rw [coeff_succ_X_mul 0, coeff_zero_eq_constantCoeff_apply]
          exact isUnit_constantCoeff _ (u⁻¹).isUnit }
    have hk : k.divXUnit = u⁻¹ := by
      apply Units.ext
      refine (eq_divXUnit_of_X_mul_eq ?_).symm
      rfl
    rw [aSeries_def, inv_inv, hk, inv_inv]
    exact IsUnit.unit_spec _
  right_inv h := by
    dsimp only
    rw [inv_eq_iff_eq_inv]
    ext1
    have hu : (isUnit_iff_constantCoeff.mpr (isUnit_constantCoeff_aSeries h)).unit =
        h⁻¹.divXUnit⁻¹ := Units.ext ((IsUnit.unit_spec _).trans (aSeries_def h))
    change X * (((isUnit_iff_constantCoeff.mpr (isUnit_constantCoeff_aSeries h)).unit⁻¹ :
      R⟦X⟧ˣ) : R⟦X⟧) = h⁻¹.toPowerSeries
    rw [hu, inv_inv, X_mul_divXUnit]

@[simp]
theorem aSeries_ofASeriesEquiv (A : {A : R⟦X⟧ // IsUnit (constantCoeff A)}) :
    (ofASeriesEquiv A).aSeries = A.val :=
  congrArg Subtype.val (ofASeriesEquiv.left_inv A)

@[simp]
theorem ofASeriesEquiv_symm_apply (h : FormalCoordinate R) :
    (ofASeriesEquiv.symm h : R⟦X⟧) = h.aSeries :=
  rfl

end TauCeti.FormalCoordinate

namespace RiordanArray

variable {R : Type*} [CommRing R]

/-! ### The $A$-Sequence Recurrence -/

/-- **$A$-sequence recurrence** for a proper Riordan array `D`: for all `n, k : ℕ`,
`D.entry (n + 1) (k + 1) = ∑ j ∈ Finset.range (n + 1 - k), coeff j D.h.aSeries * D.entry n (k + j)`.
-/
theorem aSeq_recurrence (D : RiordanArray R) (n k : ℕ) :
    D.entry (n + 1) (k + 1) =
      ∑ j ∈ Finset.range (n + 1 - k), coeff j D.h.aSeries * D.entry n (k + j) := by
  have hser : D.d * D.h.toPowerSeries ^ (k + 1) =
      X * (D.d * (X ^ k * D.h.aSeries).subst D.h.toPowerSeries) := by
    rw [pow_succ, ← mul_assoc]
    conv_lhs =>
      rhs
      rw [← D.h.X_mul_aSeries_subst]
    rw [subst_mul D.h.hasSubst, subst_pow D.h.hasSubst, subst_X D.h.hasSubst]
    ring
  rw [entry_def, hser, coeff_succ_X_mul, ← ftra_coeff]
  simp_rw [coeff_X_pow_mul']
  by_cases hkn : k ≤ n + 1
  · have hsplit : n + 1 = k + (n + 1 - k) := (Nat.add_sub_cancel' hkn).symm
    conv_lhs => rw [hsplit, Finset.sum_range_add]
    have hzero : ∑ x ∈ Finset.range k,
        D.entry n x * (if k ≤ x then coeff (x - k) D.h.aSeries else 0) = 0 :=
      Finset.sum_eq_zero fun x hx ↦ by
        rw [ite_eq_right (not_le.mpr (Finset.mem_range.mp hx)), mul_zero]
    rw [hzero, zero_add]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [ite_eq_left (Nat.le_add_right k j), Nat.add_sub_cancel_left, mul_comm]
  · have hsub : n + 1 - k = 0 := Nat.sub_eq_zero_of_le (le_of_not_ge hkn)
    rw [hsub, Finset.range_zero, Finset.sum_empty]
    refine Finset.sum_eq_zero fun x hx ↦ ?_
    rw [ite_eq_right (not_le.mpr ((Finset.mem_range.mp hx).trans (lt_of_not_ge hkn))), mul_zero]

/-- Uniqueness of the $A$-series from the $A$-sequence recurrence. -/
theorem aSeries_unique_of_recurrence {D : RiordanArray R} {A : R⟦X⟧}
    (hA : ∀ n k, D.entry (n + 1) (k + 1) =
      ∑ j ∈ Finset.range (n + 1 - k), coeff j A * D.entry n (k + j)) :
    A = D.h.aSeries := by
  have hd : D.d * A.subst D.h.toPowerSeries = D.d * D.h.aSeries.subst D.h.toPowerSeries := by
    ext n
    have hrec := hA n 0
    have ha := D.aSeq_recurrence n 0
    simp only [Nat.sub_zero, zero_add] at hrec ha
    rw [← ftra_coeff, ← ftra_coeff]
    calc
      ∑ k ∈ Finset.range (n + 1), D.entry n k * coeff k A
          = ∑ k ∈ Finset.range (n + 1), coeff k A * D.entry n k :=
            Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
      _ = D.entry (n + 1) 1 := hrec.symm
      _ = ∑ k ∈ Finset.range (n + 1), coeff k D.h.aSeries * D.entry n k := ha
      _ = ∑ k ∈ Finset.range (n + 1), D.entry n k * coeff k D.h.aSeries :=
            Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
  have hsubst : A.subst D.h.toPowerSeries = D.h.aSeries.subst D.h.toPowerSeries := by
    have hmul := congrArg (((D.dUnit⁻¹ : R⟦X⟧ˣ) : R⟦X⟧) * ·) hd
    simpa only [← mul_assoc, ← val_dUnit D, Units.inv_mul, Units.val_one, one_mul] using hmul
  have hinv := congrArg (PowerSeries.subst D.h⁻¹.toPowerSeries) hsubst
  rw [TauCeti.FormalCoordinate.subst_subst D.h D.h⁻¹ A,
    TauCeti.FormalCoordinate.subst_subst D.h D.h⁻¹ D.h.aSeries, mul_inv_cancel,
    TauCeti.FormalCoordinate.toPowerSeries_one, X_subst, X_subst] at hinv
  exact hinv

/-! ### The $Z$-Series and Characterization of Riordan Arrays -/

/-- The **$Z$-series** of a proper Riordan array `D`, characterizing the zeroth column via
`X * D.d * D.zSeries(D.h) = D.d - C (constantCoeff D.d)`. -/
noncomputable def zSeries (D : RiordanArray R) : R⟦X⟧ :=
  ((PowerSeries.mk fun n ↦ coeff (n + 1) D.d) * ((D.dUnit⁻¹ : R⟦X⟧ˣ) : R⟦X⟧)).subst
    D.h⁻¹.toPowerSeries

/-- Unfolding identity for `RiordanArray.zSeries`. -/
theorem zSeries_def (D : RiordanArray R) :
    D.zSeries =
      ((PowerSeries.mk fun n ↦ coeff (n + 1) D.d) * ((D.dUnit⁻¹ : R⟦X⟧ˣ) : R⟦X⟧)).subst
        D.h⁻¹.toPowerSeries :=
  rfl

/-- Functional equation of the $Z$-series:
`X * D.d * D.zSeries.subst D.h.toPowerSeries = D.d - C (constantCoeff D.d)`. -/
theorem X_mul_d_mul_zSeries_subst (D : RiordanArray R) :
    X * D.d * D.zSeries.subst D.h.toPowerSeries = D.d - C (constantCoeff D.d) := by
  have hz : D.zSeries.subst D.h.toPowerSeries =
      (PowerSeries.mk fun n ↦ coeff (n + 1) D.d) * ((D.dUnit⁻¹ : R⟦X⟧ˣ) : R⟦X⟧) := by
    rw [zSeries_def, TauCeti.FormalCoordinate.subst_subst D.h⁻¹ D.h, inv_mul_cancel,
      TauCeti.FormalCoordinate.toPowerSeries_one, X_subst]
  rw [hz]
  calc
    X * D.d * ((PowerSeries.mk fun n ↦ coeff (n + 1) D.d) * ((D.dUnit⁻¹ : R⟦X⟧ˣ) : R⟦X⟧))
        = (X * PowerSeries.mk fun n ↦ coeff (n + 1) D.d) *
            (D.d * ((D.dUnit⁻¹ : R⟦X⟧ˣ) : R⟦X⟧)) := by ring
    _ = (D.d - C (constantCoeff D.d)) * 1 := by
          rw [← sub_const_eq_X_mul_shift, ← val_dUnit D, ← Units.val_mul, mul_inv_cancel,
            Units.val_one]
    _ = D.d - C (constantCoeff D.d) := mul_one _

/-- Clearing equation `D.d * (1 - X * D.zSeries(D.h)) = C (constantCoeff D.d)`. -/
theorem d_mul_one_sub_X_mul_zSeries_subst (D : RiordanArray R) :
    D.d * (1 - X * D.zSeries.subst D.h.toPowerSeries) = C (constantCoeff D.d) := by
  have h := D.X_mul_d_mul_zSeries_subst
  linear_combination -h

/-- Closed form of `D.d` in terms of `D.zSeries` and `D.h`:
`D.d = C (constantCoeff D.d) * invOfUnit (1 - X * D.zSeries(D.h)) 1`. -/
theorem d_eq_C_mul_inv_one_sub_X_mul_zSeries (D : RiordanArray R) :
    D.d = C (constantCoeff D.d) * invOfUnit (1 - X * D.zSeries.subst D.h.toPowerSeries) 1 := by
  have hconst : constantCoeff (1 - X * D.zSeries.subst D.h.toPowerSeries) = ((1 : Rˣ) : R) := by
    simp
  have hinv : (1 - X * D.zSeries.subst D.h.toPowerSeries) *
      invOfUnit (1 - X * D.zSeries.subst D.h.toPowerSeries) 1 = 1 :=
    mul_invOfUnit _ 1 hconst
  calc
    D.d = D.d * ((1 - X * D.zSeries.subst D.h.toPowerSeries) *
            invOfUnit (1 - X * D.zSeries.subst D.h.toPowerSeries) 1) := by
          rw [hinv, mul_one]
    _ = (D.d * (1 - X * D.zSeries.subst D.h.toPowerSeries)) *
          invOfUnit (1 - X * D.zSeries.subst D.h.toPowerSeries) 1 := by ring
    _ = C (constantCoeff D.d) * invOfUnit (1 - X * D.zSeries.subst D.h.toPowerSeries) 1 := by
          rw [d_mul_one_sub_X_mul_zSeries_subst]

/-- The $Z$-series of the identity array `(1, X)` is `0`. -/
@[simp]
theorem zSeries_one : (1 : RiordanArray R).zSeries = 0 := by
  rw [zSeries_def, d_one]
  have hshift : (PowerSeries.mk fun n ↦ coeff (n + 1) (1 : R⟦X⟧)) = 0 := by
    ext n
    simp [coeff_one]
  rw [hshift, zero_mul, subst_zero]

/-- Uniqueness of the $Z$-series from the functional equation
`X * D.d * Z(D.h) = D.d - C (constantCoeff D.d)`. -/
theorem zSeries_unique_of_subst {D : RiordanArray R} {Z : R⟦X⟧}
    (hZ : X * D.d * Z.subst D.h.toPowerSeries = D.d - C (constantCoeff D.d)) :
    Z = D.zSeries := by
  have heq : X * (D.d * Z.subst D.h.toPowerSeries) =
      X * (D.d * D.zSeries.subst D.h.toPowerSeries) := by
    calc
      X * (D.d * Z.subst D.h.toPowerSeries) = X * D.d * Z.subst D.h.toPowerSeries := by ring
      _ = D.d - C (constantCoeff D.d) := hZ
      _ = X * D.d * D.zSeries.subst D.h.toPowerSeries := D.X_mul_d_mul_zSeries_subst.symm
      _ = X * (D.d * D.zSeries.subst D.h.toPowerSeries) := by ring
  have hd : D.d * Z.subst D.h.toPowerSeries = D.d * D.zSeries.subst D.h.toPowerSeries :=
    X_mul_cancel heq
  have hsubst : Z.subst D.h.toPowerSeries = D.zSeries.subst D.h.toPowerSeries := by
    have hmul := congrArg (((D.dUnit⁻¹ : R⟦X⟧ˣ) : R⟦X⟧) * ·) hd
    simpa only [← mul_assoc, ← val_dUnit D, Units.inv_mul, Units.val_one, one_mul] using hmul
  have hinv := congrArg (PowerSeries.subst D.h⁻¹.toPowerSeries) hsubst
  rw [TauCeti.FormalCoordinate.subst_subst D.h D.h⁻¹ Z,
    TauCeti.FormalCoordinate.subst_subst D.h D.h⁻¹ D.zSeries, mul_inv_cancel,
    TauCeti.FormalCoordinate.toPowerSeries_one, X_subst, X_subst] at hinv
  exact hinv

/-- Composition law for $Z$-series under Riordan group multiplication. -/
theorem zSeries_mul (D₁ D₂ : RiordanArray R) :
    (D₁ * D₂).zSeries =
      (C (constantCoeff D₂.d) * D₁.zSeries * ((D₂.dUnit⁻¹ : R⟦X⟧ˣ) : R⟦X⟧)).subst
          D₂.h⁻¹.toPowerSeries +
        D₁.h.aSeries.subst D₂.h⁻¹.toPowerSeries * D₂.zSeries := by
  refine (zSeries_unique_of_subst ?_).symm
  have hs := (D₂.h * D₁.h).hasSubst
  have hc : PowerSeries.subst (D₂.h * D₁.h).toPowerSeries
        (((C (constantCoeff D₂.d) * D₁.zSeries * ((D₂.dUnit⁻¹ : R⟦X⟧ˣ) : R⟦X⟧)).subst
          D₂.h⁻¹.toPowerSeries : R⟦X⟧)) =
      C (constantCoeff D₂.d) * D₁.zSeries.subst D₁.h.toPowerSeries *
        ((D₂.dUnit⁻¹ : R⟦X⟧ˣ) : R⟦X⟧).subst D₁.h.toPowerSeries := by
    rw [TauCeti.FormalCoordinate.subst_subst D₂.h⁻¹ (D₂.h * D₁.h), ← mul_assoc, inv_mul_cancel,
      one_mul, subst_mul D₁.h.hasSubst, subst_mul D₁.h.hasSubst, subst_C, ← C_apply]
  have hd_term : PowerSeries.subst (D₂.h * D₁.h).toPowerSeries
        ((D₁.h.aSeries.subst D₂.h⁻¹.toPowerSeries : R⟦X⟧) * D₂.zSeries) =
      D₁.h.aSeries.subst D₁.h.toPowerSeries * D₂.zSeries.subst (D₂.h * D₁.h).toPowerSeries := by
    rw [subst_mul hs, TauCeti.FormalCoordinate.subst_subst D₂.h⁻¹ (D₂.h * D₁.h), ← mul_assoc,
      inv_mul_cancel, one_mul]
  rw [h_mul, subst_add hs, hc, hd_term, d_mul, mul_add]
  have h1 : X * (D₁.d * D₂.d.subst D₁.h.toPowerSeries) *
      (C (constantCoeff D₂.d) * D₁.zSeries.subst D₁.h.toPowerSeries *
        ((D₂.dUnit⁻¹ : R⟦X⟧ˣ) : R⟦X⟧).subst D₁.h.toPowerSeries) =
      C (constantCoeff D₂.d) * (D₁.d - C (constantCoeff D₁.d)) := by
    have hinv : D₂.d.subst D₁.h.toPowerSeries *
        ((D₂.dUnit⁻¹ : R⟦X⟧ˣ) : R⟦X⟧).subst D₁.h.toPowerSeries = 1 := by
      rw [← subst_mul D₁.h.hasSubst, ← val_dUnit D₂, Units.mul_inv]
      simp
    calc
      X * (D₁.d * D₂.d.subst D₁.h.toPowerSeries) *
          (C (constantCoeff D₂.d) * D₁.zSeries.subst D₁.h.toPowerSeries *
            ((D₂.dUnit⁻¹ : R⟦X⟧ˣ) : R⟦X⟧).subst D₁.h.toPowerSeries)
          = C (constantCoeff D₂.d) * (X * D₁.d * D₁.zSeries.subst D₁.h.toPowerSeries) *
              (D₂.d.subst D₁.h.toPowerSeries *
                ((D₂.dUnit⁻¹ : R⟦X⟧ˣ) : R⟦X⟧).subst D₁.h.toPowerSeries) := by ring
      _ = C (constantCoeff D₂.d) * (D₁.d - C (constantCoeff D₁.d)) * 1 := by
            rw [D₁.X_mul_d_mul_zSeries_subst, hinv]
      _ = C (constantCoeff D₂.d) * (D₁.d - C (constantCoeff D₁.d)) := mul_one _
  have h2 : X * (D₁.d * D₂.d.subst D₁.h.toPowerSeries) *
      (D₁.h.aSeries.subst D₁.h.toPowerSeries * D₂.zSeries.subst (D₂.h * D₁.h).toPowerSeries) =
      D₁.d * (D₂.d.subst D₁.h.toPowerSeries - C (constantCoeff D₂.d)) := by
    have h2sub := congrArg (PowerSeries.subst D₁.h.toPowerSeries) D₂.X_mul_d_mul_zSeries_subst
    rw [subst_mul D₁.h.hasSubst, subst_mul D₁.h.hasSubst, subst_X D₁.h.hasSubst,
      TauCeti.FormalCoordinate.subst_subst D₂.h D₁.h D₂.zSeries,
      subst_sub D₁.h.hasSubst, subst_C, ← C_apply] at h2sub
    calc
      X * (D₁.d * D₂.d.subst D₁.h.toPowerSeries) *
          (D₁.h.aSeries.subst D₁.h.toPowerSeries * D₂.zSeries.subst (D₂.h * D₁.h).toPowerSeries)
          = D₁.d * ((X * D₁.h.aSeries.subst D₁.h.toPowerSeries) *
              D₂.d.subst D₁.h.toPowerSeries * D₂.zSeries.subst (D₂.h * D₁.h).toPowerSeries) := by
                ring
      _ = D₁.d * (D₁.h.toPowerSeries * D₂.d.subst D₁.h.toPowerSeries *
            D₂.zSeries.subst (D₂.h * D₁.h).toPowerSeries) := by
              rw [D₁.h.X_mul_aSeries_subst]
      _ = D₁.d * (D₂.d.subst D₁.h.toPowerSeries - C (constantCoeff D₂.d)) := by rw [h2sub]
  rw [h1, h2]
  simp only [TauCeti.FormalCoordinate.constantCoeff_subst_toPowerSeries, map_mul]
  ring

/-- **$Z$-sequence recurrence** for a proper Riordan array `D`: for all `n : ℕ`,
`D.entry (n + 1) 0 = ∑ j ∈ Finset.range (n + 1), coeff j D.zSeries * D.entry n j`. -/
theorem zSeq_recurrence (D : RiordanArray R) (n : ℕ) :
    D.entry (n + 1) 0 =
      ∑ j ∈ Finset.range (n + 1), coeff j D.zSeries * D.entry n j := by
  have hd : coeff (n + 1) (D.d - C (constantCoeff D.d)) = coeff (n + 1) D.d := by
    rw [map_sub, coeff_succ_C, sub_zero]
  rw [entry_zero_col, ← hd, ← D.X_mul_d_mul_zSeries_subst, mul_assoc, coeff_succ_X_mul,
    ← ftra_coeff]
  exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _

/-- Uniqueness of the $Z$-series from the zeroth-column recurrence. -/
theorem zSeries_unique_of_recurrence {D : RiordanArray R} {Z : R⟦X⟧}
    (hZ : ∀ n, D.entry (n + 1) 0 = ∑ j ∈ Finset.range (n + 1), coeff j Z * D.entry n j) :
    Z = D.zSeries := by
  refine zSeries_unique_of_subst ?_
  ext (_ | n)
  · simp
  · have hrec := hZ n
    rw [entry_zero_col] at hrec
    rw [mul_assoc, coeff_succ_X_mul, ← ftra_coeff, map_sub, coeff_succ_C, sub_zero]
    calc
      ∑ k ∈ Finset.range (n + 1), D.entry n k * coeff k Z
          = ∑ k ∈ Finset.range (n + 1), coeff k Z * D.entry n k :=
            Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
      _ = coeff (n + 1) D.d := hrec.symm

/-- Construct a proper Riordan array from its `(0, 0)`-unit `d₀ : Rˣ`, $A$-series `A` (with unit
constant coefficient), and $Z$-series `Z`. -/
noncomputable def ofAZSequences (d₀ : Rˣ) (A : {A : R⟦X⟧ // IsUnit (constantCoeff A)})
    (Z : R⟦X⟧) : RiordanArray R :=
  let h := TauCeti.FormalCoordinate.ofASeriesEquiv A
  let d := C (d₀ : R) * invOfUnit (1 - X * Z.subst h.toPowerSeries) 1
  { d := d
    isUnit_constantCoeff_d := by
      simp only [d, map_mul, constantCoeff_C, constantCoeff_invOfUnit, inv_one, Units.val_one,
        mul_one]
      exact d₀.isUnit
    h := h }

@[simp]
theorem d_ofAZSequences (d₀ : Rˣ) (A : {A : R⟦X⟧ // IsUnit (constantCoeff A)}) (Z : R⟦X⟧) :
    (ofAZSequences d₀ A Z).d =
      C (d₀ : R) *
        invOfUnit (1 - X * Z.subst (TauCeti.FormalCoordinate.ofASeriesEquiv A).toPowerSeries) 1 :=
  rfl

@[simp]
theorem h_ofAZSequences (d₀ : Rˣ) (A : {A : R⟦X⟧ // IsUnit (constantCoeff A)}) (Z : R⟦X⟧) :
    (ofAZSequences d₀ A Z).h = TauCeti.FormalCoordinate.ofASeriesEquiv A :=
  rfl

theorem constantCoeff_d_ofAZSequences (d₀ : Rˣ)
    (A : {A : R⟦X⟧ // IsUnit (constantCoeff A)}) (Z : R⟦X⟧) :
    constantCoeff (ofAZSequences d₀ A Z).d = (d₀ : R) := by
  simp [d_ofAZSequences]

theorem aSeries_ofAZSequences (d₀ : Rˣ) (A : {A : R⟦X⟧ // IsUnit (constantCoeff A)})
    (Z : R⟦X⟧) : (ofAZSequences d₀ A Z).h.aSeries = A.val :=
  TauCeti.FormalCoordinate.aSeries_ofASeriesEquiv A

@[simp]
theorem zSeries_ofAZSequences (d₀ : Rˣ) (A : {A : R⟦X⟧ // IsUnit (constantCoeff A)})
    (Z : R⟦X⟧) : (ofAZSequences d₀ A Z).zSeries = Z := by
  refine (zSeries_unique_of_subst ?_).symm
  set D := ofAZSequences d₀ A Z
  have hd_mul : D.d * (1 - X * Z.subst D.h.toPowerSeries) = C (constantCoeff D.d) := by
    have hconst : constantCoeff (1 - X * Z.subst D.h.toPowerSeries) = ((1 : Rˣ) : R) := by simp
    have hinv : invOfUnit (1 - X * Z.subst D.h.toPowerSeries) 1 *
        (1 - X * Z.subst D.h.toPowerSeries) = 1 :=
      invOfUnit_mul _ 1 hconst
    calc
      D.d * (1 - X * Z.subst D.h.toPowerSeries)
          = C (d₀ : R) * (invOfUnit (1 - X * Z.subst D.h.toPowerSeries) 1 *
              (1 - X * Z.subst D.h.toPowerSeries)) := by
            dsimp only [D]
            rw [d_ofAZSequences, h_ofAZSequences]
            ring
      _ = C (constantCoeff D.d) := by
            rw [hinv, mul_one, constantCoeff_d_ofAZSequences]
  linear_combination -hd_mul

/-- **Rogers--Merlini--Sprugnoli Characterization**: any lower-triangular array `m : ℕ → ℕ → R`
with `m 0 0 = d₀` satisfying the $Z$-sequence recurrence in column `0` and the $A$-sequence
recurrence in columns `k + 1` agrees everywhere with `(ofAZSequences d₀ A Z).entry`. -/
theorem entry_eq_of_recurrence {m : ℕ → ℕ → R} (d₀ : Rˣ)
    (A : {A : R⟦X⟧ // IsUnit (constantCoeff A)}) (Z : R⟦X⟧)
    (h00 : m 0 0 = (d₀ : R))
    (hlt : ∀ n k, n < k → m n k = 0)
    (hz : ∀ n, m (n + 1) 0 = ∑ j ∈ Finset.range (n + 1), coeff j Z * m n j)
    (ha : ∀ n k, m (n + 1) (k + 1) =
      ∑ j ∈ Finset.range (n + 1 - k), coeff j A.val * m n (k + j)) :
    ∀ n k, m n k = (ofAZSequences d₀ A Z).entry n k := by
  set D := ofAZSequences d₀ A Z
  intro n
  induction n with
  | zero =>
    intro k
    cases k with
    | zero =>
      rw [h00, entry_zero_zero, constantCoeff_d_ofAZSequences]
    | succ k =>
      rw [hlt 0 (k + 1) (Nat.zero_lt_succ k), entry_eq_zero_of_lt (Nat.zero_lt_succ k)]
  | succ n ih =>
    intro k
    cases k with
    | zero =>
      rw [hz n, zSeq_recurrence, zSeries_ofAZSequences]
      refine Finset.sum_congr rfl fun j _ ↦ by rw [ih j]
    | succ k =>
      rw [ha n k, aSeq_recurrence, aSeries_ofAZSequences]
      refine Finset.sum_congr rfl fun j _ ↦ by rw [ih (k + j)]

/-! ### Explicit $A$- and $Z$-Series of Pascal's Array -/

/-- The $A$-series of Pascal's array is `1 + X`, reflecting
`C(n + 1, k + 1) = C(n, k) + C(n, k + 1)`. -/
theorem aSeries_pascalArray : pascalArray.h.aSeries = 1 + X := by
  refine (TauCeti.FormalCoordinate.aSeries_unique_of_subst ?_).symm
  have h1 : (invOneSubPow ℤ 1 : ℤ⟦X⟧) * (1 - X) = 1 := by
    simpa only [invOneSubPow_inv_eq_one_sub_pow, pow_one] using (invOneSubPow ℤ 1).val_inv
  have hs : HasSubst (X * (invOneSubPow ℤ 1 : ℤ⟦X⟧)) := pascalArray.h.hasSubst
  rw [toPowerSeries_h_pascalArray, subst_add hs, subst_one, subst_X hs]
  calc
    X * (1 + X * (invOneSubPow ℤ 1 : ℤ⟦X⟧))
        = X * ((invOneSubPow ℤ 1 : ℤ⟦X⟧) * (1 - X) + X * (invOneSubPow ℤ 1 : ℤ⟦X⟧)) := by
            rw [h1]
    _ = X * (invOneSubPow ℤ 1 : ℤ⟦X⟧) * ((1 - X) + X) := by ring
    _ = X * (invOneSubPow ℤ 1 : ℤ⟦X⟧) := by rw [sub_add_cancel, mul_one]

/-- The $Z$-series of Pascal's array is `1`, reflecting `C(n + 1, 0) = C(n, 0)`. -/
theorem zSeries_pascalArray : pascalArray.zSeries = 1 := by
  refine (zSeries_unique_of_recurrence fun n ↦ ?_).symm
  rw [Finset.sum_eq_single 0]
  · simp only [entry_pascalArray, coeff_one]
    norm_num
  · intro j _ hj
    simp [coeff_one, hj]
  · intro h0
    simp at h0

end RiordanArray
