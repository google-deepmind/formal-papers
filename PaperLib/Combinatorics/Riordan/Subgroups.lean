module

public import PaperLib.Combinatorics.Riordan.Basic
public import PaperLib.RingTheory.PowerSeries.OddQuotient
public import Mathlib.GroupTheory.SemidirectProduct

import TauCeti.RingTheory.PowerSeries.Substitution

/-!
# Classical Subgroups and Semidirect Decomposition of the Riordan Group

This module develops the six classical subgroups of the Riordan group `Combinatorics.RiordanArray R`
over an arbitrary commutative ring `R`, together with the internal and external semidirect product
decomposition `RiordanArray R ≃* Appell ⋊ Lagrange`, division-free subgroup closure proofs via the
power-series chain rule and parity calculus, and explicit non-vacuity and separation witnesses over
`ℤ`.

## Main declarations

- **Power-series parity and derivative helpers**: `PowerSeries.IsOdd.pow_of_even`,
  `PowerSeries.IsOdd.pow_of_odd`, `PowerSeries.IsEven.subst_isOdd`,
  `PowerSeries.IsOdd.subst_isOdd`, `PowerSeries.IsOdd.substInvOfIsUnit`,
  `PowerSeries.IsEven.invOfUnit`, `Combinatorics.derivative_invOneSubX`,
  `Combinatorics.derivative_X_mul_invOneSubX`.
- **Appell and Lagrange subgroups**: `Combinatorics.RiordanArray.appellSubgroup`,
  `Combinatorics.RiordanArray.appellSubgroup_normal`, `Combinatorics.RiordanArray.appellOf`,
  `Combinatorics.RiordanArray.appellOf_mul`, `Combinatorics.RiordanArray.appellEquiv`,
  `Combinatorics.RiordanArray.lagrangeSubgroup`, `Combinatorics.RiordanArray.lagrangeOf`,
  `Combinatorics.RiordanArray.lagrangeOf_mul`.
- **Semidirect product decomposition**: `Combinatorics.RiordanArray.appellPart`,
  `Combinatorics.RiordanArray.lagrangePart`, `Combinatorics.RiordanArray.lagrangePartHom`,
  `Combinatorics.RiordanArray.eq_appellPart_mul_lagrangePart`,
  `Combinatorics.RiordanArray.appellSubgroup_inf_lagrangeSubgroup`,
  `Combinatorics.RiordanArray.appellSubgroup_sup_lagrangeSubgroup`,
  `Combinatorics.RiordanArray.appellSubgroup_isComplement'`,
  `Combinatorics.RiordanArray.lagrangeConjAct`, `Combinatorics.RiordanArray.lagrangeConjAct_g`,
  `Combinatorics.RiordanArray.appellSemidirectEquiv`,
  `Combinatorics.RiordanArray.quotientAppellMulEquiv`.
- **$k$-Bell, hitting-time, derivative, and checkerboard subgroups**:
  `Combinatorics.RiordanArray.kBellSubgroup`, `Combinatorics.RiordanArray.kBellOf`,
  `Combinatorics.RiordanArray.kBellSubgroup_zero`, `Combinatorics.RiordanArray.bellSubgroup`,
  `Combinatorics.RiordanArray.hittingTimeSubgroup`,
  `Combinatorics.RiordanArray.derivativeSubgroup`, `Combinatorics.RiordanArray.derivativeOf`,
  `Combinatorics.RiordanArray.checkerboardSubgroup`,
  `Combinatorics.RiordanArray.checkerboardOf`.
- **Canonical memberships and `ℤ`-witnesses**: `Combinatorics.RiordanArray.pascal_mem_bellSubgroup`,
  `Combinatorics.RiordanArray.fussCatalan_mem_bellSubgroup`,
  `Combinatorics.RiordanArray.pascal_mem_hittingTimeSubgroup`,
  `Combinatorics.RiordanArray.mk_invOneSubX_sq_mem_derivativeSubgroup`,
  `Combinatorics.RiordanArray.not_normal_lagrangeSubgroup_int`, and separation theorems over `ℤ`.

## References

* Tian-Xiao He, *The Vertical Recursive Relation of Riordan Arrays and Their Matrix
  Representation*, arXiv:2206.12898 (2022) (source licensed under CC BY 4.0).
-/

@[expose] public section

/-! ### 1. Power Series Parity Substitution, Inversion, and Geometric Derivatives -/

namespace PowerSeries

section SemiringParity

variable {R : Type*} [Semiring R]

/-- An even power `f ^ n` of an odd formal power series over a semiring is even. -/
theorem IsOdd.pow_of_even {f : R⟦X⟧} (hf : f.IsOdd) {n : ℕ} (hn : Even n) : (f ^ n).IsEven := by
  rcases hn with ⟨m, rfl⟩
  rw [← two_mul, pow_mul, sq]
  exact (hf.mul hf).pow m

/-- An odd power `f ^ n` of an odd formal power series over a semiring is odd. -/
theorem IsOdd.pow_of_odd {f : R⟦X⟧} (hf : f.IsOdd) {n : ℕ} (hn : Odd n) : (f ^ n).IsOdd := by
  rcases hn with ⟨m, rfl⟩
  rw [pow_add, pow_one]
  exact (hf.pow_of_even (even_two_mul m)).mul_isOdd hf

end SemiringParity

section CommRingParity

variable {R : Type*} [CommRing R]

/-- Substituting an odd formal power series into an even formal power series yields an even
formal power series. -/
theorem IsEven.subst_isOdd {e f : R⟦X⟧} (he : e.IsEven) (hf : f.IsOdd) :
    PowerSeries.IsEven (e.subst f) := by
  rw [isEven_iff]
  intro n hn
  rw [coeff_subst_eq_sum_range e hf.constantCoeff_eq_zero n]
  refine Finset.sum_eq_zero fun k _ ↦ ?_
  rcases Nat.even_or_odd k with hk | hk
  · rw [isEven_iff.mp (hf.pow_of_even hk) n hn, smul_zero]
  · rw [isEven_iff.mp he k hk, zero_smul]

/-- Substituting an odd formal power series into an odd formal power series yields an odd formal
power series. -/
theorem IsOdd.subst_isOdd {g f : R⟦X⟧} (hg : g.IsOdd) (hf : f.IsOdd) :
    PowerSeries.IsOdd (g.subst f) := by
  rw [isOdd_iff]
  intro n hn
  rw [coeff_subst_eq_sum_range g hf.constantCoeff_eq_zero n]
  refine Finset.sum_eq_zero fun k _ ↦ ?_
  rcases Nat.even_or_odd k with hk | hk
  · rw [isOdd_iff.mp hg k hk, zero_smul]
  · rw [isOdd_iff.mp (hf.pow_of_odd hk) n hn, smul_zero]

private lemma X_pow_succ_dvd_pow_sub_pow {a b : R⟦X⟧} (ha : constantCoeff a = 0)
    (hb : constantCoeff b = 0) {n : ℕ} (hab : X ^ n ∣ a - b) :
    ∀ {k : ℕ}, 2 ≤ k → X ^ (n + 1) ∣ a ^ k - b ^ k := by
  have haX : X ∣ a := X_dvd_iff.mpr ha
  have hbX : X ∣ b := X_dvd_iff.mpr hb
  have hAux : ∀ m : ℕ, X ^ n ∣ a ^ m - b ^ m := fun m ↦ hab.trans (sub_dvd_pow_sub_pow a b m)
  intro k hk
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 2 := ⟨k - 2, by omega⟩
  cases m with
  | zero =>
    rw [zero_add, pow_two, pow_two, show a * a - b * b = (a - b) * a + b * (a - b) by ring,
      pow_succ]
    exact dvd_add (mul_dvd_mul hab haX)
      ((mul_dvd_mul hab hbX).trans (dvd_of_eq (mul_comm _ _)))
  | succ m =>
    rw [show a ^ (m + 1 + 2) - b ^ (m + 1 + 2) =
        (a - b) * a ^ (m + 2) + b * (a ^ (m + 2) - b ^ (m + 2)) by ring, pow_succ]
    exact dvd_add (mul_dvd_mul hab (haX.trans (dvd_pow_self a (by omega))))
      ((mul_dvd_mul (hAux (m + 2)) hbX).trans (dvd_of_eq (mul_comm _ _)))

/-- The compositional inverse `f.substInvOfIsUnit hf1` of an odd formal power series `f` is odd. -/
theorem IsOdd.substInvOfIsUnit {f : R⟦X⟧} (hf : f.IsOdd) (hf1 : IsUnit (coeff 1 f)) :
    (f.substInvOfIsUnit hf1).IsOdd := by
  set q := f.substInvOfIsUnit hf1
  have hq0 : constantCoeff q = 0 := constantCoeff_substInvOfIsUnit f hf1
  have hfq : f.subst q = X := subst_substInvOfIsUnit_right f hf.constantCoeff_eq_zero hf1
  refine isOdd_iff.mpr fun n ↦ ?_
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro hn
    rcases eq_or_ne n 0 with rfl | hn0
    · rw [coeff_zero_eq_constantCoeff_apply]; exact hq0
    · have hn1 : n ≠ 1 := fun h ↦ by simp [h] at hn
      let qLt : R⟦X⟧ := (trunc n q : Polynomial R)
      have hqLt0 : constantCoeff qLt = 0 := by
        rw [← coeff_zero_eq_constantCoeff_apply, Polynomial.coeff_coe, coeff_trunc,
          ite_eq_left (Nat.pos_of_ne_zero hn0), coeff_zero_eq_constantCoeff_apply]
        exact hq0
      have hqLtOdd : qLt.IsOdd := isOdd_iff.mpr fun m hm ↦ by
        rw [Polynomial.coeff_coe, coeff_trunc]
        split_ifs with hm_lt
        · exact ih m hm_lt hm
        · rfl
      have hdvd : X ^ n ∣ q - qLt := X_pow_dvd_iff.mpr fun m hm ↦ by
        rw [map_sub, Polynomial.coeff_coe, coeff_trunc, ite_eq_left hm, sub_self]
      have hcoeff : coeff n (f.subst q) = coeff 1 f * coeff n q := by
        rw [coeff_subst_eq_sum_range f hq0 n, Finset.sum_eq_single 1]
        · simp
        · intro k _ hk1
          rcases Nat.even_or_odd k with hkE | hkO
          · rw [isOdd_iff.mp hf k hkE, zero_smul]
          · have hk2 : 2 ≤ k := by
              rcases eq_or_ne k 0 with rfl | _
              · simp at hkO
              · omega
            have hzero := X_pow_dvd_iff.mp
              (X_pow_succ_dvd_pow_sub_pow hq0 hqLt0 hdvd hk2) n (Nat.lt_succ_self n)
            rw [map_sub, sub_eq_zero] at hzero
            rw [hzero, isOdd_iff.mp (hqLtOdd.pow_of_odd hkO) n hn, smul_zero]
        · intro h1; exact False.elim (h1 (Finset.mem_range.mpr (by omega)))
      have hX : coeff n (f.subst q) = 0 := by
        rw [hfq, coeff_X, ite_eq_right]; exact fun h ↦ absurd h hn1
      rw [hX] at hcoeff
      exact hf1.mul_right_eq_zero.mp hcoeff.symm

/-- The power-series inverse `invOfUnit e u` of an even formal power series `e` with
`constantCoeff e = u` is even. -/
theorem IsEven.invOfUnit {e : R⟦X⟧} (he : e.IsEven) (u : Rˣ)
    (hu : constantCoeff e = (u : R)) : (PowerSeries.invOfUnit e u).IsEven := by
  have h1 : (e * PowerSeries.invOfUnit e u).oddPart = 0 := by
    rw [mul_invOfUnit e u hu, oddPart_one]
  rw [oddPart_mul_of_isEven_left he] at h1
  have hodd : (PowerSeries.invOfUnit e u).oddPart = 0 := calc
    (PowerSeries.invOfUnit e u).oddPart
        = (PowerSeries.invOfUnit e u * e) * (PowerSeries.invOfUnit e u).oddPart := by
          rw [invOfUnit_mul e u hu, one_mul]
    _ = PowerSeries.invOfUnit e u * (e * (PowerSeries.invOfUnit e u).oddPart) := mul_assoc _ _ _
    _ = 0 := by rw [h1, mul_zero]
  exact isEven_iff_oddPart_eq_zero.mpr hodd

end CommRingParity

end PowerSeries

/-! ### 2. Derivative Identities for the Geometric Series -/

namespace Combinatorics

open scoped PowerSeries

section GeometricDerivatives

variable (R : Type*) [CommRing R]

/-- The formal derivative of `(1 - X)⁻¹` is `(1 - X)⁻²`. -/
theorem derivative_invOneSubX :
    PowerSeries.derivative (invOneSubX R) = invOneSubX R ^ 2 := by
  have h0 : PowerSeries.derivative ((1 - PowerSeries.X) * invOneSubX R) = 0 := by
    rw [one_sub_X_mul_invOneSubX, PowerSeries.derivative_one]
  rw [Derivation.leibniz, map_sub, PowerSeries.derivative_one, PowerSeries.derivative_X,
    zero_sub, smul_eq_mul, smul_eq_mul] at h0
  have h1 : (1 - PowerSeries.X) * PowerSeries.derivative (invOneSubX R) = invOneSubX R := by
    linear_combination h0
  calc
    PowerSeries.derivative (invOneSubX R)
        = (invOneSubX R * (1 - PowerSeries.X)) * PowerSeries.derivative (invOneSubX R) := by
          rw [invOneSubX_mul_one_sub_X, one_mul]
    _ = invOneSubX R * ((1 - PowerSeries.X) * PowerSeries.derivative (invOneSubX R)) :=
        mul_assoc _ _ _
    _ = invOneSubX R ^ 2 := by rw [h1, sq]

/-- The formal derivative of `X / (1 - X)` is `1 / (1 - X)²`. -/
theorem derivative_X_mul_invOneSubX :
    PowerSeries.derivative (PowerSeries.X * invOneSubX R) = invOneSubX R ^ 2 := by
  rw [Derivation.leibniz, PowerSeries.derivative_X, derivative_invOneSubX,
    smul_eq_mul, smul_eq_mul, mul_one]
  have hinv : invOneSubX R = (1 - PowerSeries.X) * invOneSubX R ^ 2 := by
    calc invOneSubX R = ((1 - PowerSeries.X) * invOneSubX R) * invOneSubX R := by
          rw [one_sub_X_mul_invOneSubX, one_mul]
      _ = (1 - PowerSeries.X) * invOneSubX R ^ 2 := by rw [mul_assoc, ← sq]
  nth_rw 2 [hinv]
  ring

end GeometricDerivatives

end Combinatorics

/-! ### 3. The Six Classical Subgroups and Semidirect Decomposition -/

namespace Combinatorics.RiordanArray

open scoped PowerSeries

/-! #### 3.1 Appell Subgroup -/

section Appell

variable (R : Type*) [CommRing R]

/-- The Appell subgroup of `Combinatorics.RiordanArray R`, consisting of all proper Riordan arrays
`(g, X)` with multiplier series `f = X`. -/
noncomputable def appellSubgroup : Subgroup (RiordanArray R) where
  carrier := {D | D.f = PowerSeries.X}
  one_mem' := one_f
  mul_mem' {D₁ D₂} h₁ h₂ := by
    change (D₁ * D₂).f = PowerSeries.X
    rw [mul_f, h₂, PowerSeries.subst_X D₁.hasSubst_f, h₁]
  inv_mem' {D} h := by
    change (D⁻¹).f = PowerSeries.X
    have hsub := PowerSeries.subst_substInvOfIsUnit_right D.f D.constantCoeff_f
      D.isUnit_coeff_one_f
    rwa [← inv_f, h, PowerSeries.subst_X (D⁻¹).hasSubst_f] at hsub

/-- Definitional carrier formula for `Combinatorics.RiordanArray.appellSubgroup`. -/
theorem appellSubgroup_def :
    (appellSubgroup R : Set (RiordanArray R)) = {D | D.f = PowerSeries.X} := rfl

variable {R} in
/-- Membership characterization for `Combinatorics.RiordanArray.appellSubgroup`. -/
@[simp, grind =]
theorem mem_appellSubgroup {D : RiordanArray R} : D ∈ appellSubgroup R ↔ D.f = PowerSeries.X :=
  Iff.rfl

/-- The Appell subgroup `Combinatorics.RiordanArray.appellSubgroup R` is normal in
`Combinatorics.RiordanArray R`. -/
@[instance]
theorem appellSubgroup_normal : (appellSubgroup R).Normal where
  conj_mem D hD G := by
    rw [mem_appellSubgroup] at hD ⊢
    rw [mul_f, inv_f, mul_f, hD, PowerSeries.subst_X G.hasSubst_f,
      PowerSeries.subst_substInvOfIsUnit_left G.f G.constantCoeff_f G.isUnit_coeff_one_f]

variable {R}

/-- Construct an Appell Riordan array `(g, X)` from any `g ∈ R⟦X⟧` with unit constant
coefficient. -/
noncomputable def appellOf (g : R⟦X⟧) (hg : IsUnit (PowerSeries.constantCoeff g)) :
    RiordanArray R where
  g := g
  f := PowerSeries.X
  isUnit_constantCoeff_g := hg
  constantCoeff_f := PowerSeries.constantCoeff_X
  isUnit_coeff_one_f := by simp

/-- Definitional expansion of `Combinatorics.RiordanArray.appellOf`. -/
theorem appellOf_def (g : R⟦X⟧) (hg : IsUnit (PowerSeries.constantCoeff g)) :
    appellOf g hg = ⟨g, PowerSeries.X, hg, PowerSeries.constantCoeff_X, by simp⟩ := rfl

@[simp] theorem appellOf_g (g : R⟦X⟧) (hg : IsUnit (PowerSeries.constantCoeff g)) :
    (appellOf g hg).g = g := rfl

@[simp] theorem appellOf_f (g : R⟦X⟧) (hg : IsUnit (PowerSeries.constantCoeff g)) :
    (appellOf g hg).f = PowerSeries.X := rfl

/-- Every `appellOf g hg` lies in `appellSubgroup R`. -/
theorem appellOf_mem (g : R⟦X⟧) (hg : IsUnit (PowerSeries.constantCoeff g)) :
    appellOf g hg ∈ appellSubgroup R := rfl

/-- Appell array associated with `1` is `1`. -/
@[simp] theorem appellOf_one : appellOf (1 : R⟦X⟧) isUnit_one = 1 := RiordanArray.ext rfl rfl

/-- Multiplication in the Appell subgroup multiplies column-`0` generating series:
`(g₁, X) * (g₂, X) = (g₁ * g₂, X)`. -/
theorem appellOf_mul {g₁ g₂ : R⟦X⟧} (hg₁ : IsUnit (PowerSeries.constantCoeff g₁))
    (hg₂ : IsUnit (PowerSeries.constantCoeff g₂)) :
    appellOf g₁ hg₁ * appellOf g₂ hg₂ =
      appellOf (g₁ * g₂) (by rw [map_mul]; exact hg₁.mul hg₂) :=
  RiordanArray.ext (by simp) (by simp)

/-- Inversion in the Appell subgroup inverts the column-`0` generating series. -/
theorem appellOf_inv {g : R⟦X⟧} (hg : IsUnit (PowerSeries.constantCoeff g)) :
    (appellOf g hg)⁻¹ = appellOf (PowerSeries.invOfUnit g hg.unit) (by simp) := by
  have hinv := (appellOf g hg).inv_g_mul_subst_inv
  have hmem : (appellOf g hg)⁻¹ ∈ appellSubgroup R :=
    (appellSubgroup R).inv_mem (appellOf_mem g hg)
  rw [mem_appellSubgroup] at hmem
  rw [hmem, appellOf_g, PowerSeries.X_subst] at hinv
  refine RiordanArray.ext ?_ (by simp [hmem])
  calc ((appellOf g hg)⁻¹).g
      = ((appellOf g hg)⁻¹).g * (g * PowerSeries.invOfUnit g hg.unit) := by
        rw [PowerSeries.mul_invOfUnit g hg.unit (IsUnit.unit_spec hg).symm, mul_one]
    _ = (((appellOf g hg)⁻¹).g * g) * PowerSeries.invOfUnit g hg.unit := (mul_assoc _ _ _).symm
    _ = PowerSeries.invOfUnit g hg.unit := by rw [hinv, one_mul]

/-- The Appell subgroup is commutative. -/
theorem appellSubgroup_mul_comm {D₁ D₂ : RiordanArray R}
    (h₁ : D₁ ∈ appellSubgroup R) (h₂ : D₂ ∈ appellSubgroup R) : D₁ * D₂ = D₂ * D₁ := by
  rw [mem_appellSubgroup] at h₁ h₂
  exact RiordanArray.ext (by simp [mul_g, h₁, h₂, mul_comm]) (by simp [mul_f, h₁, h₂])

variable (R) in
/-- Multiplicative group isomorphism `R⟦X⟧ˣ ≃* appellSubgroup R` sending a power-series unit
`u` to `(u, X)`. -/
noncomputable def appellEquiv : R⟦X⟧ˣ ≃* appellSubgroup R where
  toFun u := ⟨appellOf (u : R⟦X⟧) (PowerSeries.isUnit_iff_constantCoeff.mp u.isUnit), rfl⟩
  invFun A := A.val.isUnit_g.unit
  left_inv _ := Units.ext rfl
  right_inv A := Subtype.ext (RiordanArray.ext (IsUnit.unit_spec A.val.isUnit_g)
    (mem_appellSubgroup.mp A.property).symm)
  map_mul' _ _ := Subtype.ext (RiordanArray.ext (by simp) (by simp))

@[simp, grind =]
theorem appellEquiv_apply_coe (u : R⟦X⟧ˣ) :
    ((appellEquiv R u : appellSubgroup R) : RiordanArray R) =
      appellOf (u : R⟦X⟧) (PowerSeries.isUnit_iff_constantCoeff.mp u.isUnit) := rfl

@[simp]
theorem appellEquiv_symm_apply_val (A : appellSubgroup R) :
    ((appellEquiv R).symm A : R⟦X⟧) = A.val.g :=
  IsUnit.unit_spec A.val.isUnit_g

end Appell

/-! #### 3.2 Lagrange (Associated) Subgroup -/

section Lagrange

variable (R : Type*) [CommRing R]

/-- The Lagrange (associated) subgroup of `Combinatorics.RiordanArray R`, consisting of all
proper Riordan arrays `(1, f)` with column-`0` series `g = 1`. -/
noncomputable def lagrangeSubgroup : Subgroup (RiordanArray R) where
  carrier := {D | D.g = 1}
  one_mem' := one_g
  mul_mem' {D₁ D₂} h₁ h₂ := by
    change (D₁ * D₂).g = 1
    rw [mul_g, h₁, h₂, PowerSeries.subst_one, mul_one]
  inv_mem' {D} h := by
    change (D⁻¹).g = 1
    have hinv := D.inv_g_mul_subst_inv
    rwa [h, PowerSeries.subst_one, mul_one] at hinv

/-- Definitional carrier formula for `Combinatorics.RiordanArray.lagrangeSubgroup`. -/
theorem lagrangeSubgroup_def :
    (lagrangeSubgroup R : Set (RiordanArray R)) = {D | D.g = 1} := rfl

variable {R} in
/-- Membership characterization for `Combinatorics.RiordanArray.lagrangeSubgroup`. -/
@[simp, grind =]
theorem mem_lagrangeSubgroup {D : RiordanArray R} : D ∈ lagrangeSubgroup R ↔ D.g = 1 := Iff.rfl

variable {R}

/-- Construct a Lagrange Riordan array `(1, f)` from any `f ∈ R⟦X⟧` with `f(0) = 0` and unit
linear coefficient `[X¹] f`. -/
noncomputable def lagrangeOf (f : R⟦X⟧) (hf0 : PowerSeries.constantCoeff f = 0)
    (hf1 : IsUnit (PowerSeries.coeff 1 f)) : RiordanArray R where
  g := 1
  f := f
  isUnit_constantCoeff_g := by simp
  constantCoeff_f := hf0
  isUnit_coeff_one_f := hf1

/-- Definitional expansion of `Combinatorics.RiordanArray.lagrangeOf`. -/
theorem lagrangeOf_def (f : R⟦X⟧) (hf0 : PowerSeries.constantCoeff f = 0)
    (hf1 : IsUnit (PowerSeries.coeff 1 f)) :
    lagrangeOf f hf0 hf1 = ⟨1, f, by simp, hf0, hf1⟩ := rfl

@[simp] theorem lagrangeOf_g (f : R⟦X⟧) (hf0 : PowerSeries.constantCoeff f = 0)
    (hf1 : IsUnit (PowerSeries.coeff 1 f)) : (lagrangeOf f hf0 hf1).g = 1 := rfl

@[simp] theorem lagrangeOf_f (f : R⟦X⟧) (hf0 : PowerSeries.constantCoeff f = 0)
    (hf1 : IsUnit (PowerSeries.coeff 1 f)) : (lagrangeOf f hf0 hf1).f = f := rfl

/-- Every `lagrangeOf f hf0 hf1` lies in `lagrangeSubgroup R`. -/
theorem lagrangeOf_mem (f : R⟦X⟧) (hf0 : PowerSeries.constantCoeff f = 0)
    (hf1 : IsUnit (PowerSeries.coeff 1 f)) : lagrangeOf f hf0 hf1 ∈ lagrangeSubgroup R := rfl

/-- Multiplication in the Lagrange subgroup composes multiplier series in reversed order:
`(1, f₁) * (1, f₂) = (1, f₂(f₁))`. -/
theorem lagrangeOf_mul {f₁ f₂ : R⟦X⟧}
    (hf₁0 : PowerSeries.constantCoeff f₁ = 0) (hf₁1 : IsUnit (PowerSeries.coeff 1 f₁))
    (hf₂0 : PowerSeries.constantCoeff f₂ = 0) (hf₂1 : IsUnit (PowerSeries.coeff 1 f₂)) :
    lagrangeOf f₁ hf₁0 hf₁1 * lagrangeOf f₂ hf₂0 hf₂1 =
      lagrangeOf (f₂.subst f₁)
        (PowerSeries.constantCoeff_subst_eq_zero hf₁0 f₂ hf₂0)
        (by
          rw [PowerSeries.coeff_one_subst hf₁0 f₂, Algebra.algebraMap_self, RingHom.id_apply]
          exact hf₂1.mul hf₁1) :=
  RiordanArray.ext (by rw [mul_g, lagrangeOf_g, lagrangeOf_g, PowerSeries.subst_one, mul_one]; rfl)
    (by rw [mul_f, lagrangeOf_f, lagrangeOf_f]; rfl)

/-- Inversion in the Lagrange subgroup takes the compositional inverse of the multiplier series. -/
theorem lagrangeOf_inv {f : R⟦X⟧} (hf0 : PowerSeries.constantCoeff f = 0)
    (hf1 : IsUnit (PowerSeries.coeff 1 f)) :
    (lagrangeOf f hf0 hf1)⁻¹ =
      lagrangeOf (f.substInvOfIsUnit hf1)
        (PowerSeries.constantCoeff_substInvOfIsUnit f hf1)
        (by rw [PowerSeries.coeff_one_substInvOfIsUnit]; exact Units.isUnit _) := by
  have hmem : (lagrangeOf f hf0 hf1)⁻¹ ∈ lagrangeSubgroup R :=
    (lagrangeSubgroup R).inv_mem (lagrangeOf_mem f hf0 hf1)
  rw [mem_lagrangeSubgroup] at hmem
  exact RiordanArray.ext (by simp [hmem]) (by simp)

end Lagrange

/-! #### 3.3 Semidirect Product Decomposition `RiordanArray R = Appell ⋊ Lagrange` -/

section Semidirect

variable {R : Type*} [CommRing R]

/-- The Appell part `(D.g, X)` of a proper Riordan array `D = (g, f)`. -/
noncomputable def appellPart (D : RiordanArray R) : RiordanArray R :=
  appellOf D.g D.isUnit_constantCoeff_g

/-- Definitional expansion of `Combinatorics.RiordanArray.appellPart`. -/
theorem appellPart_def (D : RiordanArray R) :
    D.appellPart = appellOf D.g D.isUnit_constantCoeff_g := rfl

@[simp, grind =] theorem appellPart_g (D : RiordanArray R) : D.appellPart.g = D.g := rfl

@[simp, grind =] theorem appellPart_f (D : RiordanArray R) : D.appellPart.f = PowerSeries.X := rfl

/-- `D.appellPart` belongs to `appellSubgroup R`. -/
theorem appellPart_mem (D : RiordanArray R) : D.appellPart ∈ appellSubgroup R := rfl

/-- The Lagrange part `(1, D.f)` of a proper Riordan array `D = (g, f)`. -/
noncomputable def lagrangePart (D : RiordanArray R) : RiordanArray R :=
  lagrangeOf D.f D.constantCoeff_f D.isUnit_coeff_one_f

/-- Definitional expansion of `Combinatorics.RiordanArray.lagrangePart`. -/
theorem lagrangePart_def (D : RiordanArray R) :
    D.lagrangePart = lagrangeOf D.f D.constantCoeff_f D.isUnit_coeff_one_f := rfl

@[simp, grind =] theorem lagrangePart_g (D : RiordanArray R) : D.lagrangePart.g = 1 := rfl

@[simp, grind =] theorem lagrangePart_f (D : RiordanArray R) : D.lagrangePart.f = D.f := rfl

/-- `D.lagrangePart` belongs to `lagrangeSubgroup R`. -/
theorem lagrangePart_mem (D : RiordanArray R) : D.lagrangePart ∈ lagrangeSubgroup R := rfl

/-- The Lagrange part of `1` is `1`. -/
@[simp] theorem lagrangePart_one : (1 : RiordanArray R).lagrangePart = 1 :=
  RiordanArray.ext rfl rfl

/-- Taking the Lagrange part `D ↦ (1, D.f)` preserves multiplication. -/
@[simp] theorem lagrangePart_mul (D₁ D₂ : RiordanArray R) :
    (D₁ * D₂).lagrangePart = D₁.lagrangePart * D₂.lagrangePart :=
  RiordanArray.ext (by simp) (by simp)

/-- Canonical Appell–Lagrange factorization `(g, f) = (g, X) * (1, f)`. -/
theorem eq_appellPart_mul_lagrangePart (D : RiordanArray R) :
    D = D.appellPart * D.lagrangePart :=
  RiordanArray.ext (by simp) (by simp)

/-- Uniqueness of the Appell–Lagrange factorization: if `D = A * L` with `A ∈ appellSubgroup R`
and `L ∈ lagrangeSubgroup R`, then `A = D.appellPart` and `L = D.lagrangePart`. -/
theorem eq_appellPart_and_lagrangePart_of_mul {D A L : RiordanArray R}
    (hA : A ∈ appellSubgroup R) (hL : L ∈ lagrangeSubgroup R) (hD : D = A * L) :
    A = D.appellPart ∧ L = D.lagrangePart := by
  rw [mem_appellSubgroup] at hA
  rw [mem_lagrangeSubgroup] at hL
  subst hD
  exact ⟨RiordanArray.ext (by simp [hA, hL]) (by simp [hA]),
    RiordanArray.ext (by simp [hL]) (by simp [hA])⟩

variable (R)

/-- The canonical projection homomorphism `RiordanArray R →* lagrangeSubgroup R` sending
`(g, f)` to `(1, f)`. -/
noncomputable def lagrangePartHom : RiordanArray R →* lagrangeSubgroup R where
  toFun D := ⟨D.lagrangePart, D.lagrangePart_mem⟩
  map_one' := Subtype.ext lagrangePart_one
  map_mul' D₁ D₂ := Subtype.ext (lagrangePart_mul D₁ D₂)

/-- Definitional expansion of `Combinatorics.RiordanArray.lagrangePartHom`. -/
theorem lagrangePartHom_def (D : RiordanArray R) :
    (lagrangePartHom R D : RiordanArray R) = D.lagrangePart := rfl

@[simp, grind =]
theorem lagrangePartHom_apply_coe (D : RiordanArray R) :
    ((lagrangePartHom R D : lagrangeSubgroup R) : RiordanArray R) = D.lagrangePart := rfl

/-- The kernel of `lagrangePartHom R` is precisely the Appell subgroup `appellSubgroup R`. -/
theorem ker_lagrangePartHom : (lagrangePartHom R).ker = appellSubgroup R := by
  ext D
  simp only [MonoidHom.mem_ker, Subtype.ext_iff, lagrangePartHom_apply_coe, OneMemClass.coe_one,
    mem_appellSubgroup, RiordanArray.ext_iff, lagrangePart_g, one_g, lagrangePart_f, one_f,
    true_and]

/-- The intersection of the Appell and Lagrange subgroups is trivial. -/
theorem appellSubgroup_inf_lagrangeSubgroup : appellSubgroup R ⊓ lagrangeSubgroup R = ⊥ := by
  rw [eq_bot_iff]
  intro D hD
  rw [Subgroup.mem_inf, mem_appellSubgroup, mem_lagrangeSubgroup] at hD
  rw [Subgroup.mem_bot]
  exact RiordanArray.ext hD.2 hD.1

/-- The Appell and Lagrange subgroups generate the entire Riordan group. -/
theorem appellSubgroup_sup_lagrangeSubgroup : appellSubgroup R ⊔ lagrangeSubgroup R = ⊤ := by
  rw [eq_top_iff]
  intro D _
  rw [eq_appellPart_mul_lagrangePart D]
  exact Subgroup.mul_mem_sup D.appellPart_mem D.lagrangePart_mem

/-- `appellSubgroup R` and `lagrangeSubgroup R` are complementary subgroups of `RiordanArray R`. -/
theorem appellSubgroup_isComplement' : (appellSubgroup R).IsComplement' (lagrangeSubgroup R) := by
  rw [Subgroup.isComplement'_def, Subgroup.isComplement_iff_bijective]
  refine ⟨?_, ?_⟩
  · rintro ⟨⟨A₁, hA₁⟩, ⟨L₁, hL₁⟩⟩ ⟨⟨A₂, hA₂⟩, ⟨L₂, hL₂⟩⟩ h
    have h1 := eq_appellPart_and_lagrangePart_of_mul hA₁ hL₁ rfl
    have h2 := eq_appellPart_and_lagrangePart_of_mul hA₂ hL₂ h
    exact Prod.ext (Subtype.ext (h1.1.trans h2.1.symm)) (Subtype.ext (h1.2.trans h2.2.symm))
  · intro D
    exact ⟨⟨⟨D.appellPart, D.appellPart_mem⟩, ⟨D.lagrangePart, D.lagrangePart_mem⟩⟩,
      (eq_appellPart_mul_lagrangePart D).symm⟩

/-- Conjugation action of `lagrangeSubgroup R` on `appellSubgroup R`, sending `L = (1, f)` to
the automorphism `A ↦ L * A * L⁻¹`. -/
noncomputable def lagrangeConjAct : lagrangeSubgroup R →* MulAut (appellSubgroup R) where
  toFun L :=
    { toFun A := ⟨L.val * A.val * L.val⁻¹,
        (appellSubgroup_normal R).conj_mem A.val A.property L.val⟩
      invFun A := ⟨L.val⁻¹ * A.val * L.val,
          (appellSubgroup_normal R).conj_mem' A.val A.property L.val⟩
      left_inv A := Subtype.ext (by simp [mul_assoc])
      right_inv A := Subtype.ext (by simp [mul_assoc])
      map_mul' A₁ A₂ := Subtype.ext (by simp [mul_assoc]) }
  map_one' := MulEquiv.ext fun A ↦ Subtype.ext (by simp)
  map_mul' L₁ L₂ := MulEquiv.ext fun A ↦ Subtype.ext (by simp [mul_assoc])

/-- Definitional expansion of `Combinatorics.RiordanArray.lagrangeConjAct`. -/
theorem lagrangeConjAct_def (L : lagrangeSubgroup R) (A : appellSubgroup R) :
    ((lagrangeConjAct R L A : appellSubgroup R) : RiordanArray R) = L.val * A.val * L.val⁻¹ := rfl

@[simp, grind =]
theorem lagrangeConjAct_apply_coe (L : lagrangeSubgroup R) (A : appellSubgroup R) :
    ((lagrangeConjAct R L A : appellSubgroup R) : RiordanArray R) = L.val * A.val * L.val⁻¹ := rfl

/-- Explicit generating-series formula for the conjugation action of `lagrangeSubgroup R` on
`appellSubgroup R`: conjugating `(g, X)` by `(1, f)` yields `(g(f), X)`. -/
theorem lagrangeConjAct_g (L : lagrangeSubgroup R) (A : appellSubgroup R) :
    ((lagrangeConjAct R L A : appellSubgroup R) : RiordanArray R).g = A.val.g.subst L.val.f := by
  have hLg : L.val.g = 1 := mem_lagrangeSubgroup.mp L.property
  have hLinv_g : (L.val⁻¹).g = 1 :=
      mem_lagrangeSubgroup.mp ((lagrangeSubgroup R).inv_mem L.property)
  have hAf : A.val.f = PowerSeries.X := mem_appellSubgroup.mp A.property
  rw [lagrangeConjAct_apply_coe, mul_g, mul_g, mul_f, hLg, hLinv_g, hAf, one_mul,
    PowerSeries.subst_X L.val.hasSubst_f, PowerSeries.subst_one, mul_one]

/-- External semidirect product isomorphism
`(appellSubgroup R) ⋊[lagrangeConjAct R] (lagrangeSubgroup R) ≃* RiordanArray R` sending
`(A, L)` to `A * L`. -/
noncomputable def appellSemidirectEquiv :
    (appellSubgroup R) ⋊[lagrangeConjAct R] (lagrangeSubgroup R) ≃* RiordanArray R where
  toFun x := x.left.val * x.right.val
  invFun D := ⟨⟨D.appellPart, D.appellPart_mem⟩, ⟨D.lagrangePart, D.lagrangePart_mem⟩⟩
  left_inv x := by
    obtain ⟨h1, h2⟩ := eq_appellPart_and_lagrangePart_of_mul x.left.property x.right.property rfl
    exact SemidirectProduct.ext (Subtype.ext h1.symm) (Subtype.ext h2.symm)
  right_inv D := (eq_appellPart_mul_lagrangePart D).symm
  map_mul' x y := by
    simp only [SemidirectProduct.mul_left, SemidirectProduct.mul_right, Subgroup.coe_mul,
      lagrangeConjAct_apply_coe, mul_assoc, inv_mul_cancel_left]

/-- Definitional expansion of `Combinatorics.RiordanArray.appellSemidirectEquiv`. -/
theorem appellSemidirectEquiv_def
    (x : (appellSubgroup R) ⋊[lagrangeConjAct R] (lagrangeSubgroup R)) :
    appellSemidirectEquiv R x = x.left.val * x.right.val := rfl

@[simp, grind =]
theorem appellSemidirectEquiv_apply
    (x : (appellSubgroup R) ⋊[lagrangeConjAct R] (lagrangeSubgroup R)) :
    appellSemidirectEquiv R x = x.left.val * x.right.val := rfl

/-- Left component of `(appellSemidirectEquiv R).symm D` is `D.appellPart`. -/
theorem appellSemidirectEquiv_symm_left (D : RiordanArray R) :
    (((appellSemidirectEquiv R).symm D).left : RiordanArray R) = D.appellPart := rfl

/-- Right component of `(appellSemidirectEquiv R).symm D` is `D.lagrangePart`. -/
theorem appellSemidirectEquiv_symm_right (D : RiordanArray R) :
    (((appellSemidirectEquiv R).symm D).right : RiordanArray R) = D.lagrangePart := rfl

@[simp] theorem appellSemidirectEquiv_symm_apply (D : RiordanArray R) :
    (appellSemidirectEquiv R).symm D =
      ⟨⟨D.appellPart, D.appellPart_mem⟩, ⟨D.lagrangePart, D.lagrangePart_mem⟩⟩ := rfl

/-- Quotient of the Riordan group by the normal Appell subgroup is isomorphic to the Lagrange
subgroup. -/
noncomputable def quotientAppellMulEquiv :
    RiordanArray R ⧸ appellSubgroup R ≃* lagrangeSubgroup R :=
  (QuotientGroup.quotientMulEquivOfEq (ker_lagrangePartHom R).symm).trans
    (QuotientGroup.quotientKerEquivOfRightInverse (lagrangePartHom R) Subtype.val fun L ↦
      Subtype.ext (RiordanArray.ext (mem_lagrangeSubgroup.mp L.property).symm rfl))

@[simp] theorem quotientAppellMulEquiv_mk (D : RiordanArray R) :
    quotientAppellMulEquiv R (QuotientGroup.mk D) = lagrangePartHom R D := rfl

@[simp] theorem quotientAppellMulEquiv_symm_apply (L : lagrangeSubgroup R) :
    (quotientAppellMulEquiv R).symm L = QuotientGroup.mk (L : RiordanArray R) := rfl

end Semidirect

/-! #### 3.4 $k$-Bell and Bell Subgroups -/

section KBell

variable (R : Type*) [CommRing R]

/-- The $k$-Bell subgroup of `Combinatorics.RiordanArray R`, consisting of all proper Riordan
arrays `(g, X * g ^ k)`. -/
noncomputable def kBellSubgroup (k : ℕ) : Subgroup (RiordanArray R) where
  carrier := {D | D.f = PowerSeries.X * D.g ^ k}
  one_mem' := by simp
  mul_mem' {D₁ D₂} h₁ h₂ := by
    change (D₁ * D₂).f = PowerSeries.X * (D₁ * D₂).g ^ k
    rw [mul_f, mul_g, h₂, PowerSeries.subst_mul D₁.hasSubst_f,
      PowerSeries.subst_X D₁.hasSubst_f, PowerSeries.subst_pow D₁.hasSubst_f, h₁,
      mul_pow, mul_assoc]
  inv_mem' {D} h := by
    change (D⁻¹).f = PowerSeries.X * (D⁻¹).g ^ k
    have hsub : PowerSeries.X = (D⁻¹).f * (D.g.subst (D⁻¹).f) ^ k := by
      calc PowerSeries.X = D.f.subst (D⁻¹).f := by
            rw [inv_f, PowerSeries.subst_substInvOfIsUnit_right D.f D.constantCoeff_f
              D.isUnit_coeff_one_f]
        _ = (PowerSeries.X * D.g ^ k).subst (D⁻¹).f := by rw [h]
        _ = (D⁻¹).f * (D.g.subst (D⁻¹).f) ^ k := by
            rw [PowerSeries.subst_mul (D⁻¹).hasSubst_f, PowerSeries.subst_X (D⁻¹).hasSubst_f,
              PowerSeries.subst_pow (D⁻¹).hasSubst_f]
    have hpow : (D.g.subst (D⁻¹).f) ^ k * (D⁻¹).g ^ k = 1 := by
      rw [← mul_pow, mul_comm (D.g.subst (D⁻¹).f), D.inv_g_mul_subst_inv, one_pow]
    calc (D⁻¹).f = (D⁻¹).f * ((D.g.subst (D⁻¹).f) ^ k * (D⁻¹).g ^ k) := by rw [hpow, mul_one]
      _ = ((D⁻¹).f * (D.g.subst (D⁻¹).f) ^ k) * (D⁻¹).g ^ k := (mul_assoc _ _ _).symm
      _ = PowerSeries.X * (D⁻¹).g ^ k := by rw [← hsub]

/-- Definitional carrier formula for `Combinatorics.RiordanArray.kBellSubgroup`. -/
theorem kBellSubgroup_def (k : ℕ) :
    (kBellSubgroup R k : Set (RiordanArray R)) = {D | D.f = PowerSeries.X * D.g ^ k} := rfl

variable {R} in
/-- Membership characterization for `Combinatorics.RiordanArray.kBellSubgroup`. -/
@[simp, grind =]
theorem mem_kBellSubgroup {k : ℕ} {D : RiordanArray R} :
    D ∈ kBellSubgroup R k ↔ D.f = PowerSeries.X * D.g ^ k := Iff.rfl

/-- At `k = 0`, the $k$-Bell subgroup coincides with the Appell subgroup. -/
@[simp] theorem kBellSubgroup_zero : kBellSubgroup R 0 = appellSubgroup R := by ext D; simp

/-- The Bell subgroup of `Combinatorics.RiordanArray R`, defined as `kBellSubgroup R 1`,
consisting of all proper Riordan arrays `(g, X * g)`. -/
noncomputable def bellSubgroup : Subgroup (RiordanArray R) := kBellSubgroup R 1

/-- Definitional expansion of `Combinatorics.RiordanArray.bellSubgroup`. -/
theorem bellSubgroup_def : bellSubgroup R = kBellSubgroup R 1 := rfl

variable {R} in
/-- Membership characterization for `Combinatorics.RiordanArray.bellSubgroup`. -/
@[simp, grind =]
theorem mem_bellSubgroup {D : RiordanArray R} : D ∈ bellSubgroup R ↔ D.f = PowerSeries.X * D.g := by
  rw [bellSubgroup_def, mem_kBellSubgroup, pow_one]

section KBellConstructors

variable {R}

/-- Construct a $k$-Bell Riordan array `(g, X * g ^ k)` from any `g ∈ R⟦X⟧` with unit constant
coefficient. -/
noncomputable def kBellOf (k : ℕ) (g : R⟦X⟧)
    (hg : IsUnit (PowerSeries.constantCoeff g)) : RiordanArray R where
  g := g
  f := PowerSeries.X * g ^ k
  isUnit_constantCoeff_g := hg
  constantCoeff_f := by simp
  isUnit_coeff_one_f := by
    rw [PowerSeries.coeff_succ_X_mul 0, PowerSeries.coeff_zero_eq_constantCoeff_apply, map_pow]
    exact hg.pow k

/-- Definitional expansion of `Combinatorics.RiordanArray.kBellOf`. -/
theorem kBellOf_def (k : ℕ) (g : R⟦X⟧) (hg : IsUnit (PowerSeries.constantCoeff g)) :
    kBellOf k g hg = ⟨g, PowerSeries.X * g ^ k, hg, by simp, by
      rw [PowerSeries.coeff_succ_X_mul 0, PowerSeries.coeff_zero_eq_constantCoeff_apply, map_pow]
      exact hg.pow k⟩ := rfl

@[simp] theorem kBellOf_g (k : ℕ) (g : R⟦X⟧) (hg : IsUnit (PowerSeries.constantCoeff g)) :
    (kBellOf k g hg).g = g := rfl

@[simp] theorem kBellOf_f (k : ℕ) (g : R⟦X⟧) (hg : IsUnit (PowerSeries.constantCoeff g)) :
    (kBellOf k g hg).f = PowerSeries.X * g ^ k := rfl

/-- Every `kBellOf k g hg` lies in `kBellSubgroup R k`. -/
theorem kBellOf_mem (k : ℕ) (g : R⟦X⟧) (hg : IsUnit (PowerSeries.constantCoeff g)) :
    kBellOf k g hg ∈ kBellSubgroup R k := rfl

end KBellConstructors

/-- The intersection of the Appell and Bell subgroups is trivial. -/
theorem appellSubgroup_inf_bellSubgroup : appellSubgroup R ⊓ bellSubgroup R = ⊥ := by
  rw [eq_bot_iff]
  intro D hD
  rw [Subgroup.mem_inf, mem_appellSubgroup, mem_bellSubgroup] at hD
  have hg : D.g = 1 := by
    have hX : PowerSeries.X * (1 : R⟦X⟧) = PowerSeries.X * D.g := by
      rw [mul_one, ← hD.2, hD.1]
    simpa [PowerSeries.shift_X_mul] using congrArg PowerSeries.shift hX.symm
  rw [Subgroup.mem_bot]
  exact RiordanArray.ext hg hD.1

/-- The intersection of the Lagrange subgroup and any $k$-Bell subgroup is trivial. -/
theorem lagrangeSubgroup_inf_kBellSubgroup (k : ℕ) :
    lagrangeSubgroup R ⊓ kBellSubgroup R k = ⊥ := by
  rw [eq_bot_iff]
  intro D hD
  rw [Subgroup.mem_inf, mem_lagrangeSubgroup, mem_kBellSubgroup] at hD
  rw [Subgroup.mem_bot]
  exact RiordanArray.ext hD.1 (by simp [hD.2, hD.1])

/-- Pascal's Riordan array belongs to the Bell subgroup over any commutative ring. -/
theorem pascal_mem_bellSubgroup : pascal R ∈ bellSubgroup R := by
  rw [mem_bellSubgroup, pascal_f, pascal_g]

/-- Every Raney $m$-Fuss–Catalan Riordan array belongs to the Bell subgroup over any commutative
ring. -/
theorem fussCatalan_mem_bellSubgroup (m : ℕ) : fussCatalan R m ∈ bellSubgroup R := by
  rw [mem_bellSubgroup, fussCatalan_f, fussCatalan_g]

/-- The Catalan Riordan array belongs to the Bell subgroup over any commutative ring. -/
theorem catalan_mem_bellSubgroup : catalan R ∈ bellSubgroup R := by
  rw [catalan_def]
  exact fussCatalan_mem_bellSubgroup R 2

end KBell

/-! #### 3.5 Hitting-Time Subgroup -/

section HittingTime

variable (R : Type*) [CommRing R]

/-- The hitting-time subgroup of `Combinatorics.RiordanArray R`, in division-free
cleared-denominator form `{D | D.g * D.f = X * PowerSeries.derivative D.f}`. -/
noncomputable def hittingTimeSubgroup : Subgroup (RiordanArray R) where
  carrier := {D | D.g * D.f = PowerSeries.X * PowerSeries.derivative D.f}
  one_mem' := by simp
  mul_mem' {D₁ D₂} h₁ h₂ := by
    change (D₁ * D₂).g * (D₁ * D₂).f = PowerSeries.X * PowerSeries.derivative (D₁ * D₂).f
    have h₂_sub := congrArg (PowerSeries.subst D₁.f) h₂
    rw [PowerSeries.subst_mul D₁.hasSubst_f, PowerSeries.subst_mul D₁.hasSubst_f,
      PowerSeries.subst_X D₁.hasSubst_f] at h₂_sub
    calc (D₁ * D₂).g * (D₁ * D₂).f
        = D₁.g * (D₂.g.subst D₁.f * D₂.f.subst D₁.f) := by rw [mul_g, mul_f, mul_assoc]
      _ = D₁.g * (D₁.f * (PowerSeries.derivative D₂.f).subst D₁.f) := by rw [h₂_sub]
      _ = (D₁.g * D₁.f) * (PowerSeries.derivative D₂.f).subst D₁.f := (mul_assoc _ _ _).symm
      _ = (PowerSeries.X * PowerSeries.derivative D₁.f) *
            (PowerSeries.derivative D₂.f).subst D₁.f := by rw [h₁]
      _ = PowerSeries.X * ((PowerSeries.derivative D₂.f).subst D₁.f *
            PowerSeries.derivative D₁.f) := by ring
      _ = PowerSeries.X * PowerSeries.derivative (D₁ * D₂).f := by
          rw [mul_f, PowerSeries.derivative_subst D₁.hasSubst_f]
  inv_mem' {D} h := by
    change (D⁻¹).g * (D⁻¹).f = PowerSeries.X * PowerSeries.derivative (D⁻¹).f
    have hf_sub : D.f.subst (D⁻¹).f = PowerSeries.X := by
      rw [inv_f, PowerSeries.subst_substInvOfIsUnit_right D.f D.constantCoeff_f
        D.isUnit_coeff_one_f]
    have hchain : (PowerSeries.derivative D.f).subst (D⁻¹).f *
        PowerSeries.derivative (D⁻¹).f = 1 := by
      rw [← PowerSeries.derivative_subst (D⁻¹).hasSubst_f, hf_sub, PowerSeries.derivative_X]
    have h_sub := congrArg (PowerSeries.subst (D⁻¹).f) h
    rw [PowerSeries.subst_mul (D⁻¹).hasSubst_f, PowerSeries.subst_mul (D⁻¹).hasSubst_f,
      PowerSeries.subst_X (D⁻¹).hasSubst_f, hf_sub] at h_sub
    have hmul := congrArg (fun p ↦ (D⁻¹).g * p * PowerSeries.derivative (D⁻¹).f) h_sub
    calc (D⁻¹).g * (D⁻¹).f
        = ((D⁻¹).g * (D⁻¹).f) *
            ((PowerSeries.derivative D.f).subst (D⁻¹).f * PowerSeries.derivative (D⁻¹).f) := by
          rw [hchain, mul_one]
      _ = (D⁻¹).g * ((D⁻¹).f * (PowerSeries.derivative D.f).subst (D⁻¹).f) *
            PowerSeries.derivative (D⁻¹).f := by ring
      _ = (D⁻¹).g * (D.g.subst (D⁻¹).f * PowerSeries.X) *
            PowerSeries.derivative (D⁻¹).f := by rw [← hmul]
      _ = ((D⁻¹).g * D.g.subst (D⁻¹).f) *
            (PowerSeries.X * PowerSeries.derivative (D⁻¹).f) := by ring
      _ = PowerSeries.X * PowerSeries.derivative (D⁻¹).f := by
          rw [D.inv_g_mul_subst_inv, one_mul]

/-- Definitional carrier formula for `Combinatorics.RiordanArray.hittingTimeSubgroup`. -/
theorem hittingTimeSubgroup_def :
    (hittingTimeSubgroup R : Set (RiordanArray R)) =
      {D | D.g * D.f = PowerSeries.X * PowerSeries.derivative D.f} := rfl

variable {R} in
/-- Membership characterization for `Combinatorics.RiordanArray.hittingTimeSubgroup`. -/
@[simp, grind =]
theorem mem_hittingTimeSubgroup {D : RiordanArray R} :
    D ∈ hittingTimeSubgroup R ↔ D.g * D.f = PowerSeries.X * PowerSeries.derivative D.f := Iff.rfl

/-- Pascal's Riordan array belongs to the hitting-time subgroup over any commutative ring. -/
theorem pascal_mem_hittingTimeSubgroup : pascal R ∈ hittingTimeSubgroup R := by
  rw [mem_hittingTimeSubgroup, pascal_g, pascal_f, derivative_X_mul_invOneSubX]
  ring

end HittingTime

/-! #### 3.6 Derivative Subgroup -/

section Derivative

variable (R : Type*) [CommRing R]

/-- The derivative subgroup of `Combinatorics.RiordanArray R`, consisting of all proper Riordan
arrays `(f', f)` with `g = PowerSeries.derivative f`. -/
noncomputable def derivativeSubgroup : Subgroup (RiordanArray R) where
  carrier := {D | D.g = PowerSeries.derivative D.f}
  one_mem' := by simp
  mul_mem' {D₁ D₂} h₁ h₂ := by
    change (D₁ * D₂).g = PowerSeries.derivative (D₁ * D₂).f
    rw [mul_g, mul_f, h₁, h₂, PowerSeries.derivative_subst D₁.hasSubst_f, mul_comm]
  inv_mem' {D} h := by
    change (D⁻¹).g = PowerSeries.derivative (D⁻¹).f
    have hf_sub : D.f.subst (D⁻¹).f = PowerSeries.X := by
      rw [inv_f, PowerSeries.subst_substInvOfIsUnit_right D.f D.constantCoeff_f
        D.isUnit_coeff_one_f]
    have hchain : D.g.subst (D⁻¹).f * PowerSeries.derivative (D⁻¹).f = 1 := by
      rw [h, ← PowerSeries.derivative_subst (D⁻¹).hasSubst_f, hf_sub, PowerSeries.derivative_X]
    calc (D⁻¹).g
        = (D⁻¹).g * (D.g.subst (D⁻¹).f * PowerSeries.derivative (D⁻¹).f) := by
          rw [hchain, mul_one]
      _ = ((D⁻¹).g * D.g.subst (D⁻¹).f) * PowerSeries.derivative (D⁻¹).f := (mul_assoc _ _ _).symm
      _ = PowerSeries.derivative (D⁻¹).f := by rw [D.inv_g_mul_subst_inv, one_mul]

/-- Definitional carrier formula for `Combinatorics.RiordanArray.derivativeSubgroup`. -/
theorem derivativeSubgroup_def :
    (derivativeSubgroup R : Set (RiordanArray R)) = {D | D.g = PowerSeries.derivative D.f} := rfl

variable {R} in
/-- Membership characterization for `Combinatorics.RiordanArray.derivativeSubgroup`. -/
@[simp, grind =]
theorem mem_derivativeSubgroup {D : RiordanArray R} :
    D ∈ derivativeSubgroup R ↔ D.g = PowerSeries.derivative D.f := Iff.rfl

section DerivativeConstructors

variable {R}

/-- Construct an element `(f', f)` of the derivative subgroup from any `f ∈ R⟦X⟧` with `f(0) = 0`
and unit linear coefficient `[X¹] f`. -/
noncomputable def derivativeOf (f : R⟦X⟧) (hf0 : PowerSeries.constantCoeff f = 0)
    (hf1 : IsUnit (PowerSeries.coeff 1 f)) : RiordanArray R where
  g := PowerSeries.derivative f
  f := f
  isUnit_constantCoeff_g := by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_derivative]
    simpa using hf1
  constantCoeff_f := hf0
  isUnit_coeff_one_f := hf1

/-- Definitional expansion of `Combinatorics.RiordanArray.derivativeOf`. -/
theorem derivativeOf_def (f : R⟦X⟧) (hf0 : PowerSeries.constantCoeff f = 0)
    (hf1 : IsUnit (PowerSeries.coeff 1 f)) :
    derivativeOf f hf0 hf1 = ⟨PowerSeries.derivative f, f, by
      rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_derivative]
      simpa using hf1, hf0, hf1⟩ := rfl

@[simp] theorem derivativeOf_g (f : R⟦X⟧) (hf0 : PowerSeries.constantCoeff f = 0)
    (hf1 : IsUnit (PowerSeries.coeff 1 f)) :
    (derivativeOf f hf0 hf1).g = PowerSeries.derivative f := rfl

@[simp] theorem derivativeOf_f (f : R⟦X⟧) (hf0 : PowerSeries.constantCoeff f = 0)
    (hf1 : IsUnit (PowerSeries.coeff 1 f)) : (derivativeOf f hf0 hf1).f = f := rfl

/-- Every `derivativeOf f hf0 hf1` lies in `derivativeSubgroup R`. -/
theorem derivativeOf_mem (f : R⟦X⟧) (hf0 : PowerSeries.constantCoeff f = 0)
    (hf1 : IsUnit (PowerSeries.coeff 1 f)) : derivativeOf f hf0 hf1 ∈ derivativeSubgroup R := rfl

end DerivativeConstructors

/-- The array `((1 - X)⁻², X / (1 - X))` belongs to `derivativeSubgroup R` over any commutative
ring `R`. -/
theorem mk_invOneSubX_sq_mem_derivativeSubgroup :
    let D : RiordanArray R :=
      ⟨invOneSubX R ^ 2, PowerSeries.X * invOneSubX R, by simp, by simp, by
        rw [PowerSeries.coeff_succ_X_mul 0, PowerSeries.coeff_zero_eq_constantCoeff_apply,
          constantCoeff_invOneSubX]
        exact isUnit_one⟩
    D ∈ derivativeSubgroup R := by
  intro D
  rw [mem_derivativeSubgroup]
  exact (derivative_X_mul_invOneSubX R).symm

/-- Over any nontrivial commutative ring `R`, `((1 - X)⁻², X / (1 - X))` does not belong to
`appellSubgroup R`. -/
theorem mk_invOneSubX_sq_not_mem_appellSubgroup [Nontrivial R] :
    let D : RiordanArray R :=
      ⟨invOneSubX R ^ 2, PowerSeries.X * invOneSubX R, by simp, by simp, by
        rw [PowerSeries.coeff_succ_X_mul 0, PowerSeries.coeff_zero_eq_constantCoeff_apply,
          constantCoeff_invOneSubX]
        exact isUnit_one⟩
    D ∉ appellSubgroup R := by
  intro D h
  rw [mem_appellSubgroup] at h
  have hc := congrArg (PowerSeries.coeff 2) h
  simp only [D, PowerSeries.coeff_succ_X_mul 1, coeff_invOneSubX, PowerSeries.coeff_X] at hc
  rw [ite_eq_right (by decide)] at hc
  exact one_ne_zero hc

end Derivative

/-! #### 3.7 Checkerboard Subgroup -/

section Checkerboard

variable (R : Type*) [CommRing R]

/-- The checkerboard subgroup of `Combinatorics.RiordanArray R`, consisting of all proper Riordan
arrays `(g, f)` with `g` even and `f` odd. -/
noncomputable def checkerboardSubgroup : Subgroup (RiordanArray R) where
  carrier := {D | D.g.IsEven ∧ D.f.IsOdd}
  one_mem' := ⟨PowerSeries.isEven_one, PowerSeries.isOdd_X⟩
  mul_mem' {D₁ D₂} h₁ h₂ := by
    change (D₁ * D₂).g.IsEven ∧ (D₁ * D₂).f.IsOdd
    exact ⟨h₁.1.mul (h₂.1.subst_isOdd h₁.2), h₂.2.subst_isOdd h₁.2⟩
  inv_mem' {D} h := by
    change (D⁻¹).g.IsEven ∧ (D⁻¹).f.IsOdd
    have hf_odd : (D⁻¹).f.IsOdd := by rw [inv_f]; exact h.2.substInvOfIsUnit D.isUnit_coeff_one_f
    have hg_subst : PowerSeries.IsEven (D.g.subst (D⁻¹).f) := h.1.subst_isOdd hf_odd
    refine ⟨?_, hf_odd⟩
    rw [inv_g]
    exact hg_subst.invOfUnit D.isUnit_constantCoeff_g_subst_inv.unit (IsUnit.unit_spec _).symm

/-- Definitional carrier formula for `Combinatorics.RiordanArray.checkerboardSubgroup`. -/
theorem checkerboardSubgroup_def :
    (checkerboardSubgroup R : Set (RiordanArray R)) = {D | D.g.IsEven ∧ D.f.IsOdd} := rfl

variable {R} in
/-- Membership characterization for `Combinatorics.RiordanArray.checkerboardSubgroup`. -/
@[simp, grind =]
theorem mem_checkerboardSubgroup {D : RiordanArray R} :
    D ∈ checkerboardSubgroup R ↔ D.g.IsEven ∧ D.f.IsOdd := Iff.rfl

section CheckerboardConstructors

variable {R}

/-- Construct an element of `checkerboardSubgroup R` from an even `g` with unit constant term
and an odd `f` with unit linear coefficient. -/
noncomputable def checkerboardOf (g f : R⟦X⟧)
    (hg0 : IsUnit (PowerSeries.constantCoeff g)) (hf1 : IsUnit (PowerSeries.coeff 1 f))
    (_hge : g.IsEven) (hfo : f.IsOdd) : RiordanArray R where
  g := g
  f := f
  isUnit_constantCoeff_g := hg0
  constantCoeff_f := hfo.constantCoeff_eq_zero
  isUnit_coeff_one_f := hf1

/-- Definitional expansion of `Combinatorics.RiordanArray.checkerboardOf`. -/
theorem checkerboardOf_def (g f : R⟦X⟧)
    (hg0 : IsUnit (PowerSeries.constantCoeff g)) (hf1 : IsUnit (PowerSeries.coeff 1 f))
    (hge : g.IsEven) (hfo : f.IsOdd) :
    checkerboardOf g f hg0 hf1 hge hfo = ⟨g, f, hg0, hfo.constantCoeff_eq_zero, hf1⟩ := rfl

@[simp] theorem checkerboardOf_g (g f : R⟦X⟧)
    (hg0 : IsUnit (PowerSeries.constantCoeff g)) (hf1 : IsUnit (PowerSeries.coeff 1 f))
    (hge : g.IsEven) (hfo : f.IsOdd) : (checkerboardOf g f hg0 hf1 hge hfo).g = g := rfl

@[simp] theorem checkerboardOf_f (g f : R⟦X⟧)
    (hg0 : IsUnit (PowerSeries.constantCoeff g)) (hf1 : IsUnit (PowerSeries.coeff 1 f))
    (hge : g.IsEven) (hfo : f.IsOdd) : (checkerboardOf g f hg0 hf1 hge hfo).f = f := rfl

/-- Every `checkerboardOf g f hg0 hf1 hge hfo` lies in `checkerboardSubgroup R`. -/
theorem checkerboardOf_mem (g f : R⟦X⟧)
    (hg0 : IsUnit (PowerSeries.constantCoeff g)) (hf1 : IsUnit (PowerSeries.coeff 1 f))
    (hge : g.IsEven) (hfo : f.IsOdd) :
    checkerboardOf g f hg0 hf1 hge hfo ∈ checkerboardSubgroup R := ⟨hge, hfo⟩

end CheckerboardConstructors

end Checkerboard

/-! ### 4. Non-Vacuity and Separation Witnesses over `ℤ` -/

section Witnesses

private lemma coeff_one_invOneSubX_sq_int : PowerSeries.coeff 1 (invOneSubX ℤ ^ 2) = 2 := by
  rw [sq, PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  simp

private lemma coeff_two_X_mul_invOneSubX_sq_int :
    PowerSeries.coeff 2 (PowerSeries.X * invOneSubX ℤ ^ 2) = 2 := by
  rw [PowerSeries.coeff_succ_X_mul 1, coeff_one_invOneSubX_sq_int]

/-- Concrete Appell witness over `ℤ`: `(1 + X, X)` is a non-identity element of
`appellSubgroup ℤ` outside the Lagrange, Bell, hitting-time, derivative, and checkerboard
subgroups. -/
theorem appell_witness_int :
    let D : RiordanArray ℤ := appellOf (1 + PowerSeries.X) (by simp)
    D ≠ 1 ∧ D ∈ appellSubgroup ℤ ∧ D ∉ lagrangeSubgroup ℤ ∧
      D ∉ bellSubgroup ℤ ∧ D ∉ hittingTimeSubgroup ℤ ∧
      D ∉ derivativeSubgroup ℤ ∧ D ∉ checkerboardSubgroup ℤ := by
  intro D
  have hg1 : D.g ≠ 1 := fun h ↦ by have h1 := congrArg (PowerSeries.coeff 1) h; simp [D] at h1
  refine ⟨fun h ↦ hg1 (by simp [h]), appellOf_mem _ _, fun h ↦ hg1 h, ?_, ?_, ?_, ?_⟩
  · intro h; rw [mem_bellSubgroup] at h
    have h2 := congrArg (PowerSeries.coeff 2) h; simp [D, mul_add] at h2
  · intro h; rw [mem_hittingTimeSubgroup] at h
    have h2 := congrArg (PowerSeries.coeff 2) h; simp [D, add_mul] at h2
  · intro h; rw [mem_derivativeSubgroup] at h
    have h1 := congrArg (PowerSeries.coeff 1) h; simp [D] at h1
  · intro h; rw [mem_checkerboardSubgroup] at h
    have h1 := PowerSeries.isEven_iff.mp h.1 1 odd_one; simp [D] at h1

/-- Concrete Lagrange witness over `ℤ`: `(1, X + X ^ 2)` is a non-identity element of
`lagrangeSubgroup ℤ` outside the Appell, Bell, hitting-time, derivative, and checkerboard
subgroups. -/
theorem lagrange_witness_int :
    let D : RiordanArray ℤ :=
      lagrangeOf (PowerSeries.X + PowerSeries.X ^ 2) (by simp) (by simp [PowerSeries.coeff_X_pow])
    D ≠ 1 ∧ D ∈ lagrangeSubgroup ℤ ∧ D ∉ appellSubgroup ℤ ∧
      D ∉ bellSubgroup ℤ ∧ D ∉ hittingTimeSubgroup ℤ ∧
      D ∉ derivativeSubgroup ℤ ∧ D ∉ checkerboardSubgroup ℤ := by
  intro D
  have hfX : D.f ≠ PowerSeries.X := fun h ↦ by
    have h2 := congrArg (PowerSeries.coeff 2) h
    simp [D, PowerSeries.coeff_X_pow, PowerSeries.coeff_X] at h2
  refine ⟨fun h ↦ hfX (by simp [h]), lagrangeOf_mem _ _ _, fun h ↦ hfX h, ?_, ?_, ?_, ?_⟩
  · intro h; rw [mem_bellSubgroup] at h; exact hfX (by rw [h, lagrangeOf_g, mul_one])
  · intro h; rw [mem_hittingTimeSubgroup] at h
    have h2 := congrArg (PowerSeries.coeff 2) h
    simp [D, PowerSeries.coeff_X_pow, PowerSeries.coeff_X] at h2
  · intro h; rw [mem_derivativeSubgroup] at h
    have h1 := congrArg (PowerSeries.coeff 1) h; simp [D] at h1
  · intro h; rw [mem_checkerboardSubgroup] at h
    have h2 := PowerSeries.isOdd_iff.mp h.2 2 even_two
    simp [D, PowerSeries.coeff_X_pow, PowerSeries.coeff_X] at h2

/-- The Lagrange subgroup is not normal in `RiordanArray ℤ`. -/
theorem not_normal_lagrangeSubgroup_int : ¬ (lagrangeSubgroup ℤ).Normal := by
  intro hN
  let A : RiordanArray ℤ := appellOf (1 + PowerSeries.X) (by simp)
  let L : RiordanArray ℤ :=
    lagrangeOf (PowerSeries.X + PowerSeries.X ^ 2) (by simp) (by simp [PowerSeries.coeff_X_pow])
  have hM : A * L * A⁻¹ ∈ lagrangeSubgroup ℤ := hN.conj_mem L (lagrangeOf_mem _ _ _) A
  rw [mem_lagrangeSubgroup] at hM
  have hMA : ((A * L * A⁻¹) * A).g = (A * L).g := by rw [mul_assoc, inv_mul_cancel, mul_one]
  rw [mul_g, hM, one_mul, mul_g, appellOf_g, appellOf_f, lagrangeOf_g, PowerSeries.subst_one,
    mul_one] at hMA
  have hSub : (1 + PowerSeries.X : ℤ⟦X⟧).subst (A * L * A⁻¹).f = 1 + (A * L * A⁻¹).f := by
    rw [PowerSeries.subst_add (A * L * A⁻¹).hasSubst_f, PowerSeries.subst_one,
      PowerSeries.subst_X (A * L * A⁻¹).hasSubst_f]
  rw [hSub, add_right_inj] at hMA
  have hAf : (A⁻¹).f = PowerSeries.X :=
    mem_appellSubgroup.mp ((appellSubgroup ℤ).inv_mem (appellOf_mem _ _))
  have hMf : (A * L * A⁻¹).f = PowerSeries.X + PowerSeries.X ^ 2 := by
    rw [mul_f, hAf, PowerSeries.subst_X (A * L).hasSubst_f, mul_f, appellOf_f, lagrangeOf_f,
      PowerSeries.X_subst]
  have h2 := congrArg (PowerSeries.coeff 2) (hMA.symm.trans hMf)
  simp [PowerSeries.coeff_X_pow, PowerSeries.coeff_X] at h2

/-- Pascal's triangle over `ℤ` separates the Bell and hitting-time subgroups from the Appell,
Lagrange, `2`-Bell, derivative, and checkerboard subgroups. -/
theorem pascal_separation_int :
    pascal ℤ ∈ bellSubgroup ℤ ∧ pascal ℤ ∈ hittingTimeSubgroup ℤ ∧
      pascal ℤ ∉ appellSubgroup ℤ ∧ pascal ℤ ∉ lagrangeSubgroup ℤ ∧
      pascal ℤ ∉ kBellSubgroup ℤ 2 ∧ pascal ℤ ∉ derivativeSubgroup ℤ ∧
      pascal ℤ ∉ checkerboardSubgroup ℤ := by
  refine ⟨pascal_mem_bellSubgroup ℤ, pascal_mem_hittingTimeSubgroup ℤ, ?_, ?_, ?_, ?_, ?_⟩
  · intro h; rw [mem_appellSubgroup, pascal_f] at h
    have h2 := congrArg (PowerSeries.coeff 2) h
    simp [PowerSeries.coeff_succ_X_mul 1, PowerSeries.coeff_X] at h2
  · intro h; rw [mem_lagrangeSubgroup, pascal_g] at h
    have h1 := congrArg (PowerSeries.coeff 1) h; simp at h1
  · intro h; rw [mem_kBellSubgroup, pascal_f, pascal_g] at h
    have h2 := congrArg (PowerSeries.coeff 2) h
    have hlhs : PowerSeries.coeff 2 (PowerSeries.X * invOneSubX ℤ) = 1 := by
      simp [PowerSeries.coeff_succ_X_mul 1]
    rw [hlhs, coeff_two_X_mul_invOneSubX_sq_int] at h2
    omega
  · intro h; rw [mem_derivativeSubgroup, pascal_g, pascal_f, derivative_X_mul_invOneSubX] at h
    have h1 := congrArg (PowerSeries.coeff 1) h
    rw [coeff_invOneSubX, coeff_one_invOneSubX_sq_int] at h1
    omega
  · intro h; rw [mem_checkerboardSubgroup, pascal_g] at h
    have h1 := PowerSeries.isEven_iff.mp h.1 1 odd_one; simp at h1

/-- The Catalan Riordan array over `ℤ` lies in `bellSubgroup ℤ` but outside
`hittingTimeSubgroup ℤ`. -/
theorem catalan_mem_bell_not_mem_hittingTime_int :
    catalan ℤ ∈ bellSubgroup ℤ ∧ catalan ℤ ∉ hittingTimeSubgroup ℤ := by
  refine ⟨catalan_mem_bellSubgroup ℤ, fun h ↦ ?_⟩
  rw [mem_hittingTimeSubgroup, catalan_g, catalan_f] at h
  have hcat_eq : (PowerSeries.catalanSeries.map (Nat.castRingHom ℤ) : ℤ⟦X⟧) =
      1 + PowerSeries.X * (PowerSeries.catalanSeries.map (Nat.castRingHom ℤ) : ℤ⟦X⟧) ^ 2 := by
    have h2 := PowerSeries.raneyCatalanSeries_eq_one_add_X_mul_pow 2
    rw [PowerSeries.raneyCatalanSeries_two] at h2
    simpa only [map_add, map_one, map_mul, PowerSeries.map_X, map_pow] using
      congrArg (PowerSeries.map (Nat.castRingHom ℤ)) h2
  have hlhs : (PowerSeries.catalanSeries.map (Nat.castRingHom ℤ) : ℤ⟦X⟧) *
      (PowerSeries.X * PowerSeries.catalanSeries.map (Nat.castRingHom ℤ)) =
      PowerSeries.catalanSeries.map (Nat.castRingHom ℤ) - 1 := by
    calc (PowerSeries.catalanSeries.map (Nat.castRingHom ℤ) : ℤ⟦X⟧) *
          (PowerSeries.X * PowerSeries.catalanSeries.map (Nat.castRingHom ℤ))
        = PowerSeries.X * (PowerSeries.catalanSeries.map (Nat.castRingHom ℤ) : ℤ⟦X⟧) ^ 2 := by
          ring
      _ = PowerSeries.catalanSeries.map (Nat.castRingHom ℤ) - 1 := by nth_rw 2 [hcat_eq]; ring
  rw [hlhs] at h
  have h3 := congrArg (PowerSeries.coeff 3) h
  rw [map_sub, PowerSeries.coeff_one, ite_eq_right (by decide), sub_zero,
    PowerSeries.coeff_succ_X_mul 2, PowerSeries.coeff_derivative,
    PowerSeries.coeff_succ_X_mul 2] at h3
  simp only [PowerSeries.coeff_map, Nat.coe_castRingHom,
    PowerSeries.catalanSeries_coeff, Nat.cast_ofNat] at h3
  have hc3 : _root_.catalan 3 = 5 := by rw [_root_.catalan_eq_centralBinom_div]; decide
  have hc2 : _root_.catalan 2 = 2 := by rw [_root_.catalan_eq_centralBinom_div]; decide
  rw [hc3, hc2] at h3
  omega

/-- Concrete `2`-Bell witness over `ℤ` outside `bellSubgroup ℤ`. -/
theorem kBell_two_not_mem_bell_int :
    let D : RiordanArray ℤ := kBellOf 2 (1 + PowerSeries.X) (by simp)
    D ∈ kBellSubgroup ℤ 2 ∧ D ∉ bellSubgroup ℤ := by
  intro D
  refine ⟨kBellOf_mem 2 _ _, fun h ↦ ?_⟩
  rw [mem_bellSubgroup] at h
  have h2 := congrArg (PowerSeries.coeff 2) h
  simp [D, sq, add_mul, mul_add] at h2

/-- Concrete derivative-subgroup witness over `ℤ`: `((1 - X)⁻², X / (1 - X))` lies in
`derivativeSubgroup ℤ` and outside `appellSubgroup ℤ`, `bellSubgroup ℤ`, and
`hittingTimeSubgroup ℤ`. -/
theorem derivative_witness_int :
    let D : RiordanArray ℤ :=
      derivativeOf (PowerSeries.X * invOneSubX ℤ) (by simp) (by
        rw [PowerSeries.coeff_succ_X_mul 0, PowerSeries.coeff_zero_eq_constantCoeff_apply,
          constantCoeff_invOneSubX]
        exact isUnit_one)
    D ∈ derivativeSubgroup ℤ ∧ D ∉ appellSubgroup ℤ ∧
      D ∉ bellSubgroup ℤ ∧ D ∉ hittingTimeSubgroup ℤ := by
  intro D
  refine ⟨derivativeOf_mem _ _ _, ?_, ?_, ?_⟩
  · intro h; rw [mem_appellSubgroup] at h
    have h2 := congrArg (PowerSeries.coeff 2) h
    simp [D, PowerSeries.coeff_succ_X_mul 1, PowerSeries.coeff_X] at h2
  · intro h; rw [mem_bellSubgroup] at h
    have h2 := congrArg (PowerSeries.coeff 2) h
    simp only [D, derivativeOf_f, derivativeOf_g, derivative_X_mul_invOneSubX,
      PowerSeries.coeff_succ_X_mul 1, coeff_invOneSubX] at h2
    rw [← PowerSeries.coeff_succ_X_mul 1, coeff_two_X_mul_invOneSubX_sq_int] at h2
    omega
  · intro h; rw [mem_hittingTimeSubgroup] at h
    have h2 := congrArg (PowerSeries.coeff 2) h
    have hlhs : PowerSeries.coeff 2
        (invOneSubX ℤ ^ 2 * (PowerSeries.X * invOneSubX ℤ)) = 3 := by
      rw [mul_left_comm, ← pow_succ, PowerSeries.coeff_succ_X_mul 1,
        invOneSubX_pow_succ ℤ 2, PowerSeries.coeff_mk]
      norm_num
    simp only [D, derivativeOf_g, derivativeOf_f, derivative_X_mul_invOneSubX] at h2
    rw [hlhs, coeff_two_X_mul_invOneSubX_sq_int] at h2
    omega

/-- Concrete checkerboard witness over `ℤ`: `(1 + X ^ 2, X + X ^ 3)` is a non-identity
element of `checkerboardSubgroup ℤ` (and `bellSubgroup ℤ`) outside the Appell, Lagrange,
hitting-time, and derivative subgroups, while `pascal ℤ ∉ checkerboardSubgroup ℤ`. -/
theorem checkerboard_witness_int :
    let D : RiordanArray ℤ :=
      ⟨1 + PowerSeries.X ^ 2, PowerSeries.X + PowerSeries.X ^ 3, by simp, by simp,
        by simp [PowerSeries.coeff_X_pow]⟩
    D ≠ 1 ∧ D ∈ checkerboardSubgroup ℤ ∧ D ∈ bellSubgroup ℤ ∧ D ∉ appellSubgroup ℤ ∧
      D ∉ lagrangeSubgroup ℤ ∧ D ∉ hittingTimeSubgroup ℤ ∧
      D ∉ derivativeSubgroup ℤ ∧ pascal ℤ ∉ checkerboardSubgroup ℤ := by
  intro D
  have hg_even : (1 + PowerSeries.X ^ 2 : ℤ⟦X⟧).IsEven :=
    PowerSeries.isEven_one.add (PowerSeries.isEven_X_pow 1)
  have hf_odd : (PowerSeries.X + PowerSeries.X ^ 3 : ℤ⟦X⟧).IsOdd :=
    PowerSeries.isOdd_X.add (PowerSeries.IsOdd.X_pow_of_odd ⟨1, rfl⟩)
  refine ⟨?_, ⟨hg_even, hf_odd⟩, ?_, ?_, ?_, ?_, ?_, pascal_separation_int.2.2.2.2.2.2⟩
  · intro h
    have h2 := congrArg (fun E : RiordanArray ℤ ↦ PowerSeries.coeff 2 E.g) h
    simp [D] at h2
  · rw [mem_bellSubgroup]; dsimp [D]; ring
  · intro h; rw [mem_appellSubgroup] at h
    have h3 := congrArg (PowerSeries.coeff 3) h
    simp [D, PowerSeries.coeff_X_pow, PowerSeries.coeff_X] at h3
  · intro h; rw [mem_lagrangeSubgroup] at h
    have h2 := congrArg (PowerSeries.coeff 2) h; simp [D] at h2
  · intro h; rw [mem_hittingTimeSubgroup] at h
    have h3 := congrArg (PowerSeries.coeff 3) h
    simp [D, add_mul, mul_add, ← pow_add, PowerSeries.coeff_X_pow, PowerSeries.coeff_X] at h3
  · intro h; rw [mem_derivativeSubgroup] at h
    have h2 := congrArg (PowerSeries.coeff 2) h; simp [D, PowerSeries.coeff_X_pow] at h2

end Witnesses

end Combinatorics.RiordanArray
