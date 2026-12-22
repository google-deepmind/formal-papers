module

public import PaperLib.InformationTheory.Coding.CyclicCode
public import Mathlib.Algebra.Field.ZMod

/-!
# Constacyclic Shifts, Quasi-Twisted Codes, and Twisted Shift Fixed Subspaces

Algebraic theory of constacyclic shifts, scaled fixed-point subspaces, and quasi-twisted linear
codes on `Fin n`, extending `PaperLib.InformationTheory.Coding.CyclicCode`:

1. Right `c`-constacyclic shift linear equivalence `TauCeti.constacyclicShiftEquiv` and linear
   endomorphism `TauCeti.constacyclicShift` over an arbitrary (not necessarily commutative)
   semiring `R` and unit `c : Rˣ`, inverse evaluation, specialization `c = 1` to
   `TauCeti.cyclicShiftEquiv` / `TauCeti.cyclicShift`, explicit `k`-fold iterate coordinate
   formulas, `n`-th power right-scalar action, multiplicative order `orderOf c * n` over a
   nontrivial semiring (`n ≠ 0`), and polynomial shift identity modulo `X ^ n - C c`.
2. Twisted/scaled fixed-point subspaces `TauCeti.constacyclicScaledFixedSubspace F n c t i` of
   words `v : Fin n → F` satisfying `(t : F) • (((constacyclicShiftEquiv F n c) ^ i) v) = v` over
   a field `F`: when `t ^ (n / Nat.gcd n i) * c ^ (i / Nat.gcd n i) = 1` (`n ≠ 0`), restriction to
   the first `Nat.gcd n i` coordinates gives an `F`-linear isomorphism onto `Fin (Nat.gcd n i) → F`
   (`TauCeti.constacyclicScaledFixedEquiv`), yielding dimension `Nat.gcd n i` and finite-field
   cardinality `Fintype.card F ^ Nat.gcd n i`; when `t ^ (n / Nat.gcd n i) * c ^ (i / Nat.gcd n i)`
   is not `1`, the subspace is `⊥` of dimension `0` and cardinality `1`.
3. Constacyclic (`TauCeti.IsConstacyclicCode`), index-`p` quasi-cyclic
   (`TauCeti.IsQuasiCyclicCode`), and index-`p` `c`-quasi-twisted (`TauCeti.IsQuasiTwistedCode`)
   linear codes over a semiring `R`, specialization equivalences to `TauCeti.IsCyclicCode`,
   generator-polynomial constacyclic codes for divisors `g ∣ X ^ n - C (c : R)`, and exact
   dimension `n - g.natDegree` over a field.
4. Concrete non-vacuity and separation witnesses over `ZMod 5` exhibiting a `1`-dimensional
   length-`2` negacyclic (`4`-constacyclic), `(4, 1)`-quasi-twisted, and `2`-quasi-cyclic
   generator-polynomial code `cyclicCodeOfGenPoly 2 (X - C 2)` that is not cyclic, together with
   nontrivial and trivial scaled fixed-point subspaces.

## Main declarations

* `TauCeti.constacyclicShiftEquiv`, `TauCeti.constacyclicShift`,
  `TauCeti.constacyclicShiftEquiv_one`, `TauCeti.constacyclicShift_one`,
  `TauCeti.constacyclicShiftEquiv_pow_apply`, `TauCeti.constacyclicShiftEquiv_pow_apply_shift`,
  `TauCeti.constacyclicShiftEquiv_pow_self`, `TauCeti.constacyclicShiftEquiv_pow_mul`,
  `TauCeti.constacyclicShiftEquiv_pow_orderOf_mul`, `TauCeti.constacyclicShiftEquiv_pow_eq_one_iff`,
  `TauCeti.orderOf_constacyclicShiftEquiv`, `TauCeti.codewordToPoly_constacyclicShift`.
* `TauCeti.constacyclicScaledFixedSubspace`, `TauCeti.constacyclicScaledFixed_bijective`,
  `TauCeti.constacyclicScaledFixedEquiv`,
  `TauCeti.finrank_constacyclicScaledFixedSubspace_of_eq_one`,
  `TauCeti.card_constacyclicScaledFixedSubspace_of_eq_one`,
  `TauCeti.constacyclicScaledFixedSubspace_eq_bot_of_ne_one`,
  `TauCeti.finrank_constacyclicScaledFixedSubspace_of_ne_one`,
  `TauCeti.card_constacyclicScaledFixedSubspace_of_ne_one`.
* `TauCeti.IsConstacyclicCode`, `TauCeti.IsQuasiCyclicCode`, `TauCeti.IsQuasiTwistedCode`,
  `TauCeti.isQuasiTwistedCode_one_right_iff_isConstacyclicCode`,
  `TauCeti.isQuasiTwistedCode_one_left_iff_isQuasiCyclicCode`,
  `TauCeti.isQuasiTwistedCode_one_one_iff_isCyclicCode`,
  `TauCeti.isConstacyclicCode_one_iff_isCyclicCode`,
  `TauCeti.isQuasiCyclicCode_one_iff_isCyclicCode`,
  `TauCeti.isConstacyclicCode_cyclicCodeOfGenPoly`,
  `TauCeti.finrank_cyclicCodeOfGenPoly_of_dvd_X_pow_sub_C`.
* `TauCeti.X_sub_two_dvd_X_sq_sub_four_zmod_five`,
  `TauCeti.isConstacyclicCode_genPoly_X_sub_two_zmod_five`,
  `TauCeti.isQuasiTwistedCode_genPoly_X_sub_two_zmod_five`,
  `TauCeti.isQuasiCyclicCode_genPoly_X_sub_two_zmod_five`,
  `TauCeti.not_isCyclicCode_genPoly_X_sub_two_zmod_five`,
  `TauCeti.finrank_genPoly_X_sub_two_zmod_five`,
  `TauCeti.finrank_constacyclicScaledFixedSubspace_zmod_five_eq_one`,
  `TauCeti.card_constacyclicScaledFixedSubspace_zmod_five_eq_five`,
  `TauCeti.constacyclicScaledFixedSubspace_zmod_five_eq_bot`.

## References

* V. Ch. Venkaiah, *Efficient Methods in Counting Generalized Necklaces*, arXiv:1808.03155
  (2018) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Finset Polynomial

namespace TauCeti

/-! ### Right constacyclic shift, iterates, multiplicative order, and polynomial identity -/

section ConstacyclicShiftExplicit

/-- The right `c`-constacyclic shift linear equivalence on `Fin n → R` over a semiring `R` and unit
`c : Rˣ`, sending `(v_0, …, v_{n-1})` to `(v_{n-1} * c, v_0, …, v_{n-2})` (identity on `Fin 0`).
Multiplying on the right by `(c : R)` makes `constacyclicShiftEquiv` left `R`-linear over an
arbitrary (possibly non-commutative) semiring `R`. -/
def constacyclicShiftEquiv (R : Type*) [Semiring R] (n : ℕ) (c : Rˣ) :
    (Fin n → R) ≃ₗ[R] (Fin n → R) where
  toFun v i :=
    if (i : ℕ) = 0 then v ((cyclicShiftPerm n).symm i) * (c : R)
    else v ((cyclicShiftPerm n).symm i)
  invFun v j :=
    if (cyclicShiftPerm n j : ℕ) = 0 then v (cyclicShiftPerm n j) * ((c⁻¹ : Rˣ) : R)
    else v (cyclicShiftPerm n j)
  map_add' u v := funext fun i ↦ by
    simp only [Pi.add_apply]; split_ifs
    · exact add_mul _ _ _
    · rfl
  map_smul' a v := funext fun i ↦ by
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; split_ifs
    · exact mul_assoc _ _ _
    · rfl
  left_inv v := funext fun j ↦ by
    dsimp only; split_ifs with h
    · rw [Equiv.symm_apply_apply, mul_assoc, Units.mul_inv, mul_one]
    · exact congrArg v (Equiv.symm_apply_apply _ j)
  right_inv v := funext fun i ↦ by
    dsimp only; rw [Equiv.apply_symm_apply]; split_ifs with h
    · rw [mul_assoc, Units.inv_mul, mul_one]
    · rfl

/-- Defining equation for `constacyclicShiftEquiv`. -/
theorem constacyclicShiftEquiv_def (R : Type*) [Semiring R] (n : ℕ) (c : Rˣ) :
    constacyclicShiftEquiv R n c =
      { toFun := fun v i ↦
          if (i : ℕ) = 0 then v ((cyclicShiftPerm n).symm i) * (c : R)
          else v ((cyclicShiftPerm n).symm i)
        invFun := fun v j ↦
          if (cyclicShiftPerm n j : ℕ) = 0 then v (cyclicShiftPerm n j) * ((c⁻¹ : Rˣ) : R)
          else v (cyclicShiftPerm n j)
        map_add' := (constacyclicShiftEquiv R n c).map_add'
        map_smul' := (constacyclicShiftEquiv R n c).map_smul'
        left_inv := (constacyclicShiftEquiv R n c).left_inv
        right_inv := (constacyclicShiftEquiv R n c).right_inv } := (rfl)

/-- Coordinate evaluation of `constacyclicShiftEquiv R n c`. -/
@[simp, grind =]
theorem constacyclicShiftEquiv_apply {R : Type*} [Semiring R] (n : ℕ) (c : Rˣ) (v : Fin n → R)
    (i : Fin n) :
    constacyclicShiftEquiv R n c v i =
      if (i : ℕ) = 0 then v ((cyclicShiftPerm n).symm i) * (c : R)
      else v ((cyclicShiftPerm n).symm i) := (rfl)

/-- Coordinate evaluation of `(constacyclicShiftEquiv R n c).symm`. -/
@[simp, grind =]
theorem constacyclicShiftEquiv_symm_apply {R : Type*} [Semiring R] (n : ℕ) (c : Rˣ)
    (v : Fin n → R) (j : Fin n) :
    (constacyclicShiftEquiv R n c).symm v j =
      if (cyclicShiftPerm n j : ℕ) = 0 then v (cyclicShiftPerm n j) * ((c⁻¹ : Rˣ) : R)
      else v (cyclicShiftPerm n j) := (rfl)

/-- At `c = 1`, `constacyclicShiftEquiv R n 1` equals `cyclicShiftEquiv R n`. -/
@[simp, grind =]
theorem constacyclicShiftEquiv_one (R : Type*) [Semiring R] (n : ℕ) :
    constacyclicShiftEquiv R n 1 = cyclicShiftEquiv R n := by ext v i; simp

/-- The right `c`-constacyclic shift linear endomorphism on `Fin n → R`. -/
def constacyclicShift (R : Type*) [Semiring R] (n : ℕ) (c : Rˣ) :
    (Fin n → R) →ₗ[R] (Fin n → R) :=
  (constacyclicShiftEquiv R n c).toLinearMap

/-- Defining equation for `constacyclicShift`. -/
theorem constacyclicShift_def (R : Type*) [Semiring R] (n : ℕ) (c : Rˣ) :
    constacyclicShift R n c = (constacyclicShiftEquiv R n c).toLinearMap := (rfl)

/-- Coordinate evaluation of `constacyclicShift R n c`. -/
@[simp, grind =]
theorem constacyclicShift_apply {R : Type*} [Semiring R] (n : ℕ) (c : Rˣ) (v : Fin n → R)
    (i : Fin n) :
    constacyclicShift R n c v i =
      if (i : ℕ) = 0 then v ((cyclicShiftPerm n).symm i) * (c : R)
      else v ((cyclicShiftPerm n).symm i) := (rfl)

/-- At `c = 1`, `constacyclicShift R n 1` equals `cyclicShift R n`. -/
@[simp, grind =]
theorem constacyclicShift_one (R : Type*) [Semiring R] (n : ℕ) :
    constacyclicShift R n 1 = cyclicShift R n := by ext v i; simp

end ConstacyclicShiftExplicit

section ConstacyclicShiftSemiring

variable {R : Type*} [Semiring R]

/-- At coordinate `0`, `constacyclicShift R (m + 1) c v` equals `v (Fin.last m) * c`. -/
theorem constacyclicShift_apply_zero {m : ℕ} (c : Rˣ) (v : Fin (m + 1) → R) :
    constacyclicShift R (m + 1) c v 0 = v (Fin.last m) * (c : R) := by simp

/-- At coordinate `i.succ`, `constacyclicShift R (m + 1) c v` equals `v i.castSucc`. -/
theorem constacyclicShift_apply_succ {m : ℕ} (c : Rˣ) (v : Fin (m + 1) → R) (i : Fin m) :
    constacyclicShift R (m + 1) c v i.succ = v i.castSucc := by simp

private lemma cyclicShiftPerm_pow_val {n : ℕ} [NeZero n] (k : ℕ) (j : Fin n) :
    (((cyclicShiftPerm n) ^ k) j : ℕ) = ((j : ℕ) + k) % n := by
  induction k with
  | zero => simp [Nat.mod_eq_of_lt j.isLt]
  | succ k ih =>
    rw [pow_succ', Equiv.Perm.mul_apply, cyclicShiftPerm_apply_val, ih, Nat.mod_add_mod,
      Nat.add_assoc]

/-- Shifted-coordinate formula for the `k`-th iterate of `constacyclicShiftEquiv R n c` (`n ≠ 0`):
evaluating at `((cyclicShiftPerm n) ^ k) j` multiplies `v j` on the right by `c ^ ((j + k) / n)`.
-/
theorem constacyclicShiftEquiv_pow_apply_shift {n : ℕ} [NeZero n] (c : Rˣ) (k : ℕ)
    (v : Fin n → R) (j : Fin n) :
    (((constacyclicShiftEquiv R n c) ^ k) v (((cyclicShiftPerm n) ^ k) j)) =
      v j * ((c ^ (((j : ℕ) + k) / n) : Rˣ) : R) := by
  have hpos : 0 < n := NeZero.pos n
  induction k with
  | zero =>
    simp [Nat.div_eq_of_lt j.isLt]
  | succ k ih =>
    set x : Fin n := ((cyclicShiftPerm n) ^ k) j
    have hx_val : (x : ℕ) = ((j : ℕ) + k) % n := cyclicShiftPerm_pow_val k j
    have hstep_perm : ((cyclicShiftPerm n) ^ (k + 1)) j = cyclicShiftPerm n x := by
      rw [pow_succ', Equiv.Perm.mul_apply]
    rw [hstep_perm, pow_succ', mul_apply_eq_comp, constacyclicShiftEquiv_apply,
      Equiv.symm_apply_apply, ih]
    have hdiv_mod := Nat.div_add_mod ((j : ℕ) + k) n
    rw [← hx_val] at hdiv_mod
    have hy_val : (cyclicShiftPerm n x : ℕ) = ((x : ℕ) + 1) % n := cyclicShiftPerm_apply_val x
    split_ifs with hy0
    · have hx_add : (x : ℕ) + 1 = n := by
        have hlt : (x : ℕ) < n := x.isLt
        obtain ⟨q, hq⟩ := Nat.dvd_of_mod_eq_zero (hy_val.symm.trans hy0)
        rcases q with _ | _ | q
        · omega
        · omega
        · have : n * 2 ≤ n * (q + 1 + 1) := Nat.mul_le_mul_left n (by omega)
          omega
      have hcomm : n * (((j : ℕ) + k) / n) = (((j : ℕ) + k) / n) * n := Nat.mul_comm _ _
      have heq : (j : ℕ) + (k + 1) = (((j : ℕ) + k) / n + 1) * n := by
        rw [Nat.succ_mul]; omega
      rw [heq, Nat.mul_div_cancel _ hpos, pow_succ, Units.val_mul, mul_assoc]
    · have hx_lt : (x : ℕ) + 1 < n := by
        have hlt : (x : ℕ) < n := x.isLt
        by_contra hge
        exact hy0 (by rw [hy_val, show (x : ℕ) + 1 = n by omega, Nat.mod_self])
      have hcomm : n * (((j : ℕ) + k) / n) = (((j : ℕ) + k) / n) * n := Nat.mul_comm _ _
      have heq : (j : ℕ) + (k + 1) = ((x : ℕ) + 1) + (((j : ℕ) + k) / n) * n := by omega
      rw [heq, Nat.add_mul_div_right _ _ hpos, Nat.div_eq_of_lt hx_lt, zero_add]

/-- Explicit coordinate formula for the `k`-th iterate of `constacyclicShiftEquiv R n c` (`n ≠ 0`).
-/
theorem constacyclicShiftEquiv_pow_apply {n : ℕ} [NeZero n] (c : Rˣ) (k : ℕ) (v : Fin n → R)
    (i : Fin n) :
    (((constacyclicShiftEquiv R n c) ^ k) v i) =
      v (((cyclicShiftPerm n) ^ k).symm i) * ((c ^ (((n - 1 - (i : ℕ)) + k) / n) : Rˣ) : R) := by
  have hpos : 0 < n := NeZero.pos n
  let j : Fin n := ((cyclicShiftPerm n) ^ k).symm i
  have hj_eq : ((cyclicShiftPerm n) ^ k) j = i := Equiv.apply_symm_apply _ i
  have hshift := constacyclicShiftEquiv_pow_apply_shift c k v j
  rw [hj_eq] at hshift
  rw [hshift]
  have hmod : ((j : ℕ) + k) % n = (i : ℕ) := by
    rw [← cyclicShiftPerm_pow_val k j, hj_eq]
  have hdiv_mod := Nat.div_add_mod ((j : ℕ) + k) n
  rw [hmod] at hdiv_mod
  have hi_lt : (i : ℕ) < n := i.isLt
  have hj_lt : (j : ℕ) < n := j.isLt
  set q : ℕ := ((j : ℕ) + k) / n
  have hqn : n * q + (i : ℕ) = (j : ℕ) + k := hdiv_mod
  have hcomm : n * q = q * n := Nat.mul_comm n q
  have heq : (n - 1 - (i : ℕ)) + k = (n - 1 - (j : ℕ)) + q * n := by omega
  have hj_sub_lt : n - 1 - (j : ℕ) < n :=
    Nat.lt_of_le_of_lt (Nat.sub_le _ _) (Nat.sub_lt hpos Nat.one_pos)
  have hdiv_eq : ((n - 1 - (i : ℕ)) + k) / n = q := by
    rw [heq, Nat.add_mul_div_right _ _ hpos, Nat.div_eq_of_lt hj_sub_lt, zero_add]
  rw [hdiv_eq]

/-- The `n`-th power of `constacyclicShiftEquiv R n c` multiplies every coordinate on the right by
`(c : R)`. -/
@[simp, grind =]
theorem constacyclicShiftEquiv_pow_self (n : ℕ) (c : Rˣ) (v : Fin n → R) (i : Fin n) :
    (((constacyclicShiftEquiv R n c) ^ n) v i) = v i * (c : R) := by
  rcases n with _ | m
  · exact Fin.elim0 i
  · rw [constacyclicShiftEquiv_pow_apply, cyclicShiftPerm_pow_self]
    have hsymm : ((1 : Equiv.Perm (Fin (m + 1))).symm i) = i := rfl
    rw [hsymm]
    have hlt : m + 1 - 1 - (i : ℕ) < m + 1 := by omega
    rw [Nat.add_div_right _ (Nat.succ_pos m), Nat.div_eq_of_lt hlt, zero_add, pow_one]

/-- The `(m * n)`-th power of `constacyclicShiftEquiv R n c` multiplies every coordinate on the
right by `(c ^ m : R)`. -/
theorem constacyclicShiftEquiv_pow_mul (m n : ℕ) (c : Rˣ) (v : Fin n → R) (i : Fin n) :
    (((constacyclicShiftEquiv R n c) ^ (m * n)) v i) = v i * ((c ^ m : Rˣ) : R) := by
  induction m generalizing v with
  | zero => simp
  | succ m ih =>
    rw [Nat.succ_mul, add_comm, pow_add, mul_apply_eq_comp, constacyclicShiftEquiv_pow_self, ih,
      mul_assoc, ← Units.val_mul, ← pow_succ]

end ConstacyclicShiftSemiring

section ConstacyclicShiftOrder

/-- Raising `constacyclicShiftEquiv R n c` to `orderOf c * n` yields the identity equivalence. -/
@[simp]
theorem constacyclicShiftEquiv_pow_orderOf_mul (R : Type*) [Semiring R] (n : ℕ) (c : Rˣ) :
    (constacyclicShiftEquiv R n c) ^ (orderOf c * n) = 1 := by
  ext v i
  rw [constacyclicShiftEquiv_pow_mul, pow_orderOf_eq_one, Units.val_one, mul_one]
  rfl

/-- Over a nontrivial semiring `R` with `n ≠ 0`, `(constacyclicShiftEquiv R n c) ^ k = 1` holds if
and only if `n ∣ k` and `c ^ (k / n) = 1`. -/
theorem constacyclicShiftEquiv_pow_eq_one_iff {R : Type*} [Semiring R] [Nontrivial R] {n : ℕ}
    [NeZero n] {c : Rˣ} {k : ℕ} :
    (constacyclicShiftEquiv R n c) ^ k = 1 ↔ n ∣ k ∧ c ^ (k / n) = 1 := by
  have hpos : 0 < n := NeZero.pos n
  constructor
  · intro hk
    let j0 : Fin n := ⟨0, hpos⟩
    let e0 : Fin n → R := fun x ↦ if (x : ℕ) = 0 then 1 else 0
    have heval := congrFun (LinearEquiv.congr_fun hk e0) (((cyclicShiftPerm n) ^ k) j0)
    rw [constacyclicShiftEquiv_pow_apply_shift] at heval
    change 1 * ((c ^ ((0 + k) / n) : Rˣ) : R) = e0 (((cyclicShiftPerm n) ^ k) j0) at heval
    rw [one_mul, zero_add] at heval
    have hmod_zero : (((cyclicShiftPerm n) ^ k) j0 : ℕ) = 0 := by
      by_contra hne
      have he0_ne : e0 (((cyclicShiftPerm n) ^ k) j0) = 0 := by dsimp only [e0]; split_ifs; rfl
      rw [he0_ne] at heval
      exact (Units.ne_zero (c ^ (k / n))) heval
    have hdvd : n ∣ k := by
      rw [cyclicShiftPerm_pow_val, show (j0 : ℕ) = 0 from rfl, zero_add] at hmod_zero
      exact Nat.dvd_of_mod_eq_zero hmod_zero
    have he0_lhs : e0 (((cyclicShiftPerm n) ^ k) j0) = 1 := by dsimp only [e0]; split_ifs; rfl
    rw [he0_lhs] at heval
    exact ⟨hdvd, Units.ext heval⟩
  · rintro ⟨hdvd, hc⟩
    ext v i
    rw [← Nat.div_mul_cancel hdvd, constacyclicShiftEquiv_pow_mul, hc, Units.val_one, mul_one]
    rfl

/-- Over a nontrivial semiring `R` with `n ≠ 0`, the multiplicative order of
`constacyclicShiftEquiv R n c` equals `orderOf c * n`. -/
@[simp]
theorem orderOf_constacyclicShiftEquiv (R : Type*) [Semiring R] [Nontrivial R] (n : ℕ) [NeZero n]
    (c : Rˣ) :
    orderOf (constacyclicShiftEquiv R n c) = orderOf c * n := by
  have hpos : 0 < n := NeZero.pos n
  have hdiv_pos_of : ∀ {m : ℕ}, 0 < m → n ∣ m → 0 < m / n := fun {m} hm hdvd ↦ by
    have hmul := Nat.div_mul_cancel hdvd
    rcases Nat.eq_zero_or_pos (m / n) with h0 | hp
    · rw [h0, zero_mul] at hmul; omega
    · exact hp
  by_cases hc : 0 < orderOf c
  · refine orderOf_eq_iff (Nat.mul_pos hc hpos) |>.mpr
      ⟨constacyclicShiftEquiv_pow_orderOf_mul R n c, fun m hm_lt hm_pos hpow ↦ ?_⟩
    obtain ⟨hdvd, hcm⟩ := constacyclicShiftEquiv_pow_eq_one_iff.mp hpow
    exact pow_ne_one_of_lt_orderOf (hdiv_pos_of hm_pos hdvd).ne'
      ((Nat.mul_lt_mul_right hpos).mp ((Nat.div_mul_cancel hdvd).symm ▸ hm_lt)) hcm
  · have hc0 : orderOf c = 0 := Nat.eq_zero_of_not_pos hc
    rw [hc0, zero_mul, orderOf_eq_zero_iff']
    intro m hm_pos hpow
    obtain ⟨hdvd, hcm⟩ := constacyclicShiftEquiv_pow_eq_one_iff.mp hpow
    exact orderOf_eq_zero_iff'.mp hc0 (m / n) (hdiv_pos_of hm_pos hdvd) hcm

end ConstacyclicShiftOrder

/-- Over a commutative ring `R` with `n ≠ 0`, applying `constacyclicShift R n c` multiplies
`codewordToPoly v` by `X` modulo `X ^ n - C (c : R)`. -/
theorem codewordToPoly_constacyclicShift {R : Type*} [CommRing R] {n : ℕ} [NeZero n] (c : Rˣ)
    (v : Fin n → R) :
    codewordToPoly (constacyclicShift R n c v) =
      X * codewordToPoly v -
        C (v ⟨n - 1, Nat.sub_lt (NeZero.pos n) Nat.one_pos⟩) * (X ^ n - C (c : R)) := by
  have hpos : 0 < n := NeZero.pos n
  set lastIdx : Fin n := ⟨n - 1, Nat.sub_lt hpos Nat.one_pos⟩
  have hdiff :
      codewordToPoly (constacyclicShift R n c v - cyclicShift R n v) =
        C (v lastIdx * ((c : R) - 1)) := by
    have hdeg_c : (C (v lastIdx * ((c : R) - 1))).degree < (n : WithBot ℕ) :=
      degree_C_le.trans_lt (WithBot.coe_lt_coe.mpr hpos)
    rw [← codewordToPoly_polyToCodeword_of_degree_lt hdeg_c]
    congr 1
    ext i
    rw [Pi.sub_apply, constacyclicShift_apply, cyclicShift_apply, polyToCodeword_apply, coeff_C]
    split_ifs with hi0
    · have hsymm : (cyclicShiftPerm n).symm i = lastIdx := by
        refine Fin.ext ?_
        rw [cyclicShiftPerm_symm_apply_val, hi0, zero_add, Nat.mod_eq_of_lt lastIdx.isLt]
      rw [hsymm]
      ring
    · exact sub_self _
  have hlin : codewordToPoly (constacyclicShift R n c v) =
      codewordToPoly (cyclicShift R n v) +
        codewordToPoly (constacyclicShift R n c v - cyclicShift R n v) := by
    rw [← map_add, add_sub_cancel]
  rw [hlin, codewordToPoly_cyclicShift, hdiff, C.map_mul, map_sub C (c : R) 1, map_one]
  ring

/-! ### Twisted and scaled fixed-point subspaces -/

section ScaledFixedSubspace

/-- The **scaled fixed-point subspace**
`{v : Fin n → F | t • (constacyclicShiftEquiv F n c ^ i) v = v}` over a field `F`, attached to
block length `n`, shift unit `c : Fˣ`, scale `t : Fˣ`, and shift exponent `i : ℕ`. -/
def constacyclicScaledFixedSubspace (F : Type*) [Field F] (n : ℕ) (c t : Fˣ) (i : ℕ) :
    Submodule F (Fin n → F) where
  carrier := {v : Fin n → F | (t : F) • (((constacyclicShiftEquiv F n c) ^ i) v) = v}
  zero_mem' := by simp
  add_mem' {u v} hu hv := by
    rw [Set.mem_ofPred_eq] at hu hv ⊢
    rw [map_add, smul_add, hu, hv]
  smul_mem' a {v} hv := by
    rw [Set.mem_ofPred_eq] at hv ⊢
    rw [LinearEquiv.map_smul, smul_comm, hv]

/-- Defining equation for `constacyclicScaledFixedSubspace`. -/
theorem constacyclicScaledFixedSubspace_def (F : Type*) [Field F] (n : ℕ) (c t : Fˣ) (i : ℕ) :
    constacyclicScaledFixedSubspace F n c t i =
      { carrier := {v : Fin n → F | (t : F) • (((constacyclicShiftEquiv F n c) ^ i) v) = v}
        zero_mem' := (constacyclicScaledFixedSubspace F n c t i).zero_mem'
        add_mem' := (constacyclicScaledFixedSubspace F n c t i).add_mem'
        smul_mem' := (constacyclicScaledFixedSubspace F n c t i).smul_mem' } := (rfl)

/-- Membership in `constacyclicScaledFixedSubspace F n c t i`. -/
@[simp, grind =]
theorem mem_constacyclicScaledFixedSubspace {F : Type*} [Field F] {n : ℕ} {c t : Fˣ} {i : ℕ}
    {v : Fin n → F} :
    v ∈ constacyclicScaledFixedSubspace F n c t i ↔
      (t : F) • (((constacyclicShiftEquiv F n c) ^ i) v) = v := Iff.rfl

/-- Canonical `Fintype` instance on `constacyclicScaledFixedSubspace F n c t i` over a finite field
`F`. -/
noncomputable instance instFintypeConstacyclicScaledFixedSubspace (F : Type*) [Field F] [Fintype F]
    (n : ℕ) (c t : Fˣ) (i : ℕ) :
    Fintype (constacyclicScaledFixedSubspace F n c t i) :=
  Fintype.ofFinite (constacyclicScaledFixedSubspace F n c t i)

private lemma scaledFixed_iterate_smul {F : Type*} [Field F] {n : ℕ} {c t : Fˣ} {i : ℕ}
    {v : Fin n → F} (hv : v ∈ constacyclicScaledFixedSubspace F n c t i) (s : ℕ) :
    ((t ^ s : Fˣ) : F) • (((constacyclicShiftEquiv F n c) ^ (s * i)) v) = v := by
  rw [mem_constacyclicScaledFixedSubspace] at hv
  induction s with
  | zero => simp
  | succ s ih =>
    have hexp : (s + 1) * i = i + s * i := by ring
    rw [pow_succ' t s, Units.val_mul, mul_smul, hexp, pow_add, mul_apply_eq_comp,
      ← LinearEquiv.map_smul, ih, hv]

private lemma scaledFixed_coord_orbit {F : Type*} [Field F] {n : ℕ} [NeZero n] {c t : Fˣ} {i : ℕ}
    {v : Fin n → F} (hv : v ∈ constacyclicScaledFixedSubspace F n c t i) (s : ℕ) (j : Fin n) :
    v (((cyclicShiftPerm n) ^ (s * i)) j) =
      ((t ^ s * c ^ (((j : ℕ) + s * i) / n) : Fˣ) : F) * v j := by
  have hiter := congrFun (scaledFixed_iterate_smul hv s) (((cyclicShiftPerm n) ^ (s * i)) j)
  rw [Pi.smul_apply, smul_eq_mul, constacyclicShiftEquiv_pow_apply_shift] at hiter
  rw [← hiter, Units.val_mul]
  ring

private lemma add_mul_mod_and_div_of_lt_gcd {n g m : ℕ} [NeZero n] (hm_pos : 0 < m)
    (hm_mul : m * g = n) {r : ℕ} (hr : r < g) (a : ℕ) :
    (r + a * g) % n = r + (a % m) * g ∧ (r + a * g) / n = a / m := by
  have hpos : 0 < n := NeZero.pos n
  have hdiv_mod := Nat.div_add_mod a m
  have hlt : r + (a % m) * g < n := by
    calc
      r + (a % m) * g < g + (a % m) * g := Nat.add_lt_add_right hr _
      _ = (a % m + 1) * g := by ring
      _ ≤ m * g := Nat.mul_le_mul_right g (Nat.mod_lt a hm_pos)
      _ = n := hm_mul
  have heq : r + a * g = (r + (a % m) * g) + (a / m) * n := by
    calc
      r + a * g = r + (m * (a / m) + a % m) * g := by rw [hdiv_mod]
      _ = (r + (a % m) * g) + (a / m) * (m * g) := by ring
      _ = (r + (a % m) * g) + (a / m) * n := by rw [hm_mul]
  exact ⟨by rw [heq, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hlt],
    by rw [heq, Nat.add_mul_div_right _ _ hpos, Nat.div_eq_of_lt hlt, zero_add]⟩

private lemma coprime_div_gcd {n i : ℕ} (hg_pos : 0 < Nat.gcd n i) :
    Nat.Coprime (n / Nat.gcd n i) (i / Nat.gcd n i) := by
  set g := Nat.gcd n i
  set k := Nat.gcd (n / g) (i / g)
  have hkn : k * g ∣ n := by
    rw [← Nat.div_mul_cancel (Nat.gcd_dvd_left n i)]
    exact Nat.mul_dvd_mul_right (Nat.gcd_dvd_left _ _) g
  have hki : k * g ∣ i := by
    rw [← Nat.div_mul_cancel (Nat.gcd_dvd_right n i)]
    exact Nat.mul_dvd_mul_right (Nat.gcd_dvd_right _ _) g
  have hkg : k * g ∣ 1 * g := by rw [one_mul]; exact Nat.dvd_gcd hkn hki
  exact Nat.eq_one_of_dvd_one ((Nat.mul_dvd_mul_iff_right hg_pos).mp hkg)

private noncomputable def mulModEquiv {m d : ℕ} (hm_pos : 0 < m) (hcop : Nat.Coprime m d) :
    Fin m ≃ Fin m :=
  Equiv.ofBijective (fun s : Fin m ↦ ⟨(s.val * d) % m, Nat.mod_lt _ hm_pos⟩) <|
    Finite.injective_iff_bijective.mp fun s₁ s₂ hs ↦ Fin.ext <| by
      simpa only [Nat.ModEq, Nat.mod_eq_of_lt s₁.isLt, Nat.mod_eq_of_lt s₂.isLt] using
        Nat.ModEq.cancel_right_of_coprime hcop (congrArg Fin.val hs)

private lemma coord_eq_shiftPerm_pow {n i g m d : ℕ} [NeZero n] (hg_pos : 0 < g) (hg_le : g ≤ n)
    (hm_pos : 0 < m) (hm_mul : m * g = n) (hd_mul : d * g = i) (z : Fin n) {s : ℕ}
    (hs_mod : (s * d) % m = (z : ℕ) / g) :
    z = ((cyclicShiftPerm n) ^ (s * i)) ⟨(z : ℕ) % g, lt_of_lt_of_le (Nat.mod_lt _ hg_pos) hg_le⟩ :=
  Fin.ext <| by
    have hsi : s * i = (s * d) * g := by rw [← hd_mul, mul_assoc]
    rw [cyclicShiftPerm_pow_val, hsi,
      (add_mul_mod_and_div_of_lt_gcd hm_pos hm_mul (Nat.mod_lt _ hg_pos) (s * d)).1, hs_mod]
    change (z : ℕ) = (z : ℕ) % g + ((z : ℕ) / g) * g
    rw [mul_comm, Nat.mod_add_div]

private lemma exists_mem_scaledFixed_eq_res {F : Type*} [Field F] {n : ℕ} [NeZero n] {c t : Fˣ}
    {i : ℕ} (h : t ^ (n / Nat.gcd n i) * c ^ (i / Nat.gcd n i) = 1) (w : Fin (Nat.gcd n i) → F) :
    ∃ v : constacyclicScaledFixedSubspace F n c t i,
      (fun r : Fin (Nat.gcd n i) ↦
        v.val ⟨r.val, lt_of_lt_of_le r.isLt (Nat.le_of_dvd (NeZero.pos n)
            (Nat.gcd_dvd_left n i))⟩) =
      w := by
  have hpos : 0 < n := NeZero.pos n
  let g : ℕ := Nat.gcd n i
  have hg_pos : 0 < g := Nat.gcd_pos_of_pos_left i hpos
  have hg_le : g ≤ n := Nat.le_of_dvd hpos (Nat.gcd_dvd_left n i)
  let m : ℕ := n / g
  let d : ℕ := i / g
  have hm_mul : m * g = n := Nat.div_mul_cancel (Nat.gcd_dvd_left n i)
  have hd_mul : d * g = i := Nat.div_mul_cancel (Nat.gcd_dvd_right n i)
  have hm_pos : 0 < m := by
    rcases Nat.eq_zero_or_pos m with hm0 | hmp
    · rw [hm0, zero_mul] at hm_mul; omega
    · exact hmp
  let eMod : Fin m ≃ Fin m := mulModEquiv hm_pos (coprime_div_gcd hg_pos)
  let sOf : Fin n → Fin m := fun x ↦
    eMod.symm ⟨(x : ℕ) / g, (Nat.div_lt_iff_lt_mul hg_pos).mpr (hm_mul.symm ▸ x.isLt)⟩
  let v : Fin n → F := fun x ↦
    ((t ^ (sOf x).val * c ^
        (((sOf x).val * d) / m) : Fˣ) : F) * w ⟨(x : ℕ) % g, Nat.mod_lt _ hg_pos⟩
  have hv_orbit : ∀ (s : ℕ) (r : Fin g),
      v (((cyclicShiftPerm n) ^ (s * i)) ⟨r.val, lt_of_lt_of_le r.isLt hg_le⟩) =
        ((t ^ s * c ^ ((r.val + s * i) / n) : Fˣ) : F) * w r := by
    intro s r
    set rFin : Fin n := ⟨r.val, lt_of_lt_of_le r.isLt hg_le⟩
    set x : Fin n := ((cyclicShiftPerm n) ^ (s * i)) rFin
    have hsi : s * i = (s * d) * g := by rw [← hd_mul, mul_assoc]
    let s0 : Fin m := ⟨s % m, Nat.mod_lt _ hm_pos⟩
    have hsd : s * d = s0.val * d + ((s / m) * d) * m := by
      calc
        s * d = (m * (s / m) + s % m) * d := by rw [Nat.div_add_mod s m]
        _ = s0.val * d + ((s / m) * d) * m := by ring
    have hx_val : (x : ℕ) = r.val + ((s0.val * d) % m) * g := by
      rw [cyclicShiftPerm_pow_val, show (rFin : ℕ) = r.val from rfl, hsi,
        (add_mul_mod_and_div_of_lt_gcd hm_pos hm_mul r.isLt (s * d)).1, hsd,
        Nat.add_mul_mod_self_right]
    have hx_mod_g : (x : ℕ) % g = r.val := by
      rw [hx_val, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt r.isLt]
    have hx_div_g : (x : ℕ) / g = (s0.val * d) % m := by
      rw [hx_val, Nat.add_mul_div_right _ _ hg_pos, Nat.div_eq_of_lt r.isLt, zero_add]
    have hsOf_x : sOf x = s0 := by
      have hfin : (⟨(x : ℕ) / g, (Nat.div_lt_iff_lt_mul hg_pos).mpr (hm_mul.symm ▸ x.isLt)⟩ :
          Fin m) = eMod s0 := Fin.ext hx_div_g
      simpa only [sOf, hfin] using eMod.symm_apply_apply s0
    have hr_ext : (⟨(x : ℕ) % g, Nat.mod_lt _ hg_pos⟩ : Fin g) = r := Fin.ext hx_mod_g
    have hdiv_eq : (r.val + s * i) / n = (s0.val * d) / m + (s / m) * d := by
      rw [hsi, (add_mul_mod_and_div_of_lt_gcd hm_pos hm_mul r.isLt (s * d)).2, hsd,
        Nat.add_mul_div_right _ _ hm_pos]
    have hunit_eq : t ^ s * c ^ ((r.val + s * i) / n) = t ^ s0.val * c ^ ((s0.val * d) / m) := by
      have hs_decomp : s = m * (s / m) + s0.val := (Nat.div_add_mod s m).symm
      calc
        t ^ s * c ^ ((r.val + s * i) / n)
            = t ^ (m * (s / m) + s0.val) * c ^ ((s0.val * d) / m + (s / m) * d) := by
              rw [hdiv_eq]; nth_rw 1 [hs_decomp]
        _ = (t ^ m * c ^ d) ^ (s / m) * (t ^ s0.val * c ^ ((s0.val * d) / m)) := by
              apply Units.ext
              simp only [Units.val_mul, Units.val_pow_eq_pow_val, pow_add, pow_mul]; ring
        _ = t ^ s0.val * c ^ ((s0.val * d) / m) := by rw [h, one_pow, one_mul]
    change ((t ^ (sOf x).val * c ^ (((sOf x).val * d) / m) : Fˣ) : F) *
        w ⟨(x : ℕ) % g, Nat.mod_lt _ hg_pos⟩ = _
    rw [hsOf_x, hr_ext, hunit_eq]
  have hv_mem : v ∈ constacyclicScaledFixedSubspace F n c t i := by
    rw [mem_constacyclicScaledFixedSubspace]
    ext y
    set z : Fin n := ((cyclicShiftPerm n) ^ i).symm y
    have hy_eq : y = ((cyclicShiftPerm n) ^ i) z := (Equiv.apply_symm_apply _ y).symm
    let r : Fin g := ⟨(z : ℕ) % g, Nat.mod_lt _ hg_pos⟩
    let rFin : Fin n := ⟨r.val, lt_of_lt_of_le r.isLt hg_le⟩
    let s : ℕ := (sOf z).val
    have hz_eq : z = ((cyclicShiftPerm n) ^ (s * i)) rFin :=
      coord_eq_shiftPerm_pow hg_pos hg_le hm_pos hm_mul hd_mul z
        (congrArg Fin.val (eMod.apply_symm_apply _))
    have hy_orbit : y = ((cyclicShiftPerm n) ^ ((s + 1) * i)) rFin := by
      rw [hy_eq, hz_eq, Nat.succ_mul, add_comm, pow_add, Equiv.Perm.mul_apply]
    rw [hy_eq, Pi.smul_apply, smul_eq_mul, constacyclicShiftEquiv_pow_apply_shift, ← hy_eq,
      hy_orbit, hv_orbit (s + 1) r, hz_eq, hv_orbit s r]
    have hz_val : (((cyclicShiftPerm n) ^ (s * i)) rFin : ℕ) = (r.val + s * i) % n :=
      cyclicShiftPerm_pow_val (s * i) rFin
    have hdiv_combine :
        (r.val + s * i) / n + (((r.val + s * i) % n) + i) / n = (r.val + (s + 1) * i) / n := by
      set A : ℕ := r.val + s * i
      have hA : A + i = ((A % n) + i) + (A / n) * n := by
        have := Nat.div_add_mod A n
        have hcomm : n * (A / n) = (A / n) * n := Nat.mul_comm _ _
        omega
      rw [show r.val + (s + 1) * i = A + i by ring, hA, Nat.add_mul_div_right _ _ hpos, add_comm]
    rw [hz_val, ← hdiv_combine]
    simp only [Units.val_mul, Units.val_pow_eq_pow_val, pow_add, pow_one]; ring
  refine ⟨⟨v, hv_mem⟩, funext fun r ↦ ?_⟩
  have hr_lt_n : r.val < n := lt_of_lt_of_le r.isLt hg_le
  simpa only [zero_mul, pow_zero, Equiv.Perm.one_apply, add_zero, Nat.div_eq_of_lt hr_lt_n,
    one_mul, Units.val_one] using hv_orbit 0 r

/-- When `t ^ (n / Nat.gcd n i) * c ^ (i / Nat.gcd n i) = 1` (`n ≠ 0`), restricting each codeword in
`constacyclicScaledFixedSubspace F n c t i` to its first `Nat.gcd n i` coordinates is bijective. -/
theorem constacyclicScaledFixed_bijective {F : Type*} [Field F] {n : ℕ} [NeZero n]
    {c t : Fˣ} {i : ℕ} (h : t ^ (n / Nat.gcd n i) * c ^ (i / Nat.gcd n i) = 1) :
    Function.Bijective
      (fun (v : constacyclicScaledFixedSubspace F n c t i) (r : Fin (Nat.gcd n i)) ↦
        v.val ⟨r.val, lt_of_lt_of_le r.isLt (Nat.le_of_dvd (NeZero.pos n)
            (Nat.gcd_dvd_left n i))⟩) := by
  have hpos : 0 < n := NeZero.pos n
  let g : ℕ := Nat.gcd n i
  have hg_pos : 0 < g := Nat.gcd_pos_of_pos_left i hpos
  have hg_le : g ≤ n := Nat.le_of_dvd hpos (Nat.gcd_dvd_left n i)
  let m : ℕ := n / g
  let d : ℕ := i / g
  have hm_mul : m * g = n := Nat.div_mul_cancel (Nat.gcd_dvd_left n i)
  have hd_mul : d * g = i := Nat.div_mul_cancel (Nat.gcd_dvd_right n i)
  have hm_pos : 0 < m := by
    rcases Nat.eq_zero_or_pos m with hm0 | hmp
    · rw [hm0, zero_mul] at hm_mul; omega
    · exact hmp
  let eMod : Fin m ≃ Fin m := mulModEquiv hm_pos (coprime_div_gcd hg_pos)
  refine ⟨fun u₁ u₂ hu ↦ Subtype.ext (funext fun x ↦ ?_), exists_mem_scaledFixed_eq_res h⟩
  have hx_div_lt : (x : ℕ) / g < m := (Nat.div_lt_iff_lt_mul hg_pos).mpr (hm_mul.symm ▸ x.isLt)
  let r : Fin g := ⟨(x : ℕ) % g, Nat.mod_lt _ hg_pos⟩
  let rFin : Fin n := ⟨r.val, lt_of_lt_of_le r.isLt hg_le⟩
  let s : ℕ := (eMod.symm ⟨(x : ℕ) / g, hx_div_lt⟩).val
  have hx_eq : ((cyclicShiftPerm n) ^ (s * i)) rFin = x :=
    (coord_eq_shiftPerm_pow hg_pos hg_le hm_pos hm_mul hd_mul x
      (congrArg Fin.val (eMod.apply_symm_apply ⟨(x : ℕ) / g, hx_div_lt⟩))).symm
  have hr_eq : u₁.val rFin = u₂.val rFin := congrFun hu r
  rw [← hx_eq, scaledFixed_coord_orbit u₁.property s rFin, scaledFixed_coord_orbit u₂.property s
      rFin, hr_eq]

/-- When `t ^ (n / Nat.gcd n i) * c ^ (i / Nat.gcd n i) = 1` (`n ≠ 0`), restricting each codeword in
`constacyclicScaledFixedSubspace F n c t i` to its first `Nat.gcd n i` coordinates defines an
`F`-linear isomorphism onto `Fin (Nat.gcd n i) → F`. -/
noncomputable def constacyclicScaledFixedEquiv {F : Type*} [Field F] {n : ℕ} [NeZero n]
    {c t : Fˣ} {i : ℕ} (h : t ^ (n / Nat.gcd n i) * c ^ (i / Nat.gcd n i) = 1) :
    constacyclicScaledFixedSubspace F n c t i ≃ₗ[F] (Fin (Nat.gcd n i) → F) :=
  LinearEquiv.ofBijective
    { toFun := fun v r ↦
        v.val ⟨r.val, lt_of_lt_of_le r.isLt (Nat.le_of_dvd (NeZero.pos n) (Nat.gcd_dvd_left n i))⟩
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
    (constacyclicScaledFixed_bijective h)

/-- Coordinate evaluation of `constacyclicScaledFixedEquiv`. -/
@[simp, grind =]
theorem constacyclicScaledFixedEquiv_apply {F : Type*} [Field F] {n : ℕ} [NeZero n] {c t : Fˣ}
    {i : ℕ} (h : t ^ (n / Nat.gcd n i) * c ^ (i / Nat.gcd n i) = 1)
    (v : constacyclicScaledFixedSubspace F n c t i) (r : Fin (Nat.gcd n i)) :
    constacyclicScaledFixedEquiv h v r =
      v.val ⟨r.val, lt_of_lt_of_le r.isLt (Nat.le_of_dvd (NeZero.pos n) (Nat.gcd_dvd_left n i))⟩ :=
  (rfl)

/-- When `t ^ (n / Nat.gcd n i) * c ^ (i / Nat.gcd n i) = 1` (`n ≠ 0`), the dimension of
`constacyclicScaledFixedSubspace F n c t i` over `F` equals `Nat.gcd n i`. -/
theorem finrank_constacyclicScaledFixedSubspace_of_eq_one {F : Type*} [Field F] {n : ℕ} [NeZero n]
    {c t : Fˣ} {i : ℕ} (h : t ^ (n / Nat.gcd n i) * c ^ (i / Nat.gcd n i) = 1) :
    Module.finrank F (constacyclicScaledFixedSubspace F n c t i) = Nat.gcd n i := by
  rw [(constacyclicScaledFixedEquiv h).finrank_eq, Module.finrank_fin_fun]

/-- Over a finite field `F` (`n ≠ 0`), when `t ^ (n / Nat.gcd n i) * c ^ (i / Nat.gcd n i) = 1`,
`constacyclicScaledFixedSubspace F n c t i` has cardinality `Fintype.card F ^ Nat.gcd n i`. -/
theorem card_constacyclicScaledFixedSubspace_of_eq_one {F : Type*} [Field F] [Fintype F] {n : ℕ}
    [NeZero n] {c t : Fˣ} {i : ℕ} (h : t ^ (n / Nat.gcd n i) * c ^ (i / Nat.gcd n i) = 1) :
    Fintype.card (constacyclicScaledFixedSubspace F n c t i) =
      Fintype.card F ^ Nat.gcd n i := by
  simpa only [Fintype.card_pi, Finset.prod_const, Finset.card_univ, Fintype.card_fin] using
    Fintype.card_congr (constacyclicScaledFixedEquiv h).toEquiv

/-- When `t ^ (n / Nat.gcd n i) * c ^ (i / Nat.gcd n i) ≠ 1` (`n ≠ 0`),
`constacyclicScaledFixedSubspace F n c t i` is the zero subspace `⊥`. -/
theorem constacyclicScaledFixedSubspace_eq_bot_of_ne_one {F : Type*} [Field F] {n : ℕ} [NeZero n]
    {c t : Fˣ} {i : ℕ} (h : t ^ (n / Nat.gcd n i) * c ^ (i / Nat.gcd n i) ≠ 1) :
    constacyclicScaledFixedSubspace F n c t i = ⊥ := by
  have hpos : 0 < n := NeZero.pos n
  set g : ℕ := Nat.gcd n i
  set m : ℕ := n / g
  set d : ℕ := i / g
  have hm_mul : m * g = n := Nat.div_mul_cancel (Nat.gcd_dvd_left n i)
  have hd_mul : d * g = i := Nat.div_mul_cancel (Nat.gcd_dvd_right n i)
  have hmi : m * i = d * n := by
    calc
      m * i = m * (d * g) := by rw [hd_mul]
      _ = d * (m * g) := by ring
      _ = d * n := by rw [hm_mul]
  ext v
  rw [Submodule.mem_bot]
  refine ⟨fun hv ↦ funext fun j ↦ ?_, fun hv ↦ by simp [hv]⟩
  have horb := scaledFixed_coord_orbit hv m j
  have hperm_id : ((cyclicShiftPerm n) ^ (m * i)) j = j := by
    rw [hmi, mul_comm d n, pow_mul, cyclicShiftPerm_pow_self, one_pow, Equiv.Perm.one_apply]
  have hdiv_d : ((j : ℕ) + m * i) / n = d := by
    rw [hmi, Nat.add_mul_div_right _ _ hpos, Nat.div_eq_of_lt j.isLt, zero_add]
  rw [hperm_id, hdiv_d] at horb
  by_contra hj0
  apply h
  apply Units.ext
  exact mul_right_cancel₀ hj0 (horb.symm.trans (one_mul (v j)).symm)

/-- When `t ^ (n / Nat.gcd n i) * c ^ (i / Nat.gcd n i) ≠ 1` (`n ≠ 0`), the dimension of
`constacyclicScaledFixedSubspace F n c t i` over `F` equals `0`. -/
theorem finrank_constacyclicScaledFixedSubspace_of_ne_one {F : Type*} [Field F] {n : ℕ} [NeZero n]
    {c t : Fˣ} {i : ℕ} (h : t ^ (n / Nat.gcd n i) * c ^ (i / Nat.gcd n i) ≠ 1) :
    Module.finrank F (constacyclicScaledFixedSubspace F n c t i) = 0 := by
  rw [constacyclicScaledFixedSubspace_eq_bot_of_ne_one h, finrank_bot]

/-- Over a finite field `F` (`n ≠ 0`), when `t ^ (n / Nat.gcd n i) * c ^ (i / Nat.gcd n i) ≠ 1`,
`constacyclicScaledFixedSubspace F n c t i` has cardinality `1`. -/
theorem card_constacyclicScaledFixedSubspace_of_ne_one {F : Type*} [Field F] [Fintype F] {n : ℕ}
    [NeZero n] {c t : Fˣ} {i : ℕ} (h : t ^ (n / Nat.gcd n i) * c ^ (i / Nat.gcd n i) ≠ 1) :
    Fintype.card (constacyclicScaledFixedSubspace F n c t i) = 1 := by
  rw [← Nat.card_eq_fintype_card, constacyclicScaledFixedSubspace_eq_bot_of_ne_one h]
  exact Nat.card_unique

end ScaledFixedSubspace

/-! ### Constacyclic, quasi-cyclic, and quasi-twisted linear codes -/

section QuasiTwistedSemiring

variable {R : Type*} [Semiring R]

/-- A linear code `C : LinearCode R (Fin n)` is **`c`-constacyclic** if it is closed under
`constacyclicShift R n c`. -/
def IsConstacyclicCode {n : ℕ} (c : Rˣ) (C : LinearCode R (Fin n)) : Prop :=
  ∀ v ∈ C, constacyclicShift R n c v ∈ C

/-- Unfolding `IsConstacyclicCode` to pointwise closure under `constacyclicShift R n c`. -/
@[simp, grind =]
theorem isConstacyclicCode_iff {n : ℕ} {c : Rˣ} {C : LinearCode R (Fin n)} :
    IsConstacyclicCode c C ↔ ∀ v ∈ C, constacyclicShift R n c v ∈ C := Iff.rfl

/-- A linear code is `c`-constacyclic if and only if `C.map (constacyclicShift R n c) ≤ C`. -/
theorem isConstacyclicCode_iff_map_le {n : ℕ} {c : Rˣ} {C : LinearCode R (Fin n)} :
    IsConstacyclicCode c C ↔ C.map (constacyclicShift R n c) ≤ C := by
  rw [isConstacyclicCode_iff, Submodule.map_le_iff_le_comap]; rfl

/-- A linear code `C : LinearCode R (Fin n)` is **index-`p` quasi-cyclic** if it is closed under
`(cyclicShiftEquiv R n) ^ p`. -/
def IsQuasiCyclicCode {n : ℕ} (p : ℕ) (C : LinearCode R (Fin n)) : Prop :=
  ∀ v ∈ C, ((cyclicShiftEquiv R n) ^ p) v ∈ C

/-- Unfolding `IsQuasiCyclicCode` to pointwise closure under `(cyclicShiftEquiv R n) ^ p`. -/
@[simp, grind =]
theorem isQuasiCyclicCode_iff {n : ℕ} {p : ℕ} {C : LinearCode R (Fin n)} :
    IsQuasiCyclicCode p C ↔ ∀ v ∈ C, ((cyclicShiftEquiv R n) ^ p) v ∈ C := Iff.rfl

/-- A linear code `C : LinearCode R (Fin n)` is **index-`p` `c`-quasi-twisted** if it is closed
under `(constacyclicShiftEquiv R n c) ^ p`. -/
def IsQuasiTwistedCode {n : ℕ} (c : Rˣ) (p : ℕ) (C : LinearCode R (Fin n)) : Prop :=
  ∀ v ∈ C, ((constacyclicShiftEquiv R n c) ^ p) v ∈ C

/-- Unfolding `IsQuasiTwistedCode` to pointwise closure under
`(constacyclicShiftEquiv R n c) ^ p`. -/
@[simp, grind =]
theorem isQuasiTwistedCode_iff {n : ℕ} {c : Rˣ} {p : ℕ} {C : LinearCode R (Fin n)} :
    IsQuasiTwistedCode c p C ↔ ∀ v ∈ C, ((constacyclicShiftEquiv R n c) ^ p) v ∈ C := Iff.rfl

/-- Every `c`-constacyclic code is `(c, p)`-quasi-twisted for all `p : ℕ`. -/
theorem IsConstacyclicCode.isQuasiTwistedCode {n : ℕ} {c : Rˣ} {C : LinearCode R (Fin n)}
    (hC : IsConstacyclicCode c C) (p : ℕ) : IsQuasiTwistedCode c p C := by
  intro v hv
  induction p with
  | zero => simpa using hv
  | succ p ih => rw [pow_succ', mul_apply_eq_comp]; exact hC _ ih

/-- Every linear code of length `n` is index-`n` quasi-cyclic. -/
theorem isQuasiCyclicCode_self {n : ℕ} (C : LinearCode R (Fin n)) : IsQuasiCyclicCode n C :=
  fun _ hv ↦ by simpa [cyclicShiftEquiv_pow_self] using hv

/-- Index `p = 1` specializes `IsQuasiTwistedCode c 1 C` to `IsConstacyclicCode c C`. -/
theorem isQuasiTwistedCode_one_right_iff_isConstacyclicCode {n : ℕ} {c : Rˣ}
    {C : LinearCode R (Fin n)} : IsQuasiTwistedCode c 1 C ↔ IsConstacyclicCode c C := by
  rw [isQuasiTwistedCode_iff, isConstacyclicCode_iff, pow_one]; rfl

/-- Unit `c = 1` specializes `IsQuasiTwistedCode 1 p C` to `IsQuasiCyclicCode p C`. -/
theorem isQuasiTwistedCode_one_left_iff_isQuasiCyclicCode {n : ℕ} {p : ℕ}
    {C : LinearCode R (Fin n)} : IsQuasiTwistedCode (1 : Rˣ) p C ↔ IsQuasiCyclicCode p C := by
  rw [isQuasiTwistedCode_iff, isQuasiCyclicCode_iff, constacyclicShiftEquiv_one]

/-- `c = 1` and `p = 1` specialize `IsQuasiTwistedCode 1 1 C` to `IsCyclicCode C`. -/
theorem isQuasiTwistedCode_one_one_iff_isCyclicCode {n : ℕ} {C : LinearCode R (Fin n)} :
    IsQuasiTwistedCode (1 : Rˣ) 1 C ↔ IsCyclicCode C := by
  rw [isQuasiTwistedCode_one_right_iff_isConstacyclicCode, isConstacyclicCode_iff,
    isCyclicCode_iff, constacyclicShift_one]

/-- Unit `c = 1` specializes `IsConstacyclicCode 1 C` to `IsCyclicCode C`. -/
theorem isConstacyclicCode_one_iff_isCyclicCode {n : ℕ} {C : LinearCode R (Fin n)} :
    IsConstacyclicCode (1 : Rˣ) C ↔ IsCyclicCode C := by
  rw [isConstacyclicCode_iff, isCyclicCode_iff, constacyclicShift_one]

/-- Index `p = 1` specializes `IsQuasiCyclicCode 1 C` to `IsCyclicCode C`. -/
theorem isQuasiCyclicCode_one_iff_isCyclicCode {n : ℕ} {C : LinearCode R (Fin n)} :
    IsQuasiCyclicCode 1 C ↔ IsCyclicCode C := by
  rw [← isQuasiTwistedCode_one_left_iff_isQuasiCyclicCode,
    isQuasiTwistedCode_one_one_iff_isCyclicCode]

end QuasiTwistedSemiring

/-! ### Generator-polynomial constacyclic codes and exact dimension -/

noncomputable section GeneratorPolynomialConstacyclic

/-- Whenever `g ∣ X ^ n - C (c : R)` (`n ≠ 0`) over a commutative ring `R`,
`cyclicCodeOfGenPoly n g` is a `c`-constacyclic linear code. -/
theorem isConstacyclicCode_cyclicCodeOfGenPoly {R : Type*} [CommRing R] {n : ℕ} [NeZero n]
    {c : Rˣ} {g : R[X]} (hg : g ∣ X ^ n - C (c : R)) :
    IsConstacyclicCode c (cyclicCodeOfGenPoly n g) := by
  intro v hv
  rw [mem_cyclicCodeOfGenPoly] at hv ⊢
  rw [codewordToPoly_constacyclicShift]
  exact dvd_sub (dvd_mul_of_dvd_right hv X) (dvd_mul_of_dvd_right hg _)

/-- Any divisor of `X ^ n - C a` over a nontrivial commutative ring (`n ≠ 0`) is nonzero. -/
theorem ne_zero_of_dvd_X_pow_sub_C {R : Type*} [CommRing R] [Nontrivial R] {n : ℕ} [NeZero n]
    {a : R} {g : R[X]} (hg : g ∣ X ^ n - C a) : g ≠ 0 := by
  rintro rfl
  exact (monic_X_pow_sub_C a (NeZero.ne n)).ne_zero (zero_dvd_iff.mp hg)

/-- Over an integral domain (`n ≠ 0`), every divisor `g ∣ X ^ n - C a` satisfies `g.natDegree ≤ n`.
-/
theorem natDegree_le_of_dvd_X_pow_sub_C {R : Type*} [CommRing R] [IsDomain R] {n : ℕ} [NeZero n]
    {a : R} {g : R[X]} (hg : g ∣ X ^ n - C a) : g.natDegree ≤ n := by
  calc
    g.natDegree ≤ (X ^ n - C a).natDegree :=
      Polynomial.natDegree_le_of_dvd hg (monic_X_pow_sub_C a (NeZero.ne n)).ne_zero
    _ = n := natDegree_X_pow_sub_C (n := n) (a := a)

/-- Over a field `F` (`n ≠ 0`), if `g ∣ X ^ n - C a`, then
`Module.finrank F (cyclicCodeOfGenPoly n g) = n - g.natDegree`. -/
theorem finrank_cyclicCodeOfGenPoly_of_dvd_X_pow_sub_C {F : Type*} [Field F] {n : ℕ} [NeZero n]
    {a : F} {g : F[X]} (hg : g ∣ X ^ n - C a) :
    Module.finrank F (cyclicCodeOfGenPoly n g) = n - g.natDegree := by
  have hg0 : g ≠ 0 := ne_zero_of_dvd_X_pow_sub_C hg
  have hgn : g.natDegree ≤ n := natDegree_le_of_dvd_X_pow_sub_C hg
  have hdeg_mul : ∀ q : Polynomial.degreeLT F (n - g.natDegree),
      (q.val * g).degree < (n : WithBot ℕ) := fun q ↦ by
    by_cases hq0 : q.val = 0
    · rw [hq0, zero_mul, Polynomial.degree_zero]; exact WithBot.bot_lt_coe n
    · have hq_nat :=
        (Polynomial.natDegree_lt_iff_degree_lt hq0).mpr (Polynomial.mem_degreeLT.mp q.property)
      rw [Polynomial.degree_eq_natDegree (mul_ne_zero hq0 hg0), Polynomial.natDegree_mul hq0 hg0]
      exact Nat.cast_lt.mpr (by omega)
  let φ : Polynomial.degreeLT F (n - g.natDegree) →ₗ[F] cyclicCodeOfGenPoly n g :=
    { toFun := fun q ↦ ⟨polyToCodeword n (q.val * g),
        polyToCodeword_mem_cyclicCodeOfGenPoly_of_degree_lt (hdeg_mul q) (dvd_mul_left g q.val)⟩
      map_add' := fun _ _ ↦ Subtype.ext (by simp [add_mul])
      map_smul' := fun _ _ ↦ Subtype.ext (by simp) }
  have hbij : Function.Bijective φ := by
    refine ⟨fun q₁ q₂ hq ↦ Subtype.ext (mul_right_cancel₀ hg0 ?_), fun ⟨v, hv⟩ ↦ ?_⟩
    · rw [← codewordToPoly_polyToCodeword_of_degree_lt (hdeg_mul q₁),
        ← codewordToPoly_polyToCodeword_of_degree_lt (hdeg_mul q₂)]
      exact congrArg codewordToPoly (congrArg Subtype.val hq)
    · obtain ⟨q, hq⟩ := mem_cyclicCodeOfGenPoly.mp hv
      have hq_mem : q ∈ Polynomial.degreeLT F (n - g.natDegree) := by
        rw [Polynomial.mem_degreeLT]
        by_cases hq0 : q = 0
        · rw [hq0, Polynomial.degree_zero]; exact WithBot.bot_lt_coe _
        · have hvdeg := degree_codewordToPoly_lt v
          rw [hq, Polynomial.degree_eq_natDegree (mul_ne_zero hg0 hq0),
            Polynomial.natDegree_mul hg0 hq0, Nat.cast_lt] at hvdeg
          rw [Polynomial.degree_eq_natDegree hq0, Nat.cast_lt]; omega
      refine ⟨⟨q, hq_mem⟩, Subtype.ext ?_⟩
      change polyToCodeword n (q * g) = v
      rw [mul_comm, ← hq, polyToCodeword_codewordToPoly]
  rw [← (LinearEquiv.ofBijective φ hbij).finrank_eq,
    (Polynomial.degreeLTEquiv F (n - g.natDegree)).finrank_eq, Module.finrank_fin_fun]

end GeneratorPolynomialConstacyclic

/-! ### Concrete non-vacuity and separation witnesses over `ZMod 5` -/

section ConcreteWitnesses

/-- Local primality fact for `5`, equipping `ZMod 5` with its field structure in concrete
witnesses. -/
local instance instFactPrimeFiveConstacyclicCode : Fact (Nat.Prime 5) := ⟨by decide⟩

/-- The unit `4 = -1` in `(ZMod 5)ˣ`. -/
def fourUnitZModFive : (ZMod 5)ˣ := ⟨4, 4, by decide, by decide⟩

/-- Coercing `fourUnitZModFive` to `ZMod 5` gives `4`. -/
@[simp, grind =]
theorem coe_fourUnitZModFive : (fourUnitZModFive : ZMod 5) = 4 := (rfl)

/-- The unit `2` in `(ZMod 5)ˣ` (inverse `3`). -/
def twoUnitZModFive : (ZMod 5)ˣ := ⟨2, 3, by decide, by decide⟩

/-- Coercing `twoUnitZModFive` to `ZMod 5` gives `2`. -/
@[simp, grind =]
theorem coe_twoUnitZModFive : (twoUnitZModFive : ZMod 5) = 2 := (rfl)

/-- Over `ZMod 5`, `X - C 2` divides `X ^ 2 - C 4`. -/
theorem X_sub_two_dvd_X_sq_sub_four_zmod_five :
    (X - C (2 : ZMod 5)) ∣ (X ^ 2 - C (4 : ZMod 5)) := by
  refine ⟨X + C (2 : ZMod 5), ?_⟩
  have h24 : C (2 : ZMod 5) * C (2 : ZMod 5) = C (4 : ZMod 5) := by
    rw [← map_mul]
    exact congrArg C (by decide : (2 : ZMod 5) * 2 = 4)
  calc
    X ^ 2 - C (4 : ZMod 5) = X ^ 2 - C (2 : ZMod 5) * C (2 : ZMod 5) := by rw [h24]
    _ = (X - C (2 : ZMod 5)) * (X + C (2 : ZMod 5)) := by ring

/-- Positive witness: `cyclicCodeOfGenPoly 2 (X - C 2)` over `ZMod 5` is `4`-constacyclic
(negacyclic). -/
theorem isConstacyclicCode_genPoly_X_sub_two_zmod_five :
    IsConstacyclicCode fourUnitZModFive (cyclicCodeOfGenPoly 2 (X - C (2 : ZMod 5))) :=
  isConstacyclicCode_cyclicCodeOfGenPoly X_sub_two_dvd_X_sq_sub_four_zmod_five

/-- Positive witness: `cyclicCodeOfGenPoly 2 (X - C 2)` over `ZMod 5` is `(4, 1)`-quasi-twisted. -/
theorem isQuasiTwistedCode_genPoly_X_sub_two_zmod_five :
    IsQuasiTwistedCode fourUnitZModFive 1 (cyclicCodeOfGenPoly 2 (X - C (2 : ZMod 5))) :=
  isQuasiTwistedCode_one_right_iff_isConstacyclicCode.mpr
    isConstacyclicCode_genPoly_X_sub_two_zmod_five

/-- Positive witness: `cyclicCodeOfGenPoly 2 (X - C 2)` over `ZMod 5` is index-`2` quasi-cyclic. -/
theorem isQuasiCyclicCode_genPoly_X_sub_two_zmod_five :
    IsQuasiCyclicCode 2 (cyclicCodeOfGenPoly 2 (X - C (2 : ZMod 5))) :=
  isQuasiCyclicCode_self _

/-- Separation witness: `cyclicCodeOfGenPoly 2 (X - C 2)` over `ZMod 5` is not cyclic. -/
theorem not_isCyclicCode_genPoly_X_sub_two_zmod_five :
    ¬ IsCyclicCode (cyclicCodeOfGenPoly 2 (X - C (2 : ZMod 5))) := by
  intro hcyc
  let v : Fin 2 → ZMod 5 := ![3, 1]
  have hv : v ∈ cyclicCodeOfGenPoly 2 (X - C (2 : ZMod 5)) := by
    rw [mem_cyclicCodeOfGenPoly, dvd_iff_isRoot, IsRoot.def, eval_codewordToPoly,
      Fin.sum_univ_two]
    decide
  have hshift := hcyc v hv
  rw [mem_cyclicCodeOfGenPoly, dvd_iff_isRoot, IsRoot.def, eval_codewordToPoly,
    Fin.sum_univ_two, cyclicShift_apply_zero] at hshift
  have h1 : cyclicShift (ZMod 5) 2 v 1 = v 0 :=
    cyclicShift_apply_succ v (0 : Fin 1)
  rw [h1] at hshift
  exact absurd hshift (by decide)

/-- Dimension witness: `cyclicCodeOfGenPoly 2 (X - C 2)` over `ZMod 5` has dimension `1`. -/
theorem finrank_genPoly_X_sub_two_zmod_five :
    Module.finrank (ZMod 5) (cyclicCodeOfGenPoly 2 (X - C (2 : ZMod 5))) = 1 := by
  rw [finrank_cyclicCodeOfGenPoly_of_dvd_X_pow_sub_C X_sub_two_dvd_X_sq_sub_four_zmod_five,
    natDegree_X_sub_C]

/-- Positive witness for scaled fixed-point subspaces over `ZMod 5`: at `n = 2`, `c = 4`, `t = 2`,
`i = 1`, the subspace has dimension `1`. -/
theorem finrank_constacyclicScaledFixedSubspace_zmod_five_eq_one :
    Module.finrank (ZMod 5)
      (constacyclicScaledFixedSubspace (ZMod 5) 2 fourUnitZModFive twoUnitZModFive 1) = 1 :=
  finrank_constacyclicScaledFixedSubspace_of_eq_one (by decide)

/-- Positive cardinality witness over `ZMod 5`: at `n = 2`, `c = 4`, `t = 2`, `i = 1`, the scaled
fixed-point subspace has `5` elements. -/
theorem card_constacyclicScaledFixedSubspace_zmod_five_eq_five :
    Fintype.card
      (constacyclicScaledFixedSubspace (ZMod 5) 2 fourUnitZModFive twoUnitZModFive 1) = 5 := by
  rw [card_constacyclicScaledFixedSubspace_of_eq_one (by decide), ZMod.card]; rfl

/-- Negative witness for scaled fixed-point subspaces over `ZMod 5`: at `n = 2`, `c = 4`, `t = 1`,
`i = 1`, the subspace collapses to `⊥`. -/
theorem constacyclicScaledFixedSubspace_zmod_five_eq_bot :
    constacyclicScaledFixedSubspace (ZMod 5) 2 fourUnitZModFive 1 1 = ⊥ :=
  constacyclicScaledFixedSubspace_eq_bot_of_ne_one (by decide)

end ConcreteWitnesses

end TauCeti
