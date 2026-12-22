/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved. Released under Apache 2.0 license
as described in the file LICENSE. Authors: The PaperLib contributors -/
module

public import PaperLib.AlgebraicGeometry.ModularCurve.CuspidalGroup
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.NumberTheory.ZetaValues

import Mathlib.Basic.Real.Basic
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.NumberTheory.DirichletCharacter.Orthogonality
import Mathlib.RingTheory.RootsOfUnity.Complex
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.NumberTheory.DirichletCharacter.Even
import TauCeti.NumberTheory.ModularForms.CongruenceSubgroups.Cusp.Gamma1

/-!
# Explicit Cusp Parametrization and Bernoulli Block Determinant for `X₁(p)`

For a prime $p \ge 5$ with $h := (p - 1) / 2$, the modular curve $X_1(p)$ has $p - 1 = 2h$ cusps,
partitioned into $h$ cusps lying over $\infty \in X_0(p)$ (with $p \mid \gamma_{10}$) and $h$
cusps lying over $0 \in X_0(p)$ (with $p \nmid \gamma_{10}$). We construct an explicit
$\mathrm{SL}_2(\mathbb{Z})$ representative family `CongruenceSubgroup.gamma1CuspRep` and establish
the resulting bijection `CongruenceSubgroup.gamma1CuspEquiv` onto the cusp orbits of $\Gamma_1(p)$.

We then define the $2h \times 2h$ symmetric Bernoulli block matrix
`CongruenceSubgroup.gamma1BernoulliMatrix` with diagonal blocks
$\frac{p}{2} B_2(\{ab / p\})$ and off-diagonal blocks $\frac{1}{12}$, and its
$(2h - 1) \times (2h - 1)$ principal minor `CongruenceSubgroup.gamma1BernoulliMinor` obtained by
deleting the distinguished index `Sum.inr ⟨0, _⟩`. Using a block-matrix all-ones perturbation
identity and explicit diagonalization by even Dirichlet characters modulo $p$, we prove under
standard Lean axioms that
$$12 p^2 \left|\det(\mathrm{gamma1BernoulliMinor})\right| = \mathrm{takagiCuspidalFormula}(p)$$
and deduce that `gamma1BernoulliMinor` is nonsingular.

## Main definitions

* `PaperLib.CongruenceSubgroup.gamma1CuspRep`, `PaperLib.CongruenceSubgroup.gamma1CuspEquiv`:
  explicit $\mathrm{SL}_2(\mathbb{Z})$ representatives and bijection onto the cusp orbits of
  $\Gamma_1(p)$.
* `PaperLib.CongruenceSubgroup.gamma1BernoulliMatrix`,
  `PaperLib.CongruenceSubgroup.gamma1MinorIdx`,
  `PaperLib.CongruenceSubgroup.gamma1BernoulliMinor`: the $2h \times 2h$ Bernoulli block matrix
  and its $(2h - 1) \times (2h - 1)$ minor.

## Main results

* `PaperLib.CongruenceSubgroup.abs_det_gamma1BernoulliMinor_mul_twelve_mul_sq`,
  `PaperLib.CongruenceSubgroup.det_gamma1BernoulliMinor_ne_zero`: exact determinant formula
  matching `takagiCuspidalFormula p` and nonvanishing of the minor determinant.

## References

* T. Takagi, *The cuspidal class number formula for the modular curves $X_1(p)$*, J. Algebra
  151(2) (1992), 348–374.
* J. Yu, *A cuspidal class number formula for the modular curves $X_1(N)$*, Math. Ann. 252
  (1980), 197–216.
-/

public noncomputable section

open Complex CongruenceSubgroup Matrix Matrix.SpecialLinearGroup TauCeti
open scoped MatrixGroups

namespace PaperLib.CongruenceSubgroup

/-! ### Explicit cusp parametrization for `X₁(p)` -/

private lemma coprime_succ_of_lt_prime {p : ℕ} (hp : p.Prime) {a : ℕ} (ha : a < (p - 1) / 2) :
    Int.gcd (a + 1 : ℤ) (p : ℤ) = 1 := by
  have hnotdvd : ¬ p ∣ a + 1 := Nat.not_dvd_of_pos_of_lt (Nat.succ_pos a) (by omega)
  have hcop : Nat.Coprime (a + 1) p := (hp.coprime_iff_not_dvd.mpr hnotdvd).symm
  rw [show (a + 1 : ℤ) = ((a + 1 : ℕ) : ℤ) by push_cast; rfl]
  exact_mod_cast hcop.gcd_eq_one

/-- Explicit `SL(2, ℤ)` cusp representatives for `Γ₁(p)` when `p` is prime.
For `a : Fin ((p - 1) / 2)`, `Sum.inl a` has top-left entry `a + 1` and bottom-left entry `p`,
while `Sum.inr a` is `!![1, 0; a + 1, 1]`. -/
def gamma1CuspRep {p : ℕ} (hp : p.Prime) :
    Fin ((p - 1) / 2) ⊕ Fin ((p - 1) / 2) → SL(2, ℤ)
  | Sum.inl a =>
    ⟨!![(a.val + 1 : ℤ), -Int.gcdB (a.val + 1 : ℤ) (p : ℤ);
        (p : ℤ), Int.gcdA (a.val + 1 : ℤ) (p : ℤ)], by
      have hbez := Int.gcd_eq_gcd_ab (a.val + 1 : ℤ) (p : ℤ)
      rw [coprime_succ_of_lt_prime hp a.isLt] at hbez
      simp only [Nat.cast_one] at hbez
      simp only [Matrix.det_fin_two_of]
      linarith⟩
  | Sum.inr a =>
    ⟨!![(1 : ℤ), 0; (a.val + 1 : ℤ), 1], by simp [Matrix.det_fin_two_of]⟩

/-- The `(0, 0)` entry of `gamma1CuspRep hp (Sum.inl a)` is `a + 1`. -/
@[simp]
theorem gamma1CuspRep_inl_zero_zero {p : ℕ} (hp : p.Prime)
    (a : Fin ((p - 1) / 2)) :
    (gamma1CuspRep hp (Sum.inl a)) 0 0 = (a.val + 1 : ℤ) := by rfl

/-- The `(1, 0)` entry of `gamma1CuspRep hp (Sum.inl a)` is `p`. -/
@[simp]
theorem gamma1CuspRep_inl_one_zero {p : ℕ} (hp : p.Prime)
    (a : Fin ((p - 1) / 2)) :
    (gamma1CuspRep hp (Sum.inl a)) 1 0 = (p : ℤ) := by rfl

/-- For `Sum.inl a`, `p` divides the `(1, 0)` entry of `gamma1CuspRep`. -/
theorem gamma1CuspRep_inl_dvd {p : ℕ} (hp : p.Prime)
    (a : Fin ((p - 1) / 2)) :
    (p : ℤ) ∣ (gamma1CuspRep hp (Sum.inl a)) 1 0 := by
  rw [gamma1CuspRep_inl_one_zero]

/-- The `(1, 0)` entry of `gamma1CuspRep hp (Sum.inr a)` is `a + 1`. -/
@[simp]
theorem gamma1CuspRep_inr_one_zero {p : ℕ} (hp : p.Prime)
    (a : Fin ((p - 1) / 2)) :
    (gamma1CuspRep hp (Sum.inr a)) 1 0 = (a.val + 1 : ℤ) := by rfl

/-- For `Sum.inr a`, `p` does not divide the `(1, 0)` entry of `gamma1CuspRep`. -/
theorem gamma1CuspRep_inr_not_dvd {p : ℕ} (hp : p.Prime)
    (a : Fin ((p - 1) / 2)) :
    ¬ (p : ℤ) ∣ (gamma1CuspRep hp (Sum.inr a)) 1 0 := by
  rw [gamma1CuspRep_inr_one_zero]
  intro hdvd
  have hdvd' : p ∣ a.val + 1 := Int.ofNat_dvd.mp (by push_cast; exact hdvd)
  exact Nat.not_dvd_of_pos_of_lt (Nat.succ_pos a.val) (by omega) hdvd'

private lemma zmod_succ_ne_zero {p : ℕ} (hp5 : 5 ≤ p) (a : Fin ((p - 1) / 2)) :
    ((a.val + 1 : ℕ) : ZMod p) ≠ 0 := fun hz ↦
  Nat.not_dvd_of_pos_of_lt (Nat.succ_pos a.val) (by omega) ((ZMod.natCast_eq_zero_iff _ _).mp hz)

private lemma zmod_succ_ne_neg {p : ℕ} (hp5 : 5 ≤ p)
    {a b : Fin ((p - 1) / 2)}
    (hneg : ((b.val + 1 : ℕ) : ZMod p) = -((a.val + 1 : ℕ) : ZMod p)) : False := by
  have hsum : (((a.val + 1 + (b.val + 1) : ℕ) : ZMod p)) = 0 := by
    rw [Nat.cast_add, hneg, add_neg_cancel]
  exact Nat.not_dvd_of_pos_of_lt (by omega) (by omega) ((ZMod.natCast_eq_zero_iff _ _).mp hsum)

private lemma zmod_succ_eq_or_neg_eq {p : ℕ} (hp5 : 5 ≤ p)
    {a b : Fin ((p - 1) / 2)}
    (h : ((b.val + 1 : ℕ) : ZMod p) = ((a.val + 1 : ℕ) : ZMod p) ∨
         ((b.val + 1 : ℕ) : ZMod p) = -((a.val + 1 : ℕ) : ZMod p)) :
    a = b := by
  rcases h with heq | hneg
  · have hval := congrArg ZMod.val heq
    rw [ZMod.val_natCast_of_lt (by omega), ZMod.val_natCast_of_lt (by omega)] at hval
    exact Fin.ext (by omega)
  · exact absurd hneg (zmod_succ_ne_neg hp5)

private lemma gamma1CuspRep_inl_one_one_mul {p : ℕ} (hp : p.Prime)
    (a : Fin ((p - 1) / 2)) :
    ((a.val + 1 : ℕ) : ZMod p) * (((gamma1CuspRep hp (Sum.inl a)) 1 1 : ℤ) : ZMod p) = 1 := by
  have hbez := Int.gcd_eq_gcd_ab (a.val + 1 : ℤ) (p : ℤ)
  rw [coprime_succ_of_lt_prime hp a.isLt] at hbez
  have hcast := congrArg (Int.cast (R := ZMod p)) hbez
  simp only [Nat.cast_one, Int.cast_one, Int.cast_add, Int.cast_mul, Int.cast_natCast,
    ZMod.natCast_self, zero_mul, add_zero] at hcast
  change ((a.val + 1 : ℕ) : ZMod p) * ((Int.gcdA (a.val + 1 : ℤ) (p : ℤ) : ℤ) : ZMod p) = 1
  push_cast at hcast ⊢
  exact hcast.symm

private lemma gamma1CuspRep_orbit_injective {p : ℕ} [NeZero p] (hp : p.Prime) (hp5 : 5 ≤ p) :
    Function.Injective (fun x ↦ (Gamma1 p).cuspOrbitOfSL2Z (gamma1CuspRep hp x)) := by
  intro x y hxy
  rw [TauCeti.cuspOrbitOfSL2Z_Gamma1_eq_iff] at hxy
  obtain ⟨j, hj⟩ := hxy
  have h10_inl (a : Fin ((p - 1) / 2)) :
      (((gamma1CuspRep hp (Sum.inl a)) 1 0 : ℤ) : ZMod p) = 0 := by
    rw [gamma1CuspRep_inl_one_zero, Int.cast_natCast, ZMod.natCast_self]
  cases x with
  | inl a =>
    cases y with
    | inl b =>
      have h11 : (((gamma1CuspRep hp (Sum.inl b)) 1 1 : ℤ) : ZMod p) =
            (((gamma1CuspRep hp (Sum.inl a)) 1 1 : ℤ) : ZMod p) ∨
          (((gamma1CuspRep hp (Sum.inl b)) 1 1 : ℤ) : ZMod p) =
            -(((gamma1CuspRep hp (Sum.inl a)) 1 1 : ℤ) : ZMod p) := by
        rcases hj with ⟨_, h⟩ | ⟨_, h⟩
        · left; simp only [h10_inl a, mul_zero, add_zero] at h; exact h
        · right; simp only [h10_inl a, mul_zero, sub_zero] at h; exact h
      have ha := gamma1CuspRep_inl_one_one_mul hp a
      have hb := gamma1CuspRep_inl_one_one_mul hp b
      have hab : ((b.val + 1 : ℕ) : ZMod p) = ((a.val + 1 : ℕ) : ZMod p) ∨
          ((b.val + 1 : ℕ) : ZMod p) = -((a.val + 1 : ℕ) : ZMod p) := by
        rcases h11 with h11 | h11
        · left
          calc ((b.val + 1 : ℕ) : ZMod p)
              = ((b.val + 1 : ℕ) : ZMod p) *
                  (((a.val + 1 : ℕ) : ZMod p) *
                    (((gamma1CuspRep hp (Sum.inl a)) 1 1 : ℤ) : ZMod p)) := by rw [ha, mul_one]
            _ = ((a.val + 1 : ℕ) : ZMod p) *
                  (((b.val + 1 : ℕ) : ZMod p) *
                    (((gamma1CuspRep hp (Sum.inl b)) 1 1 : ℤ) : ZMod p)) := by
                  rw [← h11]; ring
            _ = ((a.val + 1 : ℕ) : ZMod p) := by rw [hb, mul_one]
        · right
          calc ((b.val + 1 : ℕ) : ZMod p)
              = ((b.val + 1 : ℕ) : ZMod p) *
                  (((a.val + 1 : ℕ) : ZMod p) *
                    (((gamma1CuspRep hp (Sum.inl a)) 1 1 : ℤ) : ZMod p)) := by rw [ha, mul_one]
            _ = -(((a.val + 1 : ℕ) : ZMod p) *
                  (((b.val + 1 : ℕ) : ZMod p) *
                    (((gamma1CuspRep hp (Sum.inl b)) 1 1 : ℤ) : ZMod p))) := by
                  rw [h11]; ring
            _ = -((a.val + 1 : ℕ) : ZMod p) := by rw [hb, mul_one]
      exact congrArg Sum.inl (zmod_succ_eq_or_neg_eq hp5 hab)
    | inr b =>
      exfalso
      have h10b : (((gamma1CuspRep hp (Sum.inr b)) 1 0 : ℤ) : ZMod p) = 0 := by
        rcases hj with ⟨h, _⟩ | ⟨h, _⟩
        · rw [h, h10_inl a]
        · rw [h, h10_inl a, neg_zero]
      rw [gamma1CuspRep_inr_one_zero] at h10b
      exact zmod_succ_ne_zero hp5 b (by simpa using h10b)
  | inr a =>
    cases y with
    | inl b =>
      exfalso
      have h10a : (((gamma1CuspRep hp (Sum.inr a)) 1 0 : ℤ) : ZMod p) = 0 := by
        rcases hj with ⟨h, _⟩ | ⟨h, _⟩
        · rw [h10_inl b] at h; exact h.symm
        · rw [h10_inl b] at h; exact neg_eq_zero.mp h.symm
      rw [gamma1CuspRep_inr_one_zero] at h10a
      exact zmod_succ_ne_zero hp5 a (by simpa using h10a)
    | inr b =>
      have hab : ((b.val + 1 : ℕ) : ZMod p) = ((a.val + 1 : ℕ) : ZMod p) ∨
          ((b.val + 1 : ℕ) : ZMod p) = -((a.val + 1 : ℕ) : ZMod p) := by
        rcases hj with ⟨h, _⟩ | ⟨h, _⟩
        · left; rw [gamma1CuspRep_inr_one_zero, gamma1CuspRep_inr_one_zero] at h; simpa using h
        · right; rw [gamma1CuspRep_inr_one_zero, gamma1CuspRep_inr_one_zero] at h; simpa using h
      exact congrArg Sum.inr (zmod_succ_eq_or_neg_eq hp5 hab)

/-- Explicit bijection between `Fin ((p - 1) / 2) ⊕ Fin ((p - 1) / 2)` and the cusp orbits of
`Γ₁(p)` for prime `p ≥ 5`. -/
def gamma1CuspEquiv {p : ℕ} [NeZero p] (hp : p.Prime) (hp5 : 5 ≤ p) :
    Fin ((p - 1) / 2) ⊕ Fin ((p - 1) / 2) ≃ ((Gamma1 p).map sl2zToPSL2R).CuspOrbit :=
  Equiv.ofBijective (fun x ↦ (Gamma1 p).cuspOrbitOfSL2Z (gamma1CuspRep hp x)) <| by
    have : Fact p.Prime := ⟨hp⟩
    have hcard : Nat.card ((Gamma1 p).map sl2zToPSL2R).CuspOrbit = p - 1 :=
      TauCeti.card_cuspOrbit_Gamma1_of_prime (by omega)
    have hfin : Finite ((Gamma1 p).map sl2zToPSL2R).CuspOrbit :=
      Nat.finite_of_card_ne_zero (by omega)
    let _ : Fintype ((Gamma1 p).map sl2zToPSL2R).CuspOrbit := Fintype.ofFinite _
    obtain ⟨k, hk⟩ := hp.odd_of_ne_two (by omega)
    have hcard_eq : Fintype.card (Fin ((p - 1) / 2) ⊕ Fin ((p - 1) / 2)) =
        Fintype.card ((Gamma1 p).map sl2zToPSL2R).CuspOrbit := by
      rw [Nat.card_eq_fintype_card] at hcard
      rw [hcard, Fintype.card_sum, Fintype.card_fin]
      omega
    exact (Fintype.bijective_iff_injective_and_card _).mpr
      ⟨gamma1CuspRep_orbit_injective hp hp5, hcard_eq⟩

/-- Evaluation formula for `CongruenceSubgroup.gamma1CuspEquiv`. -/
@[simp]
theorem gamma1CuspEquiv_apply {p : ℕ} [NeZero p] (hp : p.Prime) (hp5 : 5 ≤ p)
    (x : Fin ((p - 1) / 2) ⊕ Fin ((p - 1) / 2)) :
    gamma1CuspEquiv hp hp5 x = (Gamma1 p).cuspOrbitOfSL2Z (gamma1CuspRep hp x) := by rfl

/-! ### Bernoulli block matrix and principal minor -/

/-- The `2h × 2h` symmetric Bernoulli block matrix for `Γ₁(p)` (`h = (p - 1) / 2`). -/
def gamma1BernoulliMatrix (p : ℕ) :
    Matrix (Fin ((p - 1) / 2) ⊕ Fin ((p - 1) / 2))
      (Fin ((p - 1) / 2) ⊕ Fin ((p - 1) / 2)) ℝ :=
  Matrix.of fun
    | Sum.inl b, Sum.inl a =>
      (p : ℝ) / 2 * bernoulliFun 2 (Int.fract (((a.val + 1 : ℤ) * (b.val + 1 : ℤ) : ℝ) / p))
    | Sum.inl _, Sum.inr _ => 1 / 12
    | Sum.inr _, Sum.inl _ => 1 / 12
    | Sum.inr b, Sum.inr a =>
      (p : ℝ) / 2 * bernoulliFun 2 (Int.fract (((a.val + 1 : ℤ) * (b.val + 1 : ℤ) : ℝ) / p))

/-- Unfolding definition of `CongruenceSubgroup.gamma1BernoulliMatrix`. -/
theorem gamma1BernoulliMatrix_def (p : ℕ) :
    gamma1BernoulliMatrix p =
      Matrix.of fun
        | Sum.inl b, Sum.inl a =>
          (p : ℝ) / 2 * bernoulliFun 2 (Int.fract (((a.val + 1 : ℤ) * (b.val + 1 : ℤ) : ℝ) / p))
        | Sum.inl _, Sum.inr _ => 1 / 12
        | Sum.inr _, Sum.inl _ => 1 / 12
        | Sum.inr b, Sum.inr a =>
          (p : ℝ) / 2 * bernoulliFun 2 (Int.fract (((a.val + 1 : ℤ) * (b.val +
              1 : ℤ) : ℝ) / p)) := by
  rfl

/-- Top-left block entry of `CongruenceSubgroup.gamma1BernoulliMatrix`. -/
@[simp]
theorem gamma1BernoulliMatrix_inl_inl (p : ℕ) (b a : Fin ((p - 1) / 2)) :
    gamma1BernoulliMatrix p (Sum.inl b) (Sum.inl a) =
      (p : ℝ) / 2 * bernoulliFun 2 (Int.fract (((a.val + 1 : ℤ) * (b.val + 1 : ℤ) : ℝ) / p)) := by
  rfl

/-- Top-right block entry of `CongruenceSubgroup.gamma1BernoulliMatrix`. -/
@[simp]
theorem gamma1BernoulliMatrix_inl_inr (p : ℕ) (b a : Fin ((p - 1) / 2)) :
    gamma1BernoulliMatrix p (Sum.inl b) (Sum.inr a) = 1 / 12 := by rfl

/-- Bottom-left block entry of `CongruenceSubgroup.gamma1BernoulliMatrix`. -/
@[simp]
theorem gamma1BernoulliMatrix_inr_inl (p : ℕ) (b a : Fin ((p - 1) / 2)) :
    gamma1BernoulliMatrix p (Sum.inr b) (Sum.inl a) = 1 / 12 := by rfl

/-- Bottom-right block entry of `CongruenceSubgroup.gamma1BernoulliMatrix`. -/
@[simp]
theorem gamma1BernoulliMatrix_inr_inr (p : ℕ) (b a : Fin ((p - 1) / 2)) :
    gamma1BernoulliMatrix p (Sum.inr b) (Sum.inr a) =
      (p : ℝ) / 2 * bernoulliFun 2 (Int.fract (((a.val + 1 : ℤ) * (b.val + 1 : ℤ) : ℝ) / p)) := by
  rfl

/-- The `(2h - 1)`-element index subtype obtained by removing `Sum.inr ⟨0, _⟩`. -/
abbrev gamma1MinorIdx (p : ℕ) (hp5 : 5 ≤ p) : Type :=
  {x : Fin ((p - 1) / 2) ⊕ Fin ((p - 1) / 2) // x ≠ Sum.inr ⟨0, by omega⟩}

/-- The `(2h - 1) × (2h - 1)` principal minor of `gamma1BernoulliMatrix p` obtained by deleting
row and column `Sum.inr ⟨0, _⟩`. -/
def gamma1BernoulliMinor {p : ℕ} (hp5 : 5 ≤ p) :
    Matrix (gamma1MinorIdx p hp5) (gamma1MinorIdx p hp5) ℝ :=
  (gamma1BernoulliMatrix p).submatrix Subtype.val Subtype.val

/-- Unfolding definition of `CongruenceSubgroup.gamma1BernoulliMinor`. -/
theorem gamma1BernoulliMinor_def {p : ℕ} (hp5 : 5 ≤ p) :
    gamma1BernoulliMinor hp5 = (gamma1BernoulliMatrix p).submatrix Subtype.val Subtype.val := by
  rfl

/-- Entrywise evaluation of `CongruenceSubgroup.gamma1BernoulliMinor`. -/
@[simp]
theorem gamma1BernoulliMinor_apply {p : ℕ} (hp5 : 5 ≤ p) (i j : gamma1MinorIdx p hp5) :
    gamma1BernoulliMinor hp5 i j = gamma1BernoulliMatrix p i.val j.val := by rfl

/-! ### Zero-sum matrix determinant perturbation -/

private lemma det_add_ones_of_sum_eq_zero {α : Type*} [Fintype α] [DecidableEq α]
    (x₀ : α) (M : Matrix α α ℂ)
    (hrow : ∀ i : α, ∑ j : α, M i j = 0) (hcol : ∀ j : α, ∑ i : α, M i j = 0) :
    (M + Matrix.of fun _ _ ↦ (1 : ℂ)).det =
      ((Fintype.card α : ℂ) ^ 2) *
        (M.submatrix (Subtype.val : {x : α // x ≠ x₀} → α) Subtype.val).det := by
  let β := {x : α // x ≠ x₀}
  let e : Unit ⊕ β ≃ α :=
    { toFun := Sum.elim (fun _ ↦ x₀) Subtype.val
      invFun := fun x ↦ if h : x = x₀ then Sum.inl () else Sum.inr ⟨x, h⟩
      left_inv := fun | Sum.inl () => by simp | Sum.inr ⟨_, hx⟩ => by simp [hx]
      right_inv := fun x ↦ by by_cases h : x = x₀ <;> simp [h] }
  let J : Matrix α α ℂ := Matrix.of fun _ _ ↦ (1 : ℂ)
  let A : Matrix (Unit ⊕ β) (Unit ⊕ β) ℂ := (M + J).submatrix e e
  let n : ℂ := Fintype.card α
  have hn : n ≠ 0 := Nat.cast_ne_zero.mpr (Fintype.card_pos_iff.mpr ⟨x₀⟩).ne'
  have hsum_row : ∀ i : α, ∑ j : α, (M + J) i j = n := fun i ↦ by
    simp only [Matrix.add_apply, J, Matrix.of_apply, Finset.sum_add_distrib, hrow i, zero_add,
      Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one, n]
  have hsum_col : ∀ j : α, ∑ i : α, (M + J) i j = n := fun j ↦ by
    simp only [Matrix.add_apply, J, Matrix.of_apply, Finset.sum_add_distrib, hcol j, zero_add,
      Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one, n]
  have hsum_e : ∀ f : α → ℂ, f x₀ + ∑ y : β, f y.val = ∑ x : α, f x := fun f ↦ by
    have := Fintype.sum_equiv e (fun u ↦ f (e u)) f (fun _ ↦ rfl)
    rw [Fintype.sum_sum_type, Fintype.sum_unique] at this
    exact this
  let E : Matrix (Unit ⊕ β) (Unit ⊕ β) ℂ :=
    Matrix.fromBlocks (1 : Matrix Unit Unit ℂ) (Matrix.of fun _ _ ↦ (1 : ℂ)) 0 1
  let F : Matrix (Unit ⊕ β) (Unit ⊕ β) ℂ :=
    Matrix.fromBlocks (1 : Matrix Unit Unit ℂ) 0 (Matrix.of fun _ _ ↦ -n⁻¹) 1
  have hEA : ∀ j : Unit ⊕ β, (E * A) (Sum.inl ()) j = n := fun j ↦ by
    rw [Matrix.mul_apply, Fintype.sum_sum_type, Fintype.sum_unique]
    simp only [E, Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂, Matrix.one_apply_eq,
      Matrix.of_apply, one_mul, A, Matrix.submatrix_apply]
    change (M + J) x₀ (e j) + ∑ y : β, (M + J) y.val (e j) = n
    rw [hsum_e (fun x ↦ (M + J) x (e j)), hsum_col]
  have hEA_inr : ∀ (y : β) (j : Unit ⊕ β), (E * A) (Sum.inr y) j = (M + J) y.val (e j) :=
      fun y j ↦ by
    rw [Matrix.mul_apply, Fintype.sum_sum_type, Fintype.sum_unique]
    simp only [E, Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂, Matrix.zero_apply,
      zero_mul, zero_add, Matrix.one_apply, ite_mul, one_mul, Finset.sum_ite_eq,
      Finset.mem_univ, ↓reduceIte, A, Matrix.submatrix_apply]
    rfl
  have hcard_beta : (Fintype.card β : ℂ) + 1 = n := by
    have h1 : Fintype.card (Unit ⊕ β) = Fintype.card α := Fintype.card_congr e
    rw [Fintype.card_sum, Fintype.card_unit] at h1
    change (Fintype.card β : ℂ) + 1 = (Fintype.card α : ℂ)
    exact_mod_cast (by omega : Fintype.card β + 1 = Fintype.card α)
  have hEAE_ll : (E * A * Eᵀ) (Sum.inl ()) (Sum.inl ()) = n ^ 2 := by
    rw [Matrix.mul_apply, Fintype.sum_sum_type, Fintype.sum_unique]
    simp only [Matrix.transpose_apply, E, Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂,
      Matrix.one_apply_eq, Matrix.of_apply, mul_one, hEA, Finset.sum_const, Finset.card_univ,
      nsmul_eq_mul]
    linear_combination n * hcard_beta
  have hEAE_lr : ∀ z : β, (E * A * Eᵀ) (Sum.inl ()) (Sum.inr z) = n := fun z ↦ by
    rw [Matrix.mul_apply, Fintype.sum_sum_type, Fintype.sum_unique]
    simp only [Matrix.transpose_apply, E, Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂,
      Matrix.zero_apply, mul_zero, zero_add, Matrix.one_apply, mul_ite, mul_one, hEA,
      Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
  have hEAE_rl : ∀ y : β, (E * A * Eᵀ) (Sum.inr y) (Sum.inl ()) = n := fun y ↦ by
    rw [Matrix.mul_apply, Fintype.sum_sum_type, Fintype.sum_unique]
    simp only [Matrix.transpose_apply, E, Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂,
      Matrix.one_apply_eq, Matrix.of_apply, mul_one, hEA_inr]
    change (M + J) y.val x₀ + ∑ z : β, (M + J) y.val z.val = n
    rw [hsum_e (fun x ↦ (M + J) y.val x), hsum_row]
  have hEAE_rr : ∀ y z : β, (E * A * Eᵀ) (Sum.inr y) (Sum.inr z) = M y.val z.val + 1 := fun y z ↦ by
    rw [Matrix.mul_apply, Fintype.sum_sum_type, Fintype.sum_unique]
    simp only [Matrix.transpose_apply, E, Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂,
      Matrix.zero_apply, mul_zero, zero_add, Matrix.one_apply, mul_ite, mul_one, hEA_inr,
      Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
    rfl
  let B : Matrix (Unit ⊕ β) (Unit ⊕ β) ℂ :=
    Matrix.fromBlocks (Matrix.of fun _ _ ↦ n ^ 2) (Matrix.of fun _ _ ↦ n) 0
      (M.submatrix Subtype.val Subtype.val)
  have hFEAE : F * (E * A * Eᵀ) = B := by
    ext i j
    cases i with
    | inl u =>
      cases u
      rw [Matrix.mul_apply, Fintype.sum_sum_type, Fintype.sum_unique]
      simp only [F, Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂, Matrix.one_apply_eq,
        Matrix.zero_apply, one_mul, zero_mul, Finset.sum_const_zero, add_zero]
      cases j with
      | inl v => cases v; simpa [B] using hEAE_ll
      | inr z => simpa [B] using hEAE_lr z
    | inr y =>
      rw [Matrix.mul_apply, Fintype.sum_sum_type, Fintype.sum_unique]
      simp only [F, Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂, Matrix.of_apply,
        Matrix.one_apply, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ,
        ↓reduceIte]
      cases j with
      | inl v =>
        cases v; rw [hEAE_ll, hEAE_rl]; simp only [B, Matrix.fromBlocks_apply₂₁, Matrix.zero_apply]
        field_simp [hn]; ring
      | inr z =>
        rw [hEAE_lr, hEAE_rr]; simp only [B, Matrix.fromBlocks_apply₂₂, Matrix.submatrix_apply]
        field_simp [hn]; ring
  calc (M + J).det
      = A.det := (Matrix.det_submatrix_equiv_self e (M + J)).symm
    _ = (F * (E * A * Eᵀ)).det := by
        simp only [Matrix.det_mul, Matrix.det_transpose, E, F, Matrix.det_fromBlocks_zero₂₁,
          Matrix.det_fromBlocks_zero₁₂, Matrix.det_one, one_mul, mul_one]
    _ = B.det := congrArg Matrix.det hFEAE
    _ = n ^ 2 * (M.submatrix (Subtype.val : β → α) Subtype.val).det := by
        rw [Matrix.det_fromBlocks_zero₂₁, Matrix.det_unique]; simp

/-! ### Even Dirichlet character sums -/

private lemma fract_mul_div_eq_zmod_val_div {p : ℕ} [NeZero p] (a b : ℕ) :
    Int.fract (((a : ℤ) * (b : ℤ) : ℝ) / p) =
      ((((a : ZMod p) * (b : ZMod p)).val : ℕ) : ℝ) / p := by
  have hp0 : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr (NeZero.pos p)
  rw [show ((a : ZMod p) * (b : ZMod p)).val = (a * b) % p by rw [← Nat.cast_mul, ZMod.val_natCast]]
  have h1 : ((a * b : ℕ) : ℝ) =
      (p : ℝ) * (((a * b) / p : ℕ) : ℝ) + (((a * b) % p : ℕ) : ℝ) := by
    exact_mod_cast (Nat.div_add_mod (a * b) p).symm
  have hcast : ((a : ℤ) * (b : ℤ) : ℝ) / p =
      ((((a * b) / p : ℕ) : ℤ) : ℝ) + (((a * b) % p : ℕ) : ℝ) / p := by
    rw [show ((a : ℤ) * (b : ℤ) : ℝ) = ((a * b : ℕ) : ℝ) by push_cast; rfl, h1, Int.cast_natCast]
    field_simp [hp0.ne']
  rw [hcast, Int.fract_intCast_add, Int.fract_eq_self.mpr]
  exact ⟨by positivity, (div_lt_one hp0).mpr (Nat.cast_lt.mpr (Nat.mod_lt _ (NeZero.pos p)))⟩

private lemma two_mul_sum_fin_half_eq_sum_zmod {p : ℕ} [NeZero p] (hp : p.Prime) (hp5 : 5 ≤ p)
    (g : ZMod p → ℂ) (hg0 : g 0 = 0) (heven : ∀ x : ZMod p, g (-x) = g x) :
    2 * ∑ a : Fin ((p - 1) / 2), g ((a.val + 1 : ℕ) : ZMod p) = ∑ x : ZMod p, g x := by
  obtain ⟨k, hk⟩ := hp.odd_of_ne_two (by omega)
  let φ : Fin ((p - 1) / 2) ⊕ Fin ((p - 1) / 2) → {x : ZMod p // x ≠ 0} :=
    Sum.elim
      (fun a ↦ ⟨((a.val + 1 : ℕ) : ZMod p), zmod_succ_ne_zero hp5 a⟩)
      (fun a ↦ ⟨-((a.val + 1 : ℕ) : ZMod p), neg_ne_zero.mpr (zmod_succ_ne_zero hp5 a)⟩)
  have hφ_inj : Function.Injective φ := by
    intro u v huv
    have hval := congrArg Subtype.val huv
    cases u with
    | inl a =>
      cases v with
      | inl b => exact congrArg Sum.inl (zmod_succ_eq_or_neg_eq hp5 (Or.inl hval.symm))
      | inr b => exact absurd hval (zmod_succ_ne_neg hp5)
    | inr a =>
      cases v with
      | inl b => exact absurd hval.symm (zmod_succ_ne_neg hp5)
      | inr b =>
        exact congrArg Sum.inr (zmod_succ_eq_or_neg_eq hp5 (Or.inl (neg_inj.mp hval).symm))
  have hcard : Fintype.card (Fin ((p - 1) / 2) ⊕ Fin ((p - 1) / 2)) =
      Fintype.card {x : ZMod p // x ≠ 0} := by
    rw [Fintype.card_sum, Fintype.card_fin, Fintype.card_subtype_compl,
      Fintype.card_subtype_eq, ZMod.card]
    omega
  let e := Equiv.ofBijective φ ((Fintype.bijective_iff_injective_and_card φ).mpr ⟨hφ_inj, hcard⟩)
  have hsum_ne : ∑ x : {x : ZMod p // x ≠ 0}, g x.val = ∑ x : ZMod p, g x := by
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun x : ZMod p ↦ x ≠ 0) g]
    have h0 : ∑ x ∈ Finset.univ.filter (fun x : ZMod p ↦ ¬ x ≠ 0), g x = 0 :=
      Finset.sum_eq_zero fun x hx ↦ by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_not] at hx
        rw [hx, hg0]
    rw [h0, add_zero, ← Finset.sum_subtype (Finset.univ.filter fun x : ZMod p ↦ x ≠ 0) (by simp)]
  rw [← hsum_ne, ← Fintype.sum_equiv e (fun u ↦ g (e u).val) (fun x ↦ g x.val) (fun _ ↦ rfl),
    Fintype.sum_sum_type]
  simp only [e, Equiv.ofBijective_apply, φ, Sum.elim_inl, Sum.elim_inr, heven]
  ring

private lemma bernoulliFun_two_zmod_even {p : ℕ} [NeZero p] (x : ZMod p) :
    bernoulliFun 2 (((-x).val : ℝ) / p) = bernoulliFun 2 ((x.val : ℝ) / p) := by
  have hp0 : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr (NeZero.pos p)
  by_cases hx : x = 0
  · simp [hx]
  · have hneg_val : (-x).val = p - x.val := by
      rw [ZMod.neg_val, ite_eq_right_iff.mpr fun h ↦ absurd h hx]
    rw [hneg_val, Nat.cast_sub (le_of_lt x.val_lt), sub_div, div_self hp0.ne',
      bernoulliFun_two, bernoulliFun_two]
    ring

private lemma sum_bernoulliFun_two_zmod {p : ℕ} [NeZero p] :
    ∑ x : ZMod p, bernoulliFun 2 ((x.val : ℝ) / p) = 1 / (6 * (p : ℝ)) := by
  have hp0 : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne p)
  have hmul := bernoulliFun_mul 2 (NeZero.ne p) 0
  simp only [mul_zero, zero_add] at hmul
  have hsum : ∑ x : ZMod p, bernoulliFun 2 ((x.val : ℝ) / p) =
      ∑ i ∈ Finset.range p, bernoulliFun 2 ((i : ℝ) / p) := by
    rw [← Fin.sum_univ_eq_sum_range (fun i ↦ bernoulliFun 2 ((i : ℝ) / p)) p]
    let e : Fin p ≃ ZMod p :=
      { toFun := fun i ↦ (i.val : ZMod p), invFun := fun x ↦ ⟨x.val, x.val_lt⟩
        left_inv := fun i ↦ Fin.ext (ZMod.val_natCast_of_lt i.isLt)
        right_inv := fun x ↦ ZMod.natCast_zmod_val x }
    refine (Fintype.sum_equiv e _ _ fun i ↦ ?_).symm
    have hval : (e i).val = i.val := ZMod.val_natCast_of_lt i.isLt
    rw [hval]
  rw [hsum]; rw [bernoulliFun_two] at hmul
  have hmul' : (1 / 6 : ℝ) = (p : ℝ) * ∑ i ∈ Finset.range p, bernoulliFun 2 ((i : ℝ) / p) := by
    rw [show (p : ℝ) ^ 2 / (p : ℝ) = (p : ℝ) by field_simp [hp0]] at hmul
    linarith
  field_simp [hp0]; linarith

private lemma gamma1BernoulliMatrix_row_sum {p : ℕ} [NeZero p] (hp : p.Prime) (hp5 : 5 ≤ p)
    (i : Fin ((p - 1) / 2) ⊕ Fin ((p - 1) / 2)) :
    ∑ j : Fin ((p - 1) / 2) ⊕ Fin ((p - 1) / 2),
      ((gamma1BernoulliMatrix p i j : ℝ) : ℂ) = 0 := by
  obtain ⟨k, hk⟩ := hp.odd_of_ne_two (by omega)
  have : Fact p.Prime := ⟨hp⟩
  have hdiag : ∀ b : Fin ((p - 1) / 2),
      ∑ a : Fin ((p - 1) / 2),
        (((p : ℝ) / 2 *
          bernoulliFun 2 (Int.fract (((a.val + 1 : ℤ) * (b.val + 1 : ℤ) : ℝ) / p)) : ℝ) : ℂ) =
        -(((p - 1) / 2 : ℕ) : ℂ) / 12 := fun b ↦ by
    have hb_ne := zmod_succ_ne_zero hp5 b
    let g : ZMod p → ℂ := fun x ↦
      if x = 0 then 0 else (((p : ℝ) / 2 * bernoulliFun 2 ((x.val : ℝ) / p) : ℝ) : ℂ)
    have hg0 : g 0 = 0 := by simp [g]
    have hg_even : ∀ x : ZMod p, g (-x) = g x := fun x ↦ by
      by_cases hx : x = 0
      · simp [g, hx]
      · simp only [g, neg_eq_zero, hx, ↓reduceIte, bernoulliFun_two_zmod_even]
    have hcongr : ∑ a : Fin ((p - 1) / 2),
        (((p : ℝ) / 2 *
          bernoulliFun 2 (Int.fract (((a.val + 1 : ℤ) * (b.val + 1 : ℤ) : ℝ) / p)) : ℝ) : ℂ) =
        ∑ a : Fin ((p - 1) / 2), g (((a.val + 1 : ℕ) : ZMod p) * ((b.val + 1 : ℕ) : ZMod p)) := by
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      have hab_ne : ((a.val + 1 : ℕ) : ZMod p) * ((b.val + 1 : ℕ) : ZMod p) ≠ 0 :=
        mul_ne_zero (zmod_succ_ne_zero hp5 a) hb_ne
      simp only [g, hab_ne, ↓reduceIte]
      congr 2
      have hfr := fract_mul_div_eq_zmod_val_div (p := p) (a.val + 1) (b.val + 1)
      push_cast at hfr ⊢; rw [hfr]
    have h2 := two_mul_sum_fin_half_eq_sum_zmod hp hp5
      (fun x ↦ g (x * ((b.val + 1 : ℕ) : ZMod p))) (by simp [g])
      (fun x ↦ by rw [neg_mul]; exact hg_even _)
    have hsum_g : ∑ x : ZMod p, g (x * ((b.val + 1 : ℕ) : ZMod p)) = ∑ y : ZMod p, g y :=
      Fintype.sum_equiv (Equiv.mulRight₀ ((b.val + 1 : ℕ) : ZMod p) hb_ne) _ _ (fun _ ↦ rfl)
    have hsum_y : ∑ y : ZMod p, g y =
        ((p : ℂ) / 2) * ((1 / (6 * (p : ℝ)) : ℝ) : ℂ) - ((p : ℂ) / 2) * ((1 / 6 : ℝ) : ℂ) := by
      have htot : ∑ y : ZMod p,
            (((p : ℝ) / 2 * bernoulliFun 2 ((y.val : ℝ) / p) : ℝ) : ℂ) =
          ∑ y ∈ Finset.univ.erase 0, g y +
            (((p : ℝ) / 2 * bernoulliFun 2 ((0 : ZMod p).val / (p : ℝ)) : ℝ) : ℂ) := by
        rw [add_comm, ← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : ZMod p))]
        congr 1
        exact Finset.sum_congr rfl fun y hy ↦ by simp only [g, Finset.ne_of_mem_erase hy,
          ↓reduceIte]
      have hg_sum : ∑ y : ZMod p, g y = ∑ y ∈ Finset.univ.erase 0, g y := by
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : ZMod p)), hg0, zero_add]
      have hreal : ∑ y : ZMod p,
            (((p : ℝ) / 2 * bernoulliFun 2 ((y.val : ℝ) / p) : ℝ) : ℂ) =
          ((p : ℂ) / 2) * ((1 / (6 * (p : ℝ)) : ℝ) : ℂ) := by
        rw [← Complex.ofReal_sum, ← Finset.mul_sum, sum_bernoulliFun_two_zmod]; push_cast; rfl
      have hzero : (((p : ℝ) / 2 * bernoulliFun 2 ((0 : ZMod p).val / (p : ℝ)) : ℝ) : ℂ) =
          ((p : ℂ) / 2) * ((1 / 6 : ℝ) : ℂ) := by simp [bernoulliFun_two]
      rw [hg_sum]; linear_combination hreal - htot - hzero
    have h2h : (2 : ℂ) * (((p - 1) / 2 : ℕ) : ℂ) = (p : ℂ) - 1 := by
      have h1 : ((2 * ((p - 1) / 2) + 1 : ℕ) : ℂ) = (p : ℂ) := by
        exact_mod_cast (by omega : 2 * ((p - 1) / 2) + 1 = p)
      push_cast at h1; linear_combination h1
    have hfinal : (2 : ℂ) * ∑ a : Fin ((p - 1) / 2),
        (((p : ℝ) / 2 *
          bernoulliFun 2 (Int.fract (((a.val + 1 : ℤ) * (b.val + 1 : ℤ) : ℝ) / p)) : ℝ) : ℂ) =
        -((p : ℂ) - 1) / 12 := by
      rw [hcongr, h2, hsum_g, hsum_y]; push_cast
      have hp0' : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne p)
      field_simp [hp0']; ring
    linear_combination (hfinal + h2h / 12) / 2
  rw [Fintype.sum_sum_type]
  cases i with
  | inl b =>
    simp only [gamma1BernoulliMatrix_inl_inl, gamma1BernoulliMatrix_inl_inr, hdiag b,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    push_cast; ring
  | inr b =>
    simp only [gamma1BernoulliMatrix_inr_inl, gamma1BernoulliMatrix_inr_inr, hdiag b,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    push_cast; ring

private lemma gamma1BernoulliMatrix_symm (p : ℕ)
    (i j : Fin ((p - 1) / 2) ⊕ Fin ((p - 1) / 2)) :
    gamma1BernoulliMatrix p i j = gamma1BernoulliMatrix p j i := by
  cases i <;> cases j <;> simp [mul_comm]

private lemma card_even_dirichletCharacter {p : ℕ} [NeZero p] (hp : p.Prime) (hp5 : 5 ≤ p)
    [DecidablePred (DirichletCharacter.Even : DirichletCharacter ℂ p → Prop)] :
    Fintype.card {χ : DirichletCharacter ℂ p // χ.Even} = (p - 1) / 2 := by
  have : NeZero (Monoid.exponent (ZMod p)ˣ) := ⟨Monoid.exponent_ne_zero_of_finite⟩
  have : HasEnoughRootsOfUnity ℂ (Monoid.exponent (ZMod p)ˣ) :=
    HasEnoughRootsOfUnity.of_card_le (Complex.card_rootsOfUnity _).ge
  obtain ⟨ψ, hψ_odd⟩ := DirichletCharacter.exists_odd (R := ℂ) (n := p) (by omega)
  have hodd_iff : ∀ χ : DirichletCharacter ℂ p, (ψ * χ).Even ↔ ¬ χ.Even := fun χ ↦ by
    constructor
    · intro h1 h2
      have hneg : (ψ * χ) (-1) = -1 := by rw [MulChar.mul_apply, hψ_odd, h2, mul_one]
      rw [h1] at hneg; norm_num at hneg
    · intro hnot
      have hχ_odd : χ.Odd := (DirichletCharacter.even_or_odd (ψ := χ)).resolve_left hnot
      change (ψ * χ) (-1) = 1
      rw [MulChar.mul_apply, hψ_odd, hχ_odd]; norm_num
  have hcard_compl : Fintype.card {χ : DirichletCharacter ℂ p // ¬ χ.Even} =
      Fintype.card {χ : DirichletCharacter ℂ p // χ.Even} :=
    Fintype.card_congr
      { toFun := fun ⟨χ, hχ⟩ ↦ ⟨ψ * χ, (hodd_iff χ).mpr hχ⟩
        invFun := fun ⟨χ, hχ⟩ ↦ ⟨ψ⁻¹ * χ, fun hev ↦ by
          have h2 : ψ * (ψ⁻¹ * χ) = χ := by simp [← mul_assoc]
          exact ((hodd_iff (ψ⁻¹ * χ)).mp (h2.symm ▸ hχ)) hev⟩
        left_inv := fun ⟨χ, _⟩ ↦ Subtype.ext (by simp [← mul_assoc])
        right_inv := fun ⟨χ, _⟩ ↦ Subtype.ext (by simp [← mul_assoc]) }
  have hcompl := Fintype.card_subtype_compl (fun χ : DirichletCharacter ℂ p ↦ χ.Even)
  have hle := Fintype.card_subtype_le (fun χ : DirichletCharacter ℂ p ↦ χ.Even)
  have htot : Fintype.card (DirichletCharacter ℂ p) = p - 1 := by
    rw [← Nat.card_eq_fintype_card,
      DirichletCharacter.card_eq_totient_of_hasEnoughRootsOfUnity, Nat.totient_prime hp]
  obtain ⟨k, hk⟩ := hp.odd_of_ne_two (by omega)
  omega

private lemma star_dirichletCharacter_apply {p : ℕ} [NeZero p]
    (χ : DirichletCharacter ℂ p) (x : ZMod p) :
    starRingEnd ℂ (χ x) = (χ⁻¹) x := by
  by_cases hx : IsUnit x
  · obtain ⟨u, rfl⟩ := hx
    have hpow : χ (u : ZMod p) ^ Fintype.card (ZMod p)ˣ = 1 := by
      rw [← map_pow, ← Units.val_pow_eq_pow_val, pow_card_eq_one, Units.val_one, map_one]
    have hnorm : ‖χ (u : ZMod p)‖ = 1 := by
      have h1 : ‖χ (u : ZMod p)‖ ^ Fintype.card (ZMod p)ˣ = 1 := by
        rw [← norm_pow, hpow, norm_one]
      exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) Fintype.card_pos.ne').mp h1
    have hmul : starRingEnd ℂ (χ (u : ZMod p)) * χ (u : ZMod p) = 1 := by
      rw [Complex.conj_mul', hnorm]; simp
    have hinv : (χ⁻¹) (u : ZMod p) * χ (u : ZMod p) = 1 := by
      rw [← MulChar.mul_apply, inv_mul_cancel, MulChar.one_apply u.isUnit]
    have hne : χ (u : ZMod p) ≠ 0 := fun hz ↦ by
      rw [hz, norm_zero] at hnorm; norm_num at hnorm
    exact mul_right_cancel₀ hne (hmul.trans hinv.symm)
  · rw [MulChar.map_nonunit _ hx, MulChar.map_nonunit _ hx, map_zero]

private lemma star_generalizedBernoulli_two {p : ℕ} [NeZero p] (χ : DirichletCharacter ℂ p) :
    starRingEnd ℂ (χ.generalizedBernoulli 2) = χ⁻¹.generalizedBernoulli 2 := by
  rw [DirichletCharacter.generalizedBernoulli_eq_pow_mul_sum_bernoulli_eval χ (by norm_num),
    DirichletCharacter.generalizedBernoulli_eq_pow_mul_sum_bernoulli_eval χ⁻¹ (by norm_num)]
  simp only [Nat.reduceSub, pow_one, map_mul, map_natCast, map_sum]
  congr 1
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [star_dirichletCharacter_apply]
  congr 1
  change starRingEnd ℂ (algebraMap ℚ ℂ _) = algebraMap ℚ ℂ _
  rw [show (algebraMap ℚ ℂ : ℚ → ℂ) = (algebraMap ℝ ℂ).comp (algebraMap ℚ ℝ) from rfl]
  simp

private lemma sum_zmod_bernoulliFun_two_mul_char {p : ℕ} [NeZero p]
    (χ : DirichletCharacter ℂ p) :
    ∑ y : ZMod p,
        (((p : ℝ) / 2 * bernoulliFun 2 ((y.val : ℝ) / p) : ℝ) : ℂ) * χ y =
      (1 / 2 : ℂ) * χ.generalizedBernoulli 2 := by
  rw [DirichletCharacter.generalizedBernoulli_eq_pow_mul_sum_bernoulli_eval χ (by norm_num)]
  simp only [Nat.reduceSub, pow_one, Finset.mul_sum]
  refine Finset.sum_congr rfl fun y _ ↦ ?_
  have hber : algebraMap ℚ ℂ ((Polynomial.bernoulli 2).eval ((y.val : ℚ) / p)) =
      (bernoulliFun 2 ((y.val : ℝ) / p) : ℂ) := by
    rw [bernoulliFun_two]
    have heval : (Polynomial.bernoulli 2).eval ((y.val : ℚ) / p) =
        ((y.val : ℚ) / p) ^ 2 - ((y.val : ℚ) / p) + 1 / 6 := by
      simp [Polynomial.bernoulli_def, Finset.sum_range_succ, bernoulli, Nat.choose]
      ring
    rw [heval]
    simp only [map_add, map_sub, map_pow, map_div₀, map_natCast, map_one, map_ofNat]
    push_cast; ring
  rw [hber]; push_cast; ring

private lemma takagiCuspidalFormula_eq_ofReal_norm {p : ℕ} [NeZero p] :
    takagiCuspidalFormula p = ((‖takagiCuspidalFormula p‖ : ℝ) : ℂ) := by
  classical
  rw [takagiCuspidalFormula_def]
  let T := {χ : DirichletCharacter ℂ p // χ.Even ∧ χ ≠ 1}
  have : Fintype T := Fintype.ofFinite T
  rw [finprod_eq_prod_of_fintype]
  let z : ℂ := (p : ℂ) * ∏ χ : T, (1 / 4 : ℂ) * χ.val.generalizedBernoulli 2
  let invT : T ≃ T :=
    { toFun := fun ⟨χ, hev, hne⟩ ↦
        ⟨χ⁻¹, (DirichletCharacter.even_inv_iff χ).mpr hev, inv_ne_one.mpr hne⟩
      invFun := fun ⟨χ, hev, hne⟩ ↦
        ⟨χ⁻¹, (DirichletCharacter.even_inv_iff χ).mpr hev, inv_ne_one.mpr hne⟩
      left_inv := fun ⟨χ, _, _⟩ ↦ Subtype.ext (inv_inv χ)
      right_inv := fun ⟨χ, _, _⟩ ↦ Subtype.ext (inv_inv χ) }
  have hz_conj : starRingEnd ℂ z = z := by
    simp only [z, map_mul, map_natCast, map_prod, map_div₀, map_one, map_ofNat,
      star_generalizedBernoulli_two]
    congr 1
    exact Fintype.prod_equiv invT _ _ (fun _ ↦ rfl)
  have hz_eq : z = (z.re : ℂ) := Complex.ext rfl (Complex.conj_eq_iff_im.mp hz_conj)
  change z ^ 2 = ((‖z ^ 2‖ : ℝ) : ℂ)
  rw [hz_eq]; norm_cast; rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg z.re)]

private lemma even_eval_neg {p : ℕ} (χ : DirichletCharacter ℂ p) (hχ : χ.Even) (x : ZMod p) :
    χ (-x) = χ x := by
  rw [neg_eq_neg_one_mul, map_mul, hχ, one_mul]

private lemma sum_fin_half_bernoulli_mul_one {p : ℕ} [NeZero p] (hp : p.Prime) (hp5 : 5 ≤ p)
    (c : Fin ((p - 1) / 2)) :
    ∑ a : Fin ((p - 1) / 2),
        (((p : ℝ) / 2 *
          bernoulliFun 2 (Int.fract (((a.val + 1 : ℤ) * (c.val + 1 : ℤ) : ℝ) / p)) : ℝ) : ℂ) *
          (1 : DirichletCharacter ℂ p) ((a.val + 1 : ℕ) : ZMod p) =
      -((((p - 1) / 2 : ℕ) : ℂ) / 12) := by
  have : Fact p.Prime := ⟨hp⟩
  have h1 : ∑ a : Fin ((p - 1) / 2),
      (((p : ℝ) / 2 *
        bernoulliFun 2 (Int.fract (((a.val + 1 : ℤ) * (c.val + 1 : ℤ) : ℝ) / p)) : ℝ) : ℂ) *
        (1 : DirichletCharacter ℂ p) ((a.val + 1 : ℕ) : ZMod p) =
      ∑ a : Fin ((p - 1) / 2),
        (((p : ℝ) / 2 *
          bernoulliFun 2 (Int.fract (((a.val + 1 : ℤ) * (c.val + 1 : ℤ) : ℝ) / p)) : ℝ) : ℂ) :=
    Finset.sum_congr rfl fun a _ ↦ by
      rw [MulChar.one_apply (isUnit_iff_ne_zero.mpr (zmod_succ_ne_zero hp5 a)), mul_one]
  rw [h1]
  have hr := gamma1BernoulliMatrix_row_sum hp hp5 (Sum.inl c)
  rw [Fintype.sum_sum_type] at hr
  simp only [gamma1BernoulliMatrix_inl_inl, gamma1BernoulliMatrix_inl_inr,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hr
  push_cast at hr ⊢; linear_combination hr

private lemma sum_fin_half_bernoulli_mul_char {p : ℕ} [NeZero p] (hp : p.Prime) (hp5 : 5 ≤ p)
    (χ : DirichletCharacter ℂ p) (hχ : χ.Even) (c : Fin ((p - 1) / 2)) :
    ∑ a : Fin ((p - 1) / 2),
        (((p : ℝ) / 2 *
          bernoulliFun 2 (Int.fract (((a.val + 1 : ℤ) * (c.val + 1 : ℤ) : ℝ) / p)) : ℝ) : ℂ) *
          χ ((a.val + 1 : ℕ) : ZMod p) =
      (1 / 4 : ℂ) * χ.generalizedBernoulli 2 * χ⁻¹ ((c.val + 1 : ℕ) : ZMod p) := by
  have : Fact p.Prime := ⟨hp⟩
  have hc_ne := zmod_succ_ne_zero hp5 c
  let g : ZMod p → ℂ := fun x ↦
    (((p : ℝ) / 2 * bernoulliFun 2 (((x * ((c.val + 1 : ℕ) : ZMod p)).val : ℝ) / p) : ℝ) : ℂ) *
      χ x
  have hg0 : g 0 = 0 := by simp [g, MulChar.map_nonunit _ (not_isUnit_zero (M₀ := ZMod p))]
  have hg_even : ∀ x : ZMod p, g (-x) = g x := fun x ↦ by
    simp only [g, neg_mul, bernoulliFun_two_zmod_even, even_eval_neg χ hχ x]
  have h2 := two_mul_sum_fin_half_eq_sum_zmod hp hp5 g hg0 hg_even
  have hchg : ∑ x : ZMod p, g x =
      (∑ y : ZMod p, (((p : ℝ) / 2 * bernoulliFun 2 ((y.val : ℝ) / p) : ℝ) : ℂ) * χ y) *
        χ⁻¹ ((c.val + 1 : ℕ) : ZMod p) := by
    rw [Finset.sum_mul]
    refine Fintype.sum_equiv (Equiv.mulRight₀ ((c.val + 1 : ℕ) : ZMod p) hc_ne) g _ fun x ↦ ?_
    simp only [g, Equiv.mulRight₀_apply]
    obtain ⟨u, hu⟩ := isUnit_iff_ne_zero.mpr hc_ne
    have hmul_inv : χ (x * (u : ZMod p)) * χ⁻¹ (u : ZMod p) = χ x := by
      rw [map_mul, mul_assoc, ← MulChar.mul_apply, mul_inv_cancel,
        MulChar.one_apply u.isUnit, mul_one]
    rw [← hu]
    linear_combination (((p : ℝ) / 2 *
      bernoulliFun 2 (((x * (u : ZMod p)).val : ℝ) / p) : ℝ) : ℂ) * hmul_inv.symm
  have hcongr : ∑ a : Fin ((p - 1) / 2),
      (((p : ℝ) / 2 *
        bernoulliFun 2 (Int.fract (((a.val + 1 : ℤ) * (c.val + 1 : ℤ) : ℝ) / p)) : ℝ) : ℂ) *
        χ ((a.val + 1 : ℕ) : ZMod p) =
      ∑ a : Fin ((p - 1) / 2), g ((a.val + 1 : ℕ) : ZMod p) :=
    Finset.sum_congr rfl fun a _ ↦ by
      simp only [g]; congr 3
      have hfr := fract_mul_div_eq_zmod_val_div (p := p) (a.val + 1) (c.val + 1)
      push_cast at hfr ⊢; rw [hfr]
  rw [hcongr]
  rw [sum_zmod_bernoulliFun_two_mul_char χ] at hchg
  linear_combination (h2 + hchg) / 2

private lemma sum_fin_half_char_one {p : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p) :
    ∑ a : Fin ((p - 1) / 2), (1 : DirichletCharacter ℂ p) ((a.val + 1 : ℕ) : ZMod p) =
      (((p - 1) / 2 : ℕ) : ℂ) := by
  have : Fact p.Prime := ⟨hp⟩
  have h1 : ∑ a : Fin ((p - 1) / 2), (1 : DirichletCharacter ℂ p) ((a.val + 1 : ℕ) : ZMod p) =
      ∑ _a : Fin ((p - 1) / 2), (1 : ℂ) :=
    Finset.sum_congr rfl fun a _ ↦
      MulChar.one_apply (isUnit_iff_ne_zero.mpr (zmod_succ_ne_zero hp5 a))
  rw [h1, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]

private lemma sum_fin_half_char_ne_one {p : ℕ} [NeZero p] (hp : p.Prime) (hp5 : 5 ≤ p)
    (χ : DirichletCharacter ℂ p) (hχ : χ.Even) (hχ1 : χ ≠ 1) :
    ∑ a : Fin ((p - 1) / 2), χ ((a.val + 1 : ℕ) : ZMod p) = 0 := by
  have : Fact p.Prime := ⟨hp⟩
  have h2 := two_mul_sum_fin_half_eq_sum_zmod hp hp5 (fun x ↦ χ x)
    (MulChar.map_nonunit _ (not_isUnit_zero (M₀ := ZMod p))) (even_eval_neg χ hχ)
  rw [MulChar.sum_eq_zero_of_ne_one hχ1] at h2
  linear_combination h2 / 2

/-! ### Spectral diagonalization and Takagi determinant identity -/

private def charEps (b : Bool) : ℂ := if b then 1 else -1

private def charMat (p : ℕ) :
    Matrix (Fin ((p - 1) / 2) ⊕ Fin ((p - 1) / 2))
      ({χ : DirichletCharacter ℂ p // χ.Even} × Bool) ℂ :=
  Matrix.of fun
    | Sum.inl a, (χ, _) => χ.val ((a.val + 1 : ℕ) : ZMod p)
    | Sum.inr a, (χ, b) => charEps b * χ.val ((a.val + 1 : ℕ) : ZMod p)

private def charInvPerm (p : ℕ) :
    Equiv.Perm ({χ : DirichletCharacter ℂ p // χ.Even} × Bool) where
  toFun := fun (χ, b) ↦ (⟨χ.val⁻¹, (DirichletCharacter.even_inv_iff χ.val).mpr χ.property⟩, b)
  invFun := fun (χ, b) ↦ (⟨χ.val⁻¹, (DirichletCharacter.even_inv_iff χ.val).mpr χ.property⟩, b)
  left_inv := fun (⟨_, _⟩, _) ↦ by simp
  right_inv := fun (⟨_, _⟩, _) ↦ by simp

private def charEig (p : ℕ) [NeZero p] [DecidableEq (DirichletCharacter ℂ p)] :
    ({χ : DirichletCharacter ℂ p // χ.Even} × Bool) → ℂ
  | (χ, b) =>
    if χ.val = 1 then (if b then (p - 1 : ℂ) else -(p - 1 : ℂ) / 12)
    else (1 / 4 : ℂ) * χ.val.generalizedBernoulli 2

private lemma conjTranspose_charMat_mul {p : ℕ} [NeZero p] (hp : p.Prime) (hp5 : 5 ≤ p)
    [DecidableEq {χ : DirichletCharacter ℂ p // χ.Even}] :
    (charMat p)ᴴ * charMat p =
      (p - 1 : ℂ) • (1 : Matrix ({χ : DirichletCharacter ℂ p // χ.Even} × Bool) _ ℂ) := by
  have : Fact p.Prime := ⟨hp⟩
  ext ⟨χ₁, b₁⟩ ⟨χ₂, b₂⟩
  rw [Matrix.mul_apply, Fintype.sum_sum_type]
  simp only [Matrix.conjTranspose_apply, charMat, Matrix.of_apply, star_mul',
    Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
  have heps_star : star (charEps b₁) = charEps b₁ := by cases b₁ <;> simp [charEps]
  have hcombine :
      ∑ a : Fin ((p - 1) / 2),
          star (χ₁.val ((a.val + 1 : ℕ) : ZMod p)) * χ₂.val ((a.val + 1 : ℕ) : ZMod p) +
        ∑ a : Fin ((p - 1) / 2),
          star (charEps b₁) * star (χ₁.val ((a.val + 1 : ℕ) : ZMod p)) *
            (charEps b₂ * χ₂.val ((a.val + 1 : ℕ) : ZMod p)) =
        (1 + charEps b₁ * charEps b₂) *
          ∑ a : Fin ((p - 1) / 2), (χ₁.val⁻¹ * χ₂.val) ((a.val + 1 : ℕ) : ZMod p) := by
    rw [heps_star, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    have hst : star (χ₁.val ((a.val + 1 : ℕ) : ZMod p)) = χ₁.val⁻¹ ((a.val + 1 : ℕ) : ZMod p) :=
      star_dirichletCharacter_apply χ₁.val _
    rw [hst, MulChar.mul_apply]; ring
  rw [hcombine]
  by_cases hb : b₁ = b₂
  · subst hb
    have heps2 : 1 + charEps b₁ * charEps b₁ = 2 := by cases b₁ <;> simp [charEps] <;> norm_num
    rw [heps2]
    have hprod_even : (χ₁.val⁻¹ * χ₂.val).Even := by
      change (χ₁.val⁻¹ * χ₂.val) (-1) = 1
      rw [MulChar.mul_apply,
          (DirichletCharacter.even_inv_iff χ₁.val).mpr χ₁.property, χ₂.property, mul_one]
    rw [two_mul_sum_fin_half_eq_sum_zmod hp hp5 (fun x ↦ (χ₁.val⁻¹ * χ₂.val) x)
      (MulChar.map_nonunit _ (not_isUnit_zero (M₀ := ZMod p))) (even_eval_neg _ hprod_even)]
    by_cases hχ : χ₁ = χ₂
    · subst hχ
      simp only [inv_mul_cancel, ↓reduceIte, mul_one]
      have h1 : ∑ x : ZMod p, (1 : DirichletCharacter ℂ p) x = (p.totient : ℂ) := by
        have := DirichletCharacter.generalizedBernoulli_zero_one (R := ℂ) (N := p)
        rw [DirichletCharacter.generalizedBernoulli_zero] at this
        have hp0 : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne p)
        have hcast : algebraMap ℚ ℂ (p : ℚ)⁻¹ = (p : ℂ)⁻¹ := by simp
        rw [hcast] at this
        exact mul_left_cancel₀ (inv_ne_zero hp0) this
      rw [h1, Nat.totient_prime hp, Nat.cast_sub (by omega), Nat.cast_one]
    · have hne1 : χ₁.val⁻¹ * χ₂.val ≠ 1 := fun h1 ↦ hχ (Subtype.ext (inv_mul_eq_one.mp h1))
      rw [MulChar.sum_eq_zero_of_ne_one hne1]
      simp [hχ]
  · have heps0 : 1 + charEps b₁ * charEps b₂ = 0 := by cases b₁ <;> cases b₂ <;> simp_all [charEps]
    rw [heps0, zero_mul]
    simp [hb]

private lemma bernoulliMatrix_add_ones_mul_charMat {p : ℕ} [NeZero p] (hp : p.Prime) (hp5 : 5 ≤ p)
    [DecidableEq (DirichletCharacter ℂ p)]
    [Fintype ({χ : DirichletCharacter ℂ p // χ.Even} × Bool)] :
    ((gamma1BernoulliMatrix p).map (algebraMap ℝ ℂ) + Matrix.of fun _ _ ↦ (1 : ℂ)) * charMat p =
      (charMat p).submatrix id (charInvPerm p) * Matrix.diagonal (charEig p) := by
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨k, hk⟩ := hp.odd_of_ne_two (by omega)
  have h2h : (2 : ℂ) * (((p - 1) / 2 : ℕ) : ℂ) = (p - 1 : ℂ) := by
    have h1 : ((2 * ((p - 1) / 2) + 1 : ℕ) : ℂ) = (p : ℂ) := by
      exact_mod_cast (by omega : 2 * ((p - 1) / 2) + 1 = p)
    push_cast at h1; linear_combination h1
  ext x ⟨χ, b⟩
  rw [Matrix.mul_apply, Matrix.mul_diagonal, Matrix.submatrix_apply, id_eq, Fintype.sum_sum_type]
  cases x with
  | inl c =>
    simp only [Matrix.add_apply, Matrix.map_apply, Matrix.of_apply,
      gamma1BernoulliMatrix_inl_inl, gamma1BernoulliMatrix_inl_inr, charMat, charInvPerm,
      Equiv.coe_fn_mk, add_mul, one_mul, Finset.sum_add_distrib]
    have ht1 : ∑ a : Fin ((p - 1) / 2),
        (algebraMap ℝ ℂ (1 / 12 : ℝ)) * (charEps b * χ.val ((a.val + 1 : ℕ) : ZMod p)) =
        (1 / 12 : ℂ) * charEps b * ∑ a : Fin ((p - 1) / 2), χ.val ((a.val + 1 : ℕ) : ZMod p) := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by push_cast; ring
    have ht2 : ∑ a : Fin ((p - 1) / 2), charEps b * χ.val ((a.val + 1 : ℕ) : ZMod p) =
        charEps b * ∑ a : Fin ((p - 1) / 2), χ.val ((a.val + 1 : ℕ) : ZMod p) := by
            rw [Finset.mul_sum]
    change ∑ a : Fin ((p - 1) / 2),
        (((p : ℝ) / 2 *
          bernoulliFun 2 (Int.fract (((a.val + 1 : ℤ) * (c.val + 1 : ℤ) : ℝ) / p)) : ℝ) : ℂ) *
          χ.val ((a.val + 1 : ℕ) : ZMod p) +
        ∑ a : Fin ((p - 1) / 2), χ.val ((a.val + 1 : ℕ) : ZMod p) +
        (∑ a : Fin ((p - 1) / 2),
          (algebraMap ℝ ℂ (1 / 12 : ℝ)) * (charEps b * χ.val ((a.val + 1 : ℕ) : ZMod p)) +
          ∑ a : Fin ((p - 1) / 2), charEps b * χ.val ((a.val + 1 : ℕ) : ZMod p)) =
        χ.val⁻¹ ((c.val + 1 : ℕ) : ZMod p) * charEig p (χ, b)
    rw [ht1, ht2]
    by_cases hχ1 : χ.val = 1
    · have hc1 : (1 : DirichletCharacter ℂ p)⁻¹ ((c.val + 1 : ℕ) : ZMod p) = 1 := by
        rw [inv_one, MulChar.one_apply (isUnit_iff_ne_zero.mpr (zmod_succ_ne_zero hp5 c))]
      simp only [charEig, hχ1, ↓reduceIte, hc1, sum_fin_half_bernoulli_mul_one hp hp5 c,
        sum_fin_half_char_one hp hp5]
      cases b
      · simp only [charEps, Bool.false_eq_true, ↓reduceIte]; linear_combination -h2h / 12
      · simp only [charEps, ↓reduceIte]; linear_combination h2h
    · rw [sum_fin_half_bernoulli_mul_char hp hp5 χ.val χ.property c,
        sum_fin_half_char_ne_one hp hp5 χ.val χ.property hχ1]
      simp only [charEig, hχ1, ↓reduceIte]; ring
  | inr c =>
    simp only [Matrix.add_apply, Matrix.map_apply, Matrix.of_apply,
      gamma1BernoulliMatrix_inr_inl, gamma1BernoulliMatrix_inr_inr, charMat, charInvPerm,
      Equiv.coe_fn_mk, add_mul, one_mul, Finset.sum_add_distrib]
    have ht1 : ∑ a : Fin ((p - 1) / 2),
        (algebraMap ℝ ℂ (1 / 12 : ℝ)) * χ.val ((a.val + 1 : ℕ) : ZMod p) =
        (1 / 12 : ℂ) * ∑ a : Fin ((p - 1) / 2), χ.val ((a.val + 1 : ℕ) : ZMod p) := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by push_cast; ring
    have ht2 : ∑ a : Fin ((p - 1) / 2),
        (((p : ℝ) / 2 *
          bernoulliFun 2 (Int.fract (((a.val + 1 : ℤ) * (c.val + 1 : ℤ) : ℝ) / p)) : ℝ) : ℂ) *
          (charEps b * χ.val ((a.val + 1 : ℕ) : ZMod p)) =
        charEps b * ∑ a : Fin ((p - 1) / 2),
          (((p : ℝ) / 2 *
            bernoulliFun 2 (Int.fract (((a.val + 1 : ℤ) * (c.val + 1 : ℤ) : ℝ) / p)) : ℝ) : ℂ) *
            χ.val ((a.val + 1 : ℕ) : ZMod p) := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
    have ht3 : ∑ a : Fin ((p - 1) / 2), charEps b * χ.val ((a.val + 1 : ℕ) : ZMod p) =
        charEps b * ∑ a : Fin ((p - 1) / 2), χ.val ((a.val + 1 : ℕ) : ZMod p) := by
            rw [Finset.mul_sum]
    change ∑ a : Fin ((p - 1) / 2),
        (algebraMap ℝ ℂ (1 / 12 : ℝ)) * χ.val ((a.val + 1 : ℕ) : ZMod p) +
        ∑ a : Fin ((p - 1) / 2), χ.val ((a.val + 1 : ℕ) : ZMod p) +
        (∑ a : Fin ((p - 1) / 2),
          (((p : ℝ) / 2 *
            bernoulliFun 2 (Int.fract (((a.val + 1 : ℤ) * (c.val + 1 : ℤ) : ℝ) / p)) : ℝ) : ℂ) *
            (charEps b * χ.val ((a.val + 1 : ℕ) : ZMod p)) +
          ∑ a : Fin ((p - 1) / 2), charEps b * χ.val ((a.val + 1 : ℕ) : ZMod p)) =
        charEps b * χ.val⁻¹ ((c.val + 1 : ℕ) : ZMod p) * charEig p (χ, b)
    rw [ht1, ht2, ht3]
    by_cases hχ1 : χ.val = 1
    · have hc1 : (1 : DirichletCharacter ℂ p)⁻¹ ((c.val + 1 : ℕ) : ZMod p) = 1 := by
        rw [inv_one, MulChar.one_apply (isUnit_iff_ne_zero.mpr (zmod_succ_ne_zero hp5 c))]
      simp only [charEig, hχ1, ↓reduceIte, hc1, sum_fin_half_bernoulli_mul_one hp hp5 c,
        sum_fin_half_char_one hp hp5]
      cases b
      · simp only [charEps, Bool.false_eq_true, ↓reduceIte]; linear_combination h2h / 12
      · simp only [charEps, ↓reduceIte]; linear_combination h2h
    · rw [sum_fin_half_bernoulli_mul_char hp hp5 χ.val χ.property c,
        sum_fin_half_char_ne_one hp hp5 χ.val χ.property hχ1]
      simp only [charEig, hχ1, ↓reduceIte]; ring

private lemma prod_charEig {p : ℕ} [NeZero p] [DecidableEq (DirichletCharacter ℂ p)]
    [Fintype {χ : DirichletCharacter ℂ p // χ.Even}]
    [Fintype {χ : DirichletCharacter ℂ p // χ.Even ∧ χ ≠ 1}] :
    ∏ s : {χ : DirichletCharacter ℂ p // χ.Even} × Bool, charEig p s =
      -((p - 1 : ℂ) ^ 2) / 12 *
        (∏ χ : {χ : DirichletCharacter ℂ p // χ.Even ∧ χ ≠ 1},
          (1 / 4 : ℂ) * χ.val.generalizedBernoulli 2) ^ 2 := by
  rw [Fintype.prod_prod_type]
  have hbool : ∀ χ : {χ : DirichletCharacter ℂ p // χ.Even}, ∏ b : Bool, charEig p (χ, b) =
      if χ.val = 1 then -((p - 1 : ℂ) ^ 2) / 12
      else ((1 / 4 : ℂ) * χ.val.generalizedBernoulli 2) ^ 2 := fun χ ↦ by
    rw [Fintype.prod_bool]
    by_cases hχ1 : χ.val = 1
    · simp only [charEig, hχ1, ↓reduceIte, Bool.false_eq_true]; ring
    · simp only [charEig, hχ1, ↓reduceIte]; ring
  simp_rw [hbool]
  let c1 : {χ : DirichletCharacter ℂ p // χ.Even} := ⟨1, DirichletCharacter.even_one⟩
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ c1)]
  simp only [c1, ↓reduceIte]
  congr 1
  rw [← Finset.prod_pow, ← Finset.prod_coe_sort (Finset.univ.erase c1)]
  let e : (Finset.univ.erase c1) ≃ {χ : DirichletCharacter ℂ p // χ.Even ∧ χ ≠ 1} :=
    { toFun := fun ⟨⟨χ, hev⟩, hχ⟩ ↦ ⟨χ, hev, fun h1 ↦ (Finset.ne_of_mem_erase hχ) (Subtype.ext h1)⟩
      invFun := fun ⟨χ, hev, hne⟩ ↦
        ⟨⟨χ, hev⟩, Finset.mem_erase.mpr ⟨fun h1 ↦ hne (congrArg Subtype.val h1), Finset.mem_univ _⟩⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  refine Fintype.prod_equiv e _ _ fun ⟨⟨χ, hev⟩, hχ⟩ ↦ ?_
  have hne : χ ≠ 1 := fun h1 ↦ (Finset.ne_of_mem_erase hχ) (Subtype.ext h1)
  simp [hne, e]

private lemma det_eq_sign_mul_prod_of_mul_eq {α S : Type*} [Fintype α] [DecidableEq α]
    [Fintype S] [DecidableEq S]
    (A : Matrix α α ℂ) (V : Matrix α S ℂ) (σ : Equiv.Perm S) (lam : S → ℂ)
    (e : α ≃ S) (c : ℂ) (hc : c ≠ 0)
    (hVhV : Vᴴ * V = c • (1 : Matrix S S ℂ))
    (hAV : A * V = (V.submatrix id σ) * Matrix.diagonal lam) :
    ∃ ε : ℤˣ, A.det = (ε : ℂ) * ∏ s : S, lam s := by
  let W : Matrix α α ℂ := V.submatrix id e
  have hWhW : Wᴴ * W = c • (1 : Matrix α α ℂ) := by
    ext i j
    have hij := congrArg (fun X : Matrix S S ℂ ↦ X (e i) (e j)) hVhV
    rw [Matrix.mul_apply, Matrix.smul_apply, Matrix.one_apply] at hij
    rw [Matrix.mul_apply, Matrix.smul_apply, Matrix.one_apply]
    have hlhs : ∑ k : α, Wᴴ i k * W k j = ∑ k : α, Vᴴ (e i) k * V k (e j) := rfl
    rw [hlhs, hij]
    by_cases h : i = j
    · subst h; simp
    · have he : e i ≠ e j := fun h' ↦ h (e.injective h')
      simp [h, he]
  have hdetW_ne : W.det ≠ 0 := fun h0 ↦ by
    have h1 := congrArg Matrix.det hWhW
    rw [Matrix.det_mul, h0, mul_zero, Matrix.det_smul, Matrix.det_one, mul_one] at h1
    exact pow_ne_zero _ hc h1.symm
  let τ : Equiv.Perm α := (e.trans σ).trans e.symm
  have hAW : A * W = (W.submatrix id τ) * Matrix.diagonal (lam ∘ e) := by
    ext i j
    have hij := congrArg (fun X : Matrix α S ℂ ↦ X i (e j)) hAV
    rw [Matrix.mul_apply, Matrix.mul_diagonal, Matrix.submatrix_apply, id_eq] at hij
    rw [Matrix.mul_apply, Matrix.mul_diagonal, Matrix.submatrix_apply, id_eq]
    have hlhs : ∑ k : α, A i k * W k j = ∑ k : α, A i k * V k (e j) := rfl
    have hrhs : W i (τ j) = V i (σ (e j)) := by
      change V i (e (τ j)) = V i (σ (e j))
      rw [show e (τ j) = σ (e j) from e.apply_symm_apply _]
    rw [hlhs, hrhs]
    exact hij
  refine ⟨Equiv.Perm.sign τ, ?_⟩
  have hdet := congrArg Matrix.det hAW
  rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_permute', Matrix.det_diagonal,
    Fintype.prod_equiv e (lam ∘ e) lam (fun _ ↦ rfl)] at hdet
  have h1 : (A.det - (Equiv.Perm.sign τ : ℂ) * ∏ s : S, lam s) * W.det = 0 := by
    linear_combination hdet
  exact sub_eq_zero.mp ((mul_eq_zero.mp h1).resolve_right hdetW_ne)

/-- Exact determinant formula for the `(2h - 1) × (2h - 1)` principal minor of
`gamma1BernoulliMatrix p`: `12 p^2 |det(gamma1BernoulliMinor)| = takagiCuspidalFormula p`. -/
theorem abs_det_gamma1BernoulliMinor_mul_twelve_mul_sq {p : ℕ} [NeZero p]
    (hp : p.Prime) (hp5 : 5 ≤ p) :
    (((12 : ℝ) * (p : ℝ) ^ 2 * |(gamma1BernoulliMinor hp5).det| : ℝ) : ℂ) =
      takagiCuspidalFormula p := by
  let _ : DecidableEq (DirichletCharacter ℂ p) := Classical.decEq _
  let _ : DecidablePred (DirichletCharacter.Even : DirichletCharacter ℂ p → Prop) :=
    Classical.decPred _
  let _ : DecidablePred (fun χ : DirichletCharacter ℂ p ↦ χ.Even ∧ χ ≠ 1) :=
    Classical.decPred _
  obtain ⟨k, hk⟩ := hp.odd_of_ne_two (by omega)
  let x₀ : Fin ((p - 1) / 2) ⊕ Fin ((p - 1) / 2) := Sum.inr ⟨0, by omega⟩
  let M : Matrix (Fin ((p - 1) / 2) ⊕ Fin ((p - 1) / 2))
      (Fin ((p - 1) / 2) ⊕ Fin ((p - 1) / 2)) ℂ :=
    (gamma1BernoulliMatrix p).map (algebraMap ℝ ℂ)
  let J : Matrix (Fin ((p - 1) / 2) ⊕ Fin ((p - 1) / 2))
      (Fin ((p - 1) / 2) ⊕ Fin ((p - 1) / 2)) ℂ := Matrix.of fun _ _ ↦ (1 : ℂ)
  have hrow : ∀ i, ∑ j, M i j = 0 := fun i ↦ gamma1BernoulliMatrix_row_sum hp hp5 i
  have hcol : ∀ j, ∑ i, M i j = 0 := fun j ↦
    (Finset.sum_congr rfl fun i _ ↦ by
      simp only [M, Matrix.map_apply, gamma1BernoulliMatrix_symm p i j]).trans (hrow j)
  have hpert := det_add_ones_of_sum_eq_zero x₀ M hrow hcol
  have hcard_α : (Fintype.card (Fin ((p - 1) / 2) ⊕ Fin ((p - 1) / 2)) : ℂ) = (p - 1 : ℂ) := by
    have : Fintype.card (Fin ((p - 1) / 2) ⊕ Fin ((p - 1) / 2)) = p - 1 := by
      rw [Fintype.card_sum, Fintype.card_fin]; omega
    rw [this, Nat.cast_sub (by omega), Nat.cast_one]
  have hcard_S : Fintype.card (Fin ((p - 1) / 2) ⊕ Fin ((p - 1) / 2)) =
      Fintype.card ({χ : DirichletCharacter ℂ p // χ.Even} × Bool) := by
    rw [Fintype.card_sum, Fintype.card_fin, Fintype.card_prod, Fintype.card_bool,
      card_even_dirichletCharacter hp hp5]; omega
  have hp1_ne : (p - 1 : ℂ) ≠ 0 := by
    have : (0 : ℝ) < (p : ℝ) - 1 := by
      have : (5 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp5
      linarith
    exact_mod_cast this.ne'
  obtain ⟨ε, hdet_MJ⟩ := det_eq_sign_mul_prod_of_mul_eq (M + J) (charMat p) (charInvPerm p)
    (charEig p) (Fintype.equivOfCardEq hcard_S) (p - 1 : ℂ) hp1_ne
    (conjTranspose_charMat_mul hp hp5) (bernoulliMatrix_add_ones_mul_charMat hp hp5)
  have hminor_eq : ((gamma1BernoulliMinor hp5).det : ℂ) =
      (M.submatrix (Subtype.val : gamma1MinorIdx p hp5 → _) Subtype.val).det := by
    have hmap := RingHom.map_det (algebraMap ℝ ℂ) (gamma1BernoulliMinor hp5)
    refine hmap.trans (congrArg Matrix.det ?_)
    ext i j
    simp only [RingHom.mapMatrix_apply, Matrix.map_apply, gamma1BernoulliMinor_apply,
      Matrix.submatrix_apply, M]
  rw [hcard_α, ← hminor_eq, hdet_MJ, prod_charEig] at hpert
  have hdet_minor : (12 : ℂ) * (p : ℂ) ^ 2 * ((gamma1BernoulliMinor hp5).det : ℂ) =
      -(ε : ℂ) * takagiCuspidalFormula p := by
    rw [takagiCuspidalFormula_def, finprod_eq_prod_of_fintype]
    have hcancel : ((gamma1BernoulliMinor hp5).det : ℂ) =
        -(ε : ℂ) / 12 *
          (∏ χ : {χ : DirichletCharacter ℂ p // χ.Even ∧ χ ≠ 1},
            (1 / 4 : ℂ) * χ.val.generalizedBernoulli 2) ^ 2 := by
      apply mul_left_cancel₀ (pow_ne_zero 2 hp1_ne)
      linear_combination -hpert
    rw [hcancel]; ring
  have hnorm_eq : (12 : ℝ) * (p : ℝ) ^ 2 * |(gamma1BernoulliMinor hp5).det| =
      ‖takagiCuspidalFormula p‖ := by
    have hn := congrArg norm hdet_minor
    simp only [norm_mul, norm_neg, norm_pow, Complex.norm_real, Real.norm_eq_abs,
      Complex.norm_natCast, Complex.norm_ofNat] at hn
    have hsign : ‖(ε : ℂ)‖ = 1 := by
      rcases Int.units_eq_one_or ε with hs | hs <;> simp [hs]
    rw [hsign, one_mul] at hn; exact hn
  rw [hnorm_eq, ← takagiCuspidalFormula_eq_ofReal_norm]

/-- The `(2h - 1) × (2h - 1)` Bernoulli minor `gamma1BernoulliMinor hp5` is nonsingular for every
prime `p ≥ 5`. -/
theorem det_gamma1BernoulliMinor_ne_zero {p : ℕ} [NeZero p]
    (hp : p.Prime) (hp5 : 5 ≤ p) :
    (gamma1BernoulliMinor hp5).det ≠ 0 := by
  intro h0
  have h := abs_det_gamma1BernoulliMinor_mul_twelve_mul_sq hp hp5
  rw [h0, abs_zero, mul_zero, Complex.ofReal_zero] at h
  exact takagiCuspidalFormula_ne_zero_of_prime hp h.symm

end PaperLib.CongruenceSubgroup
