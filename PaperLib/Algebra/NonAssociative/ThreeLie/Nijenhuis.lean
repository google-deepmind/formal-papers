module

public import PaperLib.Algebra.NonAssociative.ThreeLie.Basic

import Mathlib.Tactic.Abel
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Nijenhuis Operators and Deformed 3-Lie Algebras

This module develops the theory of Nijenhuis operators on Filippov 3-Lie algebras over arbitrary
commutative rings `R`. Given an `R`-linear endomorphism `N : L →ₗ[R] L` of a 3-Lie `R`-algebra
`L`, the deformed ternary bracket `ThreeLie.deformedBracket R L N` is `R`-trilinear and
alternating without any hypothesis on `N` or invertibility of `2` in `R`. Whenever `N` satisfies
the Nijenhuis identity `⦃N x, N y, N z⦄ = N (deformedBracket R L N x y z)`, the deformed ternary
bracket satisfies Filippov's fundamental identity, endowing the wrapper type
`ThreeLie.Deformed R L N` with a genuine 3-Lie `R`-algebra structure for which `N` defines a
3-Lie algebra homomorphism `ThreeLie.Deformed.toHom` into `L`. Finally, on the canonical
three-dimensional non-abelian 3-Lie algebra `ThreeLie.CanonicalThreeDim R`, every `R`-linear
endomorphism is a Nijenhuis operator, including nilpotent operators that are not 3-Lie algebra
homomorphisms of the undeformed bracket yet produce non-abelian deformed brackets.

## Main declarations

- `ThreeLie.deformedBracket`, `ThreeLie.deformedBracketAlt`: the deformed `R`-trilinear
  alternating ternary bracket induced by an `R`-linear endomorphism `N : L →ₗ[R] L`.
- `ThreeLie.IsNijenhuisOp`: Nijenhuis compatibility condition
  `∀ x y z, ⦃N x, N y, N z⦄ = N (deformedBracket R L N x y z)`, closed under scalar multiples,
  negation, conjugation by 3-Lie equivalences, and satisfied by `0`, `LinearMap.id`, and
  idempotent 3-Lie endomorphisms.
- `ThreeLie.deformedBracket_fundamental_identity`: Filippov's fundamental identity for
  `ThreeLie.deformedBracket R L N` whenever `ThreeLie.IsNijenhuisOp R L N` holds.
- `ThreeLie.Deformed`, `ThreeLie.Deformed.toOriginal`, `ThreeLie.deformedRing`,
  `ThreeLie.deformedAlgebra`, `ThreeLie.Deformed.toHom`: single-field wrapper carrying the
  deformed 3-Lie `R`-algebra structure and canonical homomorphism `Deformed R L N → L` induced by
  `N`.
- `ThreeLie.isNijenhuisOp_canonicalThreeDim`, `ThreeLie.CanonicalThreeDim.nilpotentShift`,
  `ThreeLie.exists_not_isNijenhuisOp_prod_canonicalThreeDim`: every `R`-linear endomorphism of
  `ThreeLie.CanonicalThreeDim R` is a Nijenhuis operator (including nilpotent non-homomorphisms
  yielding non-abelian deformed brackets), whereas on the direct product
  `CanonicalThreeDim R × CanonicalThreeDim R` an explicit `R`-linear endomorphism fails the
  Nijenhuis identity over every nontrivial commutative ring `R`.

## References

* Shuai Hou, Yunhe Sheng, *Twisted Rota-Baxter operators on 3-Lie algebras and NS-3-Lie
  algebras*, arXiv:2107.13950 (2021) (source licensed under CC BY 4.0).
-/

public section

universe u v w

namespace ThreeLie

/-! ### Deformed ternary bracket and alternating trilinearity -/

/-- Deformed ternary bracket `[x, y, z]_N` associated with an `R`-linear endomorphism
`N : L →ₗ[R] L` of a 3-Lie `R`-algebra `L`. -/
def deformedBracket (R : Type u) (L : Type v) [CommRing R] [Ring L] [Algebra R L]
    (N : L →ₗ[R] L) (x y z : L) : L :=
  ⦃N x, N y, z⦄ + ⦃x, N y, N z⦄ + ⦃N x, y, N z⦄ -
    N ⦃N x, y, z⦄ - N ⦃x, N y, z⦄ - N ⦃x, y, N z⦄ + N (N ⦃x, y, z⦄)

section DeformedBracket

variable {R : Type u} {L : Type v} [CommRing R] [Ring L] [Algebra R L]

/-- Explicit seven-term formula for `ThreeLie.deformedBracket`. -/
theorem deformedBracket_def (N : L →ₗ[R] L) (x y z : L) :
    deformedBracket R L N x y z =
      ⦃N x, N y, z⦄ + ⦃x, N y, N z⦄ + ⦃N x, y, N z⦄ -
        N ⦃N x, y, z⦄ - N ⦃x, N y, z⦄ - N ⦃x, y, N z⦄ + N (N ⦃x, y, z⦄) := by
  rfl

/-- Additivity of `deformedBracket` in its first argument. -/
@[simp] theorem deformedBracket_add_left (N : L →ₗ[R] L) (x₁ x₂ y z : L) :
    deformedBracket R L N (x₁ + x₂) y z =
      deformedBracket R L N x₁ y z + deformedBracket R L N x₂ y z := by
  simp only [deformedBracket, map_add, Ring.add_bracket]
  abel

/-- Additivity of `deformedBracket` in its second argument. -/
@[simp] theorem deformedBracket_add_mid (N : L →ₗ[R] L) (x y₁ y₂ z : L) :
    deformedBracket R L N x (y₁ + y₂) z =
      deformedBracket R L N x y₁ z + deformedBracket R L N x y₂ z := by
  simp only [deformedBracket, map_add, Ring.bracket_add_mid]
  abel

/-- Additivity of `deformedBracket` in its third argument. -/
@[simp] theorem deformedBracket_add_right (N : L →ₗ[R] L) (x y z₁ z₂ : L) :
    deformedBracket R L N x y (z₁ + z₂) =
      deformedBracket R L N x y z₁ + deformedBracket R L N x y z₂ := by
  simp only [deformedBracket, map_add, Ring.bracket_add_right]
  abel

/-- Scalar homogeneity of `deformedBracket` in its first argument. -/
@[simp] theorem deformedBracket_smul_left (N : L →ₗ[R] L) (r : R) (x y z : L) :
    deformedBracket R L N (r • x) y z = r • deformedBracket R L N x y z := by
  simp only [deformedBracket, map_smul, Algebra.smul_bracket_apply, smul_add, smul_sub]

/-- Scalar homogeneity of `deformedBracket` in its second argument. -/
@[simp] theorem deformedBracket_smul_mid (N : L →ₗ[R] L) (r : R) (x y z : L) :
    deformedBracket R L N x (r • y) z = r • deformedBracket R L N x y z := by
  simp only [deformedBracket, map_smul, Algebra.bracket_smul_mid, smul_add, smul_sub]

/-- Scalar homogeneity of `deformedBracket` in its third argument. -/
@[simp] theorem deformedBracket_smul_right (N : L →ₗ[R] L) (r : R) (x y z : L) :
    deformedBracket R L N x y (r • z) = r • deformedBracket R L N x y z := by
  simp only [deformedBracket, map_smul, Algebra.bracket_smul_right, smul_add, smul_sub]

/-- `deformedBracket` vanishes when its first argument is `0`. -/
@[simp, grind =] theorem deformedBracket_zero_left (N : L →ₗ[R] L) (y z : L) :
    deformedBracket R L N 0 y z = 0 := by
  simp [deformedBracket]

/-- `deformedBracket` vanishes when its second argument is `0`. -/
@[simp, grind =] theorem deformedBracket_zero_mid (N : L →ₗ[R] L) (x z : L) :
    deformedBracket R L N x 0 z = 0 := by
  simp [deformedBracket]

/-- `deformedBracket` vanishes when its third argument is `0`. -/
@[simp, grind =] theorem deformedBracket_zero_right (N : L →ₗ[R] L) (x y : L) :
    deformedBracket R L N x y 0 = 0 := by
  simp [deformedBracket]

/-- Negation pulls out of the first argument of `deformedBracket`. -/
@[simp, grind =] theorem deformedBracket_neg_left (N : L →ₗ[R] L) (x y z : L) :
    deformedBracket R L N (-x) y z = -deformedBracket R L N x y z := by
  rw [← neg_one_smul R x, deformedBracket_smul_left, neg_one_smul]

/-- Negation pulls out of the second argument of `deformedBracket`. -/
@[simp, grind =] theorem deformedBracket_neg_mid (N : L →ₗ[R] L) (x y z : L) :
    deformedBracket R L N x (-y) z = -deformedBracket R L N x y z := by
  rw [← neg_one_smul R y, deformedBracket_smul_mid, neg_one_smul]

/-- Negation pulls out of the third argument of `deformedBracket`. -/
@[simp, grind =] theorem deformedBracket_neg_right (N : L →ₗ[R] L) (x y z : L) :
    deformedBracket R L N x y (-z) = -deformedBracket R L N x y z := by
  rw [← neg_one_smul R z, deformedBracket_smul_right, neg_one_smul]

/-- Subtraction distributes over the first argument of `deformedBracket`. -/
@[simp] theorem deformedBracket_sub_left (N : L →ₗ[R] L) (x₁ x₂ y z : L) :
    deformedBracket R L N (x₁ - x₂) y z =
      deformedBracket R L N x₁ y z - deformedBracket R L N x₂ y z := by
  rw [sub_eq_add_neg, deformedBracket_add_left, deformedBracket_neg_left, ← sub_eq_add_neg]

/-- Subtraction distributes over the second argument of `deformedBracket`. -/
@[simp] theorem deformedBracket_sub_mid (N : L →ₗ[R] L) (x y₁ y₂ z : L) :
    deformedBracket R L N x (y₁ - y₂) z =
      deformedBracket R L N x y₁ z - deformedBracket R L N x y₂ z := by
  rw [sub_eq_add_neg, deformedBracket_add_mid, deformedBracket_neg_mid, ← sub_eq_add_neg]

/-- Subtraction distributes over the third argument of `deformedBracket`. -/
@[simp] theorem deformedBracket_sub_right (N : L →ₗ[R] L) (x y z₁ z₂ : L) :
    deformedBracket R L N x y (z₁ - z₂) =
      deformedBracket R L N x y z₁ - deformedBracket R L N x y z₂ := by
  rw [sub_eq_add_neg, deformedBracket_add_right, deformedBracket_neg_right, ← sub_eq_add_neg]

/-- Diagonal vanishing of `deformedBracket` in its first two arguments. -/
@[simp, grind =] theorem deformedBracket_self_left (N : L →ₗ[R] L) (x z : L) :
    deformedBracket R L N x x z = 0 := by
  rw [deformedBracket_def, Ring.bracket_self_left, Ring.bracket_self_left, Ring.bracket_self_left,
    Ring.bracket_swap_left (N x) x (N z), Ring.bracket_swap_left (N x) x z]
  simp only [map_zero, map_neg]
  abel

/-- Diagonal vanishing of `deformedBracket` in its last two arguments. -/
@[simp, grind =] theorem deformedBracket_self_right (N : L →ₗ[R] L) (x y : L) :
    deformedBracket R L N x y y = 0 := by
  rw [deformedBracket_def, Ring.bracket_self_right, Ring.bracket_self_right,
    Ring.bracket_self_right, Ring.bracket_swap_right x (N y) y,
    Ring.bracket_swap_right (N x) (N y) y]
  simp only [map_zero, map_neg]
  abel

/-- Swapping the first two arguments of `deformedBracket` negates the bracket. -/
theorem deformedBracket_swap_left (N : L →ₗ[R] L) (x y z : L) :
    deformedBracket R L N x y z = -deformedBracket R L N y x z := by
  have h := deformedBracket_self_left N (x + y) z
  rw [deformedBracket_add_left, deformedBracket_add_mid, deformedBracket_add_mid,
    deformedBracket_self_left, deformedBracket_self_left, zero_add, add_zero] at h
  exact eq_neg_of_add_eq_zero_left h

/-- Swapping the last two arguments of `deformedBracket` negates the bracket. -/
theorem deformedBracket_swap_right (N : L →ₗ[R] L) (x y z : L) :
    deformedBracket R L N x y z = -deformedBracket R L N x z y := by
  have h := deformedBracket_self_right N x (y + z)
  rw [deformedBracket_add_mid, deformedBracket_add_right, deformedBracket_add_right,
    deformedBracket_self_right, deformedBracket_self_right, zero_add, add_zero] at h
  exact eq_neg_of_add_eq_zero_left h

/-- Diagonal vanishing of `deformedBracket` in its outer two arguments. -/
@[simp] theorem deformedBracket_self_outer (N : L →ₗ[R] L) (x y : L) :
    deformedBracket R L N x y x = 0 := by
  rw [deformedBracket_swap_right, deformedBracket_self_left, neg_zero]

/-- Swapping the outer two arguments of `deformedBracket` negates the bracket. -/
theorem deformedBracket_swap_outer (N : L →ₗ[R] L) (x y z : L) :
    deformedBracket R L N x y z = -deformedBracket R L N z y x := by
  rw [deformedBracket_swap_right, deformedBracket_swap_left N x z y,
    deformedBracket_swap_right N z x y, neg_neg]

/-- Cyclic invariance of `deformedBracket`. -/
theorem deformedBracket_cycle (N : L →ₗ[R] L) (x y z : L) :
    deformedBracket R L N x y z = deformedBracket R L N y z x := by
  rw [deformedBracket_swap_left, deformedBracket_swap_right N y x z, neg_neg]

/-- Any repeated entry in `v : Fin 3 → L` causes `deformedBracket` to vanish. -/
theorem deformedBracket_eq_zero_of_eq (N : L →ₗ[R] L) (v : Fin 3 → L) {i j : Fin 3}
    (h : v i = v j) (hij : i ≠ j) :
    deformedBracket R L N (v 0) (v 1) (v 2) = 0 := by
  rcases i with ⟨i, hi⟩
  rcases j with ⟨j, hj⟩
  interval_cases i <;> interval_cases j
  · exact absurd rfl hij
  · exact (congrArg (deformedBracket R L N · (v 1) (v 2)) h).trans
      (deformedBracket_self_left N (v 1) (v 2))
  · exact (congrArg (deformedBracket R L N · (v 1) (v 2)) h).trans
      (deformedBracket_self_outer N (v 2) (v 1))
  · exact (congrArg (deformedBracket R L N (v 0) · (v 2)) h).trans
      (deformedBracket_self_left N (v 0) (v 2))
  · exact absurd rfl hij
  · exact (congrArg (deformedBracket R L N (v 0) · (v 2)) h).trans
      (deformedBracket_self_right N (v 0) (v 2))
  · exact (congrArg (deformedBracket R L N (v 0) (v 1) ·) h).trans
      (deformedBracket_self_outer N (v 0) (v 1))
  · exact (congrArg (deformedBracket R L N (v 0) (v 1) ·) h).trans
      (deformedBracket_self_right N (v 0) (v 1))
  · exact absurd rfl hij

variable (R L) in
/-- `deformedBracket R L N` bundled as an `R`-trilinear alternating map `L [⋀^Fin 3]→ₗ[R] L`. -/
def deformedBracketAlt (N : L →ₗ[R] L) : L [⋀^Fin 3]→ₗ[R] L where
  toFun v := deformedBracket R L N (v 0) (v 1) (v 2)
  map_update_add' := by
    intro dec v i x y
    have hdec : dec = instDecidableEqFin 3 := Subsingleton.elim _ _
    subst hdec
    fin_cases i <;> simp
  map_update_smul' := by
    intro dec v i r x
    have hdec : dec = instDecidableEqFin 3 := Subsingleton.elim _ _
    subst hdec
    fin_cases i <;> simp
  map_eq_zero_of_eq' v i j h hij := deformedBracket_eq_zero_of_eq N v h hij

/-- Evaluating `deformedBracketAlt R L N` on `v : Fin 3 → L` computes
`deformedBracket R L N (v 0) (v 1) (v 2)`. -/
@[simp, grind =] theorem deformedBracketAlt_apply (N : L →ₗ[R] L) (v : Fin 3 → L) :
    deformedBracketAlt R L N v = deformedBracket R L N (v 0) (v 1) (v 2) := by
  rfl

/-- The deformed bracket associated with `0 : L →ₗ[R] L` vanishes identically. -/
@[simp, grind =] theorem deformedBracket_zero_op (x y z : L) :
    deformedBracket R L 0 x y z = 0 := by
  simp [deformedBracket]

/-- The deformed bracket associated with `LinearMap.id` recovers the original ternary bracket. -/
@[simp, grind =] theorem deformedBracket_id_op (x y z : L) :
    deformedBracket R L LinearMap.id x y z = ⦃x, y, z⦄ := by
  rw [deformedBracket_def]
  simp only [LinearMap.id_apply]
  abel

/-- Quadratic homogeneity of `deformedBracket` with respect to scalar rescaling of the operator
`N`. -/
@[simp] theorem deformedBracket_smul_op (c : R) (N : L →ₗ[R] L) (x y z : L) :
    deformedBracket R L (c • N) x y z = (c * c) • deformedBracket R L N x y z := by
  rw [deformedBracket_def, deformedBracket_def]
  simp only [LinearMap.smul_apply, Algebra.smul_bracket_apply, Algebra.bracket_smul_mid,
    Algebra.bracket_smul_right, map_smul, smul_smul, smul_add, smul_sub]

/-- Sign-reversal invariance of `deformedBracket` in the operator argument. -/
@[simp] theorem deformedBracket_neg_op (N : L →ₗ[R] L) (x y z : L) :
    deformedBracket R L (-N) x y z = deformedBracket R L N x y z := by
  rw [← neg_one_smul R N, deformedBracket_smul_op, neg_one_mul, neg_neg, one_smul]

end DeformedBracket

/-! ### Nijenhuis operators and Filippov's fundamental identity -/

/-- An `R`-linear endomorphism `N : L →ₗ[R] L` of a 3-Lie `R`-algebra `L` is a *Nijenhuis
operator* if `⦃N x, N y, N z⦄ = N (deformedBracket R L N x y z)` for all `x, y, z : L`. -/
def IsNijenhuisOp (R : Type u) (L : Type v) [CommRing R] [Ring L] [Algebra R L]
    (N : L →ₗ[R] L) : Prop :=
  ∀ x y z : L, ⦃N x, N y, N z⦄ = N (deformedBracket R L N x y z)

section NijenhuisProperties

variable {R : Type u} {L : Type v} [CommRing R] [Ring L] [Algebra R L]

/-- Pointwise characterization of `ThreeLie.IsNijenhuisOp`. -/
theorem isNijenhuisOp_iff (N : L →ₗ[R] L) :
    IsNijenhuisOp R L N ↔ ∀ x y z : L, ⦃N x, N y, N z⦄ = N (deformedBracket R L N x y z) :=
  Iff.rfl

/-- A Nijenhuis operator intertwines `deformedBracket` with the ambient 3-Lie bracket. -/
theorem IsNijenhuisOp.map_deformedBracket {N : L →ₗ[R] L} (hN : IsNijenhuisOp R L N)
    (x y z : L) :
    N (deformedBracket R L N x y z) = ⦃N x, N y, N z⦄ :=
  (hN x y z).symm

/-- The zero endomorphism `0 : L →ₗ[R] L` is a Nijenhuis operator. -/
@[simp] theorem isNijenhuisOp_zero : IsNijenhuisOp R L 0 := by
  intro x y z
  simp

/-- The identity endomorphism `LinearMap.id : L →ₗ[R] L` is a Nijenhuis operator. -/
@[simp] theorem isNijenhuisOp_id : IsNijenhuisOp R L LinearMap.id := by
  intro x y z
  simp

/-- Any `R`-scalar multiple of a Nijenhuis operator is a Nijenhuis operator. -/
theorem IsNijenhuisOp.smul {N : L →ₗ[R] L} (hN : IsNijenhuisOp R L N) (c : R) :
    IsNijenhuisOp R L (c • N) := by
  intro x y z
  simp only [LinearMap.smul_apply, Algebra.smul_bracket_apply, Algebra.bracket_smul_mid,
    Algebra.bracket_smul_right, deformedBracket_smul_op, map_smul, hN x y z, smul_smul, mul_assoc]

/-- The negation of a Nijenhuis operator is a Nijenhuis operator. -/
theorem IsNijenhuisOp.neg {N : L →ₗ[R] L} (hN : IsNijenhuisOp R L N) :
    IsNijenhuisOp R L (-N) := by
  rw [← neg_one_smul R N]
  exact hN.smul (-1)

/-- Every idempotent 3-Lie algebra endomorphism is a Nijenhuis operator. -/
theorem IsNijenhuisOp.of_hom_idempotent (f : Hom R L L) (hf : ∀ x : L, f (f x) = f x) :
    IsNijenhuisOp R L f.toLinearMap := by
  intro x y z
  rw [deformedBracket_def]
  simp only [Hom.coe_toLinearMap, map_add, map_sub, f.map_bracket, hf]
  abel

/-- Conjugation by a 3-Lie algebra equivalence preserves `IsNijenhuisOp`. -/
theorem Equiv.isNijenhuisOp_conj_iff {L₂ : Type w} [Ring L₂] [Algebra R L₂]
    (e : Equiv R L L₂) (N : L →ₗ[R] L) :
    IsNijenhuisOp R L₂ (e.toLinearEquiv.toLinearMap ∘ₗ N ∘ₗ e.symm.toLinearEquiv.toLinearMap) ↔
      IsNijenhuisOp R L N := by
  have hbr : ∀ a b c : L₂,
      deformedBracket R L₂
          (e.toLinearEquiv.toLinearMap ∘ₗ N ∘ₗ e.symm.toLinearEquiv.toLinearMap) a b c =
        e (deformedBracket R L N (e.symm a) (e.symm b) (e.symm c)) := by
    intro a b c
    rw [deformedBracket_def, deformedBracket_def]
    simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, Equiv.coe_toLinearEquiv,
      Equiv.symm_apply_apply, map_add, map_sub, Equiv.map_bracket, Equiv.apply_symm_apply]
  constructor
  · intro h x y z
    apply e.toLinearEquiv.injective
    have hxyz := h (e x) (e y) (e z)
    simpa only [hbr, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, Equiv.coe_toLinearEquiv,
      Equiv.symm_apply_apply, e.map_bracket] using hxyz
  · intro h a b c
    rw [hbr]
    simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, Equiv.coe_toLinearEquiv,
      Equiv.symm_apply_apply, ← e.map_bracket, h (e.symm a) (e.symm b) (e.symm c)]

end NijenhuisProperties

section FundamentalIdentity

variable {R : Type u} {L : Type v} [CommRing R] [Ring L] [Algebra R L]

private def symTwo (N : L →ₗ[R] L) (x y z : L) : L :=
  ⦃N x, N y, z⦄ + ⦃x, N y, N z⦄ + ⦃N x, y, N z⦄

private def derivDefect (N : L →ₗ[R] L) (x y z : L) : L :=
  ⦃N x, y, z⦄ + ⦃x, N y, z⦄ + ⦃x, y, N z⦄ - N ⦃x, y, z⦄

private lemma deformedBracket_eq_symTwo_sub (N : L →ₗ[R] L) (x y z : L) :
    deformedBracket R L N x y z = symTwo N x y z - N (derivDefect N x y z) := by
  rw [deformedBracket_def]
  dsimp [symTwo, derivDefect]
  simp only [map_add, map_sub]
  abel

private def partRight (N : L →ₗ[R] L) (x y u v w : L) : L :=
  ⦃N x, y, deformedBracket R L N u v w⦄ + ⦃x, N y, deformedBracket R L N u v w⦄ +
    ⦃x, y, ⦃N u, N v, N w⦄⦄ - N ⦃x, y, deformedBracket R L N u v w⦄

private def partLeft (N : L →ₗ[R] L) (x y u v w : L) : L :=
  ⦃⦃N x, N y, N u⦄, v, w⦄ + ⦃deformedBracket R L N x y u, N v, w⦄ +
    ⦃deformedBracket R L N x y u, v, N w⦄ - N ⦃deformedBracket R L N x y u, v, w⦄

private def partMid (N : L →ₗ[R] L) (x y u v w : L) : L :=
  ⦃N u, deformedBracket R L N x y v, w⦄ + ⦃u, ⦃N x, N y, N v⦄, w⦄ +
    ⦃u, deformedBracket R L N x y v, N w⦄ - N ⦃u, deformedBracket R L N x y v, w⦄

private lemma deformedBracket_inner_right {N : L →ₗ[R] L} (hN : IsNijenhuisOp R L N)
    (x y u v w : L) :
    deformedBracket R L N x y (deformedBracket R L N u v w) =
      (⦃N x, N y, symTwo N u v w⦄ + ⦃x, N y, ⦃N u, N v, N w⦄⦄ + ⦃N x, y, ⦃N u, N v, N w⦄⦄) -
        N (deformedBracket R L N x y (derivDefect N u v w) + partRight N x y u v w) := by
  conv_lhs => rw [deformedBracket_def]
  rw [hN.map_deformedBracket u v w]
  have h1 : ⦃N x, N y, deformedBracket R L N u v w⦄ =
      ⦃N x, N y, symTwo N u v w⦄ - N (deformedBracket R L N x y (derivDefect N u v w)) := by
    conv_lhs => rw [deformedBracket_eq_symTwo_sub N u v w]
    rw [Ring.bracket_sub_right, hN x y (derivDefect N u v w)]
  rw [h1]
  dsimp [partRight]
  simp only [map_add, map_sub]
  abel

private lemma deformedBracket_inner_left {N : L →ₗ[R] L} (hN : IsNijenhuisOp R L N)
    (x y u v w : L) :
    deformedBracket R L N (deformedBracket R L N x y u) v w =
      (⦃⦃N x, N y, N u⦄, N v, w⦄ + ⦃symTwo N x y u, N v, N w⦄ + ⦃⦃N x, N y, N u⦄, v, N w⦄) -
        N (deformedBracket R L N (derivDefect N x y u) v w + partLeft N x y u v w) := by
  conv_lhs => rw [deformedBracket_def]
  rw [hN.map_deformedBracket x y u]
  have h1 : ⦃deformedBracket R L N x y u, N v, N w⦄ =
      ⦃symTwo N x y u, N v, N w⦄ - N (deformedBracket R L N (derivDefect N x y u) v w) := by
    conv_lhs => rw [deformedBracket_eq_symTwo_sub N x y u]
    rw [Ring.sub_bracket, hN (derivDefect N x y u) v w]
  rw [h1]
  dsimp [partLeft]
  simp only [map_add, map_sub]
  abel

private lemma deformedBracket_inner_mid {N : L →ₗ[R] L} (hN : IsNijenhuisOp R L N)
    (x y u v w : L) :
    deformedBracket R L N u (deformedBracket R L N x y v) w =
      (⦃N u, ⦃N x, N y, N v⦄, w⦄ + ⦃u, ⦃N x, N y, N v⦄, N w⦄ + ⦃N u, symTwo N x y v, N w⦄) -
        N (deformedBracket R L N u (derivDefect N x y v) w + partMid N x y u v w) := by
  conv_lhs => rw [deformedBracket_def]
  rw [hN.map_deformedBracket x y v]
  have h1 : ⦃N u, deformedBracket R L N x y v, N w⦄ =
      ⦃N u, symTwo N x y v, N w⦄ - N (deformedBracket R L N u (derivDefect N x y v) w) := by
    conv_lhs => rw [deformedBracket_eq_symTwo_sub N x y v]
    rw [Ring.bracket_sub_mid, hN u (derivDefect N x y v) w]
  rw [h1]
  dsimp [partMid]
  simp only [map_add, map_sub]
  abel

private lemma outer_deg_zero_eq (N : L →ₗ[R] L) (x y u v w : L) :
    ⦃N x, N y, symTwo N u v w⦄ + ⦃x, N y, ⦃N u, N v, N w⦄⦄ + ⦃N x, y, ⦃N u, N v, N w⦄⦄ =
      (⦃⦃N x, N y, N u⦄, N v, w⦄ + ⦃symTwo N x y u, N v, N w⦄ + ⦃⦃N x, N y, N u⦄, v, N w⦄) +
        (⦃N u, ⦃N x, N y, N v⦄, w⦄ + ⦃u, ⦃N x, N y, N v⦄, N w⦄ + ⦃N u, symTwo N x y v, N w⦄) +
        (⦃N u, N v, symTwo N x y w⦄ + ⦃u, N v, ⦃N x, N y, N w⦄⦄ +
          ⦃N u, v, ⦃N x, N y, N w⦄⦄) := by
  dsimp [symTwo]
  simp only [Ring.add_bracket, Ring.bracket_add_mid, Ring.bracket_add_right]
  rw [Ring.fundamental_identity (N x) (N y) (N u) (N v) w,
    Ring.fundamental_identity (N x) (N y) u (N v) (N w),
    Ring.fundamental_identity (N x) (N y) (N u) v (N w),
    Ring.fundamental_identity x (N y) (N u) (N v) (N w),
    Ring.fundamental_identity (N x) y (N u) (N v) (N w)]
  abel

private def fiDefect (x₁ x₂ x₃ x₄ x₅ : L) : L :=
  ⦃x₁, x₂, ⦃x₃, x₄, x₅⦄⦄ - ⦃⦃x₁, x₂, x₃⦄, x₄, x₅⦄ -
    ⦃x₃, ⦃x₁, x₂, x₄⦄, x₅⦄ - ⦃x₃, x₄, ⦃x₁, x₂, x₅⦄⦄

private lemma fiDefect_eq_zero (x₁ x₂ x₃ x₄ x₅ : L) : fiDefect x₁ x₂ x₃ x₄ x₅ = 0 := by
  dsimp [fiDefect]
  rw [Ring.fundamental_identity x₁ x₂ x₃ x₄ x₅]
  abel

private def fiSum3 (N : L →ₗ[R] L) (x y u v w : L) : L :=
  fiDefect x y (N u) (N v) (N w) + fiDefect x (N y) u (N v) (N w) +
    fiDefect x (N y) (N u) v (N w) + fiDefect x (N y) (N u) (N v) w +
    fiDefect (N x) y u (N v) (N w) + fiDefect (N x) y (N u) v (N w) +
    fiDefect (N x) y (N u) (N v) w + fiDefect (N x) (N y) u v (N w) +
    fiDefect (N x) (N y) u (N v) w + fiDefect (N x) (N y) (N u) v w

private lemma fiSum3_eq_zero (N : L →ₗ[R] L) (x y u v w : L) : fiSum3 N x y u v w = 0 := by
  simp [fiSum3, fiDefect_eq_zero]

private def fiSum2 (N : L →ₗ[R] L) (x y u v w : L) : L :=
  fiDefect x y u (N v) (N w) + fiDefect x y (N u) v (N w) +
    fiDefect x y (N u) (N v) w + fiDefect x (N y) u v (N w) +
    fiDefect x (N y) u (N v) w + fiDefect x (N y) (N u) v w +
    fiDefect (N x) y u v (N w) + fiDefect (N x) y u (N v) w +
    fiDefect (N x) y (N u) v w + fiDefect (N x) (N y) u v w

private lemma fiSum2_eq_zero (N : L →ₗ[R] L) (x y u v w : L) : fiSum2 N x y u v w = 0 := by
  simp [fiSum2, fiDefect_eq_zero]

private def fiSum1 (N : L →ₗ[R] L) (x y u v w : L) : L :=
  fiDefect x y u v (N w) + fiDefect x y u (N v) w +
    fiDefect x y (N u) v w + fiDefect x (N y) u v w +
    fiDefect (N x) y u v w

private lemma fiSum1_eq_zero (N : L →ₗ[R] L) (x y u v w : L) : fiSum1 N x y u v w = 0 := by
  simp [fiSum1, fiDefect_eq_zero]

private lemma inner_defect_eq {N : L →ₗ[R] L} (hN : IsNijenhuisOp R L N) (x y u v w : L) :
    deformedBracket R L N x y (derivDefect N u v w) + partRight N x y u v w =
      (deformedBracket R L N (derivDefect N x y u) v w + partLeft N x y u v w) +
        (deformedBracket R L N u (derivDefect N x y v) w + partMid N x y u v w) +
        (deformedBracket R L N u v (derivDefect N x y w) + partRight N u v x y w) := by
  apply sub_eq_zero.mp
  have h := fiSum3_eq_zero N x y u v w
  have h2 := congrArg N (fiSum2_eq_zero N x y u v w)
  have h1 := congrArg (fun z ↦ N (N z)) (fiSum1_eq_zero N x y u v w)
  have h0 := congrArg (fun z ↦ N (N (N z))) (fiDefect_eq_zero x y u v w)
  rw [map_zero] at h2
  rw [map_zero, map_zero] at h1
  rw [map_zero, map_zero, map_zero] at h0
  suffices hgoal :
      (deformedBracket R L N x y (derivDefect N u v w) + partRight N x y u v w) -
        ((deformedBracket R L N (derivDefect N x y u) v w + partLeft N x y u v w) +
          (deformedBracket R L N u (derivDefect N x y v) w + partMid N x y u v w) +
          (deformedBracket R L N u v (derivDefect N x y w) + partRight N u v x y w)) =
        fiSum3 N x y u v w - N (fiSum2 N x y u v w) +
          N (N (fiSum1 N x y u v w)) - N (N (N (fiDefect x y u v w))) by
    rw [hgoal, h, h2, h1, h0]
    abel
  dsimp [derivDefect, partRight, partLeft, partMid]
  simp only [deformedBracket_add_left, deformedBracket_sub_left,
    deformedBracket_add_mid, deformedBracket_sub_mid,
    deformedBracket_add_right, deformedBracket_sub_right]
  have hn1 : deformedBracket R L N x y (N ⦃u, v, w⦄) =
      ⦃N x, N y, N ⦃u, v, w⦄⦄ + ⦃x, N y, N (N ⦃u, v, w⦄)⦄ + ⦃N x, y, N (N ⦃u, v, w⦄)⦄ -
        N ⦃N x, y, N ⦃u, v, w⦄⦄ - N ⦃x, N y, N ⦃u, v, w⦄⦄ -
        N ⦃x, y, N (N ⦃u, v, w⦄)⦄ + N (N ⦃x, y, N ⦃u, v, w⦄⦄) := rfl
  have hn2 : deformedBracket R L N (N ⦃x, y, u⦄) v w =
      ⦃N (N ⦃x, y, u⦄), N v, w⦄ + ⦃N ⦃x, y, u⦄, N v, N w⦄ + ⦃N (N ⦃x, y, u⦄), v, N w⦄ -
        N ⦃N (N ⦃x, y, u⦄), v, w⦄ - N ⦃N ⦃x, y, u⦄, N v, w⦄ -
        N ⦃N ⦃x, y, u⦄, v, N w⦄ + N (N ⦃N ⦃x, y, u⦄, v, w⦄) := rfl
  have hn3 : deformedBracket R L N u (N ⦃x, y, v⦄) w =
      ⦃N u, N (N ⦃x, y, v⦄), w⦄ + ⦃u, N (N ⦃x, y, v⦄), N w⦄ + ⦃N u, N ⦃x, y, v⦄, N w⦄ -
        N ⦃N u, N ⦃x, y, v⦄, w⦄ - N ⦃u, N (N ⦃x, y, v⦄), w⦄ -
        N ⦃u, N ⦃x, y, v⦄, N w⦄ + N (N ⦃u, N ⦃x, y, v⦄, w⦄) := rfl
  have hn4 : deformedBracket R L N u v (N ⦃x, y, w⦄) =
      ⦃N u, N v, N ⦃x, y, w⦄⦄ + ⦃u, N v, N (N ⦃x, y, w⦄)⦄ + ⦃N u, v, N (N ⦃x, y, w⦄)⦄ -
        N ⦃N u, v, N ⦃x, y, w⦄⦄ - N ⦃u, N v, N ⦃x, y, w⦄⦄ -
        N ⦃u, v, N (N ⦃x, y, w⦄)⦄ + N (N ⦃u, v, N ⦃x, y, w⦄⦄) := rfl
  rw [hn1, hn2, hn3, hn4,
    hN x y ⦃u, v, w⦄, hN ⦃x, y, u⦄ v w, hN u ⦃x, y, v⦄ w, hN u v ⦃x, y, w⦄]
  dsimp [deformedBracket, fiSum3, fiSum2, fiSum1, fiDefect]
  simp only [Ring.add_bracket, Ring.sub_bracket, Ring.bracket_add_mid, Ring.bracket_sub_mid,
    Ring.bracket_add_right, Ring.bracket_sub_right, map_add, map_sub]
  abel

/-- Filippov's fundamental identity holds for `deformedBracket R L N` whenever
`IsNijenhuisOp R L N` is satisfied. -/
theorem deformedBracket_fundamental_identity {N : L →ₗ[R] L} (hN : IsNijenhuisOp R L N)
    (x₁ x₂ x₃ x₄ x₅ : L) :
    deformedBracket R L N x₁ x₂ (deformedBracket R L N x₃ x₄ x₅) =
      deformedBracket R L N (deformedBracket R L N x₁ x₂ x₃) x₄ x₅ +
        deformedBracket R L N x₃ (deformedBracket R L N x₁ x₂ x₄) x₅ +
        deformedBracket R L N x₃ x₄ (deformedBracket R L N x₁ x₂ x₅) := by
  rw [deformedBracket_inner_right hN x₁ x₂ x₃ x₄ x₅,
    deformedBracket_inner_left hN x₁ x₂ x₃ x₄ x₅,
    deformedBracket_inner_mid hN x₁ x₂ x₃ x₄ x₅,
    deformedBracket_inner_right hN x₃ x₄ x₁ x₂ x₅,
    outer_deg_zero_eq N x₁ x₂ x₃ x₄ x₅,
    inner_defect_eq hN x₁ x₂ x₃ x₄ x₅]
  simp only [map_add]
  abel

end FundamentalIdentity

/-! ### Deformed 3-Lie algebra wrapper and canonical homomorphism -/

/-- Type wrapper carrying the deformed 3-Lie algebra structure on `L` associated with an
`R`-linear endomorphism `N : L →ₗ[R] L`. -/
structure Deformed (R : Type u) (L : Type v) [CommRing R] [Ring L] [Algebra R L]
    (N : L →ₗ[R] L) where
  /-- Underlying element of the ambient 3-Lie algebra `L`. -/
  toVal : L

namespace Deformed

section LinearStructure

variable {R : Type u} {L : Type v} [CommRing R] [Ring L] [Algebra R L] {N : L →ₗ[R] L}

/-- Two elements of `Deformed R L N` are equal if their underlying elements in `L` coincide. -/
@[ext] theorem ext {x y : Deformed R L N} (h : x.toVal = y.toVal) : x = y := by
  cases x; cases y; congr

/-- Zero element of `Deformed R L N`. -/
instance instZero : Zero (Deformed R L N) := ⟨⟨0⟩⟩

/-- Pointwise addition on `Deformed R L N`. -/
instance instAdd : Add (Deformed R L N) := ⟨fun x y ↦ ⟨x.toVal + y.toVal⟩⟩

/-- Pointwise negation on `Deformed R L N`. -/
instance instNeg : Neg (Deformed R L N) := ⟨fun x ↦ ⟨-x.toVal⟩⟩

/-- Pointwise subtraction on `Deformed R L N`. -/
instance instSub : Sub (Deformed R L N) := ⟨fun x y ↦ ⟨x.toVal - y.toVal⟩⟩

/-- Natural-number scalar multiplication on `Deformed R L N`. -/
instance instSMulNat : SMul ℕ (Deformed R L N) := ⟨fun n x ↦ ⟨n • x.toVal⟩⟩

/-- Integer scalar multiplication on `Deformed R L N`. -/
instance instSMulInt : SMul ℤ (Deformed R L N) := ⟨fun k x ↦ ⟨k • x.toVal⟩⟩

/-- `R`-scalar multiplication on `Deformed R L N`. -/
instance instSMul : SMul R (Deformed R L N) := ⟨fun r x ↦ ⟨r • x.toVal⟩⟩

/-- `Deformed R L N` is inhabited by `0`. -/
instance instInhabited : Inhabited (Deformed R L N) := ⟨0⟩

/-- Rebuilding a wrapper value from `x.toVal` recovers `x`. -/
@[simp] theorem mk_toVal (x : Deformed R L N) : (⟨x.toVal⟩ : Deformed R L N) = x := by
  rfl

/-- `Deformed.toVal` is injective. -/
theorem toVal_injective : Function.Injective (toVal : Deformed R L N → L) :=
  fun _ _ h ↦ ext h

/-- Underlying value of `0 : Deformed R L N`. -/
@[simp, grind =] theorem zero_toVal : (0 : Deformed R L N).toVal = 0 := by rfl

/-- Underlying value of `x + y` in `Deformed R L N`. -/
@[simp, grind =] theorem add_toVal (x y : Deformed R L N) :
    (x + y).toVal = x.toVal + y.toVal := by rfl

/-- Underlying value of `-x` in `Deformed R L N`. -/
@[simp, grind =] theorem neg_toVal (x : Deformed R L N) : (-x).toVal = -x.toVal := by rfl

/-- Underlying value of `x - y` in `Deformed R L N`. -/
@[simp, grind =] theorem sub_toVal (x y : Deformed R L N) :
    (x - y).toVal = x.toVal - y.toVal := by rfl

/-- Underlying value of `n • x` for `n : ℕ` in `Deformed R L N`. -/
@[simp] theorem nsmul_toVal (n : ℕ) (x : Deformed R L N) :
    (n • x).toVal = n • x.toVal := by rfl

/-- Underlying value of `k • x` for `k : ℤ` in `Deformed R L N`. -/
@[simp] theorem zsmul_toVal (k : ℤ) (x : Deformed R L N) :
    (k • x).toVal = k • x.toVal := by rfl

/-- Underlying value of `r • x` for `r : R` in `Deformed R L N`. -/
@[simp, grind =] theorem smul_toVal (r : R) (x : Deformed R L N) :
    (r • x).toVal = r • x.toVal := by rfl

/-- `AddCommGroup` structure on `Deformed R L N`. -/
instance instAddCommGroup : AddCommGroup (Deformed R L N) :=
  (toVal_injective (R := R) (L := L) (N := N)).addCommGroup toVal rfl (fun _ _ ↦ rfl)
    (fun _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)

/-- `Module R` structure on `Deformed R L N`. -/
instance instModule : Module R (Deformed R L N) :=
  (toVal_injective (R := R) (L := L) (N := N)).module R
    { toFun := toVal, map_zero' := rfl, map_add' := fun _ _ ↦ rfl }
    (fun _ _ ↦ rfl)

variable (R L N) in
/-- Canonical `R`-linear equivalence identifying `Deformed R L N` with the underlying module `L`.
-/
def toOriginal : Deformed R L N ≃ₗ[R] L where
  toFun := toVal
  invFun := mk
  left_inv _ := by rfl
  right_inv _ := by rfl
  map_add' _ _ := by rfl
  map_smul' _ _ := by rfl

/-- Applying `toOriginal R L N` extracts `toVal`. -/
@[simp, grind =] theorem toOriginal_apply (x : Deformed R L N) :
    toOriginal R L N x = x.toVal := by rfl

/-- Applying `(toOriginal R L N).symm` wraps an element of `L` in `Deformed R L N`. -/
@[simp, grind =] theorem toOriginal_symm_apply (x : L) :
    (toOriginal R L N).symm x = ⟨x⟩ := by rfl

end LinearStructure

end Deformed

section DeformedInstances

variable {R : Type u} {L : Type v} [CommRing R] [Ring L] [Algebra R L] {N : L →ₗ[R] L}

/-- Explicit `ThreeLie.Ring` constructor on `Deformed R L N` from `hN : IsNijenhuisOp R L N`. -/
@[expose, instance_reducible]
def deformedRing (hN : IsNijenhuisOp R L N) : Ring (Deformed R L N) where
  toAddCommGroup := inferInstance
  bracket x y z := ⟨deformedBracket R L N x.toVal y.toVal z.toVal⟩
  add_bracket x₁ x₂ y z :=
    Deformed.ext (deformedBracket_add_left N x₁.toVal x₂.toVal y.toVal z.toVal)
  bracket_add_mid x y₁ y₂ z :=
    Deformed.ext (deformedBracket_add_mid N x.toVal y₁.toVal y₂.toVal z.toVal)
  bracket_add_right x y z₁ z₂ :=
    Deformed.ext (deformedBracket_add_right N x.toVal y.toVal z₁.toVal z₂.toVal)
  bracket_self_left x z := Deformed.ext (deformedBracket_self_left N x.toVal z.toVal)
  bracket_self_right x y := Deformed.ext (deformedBracket_self_right N x.toVal y.toVal)
  fundamental_identity x₁ x₂ x₃ x₄ x₅ :=
    Deformed.ext (deformedBracket_fundamental_identity hN
      x₁.toVal x₂.toVal x₃.toVal x₄.toVal x₅.toVal)

/-- Explicit `ThreeLie.Algebra R` constructor on `Deformed R L N` from
`hN : IsNijenhuisOp R L N`. -/
@[expose, instance_reducible]
def deformedAlgebra (hN : IsNijenhuisOp R L N) :
    @Algebra R (Deformed R L N) _ (deformedRing hN) :=
  let _ : Ring (Deformed R L N) := deformedRing hN
  { toModule := inferInstance
    smul_bracket := fun r x y z ↦
      Deformed.ext (deformedBracket_smul_left N r x.toVal y.toVal z.toVal) }

namespace Deformed

/-- `ThreeLie.Ring` instance on `Deformed R L N` given `[Fact (IsNijenhuisOp R L N)]`. -/
instance instThreeLieRing [h : Fact (IsNijenhuisOp R L N)] : Ring (Deformed R L N) :=
  deformedRing h.out

/-- `ThreeLie.Algebra R` instance on `Deformed R L N` given `[Fact (IsNijenhuisOp R L N)]`. -/
instance instThreeLieAlgebra [h : Fact (IsNijenhuisOp R L N)] : Algebra R (Deformed R L N) :=
  deformedAlgebra h.out

/-- Evaluating the 3-Lie bracket on `Deformed R L N` unwraps to `deformedBracket R L N`. -/
@[simp, grind =] theorem bracket_toVal [Fact (IsNijenhuisOp R L N)] (x y z : Deformed R L N) :
    ⦃x, y, z⦄.toVal = deformedBracket R L N x.toVal y.toVal z.toVal := by
  rfl

/-- A Nijenhuis operator `N` defines a 3-Lie algebra homomorphism from `Deformed R L N` to `L`. -/
def toHom (hN : IsNijenhuisOp R L N) :
    @Hom R (Deformed R L N) L _ (deformedRing hN) (deformedAlgebra hN) _ _ :=
  let _ : Ring (Deformed R L N) := deformedRing hN
  let _ : Algebra R (Deformed R L N) := deformedAlgebra hN
  { toLinearMap := N ∘ₗ (toOriginal R L N).toLinearMap
    map_bracket' := fun x y z ↦ hN.map_deformedBracket x.toVal y.toVal z.toVal }

/-- Applying `Deformed.toHom hN` evaluates `N` on the underlying element of `L`. -/
@[simp, grind =] theorem toHom_apply (hN : IsNijenhuisOp R L N) (x : Deformed R L N) :
    @DFunLike.coe (@Hom R (Deformed R L N) L _ (deformedRing hN) (deformedAlgebra hN) _ _) _ _
      (@Hom.instFunLike R (Deformed R L N) L _ (deformedRing hN) (deformedAlgebra hN) _ _)
      (toHom hN) x = N x.toVal := by
  rfl

/-- Underlying `R`-linear map of `Deformed.toHom hN`. -/
@[simp] theorem toLinearMap_toHom (hN : IsNijenhuisOp R L N) :
    @Hom.toLinearMap R (Deformed R L N) L _ (deformedRing hN) (deformedAlgebra hN) _ _
      (toHom hN) = N ∘ₗ (toOriginal R L N).toLinearMap := by
  rfl

end Deformed

end DeformedInstances

/-! ### Universality of Nijenhuis operators on the canonical 3-dimensional 3-Lie algebra -/

section CanonicalThreeDim

variable {R : Type u} [CommRing R]

private lemma update_fin3_zero {α : Type*} (a b c d : α) :
    Function.update ![a, b, c] 0 d = ![d, b, c] := by
  ext i; fin_cases i <;> rfl

private lemma update_fin3_one {α : Type*} (a b c d : α) :
    Function.update ![a, b, c] 1 d = ![a, d, c] := by
  ext i; fin_cases i <;> rfl

private lemma update_fin3_two {α : Type*} (a b c d : α) :
    Function.update ![a, b, c] 2 d = ![a, b, d] := by
  ext i; fin_cases i <;> rfl

private lemma alt3_map_add_zero {V : Type w} [AddCommGroup V] [Module R V]
    (Φ : CanonicalThreeDim R [⋀^Fin 3]→ₗ[R] V) (x₁ x₂ y z : CanonicalThreeDim R) :
    Φ ![x₁ + x₂, y, z] = Φ ![x₁, y, z] + Φ ![x₂, y, z] := by
  have h := Φ.map_update_add ![x₁, y, z] 0 x₁ x₂
  rwa [update_fin3_zero, update_fin3_zero, update_fin3_zero] at h

private lemma alt3_map_add_one {V : Type w} [AddCommGroup V] [Module R V]
    (Φ : CanonicalThreeDim R [⋀^Fin 3]→ₗ[R] V) (x y₁ y₂ z : CanonicalThreeDim R) :
    Φ ![x, y₁ + y₂, z] = Φ ![x, y₁, z] + Φ ![x, y₂, z] := by
  have h := Φ.map_update_add ![x, y₁, z] 1 y₁ y₂
  rwa [update_fin3_one, update_fin3_one, update_fin3_one] at h

private lemma alt3_map_add_two {V : Type w} [AddCommGroup V] [Module R V]
    (Φ : CanonicalThreeDim R [⋀^Fin 3]→ₗ[R] V) (x y z₁ z₂ : CanonicalThreeDim R) :
    Φ ![x, y, z₁ + z₂] = Φ ![x, y, z₁] + Φ ![x, y, z₂] := by
  have h := Φ.map_update_add ![x, y, z₁] 2 z₁ z₂
  rwa [update_fin3_two, update_fin3_two, update_fin3_two] at h

private lemma alt3_map_smul_zero {V : Type w} [AddCommGroup V] [Module R V]
    (Φ : CanonicalThreeDim R [⋀^Fin 3]→ₗ[R] V) (r : R) (x y z : CanonicalThreeDim R) :
    Φ ![r • x, y, z] = r • Φ ![x, y, z] := by
  have h := Φ.map_update_smul ![x, y, z] 0 r x
  rwa [update_fin3_zero, update_fin3_zero] at h

private lemma alt3_map_smul_one {V : Type w} [AddCommGroup V] [Module R V]
    (Φ : CanonicalThreeDim R [⋀^Fin 3]→ₗ[R] V) (r : R) (x y z : CanonicalThreeDim R) :
    Φ ![x, r • y, z] = r • Φ ![x, y, z] := by
  have h := Φ.map_update_smul ![x, y, z] 1 r y
  rwa [update_fin3_one, update_fin3_one] at h

private lemma alt3_map_smul_two {V : Type w} [AddCommGroup V] [Module R V]
    (Φ : CanonicalThreeDim R [⋀^Fin 3]→ₗ[R] V) (r : R) (x y z : CanonicalThreeDim R) :
    Φ ![x, y, r • z] = r • Φ ![x, y, z] := by
  have h := Φ.map_update_smul ![x, y, z] 2 r z
  rwa [update_fin3_two, update_fin3_two] at h

private lemma alt3_swap_01 {V : Type w} [AddCommGroup V] [Module R V]
    (Φ : CanonicalThreeDim R [⋀^Fin 3]→ₗ[R] V) (x y z : CanonicalThreeDim R) :
    Φ ![y, x, z] = -Φ ![x, y, z] := by
  have h := Φ.map_swap ![x, y, z] (i := 0) (j := 1) (by decide)
  have hswap : ![x, y, z] ∘ _root_.Equiv.swap (0 : Fin 3) 1 = ![y, x, z] := by
    ext k; fin_cases k <;> rfl
  rwa [hswap] at h

private lemma alt3_swap_12 {V : Type w} [AddCommGroup V] [Module R V]
    (Φ : CanonicalThreeDim R [⋀^Fin 3]→ₗ[R] V) (x y z : CanonicalThreeDim R) :
    Φ ![x, z, y] = -Φ ![x, y, z] := by
  have h := Φ.map_swap ![x, y, z] (i := 1) (j := 2) (by decide)
  have hswap : ![x, y, z] ∘ _root_.Equiv.swap (1 : Fin 3) 2 = ![x, z, y] := by
    ext k; fin_cases k <;> rfl
  rwa [hswap] at h

private lemma alt3_basis_eq_zero {V : Type w} [AddCommGroup V] [Module R V]
    (Φ : CanonicalThreeDim R [⋀^Fin 3]→ₗ[R] V)
    (h012 : Φ ![CanonicalThreeDim.basisVec R 0, CanonicalThreeDim.basisVec R 1,
      CanonicalThreeDim.basisVec R 2] = 0)
    (i j k : Fin 3) :
    Φ ![CanonicalThreeDim.basisVec R i, CanonicalThreeDim.basisVec R j,
      CanonicalThreeDim.basisVec R k] = 0 := by
  fin_cases i <;> fin_cases j <;> fin_cases k <;> dsimp only
  · exact Φ.map_eq_zero_of_eq _ (i := 0) (j := 1) rfl (by decide)
  · exact Φ.map_eq_zero_of_eq _ (i := 0) (j := 1) rfl (by decide)
  · exact Φ.map_eq_zero_of_eq _ (i := 0) (j := 1) rfl (by decide)
  · exact Φ.map_eq_zero_of_eq _ (i := 0) (j := 2) rfl (by decide)
  · exact Φ.map_eq_zero_of_eq _ (i := 1) (j := 2) rfl (by decide)
  · exact h012
  · exact Φ.map_eq_zero_of_eq _ (i := 0) (j := 2) rfl (by decide)
  · rw [alt3_swap_12]; simp [h012]
  · exact Φ.map_eq_zero_of_eq _ (i := 1) (j := 2) rfl (by decide)
  · exact Φ.map_eq_zero_of_eq _ (i := 1) (j := 2) rfl (by decide)
  · exact Φ.map_eq_zero_of_eq _ (i := 0) (j := 2) rfl (by decide)
  · rw [alt3_swap_01]; simp [h012]
  · exact Φ.map_eq_zero_of_eq _ (i := 0) (j := 1) rfl (by decide)
  · exact Φ.map_eq_zero_of_eq _ (i := 0) (j := 1) rfl (by decide)
  · exact Φ.map_eq_zero_of_eq _ (i := 0) (j := 1) rfl (by decide)
  · rw [alt3_swap_12, alt3_swap_01]; simp [h012]
  · exact Φ.map_eq_zero_of_eq _ (i := 0) (j := 2) rfl (by decide)
  · exact Φ.map_eq_zero_of_eq _ (i := 1) (j := 2) rfl (by decide)
  · exact Φ.map_eq_zero_of_eq _ (i := 1) (j := 2) rfl (by decide)
  · rw [alt3_swap_01, alt3_swap_12]; simp [h012]
  · exact Φ.map_eq_zero_of_eq _ (i := 0) (j := 2) rfl (by decide)
  · rw [alt3_swap_01, alt3_swap_12, alt3_swap_01]; simp [h012]
  · exact Φ.map_eq_zero_of_eq _ (i := 1) (j := 2) rfl (by decide)
  · exact Φ.map_eq_zero_of_eq _ (i := 0) (j := 2) rfl (by decide)
  · exact Φ.map_eq_zero_of_eq _ (i := 0) (j := 1) rfl (by decide)
  · exact Φ.map_eq_zero_of_eq _ (i := 0) (j := 1) rfl (by decide)
  · exact Φ.map_eq_zero_of_eq _ (i := 0) (j := 1) rfl (by decide)

private lemma alt3_eq_zero_of_basisVec {V : Type w} [AddCommGroup V] [Module R V]
    (Φ : CanonicalThreeDim R [⋀^Fin 3]→ₗ[R] V)
    (h012 : Φ ![CanonicalThreeDim.basisVec R 0, CanonicalThreeDim.basisVec R 1,
      CanonicalThreeDim.basisVec R 2] = 0)
    (x y z : CanonicalThreeDim R) :
    Φ ![x, y, z] = 0 := by
  have hb2 : ∀ i j : Fin 3,
      Φ ![CanonicalThreeDim.basisVec R i, CanonicalThreeDim.basisVec R j, z] = 0 := by
    intro i j
    conv_lhs => rw [CanonicalThreeDim.eq_sum_basisVec z]
    simp [alt3_map_add_two, alt3_map_smul_two, alt3_basis_eq_zero Φ h012]
  have hb1 : ∀ i : Fin 3, Φ ![CanonicalThreeDim.basisVec R i, y, z] = 0 := by
    intro i
    conv_lhs => rw [CanonicalThreeDim.eq_sum_basisVec y]
    simp [alt3_map_add_one, alt3_map_smul_one, hb2]
  conv_lhs => rw [CanonicalThreeDim.eq_sum_basisVec x]
  simp [alt3_map_add_zero, alt3_map_smul_zero, hb1]

private lemma bracket_eq_toFun_zero_smul (u v w : CanonicalThreeDim R) :
    ⦃u, v, w⦄ = ⦃u, v, w⦄.toFun 0 • CanonicalThreeDim.basisVec R 0 := by
  ext i
  fin_cases i <;> simp

private lemma map_N_apply_expand (N : CanonicalThreeDim R →ₗ[R] CanonicalThreeDim R)
    (u : CanonicalThreeDim R) :
    N u = u.toFun 0 • N (CanonicalThreeDim.basisVec R 0) +
      u.toFun 1 • N (CanonicalThreeDim.basisVec R 1) +
      u.toFun 2 • N (CanonicalThreeDim.basisVec R 2) := by
  conv_lhs => rw [CanonicalThreeDim.eq_sum_basisVec u]
  simp [map_add, map_smul]

/-- Every `R`-linear endomorphism of `CanonicalThreeDim R` is a Nijenhuis operator over any
commutative ring `R`. -/
theorem isNijenhuisOp_canonicalThreeDim
    (N : CanonicalThreeDim R →ₗ[R] CanonicalThreeDim R) :
    IsNijenhuisOp R (CanonicalThreeDim R) N := by
  intro x y z
  let Φ : CanonicalThreeDim R [⋀^Fin 3]→ₗ[R] CanonicalThreeDim R :=
    (Algebra.bracketAlt R (CanonicalThreeDim R)).compLinearMap N -
      N.compAlternatingMap (deformedBracketAlt R (CanonicalThreeDim R) N)
  have hΦ : ∀ a b c : CanonicalThreeDim R,
      Φ ![a, b, c] =
        ⦃N a, N b, N c⦄ - N (deformedBracket R (CanonicalThreeDim R) N a b c) := by
    intro a b c
    simp [Φ]
  apply sub_eq_zero.mp
  rw [← hΦ x y z]
  refine alt3_eq_zero_of_basisVec Φ ?_ x y z
  rw [hΦ]
  apply sub_eq_zero.mpr
  rw [deformedBracket_def, CanonicalThreeDim.bracket_basisVec_zero_one_two]
  conv_lhs => rw [bracket_eq_toFun_zero_smul]
  rw [bracket_eq_toFun_zero_smul (N (CanonicalThreeDim.basisVec R 0))
        (N (CanonicalThreeDim.basisVec R 1)) (CanonicalThreeDim.basisVec R 2),
    bracket_eq_toFun_zero_smul (CanonicalThreeDim.basisVec R 0)
        (N (CanonicalThreeDim.basisVec R 1)) (N (CanonicalThreeDim.basisVec R 2)),
    bracket_eq_toFun_zero_smul (N (CanonicalThreeDim.basisVec R 0))
        (CanonicalThreeDim.basisVec R 1) (N (CanonicalThreeDim.basisVec R 2)),
    bracket_eq_toFun_zero_smul (N (CanonicalThreeDim.basisVec R 0))
        (CanonicalThreeDim.basisVec R 1) (CanonicalThreeDim.basisVec R 2),
    bracket_eq_toFun_zero_smul (CanonicalThreeDim.basisVec R 0)
        (N (CanonicalThreeDim.basisVec R 1)) (CanonicalThreeDim.basisVec R 2),
    bracket_eq_toFun_zero_smul (CanonicalThreeDim.basisVec R 0)
        (CanonicalThreeDim.basisVec R 1) (N (CanonicalThreeDim.basisVec R 2))]
  simp only [map_add, map_sub, map_smul]
  rw [map_N_apply_expand N (N (N (CanonicalThreeDim.basisVec R 0))),
    map_N_apply_expand N (N (CanonicalThreeDim.basisVec R 0))]
  ext i
  simp only [Fin.isValue, CanonicalThreeDim.bracket_toFun, ↓reduceIte,
    CanonicalThreeDim.smul_toFun, CanonicalThreeDim.basisVec_toFun, mul_ite, mul_one, mul_zero,
    Fin.reduceEq, sub_zero, sub_self, add_zero, one_mul, one_ne_zero, zero_mul, zero_ne_one,
    zero_sub, mul_neg, smul_add, neg_zero, CanonicalThreeDim.add_toFun,
    CanonicalThreeDim.sub_toFun]
  fin_cases i
  · simp only [Fin.zero_eta, Fin.isValue, ↓reduceIte]
    ring
  · simp only [Fin.mk_one, Fin.isValue, Fin.reduceEq, ↓reduceIte]
    ring
  · simp only [Fin.reduceFinMk, Fin.isValue, Fin.reduceEq, ↓reduceIte]
    ring

namespace CanonicalThreeDim

variable (R) in
/-- Nilpotent shift operator `e₀ ↦ e₁`, `e₁ ↦ e₂`, `e₂ ↦ 0` on `CanonicalThreeDim R`. -/
def nilpotentShift : CanonicalThreeDim R →ₗ[R] CanonicalThreeDim R where
  toFun x := ⟨![0, x.toFun 0, x.toFun 1]⟩
  map_add' x y := by ext i; fin_cases i <;> simp
  map_smul' r x := by ext i; fin_cases i <;> simp

/-- Coordinate formula for `nilpotentShift R`. -/
@[simp] theorem nilpotentShift_toFun (x : CanonicalThreeDim R) :
    (nilpotentShift R x).toFun = ![0, x.toFun 0, x.toFun 1] := by
  rfl

/-- `nilpotentShift R` is a Nijenhuis operator on `CanonicalThreeDim R`. -/
theorem isNijenhuisOp_nilpotentShift :
    IsNijenhuisOp R (CanonicalThreeDim R) (nilpotentShift R) :=
  isNijenhuisOp_canonicalThreeDim (nilpotentShift R)

/-- On the standard basis, the deformed bracket of `nilpotentShift R` takes `[e₀, e₁, e₂]_N = e₂`,
demonstrating a non-abelian deformed 3-Lie algebra distinct from the undeformed bracket `e₀`. -/
@[simp] theorem deformedBracket_nilpotentShift_basisVec :
    deformedBracket R (CanonicalThreeDim R) (nilpotentShift R)
      (basisVec R 0) (basisVec R 1) (basisVec R 2) = basisVec R 2 := by
  rw [deformedBracket_def]
  ext i
  fin_cases i <;> simp

/-- Over any nontrivial commutative ring `R`, `nilpotentShift R` is not a 3-Lie algebra
homomorphism of the undeformed bracket on `CanonicalThreeDim R`, yet its deformed 3-Lie bracket is
nonzero. -/
theorem nilpotentShift_non_hom_and_nonabelian [Nontrivial R] :
    nilpotentShift R ⦃basisVec R 0, basisVec R 1, basisVec R 2⦄ ≠
      ⦃nilpotentShift R (basisVec R 0), nilpotentShift R (basisVec R 1),
        nilpotentShift R (basisVec R 2)⦄ ∧
    deformedBracket R (CanonicalThreeDim R) (nilpotentShift R)
      (basisVec R 0) (basisVec R 1) (basisVec R 2) ≠ 0 := by
  constructor
  · intro h
    have h1 := congrArg (fun u : CanonicalThreeDim R ↦ u.toFun 1) h
    simp at h1
  · rw [deformedBracket_nilpotentShift_basisVec]
    intro h
    have h2 := congrArg (fun u : CanonicalThreeDim R ↦ u.toFun 2) h
    simp at h2

end CanonicalThreeDim

end CanonicalThreeDim

section ProdSharpness

/-- Direct-product `ThreeLie.Ring` structure on `L₁ × L₂`. -/
instance instProdThreeLieRing {L₁ : Type v} {L₂ : Type w} [Ring L₁] [Ring L₂] :
    Ring (L₁ × L₂) where
  bracket x y z := (⦃x.1, y.1, z.1⦄, ⦃x.2, y.2, z.2⦄)
  add_bracket x₁ x₂ y z := Prod.ext (Ring.add_bracket x₁.1 x₂.1 y.1 z.1)
    (Ring.add_bracket x₁.2 x₂.2 y.2 z.2)
  bracket_add_mid x y₁ y₂ z := Prod.ext (Ring.bracket_add_mid x.1 y₁.1 y₂.1 z.1)
    (Ring.bracket_add_mid x.2 y₁.2 y₂.2 z.2)
  bracket_add_right x y z₁ z₂ := Prod.ext (Ring.bracket_add_right x.1 y.1 z₁.1 z₂.1)
    (Ring.bracket_add_right x.2 y.2 z₁.2 z₂.2)
  bracket_self_left x z := Prod.ext (Ring.bracket_self_left x.1 z.1)
    (Ring.bracket_self_left x.2 z.2)
  bracket_self_right x y := Prod.ext (Ring.bracket_self_right x.1 y.1)
    (Ring.bracket_self_right x.2 y.2)
  fundamental_identity x₁ x₂ x₃ x₄ x₅ := Prod.ext
    (Ring.fundamental_identity x₁.1 x₂.1 x₃.1 x₄.1 x₅.1)
    (Ring.fundamental_identity x₁.2 x₂.2 x₃.2 x₄.2 x₅.2)

/-- First projection of the 3-Lie bracket on `L₁ × L₂`. -/
@[simp, grind =] theorem prod_bracket_fst {L₁ : Type v} {L₂ : Type w} [Ring L₁] [Ring L₂]
    (x y z : L₁ × L₂) :
    ⦃x, y, z⦄.1 = ⦃x.1, y.1, z.1⦄ := by
  rfl

/-- Second projection of the 3-Lie bracket on `L₁ × L₂`. -/
@[simp, grind =] theorem prod_bracket_snd {L₁ : Type v} {L₂ : Type w} [Ring L₁] [Ring L₂]
    (x y z : L₁ × L₂) :
    ⦃x, y, z⦄.2 = ⦃x.2, y.2, z.2⦄ := by
  rfl

/-- Direct-product `ThreeLie.Algebra R` structure on `L₁ × L₂`. -/
instance instProdThreeLieAlgebra {R : Type u} {L₁ : Type v} {L₂ : Type w} [CommRing R]
    [Ring L₁] [Algebra R L₁] [Ring L₂] [Algebra R L₂] :
    Algebra R (L₁ × L₂) where
  smul_bracket r x y z := Prod.ext (Algebra.smul_bracket r x.1 y.1 z.1)
    (Algebra.smul_bracket r x.2 y.2 z.2)

/-- Over any nontrivial commutative ring `R`, the direct product
`CanonicalThreeDim R × CanonicalThreeDim R` admits an `R`-linear endomorphism that is not a
Nijenhuis operator, showing that `isNijenhuisOp_canonicalThreeDim` does not extend to higher rank.
-/
theorem exists_not_isNijenhuisOp_prod_canonicalThreeDim (R : Type u) [CommRing R]
    [Nontrivial R] :
    ∃ N : (CanonicalThreeDim R × CanonicalThreeDim R) →ₗ[R]
        (CanonicalThreeDim R × CanonicalThreeDim R),
      ¬ IsNijenhuisOp R (CanonicalThreeDim R × CanonicalThreeDim R) N := by
  let p0 : CanonicalThreeDim R →ₗ[R] CanonicalThreeDim R :=
    { toFun := fun x ↦ ⟨![x.toFun 0, 0, 0]⟩
      map_add' := fun x y ↦ by ext i; fin_cases i <;> simp
      map_smul' := fun r x ↦ by ext i; fin_cases i <;> simp }
  let N : (CanonicalThreeDim R × CanonicalThreeDim R) →ₗ[R]
      (CanonicalThreeDim R × CanonicalThreeDim R) :=
    LinearMap.prod (p0 ∘ₗ LinearMap.snd R _ _) (p0 ∘ₗ LinearMap.fst R _ _)
  refine ⟨N, fun hN ↦ ?_⟩
  have h := hN (CanonicalThreeDim.basisVec R 0, 0)
    (CanonicalThreeDim.basisVec R 1, 0) (CanonicalThreeDim.basisVec R 2, 0)
  have h2 := congrArg (fun u : CanonicalThreeDim R × CanonicalThreeDim R ↦ u.2.toFun 0) h
  simp [N, p0, deformedBracket] at h2

end ProdSharpness

end ThreeLie
