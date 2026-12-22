module

public import PaperLib.RingTheory.TwoSidedIdeal.Prime
public import Mathlib.Algebra.Algebra.Equiv
public import Mathlib.Algebra.Algebra.Opposite
public import Mathlib.Data.Matrix.Basic

import Mathlib.Algebra.Module.Equiv.Opposite
import Mathlib.Data.Matrix.Block
import Mathlib.Tactic.NoncommRing

/-!
# Herstein's Theorem on Jordan Homomorphisms onto Prime Rings

This module formalizes I. N. Herstein's classical theorem (Trans. Amer. Math. Soc. 81, 1956,
331–341) that every surjective Jordan homomorphism onto a `2`-torsion-free prime ring is either a
ring homomorphism or a ring anti-homomorphism, together with its algebra-equivalence form and
non-vacuity and sharpness witnesses on matrix rings.

## Main declarations

* `IsPrimeRing.eq_zero_or_eq_zero_of_forall_mul_add_mul_eq_zero`: in a `2`-torsion-free prime ring
  `S`, if `a * x * b + b * x * a = 0` for all `x : S`, then `a = 0` or `b = 0`.
* `AddMonoidHom.map_mul_add_mul_of_map_sq`, `AddMonoidHom.map_mul_self_of_map_mul_add_mul`,
  `AddMonoidHom.map_sq_of_map_mul_add_mul`, `AddMonoidHom.map_mul_mul_self_of_map_mul_add_mul`,
  `AddMonoidHom.map_mul_mul_add_mul_mul_of_map_mul_add_mul`: fundamental identities for additive
  Jordan homomorphisms (`φ (a * b * a) = φ a * φ b * φ a` and its polarization).
* `AddMonoidHom.isRingHom_or_isAntiRingHom_of_isPrimeRing`: Herstein's theorem for surjective
  Jordan homomorphisms `φ : R →+ S` onto a `2`-torsion-free prime ring `S`.
* `AddMonoidHom.isRingHom_or_isAntiRingHom_of_map_sq_of_isPrimeRing`: square-preserving variant
  for unital rings.
* `AddMonoidHom.map_one_of_isPrimeRing`: every surjective Jordan homomorphism between unital rings
  onto a `2`-torsion-free prime ring automatically preserves `1`.
* `AddEquiv.exists_ringEquiv_or_ringEquivMulOpposite_of_map_sq`: every square-preserving additive
  equivalence onto a `2`-torsion-free prime ring is a ring isomorphism or anti-isomorphism.
* `LinearMap.mul_or_mul_swap_of_isPrimeRing`: `K`-linear form when `IsUnit (2 : K)`.
* `LinearEquiv.exists_algEquiv_or_algEquivMulOpposite_of_map_sq`: every unital square-preserving
  `K`-linear equivalence onto a prime `K`-algebra (with `IsUnit (2 : K)`) upgrades to an
  `AlgEquiv` to `B` or to `Bᵐᵒᵖ`.
* `Matrix.idLinearEquiv_jordan_hom_not_anti`, `Matrix.transposeLinearEquiv_jordan_anti_not_hom`,
  `Matrix.prodTranspose_jordan_neither_hom_nor_anti`,
  `Matrix.blockTranspose_jordan_neither_hom_nor_anti`: non-vacuity and sharpness witnesses on
  `2 × 2` and `4 × 4` rational matrix rings.

## References

* Francois Schulz, *Banach algebra mappings preserving the invertibility of linear pencils*,
  arXiv:2402.03950 (2024) (source licensed under CC BY 4.0).
-/

@[expose] public section

/-! ### 1. Anticommutative sandwich elimination in `2`-torsion-free prime rings -/

namespace IsPrimeRing

section PrimeAnticomm

variable {S : Type*} [Ring S] [IsPrimeRing S]

/-- In a `2`-torsion-free prime ring `S`, if `a * x * b + b * x * a = 0` for all `x : S`, then
`a = 0` or `b = 0`. -/
theorem eq_zero_or_eq_zero_of_forall_mul_add_mul_eq_zero
    (h2 : ∀ x : S, (2 : ℕ) • x = 0 → x = 0) {a b : S}
    (hab : ∀ x : S, a * x * b + b * x * a = 0) : a = 0 ∨ b = 0 := by
  have hneg : ∀ x : S, a * x * b = -(b * x * a) :=
    fun x ↦ eq_neg_of_add_eq_zero_left (hab x)
  have hneg' : ∀ x : S, b * x * a = -(a * x * b) :=
    fun x ↦ eq_neg_of_add_eq_zero_right (hab x)
  have htriple : ∀ x y : S, (a * x * b) * y * b = 0 := by
    intro x y
    have hself : (a * x * b) * y * b = -((a * x * b) * y * b) := by
      calc
        (a * x * b) * y * b = a * (x * b * y) * b := by noncomm_ring
        _ = -(b * (x * b * y) * a) := hneg (x * b * y)
        _ = -(b * x * (b * y * a)) := by noncomm_ring
        _ = -(b * x * -(a * y * b)) := by rw [hneg' y]
        _ = (b * x * a) * y * b := by noncomm_ring
        _ = (-(a * x * b)) * y * b := by rw [hneg' x]
        _ = -((a * x * b) * y * b) := by noncomm_ring
    apply h2
    rw [two_nsmul]
    exact eq_neg_iff_add_eq_zero.mp hself
  have hprime := (isPrimeRing_iff_forall_mul_mul_eq_zero.mp (inferInstance : IsPrimeRing S)).2
  by_cases hb : b = 0
  · exact Or.inr hb
  · left
    exact (hprime a b fun x ↦ (hprime (a * x * b) b (htriple x)).resolve_right hb).resolve_right hb

end PrimeAnticomm

end IsPrimeRing

/-! ### 2. Fundamental identities for additive Jordan homomorphisms -/

namespace AddMonoidHom

section JordanIdentities

variable {R : Type*} {S : Type*}

/-- Every square-preserving additive map `φ : R →+ S` between unital rings preserves the Jordan
anticommutator `a * b + b * a` (without any `2`-torsion-freeness hypothesis). -/
theorem map_mul_add_mul_of_map_sq [Ring R] [Ring S] (φ : R →+ S)
    (hsq : ∀ a : R, φ (a ^ 2) = φ a ^ 2) (a b : R) :
    φ (a * b + b * a) = φ a * φ b + φ b * φ a := by
  have h1 : φ ((a + b) ^ 2) = φ a ^ 2 + φ (a * b + b * a) + φ b ^ 2 := by
    have hexp : (a + b) ^ 2 = a ^ 2 + (a * b + b * a) + b ^ 2 := by noncomm_ring
    rw [hexp, map_add, map_add, hsq a, hsq b]
  have h2 : φ (a + b) ^ 2 = φ a ^ 2 + (φ a * φ b + φ b * φ a) + φ b ^ 2 := by
    rw [map_add]
    noncomm_ring
  have heq : φ a ^ 2 + φ (a * b + b * a) + φ b ^ 2 =
      φ a ^ 2 + (φ a * φ b + φ b * φ a) + φ b ^ 2 := by
    rw [← h1, hsq (a + b), h2]
  exact add_left_cancel (add_right_cancel heq)

/-- Over a `2`-torsion-free codomain `S`, an additive map `φ : R →+ S` preserving `a * b + b * a`
also preserves `a * a`. -/
theorem map_mul_self_of_map_mul_add_mul [NonUnitalRing R] [NonUnitalRing S] (φ : R →+ S)
    (h2 : ∀ x : S, (2 : ℕ) • x = 0 → x = 0)
    (hanti : ∀ a b : R, φ (a * b + b * a) = φ a * φ b + φ b * φ a) (a : R) :
    φ (a * a) = φ a * φ a := by
  have h : φ (a * a) + φ (a * a) = φ a * φ a + φ a * φ a := by
    simpa [map_add] using hanti a a
  apply sub_eq_zero.mp
  apply h2
  rw [two_nsmul]
  calc
    (φ (a * a) - φ a * φ a) + (φ (a * a) - φ a * φ a) =
        (φ (a * a) + φ (a * a)) - (φ a * φ a + φ a * φ a) := by noncomm_ring
    _ = 0 := sub_eq_zero.mpr h

/-- Over a `2`-torsion-free unital ring `S`, an additive map `φ : R →+ S` preserving
`a * b + b * a` preserves squares `a ^ 2`. -/
theorem map_sq_of_map_mul_add_mul [Ring R] [Ring S] (φ : R →+ S)
    (h2 : ∀ x : S, (2 : ℕ) • x = 0 → x = 0)
    (hanti : ∀ a b : R, φ (a * b + b * a) = φ a * φ b + φ b * φ a) (a : R) :
    φ (a ^ 2) = φ a ^ 2 := by
  simpa [sq] using φ.map_mul_self_of_map_mul_add_mul h2 hanti a

/-- Hua/Herstein quadratic triple identity: over a `2`-torsion-free codomain `S`, an additive map
`φ : R →+ S` preserving `a * b + b * a` satisfies `φ (a * b * a) = φ a * φ b * φ a`. -/
theorem map_mul_mul_self_of_map_mul_add_mul [NonUnitalRing R] [NonUnitalRing S] (φ : R →+ S)
    (h2 : ∀ x : S, (2 : ℕ) • x = 0 → x = 0)
    (hanti : ∀ a b : R, φ (a * b + b * a) = φ a * φ b + φ b * φ a) (a b : R) :
    φ (a * b * a) = φ a * φ b * φ a := by
  have hsqa : φ (a * a) = φ a * φ a := φ.map_mul_self_of_map_mul_add_mul h2 hanti a
  have hway1 :
      φ ((a * b + b * a) * a + a * (a * b + b * a)) =
        (φ a * φ b * φ a + φ a * φ b * φ a) + (φ (a * a) * φ b + φ b * φ (a * a)) := by
    rw [hanti (a * b + b * a) a, hanti a b, hsqa]
    noncomm_ring
  have hway2 :
      φ ((a * b + b * a) * a + a * (a * b + b * a)) =
        (φ (a * b * a) + φ (a * b * a)) + (φ (a * a) * φ b + φ b * φ (a * a)) := by
    have hid : (a * b + b * a) * a + a * (a * b + b * a) =
        (a * b * a + a * b * a) + (a * a * b + b * (a * a)) := by noncomm_ring
    rw [hid, map_add, map_add, hanti (a * a) b]
  have hsum : φ (a * b * a) + φ (a * b * a) = φ a * φ b * φ a + φ a * φ b * φ a :=
    add_right_cancel (hway2.symm.trans hway1)
  apply sub_eq_zero.mp
  apply h2
  rw [two_nsmul]
  calc
    (φ (a * b * a) - φ a * φ b * φ a) + (φ (a * b * a) - φ a * φ b * φ a) =
        (φ (a * b * a) + φ (a * b * a)) - (φ a * φ b * φ a + φ a * φ b * φ a) := by noncomm_ring
    _ = 0 := sub_eq_zero.mpr hsum

/-- Linearized Jordan triple product identity: over a `2`-torsion-free codomain `S`, an additive
map `φ : R →+ S` preserving `a * b + b * a` preserves `a * b * c + c * b * a`. -/
theorem map_mul_mul_add_mul_mul_of_map_mul_add_mul [NonUnitalRing R] [NonUnitalRing S]
    (φ : R →+ S) (h2 : ∀ x : S, (2 : ℕ) • x = 0 → x = 0)
    (hanti : ∀ a b : R, φ (a * b + b * a) = φ a * φ b + φ b * φ a) (a b c : R) :
    φ (a * b * c + c * b * a) = φ a * φ b * φ c + φ c * φ b * φ a := by
  have htri := φ.map_mul_mul_self_of_map_mul_add_mul h2 hanti
  have hlhs :
      φ ((a + c) * b * (a + c)) =
        φ a * φ b * φ a + φ (a * b * c + c * b * a) + φ c * φ b * φ c := by
    have hid : (a + c) * b * (a + c) = a * b * a + (a * b * c + c * b * a) + c * b * c := by
      noncomm_ring
    rw [hid, map_add, map_add, htri a b, htri c b]
  have hrhs :
      φ (a + c) * φ b * φ (a + c) =
        φ a * φ b * φ a + (φ a * φ b * φ c + φ c * φ b * φ a) + φ c * φ b * φ c := by
    rw [map_add]
    noncomm_ring
  have heq :
      φ a * φ b * φ a + φ (a * b * c + c * b * a) + φ c * φ b * φ c =
        φ a * φ b * φ a + (φ a * φ b * φ c + φ c * φ b * φ a) + φ c * φ b * φ c := by
    rw [← hlhs, htri (a + c) b, hrhs]
  exact add_left_cancel (add_right_cancel heq)

end JordanIdentities

/-! ### 3. Herstein's theorem for surjective additive Jordan homomorphisms -/

section HersteinAdditive

/-- A group cannot be covered by two proper subgroups: if two additive subgroups `H₁, H₂` cover
`G`, then one of them is all of `G`. -/
private lemma forall_or_forall_of_addSubgroup_union {G : Type*} [AddGroup G]
    (H₁ H₂ : AddSubgroup G) (hcov : ∀ x : G, x ∈ H₁ ∨ x ∈ H₂) :
    (∀ x : G, x ∈ H₁) ∨ (∀ x : G, x ∈ H₂) := by
  by_contra h
  push Not at h
  obtain ⟨⟨x, hx₁⟩, ⟨y, hy₂⟩⟩ := h
  have hx₂ : x ∈ H₂ := (hcov x).resolve_left hx₁
  have hy₁ : y ∈ H₁ := (hcov y).resolve_right hy₂
  rcases hcov (x + y) with hxy₁ | hxy₂
  · have : x ∈ H₁ := by simpa using H₁.sub_mem hxy₁ hy₁
    exact hx₁ this
  · have : y ∈ H₂ := by simpa using H₂.sub_mem (H₂.neg_mem hx₂) (H₂.neg_mem hxy₂)
    exact hy₂ this

/-- Herstein's fundamental defect-anticommutator identity: for `d = φ (a * b) - φ a * φ b` and
`e = φ (a * b) - φ b * φ a`, one has `d * φ r * e + e * φ r * d = 0` for all `a, b, r : R`. -/
private lemma defect_sandwich_add_eq_zero {R : Type*} {S : Type*}
    [NonUnitalRing R] [NonUnitalRing S] (φ : R →+ S)
    (h2 : ∀ x : S, (2 : ℕ) • x = 0 → x = 0)
    (hanti : ∀ a b : R, φ (a * b + b * a) = φ a * φ b + φ b * φ a) (a b r : R) :
    (φ (a * b) - φ a * φ b) * φ r * (φ (a * b) - φ b * φ a) +
      (φ (a * b) - φ b * φ a) * φ r * (φ (a * b) - φ a * φ b) = 0 := by
  have htri := φ.map_mul_mul_self_of_map_mul_add_mul h2 hanti
  have hlin := φ.map_mul_mul_add_mul_mul_of_map_mul_add_mul h2 hanti
  have hway1 :
      φ ((a * b) * r * (b * a) + (b * a) * r * (a * b)) =
        φ (a * b) * φ r * φ (b * a) + φ (b * a) * φ r * φ (a * b) :=
    hlin (a * b) r (b * a)
  have hway2 :
      φ ((a * b) * r * (b * a) + (b * a) * r * (a * b)) =
        φ a * φ b * φ r * φ b * φ a + φ b * φ a * φ r * φ a * φ b := by
    have hid : (a * b) * r * (b * a) + (b * a) * r * (a * b) =
        a * (b * r * b) * a + b * (a * r * a) * b := by noncomm_ring
    rw [hid, map_add, htri a (b * r * b), htri b (a * r * a), htri b r, htri a r]
    noncomm_ring
  have hcross :
      φ (a * b) * φ r * φ (b * a) + φ (b * a) * φ r * φ (a * b) =
        φ a * φ b * φ r * φ b * φ a + φ b * φ a * φ r * φ a * φ b :=
    hway1.symm.trans hway2
  have hba : φ (b * a) = φ a * φ b + φ b * φ a - φ (a * b) := by
    have hsum : φ (a * b) + φ (b * a) = φ a * φ b + φ b * φ a := by
      simpa [map_add] using hanti a b
    exact eq_sub_of_add_eq' hsum
  rw [hba] at hcross
  have hdiff :
      (φ a * φ b * φ r * φ b * φ a + φ b * φ a * φ r * φ a * φ b) -
        (φ (a * b) * φ r * (φ a * φ b + φ b * φ a - φ (a * b)) +
          (φ a * φ b + φ b * φ a - φ (a * b)) * φ r * φ (a * b)) = 0 :=
    sub_eq_zero.mpr hcross.symm
  calc
    (φ (a * b) - φ a * φ b) * φ r * (φ (a * b) - φ b * φ a) +
        (φ (a * b) - φ b * φ a) * φ r * (φ (a * b) - φ a * φ b) =
        (φ a * φ b * φ r * φ b * φ a + φ b * φ a * φ r * φ a * φ b) -
          (φ (a * b) * φ r * (φ a * φ b + φ b * φ a - φ (a * b)) +
            (φ a * φ b + φ b * φ a - φ (a * b)) * φ r * φ (a * b)) := by noncomm_ring
    _ = 0 := hdiff

/-- **Herstein's Theorem on Jordan homomorphisms onto prime rings**: every surjective additive
Jordan homomorphism `φ : R →+ S` (preserving `a * b + b * a`) onto a `2`-torsion-free prime ring
`S` is either a ring homomorphism or a ring anti-homomorphism. -/
theorem isRingHom_or_isAntiRingHom_of_isPrimeRing {R : Type*} {S : Type*}
    [NonUnitalRing R] [Ring S] [IsPrimeRing S]
    (φ : R →+ S) (h2 : ∀ x : S, (2 : ℕ) • x = 0 → x = 0)
    (hsurj : Function.Surjective φ)
    (hanti : ∀ a b : R, φ (a * b + b * a) = φ a * φ b + φ b * φ a) :
    (∀ a b : R, φ (a * b) = φ a * φ b) ∨ (∀ a b : R, φ (a * b) = φ b * φ a) := by
  have hpt : ∀ a b : R, φ (a * b) = φ a * φ b ∨ φ (a * b) = φ b * φ a := by
    intro a b
    have hsand : ∀ s : S,
        (φ (a * b) - φ a * φ b) * s * (φ (a * b) - φ b * φ a) +
          (φ (a * b) - φ b * φ a) * s * (φ (a * b) - φ a * φ b) = 0 := by
      intro s
      obtain ⟨r, rfl⟩ := hsurj s
      exact defect_sandwich_add_eq_zero φ h2 hanti a b r
    exact (IsPrimeRing.eq_zero_or_eq_zero_of_forall_mul_add_mul_eq_zero h2 hsand).imp
      sub_eq_zero.mp sub_eq_zero.mp
  have hfix : ∀ a : R,
      (∀ b : R, φ (a * b) = φ a * φ b) ∨ (∀ b : R, φ (a * b) = φ b * φ a) := by
    intro a
    let H₁ : AddSubgroup R :=
      { carrier := {b : R | φ (a * b) = φ a * φ b}
        zero_mem' := by simp
        add_mem' := fun {b₁ b₂} h₁ h₂ ↦ by
          change φ (a * (b₁ + b₂)) = φ a * φ (b₁ + b₂)
          rw [mul_add, map_add, map_add, mul_add, h₁, h₂]
        neg_mem' := fun {b} hb ↦ by
          change φ (a * -b) = φ a * φ (-b)
          rw [mul_neg, map_neg, map_neg, mul_neg, hb] }
    let H₂ : AddSubgroup R :=
      { carrier := {b : R | φ (a * b) = φ b * φ a}
        zero_mem' := by simp
        add_mem' := fun {b₁ b₂} h₁ h₂ ↦ by
          change φ (a * (b₁ + b₂)) = φ (b₁ + b₂) * φ a
          rw [mul_add, map_add, map_add, add_mul, h₁, h₂]
        neg_mem' := fun {b} hb ↦ by
          change φ (a * -b) = φ (-b) * φ a
          rw [mul_neg, map_neg, map_neg, neg_mul, hb] }
    exact forall_or_forall_of_addSubgroup_union H₁ H₂ (hpt a)
  let U : AddSubgroup R :=
    { carrier := {a : R | ∀ b : R, φ (a * b) = φ a * φ b}
      zero_mem' := fun b ↦ by simp
      add_mem' := fun {a₁ a₂} h₁ h₂ b ↦ by
        rw [add_mul, map_add, map_add, add_mul, h₁ b, h₂ b]
      neg_mem' := fun {a} ha b ↦ by
        rw [neg_mul, map_neg, map_neg, neg_mul, ha b] }
  let V : AddSubgroup R :=
    { carrier := {a : R | ∀ b : R, φ (a * b) = φ b * φ a}
      zero_mem' := fun b ↦ by simp
      add_mem' := fun {a₁ a₂} h₁ h₂ b ↦ by
        rw [add_mul, map_add, map_add, mul_add, h₁ b, h₂ b]
      neg_mem' := fun {a} ha b ↦ by
        rw [neg_mul, map_neg, map_neg, mul_neg, ha b] }
  exact forall_or_forall_of_addSubgroup_union U V hfix

/-- **Herstein's Theorem (square-preserving form)**: every surjective square-preserving additive
map `φ : R →+ S` onto a `2`-torsion-free prime ring `S` is either a ring homomorphism or a ring
anti-homomorphism. -/
theorem isRingHom_or_isAntiRingHom_of_map_sq_of_isPrimeRing {R : Type*} {S : Type*}
    [Ring R] [Ring S] [IsPrimeRing S]
    (φ : R →+ S) (h2 : ∀ x : S, (2 : ℕ) • x = 0 → x = 0)
    (hsurj : Function.Surjective φ) (hsq : ∀ a : R, φ (a ^ 2) = φ a ^ 2) :
    (∀ a b : R, φ (a * b) = φ a * φ b) ∨ (∀ a b : R, φ (a * b) = φ b * φ a) :=
  φ.isRingHom_or_isAntiRingHom_of_isPrimeRing h2 hsurj (φ.map_mul_add_mul_of_map_sq hsq)

/-- Every surjective additive Jordan homomorphism `φ : R →+ S` between unital rings onto a
`2`-torsion-free prime ring `S` automatically preserves the multiplicative identity (`φ 1 = 1`). -/
theorem map_one_of_isPrimeRing {R : Type*} {S : Type*}
    [Ring R] [Ring S] [IsPrimeRing S]
    (φ : R →+ S) (h2 : ∀ x : S, (2 : ℕ) • x = 0 → x = 0)
    (hsurj : Function.Surjective φ)
    (hanti : ∀ a b : R, φ (a * b + b * a) = φ a * φ b + φ b * φ a) :
    φ 1 = 1 := by
  obtain ⟨b, hb⟩ := hsurj 1
  rcases φ.isRingHom_or_isAntiRingHom_of_isPrimeRing h2 hsurj hanti with hmul | hrev
  · calc
      φ 1 = φ 1 * 1 := (mul_one _).symm
      _ = φ 1 * φ b := by rw [hb]
      _ = φ (1 * b) := (hmul 1 b).symm
      _ = 1 := by rw [one_mul, hb]
  · calc
      φ 1 = 1 * φ 1 := (one_mul _).symm
      _ = φ b * φ 1 := by rw [hb]
      _ = φ (1 * b) := (hrev 1 b).symm
      _ = 1 := by rw [one_mul, hb]

end HersteinAdditive

end AddMonoidHom

namespace AddEquiv

/-- Every square-preserving additive equivalence `φ : R ≃+ S` onto a `2`-torsion-free prime ring
`S` upgrades to a ring isomorphism `R ≃+* S` or a ring anti-isomorphism `R ≃+* Sᵐᵒᵖ`. -/
theorem exists_ringEquiv_or_ringEquivMulOpposite_of_map_sq {R : Type*} {S : Type*}
    [Ring R] [Ring S] [IsPrimeRing S]
    (φ : R ≃+ S) (h2 : ∀ x : S, (2 : ℕ) • x = 0 → x = 0)
    (hsq : ∀ a : R, φ (a ^ 2) = φ a ^ 2) :
    (∃ e : R ≃+* S, ∀ a : R, e a = φ a) ∨
      (∃ e : R ≃+* Sᵐᵒᵖ, ∀ a : R, MulOpposite.unop (e a) = φ a) := by
  rcases φ.toAddMonoidHom.isRingHom_or_isAntiRingHom_of_map_sq_of_isPrimeRing
      h2 φ.surjective hsq with hmul | hrev
  · left
    exact ⟨{ φ with map_mul' := hmul }, fun _ ↦ rfl⟩
  · right
    let e : R ≃+* Sᵐᵒᵖ :=
      { φ.trans MulOpposite.opAddEquiv with
        map_mul' := fun a b ↦
          (congrArg MulOpposite.op (hrev a b)).trans (MulOpposite.op_mul (φ b) (φ a)) }
    exact ⟨e, fun _ ↦ rfl⟩

end AddEquiv

/-! ### 4. Herstein's theorem for linear maps and algebra equivalences -/

namespace LinearMap

/-- **Herstein's Theorem (`K`-linear form)**: if `2` is a unit in `K` and `B` is a prime
`K`-algebra, then every surjective square-preserving `K`-linear map `J : A →ₗ[K] B` is either
multiplicative or anti-multiplicative. -/
theorem mul_or_mul_swap_of_isPrimeRing {K : Type*} {A : Type*} {B : Type*}
    [CommRing K] [Ring A] [Algebra K A] [Ring B] [Algebra K B] [IsPrimeRing B]
    (J : A →ₗ[K] B) (h2 : IsUnit (2 : K))
    (hsurj : Function.Surjective J) (hsq : ∀ a : A, J (a ^ 2) = J a ^ 2) :
    (∀ a b : A, J (a * b) = J a * J b) ∨ (∀ a b : A, J (a * b) = J b * J a) := by
  obtain ⟨u, hu⟩ := h2
  have h2B : ∀ x : B, (2 : ℕ) • x = 0 → x = 0 := by
    intro x hx
    have hsmul : (u : K) • x = 0 := by
      rw [hu]
      have hcast : ((2 : ℕ) : K) • x = (2 : ℕ) • x := Nat.cast_smul_eq_nsmul K 2 x
      simpa using hcast.trans hx
    calc
      x = ((u⁻¹ : Kˣ) : K) • ((u : K) • x) := by
        rw [smul_smul, Units.inv_mul, one_smul]
      _ = 0 := by rw [hsmul, smul_zero]
  exact J.toAddMonoidHom.isRingHom_or_isAntiRingHom_of_map_sq_of_isPrimeRing h2B hsurj hsq

end LinearMap

namespace LinearEquiv

/-- **Herstein's Theorem (`AlgEquiv` form)**: if `2` is a unit in `K` and `B` is a prime
`K`-algebra, then every unital square-preserving `K`-linear equivalence `J : A ≃ₗ[K] B` upgrades
either to an algebra isomorphism `e : A ≃ₐ[K] B` or to an algebra anti-isomorphism
`e : A ≃ₐ[K] Bᵐᵒᵖ`. -/
theorem exists_algEquiv_or_algEquivMulOpposite_of_map_sq {K : Type*} {A : Type*} {B : Type*}
    [CommRing K] [Ring A] [Algebra K A] [Ring B] [Algebra K B] [IsPrimeRing B]
    (J : A ≃ₗ[K] B) (_h1 : J 1 = 1) (h2 : IsUnit (2 : K))
    (hsq : ∀ a : A, J (a ^ 2) = J a ^ 2) :
    (∃ e : A ≃ₐ[K] B, ∀ a : A, e a = J a) ∨
      (∃ e : A ≃ₐ[K] Bᵐᵒᵖ, ∀ a : A, MulOpposite.unop (e a) = J a) := by
  rcases J.toLinearMap.mul_or_mul_swap_of_isPrimeRing h2 J.surjective hsq with hmul | hrev
  · left
    exact ⟨AlgEquiv.ofLinearEquiv J hmul, fun _ ↦ rfl⟩
  · right
    let Jop : A ≃ₗ[K] Bᵐᵒᵖ := J.trans (MulOpposite.opLinearEquiv K)
    have hmulop : ∀ a b : A, Jop (a * b) = Jop a * Jop b :=
      fun a b ↦ (congrArg MulOpposite.op (hrev a b)).trans (MulOpposite.op_mul (J b) (J a))
    exact ⟨AlgEquiv.ofLinearEquiv Jop hmulop, fun _ ↦ rfl⟩

end LinearEquiv

/-! ### 5. Non-vacuity and sharpness witnesses on matrix rings -/

namespace Matrix

section Witnesses

private lemma isPrimeRing_matrix_fin_two_rat :
    IsPrimeRing (Matrix (Fin 2) (Fin 2) ℚ) :=
  isPrimeRing_iff_isPrime_bot.mpr TwoSidedIdeal.isPrime_bot_matrix_rat

private lemma exists_noncomm_fin_two_rat :
    ∃ A B : Matrix (Fin 2) (Fin 2) ℚ, A * B ≠ B * A := by
  refine ⟨Matrix.single 0 1 1, Matrix.single 1 0 1, fun h ↦ ?_⟩
  have h00 := congr_fun (congr_fun h 0) 0
  simp [Matrix.mul_apply, Fin.sum_univ_two] at h00

private lemma not_forall_transpose_mul_eq_mul_transpose :
    ¬ ∀ A B : Matrix (Fin 2) (Fin 2) ℚ, (A * B)ᵀ = Aᵀ * Bᵀ := by
  intro hmul
  obtain ⟨A, B, hne⟩ := exists_noncomm_fin_two_rat
  have h3 : (Aᵀ * Bᵀ)ᵀ = (Bᵀ * Aᵀ)ᵀ :=
    congrArg Matrix.transpose ((hmul A B).symm.trans (Matrix.transpose_mul A B))
  rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
    Matrix.transpose_transpose] at h3
  exact hne h3.symm

/-- Non-vacuity witness (homomorphism branch): on the `2`-torsion-free prime `ℚ`-algebra
`Matrix (Fin 2) (Fin 2) ℚ`, the identity `LinearEquiv.refl` satisfies every hypothesis of
Herstein's theorem, is multiplicative, and is not anti-multiplicative. -/
theorem idLinearEquiv_jordan_hom_not_anti :
    IsPrimeRing (Matrix (Fin 2) (Fin 2) ℚ) ∧
      IsUnit (2 : ℚ) ∧
      let J := LinearEquiv.refl ℚ (Matrix (Fin 2) (Fin 2) ℚ)
      J 1 = 1 ∧
      (∀ A : Matrix (Fin 2) (Fin 2) ℚ, J (A ^ 2) = J A ^ 2) ∧
      (∀ A B : Matrix (Fin 2) (Fin 2) ℚ, J (A * B) = J A * J B) ∧
      ¬ (∀ A B : Matrix (Fin 2) (Fin 2) ℚ, J (A * B) = J B * J A) := by
  refine ⟨isPrimeRing_matrix_fin_two_rat, isUnit_iff_ne_zero.mpr (by norm_num), rfl,
    fun _ ↦ rfl, fun _ _ ↦ rfl, fun hanti ↦ ?_⟩
  obtain ⟨A, B, hne⟩ := exists_noncomm_fin_two_rat
  exact hne (hanti A B)

/-- Non-vacuity witness (anti-homomorphism branch): on the `2`-torsion-free prime `ℚ`-algebra
`Matrix (Fin 2) (Fin 2) ℚ`, matrix transposition satisfies every hypothesis of Herstein's theorem,
is anti-multiplicative, and is not multiplicative. -/
theorem transposeLinearEquiv_jordan_anti_not_hom :
    IsPrimeRing (Matrix (Fin 2) (Fin 2) ℚ) ∧
      IsUnit (2 : ℚ) ∧
      let J := Matrix.transposeLinearEquiv (Fin 2) (Fin 2) ℚ ℚ
      J 1 = 1 ∧
      (∀ A : Matrix (Fin 2) (Fin 2) ℚ, J (A ^ 2) = J A ^ 2) ∧
      (∀ A B : Matrix (Fin 2) (Fin 2) ℚ, J (A * B) = J B * J A) ∧
      ¬ (∀ A B : Matrix (Fin 2) (Fin 2) ℚ, J (A * B) = J A * J B) :=
  ⟨isPrimeRing_matrix_fin_two_rat, isUnit_iff_ne_zero.mpr (by norm_num),
    Matrix.transpose_one, fun A ↦ by simp [sq, Matrix.transpose_mul],
    fun A B ↦ Matrix.transpose_mul A B, not_forall_transpose_mul_eq_mul_transpose⟩

/-- Sharpness of primality: on the non-prime semisimple `ℚ`-algebra `M₂(ℚ) × M₂(ℚ)`, the
unital surjective `ℚ`-linear equivalence `(A, B) ↦ (A, Bᵀ)` preserves squares yet is neither
multiplicative nor anti-multiplicative. -/
theorem prodTranspose_jordan_neither_hom_nor_anti :
    let M := Matrix (Fin 2) (Fin 2) ℚ
    ∃ J : (M × M) ≃ₗ[ℚ] (M × M),
      J 1 = 1 ∧
      (∀ x : M × M, J (x ^ 2) = J x ^ 2) ∧
      ¬ (∀ x y : M × M, J (x * y) = J x * J y) ∧
      ¬ (∀ x y : M × M, J (x * y) = J y * J x) := by
  let M := Matrix (Fin 2) (Fin 2) ℚ
  let J : (M × M) ≃ₗ[ℚ] (M × M) :=
    LinearEquiv.prodCongr (LinearEquiv.refl ℚ M)
      (Matrix.transposeLinearEquiv (Fin 2) (Fin 2) ℚ ℚ)
  refine ⟨J, Prod.ext rfl Matrix.transpose_one, fun ⟨A, B⟩ ↦ Prod.ext rfl ?_, ?_, ?_⟩
  · simp only [sq]
    exact Matrix.transpose_mul B B
  · intro hmul
    exact not_forall_transpose_mul_eq_mul_transpose fun A B ↦
      congrArg Prod.snd (hmul (0, A) (0, B))
  · intro hanti
    obtain ⟨A, B, hne⟩ := exists_noncomm_fin_two_rat
    exact hne (congrArg Prod.fst (hanti (A, 0) (B, 0)))

/-- Sharpness of surjectivity: into the `2`-torsion-free prime `ℚ`-algebra
`Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℚ`, the unital `ℚ`-linear block embedding
`(A, B) ↦ fromBlocks A 0 0 Bᵀ` preserves squares yet is neither multiplicative nor
anti-multiplicative. -/
theorem blockTranspose_jordan_neither_hom_nor_anti :
    let M := Matrix (Fin 2) (Fin 2) ℚ
    let N := Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℚ
    IsPrimeRing N ∧
      ∃ J : (M × M) →ₗ[ℚ] N,
        J 1 = 1 ∧
        (∀ x : M × M, J (x ^ 2) = J x ^ 2) ∧
        ¬ (∀ x y : M × M, J (x * y) = J x * J y) ∧
        ¬ (∀ x y : M × M, J (x * y) = J y * J x) := by
  let M := Matrix (Fin 2) (Fin 2) ℚ
  let N := Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℚ
  have hprimeQ : IsPrimeRing ℚ :=
    (matrix_isPrimeRing_iff (R := ℚ) (n := Fin 2)).mp isPrimeRing_matrix_fin_two_rat
  have hprimeN : IsPrimeRing N :=
    (matrix_isPrimeRing_iff (R := ℚ) (n := Fin 2 ⊕ Fin 2)).mpr hprimeQ
  let J : (M × M) →ₗ[ℚ] N :=
    { toFun := fun p ↦ Matrix.fromBlocks p.1 0 0 p.2ᵀ
      map_add' := fun ⟨p₁, p₂⟩ ⟨q₁, q₂⟩ ↦ by
        dsimp only [M, N] at *; ext (i | i) (j | j) <;> simp
      map_smul' := fun r ⟨p₁, p₂⟩ ↦ by
        dsimp only [M, N] at *; ext (i | i) (j | j) <;> simp }
  refine ⟨hprimeN, J, ?_, ?_, ?_, ?_⟩
  · change Matrix.fromBlocks (1 : M) 0 0 (1 : M)ᵀ = 1
    rw [Matrix.transpose_one, Matrix.fromBlocks_one]
  · intro ⟨A, B⟩
    simp only [sq, Prod.mk_mul_mk]
    change Matrix.fromBlocks (A * A) 0 0 (B * B)ᵀ =
      Matrix.fromBlocks A 0 0 Bᵀ * Matrix.fromBlocks A 0 0 Bᵀ
    rw [Matrix.fromBlocks_multiply, Matrix.transpose_mul]
    simp
  · intro hmul
    refine not_forall_transpose_mul_eq_mul_transpose fun A B ↦ ?_
    have h := hmul (0, A) (0, B)
    change Matrix.fromBlocks (0 * 0) 0 0 (A * B)ᵀ =
      Matrix.fromBlocks 0 0 0 Aᵀ * Matrix.fromBlocks 0 0 0 Bᵀ at h
    rw [Matrix.fromBlocks_multiply] at h
    rw [Matrix.transpose_mul]
    ext i j
    have hij := congr_fun (congr_fun h (Sum.inr i)) (Sum.inr j)
    simpa using hij
  · intro hanti
    obtain ⟨A, B, hne⟩ := exists_noncomm_fin_two_rat
    have h := hanti (A, 0) (B, 0)
    change Matrix.fromBlocks (A * B) 0 0 (0 * 0)ᵀ =
      Matrix.fromBlocks B 0 0 0ᵀ * Matrix.fromBlocks A 0 0 0ᵀ at h
    rw [Matrix.fromBlocks_multiply] at h
    have h1 : A * B = B * A := by
      ext i j
      have hij := congr_fun (congr_fun h (Sum.inl i)) (Sum.inl j)
      simpa using hij
    exact hne h1

end Witnesses

end Matrix
