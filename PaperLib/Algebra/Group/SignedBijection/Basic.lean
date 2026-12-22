/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Combinatorics.SignedPermutation.Basic

/-!
# Sign-Commuting Bijections and the Permutation Representation of the Hyperoctahedral Group

For a natural number `n`, the set of signed indices `[\pm n]` is modeled as `Bool × Fin n`,
where `(false, i)` represents `+i` and `(true, i)` represents `-i`, equipped with the
sign-negation involution `(b, i) ↦ (!b, i)`. A *signed bijection* is a permutation
`σ : Equiv.Perm (Bool × Fin n)` that commutes with sign negation:
`σ (!b, i) = (!(σ (b, i)).1, (σ (b, i)).2)`.

This module formalizes the group structure on `SignedBijection n`, its canonical injective
homomorphism into `Equiv.Perm (Bool × Fin n)`, the explicit group isomorphism
`SignedPerm n ≃* SignedBijection n` identifying the wreath-product hyperoctahedral group
$B_n \cong C_2 \wr S_n$ (`PaperLib.Combinatorics.SignedPermutation.Basic`) with the group of
sign-commuting bijections on `[\pm n]`, the cardinality formula `2 ^ n * n!`, the canonical
embeddings of `Equiv.Perm (Fin n)` into `SignedPerm n` and `SignedBijection n`, and non-triviality
and non-commutativity witnesses for `n = 2`. All results are proved under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`).

## Main definitions

- `SignedPerm.SignedIdx`, `SignedPerm.SignedIdx.neg`, `SignedPerm.SignedIdx.sign`: signed index
  set `Bool × Fin n`, sign-negation involution, and ring-valued sign factor `±1`.
- `SignedBijection`, `SignedBijection.instGroup`, `SignedBijection.instDecidableEq`,
  `SignedBijection.instFintype`, `SignedBijection.instInhabited`, `SignedBijection.toPermHom`:
  group of sign-commuting permutations of `Bool × Fin n` and its forgetful embedding into
  `Equiv.Perm (Bool × Fin n)`.
- `SignedPerm.toSignedEquiv`, `SignedPerm.toSignedEquivHom`, `SignedPerm.equivSignedBijection`:
  faithful permutation action of `SignedPerm n` on `Bool × Fin n` and the group isomorphism
  `SignedPerm n ≃* SignedBijection n`.
- `SignedPerm.ofPerm`, `SignedBijection.ofPerm`: canonical embeddings of `Equiv.Perm (Fin n)`
  into `SignedPerm n` and `SignedBijection n`.

## Main results

- `SignedPerm.signedIdx_neg_neg`, `SignedPerm.signedIdx_sign_neg`: involution and sign-negation
  identities on signed indices.
- `SignedBijection.toPermHom_injective`, `SignedBijection.map_true`,
  `SignedBijection.symm_map_neg`, `SignedBijection.card_eq`: injectivity of the forgetful
  embedding, negation identities, and cardinality `2 ^ n * n!`.
- `SignedPerm.toSignedEquiv_neg`, `SignedPerm.toSignedEquiv_injective`,
  `SignedPerm.toSignedEquivHom_injective`: sign commutation and faithfulness of the permutation
  representation.
- `SignedPerm.ofPerm_injective`, `SignedPerm.permHom_ofPerm`, `SignedBijection.ofPerm_injective`:
  injectivity and splitting of the symmetric-group embeddings.
- `SignedBijection.exists_nonTrivial_finTwo`, `SignedBijection.exists_not_commute_finTwo`:
  non-triviality and non-commutativity witnesses for `n = 2`.

## References

- Anders Björner and Francesco Brenti, *Combinatorics of Coxeter Groups*, Graduate Texts in
  Mathematics, vol. 231, Springer, New York, 2005, doi:10.1007/3-540-27596-7.
- James E. Humphreys, *Reflection Groups and Coxeter Groups*, Cambridge Studies in Advanced
  Mathematics, vol. 29, Cambridge University Press, 1990, doi:10.1017/CBO9780511623646.
* Christopher Hojny, *Detecting and Handling Reflection Symmetries in Mixed-Integer (Nonlinear)
  Programming*, arXiv:2405.08379 (2024) (source licensed under CC BY 4.0).

## Tags

hyperoctahedral group, signed permutation, signed bijection, Coxeter group
-/

public section

namespace SignedPerm

section SignedIndices

variable {n : ℕ}

/-- Signed index set `[\pm n]`, modeled as `Bool × Fin n` where `(false, i)` encodes `+i` and
`(true, i)` encodes `-i`. -/
abbrev SignedIdx (n : ℕ) := Bool × Fin n

/-- Sign-negation involution on `SignedIdx n`, exchanging `(false, i)` and `(true, i)`. -/
@[expose]
def SignedIdx.neg (p : SignedIdx n) : SignedIdx n := (!p.1, p.2)

/-- Ring-valued sign factor `±1` associated with a signed index (`1` for `false`, `-1` for
`true`). -/
@[expose]
def SignedIdx.sign {R : Type*} [Ring R] (p : SignedIdx n) : R := if p.1 then -1 else 1

lemma signedIdx_neg_def (p : SignedIdx n) : SignedIdx.neg p = (!p.1, p.2) := rfl

lemma signedIdx_sign_def {R : Type*} [Ring R] (p : SignedIdx n) :
    SignedIdx.sign (R := R) p = if p.1 then -1 else 1 := rfl

@[simp, grind =]
lemma signedIdx_neg_fst (p : SignedIdx n) : (SignedIdx.neg p).1 = !p.1 := rfl

@[simp, grind =]
lemma signedIdx_neg_snd (p : SignedIdx n) : (SignedIdx.neg p).2 = p.2 := rfl

/-- Sign negation `SignedIdx.neg` is an involution. -/
@[simp, grind =]
lemma signedIdx_neg_neg (p : SignedIdx n) : SignedIdx.neg (SignedIdx.neg p) = p := by
  ext <;> simp

@[simp, grind =]
lemma signedIdx_sign_false {R : Type*} [Ring R] (i : Fin n) :
    SignedIdx.sign (R := R) (false, i) = 1 := rfl

@[simp, grind =]
lemma signedIdx_sign_true {R : Type*} [Ring R] (i : Fin n) :
    SignedIdx.sign (R := R) (true, i) = -1 := rfl

/-- Negating a signed index negates its ring-valued sign factor `SignedIdx.sign`. -/
@[simp, grind =]
lemma signedIdx_sign_neg {R : Type*} [Ring R] (p : SignedIdx n) :
    SignedIdx.sign (R := R) (SignedIdx.neg p) = -SignedIdx.sign (R := R) p := by
  rcases p with ⟨b, i⟩
  cases b <;> simp [SignedIdx.sign, SignedIdx.neg]

end SignedIndices

end SignedPerm

/-- A sign-commuting permutation of `Bool × Fin n` (`[\pm n]`), modeling an element of the
hyperoctahedral group as a bijection commuting with flipping the sign bit `(b, i) ↦ (!b, i)`. -/
@[ext]
structure SignedBijection (n : ℕ) where
  /-- Underlying permutation of `Bool × Fin n`. -/
  toPerm : Equiv.Perm (Bool × Fin n)
  /-- Commutation with sign-bit negation `(!p.1, p.2)`. -/
  map_neg : ∀ p : Bool × Fin n, toPerm (!p.1, p.2) = (!(toPerm p).1, (toPerm p).2)

namespace SignedBijection

section GroupStructure

variable {n : ℕ}

/-- Group structure on sign-commuting permutations of `Bool × Fin n`. -/
instance instGroup (n : ℕ) : Group (SignedBijection n) where
  one := ⟨1, fun _ ↦ rfl⟩
  mul a b := ⟨a.toPerm * b.toPerm, fun p ↦ by
    simp only [Equiv.Perm.mul_apply, b.map_neg p, a.map_neg (b.toPerm p)]⟩
  inv a := ⟨a.toPerm⁻¹, fun p ↦ by
    apply a.toPerm.injective
    have h := a.map_neg (a.toPerm⁻¹ p)
    simp only [Equiv.Perm.coe_inv] at h ⊢
    rw [Equiv.apply_symm_apply, h, Equiv.apply_symm_apply]⟩
  mul_assoc a b c := SignedBijection.ext (mul_assoc a.toPerm b.toPerm c.toPerm)
  one_mul a := SignedBijection.ext (one_mul a.toPerm)
  mul_one a := SignedBijection.ext (mul_one a.toPerm)
  inv_mul_cancel a := SignedBijection.ext (inv_mul_cancel a.toPerm)

/-- Default element of `SignedBijection n` is the identity `1`. -/
instance instInhabited (n : ℕ) : Inhabited (SignedBijection n) := ⟨1⟩

/-- Decidable equality on `SignedBijection n` induced by `Equiv.Perm (Bool × Fin n)`. -/
instance instDecidableEq (n : ℕ) : DecidableEq (SignedBijection n) :=
  fun a b ↦ decidable_of_iff (a.toPerm = b.toPerm)
    ⟨fun h ↦ SignedBijection.ext h, fun h ↦ congrArg SignedBijection.toPerm h⟩

lemma toPerm_one_def (n : ℕ) : (1 : SignedBijection n).toPerm = 1 := rfl

lemma toPerm_mul_def (a b : SignedBijection n) : (a * b).toPerm = a.toPerm * b.toPerm := rfl

lemma toPerm_inv_def (a : SignedBijection n) : (a⁻¹).toPerm = a.toPerm⁻¹ := rfl

@[simp, grind =]
lemma toPerm_one (n : ℕ) : (1 : SignedBijection n).toPerm = 1 := rfl

@[simp, grind =]
lemma toPerm_mul (a b : SignedBijection n) : (a * b).toPerm = a.toPerm * b.toPerm := rfl

@[simp, grind =]
lemma toPerm_inv (a : SignedBijection n) : (a⁻¹).toPerm = a.toPerm⁻¹ := rfl

/-- Evaluation of `a.toPerm` on a negative signed index `(true, i)` in terms of `(false, i)`. -/
@[simp, grind =]
theorem map_true (a : SignedBijection n) (i : Fin n) :
    a.toPerm (true, i) = (!(a.toPerm (false, i)).1, (a.toPerm (false, i)).2) :=
  a.map_neg (false, i)

/-- The inverse permutation `a.toPerm.symm` also commutes with sign-bit negation. -/
@[simp, grind =]
theorem symm_map_neg (a : SignedBijection n) (p : Bool × Fin n) :
    a.toPerm.symm (!p.1, p.2) = (!(a.toPerm.symm p).1, (a.toPerm.symm p).2) := by
  simpa using (a⁻¹).map_neg p

/-- Canonical group homomorphism forgetting the sign-commutation proof and embedding
`SignedBijection n` into `Equiv.Perm (Bool × Fin n)`. -/
@[expose]
def toPermHom (n : ℕ) : SignedBijection n →* Equiv.Perm (Bool × Fin n) where
  toFun := SignedBijection.toPerm
  map_one' := rfl
  map_mul' _ _ := rfl

lemma toPermHom_def (n : ℕ) (a : SignedBijection n) : toPermHom n a = a.toPerm := rfl

@[simp, grind =]
lemma toPermHom_apply (a : SignedBijection n) : toPermHom n a = a.toPerm := rfl

/-- The canonical homomorphism `SignedBijection.toPermHom n` is injective. -/
theorem toPermHom_injective (n : ℕ) : Function.Injective (toPermHom n) :=
  fun _ _ h ↦ SignedBijection.ext h

end GroupStructure

end SignedBijection

namespace SignedPerm

section HyperoctahedralEquiv

variable {n : ℕ}

/-- Action of a signed permutation `γ : SignedPerm n` as a permutation of `Bool × Fin n`, where
`false` denotes `+i` and `true` denotes `-i`. -/
@[expose]
def toSignedEquiv (γ : SignedPerm n) : Equiv.Perm (Bool × Fin n) where
  toFun p := (xor (γ.sign p.2) p.1, γ.perm p.2)
  invFun p := (xor (γ.sign (γ.perm⁻¹ p.2)) p.1, γ.perm⁻¹ p.2)
  left_inv p := by
    ext <;> simp
  right_inv p := by
    ext <;> simp

lemma toSignedEquiv_def (γ : SignedPerm n) (p : Bool × Fin n) :
    toSignedEquiv γ p = (xor (γ.sign p.2) p.1, γ.perm p.2) := rfl

@[simp, grind =]
lemma toSignedEquiv_apply (γ : SignedPerm n) (p : Bool × Fin n) :
    toSignedEquiv γ p = (xor (γ.sign p.2) p.1, γ.perm p.2) := rfl

@[simp, grind =]
lemma toSignedEquiv_symm_apply (γ : SignedPerm n) (p : Bool × Fin n) :
    (toSignedEquiv γ).symm p = (xor (γ.sign (γ.perm⁻¹ p.2)) p.1, γ.perm⁻¹ p.2) := rfl

/-- The identity signed permutation induces the identity permutation on `Bool × Fin n`. -/
@[simp, grind =]
theorem toSignedEquiv_one (n : ℕ) : toSignedEquiv (1 : SignedPerm n) = 1 := by
  ext p <;> simp

/-- `toSignedEquiv` preserves group multiplication. -/
@[simp, grind =]
theorem toSignedEquiv_mul (γ₁ γ₂ : SignedPerm n) :
    toSignedEquiv (γ₁ * γ₂) = toSignedEquiv γ₁ * toSignedEquiv γ₂ := by
  ext p <;> simp

/-- `toSignedEquiv` preserves group inversion. -/
@[simp, grind =]
theorem toSignedEquiv_inv (γ : SignedPerm n) :
    toSignedEquiv γ⁻¹ = (toSignedEquiv γ)⁻¹ := by
  ext p <;> simp

/-- `toSignedEquiv γ` commutes with sign negation `(!p.1, p.2)` on `Bool × Fin n`. -/
theorem toSignedEquiv_neg (γ : SignedPerm n) (p : Bool × Fin n) :
    toSignedEquiv γ (!p.1, p.2) = (!(toSignedEquiv γ p).1, (toSignedEquiv γ p).2) := by
  simp only [toSignedEquiv_apply, Bool.xor_not]

/-- Permutation representation `SignedPerm n →* Equiv.Perm (Bool × Fin n)` of the hyperoctahedral
group on signed indices `[\pm n]`. -/
@[expose]
def toSignedEquivHom (n : ℕ) : SignedPerm n →* Equiv.Perm (Bool × Fin n) where
  toFun := toSignedEquiv
  map_one' := toSignedEquiv_one n
  map_mul' := toSignedEquiv_mul

lemma toSignedEquivHom_def (n : ℕ) (γ : SignedPerm n) :
    toSignedEquivHom n γ = toSignedEquiv γ := rfl

@[simp, grind =]
lemma toSignedEquivHom_apply (γ : SignedPerm n) :
    toSignedEquivHom n γ = toSignedEquiv γ := rfl

private lemma snd_toPerm_eq (e : SignedBijection n) (b : Bool) (i : Fin n) :
    (e.toPerm (b, i)).2 = (e.toPerm (false, i)).2 := by
  cases b <;> simp

private lemma snd_toPerm_symm_eq (e : SignedBijection n) (b : Bool) (j : Fin n) :
    (e.toPerm.symm (b, j)).2 = (e.toPerm.symm (false, j)).2 := by
  cases b
  · rfl
  · simpa using congrArg Prod.snd (e.symm_map_neg (false, j))

/-- Group isomorphism between `SignedPerm n` and the group `SignedBijection n` of sign-commuting
bijections on `Bool × Fin n`. -/
@[expose]
def equivSignedBijection : SignedPerm n ≃* SignedBijection n where
  toFun γ := ⟨toSignedEquiv γ, toSignedEquiv_neg γ⟩
  invFun e :=
    { perm :=
        { toFun := fun i ↦ (e.toPerm (false, i)).2
          invFun := fun j ↦ (e.toPerm.symm (false, j)).2
          left_inv := fun i ↦ by
            change (e.toPerm.symm (false, (e.toPerm (false, i)).2)).2 = i
            rw [← snd_toPerm_symm_eq e (e.toPerm (false, i)).1, Prod.mk.eta,
              e.toPerm.symm_apply_apply]
          right_inv := fun j ↦ by
            change (e.toPerm (false, (e.toPerm.symm (false, j)).2)).2 = j
            rw [← snd_toPerm_eq e (e.toPerm.symm (false, j)).1, Prod.mk.eta,
              e.toPerm.apply_symm_apply] }
      sign := fun i ↦ (e.toPerm (false, i)).1 }
  left_inv γ := by
    ext i <;> simp
  right_inv e := by
    refine SignedBijection.ext (Equiv.Perm.ext fun ⟨b, i⟩ ↦ ?_)
    cases b <;> simp
  map_mul' _ _ := SignedBijection.ext (by simp)

lemma equivSignedBijection_def (γ : SignedPerm n) :
    equivSignedBijection γ = ⟨toSignedEquiv γ, toSignedEquiv_neg γ⟩ := rfl

@[simp, grind =]
lemma equivSignedBijection_apply_toPerm (γ : SignedPerm n) :
    (equivSignedBijection γ).toPerm = toSignedEquiv γ := rfl

@[simp, grind =]
lemma equivSignedBijection_symm_perm (e : SignedBijection n) (i : Fin n) :
    (equivSignedBijection.symm e).perm i = (e.toPerm (false, i)).2 := rfl

@[simp, grind =]
lemma equivSignedBijection_symm_sign (e : SignedBijection n) (i : Fin n) :
    (equivSignedBijection.symm e).sign i = (e.toPerm (false, i)).1 := rfl

/-- `toSignedEquiv` is injective on `SignedPerm n`. -/
theorem toSignedEquiv_injective (n : ℕ) :
    Function.Injective (toSignedEquiv : SignedPerm n → Equiv.Perm (Bool × Fin n)) :=
  fun _ _ h ↦ equivSignedBijection.injective (SignedBijection.ext h)

/-- The permutation representation `SignedPerm.toSignedEquivHom n` is faithful (injective). -/
theorem toSignedEquivHom_injective (n : ℕ) : Function.Injective (toSignedEquivHom n) :=
  toSignedEquiv_injective n

/-- Canonical embedding of ordinary permutations `Equiv.Perm (Fin n)` into `SignedPerm n` with
all signs set to `false` (positive). -/
@[expose]
def ofPerm : Equiv.Perm (Fin n) →* SignedPerm n where
  toFun π := ⟨π, fun _ ↦ false⟩
  map_one' := rfl
  map_mul' _ _ := rfl

lemma ofPerm_def (π : Equiv.Perm (Fin n)) :
    (ofPerm π : SignedPerm n) = ⟨π, fun _ ↦ false⟩ := rfl

@[simp, grind =]
lemma ofPerm_perm (π : Equiv.Perm (Fin n)) : (ofPerm π).perm = π := rfl

@[simp, grind =]
lemma ofPerm_sign (π : Equiv.Perm (Fin n)) (i : Fin n) : (ofPerm π).sign i = false := rfl

/-- The canonical embedding `SignedPerm.ofPerm` is injective. -/
theorem ofPerm_injective (n : ℕ) :
    Function.Injective (ofPerm : Equiv.Perm (Fin n) →* SignedPerm n) :=
  fun _ _ h ↦ congrArg SignedPerm.perm h

/-- Applying `SignedPerm.permHom n` after `SignedPerm.ofPerm` recovers the original permutation. -/
theorem permHom_ofPerm (π : Equiv.Perm (Fin n)) : permHom n (ofPerm π) = π := rfl

end HyperoctahedralEquiv

end SignedPerm

namespace SignedBijection

section CardinalityAndEmbeddings

/-- Finite type structure on `SignedBijection n` transported from `SignedPerm n` via
`SignedPerm.equivSignedBijection`. -/
instance instFintype (n : ℕ) : Fintype (SignedBijection n) :=
  Fintype.ofEquiv (SignedPerm n) SignedPerm.equivSignedBijection.toEquiv

/-- The cardinality of the sign-commuting bijection group `SignedBijection n` is `2 ^ n * n!`. -/
@[simp]
theorem card_eq (n : ℕ) : Fintype.card (SignedBijection n) = 2 ^ n * n.factorial := by
  rw [Fintype.card_congr SignedPerm.equivSignedBijection.symm.toEquiv, SignedPerm.card_eq]

/-- Canonical embedding of ordinary permutations `Equiv.Perm (Fin n)` into `SignedBijection n`
acting diagonally on both sign components `(b, i) ↦ (b, π i)`. -/
@[expose]
def ofPerm (n : ℕ) : Equiv.Perm (Fin n) →* SignedBijection n :=
  SignedPerm.equivSignedBijection.toMonoidHom.comp SignedPerm.ofPerm

lemma ofPerm_def (n : ℕ) (π : Equiv.Perm (Fin n)) :
    ofPerm n π = SignedPerm.equivSignedBijection (SignedPerm.ofPerm π) := rfl

@[simp, grind =]
lemma ofPerm_toPerm (n : ℕ) (π : Equiv.Perm (Fin n)) (p : Bool × Fin n) :
    (ofPerm n π).toPerm p = (p.1, π p.2) := by
  simp [ofPerm_def]

/-- The canonical embedding `SignedBijection.ofPerm n` is injective. -/
theorem ofPerm_injective (n : ℕ) : Function.Injective (ofPerm n) :=
  SignedPerm.equivSignedBijection.injective.comp (SignedPerm.ofPerm_injective n)

/-- Non-vacuity witness on `SignedBijection 2`: there exists a non-identity sign-commuting
bijection on `Bool × Fin 2`. -/
theorem exists_nonTrivial_finTwo : ∃ a : SignedBijection 2, a ≠ 1 := by
  refine ⟨ofPerm 2 (Equiv.swap 0 1), fun h ↦ ?_⟩
  have h0 := congrArg (fun g : SignedBijection 2 ↦ (g.toPerm (false, 0)).2) h
  simp at h0

/-- Non-tautology witness on `SignedBijection 2`: `SignedBijection 2` is non-abelian. -/
theorem exists_not_commute_finTwo : ∃ a b : SignedBijection 2, a * b ≠ b * a := by
  let a : SignedBijection 2 := ofPerm 2 (Equiv.swap 0 1)
  let b : SignedBijection 2 := SignedPerm.equivSignedBijection ⟨1, fun k ↦ k == 0⟩
  refine ⟨a, b, fun h ↦ ?_⟩
  have h0 := congrArg (fun g : SignedBijection 2 ↦ (g.toPerm (false, 0)).1) h
  simp [a, b] at h0

end CardinalityAndEmbeddings

end SignedBijection
