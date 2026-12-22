module

public import PaperLib.Algebra.Group.Pointwise.PowerMonoid.Basic
public import Mathlib.Algebra.Group.PNatPowAssoc

import Mathlib.SetTheory.Cardinal.Finite

/-!
# Monoid Structure, Functorial Augmentation, and Inner Automorphisms on Power Semigroups

This module endows `PowerSemigroup` and `AddPowerSemigroup` with identity, monoid, commutative
monoid, and positive-integer power structures, defines functorial pushforwards
`PowerSemigroup.map` / `PowerSemigroup.congr`, constructs the canonical augmentation embeddings
`PowerSemigroup.mulAutHom` and `AddPowerSemigroup.addAutHom`, defines inner automorphisms and
canonical isomorphism predicates, and states Tringali--Wen Conjectures A and B together with
their conditional consequences.

## Main declarations

- `PowerSemigroup.instOne`, `PowerSemigroup.coe_one`, `PowerSemigroup.mem_one_iff`,
  `PowerSemigroup.singleton_one`, `PowerSemigroup.instMulOneClass`, `PowerSemigroup.instMonoid`,
  `PowerSemigroup.instCommMonoid`, `PowerSemigroup.coe_pow`, `PowerSemigroup.instPowPNat`,
  `PowerSemigroup.ppow_one`, `PowerSemigroup.ppow_succ`, `PowerSemigroup.ppow_add`,
  `PowerSemigroup.ppow_two_mul`, `PowerSemigroup.instPNatPowAssoc` (and `@[to_additive]`
  counterparts).
- `PowerSemigroup.map`, `PowerSemigroup.congr`, `PowerSemigroup.mulAutHom`,
  `PowerSemigroup.mulAutHom_injective`, `PowerSemigroup.IsInnerAut`,
  `ReducedPowerMonoid.IsInnerAut` (and `@[to_additive]` counterparts).
- `PowerSemigroup.IsCanonicallyIsomorphicAut`, `ReducedPowerMonoid.IsCanonicallyIsomorphicAut`,
  `PowerSemigroup.mulAutEquiv`, `ReducedPowerMonoid.mulAutEquiv` (and `@[to_additive]`
  counterparts).
- `AddPowerSemigroup.ConjectureA`, `AddPowerSemigroup.natCard_addAut_int_eq_two_of_conjectureA`,
  `AddPowerSemigroup.natCard_reducedAddAut_int_eq_two_of_conjectureA`,
  `PowerSemigroup.ConjectureB`, `AddPowerSemigroup.ConjectureB`,
  `PowerSemigroup.restrictReducedMulEquivOfConjectureB`,
  `AddPowerSemigroup.restrictReducedAddEquivOfConjectureB`.

## References

* Salvatore Tringali, Kerou Wen, *On the automorphisms of the power semigroups of a numerical
  semigroup*, arXiv:2604.26901 (2026) (source licensed under CC BY 4.0).
-/

@[expose] public section

section PowerSemigroupMonoidAndAugmentation

open scoped Pointwise

namespace PowerSemigroup

/-- The identity element $\{1\} \in \mathcal{P}(S)$. -/
@[to_additive /-- The zero element $\{0\} \in \mathcal{P}(S)$. -/]
instance instOne {S : Type*} [One S] : One (PowerSemigroup S) :=
  ⟨⟨{1}, Set.singleton_nonempty 1⟩⟩

/-- The underlying set of `1 : PowerSemigroup S` is `{1}`. -/
@[to_additive (attr := simp, grind =)
/-- The underlying set of `0 : AddPowerSemigroup S` is `{0}`. -/]
lemma coe_one {S : Type*} [One S] : ((1 : PowerSemigroup S) : Set S) = {1} := rfl

/-- Membership in `1 : PowerSemigroup S` holds if and only if the element equals `1`. -/
@[to_additive (attr := simp, grind =)
/-- Membership in `0 : AddPowerSemigroup S` holds if and only if the element equals `0`. -/]
lemma mem_one_iff {S : Type*} [One S] {x : S} : x ∈ (1 : PowerSemigroup S) ↔ x = 1 :=
  Set.mem_singleton_iff

/-- The singleton $\{1\}$ in `PowerSemigroup S` equals `1`. -/
@[to_additive (attr := simp, grind =)
/-- The singleton $\{0\}$ in `AddPowerSemigroup S` equals `0`. -/]
lemma singleton_one {S : Type*} [One S] : singleton (1 : S) = 1 := rfl

/-- `PowerSemigroup` is a `MulOneClass` when $S$ is a `MulOneClass`. -/
@[to_additive /-- `AddPowerSemigroup` is an `AddZeroClass` when $S$ is an `AddZeroClass`. -/]
instance instMulOneClass {S : Type*} [MulOneClass S] : MulOneClass (PowerSemigroup S) where
  one_mul X := SetLike.coe_injective (by rw [coe_mul, coe_one, Set.singleton_one, one_mul])
  mul_one X := SetLike.coe_injective (by rw [coe_mul, coe_one, Set.singleton_one, mul_one])

/-- `PowerSemigroup` is a monoid when $S$ is a monoid. -/
@[to_additive /-- `AddPowerSemigroup` is an additive monoid when $S$ is one. -/]
instance instMonoid {S : Type*} [Monoid S] : Monoid (PowerSemigroup S) where
  mul_assoc X Y Z := SetLike.coe_injective (mul_assoc (X : Set S) Y Z)
  one_mul := one_mul
  mul_one := mul_one

/-- `PowerSemigroup` is a commutative monoid when $S$ is a commutative monoid. -/
@[to_additive /-- `AddPowerSemigroup` is a commutative additive monoid when $S$ is one. -/]
instance instCommMonoid {S : Type*} [CommMonoid S] : CommMonoid (PowerSemigroup S) where
  mul_comm X Y := SetLike.coe_injective (mul_comm (X : Set S) Y)

/-- For a monoid $S$, $n \in \mathbb{N}$, and $X \in \mathcal{P}(S)$, the underlying set of
$X^n$ in `PowerSemigroup` coincides with the $n$-fold pointwise power of $X$. -/
@[to_additive (attr := simp, grind =)
/-- For an additive monoid $S$, $n \in \mathbb{N}$, and $X \in \mathcal{P}(S)$, the underlying set
of $n \cdot X$ in `AddPowerSemigroup` coincides with the $n$-fold pointwise sum of $X$. -/]
lemma coe_pow {S : Type*} [Monoid S] (X : PowerSemigroup S) (n : ℕ) :
    ((X ^ n : PowerSemigroup S) : Set S) = (X : Set S) ^ n := by
  induction n with
  | zero => rw [pow_zero, pow_zero, coe_one, Set.singleton_one]
  | succ n ih => rw [pow_succ, pow_succ, coe_mul, ih]

@[to_additive]
private def semigroupPow {S : Type*} [Semigroup S] (x : S) (n : ℕ+) : S :=
  Nat.rec x (fun _ acc ↦ acc * x) n.natPred

@[to_additive]
private lemma semigroupPow_one {S : Type*} [Semigroup S] (x : S) : semigroupPow x 1 = x := rfl

@[to_additive]
private lemma semigroupPow_succ {S : Type*} [Semigroup S] (x : S) (n : ℕ+) :
    semigroupPow x (n + 1) = semigroupPow x n * x := by
  change Nat.rec x (fun _ acc ↦ acc * x) (n + 1).natPred =
    Nat.rec x (fun _ acc ↦ acc * x) n.natPred * x
  have hpred : (n + 1).natPred = n.natPred + 1 := by
    change (n : ℕ) + 1 - 1 = (n : ℕ) - 1 + 1
    have hn_pos : 0 < (n : ℕ) := n.property
    omega
  rw [hpred]

/-- Positive integer power $X^n$ ($n \in \mathbb{N}_+$) in `PowerSemigroup S` when $S$ is a
semigroup. -/
@[to_additive
/-- Positive integer multiple $n \cdot X$ ($n \in \mathbb{N}_+$) in `AddPowerSemigroup S` when $S$
is an additive semigroup. -/]
instance instPowPNat {S : Type*} [Semigroup S] : Pow (PowerSemigroup S) ℕ+ where
  pow X n := Nat.rec X (fun _ acc ↦ acc * X) n.natPred

/-- First positive power `X ^ (1 : ℕ+)` in `PowerSemigroup S` equals `X`. -/
@[to_additive (attr := simp)
/-- First positive multiple `(1 : ℕ+) • X` in `AddPowerSemigroup S` equals `X`. -/]
lemma ppow_one {S : Type*} [Semigroup S] (X : PowerSemigroup S) : X ^ (1 : ℕ+) = X := rfl

/-- Successor positive power `X ^ (n + 1)` in `PowerSemigroup S` unfolds as `X ^ n * X`. -/
@[to_additive
/-- Successor positive multiple `(n + 1) • X` in `AddPowerSemigroup S` unfolds as `n • X + X`. -/]
lemma ppow_succ {S : Type*} [Semigroup S] (X : PowerSemigroup S) (n : ℕ+) :
    X ^ (n + 1) = X ^ n * X :=
  semigroupPow_succ X n

/-- Positive integer powers in `PowerSemigroup S` satisfy `X ^ (m + n) = X ^ m * X ^ n`. -/
@[to_additive
/-- Positive integer multiples in `AddPowerSemigroup S` satisfy `(m + n) • X = m • X + n • X`. -/]
lemma ppow_add {S : Type*} [Semigroup S] (X : PowerSemigroup S) (m n : ℕ+) :
    X ^ (m + n) = X ^ m * X ^ n := by
  induction n using PNat.recOn with
  | one => rw [ppow_succ, ppow_one]
  | succ n ih => rw [← add_assoc, ppow_succ, ih, ppow_succ, mul_assoc]

/-- Doubling the exponent of a positive integer power in `PowerSemigroup S`:
`X ^ (2 * n) = X ^ n * X ^ n`. -/
@[to_additive
/-- Doubling the multiplier of a positive integer multiple in `AddPowerSemigroup S`:
`(2 * n) • X = n • X + n • X`. -/]
lemma ppow_two_mul {S : Type*} [Semigroup S] (X : PowerSemigroup S) (n : ℕ+) :
    X ^ (2 * n) = X ^ n * X ^ n := by
  have h2n : 2 * n = n + n := PNat.eq (by simp [two_mul])
  rw [h2n, ppow_add]

instance instPNatPowAssoc {S : Type*} [Semigroup S] : PNatPowAssoc (PowerSemigroup S) where
  ppow_add k n X := ppow_add X k n
  ppow_one := ppow_one

/-- Pushforward semigroup homomorphism
$\mathcal{P}(\varphi) : \mathcal{P}(S) \to_n^* \mathcal{P}(T)$
along a semigroup homomorphism $\varphi : S \to_n^* T$. -/
@[to_additive
/-- Pushforward additive semigroup homomorphism
$\mathcal{P}(\varphi) : \mathcal{P}(S) \to_n^+ \mathcal{P}(T)$ along an additive semigroup
homomorphism $\varphi : S \to_n^+ T$. -/]
def map {S T : Type*} [Mul S] [Mul T] (φ : S →ₙ* T) :
    PowerSemigroup S →ₙ* PowerSemigroup T where
  toFun X := ⟨φ '' (X : Set S), X.coe_nonempty.image φ⟩
  map_mul' _ _ := Subtype.ext (Set.image_mul φ)

/-- Definitional unfolding of `PowerSemigroup.map`. -/
@[to_additive /-- Definitional unfolding of `AddPowerSemigroup.map`. -/]
lemma map_def {S T : Type*} [Mul S] [Mul T] (φ : S →ₙ* T) (X : PowerSemigroup S) :
    map φ X = ⟨φ '' (X : Set S), X.coe_nonempty.image φ⟩ := rfl

/-- The underlying set of `PowerSemigroup.map φ X` is the image `φ '' X`. -/
@[to_additive (attr := simp, grind =)
/-- The underlying set of `AddPowerSemigroup.map φ X` is the image `φ '' X`. -/]
lemma coe_map {S T : Type*} [Mul S] [Mul T] (φ : S →ₙ* T) (X : PowerSemigroup S) :
    (map φ X : Set T) = φ '' (X : Set S) := rfl

/-- Membership in `PowerSemigroup.map φ X` holds if and only if the element is the image of some
member of `X`. -/
@[to_additive (attr := simp, grind =)
/-- Membership in `AddPowerSemigroup.map φ X` holds if and only if the element is the image of some
member of `X`. -/]
lemma mem_map {S T : Type*} [Mul S] [Mul T] {φ : S →ₙ* T} {X : PowerSemigroup S} {y : T} :
    y ∈ map φ X ↔ ∃ x ∈ X, φ x = y :=
  Set.mem_image φ X y

/-- Pushing forward along the identity semigroup homomorphism yields the identity homomorphism on
$\mathcal{P}(S)$. -/
@[to_additive (attr := simp, grind =)
/-- Pushing forward along the identity additive semigroup homomorphism yields the identity additive
homomorphism on $\mathcal{P}(S)$. -/]
lemma map_id {S : Type*} [Mul S] : map (MulHom.id S) = MulHom.id (PowerSemigroup S) :=
  MulHom.ext fun _ ↦ SetLike.coe_injective (Set.image_id _)

/-- Pushforward on `PowerSemigroup` preserves composition of semigroup homomorphisms. -/
@[to_additive (attr := simp, grind =)
/-- Pushforward on `AddPowerSemigroup` preserves composition of additive semigroup
homomorphisms. -/]
lemma map_comp {S T U : Type*} [Mul S] [Mul T] [Mul U] (ψ : T →ₙ* U) (φ : S →ₙ* T) :
    map (ψ.comp φ) = (map ψ).comp (map φ) :=
  MulHom.ext fun _ ↦ SetLike.coe_injective (Set.image_image ψ φ _).symm

/-- Pushing forward a singleton $\{a\}$ along $\varphi : S \to_n^* T$ yields $\{\varphi(a)\}$. -/
@[to_additive (attr := simp, grind =)
/-- Pushing forward a singleton $\{a\}$ along $\varphi : S \to_n^+ T$ yields $\{\varphi(a)\}$. -/]
lemma map_singleton {S T : Type*} [Mul S] [Mul T] (φ : S →ₙ* T) (a : S) :
    map φ (singleton a) = singleton (φ a) :=
  SetLike.coe_injective Set.image_singleton

/-- Functorial isomorphism $F_e : \mathcal{P}(S) \simeq^* \mathcal{P}(T)$ induced by a
multiplicative isomorphism $e : S \simeq^* T$. -/
@[to_additive
/-- Functorial additive isomorphism $F_e : \mathcal{P}(S) \simeq^+ \mathcal{P}(T)$ induced by an
additive isomorphism $e : S \simeq^+ T$. -/]
def congr {S T : Type*} [Mul S] [Mul T] (e : S ≃* T) :
    PowerSemigroup S ≃* PowerSemigroup T where
  toFun := map e.toMulHom
  invFun := map e.symm.toMulHom
  left_inv X := Subtype.ext (e.toEquiv.symm_image_image X)
  right_inv Y := Subtype.ext (e.toEquiv.image_symm_image Y)
  map_mul' := map_mul (map e.toMulHom)

/-- Definitional unfolding of `PowerSemigroup.congr`. -/
@[to_additive /-- Definitional unfolding of `AddPowerSemigroup.congr`. -/]
lemma congr_def {S T : Type*} [Mul S] [Mul T] (e : S ≃* T) (X : PowerSemigroup S) :
    congr e X = map e.toMulHom X := rfl

/-- The underlying set of `PowerSemigroup.congr e X` is the image `e '' X`. -/
@[to_additive (attr := simp, grind =)
/-- The underlying set of `AddPowerSemigroup.congr e X` is the image `e '' X`. -/]
lemma coe_congr {S T : Type*} [Mul S] [Mul T] (e : S ≃* T) (X : PowerSemigroup S) :
    (congr e X : Set T) = e '' (X : Set S) := rfl

/-- Augmentation of the identity isomorphism on $S$ is the identity isomorphism on
$\mathcal{P}(S)$. -/
@[to_additive (attr := simp, grind =)
/-- Augmentation of the identity additive isomorphism on $S$ is the identity additive isomorphism
on $\mathcal{P}(S)$. -/]
lemma congr_refl {S : Type*} [Mul S] :
    congr (MulEquiv.refl S) = MulEquiv.refl (PowerSemigroup S) :=
  MulEquiv.ext fun X ↦ by
    change map (MulHom.id S) X = X
    rw [map_id, MulHom.id_apply]

/-- The inverse of the augmentation isomorphism $F_e$ on $\mathcal{P}$ is $F_{e^{-1}}$. -/
@[to_additive (attr := simp, grind =)
/-- The inverse of the augmentation additive isomorphism $F_e$ on $\mathcal{P}$ is
$F_{e^{-1}}$. -/]
lemma congr_symm {S T : Type*} [Mul S] [Mul T] (e : S ≃* T) :
    (congr e).symm = congr e.symm := rfl

/-- Augmentation on `PowerSemigroup` preserves composition of multiplicative equivalences. -/
@[to_additive (attr := simp, grind =)
/-- Augmentation on `AddPowerSemigroup` preserves composition of additive equivalences. -/]
lemma congr_trans {S T U : Type*} [Mul S] [Mul T] [Mul U] (e₁ : S ≃* T) (e₂ : T ≃* U) :
    congr (e₁.trans e₂) = (congr e₁).trans (congr e₂) :=
  MulEquiv.ext fun X ↦ by
    change map (e₂.toMulHom.comp e₁.toMulHom) X = map e₂.toMulHom (map e₁.toMulHom X)
    rw [map_comp, MulHom.comp_apply]

/-- Evaluating the augmentation isomorphism $F_e$ on $\{a\}$ yields $\{e(a)\}$. -/
@[to_additive (attr := simp, grind =)
/-- Evaluating the augmentation additive isomorphism $F_e$ on $\{a\}$ yields $\{e(a)\}$. -/]
lemma congr_singleton {S T : Type*} [Mul S] [Mul T] (e : S ≃* T) (a : S) :
    congr e (singleton a) = singleton (e a) :=
  map_singleton e.toMulHom a

/-- Two isomorphisms $e_1, e_2 : S \simeq^* T$ induce the same isomorphism on large power
semigroups if and only if $e_1 = e_2$. -/
@[to_additive (attr := simp, grind =)
/-- Two additive isomorphisms $e_1, e_2 : S \simeq^+ T$ induce the same additive isomorphism on
large additive power semigroups if and only if $e_1 = e_2$. -/]
lemma congr_inj {S T : Type*} [Mul S] [Mul T] {e₁ e₂ : S ≃* T} :
    congr e₁ = congr e₂ ↔ e₁ = e₂ :=
  ⟨fun h ↦ MulEquiv.ext fun a ↦ singleton_inj.mp (by
    simpa only [congr_singleton] using DFunLike.congr_fun h (singleton a)),
   fun h ↦ h ▸ rfl⟩

/-- The augmentation map `PowerSemigroup.congr` is injective. -/
@[to_additive /-- The augmentation map `AddPowerSemigroup.congr` is injective. -/]
lemma congr_injective {S T : Type*} [Mul S] [Mul T] :
    Function.Injective (congr : (S ≃* T) → PowerSemigroup S ≃* PowerSemigroup T) :=
  fun _ _ ↦ congr_inj.mp

/-- Canonical augmentation group homomorphism $\mathrm{Aut}(S) \to^* \mathrm{Aut}(\mathcal{P}(S))$
mapping each automorphism $e$ to its augmentation via `PowerSemigroup.congr`. -/
@[to_additive
/-- Canonical augmentation additive group homomorphism
$\mathrm{AddAut}(S) \to^+ \mathrm{AddAut}(\mathcal{P}(S))$ mapping each automorphism $e$ to its
augmentation via `AddPowerSemigroup.congr`. -/]
def mulAutHom {S : Type*} [Mul S] : MulAut S →* MulAut (PowerSemigroup S) where
  toFun := congr
  map_one' := congr_refl
  map_mul' e₁ e₂ := congr_trans e₂ e₁

/-- Definitional unfolding of `PowerSemigroup.mulAutHom`. -/
@[to_additive /-- Definitional unfolding of `AddPowerSemigroup.addAutHom`. -/]
lemma mulAutHom_def {S : Type*} [Mul S] (e : MulAut S) : mulAutHom e = congr e := rfl

/-- Applying `PowerSemigroup.mulAutHom e` to `X` evaluates `congr e X`. -/
@[to_additive (attr := simp, grind =)
/-- Applying `AddPowerSemigroup.addAutHom e` to `X` evaluates `congr e X`. -/]
lemma mulAutHom_apply {S : Type*} [Mul S] (e : MulAut S) (X : PowerSemigroup S) :
    mulAutHom e X = congr e X := rfl

/-- The canonical augmentation homomorphism `PowerSemigroup.mulAutHom` is injective. -/
@[to_additive
/-- The canonical augmentation homomorphism `AddPowerSemigroup.addAutHom` is injective. -/]
lemma mulAutHom_injective {S : Type*} [Mul S] :
    Function.Injective (mulAutHom (S := S)) :=
  congr_injective

/-- Two automorphisms have the same image under `PowerSemigroup.mulAutHom` if and only if they are
equal. -/
@[to_additive (attr := simp, grind =)
/-- Two additive automorphisms have the same image under `AddPowerSemigroup.addAutHom` if and only
if they are equal. -/]
lemma mulAutHom_inj {S : Type*} [Mul S] {e₁ e₂ : MulAut S} :
    mulAutHom e₁ = mulAutHom e₂ ↔ e₁ = e₂ :=
  mulAutHom_injective.eq_iff

/-- An automorphism of `PowerSemigroup S` is inner if it lies in the range of
`PowerSemigroup.mulAutHom`. -/
@[to_additive
/-- An additive automorphism of `AddPowerSemigroup S` is inner if it lies in the range of
`AddPowerSemigroup.addAutHom`. -/]
def IsInnerAut {S : Type*} [Mul S] (f : MulAut (PowerSemigroup S)) : Prop :=
  f ∈ Set.range (mulAutHom (S := S))

/-- Characterization of `PowerSemigroup.IsInnerAut`. -/
@[to_additive (attr := simp, grind =) /-- Characterization of `AddPowerSemigroup.IsInnerAut`. -/]
lemma isInnerAut_iff {S : Type*} [Mul S] {f : MulAut (PowerSemigroup S)} :
    IsInnerAut f ↔ f ∈ Set.range (mulAutHom (S := S)) := Iff.rfl

/-- Every automorphism in the image of `PowerSemigroup.mulAutHom` is inner. -/
@[to_additive
/-- Every additive automorphism in the image of `AddPowerSemigroup.addAutHom` is inner. -/]
lemma isInnerAut_mulAutHom {S : Type*} [Mul S] (e : MulAut S) : IsInnerAut (mulAutHom e) :=
  ⟨e, rfl⟩

end PowerSemigroup

namespace ReducedPowerMonoid

/-- An automorphism of `ReducedPowerMonoid M` is inner if it lies in the range of
`ReducedPowerMonoid.mulAutHom`. -/
@[to_additive
/-- An additive automorphism of `ReducedAddPowerMonoid M` is inner if it lies in the range of
`ReducedAddPowerMonoid.addAutHom`. -/]
def IsInnerAut {M : Type*} [MulOneClass M] (f : MulAut (ReducedPowerMonoid M)) : Prop :=
  f ∈ Set.range (mulAutHom (M := M))

/-- Characterization of `ReducedPowerMonoid.IsInnerAut`. -/
@[to_additive (attr := simp, grind =)
/-- Characterization of `ReducedAddPowerMonoid.IsInnerAut`. -/]
lemma isInnerAut_iff {M : Type*} [MulOneClass M] {f : MulAut (ReducedPowerMonoid M)} :
    IsInnerAut f ↔ f ∈ Set.range (mulAutHom (M := M)) := Iff.rfl

/-- Every automorphism in the image of `ReducedPowerMonoid.mulAutHom` is inner. -/
@[to_additive
/-- Every additive automorphism in the image of `ReducedAddPowerMonoid.addAutHom` is inner. -/]
lemma isInnerAut_mulAutHom {M : Type*} [MulOneClass M] (e : MulAut M) :
    IsInnerAut (mulAutHom e) :=
  ⟨e, rfl⟩

end ReducedPowerMonoid

end PowerSemigroupMonoidAndAugmentation

section CanonicalAutomorphismsAndConjectures

namespace PowerSemigroup

/-- $\mathrm{Aut}(\mathcal{P}(S))$ is canonically isomorphic to $\mathrm{Aut}(S)$ when the
canonical augmentation homomorphism `PowerSemigroup.mulAutHom` is surjective (equivalently, every
automorphism of $\mathcal{P}(S)$ is inner). -/
@[to_additive
/-- $\mathrm{AddAut}(\mathcal{P}(S))$ is canonically isomorphic to $\mathrm{AddAut}(S)$ when the
canonical augmentation homomorphism `AddPowerSemigroup.addAutHom` is surjective (equivalently,
every additive automorphism of $\mathcal{P}(S)$ is inner). -/]
def IsCanonicallyIsomorphicAut (S : Type*) [Mul S] : Prop :=
  Function.Surjective (mulAutHom (S := S))

/-- Unfolding of `PowerSemigroup.IsCanonicallyIsomorphicAut`. -/
@[to_additive /-- Unfolding of `AddPowerSemigroup.IsCanonicallyIsomorphicAut`. -/]
lemma isCanonicallyIsomorphicAut_def (S : Type*) [Mul S] :
    IsCanonicallyIsomorphicAut S ↔ Function.Surjective (mulAutHom (S := S)) := Iff.rfl

/-- `IsCanonicallyIsomorphicAut S` holds if and only if every automorphism of `PowerSemigroup S` is
inner. -/
@[to_additive
/-- `IsCanonicallyIsomorphicAut S` holds if and only if every additive automorphism of
`AddPowerSemigroup S` is inner. -/]
theorem isCanonicallyIsomorphicAut_iff_forall_isInnerAut (S : Type*) [Mul S] :
    IsCanonicallyIsomorphicAut S ↔ ∀ f : MulAut (PowerSemigroup S), IsInnerAut f :=
  Iff.rfl

/-- If `MulAut (PowerSemigroup S)` is subsingleton, then it is canonically isomorphic to
`MulAut S`. -/
@[to_additive
/-- If `AddAut (AddPowerSemigroup S)` is subsingleton, then it is canonically isomorphic to
`AddAut S`. -/]
theorem isCanonicallyIsomorphicAut_of_subsingleton {S : Type*} [Mul S]
    (h : Subsingleton (MulAut (PowerSemigroup S))) :
    IsCanonicallyIsomorphicAut S :=
  fun f ↦ ⟨1, h.elim _ f⟩

/-- Canonical group isomorphism $\mathrm{Aut}(S) \simeq^* \mathrm{Aut}(\mathcal{P}(S))$ when
`IsCanonicallyIsomorphicAut S` holds. -/
@[to_additive
/-- Canonical group isomorphism $\mathrm{AddAut}(S) \simeq^* \mathrm{AddAut}(\mathcal{P}(S))$ when
`IsCanonicallyIsomorphicAut S` holds. -/]
noncomputable def mulAutEquiv {S : Type*} [Mul S] (h : IsCanonicallyIsomorphicAut S) :
    MulAut S ≃* MulAut (PowerSemigroup S) :=
  MulEquiv.ofBijective mulAutHom ⟨mulAutHom_injective, h⟩

end PowerSemigroup

namespace ReducedPowerMonoid

/-- $\mathrm{Aut}(\mathcal{P}_1(M))$ is canonically isomorphic to $\mathrm{Aut}(M)$ when the
canonical augmentation homomorphism `ReducedPowerMonoid.mulAutHom` is surjective (i.e. every
automorphism of $\mathcal{P}_1(M)$ is inner). -/
@[to_additive
/-- $\mathrm{AddAut}(\mathcal{P}_0(M))$ is canonically isomorphic to $\mathrm{AddAut}(M)$ when the
canonical augmentation homomorphism `ReducedAddPowerMonoid.addAutHom` is surjective (i.e. every
additive automorphism of $\mathcal{P}_0(M)$ is inner). -/]
def IsCanonicallyIsomorphicAut (M : Type*) [MulOneClass M] : Prop :=
  Function.Surjective (mulAutHom (M := M))

/-- Unfolding of `ReducedPowerMonoid.IsCanonicallyIsomorphicAut`. -/
@[to_additive /-- Unfolding of `ReducedAddPowerMonoid.IsCanonicallyIsomorphicAut`. -/]
lemma isCanonicallyIsomorphicAut_def (M : Type*) [MulOneClass M] :
    IsCanonicallyIsomorphicAut M ↔ Function.Surjective (mulAutHom (M := M)) := Iff.rfl

/-- `IsCanonicallyIsomorphicAut M` holds if and only if every automorphism of `ReducedPowerMonoid M`
is inner. -/
@[to_additive
/-- `IsCanonicallyIsomorphicAut M` holds if and only if every additive automorphism of
`ReducedAddPowerMonoid M` is inner. -/]
theorem isCanonicallyIsomorphicAut_iff_forall_isInnerAut (M : Type*) [MulOneClass M] :
    IsCanonicallyIsomorphicAut M ↔ ∀ f : MulAut (ReducedPowerMonoid M), IsInnerAut f :=
  Iff.rfl

/-- If `MulAut (ReducedPowerMonoid M)` is subsingleton, then it is canonically isomorphic
to `MulAut M`. -/
@[to_additive
/-- If `AddAut (ReducedAddPowerMonoid M)` is subsingleton, then it is canonically isomorphic
to `AddAut M`. -/]
theorem isCanonicallyIsomorphicAut_of_subsingleton {M : Type*} [MulOneClass M]
    (h : Subsingleton (MulAut (ReducedPowerMonoid M))) :
    IsCanonicallyIsomorphicAut M :=
  fun f ↦ ⟨1, h.elim _ f⟩

/-- Canonical group isomorphism $\mathrm{Aut}(M) \simeq^* \mathrm{Aut}(\mathcal{P}_1(M))$ when
`IsCanonicallyIsomorphicAut M` holds. -/
@[to_additive
/-- Canonical group isomorphism $\mathrm{AddAut}(M) \simeq^* \mathrm{AddAut}(\mathcal{P}_0(M))$ when
`IsCanonicallyIsomorphicAut M` holds. -/]
noncomputable def mulAutEquiv {M : Type*} [MulOneClass M] (h : IsCanonicallyIsomorphicAut M) :
    MulAut M ≃* MulAut (ReducedPowerMonoid M) :=
  MulEquiv.ofBijective mulAutHom ⟨mulAutHom_injective, h⟩

end ReducedPowerMonoid

namespace AddPowerSemigroup

/-- **Tringali--Wen Conjecture A** (Tringali and Wen, 2026, Conjecture 5.1): every additive
automorphism of the large power monoid $\mathcal{P}(\mathbb{Z})$ is inner, and every additive
automorphism of the reduced large power monoid $\mathcal{P}_0(\mathbb{Z})$ is inner. -/
def ConjectureA : Prop :=
  (∀ f : AddAut (AddPowerSemigroup ℤ), AddPowerSemigroup.IsInnerAut f) ∧
    (∀ f : AddAut (ReducedAddPowerMonoid ℤ), ReducedAddPowerMonoid.IsInnerAut f)

/-- Unfolding of `AddPowerSemigroup.ConjectureA`. -/
lemma conjectureA_def :
    ConjectureA ↔
      (∀ f : AddAut (AddPowerSemigroup ℤ), AddPowerSemigroup.IsInnerAut f) ∧
        (∀ f : AddAut (ReducedAddPowerMonoid ℤ), ReducedAddPowerMonoid.IsInnerAut f) :=
  Iff.rfl

/-- Under `ConjectureA`, $\mathrm{AddAut}(\mathcal{P}(\mathbb{Z}))$ is canonically isomorphic to
$\mathrm{AddAut}(\mathbb{Z})$. -/
theorem isCanonicallyIsomorphicAut_int_of_conjectureA (h : ConjectureA) :
    AddPowerSemigroup.IsCanonicallyIsomorphicAut ℤ :=
  h.1

/-- Under `ConjectureA`, $\mathrm{AddAut}(\mathcal{P}_0(\mathbb{Z}))$ is canonically isomorphic to
$\mathrm{AddAut}(\mathbb{Z})$. -/
theorem isCanonicallyIsomorphicAut_reduced_int_of_conjectureA (h : ConjectureA) :
    ReducedAddPowerMonoid.IsCanonicallyIsomorphicAut ℤ :=
  h.2

private lemma addAut_int_eq_refl_or_neg (e : AddAut ℤ) :
    e = AddEquiv.refl ℤ ∨ e = AddEquiv.neg ℤ := by
  have he_nat (n : ℕ) : e n = (n : ℤ) * e 1 := by
    induction n with
    | zero => rw [Nat.cast_zero, map_zero, zero_mul]
    | succ n ih =>
      rw [Nat.cast_add, Nat.cast_one, map_add, ih, add_mul, one_mul]
  have he (z : ℤ) : e z = z * e 1 := by
    cases z with
    | ofNat n => exact he_nat n
    | negSucc n =>
      have hneg : Int.negSucc n = -((n + 1 : ℕ) : ℤ) := rfl
      rw [hneg, map_neg, he_nat (n + 1), neg_mul]
  obtain ⟨k, hk⟩ := e.surjective (1 : ℤ)
  rw [he k] at hk
  have hc : e 1 = 1 ∨ e 1 = -1 := by
    have habs : (k * e 1).natAbs = 1 := by rw [hk]; rfl
    rw [Int.natAbs_mul] at habs
    have h1 : (e 1).natAbs = 1 := Nat.eq_one_of_mul_eq_one_left habs
    rcases Int.natAbs_eq (e 1) with hpos | hneg
    · exact Or.inl (by omega)
    · exact Or.inr (by omega)
  rcases hc with h1 | hm1
  · left; ext z; rw [he z, h1, mul_one]; rfl
  · right; ext z; rw [he z, hm1, mul_neg_one]; rfl

private lemma natCard_addAut_int : Nat.card (AddAut ℤ) = 2 := by
  classical
  let toBool : AddAut ℤ → Bool := fun e ↦ decide (e = AddEquiv.refl ℤ)
  let ofBool : Bool → AddAut ℤ
    | true => AddEquiv.refl ℤ
    | false => AddEquiv.neg ℤ
  have hne : AddEquiv.refl ℤ ≠ AddEquiv.neg ℤ := by
    intro h
    have h1 : (1 : ℤ) = -1 := DFunLike.congr_fun h 1
    omega
  have hleft : Function.LeftInverse ofBool toBool := by
    intro e
    rcases addAut_int_eq_refl_or_neg e with rfl | rfl
    · simp only [toBool, decide_true, ofBool]
    · simp only [toBool, decide_eq_false_iff_not.mpr hne.symm, ofBool]
  have hright : Function.RightInverse ofBool toBool := by
    rintro (_ | _)
    · simp only [ofBool, toBool, decide_eq_false_iff_not.mpr hne.symm]
    · simp only [ofBool, toBool, decide_true]
  rw [Nat.card_congr ⟨toBool, ofBool, hleft, hright⟩, Nat.card_eq_fintype_card, Fintype.card_bool]

/-- Under `ConjectureA`, the automorphism group $\mathrm{AddAut}(\mathcal{P}(\mathbb{Z}))$ has
order $2$. -/
theorem natCard_addAut_int_eq_two_of_conjectureA (h : ConjectureA) :
    Nat.card (AddAut (AddPowerSemigroup ℤ)) = 2 := by
  rw [← Nat.card_congr (addAutEquiv (isCanonicallyIsomorphicAut_int_of_conjectureA h)).toEquiv]
  exact natCard_addAut_int

/-- Under `ConjectureA`, the automorphism group $\mathrm{AddAut}(\mathcal{P}_0(\mathbb{Z}))$ has
order $2$. -/
theorem natCard_reducedAddAut_int_eq_two_of_conjectureA (h : ConjectureA) :
    Nat.card (AddAut (ReducedAddPowerMonoid ℤ)) = 2 := by
  rw [← Nat.card_congr
    (ReducedAddPowerMonoid.addAutEquiv
      (isCanonicallyIsomorphicAut_reduced_int_of_conjectureA h)).toEquiv]
  exact natCard_addAut_int

end AddPowerSemigroup

namespace PowerSemigroup

/-- **Tringali--Wen Conjecture B** (Tringali and Wen, 2026, Conjecture 5.2): for every cancellative
monoid $H$, every automorphism of $\mathcal{P}(H)$ maps $\mathcal{P}_1(H)$ bijectively onto
itself and hence restricts to an automorphism of $\mathcal{P}_1(H)$. -/
@[to_additive
/-- **Additive Tringali--Wen Conjecture B** (Tringali and Wen, 2026, Conjecture 5.2): for every
cancellative additive monoid $H$, every additive automorphism of $\mathcal{P}(H)$ maps
$\mathcal{P}_0(H)$ bijectively onto itself and hence restricts to an additive automorphism of
$\mathcal{P}_0(H)$. -/]
def ConjectureB.{u} : Prop :=
  ∀ (H : Type u) [Monoid H] [IsCancelMul H] (f : MulAut (PowerSemigroup H))
    (X : ReducedPowerMonoid H), (1 : H) ∈ (f (ReducedPowerMonoid.toPowerSemigroup X) : Set H)

/-- Unfolding of `PowerSemigroup.ConjectureB`. -/
@[to_additive /-- Unfolding of `AddPowerSemigroup.ConjectureB`. -/]
lemma conjectureB_def.{u} :
    ConjectureB.{u} ↔
      ∀ (H : Type u) [Monoid H] [IsCancelMul H] (f : MulAut (PowerSemigroup H))
        (X : ReducedPowerMonoid H), (1 : H) ∈ (f (ReducedPowerMonoid.toPowerSemigroup X) : Set H) :=
  Iff.rfl

/-- `ConjectureB` holds if and only if every automorphism $f$ of $\mathcal{P}(H)$ ($H$ a
cancellative monoid) preserves and reflects membership of $1_H$. -/
@[to_additive
/-- `ConjectureB` holds if and only if every additive automorphism $f$ of $\mathcal{P}(H)$ ($H$ a
cancellative additive monoid) preserves and reflects membership of $0_H$. -/]
theorem conjectureB_iff.{u} :
    ConjectureB.{u} ↔
      ∀ (H : Type u) [Monoid H] [IsCancelMul H] (f : MulAut (PowerSemigroup H))
        (X : PowerSemigroup H), (1 : H) ∈ (f X : Set H) ↔ (1 : H) ∈ (X : Set H) := by
  refine ⟨fun h H _ _ f X ↦ ⟨fun hfX ↦ ?_, fun hX ↦ h H f ⟨(X : Set H), hX⟩⟩,
    fun h H _ _ f X ↦ (h H f (ReducedPowerMonoid.toPowerSemigroup X)).mpr X.one_mem⟩
  let Y : ReducedPowerMonoid H := ⟨(f X : Set H), hfX⟩
  have hback : (1 : H) ∈ (f.symm (ReducedPowerMonoid.toPowerSemigroup Y) : Set H) :=
    h H f.symm Y
  change (1 : H) ∈ (f.symm (f X) : Set H) at hback
  rwa [MulEquiv.symm_apply_apply] at hback

/-- Under `ConjectureB`, every automorphism $f$ of $\mathcal{P}(H)$ for a cancellative monoid $H$
restricts to an automorphism of $\mathcal{P}_1(H)$. -/
@[to_additive
/-- Under `ConjectureB`, every additive automorphism $f$ of $\mathcal{P}(H)$ for a cancellative
additive monoid $H$ restricts to an additive automorphism of $\mathcal{P}_0(H)$. -/]
def restrictReducedMulEquivOfConjectureB.{u} (h : ConjectureB.{u}) {H : Type u} [Monoid H]
    [IsCancelMul H] (f : MulAut (PowerSemigroup H)) :
    MulAut (ReducedPowerMonoid H) where
  toFun X := ⟨(f (ReducedPowerMonoid.toPowerSemigroup X) : Set H), h H f X⟩
  invFun Y := ⟨(f.symm (ReducedPowerMonoid.toPowerSemigroup Y) : Set H), h H f.symm Y⟩
  left_inv X := ReducedPowerMonoid.toPowerSemigroup_injective (f.symm_apply_apply _)
  right_inv Y := ReducedPowerMonoid.toPowerSemigroup_injective (f.apply_symm_apply _)
  map_mul' X₁ X₂ := ReducedPowerMonoid.toPowerSemigroup_injective (by
    change f (ReducedPowerMonoid.toPowerSemigroup (X₁ * X₂)) =
      f (ReducedPowerMonoid.toPowerSemigroup X₁) *
        f (ReducedPowerMonoid.toPowerSemigroup X₂)
    rw [map_mul, map_mul])

end PowerSemigroup

namespace AddPowerSemigroup

/-- Benchmark witness on $\mathbb{Z}$: negation induces an inner automorphism of
$\mathcal{P}(\mathbb{Z})$. -/
theorem isInnerAut_addAutHom_neg_int : IsInnerAut (addAutHom (AddEquiv.neg ℤ)) :=
  isInnerAut_addAutHom (AddEquiv.neg ℤ)

end AddPowerSemigroup

end CanonicalAutomorphismsAndConjectures
