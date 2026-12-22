module

public import Mathlib.Algebra.Polynomial.Coeff
public import Mathlib.Data.ZMod.Basic
public import TauCeti.Algebra.CharP.Frobenius.Fixed

import Mathlib.FieldTheory.Finite.Basic
import TauCeti.Algebra.CharP.ArtinSchreier

/-!
# Iterated Artin–Schreier Maps, Frobenius Fixed Subrings, and Telescoping Traces

This module bridges `TauCeti.Algebra.CharP.ArtinSchreier` and
`TauCeti.Algebra.CharP.Frobenius.Fixed` to develop the additive and linear theory of iterated
Artin–Schreier difference operators `x ↦ x ^ p ^ n - x` and `n`-step absolute Frobenius traces
`x ↦ ∑ i ∈ Finset.range n, x ^ p ^ i` over commutative rings of exponential characteristic `p`,
together with prime-subring rigidity in characteristic-`p` integral domains and Additive Hilbert's
Theorem 90 over finite fields:

1. **Iterated Artin–Schreier homomorphisms and Frobenius traces (`ExpChar.artinSchreierHom`,
   `ExpChar.iterateArtinSchreierHom`, `ExpChar.frobeniusTrace`)**: additive endomorphisms
   `x ↦ x ^ p - x`, `x ↦ x ^ p ^ n - x`, and `x ↦ ∑ i ∈ Finset.range n, x ^ p ^ i`, naturality along
   ring homomorphisms, base-ring translation compatibility extending
   `TauCeti.sub_algebraMap_pow_sub_self_eq`, cocycle laws for `m + n` and `m * k`, and mutual
   telescoping identities between `artinSchreierHom` and `frobeniusTrace`.
2. **`R^{F^n}`-linearity and kernel identification (`ExpChar.iterateArtinSchreierLinearMap`,
   `ExpChar.ker_iterateArtinSchreierHom`)**: `TauCeti.frobeniusFixedSubring R p n`-linear upgrades,
   exact identification of `(iterateArtinSchreierHom R p n).ker` with
   `(TauCeti.frobeniusFixedSubring R p n).toAddSubgroup`, fiber difference criteria, and
   characterization of injectivity by `Subsingleton R`.
3. **Prime-subring rigidity in domains and Additive Hilbert's Theorem 90
   (`ExpChar.frobeniusFixedSubring_one_eq_range_castHom`,
   `ExpChar.frobeniusFixedSubringOneEquivZMod`,
   `ExpChar.mem_range_artinSchreierHom_iff_frobeniusTrace_eq_zero`)**: in any integral domain `R` of
   prime characteristic `p`, `TauCeti.frobeniusFixedSubring R p 1` equals the prime subring
   `(ZMod.castHom dvd_rfl R).range` and is canonically ring-isomorphic to `ZMod p`, while for every
   `n ≥ 1` the fixed subring `TauCeti.frobeniusFixedSubring R p n` is finite of cardinality at most
   `p ^ n`. Over a finite field `K` of cardinality `p ^ n`, `frobeniusTrace K p n` lands in
   `TauCeti.frobeniusFixedSubfield K p 1`, `(artinSchreierHom K p).range` has cardinality
   `p ^ (n - 1)`, and `x ∈ (artinSchreierHom K p).range ↔ frobeniusTrace K p n x = 0`.
4. **Sharpness and non-vacuity witnesses**: infinite zeroth fixed subring over `(ZMod p)[X]`,
   full-product fixed subring of size `p ^ 2` on `ZMod p × ZMod p`, and concrete image/non-image
   witnesses over `ZMod 2`.

## Main declarations

* `ExpChar.artinSchreierHom`, `ExpChar.iterateArtinSchreierHom`: Artin–Schreier and `n`-th iterated
  Artin–Schreier additive endomorphisms `R →+ R`.
* `ExpChar.frobeniusTrace`: `n`-step absolute Frobenius trace `R →+ R`.
* `ExpChar.iterateArtinSchreierHom_add_apply`, `ExpChar.iterateArtinSchreierHom_mul_apply`,
  `ExpChar.frobeniusTrace_artinSchreierHom`, `ExpChar.artinSchreierHom_frobeniusTrace`: cocycle and
  telescoping identities.
* `ExpChar.iterateArtinSchreierLinearMap`, `ExpChar.ker_iterateArtinSchreierHom`,
  `ExpChar.injective_iterateArtinSchreierHom_iff`: `R^{F^n}`-linearity, kernel, and injectivity.
* `ExpChar.frobeniusFixedSubring_one_eq_range_castHom`, `ExpChar.frobeniusFixedSubringOneEquivZMod`,
  `ExpChar.natCard_frobeniusFixedSubring_one`, `ExpChar.finite_frobeniusFixedSubring_of_pos`,
  `ExpChar.natCard_frobeniusFixedSubring_le`: prime-subring rigidity and polynomial root bounds in
  characteristic-`p` integral domains.
* `ExpChar.frobeniusTrace_mem_frobeniusFixedSubfield`, `ExpChar.natCard_range_artinSchreierHom`,
  `ExpChar.mem_range_artinSchreierHom_iff_frobeniusTrace_eq_zero`: Additive Hilbert's Theorem 90 for
  finite fields.
* `ExpChar.infinite_frobeniusFixedSubring_polynomial_zero`,
  `ExpChar.frobeniusFixedSubring_prod_zmod_one`,
  `ExpChar.natCard_frobeniusFixedSubring_prod_zmod_one`: sharpness witnesses for `n ≥ 1` and
  `IsDomain`.

## References

* Longjiang Qu, Kangquan Li, *More infinite classes of APN-like Power Functions*,
  arXiv:2209.13456 (2022) (source licensed under CC0 1.0).
-/

@[expose] public section

open Polynomial

namespace ExpChar

section CommRing

variable (R : Type*) [CommRing R] (p n : ℕ) [ExpChar R p]

/-- The Artin–Schreier additive endomorphism `x ↦ frobenius R p x - x = x ^ p - x` on a commutative
ring `R` of exponential characteristic `p`. -/
def artinSchreierHom : R →+ R :=
  (frobenius R p).toAddMonoidHom - AddMonoidHom.id R

/-- Explicit formula for `ExpChar.artinSchreierHom` in terms of `frobenius`. -/
theorem artinSchreierHom_def (x : R) : artinSchreierHom R p x = frobenius R p x - x :=
  rfl

/-- Pointwise evaluation of `ExpChar.artinSchreierHom` as `x ^ p - x`. -/
@[simp, grind =]
theorem artinSchreierHom_apply (x : R) : artinSchreierHom R p x = x ^ p - x :=
  rfl

/-- The `n`-th iterated Artin–Schreier additive endomorphism
`x ↦ iterateFrobenius R p n x - x = x ^ p ^ n - x` on a commutative ring `R` of exponential
characteristic `p`. -/
def iterateArtinSchreierHom : R →+ R :=
  (iterateFrobenius R p n).toAddMonoidHom - AddMonoidHom.id R

/-- Explicit formula for `ExpChar.iterateArtinSchreierHom` in terms of `iterateFrobenius`. -/
theorem iterateArtinSchreierHom_def (x : R) :
    iterateArtinSchreierHom R p n x = iterateFrobenius R p n x - x :=
  rfl

/-- Pointwise evaluation of `ExpChar.iterateArtinSchreierHom` as `x ^ p ^ n - x`. -/
@[simp, grind =]
theorem iterateArtinSchreierHom_apply (x : R) : iterateArtinSchreierHom R p n x = x ^ p ^ n - x :=
  rfl

/-- At `n = 0`, the iterated Artin–Schreier map vanishes identically. -/
@[simp]
theorem iterateArtinSchreierHom_zero : iterateArtinSchreierHom R p 0 = 0 := by
  ext x
  simp

/-- At `n = 1`, the iterated Artin–Schreier map coincides with `ExpChar.artinSchreierHom`. -/
@[simp]
theorem iterateArtinSchreierHom_one : iterateArtinSchreierHom R p 1 = artinSchreierHom R p := by
  ext x
  simp

/-- The `n`-step absolute Frobenius trace `x ↦ ∑ i ∈ Finset.range n, iterateFrobenius R p i x` on a
commutative ring `R` of exponential characteristic `p`. -/
def frobeniusTrace : R →+ R :=
  ∑ i ∈ Finset.range n, (iterateFrobenius R p i).toAddMonoidHom

/-- Explicit formula for `ExpChar.frobeniusTrace` as a finite sum of `iterateFrobenius` maps. -/
theorem frobeniusTrace_def (x : R) :
    frobeniusTrace R p n x = ∑ i ∈ Finset.range n, iterateFrobenius R p i x := by
  induction n with
  | zero => simp [frobeniusTrace]
  | succ n ih =>
    rw [frobeniusTrace, Finset.sum_range_succ, AddMonoidHom.add_apply, ← frobeniusTrace, ih,
      Finset.sum_range_succ]
    rfl

/-- Pointwise evaluation of `ExpChar.frobeniusTrace` as `∑ i ∈ Finset.range n, x ^ p ^ i`. -/
@[simp, grind =]
theorem frobeniusTrace_apply (x : R) :
    frobeniusTrace R p n x = ∑ i ∈ Finset.range n, x ^ p ^ i :=
  frobeniusTrace_def R p n x

/-- At `n = 0`, the absolute Frobenius trace is the zero homomorphism. -/
@[simp]
theorem frobeniusTrace_zero : frobeniusTrace R p 0 = 0 := by
  ext x
  simp

/-- Recurrence `frobeniusTrace R p (n + 1) x = frobeniusTrace R p n x + x ^ p ^ n`. -/
theorem frobeniusTrace_succ (x : R) :
    frobeniusTrace R p (n + 1) x = frobeniusTrace R p n x + x ^ p ^ n := by
  simp [Finset.sum_range_succ]

end CommRing

section ExpCharOne

/-- In exponential characteristic `1` (characteristic zero), every iterated Artin–Schreier map is
zero. -/
@[simp]
theorem iterateArtinSchreierHom_char_one (R : Type*) [CommRing R] [ExpChar R 1] (n : ℕ) :
    iterateArtinSchreierHom R 1 n = 0 := by
  ext x
  simp

/-- In exponential characteristic `1` (characteristic zero), the Artin–Schreier map is zero. -/
@[simp]
theorem artinSchreierHom_char_one (R : Type*) [CommRing R] [ExpChar R 1] :
    artinSchreierHom R 1 = 0 := by
  ext x
  simp

end ExpCharOne

section Naturality

variable {R S : Type*} [CommRing R] [CommRing S] (p n : ℕ) [ExpChar R p] [ExpChar S p]

/-- Any ring homomorphism between commutative rings of exponential characteristic `p` intertwines
`ExpChar.iterateArtinSchreierHom`. -/
theorem map_iterateArtinSchreierHom (φ : R →+* S) (x : R) :
    φ (iterateArtinSchreierHom R p n x) = iterateArtinSchreierHom S p n (φ x) := by
  simp

/-- Any ring homomorphism between commutative rings of exponential characteristic `p` intertwines
`ExpChar.artinSchreierHom`. -/
theorem map_artinSchreierHom (φ : R →+* S) (x : R) :
    φ (artinSchreierHom R p x) = artinSchreierHom S p (φ x) := by
  simp

/-- Translating `y : S` by an `R`-scalar `algebraMap R S w` translates its `n`-th iterated
Artin–Schreier image by `algebraMap R S (iterateArtinSchreierHom R p n w)`, extending
`TauCeti.sub_algebraMap_pow_sub_self_eq` to arbitrary iterates. -/
theorem iterateArtinSchreierHom_sub_algebraMap [Algebra R S] (y : S) (w : R) :
    iterateArtinSchreierHom S p n (y - algebraMap R S w) =
      iterateArtinSchreierHom S p n y - algebraMap R S (iterateArtinSchreierHom R p n w) := by
  rw [map_sub, ← map_iterateArtinSchreierHom p n (algebraMap R S) w]

/-- Translating `y : S` by `algebraMap R S w` translates `artinSchreierHom S p` by
`algebraMap R S (artinSchreierHom R p w)`, bridging `TauCeti.sub_algebraMap_pow_sub_self_eq`. -/
theorem artinSchreierHom_sub_algebraMap [Algebra R S] (y : S) (w : R) :
    artinSchreierHom S p (y - algebraMap R S w) =
      artinSchreierHom S p y - algebraMap R S (artinSchreierHom R p w) :=
  TauCeti.sub_algebraMap_pow_sub_self_eq p y w

end Naturality

section CocycleAndLinearity

variable (R : Type*) [CommRing R] (p : ℕ) [ExpChar R p]

/-- Additive cocycle law for iterated Artin–Schreier maps:
`wp_{m+n}(x) = (wp_n(x)) ^ p ^ m + wp_m(x)`. -/
theorem iterateArtinSchreierHom_add_apply (m n : ℕ) (x : R) :
    iterateArtinSchreierHom R p (m + n) x =
      (iterateArtinSchreierHom R p n x) ^ p ^ m + iterateArtinSchreierHom R p m x := by
  rw [iterateArtinSchreierHom_apply, iterateArtinSchreierHom_apply, iterateArtinSchreierHom_apply,
    sub_pow_expChar_pow, ← pow_mul, ← pow_add, add_comm n m]
  abel

/-- Multiplicative iterate telescoping law for iterated Artin–Schreier maps:
`wp_{m*k}(x) = ∑ i ∈ Finset.range k, (wp_m(x)) ^ p ^ (m * i)`. -/
theorem iterateArtinSchreierHom_mul_apply (m k : ℕ) (x : R) :
    iterateArtinSchreierHom R p (m * k) x =
      ∑ i ∈ Finset.range k, (iterateArtinSchreierHom R p m x) ^ p ^ (m * i) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.mul_succ, iterateArtinSchreierHom_add_apply R p (m * k) m x,
      add_comm, ih, Finset.sum_range_succ]

/-- Applying the `k`-step Frobenius trace after `artinSchreierHom` telescopes to the `k`-th
iterated Artin–Schreier map. -/
theorem frobeniusTrace_artinSchreierHom (k : ℕ) (x : R) :
    frobeniusTrace R p k (artinSchreierHom R p x) = iterateArtinSchreierHom R p k x := by
  have h := iterateArtinSchreierHom_mul_apply R p 1 k x
  simpa [one_mul] using h.symm

/-- Applying `artinSchreierHom` after the `k`-step Frobenius trace telescopes to the `k`-th
iterated Artin–Schreier map. -/
theorem artinSchreierHom_frobeniusTrace (k : ℕ) (x : R) :
    artinSchreierHom R p (frobeniusTrace R p k x) = iterateArtinSchreierHom R p k x := by
  induction k with
  | zero => simp [zero_pow (expChar_ne_zero R p)]
  | succ k ih =>
    rw [frobeniusTrace_succ, map_add, ih, iterateArtinSchreierHom_apply, artinSchreierHom_apply,
      ← pow_mul, ← pow_succ, iterateArtinSchreierHom_apply]
    abel

/-- The `n`-th iterated Artin–Schreier map packaged as a
`TauCeti.frobeniusFixedSubring R p n`-linear endomorphism of `R`. -/
def iterateArtinSchreierLinearMap (n : ℕ) : R →ₗ[TauCeti.frobeniusFixedSubring R p n] R where
  toFun := iterateArtinSchreierHom R p n
  map_add' := map_add (iterateArtinSchreierHom R p n)
  map_smul' c x := by
    change ((c : R) * x) ^ p ^ n - (c : R) * x = (c : R) * (x ^ p ^ n - x)
    rw [mul_pow, TauCeti.mem_frobeniusFixedSubring.mp c.property, mul_sub]

/-- Explicit evaluation of `ExpChar.iterateArtinSchreierLinearMap` in terms of
`ExpChar.iterateArtinSchreierHom`. -/
theorem iterateArtinSchreierLinearMap_def (n : ℕ) (x : R) :
    iterateArtinSchreierLinearMap R p n x = iterateArtinSchreierHom R p n x :=
  rfl

/-- Pointwise evaluation of `ExpChar.iterateArtinSchreierLinearMap` as `x ^ p ^ n - x`. -/
@[simp, grind =]
theorem iterateArtinSchreierLinearMap_apply (n : ℕ) (x : R) :
    iterateArtinSchreierLinearMap R p n x = x ^ p ^ n - x :=
  rfl

/-- Underlying additive homomorphism of `ExpChar.iterateArtinSchreierLinearMap`. -/
@[simp]
theorem toAddMonoidHom_iterateArtinSchreierLinearMap (n : ℕ) :
    (iterateArtinSchreierLinearMap R p n).toAddMonoidHom = iterateArtinSchreierHom R p n :=
  rfl

/-- The additive kernel of `ExpChar.iterateArtinSchreierHom R p n` is the underlying additive
subgroup of `TauCeti.frobeniusFixedSubring R p n`. -/
@[simp]
theorem ker_iterateArtinSchreierHom (n : ℕ) :
    (iterateArtinSchreierHom R p n).ker = (TauCeti.frobeniusFixedSubring R p n).toAddSubgroup := by
  ext x
  simp [sub_eq_zero]

/-- An element vanishes under `iterateArtinSchreierHom R p n` if and only if it belongs to
`TauCeti.frobeniusFixedSubring R p n`. -/
theorem iterateArtinSchreierHom_eq_zero_iff {n : ℕ} {x : R} :
    iterateArtinSchreierHom R p n x = 0 ↔ x ∈ TauCeti.frobeniusFixedSubring R p n := by
  rw [← AddMonoidHom.mem_ker, ker_iterateArtinSchreierHom, Subring.mem_toAddSubgroup]

/-- Two elements have the same `n`-th iterated Artin–Schreier image if and only if their difference
lies in `TauCeti.frobeniusFixedSubring R p n`. -/
theorem iterateArtinSchreierHom_eq_iff {n : ℕ} {x y : R} :
    iterateArtinSchreierHom R p n x = iterateArtinSchreierHom R p n y ↔
      x - y ∈ TauCeti.frobeniusFixedSubring R p n := by
  rw [← sub_eq_zero, ← map_sub, iterateArtinSchreierHom_eq_zero_iff]

/-- The `n`-th iterated Artin–Schreier map on `R` is injective if and only if `R` is the zero ring
(`Subsingleton R`). -/
theorem injective_iterateArtinSchreierHom_iff (n : ℕ) :
    Function.Injective (iterateArtinSchreierHom R p n) ↔ Subsingleton R := by
  refine ⟨fun hinj ↦ subsingleton_of_zero_eq_one ?_, fun _ ↦ Function.injective_of_subsingleton _⟩
  apply hinj
  simp [zero_pow (expChar_pow_pos R p n).ne']

end CocycleAndLinearity

section DomainPrimeSubring

variable (R : Type*) [CommRing R] [IsDomain R] (p : ℕ) [Fact p.Prime] [CharP R p]

/-- For every `n ≥ 1` in an integral domain `R` of prime characteristic `p`, the fixed subring
`TauCeti.frobeniusFixedSubring R p n` is finite. -/
theorem finite_frobeniusFixedSubring_of_pos {n : ℕ} (hn : 1 ≤ n) :
    Finite (TauCeti.frobeniusFixedSubring R p n) := by
  have hp : 1 < p ^ n := Nat.one_lt_pow (Nat.one_le_iff_ne_zero.mp hn) (Fact.out : p.Prime).one_lt
  have hsub : (TauCeti.frobeniusFixedSubring R p n : Set R) ⊆ (X ^ p ^ n - X : R[X]).rootSet R := by
    intro a ha
    rw [mem_rootSet_of_ne (X_pow_sub_X_ne_zero hp)]
    simp [TauCeti.mem_frobeniusFixedSubring.mp ha]
  exact ((rootSet_finite (X ^ p ^ n - X : R[X]) R).subset hsub).to_subtype

/-- For every `n ≥ 1` in an integral domain `R` of prime characteristic `p`, the fixed subring
`TauCeti.frobeniusFixedSubring R p n` has cardinality at most `p ^ n`. -/
theorem natCard_frobeniusFixedSubring_le {n : ℕ} (hn : 1 ≤ n) :
    Nat.card (TauCeti.frobeniusFixedSubring R p n) ≤ p ^ n := by
  have hp : 1 < p ^ n := Nat.one_lt_pow (Nat.one_le_iff_ne_zero.mp hn) (Fact.out : p.Prime).one_lt
  have hsub : (TauCeti.frobeniusFixedSubring R p n : Set R) ⊆ (X ^ p ^ n - X : R[X]).rootSet R := by
    intro a ha
    rw [mem_rootSet_of_ne (X_pow_sub_X_ne_zero hp)]
    simp [TauCeti.mem_frobeniusFixedSubring.mp ha]
  calc
    Nat.card (TauCeti.frobeniusFixedSubring R p n)
      = ((TauCeti.frobeniusFixedSubring R p n : Set R)).ncard := by
        rw [← Nat.card_coe_set_eq]
        rfl
    _ ≤ ((X ^ p ^ n - X : R[X]).rootSet R).ncard :=
        Set.ncard_le_ncard hsub (rootSet_finite (X ^ p ^ n - X : R[X]) R)
    _ ≤ (X ^ p ^ n - X : R[X]).natDegree := ncard_rootSet_le (X ^ p ^ n - X : R[X]) R
    _ = p ^ n := natDegree_X_pow_sub_X hp

/-- In an integral domain `R` of prime characteristic `p`, the Frobenius-fixed subring
`TauCeti.frobeniusFixedSubring R p 1` equals the image `(ZMod.castHom dvd_rfl R).range` of the
canonical map from `ZMod p`. -/
theorem frobeniusFixedSubring_one_eq_range_castHom :
    TauCeti.frobeniusFixedSubring R p 1 = (ZMod.castHom dvd_rfl R).range := by
  have hle : (ZMod.castHom dvd_rfl R).range ≤ TauCeti.frobeniusFixedSubring R p 1 := by
    rintro x ⟨c, rfl⟩
    rw [TauCeti.mem_frobeniusFixedSubring, pow_one, ← map_pow, ZMod.pow_card]
  have hfin : Finite (TauCeti.frobeniusFixedSubring R p 1) :=
    finite_frobeniusFixedSubring_of_pos R p le_rfl
  have hinj : Function.Injective (ZMod.castHom dvd_rfl R).rangeRestrict := by
    intro a b hab
    exact ZMod.castHom_injective R (congrArg Subtype.val hab)
  have hcard_range : Nat.card (ZMod.castHom dvd_rfl R).range = p := by
    have heq := Nat.card_congr
      (Equiv.ofBijective _ ⟨hinj, (ZMod.castHom dvd_rfl R).rangeRestrict_surjective⟩)
    rw [← heq, Nat.card_zmod]
  have heq_set : ((ZMod.castHom dvd_rfl R).range : Set R) =
      (TauCeti.frobeniusFixedSubring R p 1 : Set R) := by
    apply Set.eq_of_subset_of_ncard_le hle _ hfin
    rw [← Nat.card_coe_set_eq, ← Nat.card_coe_set_eq]
    change Nat.card (TauCeti.frobeniusFixedSubring R p 1) ≤ Nat.card (ZMod.castHom dvd_rfl R).range
    rw [hcard_range]
    simpa using natCard_frobeniusFixedSubring_le R p le_rfl
  exact SetLike.coe_injective heq_set.symm

/-- Canonical ring isomorphism `ZMod p ≃+* TauCeti.frobeniusFixedSubring R p 1` in an integral
domain `R` of prime characteristic `p`. -/
noncomputable def frobeniusFixedSubringOneEquivZMod :
    ZMod p ≃+* TauCeti.frobeniusFixedSubring R p 1 :=
  RingEquiv.ofBijective
    ((ZMod.castHom dvd_rfl R).codRestrict (TauCeti.frobeniusFixedSubring R p 1) fun c ↦ by
      rw [frobeniusFixedSubring_one_eq_range_castHom]
      exact ⟨c, rfl⟩)
    ⟨fun a b hab ↦ ZMod.castHom_injective R (congrArg Subtype.val hab), fun y ↦ by
      have hy : (y : R) ∈ (ZMod.castHom dvd_rfl R).range := by
        rw [← frobeniusFixedSubring_one_eq_range_castHom]
        exact y.property
      obtain ⟨c, hc⟩ := hy
      exact ⟨c, Subtype.ext hc⟩⟩

/-- Coercion of `ExpChar.frobeniusFixedSubringOneEquivZMod R p c` to `R` equals
`ZMod.castHom dvd_rfl R c`. -/
@[simp]
theorem coe_frobeniusFixedSubringOneEquivZMod_apply (c : ZMod p) :
    ((frobeniusFixedSubringOneEquivZMod R p c : TauCeti.frobeniusFixedSubring R p 1) : R) =
      ZMod.castHom dvd_rfl R c :=
  rfl

/-- Applying the inverse of `ExpChar.frobeniusFixedSubringOneEquivZMod` to the canonical image of
`c : ZMod p` recovers `c`. -/
theorem frobeniusFixedSubringOneEquivZMod_symm_castHom (c : ZMod p) :
    (frobeniusFixedSubringOneEquivZMod R p).symm
      ⟨ZMod.castHom dvd_rfl R c, by
        rw [frobeniusFixedSubring_one_eq_range_castHom]
        exact ⟨c, rfl⟩⟩ = c := by
  apply (frobeniusFixedSubringOneEquivZMod R p).injective
  ext
  simp

/-- Applying the inverse of `ExpChar.frobeniusFixedSubringOneEquivZMod` to `(c.cast : R)` recovers
`c`. -/
@[simp]
theorem frobeniusFixedSubringOneEquivZMod_symm_cast (c : ZMod p) (hc) :
    (frobeniusFixedSubringOneEquivZMod R p).symm ⟨(c.cast : R), hc⟩ = c := by
  apply (frobeniusFixedSubringOneEquivZMod R p).injective
  ext
  simp

/-- In an integral domain `R` of prime characteristic `p`, `TauCeti.frobeniusFixedSubring R p 1` has
cardinality `p`. -/
theorem natCard_frobeniusFixedSubring_one :
    Nat.card (TauCeti.frobeniusFixedSubring R p 1) = p := by
  have heq : Nat.card (ZMod p) = Nat.card (TauCeti.frobeniusFixedSubring R p 1) :=
    Nat.card_congr (frobeniusFixedSubringOneEquivZMod R p).toEquiv
  rw [← heq, Nat.card_zmod]

end DomainPrimeSubring

section FiniteFieldHilbert90

private lemma tracePoly_natDegree {K : Type*} [CommRing K] [Nontrivial K] (p : ℕ) (hp : 1 < p)
    {n : ℕ} (hn : 1 ≤ n) :
    (∑ i ∈ Finset.range n, (X : K[X]) ^ p ^ i).natDegree = p ^ (n - 1) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.one_le_iff_ne_zero.mp hn)
  simp only [Nat.succ_sub_one]
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, add_comm, natDegree_add_eq_left_of_natDegree_lt]
    · simp
    · calc
        (∑ i ∈ Finset.range (m + 1), (X : K[X]) ^ p ^ i).natDegree = p ^ m := ih (Nat.succ_pos m)
        _ < p ^ (m + 1) := Nat.pow_lt_pow_right hp (Nat.lt_succ_self m)
        _ = ((X : K[X]) ^ p ^ (m + 1)).natDegree := (natDegree_X_pow (p ^ (m + 1))).symm

private lemma tracePoly_ne_zero {K : Type*} [CommRing K] [Nontrivial K] (p : ℕ) (hp : 1 < p)
    {n : ℕ} (hn : 1 ≤ n) :
    (∑ i ∈ Finset.range n, (X : K[X]) ^ p ^ i) ≠ 0 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.one_le_iff_ne_zero.mp hn)
  cases m with
  | zero =>
    simp
  | succ m =>
    apply ne_zero_of_natDegree_gt (n := 0)
    rw [tracePoly_natDegree p hp (Nat.succ_pos (m + 1))]
    exact pow_pos (zero_lt_one.trans hp) (m + 1)

variable {K : Type*} [Field K] [Fintype K] (p : ℕ) [Fact p.Prime] [CharP K p] {n : ℕ}

/-- Over a finite field `K` of characteristic `p` and cardinality `p ^ n`, the `n`-step absolute
Frobenius trace lands in the prime fixed subfield `TauCeti.frobeniusFixedSubfield K p 1`. -/
theorem frobeniusTrace_mem_frobeniusFixedSubfield (hcard : Fintype.card K = p ^ n) (x : K) :
    frobeniusTrace K p n x ∈ TauCeti.frobeniusFixedSubfield K p 1 := by
  rw [← Subfield.mem_toSubring, TauCeti.toSubring_frobeniusFixedSubfield,
    ← iterateArtinSchreierHom_eq_zero_iff, iterateArtinSchreierHom_one,
    artinSchreierHom_frobeniusTrace, iterateArtinSchreierHom_apply, ← hcard,
    FiniteField.pow_card, sub_self]

/-- Over a finite field `K` of characteristic `p` and cardinality `p ^ n`, the image of the
Artin–Schreier homomorphism `artinSchreierHom K p` has cardinality `p ^ (n - 1)`. -/
theorem natCard_range_artinSchreierHom (hcard : Fintype.card K = p ^ n) :
    Nat.card (artinSchreierHom K p).range = p ^ (n - 1) := by
  have hn : 1 ≤ n := by
    by_contra! hn0
    interval_cases n
    have h1 : 1 < Fintype.card K := Fintype.one_lt_card
    lia
  have hker : Nat.card (artinSchreierHom K p).ker = p := by
    rw [← iterateArtinSchreierHom_one, ker_iterateArtinSchreierHom]
    exact natCard_frobeniusFixedSubring_one K p
  have hmul : Nat.card (artinSchreierHom K p).ker * Nat.card (artinSchreierHom K p).range =
      p ^ n := by
    rw [AddSubgroup.card_ker_mul_card_range (artinSchreierHom K p), Nat.card_eq_fintype_card, hcard]
  rw [hker] at hmul
  have hp_pos : 0 < p := (Fact.out : p.Prime).pos
  have hpow : p * p ^ (n - 1) = p ^ n := by
    conv_rhs => rw [← Nat.sub_add_cancel hn, pow_succ']
  exact Nat.eq_of_mul_eq_mul_left hp_pos (hmul.trans hpow.symm)

/-- **Additive Hilbert's Theorem 90 for finite fields**: if `K` is a finite field of characteristic
`p` and cardinality `p ^ n`, an element `x : K` lies in `(artinSchreierHom K p).range` if and only
if `frobeniusTrace K p n x = 0`. -/
theorem mem_range_artinSchreierHom_iff_frobeniusTrace_eq_zero (hcard : Fintype.card K = p ^ n)
    (x : K) :
    x ∈ (artinSchreierHom K p).range ↔ frobeniusTrace K p n x = 0 := by
  refine ⟨?_, ?_⟩
  · rintro ⟨y, rfl⟩
    rw [frobeniusTrace_artinSchreierHom, iterateArtinSchreierHom_apply, ← hcard,
      FiniteField.pow_card, sub_self]
  · intro htr
    have hn : 1 ≤ n := by
      by_contra! hn0
      interval_cases n
      have h1 : 1 < Fintype.card K := Fintype.one_lt_card
      lia
    have hle : (artinSchreierHom K p).range ≤ (frobeniusTrace K p n).ker := by
      rintro z ⟨y, rfl⟩
      rw [AddMonoidHom.mem_ker, frobeniusTrace_artinSchreierHom, iterateArtinSchreierHom_apply,
        ← hcard, FiniteField.pow_card, sub_self]
    let P : K[X] := ∑ i ∈ Finset.range n, (X : K[X]) ^ p ^ i
    have hP_ne : P ≠ 0 := tracePoly_ne_zero p (Fact.out : p.Prime).one_lt hn
    have hP_deg : P.natDegree = p ^ (n - 1) :=
      tracePoly_natDegree p (Fact.out : p.Prime).one_lt hn
    have hsub_root : ((frobeniusTrace K p n).ker : Set K) ⊆ P.rootSet K := by
      intro z hz
      rw [mem_rootSet_of_ne hP_ne]
      have hz0 : frobeniusTrace K p n z = 0 := AddMonoidHom.mem_ker.mp hz
      simpa [P, map_sum] using hz0
    have hker_le : Nat.card (frobeniusTrace K p n).ker ≤ p ^ (n - 1) := by
      calc
        Nat.card (frobeniusTrace K p n).ker = ((frobeniusTrace K p n).ker : Set K).ncard := by
          rw [← Nat.card_coe_set_eq]
          rfl
        _ ≤ (P.rootSet K).ncard := Set.ncard_le_ncard hsub_root (rootSet_finite P K)
        _ ≤ P.natDegree := ncard_rootSet_le P K
        _ = p ^ (n - 1) := hP_deg
    have hrange_card : Nat.card (artinSchreierHom K p).range = p ^ (n - 1) :=
      natCard_range_artinSchreierHom p hcard
    have heq_set : ((artinSchreierHom K p).range : Set K) =
        ((frobeniusTrace K p n).ker : Set K) := by
      apply Set.eq_of_subset_of_ncard_le hle _ (Set.toFinite _)
      rw [← Nat.card_coe_set_eq, ← Nat.card_coe_set_eq]
      change Nat.card (frobeniusTrace K p n).ker ≤ Nat.card (artinSchreierHom K p).range
      rwa [hrange_card]
    have hx_ker : x ∈ ((frobeniusTrace K p n).ker : Set K) := htr
    rwa [← heq_set] at hx_ker

end FiniteFieldHilbert90

section SharpnessAndWitnesses

/-- Sharpness of `1 ≤ n` in `ExpChar.finite_frobeniusFixedSubring_of_pos`: at `n = 0`, the fixed
subring `TauCeti.frobeniusFixedSubring (ZMod p)[X] p 0` over the polynomial integral domain
`(ZMod p)[X]` is infinite. -/
theorem infinite_frobeniusFixedSubring_polynomial_zero (p : ℕ) [Fact p.Prime] :
    Infinite (TauCeti.frobeniusFixedSubring (ZMod p)[X] p 0) := by
  rw [TauCeti.frobeniusFixedSubring_zero]
  exact Infinite.of_injective
    (fun k : ℕ ↦ (⟨(X : (ZMod p)[X]) ^ k, trivial⟩ : (⊤ : Subring (ZMod p)[X])))
    fun a b hab ↦ by
      have hval : (X : (ZMod p)[X]) ^ a = X ^ b := congrArg Subtype.val hab
      simpa using congrArg Polynomial.natDegree hval

/-- Sharpness of `IsDomain` in `ExpChar.frobeniusFixedSubring_one_eq_range_castHom`: in the
reduced product ring `ZMod p × ZMod p` of characteristic `p`, every element is fixed by the first
Frobenius iterate. -/
@[simp]
theorem frobeniusFixedSubring_prod_zmod_one (p : ℕ) [Fact p.Prime] :
    TauCeti.frobeniusFixedSubring (ZMod p × ZMod p) p 1 = ⊤ := by
  ext ⟨a, b⟩
  simp [Prod.pow_def, ZMod.pow_card]

/-- In the non-domain `ZMod p × ZMod p`, `TauCeti.frobeniusFixedSubring (ZMod p × ZMod p) p 1` has
cardinality `p ^ 2` rather than `p`. -/
theorem natCard_frobeniusFixedSubring_prod_zmod_one (p : ℕ) [Fact p.Prime] :
    Nat.card (TauCeti.frobeniusFixedSubring (ZMod p × ZMod p) p 1) = p ^ 2 := by
  rw [frobeniusFixedSubring_prod_zmod_one]
  have heq : Nat.card (⊤ : Subring (ZMod p × ZMod p)) = Nat.card (ZMod p × ZMod p) :=
    Nat.card_congr Subring.topEquiv.toEquiv
  rw [heq, Nat.card_prod, Nat.card_zmod, sq]

/-- Non-vacuity and non-tautology witness over `ZMod 2`: `0` lies in the range of
`artinSchreierHom (ZMod 2) 2`, while `1` does not. -/
theorem range_artinSchreierHom_zmod_two_witness :
    (0 : ZMod 2) ∈ (artinSchreierHom (ZMod 2) 2).range ∧
      (1 : ZMod 2) ∉ (artinSchreierHom (ZMod 2) 2).range := by
  refine ⟨⟨0, by simp⟩, ?_⟩
  rw [mem_range_artinSchreierHom_iff_frobeniusTrace_eq_zero 2 (n := 1) (by simp)]
  simp

end SharpnessAndWitnesses

end ExpChar
