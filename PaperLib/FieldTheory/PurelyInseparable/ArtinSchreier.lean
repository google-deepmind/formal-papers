/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.FieldTheory.Galois.ArtinSchreier
public import Mathlib.FieldTheory.PerfectClosure
public import Mathlib.FieldTheory.PurelyInseparable.AdjoinPthRoots
public import Mathlib.FieldTheory.PurelyInseparable.Basic

/-!
# Invariance of the Artin–Schreier Cokernel under Purely Inseparable Extensions

This module establishes functoriality of the Artin–Schreier cokernel `Field.ArtinSchreierCoker k p`
under ring and algebra homomorphisms in prime characteristic `p`, proves its invariance under
purely inseparable field extensions (including the absolute `PerfectClosure k p`), and provides
non-vacuity and sharpness examples over `RatFunc (ZMod 2)` and `ZMod 2`. All results are proved
unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

1. **Functoriality of `Field.ArtinSchreierCoker`**: any ring homomorphism `φ : k →+* K` between
   fields of prime characteristic `p` induces an additive homomorphism `mapRingHom` and a
   `(ZMod p)`-linear map `mapLinearMap`, specializing along `algebraMap k K` to `mapAlg` and
   `mapAlgLinearMap`.
2. **Invariance under purely inseparable extensions**: when `K / k` is purely inseparable, any root
   in `K` of `Polynomial.artinSchreier p a` (`a : k`) is separable over `k` and hence lies in `k`
   by `IsPurelyInseparable.inseparable`, proving injectivity; conversely, every `b : K` satisfies
   `b ^ p ^ n ∈ k` for some `n` by `isPurelyInseparable_iff_pow_mem`, and telescoping via
   `ExpChar.artinSchreierHom_frobeniusTrace` places `b` in the same Artin–Schreier class as an
   element of `k`, proving surjectivity.
3. **Pure inseparability of `PerfectClosure`**: equips `PerfectClosure k p` with a scoped
   `k`-algebra structure via `PerfectClosure.of k p` (preventing global typeclass diamonds), proves
   `IsPurelyInseparable k (PerfectClosure k p)` from `PerfectClosure.mk_surjective` and
   `PerfectClosure.iterate_frobenius_mk`, and deduces invariance of `ArtinSchreierCoker` and
   `Field.IsArtinSchreierClosed` under passage to `PerfectClosure k p`.
4. **Non-vacuity and sharpness examples**: verifies that `artinSchreierCokerMk (RatFunc (ZMod 2))
   2 RatFunc.X ≠ 0` and maps under `algebraMapEquiv` to a nonzero class in
   `ArtinSchreierCoker (PerfectClosure (RatFunc (ZMod 2)) 2) 2` and in
   `ArtinSchreierCoker (AdjoinPthRoots (RatFunc (ZMod 2))) 2`, while separable and transcendental
   counterexamples over `ZMod 2` show that `IsPurelyInseparable` is necessary for both injectivity
   and surjectivity.

## Main definitions

* `Field.ArtinSchreierCoker.mapRingHom`, `Field.ArtinSchreierCoker.mapLinearMap`,
  `Field.ArtinSchreierCoker.mapAlg`, `Field.ArtinSchreierCoker.mapAlgLinearMap`: functorial
  additive and `(ZMod p)`-linear maps on `Field.ArtinSchreierCoker`.
* `Field.ArtinSchreierCoker.algebraMapEquiv`, `Field.ArtinSchreierCoker.algebraMapLinearEquiv`:
  canonical additive and `(ZMod p)`-linear isomorphisms of Artin–Schreier cokernels along a purely
  inseparable field extension.
* `PerfectClosure.algebra`, `PerfectClosure.instIsPurelyInseparable`: scoped `k`-algebra and
  `IsPurelyInseparable` instances on `PerfectClosure k p`.
* `PerfectClosure.artinSchreierCokerEquiv`, `PerfectClosure.artinSchreierCokerLinearEquiv`:
  canonical Artin–Schreier cokernel isomorphisms from `k` to `PerfectClosure k p`.

## Main results

* `Field.ArtinSchreierCoker.mapRingHom_mk`, `Field.ArtinSchreierCoker.mapRingHom_id`,
  `Field.ArtinSchreierCoker.mapRingHom_comp`, `Field.ArtinSchreierCoker.mapLinearMap_id`,
  `Field.ArtinSchreierCoker.mapLinearMap_comp`, `Field.ArtinSchreierCoker.mapAlg_self`,
  `Field.ArtinSchreierCoker.mapAlg_comp`: functoriality identities on `ArtinSchreierCoker`.
* `Field.ArtinSchreierCoker.mapAlg_injective_of_isPurelyInseparable`,
  `Field.ArtinSchreierCoker.mapAlg_surjective_of_isPurelyInseparable`,
  `Field.ArtinSchreierCoker.mapAlg_bijective_of_isPurelyInseparable`,
  `Field.ArtinSchreierCoker.subsingleton_iff_of_isPurelyInseparable`,
  `Field.isArtinSchreierClosed_iff_of_isPurelyInseparable`: invariance under purely inseparable
  extensions.
* `PerfectClosure.algebraMap_of_eq`, `PerfectClosure.isPurelyInseparable`,
  `PerfectClosure.isArtinSchreierClosed_iff`: pure inseparability and Artin–Schreier closedness
  equivalence for `PerfectClosure`.
* `Field.ArtinSchreierCoker.ratFunc_zmod_two_X_ne_zero`,
  `Field.ArtinSchreierCoker.nontrivial_ratFunc_zmod_two`,
  `PerfectClosure.algebraMapEquiv_ratFunc_zmod_two_X_ne_zero`,
  `AdjoinPthRoots.algebraMapEquiv_ratFunc_zmod_two_X_ne_zero`,
  `Field.ArtinSchreierCoker.not_injective_mapAlg_zmod_two_algebraicClosure`,
  `Field.ArtinSchreierCoker.not_surjective_mapAlg_zmod_two_ratFunc`: non-vacuity and sharpness
  examples.

## References

* [S. Lang, *Algebra*][serge_lang_algebra] (2002), 3rd ed., Graduate Texts in Mathematics, Springer
  New York, NY, Ch. V, §6 and Ch. VI, §6, doi:10.1007/978-1-4613-0041-0, ISBN 978-0-387-95385-4.
* [N. Bourbaki, *Algebra. II. Chapters 4--7*][bourbaki1981] (1990), Elements of Mathematics,
  Springer-Verlag, Berlin, Ch. V, ISBN 3-540-19375-8, MR1080964.
* Alexis Marin, *Une remarque sur l'invariant de Arf*, arXiv:2507.00890 (2025) (source licensed
  under CC0 1.0).

## Tags

Artin-Schreier theory, purely inseparable extension, perfect closure, field theory
-/

public section

open Polynomial

namespace Field

namespace ArtinSchreierCoker

/-! ### 1. Functoriality along Ring and Algebra Homomorphisms -/

section Functoriality

/-- Additive homomorphism `ArtinSchreierCoker k p →+ ArtinSchreierCoker K p` induced by a ring
homomorphism `φ : k →+* K` between fields of prime characteristic `p`. -/
@[expose] def mapRingHom (p : ℕ) [Fact p.Prime] {k K : Type*} [Field k] [Field K]
    [CharP k p] [CharP K p] (φ : k →+* K) :
    ArtinSchreierCoker k p →+ ArtinSchreierCoker K p :=
  QuotientAddGroup.map (ExpChar.artinSchreierHom k p).range
    (ExpChar.artinSchreierHom K p).range φ.toAddMonoidHom
    (by
      rintro _ ⟨y, rfl⟩
      exact ⟨φ y, (ExpChar.map_artinSchreierHom (R := k) (S := K) p φ y).symm⟩)

/-- Definitional unfolding of `Field.ArtinSchreierCoker.mapRingHom`. -/
theorem mapRingHom_def (p : ℕ) [Fact p.Prime] {k K : Type*} [Field k] [Field K]
    [CharP k p] [CharP K p] (φ : k →+* K) :
    mapRingHom p φ = QuotientAddGroup.map (ExpChar.artinSchreierHom k p).range
      (ExpChar.artinSchreierHom K p).range φ.toAddMonoidHom
      (fun _ ⟨y, hy⟩ ↦ ⟨φ y, hy ▸ (ExpChar.map_artinSchreierHom p φ y).symm⟩) :=
  rfl

/-- Evaluating `Field.ArtinSchreierCoker.mapRingHom p φ` on `artinSchreierCokerMk k p a` yields
`artinSchreierCokerMk K p (φ a)`. -/
@[simp, grind =]
theorem mapRingHom_mk (p : ℕ) [Fact p.Prime] {k K : Type*} [Field k] [Field K]
    [CharP k p] [CharP K p] (φ : k →+* K) (a : k) :
    mapRingHom p φ (artinSchreierCokerMk k p a) = artinSchreierCokerMk K p (φ a) :=
  rfl

/-- The identity ring homomorphism induces the identity additive endomorphism on
`Field.ArtinSchreierCoker k p`. -/
@[simp]
theorem mapRingHom_id (p : ℕ) [Fact p.Prime] (k : Type*) [Field k] [CharP k p] :
    mapRingHom p (RingHom.id k) = AddMonoidHom.id (ArtinSchreierCoker k p) := by
  ext x
  obtain ⟨a, rfl⟩ := artinSchreierCokerMk_surjective k p x
  simp

/-- `Field.ArtinSchreierCoker.mapRingHom` is functorial with respect to ring-homomorphism
composition. -/
theorem mapRingHom_comp (p : ℕ) [Fact p.Prime] {k K L : Type*} [Field k] [Field K] [Field L]
    [CharP k p] [CharP K p] [CharP L p] (ψ : K →+* L) (φ : k →+* K) :
    mapRingHom p (ψ.comp φ) = (mapRingHom p ψ).comp (mapRingHom p φ) := by
  ext x
  obtain ⟨a, rfl⟩ := artinSchreierCokerMk_surjective k p x
  simp

/-- `(ZMod p)`-linear upgrade of `Field.ArtinSchreierCoker.mapRingHom p φ`. -/
@[expose] def mapLinearMap (p : ℕ) [Fact p.Prime] {k K : Type*} [Field k] [Field K]
    [CharP k p] [CharP K p] (φ : k →+* K) :
    ArtinSchreierCoker k p →ₗ[ZMod p] ArtinSchreierCoker K p :=
  (mapRingHom p φ).toZModLinearMap p

/-- Definitional unfolding of `Field.ArtinSchreierCoker.mapLinearMap`. -/
theorem mapLinearMap_def (p : ℕ) [Fact p.Prime] {k K : Type*} [Field k] [Field K]
    [CharP k p] [CharP K p] (φ : k →+* K) :
    mapLinearMap p φ = (mapRingHom p φ).toZModLinearMap p :=
  rfl

/-- Pointwise evaluation of `Field.ArtinSchreierCoker.mapLinearMap p φ` agrees with
`Field.ArtinSchreierCoker.mapRingHom p φ`. -/
@[simp, grind =]
theorem mapLinearMap_apply (p : ℕ) [Fact p.Prime] {k K : Type*} [Field k] [Field K]
    [CharP k p] [CharP K p] (φ : k →+* K) (x : ArtinSchreierCoker k p) :
    mapLinearMap p φ x = mapRingHom p φ x :=
  rfl

/-- Evaluating `Field.ArtinSchreierCoker.mapLinearMap p φ` on `artinSchreierCokerMk k p a` yields
`artinSchreierCokerMk K p (φ a)`. -/
@[grind =]
theorem mapLinearMap_mk (p : ℕ) [Fact p.Prime] {k K : Type*} [Field k] [Field K]
    [CharP k p] [CharP K p] (φ : k →+* K) (a : k) :
    mapLinearMap p φ (artinSchreierCokerMk k p a) = artinSchreierCokerMk K p (φ a) :=
  rfl

/-- The identity ring homomorphism induces the identity `(ZMod p)`-linear map on
`Field.ArtinSchreierCoker k p`. -/
@[simp]
theorem mapLinearMap_id (p : ℕ) [Fact p.Prime] (k : Type*) [Field k] [CharP k p] :
    mapLinearMap p (RingHom.id k) = LinearMap.id := by
  ext x
  simp

/-- `Field.ArtinSchreierCoker.mapLinearMap` respects composition of ring homomorphisms. -/
theorem mapLinearMap_comp (p : ℕ) [Fact p.Prime] {k K L : Type*} [Field k] [Field K] [Field L]
    [CharP k p] [CharP K p] [CharP L p] (ψ : K →+* L) (φ : k →+* K) :
    mapLinearMap p (ψ.comp φ) = (mapLinearMap p ψ).comp (mapLinearMap p φ) := by
  ext x
  simp [mapRingHom_comp]

/-- Canonical additive homomorphism `ArtinSchreierCoker k p →+ ArtinSchreierCoker K p` induced by
`algebraMap k K`. -/
@[expose] def mapAlg (k K : Type*) (p : ℕ) [Fact p.Prime] [Field k] [Field K] [Algebra k K]
    [CharP k p] [CharP K p] : ArtinSchreierCoker k p →+ ArtinSchreierCoker K p :=
  mapRingHom p (algebraMap k K)

/-- Definitional unfolding of `Field.ArtinSchreierCoker.mapAlg`. -/
theorem mapAlg_def (k K : Type*) (p : ℕ) [Fact p.Prime] [Field k] [Field K] [Algebra k K]
    [CharP k p] [CharP K p] :
    mapAlg k K p = mapRingHom p (algebraMap k K) :=
  rfl

/-- Evaluating `Field.ArtinSchreierCoker.mapAlg k K p` on `artinSchreierCokerMk k p a` yields
`artinSchreierCokerMk K p (algebraMap k K a)`. -/
@[simp, grind =]
theorem mapAlg_mk (k K : Type*) (p : ℕ) [Fact p.Prime] [Field k] [Field K] [Algebra k K]
    [CharP k p] [CharP K p] (a : k) :
    mapAlg k K p (artinSchreierCokerMk k p a) = artinSchreierCokerMk K p (algebraMap k K a) :=
  rfl

/-- Canonical `(ZMod p)`-linear map `ArtinSchreierCoker k p →ₗ[ZMod p] ArtinSchreierCoker K p`
induced by `algebraMap k K`. -/
@[expose] def mapAlgLinearMap (k K : Type*) (p : ℕ) [Fact p.Prime] [Field k] [Field K] [Algebra k K]
    [CharP k p] [CharP K p] : ArtinSchreierCoker k p →ₗ[ZMod p] ArtinSchreierCoker K p :=
  mapLinearMap p (algebraMap k K)

/-- Definitional unfolding of `Field.ArtinSchreierCoker.mapAlgLinearMap`. -/
theorem mapAlgLinearMap_def (k K : Type*) (p : ℕ) [Fact p.Prime] [Field k] [Field K] [Algebra k K]
    [CharP k p] [CharP K p] :
    mapAlgLinearMap k K p = mapLinearMap p (algebraMap k K) :=
  rfl

/-- Pointwise evaluation of `Field.ArtinSchreierCoker.mapAlgLinearMap` agrees with
`Field.ArtinSchreierCoker.mapAlg`. -/
@[simp, grind =]
theorem mapAlgLinearMap_apply (k K : Type*) (p : ℕ) [Fact p.Prime] [Field k] [Field K] [Algebra k K]
    [CharP k p] [CharP K p] (x : ArtinSchreierCoker k p) :
    mapAlgLinearMap k K p x = mapAlg k K p x :=
  rfl

/-- Evaluating `Field.ArtinSchreierCoker.mapAlgLinearMap k K p` on `artinSchreierCokerMk k p a`
yields `artinSchreierCokerMk K p (algebraMap k K a)`. -/
@[grind =]
theorem mapAlgLinearMap_mk (k K : Type*) (p : ℕ) [Fact p.Prime] [Field k] [Field K] [Algebra k K]
    [CharP k p] [CharP K p] (a : k) :
    mapAlgLinearMap k K p (artinSchreierCokerMk k p a) =
      artinSchreierCokerMk K p (algebraMap k K a) :=
  rfl

/-- `Field.ArtinSchreierCoker.mapAlg` on `k / k` is the identity additive homomorphism. -/
@[simp]
theorem mapAlg_self (k : Type*) (p : ℕ) [Fact p.Prime] [Field k] [CharP k p] :
    mapAlg k k p = AddMonoidHom.id (ArtinSchreierCoker k p) := by
  rw [mapAlg_def, Algebra.algebraMap_self]
  exact mapRingHom_id p k

/-- `Field.ArtinSchreierCoker.mapAlg` is functorial along a scalar tower `k → K → L`. -/
theorem mapAlg_comp (k K L : Type*) (p : ℕ) [Fact p.Prime] [Field k] [Field K] [Field L]
    [Algebra k K] [Algebra K L] [Algebra k L] [IsScalarTower k K L]
    [CharP k p] [CharP K p] [CharP L p] :
    mapAlg k L p = (mapAlg K L p).comp (mapAlg k K p) := by
  rw [mapAlg_def, mapAlg_def, mapAlg_def, IsScalarTower.algebraMap_eq k K L]
  exact mapRingHom_comp p (algebraMap K L) (algebraMap k K)

end Functoriality

/-! ### 2. Invariance under Purely Inseparable Field Extensions -/

section PurelyInseparableInvariance

/-- **Injectivity of `Field.ArtinSchreierCoker.mapAlg` under purely inseparable extensions**:
if `K / k` is purely inseparable in prime characteristic `p`, any root in `K` of
`Polynomial.artinSchreier p a` (`a : k`) is separable over `k` and hence lies in `k`. -/
theorem mapAlg_injective_of_isPurelyInseparable (k K : Type*) (p : ℕ) [Fact p.Prime]
    [Field k] [Field K] [Algebra k K] [CharP k p] [CharP K p] [IsPurelyInseparable k K] :
    Function.Injective (mapAlg k K p) := by
  rw [injective_iff_map_eq_zero]
  intro q hq
  obtain ⟨a, rfl⟩ := artinSchreierCokerMk_surjective k p q
  rw [mapAlg_mk, artinSchreierCokerMk_eq_zero_iff] at hq
  obtain ⟨x, hx⟩ := hq
  have haeval : aeval x (artinSchreier p a) = 0 :=
    (aeval_artinSchreier_eq_zero_iff p a x).mpr hx
  have hsep : IsSeparable k x :=
    (separable_artinSchreier p a).of_dvd (minpoly.dvd k x haeval)
  obtain ⟨y, hy⟩ := IsPurelyInseparable.inseparable k x hsep
  rw [artinSchreierCokerMk_eq_zero_iff]
  refine ⟨y, (algebraMap k K).injective ?_⟩
  rw [map_sub, map_pow, hy, hx]

/-- **Surjectivity of `Field.ArtinSchreierCoker.mapAlg` under purely inseparable extensions**:
if `K / k` is purely inseparable in prime characteristic `p`, every `b : K` has `b ^ p ^ n` in
`k` for some `n`, and telescoping via `ExpChar.artinSchreierHom_frobeniusTrace` equates the
Artin–Schreier class of `b` with that of an element of `k`. -/
theorem mapAlg_surjective_of_isPurelyInseparable (k K : Type*) (p : ℕ) [Fact p.Prime]
    [Field k] [Field K] [Algebra k K] [CharP k p] [CharP K p] [IsPurelyInseparable k K] :
    Function.Surjective (mapAlg k K p) := by
  intro q
  obtain ⟨b, rfl⟩ := artinSchreierCokerMk_surjective K p q
  obtain ⟨n, a, ha⟩ := (isPurelyInseparable_iff_pow_mem k p).mp inferInstance b
  refine ⟨artinSchreierCokerMk k p a, ?_⟩
  rw [mapAlg_mk, ← sub_eq_zero, ← map_sub, ha, ← ExpChar.iterateArtinSchreierHom_apply,
    ← ExpChar.artinSchreierHom_frobeniusTrace, artinSchreierCokerMk_artinSchreierHom]

/-- **Bijectivity of `Field.ArtinSchreierCoker.mapAlg` under purely inseparable extensions**. -/
theorem mapAlg_bijective_of_isPurelyInseparable (k K : Type*) (p : ℕ) [Fact p.Prime]
    [Field k] [Field K] [Algebra k K] [CharP k p] [CharP K p] [IsPurelyInseparable k K] :
    Function.Bijective (mapAlg k K p) :=
  ⟨mapAlg_injective_of_isPurelyInseparable k K p, mapAlg_surjective_of_isPurelyInseparable k K p⟩

/-- **Canonical additive isomorphism `ArtinSchreierCoker k p ≃+ ArtinSchreierCoker K p`** for any
purely inseparable field extension `K / k` of prime characteristic `p`. -/
@[expose] noncomputable def algebraMapEquiv (k K : Type*) (p : ℕ) [Fact p.Prime] [Field k] [Field K]
    [Algebra k K] [CharP k p] [CharP K p] [IsPurelyInseparable k K] :
    ArtinSchreierCoker k p ≃+ ArtinSchreierCoker K p :=
  AddEquiv.ofBijective (mapAlg k K p) (mapAlg_bijective_of_isPurelyInseparable k K p)

/-- Definitional unfolding of `Field.ArtinSchreierCoker.algebraMapEquiv`. -/
theorem algebraMapEquiv_def (k K : Type*) (p : ℕ) [Fact p.Prime] [Field k] [Field K]
    [Algebra k K] [CharP k p] [CharP K p] [IsPurelyInseparable k K] :
    algebraMapEquiv k K p =
      AddEquiv.ofBijective (mapAlg k K p) (mapAlg_bijective_of_isPurelyInseparable k K p) :=
  rfl

/-- Pointwise evaluation of `Field.ArtinSchreierCoker.algebraMapEquiv k K p` agrees with
`Field.ArtinSchreierCoker.mapAlg k K p`. -/
@[simp, grind =]
theorem algebraMapEquiv_apply (k K : Type*) (p : ℕ) [Fact p.Prime] [Field k] [Field K]
    [Algebra k K] [CharP k p] [CharP K p] [IsPurelyInseparable k K]
    (x : ArtinSchreierCoker k p) :
    algebraMapEquiv k K p x = mapAlg k K p x :=
  rfl

/-- Evaluating `Field.ArtinSchreierCoker.algebraMapEquiv k K p` on `artinSchreierCokerMk k p a`
yields `artinSchreierCokerMk K p (algebraMap k K a)`. -/
@[grind =]
theorem algebraMapEquiv_mk (k K : Type*) (p : ℕ) [Fact p.Prime] [Field k] [Field K]
    [Algebra k K] [CharP k p] [CharP K p] [IsPurelyInseparable k K] (a : k) :
    algebraMapEquiv k K p (artinSchreierCokerMk k p a) =
      artinSchreierCokerMk K p (algebraMap k K a) :=
  rfl

/-- Applying `(Field.ArtinSchreierCoker.algebraMapEquiv k K p).symm` to the class of
`algebraMap k K a` recovers `artinSchreierCokerMk k p a`. -/
@[simp, grind =]
theorem algebraMapEquiv_symm_mk_algebraMap (k K : Type*) (p : ℕ) [Fact p.Prime] [Field k] [Field K]
    [Algebra k K] [CharP k p] [CharP K p] [IsPurelyInseparable k K] (a : k) :
    (algebraMapEquiv k K p).symm (artinSchreierCokerMk K p (algebraMap k K a)) =
      artinSchreierCokerMk k p a :=
  (algebraMapEquiv k K p).symm_apply_eq.mpr (algebraMapEquiv_mk k K p a).symm

/-- **Canonical `(ZMod p)`-linear isomorphism `ArtinSchreierCoker k p ≃ₗ[ZMod p]
ArtinSchreierCoker K p`** for any purely inseparable field extension `K / k` of prime
characteristic `p`. -/
@[expose] noncomputable def algebraMapLinearEquiv (k K : Type*) (p : ℕ) [Fact p.Prime] [Field k]
    [Field K] [Algebra k K] [CharP k p] [CharP K p] [IsPurelyInseparable k K] :
    ArtinSchreierCoker k p ≃ₗ[ZMod p] ArtinSchreierCoker K p where
  __ := mapAlgLinearMap k K p
  invFun := (algebraMapEquiv k K p).symm
  left_inv := (algebraMapEquiv k K p).left_inv
  right_inv := (algebraMapEquiv k K p).right_inv

/-- Definitional characterization of `Field.ArtinSchreierCoker.algebraMapLinearEquiv` in terms of
its underlying linear map and inverse. -/
theorem algebraMapLinearEquiv_def (k K : Type*) (p : ℕ) [Fact p.Prime] [Field k] [Field K]
    [Algebra k K] [CharP k p] [CharP K p] [IsPurelyInseparable k K] :
    (algebraMapLinearEquiv k K p).toLinearMap = mapAlgLinearMap k K p :=
  rfl

/-- Pointwise evaluation of `Field.ArtinSchreierCoker.algebraMapLinearEquiv k K p` agrees with
`Field.ArtinSchreierCoker.mapAlg k K p`. -/
@[simp, grind =]
theorem algebraMapLinearEquiv_apply (k K : Type*) (p : ℕ) [Fact p.Prime] [Field k] [Field K]
    [Algebra k K] [CharP k p] [CharP K p] [IsPurelyInseparable k K]
    (x : ArtinSchreierCoker k p) :
    algebraMapLinearEquiv k K p x = mapAlg k K p x :=
  rfl

/-- Inverse evaluation of `Field.ArtinSchreierCoker.algebraMapLinearEquiv k K p` agrees with
`(Field.ArtinSchreierCoker.algebraMapEquiv k K p).symm`. -/
@[simp, grind =]
theorem algebraMapLinearEquiv_symm_apply (k K : Type*) (p : ℕ) [Fact p.Prime] [Field k] [Field K]
    [Algebra k K] [CharP k p] [CharP K p] [IsPurelyInseparable k K]
    (y : ArtinSchreierCoker K p) :
    (algebraMapLinearEquiv k K p).symm y = (algebraMapEquiv k K p).symm y :=
  rfl

/-- Evaluating `Field.ArtinSchreierCoker.algebraMapLinearEquiv k K p` on
`artinSchreierCokerMk k p a` yields `artinSchreierCokerMk K p (algebraMap k K a)`. -/
@[grind =]
theorem algebraMapLinearEquiv_mk (k K : Type*) (p : ℕ) [Fact p.Prime] [Field k] [Field K]
    [Algebra k K] [CharP k p] [CharP K p] [IsPurelyInseparable k K] (a : k) :
    algebraMapLinearEquiv k K p (artinSchreierCokerMk k p a) =
      artinSchreierCokerMk K p (algebraMap k K a) :=
  rfl

/-- Along a purely inseparable field extension `K / k` of prime characteristic `p`,
`ArtinSchreierCoker k p` is trivial if and only if `ArtinSchreierCoker K p` is trivial. -/
theorem subsingleton_iff_of_isPurelyInseparable (k K : Type*) (p : ℕ) [Fact p.Prime]
    [Field k] [Field K] [Algebra k K] [CharP k p] [CharP K p] [IsPurelyInseparable k K] :
    Subsingleton (ArtinSchreierCoker k p) ↔ Subsingleton (ArtinSchreierCoker K p) :=
  (algebraMapEquiv k K p).toEquiv.subsingleton_congr

end PurelyInseparableInvariance

end ArtinSchreierCoker

/-- **Invariance of Artin–Schreier closedness under purely inseparable extensions**: if `K / k` is
purely inseparable in prime characteristic `p`, then `k` is Artin–Schreier closed if and only if
`K` is Artin–Schreier closed. -/
theorem isArtinSchreierClosed_iff_of_isPurelyInseparable (k K : Type*) (p : ℕ) [Fact p.Prime]
    [Field k] [Field K] [Algebra k K] [CharP k p] [CharP K p] [IsPurelyInseparable k K] :
    IsArtinSchreierClosed k ↔ IsArtinSchreierClosed K := by
  rw [isArtinSchreierClosed_iff_surjective_artinSchreierHom k p,
    isArtinSchreierClosed_iff_surjective_artinSchreierHom K p,
    ← AddMonoidHom.range_eq_top, ← AddMonoidHom.range_eq_top,
    ← QuotientAddGroup.subsingleton_iff, ← QuotientAddGroup.subsingleton_iff,
    ← artinSchreierCoker_def, ← artinSchreierCoker_def]
  exact ArtinSchreierCoker.subsingleton_iff_of_isPurelyInseparable k K p

end Field

/-! ### 3. Pure Inseparability and Artin–Schreier Cokernel Invariance for `PerfectClosure` -/

namespace PerfectClosure

/-- Scoped `k`-algebra structure on `PerfectClosure k p` induced by `PerfectClosure.of k p`,
scoped to `namespace PerfectClosure` to avoid global typeclass diamonds. -/
scoped instance algebra (k : Type*) [Field k] (p : ℕ) [Fact p.Prime] [CharP k p] :
    Algebra k (PerfectClosure k p) :=
  (PerfectClosure.of k p).toAlgebra

/-- Over the scoped `k`-algebra structure on `PerfectClosure k p`, `algebraMap k
(PerfectClosure k p)` coincides with `PerfectClosure.of k p`. -/
theorem algebraMap_of_eq (k : Type*) [Field k] (p : ℕ) [Fact p.Prime] [CharP k p] :
    algebraMap k (PerfectClosure k p) = PerfectClosure.of k p :=
  rfl

/-- **Pure inseparability of the absolute perfect closure**: for any field `k` of prime
characteristic `p`, `PerfectClosure k p` is purely inseparable over `k` via `PerfectClosure.of`. -/
theorem isPurelyInseparable (k : Type*) [Field k] (p : ℕ) [Fact p.Prime] [CharP k p] :
    let _ := (PerfectClosure.of k p).toAlgebra
    IsPurelyInseparable k (PerfectClosure k p) := by
  let _ : Algebra k (PerfectClosure k p) := (PerfectClosure.of k p).toAlgebra
  refine (isPurelyInseparable_iff_pow_mem k p).mpr fun z ↦ ?_
  obtain ⟨⟨n, x⟩, rfl⟩ := PerfectClosure.mk_surjective k p z
  refine ⟨n, x, ?_⟩
  change PerfectClosure.of k p x = (PerfectClosure.mk k p (n, x)) ^ p ^ n
  rw [← PerfectClosure.iterate_frobenius_mk k p n x, iterate_frobenius]

/-- Scoped `IsPurelyInseparable k (PerfectClosure k p)` instance accompanying
`PerfectClosure.algebra`. -/
scoped instance instIsPurelyInseparable (k : Type*) [Field k] (p : ℕ) [Fact p.Prime] [CharP k p] :
    IsPurelyInseparable k (PerfectClosure k p) :=
  isPurelyInseparable k p

/-- **Canonical additive isomorphism `ArtinSchreierCoker k p ≃+ ArtinSchreierCoker
(PerfectClosure k p) p`** from `k` to its perfect closure in prime characteristic `p`. -/
@[expose] noncomputable def artinSchreierCokerEquiv (k : Type*) [Field k] (p : ℕ)
    [Fact p.Prime] [CharP k p] :
    Field.ArtinSchreierCoker k p ≃+ Field.ArtinSchreierCoker (PerfectClosure k p) p :=
  Field.ArtinSchreierCoker.algebraMapEquiv k (PerfectClosure k p) p

/-- Definitional unfolding of `PerfectClosure.artinSchreierCokerEquiv`. -/
theorem artinSchreierCokerEquiv_def (k : Type*) [Field k] (p : ℕ) [Fact p.Prime] [CharP k p] :
    artinSchreierCokerEquiv k p =
      Field.ArtinSchreierCoker.algebraMapEquiv k (PerfectClosure k p) p :=
  rfl

/-- `PerfectClosure.artinSchreierCokerEquiv k p` sends `artinSchreierCokerMk k p a` to
`artinSchreierCokerMk (PerfectClosure k p) p (PerfectClosure.of k p a)`. -/
@[simp, grind =]
theorem artinSchreierCokerEquiv_mk (k : Type*) [Field k] (p : ℕ) [Fact p.Prime] [CharP k p]
    (a : k) :
    artinSchreierCokerEquiv k p (Field.artinSchreierCokerMk k p a) =
      Field.artinSchreierCokerMk (PerfectClosure k p) p (PerfectClosure.of k p a) :=
  rfl

/-- Applying `(PerfectClosure.artinSchreierCokerEquiv k p).symm` to the class of
`PerfectClosure.of k p a` recovers `artinSchreierCokerMk k p a`. -/
@[simp, grind =]
theorem artinSchreierCokerEquiv_symm_mk_of (k : Type*) [Field k] (p : ℕ)
    [Fact p.Prime] [CharP k p] (a : k) :
    (artinSchreierCokerEquiv k p).symm
        (Field.artinSchreierCokerMk (PerfectClosure k p) p (PerfectClosure.of k p a)) =
      Field.artinSchreierCokerMk k p a :=
  Field.ArtinSchreierCoker.algebraMapEquiv_symm_mk_algebraMap k (PerfectClosure k p) p a

/-- **Canonical `(ZMod p)`-linear isomorphism `ArtinSchreierCoker k p ≃ₗ[ZMod p]
ArtinSchreierCoker (PerfectClosure k p) p`** from `k` to its perfect closure. -/
@[expose] noncomputable def artinSchreierCokerLinearEquiv (k : Type*) [Field k] (p : ℕ)
    [Fact p.Prime] [CharP k p] :
    Field.ArtinSchreierCoker k p ≃ₗ[ZMod p] Field.ArtinSchreierCoker (PerfectClosure k p) p :=
  Field.ArtinSchreierCoker.algebraMapLinearEquiv k (PerfectClosure k p) p

/-- Definitional unfolding of `PerfectClosure.artinSchreierCokerLinearEquiv`. -/
theorem artinSchreierCokerLinearEquiv_def (k : Type*) [Field k] (p : ℕ)
    [Fact p.Prime] [CharP k p] :
    artinSchreierCokerLinearEquiv k p =
      Field.ArtinSchreierCoker.algebraMapLinearEquiv k (PerfectClosure k p) p :=
  rfl

/-- Pointwise evaluation of `PerfectClosure.artinSchreierCokerLinearEquiv` agrees with
`PerfectClosure.artinSchreierCokerEquiv`. -/
@[simp, grind =]
theorem artinSchreierCokerLinearEquiv_apply (k : Type*) [Field k] (p : ℕ)
    [Fact p.Prime] [CharP k p] (x : Field.ArtinSchreierCoker k p) :
    artinSchreierCokerLinearEquiv k p x = artinSchreierCokerEquiv k p x :=
  rfl

/-- Inverse evaluation of `PerfectClosure.artinSchreierCokerLinearEquiv` agrees with
`(PerfectClosure.artinSchreierCokerEquiv k p).symm`. -/
@[simp, grind =]
theorem artinSchreierCokerLinearEquiv_symm_apply (k : Type*) [Field k] (p : ℕ)
    [Fact p.Prime] [CharP k p] (y : Field.ArtinSchreierCoker (PerfectClosure k p) p) :
    (artinSchreierCokerLinearEquiv k p).symm y = (artinSchreierCokerEquiv k p).symm y :=
  rfl

/-- A field `k` of prime characteristic `p` is Artin–Schreier closed if and only if its perfect
closure `PerfectClosure k p` is Artin–Schreier closed. -/
theorem isArtinSchreierClosed_iff (k : Type*) [Field k] (p : ℕ) [Fact p.Prime] [CharP k p] :
    Field.IsArtinSchreierClosed k ↔ Field.IsArtinSchreierClosed (PerfectClosure k p) :=
  Field.isArtinSchreierClosed_iff_of_isPurelyInseparable k (PerfectClosure k p) p

end PerfectClosure

/-! ### 4. Concrete Non-Vacuity and Hypothesis-Sharpness Examples -/

section Examples

namespace Field.ArtinSchreierCoker

/-- Over `RatFunc (ZMod 2)`, the class of `RatFunc.X` in `Field.ArtinSchreierCoker` is nonzero.
-/
theorem ratFunc_zmod_two_X_ne_zero :
    artinSchreierCokerMk (RatFunc (ZMod 2)) 2 RatFunc.X ≠ 0 := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  simpa using (RatFunc.linearIndependent_artinSchreierCokerMk (ZMod 2) 2).ne_zero 0

/-- `Field.ArtinSchreierCoker (RatFunc (ZMod 2)) 2` is nontrivial. -/
theorem nontrivial_ratFunc_zmod_two : Nontrivial (ArtinSchreierCoker (RatFunc (ZMod 2)) 2) :=
  ⟨⟨artinSchreierCokerMk (RatFunc (ZMod 2)) 2 RatFunc.X, 0, ratFunc_zmod_two_X_ne_zero⟩⟩

/-- **Sharpness of `IsPurelyInseparable` for injectivity**: the map `mapAlg` from `ZMod 2` to
the algebraically closed (separable-containing) extension `AlgebraicClosure (ZMod 2)` is not
injective, sending the nonzero class of `1` to `0`. -/
theorem not_injective_mapAlg_zmod_two_algebraicClosure :
    let _ : CharP (AlgebraicClosure (ZMod 2)) 2 :=
      charP_of_injective_algebraMap (algebraMap (ZMod 2) (AlgebraicClosure (ZMod 2))).injective 2
    ¬ Function.Injective (mapAlg (ZMod 2) (AlgebraicClosure (ZMod 2)) 2) := by
  intro _ hinj
  have h1_ne : artinSchreierCokerMk (ZMod 2) 2 (1 : ZMod 2) ≠ 0 := by
    intro h0
    obtain ⟨x, hx⟩ := (artinSchreierCokerMk_eq_zero_iff 2 (1 : ZMod 2)).mp h0
    fin_cases x <;> exact absurd hx (by decide)
  have h1_map : mapAlg (ZMod 2) (AlgebraicClosure (ZMod 2)) 2
      (artinSchreierCokerMk (ZMod 2) 2 1) = 0 := by
    rw [mapAlg_mk, map_one, artinSchreierCokerMk_eq_zero_iff]
    exact (isArtinSchreierClosed_iff_charP (AlgebraicClosure (ZMod 2))).mp
      (isArtinSchreierClosed_algebraicClosure (ZMod 2)) 2 Nat.prime_two inferInstance 1
  exact h1_ne (hinj (h1_map.trans (map_zero _).symm))

/-- **Sharpness of `IsPurelyInseparable` for surjectivity**: the map `mapAlg` from `ZMod 2` to
the transcendental extension `RatFunc (ZMod 2)` is not surjective. -/
theorem not_surjective_mapAlg_zmod_two_ratFunc :
    ¬ Function.Surjective (mapAlg (ZMod 2) (RatFunc (ZMod 2)) 2) := by
  intro hsurj
  choose pre hpre using fun i : Fin 3 ↦
    hsurj (artinSchreierCokerMk (RatFunc (ZMod 2)) 2 (RatFunc.X ^ (i.val * 2 + 1)))
  choose c hc using fun i : Fin 3 ↦ artinSchreierCokerMk_surjective (ZMod 2) 2 (pre i)
  have hcard : Fintype.card (ZMod 2) < Fintype.card (Fin 3) := by simp
  obtain ⟨i, j, hij, hcij⟩ := Fintype.exists_ne_map_eq_of_card_lt c hcard
  have hpre_eq : pre i = pre j := by rw [← hc i, ← hc j, hcij]
  have hmk_eq : artinSchreierCokerMk (RatFunc (ZMod 2)) 2 (RatFunc.X ^ (i.val * 2 + 1)) =
      artinSchreierCokerMk (RatFunc (ZMod 2)) 2 (RatFunc.X ^ (j.val * 2 + 1)) := by
    rw [← hpre i, ← hpre j, hpre_eq]
  have hval := (RatFunc.linearIndependent_artinSchreierCokerMk (ZMod 2) 2).injective hmk_eq
  exact hij (Fin.ext (by omega))

end Field.ArtinSchreierCoker

private lemma algebraMapEquiv_ratFunc_zmod_two_X_ne_zero_of
    (K : Type*) [Field K] [Algebra (RatFunc (ZMod 2)) K] [CharP K 2]
    [IsPurelyInseparable (RatFunc (ZMod 2)) K] :
    Field.ArtinSchreierCoker.algebraMapEquiv (RatFunc (ZMod 2)) K 2
        (Field.artinSchreierCokerMk (RatFunc (ZMod 2)) 2 RatFunc.X) =
      Field.artinSchreierCokerMk K 2 (algebraMap (RatFunc (ZMod 2)) K RatFunc.X) ∧
      Field.artinSchreierCokerMk K 2 (algebraMap (RatFunc (ZMod 2)) K RatFunc.X) ≠ 0 := by
  have heq := Field.ArtinSchreierCoker.algebraMapEquiv_mk (RatFunc (ZMod 2)) K 2 RatFunc.X
  refine ⟨heq, fun h0 ↦ Field.ArtinSchreierCoker.ratFunc_zmod_two_X_ne_zero ?_⟩
  rw [← heq] at h0
  exact (Field.ArtinSchreierCoker.algebraMapEquiv (RatFunc (ZMod 2)) K 2).injective
    (h0.trans (map_zero _).symm)

namespace PerfectClosure

open scoped PerfectClosure in
/-- **Non-vacuity example for `PerfectClosure`**: over `RatFunc (ZMod 2)`, `algebraMapEquiv` maps
the nonzero Artin–Schreier class of `RatFunc.X` to the nonzero class of
`PerfectClosure.of (RatFunc (ZMod 2)) 2 RatFunc.X` in the perfect closure's cokernel. -/
theorem algebraMapEquiv_ratFunc_zmod_two_X_ne_zero :
    Field.ArtinSchreierCoker.algebraMapEquiv (RatFunc (ZMod 2))
        (PerfectClosure (RatFunc (ZMod 2)) 2) 2
        (Field.artinSchreierCokerMk (RatFunc (ZMod 2)) 2 RatFunc.X) =
      Field.artinSchreierCokerMk (PerfectClosure (RatFunc (ZMod 2)) 2) 2
        (PerfectClosure.of (RatFunc (ZMod 2)) 2 RatFunc.X) ∧
      Field.artinSchreierCokerMk (PerfectClosure (RatFunc (ZMod 2)) 2) 2
        (PerfectClosure.of (RatFunc (ZMod 2)) 2 RatFunc.X) ≠ 0 ∧
      Nontrivial (Field.ArtinSchreierCoker (PerfectClosure (RatFunc (ZMod 2)) 2) 2) := by
  have ⟨heq, hne⟩ :=
    algebraMapEquiv_ratFunc_zmod_two_X_ne_zero_of (PerfectClosure (RatFunc (ZMod 2)) 2)
  exact ⟨heq, hne, ⟨⟨_, 0, hne⟩⟩⟩

end PerfectClosure

/-- **Non-vacuity example for `AdjoinPthRoots`**: over `RatFunc (ZMod 2)`, `algebraMapEquiv`
maps the nonzero Artin–Schreier class of `RatFunc.X` to the nonzero class of
`algebraMap (RatFunc (ZMod 2)) (AdjoinPthRoots (RatFunc (ZMod 2))) RatFunc.X`. -/
theorem AdjoinPthRoots.algebraMapEquiv_ratFunc_zmod_two_X_ne_zero :
    let _ : CharP (AdjoinPthRoots (RatFunc (ZMod 2))) 2 :=
      charP_of_injective_algebraMap
        (algebraMap (RatFunc (ZMod 2)) (AdjoinPthRoots (RatFunc (ZMod 2)))).injective 2
    Field.ArtinSchreierCoker.algebraMapEquiv (RatFunc (ZMod 2))
        (AdjoinPthRoots (RatFunc (ZMod 2))) 2
        (Field.artinSchreierCokerMk (RatFunc (ZMod 2)) 2 RatFunc.X) =
      Field.artinSchreierCokerMk (AdjoinPthRoots (RatFunc (ZMod 2))) 2
        (algebraMap (RatFunc (ZMod 2)) (AdjoinPthRoots (RatFunc (ZMod 2))) RatFunc.X) ∧
      Field.artinSchreierCokerMk (AdjoinPthRoots (RatFunc (ZMod 2))) 2
        (algebraMap (RatFunc (ZMod 2)) (AdjoinPthRoots (RatFunc (ZMod 2))) RatFunc.X) ≠ 0 := by
  let _ : CharP (AdjoinPthRoots (RatFunc (ZMod 2))) 2 :=
    charP_of_injective_algebraMap
      (algebraMap (RatFunc (ZMod 2)) (AdjoinPthRoots (RatFunc (ZMod 2)))).injective 2
  exact algebraMapEquiv_ratFunc_zmod_two_X_ne_zero_of (AdjoinPthRoots (RatFunc (ZMod 2)))

end Examples
