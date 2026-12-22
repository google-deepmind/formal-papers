/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Algebra.OreExtension.PseudoDifferential
public import Mathlib.Algebra.DualNumber
public import Mathlib.Data.ZMod.Basic
public import Mathlib.RingTheory.Binomial

import Mathlib.Algebra.Polynomial.Derivation
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Ring
import TauCeti.RingTheory.Derivation.Basic

/-!
# Pseudo-Differential Calculus, Adler's Residue Theorem, and Second-Order Square Roots

This module develops the differential calculus of formal pseudo-differential operators
`PseudoDifferential.PseudoDiffOp D` over a commutative `R`-algebra `A` with derivation
`D : Derivation R A A`:

1. **Coefficientwise derivations and differential algebra pushforward**:
   `mapDeriv T` applies `T : Derivation R A A` coefficientwise on `PseudoDiffOp D`, acting as a
   derivation on `PseudoDiffOp D` whenever `⁅D, T⁆ = 0` (`mapDeriv_mul`, `mapDeriv_pow`,
   `mapDeriv_lie`), alongside the polynomial-operator counterpart `oreMapDeriv` on
   `TauCeti.OreExtension` (`toPseudoDiffOp_oreMapDeriv`, `oreMapDeriv_mul`, `oreMapDeriv_lie`)
   and the functorial pushforward `mapAlgHom` along differential algebra homomorphisms.
2. **Formal residue and Adler's commutator theorem**:
   `residue P := P.coeff (-1)` and the explicit finite bilinear differential pairing
   `residueLieAntideriv D P Q` satisfy Adler's residue identity
   `apply_residueLieAntideriv : D (residueLieAntideriv D P Q) = residue ⁅P, Q⁆`
   over every commutative `R`-algebra `A` (`BinomialRing ℤ`, no `[Algebra ℚ A]` required).
3. **Unique formal square root of `D^2 + u`**:
   over any `ℚ`-algebra `A`, `sqrtSecondOrder D u` constructs the unique formal pseudo-differential
   operator `P` with leading term `D^1` satisfying `P ^ 2 = dPow 2 + C u`
   (`sqrtSecondOrder_sq`, `sqrtSecondOrder_unique`), together with its first negative-order
   coefficients, `mapDeriv_sqrtSecondOrder`, `mapDeriv_sqrtSecondOrder_eq_lie`,
   `mapAlgHom_sqrtSecondOrder`, and base-case and characteristic-`2` sharpness theorems.

## Main declarations

* `PseudoDifferential.mapDeriv`, `PseudoDifferential.coeff_mapDeriv`,
  `PseudoDifferential.mapDeriv_mul`, `PseudoDifferential.mapDeriv_pow`,
  `PseudoDifferential.mapDeriv_lie`.
* `PseudoDifferential.oreMapDeriv`, `PseudoDifferential.toPseudoDiffOp_oreMapDeriv`,
  `PseudoDifferential.oreMapDeriv_mul`, `PseudoDifferential.oreMapDeriv_lie`.
* `PseudoDifferential.mapAlgHom`, `PseudoDifferential.coeff_mapAlgHom`.
* `PseudoDifferential.residue`, `PseudoDifferential.residueAntiderivHalf`,
  `PseudoDifferential.residueLieAntideriv`, `PseudoDifferential.apply_residueLieAntideriv`.
* `PseudoDifferential.sqrtTrunc`, `PseudoDifferential.sqrtSecondOrder`,
  `PseudoDifferential.sqrtSecondOrder_sq`, `PseudoDifferential.sqrtSecondOrder_unique`,
  `PseudoDifferential.mapDeriv_sqrtSecondOrder`,
  `PseudoDifferential.mapDeriv_sqrtSecondOrder_eq_lie`,
  `PseudoDifferential.mapAlgHom_sqrtSecondOrder`.
* `PseudoDifferential.polynomialDeriv_sqrtSecondOrder_coeff_neg_one`,
  `PseudoDifferential.exists_ne_zero_sq_eq_dPow_two_of_two_eq_zero`.

## References

* Matteo Casati, Danda Zhang, *Multidimensional Integrable Deformations of Integrable PDEs*,
  arXiv:2305.08449 (2023) (source licensed under CC0 1.0).
-/

public section

namespace PseudoDifferential

open HahnSeries PseudoDiffOp

section

variable {R A : Type*} [CommRing R] [CommRing A] [Algebra R A] {D : Derivation R A A}

private theorem iterate_deriv_comm_of_lie {T : Derivation R A A} (hDT : ⁅D, T⁆ = 0)
    (k : ℕ) (a : A) :
    T ((D : A → A)^[k] a) = (D : A → A)^[k] (T a) := by
  have h1 : ∀ x : A, T (D x) = D (T x) := fun x ↦
    (sub_eq_zero.mp (Derivation.congr_fun hDT x)).symm
  induction k generalizing a with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', h1, ih]

private theorem mapDeriv_support_bddBelow (T : Derivation R A A) (P : PseudoDiffOp D) :
    BddBelow (Function.support fun w : ℤ ↦ T (P.toLaurent.coeff w)) := by
  refine ⟨-P.upperBound, fun w hw ↦ ?_⟩
  rw [Function.mem_support] at hw
  by_contra hlt
  have h0 : P.coeff (-w) = 0 := PseudoDiffOp.coeff_eq_zero_of_upperBound_lt (by omega)
  have h1 : P.toLaurent.coeff w = 0 := by simpa [PseudoDiffOp.coeff_def] using h0
  exact hw (by rw [h1, map_zero])

/-- Coefficientwise action of a derivation `T : Derivation R A A` on `PseudoDiffOp D`, sending
`∑ a_n D^n` to `∑ T(a_n) D^n`. -/
noncomputable def mapDeriv (T : Derivation R A A) : PseudoDiffOp D →ₗ[R] PseudoDiffOp D where
  toFun P :=
    ⟨HahnSeries.ofSuppBddBelow (fun w ↦ T (P.toLaurent.coeff w)) (mapDeriv_support_bddBelow T P)⟩
  map_add' P Q := by
    apply PseudoDiffOp.ext
    intro n
    simp [PseudoDiffOp.coeff_def, HahnSeries.coeff_ofSuppBddBelow]
  map_smul' r P := by
    apply PseudoDiffOp.ext
    intro n
    rw [PseudoDiffOp.coeff_def, coeff_smul, PseudoDiffOp.coeff_def]
    dsimp only
    rw [HahnSeries.coeff_ofSuppBddBelow, HahnSeries.coeff_ofSuppBddBelow,
      ← PseudoDiffOp.coeff_def, ← PseudoDiffOp.coeff_def, coeff_smul]
    exact (T.toLinearMap).map_smul r (P.coeff n)

/-- Coefficient formula for `mapDeriv T P`: `(mapDeriv T P).coeff n = T (P.coeff n)`. -/
@[simp]
theorem coeff_mapDeriv (T : Derivation R A A) (P : PseudoDiffOp D) (n : ℤ) :
    (mapDeriv T P).coeff n = T (P.coeff n) := by
  change (HahnSeries.ofSuppBddBelow _ (mapDeriv_support_bddBelow T P)).coeff (-n) =
    T (P.toLaurent.coeff (-n))
  rw [HahnSeries.coeff_ofSuppBddBelow]

@[simp]
theorem mapDeriv_C (T : Derivation R A A) (a : A) :
    mapDeriv T (C (D := D) a) = C (T a) := by
  ext n
  rw [coeff_mapDeriv, coeff_C, coeff_C]
  split_ifs
  · rfl
  · exact map_zero T

@[simp]
theorem mapDeriv_dPow (T : Derivation R A A) (k : ℤ) :
    mapDeriv T (dPow (D := D) k) = 0 := by
  ext n
  rw [coeff_mapDeriv, coeff_dPow, coeff_zero]
  split_ifs
  · exact Derivation.map_one_eq_zero T
  · exact map_zero T

theorem mapDeriv_d (T : Derivation R A A) :
    mapDeriv T (d (D := D)) = 0 :=
  mapDeriv_dPow T 1

@[simp]
theorem mapDeriv_posPartOp (T : Derivation R A A) (P : PseudoDiffOp D) :
    mapDeriv T (posPartOp P) = posPartOp (mapDeriv T P) := by
  ext n
  rw [coeff_mapDeriv, coeff_posPartOp, coeff_posPartOp, coeff_mapDeriv]
  split_ifs
  · rfl
  · exact map_zero T

@[simp]
theorem mapDeriv_negPartOp (T : Derivation R A A) (P : PseudoDiffOp D) :
    mapDeriv T (negPartOp P) = negPartOp (mapDeriv T P) := by
  ext n
  rw [coeff_mapDeriv, coeff_negPartOp, coeff_negPartOp, coeff_mapDeriv]
  split_ifs
  · rfl
  · exact map_zero T

/-- When `T` commutes with `D` (`⁅D, T⁆ = 0`), `mapDeriv T` satisfies the Leibniz rule on
`PseudoDiffOp D`: `mapDeriv T (P * Q) = mapDeriv T P * Q + P * mapDeriv T Q`. -/
theorem mapDeriv_mul {T : Derivation R A A} (hDT : ⁅D, T⁆ = 0)
    (P Q : PseudoDiffOp D) :
    mapDeriv T (P * Q) = mapDeriv T P * Q + P * mapDeriv T Q := by
  ext r
  have hP : ∀ m, P.upperBound < m → P.coeff m = 0 := fun _ hm ↦
    PseudoDiffOp.coeff_eq_zero_of_upperBound_lt hm
  have hQ : ∀ n, Q.upperBound < n → Q.coeff n = 0 := fun _ hn ↦
    PseudoDiffOp.coeff_eq_zero_of_upperBound_lt hn
  have hTP : ∀ m, P.upperBound < m → (mapDeriv T P).coeff m = 0 := fun m hm ↦ by
    rw [coeff_mapDeriv, hP m hm, map_zero]
  have hTQ : ∀ n, Q.upperBound < n → (mapDeriv T Q).coeff n = 0 := fun n hn ↦ by
    rw [coeff_mapDeriv, hQ n hn, map_zero]
  rw [coeff_mapDeriv, coeff_add, coeff_mul_eq_sum hP hQ, coeff_mul_eq_sum hTP hQ,
    coeff_mul_eq_sum hP hTQ, map_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [map_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  rw [map_zsmul, Derivation.leibniz, iterate_deriv_comm_of_lie hDT,
    ← smul_add, coeff_mapDeriv, coeff_mapDeriv]
  simp only [smul_eq_mul]
  congr 1
  ring

/-- Leibniz rule for `mapDeriv T` on powers `P ^ n` when `⁅D, T⁆ = 0`. -/
theorem mapDeriv_pow {T : Derivation R A A} (hDT : ⁅D, T⁆ = 0)
    (P : PseudoDiffOp D) (n : ℕ) :
    mapDeriv T (P ^ n) = ∑ i ∈ Finset.range n, P ^ i * mapDeriv T P * P ^ (n - 1 - i) := by
  induction n with
  | zero =>
    rw [pow_zero, Finset.range_zero, Finset.sum_empty]
    ext r
    rw [coeff_mapDeriv, coeff_one, coeff_zero]
    split_ifs
    · exact Derivation.map_one_eq_zero T
    · exact map_zero T
  | succ n ih =>
    rw [pow_succ, mapDeriv_mul hDT, ih, Finset.sum_mul, Finset.sum_range_succ]
    refine congrArg₂ (· + ·) ?_ ?_
    · refine Finset.sum_congr rfl fun i hi ↦ ?_
      rw [Finset.mem_range] at hi
      rw [mul_assoc, ← pow_succ, show n - 1 - i + 1 = n - i by omega,
        show n + 1 - 1 - i = n - i by omega]
    · rw [Nat.add_sub_cancel, Nat.sub_self, pow_zero, mul_one]

/-- `mapDeriv T` is a Lie derivation on `PseudoDiffOp D` when `⁅D, T⁆ = 0`. -/
theorem mapDeriv_lie {T : Derivation R A A} (hDT : ⁅D, T⁆ = 0)
    (P Q : PseudoDiffOp D) :
    mapDeriv T ⁅P, Q⁆ = ⁅mapDeriv T P, Q⁆ + ⁅P, mapDeriv T Q⁆ := by
  rw [Ring.lie_def, Ring.lie_def, Ring.lie_def, map_sub, mapDeriv_mul hDT, mapDeriv_mul hDT]
  abel

/-- Coefficientwise action of `T : Derivation R A A` on the polynomial differential operator Ore
extension `TauCeti.OreExtension (AlgHom.id R A) D.toSigmaDerivation`. -/
noncomputable def oreMapDeriv (T : Derivation R A A) :
    TauCeti.OreExtension (AlgHom.id R A) D.toSigmaDerivation →ₗ[R]
      TauCeti.OreExtension (AlgHom.id R A) D.toSigmaDerivation where
  toFun p := ⟨p.toFinsupp.mapRange T (map_zero T)⟩
  map_add' p q := by
    apply TauCeti.OreExtension.ext
    intro n
    simp [TauCeti.OreExtension.coeff_def, TauCeti.OreExtension.toFinsupp_add]
  map_smul' r p := by
    apply TauCeti.OreExtension.ext
    intro n
    simp only [RingHom.id_apply, TauCeti.OreExtension.coeff_def,
      TauCeti.OreExtension.toFinsupp_smul, FunLike.coe_smul, Pi.smul_apply,
      Finsupp.mapRange_apply]
    exact (T.toLinearMap).map_smul r (p.toFinsupp n)

@[simp]
theorem coeff_oreMapDeriv (T : Derivation R A A)
    (p : TauCeti.OreExtension (AlgHom.id R A) D.toSigmaDerivation) (n : ℕ) :
    (oreMapDeriv T p).coeff n = T (p.coeff n) := by
  rw [TauCeti.OreExtension.coeff_def, TauCeti.OreExtension.coeff_def]
  rfl

@[simp]
theorem oreMapDeriv_C (T : Derivation R A A) (a : A) :
    oreMapDeriv T (TauCeti.OreExtension.C (σ := AlgHom.id R A) (δ := D.toSigmaDerivation) a) =
      TauCeti.OreExtension.C (T a) := by
  apply TauCeti.OreExtension.ext
  intro n
  rw [coeff_oreMapDeriv, TauCeti.OreExtension.coeff_C, TauCeti.OreExtension.coeff_C]
  split_ifs
  · rfl
  · exact map_zero T

@[simp]
theorem oreMapDeriv_X (T : Derivation R A A) :
    oreMapDeriv T (TauCeti.OreExtension.X (σ := AlgHom.id R A) (δ := D.toSigmaDerivation)) = 0 := by
  apply TauCeti.OreExtension.ext
  intro n
  rw [coeff_oreMapDeriv, TauCeti.OreExtension.coeff_X, TauCeti.OreExtension.coeff_zero]
  split_ifs
  · exact Derivation.map_one_eq_zero T
  · exact map_zero T

@[simp]
theorem oreMapDeriv_monomial (T : Derivation R A A) (n : ℕ) (a : A) :
    oreMapDeriv T
        (TauCeti.OreExtension.monomial (σ := AlgHom.id R A) (δ := D.toSigmaDerivation) n a) =
      TauCeti.OreExtension.monomial n (T a) := by
  apply TauCeti.OreExtension.ext
  intro m
  rw [coeff_oreMapDeriv, TauCeti.OreExtension.coeff_monomial,
    TauCeti.OreExtension.coeff_monomial]
  split_ifs
  · rfl
  · exact map_zero T

/-- `toPseudoDiffOp` intertwines `oreMapDeriv T` and `mapDeriv T`. -/
theorem toPseudoDiffOp_oreMapDeriv (T : Derivation R A A)
    (p : TauCeti.OreExtension (AlgHom.id R A) D.toSigmaDerivation) :
    toPseudoDiffOp (D := D) (oreMapDeriv T p) = mapDeriv T (toPseudoDiffOp p) := by
  ext r
  rw [coeff_toPseudoDiffOp, coeff_mapDeriv, coeff_toPseudoDiffOp]
  split_ifs
  · rw [coeff_oreMapDeriv]
  · exact (map_zero T).symm

/-- `posPart` intertwines `mapDeriv T` and `oreMapDeriv T`. -/
theorem posPart_mapDeriv (T : Derivation R A A) (P : PseudoDiffOp D) :
    posPart (mapDeriv T P) = oreMapDeriv T (posPart P) := by
  ext n
  rw [coeff_posPart, coeff_mapDeriv, coeff_oreMapDeriv, coeff_posPart]

/-- When `⁅D, T⁆ = 0`, `oreMapDeriv T` satisfies the Leibniz rule on the differential operator
Ore extension. -/
theorem oreMapDeriv_mul {T : Derivation R A A} (hDT : ⁅D, T⁆ = 0)
    (p q : TauCeti.OreExtension (AlgHom.id R A) D.toSigmaDerivation) :
    oreMapDeriv T (p * q) = oreMapDeriv T p * q + p * oreMapDeriv T q := by
  apply toPseudoDiffOp_injective (D := D)
  rw [toPseudoDiffOp_oreMapDeriv, map_mul, mapDeriv_mul hDT, map_add, map_mul, map_mul,
    toPseudoDiffOp_oreMapDeriv, toPseudoDiffOp_oreMapDeriv]

/-- When `⁅D, T⁆ = 0`, `oreMapDeriv T` is a Lie derivation on the differential operator Ore
extension. -/
theorem oreMapDeriv_lie {T : Derivation R A A} (hDT : ⁅D, T⁆ = 0)
    (p q : TauCeti.OreExtension (AlgHom.id R A) D.toSigmaDerivation) :
    oreMapDeriv T ⁅p, q⁆ = ⁅oreMapDeriv T p, q⁆ + ⁅p, oreMapDeriv T q⁆ := by
  rw [Ring.lie_def, Ring.lie_def, Ring.lie_def, map_sub, oreMapDeriv_mul hDT, oreMapDeriv_mul hDT]
  abel

section

variable {B : Type*} [CommRing B] [Algebra R B] {E : Derivation R B B}

private theorem mapAlgHom_support_bddBelow (f : A →ₐ[R] B) (P : PseudoDiffOp D) :
    BddBelow (Function.support fun w : ℤ ↦ f (P.toLaurent.coeff w)) := by
  refine ⟨-P.upperBound, fun w hw ↦ ?_⟩
  rw [Function.mem_support] at hw
  by_contra hlt
  have h0 : P.coeff (-w) = 0 := PseudoDiffOp.coeff_eq_zero_of_upperBound_lt (by omega)
  have h1 : P.toLaurent.coeff w = 0 := by simpa [PseudoDiffOp.coeff_def] using h0
  exact hw (by rw [h1, map_zero])

private theorem iterate_deriv_pushforward (f : A →ₐ[R] B) (hf : ∀ a : A, f (D a) = E (f a))
    (k : ℕ) (a : A) :
    f ((D : A → A)^[k] a) = (E : B → B)^[k] (f a) := by
  induction k generalizing a with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', hf, ih]

/-- Functorial pushforward `PseudoDiffOp D →ₐ[R] PseudoDiffOp E` along an `R`-algebra
homomorphism `f : A →ₐ[R] B` intertwining the derivations `D` and `E`. -/
noncomputable def mapAlgHom (f : A →ₐ[R] B) (hf : ∀ a : A, f (D a) = E (f a)) :
    PseudoDiffOp D →ₐ[R] PseudoDiffOp E where
  toFun P :=
    ⟨HahnSeries.ofSuppBddBelow (fun w ↦ f (P.toLaurent.coeff w)) (mapAlgHom_support_bddBelow f P)⟩
  map_one' := by
    apply PseudoDiffOp.ext
    intro n
    change f ((1 : PseudoDiffOp D).coeff n) = (1 : PseudoDiffOp E).coeff n
    rw [coeff_one, coeff_one]
    split_ifs
    · exact map_one f
    · exact map_zero f
  map_mul' P Q := by
    apply PseudoDiffOp.ext
    intro r
    have hP : ∀ m, P.upperBound < m → P.coeff m = 0 := fun _ hm ↦
      PseudoDiffOp.coeff_eq_zero_of_upperBound_lt hm
    have hQ : ∀ n, Q.upperBound < n → Q.coeff n = 0 := fun _ hn ↦
      PseudoDiffOp.coeff_eq_zero_of_upperBound_lt hn
    have hfP : ∀ m, P.upperBound < m → f (P.coeff m) = 0 := fun m hm ↦ by
      rw [hP m hm, map_zero]
    have hfQ : ∀ n, Q.upperBound < n → f (Q.coeff n) = 0 := fun n hn ↦ by
      rw [hQ n hn, map_zero]
    change f ((P * Q).coeff r) =
      (⟨HahnSeries.ofSuppBddBelow (fun w ↦ f (P.toLaurent.coeff w))
        (mapAlgHom_support_bddBelow f P)⟩ *
      ⟨HahnSeries.ofSuppBddBelow (fun w ↦ f (Q.toLaurent.coeff w))
        (mapAlgHom_support_bddBelow f Q)⟩ : PseudoDiffOp E).coeff r
    rw [coeff_mul_eq_sum hP hQ, coeff_mul_eq_sum hfP hfQ, map_sum]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [map_sum]
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    rw [map_zsmul, map_mul, iterate_deriv_pushforward f hf]
    rfl
  map_zero' := by
    apply PseudoDiffOp.ext
    intro n
    change f ((0 : PseudoDiffOp D).coeff n) = (0 : PseudoDiffOp E).coeff n
    rw [coeff_zero, coeff_zero, map_zero]
  map_add' P Q := by
    apply PseudoDiffOp.ext
    intro n
    change f ((P + Q).coeff n) = f (P.coeff n) + f (Q.coeff n)
    rw [coeff_add, map_add]
  commutes' r := by
    apply PseudoDiffOp.ext
    intro n
    change f ((algebraMap R (PseudoDiffOp D) r).coeff n) =
      (algebraMap R (PseudoDiffOp E) r).coeff n
    rw [coeff_algebraMap, coeff_algebraMap]
    split_ifs
    · exact f.commutes r
    · exact map_zero f

/-- Coefficient formula for `mapAlgHom`: `(mapAlgHom f hf P).coeff n = f (P.coeff n)`. -/
@[simp]
theorem coeff_mapAlgHom (f : A →ₐ[R] B) (hf : ∀ a : A, f (D a) = E (f a))
    (P : PseudoDiffOp D) (n : ℤ) :
    (mapAlgHom f hf P).coeff n = f (P.coeff n) := by
  change (HahnSeries.ofSuppBddBelow _ (mapAlgHom_support_bddBelow f P)).coeff (-n) =
    f (P.toLaurent.coeff (-n))
  rw [HahnSeries.coeff_ofSuppBddBelow]

@[simp]
theorem mapAlgHom_C (f : A →ₐ[R] B) (hf : ∀ a : A, f (D a) = E (f a)) (a : A) :
    mapAlgHom f hf (C (D := D) a) = C (f a) := by
  ext n
  rw [coeff_mapAlgHom, coeff_C, coeff_C]
  split_ifs
  · rfl
  · exact map_zero f

@[simp]
theorem mapAlgHom_dPow (f : A →ₐ[R] B) (hf : ∀ a : A, f (D a) = E (f a)) (k : ℤ) :
    mapAlgHom f hf (dPow (D := D) k) = dPow k := by
  ext n
  rw [coeff_mapAlgHom, coeff_dPow, coeff_dPow]
  split_ifs
  · exact map_one f
  · exact map_zero f

theorem mapAlgHom_d (f : A →ₐ[R] B) (hf : ∀ a : A, f (D a) = E (f a)) :
    mapAlgHom f hf (d (D := D)) = d :=
  mapAlgHom_dPow f hf 1

@[simp]
theorem mapAlgHom_posPartOp (f : A →ₐ[R] B) (hf : ∀ a : A, f (D a) = E (f a))
    (P : PseudoDiffOp D) :
    mapAlgHom f hf (posPartOp P) = posPartOp (mapAlgHom f hf P) := by
  ext n
  rw [coeff_mapAlgHom, coeff_posPartOp, coeff_posPartOp, coeff_mapAlgHom]
  split_ifs
  · rfl
  · exact map_zero f

@[simp]
theorem mapAlgHom_negPartOp (f : A →ₐ[R] B) (hf : ∀ a : A, f (D a) = E (f a))
    (P : PseudoDiffOp D) :
    mapAlgHom f hf (negPartOp P) = negPartOp (mapAlgHom f hf P) := by
  ext n
  rw [coeff_mapAlgHom, coeff_negPartOp, coeff_negPartOp, coeff_mapAlgHom]
  split_ifs
  · rfl
  · exact map_zero f

/-- `mapAlgHom` intertwines the Ore-extension differential operator embeddings. -/
theorem mapAlgHom_toPseudoDiffOp (f : A →ₐ[R] B) (hf : ∀ a : A, f (D a) = E (f a))
    (p : TauCeti.OreExtension (AlgHom.id R A) D.toSigmaDerivation) :
    mapAlgHom f hf (toPseudoDiffOp (D := D) p) =
      toPseudoDiffOp (D := E)
        (TauCeti.OreExtension.mapAlgHom f (fun _ ↦ rfl) (fun a ↦ by
          change f (D a) = E (f a)
          exact hf a) p) := by
  have hcompat :
      (mapAlgHom f hf).comp (toPseudoDiffOp (D := D)) =
        (toPseudoDiffOp (D := E)).comp
          (TauCeti.OreExtension.mapAlgHom f (fun _ ↦ rfl) (fun a ↦ hf a)) := by
    apply TauCeti.OreExtension.algHom_ext
    · intro a
      rw [AlgHom.comp_apply, AlgHom.comp_apply, toPseudoDiffOp_C, mapAlgHom_C]
      erw [TauCeti.OreExtension.mapAlgHom_C]
      rw [toPseudoDiffOp_C]
    · rw [AlgHom.comp_apply, AlgHom.comp_apply, toPseudoDiffOp_X, mapAlgHom_d]
      erw [TauCeti.OreExtension.mapAlgHom_X]
      rw [toPseudoDiffOp_X]
  exact AlgHom.congr_fun hcompat p

end

end

section

variable {R A : Type*} [CommRing R] [CommRing A] [Algebra R A] {D : Derivation R A A}

/-- Formal Adler residue `residue P := P.coeff (-1)` of a pseudo-differential operator `P`. -/
@[expose] def residue (P : PseudoDiffOp D) : A :=
  P.coeff (-1)

theorem residue_def (P : PseudoDiffOp D) : residue P = P.coeff (-1) :=
  rfl

@[simp]
theorem residue_zero : residue (0 : PseudoDiffOp D) = 0 := by
  rw [residue_def, coeff_zero]

@[simp]
theorem residue_one : residue (1 : PseudoDiffOp D) = 0 := by
  rw [residue_def, coeff_one]
  simp

@[simp]
theorem residue_add (P Q : PseudoDiffOp D) :
    residue (P + Q) = residue P + residue Q :=
  coeff_add P Q (-1)

@[simp]
theorem residue_neg (P : PseudoDiffOp D) : residue (-P) = -residue P :=
  coeff_neg P (-1)

@[simp]
theorem residue_sub (P Q : PseudoDiffOp D) :
    residue (P - Q) = residue P - residue Q :=
  coeff_sub P Q (-1)

@[simp]
theorem residue_smul {S : Type*} [SMulZeroClass S A] (s : S) (P : PseudoDiffOp D) :
    residue (s • P) = s • residue P :=
  coeff_smul s P (-1)

@[simp]
theorem residue_C (a : A) : residue (C (D := D) a) = 0 := by
  rw [residue_def, coeff_C]
  simp

@[simp]
theorem residue_dPow (k : ℤ) : residue (dPow (D := D) k) = if k = -1 then 1 else 0 := by
  rw [residue_def, coeff_dPow]
  by_cases h : k = -1 <;> simp [h, Ne.symm]

@[simp]
theorem residue_posPartOp (P : PseudoDiffOp D) : residue (posPartOp P) = 0 := by
  rw [residue_def, coeff_posPartOp]
  simp

@[simp]
theorem residue_negPartOp (P : PseudoDiffOp D) : residue (negPartOp P) = residue P := by
  rw [residue_def, coeff_negPartOp, residue_def]
  simp

@[simp]
theorem residue_toPseudoDiffOp
    (p : TauCeti.OreExtension (AlgHom.id R A) D.toSigmaDerivation) :
    residue (toPseudoDiffOp (D := D) p) = 0 :=
  coeff_toPseudoDiffOp_of_neg p (by omega)

@[simp]
theorem residue_mapDeriv (T : Derivation R A A) (P : PseudoDiffOp D) :
    residue (mapDeriv T P) = T (residue P) :=
  coeff_mapDeriv T P (-1)

@[simp]
theorem residue_mapAlgHom {B : Type*} [CommRing B] [Algebra R B] {E : Derivation R B B}
    (f : A →ₐ[R] B) (hf : ∀ a : A, f (D a) = E (f a)) (P : PseudoDiffOp D) :
    residue (mapAlgHom f hf P) = f (residue P) :=
  coeff_mapAlgHom f hf P (-1)

/-- One-sided differential pairing entering Adler's explicit antiderivative for `residue ⁅P, Q⁆`. -/
noncomputable def residueAntiderivHalf (D : Derivation R A A) (P Q : PseudoDiffOp D) : A :=
  ∑ m ∈ Finset.Icc 0 P.upperBound, ∑ q ∈ Finset.Icc 1 m,
    Ring.choose m (m - q + 1).toNat •
      ∑ j ∈ Finset.range (m - q + 1).toNat,
        (-1 : ℤ) ^ j • ((D : A → A)^[j] (P.coeff m) *
          (D : A → A)^[(m - q + 1).toNat - 1 - j] (Q.coeff (-q)))

theorem residueAntiderivHalf_def (D : Derivation R A A) (P Q : PseudoDiffOp D) :
    residueAntiderivHalf D P Q =
      ∑ m ∈ Finset.Icc 0 P.upperBound, ∑ q ∈ Finset.Icc 1 m,
        Ring.choose m (m - q + 1).toNat •
          ∑ j ∈ Finset.range (m - q + 1).toNat,
            (-1 : ℤ) ^ j • ((D : A → A)^[j] (P.coeff m) *
              (D : A → A)^[(m - q + 1).toNat - 1 - j] (Q.coeff (-q))) := by
  rfl

/-- Explicit antiderivative `residueLieAntideriv D P Q` satisfying
`D (residueLieAntideriv D P Q) = residue ⁅P, Q⁆`. -/
noncomputable def residueLieAntideriv (D : Derivation R A A) (P Q : PseudoDiffOp D) : A :=
  residueAntiderivHalf D P Q - residueAntiderivHalf D Q P

theorem residueLieAntideriv_def (D : Derivation R A A) (P Q : PseudoDiffOp D) :
    residueLieAntideriv D P Q = residueAntiderivHalf D P Q - residueAntiderivHalf D Q P := by
  rfl

@[simp]
theorem residueLieAntideriv_self (D : Derivation R A A) (P : PseudoDiffOp D) :
    residueLieAntideriv D P P = 0 := by
  rw [residueLieAntideriv_def, sub_self]

theorem residueLieAntideriv_neg (D : Derivation R A A) (P Q : PseudoDiffOp D) :
    residueLieAntideriv D Q P = -residueLieAntideriv D P Q := by
  rw [residueLieAntideriv_def, residueLieAntideriv_def, neg_sub]

theorem residueAntiderivHalf_toPseudoDiffOp_right (D : Derivation R A A) (P : PseudoDiffOp D)
    (q : TauCeti.OreExtension (AlgHom.id R A) D.toSigmaDerivation) :
    residueAntiderivHalf D P (toPseudoDiffOp (D := D) q) = 0 := by
  rw [residueAntiderivHalf_def]
  refine Finset.sum_eq_zero fun m _ ↦ Finset.sum_eq_zero fun k hk ↦ ?_
  rw [Finset.mem_Icc] at hk
  have hneg : (toPseudoDiffOp (D := D) q).coeff (-k) = 0 :=
    coeff_toPseudoDiffOp_of_neg q (by omega)
  have hzero : ∀ j : ℕ, (D : A → A)^[j] ((toPseudoDiffOp (D := D) q).coeff (-k)) = 0 := by
    intro j
    rw [hneg]
    induction j with
    | zero => rfl
    | succ j ih => simp [Function.iterate_succ_apply', ih]
  simp [hzero]

private theorem residueAntiderivHalf_eq_sum_of_bound (D : Derivation R A A)
    (P Q : PseudoDiffOp D) {M : ℤ} (hM : ∀ m, M < m → P.coeff m = 0) :
    residueAntiderivHalf D P Q =
      ∑ m ∈ Finset.Icc 0 M, ∑ q ∈ Finset.Icc 1 m,
        Ring.choose m (m - q + 1).toNat •
          ∑ j ∈ Finset.range (m - q + 1).toNat,
            (-1 : ℤ) ^ j • ((D : A → A)^[j] (P.coeff m) *
              (D : A → A)^[(m - q + 1).toNat - 1 - j] (Q.coeff (-q))) := by
  rw [residueAntiderivHalf_def]
  have hsub : ∀ N₁ N₂ : ℤ,
      (∀ m, N₁ < m → P.coeff m = 0) → (∀ m, N₂ < m → P.coeff m = 0) →
      (∑ m ∈ Finset.Icc 0 N₁, ∑ q ∈ Finset.Icc 1 m,
        Ring.choose m (m - q + 1).toNat •
          ∑ j ∈ Finset.range (m - q + 1).toNat,
            (-1 : ℤ) ^ j • ((D : A → A)^[j] (P.coeff m) *
              (D : A → A)^[(m - q + 1).toNat - 1 - j] (Q.coeff (-q)))) =
      (∑ m ∈ Finset.Icc 0 (max N₁ N₂), ∑ q ∈ Finset.Icc 1 m,
        Ring.choose m (m - q + 1).toNat •
          ∑ j ∈ Finset.range (m - q + 1).toNat,
            (-1 : ℤ) ^ j • ((D : A → A)^[j] (P.coeff m) *
              (D : A → A)^[(m - q + 1).toNat - 1 - j] (Q.coeff (-q)))) := by
    intro N₁ N₂ hN₁ _
    refine Finset.sum_subset (Finset.Icc_subset_Icc_right (le_max_left _ _)) fun m _ hm ↦ ?_
    rw [Finset.mem_Icc, not_and, not_le] at hm
    by_cases hm0 : 0 ≤ m
    · have hm1 : P.coeff m = 0 := hN₁ m (hm hm0)
      have hzero : ∀ j : ℕ, (D : A → A)^[j] (P.coeff m) = 0 := by
        intro j
        rw [hm1]
        induction j with
        | zero => rfl
        | succ j ih => simp [Function.iterate_succ_apply', ih]
      simp [hzero]
    · rw [Finset.Icc_eq_empty_of_lt (by omega), Finset.sum_empty]
  have h1 := hsub P.upperBound M
    (fun _ hm ↦ PseudoDiffOp.coeff_eq_zero_of_upperBound_lt hm) hM
  have h2 := hsub M P.upperBound hM
    (fun _ hm ↦ PseudoDiffOp.coeff_eq_zero_of_upperBound_lt hm)
  rw [h1, h2, max_comm]

theorem residueLieAntideriv_mapAlgHom {B : Type*} [CommRing B] [Algebra R B]
    {E : Derivation R B B} (f : A →ₐ[R] B) (hf : ∀ a : A, f (D a) = E (f a))
    (P Q : PseudoDiffOp D) :
    f (residueLieAntideriv D P Q) =
      residueLieAntideriv E (mapAlgHom f hf P) (mapAlgHom f hf Q) := by
  have hhalf (X Y : PseudoDiffOp D) :
      f (residueAntiderivHalf D X Y) =
        residueAntiderivHalf E (mapAlgHom f hf X) (mapAlgHom f hf Y) := by
    rw [residueAntiderivHalf_def,
      residueAntiderivHalf_eq_sum_of_bound E (mapAlgHom f hf X) (mapAlgHom f hf Y)
        (M := X.upperBound) fun m hm ↦ by
          rw [coeff_mapAlgHom, PseudoDiffOp.coeff_eq_zero_of_upperBound_lt hm, map_zero]]
    rw [map_sum]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [map_sum]
    refine Finset.sum_congr rfl fun q _ ↦ ?_
    rw [map_zsmul, map_sum]
    refine congrArg _ (Finset.sum_congr rfl fun j _ ↦ ?_)
    rw [map_zsmul, map_mul, coeff_mapAlgHom, coeff_mapAlgHom]
    have hiter : ∀ (k : ℕ) (a : A), f ((D : A → A)^[k] a) = (E : B → B)^[k] (f a) := by
      intro k a
      induction k generalizing a with
      | zero => rfl
      | succ k ih => rw [Function.iterate_succ_apply', Function.iterate_succ_apply', hf, ih]
    rw [hiter, hiter]
  rw [residueLieAntideriv_def, residueLieAntideriv_def, map_sub, hhalf P Q, hhalf Q P]

private theorem negOnePow_natCast_zsmul {M : Type*} [AddCommGroup M] (s : ℕ) (x : M) :
    (s : ℤ).negOnePow • x = (-1 : ℤ) ^ s • x := by
  rw [Units.smul_def, Int.negOnePow_def, zpow_natCast, Units.val_pow_eq_pow_val,
    Units.val_neg, Units.val_one]

private theorem deriv_alt_leibniz_sum (D : Derivation R A A) (a b : A) {s : ℕ} (_hs : 1 ≤ s) :
    D (∑ j ∈ Finset.range s,
      (-1 : ℤ) ^ j • ((D : A → A)^[j] a * (D : A → A)^[s - 1 - j] b)) =
      a * (D : A → A)^[s] b - (-1 : ℤ) ^ s • ((D : A → A)^[s] a * b) := by
  let f : ℕ → A := fun j ↦ (-1 : ℤ) ^ j • ((D : A → A)^[j] a * (D : A → A)^[s - j] b)
  have hf :
      ∑ j ∈ Finset.range s, (f j - f (j + 1)) =
        D (∑ j ∈ Finset.range s,
          (-1 : ℤ) ^ j • ((D : A → A)^[j] a * (D : A → A)^[s - 1 - j] b)) := by
    rw [map_sum]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    rw [Finset.mem_range] at hj
    have hsub1 : s - j = (s - 1 - j) + 1 := by omega
    have hsub2 : s - (j + 1) = s - 1 - j := by omega
    dsimp only [f]
    rw [hsub1, hsub2, Function.iterate_succ_apply' (D : A → A),
      Function.iterate_succ_apply' (D : A → A), pow_succ, mul_neg_one, neg_smul, sub_neg_eq_add,
      map_zsmul, Derivation.leibniz, smul_eq_mul, smul_eq_mul, smul_add,
      mul_comm ((D : A → A)^[s - 1 - j] b)]
  rw [← hf, Finset.sum_range_sub' f s]
  dsimp only [f]
  simp only [pow_zero, one_zsmul, Function.iterate_zero_apply, Nat.sub_zero, Nat.sub_self]

private theorem deriv_residueAntiderivHalf (D : Derivation R A A)
    (P Q : PseudoDiffOp D) (M : ℤ) (hM : ∀ m, M < m → P.coeff m = 0) :
    D (residueAntiderivHalf D P Q) =
      ∑ m ∈ Finset.Icc 0 M, ∑ q ∈ Finset.Icc 1 m,
        (Ring.choose m (m - q + 1).toNat • (P.coeff m * (D : A → A)^[(m - q + 1).toNat]
          (Q.coeff (-q))) -
        Ring.choose (-q) (m - q + 1).toNat • (Q.coeff (-q) * (D : A → A)^[(m - q + 1).toNat]
          (P.coeff m))) := by
  rw [residueAntiderivHalf_eq_sum_of_bound D P Q hM, map_sum]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [map_sum]
  refine Finset.sum_congr rfl fun q hq ↦ ?_
  rw [Finset.mem_Icc] at hq
  have hs : 1 ≤ (m - q + 1).toNat := by omega
  rw [map_zsmul, deriv_alt_leibniz_sum D (P.coeff m) (Q.coeff (-q)) hs, smul_sub]
  congr 1
  have hneg :
      Ring.choose (-q) (m - q + 1).toNat =
        ((m - q + 1).toNat : ℤ).negOnePow • Ring.choose m (m - q + 1).toNat := by
    rw [Ring.choose_neg]
    congr 2
    omega
  rw [hneg, smul_assoc, negOnePow_natCast_zsmul, mul_comm (Q.coeff (-q)),
    ← mul_smul, ← mul_smul, mul_comm]

private theorem residue_mul_eq_split (D : Derivation R A A) (P Q : PseudoDiffOp D)
    {M N : ℤ} (hM0 : 0 ≤ M) (hN0 : 0 ≤ N)
    (hP : ∀ m, M < m → P.coeff m = 0) (hQ : ∀ n, N < n → Q.coeff n = 0) :
    (P * Q).coeff (-1) =
      (∑ m ∈ Finset.Icc 0 M, ∑ q ∈ Finset.Icc 1 m,
        Ring.choose m (m - q + 1).toNat •
          (P.coeff m * (D : A → A)^[(m - q + 1).toNat] (Q.coeff (-q)))) +
      (∑ m ∈ Finset.Icc 0 M, P.coeff m * Q.coeff (-m - 1)) +
      (∑ n ∈ Finset.Icc 0 N, ∑ q ∈ Finset.Icc 1 n,
        Ring.choose (-q) (n - q + 1).toNat •
          (P.coeff (-q) * (D : A → A)^[(n - q + 1).toNat] (Q.coeff n))) +
      (∑ n ∈ Finset.Icc 0 N, P.coeff (-n - 1) * Q.coeff n) := by
  rw [coeff_mul_eq_sum_box hP hQ (-1) (M₀ := -1 - N) (M₁ := M) (N₀ := -1 - M) (N₁ := N)
    (by omega) (le_refl _) (by omega)]
  have hsplitM :
      (Finset.Icc (-1 - N) M) = Finset.Icc (-1 - N) (-1) ∪ Finset.Icc 0 M := by
    ext x; simp only [Finset.mem_Icc, Finset.mem_union]; omega
  have hdisjM : Disjoint (Finset.Icc (-1 - N) (-1)) (Finset.Icc 0 M) := by
    rw [Finset.disjoint_left]; intro x h1 h2
    simp only [Finset.mem_Icc] at h1 h2; omega
  have hsplitN :
      (Finset.Icc (-1 - M) N) = Finset.Icc (-1 - M) (-1) ∪ Finset.Icc 0 N := by
    ext y; simp only [Finset.mem_Icc, Finset.mem_union]; omega
  have hdisjN : Disjoint (Finset.Icc (-1 - M) (-1)) (Finset.Icc 0 N) := by
    rw [Finset.disjoint_left]; intro y h1 h2
    simp only [Finset.mem_Icc] at h1 h2; omega
  have hpos_m :
      (∑ m ∈ Finset.Icc 0 M, ∑ n ∈ Finset.Icc (-1 - M) N,
        if -1 ≤ m + n then
          Ring.choose m (m + n - -1).toNat •
            (P.coeff m * (D : A → A)^[(m + n - -1).toNat] (Q.coeff n))
        else 0) =
      (∑ m ∈ Finset.Icc 0 M, ∑ q ∈ Finset.Icc 1 m,
        Ring.choose m (m - q + 1).toNat •
          (P.coeff m * (D : A → A)^[(m - q + 1).toNat] (Q.coeff (-q)))) +
      (∑ m ∈ Finset.Icc 0 M, P.coeff m * Q.coeff (-m - 1)) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun m hm ↦ ?_
    rw [Finset.mem_Icc] at hm
    rw [hsplitN, Finset.sum_union hdisjN]
    have hnn : (∑ n ∈ Finset.Icc 0 N,
        if -1 ≤ m + n then
          Ring.choose m (m + n - -1).toNat •
            (P.coeff m * (D : A → A)^[(m + n - -1).toNat] (Q.coeff n))
        else 0) = 0 := by
      refine Finset.sum_eq_zero fun n hn ↦ ?_
      rw [Finset.mem_Icc] at hn
      split_ifs with hle
      · obtain ⟨m0, rfl⟩ := Int.eq_ofNat_of_zero_le hm.1
        have hlt : m0 < (↑m0 + n - -1).toNat := by omega
        rw [Ring.choose_natCast, Nat.choose_eq_zero_of_lt hlt, Nat.cast_zero, zero_zsmul]
      · rfl
    rw [hnn, add_zero]
    have hfilt :
        (∑ n ∈ Finset.Icc (-1 - M) (-1),
          if -1 ≤ m + n then
            Ring.choose m (m + n - -1).toNat •
              (P.coeff m * (D : A → A)^[(m + n - -1).toNat] (Q.coeff n))
          else 0) =
        ∑ n ∈ Finset.Icc (-1 - m) (-1),
          Ring.choose m (m + n - -1).toNat •
            (P.coeff m * (D : A → A)^[(m + n - -1).toNat] (Q.coeff n)) := by
      rw [← Finset.sum_filter]
      refine Finset.sum_congr ?_ fun _ _ ↦ rfl
      ext n; simp only [Finset.mem_filter, Finset.mem_Icc]; omega
    rw [hfilt]
    have hbij :
        (∑ n ∈ Finset.Icc (-1 - m) (-1),
          Ring.choose m (m + n - -1).toNat •
            (P.coeff m * (D : A → A)^[(m + n - -1).toNat] (Q.coeff n))) =
        ∑ q ∈ Finset.Icc 1 (m + 1),
          Ring.choose m (m - q + 1).toNat •
            (P.coeff m * (D : A → A)^[(m - q + 1).toNat] (Q.coeff (-q))) := by
      refine Finset.sum_nbij' (fun n ↦ -n) (fun q ↦ -q)
        (fun n hn ↦ by simp only [Finset.mem_Icc] at hn ⊢; omega)
        (fun q hq ↦ by simp only [Finset.mem_Icc] at hq ⊢; omega)
        (fun _ _ ↦ neg_neg _) (fun _ _ ↦ neg_neg _) (fun n _ ↦ ?_)
      simp only [neg_neg, show m + n - -1 = m - -n + 1 by omega]
    rw [hbij, show Finset.Icc (1 : ℤ) (m + 1) = insert (m + 1) (Finset.Icc 1 m) by
      ext q; simp only [Finset.mem_Icc, Finset.mem_insert]; omega,
      Finset.sum_insert (by simp only [Finset.mem_Icc]; omega), add_comm]
    congr 1
    have h0 : (m - (m + 1) + 1).toNat = 0 := by omega
    rw [h0, Ring.choose_zero_right, one_zsmul, Function.iterate_zero_apply,
      show -(m + 1) = -m - 1 by omega]
  have hneg_m :
      (∑ m ∈ Finset.Icc (-1 - N) (-1), ∑ n ∈ Finset.Icc (-1 - M) N,
        if -1 ≤ m + n then
          Ring.choose m (m + n - -1).toNat •
            (P.coeff m * (D : A → A)^[(m + n - -1).toNat] (Q.coeff n))
        else 0) =
      (∑ n ∈ Finset.Icc 0 N, ∑ q ∈ Finset.Icc 1 n,
        Ring.choose (-q) (n - q + 1).toNat •
          (P.coeff (-q) * (D : A → A)^[(n - q + 1).toNat] (Q.coeff n))) +
      (∑ n ∈ Finset.Icc 0 N, P.coeff (-n - 1) * Q.coeff n) := by
    rw [Finset.sum_comm, hsplitN, Finset.sum_union hdisjN]
    have hnn : (∑ n ∈ Finset.Icc (-1 - M) (-1), ∑ m ∈ Finset.Icc (-1 - N) (-1),
        if -1 ≤ m + n then
          Ring.choose m (m + n - -1).toNat •
            (P.coeff m * (D : A → A)^[(m + n - -1).toNat] (Q.coeff n))
        else 0) = 0 := by
      refine Finset.sum_eq_zero fun n hn ↦ Finset.sum_eq_zero fun m hm ↦ ?_
      rw [Finset.mem_Icc] at hn hm
      rw [ite_eq_right_iff]
      intro hle; omega
    rw [hnn, zero_add, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun n hn ↦ ?_
    rw [Finset.mem_Icc] at hn
    have hfilt :
        (∑ m ∈ Finset.Icc (-1 - N) (-1),
          if -1 ≤ m + n then
            Ring.choose m (m + n - -1).toNat •
              (P.coeff m * (D : A → A)^[(m + n - -1).toNat] (Q.coeff n))
          else 0) =
        ∑ m ∈ Finset.Icc (-1 - n) (-1),
          Ring.choose m (m + n - -1).toNat •
            (P.coeff m * (D : A → A)^[(m + n - -1).toNat] (Q.coeff n)) := by
      rw [← Finset.sum_filter]
      refine Finset.sum_congr ?_ fun _ _ ↦ rfl
      ext m; simp only [Finset.mem_filter, Finset.mem_Icc]; omega
    rw [hfilt]
    have hbij :
        (∑ m ∈ Finset.Icc (-1 - n) (-1),
          Ring.choose m (m + n - -1).toNat •
            (P.coeff m * (D : A → A)^[(m + n - -1).toNat] (Q.coeff n))) =
        ∑ q ∈ Finset.Icc 1 (n + 1),
          Ring.choose (-q) (n - q + 1).toNat •
            (P.coeff (-q) * (D : A → A)^[(n - q + 1).toNat] (Q.coeff n)) := by
      refine Finset.sum_nbij' (fun m ↦ -m) (fun q ↦ -q)
        (fun m hm ↦ by simp only [Finset.mem_Icc] at hm ⊢; omega)
        (fun q hq ↦ by simp only [Finset.mem_Icc] at hq ⊢; omega)
        (fun _ _ ↦ neg_neg _) (fun _ _ ↦ neg_neg _) (fun m _ ↦ ?_)
      simp only [neg_neg, show m + n - -1 = n - -m + 1 by omega]
    rw [hbij, show Finset.Icc (1 : ℤ) (n + 1) = insert (n + 1) (Finset.Icc 1 n) by
      ext q; simp only [Finset.mem_Icc, Finset.mem_insert]; omega,
      Finset.sum_insert (by simp only [Finset.mem_Icc]; omega), add_comm]
    congr 1
    have h0 : (n - (n + 1) + 1).toNat = 0 := by omega
    rw [h0, Ring.choose_zero_right, one_zsmul, Function.iterate_zero_apply,
      show -(n + 1) = -n - 1 by omega]
  rw [hsplitM, Finset.sum_union hdisjM, hpos_m, hneg_m]
  abel

/-- **Adler's residue theorem**: for any pseudo-differential operators `P, Q : PseudoDiffOp D`
over a commutative algebra `A`, the Adler residue of the Lie bracket `⁅P, Q⁆` is an exact
`D`-derivative: `D (residueLieAntideriv D P Q) = residue ⁅P, Q⁆`. -/
theorem apply_residueLieAntideriv (D : Derivation R A A) (P Q : PseudoDiffOp D) :
    D (residueLieAntideriv D P Q) = residue ⁅P, Q⁆ := by
  let M := max 0 P.upperBound
  let N := max 0 Q.upperBound
  have hM0 : 0 ≤ M := le_max_left _ _
  have hN0 : 0 ≤ N := le_max_left _ _
  have hP : ∀ m, M < m → P.coeff m = 0 := fun _ hm ↦
    PseudoDiffOp.coeff_eq_zero_of_upperBound_lt (by omega)
  have hQ : ∀ n, N < n → Q.coeff n = 0 := fun _ hn ↦
    PseudoDiffOp.coeff_eq_zero_of_upperBound_lt (by omega)
  rw [residueLieAntideriv_def, map_sub, deriv_residueAntiderivHalf D P Q M hP,
    deriv_residueAntiderivHalf D Q P N hQ, residue_def, Ring.lie_def, coeff_sub,
    residue_mul_eq_split D P Q hM0 hN0 hP hQ,
    residue_mul_eq_split D Q P hN0 hM0 hQ hP]
  simp only [Finset.sum_sub_distrib]
  have hB1 :
      (∑ m ∈ Finset.Icc 0 M, P.coeff m * Q.coeff (-m - 1)) =
        ∑ m ∈ Finset.Icc 0 M, Q.coeff (-m - 1) * P.coeff m :=
    Finset.sum_congr rfl fun m _ ↦ mul_comm _ _
  have hB2 :
      (∑ n ∈ Finset.Icc 0 N, P.coeff (-n - 1) * Q.coeff n) =
        ∑ n ∈ Finset.Icc 0 N, Q.coeff n * P.coeff (-n - 1) :=
    Finset.sum_congr rfl fun n _ ↦ mul_comm _ _
  rw [hB1, hB2]
  abel

end

section

variable {R A : Type*} [CommRing R] [CommRing A] [Algebra R A] [Algebra ℚ A]
  {D : Derivation R A A}

/-- Recursive finite truncation approximating the formal square root of `D^2 + u`. -/
noncomputable def sqrtTrunc (D : Derivation R A A) (u : A) : ℕ → PseudoDiffOp D
  | 0 => d
  | k + 1 =>
    let S := sqrtTrunc D u k
    S + C ((1 / 2 : ℚ) • (dPow 2 + C u - S * S).coeff (-(k : ℤ))) * dPow (-(k : ℤ) - 1)

theorem sqrtTrunc_zero (D : Derivation R A A) (u : A) : sqrtTrunc D u 0 = d := by
  rfl

theorem sqrtTrunc_succ (D : Derivation R A A) (u : A) (k : ℕ) :
    sqrtTrunc D u (k + 1) =
      sqrtTrunc D u k +
        C ((1 / 2 : ℚ) • (dPow 2 + C u - sqrtTrunc D u k * sqrtTrunc D u k).coeff (-(k : ℤ))) *
          dPow (-(k : ℤ) - 1) := by
  rfl

private theorem sqrtTrunc_spec (D : Derivation R A A) (u : A) (k : ℕ) :
    (sqrtTrunc D u k).coeff 1 = 1 ∧
      (∀ m : ℤ, 1 < m → (sqrtTrunc D u k).coeff m = 0) ∧
      (sqrtTrunc D u k).coeff 0 = 0 ∧
      (∀ m : ℤ, m < -(k : ℤ) → (sqrtTrunc D u k).coeff m = 0) ∧
      (∀ r : ℤ, -(k : ℤ) < r →
        (dPow 2 + C u - sqrtTrunc D u k * sqrtTrunc D u k).coeff r = 0) := by
  induction k with
  | zero =>
    refine ⟨by simp [sqrtTrunc_zero], fun m hm ↦ by
      simp [sqrtTrunc_zero, show m ≠ 1 by omega],
      by simp [sqrtTrunc_zero],
      fun m hm ↦ by simp [sqrtTrunc_zero, show m ≠ 1 by omega],
      fun r hr ↦ ?_⟩
    rw [sqrtTrunc_zero, dPow_add]
    simp only [Int.reduceAdd, add_sub_cancel_left, coeff_C, show r ≠ 0 by omega, ↓reduceIte]
  | succ k ih =>
    rcases ih with ⟨ih1, ih_gt, ih0, ih_lt, ih_sq⟩
    set S := sqrtTrunc D u k
    set c := (1 / 2 : ℚ) • (dPow 2 + C u - S * S).coeff (-(k : ℤ))
    set E : PseudoDiffOp D := C c * dPow (-(k : ℤ) - 1)
    have hE : ∀ m : ℤ, E.coeff m = if m = -(k : ℤ) - 1 then c else 0 := fun m ↦ by
      dsimp only [E]
      rw [coeff_C_mul, coeff_dPow]
      split_ifs <;> simp
    have hE_gt : ∀ m : ℤ, -(k : ℤ) - 1 < m → E.coeff m = 0 := fun m hm ↦ by
      rw [hE, ite_eq_right_iff]; intro h; omega
    have hS'_eq : sqrtTrunc D u (k + 1) = S + E := by rfl
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · rw [hS'_eq, coeff_add, ih1, hE, ite_eq_right_iff.mpr (by omega), add_zero]
    · intro m hm
      rw [hS'_eq, coeff_add, ih_gt m hm, hE, ite_eq_right_iff.mpr (by omega), add_zero]
    · rw [hS'_eq, coeff_add, ih0, hE, ite_eq_right_iff.mpr (by omega), add_zero]
    · intro m hm
      rw [hS'_eq, coeff_add, ih_lt m (by omega), hE, ite_eq_right_iff.mpr (by omega), add_zero]
    · intro r hr
      have hdecomp :
          dPow 2 + C u - (S + E) * (S + E) =
            (dPow 2 + C u - S * S) - (S * E + E * S + E * E) := by
        rw [add_mul, mul_add, mul_add]
        abel
      rw [hS'_eq, hdecomp, coeff_sub, coeff_add, coeff_add]
      have hEE : (E * E).coeff r = 0 :=
        coeff_mul_eq_zero_of_lt hE_gt hE_gt (by omega)
      rcases lt_or_eq_of_le (by omega : -(k : ℤ) ≤ r) with hgt | rfl
      · have hSE : (S * E).coeff r = 0 :=
          coeff_mul_eq_zero_of_lt ih_gt hE_gt (by omega)
        have hES : (E * S).coeff r = 0 :=
          coeff_mul_eq_zero_of_lt hE_gt ih_gt (by omega)
        rw [ih_sq r hgt, hSE, hES, hEE, add_zero, add_zero, sub_zero]
      · have hSE : (S * E).coeff (-(k : ℤ)) = c := by
          have h1 : (1 : ℤ) + (-(k : ℤ) - 1) = -(k : ℤ) := by omega
          rw [← h1, coeff_mul_add_top ih_gt hE_gt, ih1, hE]
          simp
        have hES : (E * S).coeff (-(k : ℤ)) = c := by
          have h1 : (-(k : ℤ) - 1) + 1 = -(k : ℤ) := by omega
          rw [← h1, coeff_mul_add_top hE_gt ih_gt, ih1, hE]
          simp
        have hcc : c + c = (dPow 2 + C u - S * S).coeff (-(k : ℤ)) := by
          rw [← two_smul ℚ c]
          simp only [c, smul_smul]
          norm_num
        rw [hSE, hES, hEE, add_zero, hcc, sub_self]

private theorem sqrtTrunc_coeff_stabilize (D : Derivation R A A) (u : A)
    {k k' : ℕ} (hkk : k ≤ k') {n : ℤ} (hn : -(k : ℤ) ≤ n) :
    (sqrtTrunc D u k').coeff n = (sqrtTrunc D u k).coeff n := by
  induction k' with
  | zero =>
    have hk0 : k = 0 := by omega
    subst hk0; rfl
  | succ t ih =>
    rcases eq_or_lt_of_le hkk with rfl | hlt
    · rfl
    · have hle : k ≤ t := by omega
      rw [sqrtTrunc_succ, coeff_add, ih hle, coeff_C_mul, coeff_dPow,
        ite_eq_right_iff.mpr (by omega), mul_zero, add_zero]

private theorem sqrtSecondOrder_support_bddBelow (D : Derivation R A A) (u : A) :
    BddBelow (Function.support fun w : ℤ ↦ (sqrtTrunc D u w.toNat).coeff (-w)) := by
  refine ⟨-1, fun w hw ↦ ?_⟩
  rw [Function.mem_support] at hw
  by_contra hlt
  have hgt : 1 < -w := by omega
  exact hw ((sqrtTrunc_spec D u w.toNat).2.1 (-w) hgt)

/-- Formal pseudo-differential square root `P = D + (1/2) u D⁻¹ + …` satisfying `P ^ 2 = D^2 + u`.
-/
noncomputable def sqrtSecondOrder (D : Derivation R A A) (u : A) : PseudoDiffOp D :=
  ⟨HahnSeries.ofSuppBddBelow (fun w : ℤ ↦ (sqrtTrunc D u w.toNat).coeff (-w))
    (sqrtSecondOrder_support_bddBelow D u)⟩

theorem coeff_sqrtSecondOrder_eq_trunc (D : Derivation R A A) (u : A) (k : ℕ) {n : ℤ}
    (hn : -(k : ℤ) ≤ n) :
    (sqrtSecondOrder D u).coeff n = (sqrtTrunc D u k).coeff n := by
  change (HahnSeries.ofSuppBddBelow _ (sqrtSecondOrder_support_bddBelow D u)).coeff (-n) = _
  rw [HahnSeries.coeff_ofSuppBddBelow, neg_neg]
  exact (sqrtTrunc_coeff_stabilize D u (k := (-n).toNat) (k' := k) (by omega) (by omega)).symm

@[simp]
theorem coeff_sqrtSecondOrder_one (D : Derivation R A A) (u : A) :
    (sqrtSecondOrder D u).coeff 1 = 1 := by
  rw [coeff_sqrtSecondOrder_eq_trunc D u 0 (by omega)]
  exact (sqrtTrunc_spec D u 0).1

theorem coeff_sqrtSecondOrder_gt_one (D : Derivation R A A) (u : A) {m : ℤ} (hm : 1 < m) :
    (sqrtSecondOrder D u).coeff m = 0 := by
  rw [coeff_sqrtSecondOrder_eq_trunc D u 0 (by omega)]
  exact (sqrtTrunc_spec D u 0).2.1 m hm

@[simp]
theorem coeff_sqrtSecondOrder_zero (D : Derivation R A A) (u : A) :
    (sqrtSecondOrder D u).coeff 0 = 0 := by
  rw [coeff_sqrtSecondOrder_eq_trunc D u 0 (by omega)]
  exact (sqrtTrunc_spec D u 0).2.2.1

/-- `sqrtSecondOrder D u` satisfies `(sqrtSecondOrder D u) ^ 2 = dPow 2 + C u`. -/
theorem sqrtSecondOrder_sq (D : Derivation R A A) (u : A) :
    sqrtSecondOrder D u ^ 2 = dPow (D := D) 2 + C u := by
  rw [sq]
  ext r
  let k : ℕ := (1 - r).toNat + 1
  have hk_neg : -(k : ℤ) ≤ r - 1 := by omega
  have hk_r : -(k : ℤ) < r := by omega
  let S := sqrtTrunc D u k
  have hP_top : ∀ m, 1 < m → (sqrtSecondOrder D u).coeff m = 0 := fun _ hm ↦
    coeff_sqrtSecondOrder_gt_one D u hm
  have hS_top : ∀ m, 1 < m → S.coeff m = 0 := (sqrtTrunc_spec D u k).2.1
  rw [coeff_mul_eq_sum hP_top hP_top (M := 1) (N := 1)]
  have hagree :
      (∑ m ∈ Finset.Icc (r - 1) 1, ∑ n ∈ Finset.Icc (r - m) 1,
        Ring.choose m (m + n - r).toNat •
          ((sqrtSecondOrder D u).coeff m * (D : A → A)^[(m + n - r).toNat]
            ((sqrtSecondOrder D u).coeff n))) =
      (∑ m ∈ Finset.Icc (r - 1) 1, ∑ n ∈ Finset.Icc (r - m) 1,
        Ring.choose m (m + n - r).toNat •
          (S.coeff m * (D : A → A)^[(m + n - r).toNat] (S.coeff n))) := by
    refine Finset.sum_congr rfl fun m hm ↦ Finset.sum_congr rfl fun n hn ↦ ?_
    rw [Finset.mem_Icc] at hm hn
    rw [coeff_sqrtSecondOrder_eq_trunc D u k (by omega),
      coeff_sqrtSecondOrder_eq_trunc D u k (by omega)]
  rw [hagree, ← coeff_mul_eq_sum hS_top hS_top (M := 1) (N := 1)]
  exact (eq_of_sub_eq_zero ((sqrtTrunc_spec D u k).2.2.2.2 r hk_r)).symm

/-- First negative-order coefficient of `sqrtSecondOrder D u`: `(1/2 : ℚ) • u`. -/
@[simp]
theorem coeff_sqrtSecondOrder_neg_one (D : Derivation R A A) (u : A) :
    (sqrtSecondOrder D u).coeff (-1) = (1 / 2 : ℚ) • u := by
  rw [coeff_sqrtSecondOrder_eq_trunc D u 1 (by omega), sqrtTrunc_succ, coeff_add,
    (sqrtTrunc_spec D u 0).2.2.2.1 (-1) (by omega), zero_add, coeff_C_mul, coeff_dPow,
    sqrtTrunc_zero, dPow_add]
  simp

private theorem deriv_rat_smul (D : Derivation R A A) (q : ℚ) (a : A) :
    D (q • a) = q • D a := by
  have hd : (q.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr q.den_nz
  have hq : (q.den : ℚ) * q = (q.num : ℚ) := by
    conv_lhs =>
      rhs
      rw [← Rat.num_div_den q]
    exact mul_div_cancel₀ _ hd
  have h1 : (q.den : ℕ) • D (q • a) = (q.den : ℕ) • (q • D a) := by
    rw [← map_nsmul, ← Nat.cast_smul_eq_nsmul ℚ, ← Nat.cast_smul_eq_nsmul ℚ, smul_smul,
      smul_smul, hq, Int.cast_smul_eq_zsmul ℚ, map_zsmul, ← Int.cast_smul_eq_zsmul ℚ]
  have h2 := congrArg (fun x : A ↦ (q.den : ℚ)⁻¹ • x) h1
  rw [← Nat.cast_smul_eq_nsmul ℚ, ← Nat.cast_smul_eq_nsmul ℚ, smul_smul, smul_smul,
    inv_mul_cancel₀ hd, one_smul, one_smul] at h2
  exact h2

/-- Second negative-order coefficient of `sqrtSecondOrder D u`: `-(1/4 : ℚ) • D u`. -/
@[simp]
theorem coeff_sqrtSecondOrder_neg_two (D : Derivation R A A) (u : A) :
    (sqrtSecondOrder D u).coeff (-2) = -(1 / 4 : ℚ) • D u := by
  have hsq := congrArg (fun X : PseudoDiffOp D ↦ X.coeff (-1)) (sqrtSecondOrder_sq D u)
  rw [sq, coeff_mul_eq_sum_box (fun _ hm ↦ coeff_sqrtSecondOrder_gt_one D u hm)
    (fun _ hm ↦ coeff_sqrtSecondOrder_gt_one D u hm) (-1)
    (M₀ := -2) (M₁ := 1) (N₀ := -2) (N₁ := 1) (by omega) (le_refl _) (by omega)] at hsq
  have hIcc : Finset.Icc (-2 : ℤ) 1 = {-2, -1, 0, 1} := by decide
  rw [hIcc] at hsq
  have hs2 : (-2 : ℤ) ∉ ({-1, 0, 1} : Finset ℤ) := by decide
  have hs1 : (-1 : ℤ) ∉ ({0, 1} : Finset ℤ) := by decide
  have hs0 : (0 : ℤ) ∉ ({1} : Finset ℤ) := by decide
  rw [Finset.sum_insert hs2, Finset.sum_insert hs1, Finset.sum_insert hs0,
    Finset.sum_singleton] at hsq
  simp only [Finset.sum_insert hs2, Finset.sum_insert hs1, Finset.sum_insert hs0,
    Finset.sum_singleton] at hsq
  norm_num [coeff_add, coeff_dPow, coeff_C] at hsq
  rw [deriv_rat_smul] at hsq
  have hcalc : (2 : ℚ) • (sqrtSecondOrder D u).coeff (-2) = -((1 / 2 : ℚ) • D u) := by
    rw [two_smul]
    linear_combination hsq
  have h12 := congrArg (fun x : A ↦ (1 / 2 : ℚ) • x) hcalc
  rw [smul_smul, smul_neg, smul_smul] at h12
  norm_num at h12
  rw [← neg_smul] at h12
  exact h12

/-- Third negative-order coefficient of `sqrtSecondOrder D u`: `(1/8 : ℚ) • (D (D u) - u ^ 2)`. -/
@[simp]
theorem coeff_sqrtSecondOrder_neg_three (D : Derivation R A A) (u : A) :
    (sqrtSecondOrder D u).coeff (-3) = (1 / 8 : ℚ) • (D (D u) - u ^ 2) := by
  have hsq := congrArg (fun X : PseudoDiffOp D ↦ X.coeff (-2)) (sqrtSecondOrder_sq D u)
  rw [sq, coeff_mul_eq_sum_box (fun _ hm ↦ coeff_sqrtSecondOrder_gt_one D u hm)
    (fun _ hm ↦ coeff_sqrtSecondOrder_gt_one D u hm) (-2)
    (M₀ := -3) (M₁ := 1) (N₀ := -3) (N₁ := 1) (by omega) (le_refl _) (by omega)] at hsq
  have hIcc : Finset.Icc (-3 : ℤ) 1 = {-3, -2, -1, 0, 1} := by decide
  rw [hIcc] at hsq
  have hs3 : (-3 : ℤ) ∉ ({-2, -1, 0, 1} : Finset ℤ) := by decide
  have hs2 : (-2 : ℤ) ∉ ({-1, 0, 1} : Finset ℤ) := by decide
  have hs1 : (-1 : ℤ) ∉ ({0, 1} : Finset ℤ) := by decide
  have hs0 : (0 : ℤ) ∉ ({1} : Finset ℤ) := by decide
  rw [Finset.sum_insert hs3, Finset.sum_insert hs2, Finset.sum_insert hs1,
    Finset.sum_insert hs0, Finset.sum_singleton] at hsq
  simp only [Finset.sum_insert hs3, Finset.sum_insert hs2, Finset.sum_insert hs1,
    Finset.sum_insert hs0, Finset.sum_singleton] at hsq
  have hch12 : Ring.choose (1 : ℤ) 2 = 0 := by
    rw [← Nat.cast_one (R := ℤ), Ring.choose_natCast]
    norm_num
  norm_num [coeff_add, coeff_dPow, coeff_C] at hsq
  rw [hch12, Int.cast_zero, zero_mul, add_zero, deriv_rat_smul] at hsq
  simp only [smul_smul, ← sq] at hsq
  norm_num at hsq
  have hcalc : (2 : ℚ) • (sqrtSecondOrder D u).coeff (-3) = (1 / 4 : ℚ) • (D (D u) - u ^ 2) := by
    rw [two_smul, smul_sub]
    linear_combination hsq
  have h12 := congrArg (fun x : A ↦ (1 / 2 : ℚ) • x) hcalc
  rw [smul_smul, smul_smul] at h12
  norm_num at h12
  exact h12

/-- **Uniqueness of the formal square root**: any `Q : PseudoDiffOp D` with leading term `1 * D^1`
satisfying `Q ^ 2 = dPow 2 + C u` equals `sqrtSecondOrder D u`. -/
theorem sqrtSecondOrder_unique {Q : PseudoDiffOp D} {u : A}
    (hQ1 : Q.coeff 1 = 1) (hQtop : ∀ m, 1 < m → Q.coeff m = 0)
    (hQsq : Q ^ 2 = dPow (D := D) 2 + C u) :
    Q = sqrtSecondOrder D u := by
  let P := sqrtSecondOrder D u
  let Y := Q - P
  have hP1 : P.coeff 1 = 1 := coeff_sqrtSecondOrder_one D u
  have hPtop : ∀ m, 1 < m → P.coeff m = 0 := fun _ hm ↦ coeff_sqrtSecondOrder_gt_one D u hm
  have hY : Y * Q + P * Y = 0 := by
    calc Y * Q + P * Y
        = (Q - P) * Q + P * (Q - P) := rfl
      _ = Q ^ 2 - P ^ 2 := by rw [sub_mul, mul_sub, sq, sq]; abel
      _ = (dPow 2 + C u) - (dPow 2 + C u) := by rw [hQsq, sqrtSecondOrder_sq]
      _ = 0 := sub_self _
  have hY0 : Y = 0 := by
    by_contra hne
    have htop : (Y * Q + P * Y).coeff (Y.upperBound + 1) = (2 : ℚ) • Y.coeff Y.upperBound := by
      rw [coeff_add, coeff_mul_add_top (fun _ hm ↦ PseudoDiffOp.coeff_eq_zero_of_upperBound_lt hm)
        hQtop, add_comm Y.upperBound 1,
        coeff_mul_add_top hPtop (fun _ hm ↦ PseudoDiffOp.coeff_eq_zero_of_upperBound_lt hm),
        hQ1, hP1, mul_one, one_mul, ← two_smul ℚ]
    rw [hY, coeff_zero] at htop
    have h0 : Y.coeff Y.upperBound = 0 := by
      have h := congrArg (fun x : A ↦ (1 / 2 : ℚ) • x) htop.symm
      simpa [smul_smul] using h
    exact coeff_upperBound_ne_zero hne h0
  exact sub_eq_zero.mp hY0

/-- `sqrtSecondOrder` of the zero operator over the zero derivation is `d`. -/
theorem sqrtSecondOrder_zero_eq_d :
    sqrtSecondOrder (0 : Derivation R A A) (0 : A) = d := by
  symm
  refine sqrtSecondOrder_unique (u := (0 : A)) (by simp)
    (fun m hm ↦ by simp [show m ≠ 1 by omega]) ?_
  rw [sq, dPow_add, map_zero, add_zero]
  rfl

/-- Compatibility of `sqrtSecondOrder` with functorial pushforward `mapAlgHom`. -/
theorem mapAlgHom_sqrtSecondOrder {B : Type*} [CommRing B] [Algebra R B] [Algebra ℚ B]
    {E : Derivation R B B} (f : A →ₐ[R] B) (hf : ∀ a : A, f (D a) = E (f a)) (u : A) :
    mapAlgHom f hf (sqrtSecondOrder D u) = sqrtSecondOrder E (f u) := by
  refine sqrtSecondOrder_unique ?_ ?_ ?_
  · rw [coeff_mapAlgHom, coeff_sqrtSecondOrder_one, map_one]
  · intro m hm
    rw [coeff_mapAlgHom, coeff_sqrtSecondOrder_gt_one D u hm, map_zero]
  · rw [← map_pow, sqrtSecondOrder_sq, map_add, mapAlgHom_dPow, mapAlgHom_C]

/-- Differentiating `(sqrtSecondOrder D u) ^ 2 = dPow 2 + C u` by a commuting derivation `T`. -/
theorem mapDeriv_sqrtSecondOrder {T : Derivation R A A} (hDT : ⁅D, T⁆ = 0) (u : A) :
    mapDeriv T (sqrtSecondOrder D u) * sqrtSecondOrder D u +
      sqrtSecondOrder D u * mapDeriv T (sqrtSecondOrder D u) = C (T u) := by
  have h := congrArg (mapDeriv T) (sqrtSecondOrder_sq D u)
  rw [sq, mapDeriv_mul hDT, map_add, mapDeriv_dPow, mapDeriv_C, zero_add] at h
  exact h

/-- **Lax-equation criterion for `sqrtSecondOrder`**: if `⁅D, T⁆ = 0` and `B` satisfies
`⁅B, dPow 2 + C u⁆ = C (T u)`, then `mapDeriv T (sqrtSecondOrder D u) = ⁅B, sqrtSecondOrder D u⁆`.
-/
theorem mapDeriv_sqrtSecondOrder_eq_lie {T : Derivation R A A} (hDT : ⁅D, T⁆ = 0) (u : A)
    {B : PseudoDiffOp D} (hB : ⁅B, dPow (D := D) 2 + C u⁆ = C (T u)) :
    mapDeriv T (sqrtSecondOrder D u) = ⁅B, sqrtSecondOrder D u⁆ := by
  let P := sqrtSecondOrder D u
  let Y := mapDeriv T P - ⁅B, P⁆
  have hBsq : ⁅B, P * P⁆ = ⁅B, P⁆ * P + P * ⁅B, P⁆ := by
    simp only [Ring.lie_def, sub_mul, mul_sub, mul_assoc]
    abel
  have hY : Y * P + P * Y = 0 := by
    calc Y * P + P * Y
        = (mapDeriv T P * P + P * mapDeriv T P) - (⁅B, P⁆ * P + P * ⁅B, P⁆) := by
          dsimp only [Y]; rw [sub_mul, mul_sub]; abel
      _ = C (T u) - ⁅B, dPow 2 + C u⁆ := by
          rw [mapDeriv_sqrtSecondOrder hDT u, ← hBsq, ← sq, sqrtSecondOrder_sq]
      _ = 0 := by rw [hB, sub_self]
  exact sub_eq_zero.mp (eq_zero_of_mul_add_mul_eq_zero
    (coeff_sqrtSecondOrder_one D u) (fun _ hm ↦ coeff_sqrtSecondOrder_gt_one D u hm) hY)

end

section

/-- Base-case computation over `ℚ[X]`: for `D = d/dX` and `u = X`, the first two negative-order
coefficients of `sqrtSecondOrder Polynomial.derivative' Polynomial.X` are `(1/2) X` and
`-(1/4)`. -/
theorem polynomialDeriv_sqrtSecondOrder_coeff_neg_one :
    (sqrtSecondOrder (Polynomial.derivative' (R := ℚ)) Polynomial.X).coeff (-1) =
      (1 / 2 : ℚ) • Polynomial.X ∧
    (sqrtSecondOrder (Polynomial.derivative' (R := ℚ)) Polynomial.X).coeff (-2) =
      -(1 / 4 : ℚ) • (1 : Polynomial ℚ) := by
  refine ⟨coeff_sqrtSecondOrder_neg_one _ _, ?_⟩
  rw [coeff_sqrtSecondOrder_neg_two]
  simp [Polynomial.derivative'_apply]

/-- Sharpness of `sqrtSecondOrder_unique`: in characteristic `2`, uniqueness fails even for
`L = dPow 2` over the zero derivation on `DualNumber (ZMod 2)`. -/
theorem exists_ne_zero_sq_eq_dPow_two_of_two_eq_zero :
    ∃ (P Q : PseudoDiffOp (0 : Derivation (ZMod 2) (DualNumber (ZMod 2)) (DualNumber (ZMod 2)))),
      P ≠ Q ∧ P.coeff 1 = 1 ∧ (∀ m, 1 < m → P.coeff m = 0) ∧
      Q.coeff 1 = 1 ∧ (∀ m, 1 < m → Q.coeff m = 0) ∧
      P ^ 2 = dPow 2 ∧ Q ^ 2 = dPow 2 := by
  let A := DualNumber (ZMod 2)
  let D : Derivation (ZMod 2) A A := 0
  let P : PseudoDiffOp D := d
  let Q : PseudoDiffOp D := d + C DualNumber.eps
  refine ⟨P, Q, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro hPQ
    have h0 := congrArg (fun X : PseudoDiffOp D ↦ X.coeff 0) hPQ
    simp only [P, Q, coeff_d, ↓reduceIte, coeff_add, coeff_C] at h0
    have h0' : (0 : A) = DualNumber.eps := by simpa using h0
    exact (by decide : (0 : ZMod 2) ≠ 1) (congrArg TrivSqZeroExt.snd h0')
  · simp [P]
  · intro m hm; simp [P, show m ≠ 1 by omega]
  · simp [Q]
  · intro m hm; simp [Q, coeff_C, show m ≠ 1 by omega, show m ≠ 0 by omega]
  · rw [sq, dPow_add]; rfl
  · have hd_eps : d (D := D) * C DualNumber.eps = C DualNumber.eps * d := by
      rw [d_mul_C]
      simp [D]
    have h2 : (2 : A) = 0 := by
      simpa only [map_ofNat, map_zero] using
        congrArg (algebraMap (ZMod 2) A) (by decide : (2 : ZMod 2) = 0)
    have hsq : Q * Q = d * d + (2 : A) • (C DualNumber.eps * d) +
        C (DualNumber.eps * DualNumber.eps) := by
      dsimp only [Q]
      rw [add_mul, mul_add, mul_add, hd_eps, ← map_mul]
      simp only [two_smul]
      abel
    rw [sq, hsq, h2, zero_smul, DualNumber.eps_mul_eps, map_zero, add_zero, add_zero, dPow_add]
    rfl

end

end PseudoDifferential
