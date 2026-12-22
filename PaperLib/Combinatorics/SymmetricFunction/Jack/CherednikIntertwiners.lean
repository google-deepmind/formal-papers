/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Combinatorics.SymmetricFunction.Jack.Cherednik

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import TauCeti.RingTheory.MvPolynomial.Prime

/-!
# Knop–Sahi Intertwiners, Cherednik Commutativity, and Nonsymmetric Jack Polynomials

This module develops the Knop–Sahi cyclic shift operator $\Phi$ and its intertwining relations
with the Cherednik operators $\xi_i$, and proves pairwise commutativity $\xi_i \xi_j = \xi_j \xi_i$.
Nonsymmetric Jack polynomials are developed in
`PaperLib.Combinatorics.SymmetricFunction.Jack.NonsymmetricJack`.

## Main declarations

- `TauCeti.knopSahiPhi`, `TauCeti.cherednikOp_comp_knopSahiPhi_castSucc`,
  `TauCeti.cherednikOp_last_comp_knopSahiPhi`, `TauCeti.knopSahiPhi_pow_N`: Knop–Sahi cyclic
  shift operator and Cherednik intertwiners.
- `TauCeti.cherednikOp_comm`: pairwise commutativity $\xi_i \xi_j = \xi_j \xi_i$.
-/

public section

namespace TauCeti

open Finset MvPolynomial

/-! ### Knop–Sahi Cyclic Shift and Intertwiners -/

section KnopSahi

variable {R : Type*} [CommRing R]

private def cyclicShiftEquiv (N : ℕ) [NeZero N] : Equiv.Perm (Fin N) where
  toFun k := k - 1
  invFun k := k + 1
  left_inv k := by simp
  right_inv k := by simp

private lemma cyclicShiftEquiv_apply {N : ℕ} [NeZero N] (k : Fin N) :
    cyclicShiftEquiv N k = k - 1 :=
  rfl

private lemma cyclicShiftEquiv_zero {N : ℕ} [NeZero N] :
    cyclicShiftEquiv N 0 = ⟨N - 1, Nat.sub_lt (NeZero.pos N) zero_lt_one⟩ := by
  ext
  rw [cyclicShiftEquiv_apply, zero_sub]
  rcases eq_or_ne N 1 with rfl | hN
  · simp
  · have h1 : 1 < N := Nat.lt_of_le_of_ne (NeZero.pos N) hN.symm
    rw [Fin.val_neg', Fin.val_one', Nat.mod_eq_of_lt h1,
      Nat.mod_eq_of_lt (Nat.sub_lt (NeZero.pos N) zero_lt_one)]

private lemma cyclicShiftEquiv_succ {N : ℕ} [NeZero N] (j : Fin N) (hj : j.val + 1 < N) :
    cyclicShiftEquiv N ⟨j.val + 1, hj⟩ = j := by
  ext
  rw [cyclicShiftEquiv_apply]
  have h1 : 1 < N := by omega
  have hval1 : (1 : Fin N).val = 1 := by rw [Fin.val_one']; exact Nat.mod_eq_of_lt h1
  rw [Fin.coe_sub_iff_le.mpr (Fin.le_def.mpr (by rw [hval1]; dsimp only; omega)), hval1]
  dsimp only
  omega

private lemma cyclicShiftEquiv_symm_of_lt_last {N : ℕ} [NeZero N] {j : Fin N}
    (hj : j.val + 1 < N) :
    (cyclicShiftEquiv N).symm j = ⟨j.val + 1, hj⟩ := by
  rw [Equiv.symm_apply_eq]
  exact (cyclicShiftEquiv_succ j hj).symm

private lemma cyclicShiftEquiv_lt_iff {N : ℕ} [NeZero N] {i : Fin N} (hi : i.val + 1 < N)
    (k : Fin N) :
    cyclicShiftEquiv N k < i ↔ 0 < k ∧ k < ⟨i.val + 1, hi⟩ := by
  rcases eq_or_ne k 0 with rfl | hk
  · rw [cyclicShiftEquiv_zero]
    simp only [Fin.lt_def, lt_self_iff_false, false_and, iff_false, not_lt]
    omega
  · have hkpos : 0 < k.val := Nat.pos_of_ne_zero (Fin.val_ne_of_ne hk)
    have hval : cyclicShiftEquiv N k = ⟨k.val - 1, by omega⟩ := by
      have hk'lt : (⟨k.val - 1, by omega⟩ : Fin N).val + 1 < N := by simp only; omega
      have hkeq : k = ⟨(⟨k.val - 1, by omega⟩ : Fin N).val + 1, hk'lt⟩ :=
        Fin.ext (by simp only; omega)
      conv_lhs => rw [hkeq]
      exact cyclicShiftEquiv_succ _ _
    rw [hval, Fin.lt_def, Fin.lt_def, Fin.lt_def]
    simp only [Fin.val_zero]
    omega

private lemma cyclicShiftEquiv_gt_iff {N : ℕ} [NeZero N] {i : Fin N} (hi : i.val + 1 < N)
    (k : Fin N) :
    i < cyclicShiftEquiv N k ↔ k = 0 ∨ ⟨i.val + 1, hi⟩ < k := by
  rcases eq_or_ne k 0 with rfl | hk
  · rw [cyclicShiftEquiv_zero]
    simp only [Fin.lt_def, true_or, iff_true]
    omega
  · have hkpos : 0 < k.val := Nat.pos_of_ne_zero (Fin.val_ne_of_ne hk)
    have hval : cyclicShiftEquiv N k = ⟨k.val - 1, by omega⟩ := by
      have hk'lt : (⟨k.val - 1, by omega⟩ : Fin N).val + 1 < N := by simp only; omega
      have hkeq : k = ⟨(⟨k.val - 1, by omega⟩ : Fin N).val + 1, hk'lt⟩ :=
        Fin.ext (by simp only; omega)
      conv_lhs => rw [hkeq]
      exact cyclicShiftEquiv_succ _ _
    rw [hval, Fin.lt_def, Fin.lt_def, Fin.ext_iff]
    simp only [Fin.val_zero]
    omega

/-- The Knop–Sahi cyclic shift operator $\Phi$ on `MvPolynomial (Fin N) R`, defined by
$(\Phi f)(x_0, \dots, x_{N-1}) = x_{N-1} f(x_{N-1}, x_0, \dots, x_{N-2})$. -/
@[expose] noncomputable def knopSahiPhi (N : ℕ) [NeZero N] :
    MvPolynomial (Fin N) R →ₗ[R] MvPolynomial (Fin N) R where
  toFun f :=
    X ⟨N - 1, Nat.sub_lt (NeZero.pos N) zero_lt_one⟩ * rename (fun k : Fin N ↦ k - 1) f
  map_add' f g := by rw [map_add, mul_add]
  map_smul' c f := by simp [smul_eq_C_mul, mul_left_comm]

theorem knopSahiPhi_def (N : ℕ) [NeZero N] (f : MvPolynomial (Fin N) R) :
    knopSahiPhi N f =
      X ⟨N - 1, Nat.sub_lt (NeZero.pos N) zero_lt_one⟩ * rename (fun k : Fin N ↦ k - 1) f :=
  rfl

@[simp, grind =]
theorem knopSahiPhi_apply (N : ℕ) [NeZero N] (f : MvPolynomial (Fin N) R) :
    knopSahiPhi N f =
      X ⟨N - 1, Nat.sub_lt (NeZero.pos N) zero_lt_one⟩ * rename (fun k : Fin N ↦ k - 1) f :=
  rfl

theorem knopSahiPhi_injective (N : ℕ) [NeZero N] :
    Function.Injective (knopSahiPhi (R := R) N) := by
  intro f g h
  rw [knopSahiPhi_apply, knopSahiPhi_apply] at h
  exact (rename_injective _ (cyclicShiftEquiv N).injective) (isRegular_X.left h)

theorem isHomogeneous_knopSahiPhi {N : ℕ} [NeZero N] {f : MvPolynomial (Fin N) R} {d : ℕ}
    (hf : f.IsHomogeneous d) : (knopSahiPhi N f).IsHomogeneous (d + 1) := by
  rw [knopSahiPhi_apply, add_comm]
  exact (isHomogeneous_X R _).mul
    ((IsHomogeneous.rename_isHomogeneous_iff (cyclicShiftEquiv N).injective).mpr hf)

theorem coeff_knopSahiPhi_monomial {N : ℕ} [NeZero N] (f : MvPolynomial (Fin N) R)
    (α : Fin N →₀ ℕ) :
    (knopSahiPhi N f).coeff (α.mapDomain (fun k : Fin N ↦ k - 1) +
      Finsupp.single ⟨N - 1, Nat.sub_lt (NeZero.pos N) zero_lt_one⟩ 1) = f.coeff α := by
  rw [knopSahiPhi_apply, add_comm, coeff_X_mul]
  exact coeff_rename_mapDomain (fun k : Fin N ↦ k - 1) (cyclicShiftEquiv N).injective f α

private lemma rename_cyclic_X_mul_divDiff {N : ℕ} [NeZero N] (i' j k : Fin N)
    (f : MvPolynomial (Fin N) R) :
    X (cyclicShiftEquiv N k) *
        divDiff (cyclicShiftEquiv N i') (cyclicShiftEquiv N j)
          (rename (cyclicShiftEquiv N) f) =
      rename (cyclicShiftEquiv N) (X k * divDiff i' j f) := by
  rw [map_mul, rename_X, rename_divDiff]

private lemma knopSahi_castSucc_alg {A : Type*} [CommRing A]
    (xl θ a b c d e f : A) :
    (xl * a - b * (xl * c) + θ * (xl * d + (- (xl * c) + xl * (e + f)))) =
      xl * (a - (b + θ) * c + θ * ((e + d) + f)) := by
  ring

/-- Knop–Sahi intertwiner for $i + 1 < N$: $\xi_i (\Phi f) = \Phi (\xi_{i+1} f)$. -/
theorem cherednikOp_comp_knopSahiPhi_castSucc {N : ℕ} [NeZero N] (θ : R) (i : Fin N)
    (hi : i.val + 1 < N) (f : MvPolynomial (Fin N) R) :
    cherednikOp N θ i (knopSahiPhi N f) =
      knopSahiPhi N (cherednikOp N θ ⟨i.val + 1, hi⟩ f) := by
  let last : Fin N := ⟨N - 1, Nat.sub_lt (NeZero.pos N) zero_lt_one⟩
  let i' : Fin N := ⟨i.val + 1, hi⟩
  let e := cyclicShiftEquiv N
  have hei' : e i' = i := cyclicShiftEquiv_succ i hi
  have he0 : e 0 = last := cyclicShiftEquiv_zero
  have hilast : i ≠ last := fun h ↦ by
    have := congrArg Fin.val h
    simp only [last] at this; omega
  have hderiv : X i * pderiv i (X last * rename e f) =
      X last * rename e (X i' * pderiv i' f) := by
    rw [pderiv_mul, pderiv_X_of_ne hilast.symm, zero_mul, zero_add,
      ← hei', pderiv_rename e.injective, map_mul, rename_X, hei']
    ring
  have hIio : ∑ j ∈ Iio i, X i * divDiff i j (X last * rename e f) =
      X last * rename e (∑ k ∈ (Iio i').erase 0, X i' * divDiff i' k f) := by
    rw [map_sum, mul_sum]
    refine Finset.sum_equiv e.symm (fun j ↦ ?_) fun j hj ↦ ?_
    · simp only [mem_Iio, mem_erase, ne_eq]
      constructor
      · intro hji
        have hjlt : j.val + 1 < N := by omega
        rw [cyclicShiftEquiv_symm_of_lt_last hjlt]
        exact ⟨Fin.ne_of_val_ne (Nat.succ_ne_zero j.val),
          Fin.lt_def.mpr (Nat.succ_lt_succ (Fin.lt_def.mp hji))⟩
      · rintro ⟨hj0, hji'⟩
        have hpos : (0 : Fin N) < e.symm j :=
          Fin.lt_def.mpr (Nat.pos_of_ne_zero (Fin.val_ne_of_ne hj0))
        have h := (cyclicShiftEquiv_lt_iff hi (e.symm j)).2 ⟨hpos, hji'⟩
        rwa [e.apply_symm_apply] at h
    · have hjlt : j < i := mem_Iio.mp hj
      have hjlast : j ≠ last :=
        (lt_of_lt_of_le hjlt (Fin.le_def.mpr (by change i.val ≤ N - 1; omega))).ne
      have hfix : swapVar i j (X last : MvPolynomial (Fin N) R) = X last :=
        swapVar_X_of_ne hilast.symm hjlast.symm
      rw [divDiff_mul_of_swapVar_eq hfix, ← mul_assoc, mul_comm (X i) (X last), mul_assoc]
      congr 1
      have h1 := rename_cyclic_X_mul_divDiff i' (e.symm j) i' f
      rw [hei', e.apply_symm_apply] at h1
      exact h1
  have hlast_in : last ∈ Ioi i := mem_Ioi.mpr (Fin.lt_def.mpr (by change i.val < N - 1; omega))
  have hIoi : ∑ j ∈ Ioi i, X j * divDiff i j (X last * rename e f) =
      -(X last * rename e f) +
        X last * rename e (X i' * divDiff i' 0 f + ∑ k ∈ Ioi i', X k * divDiff i' k f) := by
    rw [← Finset.add_sum_erase _ _ hlast_in]
    have hlast_term : X last * divDiff i last (X last * rename e f) =
        -(X last * rename e f) + X last * rename e (X i' * divDiff i' 0 f) := by
      rw [divDiff_mul, divDiff_X_right hilast, swapVar_X_right, neg_one_mul, mul_add, mul_neg]
      have h1 := rename_cyclic_X_mul_divDiff i' 0 i' f
      rw [hei', he0] at h1
      rw [h1]
    have hrest : ∑ j ∈ (Ioi i).erase last, X j * divDiff i j (X last * rename e f) =
        X last * rename e (∑ k ∈ Ioi i', X k * divDiff i' k f) := by
      rw [map_sum, mul_sum]
      refine Finset.sum_equiv e.symm (fun j ↦ ?_) fun j hj ↦ ?_
      · simp only [mem_erase, mem_Ioi, ne_eq]
        constructor
        · rintro ⟨hjlast, hij⟩
          have hjlt : j.val + 1 < N := by
            have := j.isLt
            have : j.val ≠ N - 1 := fun h ↦ hjlast (Fin.ext h)
            omega
          rw [cyclicShiftEquiv_symm_of_lt_last hjlt, Fin.lt_def]
          exact Nat.succ_lt_succ hij
        · intro hi'ej
          have hej0 : e.symm j ≠ 0 := by
            intro h
            rw [h] at hi'ej
            exact Fin.not_lt_zero _ hi'ej
          have hgt : i < j := by
            have h := (cyclicShiftEquiv_gt_iff hi (e.symm j)).2 (Or.inr hi'ej)
            rwa [Equiv.apply_symm_apply] at h
          refine ⟨fun h ↦ ?_, hgt⟩
          apply hej0
          rw [Equiv.symm_apply_eq, h, he0]
      · have hjlast : j ≠ last := (mem_erase.mp hj).1
        have hfix : swapVar i j (X last : MvPolynomial (Fin N) R) = X last :=
          swapVar_X_of_ne hilast.symm hjlast.symm
        rw [divDiff_mul_of_swapVar_eq hfix, ← mul_assoc, mul_comm (X j) (X last), mul_assoc]
        congr 1
        have h1 := rename_cyclic_X_mul_divDiff i' (e.symm j) (e.symm j) f
        rw [hei', e.apply_symm_apply] at h1
        exact h1
    rw [hlast_term, hrest, map_add, mul_add, add_assoc]
  have h0_in : (0 : Fin N) ∈ Iio i' := mem_Iio.mpr (Fin.lt_def.mpr (by simp [i']))
  have hIio' : ∑ k ∈ Iio i', X i' * divDiff i' k f =
      X i' * divDiff i' 0 f + ∑ k ∈ (Iio i').erase 0, X i' * divDiff i' k f :=
    (Finset.add_sum_erase _ _ h0_in).symm
  have hcast : (C θ * C (i' : R) : MvPolynomial (Fin N) R) =
      C θ * C (i : R) + C θ := by
    simp only [i', Nat.cast_add, Nat.cast_one, map_add, map_one, mul_add, mul_one]
  rw [knopSahiPhi_apply, knopSahiPhi_apply]
  change cherednikOp N θ i (X last * rename e f) = X last * rename e (cherednikOp N θ i' f)
  rw [cherednikOp_apply, cherednikOp_apply, hderiv, hIio, hIoi, hIio']
  simp only [map_add, map_sub, map_mul, rename_C]
  rw [hcast]
  exact knopSahi_castSucc_alg (X last) (C θ) (rename e (X i') * rename e (pderiv i' f))
    (C θ * C (i : R)) (rename e f)
    (rename e (∑ k ∈ (Iio i').erase 0, X i' * divDiff i' k f))
    (rename e (X i') * rename e (divDiff i' 0 f))
    (rename e (∑ k ∈ Ioi i', X k * divDiff i' k f))

private lemma knopSahi_last_alg {A : Type*} [CommRing A]
    (xl θ n1 a b c : A) :
    (xl * a + xl * b) - θ * n1 * (xl * a) + θ * (n1 * (xl * a) + xl * c) =
      xl * (b + θ * c + a) := by
  ring

/-- Knop–Sahi intertwiner at the last index: $\xi_{N-1} (\Phi f) = \Phi (\xi_0 f + f)$. -/
theorem cherednikOp_last_comp_knopSahiPhi {N : ℕ} [NeZero N] (θ : R)
    (f : MvPolynomial (Fin N) R) :
    cherednikOp N θ ⟨N - 1, Nat.sub_lt (NeZero.pos N) zero_lt_one⟩ (knopSahiPhi N f) =
      knopSahiPhi N (cherednikOp N θ 0 f + f) := by
  let last : Fin N := ⟨N - 1, Nat.sub_lt (NeZero.pos N) zero_lt_one⟩
  let e := cyclicShiftEquiv N
  have he0 : e 0 = last := cyclicShiftEquiv_zero
  have hderiv : X last * pderiv last (X last * rename e f) =
      X last * rename e f + X last * rename e (X 0 * pderiv 0 f) := by
    rw [pderiv_mul, pderiv_X_self, one_mul, ← he0, pderiv_rename e.injective, map_mul, rename_X,
      he0]
    ring
  have hIoi_last : Ioi last = ∅ := by
    ext j; simp only [mem_Ioi, notMem_empty, iff_false, not_lt, Fin.le_def, last]; omega
  have hIio0 : Iio (0 : Fin N) = ∅ := by ext j; simp
  have hIio : ∑ j ∈ Iio last, X last * divDiff last j (X last * rename e f) =
      (N - 1) • (X last * rename e f) +
        X last * rename e (∑ k ∈ Ioi 0, X k * divDiff 0 k f) := by
    have hsplit : ∀ j ∈ Iio last, X last * divDiff last j (X last * rename e f) =
        X last * rename e f + X last * (X j * divDiff last j (rename e f)) := fun j hj ↦ by
      have hjne : last ≠ j := (mem_Iio.mp hj).ne'
      rw [divDiff_mul, divDiff_X_left hjne, swapVar_X_left]
      ring
    rw [Finset.sum_congr rfl hsplit, Finset.sum_add_distrib, Finset.sum_const]
    have hcard : (Iio last).card = N - 1 := by
      have hsub : (Finset.Iio last).image Fin.val = Finset.range (N - 1) := by
        ext a; simp only [mem_image, mem_Iio, mem_range, Fin.lt_def, last]
        exact ⟨fun ⟨b, hb, hab⟩ ↦ hab ▸ hb, fun ha ↦ ⟨⟨a, by omega⟩, ha, rfl⟩⟩
      rw [← Finset.card_image_of_injective (Iio last) Fin.val_injective, hsub, Finset.card_range]
    rw [hcard]
    congr 1
    rw [map_sum, mul_sum]
    refine Finset.sum_equiv e.symm (fun j ↦ ?_) fun j hj ↦ ?_
    · simp only [mem_Iio, mem_Ioi]
      constructor
      · intro hjlast
        have hjl : j.val + 1 < N := by
          have : j.val < N - 1 := Fin.lt_def.mp hjlast
          omega
        rw [cyclicShiftEquiv_symm_of_lt_last hjl]
        exact Fin.lt_def.mpr (by simp only [Fin.val_zero]; exact Nat.succ_pos j.val)
      · intro hj0
        have hej0 : e.symm j ≠ 0 := hj0.ne'
        have hjne : j ≠ last := fun h ↦ hej0 (by rw [Equiv.symm_apply_eq, h, he0])
        exact lt_of_le_of_ne (Fin.le_def.mpr (by change j.val ≤ N - 1; omega)) hjne
    · have h1 := rename_cyclic_X_mul_divDiff 0 (e.symm j) (e.symm j) f
      rw [he0, e.apply_symm_apply] at h1
      rw [h1]
  rw [knopSahiPhi_apply, knopSahiPhi_apply]
  change cherednikOp N θ last (X last * rename e f) =
    X last * rename e (cherednikOp N θ 0 f + f)
  rw [cherednikOp_apply, cherednikOp_apply, hIio0, sum_empty, zero_add]
  simp only [Fin.val_zero, Nat.cast_zero, mul_zero, C_0, zero_mul, sub_zero]
  rw [hIoi_last, sum_empty, add_zero, hderiv, hIio, nsmul_eq_mul, ← C_eq_natCast]
  have hlast_val : (last : ℕ) = N - 1 := rfl
  rw [hlast_val]
  simp only [map_add, map_mul, rename_C]
  exact knopSahi_last_alg (X last) (C θ) (C ((N - 1 : ℕ) : R)) (rename e f)
    (rename e (X 0) * rename e (pderiv 0 f)) (rename e (∑ k ∈ Ioi 0, X k * divDiff 0 k f))

private lemma fin_ofNat_zero {N : ℕ} [NeZero N] : Fin.ofNat N 0 = 0 := by
  ext; simp

private lemma fin_ofNat_self {N : ℕ} [NeZero N] : Fin.ofNat N N = 0 := by
  ext; simp

private lemma fin_ofNat_succ {N : ℕ} [NeZero N] (k : ℕ) :
    Fin.ofNat N (k + 1) = Fin.ofNat N k + 1 := by
  ext
  simp only [Fin.val_ofNat, Fin.val_add]
  rcases eq_or_ne N 1 with rfl | hN
  · simp
  · have h1 : 1 < N := Nat.lt_of_le_of_ne (NeZero.pos N) hN.symm
    rw [Fin.val_one', Nat.mod_eq_of_lt h1, Nat.add_mod, Nat.mod_eq_of_lt h1]

private lemma knopSahiPhi_iterate {N : ℕ} [NeZero N] (k : ℕ) (f : MvPolynomial (Fin N) R) :
    (knopSahiPhi N ^ k) f =
      (∏ t ∈ Finset.range k,
          X (⟨N - 1, Nat.sub_lt (NeZero.pos N) zero_lt_one⟩ - Fin.ofNat N t)) *
        rename (fun m : Fin N ↦ m - Fin.ofNat N k) f := by
  induction k generalizing f with
  | zero =>
    simp only [pow_zero, one_apply_eq_self, range_zero, prod_empty, one_mul, fin_ofNat_zero,
      sub_zero]
    have hz : (fun m : Fin N ↦ m) = id := rfl
    rw [hz, rename_id, AlgHom.id_apply]
  | succ k ih =>
    rw [pow_succ', mul_apply_eq_comp, knopSahiPhi_apply, ih, map_mul, map_prod]
    have hel : ∀ t : ℕ, rename (fun m : Fin N ↦ m - 1)
          (X (⟨N - 1, Nat.sub_lt (NeZero.pos N) zero_lt_one⟩ - Fin.ofNat N t) :
            MvPolynomial (Fin N) R) =
        X (⟨N - 1, Nat.sub_lt (NeZero.pos N) zero_lt_one⟩ - Fin.ofNat N (t + 1)) := fun t ↦ by
      rw [rename_X]
      apply congrArg (X : Fin N → MvPolynomial (Fin N) R)
      rw [fin_ofNat_succ, sub_sub, add_comm (Fin.ofNat N t) 1]
    have hprod : (∏ t ∈ Finset.range k, rename (fun m : Fin N ↦ m - 1)
          (X (⟨N - 1, Nat.sub_lt (NeZero.pos N) zero_lt_one⟩ - Fin.ofNat N t) :
            MvPolynomial (Fin N) R)) =
        ∏ t ∈ Finset.range k,
          X (⟨N - 1, Nat.sub_lt (NeZero.pos N) zero_lt_one⟩ - Fin.ofNat N (t + 1)) :=
      Finset.prod_congr rfl fun t _ ↦ hel t
    have hfun : (fun m : Fin N ↦ m - 1) ∘ (fun m : Fin N ↦ m - Fin.ofNat N k) =
        fun m : Fin N ↦ m - Fin.ofNat N (k + 1) := by
      ext m
      rw [Function.comp_apply, fin_ofNat_succ, sub_sub, add_comm (Fin.ofNat N k) 1]
    have hren : rename (fun m : Fin N ↦ m - 1)
          (rename (fun m : Fin N ↦ m - Fin.ofNat N k) f) =
        rename (fun m : Fin N ↦ m - Fin.ofNat N (k + 1)) f := by
      rw [rename_rename, hfun]
    have hswap_last :
        (X (⟨N - 1, Nat.sub_lt (NeZero.pos N) zero_lt_one⟩ : Fin N) : MvPolynomial (Fin N) R) *
          ∏ t ∈ Finset.range k,
            X (⟨N - 1, Nat.sub_lt (NeZero.pos N) zero_lt_one⟩ - Fin.ofNat N (t + 1)) =
        (∏ t ∈ Finset.range k,
            X (⟨N - 1, Nat.sub_lt (NeZero.pos N) zero_lt_one⟩ - Fin.ofNat N (t + 1))) *
          X (⟨N - 1, Nat.sub_lt (NeZero.pos N) zero_lt_one⟩ - Fin.ofNat N 0) := by
      rw [fin_ofNat_zero, sub_zero, mul_comm]
    rw [hprod, hren, ← mul_assoc, hswap_last,
      ← Finset.prod_range_succ'
        (fun t ↦ X (⟨N - 1, Nat.sub_lt (NeZero.pos N) zero_lt_one⟩ - Fin.ofNat N t))]

/-- Raising the Knop–Sahi shift to the $N$-th power multiplies by $x_0 \cdots x_{N-1}$. -/
theorem knopSahiPhi_pow_N (N : ℕ) [NeZero N] (f : MvPolynomial (Fin N) R) :
    (knopSahiPhi N ^ N) f = (∏ i : Fin N, X i) * f := by
  rw [knopSahiPhi_iterate]
  have hren : rename (fun m : Fin N ↦ m - Fin.ofNat N N) f = f := by
    have hz : (fun m : Fin N ↦ m - Fin.ofNat N N) = id := by ext m; simp
    rw [hz, rename_id, AlgHom.id_apply]
  rw [hren]
  congr 1
  let last : Fin N := ⟨N - 1, Nat.sub_lt (NeZero.pos N) zero_lt_one⟩
  refine Finset.prod_bij (fun t _ ↦ last - Fin.ofNat N t) (fun _ _ ↦ mem_univ _) ?_ ?_ ?_
  · intro a ha b hb hab
    have hca : Fin.ofNat N a = Fin.ofNat N b := by
      have := congrArg (fun x : Fin N ↦ last - x) hab
      simpa using this
    have ha' := mem_range.mp ha
    have hb' := mem_range.mp hb
    have := congrArg Fin.val hca
    simpa [Fin.val_ofNat, Nat.mod_eq_of_lt ha', Nat.mod_eq_of_lt hb'] using this
  · intro y _
    refine ⟨(last - y).val, mem_range.mpr (last - y).isLt, ?_⟩
    have hof : Fin.ofNat N (last - y).val = last - y := by
      ext; simp
    rw [hof, sub_sub_cancel]
  · intro _ _
    rfl

end KnopSahi

/-! ### Pairwise Commutativity of Cherednik Operators -/

section Commutativity

variable {R : Type*} [CommRing R]

private lemma sum_Ioi_zero_eq_insert {N : ℕ} (hN : 2 ≤ N)
    (g : Fin N → MvPolynomial (Fin N) R) :
    ∑ j ∈ Ioi (⟨0, by omega⟩ : Fin N), g j =
      g ⟨1, by omega⟩ + ∑ j ∈ Ioi (⟨1, by omega⟩ : Fin N), g j := by
  let i1 : Fin N := ⟨1, by omega⟩
  have hset : Ioi (⟨0, by omega⟩ : Fin N) = insert i1 (Ioi i1) := by
    ext j; simp only [mem_Ioi, mem_insert, Fin.ext_iff, Fin.lt_def, i1]; omega
  rw [hset, Finset.sum_insert (by simp)]

private lemma sum_Iio_one_eq_singleton {N : ℕ} (hN : 2 ≤ N)
    (g : Fin N → MvPolynomial (Fin N) R) :
    ∑ j ∈ Iio (⟨1, by omega⟩ : Fin N), g j = g ⟨0, by omega⟩ := by
  let i1 : Fin N := ⟨1, by omega⟩
  have hset : Iio i1 = {⟨0, by omega⟩} := by
    ext j; simp only [mem_Iio, mem_singleton, Fin.ext_iff, Fin.lt_def, i1]; omega
  rw [hset, Finset.sum_singleton]

private lemma X_mul_pderiv_comm {σ : Type*} (a b : σ) (f : MvPolynomial σ R) :
    X a * pderiv a (X b * pderiv b f) = X b * pderiv b (X a * pderiv a f) := by
  classical
  by_cases hab : a = b
  · subst hab; rfl
  · rw [pderiv_mul, pderiv_X_of_ne (Ne.symm hab), zero_mul, zero_add,
      pderiv_mul, pderiv_X_of_ne hab, zero_mul, zero_add, pderiv_comm]
    ring

private lemma add_pderiv_comm_X_mul_divDiff {σ : Type*} (a b : σ) (hab : a ≠ b)
    (f : MvPolynomial σ R) :
    (X a * pderiv a (X b * divDiff a b f) + X b * pderiv b (X b * divDiff a b f)) =
      X b * divDiff a b (X a * pderiv a f + X b * pderiv b f) := by
  classical
  let D : MvPolynomial σ R → MvPolynomial σ R := fun g ↦ X a * pderiv a g + X b * pderiv b g
  have hD_sub : D (X a - X b) = X a - X b := by
    simp [D, pderiv_X_of_ne hab, pderiv_X_of_ne hab.symm, sub_eq_add_neg]
  have hD_Xb : D (X b) = X b := by simp [D, pderiv_X_of_ne hab.symm]
  have hD_mul : ∀ g h : MvPolynomial σ R, D (g * h) = D g * h + g * D h := fun g h ↦ by
    simp only [D, pderiv_mul]; ring
  have hpa : ∀ g : MvPolynomial σ R, pderiv a (swapVar a b g) = swapVar a b (pderiv b g) := by
    intro g
    have h := pderiv_rename (R := R) (Equiv.swap a b).injective b g
    simpa only [Equiv.swap_apply_right, ← swapVar_apply] using h
  have hpb : ∀ g : MvPolynomial σ R, pderiv b (swapVar a b g) = swapVar a b (pderiv a g) := by
    intro g
    have h := pderiv_rename (R := R) (Equiv.swap a b).injective a g
    simpa only [Equiv.swap_apply_left, ← swapVar_apply] using h
  have hD_swap : ∀ g : MvPolynomial σ R, D (swapVar a b g) = swapVar a b (D g) := fun g ↦ by
    simp only [D, map_add, map_mul, swapVar_X_left, swapVar_X_right]
    rw [hpa, hpb]
    ring
  have hD_div : D (divDiff a b f) + divDiff a b f = divDiff a b (D f) := by
    apply (isRegular_X_sub_X hab).left
    calc (X a - X b) * (D (divDiff a b f) + divDiff a b f)
        = (X a - X b) * D (divDiff a b f) + D (X a - X b) * divDiff a b f := by
          rw [hD_sub]; ring
      _ = D ((X a - X b) * divDiff a b f) := by rw [hD_mul]; ring
      _ = D (f - swapVar a b f) := by rw [mul_divDiff]
      _ = D f - D (swapVar a b f) := by simp only [D, map_sub]; ring
      _ = D f - swapVar a b (D f) := by rw [hD_swap]
      _ = (X a - X b) * divDiff a b (D f) := (mul_divDiff a b (D f)).symm
  calc D (X b * divDiff a b f)
      = D (X b) * divDiff a b f + X b * D (divDiff a b f) := hD_mul _ _
    _ = X b * (D (divDiff a b f) + divDiff a b f) := by rw [hD_Xb]; ring
    _ = X b * divDiff a b (D f) := by rw [hD_div]

private lemma swapVar_comp_three_a {σ : Type*} (a b c : σ)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) (f : MvPolynomial σ R) :
    swapVar b c (swapVar a b f) = swapVar a b (swapVar a c f) := by
  classical
  rw [swapVar_apply, swapVar_apply, rename_rename, swapVar_apply, swapVar_apply, rename_rename]
  congr 1
  ext k
  by_cases hka : k = a <;> by_cases hkb : k = b <;> by_cases hkc : k = c <;>
    simp [Equiv.swap_apply_def, hka, hkb, hkc, hab, hab.symm, hac, hac.symm, hbc, hbc.symm]

private lemma swapVar_comp_three_b {σ : Type*} (a b c : σ)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) (f : MvPolynomial σ R) :
    swapVar a c (swapVar b c f) = swapVar a b (swapVar a c f) := by
  classical
  rw [swapVar_apply, swapVar_apply, rename_rename, swapVar_apply, swapVar_apply, rename_rename]
  congr 1
  ext k
  by_cases hka : k = a <;> by_cases hkb : k = b <;> by_cases hkc : k = c <;>
    simp [Equiv.swap_apply_def, hka, hkb, hkc, hab, hab.symm, hac, hac.symm, hbc, hbc.symm]

private lemma three_var_poly_cancel {A : Type*} [CommRing A]
    (xa xb xc g0 g1 g2 g3 g4 g5 : A) :
    ((xb * xc * (xb - xc) * (g0 - g2) - xb * xc * (xa - xc) * (g1 - g4)) -
      (xb * xc * (xb - xc) * (g0 - g1) + xb * xc * (xa - xb) * (g2 - g5))) +
    ((xb * xc * (xa - xc) * (g0 - g3) - xb * xc * (xb - xc) * (g1 - g5)) -
      (xb * xc * (xa - xc) * (g0 - g1) - xc * xc * (xa - xb) * (g3 - g4))) +
    ((xc * xc * (xa - xb) * (g0 - g3) + xa * xc * (xb - xc) * (g2 - g4)) -
      (xc * xc * (xa - xb) * (g0 - g2) - xb * xc * (xa - xc) * (g3 - g5))) = 0 := by
  ring

private lemma three_var_comm_identity {σ : Type*} (a b c : σ)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) (f : MvPolynomial σ R) :
    (X b * divDiff a b (X c * divDiff a c f) - X c * divDiff a c (X b * divDiff a b f)) +
      (X b * divDiff a b (X c * divDiff b c f) - X c * divDiff b c (X b * divDiff a b f)) +
      (X c * divDiff a c (X c * divDiff b c f) - X c * divDiff b c (X c * divDiff a c f)) = 0 := by
  classical
  apply (isRegular_X_sub_X hab).left
  apply (isRegular_X_sub_X hac).left
  apply (isRegular_X_sub_X hbc).left
  simp only [mul_zero]
  have h31 : swapVar b c (swapVar a b f) = swapVar a b (swapVar a c f) :=
    swapVar_comp_three_a a b c hab hac hbc f
  have h32 : swapVar b c (swapVar a c f) = swapVar a c (swapVar a b f) := by
    rw [swapVar_apply, swapVar_apply, rename_rename, swapVar_apply, swapVar_apply, rename_rename]
    congr 1
    ext k
    by_cases hka : k = a <;> by_cases hkb : k = b <;> by_cases hkc : k = c <;>
      simp [Equiv.swap_apply_def, hka, hkb, hkc, hab, hab.symm, hac, hac.symm, hbc, hbc.symm]
  have h33 : swapVar a c (swapVar b c f) = swapVar a b (swapVar a c f) :=
    swapVar_comp_three_b a b c hab hac hbc f
  have h34 : swapVar a b (swapVar b c f) = swapVar a c (swapVar a b f) := by
    rw [swapVar_comm b c, swapVar_comp_three_b a c b hac hab hbc.symm f,
      swapVar_comm a c, swapVar_comm c a]
  have t1 : (X b - X c) * ((X a - X c) * ((X a - X b) *
      (X b * divDiff a b (X c * divDiff a c f)))) =
      X b * X c * (X b - X c) * (f - swapVar a c f) -
        X b * X c * (X a - X c) * (swapVar a b f - swapVar a b (swapVar a c f)) := by
    calc (X b - X c) * ((X a - X c) * ((X a - X b) *
            (X b * divDiff a b (X c * divDiff a c f))))
        = X b * (X b - X c) * (X a - X c) *
            ((X a - X b) * divDiff a b (X c * divDiff a c f)) := by ring
      _ = X b * (X b - X c) * (X a - X c) *
            (X c * divDiff a c f - swapVar a b (X c * divDiff a c f)) := by rw [mul_divDiff]
      _ = X b * X c * (X b - X c) * ((X a - X c) * divDiff a c f) -
            X b * X c * (X a - X c) * ((X b - X c) * divDiff b c (swapVar a b f)) := by
          rw [map_mul, swapVar_X_of_ne hac.symm hbc.symm, swapVar_divDiff_of,
            Equiv.swap_apply_left, Equiv.swap_apply_of_ne_of_ne hac.symm hbc.symm]; ring
      _ = X b * X c * (X b - X c) * (f - swapVar a c f) -
            X b * X c * (X a - X c) * (swapVar a b f - swapVar a b (swapVar a c f)) := by
          rw [mul_divDiff, mul_divDiff, h31]
  have t2 : (X b - X c) * ((X a - X c) * ((X a - X b) *
      (X c * divDiff a c (X b * divDiff a b f)))) =
      X b * X c * (X b - X c) * (f - swapVar a b f) +
        X b * X c * (X a - X b) * (swapVar a c f - swapVar a c (swapVar a b f)) := by
    calc (X b - X c) * ((X a - X c) * ((X a - X b) *
            (X c * divDiff a c (X b * divDiff a b f))))
        = X c * (X b - X c) * (X a - X b) *
            ((X a - X c) * divDiff a c (X b * divDiff a b f)) := by ring
      _ = X c * (X b - X c) * (X a - X b) *
            (X b * divDiff a b f - swapVar a c (X b * divDiff a b f)) := by rw [mul_divDiff]
      _ = X b * X c * (X b - X c) * ((X a - X b) * divDiff a b f) +
            X b * X c * (X a - X b) * ((X b - X c) * divDiff b c (swapVar a c f)) := by
          rw [map_mul, swapVar_X_of_ne hab.symm hbc, swapVar_divDiff_of,
            Equiv.swap_apply_left, Equiv.swap_apply_of_ne_of_ne hab.symm hbc,
            divDiff_swap_indices c b]; ring
      _ = X b * X c * (X b - X c) * (f - swapVar a b f) +
            X b * X c * (X a - X b) * (swapVar a c f - swapVar a c (swapVar a b f)) := by
          rw [mul_divDiff, mul_divDiff, h32]
  have t3 : (X b - X c) * ((X a - X c) * ((X a - X b) *
      (X b * divDiff a b (X c * divDiff b c f)))) =
      X b * X c * (X a - X c) * (f - swapVar b c f) -
        X b * X c * (X b - X c) * (swapVar a b f - swapVar a c (swapVar a b f)) := by
    calc (X b - X c) * ((X a - X c) * ((X a - X b) *
            (X b * divDiff a b (X c * divDiff b c f))))
        = X b * (X b - X c) * (X a - X c) *
            ((X a - X b) * divDiff a b (X c * divDiff b c f)) := by ring
      _ = X b * (X b - X c) * (X a - X c) *
            (X c * divDiff b c f - swapVar a b (X c * divDiff b c f)) := by rw [mul_divDiff]
      _ = X b * X c * (X a - X c) * ((X b - X c) * divDiff b c f) -
            X b * X c * (X b - X c) * ((X a - X c) * divDiff a c (swapVar a b f)) := by
          rw [map_mul, swapVar_X_of_ne hac.symm hbc.symm, swapVar_divDiff_of,
            Equiv.swap_apply_right, Equiv.swap_apply_of_ne_of_ne hac.symm hbc.symm]; ring
      _ = X b * X c * (X a - X c) * (f - swapVar b c f) -
            X b * X c * (X b - X c) * (swapVar a b f - swapVar a c (swapVar a b f)) := by
          rw [mul_divDiff, mul_divDiff]
  have t4 : (X b - X c) * ((X a - X c) * ((X a - X b) *
      (X c * divDiff b c (X b * divDiff a b f)))) =
      X b * X c * (X a - X c) * (f - swapVar a b f) -
        X c * X c * (X a - X b) * (swapVar b c f - swapVar a b (swapVar a c f)) := by
    calc (X b - X c) * ((X a - X c) * ((X a - X b) *
            (X c * divDiff b c (X b * divDiff a b f))))
        = X c * (X a - X c) * (X a - X b) *
            ((X b - X c) * divDiff b c (X b * divDiff a b f)) := by ring
      _ = X c * (X a - X c) * (X a - X b) *
            (X b * divDiff a b f - swapVar b c (X b * divDiff a b f)) := by rw [mul_divDiff]
      _ = X b * X c * (X a - X c) * ((X a - X b) * divDiff a b f) -
            X c * X c * (X a - X b) * ((X a - X c) * divDiff a c (swapVar b c f)) := by
          rw [map_mul, swapVar_X_left, swapVar_divDiff_of,
            Equiv.swap_apply_of_ne_of_ne hab hac, Equiv.swap_apply_left]; ring
      _ = X b * X c * (X a - X c) * (f - swapVar a b f) -
            X c * X c * (X a - X b) * (swapVar b c f - swapVar a b (swapVar a c f)) := by
          rw [mul_divDiff, mul_divDiff, h33]
  have t5 : (X b - X c) * ((X a - X c) * ((X a - X b) *
      (X c * divDiff a c (X c * divDiff b c f)))) =
      X c * X c * (X a - X b) * (f - swapVar b c f) +
        X a * X c * (X b - X c) * (swapVar a c f - swapVar a b (swapVar a c f)) := by
    calc (X b - X c) * ((X a - X c) * ((X a - X b) *
            (X c * divDiff a c (X c * divDiff b c f))))
        = X c * (X b - X c) * (X a - X b) *
            ((X a - X c) * divDiff a c (X c * divDiff b c f)) := by ring
      _ = X c * (X b - X c) * (X a - X b) *
            (X c * divDiff b c f - swapVar a c (X c * divDiff b c f)) := by rw [mul_divDiff]
      _ = X c * X c * (X a - X b) * ((X b - X c) * divDiff b c f) +
            X a * X c * (X b - X c) * ((X a - X b) * divDiff a b (swapVar a c f)) := by
          rw [map_mul, swapVar_X_right, swapVar_divDiff_of,
            Equiv.swap_apply_of_ne_of_ne hab.symm hbc, Equiv.swap_apply_right,
            divDiff_swap_indices b a]; ring
      _ = X c * X c * (X a - X b) * (f - swapVar b c f) +
            X a * X c * (X b - X c) * (swapVar a c f - swapVar a b (swapVar a c f)) := by
          rw [mul_divDiff, mul_divDiff]
  have t6 : (X b - X c) * ((X a - X c) * ((X a - X b) *
      (X c * divDiff b c (X c * divDiff a c f)))) =
      X c * X c * (X a - X b) * (f - swapVar a c f) -
        X b * X c * (X a - X c) * (swapVar b c f - swapVar a c (swapVar a b f)) := by
    calc (X b - X c) * ((X a - X c) * ((X a - X b) *
            (X c * divDiff b c (X c * divDiff a c f))))
        = X c * (X a - X c) * (X a - X b) *
            ((X b - X c) * divDiff b c (X c * divDiff a c f)) := by ring
      _ = X c * (X a - X c) * (X a - X b) *
            (X c * divDiff a c f - swapVar b c (X c * divDiff a c f)) := by rw [mul_divDiff]
      _ = X c * X c * (X a - X b) * ((X a - X c) * divDiff a c f) -
            X b * X c * (X a - X c) * ((X a - X b) * divDiff a b (swapVar b c f)) := by
          rw [map_mul, swapVar_X_right, swapVar_divDiff_of,
            Equiv.swap_apply_of_ne_of_ne hab hac, Equiv.swap_apply_right]; ring
      _ = X c * X c * (X a - X b) * (f - swapVar a c f) -
            X b * X c * (X a - X c) * (swapVar b c f - swapVar a c (swapVar a b f)) := by
          rw [mul_divDiff, mul_divDiff, h34]
  simp only [mul_add, mul_sub]
  rw [t1, t2, t3, t4, t5, t6]
  exact three_var_poly_cancel (X a) (X b) (X c) f (swapVar a b f) (swapVar a c f) (swapVar b c f)
    (swapVar a b (swapVar a c f)) (swapVar a c (swapVar a b f))

private lemma cherednikOp_zero_one_alg {A : Type*} [CommRing A]
    (θ d01 d10 dm0 dm1 md0 md1 d0s1 s1d0 d1s0 s0d1 ms0 s0m ms1 s1m s01 s10
      d0f mf m2f s0f : A) :
    (d01 - θ * d0f - θ * dm0 + θ * d0s1 +
        θ * (md1 - θ * mf - θ * m2f + θ * ms1) +
        θ * (s0d1 - θ * s0f - θ * s0m + θ * s01)) -
      (d10 + θ * dm1 + θ * d1s0 -
        θ * (d0f + θ * mf + θ * s0f) -
        θ * (md0 + θ * m2f + θ * ms0) +
        θ * (s1d0 + θ * s1m + θ * s10)) =
      (d01 - d10) + θ * ((md0 + md1) - (dm0 + dm1)) +
        θ * ((d0s1 - s1d0) + (s0d1 - d1s0)) +
        θ * θ * ((ms0 - s0m) + (ms1 - s1m) + (s01 - s10)) := by
  ring

private lemma cherednikOp_zero_one_comm {N : ℕ} (hN : 2 ≤ N) (θ : R)
    (f : MvPolynomial (Fin N) R) :
    cherednikOp N θ ⟨0, by omega⟩ (cherednikOp N θ ⟨1, by omega⟩ f) =
      cherednikOp N θ ⟨1, by omega⟩ (cherednikOp N θ ⟨0, by omega⟩ f) := by
  let i0 : Fin N := ⟨0, by omega⟩
  let i1 : Fin N := ⟨1, by omega⟩
  have h01 : i0 ≠ i1 := by simp [i0, i1, Fin.ext_iff]
  let D0 : MvPolynomial (Fin N) R →ₗ[R] MvPolynomial (Fin N) R :=
    LinearMap.mulLeft R (X i0) ∘ₗ (pderiv i0).toLinearMap
  let D1 : MvPolynomial (Fin N) R →ₗ[R] MvPolynomial (Fin N) R :=
    LinearMap.mulLeft R (X i1) ∘ₗ (pderiv i1).toLinearMap
  let M : MvPolynomial (Fin N) R →ₗ[R] MvPolynomial (Fin N) R :=
    LinearMap.mulLeft R (X i1) ∘ₗ divDiff i0 i1
  let T (a k : Fin N) : MvPolynomial (Fin N) R →ₗ[R] MvPolynomial (Fin N) R :=
    LinearMap.mulLeft R (X k) ∘ₗ divDiff a k
  let S0 : MvPolynomial (Fin N) R →ₗ[R] MvPolynomial (Fin N) R := ∑ k ∈ Ioi i1, T i0 k
  let S1 : MvPolynomial (Fin N) R →ₗ[R] MvPolynomial (Fin N) R := ∑ k ∈ Ioi i1, T i1 k
  have hIio0 : Iio i0 = ∅ := by ext j; simp [Fin.lt_def, i0]
  have hD0_apply : ∀ g, D0 g = X i0 * pderiv i0 g := fun _ ↦ rfl
  have hD1_apply : ∀ g, D1 g = X i1 * pderiv i1 g := fun _ ↦ rfl
  have hM_apply : ∀ g, M g = X i1 * divDiff i0 i1 g := fun _ ↦ rfl
  have hT_apply : ∀ a k g, T a k g = X k * divDiff a k g := fun _ _ _ ↦ rfl
  have hxi0 : ∀ g, cherednikOp N θ i0 g = D0 g + C θ * M g + C θ * S0 g := fun g ↦ by
    simp only [cherednikOp_apply, i0, Nat.cast_zero, mul_zero, C_0, zero_mul,
      sub_zero, hIio0, sum_empty, zero_add, sum_Ioi_zero_eq_insert hN,
      hD0_apply, hM_apply, S0, LinearMap.sum_apply, hT_apply]
    ring
  have hxi1 : ∀ g, cherednikOp N θ i1 g =
      D1 g - C θ * g - C θ * M g + C θ * S1 g := fun g ↦ by
    simp only [cherednikOp_apply, i1, Nat.cast_one, mul_one, sum_Iio_one_eq_singleton hN,
      divDiff_swap_indices i1 i0, mul_neg,
      hD1_apply, hM_apply, S1, LinearMap.sum_apply, hT_apply]
    ring
  have hcomm_D : D0 (D1 f) = D1 (D0 f) := X_mul_pderiv_comm i0 i1 f
  have hcomm_M : D0 (M f) + D1 (M f) = M (D0 f + D1 f) :=
    add_pderiv_comm_X_mul_divDiff i0 i1 h01 f
  have hD0_S1 : D0 (S1 f) = S1 (D0 f) := by
    simp only [hD0_apply, S1, LinearMap.sum_apply, hT_apply, map_sum, mul_sum]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hk0 : i0 ≠ k := (lt_trans (by simp [i0, i1, Fin.lt_def]) (mem_Ioi.mp hk)).ne
    have hk1 : i1 ≠ k := (mem_Ioi.mp hk).ne
    rw [pderiv_mul, pderiv_X_of_ne hk0.symm, zero_mul, zero_add,
      divDiff_mul_of_swapVar_eq (swapVar_X_of_ne h01 hk0),
      pderiv_divDiff_of_ne h01 hk0]
    ring
  have hD1_S0 : D1 (S0 f) = S0 (D1 f) := by
    simp only [hD1_apply, S0, LinearMap.sum_apply, hT_apply, map_sum, mul_sum]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hk0 : i0 ≠ k := (lt_trans (by simp [i0, i1, Fin.lt_def]) (mem_Ioi.mp hk)).ne
    have hk1 : i1 ≠ k := (mem_Ioi.mp hk).ne
    rw [pderiv_mul, pderiv_X_of_ne hk1.symm, zero_mul, zero_add,
      divDiff_mul_of_swapVar_eq (swapVar_X_of_ne h01.symm hk1),
      pderiv_divDiff_of_ne h01.symm hk1]
    ring
  have hS01 : (M (S0 f) - S0 (M f)) + (M (S1 f) - S1 (M f)) + (S0 (S1 f) - S1 (S0 f)) = 0 := by
    have hdisj : ∀ k ∈ Ioi i1, ∀ l ∈ Ioi i1, k ≠ l →
        T i0 k (T i1 l f) = T i1 l (T i0 k f) := fun k hk l hl hkl ↦ by
      have hk0 : k ≠ i0 := (lt_trans (by simp [i0, i1, Fin.lt_def]) (mem_Ioi.mp hk)).ne'
      have hk1 : k ≠ i1 := (mem_Ioi.mp hk).ne'
      have hl0 : l ≠ i0 := (lt_trans (by simp [i0, i1, Fin.lt_def]) (mem_Ioi.mp hl)).ne'
      have hl1 : l ≠ i1 := (mem_Ioi.mp hl).ne'
      have hfix1 : swapVar i0 k (X l : MvPolynomial (Fin N) R) = X l :=
        swapVar_X_of_ne hl0 hkl.symm
      have hfix2 : swapVar i1 l (X k : MvPolynomial (Fin N) R) = X k :=
        swapVar_X_of_ne hk1 hkl
      simp only [hT_apply]
      rw [divDiff_mul_of_swapVar_eq hfix1, divDiff_mul_of_swapVar_eq hfix2,
        divDiff_comm_of_disjoint h01 hl0.symm hk1 hkl]
      ring
    have hS10 : S1 (S0 f) = ∑ k ∈ Ioi i1, ∑ l ∈ Ioi i1, T i1 l (T i0 k f) := by
      simp only [S0, S1, LinearMap.sum_apply, map_sum]
    have hS01' : S0 (S1 f) = ∑ k ∈ Ioi i1, ∑ l ∈ Ioi i1, T i0 k (T i1 l f) := by
      simp only [S0, S1, LinearMap.sum_apply, map_sum]
      exact Finset.sum_comm
    have hdiag : S0 (S1 f) - S1 (S0 f) =
        ∑ k ∈ Ioi i1, (T i0 k (T i1 k f) - T i1 k (T i0 k f)) := by
      rw [hS01', hS10, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      rw [← Finset.sum_sub_distrib, ← Finset.add_sum_erase _ _ hk]
      have hrest : ∑ l ∈ (Ioi i1).erase k, (T i0 k (T i1 l f) - T i1 l (T i0 k f)) = 0 :=
        Finset.sum_eq_zero fun l hl ↦
          sub_eq_zero.mpr (hdisj k hk l (mem_erase.mp hl).2 (mem_erase.mp hl).1.symm)
      rw [hrest, add_zero]
    rw [hdiag]
    simp only [S0, S1, LinearMap.sum_apply, map_sum, ← Finset.sum_sub_distrib,
      ← Finset.sum_add_distrib]
    refine Finset.sum_eq_zero fun k hk ↦ ?_
    have hk0 : i0 ≠ k := (lt_trans (by simp [i0, i1, Fin.lt_def]) (mem_Ioi.mp hk)).ne
    have hk1 : i1 ≠ k := (mem_Ioi.mp hk).ne
    simpa only [hM_apply, hT_apply] using three_var_comm_identity i0 i1 k h01 hk0 hk1 f
  have hC : ∀ (L : MvPolynomial (Fin N) R →ₗ[R] MvPolynomial (Fin N) R) (c : R) g,
      L (C c * g) = C c * L g := fun L c g ↦ by
    rw [← smul_eq_C_mul, LinearMap.map_smul, smul_eq_C_mul]
  rw [hxi0, hxi1, hxi1, hxi0]
  simp only [map_add, map_sub, hC]
  apply sub_eq_zero.mp
  rw [cherednikOp_zero_one_alg (C θ) (D0 (D1 f)) (D1 (D0 f)) (D0 (M f)) (D1 (M f))
    (M (D0 f)) (M (D1 f)) (D0 (S1 f)) (S1 (D0 f)) (D1 (S0 f)) (S0 (D1 f))
    (M (S0 f)) (S0 (M f)) (M (S1 f)) (S1 (M f)) (S0 (S1 f)) (S1 (S0 f))
    (D0 f) (M f) (M (M f)) (S0 f)]
  rw [hcomm_D, ← map_add M (D0 f) (D1 f), hcomm_M, hD0_S1, hD1_S0, hS01]
  simp

private lemma cherednikOp_zero_comm {N : ℕ} [NeZero N] (θ : R) (j : Fin N)
    (f : MvPolynomial (Fin N) R) :
    cherednikOp N θ 0 (cherednikOp N θ j f) = cherednikOp N θ j (cherednikOp N θ 0 f) := by
  suffices h : ∀ (k : ℕ) (hk : k < N) (g : MvPolynomial (Fin N) R),
      cherednikOp N θ 0 (cherednikOp N θ ⟨k, hk⟩ g) =
        cherednikOp N θ ⟨k, hk⟩ (cherednikOp N θ 0 g) from h j.val j.isLt f
  intro k
  induction k with
  | zero => intro hk g; rfl
  | succ k ih =>
    intro hk g
    let j0 : Fin N := ⟨k, by omega⟩
    let j1 : Fin N := ⟨k + 1, hk⟩
    have hsucc : ∀ p, cherednikOp N θ j1 p =
        adjSwap j0 hk (cherednikOp N θ j0 (adjSwap j0 hk p)) -
          θ • adjSwap j0 hk p := fun p ↦ by
      have h1 := cherednikOp_succ_comp_adjSwap θ j0 hk (adjSwap j0 hk p)
      rw [adjSwap_adjSwap] at h1
      have h2 := sub_eq_iff_eq_add.mp h1
      rw [h2, add_comm, ← sub_eq_add_neg]
    rcases eq_or_ne k 0 with rfl | hk0
    · exact cherednikOp_zero_one_comm (by omega) θ g
    · have h0_adj : ∀ p, cherednikOp N θ 0 (adjSwap j0 hk p) =
          adjSwap j0 hk (cherednikOp N θ 0 p) := fun p ↦
        cherednikOp_comp_adjSwap_of_ne θ 0 j0 hk
          (Fin.ext_iff.not.mpr (Ne.symm hk0)) (by simp [j0]) p
      rw [hsucc g, map_sub, LinearMap.map_smul, h0_adj, ih (by omega), h0_adj, ← hsucc]

/-- Pairwise commutativity of Cherednik operators (`thm:cherednik_ops`):
$\xi_i \xi_j = \xi_j \xi_i$. -/
theorem cherednikOp_comm {N : ℕ} (θ : R) (i j : Fin N) (f : MvPolynomial (Fin N) R) :
    cherednikOp N θ i (cherednikOp N θ j f) = cherednikOp N θ j (cherednikOp N θ i f) := by
  cases N with
  | zero => exact i.elim0
  | succ N =>
    suffices h : ∀ (m : ℕ) (i j : Fin (N + 1)) (f : MvPolynomial (Fin (N + 1)) R),
        i.val = m → i.val ≤ j.val →
        cherednikOp (N + 1) θ i (cherednikOp (N + 1) θ j f) =
          cherednikOp (N + 1) θ j (cherednikOp (N + 1) θ i f) by
      rcases le_total i.val j.val with hij | hji
      · exact h i.val i j f rfl hij
      · exact (h j.val j i f rfl hji).symm
    intro m
    induction m with
    | zero =>
      intro i j f hi0 _
      have hi : i = 0 := Fin.ext hi0
      subst hi
      exact cherednikOp_zero_comm θ j f
    | succ m ih =>
      intro i j f hi hij
      let i' : Fin (N + 1) := ⟨m, by omega⟩
      let j' : Fin (N + 1) := ⟨j.val - 1, by omega⟩
      have hi' : i'.val + 1 < N + 1 := by simpa [i', ← hi] using i.isLt
      have hj' : j'.val + 1 < N + 1 := by
        have := j.isLt
        simp only [j']; omega
      have hi_eq : (⟨i'.val + 1, hi'⟩ : Fin (N + 1)) = i := Fin.ext (by simp [i', hi])
      have hj_eq : (⟨j'.val + 1, hj'⟩ : Fin (N + 1)) = j := Fin.ext (by simp only [j']; omega)
      apply knopSahiPhi_injective (N + 1)
      conv_lhs => rw [← hi_eq, ← hj_eq]
      conv_rhs => rw [← hi_eq, ← hj_eq]
      rw [← cherednikOp_comp_knopSahiPhi_castSucc θ j' hj',
        ← cherednikOp_comp_knopSahiPhi_castSucc θ i' hi',
        ← cherednikOp_comp_knopSahiPhi_castSucc θ i' hi',
        ← cherednikOp_comp_knopSahiPhi_castSucc θ j' hj']
      exact ih i' j' (knopSahiPhi (N + 1) f) rfl (by simp only [i', j']; omega)

end Commutativity

end TauCeti
