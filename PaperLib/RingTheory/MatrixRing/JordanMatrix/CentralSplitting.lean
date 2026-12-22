module

public import PaperLib.Algebra.Field.JordanHom
public import PaperLib.RingTheory.Idempotents.Peirce
public import Mathlib.LinearAlgebra.Matrix.Rank

import PaperLib.RingTheory.MatrixRing.JordanMatrix.IdempotentMap
import TauCeti.RingTheory.Idempotents.Corner.Basic

/-!
# Jacobson–Rickart Central Splitting for Jordan Homomorphisms of Matrix Algebras

Proves the Jacobson–Rickart central splitting theorem (1950) for Jordan ring homomorphisms on
matrix rings and algebras containing a system of matrix units `e : I → I → A`:

1. Relative to any system of matrix units `e : I → I → A` (`2 ≤ Fintype.card I`) in an associative
   unital ring `A`, if `B` is additively `2`-torsion-free (`∀ x : B, (2 : ℕ) • x = 0 → x = 0`), then
   every Jordan ring homomorphism `φ : A → B` into an associative unital ring `B` decomposes along
   orthogonal idempotents `e₁, e₂ : B` summing to `1` and commuting with `φ A`, such that
   `a ↦ φ a * e₁` is multiplicative and `a ↦ φ a * e₂` is anti-multiplicative.
2. More generally, the matrix-unit splitting operates uniformly whenever the diagonal corner
   cross-products `(φ (e t t) * φ (e r t) * φ (e r r)) * φ z * (φ (e r r) * φ (e r t) * φ (e t t))`
   and `(φ (e t t) * φ (e t r) * φ (e r r)) * φ z * (φ (e r r) * φ (e t r) * φ (e t t))` vanish
   for `e r r * z * e r r = z`. In particular, for any `F`-linear Jordan ring homomorphism
   `φ : Matrix n n F →ₗ[F] B` over **any** commutative ring `F` (in arbitrary characteristic,
   including `ZMod 2`) and any finite index type `n` (including `IsEmpty n` and
   `Fintype.card n = 1`), `φ` splits unconditionally along orthogonal idempotents `e₁, e₂ : B`
   (`e₁ + e₂ = 1`, commuting with `φ A`) into an `F`-algebra homomorphism
   `φ₁ : Matrix n n F →ₐ[F] he₁.Corner` and an `F`-algebra anti-homomorphism
   `φ₂ : Matrix n n F →ₐ[F] (he₂.Corner)ᵐᵒᵖ` satisfying `φ A = (φ₁ A : B) + ((φ₂ A).unop : B)`.
3. Positive witness on `M₂(ℚ) → M₂(ℚ) × M₂(ℚ)` with both components nonzero
   (`PaperLib.Matrix.exists_isJordanRingHom_split_non_trivial_rat`) and sharpness witness
   (`PaperLib.Matrix.not_exists_central_splitting_of_normalizedRank_map_zmod_two`) showing that
   unital normalized-rank-preserving (and idempotent-preserving) maps in characteristic `2` fail to
   split.

## Main declarations

* `PaperLib.Ring.IsMatrixUnits.exists_central_splitting_of_isJordanRingHom`: Jacobson–Rickart
  central splitting relative to a matrix-unit system `e : I → I → A` (`2 ≤ Fintype.card I`) when
  `B` is `2`-torsion-free.
* `PaperLib.Matrix.exists_central_splitting_of_isJordanRingHom`: characteristic-free unital
  `F`-algebra central splitting for any `φ : Matrix n n F →ₗ[F] B` satisfying `IsJordanRingHom φ`.
* `PaperLib.Matrix.exists_isJordanRingHom_split_non_trivial_rat`: genuine `M₂(ℚ) → M₂(ℚ) × M₂(ℚ)`
  Jordan homomorphism with both `e₁ ≠ 0` and `e₂ ≠ 0`.
* `PaperLib.Matrix.not_exists_central_splitting_of_normalizedRank_map_zmod_two`: unital
  rank-doubling map `M₂(ZMod 2) →ₗ[ZMod 2] M₄(ZMod 2)` preserving normalized rank and idempotents
  that cannot admit a multiplicative/anti-multiplicative central splitting.

## References

* Oksana Bezushchak, *Normalized Rank- and Determinant-Preserving Mappings of Locally Matrix
  Algebras*, arXiv:2601.06950 (2026) (source licensed under CC BY 4.0).
-/

public section

namespace PaperLib

namespace Ring

namespace IsMatrixUnits

section CentralSplitting

private theorem central_splitting_core {I A B : Type*} [Fintype I] [Ring A] [Ring B]
    {e : I → I → A} (he : _root_.Ring.IsMatrixUnits e) (hI : 2 ≤ Fintype.card I)
    {φ : A → B} (hφ : IsJordanRingHom φ)
    (hdiag_vanish : ∀ ⦃r t : I⦄, r ≠ t → ∀ ⦃z : A⦄, e r r * z * e r r = z →
      (φ (e t t) * φ (e r t) * φ (e r r)) * φ z * (φ (e r r) * φ (e r t) * φ (e t t)) = 0 ∧
      (φ (e t t) * φ (e t r) * φ (e r r)) * φ z * (φ (e r r) * φ (e t r) * φ (e t t)) = 0) :
    ∃ (e₁ e₂ : B),
      IsIdempotentElem e₁ ∧ IsIdempotentElem e₂ ∧
      e₁ * e₂ = 0 ∧ e₂ * e₁ = 0 ∧ e₁ + e₂ = 1 ∧
      (∀ a : A, e₁ * φ a = φ a * e₁) ∧
      (∀ a : A, e₂ * φ a = φ a * e₂) ∧
      (∀ a b : A, φ (a * b) * e₁ = (φ a * e₁) * (φ b * e₁)) ∧
      (∀ a b : A, φ (a * b) * e₂ = (φ b * e₂) * (φ a * e₂)) := by
  classical
  let φAdd : A →+ B := hφ.toAddMonoidHom
  let f : I → B := fun i ↦ φ (e i i)
  let w : I → I → B := fun i j ↦ φ (e i j)
  let u : I → I → B := fun i j ↦ f i * w i j * f j
  let v : I → I → B := fun i j ↦ f j * w i j * f i
  have hf_sq (i : I) : f i * f i = f i := by
    change φ (e i i) * φ (e i i) = φ (e i i)
    rw [← sq, ← hφ.map_sq, sq, he.mul_same]
  have hf_orth {i j : I} (hij : i ≠ j) : f i * f j = 0 := by
    have hanti : f i * f j + f j * f i = 0 := by
      change φ (e i i) * φ (e j j) + φ (e j j) * φ (e i i) = 0
      rw [← hφ.map_anticommutator, he.mul_of_ne i j hij, he.mul_of_ne j i hij.symm, add_zero,
        hφ.map_zero]
    have haba : f i * f j * f i = 0 := by
      change φ (e i i) * φ (e j j) * φ (e i i) = 0
      rw [← hφ.map_mul_self, he.mul_of_ne i j hij, zero_mul, hφ.map_zero]
    calc f i * f j = f i * (f i * f j + f j * f i) := by
          rw [mul_add, ← mul_assoc, hf_sq, ← mul_assoc, haba, add_zero]
      _ = 0 := by rw [hanti, mul_zero]
  have hfu (i j : I) : f i * u i j = u i j := by simp only [u, ← mul_assoc, hf_sq]
  have huf (i j : I) : u i j * f j = u i j := by simp only [u, mul_assoc, hf_sq]
  have hfv (i j : I) : f j * v i j = v i j := by simp only [v, ← mul_assoc, hf_sq]
  have hvf (i j : I) : v i j * f i = v i j := by simp only [v, mul_assoc, hf_sq]
  have hmid0 {a b : B} {r s : I} (hrs : r ≠ s) (ha : a * f r = a) (hb : f s * b = b) :
      a * b = 0 := by
    calc a * b = (a * f r) * (f s * b) := by rw [ha, hb]
      _ = a * (f r * f s) * b := by simp only [mul_assoc]
      _ = 0 := by rw [hf_orth hrs, mul_zero, zero_mul]
  have hw_eq {i j : I} (hij : i ≠ j) : w i j = u i j + v i j := by
    have hji : j ≠ i := Ne.symm hij
    have hpeirce : (e i i + e j j) * e i j * (e i i + e j j) = e i j := by
      simp only [add_mul, mul_add, he.mul_same, he.mul_of_ne j j hji, he.mul_of_ne i i hji,
        add_zero, zero_add]
    have hfiw : f i * w i j * f i = 0 := by
      change φ (e i i) * φ (e i j) * φ (e i i) = 0
      rw [← hφ.map_mul_self, he.mul_same i i j, he.mul_of_ne i i hji, hφ.map_zero]
    have hfjw : f j * w i j * f j = 0 := by
      change φ (e j j) * φ (e i j) * φ (e j j) = 0
      rw [← hφ.map_mul_self, he.mul_of_ne j j hji, zero_mul, hφ.map_zero]
    calc w i j = (f i + f j) * w i j * (f i + f j) := by
          change φ (e i j) = (φ (e i i) + φ (e j j)) * φ (e i j) * (φ (e i i) + φ (e j j))
          rw [← hφ.map_add, ← hφ.map_mul_self, hpeirce]
      _ = u i j + v i j := by
          simp only [add_mul, mul_add, hfiw, hfjw, add_comm, add_zero]
          rfl
  have huv_zero {i j : I} (hij : i ≠ j) : u i j * v i j = 0 ∧ v i j * u i j = 0 := by
    have hsq : w i j * w i j = 0 := by
      change φ (e i j) * φ (e i j) = 0
      rw [← sq, ← hφ.map_sq, sq, he.mul_of_ne i j hij.symm, hφ.map_zero]
    have hsum : u i j * v i j + v i j * u i j = 0 := by
      rw [hw_eq hij] at hsq
      simp only [add_mul, mul_add, hmid0 hij.symm (huf i j) (hfu i j),
        hmid0 hij (hvf i j) (hfv i j), zero_add, add_zero] at hsq
      rwa [add_comm] at hsq
    have h1 : u i j * v i j = 0 := by
      calc u i j * v i j = f i * (u i j * v i j + v i j * u i j) := by
            rw [mul_add, ← mul_assoc (f i) (u i j), hfu, ← mul_assoc (f i) (v i j),
              hmid0 hij (hf_sq i) (hfv i j), zero_mul, add_zero]
        _ = 0 := by rw [hsum, mul_zero]
    exact ⟨h1, by rwa [h1, zero_add] at hsum⟩
  have huv_sum {i j : I} (hij : i ≠ j) : u i j * u j i + v j i * v i j = f i := by
    have hanti : w i j * w j i + w j i * w i j = f i + f j := by
      change φ (e i j) * φ (e j i) + φ (e j i) * φ (e i j) = φ (e i i) + φ (e j j)
      rw [← hφ.map_anticommutator, he.mul_same, he.mul_same, hφ.map_add]
    rw [hw_eq hij, hw_eq hij.symm] at hanti
    simp only [add_mul, mul_add, hmid0 hij.symm (huf i j) (hfv j i),
      hmid0 hij (hvf i j) (hfu j i), hmid0 hij (huf j i) (hfv i j),
      hmid0 hij.symm (hvf j i) (hfu i j), add_zero, zero_add] at hanti
    have hmul := congrArg (f i * ·) hanti
    simp only [mul_add, ← mul_assoc (f i) (u i j), hfu, ← mul_assoc (f i) (v i j),
      ← mul_assoc (f i) (u j i), hmid0 hij (hf_sq i) (hfv i j), hmid0 hij (hf_sq i) (hfu j i),
      zero_mul, ← mul_assoc (f i) (v j i), hfv, hf_sq, hf_orth hij, add_zero, zero_add] at hmul
    exact hmul
  have hu_pi {i j : I} (hij : i ≠ j) : u i j * u j i * u i j = u i j := by
    calc u i j * u j i * u i j = (u i j * u j i + v j i * v i j) * u i j := by
          rw [add_mul, mul_assoc (v j i), (huv_zero hij).2, mul_zero, add_zero]
      _ = u i j := by rw [huv_sum hij, hfu]
  have hv_pi {i j : I} (hij : i ≠ j) : v i j * v j i * v i j = v i j := by
    calc v i j * v j i * v i j = v i j * (u i j * u j i + v j i * v i j) := by
          rw [mul_add, ← mul_assoc (v i j) (u i j), (huv_zero hij).2, zero_mul, zero_add,
            mul_assoc]
      _ = v i j := by rw [huv_sum hij, hvf]
  have hu_triple {i j k : I} (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k) :
      u i j * u j k = u i k ∧ v j k * v i j = v i k := by
    have hanti : w i j * w j k + w j k * w i j = w i k := by
      change φ (e i j) * φ (e j k) + φ (e j k) * φ (e i j) = φ (e i k)
      rw [← hφ.map_anticommutator, he.mul_same i j k, he.mul_of_ne j j hik.symm, add_zero]
    rw [hw_eq hij, hw_eq hjk, hw_eq hik] at hanti
    simp only [add_mul, mul_add, hmid0 hjk (huf i j) (hfv j k), hmid0 hij (hvf i j) (hfu j k),
      hmid0 hik (hvf i j) (hfv j k), hmid0 hik.symm (huf j k) (hfu i j),
      hmid0 hjk.symm (huf j k) (hfv i j), hmid0 hij.symm (hvf j k) (hfu i j),
      add_zero, zero_add] at hanti
    have hL := congrArg (f i * ·) hanti
    have hR := congrArg (f k * ·) hanti
    simp only [mul_add, ← mul_assoc (f i) (u i j), hfu, ← mul_assoc (f i) (v j k),
      hmid0 hik (hf_sq i) (hfv j k), zero_mul, hmid0 hik (hf_sq i) (hfv i k), add_zero] at hL
    simp only [mul_add, ← mul_assoc (f k) (u i j), hmid0 hik.symm (hf_sq k) (hfu i j),
      zero_mul, hmid0 hik.symm (hf_sq k) (hfu i k), ← mul_assoc (f k) (v j k), hfv,
      zero_add] at hR
    exact ⟨hL, hR⟩
  have huv_triple_zero {i j k : I} (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k) :
      u i j * v k j = 0 := by
    have hanti : w i j * w k j + w k j * w i j = 0 := by
      change φ (e i j) * φ (e k j) + φ (e k j) * φ (e i j) = 0
      rw [← hφ.map_anticommutator, he.mul_of_ne i j hjk, he.mul_of_ne k j hij.symm, add_zero,
        hφ.map_zero]
    rw [hw_eq hij, hw_eq hjk.symm] at hanti
    simp only [add_mul, mul_add, hmid0 hjk (huf i j) (hfu k j), hmid0 hik (hvf i j) (hfu k j),
      hmid0 hij (hvf i j) (hfv k j), hmid0 hij.symm (huf k j) (hfu i j),
      hmid0 hik.symm (hvf k j) (hfu i j), hmid0 hjk.symm (hvf k j) (hfv i j),
      add_zero, zero_add] at hanti
    have hL := congrArg (f i * ·) hanti
    simp only [mul_add, ← mul_assoc (f i) (u i j), hfu, ← mul_assoc (f i) (u k j),
      hmid0 hik (hf_sq i) (hfu k j), zero_mul, add_zero, mul_zero] at hL
    exact hL
  have hp1_indep {i j k : I} (hij : i ≠ j) (hik : i ≠ k) : u i j * u j i = u i k * u k i := by
    rcases eq_or_ne j k with rfl | hjk
    · rfl
    · calc u i j * u j i = u i j * (u j k * u k j + v k j * v j k) * u j i := by
            rw [huv_sum hjk, huf i j]
        _ = (u i j * u j k) * (u k j * u j i) + (u i j * v k j) * v j k * u j i := by
            simp only [mul_add, add_mul, mul_assoc]
        _ = u i k * u k i := by
            rw [(hu_triple hij hjk hik).1, (hu_triple hjk.symm hij.symm hik.symm).1,
              huv_triple_zero hij hjk hik, zero_mul, zero_mul, add_zero]
  have hp2_indep {i j k : I} (hij : i ≠ j) (hik : i ≠ k) : v j i * v i j = v k i * v i k := by
    have h1 := huv_sum hij; rw [hp1_indep hij hik] at h1
    exact add_left_cancel (h1.trans (huv_sum hik).symm)
  have hex_pair : ∃ z₀ z₁ : I, z₀ ≠ z₁ := Fintype.one_lt_card_iff.mp (by omega)
  obtain ⟨z0, z1, hz01⟩ := hex_pair
  let other : I → I := fun i ↦ if i = z0 then z1 else z0
  have hother (i : I) : i ≠ other i := by
    dsimp only [other]; split_ifs with h <;> [exact h ▸ hz01; exact h]
  let p1 : I → B := fun i ↦ u i (other i) * u (other i) i
  let p2 : I → B := fun i ↦ v (other i) i * v i (other i)
  have hp1_eq {i j : I} (hij : i ≠ j) : p1 i = u i j * u j i := hp1_indep (hother i) hij
  have hp2_eq {i j : I} (hij : i ≠ j) : p2 i = v j i * v i j := hp2_indep (hother i) hij
  have hp_sum (i : I) : p1 i + p2 i = f i := huv_sum (hother i)
  have hp1_sq (i : I) : p1 i * p1 i = p1 i := by
    change (u i (other i) * u (other i) i) * _ = _
    rw [← mul_assoc (u i (other i) * _), hu_pi (hother i)]
  have hp2_sq (i : I) : p2 i * p2 i = p2 i := by
    change (v (other i) i * v i (other i)) * _ = _
    rw [mul_assoc (v (other i) i), ← mul_assoc (v i (other i)), hv_pi (hother i)]
  have hp1_f (i : I) : f i * p1 i = p1 i ∧ p1 i * f i = p1 i :=
    ⟨by change f i * (u i (other i) * u (other i) i) = _; rw [← mul_assoc, hfu],
     by change (u i (other i) * u (other i) i) * f i = _; rw [mul_assoc, huf]⟩
  have hp2_f (i : I) : f i * p2 i = p2 i ∧ p2 i * f i = p2 i :=
    ⟨by change f i * (v (other i) i * v i (other i)) = _; rw [← mul_assoc, hfv],
     by change (v (other i) i * v i (other i)) * f i = _; rw [mul_assoc, hvf]⟩
  have hp12_orth (i j : I) : p1 i * p2 j = 0 ∧ p2 i * p1 j = 0 := by
    rcases eq_or_ne i j with rfl | hij
    · exact ⟨by change u i _ * u _ i * (v _ i * v i _) = 0
                rw [mul_assoc (u i _), ← mul_assoc (u _ i), (huv_zero (hother i).symm).1,
                  zero_mul, mul_zero],
             by change v _ i * v i _ * (u i _ * u _ i) = 0
                rw [mul_assoc (v _ i), ← mul_assoc (v i _), (huv_zero (hother i)).2,
                  zero_mul, mul_zero]⟩
    · exact ⟨hmid0 hij (hp1_f i).2 (hp2_f j).1, hmid0 hij (hp2_f i).2 (hp1_f j).1⟩
  have hsum_idem {q : I → B} (hq : ∀ i, q i * q i = q i)
      (hqf : ∀ i, f i * q i = q i ∧ q i * f i = q i) : IsIdempotentElem (∑ i, q i) := by
    change (∑ i, q i) * (∑ j, q j) = ∑ i, q i; rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun i _ ↦ by
      rw [Finset.mul_sum, Finset.sum_eq_single i (fun j _ hji ↦
        hmid0 hji.symm (hqf i).2 (hqf j).1) (by simp), hq i]
  have hsum_f {q : I → B} (hqf : ∀ i, f i * q i = q i ∧ q i * f i = q i) (i : I) :
      (∑ j, q j) * f i = q i ∧ f i * (∑ j, q j) = q i :=
    ⟨by rw [Finset.sum_mul, Finset.sum_eq_single i (fun j _ hji ↦
          hmid0 hji (hqf j).2 (hf_sq i)) (by simp), (hqf i).2],
     by rw [Finset.mul_sum, Finset.sum_eq_single i (fun j _ hji ↦
          hmid0 hji.symm (hf_sq i) (hqf j).1) (by simp), (hqf i).1]⟩
  let E₁ : B := ∑ i, p1 i; let E₂ : B := ∑ i, p2 i
  have hE1_idem : IsIdempotentElem E₁ := hsum_idem hp1_sq hp1_f
  have hE2_idem : IsIdempotentElem E₂ := hsum_idem hp2_sq hp2_f
  have hE12 : E₁ * E₂ = 0 := by
    simp only [E₁, E₂, Finset.sum_mul, Finset.mul_sum]
    exact Finset.sum_eq_zero fun i _ ↦ Finset.sum_eq_zero fun j _ ↦ (hp12_orth j i).1
  have hE21 : E₂ * E₁ = 0 := by
    simp only [E₁, E₂, Finset.sum_mul, Finset.mul_sum]
    exact Finset.sum_eq_zero fun i _ ↦ Finset.sum_eq_zero fun j _ ↦ (hp12_orth j i).2
  have hE_sum : E₁ + E₂ = 1 := by
    calc E₁ + E₂ = ∑ i : I, (p1 i + p2 i) := Finset.sum_add_distrib.symm
      _ = ∑ i : I, f i := Finset.sum_congr rfl fun i _ ↦ hp_sum i
      _ = φ (∑ i : I, e i i) := (map_sum φAdd _ Finset.univ).symm
      _ = 1 := by rw [he.sum_diag, hφ.map_one]
  have hE1_f (i : I) : E₁ * f i = p1 i ∧ f i * E₁ = p1 i := hsum_f hp1_f i
  have hE2_f (i : I) : E₂ * f i = p2 i ∧ f i * E₂ = p2 i := hsum_f hp2_f i
  have hp1_u {i j : I} (hij : i ≠ j) : p1 i * u i j = u i j ∧ u i j * p1 j = u i j :=
    ⟨by rw [hp1_eq hij, hu_pi hij], by rw [hp1_eq hij.symm, ← mul_assoc, hu_pi hij]⟩
  have hp2_v {i j : I} (hij : i ≠ j) : p2 j * v i j = v i j ∧ v i j * p2 i = v i j :=
    ⟨by rw [hp2_eq hij.symm, hv_pi hij], by rw [hp2_eq hij, ← mul_assoc, hv_pi hij]⟩
  have hE1_u {i j : I} (hij : i ≠ j) : E₁ * u i j = u i j ∧ u i j * E₁ = u i j :=
    ⟨by conv_lhs => rw [← hfu i j]; rw [← mul_assoc, (hE1_f i).1, (hp1_u hij).1],
     by conv_lhs => rw [← huf i j]; rw [mul_assoc, (hE1_f j).2, (hp1_u hij).2]⟩
  have hE2_v {i j : I} (hij : i ≠ j) : E₂ * v i j = v i j ∧ v i j * E₂ = v i j :=
    ⟨by conv_lhs => rw [← hfv i j]; rw [← mul_assoc, (hE2_f j).1, (hp2_v hij).1],
     by conv_lhs => rw [← hvf i j]; rw [mul_assoc, (hE2_f i).2, (hp2_v hij).2]⟩
  have hE1_v {i j : I} (hij : i ≠ j) : E₁ * v i j = 0 ∧ v i j * E₁ = 0 :=
    ⟨by rw [← (hE2_v hij).1, ← mul_assoc, hE12, zero_mul],
     by rw [← (hE2_v hij).2, mul_assoc, hE21, mul_zero]⟩
  have hE2_u {i j : I} (hij : i ≠ j) : E₂ * u i j = 0 ∧ u i j * E₂ = 0 :=
    ⟨by rw [← (hE1_u hij).1, ← mul_assoc, hE21, zero_mul],
     by rw [← (hE1_u hij).2, mul_assoc, hE12, mul_zero]⟩
  have hdiag_f {r : I} {x : A} (hx : e r r * x * e r r = x) :
      f r * φ x = φ x ∧ φ x * f r = φ x := by
    have haba : f r * φ x * f r = φ x := by
      change φ (e r r) * φ x * φ (e r r) = φ x
      rw [← hφ.map_mul_self, hx]
    exact ⟨by rw [← haba, ← mul_assoc, ← mul_assoc, hf_sq], by rw [← haba, mul_assoc, hf_sq]⟩
  have hdiag_mul_e {r t : I} (hrt : r ≠ t) {x : A} (hx : e r r * x * e r r = x) :
      φ (x * e r t) = φ x * u r t + v r t * φ x := by
    have hertx : e r t * x = 0 := by
      rw [← hx, ← mul_assoc, ← mul_assoc, he.mul_of_ne r r hrt.symm, zero_mul, zero_mul]
    have hanti : φ (x * e r t) = φ x * w r t + w r t * φ x := by
      rw [← add_zero (x * e r t), ← hertx, hφ.map_anticommutator x (e r t)]
    rw [hanti, hw_eq hrt, mul_add, add_mul, hmid0 hrt (hdiag_f hx).2 (hfv r t),
      hmid0 hrt.symm (huf r t) (hdiag_f hx).1, add_zero, zero_add]
  have hdiag_comm {r : I} {x : A} (hx : e r r * x * e r r = x) :
      p2 r * φ x * p1 r = 0 ∧ p1 r * φ x * p2 r = 0 := by
    let t := other r; have hrt : r ≠ t := hother r
    obtain ⟨hvu0, huv0⟩ := hdiag_vanish hrt hx
    refine ⟨?_, ?_⟩
    · calc p2 r * φ x * p1 r = v t r * (v r t * φ x * u r t) * u t r := by
            rw [hp2_eq hrt, hp1_eq hrt]; simp only [mul_assoc]
        _ = 0 := by rw [hvu0, mul_zero, zero_mul]
    · calc p1 r * φ x * p2 r = u r t * (u t r * φ x * v t r) * v r t := by
            rw [hp1_eq hrt, hp2_eq hrt]; simp only [mul_assoc]
        _ = 0 := by rw [huv0, mul_zero, zero_mul]
  have hE_comm_diag {r : I} {x : A} (hx : e r r * x * e r r = x) :
      E₁ * φ x = φ x * E₁ ∧ E₂ * φ x = φ x * E₂ := by
    have hside {E p q : B} (hEf : E * f r = p ∧ f r * E = p) (hpq : p + q = f r)
        (hpq0 : p * φ x * q = 0) (hqp0 : q * φ x * p = 0) : E * φ x = φ x * E := by
      have hL : E * φ x = p * φ x * p := by
        calc E * φ x = E * (f r * φ x) := by rw [(hdiag_f hx).1]
          _ = p * (φ x * f r) := by rw [← mul_assoc, hEf.1, (hdiag_f hx).2]
          _ = p * φ x * p + p * φ x * q := by rw [← hpq, ← mul_assoc p (φ x), mul_add]
          _ = p * φ x * p := by rw [hpq0, add_zero]
      have hR : φ x * E = p * φ x * p := by
        calc φ x * E = (φ x * f r) * E := by rw [(hdiag_f hx).2]
          _ = (f r * φ x) * p := by rw [mul_assoc, hEf.2, (hdiag_f hx).1]
          _ = p * φ x * p := by rw [← hpq, add_mul, add_mul, hqp0, add_zero]
      exact hL.trans hR.symm
    exact ⟨hside (hE1_f r) (hp_sum r) (hdiag_comm hx).2 (hdiag_comm hx).1,
      hside (hE2_f r) (by rw [add_comm, hp_sum]) (hdiag_comm hx).1 (hdiag_comm hx).2⟩
  have hE_comm (a : A) : E₁ * φ a = φ a * E₁ ∧ E₂ * φ a = φ a * E₂ := by
    have ha_decomp : a = ∑ r : I, ∑ s : I, e r r * a * e s s := by
      calc a = (∑ r : I, e r r) * a * (∑ s : I, e s s) := by rw [he.sum_diag, one_mul, mul_one]
        _ = ∑ r : I, ∑ s : I, e r r * a * e s s := by
            rw [Finset.sum_mul, Finset.sum_mul]
            exact Finset.sum_congr rfl fun r _ ↦ Finset.mul_sum _ _ _
    have hE1_sum : E₁ * φ a = ∑ r : I, ∑ s : I, E₁ * φ (e r r * a * e s s) := by
      conv_lhs => rw [ha_decomp]
      change E₁ * φAdd _ = _
      simp only [map_sum, Finset.mul_sum]
      rfl
    have hE1_sum' : φ a * E₁ = ∑ r : I, ∑ s : I, φ (e r r * a * e s s) * E₁ := by
      conv_lhs => rw [ha_decomp]
      change φAdd _ * E₁ = _
      simp only [map_sum, Finset.sum_mul]
      rfl
    have hE2_sum : E₂ * φ a = ∑ r : I, ∑ s : I, E₂ * φ (e r r * a * e s s) := by
      conv_lhs => rw [ha_decomp]
      change E₂ * φAdd _ = _
      simp only [map_sum, Finset.mul_sum]
      rfl
    have hE2_sum' : φ a * E₂ = ∑ r : I, ∑ s : I, φ (e r r * a * e s s) * E₂ := by
      conv_lhs => rw [ha_decomp]
      change φAdd _ * E₂ = _
      simp only [map_sum, Finset.sum_mul]
      rfl
    have hblock (r s : I) :
        E₁ * φ (e r r * a * e s s) = φ (e r r * a * e s s) * E₁ ∧
          E₂ * φ (e r r * a * e s s) = φ (e r r * a * e s s) * E₂ := by
      rcases eq_or_ne r s with rfl | hrs
      · exact hE_comm_diag (by
          rw [← mul_assoc (e r r), ← mul_assoc (e r r), he.mul_same, mul_assoc, he.mul_same])
      · let d : A := e r r * a * e s r
        have hd : e r r * d * e r r = d := by
          dsimp only [d]; rw [← mul_assoc (e r r), ← mul_assoc (e r r), he.mul_same, mul_assoc,
            he.mul_same]
        have hblock_eq : e r r * a * e s s = d * e r s := by
          simp only [d, mul_assoc, he.mul_same]
        rw [hblock_eq, hdiag_mul_e hrs hd]
        have hcd := hE_comm_diag hd
        have hstep {E : B} (hEd : E * φ d = φ d * E) (hEu : E * u r s = u r s * E)
            (hEv : E * v r s = v r s * E) :
            E * (φ d * u r s + v r s * φ d) = (φ d * u r s + v r s * φ d) * E := by
          calc E * (φ d * u r s + v r s * φ d)
            _ = φ d * (E * u r s) + (E * v r s) * φ d := by
                rw [mul_add, ← mul_assoc E (φ d), hEd, mul_assoc (φ d), ← mul_assoc E (v r s)]
            _ = φ d * (u r s * E) + v r s * (E * φ d) := by rw [hEu, hEv, mul_assoc (v r s)]
            _ = (φ d * u r s + v r s * φ d) * E := by
                rw [hEd, add_mul, ← mul_assoc (φ d), ← mul_assoc (v r s)]
        exact ⟨hstep hcd.1 ((hE1_u hrs).1.trans (hE1_u hrs).2.symm)
            ((hE1_v hrs).1.trans (hE1_v hrs).2.symm),
          hstep hcd.2 ((hE2_u hrs).1.trans (hE2_u hrs).2.symm)
            ((hE2_v hrs).1.trans (hE2_v hrs).2.symm)⟩
    exact ⟨hE1_sum.trans ((Finset.sum_congr rfl fun r _ ↦
        Finset.sum_congr rfl fun s _ ↦ (hblock r s).1).trans hE1_sum'.symm),
      hE2_sum.trans ((Finset.sum_congr rfl fun r _ ↦
        Finset.sum_congr rfl fun s _ ↦ (hblock r s).2).trans hE2_sum'.symm)⟩
  let σ₁ : A → B := fun a ↦ φ a * E₁
  let σ₂ : A → B := fun a ↦ φ a * E₂
  have hσ_jordan {E : B} {σ : A → B} (hE : IsIdempotentElem E)
      (hc : ∀ a : A, E * φ a = φ a * E) (hσ : ∀ a : A, σ a = φ a * E) :
      (∀ x y, σ (x + y) = σ x + σ y) ∧ (∀ a b, σ (a * b * a) = σ a * σ b * σ a) ∧
        (∀ a b, σ (a * b + b * a) = σ a * σ b + σ b * σ a) := by
    refine ⟨fun x y ↦ by rw [hσ, hσ, hσ, hφ.map_add, add_mul], fun a b ↦ ?_, fun a b ↦ ?_⟩
    · rw [hσ a, hσ b, hσ (a * b * a), hφ.map_mul_self]
      calc (φ a * φ b * φ a) * E = φ a * (φ b * (φ a * (E * (E * E)))) := by
            rw [hE.eq, hE.eq]; simp only [mul_assoc]
        _ = φ a * (φ b * ((E * φ a) * (E * E))) := by
            rw [← mul_assoc (φ a) E (E * E), ← hc a]
        _ = φ a * (E * (φ b * (φ a * (E * E)))) := by
            simp only [mul_assoc]; rw [← mul_assoc (φ b) E _, ← hc b, mul_assoc]
        _ = φ a * (E * (φ b * ((E * φ a) * E))) := by
            rw [← mul_assoc (φ a) E E, ← hc a]
        _ = (φ a * E) * (φ b * E) * (φ a * E) := by simp only [mul_assoc]
    · rw [hσ a, hσ b, hσ (a * b + b * a), hφ.map_anticommutator]
      calc (φ a * φ b + φ b * φ a) * E = φ a * φ b * (E * E) + φ b * φ a * (E * E) := by
            rw [add_mul, hE.eq]
        _ = φ a * (E * φ b) * E + φ b * (E * φ a) * E := by
            rw [hc b, hc a]; simp only [mul_assoc]
        _ = (φ a * E) * (φ b * E) + (φ b * E) * (φ a * E) := by simp only [mul_assoc]
  have hσ₁_prop := hσ_jordan hE1_idem (fun a ↦ (hE_comm a).1) fun _ ↦ rfl
  have hσ₂_prop := hσ_jordan hE2_idem (fun a ↦ (hE_comm a).2) fun _ ↦ rfl
  let U : I → I → B := fun r s ↦ σ₁ (e r s)
  let V : I → I → B := fun r s ↦ σ₂ (e r s)
  have hU_diag (r : I) : U r r = p1 r := (hE1_f r).2
  have hV_diag (r : I) : V r r = p2 r := (hE2_f r).2
  have hU_off {r s : I} (hrs : r ≠ s) : U r s = u r s := by
    change w r s * E₁ = u r s; rw [hw_eq hrs, add_mul, (hE1_u hrs).2, (hE1_v hrs).2, add_zero]
  have hV_off {r s : I} (hrs : r ≠ s) : V r s = v r s := by
    change w r s * E₂ = v r s; rw [hw_eq hrs, add_mul, (hE2_u hrs).2, (hE2_v hrs).2, zero_add]
  have hU_mul (r s t k : I) : U r s * U t k = if s = t then U r k else 0 := by
    have hU_f (a b : I) : f a * U a b = U a b ∧ U a b * f b = U a b := by
      rcases eq_or_ne a b with rfl | hab
      · rw [hU_diag]; exact hp1_f a
      · rw [hU_off hab]; exact ⟨hfu a b, huf a b⟩
    rcases eq_or_ne s t with rfl | hst
    · simp only [↓reduceIte]
      rcases eq_or_ne r s with rfl | hrs
      · rcases eq_or_ne r k with rfl | hrk
        · rw [hU_diag, hp1_sq r]
        · rw [hU_diag, hU_off hrk, (hp1_u hrk).1]
      · rcases eq_or_ne s k with rfl | hsk
        · rw [hU_off hrs, hU_diag, (hp1_u hrs).2]
        · rcases eq_or_ne r k with rfl | hrk
          · rw [hU_off hrs, hU_off hsk, hU_diag, hp1_eq hrs]
          · rw [hU_off hrs, hU_off hsk, hU_off hrk, (hu_triple hrs hsk hrk).1]
    · simp only [hst, ↓reduceIte]; exact hmid0 hst (hU_f r s).2 (hU_f t k).1
  have hV_mul (r s t k : I) : V t k * V r s = if s = t then V r k else 0 := by
    have hV_f (a b : I) : f b * V a b = V a b ∧ V a b * f a = V a b := by
      rcases eq_or_ne a b with rfl | hab
      · rw [hV_diag]; exact hp2_f a
      · rw [hV_off hab]; exact ⟨hfv a b, hvf a b⟩
    rcases eq_or_ne s t with rfl | hst
    · simp only [↓reduceIte]
      rcases eq_or_ne r s with rfl | hrs
      · rcases eq_or_ne r k with rfl | hrk
        · rw [hV_diag, hp2_sq r]
        · rw [hV_diag, hV_off hrk, (hp2_v hrk).2]
      · rcases eq_or_ne s k with rfl | hsk
        · rw [hV_off hrs, hV_diag, (hp2_v hrs).1]
        · rcases eq_or_ne r k with rfl | hrk
          · rw [hV_off hrs, hV_off hsk, hV_diag, hp2_eq hrs]
          · rw [hV_off hrs, hV_off hsk, hV_off hrk, (hu_triple hrs hsk hrk).2]
    · simp only [hst, ↓reduceIte]; exact hmid0 hst.symm (hV_f t k).2 (hV_f r s).1
  have hσ_p {E p : B} {σ : A → B} (hE : IsIdempotentElem E) (hc : ∀ a, E * φ a = φ a * E)
      (hσ : ∀ a, σ a = φ a * E) (hEf : E * f z0 = p ∧ f z0 * E = p)
      {x : A} (hx : e z0 z0 * x * e z0 z0 = x) : p * σ x = σ x ∧ σ x * p = σ x :=
    ⟨by rw [hσ, ← hEf.1, mul_assoc E, ← mul_assoc (f z0), (hdiag_f hx).1, ← mul_assoc, hc,
          mul_assoc, hE.eq],
     by rw [hσ, ← hc, mul_assoc E, ← hEf.2, ← mul_assoc (φ x), (hdiag_f hx).2, ← mul_assoc, hc,
          mul_assoc, hE.eq]⟩
  have hσ₁_p1 {x : A} (hx : e z0 z0 * x * e z0 z0 = x) :
      p1 z0 * σ₁ x = σ₁ x ∧ σ₁ x * p1 z0 = σ₁ x :=
    hσ_p hE1_idem (fun a ↦ (hE_comm a).1) (fun _ ↦ rfl) (hE1_f z0) hx
  have hσ₂_p2 {x : A} (hx : e z0 z0 * x * e z0 z0 = x) :
      p2 z0 * σ₂ x = σ₂ x ∧ σ₂ x * p2 z0 = σ₂ x :=
    hσ_p hE2_idem (fun a ↦ (hE_comm a).2) (fun _ ↦ rfl) (hE2_f z0) hx
  have hσ₁_diag_mul_e {r t : I} (hrt : r ≠ t) {a : A} (ha : e r r * a * e r r = a) :
      σ₁ (a * e r t) = σ₁ a * U r t := by
    change φ (a * e r t) * E₁ = (φ a * E₁) * U r t
    calc φ (a * e r t) * E₁ = φ a * (u r t * E₁) + v r t * (φ a * E₁) := by
          rw [hdiag_mul_e hrt ha]; simp only [add_mul, mul_assoc]
      _ = φ a * u r t + (v r t * E₁) * φ a := by
          rw [(hE1_u hrt).2, ← (hE_comm a).1, ← mul_assoc (v r t) E₁]
      _ = (φ a * E₁) * U r t := by
          rw [(hE1_v hrt).2, zero_mul, add_zero, hU_off hrt, mul_assoc (φ a), (hE1_u hrt).1]
  have hσ₂_diag_mul_e {r t : I} (hrt : r ≠ t) {a : A} (ha : e r r * a * e r r = a) :
      σ₂ (a * e r t) = V r t * σ₂ a := by
    change φ (a * e r t) * E₂ = V r t * (φ a * E₂)
    rw [hdiag_mul_e hrt ha, add_mul, mul_assoc (φ a), (hE2_u hrt).2, mul_zero, zero_add,
      hV_off hrt, mul_assoc]
  have hcorner_ab {a b : A} (ha : e z0 z0 * a * e z0 z0 = a) (hb : e z0 z0 * b * e z0 z0 = b) :
      e z0 z0 * (a * b) * e z0 z0 = a * b ∧ b * e z0 z1 * a = 0 :=
    ⟨by rw [show e z0 z0 * (a * b) * e z0 z0 = (e z0 z0 * a) * (b * e z0 z0) by
              simp only [mul_assoc],
            show e z0 z0 * a = a by rw [← ha, ← mul_assoc, ← mul_assoc, he.mul_same],
            show b * e z0 z0 = b by rw [← hb, mul_assoc, he.mul_same]],
     by rw [mul_assoc b,
          show e z0 z1 * a = 0 by
            rw [← ha, ← mul_assoc, ← mul_assoc, he.mul_of_ne z0 z0 hz01.symm, zero_mul, zero_mul],
          mul_zero]⟩
  have hσ₁_corner_mul {a b : A} (ha : e z0 z0 * a * e z0 z0 = a) (hb : e z0 z0 * b * e z0 z0 = b) :
      σ₁ (a * b) = σ₁ a * σ₁ b := by
    obtain ⟨hab, hbz⟩ := hcorner_ab ha hb
    have hstep2 : σ₁ (a * b * e z0 z1) = σ₁ a * σ₁ b * U z0 z1 := by
      have hanti : σ₁ (a * (b * e z0 z1) + (b * e z0 z1) * a) =
          σ₁ a * σ₁ (b * e z0 z1) + σ₁ (b * e z0 z1) * σ₁ a := hσ₁_prop.2.2 a (b * e z0 z1)
      rw [hbz, add_zero, hσ₁_diag_mul_e hz01 hb] at hanti
      have hzero : U z0 z1 * σ₁ a = 0 := by
        rw [← (hσ₁_p1 ha).1, ← mul_assoc, ← hU_diag z0, hU_mul]; simp [hz01.symm]
      rwa [mul_assoc (σ₁ b), hzero, mul_zero, add_zero, ← mul_assoc a b, ← mul_assoc] at hanti
    have hmul := congrArg (· * U z1 z0) ((hσ₁_diag_mul_e hz01 hab).symm.trans hstep2)
    rw [mul_assoc (σ₁ (a * b)), mul_assoc (σ₁ a * σ₁ b), hU_mul z0 z1 z1 z0] at hmul
    simp only [↓reduceIte, hU_diag] at hmul
    rwa [(hσ₁_p1 hab).2, mul_assoc (σ₁ a), (hσ₁_p1 hb).2] at hmul
  have hσ₂_corner_mul {a b : A} (ha : e z0 z0 * a * e z0 z0 = a) (hb : e z0 z0 * b * e z0 z0 = b) :
      σ₂ (a * b) = σ₂ b * σ₂ a := by
    obtain ⟨hab, hbz⟩ := hcorner_ab ha hb
    have hstep2 : σ₂ (a * b * e z0 z1) = V z0 z1 * (σ₂ b * σ₂ a) := by
      have hanti : σ₂ (a * (b * e z0 z1) + (b * e z0 z1) * a) =
          σ₂ a * σ₂ (b * e z0 z1) + σ₂ (b * e z0 z1) * σ₂ a := hσ₂_prop.2.2 a (b * e z0 z1)
      rw [hbz, add_zero, hσ₂_diag_mul_e hz01 hb] at hanti
      have hzero : σ₂ a * V z0 z1 = 0 := by
        rw [← (hσ₂_p2 ha).2, mul_assoc, ← hV_diag z0, hV_mul]; simp [hz01.symm]
      rwa [← mul_assoc (σ₂ a), hzero, zero_mul, zero_add, ← mul_assoc a b,
        mul_assoc (V z0 z1)] at hanti
    have hmul := congrArg (V z1 z0 * ·) ((hσ₂_diag_mul_e hz01 hab).symm.trans hstep2)
    rw [← mul_assoc (V z1 z0) (V z0 z1), ← mul_assoc (V z1 z0) (V z0 z1), hV_mul z0 z1 z1 z0]
      at hmul
    simp only [↓reduceIte, hV_diag] at hmul
    rwa [(hσ₂_p2 hab).1, ← mul_assoc (p2 z0), (hσ₂_p2 hb).1] at hmul
  have haba_eq {r : I} (hr : r ≠ z0) {a : A} (ha : e z0 z0 * a * e z0 z0 = a) :
      (e r z0 + e z0 r) * a * (e r z0 + e z0 r) = e r z0 * a * e z0 r := by
    have h1 : e z0 r * a = 0 := by
      rw [← ha, ← mul_assoc, ← mul_assoc, he.mul_of_ne z0 z0 hr, zero_mul, zero_mul]
    have h2 : a * e r z0 = 0 := by
      rw [← ha, mul_assoc, he.mul_of_ne z0 z0 hr.symm, mul_zero]
    simp only [add_mul, mul_add, h1, add_zero, zero_add, mul_assoc, h2, mul_zero]
  have hσ₁_block (r s : I) {a : A} (ha : e z0 z0 * a * e z0 z0 = a) :
      σ₁ (e r z0 * a * e z0 s) = U r z0 * σ₁ a * U z0 s := by
    have hright (t : I) : σ₁ (a * e z0 t) = σ₁ a * U z0 t := by
      rcases eq_or_ne t z0 with htz | ht
      · rw [htz, show a * e z0 z0 = a by rw [← ha, mul_assoc, he.mul_same], hU_diag, (hσ₁_p1 ha).2]
      · exact hσ₁_diag_mul_e ht.symm ha
    rcases eq_or_ne r z0 with hrz | hr
    · rw [hrz, show e z0 z0 * a = a by rw [← ha, ← mul_assoc, ← mul_assoc, he.mul_same],
        hright s, hU_diag, (hσ₁_p1 ha).1]
    · rcases eq_or_ne r s with rfl | hrs
      · rw [← haba_eq hr ha]
        change φ ((e r z0 + e z0 r) * a * (e r z0 + e z0 r)) * E₁ = U r z0 * σ₁ a * U z0 r
        rw [hσ₁_prop.2.1, hσ₁_prop.1]
        have h1 : U z0 r * σ₁ a = 0 := by
          rw [← (hσ₁_p1 ha).1, ← mul_assoc, ← hU_diag z0, hU_mul]; simp [hr]
        have h2 : σ₁ a * U r z0 = 0 := by
          rw [← (hσ₁_p1 ha).2, mul_assoc, ← hU_diag z0, hU_mul]; simp [hr.symm]
        change (U r z0 + U z0 r) * σ₁ a * (U r z0 + U z0 r) = U r z0 * σ₁ a * U z0 r
        simp only [add_mul, mul_add, h1, add_zero, zero_add, mul_assoc, h2, mul_zero]
      · have hzero : (a * e z0 s) * e r z0 = 0 := by
          rw [mul_assoc, he.mul_of_ne z0 z0 hrs.symm, mul_zero]
        have hanti : σ₁ (e r z0 * (a * e z0 s) + (a * e z0 s) * e r z0) =
            σ₁ (e r z0) * σ₁ (a * e z0 s) + σ₁ (a * e z0 s) * σ₁ (e r z0) :=
          hσ₁_prop.2.2 (e r z0) (a * e z0 s)
        rw [hzero, add_zero, ← mul_assoc, hright s, mul_assoc (σ₁ a), hU_mul] at hanti
        simpa only [hrs.symm, ↓reduceIte, mul_zero, add_zero, ← mul_assoc] using hanti
  have hσ₂_block (r s : I) {a : A} (ha : e z0 z0 * a * e z0 z0 = a) :
      σ₂ (e r z0 * a * e z0 s) = V z0 s * σ₂ a * V r z0 := by
    have hright (t : I) : σ₂ (a * e z0 t) = V z0 t * σ₂ a := by
      rcases eq_or_ne t z0 with htz | ht
      · rw [htz, show a * e z0 z0 = a by rw [← ha, mul_assoc, he.mul_same], hV_diag, (hσ₂_p2 ha).1]
      · exact hσ₂_diag_mul_e ht.symm ha
    rcases eq_or_ne r z0 with hrz | hr
    · rw [hrz, show e z0 z0 * a = a by rw [← ha, ← mul_assoc, ← mul_assoc, he.mul_same],
        hright s, hV_diag]
      conv_rhs => rw [mul_assoc, (hσ₂_p2 ha).2]
    · rcases eq_or_ne r s with rfl | hrs
      · rw [← haba_eq hr ha]
        change φ ((e r z0 + e z0 r) * a * (e r z0 + e z0 r)) * E₂ = V z0 r * σ₂ a * V r z0
        rw [hσ₂_prop.2.1, hσ₂_prop.1]
        have h1 : V r z0 * σ₂ a = 0 := by
          rw [← (hσ₂_p2 ha).1, ← mul_assoc, ← hV_diag z0, hV_mul]; simp [hr.symm]
        have h2 : σ₂ a * V z0 r = 0 := by
          rw [← (hσ₂_p2 ha).2, mul_assoc, ← hV_diag z0, hV_mul]; simp [hr]
        change (V r z0 + V z0 r) * σ₂ a * (V r z0 + V z0 r) = V z0 r * σ₂ a * V r z0
        simp only [add_mul, mul_add, h1, add_zero, zero_add, mul_assoc, h2, mul_zero]
      · have hzero : (a * e z0 s) * e r z0 = 0 := by
          rw [mul_assoc, he.mul_of_ne z0 z0 hrs.symm, mul_zero]
        have hanti : σ₂ (e r z0 * (a * e z0 s) + (a * e z0 s) * e r z0) =
            σ₂ (e r z0) * σ₂ (a * e z0 s) + σ₂ (a * e z0 s) * σ₂ (e r z0) :=
          hσ₂_prop.2.2 (e r z0) (a * e z0 s)
        rw [hzero, add_zero, ← mul_assoc, hright s, ← mul_assoc (V r z0), hV_mul] at hanti
        simpa only [hrs.symm, ↓reduceIte, zero_mul, zero_add] using hanti
  have hpeirce (x : A) :
      x = ∑ r : I, ∑ s : I, e r z0 * (e z0 r * x * e s z0) * e z0 s := by
    calc x = (∑ r : I, e r r) * x * (∑ s : I, e s s) := by rw [he.sum_diag, one_mul, mul_one]
      _ = (∑ r : I, e r r * x) * (∑ s : I, e s s) := by rw [Finset.sum_mul]
      _ = ∑ r : I, ∑ s : I, e r r * x * e s s := by
          rw [Finset.sum_mul]
          exact Finset.sum_congr rfl fun r _ ↦ Finset.mul_sum _ _ _
      _ = ∑ r : I, ∑ s : I, e r z0 * (e z0 r * x * e s z0) * e z0 s := by
          refine Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun s _ ↦ ?_
          rw [← he.mul_same r z0 r, ← he.mul_same s z0 s]; simp only [mul_assoc]
  have hcorner (x : A) (r s : I) :
      e z0 z0 * (e z0 r * x * e s z0) * e z0 z0 = e z0 r * x * e s z0 := by
    rw [← mul_assoc (e z0 z0), ← mul_assoc (e z0 z0), he.mul_same, mul_assoc, he.mul_same]
  have hxy_peirce (x y : A) : x * y = ∑ r : I, ∑ k : I,
      e r z0 * (∑ s : I, (e z0 r * x * e s z0) * (e z0 s * y * e k z0)) * e z0 k := by
    conv_lhs => rw [hpeirce x, hpeirce y]
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    have hinner : (∑ s : I, e r z0 * (e z0 r * x * e s z0) * e z0 s) *
        (∑ t : I, ∑ k : I, e t z0 * (e z0 t * y * e k z0) * e z0 k) =
        ∑ k : I, ∑ s : I,
          e r z0 * ((e z0 r * x * e s z0) * (e z0 s * y * e k z0)) * e z0 k := by
      rw [Finset.sum_mul]
      conv_lhs => arg 2; ext s; rw [Finset.mul_sum]; arg 2; ext t; rw [Finset.mul_sum]
      conv_lhs => arg 2; ext s; rw [Finset.sum_comm]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun s _ ↦ ?_
      rw [Finset.sum_eq_single s (fun t _ hts ↦ by
        have hst : e z0 s * e t z0 = 0 := he.mul_of_ne z0 z0 hts.symm
        simp only [mul_assoc, ← mul_assoc (e z0 s), hst, zero_mul, mul_zero]) (by simp)]
      have hss : e z0 s * e s z0 = e z0 z0 := he.mul_same z0 s z0
      have hcs : e z0 z0 * (e z0 s * y * e k z0) = e z0 s * y * e k z0 := by
        rw [← mul_assoc (e z0 z0), ← mul_assoc (e z0 z0), he.mul_same]
      calc e r z0 * (e z0 r * x * e s z0) * e z0 s * (e s z0 * (e z0 s * y * e k z0) * e z0 k)
        _ = e r z0 * (e z0 r * x * e s z0) * ((e z0 s * e s z0) * (e z0 s * y * e k z0)) *
              e z0 k := by simp only [mul_assoc]
        _ = e r z0 * ((e z0 r * x * e s z0) * (e z0 s * y * e k z0)) * e z0 k := by
            rw [hss, hcs]; simp only [mul_assoc]
    rw [hinner]; exact Finset.sum_congr rfl fun k _ ↦ by rw [Finset.mul_sum, Finset.sum_mul]
  have hsum_corner (x y : A) (r k : I) :
      e z0 z0 * (∑ s : I, (e z0 r * x * e s z0) * (e z0 s * y * e k z0)) * e z0 z0 =
        ∑ s : I, (e z0 r * x * e s z0) * (e z0 s * y * e k z0) := by
    rw [Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    calc e z0 z0 * (e z0 r * x * e s z0 * (e z0 s * y * e k z0)) * e z0 z0
      _ = (e z0 z0 * e z0 r * x * e s z0) * (e z0 s * y * (e k z0 * e z0 z0)) := by
          simp only [mul_assoc]
      _ = e z0 r * x * e s z0 * (e z0 s * y * e k z0) := by
          rw [he.mul_same z0 z0 r, he.mul_same k z0 z0]
  let σ₁Add : A →+ B :=
    { toFun := σ₁, map_zero' := by simp [σ₁, hφ.map_zero], map_add' := hσ₁_prop.1 }
  let σ₂Add : A →+ B :=
    { toFun := σ₂, map_zero' := by simp [σ₂, hφ.map_zero], map_add' := hσ₂_prop.1 }
  have hσ₁_mul (x y : A) : σ₁ (x * y) = σ₁ x * σ₁ y := by
    rw [hxy_peirce x y]; change σ₁Add _ = _; rw [map_sum]
    conv_rhs =>
      rw [hpeirce x, hpeirce y]; change σ₁Add _ * σ₁Add _; rw [map_sum, map_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [map_sum]
    conv_rhs =>
      rw [map_sum, Finset.sum_mul]
      arg 2; ext s; rw [Finset.mul_sum]; arg 2; ext t; rw [map_sum, Finset.mul_sum]
    conv_rhs => arg 2; ext s; rw [Finset.sum_comm]
    conv_rhs => rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    change σ₁ _ = _; rw [hσ₁_block r k (hsum_corner x y r k)]
    change U r z0 * σ₁Add _ * U z0 k = _; rw [map_sum, Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    rw [Finset.sum_eq_single s (fun t _ hts ↦ by
      change σ₁ _ * σ₁ _ = 0
      rw [hσ₁_block r s (hcorner x r s), hσ₁_block t k (hcorner y t k)]
      simp only [mul_assoc, ← mul_assoc (U z0 s), hU_mul, hts.symm, ↓reduceIte, zero_mul,
        mul_zero]) (by simp)]
    change U r z0 * σ₁ _ * U z0 k = σ₁ _ * σ₁ _
    rw [hσ₁_block r s (hcorner x r s), hσ₁_block s k (hcorner y s k),
      hσ₁_corner_mul (hcorner x r s) (hcorner y s k)]
    have hss : U z0 s * U s z0 = p1 z0 := by rw [hU_mul]; simp [hU_diag]
    conv_lhs => rw [← (hσ₁_p1 (hcorner y s k)).1, ← hss]
    simp only [mul_assoc]
  have hσ₂_anti (x y : A) : σ₂ (x * y) = σ₂ y * σ₂ x := by
    rw [hxy_peirce x y]; change σ₂Add _ = _; rw [map_sum]
    conv_rhs =>
      rw [hpeirce y, hpeirce x]; change σ₂Add _ * σ₂Add _
      rw [map_sum, map_sum, Finset.sum_mul]
      arg 2; ext t; rw [map_sum, Finset.sum_mul]; arg 2; ext k; rw [Finset.mul_sum]
      arg 2; ext r; rw [map_sum, Finset.mul_sum]
    have hswap : ∑ t : I, ∑ k : I, ∑ r : I, ∑ s : I,
        σ₂Add (e t z0 * (e z0 t * y * e k z0) * e z0 k) *
          σ₂Add (e r z0 * (e z0 r * x * e s z0) * e z0 s) =
        ∑ r : I, ∑ k : I, ∑ s : I, ∑ t : I,
          σ₂Add (e t z0 * (e z0 t * y * e k z0) * e z0 k) *
            σ₂Add (e r z0 * (e z0 r * x * e s z0) * e z0 s) := by
      conv_lhs => arg 2; ext t; rw [Finset.sum_comm]
      rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun r _ ↦ ?_
      rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun k _ ↦ Finset.sum_comm
    rw [hswap]; refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [map_sum]; refine Finset.sum_congr rfl fun k _ ↦ ?_
    change σ₂ _ = _; rw [hσ₂_block r k (hsum_corner x y r k)]
    change V z0 k * σ₂Add _ * V r z0 = _; rw [map_sum, Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    rw [Finset.sum_eq_single s (fun t _ hts ↦ by
      change σ₂ _ * σ₂ _ = 0
      rw [hσ₂_block t k (hcorner y t k), hσ₂_block r s (hcorner x r s)]
      simp only [mul_assoc, ← mul_assoc (V t z0), hV_mul, hts.symm, ↓reduceIte, zero_mul,
        mul_zero]) (by simp)]
    change V z0 k * σ₂ _ * V r z0 = σ₂ _ * σ₂ _
    rw [hσ₂_block s k (hcorner y s k), hσ₂_block r s (hcorner x r s),
      hσ₂_corner_mul (hcorner x r s) (hcorner y s k)]
    have hss : V s z0 * V z0 s = p2 z0 := by rw [hV_mul]; simp [hV_diag]
    conv_lhs => rw [← (hσ₂_p2 (hcorner x r s)).1, ← hss]
    simp only [mul_assoc]
  exact ⟨E₁, E₂, hE1_idem, hE2_idem, hE12, hE21, hE_sum,
    fun a ↦ (hE_comm a).1, fun a ↦ (hE_comm a).2, hσ₁_mul, hσ₂_anti⟩

/-- **Jacobson–Rickart central splitting theorem (matrix-unit form)**: if `e : I → I → A` is a
system of matrix units in an associative unital ring `A` with `2 ≤ Fintype.card I`, `B` is
additively `2`-torsion-free (`∀ x : B, (2 : ℕ) • x = 0 → x = 0`), and `φ : A → B` is a Jordan ring
homomorphism (`IsJordanRingHom φ`), then `φ` decomposes along orthogonal idempotents `e₁, e₂ : B`
(`e₁ + e₂ = 1`, commuting with `φ A`) into multiplicative (`a ↦ φ a * e₁`) and
anti-multiplicative (`a ↦ φ a * e₂`) parts. -/
theorem exists_central_splitting_of_isJordanRingHom {I A B : Type*} [Fintype I] [Ring A] [Ring B]
    {e : I → I → A} (he : _root_.Ring.IsMatrixUnits e) (hI : 2 ≤ Fintype.card I)
    (h2B : ∀ x : B, (2 : ℕ) • x = 0 → x = 0) {φ : A → B} (hφ : IsJordanRingHom φ) :
    ∃ (e₁ e₂ : B),
      IsIdempotentElem e₁ ∧ IsIdempotentElem e₂ ∧
      e₁ * e₂ = 0 ∧ e₂ * e₁ = 0 ∧ e₁ + e₂ = 1 ∧
      (∀ a : A, e₁ * φ a = φ a * e₁) ∧
      (∀ a : A, e₂ * φ a = φ a * e₂) ∧
      (∀ a b : A, φ (a * b) * e₁ = (φ a * e₁) * (φ b * e₁)) ∧
      (∀ a b : A, φ (a * b) * e₂ = (φ b * e₂) * (φ a * e₂)) := by
  classical
  refine central_splitting_core he hI hφ fun r t hrt z hz ↦ ?_
  let f : I → B := fun i ↦ φ (e i i)
  let w : I → I → B := fun i j ↦ φ (e i j)
  let u : I → I → B := fun i j ↦ f i * w i j * f j
  let v : I → I → B := fun i j ↦ f j * w i j * f i
  have hf_sq (i : I) : f i * f i = f i := by
    change φ (e i i) * φ (e i i) = φ (e i i); rw [← sq, ← hφ.map_sq, sq, he.mul_same]
  have hf_orth {i j : I} (hij : i ≠ j) : f i * f j = 0 := by
    have hanti : f i * f j + f j * f i = 0 := by
      change φ (e i i) * φ (e j j) + φ (e j j) * φ (e i i) = 0
      rw [← hφ.map_anticommutator, he.mul_of_ne i j hij, he.mul_of_ne j i hij.symm, add_zero,
        hφ.map_zero]
    have haba : f i * f j * f i = 0 := by
      change φ (e i i) * φ (e j j) * φ (e i i) = 0
      rw [← hφ.map_mul_self, he.mul_of_ne i j hij, zero_mul, hφ.map_zero]
    calc f i * f j = f i * (f i * f j + f j * f i) := by
          rw [mul_add, ← mul_assoc, hf_sq, ← mul_assoc, haba, add_zero]
      _ = 0 := by rw [hanti, mul_zero]
  have hmid0 {a b : B} {r' s' : I} (hrs : r' ≠ s') (ha : a * f r' = a) (hb : f s' * b = b) :
      a * b = 0 := by
    calc a * b = (a * f r') * (f s' * b) := by rw [ha, hb]
      _ = a * (f r' * f s') * b := by simp only [mul_assoc]
      _ = 0 := by rw [hf_orth hrs, mul_zero, zero_mul]
  have hfu (i j : I) : f i * u i j = u i j := by simp only [u, ← mul_assoc, hf_sq]
  have huf (i j : I) : u i j * f j = u i j := by simp only [u, mul_assoc, hf_sq]
  have hfv (i j : I) : f j * v i j = v i j := by simp only [v, ← mul_assoc, hf_sq]
  have hvf (i j : I) : v i j * f i = v i j := by simp only [v, mul_assoc, hf_sq]
  have hw_eq {i j : I} (hij : i ≠ j) : w i j = u i j + v i j := by
    have hji : j ≠ i := Ne.symm hij
    have hpeirce : (e i i + e j j) * e i j * (e i i + e j j) = e i j := by
      simp only [add_mul, mul_add, he.mul_same, he.mul_of_ne j j hji, he.mul_of_ne i i hji,
        add_zero, zero_add]
    have hfiw : f i * w i j * f i = 0 := by
      change φ (e i i) * φ (e i j) * φ (e i i) = 0
      rw [← hφ.map_mul_self, he.mul_same i i j, he.mul_of_ne i i hji, hφ.map_zero]
    have hfjw : f j * w i j * f j = 0 := by
      change φ (e j j) * φ (e i j) * φ (e j j) = 0
      rw [← hφ.map_mul_self, he.mul_of_ne j j hji, zero_mul, hφ.map_zero]
    calc w i j = (f i + f j) * w i j * (f i + f j) := by
          change φ (e i j) = (φ (e i i) + φ (e j j)) * φ (e i j) * (φ (e i i) + φ (e j j))
          rw [← hφ.map_add, ← hφ.map_mul_self, hpeirce]
      _ = u i j + v i j := by
          simp only [add_mul, mul_add, hfiw, hfjw, add_comm, add_zero]
          rfl
  have huv_zero {i j : I} (hij : i ≠ j) : u i j * v i j = 0 ∧ v i j * u i j = 0 := by
    have hsq : w i j * w i j = 0 := by
      change φ (e i j) * φ (e i j) = 0
      rw [← sq, ← hφ.map_sq, sq, he.mul_of_ne i j hij.symm, hφ.map_zero]
    have hsum : u i j * v i j + v i j * u i j = 0 := by
      rw [hw_eq hij] at hsq
      simp only [add_mul, mul_add, hmid0 hij.symm (huf i j) (hfu i j),
        hmid0 hij (hvf i j) (hfv i j), zero_add, add_zero] at hsq
      rwa [add_comm] at hsq
    have h1 : u i j * v i j = 0 := by
      calc u i j * v i j = f i * (u i j * v i j + v i j * u i j) := by
            rw [mul_add, ← mul_assoc (f i) (u i j), hfu, ← mul_assoc (f i) (v i j),
              hmid0 hij (hf_sq i) (hfv i j), zero_mul, add_zero]
        _ = 0 := by rw [hsum, mul_zero]
    exact ⟨h1, by rwa [h1, zero_add] at hsum⟩
  have hdiag_f {y : A} (hy : e r r * y * e r r = y) : f r * φ y = φ y ∧ φ y * f r = φ y := by
    have haba : f r * φ y * f r = φ y := by
      change φ (e r r) * φ y * φ (e r r) = φ y; rw [← hφ.map_mul_self, hy]
    exact ⟨by rw [← haba, ← mul_assoc, ← mul_assoc, hf_sq], by rw [← haba, mul_assoc, hf_sq]⟩
  have hdiag_mul_e {y : A} (hy : e r r * y * e r r = y) :
      φ (y * e r t) = φ y * u r t + v r t * φ y := by
    have hert : e r t * y = 0 := by
      rw [← hy, ← mul_assoc, ← mul_assoc, he.mul_of_ne r r hrt.symm, zero_mul, zero_mul]
    rw [← add_zero (y * e r t), ← hert, hφ.map_anticommutator]
    rw [show φ (e r t) = w r t from rfl, hw_eq hrt, mul_add, add_mul,
      hmid0 hrt (hdiag_f hy).2 (hfv r t), hmid0 hrt.symm (huf r t) (hdiag_f hy).1,
      add_zero, zero_add]
  have hdiag_e_mul {y : A} (hy : e r r * y * e r r = y) :
      φ (e t r * y) = u t r * φ y + φ y * v t r := by
    have hetr : y * e t r = 0 := by
      rw [← hy, mul_assoc, he.mul_of_ne r r hrt, mul_zero]
    rw [← zero_add (e t r * y), ← hetr, hφ.map_anticommutator]
    rw [show φ (e t r) = w t r from rfl, hw_eq hrt.symm, mul_add, add_mul,
      hmid0 hrt.symm (hvf t r) (hdiag_f hy).1, hmid0 hrt (hdiag_f hy).2 (hfu t r),
      add_zero, zero_add, add_comm]
  have hvu_sq {y : A} (hy : e r r * y * e r r = y) : v r t * (φ y * φ y) * u r t = 0 := by
    have hert : e r t * y = 0 := by
      rw [← hy, ← mul_assoc, ← mul_assoc, he.mul_of_ne r r hrt.symm, zero_mul, zero_mul]
    have hyy : (y * e r t) * (y * e r t) = 0 := by
      rw [mul_assoc y (e r t), ← mul_assoc (e r t) y, hert, zero_mul, mul_zero]
    have h0 : φ (y * e r t) * φ (y * e r t) = 0 := by
      rw [← sq, ← hφ.map_sq, sq, hyy, hφ.map_zero]
    rw [hdiag_mul_e hy] at h0
    have h1 : (φ y * u r t) * (φ y * u r t) = 0 := by
      rw [mul_assoc (φ y), ← mul_assoc (u r t), hmid0 hrt.symm (huf r t) (hdiag_f hy).1,
        zero_mul, mul_zero]
    have h2 : (v r t * φ y) * (v r t * φ y) = 0 := by
      rw [mul_assoc (v r t), ← mul_assoc (φ y), hmid0 hrt (hdiag_f hy).2 (hfv r t),
        zero_mul, mul_zero]
    have h3 : (φ y * u r t) * (v r t * φ y) = 0 := by
      rw [mul_assoc (φ y), ← mul_assoc (u r t), (huv_zero hrt).1, zero_mul, mul_zero]
    simp only [add_mul, mul_add, h1, h2, h3, zero_add, add_zero] at h0
    simpa only [mul_assoc] using h0
  have huv_sq {y : A} (hy : e r r * y * e r r = y) : u t r * (φ y * φ y) * v t r = 0 := by
    have hetr : y * e t r = 0 := by
      rw [← hy, mul_assoc, he.mul_of_ne r r hrt, mul_zero]
    have hyy : (e t r * y) * (e t r * y) = 0 := by
      calc (e t r * y) * (e t r * y) = e t r * (y * e t r) * y := by simp only [mul_assoc]
        _ = 0 := by rw [hetr, mul_zero, zero_mul]
    have h0 : φ (e t r * y) * φ (e t r * y) = 0 := by
      rw [← sq, ← hφ.map_sq, sq, hyy, hφ.map_zero]
    rw [hdiag_e_mul hy] at h0
    have h1 : (u t r * φ y) * (u t r * φ y) = 0 := by
      rw [mul_assoc (u t r), ← mul_assoc (φ y), hmid0 hrt (hdiag_f hy).2 (hfu t r),
        zero_mul, mul_zero]
    have h2 : (φ y * v t r) * (φ y * v t r) = 0 := by
      rw [mul_assoc (φ y), ← mul_assoc (v t r), hmid0 hrt.symm (hvf t r) (hdiag_f hy).1,
        zero_mul, mul_zero]
    have h3 : (φ y * v t r) * (u t r * φ y) = 0 := by
      rw [mul_assoc (φ y), ← mul_assoc (v t r), (huv_zero hrt.symm).2, zero_mul, mul_zero]
    simp only [add_mul, mul_add, h1, h2, h3, zero_add, add_zero] at h0
    simpa only [mul_assoc] using h0
  have hze : e r r * (z + e r r) * e r r = z + e r r := by
    simp only [mul_add, add_mul, hz, he.mul_same]
  have h1 : v r t * φ z * u r t = 0 := by
    have hsum0 := hvu_sq hze; rw [hφ.map_add] at hsum0
    have hvf_u : v r t * (f r * f r) * u r t = 0 := by rw [hf_sq, hvf r t, (huv_zero hrt).2]
    have hlin : (2 : ℕ) • (v r t * φ z * u r t) = 0 := by
      rw [two_nsmul]
      calc v r t * φ z * u r t + v r t * φ z * u r t
        _ = v r t * (φ z * φ z) * u r t + v r t * (f r * φ z) * u r t +
              (v r t * (φ z * f r) * u r t + v r t * (f r * f r) * u r t) := by
            rw [hvu_sq hz, zero_add, (hdiag_f hz).2, (hdiag_f hz).1, hvf_u, add_zero]
        _ = v r t * ((φ z + f r) * (φ z + f r)) * u r t := by
            simp only [add_mul, mul_add, mul_assoc]
        _ = 0 := hsum0
    exact h2B _ hlin
  have h2 : u t r * φ z * v t r = 0 := by
    have hsum0 := huv_sq hze; rw [hφ.map_add] at hsum0
    have huf_v : u t r * (f r * f r) * v t r = 0 := by rw [hf_sq, huf t r, (huv_zero hrt.symm).1]
    have hlin : (2 : ℕ) • (u t r * φ z * v t r) = 0 := by
      rw [two_nsmul]
      calc u t r * φ z * v t r + u t r * φ z * v t r
        _ = u t r * (φ z * φ z) * v t r + u t r * (f r * φ z) * v t r +
              (u t r * (φ z * f r) * v t r + u t r * (f r * f r) * v t r) := by
            rw [huv_sq hz, zero_add, (hdiag_f hz).2, (hdiag_f hz).1, huf_v, add_zero]
        _ = u t r * ((φ z + f r) * (φ z + f r)) * v t r := by
            simp only [add_mul, mul_add, mul_assoc]
        _ = 0 := hsum0
    exact h2B _ hlin
  exact ⟨h1, h2⟩

end CentralSplitting

end IsMatrixUnits

end Ring

namespace Matrix

open scoped _root_.Matrix

section MatrixCentralSplitting

private def cornerAlgHomOfIdem {F A B : Type*} [CommRing F] [Ring A] [Algebra F A]
    [Ring B] [Algebra F B] {e : B} (he : IsIdempotentElem e)
    (φ : A →ₗ[F] B) (hφ1 : φ 1 = 1) (hcomm : ∀ a : A, e * φ a = φ a * e)
    (hmul : ∀ a b : A, φ (a * b) * e = (φ a * e) * (φ b * e)) :
    A →ₐ[F] he.Corner where
  toFun a := ⟨φ a * e, (Subsemigroup.mem_corner_iff he).mpr
    ⟨by rw [← mul_assoc, hcomm a, mul_assoc, he.eq], by rw [mul_assoc, he.eq]⟩⟩
  map_one' := Subtype.ext <| by change φ 1 * e = e; rw [hφ1, one_mul]
  map_mul' a b := Subtype.ext <| hmul a b
  map_zero' := Subtype.ext <| by simp
  map_add' a b := Subtype.ext <| by
    change φ (a + b) * e = φ a * e + φ b * e; rw [map_add, add_mul]
  commutes' r := Subtype.ext <| by
    change φ (algebraMap F A r) * e = r • e
    rw [Algebra.algebraMap_eq_smul_one, map_smul, hφ1, smul_mul_assoc, one_mul]

private def cornerAntiAlgHomOfIdem {F A B : Type*} [CommRing F] [Ring A] [Algebra F A]
    [Ring B] [Algebra F B] {e : B} (he : IsIdempotentElem e)
    (φ : A →ₗ[F] B) (hφ1 : φ 1 = 1) (hcomm : ∀ a : A, e * φ a = φ a * e)
    (hanti : ∀ a b : A, φ (a * b) * e = (φ b * e) * (φ a * e)) :
    A →ₐ[F] (he.Corner)ᵐᵒᵖ where
  toFun a := MulOpposite.op ⟨φ a * e, (Subsemigroup.mem_corner_iff he).mpr
    ⟨by rw [← mul_assoc, hcomm a, mul_assoc, he.eq], by rw [mul_assoc, he.eq]⟩⟩
  map_one' := MulOpposite.unop_injective (Subtype.ext <| by change φ 1 * e = e; rw [hφ1, one_mul])
  map_mul' a b := MulOpposite.unop_injective (Subtype.ext <| hanti a b)
  map_zero' := MulOpposite.unop_injective (Subtype.ext <| by
    change (φ 0 * e : B) = 0; simp)
  map_add' a b := MulOpposite.unop_injective (Subtype.ext <| by
    change (φ (a + b) * e : B) = φ a * e + φ b * e; rw [map_add, add_mul])
  commutes' r := MulOpposite.unop_injective (Subtype.ext <| by
    change φ (algebraMap F A r) * e = r • e
    rw [Algebra.algebraMap_eq_smul_one, map_smul, hφ1, smul_mul_assoc, one_mul])

/-- **Jacobson–Rickart central splitting theorem for `Matrix n n F`** (characteristic-free, all
finite `n`): over any commutative ring `F`, any `F`-linear Jordan ring homomorphism
`φ : Matrix n n F →ₗ[F] B` into an associative unital `F`-algebra `B` admits orthogonal idempotents
`e₁, e₂ : B` summing to `1` and commuting with `φ A`, together with an `F`-algebra homomorphism
`φ₁ : Matrix n n F →ₐ[F] he₁.Corner` and an `F`-algebra anti-homomorphism
`φ₂ : Matrix n n F →ₐ[F] (he₂.Corner)ᵐᵒᵖ` satisfying
`φ A = (φ₁ A : B) + ((φ₂ A).unop : B)`. -/
theorem exists_central_splitting_of_isJordanRingHom {F n B : Type*} [CommRing F]
    [Fintype n] [DecidableEq n] [Ring B] [Algebra F B]
    (φ : Matrix n n F →ₗ[F] B) (hφ : IsJordanRingHom φ) :
    ∃ (e₁ e₂ : B) (he₁ : IsIdempotentElem e₁) (he₂ : IsIdempotentElem e₂)
      (φ₁ : Matrix n n F →ₐ[F] he₁.Corner) (φ₂ : Matrix n n F →ₐ[F] (he₂.Corner)ᵐᵒᵖ),
      e₁ * e₂ = 0 ∧ e₂ * e₁ = 0 ∧ e₁ + e₂ = 1 ∧
      (∀ A : Matrix n n F, e₁ * φ A = φ A * e₁) ∧
      (∀ A : Matrix n n F, e₂ * φ A = φ A * e₂) ∧
      (∀ A : Matrix n n F, φ A = (φ₁ A).val + (φ₂ A).unop.val) := by
  by_cases hn : 2 ≤ Fintype.card n
  · have he := Matrix.isMatrixUnits_single (I := n) (R := F)
    obtain ⟨e₁, e₂, he₁, he₂, h12, h21, hsum, hc1, hc2, hmul, hanti⟩ :=
      Ring.IsMatrixUnits.central_splitting_core he hn hφ fun r t hrt z hz ↦ by
        have hz_eq : z = z r r • Matrix.single r r (1 : F) := by
          ext i j
          rw [← hz]
          by_cases hir : i = r <;> by_cases hjr : j = r
          · subst hir hjr; simp
          · simp [Matrix.single_apply, Matrix.mul_apply, Ne.symm hjr]
          · simp [Matrix.single_apply, Matrix.mul_apply, Ne.symm hir]
          · simp [Matrix.single_apply, Matrix.mul_apply, Ne.symm hir, Ne.symm hjr]
        rw [hz_eq, map_smul, Algebra.mul_smul_comm, Algebra.smul_mul_assoc]
        have hf_sq : φ (Matrix.single r r 1) * φ (Matrix.single r r 1) =
            φ (Matrix.single r r 1) := by
          rw [← sq, ← hφ.map_sq, sq, Matrix.single_mul_single_same, mul_one]
        have hanti0 : φ (Matrix.single r r 1) * φ (Matrix.single t t 1) +
            φ (Matrix.single t t 1) * φ (Matrix.single r r 1) = 0 := by
          rw [← hφ.map_anticommutator,
            Matrix.single_mul_single_of_ne 1 r r t hrt 1,
            Matrix.single_mul_single_of_ne 1 t t r hrt.symm 1, add_zero, hφ.map_zero]
        have haba0 : φ (Matrix.single r r 1) * φ (Matrix.single t t 1) *
            φ (Matrix.single r r 1) = 0 := by
          rw [← hφ.map_mul_self, Matrix.single_mul_single_of_ne 1 r r t hrt 1, zero_mul,
            hφ.map_zero]
        have hrt0 : φ (Matrix.single r r 1) * φ (Matrix.single t t 1) = 0 := by
          calc φ (Matrix.single r r 1) * φ (Matrix.single t t 1)
              = φ (Matrix.single r r 1) * (φ (Matrix.single r r 1) * φ (Matrix.single t t 1) +
                  φ (Matrix.single t t 1) * φ (Matrix.single r r 1)) := by
                rw [mul_add, ← mul_assoc, hf_sq, ← mul_assoc, haba0, add_zero]
            _ = 0 := by rw [hanti0, mul_zero]
        have htr0 : φ (Matrix.single t t 1) * φ (Matrix.single r r 1) = 0 := by
          rw [hrt0, zero_add] at hanti0; exact hanti0
        have hw_sq : φ (Matrix.single r t 1) * φ (Matrix.single r t 1) = 0 := by
          rw [← sq, ← hφ.map_sq, sq, Matrix.single_mul_single_of_ne 1 r t r hrt.symm 1, hφ.map_zero]
        have hpeirce : (Matrix.single r r (1 : F) + Matrix.single t t 1) * Matrix.single r t 1 *
            (Matrix.single r r 1 + Matrix.single t t 1) = Matrix.single r t 1 := by
          simp [add_mul, mul_add, hrt.symm]
        have hwrt_split : φ (Matrix.single r t 1) =
            φ (Matrix.single r r 1) * φ (Matrix.single r t 1) * φ (Matrix.single t t 1) +
            φ (Matrix.single t t 1) * φ (Matrix.single r t 1) * φ (Matrix.single r r 1) := by
          have h1 : φ (Matrix.single r r 1) * φ (Matrix.single r t 1) * φ (Matrix.single r r 1) =
              0 := by
            rw [← hφ.map_mul_self, Matrix.single_mul_single_same, mul_one,
              Matrix.single_mul_single_of_ne 1 r t r hrt.symm 1, hφ.map_zero]
          have h2 : φ (Matrix.single t t 1) * φ (Matrix.single r t 1) * φ (Matrix.single t t 1) =
              0 := by
            rw [← hφ.map_mul_self, Matrix.single_mul_single_of_ne 1 t t r hrt.symm 1, zero_mul,
              hφ.map_zero]
          calc φ (Matrix.single r t 1)
              = (φ (Matrix.single r r 1) + φ (Matrix.single t t 1)) * φ (Matrix.single r t 1) *
                  (φ (Matrix.single r r 1) + φ (Matrix.single t t 1)) := by
                rw [← hφ.map_add, ← hφ.map_mul_self, hpeirce]
            _ = _ := by
                simp only [add_mul, mul_add, h1, h2, zero_add, add_comm]
        have huv_rt0 :
            (φ (Matrix.single r r 1) * φ (Matrix.single r t 1) * φ (Matrix.single t t 1)) *
              (φ (Matrix.single t t 1) * φ (Matrix.single r t 1) * φ (Matrix.single r r 1)) = 0 ∧
            (φ (Matrix.single t t 1) * φ (Matrix.single r t 1) * φ (Matrix.single r r 1)) *
              (φ (Matrix.single r r 1) * φ (Matrix.single r t 1) *
                φ (Matrix.single t t 1)) = 0 := by
          have hsq' := hw_sq
          rw [hwrt_split, add_mul, mul_add, mul_add] at hsq'
          have hL0 :
              (φ (Matrix.single r r 1) * φ (Matrix.single r t 1) * φ (Matrix.single t t 1)) *
              (φ (Matrix.single r r 1) * φ (Matrix.single r t 1) *
                φ (Matrix.single t t 1)) = 0 := by
            simp only [mul_assoc, ← mul_assoc (φ (Matrix.single t t 1)) (φ (Matrix.single r r 1)),
              htr0, zero_mul, mul_zero]
          have hR0 :
              (φ (Matrix.single t t 1) * φ (Matrix.single r t 1) * φ (Matrix.single r r 1)) *
              (φ (Matrix.single t t 1) * φ (Matrix.single r t 1) *
                φ (Matrix.single r r 1)) = 0 := by
            simp only [mul_assoc, ← mul_assoc (φ (Matrix.single r r 1)) (φ (Matrix.single t t 1)),
              hrt0, zero_mul, mul_zero]
          rw [hL0, hR0, zero_add, add_zero] at hsq'
          have hmul_f :
              (φ (Matrix.single r r 1) * φ (Matrix.single r t 1) * φ (Matrix.single t t 1)) *
              (φ (Matrix.single t t 1) * φ (Matrix.single r t 1) *
                φ (Matrix.single r r 1)) = 0 := by
            have hh := congrArg (φ (Matrix.single r r 1) * ·) hsq'
            simp only [mul_add, mul_assoc] at hh
            rw [← mul_assoc (φ (Matrix.single r r 1)), hf_sq] at hh
            have hkill : φ (Matrix.single r r 1) *
                (φ (Matrix.single t t 1) * (φ (Matrix.single r t 1) *
                  (φ (Matrix.single r r 1) * (φ (Matrix.single r r 1) *
                    (φ (Matrix.single r t 1) * φ (Matrix.single t t 1)))))) = 0 := by
              rw [← mul_assoc (φ (Matrix.single r r 1)), hrt0, zero_mul]
            rw [hkill, add_zero, mul_zero] at hh
            simpa only [mul_assoc] using hh
          exact ⟨hmul_f, by rw [hmul_f, zero_add] at hsq'; exact hsq'⟩
        have hfirst :
            (φ (Matrix.single t t 1) * φ (Matrix.single r t 1) * φ (Matrix.single r r 1)) *
              φ (Matrix.single r r 1) *
              (φ (Matrix.single r r 1) * φ (Matrix.single r t 1) *
                φ (Matrix.single t t 1)) = 0 := by
          calc _ = (φ (Matrix.single t t 1) * φ (Matrix.single r t 1) * φ (Matrix.single r r 1)) *
                (φ (Matrix.single r r 1) * φ (Matrix.single r t 1) * φ (Matrix.single t t 1)) := by
                simp only [mul_assoc, hf_sq]
            _ = 0 := huv_rt0.2
        have hpeirce2 : (Matrix.single t t (1 : F) + Matrix.single r r 1) * Matrix.single t r 1 *
            (Matrix.single t t 1 + Matrix.single r r 1) = Matrix.single t r 1 := by
          simp [add_mul, mul_add, hrt]
        have hwtr_split : φ (Matrix.single t r 1) =
            φ (Matrix.single t t 1) * φ (Matrix.single t r 1) * φ (Matrix.single r r 1) +
            φ (Matrix.single r r 1) * φ (Matrix.single t r 1) * φ (Matrix.single t t 1) := by
          have h1 : φ (Matrix.single t t 1) * φ (Matrix.single t r 1) * φ (Matrix.single t t 1) =
              0 := by
            rw [← hφ.map_mul_self, Matrix.single_mul_single_same, mul_one,
              Matrix.single_mul_single_of_ne 1 t r t hrt 1, hφ.map_zero]
          have h2 : φ (Matrix.single r r 1) * φ (Matrix.single t r 1) * φ (Matrix.single r r 1) =
              0 := by
            rw [← hφ.map_mul_self, Matrix.single_mul_single_of_ne 1 r r t hrt 1, zero_mul,
              hφ.map_zero]
          calc φ (Matrix.single t r 1)
              = (φ (Matrix.single t t 1) + φ (Matrix.single r r 1)) * φ (Matrix.single t r 1) *
                  (φ (Matrix.single t t 1) + φ (Matrix.single r r 1)) := by
                rw [← hφ.map_add, ← hφ.map_mul_self, hpeirce2]
            _ = _ := by
                simp only [add_mul, mul_add, h1, h2, zero_add, add_comm]
        have hsecond :
            (φ (Matrix.single t t 1) * φ (Matrix.single t r 1) * φ (Matrix.single r r 1)) *
              φ (Matrix.single r r 1) *
              (φ (Matrix.single r r 1) * φ (Matrix.single t r 1) *
                φ (Matrix.single t t 1)) = 0 := by
          have hw_sq' : φ (Matrix.single t r 1) * φ (Matrix.single t r 1) = 0 := by
            rw [← sq, ← hφ.map_sq, sq, Matrix.single_mul_single_of_ne 1 t r t hrt 1, hφ.map_zero]
          rw [hwtr_split, add_mul, mul_add, mul_add] at hw_sq'
          have hL0 :
              (φ (Matrix.single t t 1) * φ (Matrix.single t r 1) * φ (Matrix.single r r 1)) *
              (φ (Matrix.single t t 1) * φ (Matrix.single t r 1) *
                φ (Matrix.single r r 1)) = 0 := by
            simp only [mul_assoc, ← mul_assoc (φ (Matrix.single r r 1)) (φ (Matrix.single t t 1)),
              hrt0, zero_mul, mul_zero]
          have hR0 :
              (φ (Matrix.single r r 1) * φ (Matrix.single t r 1) * φ (Matrix.single t t 1)) *
              (φ (Matrix.single r r 1) * φ (Matrix.single t r 1) *
                φ (Matrix.single t t 1)) = 0 := by
            simp only [mul_assoc, ← mul_assoc (φ (Matrix.single t t 1)) (φ (Matrix.single r r 1)),
              htr0, zero_mul, mul_zero]
          rw [hL0, hR0, zero_add, add_zero] at hw_sq'
          have hh := congrArg (φ (Matrix.single t t 1) * ·) hw_sq'
          simp only [mul_add, mul_assoc] at hh
          rw [← mul_assoc (φ (Matrix.single t t 1)) (φ (Matrix.single t t 1))] at hh
          have hft_sq : φ (Matrix.single t t 1) * φ (Matrix.single t t 1) =
              φ (Matrix.single t t 1) := by
            rw [← sq, ← hφ.map_sq, sq, Matrix.single_mul_single_same, mul_one]
          rw [hft_sq] at hh
          have hkill : φ (Matrix.single t t 1) *
              (φ (Matrix.single r r 1) * (φ (Matrix.single t r 1) *
                (φ (Matrix.single t t 1) * (φ (Matrix.single t t 1) *
                  (φ (Matrix.single t r 1) * φ (Matrix.single r r 1)))))) = 0 := by
            rw [← mul_assoc (φ (Matrix.single t t 1)), htr0, zero_mul]
          rw [hkill, add_zero, mul_zero] at hh
          have hprod :
              (φ (Matrix.single t t 1) * φ (Matrix.single t r 1) * φ (Matrix.single r r 1)) *
                (φ (Matrix.single r r 1) * φ (Matrix.single t r 1) *
                  φ (Matrix.single t t 1)) = 0 := by
            simpa only [mul_assoc] using hh
          calc _ = (φ (Matrix.single t t 1) * φ (Matrix.single t r 1) * φ (Matrix.single r r 1)) *
                (φ (Matrix.single r r 1) * φ (Matrix.single t r 1) * φ (Matrix.single t t 1)) := by
                simp only [mul_assoc, hf_sq]
            _ = 0 := hprod
        rw [Algebra.mul_smul_comm, Algebra.smul_mul_assoc, hfirst, smul_zero, hsecond, smul_zero]
        exact ⟨rfl, rfl⟩
    refine ⟨e₁, e₂, he₁, he₂,
      cornerAlgHomOfIdem he₁ φ hφ.map_one hc1 hmul,
      cornerAntiAlgHomOfIdem he₂ φ hφ.map_one hc2 hanti,
      h12, h21, hsum, hc1, hc2, fun A ↦ ?_⟩
    change φ A = φ A * e₁ + φ A * e₂
    rw [← mul_add, hsum, mul_one]
  · have hsub_n : Subsingleton n := Fintype.card_le_one_iff_subsingleton.mp (by omega)
    have hmul : ∀ A C : Matrix n n F, φ (A * C) = φ A * φ C := fun A C ↦ by
      by_cases hne : Nonempty n
      · obtain ⟨i₀⟩ := hne
        have hA : A = A i₀ i₀ • (1 : Matrix n n F) := by
          ext i j; simp [Subsingleton.elim i i₀, Subsingleton.elim j i₀]
        have hC : C = C i₀ i₀ • (1 : Matrix n n F) := by
          ext i j; simp [Subsingleton.elim i i₀, Subsingleton.elim j i₀]
        have hAC : A * C = (A i₀ i₀ * C i₀ i₀) • (1 : Matrix n n F) := by
          calc A * C = (A i₀ i₀ • (1 : Matrix n n F)) * (C i₀ i₀ • (1 : Matrix n n F)) := by
                conv_lhs => rw [hA, hC]
            _ = (A i₀ i₀ * C i₀ i₀) • (1 : Matrix n n F) := by
                rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, one_mul]
        calc φ (A * C) = φ ((A i₀ i₀ * C i₀ i₀) • (1 : Matrix n n F)) := by rw [hAC]
          _ = φ (A i₀ i₀ • (1 : Matrix n n F)) * φ (C i₀ i₀ • (1 : Matrix n n F)) := by
              rw [map_smul, map_smul, map_smul, hφ.map_one, Algebra.smul_mul_assoc,
                Algebra.mul_smul_comm, one_mul, smul_smul]
          _ = φ A * φ C := by rw [← hA, ← hC]
      · rw [not_nonempty_iff] at hne
        have hA0 : A = 0 := Subsingleton.elim A 0
        rw [hA0, zero_mul, map_zero, zero_mul]
    refine ⟨1, 0, IsIdempotentElem.one, IsIdempotentElem.zero,
      cornerAlgHomOfIdem IsIdempotentElem.one φ hφ.map_one (fun A ↦ by simp)
        (fun A C ↦ by simp [hmul]),
      cornerAntiAlgHomOfIdem IsIdempotentElem.zero φ hφ.map_one (fun A ↦ by simp)
        (fun A C ↦ by simp),
      mul_zero _, zero_mul _, add_zero _, fun A ↦ by simp, fun A ↦ by simp, fun A ↦ by
        change φ A = φ A * 1 + φ A * 0
        simp⟩

end MatrixCentralSplitting

section Witnesses

private noncomputable def splitRatMap :
    Matrix (Fin 2) (Fin 2) ℚ →ₗ[ℚ] Matrix (Fin 2) (Fin 2) ℚ × Matrix (Fin 2) (Fin 2) ℚ where
  toFun A := (A, Aᵀ)
  map_add' A B := by simp [Matrix.transpose_add]
  map_smul' c A := by simp [Matrix.transpose_smul]

private theorem splitRatMap_apply (A : Matrix (Fin 2) (Fin 2) ℚ) :
    splitRatMap A = (A, Aᵀ) := rfl

/-- Positive nontrivial central-splitting witness on `M₂(ℚ)`: `A ↦ (A, Aᵀ)` is a `ℚ`-linear Jordan
ring homomorphism whose canonical splitting idempotents `(1, 0)` and `(0, 1)` are both nonzero,
yielding a genuine multiplicative direct summand alongside a genuine anti-multiplicative direct
summand. -/
theorem exists_isJordanRingHom_split_non_trivial_rat :
    ∃ (φ : Matrix (Fin 2) (Fin 2) ℚ →ₗ[ℚ]
        Matrix (Fin 2) (Fin 2) ℚ × Matrix (Fin 2) (Fin 2) ℚ)
      (e₁ e₂ : Matrix (Fin 2) (Fin 2) ℚ × Matrix (Fin 2) (Fin 2) ℚ)
      (he₁ : IsIdempotentElem e₁) (he₂ : IsIdempotentElem e₂)
      (φ₁ : Matrix (Fin 2) (Fin 2) ℚ →ₐ[ℚ] he₁.Corner)
      (φ₂ : Matrix (Fin 2) (Fin 2) ℚ →ₐ[ℚ] (he₂.Corner)ᵐᵒᵖ),
      IsJordanRingHom φ ∧
      e₁ ≠ 0 ∧ e₂ ≠ 0 ∧ e₁ * e₂ = 0 ∧ e₂ * e₁ = 0 ∧ e₁ + e₂ = 1 ∧
      (∀ A, e₁ * φ A = φ A * e₁) ∧ (∀ A, e₂ * φ A = φ A * e₂) ∧
      (∀ A, φ A = (φ₁ A).val + (φ₂ A).unop.val) := by
  have h1 : splitRatMap 1 = 1 := by
    ext i j <;> simp [splitRatMap_apply]
  have hJ : IsJordanRingHom splitRatMap := by
    refine IsJordanRingHom.of_isCancelAdd h1 (fun _ _ ↦ rfl) fun A B ↦ ?_
    ext i j <;> simp [splitRatMap_apply, Matrix.mul_assoc]
  let e₁ : Matrix (Fin 2) (Fin 2) ℚ × Matrix (Fin 2) (Fin 2) ℚ := (1, 0)
  let e₂ : Matrix (Fin 2) (Fin 2) ℚ × Matrix (Fin 2) (Fin 2) ℚ := (0, 1)
  have he₁ : IsIdempotentElem e₁ := by simp [IsIdempotentElem, e₁]
  have he₂ : IsIdempotentElem e₂ := by simp [IsIdempotentElem, e₂]
  have hc₁ : ∀ A, e₁ * splitRatMap A = splitRatMap A * e₁ := fun A ↦ by
    ext i j <;> simp [splitRatMap_apply, e₁]
  have hc₂ : ∀ A, e₂ * splitRatMap A = splitRatMap A * e₂ := fun A ↦ by
    ext i j <;> simp [splitRatMap_apply, e₂]
  have hmul : ∀ A B, splitRatMap (A * B) * e₁ = (splitRatMap A * e₁) * (splitRatMap B * e₁) :=
    fun A B ↦ by ext i j <;> simp [splitRatMap_apply, e₁]
  have hanti : ∀ A B, splitRatMap (A * B) * e₂ = (splitRatMap B * e₂) * (splitRatMap A * e₂) :=
    fun A B ↦ by ext i j <;> simp [splitRatMap_apply, e₂]
  refine ⟨splitRatMap, e₁, e₂, he₁, he₂,
    cornerAlgHomOfIdem he₁ splitRatMap h1 hc₁ hmul,
    cornerAntiAlgHomOfIdem he₂ splitRatMap h1 hc₂ hanti,
    hJ, by simp [e₁], by simp [e₂], by simp [e₁, e₂], by simp [e₁, e₂], by simp [e₁, e₂],
    hc₁, hc₂, fun A ↦ ?_⟩
  change splitRatMap A = splitRatMap A * e₁ + splitRatMap A * e₂
  ext i j <;> simp [splitRatMap_apply, e₁, e₂]

/-- Characteristic-`2` sharpness witness: the unital normalized-rank-preserving (hence idempotent-
preserving) map `φ : M₂(ZMod 2) →ₗ[ZMod 2] M₄(ZMod 2)` from
`PaperLib.Matrix.exists_normalizedRank_map_not_isJordanRingHom_zmod_two` cannot admit a central
splitting along orthogonal idempotents `e₁ + e₂ = 1` into multiplicative and anti-multiplicative
summands, showing that characteristic `≠ 2` is essential in the Brešar–Šemrl + Jacobson–Rickart
chain. -/
theorem not_exists_central_splitting_of_normalizedRank_map_zmod_two :
    ∃ φ : Matrix (Fin 2) (Fin 2) (ZMod 2) →ₗ[ZMod 2] Matrix (Fin 4) (Fin 4) (ZMod 2),
      φ 1 = 1 ∧ (∀ A : Matrix (Fin 2) (Fin 2) (ZMod 2), Matrix.rank (φ A) = 2 * Matrix.rank A) ∧
        (∀ P, IsIdempotentElem P → IsIdempotentElem (φ P)) ∧
        ¬ ∃ (e₁ e₂ : Matrix (Fin 4) (Fin 4) (ZMod 2))
            (he₁ : IsIdempotentElem e₁) (he₂ : IsIdempotentElem e₂)
            (φ₁ : Matrix (Fin 2) (Fin 2) (ZMod 2) →ₐ[ZMod 2] he₁.Corner)
            (φ₂ : Matrix (Fin 2) (Fin 2) (ZMod 2) →ₐ[ZMod 2] (he₂.Corner)ᵐᵒᵖ),
            e₁ * e₂ = 0 ∧ e₂ * e₁ = 0 ∧ e₁ + e₂ = 1 ∧
            (∀ A, φ A = (φ₁ A).val + (φ₂ A).unop.val) := by
  obtain ⟨φ, h1, hrank, hnotJ⟩ := Matrix.exists_normalizedRank_map_not_isJordanRingHom_zmod_two
  refine ⟨φ, h1, hrank, fun P hP ↦
      Matrix.maps_idempotent_of_rank_map φ h1 (fun A ↦ by
        rw [hrank A, Fintype.card_fin, Fintype.card_fin]; omega) hP, ?_⟩
  rintro ⟨e₁, e₂, he₁, he₂, φ₁, φ₂, h12, h21, hsum, hdecomp⟩
  apply hnotJ
  refine IsJordanRingHom.of_isCancelAdd h1 φ.map_add fun A B ↦ ?_
  have hc1 : ∀ X Y : Matrix (Fin 2) (Fin 2) (ZMod 2), (φ₁ X).val * (φ₂ Y).unop.val = 0 :=
    fun X Y ↦ by
    have hX := he₁.corner_val_mul (φ₁ X)
    have hY := he₂.mul_corner_val (φ₂ Y).unop
    calc (φ₁ X).val * (φ₂ Y).unop.val
        = ((φ₁ X).val * e₁) * (e₂ * (φ₂ Y).unop.val) := by rw [hX, hY]
      _ = (φ₁ X).val * (e₁ * e₂) * (φ₂ Y).unop.val := by simp only [mul_assoc]
      _ = 0 := by rw [h12, mul_zero, zero_mul]
  have hc2 : ∀ X Y : Matrix (Fin 2) (Fin 2) (ZMod 2), (φ₂ X).unop.val * (φ₁ Y).val = 0 :=
    fun X Y ↦ by
    have hX := he₂.corner_val_mul (φ₂ X).unop
    have hY := he₁.mul_corner_val (φ₁ Y)
    calc (φ₂ X).unop.val * (φ₁ Y).val
        = ((φ₂ X).unop.val * e₂) * (e₁ * (φ₁ Y).val) := by rw [hX, hY]
      _ = (φ₂ X).unop.val * (e₂ * e₁) * (φ₁ Y).val := by simp only [mul_assoc]
      _ = 0 := by rw [h21, mul_zero, zero_mul]
  rw [hdecomp (A * B * A), hdecomp A, hdecomp B]
  simp only [map_mul, MulOpposite.unop_mul, IsIdempotentElem.Corner.val_mul, add_mul, mul_add]
  simp only [mul_assoc, hc1, hc2, mul_zero, zero_mul, add_zero, zero_add]

end Witnesses

end Matrix

end PaperLib
