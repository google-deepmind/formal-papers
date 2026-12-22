module

public import PaperLib.Algebra.Field.JordanHom
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.LinearAlgebra.Matrix.Rank

import PaperLib.RingTheory.SimpleRing.JordanPrime
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import TauCeti.LinearAlgebra.Matrix.Rank

/-!
# Idempotent Characterization in Matrix Algebras and Brešar–Šemrl Theorem

Characterizes idempotents in finite matrix algebras over arbitrary fields via the rank identity
`A.rank + (1 - A).rank = Fintype.card n`, proves Brešar–Šemrl's theorem that any unital linear
map from `Matrix n n F` to an associative `F`-algebra preserving idempotents (when `2` is a unit
in `F`) is a Jordan ring homomorphism, deduces the repaired normalized-rank Jordan-homomorphism
lemma in characteristic `≠ 2`, and provides an explicit `M₂(𝔽₂) → M₄(𝔽₂)` characteristic-`2`
sharpness counterexample.

## Main declarations

* `PaperLib.Matrix.isIdempotentElem_iff_rank_add_one_sub`: idempotency of `A : Matrix n n F` is
  equivalent to `A.rank + (1 - A).rank = Fintype.card n` over any field `F`.
* `PaperLib.Matrix.maps_idempotent_of_rank_map`: a unital linear map between nontrivial matrix
  algebras over a field preserving normalized rank preserves idempotents in arbitrary
  characteristic.
* `PaperLib.Matrix.isJordanRingHom_of_maps_idempotents`: **Brešar–Šemrl Theorem** for unital linear
  maps `Matrix n n F →ₗ[F] B` preserving idempotents when `IsUnit (2 : F)`.
* `PaperLib.Matrix.isJordanRingHom_of_normalizedRank_preserving`: unital normalized-rank-preserving
  linear maps `Matrix n n F →ₗ[F] Matrix m m F` over a field of characteristic `≠ 2` are Jordan
  ring homomorphisms.
* `PaperLib.Matrix.exists_normalizedRank_map_not_isJordanRingHom_zmod_two`: sharpness witness over
  `ZMod 2` giving a unital linear map `M₂(ZMod 2) →ₗ[ZMod 2] M₄(ZMod 2)` doubling rank (hence
  preserving normalized rank) that is not a Jordan ring homomorphism.

## References

* Oksana Bezushchak, *Normalized Rank- and Determinant-Preserving Mappings of Locally Matrix
  Algebras*, arXiv:2601.06950 (2026) (source licensed under CC BY 4.0).
-/

public section

namespace PaperLib

namespace Matrix

open scoped _root_.Matrix

section IdempotentRank

variable {F n : Type*} [Field F] [Fintype n] [DecidableEq n]

private lemma range_one_sub_add_sup_eq_top (A : Matrix n n F) :
    LinearMap.range A.mulVecLin ⊔ LinearMap.range (1 - A).mulVecLin = ⊤ := by
  rw [eq_top_iff]
  intro v _
  have hv : v = A.mulVecLin v + (1 - A).mulVecLin v := by
    simp only [Matrix.mulVecLin_apply, ← Matrix.add_mulVec, add_sub_cancel, Matrix.one_mulVec]
  rw [hv]
  exact Submodule.add_mem _ (Submodule.mem_sup_left ⟨v, rfl⟩)
    (Submodule.mem_sup_right ⟨v, rfl⟩)

/-- Over any field `F`, a square matrix `A : Matrix n n F` is idempotent if and only if
`A.rank + (1 - A).rank = Fintype.card n`. -/
theorem isIdempotentElem_iff_rank_add_one_sub (A : Matrix n n F) :
    IsIdempotentElem A ↔ A.rank + (1 - A).rank = Fintype.card n := by
  have hsup : Module.finrank F ↥(LinearMap.range A.mulVecLin ⊔ LinearMap.range (1 - A).mulVecLin) =
      Fintype.card n := by
    rw [range_one_sub_add_sup_eq_top, finrank_top, Module.finrank_fintype_fun_eq_card]
  have hdim := Submodule.finrank_sup_add_finrank_inf_eq
    (LinearMap.range A.mulVecLin) (LinearMap.range (1 - A).mulVecLin)
  rw [hsup, Matrix.finrank_range_mulVecLin, Matrix.finrank_range_mulVecLin] at hdim
  constructor
  · intro hA
    have hinf : LinearMap.range A.mulVecLin ⊓ LinearMap.range (1 - A).mulVecLin = ⊥ := by
      rw [eq_bot_iff]
      rintro w ⟨⟨u, hu⟩, ⟨u', hu'⟩⟩
      change A *ᵥ u = w at hu
      change (1 - A) *ᵥ u' = w at hu'
      have h1 : A *ᵥ w = w := by rw [← hu, Matrix.mulVec_mulVec, hA.eq]
      have h2 : A *ᵥ w = 0 := by
        rw [← hu', Matrix.mulVec_mulVec, Matrix.mul_sub, Matrix.mul_one, hA.eq, sub_self,
          Matrix.zero_mulVec]
      exact (Submodule.mem_bot F).mpr (h1.symm.trans h2)
    rw [hinf, finrank_bot, add_zero] at hdim
    exact hdim.symm
  · intro hrank
    have hinf_rank : Module.finrank F
        ↥(LinearMap.range A.mulVecLin ⊓ LinearMap.range (1 - A).mulVecLin) = 0 := by
      omega
    have hinf_bot : LinearMap.range A.mulVecLin ⊓ LinearMap.range (1 - A).mulVecLin = ⊥ :=
      Submodule.finrank_eq_zero.mp hinf_rank
    have hmul : A * (1 - A) = 0 := by
      ext i j
      have hv_mem : (A * (1 - A)).mulVecLin (Pi.single j 1) ∈
          LinearMap.range A.mulVecLin ⊓ LinearMap.range (1 - A).mulVecLin := by
        refine ⟨⟨(1 - A).mulVecLin (Pi.single j 1), ?_⟩, ⟨A.mulVecLin (Pi.single j 1), ?_⟩⟩
        · change A *ᵥ ((1 - A) *ᵥ Pi.single j 1) = (A * (1 - A)) *ᵥ Pi.single j 1
          rw [Matrix.mulVec_mulVec]
        · have hcomm : (1 - A) * A = A * (1 - A) := by
            rw [Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one]
          change (1 - A) *ᵥ (A *ᵥ Pi.single j 1) = (A * (1 - A)) *ᵥ Pi.single j 1
          rw [Matrix.mulVec_mulVec, hcomm]
      rw [hinf_bot, Submodule.mem_bot] at hv_mem
      have hi := congr_fun hv_mem i
      change ((A * (1 - A)) *ᵥ Pi.single j 1) i = 0 at hi
      rwa [Matrix.mulVec_single_one] at hi
    rw [Matrix.mul_sub, Matrix.mul_one, sub_eq_zero] at hmul
    exact hmul.symm

/-- A unital linear map `φ : Matrix n n F →ₗ[F] Matrix m m F` preserving normalized rank
(`(φ A).rank * |n| = A.rank * |m|`) preserves idempotents in arbitrary characteristic. -/
theorem maps_idempotent_of_rank_map {m : Type*} [Fintype m] [DecidableEq m] [Nonempty n]
    (φ : Matrix n n F →ₗ[F] Matrix m m F) (h1 : φ 1 = 1)
    (hrank : ∀ A : Matrix n n F, (φ A).rank * Fintype.card n = A.rank * Fintype.card m)
    {P : Matrix n n F} (hP : IsIdempotentElem P) : IsIdempotentElem (φ P) := by
  rw [isIdempotentElem_iff_rank_add_one_sub] at hP ⊢
  have hn_pos : 0 < Fintype.card n := Fintype.card_pos
  have h1sub : 1 - φ P = φ (1 - P) := by rw [map_sub, h1]
  have hsum : ((φ P).rank + (1 - φ P).rank) * Fintype.card n =
      Fintype.card m * Fintype.card n := by
    rw [h1sub, add_mul, hrank P, hrank (1 - P), ← add_mul, hP, mul_comm]
  exact Nat.eq_of_mul_eq_mul_right hn_pos hsum

end IdempotentRank

section BresarSemrl

variable {F n B : Type*} [CommRing F] [Fintype n] [DecidableEq n] [Ring B] [Algebra F B]

private lemma map_single_diag_sq (φ : Matrix n n F →ₗ[F] B)
    (hidem : ∀ p : Matrix n n F, IsIdempotentElem p → IsIdempotentElem (φ p)) (i : n) :
    φ (Matrix.single i i 1) * φ (Matrix.single i i 1) = φ (Matrix.single i i 1) :=
  (hidem (Matrix.single i i 1) (by simp [IsIdempotentElem])).eq

private lemma map_single_diag_anticomm (φ : Matrix n n F →ₗ[F] B)
    (hidem : ∀ p : Matrix n n F, IsIdempotentElem p → IsIdempotentElem (φ p))
    {i k : n} (hik : i ≠ k) :
    φ (Matrix.single i i 1) * φ (Matrix.single k k 1) +
      φ (Matrix.single k k 1) * φ (Matrix.single i i 1) = 0 := by
  have hp : IsIdempotentElem (Matrix.single i i (1 : F) + Matrix.single k k 1) := by
    simp [IsIdempotentElem, add_mul, mul_add, hik, hik.symm]
  have hsq := (hidem _ hp).eq
  rw [map_add, add_mul, mul_add, mul_add,
    map_single_diag_sq φ hidem i, map_single_diag_sq φ hidem k] at hsq
  have hsub := congrArg (· - φ (Matrix.single i i 1) - φ (Matrix.single k k 1)) hsq
  abel_nf at hsub ⊢
  exact hsub

private lemma map_single_off_diag_sq_and_anticomm_left (φ : Matrix n n F →ₗ[F] B)
    (h2 : IsUnit (2 : F)) (hidem : ∀ p : Matrix n n F, IsIdempotentElem p → IsIdempotentElem (φ p))
    {i l : n} (hil : i ≠ l) :
    φ (Matrix.single i l 1) * φ (Matrix.single i l 1) = 0 ∧
      φ (Matrix.single i i 1) * φ (Matrix.single i l 1) +
        φ (Matrix.single i l 1) * φ (Matrix.single i i 1) = φ (Matrix.single i l 1) := by
  have hp : IsIdempotentElem (Matrix.single i i (1 : F) + Matrix.single i l 1) := by
    simp [IsIdempotentElem, add_mul, mul_add, hil.symm]
  have hm : IsIdempotentElem (Matrix.single i i (1 : F) - Matrix.single i l 1) := by
    simp [IsIdempotentElem, sub_mul, mul_sub, hil.symm]
  have hsqp := (hidem _ hp).eq
  have hsqm := (hidem _ hm).eq
  rw [map_add, add_mul, mul_add, mul_add, map_single_diag_sq φ hidem i] at hsqp
  rw [map_sub, sub_mul, mul_sub, mul_sub, map_single_diag_sq φ hidem i] at hsqm
  have hsum := congrArg₂ (· + ·) hsqp hsqm
  have hdiff := congrArg₂ (· - ·) hsqp hsqm
  have h2sq : (2 : ℕ) • (φ (Matrix.single i l 1) * φ (Matrix.single i l 1)) = 0 := by
    rw [two_nsmul]
    have htmp := congrArg (· - φ (Matrix.single i i 1) - φ (Matrix.single i i 1)) hsum
    abel_nf at htmp ⊢
    exact htmp
  have hsq0 : φ (Matrix.single i l 1) * φ (Matrix.single i l 1) = 0 :=
    Ring.two_torsion_free_of_isUnit_two h2 _ h2sq
  have h2anti : (2 : ℕ) • (φ (Matrix.single i i 1) * φ (Matrix.single i l 1) +
      φ (Matrix.single i l 1) * φ (Matrix.single i i 1)) =
      (2 : ℕ) • φ (Matrix.single i l 1) := by
    rw [two_nsmul, two_nsmul]
    abel_nf at hdiff ⊢
    exact hdiff
  have hanti : φ (Matrix.single i i 1) * φ (Matrix.single i l 1) +
      φ (Matrix.single i l 1) * φ (Matrix.single i i 1) = φ (Matrix.single i l 1) :=
    sub_eq_zero.mp (Ring.two_torsion_free_of_isUnit_two h2 _ (by rwa [smul_sub, sub_eq_zero]))
  exact ⟨hsq0, hanti⟩

private lemma map_single_off_diag_anticomm_right (φ : Matrix n n F →ₗ[F] B) (h2 : IsUnit (2 : F))
    (hidem : ∀ p : Matrix n n F, IsIdempotentElem p → IsIdempotentElem (φ p))
    {k j : n} (hkj : k ≠ j) :
    φ (Matrix.single j j 1) * φ (Matrix.single k j 1) +
      φ (Matrix.single k j 1) * φ (Matrix.single j j 1) = φ (Matrix.single k j 1) := by
  have hp : IsIdempotentElem (Matrix.single j j (1 : F) + Matrix.single k j 1) := by
    simp [IsIdempotentElem, add_mul, mul_add, hkj.symm]
  have hsqp := (hidem _ hp).eq
  rw [map_add, add_mul, mul_add, mul_add, map_single_diag_sq φ hidem j,
    (map_single_off_diag_sq_and_anticomm_left φ h2 hidem hkj).1] at hsqp
  have hsub := congrArg (· - φ (Matrix.single j j 1)) hsqp
  abel_nf at hsub ⊢
  exact hsub

private lemma map_single_diag_anticomm_disjoint (φ : Matrix n n F →ₗ[F] B)
    (hidem : ∀ p : Matrix n n F, IsIdempotentElem p → IsIdempotentElem (φ p))
    {i k l : n} (hik : i ≠ k) (hil : i ≠ l) (hkl : k ≠ l) :
    φ (Matrix.single i i 1) * φ (Matrix.single k l 1) +
      φ (Matrix.single k l 1) * φ (Matrix.single i i 1) = 0 := by
  have hp : IsIdempotentElem
      (Matrix.single i i (1 : F) + (Matrix.single k k 1 + Matrix.single k l 1)) := by
    simp [IsIdempotentElem, add_mul, mul_add, hik, hik.symm, hil.symm, hkl.symm]
  have hqk : IsIdempotentElem (Matrix.single k k (1 : F) + Matrix.single k l 1) := by
    simp [IsIdempotentElem, add_mul, mul_add, hkl.symm]
  have hsqp := (hidem _ hp).eq
  simp only [map_add, add_mul, mul_add] at hsqp
  have hi2 := map_single_diag_sq φ hidem i
  have hqk2 : (φ (Matrix.single k k 1) + φ (Matrix.single k l 1)) *
      (φ (Matrix.single k k 1) + φ (Matrix.single k l 1)) =
      φ (Matrix.single k k 1) + φ (Matrix.single k l 1) := by
    simpa only [map_add] using (hidem _ hqk).eq
  simp only [add_mul, mul_add] at hqk2
  have h_ik := map_single_diag_anticomm φ hidem hik
  have hsub := congrArg (· - φ (Matrix.single i i 1) - φ (Matrix.single k k 1) -
    φ (Matrix.single k l 1)) hsqp
  rw [hi2] at hsub
  calc φ (Matrix.single i i 1) * φ (Matrix.single k l 1) +
        φ (Matrix.single k l 1) * φ (Matrix.single i i 1)
      = (φ (Matrix.single i i 1) * φ (Matrix.single k l 1) +
          φ (Matrix.single k l 1) * φ (Matrix.single i i 1)) +
        (φ (Matrix.single i i 1) * φ (Matrix.single k k 1) +
          φ (Matrix.single k k 1) * φ (Matrix.single i i 1)) +
        ((φ (Matrix.single k k 1) * φ (Matrix.single k k 1) +
          φ (Matrix.single k l 1) * φ (Matrix.single k k 1) +
          (φ (Matrix.single k k 1) * φ (Matrix.single k l 1) +
            φ (Matrix.single k l 1) * φ (Matrix.single k l 1))) -
          (φ (Matrix.single k k 1) + φ (Matrix.single k l 1))) := by
          rw [h_ik, hqk2, sub_self, add_zero, add_zero]
    _ = 0 := by abel_nf at hsub ⊢; exact hsub

private lemma map_single_off_diag_anticomm_swap (φ : Matrix n n F →ₗ[F] B) (h2 : IsUnit (2 : F))
    (hidem : ∀ p : Matrix n n F, IsIdempotentElem p → IsIdempotentElem (φ p))
    {i j : n} (hij : i ≠ j) :
    φ (Matrix.single i j 1) * φ (Matrix.single j i 1) +
      φ (Matrix.single j i 1) * φ (Matrix.single i j 1) =
        φ (Matrix.single i i 1) + φ (Matrix.single j j 1) := by
  have h2u_unit : IsUnit (2 : F) := h2
  obtain ⟨u2, hu2⟩ := h2
  have hu2_val : (u2 : F) = 2 := hu2
  have hinv_half : (↑u2⁻¹ : F) * 2 = 1 := by rw [← hu2_val, Units.inv_mul]
  let D : Matrix n n F := Matrix.single i i 1 + Matrix.single j j 1
  let S : Matrix n n F := Matrix.single i j 1 + Matrix.single j i 1
  have hD_sq : D * D = D := by
    simp [D, add_mul, mul_add, hij, hij.symm]
  have hS_sq : S * S = D := by
    simp [S, D, add_mul, mul_add, hij, hij.symm, add_comm]
  have hDS : D * S = S := by
    simp [D, S, add_mul, mul_add, hij, hij.symm]
  have hSD : S * D = S := by
    simp [D, S, add_mul, mul_add, hij, hij.symm, add_comm]
  have hP (s : F) (hs : s * s = 1) : IsIdempotentElem ((↑u2⁻¹ : F) • (D + s • S)) := by
    rw [IsIdempotentElem, Algebra.mul_smul_comm, Algebra.smul_mul_assoc, smul_smul]
    have hmul : (D + s • S) * (D + s • S) = (2 : F) • (D + s • S) := by
      calc (D + s • S) * (D + s • S)
          = D * D + s • (D * S) + s • (S * D) + (s * s) • (S * S) := by
            simp only [add_mul, mul_add, Algebra.mul_smul_comm, Algebra.smul_mul_assoc]
            rw [smul_add, smul_smul]; abel
        _ = (D + D) + (s • S + s • S) := by
            rw [hD_sq, hDS, hSD, hs, one_smul, hS_sq]; abel
        _ = (2 : F) • (D + s • S) := by
            rw [← two_smul F D, ← two_smul F (s • S), ← smul_add]
    rw [hmul, smul_smul, show ((↑u2⁻¹ : F) * (↑u2⁻¹ : F) * 2) = (↑u2⁻¹ : F) by
      rw [mul_assoc, hinv_half, mul_one]]
  have hP_eval (s : F) (hs : s * s = 1) :
      ((↑u2⁻¹ : F) • (φ D + s • φ S)) * ((↑u2⁻¹ : F) • (φ D + s • φ S)) =
        (↑u2⁻¹ : F) • (φ D + s • φ S) := by
    have heq := (hidem _ (hP s hs)).eq
    rwa [map_smul, map_add, map_smul] at heq
  have hscale_cancel {x y : B} (h : (↑u2⁻¹ : F) • ((↑u2⁻¹ : F) • x) = (↑u2⁻¹ : F) • y) :
      x = (2 : F) • y := by
    have hmul2 : (2 : F) * ((2 : F) * ((↑u2⁻¹ : F) * (↑u2⁻¹ : F))) = 1 := by
      have h2u : (2 : F) * (↑u2⁻¹ : F) = 1 := by rw [← hu2_val, Units.mul_inv]
      calc (2 : F) * ((2 : F) * ((↑u2⁻¹ : F) * (↑u2⁻¹ : F)))
          = (2 : F) * ((2 : F) * (↑u2⁻¹ : F) * (↑u2⁻¹ : F)) := by rw [mul_assoc]
        _ = (2 : F) * (1 * (↑u2⁻¹ : F)) := by rw [h2u]
        _ = (2 : F) * (↑u2⁻¹ : F) := by rw [one_mul]
        _ = 1 := h2u
    have h2u : (2 : F) * (↑u2⁻¹ : F) = 1 := by rw [← hu2_val, Units.mul_inv]
    have h_res := congrArg (fun z : B ↦ (2 : F) • ((2 : F) • z)) h
    simpa only [smul_smul, hmul2, h2u, one_smul] using h_res
  have hP_eval2 (s : F) (hs : s * s = 1) :
      (φ D + s • φ S) * (φ D + s • φ S) = (2 : F) • (φ D + s • φ S) := by
    refine hscale_cancel ?_
    have h1 := hP_eval s hs
    rwa [Algebra.mul_smul_comm, Algebra.smul_mul_assoc] at h1
  have hplus := hP_eval2 1 (one_mul 1)
  have hminus := hP_eval2 (-1) (by ring)
  have hadd := congrArg₂ (· + ·) hplus hminus
  have hφD_sq : φ D * φ D = φ D := (hidem D hD_sq).eq
  have hcancel_2 : (2 : ℕ) • (φ S * φ S) = (2 : ℕ) • φ D := by
    have hleft : (φ D + (1 : F) • φ S) * (φ D + (1 : F) • φ S) +
        (φ D + (-1 : F) • φ S) * (φ D + (-1 : F) • φ S) =
        (2 : ℕ) • (φ D * φ D) + (2 : ℕ) • (φ S * φ S) := by
      simp only [one_smul, neg_one_smul, add_mul, mul_add, neg_mul, mul_neg]
      rw [two_nsmul, two_nsmul]; abel
    have hright : (2 : F) • (φ D + (1 : F) • φ S) + (2 : F) • (φ D + (-1 : F) • φ S) =
        (2 : ℕ) • φ D + (2 : ℕ) • φ D := by
      simp only [one_smul, neg_one_smul, smul_add, smul_neg, ← Nat.cast_smul_eq_nsmul F]
      abel
    rw [hleft, hright, hφD_sq] at hadd
    exact add_left_cancel hadd
  have hSS : φ S * φ S = φ D :=
    sub_eq_zero.mp (Ring.two_torsion_free_of_isUnit_two h2u_unit _ (by rwa [smul_sub, sub_eq_zero]))
  have hi_sq := (map_single_off_diag_sq_and_anticomm_left φ h2u_unit hidem hij).1
  have hj_sq := (map_single_off_diag_sq_and_anticomm_left φ h2u_unit hidem hij.symm).1
  have hSS' : φ (Matrix.single i j 1) * φ (Matrix.single j i 1) +
      φ (Matrix.single j i 1) * φ (Matrix.single i j 1) = φ S * φ S := by
    simp only [S, map_add, add_mul, mul_add, hi_sq, hj_sq, zero_add, add_comm]
  rw [hSS', hSS]
  exact map_add φ _ _

private lemma map_single_off_diag_anticomm_same_row (φ : Matrix n n F →ₗ[F] B) (h2 : IsUnit (2 : F))
    (hidem : ∀ p : Matrix n n F, IsIdempotentElem p → IsIdempotentElem (φ p))
    {i j l : n} (hij : i ≠ j) (hil : i ≠ l) :
    φ (Matrix.single i j 1) * φ (Matrix.single i l 1) +
      φ (Matrix.single i l 1) * φ (Matrix.single i j 1) = 0 := by
  have hp : IsIdempotentElem
      ((Matrix.single i i (1 : F) + Matrix.single i j 1) + Matrix.single i l 1) := by
    simp [IsIdempotentElem, add_mul, mul_add, hij.symm, hil.symm]
  have hq : IsIdempotentElem (Matrix.single i i (1 : F) + Matrix.single i j 1) := by
    simp [IsIdempotentElem, add_mul, mul_add, hij.symm]
  have hsqp := (hidem _ hp).eq
  simp only [map_add, add_mul, mul_add] at hsqp
  have hq2 : (φ (Matrix.single i i 1) + φ (Matrix.single i j 1)) *
      (φ (Matrix.single i i 1) + φ (Matrix.single i j 1)) =
      φ (Matrix.single i i 1) + φ (Matrix.single i j 1) := by
    simpa only [map_add] using (hidem _ hq).eq
  simp only [add_mul, mul_add] at hq2
  have hl := map_single_off_diag_sq_and_anticomm_left φ h2 hidem hil
  have hsub := congrArg (· - (φ (Matrix.single i i 1) + φ (Matrix.single i j 1)) -
    φ (Matrix.single i l 1)) hsqp
  rw [hl.1] at hsub
  calc φ (Matrix.single i j 1) * φ (Matrix.single i l 1) +
        φ (Matrix.single i l 1) * φ (Matrix.single i j 1)
      = (φ (Matrix.single i j 1) * φ (Matrix.single i l 1) +
          φ (Matrix.single i l 1) * φ (Matrix.single i j 1)) +
        (φ (Matrix.single i i 1) * φ (Matrix.single i l 1) +
          φ (Matrix.single i l 1) * φ (Matrix.single i i 1) - φ (Matrix.single i l 1)) +
        ((φ (Matrix.single i i 1) * φ (Matrix.single i i 1) +
          φ (Matrix.single i j 1) * φ (Matrix.single i i 1) +
          (φ (Matrix.single i i 1) * φ (Matrix.single i j 1) +
            φ (Matrix.single i j 1) * φ (Matrix.single i j 1))) -
          (φ (Matrix.single i i 1) + φ (Matrix.single i j 1))) := by
          rw [hl.2, sub_self, hq2, sub_self, add_zero, add_zero]
    _ = 0 := by abel_nf at hsub ⊢; exact hsub

private lemma map_single_off_diag_anticomm_same_col (φ : Matrix n n F →ₗ[F] B) (h2 : IsUnit (2 : F))
    (hidem : ∀ p : Matrix n n F, IsIdempotentElem p → IsIdempotentElem (φ p))
    {j i l : n} (hjl : j ≠ l) (hil : i ≠ l) :
    φ (Matrix.single j l 1) * φ (Matrix.single i l 1) +
      φ (Matrix.single i l 1) * φ (Matrix.single j l 1) = 0 := by
  have hp : IsIdempotentElem
      ((Matrix.single l l (1 : F) + Matrix.single j l 1) + Matrix.single i l 1) := by
    simp [IsIdempotentElem, add_mul, mul_add, hjl.symm, hil.symm]
  have hq : IsIdempotentElem (Matrix.single l l (1 : F) + Matrix.single j l 1) := by
    simp [IsIdempotentElem, add_mul, mul_add, hjl.symm]
  have hsqp := (hidem _ hp).eq
  simp only [map_add, add_mul, mul_add] at hsqp
  have hq2 : (φ (Matrix.single l l 1) + φ (Matrix.single j l 1)) *
      (φ (Matrix.single l l 1) + φ (Matrix.single j l 1)) =
      φ (Matrix.single l l 1) + φ (Matrix.single j l 1) := by
    simpa only [map_add] using (hidem _ hq).eq
  simp only [add_mul, mul_add] at hq2
  have hl1 := (map_single_off_diag_sq_and_anticomm_left φ h2 hidem hil).1
  have hl2 := map_single_off_diag_anticomm_right φ h2 hidem hil
  have hsub := congrArg (· - (φ (Matrix.single l l 1) + φ (Matrix.single j l 1)) -
    φ (Matrix.single i l 1)) hsqp
  rw [hl1] at hsub
  calc φ (Matrix.single j l 1) * φ (Matrix.single i l 1) +
        φ (Matrix.single i l 1) * φ (Matrix.single j l 1)
      = (φ (Matrix.single j l 1) * φ (Matrix.single i l 1) +
          φ (Matrix.single i l 1) * φ (Matrix.single j l 1)) +
        (φ (Matrix.single l l 1) * φ (Matrix.single i l 1) +
          φ (Matrix.single i l 1) * φ (Matrix.single l l 1) - φ (Matrix.single i l 1)) +
        ((φ (Matrix.single l l 1) * φ (Matrix.single l l 1) +
          φ (Matrix.single j l 1) * φ (Matrix.single l l 1) +
          (φ (Matrix.single l l 1) * φ (Matrix.single j l 1) +
            φ (Matrix.single j l 1) * φ (Matrix.single j l 1))) -
          (φ (Matrix.single l l 1) + φ (Matrix.single j l 1))) := by
          rw [hl2, sub_self, hq2, sub_self, add_zero, add_zero]
    _ = 0 := by abel_nf at hsub ⊢; exact hsub

private lemma map_single_off_diag_anticomm_chain (φ : Matrix n n F →ₗ[F] B) (h2 : IsUnit (2 : F))
    (hidem : ∀ p : Matrix n n F, IsIdempotentElem p → IsIdempotentElem (φ p))
    {i j l : n} (hij : i ≠ j) (hjl : j ≠ l) (hil : i ≠ l) :
    φ (Matrix.single i j 1) * φ (Matrix.single j l 1) +
      φ (Matrix.single j l 1) * φ (Matrix.single i j 1) = φ (Matrix.single i l 1) := by
  have hp : IsIdempotentElem (Matrix.single j j (1 : F) + Matrix.single i j 1 +
      Matrix.single j l 1 + Matrix.single i l 1) := by
    simp [IsIdempotentElem, add_mul, mul_add, hij.symm, hjl.symm, hil.symm]
    abel
  have hsqp := (hidem _ hp).eq
  simp only [map_add, add_mul, mul_add] at hsqp
  rw [map_single_diag_sq φ hidem j,
    (map_single_off_diag_sq_and_anticomm_left φ h2 hidem hij).1,
    (map_single_off_diag_sq_and_anticomm_left φ h2 hidem hjl).1,
    (map_single_off_diag_sq_and_anticomm_left φ h2 hidem hil).1] at hsqp
  have h1 := map_single_off_diag_anticomm_right φ h2 hidem hij
  have h2_jl := (map_single_off_diag_sq_and_anticomm_left φ h2 hidem hjl).2
  have h3 := map_single_diag_anticomm_disjoint φ hidem hij.symm hjl hil
  have h4 := map_single_off_diag_anticomm_same_col φ h2 hidem hjl hil
  have h5 := map_single_off_diag_anticomm_same_row φ h2 hidem hij hil
  calc φ (Matrix.single i j 1) * φ (Matrix.single j l 1) +
        φ (Matrix.single j l 1) * φ (Matrix.single i j 1)
      = (φ (Matrix.single i j 1) * φ (Matrix.single j l 1) +
          φ (Matrix.single j l 1) * φ (Matrix.single i j 1)) +
        (φ (Matrix.single j j 1) * φ (Matrix.single i j 1) +
          φ (Matrix.single i j 1) * φ (Matrix.single j j 1) - φ (Matrix.single i j 1)) +
        (φ (Matrix.single j j 1) * φ (Matrix.single j l 1) +
          φ (Matrix.single j l 1) * φ (Matrix.single j j 1) - φ (Matrix.single j l 1)) +
        (φ (Matrix.single j j 1) * φ (Matrix.single i l 1) +
          φ (Matrix.single i l 1) * φ (Matrix.single j j 1)) +
        (φ (Matrix.single i j 1) * φ (Matrix.single i l 1) +
          φ (Matrix.single i l 1) * φ (Matrix.single i j 1)) +
        (φ (Matrix.single j l 1) * φ (Matrix.single i l 1) +
          φ (Matrix.single i l 1) * φ (Matrix.single j l 1)) := by
          rw [h1, sub_self, h2_jl, sub_self, h3, h5, h4]; abel
    _ = φ (Matrix.single i l 1) := by
          have hsub := congrArg (· - φ (Matrix.single j j 1) - φ (Matrix.single i j 1) -
            φ (Matrix.single j l 1)) hsqp
          abel_nf at hsub ⊢
          exact hsub

private lemma map_single_off_diag_anticomm_disjoint (φ : Matrix n n F →ₗ[F] B) (h2 : IsUnit (2 : F))
    (hidem : ∀ p : Matrix n n F, IsIdempotentElem p → IsIdempotentElem (φ p))
    {i j k l : n} (hij : i ≠ j) (hkl : k ≠ l) (hik : i ≠ k) (hil : i ≠ l)
    (hjk : j ≠ k) :
    φ (Matrix.single i j 1) * φ (Matrix.single k l 1) +
      φ (Matrix.single k l 1) * φ (Matrix.single i j 1) = 0 := by
  have hp : IsIdempotentElem
      ((Matrix.single i i (1 : F) + Matrix.single k k 1 + Matrix.single i j 1) +
        Matrix.single k l 1) := by
    simp [IsIdempotentElem, add_mul, mul_add, hij.symm, hkl.symm, hik, hik.symm, hil.symm, hjk]
  have hq : IsIdempotentElem
      (Matrix.single i i (1 : F) + Matrix.single k k 1 + Matrix.single i j 1) := by
    simp [IsIdempotentElem, add_mul, mul_add, hij.symm, hik, hik.symm, hjk]
  have hsqp := (hidem _ hp).eq
  rw [map_add, add_mul, mul_add, mul_add, (hidem _ hq).eq,
    (map_single_off_diag_sq_and_anticomm_left φ h2 hidem hkl).1, add_zero] at hsqp
  have h_ik := map_single_diag_anticomm_disjoint φ hidem hik hil hkl
  have h_kk := (map_single_off_diag_sq_and_anticomm_left φ h2 hidem hkl).2
  have hsub := congrArg (· - φ (Matrix.single i i 1 + Matrix.single k k 1 + Matrix.single i j 1) -
    φ (Matrix.single k l 1)) hsqp
  rw [map_add, map_add, add_mul, mul_add, add_mul, mul_add] at hsub
  calc φ (Matrix.single i j 1) * φ (Matrix.single k l 1) +
        φ (Matrix.single k l 1) * φ (Matrix.single i j 1)
      = (φ (Matrix.single i j 1) * φ (Matrix.single k l 1) +
          φ (Matrix.single k l 1) * φ (Matrix.single i j 1)) +
        (φ (Matrix.single i i 1) * φ (Matrix.single k l 1) +
          φ (Matrix.single k l 1) * φ (Matrix.single i i 1)) +
        (φ (Matrix.single k k 1) * φ (Matrix.single k l 1) +
          φ (Matrix.single k l 1) * φ (Matrix.single k k 1) - φ (Matrix.single k l 1)) := by
          rw [h_ik, h_kk, sub_self]; abel
    _ = 0 := by abel_nf at hsub ⊢; exact hsub

private lemma map_single_anticommutator (φ : Matrix n n F →ₗ[F] B) (h2 : IsUnit (2 : F))
    (hidem : ∀ p : Matrix n n F, IsIdempotentElem p → IsIdempotentElem (φ p)) (i j k l : n) :
    φ (Matrix.single i j 1 * Matrix.single k l 1 + Matrix.single k l 1 * Matrix.single i j 1) =
      φ (Matrix.single i j 1) * φ (Matrix.single k l 1) +
        φ (Matrix.single k l 1) * φ (Matrix.single i j 1) := by
  by_cases hij : i = j <;> by_cases hkl : k = l
  · subst hij hkl
    by_cases hik : i = k
    · subst hik
      rw [Matrix.single_mul_single_same, mul_one, ← two_nsmul, map_nsmul,
        map_single_diag_sq φ hidem i, two_nsmul]
    · rw [Matrix.single_mul_single_of_ne 1 i i k hik 1,
        Matrix.single_mul_single_of_ne 1 k k i (Ne.symm hik) 1, add_zero, map_zero]
      exact (map_single_diag_anticomm φ hidem hik).symm
  · subst hij
    by_cases hik : i = k
    · subst hik
      rw [Matrix.single_mul_single_same, Matrix.single_mul_single_of_ne 1 i l i (Ne.symm hkl) 1,
        mul_one, add_zero]
      exact (map_single_off_diag_sq_and_anticomm_left φ h2 hidem hkl).2.symm
    · by_cases hil : i = l
      · subst hil
        rw [Matrix.single_mul_single_of_ne 1 i i k hik 1, Matrix.single_mul_single_same, mul_one,
          zero_add]
        exact (map_single_off_diag_anticomm_right φ h2 hidem (Ne.symm hik)).symm
      · rw [Matrix.single_mul_single_of_ne 1 i i k hik 1,
          Matrix.single_mul_single_of_ne 1 k l i (Ne.symm hil) 1, add_zero, map_zero]
        exact (map_single_diag_anticomm_disjoint φ hidem hik hil hkl).symm
  · subst hkl
    by_cases hjk : j = k
    · subst hjk
      rw [Matrix.single_mul_single_same, Matrix.single_mul_single_of_ne 1 j j i (Ne.symm hij) 1,
        mul_one, add_zero, add_comm (φ (Matrix.single i j 1) * _)]
      exact (map_single_off_diag_anticomm_right φ h2 hidem hij).symm
    · by_cases hik : i = k
      · subst hik
        rw [Matrix.single_mul_single_of_ne 1 i j i hjk 1, Matrix.single_mul_single_same, mul_one,
          zero_add, add_comm (φ (Matrix.single i j 1) * _)]
        exact (map_single_off_diag_sq_and_anticomm_left φ h2 hidem hij).2.symm
      · rw [Matrix.single_mul_single_of_ne 1 i j k hjk 1,
          Matrix.single_mul_single_of_ne 1 k k i (Ne.symm hik) 1, add_zero, map_zero,
          add_comm (φ (Matrix.single i j 1) * _)]
        exact (map_single_diag_anticomm_disjoint φ hidem (Ne.symm hik) (Ne.symm hjk) hij).symm
  · by_cases hjk : j = k <;> by_cases hil : i = l
    · subst hjk hil
      rw [Matrix.single_mul_single_same, Matrix.single_mul_single_same, mul_one, map_add]
      exact (map_single_off_diag_anticomm_swap φ h2 hidem hij).symm
    · subst hjk
      rw [Matrix.single_mul_single_same, Matrix.single_mul_single_of_ne 1 j l i (Ne.symm hil) 1,
        mul_one, add_zero]
      exact (map_single_off_diag_anticomm_chain φ h2 hidem hij hkl hil).symm
    · subst hil
      rw [Matrix.single_mul_single_of_ne 1 i j k hjk 1, Matrix.single_mul_single_same, mul_one,
        zero_add, add_comm (φ (Matrix.single i j 1) * _)]
      exact (map_single_off_diag_anticomm_chain φ h2 hidem hkl hij (Ne.symm hjk)).symm
    · by_cases hik : i = k
      · subst hik
        by_cases hjl : j = l
        · subst hjl
          rw [Matrix.single_mul_single_of_ne 1 i j i (Ne.symm hij) 1, add_zero, map_zero]
          have h0 := (map_single_off_diag_sq_and_anticomm_left φ h2 hidem hij).1
          rw [h0, add_zero]
        · rw [Matrix.single_mul_single_of_ne 1 i j i (Ne.symm hij) 1,
            Matrix.single_mul_single_of_ne 1 i l i (Ne.symm hil) 1, add_zero, map_zero]
          exact (map_single_off_diag_anticomm_same_row φ h2 hidem hij hil).symm
      · by_cases hjl : j = l
        · subst hjl
          rw [Matrix.single_mul_single_of_ne 1 i j k hjk 1,
            Matrix.single_mul_single_of_ne 1 k j i (Ne.symm hij) 1, add_zero, map_zero,
            add_comm (φ (Matrix.single i j 1) * _)]
          exact (map_single_off_diag_anticomm_same_col φ h2 hidem hkl hil).symm
        · rw [Matrix.single_mul_single_of_ne 1 i j k hjk 1,
            Matrix.single_mul_single_of_ne 1 k l i (Ne.symm hil) 1, add_zero, map_zero]
          exact (map_single_off_diag_anticomm_disjoint φ h2 hidem hij hkl hik hil hjk).symm

/-- **Brešar–Šemrl Theorem**: over any commutative ring `F` in which `2` is a unit, every unital
`F`-linear map `φ : Matrix n n F →ₗ[F] B` into an associative unital `F`-algebra that sends
idempotents to idempotents is a Jordan ring homomorphism. -/
theorem isJordanRingHom_of_maps_idempotents (φ : Matrix n n F →ₗ[F] B) (h2 : IsUnit (2 : F))
    (h1 : φ 1 = 1) (hidem : ∀ p : Matrix n n F, IsIdempotentElem p → IsIdempotentElem (φ p)) :
    IsJordanRingHom φ := by
  have hsingle_ab (i j k l : n) (a b : F) :
      φ (Matrix.single i j a * Matrix.single k l b +
          Matrix.single k l b * Matrix.single i j a) =
        φ (Matrix.single i j a) * φ (Matrix.single k l b) +
          φ (Matrix.single k l b) * φ (Matrix.single i j a) := by
    have ha : Matrix.single i j a = a • Matrix.single i j (1 : F) := by simp
    have hb : Matrix.single k l b = b • Matrix.single k l (1 : F) := by simp
    rw [ha, hb, Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
      smul_smul, mul_comm b a, ← smul_add, map_smul,
      map_single_anticommutator φ h2 hidem i j k l, map_smul, map_smul,
      Algebra.smul_mul_assoc, Algebra.mul_smul_comm, Algebra.smul_mul_assoc,
      Algebra.mul_smul_comm, smul_smul, smul_smul, mul_comm b a, ← smul_add]
  have hanti : ∀ A C : Matrix n n F, φ (A * C + C * A) = φ A * φ C + φ C * φ A := by
    intro A C
    by_cases hn : Nonempty n
    · refine Matrix.induction_on A (fun {p q} hp hq ↦ ?_) (fun i j a ↦ ?_)
      · simp only [add_mul, mul_add]
        rw [add_add_add_comm (p * C) (q * C) (C * p) (C * q), map_add, hp, hq, map_add,
          add_mul, mul_add, add_add_add_comm]
      · refine Matrix.induction_on C (fun {p q} hp hq ↦ ?_) (fun k l b ↦ ?_)
        · simp only [add_mul, mul_add]
          rw [add_add_add_comm (Matrix.single i j a * p), map_add, hp, hq, map_add,
            add_mul, mul_add, add_add_add_comm]
        · exact hsingle_ab i j k l a b
    · have hem : IsEmpty n := not_nonempty_iff.mp hn
      have hA0 : A = 0 := Subsingleton.elim A 0
      have hC0 : C = 0 := Subsingleton.elim C 0
      rw [hA0, hC0]; simp
  refine IsJordanRingHom.of_map_sq (Ring.two_torsion_free_of_isUnit_two h2) h1 φ.map_add fun A ↦ ?_
  have hAA := hanti A A
  rw [← sq, ← two_nsmul, map_nsmul, ← sq, ← two_nsmul] at hAA
  exact sub_eq_zero.mp (Ring.two_torsion_free_of_isUnit_two h2 _ (by rwa [smul_sub, sub_eq_zero]))

end BresarSemrl

/-- **Repaired Matrix Normalized-Rank Lemma**: over any field `F` of characteristic `≠ 2`, every
unital linear map `φ : Matrix n n F →ₗ[F] Matrix m m F` preserving normalized rank
(`(φ A).rank * Fintype.card n = A.rank * Fintype.card m`) is a Jordan ring homomorphism. -/
theorem isJordanRingHom_of_normalizedRank_preserving {F n m : Type*} [Field F] [NeZero (2 : F)]
    [Fintype n] [DecidableEq n] [Nonempty n] [Fintype m] [DecidableEq m]
    (φ : Matrix n n F →ₗ[F] Matrix m m F) (h1 : φ 1 = 1)
    (hrank : ∀ A : Matrix n n F, (φ A).rank * Fintype.card n = A.rank * Fintype.card m) :
    IsJordanRingHom φ :=
  isJordanRingHom_of_maps_idempotents φ (isUnit_iff_ne_zero.mpr (NeZero.ne (2 : F))) h1
    fun _ hP ↦ maps_idempotent_of_rank_map φ h1 hrank hP

section CharTwoCounterexample

private def charTwoN1 : Matrix (Fin 4) (Fin 4) (ZMod 2) :=
  Matrix.single 1 3 1 + Matrix.single 2 1 1 + Matrix.single 2 3 1

private def charTwoN2 : Matrix (Fin 4) (Fin 4) (ZMod 2) :=
  Matrix.single 0 2 1 + Matrix.single 1 2 1 + Matrix.single 3 0 1 + Matrix.single 3 1 1

private def charTwoCounterMapFun (A : Matrix (Fin 2) (Fin 2) (ZMod 2)) :
    Matrix (Fin 4) (Fin 4) (ZMod 2) :=
  A 0 0 • (Matrix.single 0 0 1 + Matrix.single 1 1 1) +
    A 1 1 • (Matrix.single 2 2 1 + Matrix.single 3 3 1) +
    A 0 1 • charTwoN1 +
    A 1 0 • charTwoN2

private def charTwoCounterMap :
    Matrix (Fin 2) (Fin 2) (ZMod 2) →ₗ[ZMod 2] Matrix (Fin 4) (Fin 4) (ZMod 2) where
  toFun := charTwoCounterMapFun
  map_add' A B := by
    simp only [charTwoCounterMapFun, Matrix.add_apply, add_smul]
    abel
  map_smul' c A := by
    simp only [charTwoCounterMapFun, Matrix.smul_apply, smul_eq_mul, RingHom.id_apply, smul_add,
      smul_smul]

private lemma embedding_fin3_fin4_exists_succAbove (f : Fin 3 ↪ Fin 4) :
    ∃ (i₀ : Fin 4) (e : Equiv.Perm (Fin 3)), f = e.toEmbedding.trans i₀.succAboveEmb := by
  have hcard : (Finset.univ \ Finset.univ.image f).card = 1 := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ,
      Finset.card_image_of_injective _ f.injective, Finset.card_univ]
    decide
  obtain ⟨i₀, hi₀⟩ := Finset.card_eq_one.mp hcard
  have hi₀_not : ∀ k : Fin 3, f k ≠ i₀ := fun k hk ↦ by
    have hmem : i₀ ∈ Finset.univ \ Finset.univ.image f := hi₀ ▸ Finset.mem_singleton_self i₀
    exact (Finset.mem_sdiff.mp hmem).2 (Finset.mem_image.mpr ⟨k, Finset.mem_univ k, hk⟩)
  have hrange : ∀ k : Fin 3, ∃ j : Fin 3, i₀.succAbove j = f k := fun k ↦
    Fin.exists_succAbove_eq (hi₀_not k)
  choose g hg using hrange
  have hg_inj : Function.Injective g := fun x y hxy ↦
    f.injective (by rw [← hg x, ← hg y, hxy])
  let e : Equiv.Perm (Fin 3) :=
    Equiv.ofBijective g ((Fintype.bijective_iff_injective_and_card g).mpr ⟨hg_inj, rfl⟩)
  refine ⟨i₀, e, DFunLike.ext f _ fun k ↦ (hg k).symm⟩

private lemma rank_le_two_of_succAbove_det_zero (M : Matrix (Fin 4) (Fin 4) (ZMod 2))
    (hdet : ∀ i₀ j₀ : Fin 4, (M.submatrix i₀.succAbove j₀.succAbove).det = 0) :
    M.rank ≤ 2 := by
  rw [Matrix.rank_le_iff_forall_det_submatrix_eq_zero]
  intro r c
  obtain ⟨i₀, er, rfl⟩ := embedding_fin3_fin4_exists_succAbove r
  obtain ⟨j₀, ec, rfl⟩ := embedding_fin3_fin4_exists_succAbove c
  have hsub : M.submatrix (er.toEmbedding.trans i₀.succAboveEmb)
      (ec.toEmbedding.trans j₀.succAboveEmb) =
      ((M.submatrix i₀.succAbove j₀.succAbove).submatrix er id).submatrix id ec := rfl
  rw [hsub, Matrix.det_permute', Matrix.det_permute, hdet i₀ j₀, mul_zero, mul_zero]

private lemma rank_fin2_eq_one_of_ne_zero_of_det_zero {A : Matrix (Fin 2) (Fin 2) (ZMod 2)}
    (hne : A ≠ 0) (hdet : A.det = 0) : A.rank = 1 := by
  have hpos : 0 < A.rank := Nat.pos_of_ne_zero fun hr0 ↦ hne (Matrix.rank_eq_zero_iff.mp hr0)
  have hlt : A.rank < 2 := by
    by_contra hge
    obtain ⟨r, c, hrc⟩ := Matrix.le_rank_iff_exists_det_submatrix_ne_zero.mp (not_lt.mp hge)
    let er : Equiv.Perm (Fin 2) :=
      Equiv.ofBijective r ((Fintype.bijective_iff_injective_and_card r).mpr ⟨r.injective, rfl⟩)
    let ec : Equiv.Perm (Fin 2) :=
      Equiv.ofBijective c ((Fintype.bijective_iff_injective_and_card c).mpr ⟨c.injective, rfl⟩)
    have hsub : A.submatrix r c = (A.submatrix er id).submatrix id ec := rfl
    apply hrc
    rw [hsub, Matrix.det_permute', Matrix.det_permute, hdet, mul_zero, mul_zero]
  omega

private lemma zmod_two_eq_zero_or_one : ∀ x : ZMod 2, x = 0 ∨ x = 1 := by decide

private lemma charTwoCounterMap_rank_eq_two_of_det_zero
    {A : Matrix (Fin 2) (Fin 2) (ZMod 2)} (hne : A ≠ 0) (hdet : A.det = 0) :
    (charTwoCounterMap A).rank = 2 := by
  have ha := zmod_two_eq_zero_or_one (A 0 0)
  have hb := zmod_two_eq_zero_or_one (A 0 1)
  have hc := zmod_two_eq_zero_or_one (A 1 0)
  have hd := zmod_two_eq_zero_or_one (A 1 1)
  have hdet' : A 0 0 * A 1 1 - A 0 1 * A 1 0 = 0 := by rwa [← Matrix.det_fin_two A]
  let minorCheck : Fin 4 → Fin 4 → Fin 4 → Fin 4 → Matrix (Fin 4) (Fin 4) (ZMod 2) → Prop :=
    fun r0 r1 c0 c1 M ↦ r0 ≠ r1 ∧ c0 ≠ c1 ∧
      (M.submatrix (fun i : Fin 2 ↦ if i = 0 then r0 else r1)
        (fun j : Fin 2 ↦ if j = 0 then c0 else c1)).det ≠ 0
  have hge_of_minor : ∀ {M : Matrix (Fin 4) (Fin 4) (ZMod 2)} {r0 r1 c0 c1 : Fin 4},
      minorCheck r0 r1 c0 c1 M → 2 ≤ M.rank := by
    intro M r0 r1 c0 c1 ⟨hr, hc', hmdet⟩
    let r : Fin 2 ↪ Fin 4 := ⟨fun i ↦ if i = 0 then r0 else r1, fun x y hxy ↦ by
      fin_cases x <;> fin_cases y <;> simp_all⟩
    let c : Fin 2 ↪ Fin 4 := ⟨fun j ↦ if j = 0 then c0 else c1, fun x y hxy ↦ by
      fin_cases x <;> fin_cases y <;> simp_all⟩
    exact Matrix.le_rank_iff_exists_det_submatrix_ne_zero.mpr ⟨r, c, hmdet⟩
  rcases ha with ha | ha <;> rcases hb with hb | hb <;>
    rcases hc with hc | hc <;> rcases hd with hd | hd
  · exfalso; apply hne; ext i j; fin_cases i <;> fin_cases j <;> simp [ha, hb, hc, hd]
  all_goals
    try
      have hbad : A 0 0 * A 1 1 - A 0 1 * A 1 0 ≠ 0 := by
        rw [ha, hb, hc, hd]; decide
      exact absurd hdet' hbad
  all_goals
    have hle : (charTwoCounterMap A).rank ≤ 2 := by
      refine rank_le_two_of_succAbove_det_zero _ fun i₀ j₀ ↦ ?_
      change ((charTwoCounterMapFun A).submatrix i₀.succAbove j₀.succAbove).det = 0
      simp only [charTwoCounterMapFun, ha, hb, hc, hd, zero_smul, one_smul, charTwoN1, charTwoN2]
      revert i₀ j₀
      decide
    have hge : 2 ≤ (charTwoCounterMap A).rank := by
      change 2 ≤ (charTwoCounterMapFun A).rank
      simp only [charTwoCounterMapFun, ha, hb, hc, hd, zero_smul, one_smul, charTwoN1, charTwoN2]
      first
        | exact hge_of_minor (r0 := 0) (r1 := 1) (c0 := 0) (c1 := 1) (by decide)
        | exact hge_of_minor (r0 := 2) (r1 := 3) (c0 := 2) (c1 := 3) (by decide)
        | exact hge_of_minor (r0 := 1) (r1 := 2) (c0 := 1) (c1 := 3) (by decide)
        | exact hge_of_minor (r0 := 0) (r1 := 3) (c0 := 0) (c1 := 2) (by decide)
    omega

/-- In characteristic `2` (`ZMod 2`), there exists a unital `ZMod 2`-linear map
`φ : Matrix (Fin 2) (Fin 2) (ZMod 2) →ₗ[ZMod 2] Matrix (Fin 4) (Fin 4) (ZMod 2)` that doubles
matrix rank (hence preserves normalized rank) yet is not a Jordan ring homomorphism. -/
theorem exists_normalizedRank_map_not_isJordanRingHom_zmod_two :
    ∃ φ : Matrix (Fin 2) (Fin 2) (ZMod 2) →ₗ[ZMod 2] Matrix (Fin 4) (Fin 4) (ZMod 2),
      φ 1 = 1 ∧ (∀ A : Matrix (Fin 2) (Fin 2) (ZMod 2), (φ A).rank = 2 * A.rank) ∧
        ¬ IsJordanRingHom φ := by
  refine ⟨charTwoCounterMap, ?_, ?_, ?_⟩
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [charTwoCounterMap, charTwoCounterMapFun, charTwoN1, charTwoN2]
  · intro A
    by_cases hA0 : A = 0
    · subst hA0; simp
    · by_cases hdet : A.det = 0
      · rw [rank_fin2_eq_one_of_ne_zero_of_det_zero hA0 hdet,
          charTwoCounterMap_rank_eq_two_of_det_zero hA0 hdet]
      · have hAr : A.rank = 2 := by simpa using Matrix.rank_of_det_ne_zero hdet
        have ha := zmod_two_eq_zero_or_one (A 0 0)
        have hb := zmod_two_eq_zero_or_one (A 0 1)
        have hc := zmod_two_eq_zero_or_one (A 1 0)
        have hd := zmod_two_eq_zero_or_one (A 1 1)
        have hdet' : A 0 0 * A 1 1 - A 0 1 * A 1 0 ≠ 0 := by rwa [← Matrix.det_fin_two A]
        have hφdet : (charTwoCounterMap A).det ≠ 0 := by
          change (charTwoCounterMapFun A).det ≠ 0
          rcases ha with ha | ha <;> rcases hb with hb | hb <;>
            rcases hc with hc | hc <;> rcases hd with hd | hd <;>
            simp only [ha, hb, hc, hd, mul_zero, mul_one, sub_self, sub_zero, zero_sub] at hdet'
          all_goals try contradiction
          all_goals
            simp only [charTwoCounterMapFun, ha, hb, hc, hd, zero_smul, one_smul, charTwoN1,
              charTwoN2]
            decide
        rw [hAr, show (charTwoCounterMap A).rank = 4 by
          simpa using Matrix.rank_of_det_ne_zero hφdet]
  · intro hJ
    let e01 : Matrix (Fin 2) (Fin 2) (ZMod 2) := Matrix.single 0 1 1
    have hsq := hJ.map_sq e01
    have h0 : e01 ^ 2 = 0 := by
      dsimp [e01]
      rw [sq, Matrix.single_mul_single_of_ne (1 : ZMod 2) 0 1 0 (by decide) 1]
    rw [h0, map_zero] at hsq
    have h23 := congrArg (fun M : Matrix (Fin 4) (Fin 4) (ZMod 2) ↦ M 2 3) hsq
    have hval : (charTwoCounterMap e01 ^ 2) 2 3 = 1 := by
      change (charTwoCounterMapFun e01 ^ 2) 2 3 = 1
      simp only [e01, charTwoCounterMapFun, Matrix.single_apply, charTwoN1, charTwoN2]
      decide
    rw [hval] at h23
    exact zero_ne_one h23

end CharTwoCounterexample

end Matrix

end PaperLib
