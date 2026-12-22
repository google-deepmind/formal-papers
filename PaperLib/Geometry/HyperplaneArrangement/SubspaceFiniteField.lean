/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Geometry.HyperplaneArrangement.SubspaceArrangement
public import Mathlib.Basic.Real.Basic
public import Mathlib.LinearAlgebra.Matrix.Rank

import Mathlib.FieldTheory.Finite.GaloisField
import TauCeti.LinearAlgebra.Matrix.Rank

/-!
# Athanasiadis's Finite-Field Method for Integer-Defined Subspace Arrangements

This module extends `SubspaceArrangement` and `FiniteField` from rational affine hyperplane
arrangements to finite linear subspace arrangements cut out by integer defining matrices:

1. **Integer-defined subspaces and stacked matrices**: `intMatrixSubspace K M` defines the
   `K`-linear subspace `ker(M_K) ⊆ (Fin n → K)` for `M : Matrix (Fin r) (Fin n) ℤ`, and
   `intSubspaceArr K s M` / `intModComplement K s M` collect the subspace arrangement and its
   complement for an indexed family `M : ι → Σ r : ℕ, Matrix (Fin r) (Fin n) ℤ` over `s : Finset ι`.
2. **Rank invariance across characteristics**: combining
   `Matrix.le_rank_iff_exists_det_submatrix_ne_zero` and `Matrix.rank_map_le_rank_map_of_ker_le`,
   any integer matrix `M : Matrix α β ℤ` satisfies `rank (M_F) = rank (M_ℚ) = rank (M_ℝ)` whenever
   `ringChar F = 0 ∨ P₀ ≤ ringChar F` for an explicit minor bound `P₀`.
3. **Athanasiadis's finite-field theorem for subspace arrangements**: when `ringChar F = 0` or
   `P₀ ≤ ringChar F`, equality of stacked intersection dimensions across all `I ⊆ s` yields a
   bounded-lattice order isomorphism `SubspaceFlat (intSubspaceArr ℝ s M) ≃o
   SubspaceFlat (intSubspaceArr F s M)` preserving subspace `finrank`, hence
   `charPolySubspace (intSubspaceArr ℝ s M) = charPolySubspace (intSubspaceArr F s M)` and
   `(charPolySubspace (intSubspaceArr ℝ s M)).eval |F| = |intModComplement F s M|` over finite
   fields `F` when all matrices `(M i).2` are nonzero (`H_i ≠ ⊤`).

## Main declarations

- `HyperplaneArrangement.intMatrixSubspace`, `HyperplaneArrangement.mem_intMatrixSubspace_iff`,
  `HyperplaneArrangement.intSubspaceArr`, `HyperplaneArrangement.intModComplement`: integer
  defining-matrix subspaces, finite arrangements, and complements.
- `HyperplaneArrangement.rank_map_intCastRingHom_eq_rat`: stability of integer matrix rank across
  characteristic zero and sufficiently large field characteristic.
- `HyperplaneArrangement.subspaceFlat_real_orderIso_mod`,
  `HyperplaneArrangement.charPolySubspace_eq_mod`,
  `HyperplaneArrangement.exists_charPolySubspace_eval_eq_natCard_modComplement_of_ringChar_ge`,
  `HyperplaneArrangement.charPolySubspace_eq_of_forall_prime_ge`: Athanasiadis's finite-field
  point-counting theorem and large-prime polynomial determination for linear subspace arrangements.
- `HyperplaneArrangement.twoSkewLinesIntSubspaceArr`,
  `HyperplaneArrangement.twoIntersectingLinesIntArr`: non-vacuity and characteristic-`2`
  sharpness witnesses (`charPolySubspace = X^3 - 2X + 1` and `(X - 1)^2` failing at `ringChar = 2`).

## References

* Chaithra P, Shushma Rani, R. Venkatesh, *Marked multi-colorings and marked chromatic
  polynomials of hypergraphs and subspace arrangements*, arXiv:2507.20847 (2026) (source
  licensed under CC BY 4.0).
-/

public section

namespace HyperplaneArrangement

open scoped Finset
open Module (finrank)

/-! ### 1. Integer Defining Matrices and Subspace Complements -/

section IntegerSubspaces

/-- Linear subspace `ker (M_K) ⊆ (Fin n → K)` cut out by an integer defining matrix `M`. -/
noncomputable def intMatrixSubspace (K : Type*) [CommRing K] {r n : ℕ}
    (M : Matrix (Fin r) (Fin n) ℤ) : Submodule K (Fin n → K) :=
  LinearMap.ker (M.map (Int.castRingHom K)).mulVecLin

lemma intMatrixSubspace_def (K : Type*) [CommRing K] {r n : ℕ}
    (M : Matrix (Fin r) (Fin n) ℤ) :
    intMatrixSubspace K M = LinearMap.ker (M.map (Int.castRingHom K)).mulVecLin := by
  rfl

@[simp, grind =] theorem mem_intMatrixSubspace_iff {K : Type*} [CommRing K] {r n : ℕ}
    {M : Matrix (Fin r) (Fin n) ℤ} {v : Fin n → K} :
    v ∈ intMatrixSubspace K M ↔ Matrix.mulVec (M.map (Int.castRingHom K)) v = 0 := by
  rw [intMatrixSubspace_def, LinearMap.mem_ker, Matrix.mulVecLin_apply]

theorem mem_intMatrixSubspace_iff_forall {K : Type*} [CommRing K] {r n : ℕ}
    {M : Matrix (Fin r) (Fin n) ℤ} {v : Fin n → K} :
    v ∈ intMatrixSubspace K M ↔ ∀ i : Fin r, ∑ j : Fin n, (M i j : K) * v j = 0 := by
  rw [mem_intMatrixSubspace_iff, funext_iff]
  refine forall_congr' fun i ↦ ?_
  simp [Matrix.mulVec, dotProduct]

/-- Over a field of characteristic `0`, `intMatrixSubspace K M = ⊤` iff `M = 0`. -/
theorem intMatrixSubspace_eq_top_iff {K : Type*} [Field K] [CharZero K] {r n : ℕ}
    {M : Matrix (Fin r) (Fin n) ℤ} : intMatrixSubspace K M = ⊤ ↔ M = 0 := by
  constructor
  · intro htop
    ext i j
    have hmem : Pi.single j (1 : K) ∈ intMatrixSubspace K M := htop ▸ trivial
    have h0 := (mem_intMatrixSubspace_iff_forall.mp hmem) i
    rw [Finset.sum_eq_single j] at h0
    · simp only [Pi.single_eq_same, mul_one, Int.cast_eq_zero] at h0
      exact h0
    · intro k _ hkj
      simp [Pi.single_eq_of_ne hkj]
    · intro hj; exact (hj (Finset.mem_univ j)).elim
  · rintro rfl
    ext v
    simp

/-- Finite linear subspace arrangement in `Fin n → K` induced by an indexed family of integer
defining matrices `M : ι → Σ r : ℕ, Matrix (Fin r) (Fin n) ℤ` over `s : Finset ι`. -/
noncomputable def intSubspaceArr (K : Type*) [CommRing K] {ι : Type*} {n : ℕ}
    (s : Finset ι) (M : ι → Σ r : ℕ, Matrix (Fin r) (Fin n) ℤ) :
    Finset (Submodule K (Fin n → K)) := by
  classical exact s.image fun i ↦ intMatrixSubspace K (M i).2

lemma intSubspaceArr_def (K : Type*) [CommRing K] {ι : Type*} {n : ℕ}
    (s : Finset ι) (M : ι → Σ r : ℕ, Matrix (Fin r) (Fin n) ℤ)
    [DecidableEq (Submodule K (Fin n → K))] :
    intSubspaceArr K s M = s.image fun i ↦ intMatrixSubspace K (M i).2 := by
  classical ext W; simp [intSubspaceArr]

@[simp, grind =] theorem mem_intSubspaceArr_iff {K : Type*} [CommRing K] {ι : Type*} {n : ℕ}
    {s : Finset ι} {M : ι → Σ r : ℕ, Matrix (Fin r) (Fin n) ℤ} {W : Submodule K (Fin n → K)} :
    W ∈ intSubspaceArr K s M ↔ ∃ i ∈ s, intMatrixSubspace K (M i).2 = W := by
  classical simp [intSubspaceArr]

/-- Complement `(Fin n → K) \ ⋃_{i ∈ s} ker((M i)_K)` of an integer-defined subspace
arrangement `(s, M)`. -/
def intModComplement (K : Type*) [CommRing K] {ι : Type*} {n : ℕ}
    (s : Finset ι) (M : ι → Σ r : ℕ, Matrix (Fin r) (Fin n) ℤ) : Set (Fin n → K) :=
  {v : Fin n → K | ∀ i ∈ s, v ∉ intMatrixSubspace K (M i).2}

lemma intModComplement_def (K : Type*) [CommRing K] {ι : Type*} {n : ℕ}
    (s : Finset ι) (M : ι → Σ r : ℕ, Matrix (Fin r) (Fin n) ℤ) :
    intModComplement K s M = {v : Fin n → K | ∀ i ∈ s, v ∉ intMatrixSubspace K (M i).2} := by
  rfl

@[simp, grind =] theorem mem_intModComplement_iff {K : Type*} [CommRing K] {ι : Type*} {n : ℕ}
    {s : Finset ι} {M : ι → Σ r : ℕ, Matrix (Fin r) (Fin n) ℤ} {v : Fin n → K} :
    v ∈ intModComplement K s M ↔ ∀ i ∈ s, v ∉ intMatrixSubspace K (M i).2 := by
  rfl

theorem mem_intModComplement_iff_arr {K : Type*} [CommRing K] {ι : Type*} {n : ℕ}
    {s : Finset ι} {M : ι → Σ r : ℕ, Matrix (Fin r) (Fin n) ℤ} {v : Fin n → K} :
    v ∈ intModComplement K s M ↔ ∀ W ∈ intSubspaceArr K s M, v ∉ W := by
  simp only [mem_intModComplement_iff, mem_intSubspaceArr_iff]
  exact ⟨fun hv W ⟨i, hi, hW⟩ ↦ hW ▸ hv i hi, fun hW i hi ↦ hW _ ⟨i, hi, rfl⟩⟩

end IntegerSubspaces

/-! ### 2. Rank Stability of Integer Matrices Across Field Characteristics -/

section RankStability

private lemma intCast_ne_zero_of_ringChar_zero_or_natAbs_lt {F : Type*} [Field F] {z : ℤ}
    (hz : z ≠ 0) (hch : ringChar F = 0 ∨ z.natAbs < ringChar F) : (z : F) ≠ 0 := by
  have hnat : ((z.natAbs : ℕ) : F) ≠ 0 := by
    intro hcast
    have hdvd : ringChar F ∣ z.natAbs := (CharP.cast_eq_zero_iff F (ringChar F) z.natAbs).mp hcast
    rcases hch with h0 | hlt
    · rw [h0, zero_dvd_iff] at hdvd
      exact hz (Int.natAbs_eq_zero.mp hdvd)
    · exact Nat.not_dvd_of_pos_of_lt (Int.natAbs_pos.mpr hz) hlt hdvd
  rcases Int.natAbs_eq_iff.mp (rfl : z.natAbs = z.natAbs) with h | h
  · rwa [h, Int.cast_natCast]
  · rw [h, Int.cast_neg, Int.cast_natCast, neg_ne_zero]; exact hnat

/-- For any integer matrix `M`, there exists an explicit threshold `P₀ : ℕ` such that
`(M.map (Int.castRingHom F)).rank = (M.map (Int.castRingHom ℚ)).rank` for every field `F` with
`ringChar F = 0 ∨ P₀ ≤ ringChar F`. -/
theorem rank_map_intCastRingHom_eq_rat.{u} {α β : Type*} [Finite α] [Finite β]
    (M : Matrix α β ℤ) :
    ∃ P₀ : ℕ, ∀ (F : Type u) [Field F], ringChar F = 0 ∨ P₀ ≤ ringChar F →
      (M.map (Int.castRingHom F)).rank = (M.map (Int.castRingHom ℚ)).rank := by
  classical
  set k := (M.map (Int.castRingHom ℚ)).rank
  obtain ⟨rows, cols, hdetQ⟩ :=
    Matrix.le_rank_iff_exists_det_submatrix_ne_zero.mp (le_refl k)
  have hmapQ : ((M.submatrix rows cols).map (Int.castRingHom ℚ)).det ≠ 0 := by
    simpa [Matrix.submatrix_map] using hdetQ
  have hdet_eqQ : ((M.submatrix rows cols).map (Int.castRingHom ℚ)).det =
      (Int.castRingHom ℚ) (M.submatrix rows cols).det :=
    (RingHom.map_det (Int.castRingHom ℚ) (M.submatrix rows cols)).symm
  rw [hdet_eqQ] at hmapQ
  have hdetZ : (M.submatrix rows cols).det ≠ 0 := fun h0 ↦
    hmapQ (by simp [h0])
  refine ⟨(M.submatrix rows cols).det.natAbs + 1, fun F _ hch ↦ ?_⟩
  have hle : (M.map (Int.castRingHom F)).rank ≤ k :=
    Matrix.rank_map_le_rank_map_of_ker_le M (Int.castRingHom F) (Int.castRingHom ℚ)
      fun z hz ↦ by
        rw [RingHom.mem_ker, eq_intCast, Int.cast_eq_zero] at hz
        simp [hz]
  have hdetF_int : ((M.submatrix rows cols).det : F) ≠ 0 :=
    intCast_ne_zero_of_ringChar_zero_or_natAbs_lt hdetZ
      (hch.imp_right fun hge ↦ Nat.lt_of_succ_le hge)
  have hdetF : ((M.map (Int.castRingHom F)).submatrix rows cols).det ≠ 0 := by
    have h1 : ((M.submatrix rows cols).map (Int.castRingHom F)).det ≠ 0 := by
      have hdet_eqF : ((M.submatrix rows cols).map (Int.castRingHom F)).det =
          (Int.castRingHom F) (M.submatrix rows cols).det :=
        (RingHom.map_det (Int.castRingHom F) (M.submatrix rows cols)).symm
      rw [hdet_eqF]
      exact hdetF_int
    simpa [Matrix.submatrix_map] using h1
  exact le_antisymm hle
    (Matrix.le_rank_iff_exists_det_submatrix_ne_zero.mpr ⟨rows, cols, hdetF⟩)

end RankStability

/-! ### 3. Intersection Dimension, Lattice Isomorphism, and Athanasiadis's Theorem -/

section SubspaceFiniteFieldTheorem

private def stackIntMatrices {ι : Type*} {n : ℕ}
    (M : ι → Σ r : ℕ, Matrix (Fin r) (Fin n) ℤ) (I : Finset ι) :
    Matrix (Σ i : ↥I, Fin (M i.val).1) (Fin n) ℤ :=
  fun p j ↦ (M p.1.val).2 p.2 j

private lemma ker_stackIntMatrices_eq_iInf (K : Type*) [Field K] {ι : Type*} {n : ℕ}
    (M : ι → Σ r : ℕ, Matrix (Fin r) (Fin n) ℤ) (I : Finset ι) :
    LinearMap.ker ((stackIntMatrices M I).map (Int.castRingHom K)).mulVecLin =
      ⨅ i ∈ I, intMatrixSubspace K (M i).2 := by
  ext v
  simp only [LinearMap.mem_ker, Matrix.mulVecLin_apply, funext_iff, Submodule.mem_iInf,
    mem_intMatrixSubspace_iff_forall]
  constructor
  · intro hv i hi r
    simpa [stackIntMatrices, Matrix.mulVec, dotProduct] using hv ⟨⟨i, hi⟩, r⟩
  · intro hv p
    simpa [stackIntMatrices, Matrix.mulVec, dotProduct] using hv p.1.val p.1.property p.2

private lemma rank_add_finrank_iInf (K : Type*) [Field K] {ι : Type*} {n : ℕ}
    (M : ι → Σ r : ℕ, Matrix (Fin r) (Fin n) ℤ) (I : Finset ι) :
    ((stackIntMatrices M I).map (Int.castRingHom K)).rank +
        finrank K ↥(⨅ i ∈ I, intMatrixSubspace K (M i).2) = n := by
  have h := LinearMap.finrank_range_add_finrank_ker
    ((stackIntMatrices M I).map (Int.castRingHom K)).mulVecLin
  rw [Matrix.finrank_range_mulVecLin, ker_stackIntMatrices_eq_iInf, Module.finrank_fin_fun] at h
  exact h

private lemma mem_subspaceFlatFinset_intSubspaceArr_iff (K : Type*) [Field K] {ι : Type*} {n : ℕ}
    (s : Finset ι) (M : ι → Σ r : ℕ, Matrix (Fin r) (Fin n) ℤ)
    {W : Submodule K (Fin n → K)} :
    W ∈ subspaceFlatFinset (intSubspaceArr K s M) ↔
      ∃ I ⊆ s, (⨅ i ∈ I, intMatrixSubspace K (M i).2) = W := by
  classical
  rw [mem_subspaceFlatFinset_iff]
  constructor
  · rintro ⟨T, hT, rfl⟩
    refine ⟨s.filter (fun i ↦ intMatrixSubspace K (M i).2 ∈ T), Finset.filter_subset _ _, ?_⟩
    refine le_antisymm ?_ ?_
    · refine le_iInf fun H ↦ le_iInf fun hHT ↦ ?_
      obtain ⟨i, his, rfl⟩ := mem_intSubspaceArr_iff.mp (hT hHT)
      exact iInf₂_le i (Finset.mem_filter.mpr ⟨his, hHT⟩)
    · refine le_iInf fun i ↦ le_iInf fun hi ↦ ?_
      exact iInf₂_le (intMatrixSubspace K (M i).2) (Finset.mem_filter.mp hi).2
  · rintro ⟨I, hIs, rfl⟩
    refine ⟨I.image (fun i ↦ intMatrixSubspace K (M i).2), fun H hH ↦ ?_, ?_⟩
    · obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hH
      exact mem_intSubspaceArr_iff.mpr ⟨i, hIs hi, rfl⟩
    · refine le_antisymm ?_ ?_
      · exact le_iInf fun i ↦ le_iInf fun hi ↦
          iInf₂_le _ (Finset.mem_image_of_mem _ hi)
      · refine le_iInf fun H ↦ le_iInf fun hH ↦ ?_
        obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hH
        exact iInf₂_le i hi

private lemma iInf_intMatrixSubspace_union (K : Type*) [Field K] {ι : Type*} [DecidableEq ι]
    {n : ℕ} (M : ι → Σ r : ℕ, Matrix (Fin r) (Fin n) ℤ) (I J : Finset ι) :
    (⨅ i ∈ I ∪ J, intMatrixSubspace K (M i).2) =
      (⨅ i ∈ I, intMatrixSubspace K (M i).2) ⊓ (⨅ i ∈ J, intMatrixSubspace K (M i).2) := by
  ext v
  simp only [Submodule.mem_iInf, Submodule.mem_inf, Finset.mem_union]
  exact ⟨fun h ↦ ⟨fun i hi ↦ h i (Or.inl hi), fun j hj ↦ h j (Or.inr hj)⟩,
    fun ⟨h₁, h₂⟩ i hi ↦ hi.elim (h₁ i) (h₂ i)⟩

private lemma iInf_intMatrixSubspace_le_iff_finrank_union_eq (K : Type*) [Field K] {ι : Type*}
    [DecidableEq ι] {n : ℕ} (M : ι → Σ r : ℕ, Matrix (Fin r) (Fin n) ℤ) (I J : Finset ι) :
    (⨅ i ∈ I, intMatrixSubspace K (M i).2) ≤ (⨅ i ∈ J, intMatrixSubspace K (M i).2) ↔
      finrank K ↥(⨅ i ∈ I ∪ J, intMatrixSubspace K (M i).2) =
        finrank K ↥(⨅ i ∈ I, intMatrixSubspace K (M i).2) := by
  have hle : (⨅ i ∈ I ∪ J, intMatrixSubspace K (M i).2) ≤
      (⨅ i ∈ I, intMatrixSubspace K (M i).2) := by
    rw [iInf_intMatrixSubspace_union]; exact inf_le_left
  constructor
  · intro hIJ
    have heq : (⨅ i ∈ I ∪ J, intMatrixSubspace K (M i).2) =
        (⨅ i ∈ I, intMatrixSubspace K (M i).2) := by
      rw [iInf_intMatrixSubspace_union]
      exact inf_eq_left.mpr hIJ
    rw [heq]
  · intro hfin
    have heq : (⨅ i ∈ I ∪ J, intMatrixSubspace K (M i).2) =
        (⨅ i ∈ I, intMatrixSubspace K (M i).2) :=
      Submodule.eq_of_le_of_finrank_eq hle hfin
    have hinf : (⨅ i ∈ I, intMatrixSubspace K (M i).2) ⊓
        (⨅ i ∈ J, intMatrixSubspace K (M i).2) = (⨅ i ∈ I, intMatrixSubspace K (M i).2) := by
      rwa [← iInf_intMatrixSubspace_union]
    exact inf_eq_left.mp hinf

private lemma exists_finrank_iInf_eq_real.{u} {ι : Type*} {n : ℕ}
    (s : Finset ι) (M : ι → Σ r : ℕ, Matrix (Fin r) (Fin n) ℤ) :
    ∃ P₀ : ℕ, ∀ (F : Type u) [Field F], ringChar F = 0 ∨ P₀ ≤ ringChar F →
      ∀ I ⊆ s, finrank F ↥(⨅ i ∈ I, intMatrixSubspace F (M i).2) =
        finrank ℝ ↥(⨅ i ∈ I, intMatrixSubspace ℝ (M i).2) := by
  classical
  have hrankR : ∀ I : Finset ι,
      ((stackIntMatrices M I).map (Int.castRingHom ℝ)).rank =
        ((stackIntMatrices M I).map (Int.castRingHom ℚ)).rank := fun I ↦ by
    obtain ⟨_, hPR⟩ := rank_map_intCastRingHom_eq_rat.{0} (stackIntMatrices M I)
    exact hPR ℝ (Or.inl ringChar.eq_zero)
  have hI : ∀ I : ↥s.powerset, ∃ P : ℕ, ∀ (F : Type u) [Field F],
      ringChar F = 0 ∨ P ≤ ringChar F →
      ((stackIntMatrices M I.val).map (Int.castRingHom F)).rank =
        ((stackIntMatrices M I.val).map (Int.castRingHom ℚ)).rank := fun I ↦
    rank_map_intCastRingHom_eq_rat.{u} (stackIntMatrices M I.val)
  choose P hP using hI
  refine ⟨s.powerset.attach.sup P, fun F _ hch I hIs ↦ ?_⟩
  have hmem : I ∈ s.powerset := Finset.mem_powerset.mpr hIs
  have hPF : ringChar F = 0 ∨ P ⟨I, hmem⟩ ≤ ringChar F :=
    hch.imp_right fun hge ↦ le_trans (Finset.le_sup (Finset.mem_attach _ ⟨I, hmem⟩)) hge
  have hrank : ((stackIntMatrices M I).map (Int.castRingHom F)).rank =
      ((stackIntMatrices M I).map (Int.castRingHom ℝ)).rank :=
    (hP ⟨I, hmem⟩ F hPF).trans (hrankR I).symm
  have hF := rank_add_finrank_iInf F M I
  have hR := rank_add_finrank_iInf ℝ M I
  omega

/-- **Intersection-lattice isomorphism for integer-defined subspace arrangements**: there exists a
characteristic threshold `P₀` such that for any field `F` with `ringChar F = 0` or
`P₀ ≤ ringChar F`, there is a bounded-lattice order isomorphism `SubspaceFlat (intSubspaceArr ℝ s M)
≃o SubspaceFlat (intSubspaceArr F s M)` preserving subspace dimensions. -/
theorem subspaceFlat_real_orderIso_mod.{u} {ι : Type*} {n : ℕ}
    (s : Finset ι) (M : ι → Σ r : ℕ, Matrix (Fin r) (Fin n) ℤ) :
    ∃ P₀ : ℕ, ∀ (F : Type u) [Field F], ringChar F = 0 ∨ P₀ ≤ ringChar F →
      ∃ e : SubspaceFlat (intSubspaceArr ℝ s M) ≃o
          SubspaceFlat (intSubspaceArr F s M),
        ∀ X, finrank F (e X).subspace = finrank ℝ X.subspace := by
  classical
  obtain ⟨P₀, hdim⟩ := exists_finrank_iInf_eq_real.{u} s M
  refine ⟨P₀, fun F _ hch ↦ ?_⟩
  have hle_iff : ∀ I ∈ s.powerset, ∀ J ∈ s.powerset,
      (⨅ i ∈ I, intMatrixSubspace ℝ (M i).2) ≤ (⨅ i ∈ J, intMatrixSubspace ℝ (M i).2) ↔
        (⨅ i ∈ I, intMatrixSubspace F (M i).2) ≤ (⨅ i ∈ J, intMatrixSubspace F (M i).2) := by
    intro I hI J hJ
    have hIs := Finset.mem_powerset.mp hI
    have hJs := Finset.mem_powerset.mp hJ
    rw [iInf_intMatrixSubspace_le_iff_finrank_union_eq ℝ,
      iInf_intMatrixSubspace_le_iff_finrank_union_eq F,
      hdim F hch I hIs, hdim F hch (I ∪ J) (Finset.union_subset hIs hJs)]
  have heq_iff : ∀ I ∈ s.powerset, ∀ J ∈ s.powerset,
      (⨅ i ∈ I, intMatrixSubspace ℝ (M i).2) = (⨅ i ∈ J, intMatrixSubspace ℝ (M i).2) ↔
        (⨅ i ∈ I, intMatrixSubspace F (M i).2) = (⨅ i ∈ J, intMatrixSubspace F (M i).2) :=
    fun I hI J hJ ↦ by
      simp only [le_antisymm_iff, hle_iff I hI J hJ, hle_iff J hJ I hI]
  let idxR : SubspaceFlat (intSubspaceArr ℝ s M) → ↥s.powerset := fun X ↦
    let h := (mem_subspaceFlatFinset_intSubspaceArr_iff ℝ s M).mp X.subspace_mem_subspaceFlatFinset
    ⟨Classical.choose h, Finset.mem_powerset.mpr (Classical.choose_spec h).1⟩
  have hidxR : ∀ X, (⨅ i ∈ (idxR X).val, intMatrixSubspace ℝ (M i).2) = X.subspace := fun X ↦
    (Classical.choose_spec
      ((mem_subspaceFlatFinset_intSubspaceArr_iff ℝ s M).mp X.subspace_mem_subspaceFlatFinset)).2
  let idxF : SubspaceFlat (intSubspaceArr F s M) → ↥s.powerset := fun Y ↦
    let h := (mem_subspaceFlatFinset_intSubspaceArr_iff F s M).mp Y.subspace_mem_subspaceFlatFinset
    ⟨Classical.choose h, Finset.mem_powerset.mpr (Classical.choose_spec h).1⟩
  have hidxF : ∀ Y, (⨅ i ∈ (idxF Y).val, intMatrixSubspace F (M i).2) = Y.subspace := fun Y ↦
    (Classical.choose_spec
      ((mem_subspaceFlatFinset_intSubspaceArr_iff F s M).mp Y.subspace_mem_subspaceFlatFinset)).2
  let toF : SubspaceFlat (intSubspaceArr ℝ s M) → SubspaceFlat (intSubspaceArr F s M) :=
    fun X ↦ SubspaceFlat.ofSubspace (⨅ i ∈ (idxR X).val, intMatrixSubspace F (M i).2)
      ((mem_subspaceFlatFinset_intSubspaceArr_iff F s M).mpr
        ⟨(idxR X).val, Finset.mem_powerset.mp (idxR X).property, rfl⟩)
  let toR : SubspaceFlat (intSubspaceArr F s M) → SubspaceFlat (intSubspaceArr ℝ s M) :=
    fun Y ↦ SubspaceFlat.ofSubspace (⨅ i ∈ (idxF Y).val, intMatrixSubspace ℝ (M i).2)
      ((mem_subspaceFlatFinset_intSubspaceArr_iff ℝ s M).mpr
        ⟨(idxF Y).val, Finset.mem_powerset.mp (idxF Y).property, rfl⟩)
  have hleft : ∀ X, toR (toF X) = X := fun X ↦ SubspaceFlat.ext <| by
    have hX_F : (toF X).subspace = ⨅ i ∈ (idxR X).val, intMatrixSubspace F (M i).2 :=
      SubspaceFlat.subspace_ofSubspace _ _
    have hF_eq : (⨅ i ∈ (idxF (toF X)).val, intMatrixSubspace F (M i).2) =
        (⨅ i ∈ (idxR X).val, intMatrixSubspace F (M i).2) := (hidxF (toF X)).trans hX_F
    have hR_eq := (heq_iff _ (idxF (toF X)).property _ (idxR X).property).mpr hF_eq
    dsimp only [toR]
    rw [SubspaceFlat.subspace_ofSubspace, hR_eq, hidxR]
  have hright : ∀ Y, toF (toR Y) = Y := fun Y ↦ SubspaceFlat.ext <| by
    have hY_R : (toR Y).subspace = ⨅ i ∈ (idxF Y).val, intMatrixSubspace ℝ (M i).2 :=
      SubspaceFlat.subspace_ofSubspace _ _
    have hR_eq : (⨅ i ∈ (idxR (toR Y)).val, intMatrixSubspace ℝ (M i).2) =
        (⨅ i ∈ (idxF Y).val, intMatrixSubspace ℝ (M i).2) := (hidxR (toR Y)).trans hY_R
    have hF_eq := (heq_iff _ (idxR (toR Y)).property _ (idxF Y).property).mp hR_eq
    dsimp only [toF]
    rw [SubspaceFlat.subspace_ofSubspace, hF_eq, hidxF]
  refine ⟨{
    toFun := toF
    invFun := toR
    left_inv := hleft
    right_inv := hright
    map_rel_iff' := fun {X₁ X₂} ↦ by
      simp only [SubspaceFlat.le_iff]
      change (toF X₂).subspace ≤ (toF X₁).subspace ↔ X₂.subspace ≤ X₁.subspace
      dsimp only [toF]
      rw [SubspaceFlat.subspace_ofSubspace, SubspaceFlat.subspace_ofSubspace,
        ← hidxR X₁, ← hidxR X₂]
      exact (hle_iff _ (idxR X₂).property _ (idxR X₁).property).symm }, fun X ↦ ?_⟩
  change finrank F ↥(toF X).subspace = finrank ℝ ↥X.subspace
  dsimp only [toF]
  rw [SubspaceFlat.subspace_ofSubspace,
    hdim F hch (idxR X).val (Finset.mem_powerset.mp (idxR X).property), hidxR X]

private lemma mu_congr_orderIso_ff {α β : Type*} [PartialOrder α] [LocallyFiniteOrder α]
    [DecidableEq α] [PartialOrder β] [LocallyFiniteOrder β] [DecidableEq β]
    (e : α ≃o β) (x y : α) :
    (IncidenceAlgebra.mu ℤ : IncidenceAlgebra ℤ β) (e x) (e y) =
      (IncidenceAlgebra.mu ℤ : IncidenceAlgebra ℤ α) x y := by
  induction hn : (Finset.Icc x y).card using Nat.strong_induction_on generalizing y with
  | _ n ih =>
    by_cases hxy : x = y
    · subst hxy; simp
    · rw [IncidenceAlgebra.mu_eq_neg_sum_Ico_of_ne (fun h ↦ hxy (e.injective h)),
        IncidenceAlgebra.mu_eq_neg_sum_Ico_of_ne hxy]
      have hmap : (Finset.Ico x y).map e.toEquiv.toEmbedding = Finset.Ico (e x) (e y) := by
        ext b; simp only [Finset.mem_map, Finset.mem_Ico, Equiv.coe_toEmbedding,
          OrderIso.coe_toEquiv]
        exact ⟨fun ⟨a, ⟨h1, h2⟩, hab⟩ ↦ hab ▸ ⟨e.map_rel_iff.mpr h1, e.lt_iff_lt.mpr h2⟩,
          fun ⟨h1, h2⟩ ↦ ⟨e.symm b, ⟨e.map_rel_iff.mp (by simpa using h1),
            e.lt_iff_lt.mp (by simpa using h2)⟩, e.apply_symm_apply b⟩⟩
      rw [← hmap, Finset.sum_map]; congr 1
      refine Finset.sum_congr rfl fun z hz ↦ ?_
      obtain ⟨hxz, hzy⟩ := Finset.mem_Ico.mp hz
      exact ih _ (hn ▸ Finset.card_lt_card
        (Finset.Icc_ssubset_Icc_right (hxz.trans hzy.le) le_rfl hzy)) z rfl

/-- **Characteristic-polynomial invariance across field characteristics**: there exists a
characteristic threshold `P₀` such that `charPolySubspace (intSubspaceArr ℝ s M) =
charPolySubspace (intSubspaceArr F s M)` for every field `F` with `ringChar F = 0` or
`P₀ ≤ ringChar F`. -/
theorem charPolySubspace_eq_mod.{u} {ι : Type*} {n : ℕ}
    (s : Finset ι) (M : ι → Σ r : ℕ, Matrix (Fin r) (Fin n) ℤ) :
    ∃ P₀ : ℕ, ∀ (F : Type u) [Field F], ringChar F = 0 ∨ P₀ ≤ ringChar F →
      charPolySubspace (intSubspaceArr ℝ s M) = charPolySubspace (intSubspaceArr F s M) := by
  obtain ⟨P₀, hP₀⟩ := subspaceFlat_real_orderIso_mod.{u} s M
  refine ⟨P₀, fun F _ hch ↦ ?_⟩
  obtain ⟨e, hdim⟩ := hP₀ F hch
  rw [charPolySubspace_def, charPolySubspace_def]
  refine Fintype.sum_equiv e.toEquiv _ _ fun X ↦ ?_
  have hbot : e ⊥ = ⊥ := OrderIso.map_bot e
  have hmu : subspaceMobius (intSubspaceArr ℝ s M) ⊥ X =
      subspaceMobius (intSubspaceArr F s M) ⊥ (e X) := by
    classical
    rw [subspaceMobius_def, subspaceMobius_def, ← hbot]
    exact (mu_congr_orderIso_ff e ⊥ X).symm
  rw [OrderIso.coe_toEquiv, hmu, hdim X]

/-- **Athanasiadis's Finite-Field Theorem for Integer-Defined Subspace Arrangements**: if every
matrix `(M i).2` for `i ∈ s` is nonzero (so every subspace in the arrangement is proper), there
exists a characteristic threshold `P₀ : ℕ` such that for every finite field `F` with
`P₀ ≤ ringChar F`, evaluating `charPolySubspace (intSubspaceArr ℝ s M)` at `|F|` counts the
mod-`F` complement `intModComplement F s M`. -/
theorem exists_charPolySubspace_eval_eq_natCard_modComplement_of_ringChar_ge.{u} {ι : Type*}
    {n : ℕ} (s : Finset ι) (M : ι → Σ r : ℕ, Matrix (Fin r) (Fin n) ℤ)
    (hne : ∀ i ∈ s, (M i).2 ≠ 0) :
    ∃ P₀ : ℕ, ∀ (F : Type u) [Field F] [Fintype F], P₀ ≤ ringChar F →
      (charPolySubspace (intSubspaceArr ℝ s M)).eval (Fintype.card F : ℤ) =
        (Nat.card ↥(intModComplement F s M) : ℤ) := by
  classical
  obtain ⟨P₀, hpoly⟩ := charPolySubspace_eq_mod.{u} s M
  obtain ⟨P₁, hdim⟩ := exists_finrank_iInf_eq_real.{u} s M
  refine ⟨max P₀ P₁, fun F _ _ hch ↦ ?_⟩
  have hch₀ : ringChar F = 0 ∨ P₀ ≤ ringChar F := Or.inr (le_trans (le_max_left _ _) hch)
  have hch₁ : ringChar F = 0 ∨ P₁ ≤ ringChar F := Or.inr (le_trans (le_max_right _ _) hch)
  have hpropF : ∀ W ∈ intSubspaceArr F s M, W ≠ ⊤ := by
    intro W hW htop
    obtain ⟨i, hi, rfl⟩ := mem_intSubspaceArr_iff.mp hW
    have hlt : finrank ℝ (intMatrixSubspace ℝ (M i).2) < n := by
      have hne_top : intMatrixSubspace ℝ (M i).2 ≠ ⊤ :=
        mt intMatrixSubspace_eq_top_iff.mp (hne i hi)
      have hsub := Submodule.finrank_lt_finrank_of_lt (lt_top_iff_ne_top.mpr hne_top)
      rwa [finrank_top, Module.finrank_fin_fun] at hsub
    have hsing := hdim F hch₁ {i} (Finset.singleton_subset_iff.mpr hi)
    have hFi : (⨅ j ∈ ({i} : Finset ι), intMatrixSubspace F (M j).2) =
        intMatrixSubspace F (M i).2 := by simp
    have hRi : (⨅ j ∈ ({i} : Finset ι), intMatrixSubspace ℝ (M j).2) =
        intMatrixSubspace ℝ (M i).2 := by simp
    rw [hFi, hRi, htop, finrank_top, Module.finrank_fin_fun] at hsing
    omega
  rw [hpoly F hch₀, charPolySubspace_eval_eq_natCard_complement (intSubspaceArr F s M) hpropF]
  have heq : {v : Fin n → F // ∀ W ∈ intSubspaceArr F s M, v ∉ W} = ↥(intModComplement F s M) :=
    congrArg Subtype (funext fun v ↦ propext (mem_intModComplement_iff_arr (K := F) (s := s)
      (M := M)).symm)
  rw [heq]

/-- **Polynomial Determination via Large Primes**: if a polynomial `P : Polynomial ℤ` agrees with
`|intModComplement (ZMod p) s M|` for all sufficiently large primes `p`, then
`charPolySubspace (intSubspaceArr ℝ s M) = P`. -/
theorem charPolySubspace_eq_of_forall_prime_ge {ι : Type*} {n : ℕ}
    (s : Finset ι) (M : ι → Σ r : ℕ, Matrix (Fin r) (Fin n) ℤ)
    (hne : ∀ i ∈ s, (M i).2 ≠ 0) {P : Polynomial ℤ} {N₀ : ℕ}
    (hP : ∀ (p : ℕ) [Fact p.Prime], N₀ ≤ p →
      (Nat.card ↥(intModComplement (ZMod p) s M) : ℤ) = P.eval (p : ℤ)) :
    charPolySubspace (intSubspaceArr ℝ s M) = P := by
  obtain ⟨P₀, hP₀⟩ :=
    exists_charPolySubspace_eval_eq_natCard_modComplement_of_ringChar_ge.{0} s M hne
  let K₀ := max N₀ P₀
  let S : Set ℕ := {p : ℕ | p.Prime ∧ K₀ ≤ p}
  have hS_inf : S.Infinite := Set.infinite_of_not_bddAbove fun ⟨B, hB⟩ ↦ by
    obtain ⟨p, hp_ge, hp_prime⟩ := Nat.exists_infinite_primes (max K₀ (B + 1))
    have hp_le : p ≤ B := hB ⟨hp_prime, le_trans (le_max_left K₀ (B + 1)) hp_ge⟩
    have hB_lt : B + 1 ≤ p := le_trans (le_max_right K₀ (B + 1)) hp_ge
    omega
  refine Polynomial.eq_of_infinite_eval_eq (charPolySubspace (intSubspaceArr ℝ s M)) P
    ((hS_inf.image Nat.cast_injective.injOn).mono ?_)
  rintro _ ⟨p, ⟨hp_prime, hpM⟩, rfl⟩
  have _ : Fact p.Prime := ⟨hp_prime⟩
  have hch : P₀ ≤ ringChar (ZMod p) := by
    rw [ZMod.ringChar_zmod_n]; exact le_trans (le_max_right N₀ P₀) hpM
  have heval := hP₀ (ZMod p) hch
  rw [ZMod.card] at heval
  exact heval.trans (hP p (le_trans (le_max_left N₀ P₀) hpM))

end SubspaceFiniteFieldTheorem

/-! ### 4. Non-Vacuity and Characteristic-Threshold Sharpness Witnesses -/

section Witnesses

/-- Two codimension-`2` lines `span {e₀}` and `span {e₂}` in `Fin 3 → K` presented by integer
matrices `M₀ = [[0, 1, 0], [0, 0, 1]]` and `M₁ = [[1, 0, 0], [0, 1, 0]]`. -/
def twoSkewLinesMat : Fin 2 → Σ r : ℕ, Matrix (Fin r) (Fin 3) ℤ
  | 0 => ⟨2, Matrix.of fun r j ↦ if (r : ℕ) = 0 then (if (j : ℕ) = 1 then 1 else 0)
      else (if (j : ℕ) = 2 then 1 else 0)⟩
  | 1 => ⟨2, Matrix.of fun r j ↦ if (r : ℕ) = 0 then (if (j : ℕ) = 0 then 1 else 0)
      else (if (j : ℕ) = 1 then 1 else 0)⟩

private lemma twoSkewLinesMat_ne_zero :
    ∀ i ∈ (Finset.univ : Finset (Fin 2)), (twoSkewLinesMat i).2 ≠ 0 := by
  intro i _ h0
  fin_cases i
  · have h := congrFun (congrFun h0 ⟨0, by decide⟩) 1; simp [twoSkewLinesMat] at h
  · have h := congrFun (congrFun h0 ⟨0, by decide⟩) 0; simp [twoSkewLinesMat] at h

private lemma natCard_intModComplement_twoSkewLinesMat (F : Type*) [Field F] [Fintype F] :
    (Nat.card ↥(intModComplement F Finset.univ twoSkewLinesMat) : ℤ) =
      (Fintype.card F : ℤ) ^ 3 - 2 * (Fintype.card F : ℤ) + 1 := by
  classical
  have hiff : ∀ v : Fin 3 → F,
      v ∈ intModComplement F Finset.univ twoSkewLinesMat ↔
        ¬ (v 1 = 0 ∧ v 2 = 0) ∧ ¬ (v 0 = 0 ∧ v 1 = 0) := fun v ↦ by
    simp only [mem_intModComplement_iff, Finset.mem_univ, true_implies, Fin.forall_fin_two,
      mem_intMatrixSubspace_iff_forall, Fin.sum_univ_three, twoSkewLinesMat]
    simp [and_comm]
  let S : Finset (F × F × F) := Finset.univ.filter fun x : F × F × F ↦
    ¬ (x.2.1 = 0 ∧ x.2.2 = 0) ∧ ¬ (x.1 = 0 ∧ x.2.1 = 0)
  let e : ↥(intModComplement F Finset.univ twoSkewLinesMat) ≃ ↥S :=
    { toFun := fun v ↦ ⟨(v.val 0, v.val 1, v.val 2), Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, (hiff v.val).mp v.property⟩⟩
      invFun := fun y ↦
        ⟨![y.val.1, y.val.2.1, y.val.2.2],
          (hiff ![y.val.1, y.val.2.1, y.val.2.2]).mpr (Finset.mem_filter.mp y.property).2⟩
      left_inv := fun v ↦ Subtype.ext <| funext fun i ↦ by fin_cases i <;> rfl
      right_inv := fun _ ↦ rfl }
  let A : Finset (F × F × F) := Finset.univ.filter fun x ↦ x.2.1 = 0 ∧ x.2.2 = 0
  let B : Finset (F × F × F) := Finset.univ.filter fun x ↦ x.1 = 0 ∧ x.2.1 = 0
  have hS_eq : S = (Finset.univ \ (A ∪ B)) := by
    ext x; simp [S, A, B, not_or]
  have hA : A.card = Fintype.card F := by
    let eA : ↥A ≃ F :=
      { toFun := fun x ↦ x.val.1
        invFun := fun c ↦ ⟨(c, 0, 0), by simp [A]⟩
        left_inv := fun x ↦ Subtype.ext <| by
          rcases x with ⟨⟨c, b, d⟩, hx⟩; simp [A] at hx; simp [hx.1, hx.2]
        right_inv := fun _ ↦ rfl }
    rw [← Fintype.card_coe A, Fintype.card_congr eA]
  have hB : B.card = Fintype.card F := by
    let eB : ↥B ≃ F :=
      { toFun := fun x ↦ x.val.2.2
        invFun := fun c ↦ ⟨(0, 0, c), by simp [B]⟩
        left_inv := fun x ↦ Subtype.ext <| by
          rcases x with ⟨⟨a, b, c⟩, hx⟩; simp [B] at hx; simp [hx.1, hx.2]
        right_inv := fun _ ↦ rfl }
    rw [← Fintype.card_coe B, Fintype.card_congr eB]
  have hAB : (A ∩ B).card = 1 := by
    have hsing : A ∩ B = {(0, 0, 0)} := by
      ext ⟨a, b, c⟩; simp [A, B]; tauto
    rw [hsing, Finset.card_singleton]
  have hunion : (A ∪ B).card = 2 * Fintype.card F - 1 := by
    have hcard := Finset.card_union_add_card_inter A B
    rw [hA, hB, hAB] at hcard; omega
  have hsub : A ∪ B ⊆ Finset.univ := Finset.subset_univ _
  have hle : (A ∪ B).card ≤ (Finset.univ : Finset (F × F × F)).card :=
    Finset.card_le_card hsub
  have huniv_card : (Finset.univ : Finset (F × F × F)).card = Fintype.card F ^ 3 := by
    simp; ring
  have hScard : S.card = Fintype.card F ^ 3 - (A ∪ B).card := by
    rw [hS_eq, Finset.card_sdiff_of_subset hsub, huniv_card]
  have hnat : Nat.card ↥(intModComplement F Finset.univ twoSkewLinesMat) = S.card := by
    rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_coe]
  have hpos : 1 ≤ Fintype.card F := Fintype.card_pos
  have hle_pow : 2 * Fintype.card F - 1 ≤ Fintype.card F ^ 3 := by
    rw [← hunion, ← huniv_card]; exact hle
  rw [hnat, hScard, hunion]
  zify [hle_pow, show 1 ≤ 2 * Fintype.card F by omega]
  ring

/-- Non-vacuity witness: `intSubspaceArr ℝ Finset.univ twoSkewLinesMat` has characteristic
polynomial `X^3 - 2 * X + 1`, matching
`|intModComplement (ZMod 3) Finset.univ twoSkewLinesMat| = 22`. -/
theorem charPolySubspace_twoSkewLinesIntSubspaceArr :
    let _ : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
    charPolySubspace (intSubspaceArr ℝ Finset.univ twoSkewLinesMat) =
        Polynomial.X ^ 3 - 2 * Polynomial.X + 1 ∧
      Nat.card ↥(intModComplement (ZMod 3) Finset.univ twoSkewLinesMat) = 22 := by
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  have hpoly : charPolySubspace (intSubspaceArr ℝ Finset.univ twoSkewLinesMat) =
      Polynomial.X ^ 3 - 2 * Polynomial.X + 1 := by
    refine charPolySubspace_eq_of_forall_prime_ge Finset.univ twoSkewLinesMat
      twoSkewLinesMat_ne_zero (N₀ := 2) fun p _ _ ↦ ?_
    rw [natCard_intModComplement_twoSkewLinesMat (ZMod p), ZMod.card]
    simp only [Polynomial.eval_add, Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X,
      Polynomial.eval_mul, Polynomial.eval_ofNat, Polynomial.eval_one]
  have hmod : Nat.card ↥(intModComplement (ZMod 3) Finset.univ twoSkewLinesMat) = 22 := by
    have hZ := natCard_intModComplement_twoSkewLinesMat (ZMod 3)
    rw [ZMod.card] at hZ
    norm_num at hZ
    exact_mod_cast hZ
  dsimp only
  exact ⟨hpoly, hmod⟩

/-- Two lines `x₀ = 0` and `x₀ - 2 x₁ = 0` in `ℝ²` witnessing sharpness of the `ringChar F ≥ P₀`
hypothesis: `charPolySubspace = (X - 1)^2`, whereas over every finite field `F` of characteristic
`2`, the two lines collapse to `{x₀ = 0}` with complement size `|F|^2 - |F| ≠ (|F| - 1)^2`. -/
def twoIntersectingLinesMat : Fin 2 → Σ r : ℕ, Matrix (Fin r) (Fin 2) ℤ
  | 0 => ⟨1, Matrix.of fun _ j ↦ if (j : ℕ) = 0 then 1 else 0⟩
  | 1 => ⟨1, Matrix.of fun _ j ↦ if (j : ℕ) = 0 then 1 else -2⟩

private lemma twoIntersectingLinesMat_ne_zero :
    ∀ i ∈ (Finset.univ : Finset (Fin 2)), (twoIntersectingLinesMat i).2 ≠ 0 := by
  intro i _ h0
  fin_cases i
  · have h := congrFun (congrFun h0 ⟨0, by decide⟩) 0; simp [twoIntersectingLinesMat] at h
  · have h := congrFun (congrFun h0 ⟨0, by decide⟩) 0; simp [twoIntersectingLinesMat] at h

/-- Characteristic polynomial of `twoIntersectingLinesMat` over `ℝ` is `(X - 1)^2`. -/
theorem charPolySubspace_twoIntersectingLinesMat :
    charPolySubspace (intSubspaceArr ℝ Finset.univ twoIntersectingLinesMat) =
      (Polynomial.X - 1) ^ 2 := by
  classical
  have hlines : ∀ p : ℕ, [Fact p.Prime] → 3 ≤ p →
      (Nat.card ↥(intModComplement (ZMod p) Finset.univ twoIntersectingLinesMat) : ℤ) =
        ((Polynomial.X - 1) ^ 2 : Polynomial ℤ).eval (p : ℤ) := by
    intro p _ hp3
    have h2 : (2 : ZMod p) ≠ 0 := by
      intro h0
      have hdvd : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp h0
      have hle : p ≤ 2 := Nat.le_of_dvd (by decide) hdvd
      omega
    have hiff : ∀ v : Fin 2 → ZMod p,
        v ∈ intModComplement (ZMod p) Finset.univ twoIntersectingLinesMat ↔
          v 0 ≠ 0 ∧ v 0 ≠ 2 * v 1 := fun v ↦ by
      simp only [mem_intModComplement_iff, Finset.mem_univ, true_implies, Fin.forall_fin_two,
        mem_intMatrixSubspace_iff_forall, Fin.forall_fin_one, Fin.sum_univ_two,
        twoIntersectingLinesMat]
      simp only [Matrix.of_apply, Fin.val_zero, Fin.val_one, ↓reduceIte,
        one_ne_zero, Int.cast_one, one_mul, Int.cast_zero, zero_mul, add_zero]
      refine and_congr Iff.rfl ⟨fun h1 heq ↦ h1 ?_, fun h1 heq ↦ h1 ?_⟩
      · rw [heq]; simp only [Int.cast_neg, Int.cast_ofNat]; ring
      · exact eq_of_sub_eq_zero (by rw [← heq]; simp only [Int.cast_neg, Int.cast_ofNat]; ring)
    let S : Finset (ZMod p × ZMod p) :=
      Finset.univ.filter fun x : ZMod p × ZMod p ↦ x.1 ≠ 0 ∧ x.1 ≠ 2 * x.2
    let e : ↥(intModComplement (ZMod p) Finset.univ twoIntersectingLinesMat) ≃ ↥S :=
      { toFun := fun v ↦ ⟨(v.val 0, v.val 1), Finset.mem_filter.mpr
          ⟨Finset.mem_univ _, (hiff v.val).mp v.property⟩⟩
        invFun := fun y ↦ ⟨![y.val.1, y.val.2], (hiff ![y.val.1, y.val.2]).mpr
          (Finset.mem_filter.mp y.property).2⟩
        left_inv := fun v ↦ Subtype.ext <| funext fun i ↦ by fin_cases i <;> rfl
        right_inv := fun _ ↦ rfl }
    have hScard : S.card =
        ∑ y : ZMod p, ((Finset.univ.erase (0 : ZMod p)).erase (2 * y)).card := by
      have hfib : S = (Finset.univ.sigma fun y : ZMod p ↦
          (Finset.univ.erase (0 : ZMod p)).erase (2 * y)).map
          ⟨fun q ↦ (q.2, q.1), fun ⟨a₁, b₁⟩ ⟨a₂, b₂⟩ h ↦ by cases h; rfl⟩ := by
        ext ⟨x, y⟩
        simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map,
          Finset.mem_sigma, Finset.mem_erase]
        exact ⟨fun ⟨hx0, hxy⟩ ↦ ⟨⟨y, x⟩, by simp [hx0, hxy], rfl⟩,
          fun ⟨⟨y', x'⟩, ⟨hxy, hx0, _⟩, h⟩ ↦ by cases h; exact ⟨hx0, hxy⟩⟩
      rw [hfib, Finset.card_map, Finset.card_sigma]
    have hrow : ∀ y : ZMod p, ((Finset.univ.erase (0 : ZMod p)).erase (2 * y)).card =
        if y = 0 then p - 1 else p - 2 := fun y ↦ by
      by_cases hy : y = 0
      · subst hy
        have h20 : (2 : ZMod p) * 0 = 0 := mul_zero _
        simp only [↓reduceIte, h20, Finset.erase_idem,
          Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, ZMod.card]
      · have hne0 : (2 : ZMod p) * y ≠ 0 := mul_ne_zero h2 hy
        simp only [hy, ↓reduceIte,
          Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hne0, Finset.mem_univ _⟩),
          Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, ZMod.card]
        omega
    have hsum : S.card = (p - 1) ^ 2 := by
      rw [hScard]
      simp_rw [hrow]
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (0 : ZMod p))]
      have herase : ∀ y ∈ Finset.univ.erase (0 : ZMod p),
          (if y = (0 : ZMod p) then p - 1 else p - 2) = p - 2 := fun y hy ↦ by
        simp [(Finset.mem_erase.mp hy).1]
      rw [Finset.sum_congr rfl herase, Finset.sum_const,
        Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, ZMod.card, smul_eq_mul]
      simp only [↓reduceIte]
      zify [show 1 ≤ p by omega, show 2 ≤ p by omega]
      ring
    rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_coe, hsum]
    simp only [Polynomial.eval_pow, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_one]
    have h1p : 1 ≤ p := by omega
    zify [h1p]
  exact charPolySubspace_eq_of_forall_prime_ge Finset.univ twoIntersectingLinesMat
    twoIntersectingLinesMat_ne_zero hlines

/-- Over any finite field `F` of characteristic `2`, `twoIntersectingLinesMat` collapses to
`{x₀ = 0}` with complement cardinality `|F|^2 - |F| ≠ (|F| - 1)^2`. -/
theorem not_exists_card_threshold_charPolySubspace_eval :
    ¬ ∃ Q₀ : ℕ, ∀ (F : Type) [Field F] [Fintype F], Q₀ ≤ Fintype.card F →
      (charPolySubspace (intSubspaceArr ℝ Finset.univ twoIntersectingLinesMat)).eval
          (Fintype.card F : ℤ) =
        (Nat.card ↥(intModComplement F Finset.univ twoIntersectingLinesMat) : ℤ) := by
  classical
  rintro ⟨Q₀, hQ₀⟩
  have _ : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let F := GaloisField 2 (Q₀ + 1)
  let _ : Fintype F := Fintype.ofFinite F
  have hcard : Fintype.card F = 2 ^ (Q₀ + 1) := by
    rw [← Nat.card_eq_fintype_card]; exact GaloisField.card 2 (Q₀ + 1) (Nat.succ_ne_zero Q₀)
  have hge : Q₀ ≤ Fintype.card F := by
    rw [hcard]; exact le_of_lt (lt_trans (Nat.lt_succ_self Q₀) (Nat.lt_two_pow_self))
  have heq := hQ₀ F hge
  rw [charPolySubspace_twoIntersectingLinesMat] at heq
  have h2Z : (2 : ZMod 2) = 0 := rfl
  have h2F : (2 : F) = 0 := by
    rw [← Nat.cast_two (R := F), ← map_natCast (algebraMap (ZMod 2) F) 2, Nat.cast_two, h2Z,
      map_zero]
  have hiff : ∀ v : Fin 2 → F,
      v ∈ intModComplement F Finset.univ twoIntersectingLinesMat ↔ v 0 ≠ 0 := fun v ↦ by
    simp only [mem_intModComplement_iff, Finset.mem_univ, true_implies, Fin.forall_fin_two,
      mem_intMatrixSubspace_iff_forall, Fin.forall_fin_one, Fin.sum_univ_two,
      twoIntersectingLinesMat]
    simp [h2F]
  let S : Finset (F × F) := Finset.univ.filter fun x : F × F ↦ x.1 ≠ 0
  let e : ↥(intModComplement F Finset.univ twoIntersectingLinesMat) ≃ ↥S :=
    { toFun := fun v ↦ ⟨(v.val 0, v.val 1), Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, (hiff v.val).mp v.property⟩⟩
      invFun := fun y ↦ ⟨![y.val.1, y.val.2], (hiff ![y.val.1, y.val.2]).mpr
        (Finset.mem_filter.mp y.property).2⟩
      left_inv := fun v ↦ Subtype.ext <| funext fun i ↦ by fin_cases i <;> rfl
      right_inv := fun _ ↦ rfl }
  have hScard : S.card = (Fintype.card F - 1) * Fintype.card F := by
    have hfib : S = ((Finset.univ.erase (0 : F)) ×ˢ (Finset.univ : Finset F)) := by
      ext ⟨x, y⟩; simp [S]
    rw [hfib, Finset.card_product, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ]
  have hnat : Nat.card ↥(intModComplement F Finset.univ twoIntersectingLinesMat) =
      (Fintype.card F - 1) * Fintype.card F := by
    rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_coe, hScard]
  rw [hnat, Polynomial.eval_pow, Polynomial.eval_sub, Polynomial.eval_X,
    Polynomial.eval_one] at heq
  have h1lt : 1 < Fintype.card F := by rw [hcard]; exact one_lt_pow₀ (by decide) (by omega)
  have h1le : 1 ≤ Fintype.card F := h1lt.le
  rw [Nat.cast_mul, Nat.cast_sub h1le, Nat.cast_one] at heq
  nlinarith

end Witnesses

end HyperplaneArrangement
