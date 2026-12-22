module

public import PaperLib.LinearAlgebra.Charpoly.PrincipalMinor
public import Mathlib.Analysis.InnerProductSpace.Projection.Basic
public import Mathlib.Analysis.Matrix.Hermitian
public import Mathlib.Analysis.Real.Sqrt
public import TauCeti.LinearAlgebra.ExteriorPower.Plucker

import PaperLib.LinearAlgebra.Matrix.Adjugate
import Mathlib.LinearAlgebra.Matrix.SchurComplement

/-!
# Principal Minors of Orthogonal Projections, Cauchy–Binet Expansion, and Complement Duality

This module develops the principal-minor theory of projection matrices `B * Q` (with `Q * B = 1`)
and Hermitian orthogonal projections `Qᴴ * Q` (with `Q * Qᴴ = 1`), together with the canonical
matrix representation `Submodule.starProjectionMatrix` of orthogonal projections on
`EuclideanSpace 𝕜 ι` and complement principal-minor duality for `1 - A`:

1. **Cauchy–Binet principal minor expansion for projections**: over any commutative ring `R`, if
   `Q : Matrix κ ι R` and `B : Matrix ι κ R` satisfy `Q * B = 1`, then for every subset
   `S : Finset ι`, `(B * Q).principalMinor S` equals the sum over order embeddings `e : κ ↪o ι`
   whose image contains `S` of `(Q.submatrix id e).det * (B.submatrix e id).det`, proved via the
   Weinstein–Aronszajn identity and Cauchy–Binet over `Polynomial R`. Over `[RCLike 𝕜]` with
   `Q * Qᴴ = 1`, this expresses every principal minor of `Qᴴ * Q` as a sum of squared absolute
   values of maximal Plücker minors, giving the equivalence between matching absolute Plücker
   coordinates and matching projection principal minors.
2. **Complement principal-minor duality**: over any commutative ring `R`, `(1 - A).principalMinor S`
   expands as `∑ T ∈ S.powerset, (-1) ^ T.card * A.principalMinor T`, so two matrices share all
   principal minors if and only if their complements `1 - A₁` and `1 - A₂` share all principal
   minors.
3. **Euclidean subspace bridge**: `Submodule.starProjectionMatrix W` represents `W.starProjection`
   in the standard orthonormal basis of `EuclideanSpace 𝕜 ι`, is Hermitian and idempotent, satisfies
   `Wᗮ.starProjectionMatrix = 1 - W.starProjectionMatrix`, factors as `Qᴴ * Q` from any orthonormal
   basis of `W`, and transfers complement principal-minor duality to orthogonal complements.

## Main declarations

* `Matrix.principalMinor_mul_eq_sum_orderEmb`
* `Matrix.isIdempotentElem_conjTranspose_mul_of_mul_conjTranspose_eq_one`,
  `Matrix.principalMinor_conjTranspose_mul_eq_sum_orderEmb`,
  `Matrix.re_principalMinor_conjTranspose_mul_eq_sum_orderEmb`,
  `Matrix.principalMinor_conjTranspose_mul_eq_sum_powersetCard`,
  `Matrix.principalMinor_conjTranspose_mul_image_orderEmb`,
  `Matrix.principalMinor_conjTranspose_mul_eq_zero_of_card_lt`,
  `Matrix.forall_norm_det_submatrix_eq_iff_forall_principalMinor_eq`,
  `Matrix.forall_norm_plucker_eq_iff_forall_principalMinor_eq`
* `Matrix.principalMinor_one_sub`, `Matrix.forall_principalMinor_one_sub_eq_iff`
* `Submodule.starProjectionMatrix`, `Submodule.starProjectionMatrix_def`,
  `Submodule.toEuclideanLin_starProjectionMatrix`, `Submodule.starProjectionMatrix_mulVec`,
  `Submodule.isHermitian_starProjectionMatrix`, `Submodule.isIdempotentElem_starProjectionMatrix`,
  `Submodule.starProjectionMatrix_orthogonal`,
  `Submodule.mem_range_mulVecLin_starProjectionMatrix_iff`,
  `Submodule.starProjectionMatrix_eq_conjTranspose_mul_of_orthonormalBasis`,
  `Submodule.forall_principalMinor_starProjectionMatrix_orthogonal_eq_iff`
* `Matrix.principalMinor_conjTranspose_mul_fin_three_witness`,
  `Matrix.principalMinor_one_sub_fin_two_int_witness`

## References

* Yiyin Zhang, Florian Pein, Idris A. Eckley, *Detection of collective and point anomalies in
  the presence of trend and seasonality*, arXiv:2508.21128 (2026) (source licensed under CC BY
  4.0).
-/

@[expose] public section

open Polynomial
open scoped Matrix InnerProductSpace

namespace Matrix

/-! ### Cauchy–Binet principal minor expansion for projections -/

section ProjectionCauchyBinet

private lemma coeff_prod_C_add_X_mul_C {α R : Type*} [CommRing R]
    (s : Finset α) (a b : α → R) :
    (∏ i ∈ s, (C (b i) + X * C (a i))).coeff s.card = ∏ i ∈ s, a i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert x s hx ih =>
    rw [Finset.prod_insert hx, Finset.card_insert_of_notMem hx, Finset.prod_insert hx]
    set P : R[X] := ∏ i ∈ s, (C (b i) + X * C (a i))
    have hdeg : P.natDegree ≤ s.card := by
      refine (Polynomial.natDegree_prod_le s _).trans ?_
      calc
        ∑ i ∈ s, (C (b i) + X * C (a i)).natDegree ≤ ∑ _i ∈ s, 1 := by
          refine Finset.sum_le_sum fun i _ ↦ ?_
          refine (Polynomial.natDegree_add_le _ _).trans (max_le (by simp) ?_)
          exact Polynomial.natDegree_mul_le.trans (by
            simpa using Polynomial.natDegree_X_le (R := R))
        _ = s.card := by simp
    have hzero : P.coeff (s.card + 1) = 0 :=
      Polynomial.coeff_eq_zero_of_natDegree_lt (Nat.lt_succ_of_le hdeg)
    rw [add_mul, Polynomial.coeff_add, Polynomial.coeff_C_mul, hzero, mul_zero, zero_add,
      mul_assoc, Polynomial.coeff_X_mul, Polynomial.coeff_C_mul, ih]

private lemma det_add_X_smul_coeff_card {ι R : Type*} [Fintype ι] [DecidableEq ι] [CommRing R]
    (A B : Matrix ι ι R) :
    ((B.map C + (X : R[X]) • A.map C).det).coeff (Fintype.card ι) = A.det := by
  rw [Matrix.det_apply, Matrix.det_apply]
  change Polynomial.lcoeff R (Fintype.card ι) _ = _
  rw [map_sum]
  refine Finset.sum_congr rfl fun σ _ ↦ ?_
  rw [Polynomial.lcoeff_apply, Units.smul_def, Units.smul_def, zsmul_eq_mul, zsmul_eq_mul,
    ← Polynomial.C_eq_intCast, Polynomial.coeff_C_mul]
  congr 1
  have hprod :
      (∏ i : ι, (B.map C + (X : R[X]) • A.map C) (σ i) i) =
        ∏ i ∈ (Finset.univ : Finset ι), (C (B (σ i) i) + X * C (A (σ i) i)) := by
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    simp [Matrix.add_apply, Matrix.smul_apply, Matrix.map_apply, smul_eq_mul]
  rw [hprod, ← Finset.card_univ, coeff_prod_C_add_X_mul_C]

/-- **Cauchy–Binet principal minor expansion for projections.** Over any commutative ring `R`, if
`Q : Matrix κ ι R` and `B : Matrix ι κ R` satisfy `Q * B = 1`, then for every subset `S : Finset ι`,
the principal minor `(B * Q).principalMinor S` equals the sum over all order embeddings `e : κ ↪o ι`
whose image contains `S` of `(Q.submatrix id e).det * (B.submatrix e id).det`. When
`Fintype.card κ < S.card`, no such order embedding exists and the sum is `0`. -/
theorem principalMinor_mul_eq_sum_orderEmb {κ ι R : Type*} [Fintype κ] [LinearOrder κ]
    [Fintype ι] [LinearOrder ι] [CommRing R]
    {Q : Matrix κ ι R} {B : Matrix ι κ R} (hQB : Q * B = 1) (S : Finset ι) :
    (B * Q).principalMinor S =
      ∑ e ∈ Finset.filter (fun e : κ ↪o ι ↦ S ⊆ Finset.univ.image (e : κ → ι)) Finset.univ,
        (Q.submatrix id e).det * (B.submatrix e id).det := by
  let D : Matrix ι ι R[X] := diagonal fun i ↦ if i ∈ S then X else 1
  let M : Matrix κ κ R[X] := Q.map C * D * B.map C
  have hM_left :
      M.det = ∑ e : κ ↪o ι,
        X ^ (Finset.univ.filter (fun j : κ ↦ e j ∈ S)).card *
          C ((Q.submatrix id e).det * (B.submatrix e id).det) := by
    rw [Matrix.det_mul_eq_sum_orderEmb (Q.map C * D) (B.map C)]
    refine Finset.sum_congr rfl fun e _ ↦ ?_
    have hsub1 : (Q.map C * D).submatrix id e =
        Matrix.of fun r c : κ ↦ (if e c ∈ S then (X : R[X]) else 1) * C (Q r (e c)) := by
      ext r c
      rw [Matrix.submatrix_apply, id_eq, Matrix.mul_diagonal, Matrix.of_apply, Matrix.map_apply,
        mul_comm]
    have hdet1 : ((Q.map C * D).submatrix id e).det =
        (∏ c : κ, if e c ∈ S then (X : R[X]) else 1) * C ((Q.submatrix id e).det) := by
      have hscale :
          (Matrix.of fun r c : κ ↦ (if e c ∈ S then (X : R[X]) else 1) * C (Q r (e c))) =
            Matrix.of fun r c : κ ↦
              (if e c ∈ S then (X : R[X]) else 1) * ((Q.submatrix id e).map C) r c := rfl
      rw [hsub1, hscale, Matrix.det_mul_row]
      congr 1
      rw [← RingHom.mapMatrix_apply, ← RingHom.map_det]
    have hprodX : (∏ c : κ, if e c ∈ S then (X : R[X]) else 1) =
        X ^ (Finset.univ.filter (fun j : κ ↦ e j ∈ S)).card := by
      rw [Finset.prod_ite, Finset.prod_const, Finset.prod_const_one, mul_one]
    have hsub2 : (B.map C).submatrix e id = (B.submatrix e id).map C := rfl
    have hdet2 : ((B.map C).submatrix e id).det = C ((B.submatrix e id).det) := by
      rw [hsub2, ← RingHom.mapMatrix_apply, ← RingHom.map_det]
    rw [hdet1, hprodX, hdet2, mul_assoc, ← map_mul]
  let Qs : Matrix κ S R := Q.submatrix id Subtype.val
  let Bs : Matrix S κ R := B.submatrix Subtype.val id
  have hM_eq : M = 1 + ((X - 1 : R[X]) • Qs.map C) * Bs.map C := by
    apply Matrix.ext
    intro r c
    have hQB_rc : ∑ i : ι, Q r i * B i c = (1 : Matrix κ κ R) r c := by
      simpa [Matrix.mul_apply] using congr_fun (congr_fun hQB r) c
    have hsplit :
        (∑ i : ι, (C (Q r i) * (if i ∈ S then (X : R[X]) else 1)) * C (B i c)) =
          C (∑ i : ι, Q r i * B i c) +
            (X - 1) * ∑ i : S, C (Q r i.val) * C (B i.val c) := by
      rw [map_sum, Finset.mul_sum]
      have hSsum :
          (∑ i : S, (X - 1 : R[X]) * (C (Q r i.val) * C (B i.val c))) =
            ∑ i : ι, if i ∈ S then (X - 1 : R[X]) * (C (Q r i) * C (B i c)) else 0 := by
        calc
          (∑ i : S, (X - 1 : R[X]) * (C (Q r i.val) * C (B i.val c))) =
              ∑ i ∈ S, (X - 1 : R[X]) * (C (Q r i) * C (B i c)) :=
            Finset.sum_coe_sort S (fun i ↦ (X - 1 : R[X]) * (C (Q r i) * C (B i c)))
          _ = ∑ i ∈ S, if i ∈ S then (X - 1 : R[X]) * (C (Q r i) * C (B i c)) else 0 := by
            refine Finset.sum_congr rfl fun i hi ↦ by simp [hi]
          _ = ∑ i : ι, if i ∈ S then (X - 1 : R[X]) * (C (Q r i) * C (B i c)) else 0 :=
            Finset.sum_subset (Finset.subset_univ S) fun x _ hx ↦ by simp [hx]
      rw [hSsum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [map_mul]
      by_cases hi : i ∈ S
      · simp only [hi, ↓reduceIte]; ring
      · simp only [hi, ↓reduceIte]; ring
    have hlhs : M r c = ∑ i : ι, (C (Q r i) * (if i ∈ S then (X : R[X]) else 1)) * C (B i c) := by
      change ((Q.map C * D) * B.map C) r c = _
      rw [Matrix.mul_apply]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Matrix.mul_diagonal]
      rfl
    have hrhs :
        ((1 : Matrix κ κ R[X]) + ((X - 1 : R[X]) • Qs.map C) * Bs.map C) r c =
          C ((1 : Matrix κ κ R) r c) + (X - 1 : R[X]) * ∑ i : S, C (Q r i.val) * C (B i.val c) := by
      rw [Matrix.add_apply, Matrix.smul_mul, Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply]
      congr 1
      · by_cases hrc : r = c
        · subst hrc; simp [Matrix.one_apply_eq]
        · simp [Matrix.one_apply_ne hrc]
    rw [hlhs, hrhs, ← hQB_rc, hsplit]
  have hM_right : M.det = ((1 - (B * Q).submatrix (Subtype.val : S → ι) Subtype.val).map C +
      (X : R[X]) • ((B * Q).submatrix (Subtype.val : S → ι) Subtype.val).map C).det := by
    rw [hM_eq, Matrix.det_one_add_mul_comm]
    congr 1
    apply Matrix.ext
    intro i j
    have hBsQs : (Bs * Qs) i j = (B * Q) i.val j.val := rfl
    have hmul : (Bs.map C * ((X - 1 : R[X]) • Qs.map C)) i j =
        (X - 1) * C ((B * Q) i.val j.val) := by
      rw [Matrix.mul_smul, Matrix.smul_apply, smul_eq_mul, ← Matrix.map_mul, Matrix.map_apply,
        hBsQs]
    rw [Matrix.add_apply, hmul, Matrix.add_apply, Matrix.smul_apply, Matrix.map_apply,
      Matrix.map_apply, Matrix.sub_apply, smul_eq_mul, map_sub]
    by_cases hij : i = j
    · subst hij
      simp only [Matrix.one_apply_eq, map_one, Matrix.submatrix_apply]
      ring
    · simp only [Matrix.one_apply_ne hij, map_zero, Matrix.submatrix_apply]
      ring
  have hcoeff_right : M.det.coeff S.card = (B * Q).principalMinor S := by
    rw [hM_right, ← Fintype.card_coe S, det_add_X_smul_coeff_card, principalMinor_def]
  rw [← hcoeff_right, hM_left, Finset.sum_filter]
  change Polynomial.lcoeff R S.card _ = _
  rw [map_sum]
  refine Finset.sum_congr rfl fun e _ ↦ ?_
  rw [Polynomial.lcoeff_apply, Polynomial.coeff_mul_C, Polynomial.coeff_X_pow]
  have hcard_eq : (Finset.univ.filter (fun j : κ ↦ e j ∈ S)).card = S.card ↔
      S ⊆ Finset.univ.image (e : κ → ι) := by
    have himg : (Finset.univ.filter (fun j : κ ↦ e j ∈ S)).image (e : κ → ι) =
        S ∩ Finset.univ.image (e : κ → ι) := by
      ext x
      simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_inter]
      exact ⟨fun ⟨j, hj, hje⟩ ↦ ⟨hje ▸ hj, j, hje⟩,
        fun ⟨hxS, j, hje⟩ ↦ ⟨j, hje.symm ▸ hxS, hje⟩⟩
    have hcard_inter : (Finset.univ.filter (fun j : κ ↦ e j ∈ S)).card =
        (S ∩ Finset.univ.image (e : κ → ι)).card := by
      rw [← himg, Finset.card_image_of_injective _ e.injective]
    rw [hcard_inter]
    constructor
    · intro h
      have hsub : S ∩ Finset.univ.image (e : κ → ι) = S :=
        Finset.eq_of_subset_of_card_le Finset.inter_subset_left h.ge
      exact hsub ▸ Finset.inter_subset_right
    · intro h
      rw [Finset.inter_eq_left.mpr h]
  by_cases hS : S ⊆ Finset.univ.image (e : κ → ι)
  · simp [hS, hcard_eq.mpr hS]
  · have hne : S.card ≠ (Finset.univ.filter (fun j : κ ↦ e j ∈ S)).card :=
      fun heq ↦ hS (hcard_eq.mp heq.symm)
    simp [hS, hne]

end ProjectionCauchyBinet

/-! ### Hermitian orthogonal projection matrices and Plücker coordinates -/

section OrthogonalProjection

variable {κ ι 𝕜 : Type*} [RCLike 𝕜]

/-- If `Q * Qᴴ = 1`, then `Qᴴ * Q` is idempotent. -/
theorem isIdempotentElem_conjTranspose_mul_of_mul_conjTranspose_eq_one
    [Fintype κ] [Fintype ι] [DecidableEq κ] {Q : Matrix κ ι 𝕜} (hQ : Q * Qᴴ = 1) :
    IsIdempotentElem (Qᴴ * Q) := by
  change (Qᴴ * Q) * (Qᴴ * Q) = Qᴴ * Q
  rw [Matrix.mul_assoc, ← Matrix.mul_assoc Q, hQ, Matrix.one_mul]

/-- **Cauchy–Binet principal minor expansion for orthogonal projection matrices.** If
`Q : Matrix κ ι 𝕜` has orthonormal rows (`Q * Qᴴ = 1`), then every principal minor of the
orthogonal projection matrix `Qᴴ * Q` equals the sum of squared norms of the maximal minors of `Q`
whose column index sets contain `S`. -/
theorem principalMinor_conjTranspose_mul_eq_sum_orderEmb [Fintype κ] [LinearOrder κ]
    [Fintype ι] [LinearOrder ι] {Q : Matrix κ ι 𝕜} (hQ : Q * Qᴴ = 1) (S : Finset ι) :
    (Qᴴ * Q).principalMinor S =
      ∑ e ∈ Finset.filter (fun e : κ ↪o ι ↦ S ⊆ Finset.univ.image (e : κ → ι)) Finset.univ,
        ((‖(Q.submatrix id e).det‖ ^ 2 : ℝ) : 𝕜) := by
  rw [principalMinor_mul_eq_sum_orderEmb hQ S]
  refine Finset.sum_congr rfl fun e _ ↦ ?_
  have hsub : Qᴴ.submatrix e id = (Q.submatrix id e)ᴴ := by
    ext i j; rfl
  rw [hsub, Matrix.det_conjTranspose, RCLike.star_def, RCLike.mul_conj, RCLike.ofReal_pow]

/-- Real-part form of `Matrix.principalMinor_conjTranspose_mul_eq_sum_orderEmb`. -/
theorem re_principalMinor_conjTranspose_mul_eq_sum_orderEmb [Fintype κ] [LinearOrder κ]
    [Fintype ι] [LinearOrder ι] {Q : Matrix κ ι 𝕜} (hQ : Q * Qᴴ = 1) (S : Finset ι) :
    RCLike.re ((Qᴴ * Q).principalMinor S) =
      ∑ e ∈ Finset.filter (fun e : κ ↪o ι ↦ S ⊆ Finset.univ.image (e : κ → ι)) Finset.univ,
        ‖(Q.submatrix id e).det‖ ^ 2 := by
  rw [principalMinor_conjTranspose_mul_eq_sum_orderEmb hQ S, map_sum]
  refine Finset.sum_congr rfl fun e _ ↦ ?_
  exact RCLike.ofReal_re _

/-- **Plücker-coordinate form of the orthogonal projection principal minor expansion.** For
`Q : Matrix (Fin k) ι 𝕜` with orthonormal rows (`Q * Qᴴ = 1`), every principal minor
`(Qᴴ * Q).principalMinor S` equals the sum of `‖TauCeti.plucker Q.row B‖ ^ 2` over all `k`-element
subsets `B : Set.powersetCard ι k` containing `S`. -/
theorem principalMinor_conjTranspose_mul_eq_sum_powersetCard {k : ℕ}
    [Fintype ι] [LinearOrder ι] {Q : Matrix (Fin k) ι 𝕜} (hQ : Q * Qᴴ = 1) (S : Finset ι) :
    (Qᴴ * Q).principalMinor S =
      ∑ B ∈ Finset.filter (fun B : Set.powersetCard ι k ↦ S ⊆ B.val) Finset.univ,
        ((‖TauCeti.plucker Q.row B‖ ^ 2 : ℝ) : 𝕜) := by
  rw [principalMinor_conjTranspose_mul_eq_sum_orderEmb hQ S]
  let equiv : (Fin k ↪o ι) ≃ Set.powersetCard ι k := Set.powersetCard.ofFinEmbEquiv
  refine Finset.sum_bij (fun e _ ↦ equiv e)
    (fun e he ↦ ?_)
    (fun _ _ _ _ h ↦ equiv.injective h)
    (fun B hB ↦ ⟨equiv.symm B, ?_, equiv.apply_symm_apply B⟩)
    (fun e _ ↦ ?_)
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at he ⊢
    simpa [equiv, Set.powersetCard.ofFinEmbEquiv, Finset.map_eq_image] using he
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hB ⊢
    have hset : Finset.univ.image (equiv.symm B : Fin k → ι) = B.val := by
      have hmap := congrArg Subtype.val (equiv.apply_symm_apply B)
      simpa [equiv, Set.powersetCard.ofFinEmbEquiv, Finset.map_eq_image] using hmap
    rwa [hset]
  · have hpl : TauCeti.plucker Q.row (equiv e) = (Q.submatrix id e).det := by
      rw [TauCeti.plucker_apply]
      congr 1
      ext i j
      have hsymm : Set.powersetCard.ofFinEmbEquiv.symm (equiv e) = e := equiv.symm_apply_apply e
      simp [hsymm]
    rw [hpl]

/-- At maximal order `S = Finset.univ.image e`, the principal minor of `Qᴴ * Q` collapses to the
single squared maximal minor `‖(Q.submatrix id e).det‖ ^ 2`. -/
theorem principalMinor_conjTranspose_mul_image_orderEmb [Fintype κ] [LinearOrder κ]
    [Fintype ι] [LinearOrder ι] {Q : Matrix κ ι 𝕜} (hQ : Q * Qᴴ = 1) (e : κ ↪o ι) :
    (Qᴴ * Q).principalMinor (Finset.univ.image (e : κ → ι)) =
      ((‖(Q.submatrix id e).det‖ ^ 2 : ℝ) : 𝕜) := by
  rw [principalMinor_conjTranspose_mul_eq_sum_orderEmb hQ]
  have hfilt :
      (Finset.univ.filter fun f : κ ↪o ι ↦
          Finset.univ.image (e : κ → ι) ⊆ Finset.univ.image (f : κ → ι)) = {e} := by
    ext f
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    constructor
    · intro hsub
      have hcard : (Finset.univ.image (e : κ → ι)).card = (Finset.univ.image (f : κ → ι)).card := by
        rw [Finset.card_image_of_injective _ e.injective,
          Finset.card_image_of_injective _ f.injective]
      have heq : Finset.univ.image (e : κ → ι) = Finset.univ.image (f : κ → ι) :=
        Finset.eq_of_subset_of_card_le hsub hcard.ge
      ext i
      have hcount : ∀ x : κ,
          (Finset.univ.filter (fun y : κ ↦ e y < e x)).card =
            (Finset.univ.filter (fun y : κ ↦ f y < f x)).card := by
        intro x
        have h1 : Finset.univ.filter (fun y : κ ↦ e y < e x) =
            Finset.univ.filter (fun y : κ ↦ y < x) := by
          ext y; simp [e.lt_iff_lt]
        have h2 : Finset.univ.filter (fun y : κ ↦ f y < f x) =
            Finset.univ.filter (fun y : κ ↦ y < x) := by
          ext y; simp [f.lt_iff_lt]
        rw [h1, h2]
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have hsublt : (Finset.univ.image (f : κ → ι)).filter (· < f i) ⊂
            (Finset.univ.image (e : κ → ι)).filter (· < e i) := by
          rw [heq]
          refine Finset.ssubset_iff_subset_ne.mpr ⟨?_, ?_⟩
          · intro x hx
            simp only [Finset.mem_filter] at hx ⊢
            exact ⟨hx.1, hx.2.trans hlt⟩
          · intro heq'
            have hmem : f i ∈ (Finset.univ.image (f : κ → ι)).filter (· < e i) :=
              Finset.mem_filter.mpr
                ⟨Finset.mem_image_of_mem (f : κ → ι) (Finset.mem_univ i), hlt⟩
            rw [← heq', Finset.mem_filter] at hmem
            exact lt_irrefl _ hmem.2
        have hltcard := Finset.card_lt_card hsublt
        have hc1 : ((Finset.univ.image (f : κ → ι)).filter (· < f i)).card =
            (Finset.univ.filter (fun y : κ ↦ f y < f i)).card := by
          rw [Finset.filter_image, Finset.card_image_of_injective _ f.injective]
        have hc2 : ((Finset.univ.image (e : κ → ι)).filter (· < e i)).card =
            (Finset.univ.filter (fun y : κ ↦ e y < e i)).card := by
          rw [Finset.filter_image, Finset.card_image_of_injective _ e.injective]
        rw [hc1, hc2, hcount i] at hltcard
        exact lt_irrefl _ hltcard
      · have hsublt : (Finset.univ.image (e : κ → ι)).filter (· < e i) ⊂
            (Finset.univ.image (f : κ → ι)).filter (· < f i) := by
          rw [heq]
          refine Finset.ssubset_iff_subset_ne.mpr ⟨?_, ?_⟩
          · intro x hx
            simp only [Finset.mem_filter] at hx ⊢
            exact ⟨hx.1, hx.2.trans hgt⟩
          · intro heq'
            have hmem : e i ∈ (Finset.univ.image (f : κ → ι)).filter (· < f i) :=
              Finset.mem_filter.mpr
                ⟨heq ▸ Finset.mem_image_of_mem (e : κ → ι) (Finset.mem_univ i), hgt⟩
            rw [← heq', Finset.mem_filter] at hmem
            exact lt_irrefl _ hmem.2
        have hltcard := Finset.card_lt_card hsublt
        have hc1 : ((Finset.univ.image (e : κ → ι)).filter (· < e i)).card =
            (Finset.univ.filter (fun y : κ ↦ e y < e i)).card := by
          rw [Finset.filter_image, Finset.card_image_of_injective _ e.injective]
        have hc2 : ((Finset.univ.image (f : κ → ι)).filter (· < f i)).card =
            (Finset.univ.filter (fun y : κ ↦ f y < f i)).card := by
          rw [Finset.filter_image, Finset.card_image_of_injective _ f.injective]
        rw [hc1, hc2, hcount i] at hltcard
        exact lt_irrefl _ hltcard
    · rintro rfl; exact Finset.Subset.rfl
  rw [hfilt, Finset.sum_singleton]

/-- Every principal minor of `Qᴴ * Q` of order strictly greater than `Fintype.card κ` vanishes. -/
theorem principalMinor_conjTranspose_mul_eq_zero_of_card_lt [Fintype κ] [LinearOrder κ]
    [Fintype ι] [LinearOrder ι] {Q : Matrix κ ι 𝕜} (hQ : Q * Qᴴ = 1) {S : Finset ι}
    (hS : Fintype.card κ < S.card) : (Qᴴ * Q).principalMinor S = 0 := by
  rw [principalMinor_conjTranspose_mul_eq_sum_orderEmb hQ S]
  refine Finset.sum_eq_zero fun e he ↦ False.elim ?_
  have hsub : S ⊆ Finset.univ.image (e : κ → ι) := (Finset.mem_filter.mp he).2
  have hle : S.card ≤ Fintype.card κ := by
    calc
      S.card ≤ (Finset.univ.image (e : κ → ι)).card := Finset.card_le_card hsub
      _ = Fintype.card κ := by
        rw [Finset.card_image_of_injective _ e.injective, Finset.card_univ]
  omega

/-- **Equivalence of absolute Plücker minors and projection principal minors.** Two orthonormal-row
matrices `Q₁, Q₂ : Matrix κ ι 𝕜` have the same absolute values of maximal minors if and only if
their orthogonal projections `Q₁ᴴ * Q₁` and `Q₂ᴴ * Q₂` have identical principal minors of all
orders. -/
theorem forall_norm_det_submatrix_eq_iff_forall_principalMinor_eq [Fintype κ] [LinearOrder κ]
    [Fintype ι] [LinearOrder ι] {Q₁ Q₂ : Matrix κ ι 𝕜} (hQ₁ : Q₁ * Q₁ᴴ = 1) (hQ₂ : Q₂ * Q₂ᴴ = 1) :
    (∀ e : κ ↪o ι, ‖(Q₁.submatrix id e).det‖ = ‖(Q₂.submatrix id e).det‖) ↔
      (∀ S : Finset ι, (Q₁ᴴ * Q₁).principalMinor S = (Q₂ᴴ * Q₂).principalMinor S) := by
  constructor
  · intro h S
    rw [principalMinor_conjTranspose_mul_eq_sum_orderEmb hQ₁ S,
      principalMinor_conjTranspose_mul_eq_sum_orderEmb hQ₂ S]
    refine Finset.sum_congr rfl fun e _ ↦ ?_
    rw [h e]
  · intro h e
    have hpm := h (Finset.univ.image (e : κ → ι))
    rw [principalMinor_conjTranspose_mul_image_orderEmb hQ₁ e,
      principalMinor_conjTranspose_mul_image_orderEmb hQ₂ e] at hpm
    have hsq : ‖(Q₁.submatrix id e).det‖ ^ 2 = ‖(Q₂.submatrix id e).det‖ ^ 2 :=
      RCLike.ofReal_injective hpm
    nlinarith [norm_nonneg (Q₁.submatrix id e).det, norm_nonneg (Q₂.submatrix id e).det]

/-- **Plücker-coordinate form of the equivalence between absolute Plücker coordinates and
projection principal minors.** -/
theorem forall_norm_plucker_eq_iff_forall_principalMinor_eq {k : ℕ}
    [Fintype ι] [LinearOrder ι] {Q₁ Q₂ : Matrix (Fin k) ι 𝕜}
    (hQ₁ : Q₁ * Q₁ᴴ = 1) (hQ₂ : Q₂ * Q₂ᴴ = 1) :
    (∀ B : Set.powersetCard ι k, ‖TauCeti.plucker Q₁.row B‖ = ‖TauCeti.plucker Q₂.row B‖) ↔
      (∀ S : Finset ι, (Q₁ᴴ * Q₁).principalMinor S = (Q₂ᴴ * Q₂).principalMinor S) := by
  rw [← forall_norm_det_submatrix_eq_iff_forall_principalMinor_eq hQ₁ hQ₂]
  let equiv : (Fin k ↪o ι) ≃ Set.powersetCard ι k := Set.powersetCard.ofFinEmbEquiv
  constructor
  · intro h e
    have h1 : TauCeti.plucker Q₁.row (equiv e) = (Q₁.submatrix id e).det := by
      rw [TauCeti.plucker_apply]
      congr 1
      ext i j
      have hsymm : Set.powersetCard.ofFinEmbEquiv.symm (equiv e) = e := equiv.symm_apply_apply e
      simp [hsymm]
    have h2 : TauCeti.plucker Q₂.row (equiv e) = (Q₂.submatrix id e).det := by
      rw [TauCeti.plucker_apply]
      congr 1
      ext i j
      have hsymm : Set.powersetCard.ofFinEmbEquiv.symm (equiv e) = e := equiv.symm_apply_apply e
      simp [hsymm]
    rw [← h1, ← h2]
    exact h (equiv e)
  · intro h B
    have h1 : TauCeti.plucker Q₁.row B = (Q₁.submatrix id (equiv.symm B)).det := by
      rw [TauCeti.plucker_apply]
      rfl
    have h2 : TauCeti.plucker Q₂.row B = (Q₂.submatrix id (equiv.symm B)).det := by
      rw [TauCeti.plucker_apply]
      rfl
    rw [h1, h2]
    exact h (equiv.symm B)

end OrthogonalProjection

/-! ### Complement principal minor duality -/

section ComplementDuality

variable {ι R : Type*} [DecidableEq ι] [CommRing R]

/-- **Complement principal minor expansion.** Over any commutative ring `R`, every principal minor
of `1 - A` expands as the alternating sum over all subsets `T ⊆ S` of `A.principalMinor T`. -/
theorem principalMinor_one_sub (A : Matrix ι ι R) (S : Finset ι) :
    (1 - A).principalMinor S = ∑ T ∈ S.powerset, (-1 : R) ^ T.card * A.principalMinor T := by
  let AS : Matrix S S R := A.submatrix Subtype.val Subtype.val
  have h1 : (1 - A).principalMinor S = (1 - AS).det := by
    rw [principalMinor_def]
    congr 1
    ext i j
    simp only [Matrix.submatrix_apply, Matrix.sub_apply, AS]
    by_cases hij : i = j
    · subst hij; simp [Matrix.one_apply_eq]
    · have hne : (i : ι) ≠ j := fun h ↦ hij (Subtype.ext h)
      simp [Matrix.one_apply_ne hij, Matrix.one_apply_ne hne]
  have heval : (1 - AS).det = AS.charpolyRev.eval 1 := by
    rw [Matrix.charpolyRev, ← Polynomial.coe_evalRingHom, RingHom.map_det]
    congr 1
    ext i j
    by_cases hij : i = j
    · subst hij; simp [Matrix.sub_apply, Matrix.smul_apply, Matrix.map_apply, Matrix.one_apply_eq]
    · simp [Matrix.sub_apply, Matrix.smul_apply, Matrix.map_apply, Matrix.one_apply_ne hij]
  have hsum_k :
      AS.charpolyRev.eval 1 =
        ∑ k ∈ Finset.range (Fintype.card S + 1), (-1 : R) ^ k * AS.principalMinorSum k := by
    rw [Polynomial.eval_eq_sum_range' (lt_of_le_of_lt (Matrix.natDegree_charpolyRev_le AS)
      (Nat.lt_succ_self _))]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [one_pow, mul_one, Matrix.coeff_charpolyRev_eq_neg_one_pow_mul_principalMinorSum]
  have hsum_U :
      (∑ k ∈ Finset.range (Fintype.card S + 1), (-1 : R) ^ k * AS.principalMinorSum k) =
        ∑ U : Finset S, (-1 : R) ^ U.card * AS.principalMinor U := by
    simp_rw [Matrix.principalMinorSum_def, Finset.mul_sum]
    have hfib :
        (∑ k ∈ Finset.range (Fintype.card S + 1),
            ∑ U ∈ (Finset.univ : Finset (Finset S)).filter (fun U ↦ U.card = k),
              (-1 : R) ^ U.card * AS.principalMinor U) =
          ∑ U : Finset S, (-1 : R) ^ U.card * AS.principalMinor U :=
      Finset.sum_fiberwise_of_maps_to
        (g := Finset.card)
        (fun U _ ↦ Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.card_le_univ U)))
        (fun U ↦ (-1 : R) ^ U.card * AS.principalMinor U)
    rw [← hfib]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hfilt : (Finset.univ.filter fun U : Finset S ↦ U.card = k) =
        (Finset.univ : Finset S).powersetCard k := by
      ext U; simp [Finset.mem_powersetCard]
    rw [hfilt]
    refine Finset.sum_congr rfl fun U hU ↦ ?_
    rw [(Finset.mem_powersetCard.mp hU).2]
  rw [h1, heval, hsum_k, hsum_U]
  let emb : S ↪ ι := ⟨Subtype.val, Subtype.val_injective⟩
  refine Finset.sum_bij (fun U _ ↦ U.map emb)
    (fun U _ ↦ Finset.mem_powerset.mpr fun x hx ↦ ?_)
    (fun _ _ _ _ h ↦ Finset.map_inj.mp h)
    (fun T hT ↦ ?_)
    (fun U _ ↦ ?_)
  · rcases Finset.mem_map.mp hx with ⟨a, _, rfl⟩
    exact a.property
  · refine ⟨Finset.univ.filter fun a : S ↦ a.val ∈ T, Finset.mem_univ _, ?_⟩
    ext x
    simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and, emb,
      Function.Embedding.coeFn_mk]
    exact ⟨fun ⟨a, ha, hax⟩ ↦ hax ▸ ha,
      fun hx ↦ ⟨⟨x, Finset.mem_powerset.mp hT hx⟩, hx, rfl⟩⟩
  · rw [Finset.card_map]
    have hpm : AS.principalMinor U = A.principalMinor (U.map emb) := by
      simpa [AS, emb] using Matrix.principalMinor_submatrix A emb U
    rw [hpm]

/-- **Complement principal-minor duality.** Over any commutative ring `R`, two square matrices
`A₁, A₂ : Matrix ι ι R` have identical principal minors of all orders if and only if `1 - A₁` and
`1 - A₂` have identical principal minors of all orders. -/
theorem forall_principalMinor_one_sub_eq_iff (A₁ A₂ : Matrix ι ι R) :
    (∀ S : Finset ι, (1 - A₁).principalMinor S = (1 - A₂).principalMinor S) ↔
      (∀ S : Finset ι, A₁.principalMinor S = A₂.principalMinor S) := by
  have himp : ∀ B₁ B₂ : Matrix ι ι R,
      (∀ S : Finset ι, B₁.principalMinor S = B₂.principalMinor S) →
        ∀ S : Finset ι, (1 - B₁).principalMinor S = (1 - B₂).principalMinor S := by
    intro B₁ B₂ h S
    rw [principalMinor_one_sub, principalMinor_one_sub]
    exact Finset.sum_congr rfl fun T _ ↦ by rw [h T]
  refine ⟨fun h S ↦ ?_, himp A₁ A₂⟩
  simpa [sub_sub_cancel] using himp (1 - A₁) (1 - A₂) h S

end ComplementDuality

end Matrix

/-! ### Matrix representation of `Submodule.starProjection` on `EuclideanSpace` -/

namespace Submodule

section StarProjectionMatrix

variable {ι 𝕜 : Type*} [RCLike 𝕜] [Fintype ι] [DecidableEq ι]

/-- The matrix of the orthogonal projection `W.starProjection` on `EuclideanSpace 𝕜 ι` in the
standard orthonormal basis `EuclideanSpace.basisFun ι 𝕜`. -/
noncomputable def starProjectionMatrix (W : Submodule 𝕜 (EuclideanSpace 𝕜 ι)) : Matrix ι ι 𝕜 :=
  Matrix.toEuclideanLin.symm W.starProjection.toLinearMap

/-- Definitional equation for `Submodule.starProjectionMatrix`. -/
theorem starProjectionMatrix_def (W : Submodule 𝕜 (EuclideanSpace 𝕜 ι)) :
    W.starProjectionMatrix = Matrix.toEuclideanLin.symm W.starProjection.toLinearMap := rfl

/-- Applying `Matrix.toEuclideanLin` to `W.starProjectionMatrix` recovers `W.starProjection`. -/
@[simp]
theorem toEuclideanLin_starProjectionMatrix (W : Submodule 𝕜 (EuclideanSpace 𝕜 ι)) :
    Matrix.toEuclideanLin W.starProjectionMatrix = W.starProjection.toLinearMap :=
  Matrix.toEuclideanLin.apply_symm_apply _

/-- Action of `W.starProjectionMatrix` on coordinate vectors via `Matrix.mulVec`. -/
@[simp]
theorem starProjectionMatrix_mulVec (W : Submodule 𝕜 (EuclideanSpace 𝕜 ι)) (v : ι → 𝕜) :
    W.starProjectionMatrix *ᵥ v = (W.starProjection (WithLp.toLp 2 v)).ofLp := by
  have h := LinearMap.congr_fun (toEuclideanLin_starProjectionMatrix W) (WithLp.toLp 2 v)
  have h' := congrArg WithLp.ofLp h
  simpa only [Matrix.toLpLin_apply, WithLp.ofLp_toLp, ContinuousLinearMap.coe_coe] using h'

/-- The orthogonal projection matrix `W.starProjectionMatrix` is Hermitian. -/
theorem isHermitian_starProjectionMatrix (W : Submodule 𝕜 (EuclideanSpace 𝕜 ι)) :
    W.starProjectionMatrix.IsHermitian := by
  rw [← Matrix.isSymmetric_toEuclideanLin_iff, toEuclideanLin_starProjectionMatrix]
  exact W.starProjection_isSymmetric

/-- The orthogonal projection matrix `W.starProjectionMatrix` is idempotent. -/
theorem isIdempotentElem_starProjectionMatrix (W : Submodule 𝕜 (EuclideanSpace 𝕜 ι)) :
    IsIdempotentElem W.starProjectionMatrix := by
  change W.starProjectionMatrix * W.starProjectionMatrix = W.starProjectionMatrix
  apply Matrix.toEuclideanLin.injective
  ext x i
  have hmul :
      Matrix.toEuclideanLin (W.starProjectionMatrix * W.starProjectionMatrix) x =
        W.starProjection (W.starProjection x) := by
    apply PiLp.ext fun j ↦ ?_
    change ((W.starProjectionMatrix * W.starProjectionMatrix) *ᵥ x.ofLp) j = _
    rw [← Matrix.mulVec_mulVec, starProjectionMatrix_mulVec, WithLp.toLp_ofLp,
      starProjectionMatrix_mulVec, WithLp.toLp_ofLp]
  rw [hmul, toEuclideanLin_starProjectionMatrix]
  have hidem := W.starProjection_mem_subspace_eq_self
    ⟨W.starProjection x, W.starProjection_apply_mem x⟩
  exact congrArg (fun y : EuclideanSpace 𝕜 ι ↦ y.ofLp i) hidem

/-- The orthogonal projection matrix onto the orthogonal complement `Wᗮ` is
`1 - W.starProjectionMatrix`. -/
@[simp]
theorem starProjectionMatrix_orthogonal (W : Submodule 𝕜 (EuclideanSpace 𝕜 ι)) :
    Wᗮ.starProjectionMatrix = 1 - W.starProjectionMatrix := by
  apply Matrix.toEuclideanLin.injective
  ext x i
  have hsum := W.starProjection_add_starProjection_orthogonal x
  have hsub : Wᗮ.starProjection x = x - W.starProjection x := eq_sub_of_add_eq' hsum
  have hrhs :
      (Matrix.toEuclideanLin (1 - W.starProjectionMatrix) x).ofLp i =
        (x - W.starProjection x).ofLp i := by
    simp only [Matrix.toLpLin_apply, Matrix.sub_mulVec, Matrix.one_mulVec,
      starProjectionMatrix_mulVec, WithLp.toLp_ofLp, Pi.sub_apply, WithLp.ofLp_sub]
  rw [toEuclideanLin_starProjectionMatrix, hrhs]
  exact congrArg (fun y : EuclideanSpace 𝕜 ι ↦ y.ofLp i) hsub

/-- The column range of `W.starProjectionMatrix.mulVecLin` consists precisely of the coordinate
vectors `v : ι → 𝕜` with `WithLp.toLp 2 v ∈ W`. -/
theorem mem_range_mulVecLin_starProjectionMatrix_iff (W : Submodule 𝕜 (EuclideanSpace 𝕜 ι))
    (v : ι → 𝕜) :
    v ∈ LinearMap.range W.starProjectionMatrix.mulVecLin ↔ WithLp.toLp 2 v ∈ W := by
  constructor
  · rintro ⟨w, rfl⟩
    rw [Matrix.mulVecLin_apply, starProjectionMatrix_mulVec]
    simp
  · intro hv
    refine ⟨v, ?_⟩
    rw [Matrix.mulVecLin_apply, starProjectionMatrix_mulVec,
      W.starProjection_eq_self_iff.mpr hv]

/-- Given an orthonormal basis `b : OrthonormalBasis κ 𝕜 W` of a subspace
`W : Submodule 𝕜 (EuclideanSpace 𝕜 ι)`, the matrix `Q : Matrix κ ι 𝕜` with rows
`Q r j = star ((b r : EuclideanSpace 𝕜 ι) j)` has orthonormal rows (`Q * Qᴴ = 1`) and satisfies
`W.starProjectionMatrix = Qᴴ * Q`. -/
theorem starProjectionMatrix_eq_conjTranspose_mul_of_orthonormalBasis {κ : Type*} [Fintype κ]
    [DecidableEq κ] (W : Submodule 𝕜 (EuclideanSpace 𝕜 ι)) (b : OrthonormalBasis κ 𝕜 W) :
    let Q : Matrix κ ι 𝕜 := Matrix.of fun r j ↦ star ((b r : EuclideanSpace 𝕜 ι) j)
    Q * Qᴴ = 1 ∧ W.starProjectionMatrix = Qᴴ * Q := by
  intro Q
  have hQ : Q * Qᴴ = 1 := by
    ext r s
    have horth := b.orthonormal
    have hinner : ⟪(b r : EuclideanSpace 𝕜 ι), (b s : EuclideanSpace 𝕜 ι)⟫_𝕜 =
        if r = s then 1 else 0 := by
      have hsub : ⟪(b r : EuclideanSpace 𝕜 ι), (b s : EuclideanSpace 𝕜 ι)⟫_𝕜 =
          ⟪b r, b s⟫_𝕜 := rfl
      rw [hsub, orthonormal_iff_ite.mp horth r s]
    rw [Matrix.mul_apply]
    have hlhs : (∑ j : ι, Q r j * Qᴴ j s) =
        ⟪(b r : EuclideanSpace 𝕜 ι), (b s : EuclideanSpace 𝕜 ι)⟫_𝕜 := by
      rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      simp [Q, Matrix.conjTranspose_apply, mul_comm]
    rw [hlhs, hinner, Matrix.one_apply]
  refine ⟨hQ, ?_⟩
  apply Matrix.toEuclideanLin.injective
  ext x i
  have hproj : W.starProjection x =
      ∑ r : κ, ⟪(b r : EuclideanSpace 𝕜 ι), x⟫_𝕜 • (b r : EuclideanSpace 𝕜 ι) := by
    have hrep := b.sum_repr ⟨W.starProjection x, W.starProjection_apply_mem x⟩
    have hval : ∑ r : κ, ((b.repr ⟨W.starProjection x, W.starProjection_apply_mem x⟩).ofLp r •
        b r : EuclideanSpace 𝕜 ι) = W.starProjection x := by
      simpa [Submodule.coe_sum] using congrArg Subtype.val hrep
    rw [← hval]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [OrthonormalBasis.repr_apply_apply]
    congr 1
    have hsub : ⟪b r, (⟨W.starProjection x, W.starProjection_apply_mem x⟩ : W)⟫_𝕜 =
        ⟪(b r : EuclideanSpace 𝕜 ι), W.starProjection x⟫_𝕜 := rfl
    rw [hsub, ← W.inner_starProjection_left_eq_right,
      W.starProjection_eq_self_iff.mpr (b r).property]
  rw [toEuclideanLin_starProjectionMatrix, ContinuousLinearMap.coe_coe, hproj]
  change (∑ r : κ, ⟪(b r : EuclideanSpace 𝕜 ι), x⟫_𝕜 • (b r : EuclideanSpace 𝕜 ι)).ofLp i =
    ∑ j : ι, (Qᴴ * Q) i j * x.ofLp j
  have hlhs :
      (∑ r : κ, ⟪(b r : EuclideanSpace 𝕜 ι), x⟫_𝕜 • (b r : EuclideanSpace 𝕜 ι)).ofLp i =
        ∑ r : κ, ∑ j : ι, (x.ofLp j * star ((b r : EuclideanSpace 𝕜 ι).ofLp j)) *
          (b r : EuclideanSpace 𝕜 ι).ofLp i := by
    rw [WithLp.ofLp_sum, Finset.sum_apply]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, EuclideanSpace.inner_eq_star_dotProduct,
      dotProduct, Finset.sum_mul]
    rfl
  rw [hlhs, Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Matrix.mul_apply, Finset.sum_mul]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  simp only [Q, Matrix.conjTranspose_apply, Matrix.of_apply, star_star]
  ring

/-- **Orthogonal complement principal-minor duality for subspaces of `EuclideanSpace 𝕜 ι`.** -/
theorem forall_principalMinor_starProjectionMatrix_orthogonal_eq_iff
    (W₁ W₂ : Submodule 𝕜 (EuclideanSpace 𝕜 ι)) :
    (∀ S : Finset ι, W₁ᗮ.starProjectionMatrix.principalMinor S =
      W₂ᗮ.starProjectionMatrix.principalMinor S) ↔
      (∀ S : Finset ι, W₁.starProjectionMatrix.principalMinor S =
        W₂.starProjectionMatrix.principalMinor S) := by
  simp_rw [starProjectionMatrix_orthogonal]
  exact Matrix.forall_principalMinor_one_sub_eq_iff _ _

end StarProjectionMatrix

end Submodule

/-! ### Concrete `[Nontrivial]` witnesses -/

namespace Matrix

/-- Concrete `2 × 3` complex orthonormal-row witness verifying
`Matrix.principalMinor_conjTranspose_mul_eq_sum_orderEmb` on a proper subset `S = {0}`
(`1 < 2`, giving `1 / 2`) and an over-rank subset `S = {0, 1, 2}` (`2 < 3`, giving `0`). -/
theorem principalMinor_conjTranspose_mul_fin_three_witness :
    ∃ Q : Matrix (Fin 2) (Fin 3) ℂ,
      Q * Qᴴ = 1 ∧
      (Qᴴ * Q).principalMinor ({0} : Finset (Fin 3)) = (1 / 2 : ℂ) ∧
      (Qᴴ * Q).principalMinor (Finset.univ : Finset (Fin 3)) = 0 := by
  let s : ℂ := ((Real.sqrt 2 : ℝ) : ℂ)⁻¹
  let Q : Matrix (Fin 2) (Fin 3) ℂ := Matrix.of fun i j ↦
    match i, j with
    | 0, 0 => s
    | 0, 1 => s
    | 1, 2 => 1
    | _, _ => 0
  have hs_conj : (starRingEnd ℂ) s = s := by
    simp [s]
  have hs_sq : s * s = (1 / 2 : ℂ) := by
    have h2 : ((Real.sqrt 2 : ℝ) : ℂ) ^ 2 = 2 := by
      exact_mod_cast Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)
    have hne : ((Real.sqrt 2 : ℝ) : ℂ) ≠ 0 := by
      intro h
      rw [h, zero_pow two_ne_zero] at h2
      norm_num at h2
    dsimp [s]
    field_simp [hne]
    rw [h2]
  have hQ : Q * Qᴴ = 1 := by
    ext i j
    fin_cases i <;> fin_cases j
    · suffices s * (starRingEnd ℂ) s + s * (starRingEnd ℂ) s = 1 by
        simpa [Q, Matrix.mul_apply, Fin.sum_univ_three] using this
      rw [hs_conj, hs_sq]
      norm_num
    · simp [Q, Matrix.mul_apply, Fin.sum_univ_three]
    · simp [Q, Matrix.mul_apply, Fin.sum_univ_three]
    · simp [Q, Matrix.mul_apply, Fin.sum_univ_three]
  refine ⟨Q, hQ, ?_, ?_⟩
  · rw [Matrix.principalMinor_singleton]
    simp [Q, Matrix.mul_apply, Fin.sum_univ_two, hs_conj, hs_sq]
  · exact principalMinor_conjTranspose_mul_eq_zero_of_card_lt hQ (by decide)

/-- Concrete `2 × 2` integral witness for `Matrix.principalMinor_one_sub` showing
`(1 - A).principalMinor univ = 1 - tr(A) + det(A) = -6`. -/
theorem principalMinor_one_sub_fin_two_int_witness :
    let A : Matrix (Fin 2) (Fin 2) ℤ := Matrix.of fun i j ↦
      match i, j with
      | 0, 0 => 1
      | 0, 1 => 2
      | 1, 0 => 3
      | 1, 1 => 4
    (1 - A).principalMinor Finset.univ = -6 ∧
      (∑ T ∈ (Finset.univ : Finset (Fin 2)).powerset, (-1 : ℤ) ^ T.card * A.principalMinor T) =
        -6 := by
  intro A
  have h1 : (1 - A).principalMinor Finset.univ = -6 := by
    rw [Matrix.principalMinor_univ, Matrix.det_fin_two]
    norm_num [A]
  exact ⟨h1, (Matrix.principalMinor_one_sub A Finset.univ).symm.trans h1⟩

end Matrix
