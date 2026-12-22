module

public import PaperLib.Analysis.OperatorSystem.Basic
public import PaperLib.Analysis.OperatorSystem.Polyhedral

import PaperLib.Analysis.OperatorSystem.Duality
import Mathlib.LinearAlgebra.Dimension.Finrank

/-!
# Polyhedral and Simplicial Characterizations of Extremal Operator Systems

This module establishes the geometric characterizations of when the extremal abstract operator
systems `OperatorSystemOrder.largestOver` and `OperatorSystemOrder.smallestOver` over a regular
convex cone `C ⊆ EuclideanSpace ℝ (Fin d)` are free spectrahedra:

1. **Largest operator system and polyhedral cones**:
   `ProperCone.spectrahedralCone_diagonal_eq`,
   `OperatorSystemOrder.largestOver_eq_diagonal_freeSpectrahedron`, and
   `OperatorSystemOrder.isFreeSpectrahedron_largestOver_iff_isPolyhedralCone` show that any
   polyhedral description of `C` realizes `largestOver C hC` as a diagonal free spectrahedron, and
   conversely `largestOver C hC` is a free spectrahedron if and only if `C` is polyhedral.
2. **Smallest operator system and simplex cones**:
   `OperatorSystemOrder.smallestOver_eq_largestOver_of_isSimplexCone` and
   `ProperCone.IsSimplexCone.isFreeSpectrahedron_smallestOver` show that `smallestOver` and
   `largestOver` coincide on every simplex cone, and
   `OperatorSystemOrder.isFreeSpectrahedron_smallestOver_iff_isSimplexCone` proves that for a
   polyhedral regular cone `C`, `smallestOver C hC` is a free spectrahedron if and only if `C` is a
   simplex cone.
3. **Strictly stronger LMI realizations**:
   `OperatorSystemOrder.exists_strictly_stronger_lmi_of_not_isFreeSpectrahedron_smallestOver` shows
   that whenever `smallestOver C hC` is not a free spectrahedron, every LMI realization of `C`
   admits a strictly stronger LMI realization with the same classical level-one cone `C`.

## Main declarations

- `ProperCone.spectrahedralCone_diagonal_eq`,
  `OperatorSystemOrder.largestOver_eq_diagonal_freeSpectrahedron`,
  `OperatorSystemOrder.isFreeSpectrahedron_largestOver_iff_isPolyhedralCone`.
- `OperatorSystemOrder.smallestOver_eq_largestOver_of_isSimplexCone`,
  `ProperCone.IsSimplexCone.isFreeSpectrahedron_smallestOver`,
  `OperatorSystemOrder.isFreeSpectrahedron_smallestOver_iff_isSimplexCone`.
- `OperatorSystemOrder.exists_strictly_stronger_lmi_of_not_isFreeSpectrahedron_smallestOver`.

## References

* Martin Berger, Tom Drescher, Tim Netzer, *Classifying linear matrix inequalities via abstract
  operator systems*, arXiv:2301.11054 (2023) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open scoped CStarAlgebra ComplexOrder ENNReal InnerProductSpace Kronecker Matrix
  OperatorSystemOrder Topology

/-! ### Section 1: Diagonal Realization and Polyhedrality of `largestOver` -/

namespace ProperCone

/-- If `C ⊆ EuclideanSpace ℝ (Fin d)` is cut out by the homogeneous linear inequalities
`0 ≤ ⟪f j, x⟫_ℝ` (`j : Fin k`), then the diagonal Hermitian matrix tuple
`i ↦ diag((f 0)_i, …, (f (k - 1))_i)` has classical spectrahedral cone equal to `C`. -/
theorem spectrahedralCone_diagonal_eq {d k : ℕ}
    (C : ProperCone ℝ (EuclideanSpace ℝ (Fin d)))
    {f : Fin k → EuclideanSpace ℝ (Fin d)}
    (hf : ∀ x : EuclideanSpace ℝ (Fin d), x ∈ C ↔ ∀ j : Fin k, 0 ≤ inner ℝ (f j) x) :
    ProperCone.spectrahedralCone
      (fun i : Fin d ↦ Matrix.diagonal fun j : Fin k ↦ ((f j).ofLp i : ℂ))
      (fun _ ↦ Matrix.isHermitian_diagonal_iff.mpr fun _ ↦ Complex.conj_ofReal _) = C := by
  ext x
  rw [ProperCone.mem_spectrahedralCone_iff, hf x]
  have hdiag : (∑ i : Fin d, (x.ofLp i : ℂ) •
      Matrix.diagonal fun j : Fin k ↦ ((f j).ofLp i : ℂ)) =
      Matrix.diagonal fun j : Fin k ↦ (inner ℝ (f j) x : ℂ) := by
    ext j₁ j₂
    by_cases hj : j₁ = j₂
    · subst hj; simp [Matrix.sum_apply, PiLp.inner_apply]
    · simp [Matrix.sum_apply, Matrix.diagonal_apply_ne _ hj]
  rw [hdiag, Matrix.posSemidef_diagonal_iff]
  exact forall_congr' fun _ ↦ by simp [Complex.nonneg_iff]

end ProperCone

namespace OperatorSystemOrder

section LargestOverPolyhedral

private lemma isHermitian_sum_ofReal_smul {ι n : Type*} [Fintype ι]
    (c : ι → ℝ) (H : ι → Matrix n n ℂ) (hH : ∀ i, (H i).IsHermitian) :
    (∑ i, (c i : ℂ) • H i).IsHermitian := by
  rw [Matrix.IsHermitian, Matrix.conjTranspose_sum]
  exact Finset.sum_congr rfl fun i _ ↦ by
    rw [Matrix.conjTranspose_smul, Complex.star_def, Complex.conj_ofReal, (hH i).eq]

private lemma isHermitian_linear_comb_coord {d s : ℕ}
    (A : selfAdjoint (Matrix (Fin s) (Fin s) (EuclideanSpace ℂ (Fin d))))
    (y : EuclideanSpace ℝ (Fin d)) :
    (∑ i : Fin d, (y.ofLp i : ℂ) •
      (coordHermMatrixEquiv d s A i : Matrix (Fin s) (Fin s) ℂ)).IsHermitian :=
  isHermitian_sum_ofReal_smul y.ofLp _ fun i ↦
    Matrix.isHermitian_iff_isSelfAdjoint.mpr (coordHermMatrixEquiv d s A i).prop

private lemma posSemidef_iff_forall_re_dotProduct_nonneg {n : Type*} [Fintype n]
    {H : Matrix n n ℂ} (hH : H.IsHermitian) :
    H.PosSemidef ↔ ∀ v : n → ℂ, 0 ≤ (star v ⬝ᵥ (H *ᵥ v)).re := by
  refine ⟨fun h v ↦ h.re_dotProduct_nonneg v, fun h ↦
    Matrix.PosSemidef.of_dotProduct_mulVec_nonneg hH fun v ↦ ?_⟩
  rw [Complex.nonneg_iff]
  exact ⟨h v, ((Complex.im_eq_zero_iff_isSelfAdjoint _).mpr
    (hH.star_dotProduct_mulVec_comm v v)).symm⟩

private lemma star_dotProduct_mulVec_hermitian {n : Type*} [Fintype n]
    {H : Matrix n n ℂ} (hH : H.IsHermitian) (u w : n → ℂ) :
    star u ⬝ᵥ (H *ᵥ w) = star (H *ᵥ u) ⬝ᵥ w := by
  conv_lhs => rw [Matrix.dotProduct_mulVec, ← hH.eq, Matrix.vecMul_conjTranspose, star_star]

private lemma re_dotProduct_sum_ofReal_smul {ι n : Type*} [Fintype ι] [Fintype n]
    (c : ι → ℝ) (H : ι → Matrix n n ℂ) (v : n → ℂ) :
    (star v ⬝ᵥ ((∑ i, (c i : ℂ) • H i) *ᵥ v)).re =
      ∑ i, c i * (star v ⬝ᵥ (H i *ᵥ v)).re := by
  have hmul : star v ⬝ᵥ ((∑ i, (c i : ℂ) • H i) *ᵥ v) =
      ∑ i, (c i : ℂ) * (star v ⬝ᵥ (H i *ᵥ v)) := by
    simp only [dotProduct, Matrix.mulVec, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
    calc (∑ p : n, star (v p) * ∑ q : n, (∑ i, (c i : ℂ) * H i p q) * v q)
        = ∑ p : n, ∑ i, (c i : ℂ) * (star (v p) * ∑ q : n, H i p q * v q) :=
          Finset.sum_congr rfl fun p _ ↦ by
            simp_rw [Finset.sum_mul, Finset.mul_sum]; rw [Finset.sum_comm]
            exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
      _ = _ := Finset.sum_comm.trans <|
          Finset.sum_congr rfl fun _ _ ↦ (Finset.mul_sum _ _ _).symm
  rw [hmul, Complex.re_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ by simp [Complex.mul_re]

private lemma inner_quadVec_eq_re_dotProduct {d s : ℕ}
    (A : selfAdjoint (Matrix (Fin s) (Fin s) (EuclideanSpace ℂ (Fin d))))
    (y : EuclideanSpace ℝ (Fin d)) (v : Fin s → ℂ) :
    inner ℝ y (WithLp.toLp 2 fun i : Fin d ↦
      (star v ⬝ᵥ ((coordHermMatrixEquiv d s A i : Matrix (Fin s) (Fin s) ℂ) *ᵥ v)).re) =
      (star v ⬝ᵥ ((∑ i : Fin d, (y.ofLp i : ℂ) •
        (coordHermMatrixEquiv d s A i : Matrix (Fin s) (Fin s) ℂ)) *ᵥ v)).re := by
  rw [re_dotProduct_sum_ofReal_smul, PiLp.inner_apply]
  exact Finset.sum_congr rfl fun _ _ ↦ by simp [RCLike.inner_apply, mul_comm]

/-- If a regular cone `C ⊆ EuclideanSpace ℝ (Fin d)` is cut out by `0 ≤ ⟪f j, x⟫_ℝ` (`j : Fin k`),
then `largestOver C hC` equals the coordinate free spectrahedron of the diagonal tuple
`i ↦ diag((f 0)_i, …, (f (k - 1))_i)`. -/
theorem largestOver_eq_diagonal_freeSpectrahedron {d k : ℕ}
    (C : ProperCone ℝ (EuclideanSpace ℝ (Fin d))) (hC : C.IsRegular)
    {f : Fin k → EuclideanSpace ℝ (Fin d)}
    (hf : ∀ x : EuclideanSpace ℝ (Fin d), x ∈ C ↔ ∀ j : Fin k, 0 ≤ inner ℝ (f j) x) :
    largestOver C hC = freeSpectrahedron
      (fun i : Fin d ↦ Matrix.diagonal fun j : Fin k ↦ ((f j).ofLp i : ℂ))
      (fun _ ↦ Matrix.isHermitian_diagonal_iff.mpr fun _ ↦ Complex.conj_ofReal _)
      ((ProperCone.spectrahedralCone_diagonal_eq C hf).symm ▸ hC) := by
  apply ext_of_one_le; intro s _; ext A
  rw [mem_largestOver_cone_iff, mem_freeSpectrahedron_cone_iff, Matrix.mem_freeSpectrahedralSet_iff]
  let B : Fin k → Matrix (Fin s) (Fin s) ℂ := fun j ↦
    ∑ i : Fin d, ((f j).ofLp i : ℂ) • (coordHermMatrixEquiv d s A i : Matrix (Fin s) (Fin s) ℂ)
  have hB_herm (j : Fin k) : (B j).IsHermitian := isHermitian_linear_comb_coord A (f j)
  let K : Matrix (Fin s × Fin k) (Fin s × Fin k) ℂ :=
    ∑ i : Fin d, (coordHermMatrixEquiv d s A i : Matrix (Fin s) (Fin s) ℂ) ⊗ₖ
      Matrix.diagonal fun j : Fin k ↦ ((f j).ofLp i : ℂ)
  have hK_entry (p q : Fin s) (j₁ j₂ : Fin k) :
      K (p, j₁) (q, j₂) = if j₁ = j₂ then B j₁ p q else 0 := by
    by_cases hj : j₁ = j₂
    · subst hj; simp [K, B, Matrix.sum_apply, mul_comm]
    · simp [K, hj, Matrix.sum_apply]
  have hK_herm : K.IsHermitian := by
    ext ⟨p, j₁⟩ ⟨q, j₂⟩; simp only [Matrix.conjTranspose_apply, hK_entry]
    by_cases hj : j₁ = j₂
    · subst hj; simpa [Matrix.conjTranspose_apply] using congrFun (congrFun (hB_herm j₁) p) q
    · simp [hj, Ne.symm hj]
  have hK_quad (w : Fin s × Fin k → ℂ) :
      (star w ⬝ᵥ (K *ᵥ w)).re =
        ∑ j : Fin k, (star (fun p ↦ w (p, j)) ⬝ᵥ (B j *ᵥ fun p ↦ w (p, j))).re := by
    have hsum_c : star w ⬝ᵥ (K *ᵥ w) =
        ∑ j : Fin k, star (fun p ↦ w (p, j)) ⬝ᵥ (B j *ᵥ fun p ↦ w (p, j)) := by
      simp only [dotProduct, Matrix.mulVec, Fintype.sum_prod_type]
      refine (Finset.sum_congr rfl fun p _ ↦ Finset.sum_congr rfl fun j₁ _ ↦ ?_).trans
        Finset.sum_comm
      congr 1; refine Finset.sum_congr rfl fun q _ ↦ ?_
      rw [Finset.sum_eq_single j₁]
      · simp [hK_entry]
      · intro j₂ _ hj₂; simp [hK_entry, hj₂.symm]
      · intro h; exact False.elim (h (Finset.mem_univ j₁))
    rw [hsum_c, Complex.re_sum]
  rw [posSemidef_iff_forall_re_dotProduct_nonneg hK_herm]
  refine ⟨fun hA w ↦ ?_, fun hK v ↦ (hf _).mpr fun j ↦ ?_⟩
  · rw [hK_quad w]; refine Finset.sum_nonneg fun j _ ↦ ?_
    rw [← inner_quadVec_eq_re_dotProduct A (f j) (fun p ↦ w (p, j))]
    exact (hf _).mp (hA fun p ↦ w (p, j)) j
  · rw [inner_quadVec_eq_re_dotProduct A (f j) v]
    let w : Fin s × Fin k → ℂ := fun pj ↦ if pj.2 = j then v pj.1 else 0
    have hw := hK w; rw [hK_quad w, Finset.sum_eq_single j] at hw
    · have hw_j : (fun p : Fin s ↦ w (p, j)) = v := funext fun p ↦ by simp [w]
      rwa [hw_j] at hw
    · intro j' _ hj'
      have h0 : (fun p : Fin s ↦ w (p, j')) = 0 := funext fun p ↦ by simp [w, hj']
      simp [h0]
    · intro hj; exact False.elim (hj (Finset.mem_univ j))

private lemma exists_innerDual_inner_neg_of_not_mem {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] {K : ProperCone ℝ E} {z : E} (hz : z ∉ K) :
    ∃ y ∈ ProperCone.innerDual (K : Set E), inner ℝ y z < 0 := by
  let w : E := z - K.proj z
  have hw_ne : w ≠ 0 := fun h0 ↦ hz (K.proj_eq_self_iff.mp (sub_eq_zero.mp h0).symm)
  refine ⟨-w, ProperCone.mem_polar_iff_neg_mem_innerDual.mp (K.sub_proj_mem_polar z), ?_⟩
  have hz_eq : z = w + K.proj z := (sub_add_cancel z (K.proj z)).symm
  calc inner ℝ (-w) z
      = -(inner ℝ w w + inner ℝ w (K.proj z)) := by
        conv_lhs => rw [hz_eq]; rw [inner_neg_left, inner_add_right]
    _ = -inner ℝ w w := by rw [K.inner_sub_proj_self z, add_zero]
    _ < 0 := neg_lt_zero.mpr (real_inner_self_pos.mpr hw_ne)

private lemma isHermitian_transpose_of_isHermitian {n : Type*} {H : Matrix n n ℂ}
    (hH : H.IsHermitian) : Hᵀ.IsHermitian := by
  ext p q
  simpa [Matrix.conjTranspose_apply, Matrix.transpose_apply] using congrFun (congrFun hH q) p

private lemma posSemidef_transpose_iff {n : Type*} [Finite n] {H : Matrix n n ℂ}
    (hH : H.IsHermitian) : Hᵀ.PosSemidef ↔ H.PosSemidef := by
  let _ := Fintype.ofFinite n
  rw [posSemidef_iff_forall_re_dotProduct_nonneg (isHermitian_transpose_of_isHermitian hH),
    posSemidef_iff_forall_re_dotProduct_nonneg hH]
  have hquad (v : n → ℂ) : star v ⬝ᵥ (Hᵀ *ᵥ v) = star (star v) ⬝ᵥ (H *ᵥ star v) := by
    simp only [dotProduct, Matrix.mulVec, Matrix.transpose_apply, Pi.star_apply, star_star,
      Finset.mul_sum]
    exact Finset.sum_comm.trans <|
      Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
  refine ⟨fun h u ↦ ?_, fun h v ↦ by rw [hquad v]; exact h (star v)⟩
  have hu := h (star u); rwa [hquad (star u), star_star, star_star] at hu

/-- **Polyhedrality characterization of `largestOver`**: for any regular proper cone
`C ⊆ EuclideanSpace ℝ (Fin d)`, `largestOver C hC` is a free spectrahedron if and only if `C` is a
polyhedral cone. -/
theorem isFreeSpectrahedron_largestOver_iff_isPolyhedralCone {d : ℕ}
    (C : ProperCone ℝ (EuclideanSpace ℝ (Fin d))) (hC : C.IsRegular) :
    (largestOver C hC).IsFreeSpectrahedron ↔ C.IsPolyhedralCone := by
  constructor
  · intro hfree
    obtain ⟨r, M, hM, hReg, _, _, _, heq⟩ :=
      exists_eq_freeSpectrahedron_of_isFreeSpectrahedron hfree
    have hC_eq : ProperCone.spectrahedralCone M hM = C := by
      rw [← levelOne_freeSpectrahedron M hM hReg, ← heq, levelOne_largestOver]
    let Cstar := ProperCone.innerDual (C : Set (EuclideanSpace ℝ (Fin d)))
    have hCstar : Cstar.IsRegular := ProperCone.isRegular_innerDual_iff.mpr hC
    let e := coordHermFrobeniusEquiv d r
    let KF : ProperCone ℝ (PiLp 2 fun _ : Fin d ↦ Matrix.HermFrobenius (Fin r)) :=
      (smallestOverCone Cstar hCstar r).comap e.symm.toContinuousLinearMap
    let MF : PiLp 2 fun _ : Fin d ↦ Matrix.HermFrobenius (Fin r) :=
      WithLp.toLp 2 fun i ↦
        Matrix.HermFrobenius.ofIsHermitian (M i)ᵀ (isHermitian_transpose_of_isHermitian (hM i))
    have hMF_mem : MF ∈ KF := by
      by_contra hnot
      obtain ⟨Y, hY_dual, hY_neg⟩ := exists_innerDual_inner_neg_of_not_mem hnot
      let A : selfAdjoint (Matrix (Fin r) (Fin r) (EuclideanSpace ℂ (Fin d))) := e.symm Y
      have hA_lrg : A ∈ (largestOver C hC).cone r := by
        rw [mem_largestOver_cone_iff]; intro v
        rw [← C.innerDual_innerDual, ProperCone.mem_innerDual]; intro y hy
        let X : PiLp 2 fun _ : Fin d ↦ Matrix.HermFrobenius (Fin r) :=
          WithLp.toLp 2 fun i ↦ y.ofLp i • Matrix.HermFrobenius.outerSelf (WithLp.toLp 2 v)
        have hX_mem : X ∈ KF := by
          change e.symm X ∈ smallestOverCone Cstar hCstar r
          rw [mem_smallestOverCone_iff, mem_smallestOverSet_iff]
          refine ⟨1, fun _ ↦ y, fun _ ↦ (Matrix.HermFrobenius.outerSelf (WithLp.toLp 2 v)).toMatrix,
            fun _ ↦ hy, fun _ ↦ Matrix.HermFrobenius.posSemidef_toMatrix_outerSelf _, fun i ↦ ?_⟩
          simp [e, X]
        have hXY : 0 ≤ inner ℝ X Y := ProperCone.mem_innerDual.mp hY_dual hX_mem
        have hXY_eq : inner ℝ X Y =
            inner ℝ y (WithLp.toLp 2 fun i : Fin d ↦
              (star v ⬝ᵥ ((coordHermMatrixEquiv d r A i : Matrix (Fin r) (Fin r) ℂ) *ᵥ v)).re) := by
          rw [PiLp.inner_apply, PiLp.inner_apply]; refine Finset.sum_congr rfl fun i _ ↦ ?_
          simp only [X, A, e, coordHermMatrixEquiv_coordHermFrobeniusEquiv_symm,
            real_inner_smul_left, RCLike.inner_apply, RCLike.conj_to_real]
          rw [real_inner_comm (Y.ofLp i) (Matrix.HermFrobenius.outerSelf (WithLp.toLp 2 v)),
            Matrix.HermFrobenius.inner_outerSelf_eq, mul_comm]
        rwa [hXY_eq] at hXY
      rw [heq, mem_freeSpectrahedron_cone_iff, Matrix.mem_freeSpectrahedralSet_iff] at hA_lrg
      let Ω : Fin r × Fin r → ℂ := fun pq ↦ if pq.1 = pq.2 then 1 else 0
      have hΩ_nn : 0 ≤ (star Ω ⬝ᵥ ((∑ i : Fin d,
          (coordHermMatrixEquiv d r A i : Matrix (Fin r) (Fin r) ℂ) ⊗ₖ M i) *ᵥ Ω)).re :=
        hA_lrg.re_dotProduct_nonneg Ω
      have hΩ_eq : (star Ω ⬝ᵥ ((∑ i : Fin d,
          (coordHermMatrixEquiv d r A i : Matrix (Fin r) (Fin r) ℂ) ⊗ₖ M i) *ᵥ Ω)).re =
          inner ℝ Y MF := by
        have hsum_c : star Ω ⬝ᵥ ((∑ i : Fin d,
            (coordHermMatrixEquiv d r A i : Matrix (Fin r) (Fin r) ℂ) ⊗ₖ M i) *ᵥ Ω) =
            ∑ i : Fin d, ((Y i).toMatrix * (M i)ᵀ).trace := by
          simp only [dotProduct, Matrix.mulVec, Fintype.sum_prod_type, Matrix.sum_apply,
            Matrix.kroneckerMap_apply, A, e, coordHermMatrixEquiv_coordHermFrobeniusEquiv_symm]
          calc (∑ p₁ : Fin r, ∑ q₁ : Fin r, star (Ω (p₁, q₁)) *
                  ∑ p₂ : Fin r, ∑ q₂ : Fin r,
                    (∑ i : Fin d, (Y i).toMatrix p₁ p₂ * M i q₁ q₂) * Ω (p₂, q₂))
              = ∑ p₁ : Fin r, ∑ p₂ : Fin r, ∑ i : Fin d, (Y i).toMatrix p₁ p₂ * M i p₁ p₂ := by
                refine Finset.sum_congr rfl fun p₁ _ ↦ ?_; rw [Finset.sum_eq_single p₁]
                · simp only [Ω, ↓reduceIte, star_one, one_mul]
                  refine Finset.sum_congr rfl fun p₂ _ ↦ ?_; rw [Finset.sum_eq_single p₂]
                  · simp
                  · intro q₂ _ hq₂; simp [hq₂.symm]
                  · intro h; exact False.elim (h (Finset.mem_univ p₂))
                · intro q₁ _ hq₁; simp [Ω, hq₁.symm]
                · intro h; exact False.elim (h (Finset.mem_univ p₁))
            _ = ∑ i : Fin d, ∑ p₁ : Fin r, ∑ p₂ : Fin r, (Y i).toMatrix p₁ p₂ * M i p₁ p₂ :=
                (Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm).trans Finset.sum_comm
            _ = ∑ i : Fin d, ((Y i).toMatrix * (M i)ᵀ).trace :=
                Finset.sum_congr rfl fun i _ ↦ by simp [Matrix.trace, Matrix.diag, Matrix.mul_apply]
        rw [hsum_c, Complex.re_sum, PiLp.inner_apply]; refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [Matrix.HermFrobenius.inner_eq_re_trace_mul]; simp [MF]
      linarith
    change e.symm MF ∈ smallestOverCone Cstar hCstar r at hMF_mem
    rw [mem_smallestOverCone_iff, mem_smallestOverSet_iff] at hMF_mem
    obtain ⟨m, y, P, hy, hP, hMF_eq⟩ := hMF_mem
    refine ⟨m, y, fun x ↦ ⟨fun hx j ↦ ?_, fun hx ↦ ?_⟩⟩
    · rw [real_inner_comm]; exact ProperCone.mem_innerDual.mp (hy j) hx
    · rw [← hC_eq, ProperCone.mem_spectrahedralCone_iff,
        ← posSemidef_transpose_iff (isHermitian_sum_ofReal_smul x.ofLp M hM)]
      have htr_eq : (∑ i : Fin d, (x.ofLp i : ℂ) • M i)ᵀ =
          ∑ j : Fin m, inner ℝ (y j) x • P j := by
        have h1 : (∑ i : Fin d, (x.ofLp i : ℂ) • M i)ᵀ =
            ∑ i : Fin d, (x.ofLp i : ℂ) • (M i)ᵀ := by ext p q; simp [Matrix.sum_apply]
        have hMi (i : Fin d) : (M i)ᵀ = ∑ j : Fin m, ((y j).ofLp i : ℂ) • P j := by
          simpa [e, MF] using hMF_eq i
        rw [h1]; simp_rw [hMi, Finset.smul_sum]; rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun j _ ↦ ?_; ext p q
        simp only [Matrix.sum_apply, Matrix.smul_apply, Complex.real_smul, smul_eq_mul,
          PiLp.inner_apply, RCLike.inner_apply, RCLike.conj_to_real, Complex.ofReal_sum,
          Complex.ofReal_mul, Finset.sum_mul]
        exact Finset.sum_congr rfl fun _ _ ↦ by ring
      rw [htr_eq]
      exact Finset.sum_induction (fun j ↦ inner ℝ (y j) x • P j) Matrix.PosSemidef
        (fun _ _ h₁ h₂ ↦ h₁.add h₂) Matrix.PosSemidef.zero fun j _ ↦ (hP j).smul (hx j)
  · rintro ⟨k, f, hf⟩; rw [largestOver_eq_diagonal_freeSpectrahedron C hC hf]
    exact isFreeSpectrahedron_freeSpectrahedron _ _ _

end LargestOverPolyhedral

/-! ### Section 2: Simplicial Cones and `smallestOver` -/

section SmallestOverSimplex

/-- Over any simplex cone `C ⊆ EuclideanSpace ℝ (Fin d)`, the smallest and largest abstract
operator systems coincide: `smallestOver C hC = largestOver C hC`. -/
theorem smallestOver_eq_largestOver_of_isSimplexCone {d : ℕ}
    (C : ProperCone ℝ (EuclideanSpace ℝ (Fin d))) (hC : C.IsRegular) (hsimp : C.IsSimplexCone) :
    smallestOver C hC = largestOver C hC := by
  refine le_antisymm (smallestOver_le_largestOver C hC) ?_
  obtain ⟨b, hCb⟩ := (ProperCone.isSimplexCone_iff_exists_basis C).mp hsimp
  let f : Fin d → EuclideanSpace ℝ (Fin d) := fun j ↦
    (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d))).symm (b.coord j).toContinuousLinearMap
  have hinner_f (j : Fin d) (x : EuclideanSpace ℝ (Fin d)) : inner ℝ (f j) x = b.coord j x := by
    simp [f, InnerProductSpace.toDual_symm_apply]
  have hf_mem (x : EuclideanSpace ℝ (Fin d)) (hx : x ∈ C) (j : Fin d) : 0 ≤ inner ℝ (f j) x := by
    rw [hCb, ProperCone.mem_fgSpan_iff] at hx
    obtain ⟨lam, hlam, rfl⟩ := hx
    rw [hinner_f, map_sum, Finset.sum_eq_single j]
    · simpa using hlam j
    · intro k _ hk; simp [hk]
    · intro hj; exact False.elim (hj (Finset.mem_univ j))
  intro s A hA
  rw [mem_largestOver_cone_iff] at hA
  rw [mem_smallestOver_cone_iff, mem_smallestOverSet_iff]
  let P : Fin d → Matrix (Fin s) (Fin s) ℂ := fun j ↦
    ∑ k : Fin d, ((f j).ofLp k : ℂ) • (coordHermMatrixEquiv d s A k : Matrix (Fin s) (Fin s) ℂ)
  have hP_psd (j : Fin d) : (P j).PosSemidef := by
    rw [posSemidef_iff_forall_re_dotProduct_nonneg (isHermitian_linear_comb_coord A (f j))]
    intro v; rw [← inner_quadVec_eq_re_dotProduct A (f j) v]; exact hf_mem _ (hA v) j
  refine ⟨d, b, P, fun j ↦ hCb ▸ ProperCone.gen_mem_fgSpan b j, hP_psd, fun i ↦ ?_⟩
  have hdelta (k i : Fin d) :
      ∑ j : Fin d, ((b j).ofLp i : ℂ) * ((f j).ofLp k : ℂ) = if k = i then 1 else 0 := by
    have hsum_r : ∑ j : Fin d, (f j).ofLp k * (b j).ofLp i = if k = i then (1 : ℝ) else 0 := by
      let ek : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single k (1 : ℝ)
      have hek := congrFun (congrArg WithLp.ofLp (b.sum_repr ek)) i
      rw [WithLp.ofLp_sum, Finset.sum_apply] at hek
      have hfk (j : Fin d) : b.repr ek j = (f j).ofLp k := by
        change b.coord j ek = (f j).ofLp k
        rw [← hinner_f j ek, PiLp.inner_apply, Finset.sum_eq_single k]
        · simp [ek]
        · intro l _ hl; simp [ek, hl]
        · intro hk; exact False.elim (hk (Finset.mem_univ k))
      simpa [ek, hfk, Pi.single_apply, eq_comm] using hek
    have hsum_c := congrArg (Complex.ofReal : ℝ → ℂ) hsum_r
    rw [Complex.ofReal_sum] at hsum_c
    refine (Finset.sum_congr rfl fun j _ ↦ ?_).trans (by rw [hsum_c]; split_ifs <;> simp)
    rw [← Complex.ofReal_mul, mul_comm]
  ext p q; symm
  simp only [P, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum, ← mul_assoc]
  rw [Finset.sum_comm]
  refine (Finset.sum_congr rfl fun k _ ↦ by rw [← Finset.sum_mul, hdelta k i]).trans ?_
  rw [Finset.sum_eq_single i]
  · simp
  · intro k _ hk; simp [hk]
  · intro hi; exact False.elim (hi (Finset.mem_univ i))

end SmallestOverSimplex

end OperatorSystemOrder

namespace ProperCone

/-- Over any simplex cone `C ⊆ EuclideanSpace ℝ (Fin d)`, the smallest abstract operator system
`OperatorSystemOrder.smallestOver C hC` is a free spectrahedron. -/
theorem IsSimplexCone.isFreeSpectrahedron_smallestOver {d : ℕ}
    {C : ProperCone ℝ (EuclideanSpace ℝ (Fin d))} (hsimp : C.IsSimplexCone)
    {hC : C.IsRegular} :
    (OperatorSystemOrder.smallestOver C hC).IsFreeSpectrahedron := by
  rw [OperatorSystemOrder.smallestOver_eq_largestOver_of_isSimplexCone C hC hsimp,
    OperatorSystemOrder.isFreeSpectrahedron_largestOver_iff_isPolyhedralCone]
  exact hsimp.isPolyhedralCone

end ProperCone

namespace OperatorSystemOrder

section SmallestOverSimplexIff

private lemma exists_fgSpan_face_decomp {d m : ℕ}
    (C : ProperCone ℝ (EuclideanSpace ℝ (Fin d)))
    {c : Fin m → EuclideanSpace ℝ (Fin d)} (hC_eq : C = ProperCone.fgSpan c)
    {mh : EuclideanSpace ℝ (Fin d)}
    (hmh : mh ∈ ProperCone.innerDual (C : Set (EuclideanSpace ℝ (Fin d))))
    {x : EuclideanSpace ℝ (Fin d)} (hxC : x ∈ C) (hx0 : inner ℝ mh x = 0) :
    ∃ lam : Fin m → ℝ, (∀ j, 0 ≤ lam j) ∧
      (∀ j, inner ℝ mh (c j) ≠ 0 → lam j = 0) ∧ ∑ j, lam j • c j = x := by
  rw [hC_eq, ProperCone.mem_fgSpan_iff] at hxC
  obtain ⟨lam, hlam, hsum⟩ := hxC
  have hc_nn (j : Fin m) : 0 ≤ inner ℝ mh (c j) := by
    rw [real_inner_comm]
    exact ProperCone.mem_innerDual.mp hmh (hC_eq ▸ ProperCone.gen_mem_fgSpan c j)
  have h0 : ∑ j : Fin m, lam j * inner ℝ mh (c j) = 0 := by
    rw [← hsum, inner_sum] at hx0; simpa [real_inner_smul_right] using hx0
  refine ⟨lam, hlam, fun j hj ↦ ?_, hsum⟩
  have hmul0 := (Finset.sum_eq_zero_iff_of_nonneg fun j' _ ↦
    mul_nonneg (hlam j') (hc_nn j')).mp h0 j (Finset.mem_univ j)
  exact (mul_eq_zero.mp hmul0).resolve_right hj

private lemma exists_facet_comap_of_isPolyhedralCone {d : ℕ} (hd : 1 ≤ d)
    (C : ProperCone ℝ (EuclideanSpace ℝ (Fin d))) (hC : C.IsRegular) (hpoly : C.IsPolyhedralCone) :
    ∃ (m_pos : EuclideanSpace ℝ (Fin d))
      (ι : EuclideanSpace ℝ (Fin (d - 1)) →L[ℝ] EuclideanSpace ℝ (Fin d)),
      m_pos ∈ ProperCone.innerDual (C : Set (EuclideanSpace ℝ (Fin d))) ∧ m_pos ≠ 0 ∧
        LinearMap.range ι.toLinearMap =
          Submodule.span ℝ {x ∈ (C : Set (EuclideanSpace ℝ (Fin d))) | inner ℝ m_pos x = 0} ∧
        Module.finrank ℝ
          (Submodule.span ℝ {x ∈ (C : Set (EuclideanSpace ℝ (Fin d))) | inner ℝ m_pos x = 0}) =
          d - 1 ∧
        (∀ w₁ w₂ : EuclideanSpace ℝ (Fin (d - 1)), inner ℝ (ι w₁) (ι w₂) = inner ℝ w₁ w₂) ∧
        (C.comap ι).IsRegular ∧ (C.comap ι).IsPolyhedralCone ∧
        ∀ hCF : (C.comap ι).IsRegular, (smallestOver C hC).IsFreeSpectrahedron →
          (smallestOver (C.comap ι) hCF).IsFreeSpectrahedron := by
  let Cstar := ProperCone.innerDual (C : Set (EuclideanSpace ℝ (Fin d)))
  have hCstar_poly : Cstar.IsPolyhedralCone := (ProperCone.isPolyhedralCone_dual_iff C).mpr hpoly
  obtain ⟨x₀, hx₀_int⟩ := hC.isSolid
  have hdual_Cstar : ProperCone.innerDual (Cstar : Set (EuclideanSpace ℝ (Fin d))) = C :=
    C.innerDual_innerDual
  have hx₀_dual_int :
      x₀ ∈ interior (ProperCone.innerDual (Cstar : Set (EuclideanSpace ℝ (Fin d))) :
        Set (EuclideanSpace ℝ (Fin d))) := by
    rw [hdual_Cstar]; exact hx₀_int
  obtain ⟨k, f, hCstar_eq, hf_x₀, _, _, hf_exp⟩ :=
    ProperCone.exists_minimal_normalized_fgSpan Cstar hCstar_poly hx₀_dual_int
  have hC_iff (x : EuclideanSpace ℝ (Fin d)) : x ∈ C ↔ ∀ l : Fin k, 0 ≤ inner ℝ (f l) x := by
    rw [← hdual_Cstar, hCstar_eq, ProperCone.mem_innerDual_fgSpan_iff]
  have hk_pos : 1 ≤ k := by
    by_contra hk0; have hk_zero : k = 0 := by omega
    subst hk_zero
    have htop : (C : Set (EuclideanSpace ℝ (Fin d))) = Set.univ := by ext x; simp [hC_iff]
    let e0 : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single ⟨0, hd⟩ (1 : ℝ)
    have he0_ne : e0 ≠ 0 := fun h0 ↦ by
      have := congrFun (congrArg WithLp.ofLp h0) ⟨0, hd⟩; simp [e0] at this
    exact he0_ne (hC.isSalient (by change e0 ∈ (C : Set _); rw [htop]; trivial)
      (by change -e0 ∈ (C : Set _); rw [htop]; trivial))
  let l₀ : Fin k := ⟨0, hk_pos⟩
  let m_pos : EuclideanSpace ℝ (Fin d) := f l₀
  have hm_pos_mem : m_pos ∈ Cstar := hCstar_eq ▸ ProperCone.gen_mem_fgSpan f l₀
  have hm_pos_ne : m_pos ≠ 0 := fun h0 ↦ by have h1 := hf_x₀ l₀; simp [m_pos, h0] at h1
  obtain ⟨y₀, hy₀_dual, hy₀_zero, hy₀_pos⟩ := hf_exp l₀
  have hy₀_C : y₀ ∈ C := hdual_Cstar ▸ hy₀_dual
  let Fset : Set (EuclideanSpace ℝ (Fin d)) := {x ∈ (C : Set _) | inner ℝ m_pos x = 0}
  let S : Submodule ℝ (EuclideanSpace ℝ (Fin d)) := Submodule.span ℝ Fset
  have hy₀_F : y₀ ∈ Fset := ⟨hy₀_C, by rw [real_inner_comm]; exact hy₀_zero⟩
  have hS_eq : S = (ℝ ∙ m_pos)ᗮ := by
    refine le_antisymm (Submodule.span_le.mpr fun x hx ↦
      Submodule.mem_orthogonal_singleton_iff_inner_right.mpr hx.2) fun z hz ↦ ?_
    have hz_orth : inner ℝ m_pos z = 0 := Submodule.mem_orthogonal_singleton_iff_inner_right.mp hz
    let Sl := Finset.univ.erase l₀
    have hex_δ : ∃ δ : ℝ, 0 < δ ∧ ∀ l ∈ Sl, 0 ≤ inner ℝ (f l) (y₀ + δ • z) := by
      by_cases hSl : Sl.Nonempty
      · obtain ⟨l_min, hl_min_mem, hl_min⟩ := Sl.exists_min_image (fun l ↦ inner ℝ y₀ (f l)) hSl
        let μ₀ : ℝ := inner ℝ y₀ (f l_min)
        have hμ₀_pos : 0 < μ₀ := hy₀_pos l_min (Finset.mem_erase.mp hl_min_mem).1
        let Mz : ℝ := 1 + ∑ l : Fin k, |inner ℝ (f l) z|
        have hMz_pos : 0 < Mz := by
          have := Finset.sum_nonneg fun l (_ : l ∈ Finset.univ) ↦ abs_nonneg (inner ℝ (f l) z)
          dsimp only [Mz]; linarith
        let δ : ℝ := μ₀ / Mz
        refine ⟨δ, div_pos hμ₀_pos hMz_pos, fun l hl ↦ ?_⟩
        have hle_Mz : |inner ℝ (f l) z| ≤ Mz := by
          have := Finset.single_le_sum (f := fun l' ↦ |inner ℝ (f l') z|)
            (fun _ _ ↦ abs_nonneg _) (Finset.mem_univ l)
          dsimp only [Mz]; linarith
        have hprod : δ * |inner ℝ (f l) z| ≤ μ₀ := by
          dsimp only [δ]; rw [div_mul_eq_mul_div, div_le_iff₀ hMz_pos]
          exact mul_le_mul_of_nonneg_left hle_Mz hμ₀_pos.le
        have hfl_y₀ : μ₀ ≤ inner ℝ (f l) y₀ := by rw [real_inner_comm]; exact hl_min l hl
        have hmul_ge : -(δ * |inner ℝ (f l) z|) ≤ δ * inner ℝ (f l) z := by
          have := mul_le_mul_of_nonneg_left (neg_abs_le (inner ℝ (f l) z))
            (div_pos hμ₀_pos hMz_pos).le
          linarith
        rw [inner_add_right, real_inner_smul_right]; linarith
      · exact ⟨1, zero_lt_one, fun l hl ↦ False.elim (hSl ⟨l, hl⟩)⟩
    obtain ⟨δ, hδ_pos, hδ⟩ := hex_δ
    have hmem_F : y₀ + δ • z ∈ Fset := by
      refine ⟨(hC_iff _).mpr fun l ↦ ?_, ?_⟩
      · by_cases hl : l = l₀
        · subst hl
          rw [inner_add_right, real_inner_smul_right, hy₀_F.2, hz_orth, mul_zero, add_zero]
        · exact hδ l (Finset.mem_erase.mpr ⟨hl, Finset.mem_univ l⟩)
      · rw [inner_add_right, real_inner_smul_right, hy₀_F.2, hz_orth, mul_zero, add_zero]
    have hsub_mem : δ • z ∈ S := by
      rw [show δ • z = (y₀ + δ • z) - y₀ by abel]
      exact S.sub_mem (Submodule.subset_span hmem_F) (Submodule.subset_span hy₀_F)
    simpa [smul_smul, inv_mul_cancel₀ hδ_pos.ne'] using S.smul_mem δ⁻¹ hsub_mem
  have hfin_S : Module.finrank ℝ S = d - 1 := by
    have hsum := (ℝ ∙ m_pos).finrank_add_finrank_orthogonal
    rw [finrank_euclideanSpace_fin, finrank_span_singleton hm_pos_ne, ← hS_eq] at hsum; omega
  let bS : OrthonormalBasis (Fin (d - 1)) ℝ S :=
    (stdOrthonormalBasis ℝ S).reindex (finCongr hfin_S)
  let ι : EuclideanSpace ℝ (Fin (d - 1)) →L[ℝ] EuclideanSpace ℝ (Fin d) :=
    S.subtypeL.comp bS.repr.symm.toContinuousLinearEquiv.toContinuousLinearMap
  have hι_inner (w₁ w₂ : EuclideanSpace ℝ (Fin (d - 1))) :
      inner ℝ (ι w₁) (ι w₂) = inner ℝ w₁ w₂ := by
    change inner ℝ (bS.repr.symm w₁ : EuclideanSpace ℝ (Fin d))
      (bS.repr.symm w₂ : EuclideanSpace ℝ (Fin d)) = inner ℝ w₁ w₂
    rw [← Submodule.coe_inner S]; exact bS.repr.symm.inner_map_map w₁ w₂
  have hι_inj : Function.Injective ι := fun w₁ w₂ hw ↦ by
    have h0 : inner ℝ (w₁ - w₂) (w₁ - w₂) = 0 := by
      rw [← hι_inner, map_sub, hw, sub_self, inner_zero_left]
    exact sub_eq_zero.mp (inner_self_eq_zero.mp h0)
  have hι_range : LinearMap.range ι.toLinearMap = S := by
    ext x; simp only [LinearMap.mem_range, ContinuousLinearMap.coe_coe]
    exact ⟨fun ⟨w, hw⟩ ↦ hw ▸ (bS.repr.symm w).property, fun hx ↦ ⟨bS.repr ⟨x, hx⟩, by simp [ι]⟩⟩
  have hCF_reg : (C.comap ι).IsRegular := by
    refine ⟨hC.isSalient.comap_of_injective hι_inj, ?_⟩
    let w₀ : EuclideanSpace ℝ (Fin (d - 1)) := bS.repr ⟨y₀, Submodule.subset_span hy₀_F⟩
    let U : Set (EuclideanSpace ℝ (Fin (d - 1))) :=
      ⋂ l ∈ Finset.univ.erase l₀, {w | 0 < inner ℝ (f l) (ι w)}
    have hU_open : IsOpen U := isOpen_biInter_finset fun l _ ↦
      isOpen_lt continuous_const (((innerSL ℝ (f l)).continuous).comp ι.continuous)
    have hw₀_U : w₀ ∈ U := Set.mem_iInter₂.mpr fun l hl ↦ by
      have hιw₀ : ι w₀ = y₀ := by simp [ι, w₀]
      change 0 < inner ℝ (f l) (ι w₀); rw [hιw₀, real_inner_comm]
      exact hy₀_pos l (Finset.mem_erase.mp hl).1
    have hU_sub : U ⊆ (C.comap ι : Set (EuclideanSpace ℝ (Fin (d - 1)))) := fun w hw ↦ by
      rw [SetLike.mem_coe, ProperCone.mem_comap, hC_iff]; intro l
      by_cases hl : l = l₀
      · subst hl; have hmem : ι w ∈ (ℝ ∙ m_pos)ᗮ := hS_eq ▸ (bS.repr.symm w).property
        exact (Submodule.mem_orthogonal_singleton_iff_inner_right.mp hmem).ge
      · exact (Set.mem_iInter₂.mp hw l (Finset.mem_erase.mpr ⟨hl, Finset.mem_univ l⟩)).le
    exact ⟨w₀, mem_interior.mpr ⟨U, hU_sub, hU_open, hw₀_U⟩⟩
  have hCF_poly : (C.comap ι).IsPolyhedralCone :=
    ⟨k, fun l ↦ ι.adjoint (f l), fun w ↦ by
      rw [ProperCone.mem_comap, hC_iff]
      exact forall_congr' fun _ ↦ by rw [ContinuousLinearMap.adjoint_inner_left]⟩
  refine ⟨m_pos, ι, hm_pos_mem, hm_pos_ne, hι_range, hfin_S, hι_inner, hCF_reg, hCF_poly,
    fun hCF hfree ↦ ?_⟩
  obtain ⟨r, M, hM, hRegM, _, _, _, heq⟩ := exists_eq_freeSpectrahedron_of_isFreeSpectrahedron hfree
  have hC_spec' : ProperCone.spectrahedralCone M hM = C := by
    rw [← levelOne_freeSpectrahedron M hM hRegM, ← heq, levelOne_smallestOver]
  let ea : Fin (d - 1) → EuclideanSpace ℝ (Fin d) := fun a ↦ ι (EuclideanSpace.single a (1 : ℝ))
  have hι_expand (w : EuclideanSpace ℝ (Fin (d - 1))) :
      ι w = ∑ a : Fin (d - 1), w.ofLp a • ea a := by
    conv_lhs => rw [show w = ∑ a : Fin (d - 1), w.ofLp a • EuclideanSpace.single a (1 : ℝ) from
      (WithLp.ext_iff 2).mpr (funext fun a ↦ by simp [Pi.single_apply])]
    simp [map_sum, map_smul, ea]
  let MF : Fin (d - 1) → Matrix (Fin r) (Fin r) ℂ :=
    fun a ↦ ∑ i : Fin d, ((ea a).ofLp i : ℂ) • M i
  have hMF (a : Fin (d - 1)) : (MF a).IsHermitian := isHermitian_sum_ofReal_smul (ea a).ofLp M hM
  have hCF_spec : ProperCone.spectrahedralCone MF hMF = C.comap ι := by
    ext w; rw [ProperCone.mem_spectrahedralCone_iff, ProperCone.mem_comap, ← hC_spec',
      ProperCone.mem_spectrahedralCone_iff]
    have hsum_eq : (∑ a : Fin (d - 1), (w.ofLp a : ℂ) • MF a) =
        ∑ i : Fin d, ((ι w).ofLp i : ℂ) • M i := by
      simp only [MF, Finset.smul_sum]; rw [Finset.sum_comm, hι_expand w]
      refine Finset.sum_congr rfl fun i _ ↦ ?_; ext p₁ p₂
      simp only [WithLp.ofLp_sum, Finset.sum_apply, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul,
        Complex.ofReal_sum, Complex.ofReal_mul, Matrix.sum_apply, Matrix.smul_apply,
        Finset.sum_mul]
      exact Finset.sum_congr rfl fun _ _ ↦ by ring
    rw [hsum_eq]
  let hRegMF : (ProperCone.spectrahedralCone MF hMF).IsRegular := hCF_spec.symm ▸ hCF
  suffices hsml_eq : smallestOver (C.comap ι) hCF = freeSpectrahedron MF hMF hRegMF by
    rw [hsml_eq]; exact isFreeSpectrahedron_freeSpectrahedron MF hMF hRegMF
  apply ext_of_one_le; intro s _; ext B
  let liftB : selfAdjoint (Matrix (Fin s) (Fin s) (EuclideanSpace ℂ (Fin d))) :=
    (coordHermMatrixEquiv d s).symm fun i ↦
      ⟨∑ a : Fin (d - 1), ((ea a).ofLp i : ℂ) •
        (coordHermMatrixEquiv (d - 1) s B a : Matrix (Fin s) (Fin s) ℂ), by
        rw [selfAdjoint.mem_iff, Matrix.star_eq_conjTranspose]
        exact isHermitian_sum_ofReal_smul (fun a ↦ (ea a).ofLp i) _ fun a ↦
          Matrix.isHermitian_iff_isSelfAdjoint.mpr (coordHermMatrixEquiv (d - 1) s B a).prop⟩
  have hliftB_coord (i : Fin d) :
      (coordHermMatrixEquiv d s liftB i : Matrix (Fin s) (Fin s) ℂ) =
        ∑ a : Fin (d - 1), ((ea a).ofLp i : ℂ) •
          (coordHermMatrixEquiv (d - 1) s B a : Matrix (Fin s) (Fin s) ℂ) := by
    change (coordHermMatrixEquiv d s ((coordHermMatrixEquiv d s).symm _) i :
      Matrix (Fin s) (Fin s) ℂ) = _
    rw [ContinuousLinearEquiv.apply_symm_apply]
  have hfree_iff : B ∈ (freeSpectrahedron MF hMF hRegMF).cone s ↔
      liftB ∈ (freeSpectrahedron M hM hRegM).cone s := by
    rw [mem_freeSpectrahedron_cone_iff, mem_freeSpectrahedron_cone_iff,
      Matrix.mem_freeSpectrahedralSet_iff, Matrix.mem_freeSpectrahedralSet_iff]
    have hkr_eq : (∑ a : Fin (d - 1),
        (coordHermMatrixEquiv (d - 1) s B a : Matrix (Fin s) (Fin s) ℂ) ⊗ₖ MF a) =
        ∑ i : Fin d, (coordHermMatrixEquiv d s liftB i : Matrix (Fin s) (Fin s) ℂ) ⊗ₖ M i := by
      simp_rw [hliftB_coord]; ext ⟨p₁, k₁⟩ ⟨p₂, k₂⟩
      simp only [MF, Matrix.sum_apply, Matrix.kroneckerMap_apply, Matrix.smul_apply, smul_eq_mul,
        Finset.mul_sum, Finset.sum_mul]
      exact Finset.sum_comm.trans <|
        Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
    rw [hkr_eq]
  rw [hfree_iff, ← heq, mem_smallestOver_cone_iff, mem_smallestOver_cone_iff,
    mem_smallestOverSet_iff, mem_smallestOverSet_iff]
  constructor
  · rintro ⟨m', cw, P, hcw, hP, hB_eq⟩
    refine ⟨m', fun q ↦ ι (cw q), P, fun q ↦ ProperCone.mem_comap.mp (hcw q), hP, fun i ↦ ?_⟩
    rw [hliftB_coord i]; simp_rw [hB_eq, Finset.smul_sum, hι_expand]; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun q _ ↦ ?_; ext p₁ p₂
    simp only [WithLp.ofLp_sum, Finset.sum_apply, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul,
      Complex.ofReal_sum, Complex.ofReal_mul, Matrix.sum_apply, Matrix.smul_apply, Finset.sum_mul]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  · rintro ⟨m', cx, P, hcx, hP, hlift_eq⟩
    have hm_ea (a : Fin (d - 1)) : inner ℝ m_pos (ea a) = 0 := by
      have hmem : ea a ∈ (ℝ ∙ m_pos)ᗮ := hS_eq ▸ (bS.repr.symm _).property
      exact Submodule.mem_orthogonal_singleton_iff_inner_right.mp hmem
    have hm_sum : ∑ q : Fin m', inner ℝ m_pos (cx q) • P q = 0 := by
      have h1 : ∑ i : Fin d, (m_pos.ofLp i : ℂ) •
          (coordHermMatrixEquiv d s liftB i : Matrix (Fin s) (Fin s) ℂ) = 0 := by
        simp_rw [hliftB_coord, Finset.smul_sum]; rw [Finset.sum_comm]
        refine Finset.sum_eq_zero fun a _ ↦ ?_
        have hzero : ∑ i : Fin d, (m_pos.ofLp i : ℂ) * ((ea a).ofLp i : ℂ) = 0 := by
          have hr : ∑ i : Fin d, m_pos.ofLp i * (ea a).ofLp i = 0 := by
            simpa [PiLp.inner_apply, mul_comm] using hm_ea a
          simpa [Complex.ofReal_sum, Complex.ofReal_mul] using
            congrArg (Complex.ofReal : ℝ → ℂ) hr
        ext p₁ p₂
        simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, ← mul_assoc,
          ← Finset.sum_mul, hzero, zero_mul, Matrix.zero_apply]
      have h2 : (∑ i : Fin d, (m_pos.ofLp i : ℂ) •
          (coordHermMatrixEquiv d s liftB i : Matrix (Fin s) (Fin s) ℂ)) =
          ∑ q : Fin m', inner ℝ m_pos (cx q) • P q := by
        simp_rw [hlift_eq, Finset.smul_sum]; rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun q _ ↦ ?_; ext p₁ p₂
        simp only [Matrix.sum_apply, Matrix.smul_apply, Complex.real_smul, smul_eq_mul,
          PiLp.inner_apply, RCLike.inner_apply, RCLike.conj_to_real, Complex.ofReal_sum,
          Complex.ofReal_mul, Finset.sum_mul]
        exact Finset.sum_congr rfl fun _ _ ↦ by ring
      exact h2.symm.trans h1
    have hterm_zero (q : Fin m') (hq : inner ℝ m_pos (cx q) ≠ 0) : P q = 0 := by
      apply eq_zero_of_forall_hermitian_quad_re_zero (hP q).isHermitian; intro v
      have hv_sum : ∑ q' : Fin m', inner ℝ m_pos (cx q') * (star v ⬝ᵥ (P q' *ᵥ v)).re = 0 := by
        have h0 : (star v ⬝ᵥ
            ((∑ q' : Fin m', (inner ℝ m_pos (cx q') : ℂ) • P q') *ᵥ v)).re = 0 := by
          have hsm : (∑ q' : Fin m', (inner ℝ m_pos (cx q') : ℂ) • P q') = 0 := by
            simpa [Complex.real_smul] using hm_sum
          rw [hsm]; simp
        rwa [re_dotProduct_sum_ofReal_smul] at h0
      have hmul0 := (Finset.sum_eq_zero_iff_of_nonneg fun q' _ ↦
        mul_nonneg (by rw [real_inner_comm]; exact ProperCone.mem_innerDual.mp hm_pos_mem (hcx q'))
          ((hP q').re_dotProduct_nonneg v)).mp hv_sum q (Finset.mem_univ q)
      exact (mul_eq_zero.mp hmul0).resolve_left hq
    let cw : Fin m' → EuclideanSpace ℝ (Fin (d - 1)) := fun q ↦
      if hq : inner ℝ m_pos (cx q) = 0 then
        bS.repr ⟨cx q, Submodule.subset_span ⟨hcx q, hq⟩⟩
      else 0
    have hcw_mem (q : Fin m') : cw q ∈ C.comap ι := by
      dsimp only [cw]; split_ifs with hq
      · rw [ProperCone.mem_comap]
        have hι_eq : ι (bS.repr ⟨cx q, Submodule.subset_span ⟨hcx q, hq⟩⟩) = cx q := by simp [ι]
        rw [hι_eq]; exact hcx q
      · exact (C.comap ι).zero_mem
    have hι_cw_P (q : Fin m') (i : Fin d) :
        ((ι (cw q)).ofLp i : ℂ) • P q = ((cx q).ofLp i : ℂ) • P q := by
      dsimp only [cw]; split_ifs with hq
      · have hι_eq : ι (bS.repr ⟨cx q, Submodule.subset_span ⟨hcx q, hq⟩⟩) = cx q := by simp [ι]
        rw [hι_eq]
      · rw [hterm_zero q hq, smul_zero, smul_zero]
    refine ⟨m', cw, P, hcw_mem, hP, fun a₀ ↦ ?_⟩
    have hea_orth (a₁ a₂ : Fin (d - 1)) :
        ∑ i : Fin d, ((ea a₁).ofLp i : ℂ) * ((ea a₂).ofLp i : ℂ) = if a₁ = a₂ then 1 else 0 := by
      have h1 : inner ℝ (ea a₁) (ea a₂) =
          inner ℝ (EuclideanSpace.single a₁ (1 : ℝ)) (EuclideanSpace.single a₂ (1 : ℝ)) :=
        hι_inner _ _
      have h2 : inner ℝ (EuclideanSpace.single a₁ (1 : ℝ))
          (EuclideanSpace.single a₂ (1 : ℝ)) = if a₁ = a₂ then (1 : ℝ) else 0 := by
        rw [PiLp.inner_apply, Finset.sum_eq_single a₁]
        · by_cases h : a₁ = a₂ <;> simp [h]
        · intro b _ hb; simp [hb]
        · intro ha; exact False.elim (ha (Finset.mem_univ a₁))
      have hr : ∑ i : Fin d, (ea a₁).ofLp i * (ea a₂).ofLp i =
          if a₁ = a₂ then (1 : ℝ) else 0 := by
        have h12 := h1.trans h2; rw [PiLp.inner_apply] at h12
        refine (Finset.sum_congr rfl fun i _ ↦ ?_).trans h12
        simp only [RCLike.inner_apply, RCLike.conj_to_real]; exact mul_comm _ _
      have hc := congrArg (Complex.ofReal : ℝ → ℂ) hr; rw [Complex.ofReal_sum] at hc
      refine (Finset.sum_congr rfl fun i _ ↦ (Complex.ofReal_mul _ _).symm).trans ?_
      rw [hc]; split_ifs <;> simp
    have hproj_lhs : ∑ i : Fin d, ((ea a₀).ofLp i : ℂ) •
        (coordHermMatrixEquiv d s liftB i : Matrix (Fin s) (Fin s) ℂ) =
        (coordHermMatrixEquiv (d - 1) s B a₀ : Matrix (Fin s) (Fin s) ℂ) := by
      simp_rw [hliftB_coord, Finset.smul_sum]; rw [Finset.sum_comm]; ext p₁ p₂
      simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, ← mul_assoc, ← Finset.sum_mul,
        hea_orth]
      rw [Finset.sum_eq_single a₀]
      · simp
      · intro a _ ha; simp [ha.symm]
      · intro ha; exact False.elim (ha (Finset.mem_univ a₀))
    rw [← hproj_lhs]; simp_rw [hlift_eq, ← hι_cw_P, Finset.smul_sum]; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun q _ ↦ ?_
    have hproj_cw : ∑ i : Fin d, ((ea a₀).ofLp i : ℂ) * ((ι (cw q)).ofLp i : ℂ) =
        ((cw q).ofLp a₀ : ℂ) := by
      rw [hι_expand (cw q)]
      simp only [WithLp.ofLp_sum, Finset.sum_apply, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul,
        Complex.ofReal_sum, Complex.ofReal_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      have hstep : (∑ a : Fin (d - 1), ∑ i : Fin d,
          ((ea a₀).ofLp i : ℂ) * (((cw q).ofLp a : ℂ) * ((ea a).ofLp i : ℂ))) =
          ∑ a : Fin (d - 1), ((cw q).ofLp a : ℂ) *
            ∑ i : Fin d, ((ea a₀).ofLp i : ℂ) * ((ea a).ofLp i : ℂ) :=
        Finset.sum_congr rfl fun a _ ↦ by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ mul_left_comm _ _ _
      rw [hstep]; simp_rw [hea_orth]; rw [Finset.sum_eq_single a₀]
      · simp
      · intro a _ ha; simp [ha.symm]
      · intro ha; exact False.elim (ha (Finset.mem_univ a₀))
    ext p₁ p₂
    simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, ← mul_assoc, ← Finset.sum_mul,
      hproj_cw]

private lemma card_facet_generators_le_of_isSimplexCone {d m : ℕ}
    (C : ProperCone ℝ (EuclideanSpace ℝ (Fin d)))
    {c : Fin m → EuclideanSpace ℝ (Fin d)} (hC_eq : C = ProperCone.fgSpan c)
    (hc_min : ∀ j₀ : Fin m, c j₀ ∉ ProperCone.fgSpan (fun k : {k : Fin m // k ≠ j₀} ↦ c k.val))
    {m_pos : EuclideanSpace ℝ (Fin d)}
    (hm_pos : m_pos ∈ ProperCone.innerDual (C : Set (EuclideanSpace ℝ (Fin d))))
    {ι : EuclideanSpace ℝ (Fin (d - 1)) →L[ℝ] EuclideanSpace ℝ (Fin d)}
    (hι_inj : Function.Injective ι)
    (hι_range : LinearMap.range ι.toLinearMap =
      Submodule.span ℝ {x ∈ (C : Set (EuclideanSpace ℝ (Fin d))) | inner ℝ m_pos x = 0})
    (hsimpF : (C.comap ι).IsSimplexCone) :
    (Finset.univ.filter fun j : Fin m ↦ inner ℝ m_pos (c j) = 0).card ≤ d - 1 := by
  let Ipos := Finset.univ.filter fun j : Fin m ↦ inner ℝ m_pos (c j) = 0
  have hc_in_range (j : Ipos) : ∃ w : EuclideanSpace ℝ (Fin (d - 1)), ι w = c j.val := by
    have hmem : c j.val ∈ Submodule.span ℝ
        {x ∈ (C : Set (EuclideanSpace ℝ (Fin d))) | inner ℝ m_pos x = 0} :=
      Submodule.subset_span ⟨hC_eq ▸ ProperCone.gen_mem_fgSpan c j.val,
        (Finset.mem_filter.mp j.property).2⟩
    rwa [← hι_range] at hmem
  choose cF hcF using hc_in_range
  have hcF_mem (j : Ipos) : cF j ∈ C.comap ι := by
    rw [ProperCone.mem_comap, hcF j]; exact hC_eq ▸ ProperCone.gen_mem_fgSpan c j.val
  have hCF_eq : C.comap ι = ProperCone.fgSpan cF := by
    ext w; rw [ProperCone.mem_comap, ProperCone.mem_fgSpan_iff]; constructor
    · intro hw
      have hιw_orth : inner ℝ m_pos (ι w) = 0 := by
        have hmem_S : ι w ∈ Submodule.span ℝ
            {x ∈ (C : Set (EuclideanSpace ℝ (Fin d))) | inner ℝ m_pos x = 0} := by
          rw [← hι_range]; exact ⟨w, rfl⟩
        exact Submodule.span_induction (fun x hx ↦ hx.2) (inner_zero_right m_pos)
          (fun _ _ _ _ h₁ h₂ ↦ by rw [inner_add_right, h₁, h₂, add_zero])
          (fun a _ _ hx ↦ by rw [real_inner_smul_right, hx, mul_zero]) hmem_S
      obtain ⟨lam, hlam, hlam_z, hsum⟩ := exists_fgSpan_face_decomp C hC_eq hm_pos hw hιw_orth
      refine ⟨fun j ↦ lam j.val, fun j ↦ hlam j.val, hι_inj ?_⟩
      rw [map_sum]; simp_rw [map_smul, hcF]
      rw [← hsum, (Finset.sum_subtype Ipos (fun _ ↦ Iff.rfl) (fun j ↦ lam j • c j)).symm]
      exact Finset.sum_subset (Finset.subset_univ _) fun j _ hj ↦ by
        simp [hlam_z j (by simpa [Ipos] using hj)]
    · rintro ⟨mu, hmu, rfl⟩; rw [map_sum]
      exact Submodule.sum_mem C.toSubmodule fun j _ ↦ by
        rw [map_smul, hcF j]; exact C.smul_mem (hC_eq ▸ ProperCone.gen_mem_fgSpan c j.val) (hmu j)
  obtain ⟨bF, hbF_eq⟩ := (ProperCone.isSimplexCone_iff_exists_basis (C.comap ι)).mp hsimpF
  have hbF_coord_nn (j : Ipos) (q : Fin (d - 1)) : 0 ≤ bF.coord q (cF j) := by
    have hmem : cF j ∈ ProperCone.fgSpan bF := hbF_eq ▸ hcF_mem j
    rw [ProperCone.mem_fgSpan_iff] at hmem; obtain ⟨lam, hlam, hsum⟩ := hmem
    rw [← hsum, map_sum, Finset.sum_eq_single q]
    · simpa using hlam q
    · intro q' _ hq'; simp [hq']
    · intro hq; exact False.elim (hq (Finset.mem_univ q))
  have hex_jp (p : Fin (d - 1)) :
      ∃ jp : Ipos, 0 < bF.coord p (cF jp) ∧ cF jp = (bF.coord p (cF jp)) • bF p := by
    have hmem : bF p ∈ ProperCone.fgSpan cF := by
      rw [← hCF_eq, hbF_eq]; exact ProperCone.gen_mem_fgSpan bF p
    rw [ProperCone.mem_fgSpan_iff] at hmem; obtain ⟨α, hα, hsum⟩ := hmem
    have hcoord_p : ∑ j : Ipos, α j * bF.coord p (cF j) = 1 := by
      simpa [map_sum] using congrArg (bF.coord p) hsum
    have hex_pos : ∃ jp : Ipos, 0 < α jp ∧ 0 < bF.coord p (cF jp) := by
      by_contra hall; push Not at hall
      have h0 : ∑ j : Ipos, α j * bF.coord p (cF j) ≤ 0 := Finset.sum_nonpos fun j _ ↦ by
        by_cases hαj : 0 < α j
        · exact mul_nonpos_of_nonneg_of_nonpos hαj.le (hall j hαj)
        · rw [le_antisymm (not_lt.mp hαj) (hα j), zero_mul]
      linarith
    obtain ⟨jp, hα_pos, hcp_pos⟩ := hex_pos; refine ⟨jp, hcp_pos, ?_⟩
    have hcoord_q (q : Fin (d - 1)) (hq : q ≠ p) : bF.coord q (cF jp) = 0 := by
      have hsum_q : ∑ j : Ipos, α j * bF.coord q (cF j) = 0 := by
        simpa [map_sum, hq.symm] using congrArg (bF.coord q) hsum
      have hmul0 := (Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦
        mul_nonneg (hα j) (hbF_coord_nn j q)).mp hsum_q jp (Finset.mem_univ jp)
      exact (mul_eq_zero.mp hmul0).resolve_left hα_pos.ne'
    conv_lhs => rw [← bF.sum_repr (cF jp)]
    rw [Finset.sum_eq_single p]
    · rfl
    · intro q _ hq; change (bF.coord q (cF jp)) • bF q = 0; rw [hcoord_q q hq, zero_smul]
    · intro hp; exact False.elim (hp (Finset.mem_univ p))
  choose jp hjp_pos hjp_eq using hex_jp
  have hsurj : Function.Surjective jp := by
    intro j₀; by_contra hnot; push Not at hnot
    have hmem_bF : cF j₀ ∈ ProperCone.fgSpan bF := hbF_eq ▸ hcF_mem j₀
    rw [ProperCone.mem_fgSpan_iff] at hmem_bF; obtain ⟨lam, hlam, hsum⟩ := hmem_bF
    have hbF_inv (p : Fin (d - 1)) : bF p = (bF.coord p (cF (jp p)))⁻¹ • cF (jp p) := by
      calc bF p = ((bF.coord p (cF (jp p)))⁻¹ * bF.coord p (cF (jp p))) • bF p := by
            rw [inv_mul_cancel₀ (hjp_pos p).ne', one_smul]
        _ = (bF.coord p (cF (jp p)))⁻¹ • cF (jp p) := by rw [mul_smul, ← hjp_eq p]
    have hcj₀_sum : c j₀.val =
        ∑ p : Fin (d - 1), (lam p * (bF.coord p (cF (jp p)))⁻¹) • c (jp p).val := by
      rw [← hcF j₀, ← hsum, map_sum]
      exact Finset.sum_congr rfl fun p _ ↦ by rw [hbF_inv p, smul_smul, map_smul, hcF (jp p)]
    refine hc_min j₀.val ?_; rw [ProperCone.mem_fgSpan_iff]
    have hne_p (p : Fin (d - 1)) : (jp p).val ≠ j₀.val := fun heq ↦ hnot p (Subtype.ext heq)
    let g : Fin (d - 1) → {k : Fin m // k ≠ j₀.val} := fun p ↦ ⟨(jp p).val, hne_p p⟩
    let μ : {k : Fin m // k ≠ j₀.val} → ℝ := fun k ↦
      ∑ p ∈ Finset.univ.filter (fun p ↦ g p = k), lam p * (bF.coord p (cF (jp p)))⁻¹
    refine ⟨μ, fun _ ↦ Finset.sum_nonneg fun p _ ↦
      mul_nonneg (hlam p) (inv_nonneg.mpr (hjp_pos p).le), ?_⟩
    simp_rw [μ, Finset.sum_smul]
    have hcongr : (∑ k : {k : Fin m // k ≠ j₀.val},
        ∑ p ∈ Finset.univ.filter (fun p ↦ g p = k),
          (lam p * (bF.coord p (cF (jp p)))⁻¹) • c k.val) =
        ∑ k : {k : Fin m // k ≠ j₀.val},
        ∑ p ∈ Finset.univ.filter (fun p ↦ g p = k),
          (lam p * (bF.coord p (cF (jp p)))⁻¹) • c (jp p).val :=
      Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ hp ↦ by
        rw [← Subtype.ext_iff.mp (Finset.mem_filter.mp hp).2]
    rw [hcongr, Finset.sum_fiberwise_of_maps_to (fun _ _ ↦ Finset.mem_univ _), ← hcj₀_sum]
  have hcard := Fintype.card_le_of_surjective jp hsurj
  rwa [Fintype.card_coe, Fintype.card_fin] at hcard

private lemma mulVec_eq_zero_of_posSemidef_add_sub {r : ℕ} {A B : Matrix (Fin r) (Fin r) ℂ}
    {ε : ℝ} (hε : 0 < ε) (hplus : (A + (ε : ℂ) • B).PosSemidef)
    (hminus : (A - (ε : ℂ) • B).PosSemidef) {z : Fin r → ℂ} (hz : A *ᵥ z = 0) : B *ᵥ z = 0 := by
  have hqp := hplus.dotProduct_mulVec_nonneg z; have hqm := hminus.dotProduct_mulVec_nonneg z
  rw [Matrix.add_mulVec, hz, zero_add] at hqp
  rw [Matrix.sub_mulVec, hz, zero_sub, dotProduct_neg] at hqm
  have hq0 : star z ⬝ᵥ ((A + (ε : ℂ) • B) *ᵥ z) = 0 := by
    rw [Matrix.add_mulVec, hz, zero_add]; exact le_antisymm (neg_nonneg.mp hqm) hqp
  have hsum0 := hplus.dotProduct_mulVec_zero_iff.mp hq0
  rw [Matrix.add_mulVec, hz, zero_add, Matrix.smul_mulVec] at hsum0
  exact (smul_eq_zero.mp hsum0).resolve_left (Complex.ofReal_ne_zero.mpr hε.ne')

private lemma exists_pos_orth_decomp_of_posSemidef {r : ℕ} {A : Matrix (Fin r) (Fin r) ℂ}
    (hA : A.PosSemidef) :
    ∃ cA > 0, ∀ u : EuclideanSpace ℂ (Fin r), ∃ u₀ u₁ : EuclideanSpace ℂ (Fin r),
      A *ᵥ u₀.ofLp = 0 ∧ u = u₀ + u₁ ∧ cA * ‖u₁‖ ^ 2 ≤ (star u.ofLp ⬝ᵥ (A *ᵥ u.ofLp)).re := by
  let KA : Submodule ℂ (EuclideanSpace ℂ (Fin r)) := LinearMap.ker (Matrix.toEuclideanLin A)
  have hsup : KA ⊔ KAᗮ = ⊤ := by
    have h1 := Submodule.finrank_sup_add_finrank_inf_eq KA KAᗮ
    rw [Submodule.inf_orthogonal_eq_bot, finrank_bot, add_zero,
      KA.finrank_add_finrank_orthogonal] at h1
    exact Submodule.eq_top_of_finrank_eq h1
  have hex_cA : ∃ cA > 0, ∀ u₁ : KAᗮ, cA * ‖u₁‖ ^ 2 ≤
      (star (u₁ : EuclideanSpace ℂ (Fin r)).ofLp ⬝ᵥ
        (A *ᵥ (u₁ : EuclideanSpace ℂ (Fin r)).ofLp)).re := by
    by_cases hnt : Nontrivial KAᗮ
    · have : Nontrivial KAᗮ := hnt
      let q : KAᗮ → ℝ := fun z ↦
        (star (z : EuclideanSpace ℂ (Fin r)).ofLp ⬝ᵥ
          (A *ᵥ (z : EuclideanSpace ℂ (Fin r)).ofLp)).re
      have hq_cont : Continuous q := by
        have hcoord (p : Fin r) :
            Continuous (fun z : KAᗮ ↦ ((z : EuclideanSpace ℂ (Fin r)).ofLp p)) :=
          (PiLp.continuous_apply 2 _ p).comp continuous_subtypeVal
        simp only [q, dotProduct, Matrix.mulVec, Complex.re_sum]
        exact continuous_finsetSum _ fun p _ ↦ Complex.continuous_re.comp <|
          (continuous_star.comp (hcoord p)).mul <|
            continuous_finsetSum _ fun k _ ↦ continuous_const.mul (hcoord k)
      obtain ⟨z₀, hz₀_S, hz₀_min⟩ :=
        (isCompact_sphere (0 : KAᗮ) 1).exists_isMinOn
          (NormedSpace.sphere_nonempty.mpr zero_le_one) hq_cont.continuousOn
      have hqz₀_pos : 0 < q z₀ := by
        refine lt_of_le_of_ne (hA.re_dotProduct_nonneg _) fun h0 ↦ ?_
        have him : (star (z₀ : EuclideanSpace ℂ (Fin r)).ofLp ⬝ᵥ
            (A *ᵥ (z₀ : EuclideanSpace ℂ (Fin r)).ofLp)).im = 0 :=
          (Complex.im_eq_zero_iff_isSelfAdjoint _).mpr
            (hA.isHermitian.star_dotProduct_mulVec_comm _ _)
        have hmem_KA : (z₀ : EuclideanSpace ℂ (Fin r)) ∈ KA :=
          (WithLp.ext_iff 2).mpr (hA.dotProduct_mulVec_zero_iff.mp (Complex.ext h0.symm him))
        have hbot : (z₀ : EuclideanSpace ℂ (Fin r)) ∈ KA ⊓ KAᗮ := ⟨hmem_KA, z₀.property⟩
        rw [Submodule.inf_orthogonal_eq_bot, Submodule.mem_bot] at hbot
        have hz₀_zero : z₀ = 0 := Subtype.ext hbot
        have hn1 : ‖z₀‖ = 1 := mem_sphere_zero_iff_norm.mp hz₀_S
        rw [hz₀_zero, norm_zero] at hn1; exact one_ne_zero hn1.symm
      refine ⟨q z₀, hqz₀_pos, fun u₁ ↦ ?_⟩
      by_cases hu₁ : u₁ = 0
      · simp [hu₁, q]
      · have hn_pos : 0 < ‖u₁‖ := norm_pos_iff.mpr hu₁
        let z₁ : KAᗮ := ‖u₁‖⁻¹ • u₁
        have hz₁_S : z₁ ∈ Metric.sphere (0 : KAᗮ) 1 := by
          rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_eq_abs, abs_inv, abs_norm,
            inv_mul_cancel₀ hn_pos.ne']
        have hle : q z₀ ≤ q z₁ := hz₀_min hz₁_S
        have hz₁_lp : (z₁ : EuclideanSpace ℂ (Fin r)).ofLp =
            ((‖u₁‖⁻¹ : ℝ) : ℂ) • (u₁ : EuclideanSpace ℂ (Fin r)).ofLp := by
          ext k; simp [z₁, Complex.real_smul]
        have hqz₁ : q z₁ = ‖u₁‖⁻¹ ^ 2 * q u₁ := by
          dsimp only [q]; rw [hz₁_lp, Matrix.mulVec_smul, dotProduct_smul, star_smul,
            smul_dotProduct, Complex.star_def, Complex.conj_ofReal, smul_smul,
            ← Complex.ofReal_mul, ← sq, smul_eq_mul, Complex.re_ofReal_mul]
        calc q z₀ * ‖u₁‖ ^ 2
            ≤ q z₁ * ‖u₁‖ ^ 2 := mul_le_mul_of_nonneg_right hle (sq_nonneg ‖u₁‖)
          _ = q u₁ * (‖u₁‖⁻¹ * ‖u₁‖) ^ 2 := by rw [hqz₁]; ring
          _ = q u₁ := by rw [inv_mul_cancel₀ hn_pos.ne', one_pow, mul_one]
    · rw [not_nontrivial_iff_subsingleton] at hnt
      exact ⟨1, zero_lt_one, fun u₁ ↦ by rw [Subsingleton.elim u₁ 0]; simp⟩
  obtain ⟨cA, hcA_pos, hcA⟩ := hex_cA; refine ⟨cA, hcA_pos, fun u ↦ ?_⟩
  have hu_top : u ∈ KA ⊔ KAᗮ := by rw [hsup]; exact Submodule.mem_top
  obtain ⟨u₀, hu₀, u₁, hu₁, hu_eq⟩ := Submodule.mem_sup.mp hu_top
  have hAu₀ : A *ᵥ u₀.ofLp = 0 := congrArg WithLp.ofLp hu₀
  refine ⟨u₀, u₁, hAu₀, hu_eq.symm, ?_⟩
  have hu₀A : star u₀.ofLp ⬝ᵥ (A *ᵥ u₁.ofLp) = 0 := by
    rw [star_dotProduct_mulVec_hermitian hA.isHermitian, hAu₀, star_zero, zero_dotProduct]
  have hquad_eq : star u.ofLp ⬝ᵥ (A *ᵥ u.ofLp) = star u₁.ofLp ⬝ᵥ (A *ᵥ u₁.ofLp) := by
    rw [← hu_eq]; simp [WithLp.ofLp_add, Matrix.mulVec_add, add_dotProduct, hAu₀, hu₀A]
  rw [hquad_eq]; simpa using hcA ⟨u₁, hu₁⟩

private def levelTwoCoupledTuple {d : ℕ} (xp xn v : EuclideanSpace ℝ (Fin d)) (t : ℝ) :
    selfAdjoint (Matrix (Fin 2) (Fin 2) (EuclideanSpace ℂ (Fin d))) :=
  (coordHermMatrixEquiv d 2).symm fun i ↦
    ⟨Matrix.of fun p q : Fin 2 ↦
      if p = 0 then (if q = 0 then (xp.ofLp i : ℂ) else ((t * v.ofLp i : ℝ) : ℂ))
      else (if q = 0 then ((t * v.ofLp i : ℝ) : ℂ) else (xn.ofLp i : ℂ)), by
      ext p q; fin_cases p <;> fin_cases q <;> simp⟩

private lemma coord_levelTwoCoupledTuple_apply {d : ℕ} (xp xn v : EuclideanSpace ℝ (Fin d))
    (t : ℝ) (i : Fin d) (p q : Fin 2) :
    (coordHermMatrixEquiv d 2 (levelTwoCoupledTuple xp xn v t) i : Matrix (Fin 2) (Fin 2) ℂ) p q =
      if p = 0 then (if q = 0 then (xp.ofLp i : ℂ) else ((t * v.ofLp i : ℝ) : ℂ))
      else (if q = 0 then ((t * v.ofLp i : ℝ) : ℂ) else (xn.ofLp i : ℂ)) := by
  change (coordHermMatrixEquiv d 2 ((coordHermMatrixEquiv d 2).symm _) i :
    Matrix (Fin 2) (Fin 2) ℂ) p q = _
  rw [ContinuousLinearEquiv.apply_symm_apply]; rfl

private lemma exists_pos_levelTwoCoupledTuple_mem_freeSpectrahedralSet {d r : ℕ}
    (M : Fin d → Matrix (Fin r) (Fin r) ℂ) (hM : ∀ i, (M i).IsHermitian)
    {xp xn v : EuclideanSpace ℝ (Fin d)} {ε : ℝ} (hε : 0 < ε)
    (hxp : xp ∈ ProperCone.spectrahedralCone M hM)
    (hxn : xn ∈ ProperCone.spectrahedralCone M hM)
    (hxp_add : xp + ε • v ∈ ProperCone.spectrahedralCone M hM)
    (hxp_sub : xp - ε • v ∈ ProperCone.spectrahedralCone M hM)
    (hxn_add : xn + ε • v ∈ ProperCone.spectrahedralCone M hM)
    (hxn_sub : xn - ε • v ∈ ProperCone.spectrahedralCone M hM) :
    ∃ t > 0, levelTwoCoupledTuple xp xn v t ∈ Matrix.freeSpectrahedralSet M 2 := by
  let A : Matrix (Fin r) (Fin r) ℂ := ∑ i : Fin d, (xp.ofLp i : ℂ) • M i
  let D : Matrix (Fin r) (Fin r) ℂ := ∑ i : Fin d, (xn.ofLp i : ℂ) • M i
  let B : Matrix (Fin r) (Fin r) ℂ := ∑ i : Fin d, (v.ofLp i : ℂ) • M i
  have hlin (x : EuclideanSpace ℝ (Fin d)) (c : ℝ) :
      (∑ i : Fin d, ((x + c • v).ofLp i : ℂ) • M i) =
        (∑ i : Fin d, (x.ofLp i : ℂ) • M i) + (c : ℂ) • B := by
    ext k₁ k₂; simp only [B, Matrix.sum_apply, Matrix.add_apply, Matrix.smul_apply, WithLp.ofLp_add,
      WithLp.ofLp_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Complex.ofReal_add,
      Complex.ofReal_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  have hA : A.PosSemidef := ProperCone.mem_spectrahedralCone_iff.mp hxp
  have hD : D.PosSemidef := ProperCone.mem_spectrahedralCone_iff.mp hxn
  have hAp : (A + (ε : ℂ) • B).PosSemidef := by
    have h1 := ProperCone.mem_spectrahedralCone_iff.mp hxp_add; rwa [hlin xp ε] at h1
  have hAm : (A - (ε : ℂ) • B).PosSemidef := by
    have h1 := ProperCone.mem_spectrahedralCone_iff.mp hxp_sub
    rw [sub_eq_add_neg, ← neg_smul, hlin xp (-ε), Complex.ofReal_neg, neg_smul,
      ← sub_eq_add_neg] at h1; exact h1
  have hDp : (D + (ε : ℂ) • B).PosSemidef := by
    have h1 := ProperCone.mem_spectrahedralCone_iff.mp hxn_add; rwa [hlin xn ε] at h1
  have hDm : (D - (ε : ℂ) • B).PosSemidef := by
    have h1 := ProperCone.mem_spectrahedralCone_iff.mp hxn_sub
    rw [sub_eq_add_neg, ← neg_smul, hlin xn (-ε), Complex.ofReal_neg, neg_smul,
      ← sub_eq_add_neg] at h1; exact h1
  have hB_herm : B.IsHermitian := isHermitian_sum_ofReal_smul v.ofLp M hM
  obtain ⟨cA, hcA_pos, hdecompA⟩ := exists_pos_orth_decomp_of_posSemidef hA
  obtain ⟨cD, hcD_pos, hdecompD⟩ := exists_pos_orth_decomp_of_posSemidef hD
  let CB : ℝ := ∑ k₁ : Fin r, ∑ k₂ : Fin r, ‖B k₁ k₂‖
  have hCB_nn : 0 ≤ CB := Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
  let cmin : ℝ := min cA cD
  have hcmin_pos : 0 < cmin := lt_min hcA_pos hcD_pos
  let t : ℝ := cmin / (2 * (CB + 1))
  have ht_pos : 0 < t := div_pos hcmin_pos (by linarith)
  refine ⟨t, ht_pos, ?_⟩; rw [Matrix.mem_freeSpectrahedralSet_iff]
  have hkr_herm : (∑ i : Fin d,
      (coordHermMatrixEquiv d 2 (levelTwoCoupledTuple xp xn v t) i : Matrix (Fin 2) (Fin 2) ℂ) ⊗ₖ
        M i).IsHermitian := by
    simpa using (Matrix.freeLmiHermCLM M hM 2 (levelTwoCoupledTuple xp xn v t)).isHermitian_toMatrix
  rw [posSemidef_iff_forall_re_dotProduct_nonneg hkr_herm]; intro w
  let uE : EuclideanSpace ℂ (Fin r) := WithLp.toLp 2 fun k ↦ w (0, k)
  let wE : EuclideanSpace ℂ (Fin r) := WithLp.toLp 2 fun k ↦ w (1, k)
  obtain ⟨u₀, u₁, hAu₀, hu_eq, hu_lb⟩ := hdecompA uE
  obtain ⟨w₀, w₁, hDw₀, hw_eq, hw_lb⟩ := hdecompD wE
  have hBu₀ : B *ᵥ u₀.ofLp = 0 := mulVec_eq_zero_of_posSemidef_add_sub hε hAp hAm hAu₀
  have hBw₀ : B *ᵥ w₀.ofLp = 0 := mulVec_eq_zero_of_posSemidef_add_sub hε hDp hDm hDw₀
  have hquad_split : (star w ⬝ᵥ ((∑ i : Fin d,
      (coordHermMatrixEquiv d 2 (levelTwoCoupledTuple xp xn v t) i : Matrix (Fin 2) (Fin 2) ℂ) ⊗ₖ
        M i) *ᵥ w)).re =
      (star uE.ofLp ⬝ᵥ (A *ᵥ uE.ofLp)).re + (star wE.ofLp ⬝ᵥ (D *ᵥ wE.ofLp)).re +
        2 * t * (star u₁.ofLp ⬝ᵥ (B *ᵥ w₁.ofLp)).re := by
    have hentry (p q : Fin 2) (k₁ k₂ : Fin r) :
        (∑ i : Fin d,
          (coordHermMatrixEquiv d 2 (levelTwoCoupledTuple xp xn v t) i :
            Matrix (Fin 2) (Fin 2) ℂ) ⊗ₖ M i) (p, k₁) (q, k₂) =
          if p = 0 then (if q = 0 then A k₁ k₂ else (t : ℂ) * B k₁ k₂)
          else (if q = 0 then (t : ℂ) * B k₁ k₂ else D k₁ k₂) := by
      simp only [Matrix.sum_apply, Matrix.kroneckerMap_apply, coord_levelTwoCoupledTuple_apply]
      fin_cases p <;> fin_cases q <;>
        simp [A, B, D, Matrix.sum_apply, Complex.ofReal_mul, mul_assoc, Finset.mul_sum]
    have hsum_c : star w ⬝ᵥ ((∑ i : Fin d,
        (coordHermMatrixEquiv d 2 (levelTwoCoupledTuple xp xn v t) i : Matrix (Fin 2) (Fin 2) ℂ) ⊗ₖ
          M i) *ᵥ w) =
        star uE.ofLp ⬝ᵥ (A *ᵥ uE.ofLp) + star wE.ofLp ⬝ᵥ (D *ᵥ wE.ofLp) +
          (t : ℂ) * (star uE.ofLp ⬝ᵥ (B *ᵥ wE.ofLp) + star wE.ofLp ⬝ᵥ (B *ᵥ uE.ofLp)) := by
      simp only [dotProduct, Matrix.mulVec, Fintype.sum_prod_type, Fin.sum_univ_two, hentry,
        ↓reduceIte, one_ne_zero, uE, wE, Pi.star_apply, Finset.mul_sum, Finset.sum_add_distrib,
        mul_add]
      have hc1 : (∑ k₁ : Fin r, ∑ k₂ : Fin r,
          star (w (0, k₁)) * ((t : ℂ) * B k₁ k₂ * w (1, k₂))) =
          ∑ k₁ : Fin r, ∑ k₂ : Fin r,
            (t : ℂ) * (star (w (0, k₁)) * (B k₁ k₂ * w (1, k₂))) :=
        Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
      have hc2 : (∑ k₁ : Fin r, ∑ k₂ : Fin r,
          star (w (1, k₁)) * ((t : ℂ) * B k₁ k₂ * w (0, k₂))) =
          ∑ k₁ : Fin r, ∑ k₂ : Fin r,
            (t : ℂ) * (star (w (1, k₁)) * (B k₁ k₂ * w (0, k₂))) :=
        Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
      rw [hc1, hc2]; ring
    have hu₀Bw₁ : star u₀.ofLp ⬝ᵥ (B *ᵥ w₁.ofLp) = 0 := by
      rw [star_dotProduct_mulVec_hermitian hB_herm, hBu₀, star_zero, zero_dotProduct]
    have hB_red1 : star uE.ofLp ⬝ᵥ (B *ᵥ wE.ofLp) = star u₁.ofLp ⬝ᵥ (B *ᵥ w₁.ofLp) := by
      rw [hu_eq, hw_eq]; simp [WithLp.ofLp_add, Matrix.mulVec_add, add_dotProduct, hBw₀, hu₀Bw₁]
    have hB_red2 : (star wE.ofLp ⬝ᵥ (B *ᵥ uE.ofLp)).re = (star u₁.ofLp ⬝ᵥ (B *ᵥ w₁.ofLp)).re := by
      have hconj := hB_herm.star_dotProduct_mulVec_comm uE.ofLp wE.ofLp
      rw [← hconj, RCLike.star_def, Complex.conj_re, hB_red1]
    rw [hsum_c, Complex.add_re, Complex.add_re, Complex.re_ofReal_mul, Complex.add_re,
      hB_red1, hB_red2]; ring
  have hcross_bound : |(star u₁.ofLp ⬝ᵥ (B *ᵥ w₁.ofLp)).re| ≤ CB * ‖u₁‖ * ‖w₁‖ := by
    calc |(star u₁.ofLp ⬝ᵥ (B *ᵥ w₁.ofLp)).re|
        ≤ ‖star u₁.ofLp ⬝ᵥ (B *ᵥ w₁.ofLp)‖ := Complex.abs_re_le_norm _
      _ = ‖∑ k₁ : Fin r, ∑ k₂ : Fin r, star (u₁.ofLp k₁) * (B k₁ k₂ * w₁.ofLp k₂)‖ := by
          simp [dotProduct, Matrix.mulVec, Finset.mul_sum]
      _ ≤ ∑ k₁ : Fin r, ∑ k₂ : Fin r, ‖B k₁ k₂‖ * (‖u₁‖ * ‖w₁‖) :=
          ((norm_sum_le _ _).trans (Finset.sum_le_sum fun _ _ ↦ norm_sum_le _ _)).trans <|
            Finset.sum_le_sum fun k₁ _ ↦ Finset.sum_le_sum fun k₂ _ ↦ by
              rw [norm_mul, norm_mul, norm_star]
              have h1 := mul_le_mul (PiLp.norm_apply_le u₁ k₁) (PiLp.norm_apply_le w₁ k₂)
                (norm_nonneg _) (norm_nonneg _)
              have := mul_le_mul_of_nonneg_left h1 (norm_nonneg (B k₁ k₂)); linarith
      _ = CB * ‖u₁‖ * ‖w₁‖ := by simp only [CB, ← Finset.sum_mul, mul_assoc]
  have ht_CB : 2 * t * CB ≤ cmin := by
    dsimp only [t]
    rw [show 2 * (cmin / (2 * (CB + 1))) * CB = cmin * (2 * CB) / (2 * (CB + 1)) by ring,
      div_le_iff₀ (by linarith)]
    nlinarith [hcmin_pos]
  have h2ab : 2 * ‖u₁‖ * ‖w₁‖ ≤ ‖u₁‖ ^ 2 + ‖w₁‖ ^ 2 := two_mul_le_add_sq ‖u₁‖ ‖w₁‖
  have hcross_le : 2 * t * |(star u₁.ofLp ⬝ᵥ (B *ᵥ w₁.ofLp)).re| ≤
      cA * ‖u₁‖ ^ 2 + cD * ‖w₁‖ ^ 2 := by
    have h1 := mul_le_mul_of_nonneg_left hcross_bound (by positivity : 0 ≤ 2 * t)
    have h2 := mul_le_mul_of_nonneg_right ht_CB (mul_nonneg (norm_nonneg u₁) (norm_nonneg w₁))
    have h3 := mul_le_mul_of_nonneg_left h2ab hcmin_pos.le
    nlinarith [min_le_left cA cD, min_le_right cA cD, sq_nonneg ‖u₁‖, sq_nonneg ‖w₁‖]
  have hmul := mul_le_mul_of_nonneg_left (neg_abs_le (star u₁.ofLp ⬝ᵥ (B *ᵥ w₁.ofLp)).re)
    (by positivity : 0 ≤ 2 * t)
  rw [hquad_split]; linarith

private lemma offDiag_eq_zero_of_posSemidef_fin2 {Q : Matrix (Fin 2) (Fin 2) ℂ}
    (hQ : Q.PosSemidef) (h0 : (Q 0 0).re = 0 ∨ (Q 1 1).re = 0) : Q 0 1 = 0 := by
  rcases h0 with h00 | h11
  · have him := (Complex.im_eq_zero_iff_isSelfAdjoint _).mpr
      (hQ.isHermitian.star_dotProduct_mulVec_comm ![1, 0] ![1, 0])
    have hre : (star ![1, 0] ⬝ᵥ (Q *ᵥ ![1, 0])).re = 0 := by
      simpa [dotProduct, Matrix.mulVec, Fin.sum_univ_two] using h00
    have hv := congrFun (hQ.dotProduct_mulVec_zero_iff.mp (Complex.ext hre him)) 1
    have hQ10 : Q 1 0 = 0 := by simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_two] using hv
    have hsymm : star (Q 1 0) = Q 0 1 := by
      simpa [Matrix.conjTranspose_apply] using congrFun (congrFun hQ.isHermitian 0) 1
    rw [← hsymm, hQ10, star_zero]
  · have him := (Complex.im_eq_zero_iff_isSelfAdjoint _).mpr
      (hQ.isHermitian.star_dotProduct_mulVec_comm ![0, 1] ![0, 1])
    have hre : (star ![0, 1] ⬝ᵥ (Q *ᵥ ![0, 1])).re = 0 := by
      simpa [dotProduct, Matrix.mulVec, Fin.sum_univ_two] using h11
    have hv := congrFun (hQ.dotProduct_mulVec_zero_iff.mp (Complex.ext hre him)) 0
    simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_two] using hv

private lemma not_mem_smallestOverSet_levelTwoCoupledTuple {d m : ℕ}
    (C : ProperCone ℝ (EuclideanSpace ℝ (Fin d)))
    {c : Fin m → EuclideanSpace ℝ (Fin d)} (hC_eq : C = ProperCone.fgSpan c)
    {m_pos m_neg xp xn v : EuclideanSpace ℝ (Fin d)}
    (hm_pos : m_pos ∈ ProperCone.innerDual (C : Set (EuclideanSpace ℝ (Fin d))))
    (hm_neg : m_neg ∈ ProperCone.innerDual (C : Set (EuclideanSpace ℝ (Fin d))))
    (hsum_pos : ∀ j : Fin m, 0 < inner ℝ m_pos (c j) + inner ℝ m_neg (c j))
    (hxp_orth : inner ℝ m_pos xp = 0) (hxn_orth : inner ℝ m_neg xn = 0)
    (hv_ne : v ≠ 0) {t : ℝ} (ht_pos : 0 < t) :
    levelTwoCoupledTuple xp xn v t ∉ smallestOverSet C 2 := by
  rintro ⟨m', dv, P, hdv, hP, hEq⟩
  have hP00_nn (q : Fin m') : 0 ≤ (P q 0 0).re := by
    simpa [dotProduct, Matrix.mulVec, Fin.sum_univ_two] using (hP q).re_dotProduct_nonneg ![1, 0]
  have hP11_nn (q : Fin m') : 0 ≤ (P q 1 1).re := by
    simpa [dotProduct, Matrix.mulVec, Fin.sum_univ_two] using (hP q).re_dotProduct_nonneg ![0, 1]
  have hsum_diag (mh x : EuclideanSpace ℝ (Fin d)) (hx0 : inner ℝ mh x = 0) (p : Fin 2)
      (hp : ∀ i : Fin d, x.ofLp i = ∑ q : Fin m', (dv q).ofLp i * (P q p p).re) :
      ∑ q : Fin m', inner ℝ mh (dv q) * (P q p p).re = 0 := by
    have h1 : ∑ i : Fin d, mh.ofLp i * x.ofLp i =
        ∑ q : Fin m', inner ℝ mh (dv q) * (P q p p).re := by
      simp_rw [hp, Finset.mul_sum]; rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun q _ ↦ by
        simp only [PiLp.inner_apply, RCLike.inner_apply, RCLike.conj_to_real, Finset.sum_mul]
        exact Finset.sum_congr rfl fun _ _ ↦ by ring
    exact h1.symm.trans (by simpa [PiLp.inner_apply, mul_comm] using hx0)
  have hsum00 := hsum_diag m_pos xp hxp_orth 0 fun i ↦ by
    have h := congrArg Complex.re (congrFun (congrFun (hEq i) 0) 0)
    rw [coord_levelTwoCoupledTuple_apply] at h
    simpa [Matrix.sum_apply, Complex.re_sum, Complex.mul_re] using h
  have hsum11 := hsum_diag m_neg xn hxn_orth 1 fun i ↦ by
    have h := congrArg Complex.re (congrFun (congrFun (hEq i) 1) 1)
    rw [coord_levelTwoCoupledTuple_apply] at h
    simpa [one_ne_zero, Matrix.sum_apply, Complex.re_sum, Complex.mul_re] using h
  have hterm01_zero (q : Fin m') (i : Fin d) : ((dv q).ofLp i : ℂ) * P q 0 1 = 0 := by
    by_cases hP01 : P q 0 1 = 0
    · simp [hP01]
    · have h00_ne : (P q 0 0).re ≠ 0 := fun h0 ↦
        hP01 (offDiag_eq_zero_of_posSemidef_fin2 (hP q) (Or.inl h0))
      have h11_ne : (P q 1 1).re ≠ 0 := fun h0 ↦
        hP01 (offDiag_eq_zero_of_posSemidef_fin2 (hP q) (Or.inr h0))
      have hm_pos_dv : inner ℝ m_pos (dv q) = 0 := by
        have hmul0 := (Finset.sum_eq_zero_iff_of_nonneg fun q' _ ↦
          mul_nonneg (by rw [real_inner_comm]; exact ProperCone.mem_innerDual.mp hm_pos (hdv q'))
            (hP00_nn q')).mp hsum00 q (Finset.mem_univ q)
        exact (mul_eq_zero.mp hmul0).resolve_right h00_ne
      have hm_neg_dv : inner ℝ m_neg (dv q) = 0 := by
        have hmul0 := (Finset.sum_eq_zero_iff_of_nonneg fun q' _ ↦
          mul_nonneg (by rw [real_inner_comm]; exact ProperCone.mem_innerDual.mp hm_neg (hdv q'))
            (hP11_nn q')).mp hsum11 q (Finset.mem_univ q)
        exact (mul_eq_zero.mp hmul0).resolve_right h11_ne
      have hm_add : m_pos + m_neg ∈ ProperCone.innerDual (C : Set (EuclideanSpace ℝ (Fin d))) :=
        (ProperCone.innerDual (C : Set (EuclideanSpace ℝ (Fin d)))).toSubmodule.add_mem
          hm_pos hm_neg
      have hdv_orth : inner ℝ (m_pos + m_neg) (dv q) = 0 := by
        rw [inner_add_left, hm_pos_dv, hm_neg_dv, add_zero]
      obtain ⟨lam, _, hlam_z, hsum⟩ := exists_fgSpan_face_decomp C hC_eq hm_add (hdv q) hdv_orth
      have hdv_zero : dv q = 0 := by
        rw [← hsum]
        refine Finset.sum_eq_zero fun j _ ↦ ?_
        rw [hlam_z j (by rw [inner_add_left]; exact (hsum_pos j).ne'), zero_smul]
      simp [hdv_zero]
  have hv_zero : v = 0 := (WithLp.ext_iff 2).mpr <| funext fun i ↦ by
    have h01 := congrFun (congrFun (hEq i) 0) 1
    rw [coord_levelTwoCoupledTuple_apply] at h01
    simp only [↓reduceIte, one_ne_zero, Matrix.sum_apply,
      Matrix.smul_apply, smul_eq_mul, hterm01_zero, Finset.sum_const_zero] at h01
    exact (mul_eq_zero.mp (Complex.ofReal_eq_zero.mp h01)).resolve_left ht_pos.ne'
  exact hv_ne hv_zero

/-- **Simpliciality characterization of `smallestOver` over a polyhedral cone**: for any regular
polyhedral cone `C ⊆ EuclideanSpace ℝ (Fin d)`, `smallestOver C hC` is a free spectrahedron if and
only if `C` is a simplex cone. -/
theorem isFreeSpectrahedron_smallestOver_iff_isSimplexCone {d : ℕ}
    (C : ProperCone ℝ (EuclideanSpace ℝ (Fin d))) (hC : C.IsRegular) (hpoly : C.IsPolyhedralCone) :
    (smallestOver C hC).IsFreeSpectrahedron ↔ C.IsSimplexCone := by
  refine ⟨?_, fun hsimp ↦ hsimp.isFreeSpectrahedron_smallestOver⟩
  induction d using Nat.strong_induction_on with
  | ind d ih =>
    intro hfree
    by_cases hd2 : d ≤ 2
    · exact ProperCone.isSimplexCone_of_isPolyhedralCone_of_le_two hC hpoly hd2
    · classical
      obtain ⟨u, hu⟩ := ProperCone.isSolid_innerDual_iff_isSalient.mpr hC.isSalient
      obtain ⟨m, c, hC_eq, hc_u, hc_min, hc_inj, hc_exp⟩ :=
        ProperCone.exists_minimal_normalized_fgSpan C hpoly hu
      have hspan_c : Submodule.span ℝ (Set.range c) = ⊤ := by
        rw [eq_top_iff, ← hC.isSolid.span_eq_top]
        refine Submodule.span_le.mpr fun x hx ↦ ?_
        rw [SetLike.mem_coe, hC_eq, ProperCone.mem_fgSpan_iff] at hx
        obtain ⟨lam, _, rfl⟩ := hx
        exact Submodule.sum_mem _ fun j _ ↦
          Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_range_self j))
      by_cases hli : LinearIndependent ℝ c
      · let b₀ : Module.Basis (Fin m) ℝ (EuclideanSpace ℝ (Fin d)) :=
          Module.Basis.mk hli (by rw [hspan_c])
        have hm_eq_d : m = d := by
          simpa [finrank_euclideanSpace_fin] using (Module.finrank_eq_card_basis b₀).symm
        let b : Module.Basis (Fin d) ℝ (EuclideanSpace ℝ (Fin d)) :=
          b₀.reindex (finCongr hm_eq_d)
        rw [ProperCone.isSimplexCone_iff_exists_basis]
        refine ⟨b, hC_eq.trans (ProperCone.ext fun x ↦ ?_)⟩
        rw [ProperCone.mem_fgSpan_iff, ProperCone.mem_fgSpan_iff]
        refine ⟨fun ⟨lam, hlam, hsum⟩ ↦ ⟨fun i ↦ lam ((finCongr hm_eq_d).symm i),
          fun _ ↦ hlam _, ?_⟩,
          fun ⟨mu, hmu, hsum⟩ ↦ ⟨fun j ↦ mu (finCongr hm_eq_d j), fun _ ↦ hmu _, ?_⟩⟩
        · rw [← hsum, ← (finCongr hm_eq_d).sum_comp]
          exact Finset.sum_congr rfl fun _ _ ↦ by simp [b, b₀]
        · rw [← hsum, ← (finCongr hm_eq_d).sum_comp]
          exact Finset.sum_congr rfl fun _ _ ↦ by simp [b, b₀]
      · have hm_ge : d + 1 ≤ m := by
          by_contra hm_lt
          have hfin_range : Set.finrank ℝ (Set.range c) = d := by
            change Module.finrank ℝ (Submodule.span ℝ (Set.range c)) = d
            rw [hspan_c, finrank_top, finrank_euclideanSpace_fin]
          have hd_le_m : d ≤ m := by simpa [hfin_range] using finrank_range_le_card c (R := ℝ)
          have hm_eq_d : m = d := le_antisymm (by omega) hd_le_m
          exact hli (linearIndependent_iff_card_eq_finrank_span.mpr
            (by simp [hm_eq_d, hfin_range]))
        obtain ⟨m_pos, ι, hm_pos, _, hι_range, hfin_Spos, hι_inner, hCF_reg, hCF_poly, hCF_free⟩ :=
          exists_facet_comap_of_isPolyhedralCone (by omega) C hC hpoly
        have hι_inj : Function.Injective ι := fun w₁ w₂ hw ↦ by
          have h0 : inner ℝ (w₁ - w₂) (w₁ - w₂) = 0 := by
            rw [← hι_inner, map_sub, hw, sub_self, inner_zero_left]
          exact sub_eq_zero.mp (inner_self_eq_zero.mp h0)
        have hsimpF : (C.comap ι).IsSimplexCone :=
          ih (d - 1) (by omega) (C.comap ι) hCF_reg hCF_poly (hCF_free hCF_reg hfree)
        have hcard_zero := card_facet_generators_le_of_isSimplexCone C hC_eq hc_min
          hm_pos hι_inj hι_range hsimpF
        obtain ⟨m_neg, hm_neg, hfin_Sneg, hsum_pos⟩ :=
          ProperCone.exists_disjoint_rank_two_face (by omega) C hC_eq hc_u hc_inj hc_exp
            hm_pos hm_ge hcard_zero
        let Spos := Submodule.span ℝ {x ∈ (C : Set _) | inner ℝ m_pos x = 0}
        let Sneg := Submodule.span ℝ {x ∈ (C : Set _) | inner ℝ m_neg x = 0}
        have hinf_pos : 1 ≤ Module.finrank ℝ (Spos ⊓ Sneg : Submodule ℝ _) := by
          have h1 := Submodule.finrank_sup_add_finrank_inf_eq Spos Sneg
          have hsup_le : Module.finrank ℝ (Spos ⊔ Sneg : Submodule ℝ _) ≤ d := by
            simpa [finrank_euclideanSpace_fin] using Submodule.finrank_le (Spos ⊔ Sneg)
          change Module.finrank ℝ Spos = d - 1 at hfin_Spos
          change 2 ≤ Module.finrank ℝ Sneg at hfin_Sneg
          omega
        have _ : Nontrivial (Spos ⊓ Sneg : Submodule ℝ _) :=
          (Module.finrank_pos_iff (R := ℝ)).mp (lt_of_lt_of_le Nat.zero_lt_one hinf_pos)
        obtain ⟨⟨v, hv_pos, hv_neg⟩, hv_sub_ne⟩ := exists_ne (0 : (Spos ⊓ Sneg : Submodule ℝ _))
        have hv_ne : v ≠ 0 := fun h0 ↦ hv_sub_ne (Subtype.ext h0)
        let Ipos := Finset.univ.filter fun j : Fin m ↦ inner ℝ m_pos (c j) = 0
        let Ineg := Finset.univ.filter fun j : Fin m ↦ inner ℝ m_neg (c j) = 0
        have hspan_face (mh : EuclideanSpace ℝ (Fin d))
            (hmh : mh ∈ ProperCone.innerDual (C : Set (EuclideanSpace ℝ (Fin d))))
            {z : EuclideanSpace ℝ (Fin d)}
            (hz : z ∈ Submodule.span ℝ {x ∈ (C : Set _) | inner ℝ mh x = 0}) :
            ∃ α : Fin m → ℝ,
              z = ∑ j ∈ Finset.univ.filter (fun j : Fin m ↦ inner ℝ mh (c j) = 0), α j • c j := by
          let I := Finset.univ.filter fun j : Fin m ↦ inner ℝ mh (c j) = 0
          refine Submodule.span_induction ?_ ⟨0, by simp⟩ ?_ ?_ hz
          · rintro x ⟨hxC, hx0⟩
            obtain ⟨lam, _, hlam_z, hsum⟩ := exists_fgSpan_face_decomp C hC_eq hmh hxC hx0
            refine ⟨lam, ?_⟩
            rw [← hsum]; symm
            exact Finset.sum_subset (Finset.subset_univ _) fun j _ hj ↦ by
              simp [hlam_z j (by simpa [I] using hj)]
          · rintro _ _ _ _ ⟨α₁, rfl⟩ ⟨α₂, rfl⟩
            exact ⟨α₁ + α₂, by simp [add_smul, Finset.sum_add_distrib]⟩
          · rintro r _ _ ⟨α₁, rfl⟩
            exact ⟨r • α₁, by simp [Finset.smul_sum, mul_smul]⟩
        obtain ⟨α, hv_α⟩ := hspan_face m_pos hm_pos hv_pos
        obtain ⟨β, hv_β⟩ := hspan_face m_neg hm_neg hv_neg
        let xp : EuclideanSpace ℝ (Fin d) := ∑ j ∈ Ipos, c j
        let xn : EuclideanSpace ℝ (Fin d) := ∑ j ∈ Ineg, c j
        have hxp_C : xp ∈ C := Submodule.sum_mem C.toSubmodule fun j _ ↦
          hC_eq ▸ ProperCone.gen_mem_fgSpan c j
        have hxn_C : xn ∈ C := Submodule.sum_mem C.toSubmodule fun j _ ↦
          hC_eq ▸ ProperCone.gen_mem_fgSpan c j
        have hxp_orth : inner ℝ m_pos xp = 0 := by
          rw [inner_sum]; exact Finset.sum_eq_zero fun _ hj ↦ (Finset.mem_filter.mp hj).2
        have hxn_orth : inner ℝ m_neg xn = 0 := by
          rw [inner_sum]; exact Finset.sum_eq_zero fun _ hj ↦ (Finset.mem_filter.mp hj).2
        let Mcoef : ℝ := 1 + ∑ j : Fin m, (|α j| + |β j|)
        have hMcoef_pos : 0 < Mcoef := by
          have := Finset.sum_nonneg fun j (_ : j ∈ Finset.univ) ↦
            add_nonneg (abs_nonneg (α j)) (abs_nonneg (β j))
          dsimp only [Mcoef]; linarith
        let ε : ℝ := Mcoef⁻¹
        have hε_pos : 0 < ε := inv_pos.mpr hMcoef_pos
        have hface_pm (I : Finset (Fin m)) (γ : Fin m → ℝ) (hγ_le : ∀ j, |γ j| ≤ Mcoef)
            (hv_γ : v = ∑ j ∈ I, γ j • c j) (sgn : ℝ) (hsgn : |sgn| = 1) :
            (∑ j ∈ I, c j) + (sgn * ε) • v ∈ C := by
          have heq : (∑ j ∈ I, c j) + (sgn * ε) • v = ∑ j ∈ I, (1 + sgn * ε * γ j) • c j := by
            rw [hv_γ, Finset.smul_sum, ← Finset.sum_add_distrib]
            exact Finset.sum_congr rfl fun j _ ↦ by rw [smul_smul, add_smul, one_smul, mul_assoc]
          rw [heq]
          refine Submodule.sum_mem C.toSubmodule fun j _ ↦
            C.smul_mem (hC_eq ▸ ProperCone.gen_mem_fgSpan c j) ?_
          have habs : |sgn * ε * γ j| ≤ 1 := by
            rw [abs_mul, abs_mul, hsgn, one_mul, abs_of_pos hε_pos]
            exact (inv_mul_le_iff₀ hMcoef_pos).mpr (by linarith [hγ_le j])
          linarith [neg_abs_le (sgn * ε * γ j)]
        have hα_le (j : Fin m) : |α j| ≤ Mcoef := by
          have := Finset.single_le_sum (f := fun j' ↦ |α j'| + |β j'|)
            (fun _ _ ↦ add_nonneg (abs_nonneg _) (abs_nonneg _)) (Finset.mem_univ j)
          dsimp only [Mcoef]; linarith [abs_nonneg (β j)]
        have hβ_le (j : Fin m) : |β j| ≤ Mcoef := by
          have := Finset.single_le_sum (f := fun j' ↦ |α j'| + |β j'|)
            (fun _ _ ↦ add_nonneg (abs_nonneg _) (abs_nonneg _)) (Finset.mem_univ j)
          dsimp only [Mcoef]; linarith [abs_nonneg (α j)]
        obtain ⟨r, M, hM, hRegM, _, _, _, heq⟩ :=
          exists_eq_freeSpectrahedron_of_isFreeSpectrahedron hfree
        have hC_spec : ProperCone.spectrahedralCone M hM = C := by
          rw [← levelOne_freeSpectrahedron M hM hRegM, ← heq, levelOne_smallestOver]
        have hxp_add : xp + ε • v ∈ ProperCone.spectrahedralCone M hM := by
          rw [hC_spec]; convert hface_pm Ipos α hα_le hv_α 1 (by norm_num) using 2; rw [one_mul]
        have hxp_sub : xp - ε • v ∈ ProperCone.spectrahedralCone M hM := by
          rw [hC_spec, sub_eq_add_neg, ← neg_smul]
          convert hface_pm Ipos α hα_le hv_α (-1) (by norm_num) using 2; rw [neg_one_mul]
        have hxn_add : xn + ε • v ∈ ProperCone.spectrahedralCone M hM := by
          rw [hC_spec]; convert hface_pm Ineg β hβ_le hv_β 1 (by norm_num) using 2; rw [one_mul]
        have hxn_sub : xn - ε • v ∈ ProperCone.spectrahedralCone M hM := by
          rw [hC_spec, sub_eq_add_neg, ← neg_smul]
          convert hface_pm Ineg β hβ_le hv_β (-1) (by norm_num) using 2; rw [neg_one_mul]
        obtain ⟨t, ht_pos, ht_mem⟩ := exists_pos_levelTwoCoupledTuple_mem_freeSpectrahedralSet
          M hM hε_pos (hC_spec.symm ▸ hxp_C) (hC_spec.symm ▸ hxn_C)
          hxp_add hxp_sub hxn_add hxn_sub
        have ht_sml : levelTwoCoupledTuple xp xn v t ∈ smallestOverSet C 2 := by
          rw [← mem_smallestOver_cone_iff (hC := hC), heq, mem_freeSpectrahedron_cone_iff]
          exact ht_mem
        exact False.elim (not_mem_smallestOverSet_levelTwoCoupledTuple C hC_eq hm_pos hm_neg
          hsum_pos hxp_orth hxn_orth hv_ne ht_pos ht_sml)

end SmallestOverSimplexIff

/-! ### Section 3: Strictly Stronger LMI Realizations -/

section StrictlyStrongerLMI

private lemma mem_freeSpectrahedralSet_blockDiag {d r₁ r₂ s : ℕ}
    (M₁ : Fin d → Matrix (Fin r₁) (Fin r₁) ℂ) (hM₁ : ∀ i, (M₁ i).IsHermitian)
    (M₂ : Fin d → Matrix (Fin r₂) (Fin r₂) ℂ) (hM₂ : ∀ i, (M₂ i).IsHermitian)
    (A : selfAdjoint (Matrix (Fin s) (Fin s) (EuclideanSpace ℂ (Fin d)))) :
    A ∈ Matrix.freeSpectrahedralSet
      (fun i ↦ (Matrix.fromBlocks (M₁ i) 0 0 (M₂ i)).submatrix
        finSumFinEquiv.symm finSumFinEquiv.symm) s ↔
      A ∈ Matrix.freeSpectrahedralSet M₁ s ∧ A ∈ Matrix.freeSpectrahedralSet M₂ s := by
  let M : Fin d → Matrix (Fin (r₁ + r₂)) (Fin (r₁ + r₂)) ℂ := fun i ↦
    (Matrix.fromBlocks (M₁ i) 0 0 (M₂ i)).submatrix finSumFinEquiv.symm finSumFinEquiv.symm
  have hM (i : Fin d) : (M i).IsHermitian := by
    change ((Matrix.fromBlocks (M₁ i) 0 0 (M₂ i)).submatrix
      finSumFinEquiv.symm finSumFinEquiv.symm)ᴴ = _
    rw [Matrix.conjTranspose_submatrix, Matrix.fromBlocks_conjTranspose, Matrix.conjTranspose_zero,
      Matrix.conjTranspose_zero, (hM₁ i).eq, (hM₂ i).eq]
  let K₁ := ∑ i : Fin d, (coordHermMatrixEquiv d s A i : Matrix (Fin s) (Fin s) ℂ) ⊗ₖ M₁ i
  let K₂ := ∑ i : Fin d, (coordHermMatrixEquiv d s A i : Matrix (Fin s) (Fin s) ℂ) ⊗ₖ M₂ i
  let KM := ∑ i : Fin d, (coordHermMatrixEquiv d s A i : Matrix (Fin s) (Fin s) ℂ) ⊗ₖ M i
  have hkr_herm {r : ℕ} (N : Fin d → Matrix (Fin r) (Fin r) ℂ) (hN : ∀ i, (N i).IsHermitian) :
      (∑ i : Fin d,
        (coordHermMatrixEquiv d s A i : Matrix (Fin s) (Fin s) ℂ) ⊗ₖ N i).IsHermitian := by
    simpa using (Matrix.freeLmiHermCLM N hN s A).isHermitian_toMatrix
  rw [Matrix.mem_freeSpectrahedralSet_iff, Matrix.mem_freeSpectrahedralSet_iff,
    Matrix.mem_freeSpectrahedralSet_iff,
    posSemidef_iff_forall_re_dotProduct_nonneg (hkr_herm M hM),
    posSemidef_iff_forall_re_dotProduct_nonneg (hkr_herm M₁ hM₁),
    posSemidef_iff_forall_re_dotProduct_nonneg (hkr_herm M₂ hM₂)]
  let eProd : (Fin s × Fin r₁) ⊕ (Fin s × Fin r₂) ≃ Fin s × Fin (r₁ + r₂) :=
    (Equiv.prodSumDistrib (Fin s) (Fin r₁) (Fin r₂)).symm.trans
      (Equiv.prodCongr (Equiv.refl (Fin s)) finSumFinEquiv)
  have hquad (w : Fin s × Fin (r₁ + r₂) → ℂ) :
      (star w ⬝ᵥ (KM *ᵥ w)).re =
        (star (fun pa ↦ w (eProd (Sum.inl pa))) ⬝ᵥ (K₁ *ᵥ fun pa ↦ w (eProd (Sum.inl pa)))).re +
        (star (fun pb ↦ w (eProd (Sum.inr pb))) ⬝ᵥ (K₂ *ᵥ fun pb ↦ w (eProd (Sum.inr pb)))).re := by
    have hsum_c : star w ⬝ᵥ (KM *ᵥ w) =
        star (fun pa ↦ w (eProd (Sum.inl pa))) ⬝ᵥ (K₁ *ᵥ fun pa ↦ w (eProd (Sum.inl pa))) +
        star (fun pb ↦ w (eProd (Sum.inr pb))) ⬝ᵥ (K₂ *ᵥ fun pb ↦ w (eProd (Sum.inr pb))) := by
      simp only [dotProduct, Matrix.mulVec]
      rw [← eProd.sum_comp, Fintype.sum_sum_type]
      refine congrArg₂ (· + ·)
        (Finset.sum_congr rfl fun ⟨p, a₁⟩ _ ↦ ?_) (Finset.sum_congr rfl fun ⟨p, b₁⟩ _ ↦ ?_)
      · congr 1; rw [← eProd.sum_comp, Fintype.sum_sum_type]
        have hright : ∑ x : Fin s × Fin r₂,
            KM (eProd (Sum.inl (p, a₁))) (eProd (Sum.inr x)) * w (eProd (Sum.inr x)) = 0 :=
          Finset.sum_eq_zero fun ⟨q, b₂⟩ _ ↦ by simp [KM, M, eProd, Matrix.sum_apply]
        rw [hright, add_zero]
        exact Finset.sum_congr rfl fun ⟨q, a₂⟩ _ ↦ by simp [KM, K₁, M, eProd, Matrix.sum_apply]
      · congr 1; rw [← eProd.sum_comp, Fintype.sum_sum_type]
        have hleft : ∑ x : Fin s × Fin r₁,
            KM (eProd (Sum.inr (p, b₁))) (eProd (Sum.inl x)) * w (eProd (Sum.inl x)) = 0 :=
          Finset.sum_eq_zero fun ⟨q, a₂⟩ _ ↦ by simp [KM, M, eProd, Matrix.sum_apply]
        rw [hleft, zero_add]
        exact Finset.sum_congr rfl fun ⟨q, b₂⟩ _ ↦ by simp [KM, K₂, M, eProd, Matrix.sum_apply]
    rw [hsum_c, Complex.add_re]
  refine ⟨fun h ↦ ⟨fun w₁ ↦ ?_, fun w₂ ↦ ?_⟩,
    fun ⟨h₁, h₂⟩ w ↦ by rw [hquad w]; exact add_nonneg (h₁ _) (h₂ _)⟩
  · let w : Fin s × Fin (r₁ + r₂) → ℂ := fun x ↦ Sum.elim w₁ 0 (eProd.symm x)
    have hw := h w; rw [hquad w] at hw
    have hw₁ : (fun pa ↦ w (eProd (Sum.inl pa))) = w₁ := funext fun _ ↦ by simp [w]
    have hw₂ : (fun pb ↦ w (eProd (Sum.inr pb))) = 0 := funext fun _ ↦ by simp [w]
    simpa [hw₁, hw₂] using hw
  · let w : Fin s × Fin (r₁ + r₂) → ℂ := fun x ↦ Sum.elim 0 w₂ (eProd.symm x)
    have hw := h w; rw [hquad w] at hw
    have hw₁ : (fun pa ↦ w (eProd (Sum.inl pa))) = 0 := funext fun _ ↦ by simp [w]
    have hw₂ : (fun pb ↦ w (eProd (Sum.inr pb))) = w₂ := funext fun _ ↦ by simp [w]
    simpa [hw₁, hw₂] using hw

/-- If `smallestOver C hC` is not a free spectrahedron, then every Hermitian matrix tuple `N`
realizing `C` as `ProperCone.spectrahedralCone N hN = C` admits a strictly stronger LMI tuple `M`
with `ProperCone.spectrahedralCone M hM = C` and
`smallestOver C hC < freeSpectrahedron M hM hRegM < freeSpectrahedron N hN (hNC.symm ▸ hC)`. -/
theorem exists_strictly_stronger_lmi_of_not_isFreeSpectrahedron_smallestOver {d r : ℕ}
    {C : ProperCone ℝ (EuclideanSpace ℝ (Fin d))} (hC : C.IsRegular)
    (hnot : ¬ (smallestOver C hC).IsFreeSpectrahedron)
    (N : Fin d → Matrix (Fin r) (Fin r) ℂ) (hN : ∀ i, (N i).IsHermitian)
    (hNC : ProperCone.spectrahedralCone N hN = C) :
    ∃ (r' : ℕ) (M : Fin d → Matrix (Fin r') (Fin r') ℂ) (hM : ∀ i, (M i).IsHermitian)
      (hRegM : (ProperCone.spectrahedralCone M hM).IsRegular),
      ProperCone.spectrahedralCone M hM = C ∧
        smallestOver C hC < freeSpectrahedron M hM hRegM ∧
        freeSpectrahedron M hM hRegM < freeSpectrahedron N hN (hNC.symm ▸ hC) := by
  let hRegN : (ProperCone.spectrahedralCone N hN).IsRegular := hNC.symm ▸ hC
  let SN := freeSpectrahedron N hN hRegN
  have hle_SN : smallestOver C hC ≤ SN := by
    rw [smallestOver_le_iff, levelOne_freeSpectrahedron, hNC]
  have hnot_le : ¬ SN ≤ smallestOver C hC := fun hge ↦
    hnot (le_antisymm hle_SN hge ▸ isFreeSpectrahedron_freeSpectrahedron N hN hRegN)
  rw [le_iff] at hnot_le; push Not at hnot_le
  obtain ⟨t, hnot_cone⟩ := hnot_le
  have hex_B : ∃ B ∈ SN.cone t, B ∉ (smallestOver C hC).cone t := by
    by_contra hall; push Not at hall; exact hnot_cone hall
  obtain ⟨B, hB_SN, hB_not_sml⟩ := hex_B
  obtain ⟨S', hS'_free, hle_S', hB_not_S'⟩ :=
    exists_freeSpectrahedron_separating (smallestOver C hC) t B hB_not_sml
  obtain ⟨r₁, M₁, hM₁, hReg₁, _, _, _, rfl⟩ :=
    exists_eq_freeSpectrahedron_of_isFreeSpectrahedron hS'_free
  have hC_le_M₁ : C ≤ ProperCone.spectrahedralCone M₁ hM₁ := by
    rwa [smallestOver_le_iff, levelOne_freeSpectrahedron] at hle_S'
  let M : Fin d → Matrix (Fin (r₁ + r)) (Fin (r₁ + r)) ℂ := fun i ↦
    (Matrix.fromBlocks (M₁ i) 0 0 (N i)).submatrix finSumFinEquiv.symm finSumFinEquiv.symm
  have hM (i : Fin d) : (M i).IsHermitian := by
    change ((Matrix.fromBlocks (M₁ i) 0 0 (N i)).submatrix
      finSumFinEquiv.symm finSumFinEquiv.symm)ᴴ = _
    rw [Matrix.conjTranspose_submatrix, Matrix.fromBlocks_conjTranspose, Matrix.conjTranspose_zero,
      Matrix.conjTranspose_zero, (hM₁ i).eq, (hN i).eq]
  have hMC : ProperCone.spectrahedralCone M hM = C := by
    ext x
    let Ax : selfAdjoint (Matrix (Fin 1) (Fin 1) (EuclideanSpace ℂ (Fin d))) :=
      Matrix.hermOneContinuousLinearEquiv.symm ((euclideanSelfAdjointEquiv d).symm x)
    have hAx_eq : euclideanSelfAdjointEquiv d (Matrix.hermOneContinuousLinearEquiv Ax) = x := by
      simp [Ax]
    have h1 := mem_freeSpectrahedralSet_blockDiag M₁ hM₁ N hN Ax
    rw [mem_freeSpectrahedralSet_one_iff, mem_freeSpectrahedralSet_one_iff,
      mem_freeSpectrahedralSet_one_iff, hAx_eq, ← ProperCone.coe_spectrahedralCone M hM,
      ← ProperCone.coe_spectrahedralCone M₁ hM₁, ← ProperCone.coe_spectrahedralCone N hN,
      SetLike.mem_coe, SetLike.mem_coe, SetLike.mem_coe, hNC] at h1
    exact ⟨fun hx ↦ (h1.mp hx).2, fun hx ↦ h1.mpr ⟨hC_le_M₁ hx, hx⟩⟩
  let hRegM : (ProperCone.spectrahedralCone M hM).IsRegular := hMC.symm ▸ hC
  let SM := freeSpectrahedron M hM hRegM
  have hle_SM : smallestOver C hC ≤ SM := fun s A hA ↦ by
    rw [mem_freeSpectrahedron_cone_iff, mem_freeSpectrahedralSet_blockDiag M₁ hM₁ N hN]
    exact ⟨mem_freeSpectrahedron_cone_iff.mp (hle_S' s hA),
      mem_freeSpectrahedron_cone_iff.mp (hle_SN s hA)⟩
  have hSM_le_SN : SM ≤ SN := fun s A hA ↦ by
    rw [mem_freeSpectrahedron_cone_iff, mem_freeSpectrahedralSet_blockDiag M₁ hM₁ N hN] at hA
    exact mem_freeSpectrahedron_cone_iff.mpr hA.2
  refine ⟨r₁ + r, M, hM, hRegM, hMC,
    lt_of_le_of_ne hle_SM fun heq ↦ hnot (heq ▸ isFreeSpectrahedron_freeSpectrahedron M hM hRegM),
    lt_of_le_of_ne hSM_le_SN fun heq ↦ ?_⟩
  have hB_SM : B ∈ SM.cone t := by change B ∈ (freeSpectrahedron M hM hRegM).cone t; rwa [heq]
  rw [mem_freeSpectrahedron_cone_iff, mem_freeSpectrahedralSet_blockDiag M₁ hM₁ N hN] at hB_SM
  exact hB_not_S' (mem_freeSpectrahedron_cone_iff.mpr hB_SM.1)

end StrictlyStrongerLMI

end OperatorSystemOrder

end
