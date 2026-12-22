module

public import PaperLib.Geometry.Metric.MengerEmbedding.Basic
public import PaperLib.Topology.MetricSpace.RegularSemimetric

import Mathlib.LinearAlgebra.Matrix.SchurComplement
import TauCeti.Analysis.Matrix.GramFactorization

/-!
# Menger's Euclidean Embedding Theorem

This module proves Menger's Euclidean embedding theorem in both abstract dissimilarity form
(`PaperLib.EuclideanGeometry.exists_dist_sq_eq_iff_abstractCayleyMenger`) and semimetric form
(`PaperLib.EuclideanGeometry.exists_isometry_euclideanSpace_iff_cayleyMenger`), together with a
`4`-point pseudo-Euclidean semimetric sharpness counterexample showing that vanishing of all
`(d + 2)`-point Cayley–Menger determinants does not suffice without the `(d + 3)`-point condition.
All results are proved under standard Lean axioms.

## Main definitions

* `PaperLib.EuclideanGeometry.pseudoEuclideanFourPointSemimetric`: `4`-point pseudo-Euclidean
  semimetric on `Fin 4` realizing the `d = 1` Cayley–Menger conditions through size `3`.

## Main results

* `PaperLib.EuclideanGeometry.abstractCayleyMenger_of_exists_dist_sq_eq`: forward necessity of the
  Cayley–Menger minor sign, nondegenerate `(d + 1)`-simplex, and `(≥ d + 2)`-flatness conditions
  for any spanning family in `EuclideanSpace ℝ (Fin d)`.
* `PaperLib.EuclideanGeometry.exists_dist_sq_eq_of_abstractCayleyMenger`: backward Schur-complement
  realization of a symmetric zero-diagonal dissimilarity satisfying the Cayley–Menger conditions
  up to size `d + 3` by a spanning family in `EuclideanSpace ℝ (Fin d)`.
* `PaperLib.EuclideanGeometry.exists_dist_sq_eq_iff_abstractCayleyMenger`: full equivalence for
  squared distances in `EuclideanSpace ℝ (Fin d)`.
* `PaperLib.EuclideanGeometry.exists_isometry_euclideanSpace_of_cayleyMenger`,
  `PaperLib.EuclideanGeometry.exists_isometry_euclideanSpace_iff_cayleyMenger`: Menger's Euclidean
  embedding theorem for semimetric spaces `(X, ρ)` (`Metric.IsSemimetric ρ`).
* `PaperLib.EuclideanGeometry.pseudoEuclideanFourPointSemimetric_apply`,
  `PaperLib.EuclideanGeometry.isSemimetric_pseudoEuclideanFourPointSemimetric`,
  `PaperLib.EuclideanGeometry.pseudoEuclideanFourPointSemimetric_cayleyMenger_sharpness`: `4`-point
  pseudo-Euclidean semimetric satisfying all `≤ 2`-point minor conditions, `{0, 1}` strict
  positivity, and vanishing of all `3`-point Cayley–Menger determinants while having nonvanishing
  `4`-point Cayley–Menger determinant and failing to embed isometrically into
  `EuclideanSpace ℝ (Fin 1)`.

## References

* K. Menger, "New Foundation of Euclidean Geometry", *American Journal of Mathematics* **53**
  (1931), 721–745, doi:10.2307/2371222.
* I. J. Schoenberg, "Metric spaces and positive definite functions", *Transactions of the
  American Mathematical Society* **44** (1938), 522–536, doi:10.1090/s0002-9947-1938-1501980-0.
* M. M. Deza and M. Laurent, *Geometry of Cuts and Metrics*, Springer-Verlag, Berlin, 1997,
  doi:10.1007/978-3-642-04295-9.
* D. Burago, Y. Burago, and S. Ivanov, *A Course in Metric Geometry*, Graduate Studies in
  Mathematics **33**, American Mathematical Society, 2001, doi:10.1090/gsm/033.
* Victor Alexandrov, *On the existence of two affine-equivalent frameworks with prescribed edge
  lengths in Euclidean $d$-space*, arXiv:2306.13859 (2023) (source licensed under CC BY 4.0).
-/

public section

open scoped Matrix RealInnerProductSpace

namespace PaperLib.EuclideanGeometry

/-! ### 1. Forward and backward abstract Cayley–Menger embedding theorems -/

section AbstractEmbedding

private lemma exists_finset_card_affineIndependent_of_affineSpan_eq_top
    {α : Type*} {d : ℕ} {p : α → EuclideanSpace ℝ (Fin d)}
    (hspan : affineSpan ℝ (Set.range p) = ⊤) :
    ∃ s₀ : Finset α, s₀.card = d + 1 ∧ AffineIndependent ℝ (fun x : ↥s₀ ↦ p x.val) := by
  classical
  obtain ⟨t, ht_sub, ht_span, ht_ind⟩ :=
    exists_affineIndependent ℝ (EuclideanSpace ℝ (Fin d)) (Set.range p)
  have ht_top : affineSpan ℝ t = ⊤ := ht_span.trans hspan
  have hvec_top : vectorSpan ℝ (Set.range ((↑) : t → EuclideanSpace ℝ (Fin d))) = ⊤ := by
    rw [Subtype.range_coe]
    exact AffineSubspace.vectorSpan_eq_top_of_affineSpan_eq_top
      ℝ (EuclideanSpace ℝ (Fin d)) (EuclideanSpace ℝ (Fin d)) ht_top
  have hfd :
      FiniteDimensional ℝ (vectorSpan ℝ (Set.range ((↑) : t → EuclideanSpace ℝ (Fin d)))) := by
    rw [hvec_top]
    infer_instance
  have ht_fin : t.Finite := (finite_vectorSpan_iff_setFinite ℝ ht_ind).mp hfd
  let _ft : Fintype t := ht_fin.fintype
  have ht_card : Fintype.card t = d + 1 := by
    have h1 := (ht_ind.affineSpan_eq_top_iff_card_eq_finrank_add_one).mp (by simpa using ht_top)
    simpa [finrank_euclideanSpace_fin] using h1
  have hpre : ∀ q : t, ∃ a : α, p a = q.val := fun q ↦ ht_sub q.property
  choose g hg using hpre
  have hg_inj : Function.Injective g := by
    intro q₁ q₂ hq
    apply Subtype.ext
    rw [← hg q₁, ← hg q₂, hq]
  let s₀ : Finset α := Finset.univ.image g
  have hs₀_card : s₀.card = d + 1 := by
    rw [Finset.card_image_of_injective _ hg_inj, Finset.card_univ, ht_card]
  let e : ↥s₀ ≃ t :=
    { toFun := fun x ↦ Classical.choose (Finset.mem_image.mp x.property)
      invFun := fun q ↦ ⟨g q, Finset.mem_image_of_mem g (Finset.mem_univ q)⟩
      left_inv := fun x ↦ by
        apply Subtype.ext
        exact (Classical.choose_spec (Finset.mem_image.mp x.property)).2
      right_inv := fun q ↦ by
        apply hg_inj
        exact (Classical.choose_spec (Finset.mem_image.mp
          (Finset.mem_image_of_mem g (Finset.mem_univ q)))).2 }
  have hp_eq : (fun x : ↥s₀ ↦ p x.val) = (fun q : t ↦ q.val) ∘ e := by
    ext x
    have hspec := Classical.choose_spec (Finset.mem_image.mp x.property)
    have hgx : p x.val = p (g (e x)) := congrArg p hspec.2.symm
    exact congrArg (fun u : EuclideanSpace ℝ (Fin d) ↦ u _) (hgx.trans (hg (e x)))
  refine ⟨s₀, hs₀_card, ?_⟩
  rw [hp_eq]
  exact ht_ind.comp_embedding e.toEmbedding

private lemma centeredGramMatrix_eq_gram_of_dist_sq {α : Type*} {d : ℕ}
    {z : α → α → ℝ} {p : α → EuclideanSpace ℝ (Fin d)}
    (hdist : ∀ x y, dist (p x) (p y) ^ 2 = z x y) (s : Finset α) (i₀ : ↥s) :
    centeredGramMatrix (fun x y : ↥s ↦ z x.val y.val) i₀ =
      Matrix.gram ℝ (fun x : {x : ↥s // x ≠ i₀} ↦ p x.val.val -ᵥ p i₀.val) := by
  rw [← centeredGramMatrix_dist_sq_eq_gram (fun x : ↥s ↦ p x.val) i₀]
  congr 1
  ext x y
  exact (hdist x.val y.val).symm

/-- **Forward abstract Cayley–Menger conditions**: for `1 ≤ d`, if
`p : α → EuclideanSpace ℝ (Fin d)` has full affine span `⊤` and realizes the symmetric
zero-diagonal dissimilarity `z` as squared Euclidean distances `dist (p x) (p y) ^ 2 = z x y`,
then `z` satisfies the Cayley–Menger minor sign condition up to size `d + 1`, strict positivity
on some `(d + 1)`-element subset, and vanishing on all subsets of cardinality at least `d + 2`. -/
theorem abstractCayleyMenger_of_exists_dist_sq_eq {α : Type*} [DecidableEq α] {d : ℕ}
    (hd : 1 ≤ d) {z : α → α → ℝ} (hz_diag : ∀ x, z x x = 0)
    (hz_symm : ∀ x y, z x y = z y x) {p : α → EuclideanSpace ℝ (Fin d)}
    (hspan : affineSpan ℝ (Set.range p) = ⊤) (hdist : ∀ x y, dist (p x) (p y) ^ 2 = z x y) :
    (∀ s : Finset α, s.card ≤ d + 1 →
      0 ≤ (-1 : ℝ) ^ s.card * abstractCayleyMengerDet (fun x y : ↥s ↦ z x.val y.val)) ∧
    (∃ s₀ : Finset α, s₀.card = d + 1 ∧
      0 < (-1 : ℝ) ^ (d + 1) * abstractCayleyMengerDet (fun x y : ↥s₀ ↦ z x.val y.val)) ∧
    (∀ s : Finset α, d + 2 ≤ s.card →
      abstractCayleyMengerDet (fun x y : ↥s ↦ z x.val y.val) = 0) := by
  refine ⟨?_, ?_, ?_⟩
  · intro s _
    rcases s.eq_empty_or_nonempty with rfl | ⟨i₀, hi₀⟩
    · simp [abstractCayleyMengerDet_empty]
    · let i₀' : ↥s := ⟨i₀, hi₀⟩
      have hcard : Fintype.card ↥s = (s.card - 1) + 1 := by
        rw [Fintype.card_coe]; have hpos : 0 < s.card := Finset.card_pos.mpr ⟨i₀, hi₀⟩; omega
      have hcm := neg_one_pow_mul_abstractCayleyMengerDet_eq
        (fun x : ↥s ↦ hz_diag x.val) (fun x y : ↥s ↦ hz_symm x.val y.val) i₀' hcard
      rw [Nat.sub_add_cancel (Finset.card_pos.mpr ⟨i₀, hi₀⟩)] at hcm
      rw [hcm, centeredGramMatrix_eq_gram_of_dist_sq hdist s i₀']
      exact mul_nonneg (pow_nonneg (by norm_num) _) (Matrix.posSemidef_gram ℝ _).det_nonneg
  · obtain ⟨s₀, hs₀_card, hs₀_ind⟩ :=
      exists_finset_card_affineIndependent_of_affineSpan_eq_top hspan
    obtain ⟨i₀, hi₀⟩ := Finset.card_pos.mp (by omega : 0 < s₀.card)
    let i₀' : ↥s₀ := ⟨i₀, hi₀⟩
    have hcm := neg_one_pow_mul_abstractCayleyMengerDet_eq
      (fun x : ↥s₀ ↦ hz_diag x.val) (fun x y : ↥s₀ ↦ hz_symm x.val y.val) i₀' (k := d)
      (by simp [hs₀_card])
    have hli : LinearIndependent ℝ (fun x : {x : ↥s₀ // x ≠ i₀'} ↦ p x.val.val -ᵥ p i₀'.val) :=
      (affineIndependent_iff_linearIndependent_vsub ℝ (fun x : ↥s₀ ↦ p x.val) i₀').mp hs₀_ind
    have hpd : (Matrix.gram ℝ (fun x : {x : ↥s₀ // x ≠ i₀'} ↦ p x.val.val -ᵥ p i₀'.val)).PosDef :=
      Matrix.posDef_gram_iff_linearIndependent.mpr hli
    refine ⟨s₀, hs₀_card, ?_⟩
    rw [hcm, centeredGramMatrix_eq_gram_of_dist_sq hdist s₀ i₀']
    exact mul_pos (pow_pos (by norm_num) _) hpd.det_pos
  · intro s hs_card
    obtain ⟨i₀, hi₀⟩ := Finset.card_pos.mp (by omega : 0 < s.card)
    let i₀' : ↥s := ⟨i₀, hi₀⟩
    have hcard : Fintype.card ↥s = (s.card - 1) + 1 := by rw [Fintype.card_coe]; omega
    have hcm := abstractCayleyMengerDet_eq_centeredGramMatrix_det
      (fun x : ↥s ↦ hz_diag x.val) (fun x y : ↥s ↦ hz_symm x.val y.val) i₀' hcard
    have hnot_li :
        ¬ LinearIndependent ℝ (fun x : {x : ↥s // x ≠ i₀'} ↦ p x.val.val -ᵥ p i₀'.val) := by
      intro hli
      have hle := hli.fintype_card_le_finrank
      have hκ_card : Fintype.card {x : ↥s // x ≠ i₀'} = s.card - 1 := by
        rw [Fintype.card_subtype_compl]
        have h1 : Fintype.card {x : ↥s // x = i₀'} = 1 := Fintype.card_unique
        rw [Fintype.card_coe]; omega
      rw [hκ_card, finrank_euclideanSpace_fin] at hle; omega
    have hdet0 :
        (Matrix.gram ℝ (fun x : {x : ↥s // x ≠ i₀'} ↦ p x.val.val -ᵥ p i₀'.val)).det = 0 := by
      by_contra hne
      exact hnot_li (Matrix.det_gram_ne_zero_iff_linearIndependent.mp hne)
    rw [hcm, centeredGramMatrix_eq_gram_of_dist_sq hdist s i₀', hdet0, mul_zero]

private lemma toLp_inner_mulVec_inv_transpose {d : ℕ} {B U : Matrix (Fin d) (Fin d) ℝ}
    (hU : B = Uᵀ * U) (hUdet : U.det ≠ 0) (hBdet : B.det ≠ 0) (x y : Fin d → ℝ) :
    ⟪WithLp.toLp 2 ((Uᵀ)⁻¹ *ᵥ x), WithLp.toLp 2 ((Uᵀ)⁻¹ *ᵥ y)⟫ = x ⬝ᵥ (B⁻¹ *ᵥ y) := by
  have hUT_unit : IsUnit (Uᵀ).det := by
    rw [Matrix.det_transpose]
    exact isUnit_iff_ne_zero.mpr hUdet
  have hU_unit : IsUnit U.det := isUnit_iff_ne_zero.mpr hUdet
  have hB_unit : IsUnit B.det := isUnit_iff_ne_zero.mpr hBdet
  have hUinv : U *ᵥ (U⁻¹ *ᵥ ((Uᵀ)⁻¹ *ᵥ y)) = (Uᵀ)⁻¹ *ᵥ y := by
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv U hU_unit, Matrix.one_mulVec]
  have hB_eq : B *ᵥ (U⁻¹ *ᵥ ((Uᵀ)⁻¹ *ᵥ y)) = y := by
    rw [hU, ← Matrix.mulVec_mulVec, hUinv, Matrix.mulVec_mulVec,
      Matrix.mul_nonsing_inv (Uᵀ) hUT_unit, Matrix.one_mulVec]
  have hinv_eq : U⁻¹ *ᵥ ((Uᵀ)⁻¹ *ᵥ y) = B⁻¹ *ᵥ y := by
    calc
      U⁻¹ *ᵥ ((Uᵀ)⁻¹ *ᵥ y) = (1 : Matrix (Fin d) (Fin d) ℝ) *ᵥ (U⁻¹ *ᵥ ((Uᵀ)⁻¹ *ᵥ y)) := by
        rw [Matrix.one_mulVec]
      _ = (B⁻¹ * B) *ᵥ (U⁻¹ *ᵥ ((Uᵀ)⁻¹ *ᵥ y)) := by rw [Matrix.nonsing_inv_mul B hB_unit]
      _ = B⁻¹ *ᵥ (B *ᵥ (U⁻¹ *ᵥ ((Uᵀ)⁻¹ *ᵥ y))) := by rw [← Matrix.mulVec_mulVec]
      _ = B⁻¹ *ᵥ y := by rw [hB_eq]
  rw [PiLp.inner_apply]
  calc
    ∑ i : Fin d, ⟪((Uᵀ)⁻¹ *ᵥ x) i, ((Uᵀ)⁻¹ *ᵥ y) i⟫ = ((Uᵀ)⁻¹ *ᵥ x) ⬝ᵥ ((Uᵀ)⁻¹ *ᵥ y) := by
      simp only [RCLike.inner_apply, conj_trivial, dotProduct, mul_comm]
    _ = (x ᵥ* ((Uᵀ)⁻¹)ᵀ) ⬝ᵥ ((Uᵀ)⁻¹ *ᵥ y) := by rw [Matrix.vecMul_transpose]
    _ = x ⬝ᵥ (((Uᵀ)⁻¹)ᵀ *ᵥ ((Uᵀ)⁻¹ *ᵥ y)) := (Matrix.dotProduct_mulVec x _ _).symm
    _ = x ⬝ᵥ (U⁻¹ *ᵥ ((Uᵀ)⁻¹ *ᵥ y)) := by
      rw [Matrix.transpose_nonsing_inv, Matrix.transpose_transpose]
    _ = x ⬝ᵥ (B⁻¹ *ᵥ y) := by rw [hinv_eq]

private lemma norm_sq_eq_of_schur_unit {d : ℕ} {B : Matrix (Fin d) (Fin d) ℝ}
    (hBdet : B.det ≠ 0) {M : Matrix (Fin d ⊕ Unit) (Fin d ⊕ Unit) ℝ} (hMdet : M.det = 0)
    (b : Fin d → ℝ) (c : ℝ)
    (h11 : M.toBlocks₁₁ = B) (h12 : ∀ r, M.toBlocks₁₂ r () = b r)
    (h21 : ∀ s, M.toBlocks₂₁ () s = b s) (h22 : M.toBlocks₂₂ () () = c) :
    c = b ⬝ᵥ (B⁻¹ *ᵥ b) := by
  let _inst : Invertible B := (Matrix.isUnit_iff_isUnit_det B).mpr
    (isUnit_iff_ne_zero.mpr hBdet) |>.invertible
  have hM : M = Matrix.fromBlocks B M.toBlocks₁₂ M.toBlocks₂₁ M.toBlocks₂₂ := by
    rw [← h11]
    exact (Matrix.fromBlocks_toBlocks M).symm
  have hschur : M.det = B.det * (M.toBlocks₂₂ - M.toBlocks₂₁ * B⁻¹ * M.toBlocks₁₂).det := by
    conv_lhs => rw [hM]
    rw [Matrix.det_fromBlocks₁₁, Matrix.invOf_eq_nonsing_inv]
  rw [hMdet] at hschur
  have hsdet : (M.toBlocks₂₂ - M.toBlocks₂₁ * B⁻¹ * M.toBlocks₁₂).det = 0 :=
    (mul_eq_zero.mp hschur.symm).resolve_left hBdet
  rw [Matrix.det_unique] at hsdet
  have hmul : (M.toBlocks₂₁ * B⁻¹ * M.toBlocks₁₂) () () = b ⬝ᵥ (B⁻¹ *ᵥ b) := by
    rw [Matrix.mul_assoc, Matrix.mul_apply]
    simp only [Matrix.mul_apply, h21, h12]
    rfl
  simp only [Matrix.sub_apply, h22, hmul, sub_eq_zero] at hsdet
  exact hsdet

private lemma dotProduct_eq_of_schur_fin_two {d : ℕ} {B : Matrix (Fin d) (Fin d) ℝ}
    (hBsymm : B.IsSymm) (hBdet : B.det ≠ 0) {M : Matrix (Fin d ⊕ Fin 2) (Fin d ⊕ Fin 2) ℝ}
    (hMdet : M.det = 0) (bx by_ : Fin d → ℝ) (gxy : ℝ)
    (h11 : M.toBlocks₁₁ = B)
    (h12_0 : ∀ r, M.toBlocks₁₂ r 0 = bx r) (h12_1 : ∀ r, M.toBlocks₁₂ r 1 = by_ r)
    (h21_0 : ∀ s, M.toBlocks₂₁ 0 s = bx s) (h21_1 : ∀ s, M.toBlocks₂₁ 1 s = by_ s)
    (h22_00 : M.toBlocks₂₂ 0 0 = bx ⬝ᵥ (B⁻¹ *ᵥ bx))
    (h22_11 : M.toBlocks₂₂ 1 1 = by_ ⬝ᵥ (B⁻¹ *ᵥ by_))
    (h22_01 : M.toBlocks₂₂ 0 1 = gxy) (h22_10 : M.toBlocks₂₂ 1 0 = gxy) :
    gxy = bx ⬝ᵥ (B⁻¹ *ᵥ by_) := by
  let _inst : Invertible B := (Matrix.isUnit_iff_isUnit_det B).mpr
    (isUnit_iff_ne_zero.mpr hBdet) |>.invertible
  have hM : M = Matrix.fromBlocks B M.toBlocks₁₂ M.toBlocks₂₁ M.toBlocks₂₂ := by
    rw [← h11]
    exact (Matrix.fromBlocks_toBlocks M).symm
  let S := M.toBlocks₂₂ - M.toBlocks₂₁ * B⁻¹ * M.toBlocks₁₂
  have hschur : M.det = B.det * S.det := by
    conv_lhs => rw [hM]
    rw [Matrix.det_fromBlocks₁₁, Matrix.invOf_eq_nonsing_inv]
  rw [hMdet] at hschur
  have hsdet : S.det = 0 := (mul_eq_zero.mp hschur.symm).resolve_left hBdet
  have hquad (a b : Fin 2) (u v : Fin d → ℝ)
      (hu : ∀ s, M.toBlocks₂₁ a s = u s) (hv : ∀ r, M.toBlocks₁₂ r b = v r) :
      (M.toBlocks₂₁ * B⁻¹ * M.toBlocks₁₂) a b = u ⬝ᵥ (B⁻¹ *ᵥ v) := by
    rw [Matrix.mul_assoc, Matrix.mul_apply]
    simp only [Matrix.mul_apply, hu, hv]
    rfl
  have hS00 : S 0 0 = 0 := by
    simp only [S, Matrix.sub_apply, h22_00, hquad 0 0 bx bx h21_0 h12_0, sub_self]
  have hS11 : S 1 1 = 0 := by
    simp only [S, Matrix.sub_apply, h22_11, hquad 1 1 by_ by_ h21_1 h12_1, sub_self]
  have hS01 : S 0 1 = gxy - bx ⬝ᵥ (B⁻¹ *ᵥ by_) := by
    simp only [S, Matrix.sub_apply, h22_01, hquad 0 1 bx by_ h21_0 h12_1]
  have hsymm_dot : by_ ⬝ᵥ (B⁻¹ *ᵥ bx) = bx ⬝ᵥ (B⁻¹ *ᵥ by_) := by
    calc
      by_ ⬝ᵥ (B⁻¹ *ᵥ bx) = (B⁻¹ *ᵥ bx) ⬝ᵥ by_ := dotProduct_comm _ _
      _ = (bx ᵥ* (B⁻¹)ᵀ) ⬝ᵥ by_ := by rw [Matrix.vecMul_transpose]
      _ = bx ⬝ᵥ ((B⁻¹)ᵀ *ᵥ by_) := (Matrix.dotProduct_mulVec bx _ _).symm
      _ = bx ⬝ᵥ ((Bᵀ)⁻¹ *ᵥ by_) := by rw [Matrix.transpose_nonsing_inv]
      _ = bx ⬝ᵥ (B⁻¹ *ᵥ by_) := by rw [hBsymm]
  have hS10 : S 1 0 = gxy - bx ⬝ᵥ (B⁻¹ *ᵥ by_) := by
    simp only [S, Matrix.sub_apply, h22_10, hquad 1 0 by_ bx h21_1 h12_0, hsymm_dot]
  rw [Matrix.det_fin_two, hS00, hS11, hS01, hS10] at hsdet
  nlinarith

private lemma centeredGramMatrix_posDef_of_minors {α : Type*} [DecidableEq α] {d : ℕ}
    {z : α → α → ℝ} (hz_diag : ∀ x, z x x = 0) (hz_symm : ∀ x y, z x y = z y x)
    (hminor : ∀ s : Finset α, s.card ≤ d + 1 →
      0 ≤ (-1 : ℝ) ^ s.card * abstractCayleyMengerDet (fun x y : ↥s ↦ z x.val y.val))
    {s₀ : Finset α} (hs₀_card : s₀.card = d + 1)
    (hs₀_det : abstractCayleyMengerDet (fun x y : ↥s₀ ↦ z x.val y.val) ≠ 0)
    (i₀ : ↥s₀) :
    (centeredGramMatrix (fun x y : ↥s₀ ↦ z x.val y.val) i₀).PosDef := by
  let κ := {x : ↥s₀ // x ≠ i₀}
  have hk_card : Fintype.card κ = d := by
    change Fintype.card {x : ↥s₀ // x ≠ i₀} = d
    rw [Fintype.card_subtype_compl]
    have h1 : Fintype.card {x : ↥s₀ // x = i₀} = 1 := Fintype.card_unique
    have hs₀_fin : Fintype.card ↥s₀ = d + 1 := by simp [hs₀_card]
    omega
  let B : Matrix κ κ ℝ := centeredGramMatrix (fun x y : ↥s₀ ↦ z x.val y.val) i₀
  have hB_symm : B.IsSymm := isSymm_centeredGramMatrix (fun x y ↦ hz_symm x.val y.val) i₀
  have hB_pm : ∀ t : Finset κ, 0 ≤ B.principalMinor t := by
    intro t
    have hpm_eq := two_pow_mul_principalMinor_centeredGramMatrix_eq
      (fun x : ↥s₀ ↦ hz_diag x.val) (fun x y : ↥s₀ ↦ hz_symm x.val y.val) i₀ t
    let t' : Finset ↥s₀ := insert i₀ (t.image Subtype.val)
    let u : Finset α := t'.map ⟨Subtype.val, Subtype.val_injective⟩
    have hi₀_not : i₀ ∉ t.image Subtype.val := by
      simp only [Finset.mem_image, not_exists, not_and]
      intro a _ ha
      exact a.property ha
    have ht'_card : t'.card = t.card + 1 := by
      rw [Finset.card_insert_of_notMem hi₀_not,
        Finset.card_image_of_injective _ Subtype.val_injective]
    have hu_card : u.card ≤ d + 1 := by
      rw [Finset.card_map, ht'_card]
      have ht_le : t.card ≤ Fintype.card κ := Finset.card_le_univ t
      omega
    have hdet_eq : abstractCayleyMengerDet (fun a b : ↥t' ↦ z a.val b.val) =
        abstractCayleyMengerDet (fun a b : ↥u ↦ z a.val b.val) :=
      abstractCayleyMengerDet_comp_equiv (fun a b : ↥u ↦ z a.val b.val)
        (t'.equivMap ⟨Subtype.val, Subtype.val_injective⟩)
    have hnonneg : 0 ≤ 2 ^ t.card * B.principalMinor t := by
      rw [hpm_eq, hdet_eq, show t.card + 1 = u.card by rw [Finset.card_map, ht'_card]]
      exact hminor u hu_card
    exact nonneg_of_mul_nonneg_right hnonneg (pow_pos (by norm_num) _)
  have hB_det_pos : 0 < B.det := by
    have hcm := neg_one_pow_mul_abstractCayleyMengerDet_eq
      (fun x : ↥s₀ ↦ hz_diag x.val) (fun x y : ↥s₀ ↦ hz_symm x.val y.val) i₀
      (k := d) (by simp [hs₀_card])
    have hs₀_nonneg := hminor s₀ (by omega)
    rw [hs₀_card] at hs₀_nonneg
    have hne : (-1 : ℝ) ^ (d + 1) * abstractCayleyMengerDet (fun x y : ↥s₀ ↦ z x.val y.val) ≠ 0 :=
      mul_ne_zero (pow_ne_zero _ (by norm_num)) hs₀_det
    have hpos : 0 < (-1 : ℝ) ^ (d + 1) * abstractCayleyMengerDet (fun x y : ↥s₀ ↦ z x.val y.val) :=
      lt_of_le_of_ne hs₀_nonneg hne.symm
    rw [hcm] at hpos
    exact pos_of_mul_pos_right hpos (pow_nonneg (by norm_num) _)
  exact PaperLib.Matrix.IsSymm.posDef_of_forall_principalMinor_nonneg_of_det_pos
    hB_symm hB_pm hB_det_pos

private lemma dotProduct_inv_eq_of_insert_flat {α : Type*} [DecidableEq α] {d : ℕ}
    {z : α → α → ℝ} (hz_diag : ∀ x, z x x = 0) (hz_symm : ∀ x y, z x y = z y x)
    {s₀ : Finset α} (hs₀_card : s₀.card = d + 1) (i₀ : ↥s₀)
    (e : {x : ↥s₀ // x ≠ i₀} ≃ Fin d)
    {Bfin : Matrix (Fin d) (Fin d) ℝ}
    (hBfin : Bfin = (centeredGramMatrix (fun x y : ↥s₀ ↦ z x.val y.val) i₀).submatrix e.symm e.symm)
    (hBfin_det : Bfin.det ≠ 0)
    (b : α → Fin d → ℝ)
    (hb : ∀ x r, b x r = (z i₀.val x + z i₀.val (e.symm r).val.val - z (e.symm r).val.val x) / 2)
    {x : α} (hx : x ∉ s₀)
    (hflat_x : abstractCayleyMengerDet (fun a b : ↥(insert x s₀) ↦ z a.val b.val) = 0) :
    z i₀.val x = b x ⬝ᵥ (Bfin⁻¹ *ᵥ b x) := by
  let t := insert x s₀
  have ht_card : t.card = d + 2 := by
    rw [Finset.card_insert_of_notMem hx, hs₀_card]
  let i₀' : ↥t := ⟨i₀.val, Finset.mem_insert_of_mem i₀.property⟩
  have hi₀'_val : i₀'.val = i₀.val := rfl
  have hcard_t : Fintype.card ↥t = (d + 1) + 1 := by simp [ht_card]
  have hcm := abstractCayleyMengerDet_eq_centeredGramMatrix_det
    (fun a : ↥t ↦ hz_diag a.val) (fun a b : ↥t ↦ hz_symm a.val b.val) i₀' hcard_t
  rw [hflat_x] at hcm
  have hcg_det : (centeredGramMatrix (fun a b : ↥t ↦ z a.val b.val) i₀').det = 0 := by
    have hcoeff : (-1 : ℝ) ^ (d + 2) * 2 ^ (d + 1) ≠ 0 := by positivity
    exact (mul_eq_zero.mp hcm.symm).resolve_left hcoeff
  have hxi : x ≠ i₀.val := fun h ↦ hx (h ▸ i₀.property)
  let e₁ : Fin d ⊕ Unit ≃ {a : ↥t // a ≠ i₀'} :=
    { toFun := Sum.elim
        (fun r ↦ ⟨⟨(e.symm r).val.val, Finset.mem_insert_of_mem (e.symm r).val.property⟩,
          fun h ↦ (e.symm r).property (Subtype.ext (congrArg (Subtype.val : ↥t → α) h))⟩)
        (fun _ ↦ ⟨⟨x, Finset.mem_insert_self x s₀⟩,
          fun h ↦ hxi (congrArg (Subtype.val : ↥t → α) h)⟩)
      invFun := fun a ↦
        if hmem : a.val.val ∈ s₀ then
          Sum.inl (e ⟨⟨a.val.val, hmem⟩,
            fun h ↦ a.property (Subtype.ext (congrArg (Subtype.val : ↥s₀ → α) h))⟩)
        else Sum.inr ()
      left_inv := fun y ↦ by
        rcases y with r | ⟨⟩
        · simp [(e.symm r).val.property]
        · simp [hx]
      right_inv := fun a ↦ by
        by_cases hmem : a.val.val ∈ s₀
        · apply Subtype.ext; apply Subtype.ext; simp [hmem]
        · have hax : a.val.val = x := by
            rcases Finset.mem_insert.mp a.val.property with h | h
            · exact h
            · exact absurd h hmem
          apply Subtype.ext; apply Subtype.ext; dsimp only
          split_ifs
          exact hax.symm }
  have he₁_inl (r : Fin d) : (e₁ (Sum.inl r)).val.val = (e.symm r).val.val := rfl
  have he₁_inr : (e₁ (Sum.inr ())).val.val = x := rfl
  let M₁ := (centeredGramMatrix (fun a b : ↥t ↦ z a.val b.val) i₀').submatrix e₁ e₁
  have hM₁_det : M₁.det = 0 := by
    rw [Matrix.det_submatrix_equiv_self e₁, hcg_det]
  have h11 : M₁.toBlocks₁₁ = Bfin := by
    ext r s
    dsimp only [M₁, Matrix.toBlocks₁₁, Matrix.submatrix_apply, Matrix.of_apply]
    rw [hBfin, Matrix.submatrix_apply, centeredGramMatrix_apply, centeredGramMatrix_apply,
      hi₀'_val, he₁_inl, he₁_inl]
  have h12 : ∀ r, M₁.toBlocks₁₂ r () = b x r := fun r ↦ by
    dsimp only [M₁, Matrix.toBlocks₁₂, Matrix.submatrix_apply, Matrix.of_apply]
    rw [centeredGramMatrix_apply, hi₀'_val, he₁_inl, he₁_inr, hb]; ring
  have h21 : ∀ s, M₁.toBlocks₂₁ () s = b x s := fun s ↦ by
    dsimp only [M₁, Matrix.toBlocks₂₁, Matrix.submatrix_apply, Matrix.of_apply]
    rw [centeredGramMatrix_apply, hi₀'_val, he₁_inl, he₁_inr, hb, hz_symm x]
  have h22 : M₁.toBlocks₂₂ () () = z i₀.val x := by
    dsimp only [M₁, Matrix.toBlocks₂₂, Matrix.submatrix_apply, Matrix.of_apply]
    rw [centeredGramMatrix_apply, hi₀'_val, he₁_inr, hz_diag]; ring
  exact norm_sq_eq_of_schur_unit hBfin_det hM₁_det (b x) (z i₀.val x) h11 h12 h21 h22

private lemma dotProduct_inv_eq_of_insert_two_flat {α : Type*} [DecidableEq α] {d : ℕ}
    {z : α → α → ℝ} (hz_diag : ∀ x, z x x = 0) (hz_symm : ∀ x y, z x y = z y x)
    {s₀ : Finset α} (hs₀_card : s₀.card = d + 1) (i₀ : ↥s₀)
    (e : {x : ↥s₀ // x ≠ i₀} ≃ Fin d)
    {Bfin : Matrix (Fin d) (Fin d) ℝ}
    (hBfin : Bfin = (centeredGramMatrix (fun x y : ↥s₀ ↦ z x.val y.val) i₀).submatrix e.symm e.symm)
    (hBfin_symm : Bfin.IsSymm) (hBfin_det : Bfin.det ≠ 0)
    (b : α → Fin d → ℝ)
    (hb : ∀ x r, b x r = (z i₀.val x + z i₀.val (e.symm r).val.val - z (e.symm r).val.val x) / 2)
    {x y : α} (hxy : x ≠ y) (hx : x ∉ s₀) (hy : y ∉ s₀)
    (hbx : b x ⬝ᵥ (Bfin⁻¹ *ᵥ b x) = z i₀.val x)
    (hby : b y ⬝ᵥ (Bfin⁻¹ *ᵥ b y) = z i₀.val y)
    (hflat_xy :
      abstractCayleyMengerDet (fun a b : ↥(insert x (insert y s₀)) ↦ z a.val b.val) = 0) :
    (z i₀.val x + z i₀.val y - z x y) / 2 = b x ⬝ᵥ (Bfin⁻¹ *ᵥ b y) := by
  let t := insert x (insert y s₀)
  have hx_not : x ∉ insert y s₀ := by
    simp only [Finset.mem_insert, not_or]
    exact ⟨hxy, hx⟩
  have ht_card : t.card = d + 3 := by
    rw [Finset.card_insert_of_notMem hx_not, Finset.card_insert_of_notMem hy, hs₀_card]
  let i₀' : ↥t := ⟨i₀.val, Finset.mem_insert_of_mem (Finset.mem_insert_of_mem i₀.property)⟩
  have hi₀'_val : i₀'.val = i₀.val := rfl
  have hcard_t : Fintype.card ↥t = (d + 2) + 1 := by simp [ht_card]
  have hcm := abstractCayleyMengerDet_eq_centeredGramMatrix_det
    (fun a : ↥t ↦ hz_diag a.val) (fun a b : ↥t ↦ hz_symm a.val b.val) i₀' hcard_t
  rw [hflat_xy] at hcm
  have hcg_det : (centeredGramMatrix (fun a b : ↥t ↦ z a.val b.val) i₀').det = 0 := by
    have hcoeff : (-1 : ℝ) ^ (d + 3) * 2 ^ (d + 2) ≠ 0 := by positivity
    exact (mul_eq_zero.mp hcm.symm).resolve_left hcoeff
  have hxi : x ≠ i₀.val := fun h ↦ hx (h ▸ i₀.property)
  have hyi : y ≠ i₀.val := fun h ↦ hy (h ▸ i₀.property)
  let e₂ : Fin d ⊕ Fin 2 ≃ {a : ↥t // a ≠ i₀'} :=
    { toFun := Sum.elim
        (fun r ↦ ⟨⟨(e.symm r).val.val,
          Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (e.symm r).val.property)⟩,
          fun h ↦ (e.symm r).property (Subtype.ext (congrArg (Subtype.val : ↥t → α) h))⟩)
        (fun k ↦ if k = 0 then
            ⟨⟨x, Finset.mem_insert_self x _⟩, fun h ↦ hxi (congrArg (Subtype.val : ↥t → α) h)⟩
          else
            ⟨⟨y, Finset.mem_insert_of_mem (Finset.mem_insert_self y _)⟩,
              fun h ↦ hyi (congrArg (Subtype.val : ↥t → α) h)⟩)
      invFun := fun a ↦
        if hmem : a.val.val ∈ s₀ then
          Sum.inl (e ⟨⟨a.val.val, hmem⟩,
            fun h ↦ a.property (Subtype.ext (congrArg (Subtype.val : ↥s₀ → α) h))⟩)
        else if a.val.val = x then Sum.inr 0
        else Sum.inr 1
      left_inv := fun q ↦ by
        rcases q with r | k
        · simp [(e.symm r).val.property]
        · fin_cases k
          · simp [hx]
          · simp [hy, Ne.symm hxy]
      right_inv := fun a ↦ by
        by_cases hmem : a.val.val ∈ s₀
        · apply Subtype.ext; apply Subtype.ext; simp [hmem]
        · by_cases hax : a.val.val = x
          · apply Subtype.ext; apply Subtype.ext; dsimp only
            split_ifs
            exact hax.symm
          · have hay : a.val.val = y := by
              rcases Finset.mem_insert.mp a.val.property with h | h
              · exact absurd h hax
              · rcases Finset.mem_insert.mp h with h | h
                · exact h
                · exact absurd h hmem
            apply Subtype.ext; apply Subtype.ext; dsimp only
            split_ifs
            exact hay.symm }
  have he₂_inl (r : Fin d) : (e₂ (Sum.inl r)).val.val = (e.symm r).val.val := rfl
  have he₂_inr0 : (e₂ (Sum.inr 0)).val.val = x := rfl
  have he₂_inr1 : (e₂ (Sum.inr 1)).val.val = y := rfl
  let M₂ := (centeredGramMatrix (fun a b : ↥t ↦ z a.val b.val) i₀').submatrix e₂ e₂
  have hM₂_det : M₂.det = 0 := by
    rw [Matrix.det_submatrix_equiv_self e₂, hcg_det]
  have h11 : M₂.toBlocks₁₁ = Bfin := by
    ext r s
    dsimp only [M₂, Matrix.toBlocks₁₁, Matrix.submatrix_apply, Matrix.of_apply]
    rw [hBfin, Matrix.submatrix_apply, centeredGramMatrix_apply, centeredGramMatrix_apply,
      hi₀'_val, he₂_inl, he₂_inl]
  have h12_0 : ∀ r, M₂.toBlocks₁₂ r 0 = b x r := fun r ↦ by
    dsimp only [M₂, Matrix.toBlocks₁₂, Matrix.submatrix_apply, Matrix.of_apply]
    rw [centeredGramMatrix_apply, hi₀'_val, he₂_inl, he₂_inr0, hb]; ring
  have h12_1 : ∀ r, M₂.toBlocks₁₂ r 1 = b y r := fun r ↦ by
    dsimp only [M₂, Matrix.toBlocks₁₂, Matrix.submatrix_apply, Matrix.of_apply]
    rw [centeredGramMatrix_apply, hi₀'_val, he₂_inl, he₂_inr1, hb]; ring
  have h21_0 : ∀ s, M₂.toBlocks₂₁ 0 s = b x s := fun s ↦ by
    dsimp only [M₂, Matrix.toBlocks₂₁, Matrix.submatrix_apply, Matrix.of_apply]
    rw [centeredGramMatrix_apply, hi₀'_val, he₂_inl, he₂_inr0, hb, hz_symm x]
  have h21_1 : ∀ s, M₂.toBlocks₂₁ 1 s = b y s := fun s ↦ by
    dsimp only [M₂, Matrix.toBlocks₂₁, Matrix.submatrix_apply, Matrix.of_apply]
    rw [centeredGramMatrix_apply, hi₀'_val, he₂_inl, he₂_inr1, hb, hz_symm y]
  have h22_00 : M₂.toBlocks₂₂ 0 0 = b x ⬝ᵥ (Bfin⁻¹ *ᵥ b x) := by
    rw [hbx]; dsimp only [M₂, Matrix.toBlocks₂₂, Matrix.submatrix_apply, Matrix.of_apply]
    rw [centeredGramMatrix_apply, hi₀'_val, he₂_inr0, hz_diag]; ring
  have h22_11 : M₂.toBlocks₂₂ 1 1 = b y ⬝ᵥ (Bfin⁻¹ *ᵥ b y) := by
    rw [hby]; dsimp only [M₂, Matrix.toBlocks₂₂, Matrix.submatrix_apply, Matrix.of_apply]
    rw [centeredGramMatrix_apply, hi₀'_val, he₂_inr1, hz_diag]; ring
  have h22_01 : M₂.toBlocks₂₂ 0 1 = (z i₀.val x + z i₀.val y - z x y) / 2 := by
    dsimp only [M₂, Matrix.toBlocks₂₂, Matrix.submatrix_apply, Matrix.of_apply]
    rw [centeredGramMatrix_apply, hi₀'_val, he₂_inr0, he₂_inr1]
  have h22_10 : M₂.toBlocks₂₂ 1 0 = (z i₀.val x + z i₀.val y - z x y) / 2 := by
    dsimp only [M₂, Matrix.toBlocks₂₂, Matrix.submatrix_apply, Matrix.of_apply]
    rw [centeredGramMatrix_apply, hi₀'_val, he₂_inr0, he₂_inr1, hz_symm y x]; ring
  exact dotProduct_eq_of_schur_fin_two hBfin_symm hBfin_det hM₂_det
    (b x) (b y) ((z i₀.val x + z i₀.val y - z x y) / 2)
    h11 h12_0 h12_1 h21_0 h21_1 h22_00 h22_11 h22_01 h22_10

/-- **Backward abstract Cayley–Menger embedding theorem**: for `1 ≤ d`, if a symmetric,
nonnegative, zero-diagonal dissimilarity `z : α → α → ℝ` satisfies the Cayley–Menger minor sign
condition up to size `d + 1`, has a nondegenerate `(d + 1)`-element subset, and has vanishing
Cayley–Menger determinant on all `(d + 2)`- and `(d + 3)`-element subsets, then `z` is realized
as squared distances `dist (p x) (p y) ^ 2 = z x y` by a family
`p : α → EuclideanSpace ℝ (Fin d)` with full affine span `⊤`. -/
theorem exists_dist_sq_eq_of_abstractCayleyMenger {α : Type*} [DecidableEq α] {d : ℕ}
    (hd : 1 ≤ d) {z : α → α → ℝ} (hz_diag : ∀ x, z x x = 0)
    (hz_symm : ∀ x y, z x y = z y x) (hz_nonneg : ∀ x y, 0 ≤ z x y)
    (hminor : ∀ s : Finset α, s.card ≤ d + 1 →
      0 ≤ (-1 : ℝ) ^ s.card * abstractCayleyMengerDet (fun x y : ↥s ↦ z x.val y.val))
    (hsimplex : ∃ s₀ : Finset α, s₀.card = d + 1 ∧
      abstractCayleyMengerDet (fun x y : ↥s₀ ↦ z x.val y.val) ≠ 0)
    (hflat : ∀ s : Finset α, s.card = d + 2 ∨ s.card = d + 3 →
      abstractCayleyMengerDet (fun x y : ↥s ↦ z x.val y.val) = 0) :
    ∃ p : α → EuclideanSpace ℝ (Fin d),
      affineSpan ℝ (Set.range p) = ⊤ ∧ ∀ x y, dist (p x) (p y) ^ 2 = z x y := by
  obtain ⟨s₀, hs₀_card, hs₀_det⟩ := hsimplex
  obtain ⟨i₀_val, hi₀⟩ := Finset.card_pos.mp (by omega : 0 < s₀.card)
  let i₀ : ↥s₀ := ⟨i₀_val, hi₀⟩
  let κ := {x : ↥s₀ // x ≠ i₀}
  have hk_card : Fintype.card κ = d := by
    change Fintype.card {x : ↥s₀ // x ≠ i₀} = d
    rw [Fintype.card_subtype_compl]
    have h1 : Fintype.card {x : ↥s₀ // x = i₀} = 1 := Fintype.card_unique
    have hs₀_fin : Fintype.card ↥s₀ = d + 1 := by simp [hs₀_card]
    omega
  let B : Matrix κ κ ℝ := centeredGramMatrix (fun x y : ↥s₀ ↦ z x.val y.val) i₀
  have hB_symm : B.IsSymm := isSymm_centeredGramMatrix (fun x y ↦ hz_symm x.val y.val) i₀
  have hB_pd : B.PosDef :=
    centeredGramMatrix_posDef_of_minors hz_diag hz_symm hminor hs₀_card hs₀_det i₀
  let e : κ ≃ Fin d := Fintype.equivFinOfCardEq hk_card
  let Bfin : Matrix (Fin d) (Fin d) ℝ := B.submatrix e.symm e.symm
  have hBfin_pd : Bfin.PosDef := hB_pd.submatrix e.symm.injective
  have hBfin_symm : Bfin.IsSymm := hB_symm.submatrix e.symm
  have hBfin_det_ne : Bfin.det ≠ 0 := hBfin_pd.det_pos.ne'
  obtain ⟨U, hU⟩ := Matrix.posSemidef_iff_eq_conjTranspose_mul_self.mp hBfin_pd.posSemidef
  have hUT_U : Bfin = Uᵀ * U := by simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using hU
  have hU_det : U.det ≠ 0 := fun h0 ↦ hBfin_det_ne (by
    rw [hUT_U, Matrix.det_mul, Matrix.det_transpose, h0, mul_zero])
  have hUT_unit : IsUnit (Uᵀ).det := isUnit_iff_ne_zero.mpr (by simpa using hU_det)
  let b : α → Fin d → ℝ :=
    fun x r ↦ (z i₀.val x + z i₀.val (e.symm r).val.val - z (e.symm r).val.val x) / 2
  let p : α → EuclideanSpace ℝ (Fin d) := fun x ↦ WithLp.toLp 2 ((Uᵀ)⁻¹ *ᵥ b x)
  let v : κ → EuclideanSpace ℝ (Fin d) := fun j ↦ WithLp.toLp 2 (fun r ↦ U r (e j))
  have hp_i₀ : p i₀.val = 0 := by
    have hb0 : b i₀.val = 0 := funext fun r ↦ by simp [b, hz_diag, hz_symm]
    simp [p, hb0]
  have hp_mem : ∀ j : κ, p j.val.val = v j := fun j ↦ by
    have hb_eq : b j.val.val = Uᵀ *ᵥ (fun r ↦ U r (e j)) := funext fun r ↦ by
      have hBentry : Bfin r (e j) = b j.val.val r := by
        simp [Bfin, B, centeredGramMatrix_apply, b]; ring
      rw [← hBentry, hUT_U, Matrix.mul_apply]; rfl
    have hmul : (Uᵀ)⁻¹ *ᵥ b j.val.val = fun r ↦ U r (e j) := by
      rw [hb_eq, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul (Uᵀ) hUT_unit, Matrix.one_mulVec]
    simp [p, v, hmul]
  have hinner_v_p : ∀ (j : κ) (x : α),
      ⟪v j, p x⟫ = (z i₀.val x + z i₀.val j.val.val - z j.val.val x) / 2 := by
    intro j x
    rw [PiLp.inner_apply]
    have hdot :
        (∑ r : Fin d, ⟪U r (e j), ((Uᵀ)⁻¹ *ᵥ b x) r⟫) = (Uᵀ *ᵥ ((Uᵀ)⁻¹ *ᵥ b x)) (e j) := by
      simp only [RCLike.inner_apply, conj_trivial, Matrix.mulVec, dotProduct,
        Matrix.transpose_apply]
      refine Finset.sum_congr rfl fun r _ ↦ ?_; ring
    rw [hdot, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv (Uᵀ) hUT_unit, Matrix.one_mulVec]
    simp [b]
  have hnorm_p_sq : ∀ x : α, ‖p x‖ ^ 2 = z i₀.val x := by
    intro x
    by_cases hx : x ∈ s₀
    · by_cases hxi : x = i₀.val
      · rw [hxi, hp_i₀, hz_diag]; norm_num
      · let j : κ := ⟨⟨x, hx⟩, fun h ↦ hxi (congrArg Subtype.val h)⟩
        have hpx : p x = v j := hp_mem j
        have hinner := hinner_v_p j x
        rw [← hpx] at hinner
        rw [← real_inner_self_eq_norm_sq, hinner, hz_diag]; ring
    · have hflat_x : abstractCayleyMengerDet (fun a b : ↥(insert x s₀) ↦ z a.val b.val) = 0 :=
        hflat (insert x s₀) (Or.inl (by rw [Finset.card_insert_of_notMem hx, hs₀_card]))
      have hdot_eq := dotProduct_inv_eq_of_insert_flat hz_diag hz_symm hs₀_card i₀ e rfl
        hBfin_det_ne b (fun _ _ ↦ rfl) hx hflat_x
      rw [← real_inner_self_eq_norm_sq, show p x = WithLp.toLp 2 ((Uᵀ)⁻¹ *ᵥ b x) from rfl,
        toLp_inner_mulVec_inv_transpose hUT_U hU_det hBfin_det_ne, ← hdot_eq]
  have hdist_sq : ∀ x y : α, dist (p x) (p y) ^ 2 = z x y := by
    intro x y
    by_cases hxy : x = y
    · subst hxy; simp [hz_diag]
    · by_cases hx : x ∈ s₀
      · by_cases hxi : x = i₀.val
        · subst hxi; rw [hp_i₀, dist_zero_left, hnorm_p_sq]
        · let j : κ := ⟨⟨x, hx⟩, fun h ↦ hxi (congrArg Subtype.val h)⟩
          have hpx : p x = v j := hp_mem j
          rw [dist_eq_norm, norm_sub_sq_real, hnorm_p_sq x, hnorm_p_sq y, hpx, hinner_v_p j y]
          ring
      · by_cases hy : y ∈ s₀
        · by_cases hyi : y = i₀.val
          · subst hyi; rw [hp_i₀, dist_zero_right, hnorm_p_sq, hz_symm]
          · let j : κ := ⟨⟨y, hy⟩, fun h ↦ hyi (congrArg Subtype.val h)⟩
            have hpy : p y = v j := hp_mem j
            rw [dist_eq_norm, norm_sub_sq_real, real_inner_comm (p y) (p x),
              hnorm_p_sq x, hnorm_p_sq y, hpy, hinner_v_p j x, hz_symm x y]; ring
        · have hx_not : x ∉ insert y s₀ := by
            simp only [Finset.mem_insert, not_or]; exact ⟨hxy, hx⟩
          have hflat_xy :
              abstractCayleyMengerDet (fun a b : ↥(insert x (insert y s₀)) ↦ z a.val b.val) = 0 :=
            hflat (insert x (insert y s₀)) (Or.inr (by
              rw [Finset.card_insert_of_notMem hx_not, Finset.card_insert_of_notMem hy,
                hs₀_card]))
          have hdot_w (u : α) : b u ⬝ᵥ (Bfin⁻¹ *ᵥ b u) = z i₀.val u := by
            rw [← toLp_inner_mulVec_inv_transpose hUT_U hU_det hBfin_det_ne,
              show WithLp.toLp 2 ((Uᵀ)⁻¹ *ᵥ b u) = p u from rfl, real_inner_self_eq_norm_sq,
              hnorm_p_sq u]
          have hg_eq := dotProduct_inv_eq_of_insert_two_flat hz_diag hz_symm hs₀_card i₀ e rfl
            hBfin_symm hBfin_det_ne b (fun _ _ ↦ rfl) hxy hx hy (hdot_w x) (hdot_w y) hflat_xy
          have hinner_xy : ⟪p x, p y⟫ = (z i₀.val x + z i₀.val y - z x y) / 2 := by
            rw [show p x = WithLp.toLp 2 ((Uᵀ)⁻¹ *ᵥ b x) from rfl,
              show p y = WithLp.toLp 2 ((Uᵀ)⁻¹ *ᵥ b y) from rfl,
              toLp_inner_mulVec_inv_transpose hUT_U hU_det hBfin_det_ne, ← hg_eq]
          rw [dist_eq_norm, norm_sub_sq_real, hnorm_p_sq x, hnorm_p_sq y, hinner_xy]; ring
  have hdist_sqrt : ∀ x y : α, dist (p x) (p y) = Real.sqrt (z x y) := fun x y ↦ by
    rw [← hdist_sq x y, Real.sqrt_sq dist_nonneg]
  have hgram_v : Matrix.gram ℝ v = B := by
    ext i j
    rw [Matrix.gram_apply, ← hp_mem j, hinner_v_p i j.val.val]
    simp [B, centeredGramMatrix_apply, hz_symm]
    ring
  have hv_li : LinearIndependent ℝ v :=
    Matrix.linearIndependent_of_posDef_gram (hgram_v.symm ▸ hB_pd)
  have hv_span : Submodule.span ℝ (Set.range v) = ⊤ :=
    hv_li.span_eq_top_of_card_eq_finrank' (by rw [hk_card, finrank_euclideanSpace_fin])
  have hvec_span : vectorSpan ℝ (Set.range p) = ⊤ := by
    refine eq_top_iff.mpr ?_
    rw [← hv_span, Submodule.span_le]
    rintro _ ⟨j, rfl⟩
    rw [← hp_mem j, show p j.val.val = p j.val.val -ᵥ p i₀.val by simp [hp_i₀]]
    exact vsub_mem_vectorSpan ℝ ⟨j.val.val, rfl⟩ ⟨i₀.val, rfl⟩
  have haff_span : affineSpan ℝ (Set.range p) = ⊤ :=
    (AffineSubspace.affineSpan_eq_top_iff_vectorSpan_eq_top_of_nonempty
      ℝ (EuclideanSpace ℝ (Fin d)) (EuclideanSpace ℝ (Fin d))
      (s := Set.range p) ⟨p i₀.val, ⟨i₀.val, rfl⟩⟩).mpr hvec_span
  exact ⟨p, haff_span, fun x y ↦ by rw [hdist_sqrt x y, Real.sq_sqrt (hz_nonneg x y)]⟩

/-- **Full abstract Cayley–Menger characterization**: for `1 ≤ d`, a symmetric, nonnegative,
zero-diagonal dissimilarity `z : α → α → ℝ` is realized as squared Euclidean distances by a
spanning family in `EuclideanSpace ℝ (Fin d)` if and only if all principal Cayley–Menger minors
up to size `d + 1` have the alternating sign `(-1)^|s|`, some `(d + 1)`-element subset has
strict sign, and all `(d + 2)`- and `(d + 3)`-element subsets have vanishing Cayley–Menger
determinant. -/
theorem exists_dist_sq_eq_iff_abstractCayleyMenger {α : Type*} [DecidableEq α] {d : ℕ}
    (hd : 1 ≤ d) {z : α → α → ℝ} (hz_diag : ∀ x, z x x = 0)
    (hz_symm : ∀ x y, z x y = z y x) (hz_nonneg : ∀ x y, 0 ≤ z x y) :
    (∃ p : α → EuclideanSpace ℝ (Fin d),
      affineSpan ℝ (Set.range p) = ⊤ ∧ ∀ x y, dist (p x) (p y) ^ 2 = z x y) ↔
      (∀ s : Finset α, s.card ≤ d + 1 →
        0 ≤ (-1 : ℝ) ^ s.card * abstractCayleyMengerDet (fun x y : ↥s ↦ z x.val y.val)) ∧
      (∃ s₀ : Finset α, s₀.card = d + 1 ∧
        0 < (-1 : ℝ) ^ (d + 1) * abstractCayleyMengerDet (fun x y : ↥s₀ ↦ z x.val y.val)) ∧
      (∀ s : Finset α, s.card = d + 2 ∨ s.card = d + 3 →
        abstractCayleyMengerDet (fun x y : ↥s ↦ z x.val y.val) = 0) := by
  refine ⟨?_, ?_⟩
  · rintro ⟨p, hspan, hdist⟩
    obtain ⟨hminor, hsimplex, hflat⟩ :=
      abstractCayleyMenger_of_exists_dist_sq_eq hd hz_diag hz_symm hspan hdist
    refine ⟨hminor, hsimplex, fun s hs ↦ hflat s (by omega)⟩
  · rintro ⟨hminor, ⟨s₀, hs₀_card, hs₀_pos⟩, hflat⟩
    exact exists_dist_sq_eq_of_abstractCayleyMenger hd hz_diag hz_symm hz_nonneg hminor
      ⟨s₀, hs₀_card, right_ne_zero_of_mul hs₀_pos.ne'⟩ hflat

end AbstractEmbedding

/-! ### 2. Menger's Euclidean embedding theorem for semimetric spaces -/

section MengerTheorem

/-- **Menger's Euclidean embedding theorem (sufficiency)**: for `1 ≤ d`, a semimetric space
`(X, ρ)` admits an isometric embedding `f : X → EuclideanSpace ℝ (Fin d)` with full affine span
`⊤` provided its Cayley–Menger determinants satisfy `(-1)^|s| * cmd(s) ≥ 0` for `|s| ≤ d + 1`,
`cmd(s₀) ≠ 0` for some `s₀` with `|s₀| = d + 1`, and `cmd(s) = 0` for all `|s| ∈ {d + 2, d + 3}`. -/
theorem exists_isometry_euclideanSpace_of_cayleyMenger {X : Type*} {ρ : X → X → ℝ}
    (hρ : Metric.IsSemimetric ρ) {d : ℕ} (hd : 1 ≤ d)
    (hminor : ∀ s : Finset X, s.card ≤ d + 1 →
      0 ≤ (-1 : ℝ) ^ s.card * cayleyMengerDetFinset ρ s)
    (hsimplex : ∃ s₀ : Finset X, s₀.card = d + 1 ∧ cayleyMengerDetFinset ρ s₀ ≠ 0)
    (hflat : ∀ s : Finset X, s.card = d + 2 ∨ s.card = d + 3 →
      cayleyMengerDetFinset ρ s = 0) :
    ∃ f : X → EuclideanSpace ℝ (Fin d),
      affineSpan ℝ (Set.range f) = ⊤ ∧ ∀ x y, dist (f x) (f y) = ρ x y := by
  classical
  let z : X → X → ℝ := fun x y ↦ ρ x y ^ 2
  have hz_diag : ∀ x, z x x = 0 := fun x ↦ by simp [z, hρ.self x]
  have hz_symm : ∀ x y, z x y = z y x := fun x y ↦ by simp [z, hρ.comm x y]
  have hz_nonneg : ∀ x y, 0 ≤ z x y := fun x y ↦ sq_nonneg _
  have hcm_eq (s : Finset X) :
      cayleyMengerDetFinset ρ s = abstractCayleyMengerDet (fun x y : ↥s ↦ z x.val y.val) :=
    cayleyMengerDetFinset_def ρ s
  simp_rw [hcm_eq] at hminor hsimplex hflat
  obtain ⟨f, hspan, hdist⟩ := exists_dist_sq_eq_of_abstractCayleyMenger hd hz_diag hz_symm hz_nonneg
    hminor hsimplex hflat
  refine ⟨f, hspan, fun x y ↦ ?_⟩
  exact (sq_eq_sq₀ dist_nonneg (hρ.nonneg x y)).mp (hdist x y)

/-- **Menger's Euclidean embedding theorem**: for `1 ≤ d`, a semimetric space `(X, ρ)` admits an
isometric embedding `f : X → EuclideanSpace ℝ (Fin d)` with `affineSpan ℝ (Set.range f) = ⊤` if
and only if `(-1)^|s| * cmd(s) ≥ 0` for all `s` with `|s| ≤ d + 1`, `(-1)^(d+1) * cmd(s₀) > 0`
for some `s₀` with `|s₀| = d + 1`, and `cmd(s) = 0` for all `s` with `|s| = d + 2` or
`|s| = d + 3`. -/
theorem exists_isometry_euclideanSpace_iff_cayleyMenger {X : Type*} {ρ : X → X → ℝ}
    (hρ : Metric.IsSemimetric ρ) {d : ℕ} (hd : 1 ≤ d) :
    (∃ f : X → EuclideanSpace ℝ (Fin d),
      affineSpan ℝ (Set.range f) = ⊤ ∧ ∀ x y, dist (f x) (f y) = ρ x y) ↔
      (∀ s : Finset X, s.card ≤ d + 1 →
        0 ≤ (-1 : ℝ) ^ s.card * cayleyMengerDetFinset ρ s) ∧
      (∃ s₀ : Finset X, s₀.card = d + 1 ∧
        0 < (-1 : ℝ) ^ (d + 1) * cayleyMengerDetFinset ρ s₀) ∧
      (∀ s : Finset X, s.card = d + 2 ∨ s.card = d + 3 →
        cayleyMengerDetFinset ρ s = 0) := by
  classical
  let z : X → X → ℝ := fun x y ↦ ρ x y ^ 2
  have hz_diag : ∀ x, z x x = 0 := fun x ↦ by simp [z, hρ.self x]
  have hz_symm : ∀ x y, z x y = z y x := fun x y ↦ by simp [z, hρ.comm x y]
  have hz_nonneg : ∀ x y, 0 ≤ z x y := fun x y ↦ sq_nonneg _
  have hiff := exists_dist_sq_eq_iff_abstractCayleyMenger hd hz_diag hz_symm hz_nonneg
  have hcm_eq (s : Finset X) :
      cayleyMengerDetFinset ρ s = abstractCayleyMengerDet (fun x y : ↥s ↦ z x.val y.val) :=
    cayleyMengerDetFinset_def ρ s
  simp_rw [← hcm_eq] at hiff
  refine Iff.trans ⟨?_, ?_⟩ hiff
  · rintro ⟨f, hspan, hdist⟩
    exact ⟨f, hspan, fun x y ↦ by simp [z, hdist x y]⟩
  · rintro ⟨f, hspan, hdist⟩
    exact ⟨f, hspan, fun x y ↦ (sq_eq_sq₀ dist_nonneg (hρ.nonneg x y)).mp (hdist x y)⟩

end MengerTheorem

/-! ### 3. Unconditional base-case embedding and sharpness counterexample -/

section Witnesses

private def finTwoEquivNeZero : Fin 2 ≃ {i : Fin 3 // i ≠ 0} where
  toFun := Fin.cases ⟨1, by decide⟩ (fun _ ↦ ⟨2, by decide⟩)
  invFun i := if i.val = 1 then 0 else 1
  left_inv a := by fin_cases a <;> rfl
  right_inv i := by
    rcases i with ⟨i, hi⟩
    fin_cases i
    · exact absurd rfl hi
    · rfl
    · rfl

/-- **Unconditional base-case embedding**: the `3`-point unit equilateral metric on `Fin 3` is a
semimetric admitting an isometric embedding into `EuclideanSpace ℝ (Fin 2)` with full affine span
`⊤`. -/
private theorem exists_unitEquilateralTriangle_embedding :
    let ρ : Fin 3 → Fin 3 → ℝ := fun i j ↦ if i = j then 0 else 1
    Metric.IsSemimetric ρ ∧
      ∃ f : Fin 3 → EuclideanSpace ℝ (Fin 2),
        affineSpan ℝ (Set.range f) = ⊤ ∧ ∀ i j, dist (f i) (f j) = ρ i j := by
  let ρ : Fin 3 → Fin 3 → ℝ := fun i j ↦ if i = j then 0 else 1
  have hρ : Metric.IsSemimetric ρ := by
    rw [Metric.isSemimetric_iff]
    refine ⟨fun i j ↦ ?_, fun i j ↦ ?_, fun i j ↦ ?_⟩
    · dsimp [ρ]; split_ifs <;> norm_num
    · dsimp [ρ]; split_ifs with hij <;> simp [hij]
    · dsimp [ρ]; simp [eq_comm]
  let z₃ : Fin 3 → Fin 3 → ℝ := fun i j ↦ ρ i j ^ 2
  have hdet_univ : (-1 : ℝ) ^ (2 + 1) * cayleyMengerDetFinset ρ Finset.univ = 3 := by
    let e : Fin 3 ≃ ↥(Finset.univ : Finset (Fin 3)) :=
      { toFun := fun i ↦ ⟨i, Finset.mem_univ i⟩
        invFun := Subtype.val
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl }
    have hcm := neg_one_pow_mul_abstractCayleyMengerDet_eq (ι := Fin 3) (z := z₃)
      (fun i ↦ by simp [z₃, ρ]) (fun i j ↦ by simp [z₃, hρ.comm i j]) (0 : Fin 3) (k := 2)
      (by simp)
    have hcg : (centeredGramMatrix z₃ 0).det = 3 / 4 := by
      have he₂0 : (finTwoEquivNeZero 0).val = 1 := rfl
      have he₂1 : (finTwoEquivNeZero 1).val = 2 := rfl
      rw [← Matrix.det_submatrix_equiv_self finTwoEquivNeZero, Matrix.det_fin_two]
      simp [centeredGramMatrix_apply, he₂0, he₂1, z₃, ρ]
      norm_num
    rw [cayleyMengerDetFinset_def, ← abstractCayleyMengerDet_comp_equiv _ e]
    change (-1 : ℝ) ^ (2 + 1) * abstractCayleyMengerDet z₃ = 3
    rw [hcm, hcg]
    norm_num
  have hminor : ∀ s : Finset (Fin 3), s.card ≤ 3 →
      0 ≤ (-1 : ℝ) ^ s.card * cayleyMengerDetFinset ρ s := by
    intro s hs
    rcases Nat.lt_or_eq_of_le hs with hlt | heq
    · interval_cases hcard : s.card
      · rw [Finset.card_eq_zero.mp hcard, cayleyMengerDetFinset_empty]; norm_num
      · obtain ⟨x, hx⟩ := Finset.card_eq_one.mp hcard
        subst hx; rw [cayleyMengerDetFinset_singleton]; norm_num
      · obtain ⟨x, y, hxy, hpair⟩ := Finset.card_eq_two.mp hcard
        subst hpair; rw [cayleyMengerDetFinset_pair ρ hxy]; dsimp [ρ]; simp [hxy, hxy.symm]
    · have huniv : s = Finset.univ := Finset.eq_univ_of_card s (by simpa using heq)
      subst huniv; rw [show (Finset.univ : Finset (Fin 3)).card = 2 + 1 by decide, hdet_univ]
      norm_num
  have hsimplex : ∃ s₀ : Finset (Fin 3), s₀.card = 3 ∧ cayleyMengerDetFinset ρ s₀ ≠ 0 := by
    refine ⟨Finset.univ, by decide, fun h0 ↦ ?_⟩
    rw [h0, mul_zero] at hdet_univ; norm_num at hdet_univ
  have hflat : ∀ s : Finset (Fin 3), s.card = 4 ∨ s.card = 5 → cayleyMengerDetFinset ρ s = 0 := by
    intro s hs
    have hle : s.card ≤ Fintype.card (Fin 3) := Finset.card_le_univ s
    rw [Fintype.card_fin] at hle; omega
  exact ⟨hρ, exists_isometry_euclideanSpace_of_cayleyMenger hρ (by decide : 1 ≤ 2)
    hminor hsimplex hflat⟩

/-- The `4`-point pseudo-Euclidean semimetric on `Fin 4`: equal to `0` on the diagonal, `1` on
`{0, 1}` and `{2, 3}`, and `1 / 2` on all remaining distinct pairs. -/
noncomputable def pseudoEuclideanFourPointSemimetric (i j : Fin 4) : ℝ :=
  if i = j then 0
  else if (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0) ∨ (i = 2 ∧ j = 3) ∨ (i = 3 ∧ j = 2) then 1
  else 1 / 2

@[grind =]
theorem pseudoEuclideanFourPointSemimetric_apply (i j : Fin 4) :
    pseudoEuclideanFourPointSemimetric i j =
      if i = j then 0
      else if (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0) ∨ (i = 2 ∧ j = 3) ∨ (i = 3 ∧ j = 2) then 1
      else 2⁻¹ := by
  simp only [pseudoEuclideanFourPointSemimetric, one_div]

/-- `pseudoEuclideanFourPointSemimetric` is a genuine semimetric on `Fin 4`. -/
theorem isSemimetric_pseudoEuclideanFourPointSemimetric :
    Metric.IsSemimetric pseudoEuclideanFourPointSemimetric := by
  rw [Metric.isSemimetric_iff]
  refine ⟨fun i j ↦ ?_, fun i j ↦ ?_, fun i j ↦ ?_⟩
  · rw [pseudoEuclideanFourPointSemimetric_apply]; split_ifs <;> norm_num
  · rw [pseudoEuclideanFourPointSemimetric_apply]; fin_cases i <;> fin_cases j <;> simp
  · fin_cases i <;> fin_cases j <;> simp [pseudoEuclideanFourPointSemimetric_apply]

private lemma cayleyMengerDetFinset_pseudoEuclidean_triple_zero {a b c : Fin 4}
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (h1 : pseudoEuclideanFourPointSemimetric a b = 1)
    (h2 : pseudoEuclideanFourPointSemimetric a c = 1 / 2)
    (h3 : pseudoEuclideanFourPointSemimetric b c = 1 / 2) :
    cayleyMengerDetFinset pseudoEuclideanFourPointSemimetric {a, b, c} = 0 := by
  let e : Fin 3 ≃ ↥({a, b, c} : Finset (Fin 4)) :=
    { toFun := ![⟨a, by simp⟩, ⟨b, by simp⟩, ⟨c, by simp⟩]
      invFun := fun x ↦ if x.val = a then 0 else if x.val = b then 1 else 2
      left_inv := fun i ↦ by fin_cases i <;> simp [hab.symm, hac.symm, hbc.symm]
      right_inv := fun x ↦ by
        by_cases hxa : x.val = a
        · exact Subtype.ext (by simp [hxa])
        · by_cases hxb : x.val = b
          · exact Subtype.ext (by simp [hxb, hab.symm])
          · have hxc : x.val = c := by
              rcases Finset.mem_insert.mp x.property with h | h
              · exact absurd h hxa
              · rcases Finset.mem_insert.mp h with h | h
                · exact absurd h hxb
                · exact Finset.mem_singleton.mp h
            exact Subtype.ext (by simp [hxc, hac.symm, hbc.symm]) }
  rw [cayleyMengerDetFinset_def, ← abstractCayleyMengerDet_comp_equiv _ e]
  let z₃ : Fin 3 → Fin 3 → ℝ :=
    fun i j ↦ pseudoEuclideanFourPointSemimetric (e i).val (e j).val ^ 2
  have hz₃_diag : ∀ i, z₃ i i = 0 := fun i ↦ by
    simp [z₃, isSemimetric_pseudoEuclideanFourPointSemimetric.self]
  have hz₃_symm : ∀ i j, z₃ i j = z₃ j i := fun i j ↦ by
    dsimp only [z₃]; rw [isSemimetric_pseudoEuclideanFourPointSemimetric.comm]
  have hcm := abstractCayleyMengerDet_eq_centeredGramMatrix_det hz₃_diag hz₃_symm 0 (k := 2)
    (by simp)
  have hcg_zero : (centeredGramMatrix z₃ 0).det = 0 := by
    rw [← Matrix.det_submatrix_equiv_self finTwoEquivNeZero, Matrix.det_fin_two]
    have h01 : z₃ 0 1 = 1 := by
      change pseudoEuclideanFourPointSemimetric a b ^ 2 = 1; rw [h1]; norm_num
    have h02 : z₃ 0 2 = 1 / 4 := by
      change pseudoEuclideanFourPointSemimetric a c ^ 2 = 1 / 4; rw [h2]; norm_num
    have h12 : z₃ 1 2 = 1 / 4 := by
      change pseudoEuclideanFourPointSemimetric b c ^ 2 = 1 / 4; rw [h3]; norm_num
    have h21 : z₃ 2 1 = 1 / 4 := by rw [hz₃_symm, h12]
    have he₂0 : (finTwoEquivNeZero 0).val = 1 := rfl
    have he₂1 : (finTwoEquivNeZero 1).val = 2 := rfl
    simp only [Matrix.submatrix_apply, centeredGramMatrix_apply, he₂0, he₂1, h01, h02, h12,
      h21, hz₃_diag 1, hz₃_diag 2]
    norm_num
  change abstractCayleyMengerDet z₃ = 0
  rw [hcm, hcg_zero, mul_zero]

/-- **Sharpness counterexample for `(d + 3)`-flatness**: `pseudoEuclideanFourPointSemimetric` on
`Fin 4` satisfies all `s.card ≤ 2` minor inequalities, strict positivity on `s₀ = {0, 1}`, and
vanishing of `cayleyMengerDetFinset` on every `3`-element (`d + 2`) subset, yet has nonvanishing
`4`-point Cayley–Menger determinant (`cmd(Finset.univ) ≠ 0`) and admits no isometric embedding into
`EuclideanSpace ℝ (Fin 1)`. -/
theorem pseudoEuclideanFourPointSemimetric_cayleyMenger_sharpness :
    (∀ s : Finset (Fin 4), s.card ≤ 2 →
      0 ≤ (-1 : ℝ) ^ s.card * cayleyMengerDetFinset pseudoEuclideanFourPointSemimetric s) ∧
    ((({0, 1} : Finset (Fin 4)).card = 2) ∧
      0 < (-1 : ℝ) ^ 2 * cayleyMengerDetFinset pseudoEuclideanFourPointSemimetric {0, 1}) ∧
    (∀ s : Finset (Fin 4), s.card = 3 →
      cayleyMengerDetFinset pseudoEuclideanFourPointSemimetric s = 0) ∧
    cayleyMengerDetFinset pseudoEuclideanFourPointSemimetric Finset.univ ≠ 0 ∧
    ¬ ∃ f : Fin 4 → EuclideanSpace ℝ (Fin 1),
      ∀ x y, dist (f x) (f y) = pseudoEuclideanFourPointSemimetric x y := by
  have hminor : ∀ s : Finset (Fin 4), s.card ≤ 2 →
      0 ≤ (-1 : ℝ) ^ s.card * cayleyMengerDetFinset pseudoEuclideanFourPointSemimetric s := by
    intro s hs
    interval_cases hcard : s.card
    · rw [Finset.card_eq_zero.mp hcard, cayleyMengerDetFinset_empty]; norm_num
    · obtain ⟨x, hx⟩ := Finset.card_eq_one.mp hcard
      subst hx; rw [cayleyMengerDetFinset_singleton]; norm_num
    · obtain ⟨x, y, hxy, hpair⟩ := Finset.card_eq_two.mp hcard
      subst hpair; rw [cayleyMengerDetFinset_pair _ hxy]; positivity
  have hs₀ : ({0, 1} : Finset (Fin 4)).card = 2 ∧
      0 < (-1 : ℝ) ^ 2 * cayleyMengerDetFinset pseudoEuclideanFourPointSemimetric {0, 1} := by
    refine ⟨by decide, ?_⟩
    rw [cayleyMengerDetFinset_pair _ (by decide : (0 : Fin 4) ≠ 1)]
    norm_num [pseudoEuclideanFourPointSemimetric_apply]
  have htriple : ∀ s : Finset (Fin 4), s.card = 3 →
      cayleyMengerDetFinset pseudoEuclideanFourPointSemimetric s = 0 := by
    intro s hs
    have hcomp_card : (Finset.univ \ s).card = 1 := by
      rw [Finset.card_sdiff, Finset.inter_eq_left.mpr (Finset.subset_univ s), Finset.card_univ,
        Fintype.card_fin, hs]
    obtain ⟨k, hk⟩ := Finset.card_eq_one.mp hcomp_card
    have hs_eq : s = Finset.univ.erase k := by
      ext x
      have hx : x ∈ Finset.univ \ s ↔ x = k := by rw [hk, Finset.mem_singleton]
      simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_erase, ne_eq] at hx ⊢
      tauto
    rw [hs_eq]
    fin_cases k <;>
      (dsimp; first
        | rw [show Finset.univ.erase (0 : Fin 4) = {2, 3, 1} by decide]
        | rw [show Finset.univ.erase (1 : Fin 4) = {2, 3, 0} by decide]
        | rw [show Finset.univ.erase (2 : Fin 4) = {0, 1, 3} by decide]
        | rw [show Finset.univ.erase (3 : Fin 4) = {0, 1, 2} by decide];
       exact cayleyMengerDetFinset_pseudoEuclidean_triple_zero (by decide) (by decide) (by decide)
         (by norm_num [pseudoEuclideanFourPointSemimetric_apply])
         (by norm_num [pseudoEuclideanFourPointSemimetric_apply])
         (by norm_num [pseudoEuclideanFourPointSemimetric_apply]))
  have hno_emb : ¬ ∃ f : Fin 4 → EuclideanSpace ℝ (Fin 1),
      ∀ x y, dist (f x) (f y) = pseudoEuclideanFourPointSemimetric x y := by
    rintro ⟨f, hdist⟩
    let a : Fin 4 → ℝ := fun i ↦ f i 0
    have hsq : ∀ i j : Fin 4, (a i - a j) ^ 2 = pseudoEuclideanFourPointSemimetric i j ^ 2 := by
      intro i j
      have hd := congrArg (· ^ 2) (hdist i j)
      rw [dist_eq_norm, PiLp.norm_sq_eq_of_L2] at hd
      simpa [a] using hd
    have hval (i j : Fin 4) (r : ℝ)
        (h : pseudoEuclideanFourPointSemimetric i j ^ 2 = r) : (a i - a j) ^ 2 = r :=
      (hsq i j).trans h
    have h01 := hval 0 1 1 (by norm_num [pseudoEuclideanFourPointSemimetric_apply])
    have h02 := hval 0 2 (1 / 4) (by norm_num [pseudoEuclideanFourPointSemimetric_apply])
    have h12 := hval 1 2 (1 / 4) (by norm_num [pseudoEuclideanFourPointSemimetric_apply])
    have h03 := hval 0 3 (1 / 4) (by norm_num [pseudoEuclideanFourPointSemimetric_apply])
    have h13 := hval 1 3 (1 / 4) (by norm_num [pseudoEuclideanFourPointSemimetric_apply])
    have h23 := hval 2 3 1 (by norm_num [pseudoEuclideanFourPointSemimetric_apply])
    have h2_eq : a 0 - a 2 + (a 1 - a 2) = 0 := sq_eq_zero_iff.mp (by nlinarith)
    have h3_eq : a 0 - a 3 + (a 1 - a 3) = 0 := sq_eq_zero_iff.mp (by nlinarith)
    have h23_eq : a 2 = a 3 := by linarith
    rw [h23_eq, sub_self] at h23; norm_num at h23
  have hcmd_univ_ne : cayleyMengerDetFinset pseudoEuclideanFourPointSemimetric Finset.univ ≠ 0 := by
    intro h0
    have hflat4 : ∀ s : Finset (Fin 4), s.card = 1 + 2 ∨ s.card = 1 + 3 →
        cayleyMengerDetFinset pseudoEuclideanFourPointSemimetric s = 0 := by
      rintro s (hs3 | hs4)
      · exact htriple s hs3
      · have hs_univ : s = Finset.univ := Finset.eq_univ_of_card s (by simpa using hs4)
        exact hs_univ ▸ h0
    have hs₀_ne : cayleyMengerDetFinset pseudoEuclideanFourPointSemimetric {0, 1} ≠ 0 := by
      intro hz
      have hpos := hs₀.2
      rw [hz, mul_zero] at hpos
      exact lt_irrefl 0 hpos
    obtain ⟨f, _, hdist⟩ := exists_isometry_euclideanSpace_of_cayleyMenger
      isSemimetric_pseudoEuclideanFourPointSemimetric (le_refl 1)
      hminor ⟨{0, 1}, hs₀.1, hs₀_ne⟩ hflat4
    exact hno_emb ⟨f, hdist⟩
  exact ⟨hminor, hs₀, htriple, hcmd_univ_ne, hno_emb⟩

end Witnesses

end PaperLib.EuclideanGeometry
