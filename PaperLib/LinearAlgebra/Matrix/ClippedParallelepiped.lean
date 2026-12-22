module

public import PaperLib.LinearAlgebra.Matrix.MaximalSubdeterminant
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import TauCeti.Analysis.Matrix.EuclideanLin

/-!
# Thickened Zonotope Volumes and Basis Reduction for Clipped Parallelepipeds

This module connects real-matrix maximal subdeterminants $D_k(M)$ and singular values $\sigma_i(M)$
to Lebesgue volume bounds (`MeasureTheory.volume` on `Fin d → ℝ`) for thickened zonotopes and to
SVD-based basis reduction for coordinate-clipped parallelepipeds.

## Main declarations

* `Matrix.volume_image_mulVec_Icc`: Lebesgue measure of `(A *ᵥ ·) '' Set.Icc a b` in `ℝ^d` equals
  `|A.det| * ∏ i, (b i - a i)`.
* `Matrix.exists_pos_volume_thickened_zonotope_box_le`,
  `Matrix.exists_pos_volume_thickened_zonotope_ball_le`: Lebesgue volume of a square-matrix
  zonotope thickened by the unit `ℓ^∞` cube or `ℓ^2` ball is bounded by
  `C_d * (1 + ∑ k ∈ Icc 1 d, maxSubdet k X)`.
* `Matrix.exists_pos_clipped_parallelepiped_basis`,
  `Matrix.exists_pos_clipped_parallelepiped_basis_of_isUnit_det`: basis-reduction theorem
  expressing the intersection of a parallelepiped `{V *ᵥ y | ∀ i, |y i| ≤ Y i}` with an
  axis-aligned box `{z | ∀ j, |z j| ≤ Z j}` inside `{W *ᵥ t | ∀ i, |t i| ≤ 1}` with entrywise
  control `|W j i| ≤ C_d * min (Y i * ‖V.col i‖₂) (Z j)`.

## References

* Pierre Germain, Simon L. Rydin Myerson, *Bounds for spectral projectors on generic tori*,
  arXiv:2207.02967 (2022) (source licensed under CC BY 4.0).
-/

@[expose] public section

noncomputable section

open MeasureTheory
open scoped BigOperators Matrix

namespace Matrix

/-! ### 1. Thickened Zonotope Volume Bounds -/

section ThickenedZonotope

/-- The Lebesgue measure of the linear image `(A *ᵥ ·) '' Set.Icc a b` in `ℝ^d` equals
`|A.det| * ∏ i, (b i - a i)` whenever `a i ≤ b i` for all `i`. -/
theorem volume_image_mulVec_Icc {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ) {a b : Fin d → ℝ}
    (hab : ∀ i, a i ≤ b i) :
    (volume : Measure (Fin d → ℝ)) ((fun x ↦ A *ᵥ x) '' Set.Icc a b) =
      ENNReal.ofReal (|A.det| * ∏ i : Fin d, (b i - a i)) := by
  change (volume : Measure (Fin d → ℝ)) (A.mulVecLin '' Set.Icc a b) = _
  rw [(volume : Measure (Fin d → ℝ)).addHaar_image_linearMap A.mulVecLin (Set.Icc a b),
    det_mulVecLin A, Real.volume_Icc_pi,
    ← ENNReal.ofReal_prod_of_nonneg (fun i _ ↦ sub_nonneg.mpr (hab i)),
    ← ENNReal.ofReal_mul (abs_nonneg _)]

private lemma abs_det_fromCols_one_le :
    ∀ {m d : ℕ} (X : Matrix (Fin d) (Fin d) ℝ) {rowMap : Fin m → Fin d},
      Function.Injective rowMap → ∀ colMap : Fin m → Fin d ⊕ Fin d,
      |(Matrix.of fun a b : Fin m ↦
          Sum.elim (X (rowMap a)) ((1 : Matrix (Fin d) (Fin d) ℝ) (rowMap a)) (colMap b)).det| ≤
        maxSubdet (Finset.univ.filter fun b : Fin m ↦ (colMap b).isLeft).card X
  | 0, d, X, _, _, _ => by simp
  | m + 1, d, X, rowMap, hrow, colMap => by
    let B : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ := Matrix.of fun a b ↦
      Sum.elim (X (rowMap a)) ((1 : Matrix (Fin d) (Fin d) ℝ) (rowMap a)) (colMap b)
    change |B.det| ≤ _
    by_cases hall : ∀ b : Fin (m + 1), (colMap b).isLeft
    · have hcard : (Finset.univ.filter fun b : Fin (m + 1) ↦ (colMap b).isLeft).card = m + 1 := by
        rw [Finset.filter_true_of_mem (fun b _ ↦ hall b), Finset.card_univ, Fintype.card_fin]
      let colLeft : Fin (m + 1) → Fin d := fun b ↦ Sum.elim id id (colMap b)
      have hB : B = X.submatrix rowMap colLeft := by
        ext a b
        have hb := hall b
        rcases h : colMap b with j | r
        · simp [B, colLeft, h]
        · simp [h] at hb
      rw [hB, hcard]
      exact abs_det_submatrix_le_maxSubdet X rowMap colLeft
    · push Not at hall
      obtain ⟨b₀, hb₀⟩ := hall
      cases hgb : colMap b₀ with
      | inl j => simp [hgb] at hb₀
      | inr r =>
        by_cases hex : ∃ a₀ : Fin (m + 1), rowMap a₀ = r
        · obtain ⟨a₀, ha₀⟩ := hex
          rw [det_succ_column B b₀, Finset.sum_eq_single a₀]
          · have hBa₀ : B a₀ b₀ = 1 := by
              dsimp [B]; rw [hgb, Sum.elim_inr, ha₀, Matrix.one_apply_eq]
            rw [hBa₀, mul_one, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
            have hsub : B.submatrix a₀.succAbove b₀.succAbove = Matrix.of fun a b : Fin m ↦
                Sum.elim (X ((rowMap ∘ a₀.succAbove) a))
                  ((1 : Matrix (Fin d) (Fin d) ℝ) ((rowMap ∘ a₀.succAbove) a))
                  ((colMap ∘ b₀.succAbove) b) := by ext; rfl
            have hcard : (Finset.univ.filter fun b : Fin m ↦
                ((colMap ∘ b₀.succAbove) b).isLeft).card =
                (Finset.univ.filter fun b : Fin (m + 1) ↦ (colMap b).isLeft).card := by
              have hmap : (Finset.univ.filter fun b : Fin (m + 1) ↦ (colMap b).isLeft) =
                  (Finset.univ.filter fun b : Fin m ↦
                    ((colMap ∘ b₀.succAbove) b).isLeft).image b₀.succAbove := by
                ext b
                simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
                  Function.comp_apply]
                refine ⟨fun hb ↦ ?_, ?_⟩
                · have hne : b ≠ b₀ := fun h ↦ by subst h; simp [hgb] at hb
                  obtain ⟨b', rfl⟩ := Fin.exists_succAbove_eq hne
                  exact ⟨b', hb, rfl⟩
                · rintro ⟨b', hb', rfl⟩; exact hb'
              rw [hmap, Finset.card_image_of_injective _ (Fin.strictMono_succAbove b₀).injective]
            rw [hsub, ← hcard]
            exact abs_det_fromCols_one_le X (hrow.comp (Fin.strictMono_succAbove a₀).injective)
              (colMap ∘ b₀.succAbove)
          · intro a _ hne
            have hrow_ne : rowMap a ≠ r := fun h ↦ hne (hrow (h.trans ha₀.symm))
            have hBa : B a b₀ = 0 := by simp [B, hgb, hrow_ne]
            rw [hBa, mul_zero, zero_mul]
          · exact fun h ↦ absurd (Finset.mem_univ _) h
        · push Not at hex
          have hcol0 : ∀ a : Fin (m + 1), B a b₀ = 0 := fun a ↦ by simp [B, hgb, hex a]
          rw [det_succ_column B b₀, Finset.sum_eq_zero (fun a _ ↦ by rw [hcol0 a]; ring), abs_zero]
          exact maxSubdet_nonneg _ X

/-- **Thickened zonotope volume bound (`ℓ^∞` cube thickening).** For every `d : ℕ`, there exists
`C > 0` depending only on `d` such that the Lebesgue measure of
`{X *ᵥ t + w | ‖t‖_∞ ≤ 1, ‖w‖_∞ ≤ 1}` is at most `C * (1 + ∑ k ∈ Icc 1 d, maxSubdet k X)`. -/
theorem exists_pos_volume_thickened_zonotope_box_le (d : ℕ) :
    ∃ C > 0, ∀ X : Matrix (Fin d) (Fin d) ℝ,
      (volume : Measure (Fin d → ℝ))
        {z | ∃ t w : Fin d → ℝ, (∀ i, |t i| ≤ 1) ∧ (∀ j, |w j| ≤ 1) ∧ z = X *ᵥ t + w} ≤
          ENNReal.ofReal (C * (1 + ∑ k ∈ Finset.Icc 1 d, maxSubdet k X)) := by
  rcases eq_or_ne d 0 with rfl | hd0
  · refine ⟨1, zero_lt_one, fun X ↦ ?_⟩
    have hvol : (volume : Measure (Fin 0 → ℝ)) (Set.Icc 0 0) = 1 := by
      simpa using (Real.volume_Icc_pi (a := (0 : Fin 0 → ℝ)) (b := 0))
    refine (measure_mono (t := Set.Icc (0 : Fin 0 → ℝ) 0)
      fun z _ ↦ ⟨fun i ↦ i.elim0, fun i ↦ i.elim0⟩).trans ?_
    rw [hvol]
    simp
  let R : ℝ := Real.sqrt (2 * (d : ℝ))
  have hR_pos : 0 < R := Real.sqrt_pos.mpr (by positivity)
  let C : ℝ := (2 * R) ^ d * ((d + d).choose d : ℝ)
  have hC : 0 < C := mul_pos (pow_pos (by positivity) d)
    (Nat.cast_pos.mpr (Nat.choose_pos (Nat.le_add_right d d)))
  refine ⟨C, hC, fun X ↦ ?_⟩
  let M : Matrix (Fin d) (Fin (d + d)) ℝ := Matrix.of fun i j ↦
    Sum.elim (X i) ((1 : Matrix (Fin d) (Fin d) ℝ) i) (finSumFinEquiv.symm j)
  have hM_max : maxSubdet d M ≤ 1 + ∑ k ∈ Finset.Icc 1 d, maxSubdet k X := by
    have hsum_nn : 0 ≤ 1 + ∑ k ∈ Finset.Icc 1 d, maxSubdet k X :=
      add_nonneg zero_le_one (Finset.sum_nonneg fun k _ ↦ maxSubdet_nonneg k X)
    refine (maxSubdet_le_iff hsum_nn).mpr fun I J ↦ ?_
    have hle := abs_det_fromCols_one_le X I.injective (finSumFinEquiv.symm ∘ J)
    refine (le_of_eq ?_).trans (hle.trans ?_)
    · congr 2
    · set k := (Finset.univ.filter fun b : Fin d ↦ ((finSumFinEquiv.symm ∘ J) b).isLeft).card
      have hkd : k ≤ d := (Finset.card_le_univ _).trans_eq (Fintype.card_fin d)
      rcases eq_or_ne k 0 with hk0 | hk0
      · rw [hk0, maxSubdet_zero]
        linarith [Finset.sum_nonneg fun r (_ : r ∈ Finset.Icc 1 d) ↦ maxSubdet_nonneg r X]
      · have hmem : k ∈ Finset.Icc 1 d := Finset.mem_Icc.mpr ⟨Nat.pos_of_ne_zero hk0, hkd⟩
        linarith [Finset.single_le_sum (fun r _ ↦ maxSubdet_nonneg r X) hmem]
  let D := canonicalFullSVD M
  have hD : D.IsFullSVD M := isFullSVD_canonicalFullSVD M
  rcases hD with ⟨hU, hV, hs, _, hM⟩
  have hd_min : d ≤ min d (d + d) := le_min le_rfl (Nat.le_add_right d d)
  let sVec : Fin d → ℝ := fun i ↦ D.s (Fin.castLE hd_min i)
  let A : Matrix (Fin d) (Fin d) ℝ := D.U * diagonal sVec
  let rVec : Fin d → ℝ := fun _ ↦ R
  have hsub : {z | ∃ t w : Fin d → ℝ, (∀ i, |t i| ≤ 1) ∧ (∀ j, |w j| ≤ 1) ∧ z = X *ᵥ t + w} ⊆
      (fun x ↦ A *ᵥ x) '' Set.Icc (-rVec) rVec := by
    rintro z ⟨t, w, ht, hw, rfl⟩
    let u : Fin (d + d) → ℝ := Sum.elim t w ∘ finSumFinEquiv.symm
    have hu_abs : ∀ a : Fin (d + d), |u a| ≤ 1 := fun a ↦ by
      dsimp [u]
      cases h : finSumFinEquiv.symm a with
      | inl i => simpa [h] using ht i
      | inr j => simpa [h] using hw j
    have hMu : M *ᵥ u = X *ᵥ t + w := by
      ext i
      simp only [M, u, mulVec, dotProduct, of_apply, Function.comp_apply, Pi.add_apply]
      rw [← finSumFinEquiv.sum_comp]
      simp [Fintype.sum_sum_type, Matrix.one_apply]
    let v : Fin (d + d) → ℝ := D.Vᵀ *ᵥ u
    have hv_sq : ∑ a : Fin (d + d), v a ^ 2 ≤ 2 * (d : ℝ) := by
      have hdot : dotProduct v v = dotProduct u u := by
        dsimp [v]
        rw [dotProduct_mulVec, ← mulVec_transpose, transpose_transpose, mulVec_mulVec,
          (mem_orthogonalGroup_iff _ _).mp hV, one_mulVec, dotProduct_comm]
      have h1 : ∑ a : Fin (d + d), v a ^ 2 = ∑ a : Fin (d + d), u a ^ 2 := by
        simpa only [dotProduct, sq] using hdot
      rw [h1]
      calc
        ∑ a : Fin (d + d), u a ^ 2 ≤ ∑ _ : Fin (d + d), (1 : ℝ) :=
          Finset.sum_le_sum fun a _ ↦ by
            rw [← sq_abs]; simpa using pow_le_pow_left₀ (abs_nonneg _) (hu_abs a) 2
        _ = 2 * (d : ℝ) := by simp [two_mul]
    let x : Fin d → ℝ := fun i ↦ v (Fin.castLE (Nat.le_add_right d d) i)
    have hx_abs : ∀ i : Fin d, |x i| ≤ R := fun i ↦ by
      have hxi_sq : |x i| ^ 2 ≤ R ^ 2 := by
        rw [sq_abs, Real.sq_sqrt (by positivity)]
        exact (Finset.single_le_sum (f := fun a : Fin (d + d) ↦ v a ^ 2) (fun _ _ ↦ sq_nonneg _)
          (Finset.mem_univ (Fin.castLE (Nat.le_add_right d d) i))).trans hv_sq
      exact (sq_le_sq₀ (abs_nonneg _) hR_pos.le).mp hxi_sq
    refine ⟨x, ⟨fun i ↦ neg_le_of_abs_le (hx_abs i), fun i ↦ le_of_abs_le (hx_abs i)⟩, ?_⟩
    have hsig : D.sigmaMatrix *ᵥ v = diagonal sVec *ᵥ x := by
      ext i
      rw [mulVec_diagonal]
      simp only [mulVec, dotProduct]
      rw [Finset.sum_eq_single (Fin.castLE (Nat.le_add_right d d) i)]
      · simp only [FullSVD.sigmaMatrix_apply, Fin.val_castLE, ↓reduceDIte, sVec, x]
        congr 2
      · intro b _ hb
        simp [FullSVD.sigmaMatrix_apply, show i.val ≠ b.val from fun h ↦ hb (Fin.ext h.symm)]
      · exact fun h ↦ absurd (Finset.mem_univ _) h
    calc
      A *ᵥ x = D.U *ᵥ (diagonal sVec *ᵥ x) := by rw [mulVec_mulVec]
      _ = D.U *ᵥ (D.sigmaMatrix *ᵥ v) := by rw [hsig]
      _ = M *ᵥ u := by
        dsimp [v]; rw [hM, FullSVD.eval_def, mulVec_mulVec, mulVec_mulVec]
      _ = X *ᵥ t + w := hMu
  have hr_le : ∀ i : Fin d, (-rVec) i ≤ rVec i := fun _ ↦ by dsimp [rVec]; linarith
  refine (measure_mono hsub).trans ((volume_image_mulVec_Icc A hr_le).trans_le ?_)
  refine ENNReal.ofReal_le_ofReal ?_
  have hAdet : |A.det| = ∏ i ∈ Finset.range d, matrixSingularValue M i := by
    rw [det_mul, abs_mul, abs_det_eq_one_of_mem_orthogonalGroup hU, one_mul, det_diagonal,
      abs_of_nonneg (Finset.prod_nonneg fun i _ ↦ hs _), ← Fin.prod_univ_eq_prod_range]
    exact Finset.prod_congr rfl fun i _ ↦
      ((isFullSVD_canonicalFullSVD M).matrixSingularValue_eq (Fin.castLE hd_min i)).symm
  have hprod_le : ∏ i ∈ Finset.range d, matrixSingularValue M i ≤
      ((d + d).choose d : ℝ) * maxSubdet d M := by
    have hlb := inv_choose_mul_prod_matrixSingularValue_le_maxSubdet M hd_min
    rw [Nat.choose_self, Nat.cast_one, one_mul] at hlb
    exact (inv_mul_le_iff₀ (Nat.cast_pos.mpr (Nat.choose_pos (Nat.le_add_right d d)))).mp hlb
  have hbox_prod : (∏ i : Fin d, (rVec i - (-rVec) i)) = (2 * R) ^ d := by
    have hlen : ∀ i : Fin d, rVec i - (-rVec) i = 2 * R := fun _ ↦ by dsimp [rVec]; ring
    simp_rw [hlen]; simp
  rw [hAdet, hbox_prod]
  calc
    (∏ i ∈ Finset.range d, matrixSingularValue M i) * (2 * R) ^ d
        ≤ (((d + d).choose d : ℝ) * maxSubdet d M) * (2 * R) ^ d :=
      mul_le_mul_of_nonneg_right hprod_le (pow_nonneg (by positivity) d)
    _ ≤ (((d + d).choose d : ℝ) * (1 + ∑ k ∈ Finset.Icc 1 d, maxSubdet k X)) * (2 * R) ^ d :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hM_max (Nat.cast_nonneg _)) (pow_nonneg (by positivity) d)
    _ = C * (1 + ∑ k ∈ Finset.Icc 1 d, maxSubdet k X) := by dsimp [C]; ring

/-- **Thickened zonotope volume bound (Euclidean ball thickening).** For every `d : ℕ`, there
exists `C > 0` depending only on `d` such that the Lebesgue measure of
`{X *ᵥ t + w | ‖t‖_∞ ≤ 1, ‖w‖_2 ≤ 1}` is at most `C * (1 + ∑ k ∈ Icc 1 d, maxSubdet k X)`. -/
theorem exists_pos_volume_thickened_zonotope_ball_le (d : ℕ) :
    ∃ C > 0, ∀ X : Matrix (Fin d) (Fin d) ℝ,
      (volume : Measure (Fin d → ℝ))
        {z | ∃ t w : Fin d → ℝ,
          (∀ i, |t i| ≤ 1) ∧ ‖WithLp.toLp 2 w‖ ≤ 1 ∧ z = X *ᵥ t + w} ≤
          ENNReal.ofReal (C * (1 + ∑ k ∈ Finset.Icc 1 d, maxSubdet k X)) := by
  obtain ⟨C, hC, hbox⟩ := exists_pos_volume_thickened_zonotope_box_le d
  refine ⟨C, hC, fun X ↦ (measure_mono ?_).trans (hbox X)⟩
  rintro z ⟨t, w, ht, hw, rfl⟩
  exact ⟨t, w, ht, fun j ↦ (PiLp.norm_apply_le (WithLp.toLp 2 w) j).trans hw, rfl⟩

end ThickenedZonotope

/-! ### 2. Basis Reduction for Coordinate-Clipped Parallelepipeds -/

section ClippedParallelepipedBasis

private lemma exists_orthonormal_factorization {d r : ℕ} (B : Matrix (Fin d) (Fin r) ℝ)
    (hB_inj : Function.Injective B.mulVec) :
    ∃ (Q : Matrix (Fin d) (Fin r) ℝ) (N : Matrix (Fin r) (Fin r) ℝ),
      Qᵀ * Q = 1 ∧ Q * N = B ∧ IsUnit N.det := by
  let E : Submodule ℝ (EuclideanSpace ℝ (Fin d)) := LinearMap.range (toEuclideanLin B)
  have hlin_inj : Function.Injective (toEuclideanLin B) := fun x₁ x₂ hx ↦ by
    ext i
    exact congrFun (hB_inj (congrArg WithLp.ofLp hx)) i
  have hfinrank_E : Module.finrank ℝ E = r := by
    rw [LinearMap.finrank_range_of_inj hlin_inj, finrank_euclideanSpace, Fintype.card_fin]
  let bE : OrthonormalBasis (Fin r) ℝ E :=
    (stdOrthonormalBasis ℝ E).reindex (finCongr hfinrank_E)
  let Q : Matrix (Fin d) (Fin r) ℝ :=
    Matrix.of fun j a ↦ ((bE a : E) : EuclideanSpace ℝ (Fin d)).ofLp j
  have hQtQ : Qᵀ * Q = 1 := by
    ext a b
    have hinner : @inner ℝ E _ (bE a) (bE b) = (1 : Matrix (Fin r) (Fin r) ℝ) a b := by
      by_cases hab : a = b
      · subst hab
        rw [Matrix.one_apply_eq, real_inner_self_eq_norm_sq, bE.orthonormal.1 a, one_pow]
      · rw [Matrix.one_apply_ne hab, bE.orthonormal.2 hab]
    have hlhs : @inner ℝ E _ (bE a) (bE b) = (Qᵀ * Q) a b := by
      simp only [Q, Matrix.mul_apply, transpose_apply, of_apply, Submodule.coe_inner,
        PiLp.inner_apply, RCLike.inner_apply, conj_trivial]
      exact Finset.sum_congr rfl fun j _ ↦ mul_comm _ _
    exact hlhs.symm.trans hinner
  let N : Matrix (Fin r) (Fin r) ℝ := Qᵀ * B
  have hQN : Q * N = B := by
    ext j col
    let xE : E := ⟨toEuclideanLin B (WithLp.toLp 2 (Pi.single col 1)),
      ⟨WithLp.toLp 2 (Pi.single col 1), rfl⟩⟩
    let eval_j : E →ₗ[ℝ] ℝ :=
      { toFun := fun w ↦ (w : EuclideanSpace ℝ (Fin d)).ofLp j
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl }
    have hj := congrArg eval_j (bE.sum_repr' xE)
    simp only [map_sum, map_smul, smul_eq_mul, Submodule.coe_inner, PiLp.inner_apply,
      RCLike.inner_apply, conj_trivial] at hj
    change (∑ a : Fin r,
      (∑ k : Fin d, (xE : EuclideanSpace ℝ (Fin d)).ofLp k *
        ((bE a : E) : EuclideanSpace ℝ (Fin d)).ofLp k) *
      ((bE a : E) : EuclideanSpace ℝ (Fin d)).ofLp j) =
      (xE : EuclideanSpace ℝ (Fin d)).ofLp j at hj
    have hBa : (toEuclideanLin B (WithLp.toLp 2 (Pi.single col 1))).ofLp = fun k ↦ B k col := by
      ext k; simp [toEuclideanLin, toLpLin_apply, mulVec_single, Matrix.col]
    simp only [xE, hBa] at hj
    calc
      (Q * N) j col = ∑ a : Fin r,
          (∑ k : Fin d, B k col * ((bE a : E) : EuclideanSpace ℝ (Fin d)).ofLp k) *
            ((bE a : E) : EuclideanSpace ℝ (Fin d)).ofLp j := by
        simp only [N, Q, Matrix.mul_apply, transpose_apply, of_apply]
        refine Finset.sum_congr rfl fun a _ ↦ ?_
        rw [Finset.mul_sum, Finset.sum_mul]
        exact Finset.sum_congr rfl fun k _ ↦ by ring
      _ = B j col := hj
  have hN_inj : Function.Injective N.mulVec := fun u₁ u₂ hu ↦
    hB_inj (by rw [← hQN, ← mulVec_mulVec, hu, mulVec_mulVec])
  exact ⟨Q, N, hQtQ, hQN, (isUnit_iff_isUnit_det N).mp (mulVec_injective_iff_isUnit.mp hN_inj)⟩

private lemma exists_active_clipped_basis {d r : ℕ} (hd0 : d ≠ 0) (hrd : r ≤ d)
    {Q : Matrix (Fin d) (Fin r) ℝ} (hQtQ : Qᵀ * Q = 1)
    {N : Matrix (Fin r) (Fin r) ℝ} (hN_det : IsUnit N.det)
    {g : Fin r → ℝ} (hg_pos : ∀ a, 0 < g a) (hg_anti : Antitone g)
    (hN_col : ∀ a, ∑ i, N i a ^ 2 ≤ g a ^ 2)
    {Z : Fin d → ℝ} (hZ : ∀ j, 0 < Z j) :
    ∃ Wact : Matrix (Fin d) (Fin r) ℝ,
      (∀ a : Fin r, ∀ j : Fin d,
        |Wact j (Fin.rev a)| ≤ Real.sqrt 2 * (d : ℝ) * min (g a) (Z j)) ∧
      ∀ u : Fin r → ℝ, (∀ a, |u a| ≤ 1) → (∀ j, |((Q * N) *ᵥ u) j| ≤ Z j) →
        ∃ tAct : Fin r → ℝ, (∀ b, |tAct b| ≤ 1) ∧ (Q * N) *ᵥ u = Wact *ᵥ tAct := by
  let C : ℝ := Real.sqrt 2 * (d : ℝ)
  have hd1 : (1 : ℝ) ≤ d := Nat.one_le_cast.mpr (Nat.pos_of_ne_zero hd0)
  have hC : 0 < C := mul_pos (Real.sqrt_pos.mpr zero_lt_two) (by linarith)
  have hg_nn : ∀ a, 0 ≤ g a := fun a ↦ (hg_pos a).le
  let Mstack : Matrix (Fin (r + d)) (Fin r) ℝ := Matrix.of fun row a ↦
    Sum.elim (fun i : Fin r ↦ N⁻¹ i a) (fun j : Fin d ↦ (Z j)⁻¹ * Q j a)
      (finSumFinEquiv.symm row)
  let D := canonicalFullSVD Mstack
  have hD : D.IsFullSVD Mstack := isFullSVD_canonicalFullSVD Mstack
  rcases hD with ⟨hU, hP, _, _, hMstack⟩
  have hmin_rd : min (r + d) r = r := min_eq_right (Nat.le_add_right r d)
  let cm : Fin r ≃ Fin (min (r + d) r) := finCongr hmin_rd.symm
  have hs_ge_inv : ∀ k : Fin r, (Real.sqrt (d : ℝ) * g k)⁻¹ ≤ D.s (cm (Fin.rev k)) := by
    intro k
    have htop : N⁻¹ = Mstack.submatrix (fun i : Fin r ↦ finSumFinEquiv (Sum.inl i)) id := by
      ext i a; simp [Mstack]
    have h1 : matrixSingularValue N⁻¹ (Fin.rev k).val ≤
        matrixSingularValue Mstack (Fin.rev k).val := by
      conv_lhs => rw [htop]
      exact matrixSingularValue_submatrix_rows_le Mstack
        (finSumFinEquiv.injective.comp Sum.inl_injective) (Fin.rev k).val
    have h2 : matrixSingularValue Mstack (Fin.rev k).val = D.s (cm (Fin.rev k)) := by
      simpa [cm] using (isFullSVD_canonicalFullSVD Mstack).matrixSingularValue_eq (cm (Fin.rev k))
    rw [← h2]
    refine le_trans ?_ h1
    rw [matrixSingularValue_inv_eq_inv_rev hN_det k]
    have hNk_pos : 0 < matrixSingularValue N k.val := by
      obtain ⟨_, _, hsN, _, hNeq⟩ := isFullSVD_canonicalFullSVD N
      rw [(isFullSVD_canonicalFullSVD N).matrixSingularValue_eq ⟨k.val, by simp [k.isLt]⟩]
      refine lt_of_le_of_ne (hsN _) fun h0 ↦ hN_det.ne_zero ?_
      have hdiag : (canonicalFullSVD N).sigmaMatrix =
          diagonal (fun i : Fin r ↦ (canonicalFullSVD N).s ⟨i.val, by simp [i.isLt]⟩) := by
        ext i j
        by_cases hij : i = j
        · subst hij; simp [FullSVD.sigmaMatrix_apply]
        · simp [FullSVD.sigmaMatrix_apply, hij, Fin.val_ne_of_ne hij]
      rw [hNeq, FullSVD.eval_def, hdiag, det_mul, det_mul, det_diagonal]
      rw [Finset.prod_eq_zero (Finset.mem_univ k) (by simp [← h0]), mul_zero, zero_mul]
    exact inv_anti₀ hNk_pos
      ((matrixSingularValue_le_sqrt_mul_col_norm N hg_nn hg_anti hN_col k).trans
        (mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt (Nat.cast_le.mpr hrd)) (hg_nn k)))
  have hs_pos : ∀ b : Fin r, 0 < D.s (cm b) := fun b ↦ by
    have hk := hs_ge_inv (Fin.rev b)
    rw [Fin.rev_rev] at hk
    exact lt_of_lt_of_le
      (inv_pos.mpr (mul_pos (Real.sqrt_pos.mpr (by positivity)) (hg_pos (Fin.rev b)))) hk
  let Etop : Matrix (Fin (r + d)) (Fin r) ℝ :=
    (1 : Matrix (Fin (r + d)) (Fin (r + d)) ℝ).submatrix id (Fin.castLE (Nat.le_add_right r d))
  have hDsig : D.sigmaMatrix = Etop * diagonal (fun b : Fin r ↦ D.s (cm b)) := by
    ext row b
    rw [mul_diagonal]
    by_cases h : row.val = b.val
    · simp only [Etop, submatrix_apply, id_eq, Matrix.one_apply, Fin.ext_iff, Fin.val_castLE, h,
        ↓reduceIte, one_mul, FullSVD.sigmaMatrix_apply, ↓reduceDIte, cm, finCongr_apply]
      congr 1
    · simp [Etop, FullSVD.sigmaMatrix_apply, h, Fin.ext_iff]
  let scale : ℝ := Real.sqrt (2 * (d : ℝ))
  have hscale_pos : 0 < scale := Real.sqrt_pos.mpr (by positivity)
  let Wact : Matrix (Fin d) (Fin r) ℝ :=
    scale • (Q * D.V * diagonal (fun b : Fin r ↦ (D.s (cm b))⁻¹))
  refine ⟨Wact, fun a j ↦ ?_, fun u hu_abs hz_bound ↦ ?_⟩
  · rw [mul_min_of_nonneg _ _ hC.le]
    refine le_min ?_ ?_
    · let qp : Fin d → ℝ := fun j' ↦ (Q * D.V) j' (Fin.rev a)
      have hqp_sq : ∑ j' : Fin d, qp j' ^ 2 = 1 := by
        have hgram : (Q * D.V)ᵀ * (Q * D.V) = 1 := by
          rw [transpose_mul, ← Matrix.mul_assoc, Matrix.mul_assoc D.Vᵀ, hQtQ, Matrix.mul_one,
            (mem_orthogonalGroup_iff' (Fin r) ℝ).mp hP]
        have h1 := congrFun (congrFun hgram (Fin.rev a)) (Fin.rev a)
        simpa only [qp, Matrix.mul_apply, transpose_apply, Matrix.one_apply, ↓reduceIte, sq]
          using h1
      have hqp_abs : |qp j| ≤ 1 := by
        have hsq : |qp j| ^ 2 ≤ 1 ^ 2 := by
          rw [sq_abs, one_pow, ← hqp_sq]
          exact Finset.single_le_sum (f := fun j' : Fin d ↦ qp j' ^ 2) (fun _ _ ↦ sq_nonneg _)
            (Finset.mem_univ j)
        exact (sq_le_sq₀ (abs_nonneg _) zero_le_one).mp hsq
      have hWact_eq : Wact j (Fin.rev a) = scale * qp j * (D.s (cm (Fin.rev a)))⁻¹ := by
        simp [Wact, qp, mul_diagonal, mul_assoc]
      have hsinv_le : (D.s (cm (Fin.rev a)))⁻¹ ≤ Real.sqrt (d : ℝ) * g a :=
        (inv_le_comm₀ (hs_pos (Fin.rev a))
          (mul_pos (Real.sqrt_pos.mpr (by positivity)) (hg_pos a))).mpr (hs_ge_inv a)
      rw [hWact_eq, abs_mul, abs_mul, abs_of_pos hscale_pos,
        abs_of_pos (inv_pos.mpr (hs_pos (Fin.rev a)))]
      calc
        scale * |qp j| * (D.s (cm (Fin.rev a)))⁻¹
            ≤ scale * 1 * (Real.sqrt (d : ℝ) * g a) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hqp_abs hscale_pos.le) hsinv_le
            (inv_nonneg.mpr (hs_pos _).le) (mul_nonneg hscale_pos.le zero_le_one)
        _ = C * g a := by
          dsimp [scale, C]
          rw [Real.sqrt_mul zero_le_two, mul_one]
          ring_nf
          rw [Real.sq_sqrt (Nat.cast_nonneg d)]
          ring
    · let Ubot : Matrix (Fin d) (Fin r) ℝ :=
        D.U.submatrix (fun j' ↦ finSumFinEquiv (Sum.inr j')) (Fin.castLE (Nat.le_add_right r d))
      have hbot_eq : diagonal (fun j' : Fin d ↦ (Z j')⁻¹) * Q =
          Ubot * diagonal (fun b : Fin r ↦ D.s (cm b)) * D.Vᵀ := by
        have hblock : Mstack.submatrix (fun j' : Fin d ↦ finSumFinEquiv (Sum.inr j')) id =
            diagonal (fun j' : Fin d ↦ (Z j')⁻¹) * Q := by ext; simp [Mstack, diagonal_mul]
        have hUE : (D.U * Etop).submatrix (fun j' : Fin d ↦ finSumFinEquiv (Sum.inr j')) id =
            Ubot := by ext; simp [Ubot, Etop, Matrix.mul_apply, Matrix.one_apply]
        rw [← hblock, hMstack, FullSVD.eval_def, hDsig, ← Matrix.mul_assoc D.U, ← hUE]
        ext; simp [Matrix.mul_apply]
      have hZV : diagonal (fun j' : Fin d ↦ (Z j')⁻¹) *
          (Q * D.V * diagonal (fun b : Fin r ↦ (D.s (cm b))⁻¹)) = Ubot := by
        calc
          diagonal (fun j' ↦ (Z j')⁻¹) * (Q * D.V * diagonal (fun b ↦ (D.s (cm b))⁻¹))
              = (diagonal (fun j' ↦ (Z j')⁻¹) * Q) * D.V *
                  diagonal (fun b ↦ (D.s (cm b))⁻¹) := by simp only [Matrix.mul_assoc]
          _ = Ubot * diagonal (fun b ↦ D.s (cm b)) * (D.Vᵀ * D.V) *
                diagonal (fun b ↦ (D.s (cm b))⁻¹) := by
            rw [hbot_eq]; simp only [Matrix.mul_assoc]
          _ = Ubot := by
            rw [(mem_orthogonalGroup_iff' (Fin r) ℝ).mp hP, Matrix.mul_one, Matrix.mul_assoc,
              diagonal_mul_diagonal]
            have h1 : (diagonal fun b : Fin r ↦ D.s (cm b) * (D.s (cm b))⁻¹) = 1 := by
              rw [← diagonal_one]; congr 1; ext b; exact mul_inv_cancel₀ (hs_pos b).ne'
            rw [h1, Matrix.mul_one]
      have hU_le : |Ubot j (Fin.rev a)| ≤ 1 := by
        simpa only [Ubot, det_fin_one, submatrix_apply] using
          abs_det_submatrix_le_one_of_mem_orthogonalGroup (k := 1) hU
            (fun _ ↦ finSumFinEquiv (Sum.inr j))
            (fun _ ↦ Fin.castLE (Nat.le_add_right r d) (Fin.rev a))
      have hentry := congrFun (congrFun hZV j) (Fin.rev a)
      rw [diagonal_mul] at hentry
      have hW_eq : Wact j (Fin.rev a) = scale * Z j * Ubot j (Fin.rev a) := by
        change scale * (Q * D.V * diagonal (fun b ↦ (D.s (cm b))⁻¹)) j (Fin.rev a) = _
        calc
          scale * (Q * D.V * diagonal (fun b ↦ (D.s (cm b))⁻¹)) j (Fin.rev a)
              = scale * (Z j * ((Z j)⁻¹ *
                  (Q * D.V * diagonal (fun b ↦ (D.s (cm b))⁻¹)) j (Fin.rev a))) := by
            rw [← mul_assoc (Z j), mul_inv_cancel₀ (hZ j).ne', one_mul]
          _ = scale * Z j * Ubot j (Fin.rev a) := by rw [hentry]; ring
      have hscale_le_C : scale ≤ C := by
        dsimp [scale, C]
        rw [Real.sqrt_mul zero_le_two]
        refine mul_le_mul_of_nonneg_left ?_ (Real.sqrt_nonneg 2)
        have hsq : Real.sqrt (d : ℝ) ^ 2 ≤ (d : ℝ) ^ 2 := by
          rw [Real.sq_sqrt (Nat.cast_nonneg d), sq]
          exact le_mul_of_one_le_left (Nat.cast_nonneg d) hd1
        exact (sq_le_sq₀ (Real.sqrt_nonneg _) (Nat.cast_nonneg d)).mp hsq
      rw [hW_eq, abs_mul, abs_mul, abs_of_pos hscale_pos, abs_of_pos (hZ j)]
      calc
        scale * Z j * |Ubot j (Fin.rev a)| ≤ scale * Z j * 1 :=
          mul_le_mul_of_nonneg_left hU_le (mul_nonneg hscale_pos.le (hZ j).le)
        _ ≤ C * Z j := by rw [mul_one]; exact mul_le_mul_of_nonneg_right hscale_le_C (hZ j).le
  · let q : Fin r → ℝ := N *ᵥ u
    have hQq : Q *ᵥ q = (Q * N) *ᵥ u := by dsimp [q]; rw [mulVec_mulVec]
    have hNinv_q : N⁻¹ *ᵥ q = u := by
      dsimp [q]; rw [mulVec_mulVec, nonsing_inv_mul N hN_det, one_mulVec]
    have hMq_sq : ∑ row : Fin (r + d), (Mstack *ᵥ q) row ^ 2 ≤ scale ^ 2 := by
      rw [Real.sq_sqrt (by positivity), ← finSumFinEquiv.sum_comp]
      simp only [Fintype.sum_sum_type]
      have htop_row : ∀ i : Fin r, (Mstack *ᵥ q) (finSumFinEquiv (Sum.inl i)) = u i := fun i ↦ by
        rw [← hNinv_q]; simp [Mstack, mulVec, dotProduct]
      have hbot_row : ∀ j : Fin d,
          (Mstack *ᵥ q) (finSumFinEquiv (Sum.inr j)) = (Z j)⁻¹ * ((Q * N) *ᵥ u) j := fun j ↦ by
        rw [← hQq]; simp [Mstack, mulVec, dotProduct, Finset.mul_sum, mul_assoc]
      simp_rw [htop_row, hbot_row]
      have h1 : ∑ i : Fin r, u i ^ 2 ≤ (r : ℝ) := by
        calc
          ∑ i : Fin r, u i ^ 2 ≤ ∑ _ : Fin r, (1 : ℝ) := Finset.sum_le_sum fun i _ ↦ by
            rw [← sq_abs]; simpa using pow_le_pow_left₀ (abs_nonneg _) (hu_abs i) 2
          _ = (r : ℝ) := by simp
      have h2 : ∑ j : Fin d, ((Z j)⁻¹ * ((Q * N) *ᵥ u) j) ^ 2 ≤ (d : ℝ) := by
        calc
          ∑ j : Fin d, ((Z j)⁻¹ * ((Q * N) *ᵥ u) j) ^ 2 ≤ ∑ _ : Fin d, (1 : ℝ) :=
            Finset.sum_le_sum fun j _ ↦ by
              have hzj : |(Z j)⁻¹ * ((Q * N) *ᵥ u) j| ≤ 1 := by
                rw [abs_mul, abs_of_pos (inv_pos.mpr (hZ j)), inv_mul_le_iff₀ (hZ j), mul_one]
                exact hz_bound j
              rw [← sq_abs]; simpa using pow_le_pow_left₀ (abs_nonneg _) hzj 2
          _ = (d : ℝ) := by simp
      have hrd_real : (r : ℝ) ≤ d := Nat.cast_le.mpr hrd
      linarith
    let ξ : Fin r → ℝ := diagonal (fun b : Fin r ↦ D.s (cm b)) *ᵥ (D.Vᵀ *ᵥ q)
    have hξ_sq : ∑ b : Fin r, ξ b ^ 2 = ∑ row : Fin (r + d), (Mstack *ᵥ q) row ^ 2 := by
      let ξ_ext : Fin (r + d) → ℝ := Etop *ᵥ ξ
      have hMq_eq : Mstack *ᵥ q = D.U *ᵥ ξ_ext := by
        calc
          Mstack *ᵥ q = D.U *ᵥ (D.sigmaMatrix *ᵥ (D.Vᵀ *ᵥ q)) := by
            rw [hMstack, FullSVD.eval_def, Matrix.mul_assoc, ← mulVec_mulVec, ← mulVec_mulVec]
          _ = D.U *ᵥ ξ_ext := by dsimp only [ξ_ext, ξ]; rw [hDsig, ← mulVec_mulVec]
      have hdot : dotProduct (D.U *ᵥ ξ_ext) (D.U *ᵥ ξ_ext) = dotProduct ξ_ext ξ_ext := by
        rw [dotProduct_mulVec, ← mulVec_transpose, mulVec_mulVec,
          (mem_orthogonalGroup_iff' (Fin (r + d)) ℝ).mp hU, one_mulVec, dotProduct_comm]
      have horth : ∑ row : Fin (r + d), (Mstack *ᵥ q) row ^ 2 =
          ∑ row : Fin (r + d), ξ_ext row ^ 2 := by
        rw [hMq_eq]; simpa only [dotProduct, sq] using hdot
      rw [horth, ← finSumFinEquiv.sum_comp, Fintype.sum_sum_type]
      have htop_ξ : ∀ b : Fin r, ξ_ext (finSumFinEquiv (Sum.inl b)) = ξ b := fun b ↦ by
        dsimp only [ξ_ext, mulVec, dotProduct]
        rw [Finset.sum_eq_single b
          (fun x _ hx ↦ by simp [Etop, Fin.ext_iff, Fin.val_ne_of_ne hx.symm])
          (fun h ↦ absurd (Finset.mem_univ _) h)]
        have hb : Fin.castAdd d b = Fin.castLE (Nat.le_add_right r d) b := rfl
        simp [Etop, Matrix.one_apply, hb]
      have hbot_ξ : ∀ j : Fin d, ξ_ext (finSumFinEquiv (Sum.inr j)) = 0 := fun j ↦ by
        dsimp only [ξ_ext, mulVec, dotProduct]
        refine Finset.sum_eq_zero fun b _ ↦ ?_
        simp [Etop, Matrix.one_apply, Fin.ext_iff]
        omega
      simp_rw [htop_ξ, hbot_ξ]; simp
    let tAct : Fin r → ℝ := fun b ↦ ξ b / scale
    refine ⟨tAct, fun b ↦ ?_, ?_⟩
    · dsimp [tAct]
      rw [abs_div, abs_of_pos hscale_pos, div_le_one hscale_pos]
      have hsq : |ξ b| ^ 2 ≤ scale ^ 2 := by
        rw [sq_abs]
        exact (Finset.single_le_sum (f := fun b' : Fin r ↦ ξ b' ^ 2) (fun _ _ ↦ sq_nonneg _)
          (Finset.mem_univ b)).trans (hξ_sq.trans_le hMq_sq)
      exact (sq_le_sq₀ (abs_nonneg _) hscale_pos.le).mp hsq
    · have hst : scale • tAct = ξ := funext fun b ↦ mul_div_cancel₀ (ξ b) hscale_pos.ne'
      dsimp [Wact]
      rw [smul_mulVec, ← mulVec_smul, hst]
      dsimp [ξ]
      rw [mulVec_mulVec, Matrix.mul_assoc (Q * D.V), diagonal_mul_diagonal]
      have h1 : (diagonal fun b : Fin r ↦ (D.s (cm b))⁻¹ * D.s (cm b)) = 1 := by
        rw [← diagonal_one]; congr 1; ext b; exact inv_mul_cancel₀ (hs_pos b).ne'
      rw [h1, Matrix.mul_one, mulVec_mulVec, Matrix.mul_assoc,
        (mem_orthogonalGroup_iff _ _).mp hP, Matrix.mul_one, hQq]

/-- **Basis reduction for coordinate-clipped parallelepipeds.** For every `d : ℕ`, there exists
`C > 0` depending only on `d` such that for any `Vmat : Matrix (Fin d) (Fin d) ℝ` with linearly
independent columns, nonnegative `Y : Fin d → ℝ`, and positive `Z : Fin d → ℝ`, there exists
`W : Matrix (Fin d) (Fin d) ℝ` with `|W j i| ≤ C * min (Y i * ‖Vmat.col i‖₂) (Z j)` representing
every `z = Vmat *ᵥ y` (`|y i| ≤ Y i`, `|z j| ≤ Z j`) as `z = W *ᵥ t` with `|t i| ≤ 1`. -/
theorem exists_pos_clipped_parallelepiped_basis (d : ℕ) :
    ∃ C > 0, ∀ (Vmat : Matrix (Fin d) (Fin d) ℝ), LinearIndependent ℝ Vmat.col →
      ∀ {Y Z : Fin d → ℝ}, (∀ i, 0 ≤ Y i) → (∀ j, 0 < Z j) →
        ∃ W : Matrix (Fin d) (Fin d) ℝ,
          (∀ i j : Fin d,
            |W j i| ≤ C * min (Y i * ‖WithLp.toLp 2 (Vmat.col i)‖) (Z j)) ∧
          ∀ {y z : Fin d → ℝ}, z = Vmat *ᵥ y → (∀ i, |y i| ≤ Y i) → (∀ j, |z j| ≤ Z j) →
            ∃ t : Fin d → ℝ, (∀ i, |t i| ≤ 1) ∧ z = W *ᵥ t := by
  rcases eq_or_ne d 0 with rfl | hd0
  · exact ⟨1, zero_lt_one, fun _ _ _ _ _ _ ↦
      ⟨0, fun i ↦ i.elim0, fun {y z} _ _ _ ↦ ⟨0, fun i ↦ i.elim0, Subsingleton.elim _ _⟩⟩⟩
  let C : ℝ := Real.sqrt 2 * (d : ℝ)
  have hd1 : (1 : ℝ) ≤ d := Nat.one_le_cast.mpr (Nat.pos_of_ne_zero hd0)
  have hC : 0 < C := mul_pos (Real.sqrt_pos.mpr zero_lt_two) (by linarith)
  refine ⟨C, hC, fun Vmat hV {Y Z} hY hZ ↦ ?_⟩
  let S : Finset (Fin d) := Finset.univ.filter fun i ↦ 0 < Y i
  let r : ℕ := Fintype.card S
  have hrd : r ≤ d := by
    dsimp [r]; rw [Fintype.card_coe]
    exact (Finset.card_le_univ S).trans_eq (Fintype.card_fin d)
  rcases eq_or_ne r 0 with hr0 | hr0
  · refine ⟨0, fun i j ↦ ?_, fun {y z} hz hy _ ↦ ⟨0, fun _ ↦ by simp, ?_⟩⟩
    · simp only [Matrix.zero_apply, abs_zero]
      exact mul_nonneg hC.le (le_min (mul_nonneg (hY i) (norm_nonneg _)) (hZ j).le)
    · have hy0 : y = 0 := funext fun i ↦ by
        have hempty : S = ∅ := Finset.card_eq_zero.mp (Fintype.card_coe S ▸ hr0)
        have hiS : i ∉ S := by simp [hempty]
        have hYi0 : Y i = 0 := le_antisymm (not_lt.mp fun hpos ↦ hiS (by simp [S, hpos])) (hY i)
        exact abs_nonpos_iff.mp ((hy i).trans_eq hYi0)
      rw [hz, hy0, mulVec_zero, zero_mulVec]
  let eS : Fin r ≃ S := (Fintype.equivFin S).symm
  let rawNorm : Fin r → ℝ := fun a ↦ Y (eS a).val * ‖WithLp.toLp 2 (Vmat.col (eS a).val)‖
  let σs : Equiv.Perm (Fin r) := Tuple.sortDesc rawNorm
  let idx : Fin r → Fin d := fun a ↦ (eS (σs a)).val
  have hidx_inj : Function.Injective idx :=
    Subtype.val_injective.comp (eS.injective.comp σs.injective)
  have hidx_pos : ∀ a : Fin r, 0 < Y (idx a) :=
      fun a ↦ (Finset.mem_filter.mp (eS (σs a)).property).2
  let g : Fin r → ℝ := rawNorm ∘ σs
  have hg_pos : ∀ a : Fin r, 0 < g a := fun a ↦
    mul_pos (hidx_pos a) (norm_pos_iff.mpr fun h0 ↦ hV.ne_zero (idx a) (congrArg WithLp.ofLp h0))
  let B : Matrix (Fin d) (Fin r) ℝ := Matrix.of fun j a ↦ Y (idx a) * Vmat j (idx a)
  have hB_inj : Function.Injective B.mulVec := by
    intro u₁ u₂ hu
    have hu0 : B *ᵥ (u₁ - u₂) = 0 := by rw [mulVec_sub, hu, sub_self]
    let y : Fin d → ℝ := ∑ a : Fin r, (Y (idx a) * (u₁ - u₂) a) • Pi.single (idx a) 1
    have hVy : Vmat *ᵥ y = 0 := by
      have h1 : Vmat *ᵥ y = B *ᵥ (u₁ - u₂) := by
        ext j
        simp only [y, B, mulVec, dotProduct, of_apply, Finset.sum_apply, Pi.smul_apply,
          smul_eq_mul, Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun a _ ↦ ?_
        rw [Finset.sum_eq_single (idx a)
          (fun k _ hk ↦ by simp [Pi.single_eq_of_ne hk])
          (fun h ↦ absurd (Finset.mem_univ _) h)]
        simp; ring
      rw [h1, hu0]
    have hy0 : y = 0 := (mulVec_injective_iff_isUnit.mpr (linearIndependent_col_iff_isUnit.mp hV))
      (hVy.trans (mulVec_zero Vmat).symm)
    ext a
    have hya : y (idx a) = Y (idx a) * (u₁ a - u₂ a) := by
      simp only [y, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.sub_apply]
      rw [Finset.sum_eq_single a
        (fun b _ hb ↦ by simp [Pi.single_eq_of_ne (hidx_inj.ne hb.symm)])
        (fun h ↦ absurd (Finset.mem_univ _) h)]
      simp
    have h0 := (congrFun hy0 (idx a)).symm.trans hya
    exact sub_eq_zero.mp ((mul_eq_zero.mp h0.symm).resolve_left (hidx_pos a).ne')
  obtain ⟨Q, N, hQtQ, hQN, hN_det⟩ := exists_orthonormal_factorization B hB_inj
  have hN_col_sq : ∀ a : Fin r, ∑ i : Fin r, N i a ^ 2 ≤ g a ^ 2 := fun a ↦ by
    have hdot : dotProduct (B *ᵥ Pi.single a 1) (B *ᵥ Pi.single a 1) =
        dotProduct (N *ᵥ Pi.single a 1) (N *ᵥ Pi.single a 1) := by
      rw [← hQN, ← mulVec_mulVec, dotProduct_mulVec, ← mulVec_transpose, mulVec_mulVec,
        hQtQ, one_mulVec, dotProduct_comm]
    have heq : (∑ i : Fin r, N i a ^ 2) = ∑ j : Fin d, (Y (idx a) * Vmat j (idx a)) ^ 2 := by
      simpa only [dotProduct, mulVec_single, MulOpposite.op_one, one_smul, B, col_apply,
        of_apply, sq] using hdot.symm
    rw [heq]
    have hg_sq : g a ^ 2 = ∑ j : Fin d, (Y (idx a) * Vmat j (idx a)) ^ 2 := by
      dsimp [g, rawNorm, idx]
      rw [mul_pow, PiLp.norm_sq_eq_of_L2]
      simp [Real.norm_eq_abs, sq_abs, Finset.mul_sum, mul_pow, Matrix.col]
    exact le_of_eq hg_sq.symm
  obtain ⟨Wact, hWact_bound, hWact_repr⟩ := exists_active_clipped_basis hd0 hrd hQtQ hN_det
    hg_pos (Tuple.antitone_sortDesc rawNorm) hN_col_sq hZ
  let W : Matrix (Fin d) (Fin d) ℝ := Matrix.of fun j i ↦
    if hi : i ∈ S then Wact j (Fin.rev (σs.symm (eS.symm ⟨i, hi⟩))) else 0
  refine ⟨W, fun i j ↦ ?_, fun {y z} hz hy hz_bound ↦ ?_⟩
  · by_cases hi : i ∈ S
    · let a : Fin r := σs.symm (eS.symm ⟨i, hi⟩)
      have hga : g a = Y i * ‖WithLp.toLp 2 (Vmat.col i)‖ := by simp [g, rawNorm, a]
      simpa only [W, hi, ↓reduceDIte, of_apply, hga] using hWact_bound a j
    · simp only [W, hi, ↓reduceDIte, of_apply, abs_zero]
      exact mul_nonneg hC.le (le_min (mul_nonneg (hY i) (norm_nonneg _)) (hZ j).le)
  · let u : Fin r → ℝ := fun a ↦ y (idx a) / Y (idx a)
    have hu_abs : ∀ a : Fin r, |u a| ≤ 1 := fun a ↦ by
      dsimp [u]
      rw [abs_div, abs_of_pos (hidx_pos a), div_le_one (hidx_pos a)]
      exact hy (idx a)
    have hz_Bu : z = (Q * N) *ᵥ u := by
      rw [hQN, hz]
      ext j
      simp only [B, u, mulVec, dotProduct, of_apply]
      rw [← Finset.sum_subset (Finset.subset_univ S)]
      · have hbij : ∑ i ∈ S, Vmat j i * y i =
            ∑ a : Fin r, Vmat j (idx a) * y (idx a) := by
          refine (Finset.sum_bij (fun a (_ : a ∈ Finset.univ) ↦ idx a)
            (fun a _ ↦ (eS (σs a)).property) (fun _ _ _ _ h ↦ hidx_inj h)
            (fun i hi ↦ ⟨σs.symm (eS.symm ⟨i, hi⟩), Finset.mem_univ _, by simp [idx]⟩)
            (fun _ _ ↦ rfl)).symm
        rw [hbij]
        exact Finset.sum_congr rfl fun a _ ↦ by field_simp [(hidx_pos a).ne']
      · intro i _ hiS
        have hYi0 : Y i = 0 := le_antisymm (not_lt.mp fun hpos ↦ hiS (by simp [S, hpos])) (hY i)
        rw [abs_nonpos_iff.mp ((hy i).trans_eq hYi0), mul_zero]
    obtain ⟨tAct, htAct_abs, htAct_eq⟩ :=
      hWact_repr u hu_abs (fun j ↦ hz_Bu ▸ hz_bound j)
    let t : Fin d → ℝ := fun i ↦
      if hi : i ∈ S then tAct (Fin.rev (σs.symm (eS.symm ⟨i, hi⟩))) else 0
    refine ⟨t, fun i ↦ ?_, ?_⟩
    · dsimp [t]
      split_ifs with hi
      · exact htAct_abs _
      · rw [abs_zero]; exact zero_le_one
    · rw [hz_Bu, htAct_eq]
      ext j
      simp only [W, t, mulVec, dotProduct, of_apply]
      rw [← Finset.sum_subset (Finset.subset_univ S) (fun i _ hi ↦ by simp [hi])]
      refine (Finset.sum_bij
        (fun i hi ↦ Fin.rev (σs.symm (eS.symm ⟨i, hi⟩)))
        (fun _ _ ↦ Finset.mem_univ _)
        (fun i₁ hi₁ i₂ hi₂ h ↦
          congrArg Subtype.val (eS.symm.injective (σs.symm.injective (Fin.rev_injective h))))
        (fun b _ ↦ ⟨(eS (σs (Fin.rev b))).val, (eS (σs (Fin.rev b))).property, by simp⟩)
        (fun i hi ↦ by simp [hi])).symm

/-- Specialization of `Matrix.exists_pos_clipped_parallelepiped_basis` to invertible matrices
`IsUnit Vmat.det` and strictly positive `Y`. -/
theorem exists_pos_clipped_parallelepiped_basis_of_isUnit_det (d : ℕ) :
    ∃ C > 0, ∀ {Vmat : Matrix (Fin d) (Fin d) ℝ}, IsUnit Vmat.det →
      ∀ {Y Z : Fin d → ℝ}, (∀ i, 0 < Y i) → (∀ j, 0 < Z j) →
        ∃ W : Matrix (Fin d) (Fin d) ℝ,
          (∀ i j : Fin d,
            |W j i| ≤ C * min (Y i * ‖WithLp.toLp 2 (Vmat.col i)‖) (Z j)) ∧
          ∀ {y z : Fin d → ℝ}, z = Vmat *ᵥ y → (∀ i, |y i| ≤ Y i) → (∀ j, |z j| ≤ Z j) →
            ∃ t : Fin d → ℝ, (∀ i, |t i| ≤ 1) ∧ z = W *ᵥ t := by
  obtain ⟨C, hC, hmain⟩ := exists_pos_clipped_parallelepiped_basis d
  exact ⟨C, hC, fun {Vmat} hdet {Y Z} hY hZ ↦
    hmain Vmat (linearIndependent_col_iff_isUnit.mpr ((isUnit_iff_isUnit_det Vmat).mpr hdet))
      (fun i ↦ (hY i).le) hZ⟩

end ClippedParallelepipedBasis

end Matrix
