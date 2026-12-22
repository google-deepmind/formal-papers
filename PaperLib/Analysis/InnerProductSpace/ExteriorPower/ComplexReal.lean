module

public import PaperLib.Analysis.InnerProductSpace.ExteriorPower.Complex
public import Mathlib.Analysis.InnerProductSpace.NormDet
public import Mathlib.MeasureTheory.Measure.Haar.OfBasis
public import TauCeti.Analysis.InnerProductSpace.Euclidean.Complex
public import TauCeti.Analysis.InnerProductSpace.ExteriorPower.Basic
public import TauCeti.LinearAlgebra.Complex.Orientation

import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import TauCeti.LinearAlgebra.Matrix.Realify

/-!
# Complex-real Gram, Hausdorff measure, and Jacobian identities

This module bridges real and complex Euclidean geometry on exterior powers, parallelotopes,
Hausdorff measures, and the geometric Jacobian `LinearMap.normDet`:

1. **Parallelepiped measures**: the `p`-dimensional Euclidean Hausdorff measure of
   `parallelepiped v` equals `ENNReal.ofReal √((Matrix.gram ℝ v).det)` (and
   `ENNReal.ofReal ‖exteriorPower.ιMulti ℝ p v‖` when finite-dimensional), without requiring
   ambient finite dimensionality.
2. **Subset Hausdorff scaling**: for a finite-dimensional real subspace `V ≤ E`, `f : E →ₗ[ℝ] F`,
   and any `S ⊆ V`, `μHE[finrank ℝ V] (f '' S) = ENNReal.ofReal (f.domRestrict V).normDet * ...`;
   similarly for a finite-dimensional complex subspace `V ≤ E` and `f : E →ₗ[ℂ] F`,
   `μHE[2 * finrank ℂ V]` scales by `(f.domRestrict V).normDet ^ 2`.
3. **Complex-real Gram and `normDet` bridge**: for any family `v : Fin p → E`, the real Gram
   determinant of `TauCeti.complexToRealFamily v` equals `‖(Matrix.gram ℂ v).det‖ ^ 2`, and
   `(f.restrictScalars ℝ).normDet = f.normDet ^ 2` for any complex linear map `f : U →ₗ[ℂ] V`.
   We provide both the `InnerProductSpace.complexToReal` forms and diamond-free real-isometry
   forms `e : E →ₗᵢ[ℝ] E'` into arbitrary real inner product spaces `E'`.

## Main declarations

* `MeasureTheory.Measure.euclideanHausdorffMeasure_parallelepiped_eq_sqrt_det_gram`,
  `MeasureTheory.Measure.euclideanHausdorffMeasure_parallelepiped`,
  `MeasureTheory.Measure.toReal_euclideanHausdorffMeasure_parallelepiped_eq_sqrt_det_gram`,
  `MeasureTheory.Measure.toReal_euclideanHausdorffMeasure_parallelepiped`: Euclidean Hausdorff
  measure of a parallelepiped.
* `MeasureTheory.Measure.euclideanHausdorffMeasure_image_linearMap_of_subset`,
  `MeasureTheory.Measure.euclideanHausdorffMeasure_image_linearMap_complex_of_subset`: subset
  Hausdorff scaling for real and complex linear maps.
* `LinearIsometry.inner_real_map_map`, `Matrix.det_gram_comp_complexToRealFamily`,
  `Matrix.det_gram_complexToRealFamily`: Gram determinant of the realified family.
* `exteriorPower.norm_ιMulti_comp_complexToRealFamily`,
  `exteriorPower.norm_ιMulti_complexToRealFamily`,
  `MeasureTheory.Measure.euclideanHausdorffMeasure_parallelepiped_comp_complexToRealFamily`,
  `MeasureTheory.Measure.euclideanHausdorffMeasure_parallelepiped_complexToRealFamily`: norm and
  measure of realified blades and parallelepipeds.
* `LinearMap.normDet_restrictScalars`, `LinearMap.normDet_comp_realLinearIsometryEquiv`:
  `(f.restrictScalars ℝ).normDet = f.normDet ^ 2`.

## References

* André L. G. Mandolesi, *Hermitian Geometry of Complex Multivectors, Determinants and
  Orientations*, arXiv:2403.17022 (2024) (source licensed under CC BY 4.0).
-/

@[expose] public noncomputable section

open Module Matrix MeasureTheory MeasureTheory.Measure
open scoped InnerProductSpace ENNReal

section RealIsometryInner

variable {E E' : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  [NormedAddCommGroup E'] [InnerProductSpace ℝ E']

/-- Every `ℝ`-linear isometry from a complex inner product space into a real inner product space
carries the real inner product to `(⟪x, y⟫_ℂ).re`, via the polarization identity. -/
theorem LinearIsometry.inner_real_map_map (e : E →ₗᵢ[ℝ] E') (x y : E) :
    ⟪e x, e y⟫_ℝ = (⟪x, y⟫_ℂ).re := by
  have h1 : ‖x + y‖ ^ 2 = ‖x‖ ^ 2 + 2 * (⟪x, y⟫_ℂ).re + ‖y‖ ^ 2 :=
    norm_add_sq (𝕜 := ℂ) x y
  have h2 : ‖x - y‖ ^ 2 = ‖x‖ ^ 2 - 2 * (⟪x, y⟫_ℂ).re + ‖y‖ ^ 2 :=
    norm_sub_sq (𝕜 := ℂ) x y
  have h1' : ‖e x + e y‖ ^ 2 = ‖e x‖ ^ 2 + 2 * ⟪e x, e y⟫_ℝ + ‖e y‖ ^ 2 :=
    norm_add_sq_real (e x) (e y)
  have h2' : ‖e x - e y‖ ^ 2 = ‖e x‖ ^ 2 - 2 * ⟪e x, e y⟫_ℝ + ‖e y‖ ^ 2 :=
    norm_sub_sq_real (e x) (e y)
  have hplus : ‖e x + e y‖ ^ 2 = ‖x + y‖ ^ 2 := by rw [← map_add, e.norm_map]
  have hminus : ‖e x - e y‖ ^ 2 = ‖x - y‖ ^ 2 := by rw [← map_sub, e.norm_map]
  have hx : ‖e x‖ ^ 2 = ‖x‖ ^ 2 := by rw [e.norm_map]
  have hy : ‖e y‖ ^ 2 = ‖y‖ ^ 2 := by rw [e.norm_map]
  linarith

end RealIsometryInner

section ParallelepipedAndSubset

namespace MeasureTheory.Measure

/-- The `p`-dimensional Euclidean Hausdorff measure of `parallelepiped v` equals
`ENNReal.ofReal √((Matrix.gram ℝ v).det)`, without requiring ambient finite dimensionality. -/
theorem euclideanHausdorffMeasure_parallelepiped_eq_sqrt_det_gram {p : ℕ} {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
    (v : Fin p → E) :
    (μHE[p] : Measure E) (parallelepiped ℝ v) = ENNReal.ofReal √(Matrix.gram ℝ v).det := by
  let b := EuclideanSpace.basisFun (Fin p) ℝ
  let T : EuclideanSpace ℝ (Fin p) →ₗ[ℝ] E := b.toBasis.constr ℝ v
  have himg : T '' parallelepiped ℝ b = parallelepiped ℝ v := by
    rw [image_parallelepiped]
    congr 1
    funext i
    simp [T]
  have hmeas := T.euclideanHausdorffMeasure_image_eq_normDet_mul_volume (parallelepiped ℝ b)
  rw [himg, finrank_euclideanSpace_fin, b.volume_parallelepiped, mul_one] at hmeas
  have hnorm : T.normDet = √(Matrix.gram ℝ v).det := by
    have hsq := T.normDet_sq_eq_det_gram b
    have hv : (fun i ↦ T (b i)) = v := funext fun i ↦ by simp [T]
    simp only [RCLike.ofReal_real_eq_id, id_eq, hv] at hsq
    rw [← hsq, Real.sqrt_sq T.normDet_nonneg]
  rw [hmeas, hnorm]

/-- In a finite-dimensional real inner product space, `μHE[p] (parallelepiped ℝ v)` equals
`ENNReal.ofReal ‖exteriorPower.ιMulti ℝ p v‖`. -/
theorem euclideanHausdorffMeasure_parallelepiped {p : ℕ} {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] (v : Fin p → E) :
    (μHE[p] : Measure E) (parallelepiped ℝ v) = ENNReal.ofReal ‖exteriorPower.ιMulti ℝ p v‖ := by
  rw [euclideanHausdorffMeasure_parallelepiped_eq_sqrt_det_gram, ← exteriorPower.norm_ιMulti_sq,
    Real.sqrt_sq (norm_nonneg _)]

/-- Real-valued version of `euclideanHausdorffMeasure_parallelepiped_eq_sqrt_det_gram`. -/
theorem toReal_euclideanHausdorffMeasure_parallelepiped_eq_sqrt_det_gram {p : ℕ} {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
    (v : Fin p → E) :
    ((μHE[p] : Measure E) (parallelepiped ℝ v)).toReal = √(Matrix.gram ℝ v).det := by
  rw [euclideanHausdorffMeasure_parallelepiped_eq_sqrt_det_gram,
    ENNReal.toReal_ofReal (Real.sqrt_nonneg _)]

/-- Real-valued version of `euclideanHausdorffMeasure_parallelepiped`. -/
theorem toReal_euclideanHausdorffMeasure_parallelepiped {p : ℕ} {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] (v : Fin p → E) :
    ((μHE[p] : Measure E) (parallelepiped ℝ v)).toReal = ‖exteriorPower.ιMulti ℝ p v‖ := by
  rw [euclideanHausdorffMeasure_parallelepiped, ENNReal.toReal_ofReal (norm_nonneg _)]

/-- If `V` is a finite-dimensional real subspace of `E`, `f : E →ₗ[ℝ] F`, and `S ⊆ V`, then
`μHE[finrank ℝ V] (f '' S) = ENNReal.ofReal (f.domRestrict V).normDet * μHE[finrank ℝ V] S`. -/
theorem euclideanHausdorffMeasure_image_linearMap_of_subset {E F : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [MeasurableSpace F] [BorelSpace F]
    (V : Submodule ℝ E) [FiniteDimensional ℝ V] (f : E →ₗ[ℝ] F) {S : Set E}
    (hS : S ⊆ (V : Set E)) :
    (μHE[finrank ℝ V] : Measure F) (f '' S) =
      ENNReal.ofReal (f.domRestrict V).normDet * (μHE[finrank ℝ V] : Measure E) S := by
  let S' : Set V := Subtype.val ⁻¹' S
  have hval : (Subtype.val '' S') = S := by
    rw [Set.image_preimage_eq_iff, Subtype.range_coe]
    exact hS
  have hfimg : f '' S = (f.domRestrict V) '' S' := by
    rw [← hval, Set.image_image]
    rfl
  rw [hfimg, (f.domRestrict V).euclideanHausdorffMeasure_image S', ← hval,
    show (Subtype.val '' S') = (V.subtypeₗᵢ '' S') from rfl,
    V.subtypeₗᵢ.isometry.euclideanHausdorffMeasure_image S']

end MeasureTheory.Measure

end ParallelepipedAndSubset

section ComplexToRealGram

private def sumFinEquivFinProd (p : ℕ) : Fin p ⊕ Fin p ≃ Fin p × Fin 2 where
  toFun := Sum.elim (fun i ↦ (i, 0)) (fun i ↦ (i, 1))
  invFun x := if x.2 = 0 then Sum.inl x.1 else Sum.inr x.1
  left_inv := by rintro (i | i) <;> simp
  right_inv := by rintro ⟨i, k⟩; fin_cases k <;> simp

private lemma gram_complexToRealFamily_submatrix_helper {p : ℕ} {E E' : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [NormedAddCommGroup E']
    [InnerProductSpace ℝ E'] (e : E →ₗᵢ[ℝ] E') (v : Fin p → E) :
    (Matrix.gram ℝ (e ∘ TauCeti.complexToRealFamily v)).submatrix
        ((sumFinEquivFinProd p).trans (TauCeti.complexRealIndexEquiv p))
        ((sumFinEquivFinProd p).trans (TauCeti.complexRealIndexEquiv p)) =
      (Matrix.gram ℂ v).realify := by
  let idx : Fin p ⊕ Fin p ≃ Fin (2 * p) :=
    (sumFinEquivFinProd p).trans (TauCeti.complexRealIndexEquiv p)
  change (Matrix.gram ℝ (e ∘ TauCeti.complexToRealFamily v)).submatrix idx idx = _
  ext a b
  rw [Matrix.submatrix_apply, Matrix.gram_apply]
  rcases a with i | i <;> rcases b with j | j
  · have ha : idx (Sum.inl i) = TauCeti.complexRealIndexEquiv p (i, 0) := rfl
    have hb : idx (Sum.inl j) = TauCeti.complexRealIndexEquiv p (j, 0) := rfl
    simp [ha, hb, e.inner_real_map_map]
  · have ha : idx (Sum.inl i) = TauCeti.complexRealIndexEquiv p (i, 0) := rfl
    have hb : idx (Sum.inr j) = TauCeti.complexRealIndexEquiv p (j, 1) := rfl
    simp [ha, hb, e.inner_real_map_map, inner_smul_right, Complex.mul_re]
  · have ha : idx (Sum.inr i) = TauCeti.complexRealIndexEquiv p (i, 1) := rfl
    have hb : idx (Sum.inl j) = TauCeti.complexRealIndexEquiv p (j, 0) := rfl
    simp [ha, hb, e.inner_real_map_map, inner_smul_left, Complex.mul_re]
  · have ha : idx (Sum.inr i) = TauCeti.complexRealIndexEquiv p (i, 1) := rfl
    have hb : idx (Sum.inr j) = TauCeti.complexRealIndexEquiv p (j, 1) := rfl
    simp [ha, hb, e.inner_real_map_map, inner_smul_left, inner_smul_right]

/-- For any `ℝ`-linear isometry `e : E →ₗᵢ[ℝ] E'` from a complex inner product space to a real one,
the Gram determinant of `e ∘ TauCeti.complexToRealFamily v` equals `‖(Matrix.gram ℂ v).det‖ ^ 2`. -/
theorem _root_.Matrix.det_gram_comp_complexToRealFamily {p : ℕ} {E E' : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [NormedAddCommGroup E']
    [InnerProductSpace ℝ E'] (e : E →ₗᵢ[ℝ] E') (v : Fin p → E) :
    (Matrix.gram ℝ (e ∘ TauCeti.complexToRealFamily v)).det = ‖(Matrix.gram ℂ v).det‖ ^ 2 := by
  let idx : Fin p ⊕ Fin p ≃ Fin (2 * p) :=
    (sumFinEquivFinProd p).trans (TauCeti.complexRealIndexEquiv p)
  rw [← Matrix.det_submatrix_equiv_self idx (Matrix.gram ℝ (e ∘ TauCeti.complexToRealFamily v)),
    gram_complexToRealFamily_submatrix_helper e v, Matrix.det_realify, RCLike.normSq_eq_def']

/-- For any `ℝ`-linear isometry `e : E →ₗᵢ[ℝ] E'` between finite-dimensional spaces (complex `E`,
real `E'`), the real blade norm of `e ∘ complexToRealFamily v` equals `‖ιMulti ℂ p v‖ ^ 2`. -/
theorem exteriorPower.norm_ιMulti_comp_complexToRealFamily {p : ℕ} {E E' : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
    [NormedAddCommGroup E'] [InnerProductSpace ℝ E'] [FiniteDimensional ℝ E']
    (e : E →ₗᵢ[ℝ] E') (v : Fin p → E) :
    ‖exteriorPower.ιMulti ℝ (2 * p) (e ∘ TauCeti.complexToRealFamily v)‖ =
      ‖exteriorPower.ιMulti ℂ p v‖ ^ 2 := by
  refine (sq_eq_sq₀ (norm_nonneg _) (by positivity)).1 ?_
  rw [exteriorPower.norm_ιMulti_sq, Matrix.det_gram_comp_complexToRealFamily,
    ← exteriorPower.ofReal_norm_ιMulti_sq_complex, Complex.norm_real,
    Real.norm_of_nonneg (sq_nonneg _)]

/-- For any `ℝ`-linear isometry `e : E →ₗᵢ[ℝ] E'`, the `2p`-dimensional Euclidean Hausdorff measure
of `parallelepiped (e ∘ complexToRealFamily v)` equals `ENNReal.ofReal ‖(Matrix.gram ℂ v).det‖`. -/
theorem MeasureTheory.Measure.euclideanHausdorffMeasure_parallelepiped_comp_complexToRealFamily
    {p : ℕ} {E E' : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [NormedAddCommGroup E'] [InnerProductSpace ℝ E'] [MeasurableSpace E'] [BorelSpace E']
    (e : E →ₗᵢ[ℝ] E') (v : Fin p → E) :
    (μHE[2 * p] : Measure E') (parallelepiped ℝ (e ∘ TauCeti.complexToRealFamily v)) =
      ENNReal.ofReal ‖(Matrix.gram ℂ v).det‖ := by
  rw [euclideanHausdorffMeasure_parallelepiped_eq_sqrt_det_gram,
    Matrix.det_gram_comp_complexToRealFamily, Real.sqrt_sq (norm_nonneg _)]

/-- For any `ℝ`-linear isometric equivalence `eU : U ≃ₗᵢ[ℝ] U'` and `ℝ`-linear isometry
`eV : V →ₗᵢ[ℝ] V'`, the real geometric Jacobian of `eV ∘ₗ (f.restrictScalars ℝ) ∘ₗ eU.symm`
equals `f.normDet ^ 2`. -/
theorem _root_.LinearMap.normDet_comp_realLinearIsometryEquiv {U U' V V' : Type*}
    [NormedAddCommGroup U] [InnerProductSpace ℂ U] [FiniteDimensional ℂ U]
    [NormedAddCommGroup U'] [InnerProductSpace ℝ U'] [FiniteDimensional ℝ U']
    [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    [NormedAddCommGroup V'] [InnerProductSpace ℝ V']
    (eU : U ≃ₗᵢ[ℝ] U') (eV : V →ₗᵢ[ℝ] V') (f : U →ₗ[ℂ] V) :
    (eV.toLinearMap ∘ₗ f.restrictScalars ℝ ∘ₗ eU.symm.toLinearMap).normDet = f.normDet ^ 2 := by
  let bu := stdOrthonormalBasis ℂ U
  let g := eV.toLinearMap ∘ₗ f.restrictScalars ℝ ∘ₗ eU.symm.toLinearMap
  let idx : Fin (finrank ℂ U) ⊕ Fin (finrank ℂ U) ≃ Fin (2 * finrank ℂ U) :=
    (sumFinEquivFinProd (finrank ℂ U)).trans (TauCeti.complexRealIndexEquiv (finrank ℂ U))
  have hext : (fun k ↦ ((bu.toBasis.complexToReal.reindex
      (TauCeti.complexRealIndexEquiv _)).map eU.toLinearEquiv) k) =
      eU.toLinearIsometry ∘ TauCeti.complexToRealFamily ⇑bu := by
    funext k
    change eU ((bu.toBasis.complexToReal.reindex (TauCeti.complexRealIndexEquiv _)) k) =
      eU (TauCeti.complexToRealFamily ⇑bu k)
    rw [congrFun (Module.Basis.coe_complexToReal_reindex_complexRealIndexEquiv bu.toBasis) k]
    simp
  have hre : Matrix.gram ℝ (eU.toLinearIsometry ∘ TauCeti.complexToRealFamily ⇑bu) = 1 := by
    have hm2 := gram_complexToRealFamily_submatrix_helper eU.toLinearIsometry ⇑bu
    have hid : Matrix.gram ℂ (⇑bu : Fin (finrank ℂ U) → U) = 1 :=
      Matrix.gram_eq_one_iff_orthonormal.mpr bu.orthonormal
    rw [hid, Matrix.realify_one] at hm2
    ext a b
    obtain ⟨a', rfl⟩ := idx.surjective a
    obtain ⟨b', rfl⟩ := idx.surjective b
    have h := congrFun₂ hm2 a' b'
    simpa [idx, Matrix.submatrix_apply, Matrix.one_apply] using h
  let bU' : OrthonormalBasis (Fin (2 * finrank ℂ U)) ℝ U' :=
    ((bu.toBasis.complexToReal.reindex (TauCeti.complexRealIndexEquiv _)).map
      eU.toLinearEquiv).toOrthonormalBasis <| by
    rw [orthonormal_iff_ite]
    intro i j
    have hgb := congrFun₂ hre i j
    have hi : ((bu.toBasis.complexToReal.reindex (TauCeti.complexRealIndexEquiv _)).map
        eU.toLinearEquiv) i = eU.toLinearIsometry (TauCeti.complexToRealFamily ⇑bu i) :=
      congrFun hext i
    have hj : ((bu.toBasis.complexToReal.reindex (TauCeti.complexRealIndexEquiv _)).map
        eU.toLinearEquiv) j = eU.toLinearIsometry (TauCeti.complexToRealFamily ⇑bu j) :=
      congrFun hext j
    rw [hi, hj]
    simpa [Matrix.gram_apply, Matrix.one_apply] using hgb
  have hcomp : (fun i ↦ g (bU' i)) = eV ∘ TauCeti.complexToRealFamily (f ∘ ⇑bu) := by
    funext i
    have hbi : bU' i = eU.toLinearIsometry (TauCeti.complexToRealFamily ⇑bu i) := by
      rw [← OrthonormalBasis.coe_toBasis, Basis.toBasis_toOrthonormalBasis]
      exact congrFun hext i
    simp [g, hbi, TauCeti.complexToRealFamily_comp]
  have hsq : g.normDet ^ 2 = (f.normDet ^ 2) ^ 2 := by
    have hg := g.normDet_sq_eq_det_gram bU'
    have hcomp' : (fun x ↦ g (bU' x)) = eV ∘ TauCeti.complexToRealFamily (fun x ↦ f (bu x)) :=
      hcomp
    simp only [RCLike.ofReal_real_eq_id, id_eq, hcomp'] at hg
    rw [hg, Matrix.det_gram_comp_complexToRealFamily, ← f.normDet_sq_eq_det_gram bu]
    simp [Complex.norm_real]
  exact (sq_eq_sq₀ g.normDet_nonneg (sq_nonneg _)).1 hsq

section LocalComplexToReal

attribute [local instance] InnerProductSpace.complexToReal

/-- Under `InnerProductSpace.complexToReal`, the real Gram determinant of
`TauCeti.complexToRealFamily v` equals `‖(Matrix.gram ℂ v).det‖ ^ 2`. -/
theorem _root_.Matrix.det_gram_complexToRealFamily {p : ℕ} {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] (v : Fin p → E) :
    (Matrix.gram ℝ (TauCeti.complexToRealFamily v)).det = ‖(Matrix.gram ℂ v).det‖ ^ 2 := by
  simpa using Matrix.det_gram_comp_complexToRealFamily (LinearIsometry.id : E →ₗᵢ[ℝ] E) v

/-- Under `InnerProductSpace.complexToReal`, the real blade norm of `complexToRealFamily v` equals
`‖ιMulti ℂ p v‖ ^ 2`. -/
theorem exteriorPower.norm_ιMulti_complexToRealFamily {p : ℕ} {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
    [FiniteDimensional ℝ E] (v : Fin p → E) :
    ‖exteriorPower.ιMulti ℝ (2 * p) (TauCeti.complexToRealFamily v)‖ =
      ‖exteriorPower.ιMulti ℂ p v‖ ^ 2 := by
  simpa using exteriorPower.norm_ιMulti_comp_complexToRealFamily (LinearIsometry.id : E →ₗᵢ[ℝ] E) v

/-- Under `InnerProductSpace.complexToReal`, the `2p`-dimensional Euclidean Hausdorff measure of
`parallelepiped ℝ (complexToRealFamily v)` equals `ENNReal.ofReal (‖ιMulti ℂ p v‖ ^ 2)`. -/
theorem MeasureTheory.Measure.euclideanHausdorffMeasure_parallelepiped_complexToRealFamily
    {p : ℕ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [FiniteDimensional ℂ E] [MeasurableSpace E] [BorelSpace E] (v : Fin p → E) :
    (μHE[2 * p] : Measure E) (parallelepiped ℝ (TauCeti.complexToRealFamily v)) =
      ENNReal.ofReal (‖exteriorPower.ιMulti ℂ p v‖ ^ 2) := by
  have h := MeasureTheory.Measure.euclideanHausdorffMeasure_parallelepiped_comp_complexToRealFamily
    (LinearIsometry.id : E →ₗᵢ[ℝ] E) v
  simp only [LinearIsometry.coe_id, Function.id_comp] at h
  rw [h, ← exteriorPower.ofReal_norm_ιMulti_sq_complex, Complex.norm_real,
    Real.norm_of_nonneg (sq_nonneg _)]

/-- Under `InnerProductSpace.complexToReal`, `(f.restrictScalars ℝ).normDet = f.normDet ^ 2`. -/
theorem _root_.LinearMap.normDet_restrictScalars {U V : Type*}
    [NormedAddCommGroup U] [InnerProductSpace ℂ U] [FiniteDimensional ℂ U] [FiniteDimensional ℝ U]
    [NormedAddCommGroup V] [InnerProductSpace ℂ V] (f : U →ₗ[ℂ] V) :
    (f.restrictScalars ℝ).normDet = f.normDet ^ 2 := by
  simpa using LinearMap.normDet_comp_realLinearIsometryEquiv
    (LinearIsometryEquiv.refl ℝ U) (LinearIsometry.id : V →ₗᵢ[ℝ] V) f

end LocalComplexToReal

/-- Subset Hausdorff scaling for complex linear maps (stated without any `complexToReal` instance
in the signature): if `V ≤ E` is finite-dimensional over `ℂ`, `f : E →ₗ[ℂ] F`, and `S ⊆ V`, then
`μHE[2 * finrank ℂ V] (f '' S) = ENNReal.ofReal ((f.domRestrict V).normDet ^ 2) * μHE[...] S`. -/
theorem MeasureTheory.Measure.euclideanHausdorffMeasure_image_linearMap_complex_of_subset
    {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [MeasurableSpace E]
    [BorelSpace E] [NormedAddCommGroup F] [InnerProductSpace ℂ F] [MeasurableSpace F]
    [BorelSpace F] (V : Submodule ℂ E) [FiniteDimensional ℂ V] (f : E →ₗ[ℂ] F)
    {S : Set E} (hS : S ⊆ (V : Set E)) :
    (μHE[2 * finrank ℂ V] : Measure F) (f '' S) =
      ENNReal.ofReal ((f.domRestrict V).normDet ^ 2) *
        (μHE[2 * finrank ℂ V] : Measure E) S := by
  let instE : InnerProductSpace ℝ E := InnerProductSpace.complexToReal
  let instF : InnerProductSpace ℝ F := InnerProductSpace.complexToReal
  have instFinV : FiniteDimensional ℝ V := Module.Finite.trans ℂ V
  let eV : ↥(V.restrictScalars ℝ) ≃ₗᵢ[ℝ] ↥V :=
    { toFun := fun x ↦ ⟨x.val, x.property⟩
      invFun := fun x ↦ ⟨x.val, x.property⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl
      norm_map' := fun _ ↦ rfl }
  have hfin : finrank ℝ (V.restrictScalars ℝ) = 2 * finrank ℂ V := by
    rw [eV.toLinearEquiv.finrank_eq]
    exact TauCeti.finrank_real_eq_two_mul_finrank_complex
  have hmem : S ⊆ (V.restrictScalars ℝ : Set E) := hS
  have instFinVr : FiniteDimensional ℝ (V.restrictScalars ℝ) := instFinV
  have hreal := MeasureTheory.Measure.euclideanHausdorffMeasure_image_linearMap_of_subset
    (V.restrictScalars ℝ) (f.restrictScalars ℝ) hmem
  rw [hfin] at hreal
  have hmap : ((f.restrictScalars ℝ).domRestrict (V.restrictScalars ℝ) :
      ↥(V.restrictScalars ℝ) →ₗ[ℝ] F) =
      (LinearIsometry.id : F →ₗᵢ[ℝ] F).toLinearMap ∘ₗ
        (f.domRestrict V).restrictScalars ℝ ∘ₗ eV.symm.symm.toLinearMap := by
    ext x
    rfl
  have hdet : ((f.restrictScalars ℝ).domRestrict (V.restrictScalars ℝ)).normDet =
      (f.domRestrict V).normDet ^ 2 := by
    rw [hmap]
    exact LinearMap.normDet_comp_realLinearIsometryEquiv eV.symm (LinearIsometry.id : F →ₗᵢ[ℝ] F)
      (f.domRestrict V)
  simpa [hdet] using hreal

end ComplexToRealGram

section Witnesses

/-- Non-degenerate separation witness in `ℂ`: scaling by `1/2` scales the real area determinant
of the canonical complex line by `(1/2)^2 = 1/4`. -/
theorem complex_real_normDet_witness :
    let e := TauCeti.complexEuclideanRealLinearIsometryEquiv 1
    let f : EuclideanSpace ℂ (Fin 1) →ₗ[ℂ] EuclideanSpace ℂ (Fin 1) :=
      ((2 : ℂ)⁻¹) • LinearMap.id
    (e.toLinearMap ∘ₗ f.restrictScalars ℝ ∘ₗ e.symm.toLinearMap).normDet = 1 / 4 := by
  dsimp only
  rw [show (TauCeti.complexEuclideanRealLinearIsometryEquiv 1).toLinearMap =
      (TauCeti.complexEuclideanRealLinearIsometryEquiv 1).toLinearIsometry.toLinearMap from rfl,
    LinearMap.normDet_comp_realLinearIsometryEquiv]
  have hf : (((2 : ℂ)⁻¹) • (LinearMap.id : EuclideanSpace ℂ (Fin 1) →ₗ[ℂ] _)).normDet = 1 / 2 := by
    rw [LinearMap.normDet_smul, LinearMap.normDet_id, finrank_euclideanSpace_fin, pow_one, mul_one]
    norm_num
  rw [hf]
  norm_num

/-- Non-isometric complex dilation witness: on `EuclideanSpace ℂ (Fin 1)`, mapping `1 ↦ 2` scales
2-dimensional area of its realified parallelepiped in `EuclideanSpace ℝ (Fin 2)` to `4`. -/
theorem complex_real_parallelepiped_witness :
    let e := TauCeti.complexEuclideanRealLinearIsometryEquiv 1
    let v : Fin 1 → EuclideanSpace ℂ (Fin 1) := ![WithLp.toLp 2 ![2]]
    (μHE[2] : Measure (EuclideanSpace ℝ (Fin 2)))
      (parallelepiped ℝ (e.toLinearIsometry ∘ TauCeti.complexToRealFamily v)) =
        ENNReal.ofReal 4 := by
  dsimp only
  have h := MeasureTheory.Measure.euclideanHausdorffMeasure_parallelepiped_comp_complexToRealFamily
    (TauCeti.complexEuclideanRealLinearIsometryEquiv 1).toLinearIsometry
    (![WithLp.toLp 2 ![2]] : Fin 1 → EuclideanSpace ℂ (Fin 1))
  refine h.trans ?_
  have hgram : (Matrix.gram ℂ (![WithLp.toLp 2 ![2]] :
      Fin 1 → EuclideanSpace ℂ (Fin 1))).det = 4 := by
    rw [Matrix.det_unique, Matrix.gram_apply]
    change ⟪WithLp.toLp 2 ![2], WithLp.toLp 2 ![2]⟫_ℂ = 4
    have hnorm : ‖(WithLp.toLp 2 (![2] : Fin 1 → ℂ))‖ = 2 := by
      rw [PiLp.norm_eq_of_L2]
      norm_num
      rw [Real.sqrt_eq_iff_eq_sq (by norm_num) (by norm_num)]
      norm_num
    rw [inner_self_eq_norm_sq_to_K, hnorm]
    norm_num
  rw [hgram]
  simp

end Witnesses
