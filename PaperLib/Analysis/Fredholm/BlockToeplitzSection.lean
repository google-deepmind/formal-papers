/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.Fredholm.BlockToeplitzIndex
public import TauCeti.Analysis.InnerProductSpace.HilbertBasis.FiniteSection.Reflection

import TauCeti.Analysis.Fourier.Hardy.Coburn
import TauCeti.Analysis.Fourier.Hardy.FiniteSection
import TauCeti.Analysis.InnerProductSpace.Compression
import TauCeti.Analysis.InnerProductSpace.HilbertBasis.FiniteSection.Compact
import TauCeti.Analysis.InnerProductSpace.Orthonormal.Family

/-!
# Reflected Symbols, Conjugation Duality, and Block Toeplitz Finite Sections

This module develops reflected and transposed symbols, conjugation-transpose duality, finite
projections and reflections, and the exact Widom--Silbermann finite-section product identity for
continuous-symbol block Toeplitz operators on
`PaperLib.BlockToeplitz.VecHardySpace (EuclideanSpace ℂ (Fin n))`:

1. **Reflected and transposed symbols** (`PaperLib.BlockToeplitz.reflectedSymbol`,
   `PaperLib.BlockToeplitz.transposeSymbol`):
   winding and Fredholm index identities under reflection `t ↦ -t` and matrix transpose,
   conjugation-transpose symmetry `vecHardyConj` equating `finrank ℂ (ker T_A†)` with
   `finrank ℂ (ker T_{\widetilde{A}^T})`, scalar Coburn exactness (`n = 1`), and the general
   block lower bound `|(det A).wind| ≤ dim ker T_A + dim ker T_{\widetilde{A}}`.
2. **Block finite projections, reflections, and finite sections**
   (`PaperLib.BlockToeplitz.blockFiniteInclusion`, `PaperLib.BlockToeplitz.blockCoordinateCutoff`,
   `PaperLib.BlockToeplitz.blockFiniteProjection`, `PaperLib.BlockToeplitz.blockFiniteReflection`,
   `PaperLib.BlockToeplitz.blockFiniteSection`):
   coordinatewise extension of `TauCeti.hardyBasis` projections and reflections to
   `VecHardySpace (EuclideanSpace ℂ (Fin n))`, matrix-element correspondence with Fourier
   coefficients `h_{c - r}`, strong convergence `P_m → 1`, weak nullity `W_m → 0`,
   compact-reflection norm decay, and the reflection identity
   `W_m T_A W_m = P_m T_{\widetilde{A}} P_m`.
3. **Exact Widom--Silbermann finite-section product formula**
   (`PaperLib.BlockToeplitz.widom_silbermann_blockFiniteProjection`):
   `P_m T_{AB} P_m - P_m T_A P_m T_B P_m =`
   `  P_m (T_{AB} - T_A T_B) P_m + W_m (T_{\tilde{A}\tilde{B}} - T_{\tilde{A}} T_{\tilde{B}}) W_m`.

## Main declarations

* `PaperLib.BlockToeplitz.reflectedSymbol`, `PaperLib.BlockToeplitz.transposeSymbol`,
  `PaperLib.BlockToeplitz.circleWindingNumber_det_reflectedSymbol`,
  `PaperLib.BlockToeplitz.index_continuousBlockToeplitz_reflectedSymbol`.
* `PaperLib.BlockToeplitz.vecHardyConj`,
  `PaperLib.BlockToeplitz.finrank_ker_adjoint_continuousBlockToeplitz`,
  `PaperLib.BlockToeplitz.coburn_alternative_finOne`,
  `PaperLib.BlockToeplitz.natAbs_winding_le_finrank_ker_add_reflected`.
* `PaperLib.BlockToeplitz.blockFiniteInclusion`, `PaperLib.BlockToeplitz.blockCoordinateCutoff`,
  `PaperLib.BlockToeplitz.blockFiniteProjection`, `PaperLib.BlockToeplitz.blockFiniteReflection`,
  `PaperLib.BlockToeplitz.blockFiniteSection`,
  `PaperLib.BlockToeplitz.widom_silbermann_blockFiniteProjection`.

## References

* K. Monkman, J. Sirker, *Hidden zero modes and topology of multiband non-Hermitian systems*,
  arXiv:2405.09728 (2024) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Filter MeasureTheory Module Set TauCeti
open _root_ (Matrix)
open scoped BigOperators ENNReal InnerProductSpace Matrix Topology

namespace PaperLib.BlockToeplitz

section ReflectedAndTranspose

/-- The reflected continuous matrix symbol `Ã(t) = A(-t)` on `UnitAddCircle`. -/
@[expose] def reflectedSymbol {n : ℕ} (A : C(UnitAddCircle, Matrix (Fin n) (Fin n) ℂ)) :
    C(UnitAddCircle, Matrix (Fin n) (Fin n) ℂ) where
  toFun t := A (-t)
  continuous_toFun := A.continuous.comp continuous_neg

theorem reflectedSymbol_def {n : ℕ} (A : C(UnitAddCircle, Matrix (Fin n) (Fin n) ℂ)) :
    reflectedSymbol A = ⟨fun t ↦ A (-t), A.continuous.comp continuous_neg⟩ := rfl

@[simp, grind =]
theorem reflectedSymbol_apply {n : ℕ} (A : C(UnitAddCircle, Matrix (Fin n) (Fin n) ℂ))
    (t : UnitAddCircle) : reflectedSymbol A t = A (-t) := rfl

@[simp]
theorem reflectedSymbol_reflectedSymbol {n : ℕ}
    (A : C(UnitAddCircle, Matrix (Fin n) (Fin n) ℂ)) :
    reflectedSymbol (reflectedSymbol A) = A := by
  ext t i j; simp

@[simp]
theorem reflectedSymbol_one {n : ℕ} :
    reflectedSymbol (1 : C(UnitAddCircle, Matrix (Fin n) (Fin n) ℂ)) = 1 := by
  ext t i j; simp

@[simp]
theorem reflectedSymbol_mul {n : ℕ} (A B : C(UnitAddCircle, Matrix (Fin n) (Fin n) ℂ)) :
    reflectedSymbol (A * B) = reflectedSymbol A * reflectedSymbol B := by
  ext t i j; simp

@[simp]
theorem reflectedSymbol_star {n : ℕ} (A : C(UnitAddCircle, Matrix (Fin n) (Fin n) ℂ)) :
    reflectedSymbol (star A) = star (reflectedSymbol A) := by
  ext t i j; simp

theorem continuousMatrixEntry_reflectedSymbol {n : ℕ}
    (A : C(UnitAddCircle, Matrix (Fin n) (Fin n) ℂ)) (i j : Fin n) :
    continuousMatrixEntry (reflectedSymbol A) i j =
      (continuousMatrixEntry A i j).comp ⟨Neg.neg, continuous_neg⟩ := by
  ext t; rfl

theorem detContinuousMap_reflectedSymbol {n : ℕ}
    (A : C(UnitAddCircle, Matrix (Fin n) (Fin n) ℂ)) :
    detContinuousMap (reflectedSymbol A) =
      (detContinuousMap A).comp ⟨Neg.neg, continuous_neg⟩ := by
  ext t; simp

private lemma continuousMatrixLpSymbol_reflectedSymbol {n : ℕ}
    (A : C(UnitAddCircle, Matrix (Fin n) (Fin n) ℂ)) (i j : Fin n) :
    continuousMatrixLpSymbol (reflectedSymbol A) i j =
      Lp.compMeasurePreserving (fun t ↦ -t) (Measure.measurePreserving_neg _)
        (continuousMatrixLpSymbol A i j) := by
  rw [continuousMatrixLpSymbol_def, Matrix.of_apply, continuousMatrixLpSymbol_def,
    Matrix.of_apply]
  apply Lp.ext
  let μ := AddCircle.haarAddCircle (T := 1)
  filter_upwards [ContinuousMap.coeFn_toLp (p := ∞) (𝕜 := ℂ) μ
      (continuousMatrixEntry (reflectedSymbol A) i j),
    Lp.coeFn_compMeasurePreserving (ContinuousMap.toLp (E := ℂ) ∞ μ ℂ
      (continuousMatrixEntry A i j)) (Measure.measurePreserving_neg μ),
    (Measure.measurePreserving_neg μ).quasiMeasurePreserving.ae
      (ContinuousMap.coeFn_toLp (p := ∞) (𝕜 := ℂ) μ (continuousMatrixEntry A i j))]
    with t h1 h2 h3
  rw [h1, h2]; exact h3.symm

/-- The pointwise transpose of a continuous matrix symbol on `UnitAddCircle`. -/
@[expose] def transposeSymbol {n : ℕ} (A : C(UnitAddCircle, Matrix (Fin n) (Fin n) ℂ)) :
    C(UnitAddCircle, Matrix (Fin n) (Fin n) ℂ) where
  toFun t := (A t)ᵀ
  continuous_toFun := continuous_pi fun i ↦ continuous_pi fun j ↦
    (continuousMatrixEntry A j i).continuous

theorem transposeSymbol_def {n : ℕ} (A : C(UnitAddCircle, Matrix (Fin n) (Fin n) ℂ)) :
    transposeSymbol A = ⟨fun t ↦ (A t)ᵀ, continuous_pi fun i ↦ continuous_pi fun j ↦
      (continuousMatrixEntry A j i).continuous⟩ := rfl

@[simp, grind =]
theorem transposeSymbol_apply {n : ℕ} (A : C(UnitAddCircle, Matrix (Fin n) (Fin n) ℂ))
    (t : UnitAddCircle) : transposeSymbol A t = (A t)ᵀ := rfl

@[simp]
theorem transposeSymbol_transposeSymbol {n : ℕ}
    (A : C(UnitAddCircle, Matrix (Fin n) (Fin n) ℂ)) :
    transposeSymbol (transposeSymbol A) = A := by ext t i j; simp

@[simp]
theorem detContinuousMap_transposeSymbol {n : ℕ}
    (A : C(UnitAddCircle, Matrix (Fin n) (Fin n) ℂ)) :
    detContinuousMap (transposeSymbol A) = detContinuousMap A := by
  ext t; simp [Matrix.det_transpose]

/-- Reflecting the argument on `UnitAddCircle` negates the winding number of `det A`. -/
theorem circleWindingNumber_det_reflectedSymbol {n : ℕ}
    {A : C(UnitAddCircle, Matrix (Fin n) (Fin n) ℂ)}
    (hA : ∀ t : UnitAddCircle, (A t).det ≠ 0) :
    circleWindingNumber (detContinuousMap (reflectedSymbol A)) =
      -circleWindingNumber (detContinuousMap A) := by
  obtain ⟨L, hL⟩ := exists_continuousMap_exp_eq_of_forall_ne_zero (a := detContinuousMap A) hA
  have hA' : ∀ t : UnitAddCircle, detContinuousMap (reflectedSymbol A) t ≠ 0 :=
    fun t ↦ hA (-t)
  rw [circleWindingNumber_eq_iff hA', hasContinuousLogOn_iff]
  refine ⟨fun t ↦ L (-t), (L.continuous.comp continuous_neg).continuousOn, fun t _ ↦ ?_⟩
  have ht := hL (-t)
  have heq : detContinuousMap (reflectedSymbol A) t = detContinuousMap A (-t) := rfl
  have hf_eq : AddCircle.fourier (T := 1) (-circleWindingNumber (detContinuousMap A)) t =
      AddCircle.fourier (T := 1) (circleWindingNumber (detContinuousMap A)) (-t) := by
    rw [AddCircle.fourier_apply, AddCircle.fourier_apply, neg_smul, ← smul_neg]
  change Complex.exp (L (-t)) =
    detContinuousMap (reflectedSymbol A) t /
      AddCircle.fourier (T := 1) (-circleWindingNumber (detContinuousMap A)) t
  rw [heq, ht, hf_eq, mul_div_cancel_left₀ _ (fourier_apply_ne_zero _ _)]

/-- Reflecting the continuous matrix symbol negates the Fredholm index of its block Toeplitz
operator. -/
theorem index_continuousBlockToeplitz_reflectedSymbol {n : ℕ}
    {A : C(UnitAddCircle, Matrix (Fin n) (Fin n) ℂ)}
    (hA : ∀ t : UnitAddCircle, (A t).det ≠ 0) :
    (continuousBlockToeplitz (reflectedSymbol A)).index =
      -(continuousBlockToeplitz A).index := by
  rw [index_continuousBlockToeplitz (fun t ↦ hA (-t)), index_continuousBlockToeplitz hA,
    circleWindingNumber_det_reflectedSymbol hA, neg_neg]

/-- Transposing the continuous matrix symbol preserves the Fredholm index of its block Toeplitz
operator. -/
theorem index_continuousBlockToeplitz_transposeSymbol {n : ℕ}
    {A : C(UnitAddCircle, Matrix (Fin n) (Fin n) ℂ)}
    (hA : ∀ t : UnitAddCircle, (A t).det ≠ 0) :
    (continuousBlockToeplitz (transposeSymbol A)).index =
      (continuousBlockToeplitz A).index := by
  have hAt : ∀ t : UnitAddCircle, (transposeSymbol A t).det ≠ 0 := fun t ↦ by
    simpa [Matrix.det_transpose] using hA t
  rw [index_continuousBlockToeplitz hAt, index_continuousBlockToeplitz hA,
    detContinuousMap_transposeSymbol]

end ReflectedAndTranspose

section ConjugationDuality

private def hardyConjLp : lp (fun _ : ℕ ↦ ℂ) 2 ≃ₗᵢ⋆[ℂ] lp (fun _ : ℕ ↦ ℂ) 2 where
  toFun x := ⟨fun k ↦ star (x k), x.memℓp.mono' fun k ↦ (norm_star (x k)).le⟩
  invFun x := ⟨fun k ↦ star (x k), x.memℓp.mono' fun k ↦ (norm_star (x k)).le⟩
  map_add' x y := lp.ext <| funext fun k ↦ star_add (x k) (y k)
  map_smul' c x := lp.ext <| funext fun k ↦ by
    change starRingEnd ℂ (c * x k) = starRingEnd ℂ c * starRingEnd ℂ (x k); rw [map_mul]
  left_inv x := lp.ext <| funext fun k ↦ star_star (x k)
  right_inv x := lp.ext <| funext fun k ↦ star_star (x k)
  norm_map' x := by
    have hp : (0 : ℝ) < (2 : ℝ≥0∞).toReal := by norm_num
    have h2eq : (2 : ℝ≥0∞).toReal = (2 : ℝ) := by norm_num
    let y : lp (fun _ : ℕ ↦ ℂ) 2 := ⟨fun k ↦ star (x k), x.memℓp.mono' fun _ ↦ (norm_star _).le⟩
    have h1 := lp.norm_rpow_eq_tsum hp y
    have h2 := lp.norm_rpow_eq_tsum hp x
    simp only [h2eq, Real.rpow_two] at h1 h2
    have h1' : ‖y‖ ^ 2 = ∑' k : ℕ, ‖x k‖ ^ 2 := h1.trans (tsum_congr fun k ↦ by
      change ‖star (x k)‖ ^ 2 = ‖x k‖ ^ 2; rw [norm_star])
    exact (pow_left_inj₀ (norm_nonneg y) (norm_nonneg x) two_ne_zero).mp (h1'.trans h2.symm)

private def hardyConj : HardySpace ≃ₗᵢ⋆[ℂ] HardySpace where
  toFun f := hardyBasis.repr.symm (hardyConjLp (hardyBasis.repr f))
  invFun f := hardyBasis.repr.symm (hardyConjLp.symm (hardyBasis.repr f))
  map_add' f g := by simp [map_add]
  map_smul' c f := by simp [map_smulₛₗ]
  left_inv f := by simp
  right_inv f := by simp
  norm_map' f := by simp

@[simp]
private lemma hardyBasis_repr_hardyConj (f : HardySpace) (k : ℕ) :
    hardyBasis.repr (hardyConj f) k = star (hardyBasis.repr f k) := by
  change (hardyBasis.repr (hardyBasis.repr.symm (hardyConjLp (hardyBasis.repr f)))) k = _
  rw [hardyBasis.repr.apply_symm_apply]; rfl

private lemma hardyConj_hardyConj (f : HardySpace) : hardyConj (hardyConj f) = f := by
  apply hardyBasis.repr.injective; apply lp.ext; funext k
  rw [hardyBasis_repr_hardyConj, hardyBasis_repr_hardyConj, star_star]

private lemma hardyConj_hardyBasis (k : ℕ) : hardyConj (hardyBasis k) = hardyBasis k := by
  apply hardyBasis.repr.injective; apply lp.ext; funext i
  rw [hardyBasis_repr_hardyConj, hardyBasis.repr_self, lp.single_apply]
  by_cases hik : k = i <;> simp [hik]

private lemma hardyConj_inner (f g : HardySpace) :
    ⟪hardyConj f, hardyConj g⟫_ℂ = star ⟪f, g⟫_ℂ := by
  rw [← hardyBasis.tsum_inner_mul_inner (hardyConj f) (hardyConj g),
    ← hardyBasis.tsum_inner_mul_inner f g]
  have hterm (k : ℕ) :
      ⟪hardyConj f, hardyBasis k⟫_ℂ * ⟪hardyBasis k, hardyConj g⟫_ℂ =
        star (⟪f, hardyBasis k⟫_ℂ * ⟪hardyBasis k, g⟫_ℂ) := by
    have h1 : ⟪hardyBasis k, hardyConj f⟫_ℂ = star ⟪hardyBasis k, f⟫_ℂ := by
      rw [← hardyBasis.repr_apply_apply, ← hardyBasis.repr_apply_apply, hardyBasis_repr_hardyConj]
    have h2 : ⟪hardyBasis k, hardyConj g⟫_ℂ = star ⟪hardyBasis k, g⟫_ℂ := by
      rw [← hardyBasis.repr_apply_apply, ← hardyBasis.repr_apply_apply, hardyBasis_repr_hardyConj]
    rw [← inner_conj_symm (hardyConj f) (hardyBasis k), h1, h2,
      ← inner_conj_symm f (hardyBasis k)]
    simp only [RCLike.star_def, map_mul, starRingEnd_self_apply]
  simp_rw [hterm]
  have hs : HasSum (fun k : ℕ ↦ star (⟪f, hardyBasis k⟫_ℂ * ⟪hardyBasis k, g⟫_ℂ))
      (star (∑' k : ℕ, ⟪f, hardyBasis k⟫_ℂ * ⟪hardyBasis k, g⟫_ℂ)) := by
    have ht := Complex.continuous_conj.continuousAt.tendsto.comp
      (hardyBasis.hasSum_inner_mul_inner f g)
    rw [← hardyBasis.tsum_inner_mul_inner f g] at ht
    exact ht.congr fun s ↦ by
      change starRingEnd ℂ (∑ i ∈ s, ⟪f, hardyBasis i⟫_ℂ * ⟪hardyBasis i, g⟫_ℂ) = _
      rw [map_sum]; rfl
  exact hs.tsum_eq

private lemma lp_eval_add {n : ℕ} (u v : lp (fun _ : Fin n ↦ HardySpace) 2) (c : Fin n) :
    (u + v) c = u c + v c := by
  rw [← lp.evalCLM_apply (𝕜 := ℂ) (E := fun _ : Fin n ↦ HardySpace) (p := 2) c, map_add]; rfl

private lemma lp_eval_smul {n : ℕ} (z : ℂ) (u : lp (fun _ : Fin n ↦ HardySpace) 2) (c : Fin n) :
    (z • u) c = z • u c := by
  rw [← lp.evalCLM_apply (𝕜 := ℂ) (E := fun _ : Fin n ↦ HardySpace) (p := 2) c, map_smul]; rfl

private lemma vecHardyFinEquiv_symm_mk_apply {n : ℕ} (g : Fin n → HardySpace) (c : Fin n) :
    vecHardyFinEquiv n ((vecHardyFinEquiv n).symm ⟨g, Memℓp.all _⟩) c = g c :=
  congrArg (fun x : lp (fun _ : Fin n ↦ HardySpace) 2 ↦ x c)
    ((vecHardyFinEquiv n).apply_symm_apply ⟨g, Memℓp.all _⟩)

private lemma vecHardyConj_norm_map {n : ℕ} (f : VecHardySpace (EuclideanSpace ℂ (Fin n))) :
    ‖(vecHardyFinEquiv n).symm ⟨fun c ↦ hardyBasis.repr.symm ⟨fun k ↦
        star (hardyBasis.repr (vecHardyFinEquiv n f c) k),
        (hardyBasis.repr (vecHardyFinEquiv n f c)).memℓp.mono' fun _ ↦ (norm_star _).le⟩,
      Memℓp.all _⟩‖ = ‖f‖ := by
  have hp : (0 : ℝ) < (2 : ℝ≥0∞).toReal := by norm_num
  have h2eq : (2 : ℝ≥0∞).toReal = (2 : ℝ) := by norm_num
  have h1 := lp.norm_rpow_eq_tsum hp (⟨fun c ↦ hardyConj (vecHardyFinEquiv n f c),
    Memℓp.all _⟩ : lp (fun _ : Fin n ↦ HardySpace) 2)
  have h2 := lp.norm_rpow_eq_tsum hp (vecHardyFinEquiv n f)
  simp only [tsum_fintype, h2eq, Real.rpow_two, lp.coe_mk, hardyConj.norm_map,
    (vecHardyFinEquiv n).norm_map] at h1 h2
  have hconj (x : HardySpace) : hardyBasis.repr.symm ⟨fun k ↦ star (hardyBasis.repr x k),
      (hardyBasis.repr x).memℓp.mono' fun _ ↦ (norm_star _).le⟩ = hardyConj x := rfl
  simp_rw [hconj, (vecHardyFinEquiv n).symm.norm_map]
  exact (pow_left_inj₀ (norm_nonneg _) (norm_nonneg f) two_ne_zero).mp (h1.trans h2.symm)

/-- Entrywise Fourier-coefficient conjugation on `VecHardySpace (EuclideanSpace ℂ (Fin n))`,
an antilinear isometric involution fixing all standard Hardy--Euclidean basis vectors. -/
@[expose] def vecHardyConj (n : ℕ) :
    VecHardySpace (EuclideanSpace ℂ (Fin n)) ≃ₗᵢ⋆[ℂ]
      VecHardySpace (EuclideanSpace ℂ (Fin n)) where
  toFun f := (vecHardyFinEquiv n).symm ⟨fun c ↦ hardyBasis.repr.symm ⟨fun k ↦
      star (hardyBasis.repr (vecHardyFinEquiv n f c) k),
      (hardyBasis.repr (vecHardyFinEquiv n f c)).memℓp.mono' fun _ ↦ (norm_star _).le⟩,
    Memℓp.all _⟩
  invFun f := (vecHardyFinEquiv n).symm ⟨fun c ↦ hardyBasis.repr.symm ⟨fun k ↦
      star (hardyBasis.repr (vecHardyFinEquiv n f c) k),
      (hardyBasis.repr (vecHardyFinEquiv n f c)).memℓp.mono' fun _ ↦ (norm_star _).le⟩,
    Memℓp.all _⟩
  map_add' f g := (vecHardyFinEquiv n).injective <| lp.ext <| funext fun c ↦ by
    rw [vecHardyFinEquiv_symm_mk_apply, map_add (vecHardyFinEquiv n), lp_eval_add,
      map_add (vecHardyFinEquiv n), lp_eval_add, vecHardyFinEquiv_symm_mk_apply,
      vecHardyFinEquiv_symm_mk_apply]; exact map_add hardyConj _ _
  map_smul' z f := (vecHardyFinEquiv n).injective <| lp.ext <| funext fun c ↦ by
    rw [vecHardyFinEquiv_symm_mk_apply, map_smul (vecHardyFinEquiv n), lp_eval_smul,
      map_smul (vecHardyFinEquiv n), lp_eval_smul, vecHardyFinEquiv_symm_mk_apply]
    exact hardyConj.map_smulₛₗ z _
  left_inv f := (vecHardyFinEquiv n).injective <| lp.ext <| funext fun c ↦ by
    dsimp only; rw [vecHardyFinEquiv_symm_mk_apply, vecHardyFinEquiv_symm_mk_apply]
    exact hardyConj_hardyConj _
  right_inv f := (vecHardyFinEquiv n).injective <| lp.ext <| funext fun c ↦ by
    dsimp only; rw [vecHardyFinEquiv_symm_mk_apply, vecHardyFinEquiv_symm_mk_apply]
    exact hardyConj_hardyConj _
  norm_map' f := by exact vecHardyConj_norm_map f

@[simp]
theorem vecHardyConj_symm_apply {n : ℕ} (f : VecHardySpace (EuclideanSpace ℂ (Fin n))) :
    (vecHardyConj n).symm f = vecHardyConj n f := by
  unfold vecHardyConj; rfl

@[simp]
theorem hardyBasis_repr_vecHardyFinEquiv_vecHardyConj {n : ℕ}
    (f : VecHardySpace (EuclideanSpace ℂ (Fin n))) (c : Fin n) (k : ℕ) :
    hardyBasis.repr (vecHardyFinEquiv n (vecHardyConj n f) c) k =
      star (hardyBasis.repr (vecHardyFinEquiv n f c) k) := by
  unfold vecHardyConj; simp

private lemma vecHardyFinEquiv_vecHardyConj {n : ℕ}
    (f : VecHardySpace (EuclideanSpace ℂ (Fin n))) (c : Fin n) :
    vecHardyFinEquiv n (vecHardyConj n f) c = hardyConj (vecHardyFinEquiv n f c) := by
  apply hardyBasis.repr.injective; apply lp.ext; funext k
  rw [hardyBasis_repr_vecHardyFinEquiv_vecHardyConj, hardyBasis_repr_hardyConj]

theorem vecHardyConj_inner {n : ℕ} (f g : VecHardySpace (EuclideanSpace ℂ (Fin n))) :
    ⟪vecHardyConj n f, vecHardyConj n g⟫_ℂ = star ⟪f, g⟫_ℂ := by
  rw [← (vecHardyFinEquiv n).inner_map_map, ← (vecHardyFinEquiv n).inner_map_map f g,
    lp.inner_eq_tsum, lp.inner_eq_tsum, tsum_fintype, tsum_fintype, RCLike.star_def, map_sum]
  refine Finset.sum_congr rfl fun c _ ↦ ?_
  rw [← RCLike.star_def, vecHardyFinEquiv_vecHardyConj, vecHardyFinEquiv_vecHardyConj,
    hardyConj_inner]

private lemma fourierCoeff_continuousMatrixEntry_reflected {n : ℕ}
    (A : C(UnitAddCircle, Matrix (Fin n) (Fin n) ℂ)) (a b : Fin n) (k : ℤ) :
    AddCircle.fourierCoeff (continuousMatrixEntry (reflectedSymbol A) a b : UnitAddCircle → ℂ) k =
      AddCircle.fourierCoeff (continuousMatrixEntry A a b : UnitAddCircle → ℂ) (-k) :=
  TauCeti.fourierCoeff_comp_neg (fun t ↦ A t a b) k

private lemma vecHardyBasisVec_inner {n : ℕ} (i j : ℕ) (a b : Fin n) :
    ⟪(vecHardyFinEquiv n).symm (lp.single 2 a (hardyBasis i)),
        (vecHardyFinEquiv n).symm (lp.single 2 b (hardyBasis j))⟫_ℂ =
      if i = j ∧ a = b then 1 else 0 := by
  rw [(vecHardyFinEquiv n).symm.inner_map_map, lp.inner_eq_tsum, tsum_fintype]
  by_cases hab : a = b
  · subst hab
    rw [Finset.sum_eq_single a]
    · simp [lp.single_apply, orthonormal_iff_ite.mp hardyBasis.orthonormal]
    · intro k _ hka; simp [lp.single_apply, hka]
    · intro hm; exact absurd (Finset.mem_univ _) hm
  · have hsum :
        ∑ c : Fin n, ⟪(lp.single 2 a (hardyBasis i) : Fin n → HardySpace) c,
          (lp.single 2 b (hardyBasis j) : Fin n → HardySpace) c⟫_ℂ = 0 :=
      Finset.sum_eq_zero fun c _ ↦ by
        by_cases hca : c = a
        · subst hca; simp [lp.single_apply, Ne.symm hab]
        · simp [lp.single_apply, hca]
    simpa [hab] using hsum

private lemma continuousToeplitz_hardyConj_comm {a : C(UnitAddCircle, ℂ)} (f : HardySpace) :
    hardyConj (continuousToeplitz (star a) (hardyConj f)) =
      continuousToeplitz ⟨fun t ↦ a (-t), a.continuous.comp continuous_neg⟩ f := by
  let aTil : C(UnitAddCircle, ℂ) := ⟨fun t ↦ a (-t), a.continuous.comp continuous_neg⟩
  apply hardyBasis.repr.injective; apply lp.ext; funext i
  simp_rw [hardyBasis.repr_apply_apply]
  have h1 : ⟪hardyBasis i, hardyConj (continuousToeplitz (star a) (hardyConj f))⟫_ℂ =
      star ⟪hardyBasis i, continuousToeplitz (star a) (hardyConj f)⟫_ℂ := by
    simpa only [hardyConj_hardyBasis] using
      hardyConj_inner (hardyBasis i) (continuousToeplitz (star a) (hardyConj f))
  rw [h1, ← adjoint_continuousToeplitz a, ContinuousLinearMap.adjoint_inner_right,
    RCLike.star_def, inner_conj_symm]
  have hfun (g : HardySpace) : ⟪hardyConj g, continuousToeplitz a (hardyBasis i)⟫_ℂ =
      ⟪hardyBasis i, continuousToeplitz aTil g⟫_ℂ := by
    have hg := hardyBasis.hasSum_repr g
    have hc1 : Continuous fun x : HardySpace ↦
        ⟪hardyConj x, continuousToeplitz a (hardyBasis i)⟫_ℂ :=
      hardyConj.continuous.inner continuous_const
    have hc2 : Continuous fun x : HardySpace ↦ ⟪hardyBasis i, continuousToeplitz aTil x⟫_ℂ :=
      continuous_const.inner (continuousToeplitz aTil).continuous
    have hs1 : Tendsto (fun s : Finset ℕ ↦ ∑ j ∈ s, hardyBasis.repr g j *
        ⟪hardyConj (hardyBasis j), continuousToeplitz a (hardyBasis i)⟫_ℂ)
        atTop (𝓝 ⟪hardyConj g, continuousToeplitz a (hardyBasis i)⟫_ℂ) :=
      (hc1.continuousAt.tendsto.comp hg).congr fun s ↦ by
        simp [map_sum, map_smulₛₗ, sum_inner, inner_smul_left]
    have hs2 : Tendsto (fun s : Finset ℕ ↦ ∑ j ∈ s, hardyBasis.repr g j *
        ⟪hardyBasis i, continuousToeplitz aTil (hardyBasis j)⟫_ℂ)
        atTop (𝓝 ⟪hardyBasis i, continuousToeplitz aTil g⟫_ℂ) :=
      (hc2.continuousAt.tendsto.comp hg).congr fun s ↦ by
        simp [map_sum, map_smul, inner_sum, inner_smul_right]
    refine tendsto_nhds_unique hs1 (hs2.congr fun s ↦ Finset.sum_congr rfl fun j _ ↦ ?_)
    have hcoeff : ⟪hardyConj (hardyBasis j), continuousToeplitz a (hardyBasis i)⟫_ℂ =
        ⟪hardyBasis i, continuousToeplitz aTil (hardyBasis j)⟫_ℂ := by
      rw [hardyConj_hardyBasis, continuousToeplitz_apply, continuousToeplitz_apply,
        inner_hardyBasis_toeplitz_hardyBasis, inner_hardyBasis_toeplitz_hardyBasis,
        congrFun (AddCircle.fourierCoeff_congr_ae
          (ContinuousMap.coeFn_toLp (p := ∞) (𝕜 := ℂ) _ a)) _,
        congrFun (AddCircle.fourierCoeff_congr_ae
          (ContinuousMap.coeFn_toLp (p := ∞) (𝕜 := ℂ) _ aTil)) _,
        show (aTil : UnitAddCircle → ℂ) = fun t ↦ a (-t) from rfl]
      simpa [sub_eq_add_neg, neg_add, add_comm] using
        (TauCeti.fourierCoeff_comp_neg (a : UnitAddCircle → ℂ) ((i : ℤ) - j)).symm
    rw [hcoeff]
  exact hfun f

/-- Conjugation-transpose duality: `vecHardyConj` intertwines `(continuousBlockToeplitz A).adjoint`
with `continuousBlockToeplitz (reflectedSymbol (transposeSymbol A))`. -/
theorem vecHardyConj_adjoint_vecHardyConj {n : ℕ}
    (A : C(UnitAddCircle, Matrix (Fin n) (Fin n) ℂ))
    (f : VecHardySpace (EuclideanSpace ℂ (Fin n))) :
    vecHardyConj n ((continuousBlockToeplitz A).adjoint (vecHardyConj n f)) =
      continuousBlockToeplitz (reflectedSymbol (transposeSymbol A)) f := by
  apply (vecHardyFinEquiv n).injective; apply lp.ext; funext i
  rw [adjoint_continuousBlockToeplitz, vecHardyFinEquiv_vecHardyConj,
    vecHardyFinEquiv_continuousBlockToeplitz_apply, vecHardyFinEquiv_continuousBlockToeplitz_apply,
    map_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [vecHardyFinEquiv_vecHardyConj]
  have hrentry : continuousMatrixEntry (reflectedSymbol (transposeSymbol A)) i j =
      ⟨fun t ↦ continuousMatrixEntry A j i (-t),
        (continuousMatrixEntry A j i).continuous.comp continuous_neg⟩ := by ext t; rfl
  rw [continuousMatrixEntry_star A i j, hrentry]
  exact continuousToeplitz_hardyConj_comm (vecHardyFinEquiv n f j)

/-- Exact equality of kernel dimensions between `T_A†` and `T_{\widetilde{A}^T}` via the
antilinear conjugation isometry `vecHardyConj`. -/
theorem finrank_ker_adjoint_continuousBlockToeplitz {n : ℕ}
    (A : C(UnitAddCircle, Matrix (Fin n) (Fin n) ℂ)) :
    Module.finrank ℂ (LinearMap.ker ((continuousBlockToeplitz A).adjoint :
        VecHardySpace (EuclideanSpace ℂ (Fin n)) →ₗ[ℂ]
          VecHardySpace (EuclideanSpace ℂ (Fin n)))) =
      Module.finrank ℂ (LinearMap.ker (continuousBlockToeplitz
        (reflectedSymbol (transposeSymbol A)) :
        VecHardySpace (EuclideanSpace ℂ (Fin n)) →ₗ[ℂ]
          VecHardySpace (EuclideanSpace ℂ (Fin n)))) := by
  let K₁ := LinearMap.ker ((continuousBlockToeplitz A).adjoint :
    VecHardySpace (EuclideanSpace ℂ (Fin n)) →ₗ[ℂ] VecHardySpace (EuclideanSpace ℂ (Fin n)))
  let K₂ := LinearMap.ker (continuousBlockToeplitz (reflectedSymbol (transposeSymbol A)) :
    VecHardySpace (EuclideanSpace ℂ (Fin n)) →ₗ[ℂ] VecHardySpace (EuclideanSpace ℂ (Fin n)))
  have hmem₁ {x} (hx : x ∈ K₁) : vecHardyConj n x ∈ K₂ := by
    rw [LinearMap.mem_ker, ContinuousLinearMap.coe_coe] at hx ⊢
    have heq := vecHardyConj_adjoint_vecHardyConj A (vecHardyConj n x)
    have hinv : vecHardyConj n (vecHardyConj n x) = x := (vecHardyConj n).left_inv x
    rw [hinv, hx, map_zero] at heq; exact heq.symm
  have hmem₂ {y} (hy : y ∈ K₂) : vecHardyConj n y ∈ K₁ := by
    rw [LinearMap.mem_ker, ContinuousLinearMap.coe_coe] at hy ⊢
    have heq := vecHardyConj_adjoint_vecHardyConj A y
    rw [hy] at heq
    exact (vecHardyConj n).injective (heq.trans (map_zero (vecHardyConj n)).symm)
  let hr : K₁ ≃ₗ[ℝ] K₂ :=
    { toFun := fun x ↦ ⟨vecHardyConj n x.val, hmem₁ x.property⟩
      invFun := fun y ↦ ⟨vecHardyConj n y.val, hmem₂ y.property⟩
      map_add' := fun _ _ ↦ Subtype.ext (map_add (vecHardyConj n) _ _)
      map_smul' := fun r x ↦ Subtype.ext <| by
        change vecHardyConj n ((r : ℂ) • x.val) = (r : ℂ) • vecHardyConj n x.val
        rw [(vecHardyConj n).map_smulₛₗ, Complex.conj_ofReal]
      left_inv := fun x ↦ Subtype.ext ((vecHardyConj n).left_inv x.val)
      right_inv := fun y ↦ Subtype.ext ((vecHardyConj n).right_inv y.val) }
  have : Module.Free ℂ K₁ := Module.Free.of_divisionRing ℂ K₁
  have : Module.Free ℂ K₂ := Module.Free.of_divisionRing ℂ K₂
  by_cases hfin : FiniteDimensional ℂ K₁
  · have : FiniteDimensional ℂ K₁ := hfin
    have : FiniteDimensional ℝ K₁ := Module.Finite.trans (R := ℝ) ℂ K₁
    have : FiniteDimensional ℝ K₂ := hr.finiteDimensional
    have : FiniteDimensional ℂ K₂ := Module.Finite.of_restrictScalars_finite ℝ ℂ K₂
    have h1 := Module.finrank_mul_finrank ℝ ℂ K₁; have h2 := Module.finrank_mul_finrank ℝ ℂ K₂
    rw [hr.finrank_eq] at h1
    exact Nat.eq_of_mul_eq_mul_left Module.finrank_pos (h1.trans h2.symm)
  · have hfin2 : ¬ FiniteDimensional ℂ K₂ := fun hc ↦ by
      have : FiniteDimensional ℂ K₂ := hc
      have : FiniteDimensional ℝ K₂ := Module.Finite.trans (R := ℝ) ℂ K₂
      have : FiniteDimensional ℝ K₁ := Module.Finite.equiv hr.symm
      exact hfin (Module.Finite.of_restrictScalars_finite ℝ ℂ K₁)
    rw [Module.finrank_of_not_finite hfin, Module.finrank_of_not_finite hfin2]

/-- In the scalar case `n = 1`, `ker (T_A†)` and `ker (T_{\widetilde{A}})` have equal
dimension. -/
theorem finrank_ker_adjoint_continuousBlockToeplitz_finOne
    (A : C(UnitAddCircle, Matrix (Fin 1) (Fin 1) ℂ)) :
    Module.finrank ℂ (LinearMap.ker ((continuousBlockToeplitz A).adjoint :
        VecHardySpace (EuclideanSpace ℂ (Fin 1)) →ₗ[ℂ]
          VecHardySpace (EuclideanSpace ℂ (Fin 1)))) =
      Module.finrank ℂ (LinearMap.ker (continuousBlockToeplitz (reflectedSymbol A) :
        VecHardySpace (EuclideanSpace ℂ (Fin 1)) →ₗ[ℂ]
          VecHardySpace (EuclideanSpace ℂ (Fin 1)))) := by
  have htr : transposeSymbol A = A := by ext t i j; fin_cases i; fin_cases j; rfl
  rw [← congrArg reflectedSymbol htr]
  exact finrank_ker_adjoint_continuousBlockToeplitz A

/-- For a Fredholm continuous block Toeplitz operator `T_A`,
`ind(T_A) = dim ker(T_A) - dim ker(T_A†)`. -/
theorem index_continuousBlockToeplitz_eq_finrank_sub {n : ℕ}
    {A : C(UnitAddCircle, Matrix (Fin n) (Fin n) ℂ)}
    (hA : ∀ t : UnitAddCircle, (A t).det ≠ 0) :
    (continuousBlockToeplitz A).index =
      (Module.finrank ℂ (LinearMap.ker (continuousBlockToeplitz A :
          VecHardySpace (EuclideanSpace ℂ (Fin n)) →ₗ[ℂ]
            VecHardySpace (EuclideanSpace ℂ (Fin n)))) : ℤ) -
        Module.finrank ℂ (LinearMap.ker ((continuousBlockToeplitz A).adjoint :
          VecHardySpace (EuclideanSpace ℂ (Fin n)) →ₗ[ℂ]
            VecHardySpace (EuclideanSpace ℂ (Fin n)))) := by
  have hF : (continuousBlockToeplitz A).IsFredholm :=
    isFredholm_continuousBlockToeplitz_iff.mpr hA
  rw [ContinuousLinearMap.index_eq_finrank_sub,
    LinearEquiv.finrank_eq
      (ContinuousLinearMap.cokerEquivKerAdjoint _ hF.isClosed_range).toLinearEquiv]

private lemma coburn_finOne_auxiliary
    (A : C(UnitAddCircle, Matrix (Fin 1) (Fin 1) ℂ))
    (hA : ∀ t : UnitAddCircle, (A t).det ≠ 0) :
    LinearMap.ker (continuousBlockToeplitz A :
        VecHardySpace (EuclideanSpace ℂ (Fin 1)) →ₗ[ℂ]
          VecHardySpace (EuclideanSpace ℂ (Fin 1))) = ⊥ ∨
      LinearMap.ker ((continuousBlockToeplitz A).adjoint :
        VecHardySpace (EuclideanSpace ℂ (Fin 1)) →ₗ[ℂ]
          VecHardySpace (EuclideanSpace ℂ (Fin 1))) = ⊥ := by
  let a := continuousMatrixEntry A 0 0
  have ha_ne : a ≠ 0 := fun h ↦ hA 0 <| by
    have h00 : A 0 0 0 = 0 := congrArg (fun f : C(UnitAddCircle, ℂ) ↦ f 0) h
    simp [h00]
  have haLp : ContinuousMap.toLp (E := ℂ) ∞ (AddCircle.haarAddCircle (T := 1)) ℂ a ≠ 0 := by
    intro h; apply ha_ne; apply isometry_continuousToeplitz.injective; ext f
    rw [continuousToeplitz_apply, h, map_zero, map_zero]
  rcases TauCeti.ker_toeplitz_eq_bot_or_ker_adjoint_toeplitz_eq_bot haLp with h1 | h2
  · left; rw [Submodule.eq_bot_iff]; intro f hf
    rw [LinearMap.mem_ker, ContinuousLinearMap.coe_coe] at hf
    have hf0 : toeplitz (ContinuousMap.toLp (E := ℂ) ∞ (AddCircle.haarAddCircle (T := 1)) ℂ a)
        (vecHardyFinEquiv 1 f 0) = 0 := by
      have h := congrArg (fun z ↦ vecHardyFinEquiv 1 z 0) hf
      rw [vecHardyFinEquiv_continuousBlockToeplitz_apply, Fin.sum_univ_one] at h
      simpa [continuousToeplitz_apply, a] using h
    have hker : vecHardyFinEquiv 1 f 0 = 0 := (Submodule.eq_bot_iff _).mp h1 _ hf0
    apply (vecHardyFinEquiv 1).injective; apply lp.ext; funext i; fin_cases i; exact hker
  · right; rw [Submodule.eq_bot_iff]; intro f hf
    rw [LinearMap.mem_ker, ContinuousLinearMap.coe_coe, adjoint_continuousBlockToeplitz] at hf
    have hf0 : (toeplitz (ContinuousMap.toLp (E := ℂ) ∞ (AddCircle.haarAddCircle (T := 1)) ℂ
        a)).adjoint (vecHardyFinEquiv 1 f 0) = 0 := by
      have h := congrArg (fun z ↦ vecHardyFinEquiv 1 z 0) hf
      rw [vecHardyFinEquiv_continuousBlockToeplitz_apply, Fin.sum_univ_one] at h
      have hst : continuousMatrixEntry (star A) 0 0 = star a := by ext t; simp [a]
      have hlp : star (ContinuousMap.toLp (E := ℂ) ∞ (AddCircle.haarAddCircle (T := 1)) ℂ a) =
          ContinuousMap.toLp (E := ℂ) ∞ (AddCircle.haarAddCircle (T := 1)) ℂ (star a) := by
        apply Lp.ext
        filter_upwards [Lp.coeFn_star (ContinuousMap.toLp (E := ℂ) ∞ _ ℂ a),
          ContinuousMap.coeFn_toLp (p := ∞) (𝕜 := ℂ) (AddCircle.haarAddCircle (T := 1)) a,
          ContinuousMap.coeFn_toLp (p := ∞) (𝕜 := ℂ) (AddCircle.haarAddCircle (T := 1))
            (star a)] with t h1' h2' h3'
        rw [h1', Pi.star_apply, h2', h3', ContinuousMap.star_apply]
      rw [hst] at h; rw [adjoint_toeplitz, hlp, ← continuousToeplitz_apply]; exact h
    have hker : vecHardyFinEquiv 1 f 0 = 0 := (Submodule.eq_bot_iff _).mp h2 _ hf0
    apply (vecHardyFinEquiv 1).injective; apply lp.ext; funext i; fin_cases i; exact hker

/-- **Scalar Coburn exactness (`n = 1`)**: for a nowhere-vanishing `1 × 1` symbol `A`, either
`ker T_A = ⊥` or `ker T_A† = ⊥`, so `dim ker T_A + dim ker T_{\widetilde{A}} = |wind(det A)|`. -/
theorem coburn_alternative_finOne
    {A : C(UnitAddCircle, Matrix (Fin 1) (Fin 1) ℂ)}
    (hA : ∀ t : UnitAddCircle, (A t).det ≠ 0) :
    (LinearMap.ker (continuousBlockToeplitz A :
        VecHardySpace (EuclideanSpace ℂ (Fin 1)) →ₗ[ℂ]
          VecHardySpace (EuclideanSpace ℂ (Fin 1))) = ⊥ ∨
      LinearMap.ker ((continuousBlockToeplitz A).adjoint :
        VecHardySpace (EuclideanSpace ℂ (Fin 1)) →ₗ[ℂ]
          VecHardySpace (EuclideanSpace ℂ (Fin 1))) = ⊥) ∧
    (Module.finrank ℂ (LinearMap.ker (continuousBlockToeplitz A :
        VecHardySpace (EuclideanSpace ℂ (Fin 1)) →ₗ[ℂ]
          VecHardySpace (EuclideanSpace ℂ (Fin 1)))) +
      Module.finrank ℂ (LinearMap.ker (continuousBlockToeplitz (reflectedSymbol A) :
        VecHardySpace (EuclideanSpace ℂ (Fin 1)) →ₗ[ℂ]
          VecHardySpace (EuclideanSpace ℂ (Fin 1)))) =
      (circleWindingNumber (detContinuousMap A)).natAbs) := by
  have hcob := coburn_finOne_auxiliary A hA
  refine ⟨hcob, ?_⟩
  have hind := index_continuousBlockToeplitz_eq_finrank_sub hA
  rw [index_continuousBlockToeplitz hA] at hind
  rw [← finrank_ker_adjoint_continuousBlockToeplitz_finOne A]
  rcases hcob with h1 | h2
  · rw [h1, finrank_bot] at hind ⊢; omega
  · rw [h2, finrank_bot] at hind ⊢; omega

/-- **Multiband kernel-winding lower bound**: for every invertible continuous matrix symbol `A`,
`|wind(det A)| ≤ dim ker(T_A) + dim ker(T_{\widetilde{A}})`. -/
theorem natAbs_winding_le_finrank_ker_add_reflected {n : ℕ}
    {A : C(UnitAddCircle, Matrix (Fin n) (Fin n) ℂ)}
    (hA : ∀ t : UnitAddCircle, (A t).det ≠ 0) :
    (circleWindingNumber (detContinuousMap A)).natAbs ≤
      Module.finrank ℂ (LinearMap.ker (continuousBlockToeplitz A :
        VecHardySpace (EuclideanSpace ℂ (Fin n)) →ₗ[ℂ]
          VecHardySpace (EuclideanSpace ℂ (Fin n)))) +
      Module.finrank ℂ (LinearMap.ker (continuousBlockToeplitz (reflectedSymbol A) :
        VecHardySpace (EuclideanSpace ℂ (Fin n)) →ₗ[ℂ]
          VecHardySpace (EuclideanSpace ℂ (Fin n)))) := by
  have hAt : ∀ t : UnitAddCircle, (reflectedSymbol A t).det ≠ 0 := fun t ↦ hA (-t)
  have hind1 := index_continuousBlockToeplitz_eq_finrank_sub hA
  have hind2 := index_continuousBlockToeplitz_eq_finrank_sub hAt
  rw [index_continuousBlockToeplitz hA] at hind1
  rw [index_continuousBlockToeplitz_reflectedSymbol hA, index_continuousBlockToeplitz hA] at hind2
  omega

end ConjugationDuality

section FiniteSections

private def vecHardyBasisVec (n : ℕ) (p : ℕ × Fin n) :
    VecHardySpace (EuclideanSpace ℂ (Fin n)) :=
  (vecHardyFinEquiv n).symm (lp.single 2 p.2 (hardyBasis p.1))

private lemma vecHardyBasisVec_orthonormal (n : ℕ) : Orthonormal ℂ (vecHardyBasisVec n) := by
  rw [orthonormal_iff_ite]; intro p₁ p₂
  rw [vecHardyBasisVec, vecHardyBasisVec, vecHardyBasisVec_inner]
  by_cases hp : p₁ = p₂
  · subst hp; simp
  · simp [hp, show ¬ (p₁.1 = p₂.1 ∧ p₁.2 = p₂.2) from fun ⟨h1, h2⟩ ↦ hp (Prod.ext h1 h2)]

private lemma inner_vecHardyBasisVec (n : ℕ) (r : ℕ) (a : Fin n)
    (f : VecHardySpace (EuclideanSpace ℂ (Fin n))) :
    ⟪vecHardyBasisVec n (r, a), f⟫_ℂ = hardyBasis.repr (vecHardyFinEquiv n f a) r := by
  rw [vecHardyBasisVec, ← (vecHardyFinEquiv n).inner_map_map,
    (vecHardyFinEquiv n).apply_symm_apply, lp.inner_eq_tsum, tsum_fintype, Finset.sum_eq_single a]
  · simp [lp.single_apply, hardyBasis.repr_apply_apply]
  · intro c _ hca; simp [lp.single_apply, hca]
  · intro hm; exact absurd (Finset.mem_univ _) hm

private lemma blockFiniteIdx_injective (n m : ℕ) :
    Function.Injective (fun p : Fin (m + 1) × Fin n ↦ ((p.1 : ℕ), p.2)) :=
  fun _ _ h ↦ Prod.ext (Fin.ext (Prod.ext_iff.mp h).1) (Prod.ext_iff.mp h).2

private lemma blockFiniteVec_orthonormal (n m : ℕ) :
    Orthonormal ℂ (vecHardyBasisVec n ∘ fun p : Fin (m + 1) × Fin n ↦ ((p.1 : ℕ), p.2)) :=
  (vecHardyBasisVec_orthonormal n).comp _ (blockFiniteIdx_injective n m)

/-- Isometric inclusion of finite-section block vectors `EuclideanSpace ℂ (Fin (m + 1) × Fin n)`
into `VecHardySpace (EuclideanSpace ℂ (Fin n))`. -/
def blockFiniteInclusion (n m : ℕ) :
    EuclideanSpace ℂ (Fin (m + 1) × Fin n) →ₗᵢ[ℂ]
      VecHardySpace (EuclideanSpace ℂ (Fin n)) :=
  Orthonormal.synthesisMapIsometry (blockFiniteVec_orthonormal n m)

theorem blockFiniteInclusion_apply (n m : ℕ) (x : EuclideanSpace ℂ (Fin (m + 1) × Fin n)) :
    blockFiniteInclusion n m x =
      ∑ p : Fin (m + 1) × Fin n,
        x p • (vecHardyFinEquiv n).symm (lp.single 2 p.2 (hardyBasis (p.1 : ℕ))) := by
  simp [blockFiniteInclusion, vecHardyBasisVec]

@[simp]
theorem blockFiniteInclusion_single (n m : ℕ) (p : Fin (m + 1) × Fin n) :
    blockFiniteInclusion n m (PiLp.single 2 p (1 : ℂ)) =
      (vecHardyFinEquiv n).symm (lp.single 2 p.2 (hardyBasis (p.1 : ℕ))) := by
  rw [blockFiniteInclusion_apply]; simp [PiLp.single_apply]

/-- Coordinate cutoff projecting `VecHardySpace (EuclideanSpace ℂ (Fin n))` onto the first
`m + 1` frequency blocks `EuclideanSpace ℂ (Fin (m + 1) × Fin n)`. -/
@[expose] def blockCoordinateCutoff (n m : ℕ) :
    VecHardySpace (EuclideanSpace ℂ (Fin n)) →L[ℂ]
      EuclideanSpace ℂ (Fin (m + 1) × Fin n) :=
  (blockFiniteInclusion n m).toContinuousLinearMap.adjoint

@[simp]
theorem blockCoordinateCutoff_apply (n m : ℕ) (f : VecHardySpace (EuclideanSpace ℂ (Fin n)))
    (p : Fin (m + 1) × Fin n) :
    blockCoordinateCutoff n m f p = hardyBasis.repr (vecHardyFinEquiv n f p.2) p.1 := by
  simpa only [blockCoordinateCutoff, blockFiniteInclusion, Function.comp_apply,
    inner_vecHardyBasisVec] using
    Orthonormal.adjoint_synthesisMapIsometry_apply (blockFiniteVec_orthonormal n m) f p

@[simp]
theorem adjoint_blockFiniteInclusion (n m : ℕ) :
    (blockFiniteInclusion n m).toContinuousLinearMap.adjoint = blockCoordinateCutoff n m := rfl

@[simp]
theorem adjoint_blockCoordinateCutoff (n m : ℕ) :
    (blockCoordinateCutoff n m).adjoint =
      (blockFiniteInclusion n m).toContinuousLinearMap := by
  rw [blockCoordinateCutoff, ContinuousLinearMap.adjoint_adjoint]

@[simp]
theorem blockCoordinateCutoff_blockFiniteInclusion (n m : ℕ)
    (x : EuclideanSpace ℂ (Fin (m + 1) × Fin n)) :
    blockCoordinateCutoff n m (blockFiniteInclusion n m x) = x :=
  DFunLike.congr_fun (blockFiniteInclusion n m).adjoint_comp_self x

theorem norm_blockCoordinateCutoff_le (n m : ℕ) :
    ‖blockCoordinateCutoff n m‖ ≤ 1 := by
  rw [blockCoordinateCutoff, ContinuousLinearMap.adjoint.norm_map]
  exact (blockFiniteInclusion n m).norm_toContinuousLinearMap_le

private def blockDiagOp (n : ℕ) (S : HardySpace →L[ℂ] HardySpace) :
    VecHardySpace (EuclideanSpace ℂ (Fin n)) →L[ℂ]
      VecHardySpace (EuclideanSpace ℂ (Fin n)) :=
  (vecHardyFinEquiv n).symm.toContinuousLinearEquiv.toContinuousLinearMap ∘L
    (∑ c : Fin n, lp.singleContinuousLinearMap ℂ (fun _ : Fin n ↦ HardySpace) 2 c ∘L S ∘L
      lp.evalCLM ℂ (fun _ : Fin n ↦ HardySpace) 2 c) ∘L
    (vecHardyFinEquiv n).toContinuousLinearEquiv.toContinuousLinearMap

@[simp]
private lemma vecHardyFinEquiv_blockDiagOp (n : ℕ) (S : HardySpace →L[ℂ] HardySpace)
    (f : VecHardySpace (EuclideanSpace ℂ (Fin n))) (c : Fin n) :
    vecHardyFinEquiv n (blockDiagOp n S f) c = S (vecHardyFinEquiv n f c) := by
  have hev : ∀ (i : Fin n) (x : HardySpace),
      (lp.singleContinuousLinearMap ℂ (fun _ : Fin n ↦ HardySpace) 2 i x :
        Fin n → HardySpace) c = if i = c then x else 0 := fun i x ↦ by
    rw [lp.singleContinuousLinearMap_apply, lp.single_apply]
    by_cases h : i = c
    · subst h; simp
    · simp [h]
  have hcomp :
      vecHardyFinEquiv n (blockDiagOp n S f) =
        ∑ i : Fin n, lp.singleContinuousLinearMap ℂ (fun _ : Fin n ↦ HardySpace) 2 i
          (S (vecHardyFinEquiv n f i)) := by
    simp only [blockDiagOp, ContinuousLinearMap.comp_apply,
      LinearIsometryEquiv.coe_toContinuousLinearEquiv, ContinuousLinearEquiv.coe_coe,
      (vecHardyFinEquiv n).apply_symm_apply, sum_apply, lp.evalCLM_apply]
  rw [hcomp, ← lp.evalCLM_apply (𝕜 := ℂ) (E := fun _ : Fin n ↦ HardySpace) (p := 2) c, map_sum]
  simp_rw [lp.evalCLM_apply]
  rw [Finset.sum_eq_single c]
  · rw [hev c]; simp
  · intro i _ hic; rw [hev i]; simp [hic]
  · intro hm; exact absurd (Finset.mem_univ _) hm

private lemma blockDiagOp_comp (n : ℕ) (S T : HardySpace →L[ℂ] HardySpace) :
    blockDiagOp n S ∘L blockDiagOp n T = blockDiagOp n (S ∘L T) := by
  ext f : 1; apply (vecHardyFinEquiv n).injective; apply lp.ext; funext c
  simp

private lemma adjoint_blockDiagOp (n : ℕ) (S : HardySpace →L[ℂ] HardySpace) :
    (blockDiagOp n S).adjoint = blockDiagOp n S.adjoint := by
  refine ((ContinuousLinearMap.eq_adjoint_iff _ _).mpr fun f g ↦ ?_).symm
  rw [← (vecHardyFinEquiv n).inner_map_map,
    ← (vecHardyFinEquiv n).inner_map_map f (blockDiagOp n S g),
    lp.inner_eq_tsum, lp.inner_eq_tsum, tsum_fintype, tsum_fintype]
  refine Finset.sum_congr rfl fun c _ ↦ ?_
  simp only [vecHardyFinEquiv_blockDiagOp, ContinuousLinearMap.adjoint_inner_left]

private lemma norm_blockDiagOp_le (n : ℕ) (S : HardySpace →L[ℂ] HardySpace) :
    ‖blockDiagOp n S‖ ≤ ‖S‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg S) fun f ↦ ?_
  have hp : (0 : ℝ) < (2 : ℝ≥0∞).toReal := by norm_num
  have h2eq : (2 : ℝ≥0∞).toReal = (2 : ℝ) := by norm_num
  have h1 := lp.norm_rpow_eq_tsum hp (vecHardyFinEquiv n (blockDiagOp n S f))
  have h2 := lp.norm_rpow_eq_tsum hp (vecHardyFinEquiv n f)
  simp only [(vecHardyFinEquiv n).norm_map, vecHardyFinEquiv_blockDiagOp, tsum_fintype,
    h2eq, Real.rpow_two] at h1 h2
  have hsq : ‖blockDiagOp n S f‖ ^ 2 ≤ (‖S‖ * ‖f‖) ^ 2 := by
    rw [h1, mul_pow, h2, Finset.mul_sum]
    refine Finset.sum_le_sum fun c _ ↦ ?_
    simpa only [← mul_pow] using pow_le_pow_left₀ (norm_nonneg _) (S.le_opNorm _) 2
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) (mul_nonneg (norm_nonneg S) (norm_nonneg f))
    two_ne_zero).mp hsq

/-- Orthogonal projection `P_m` onto the first `m + 1` frequency blocks of
`VecHardySpace (EuclideanSpace ℂ (Fin n))`. -/
def blockFiniteProjection (n m : ℕ) :
    VecHardySpace (EuclideanSpace ℂ (Fin n)) →L[ℂ]
      VecHardySpace (EuclideanSpace ℂ (Fin n)) :=
  blockDiagOp n (hardyBasis.finiteProjection m)

private lemma blockFiniteProjection_def (n m : ℕ) :
    blockFiniteProjection n m = blockDiagOp n (hardyBasis.finiteProjection m) := rfl

@[simp]
theorem vecHardyFinEquiv_blockFiniteProjection (n m : ℕ)
    (f : VecHardySpace (EuclideanSpace ℂ (Fin n))) (c : Fin n) :
    vecHardyFinEquiv n (blockFiniteProjection n m f) c =
      hardyBasis.finiteProjection m (vecHardyFinEquiv n f c) := by
  rw [blockFiniteProjection_def, vecHardyFinEquiv_blockDiagOp]

private lemma vecHardyFinEquiv_symm_lp_single (n : ℕ) (b c : Fin n) (x : HardySpace) :
    vecHardyFinEquiv n ((vecHardyFinEquiv n).symm (lp.single 2 b x)) c =
      if b = c then x else 0 := by
  rw [(vecHardyFinEquiv n).apply_symm_apply, lp.single_apply]
  by_cases hbc : b = c <;> simp [hbc]

@[simp]
theorem blockFiniteInclusion_comp_blockCoordinateCutoff (n m : ℕ) :
    (blockFiniteInclusion n m).toContinuousLinearMap ∘L blockCoordinateCutoff n m =
      blockFiniteProjection n m := by
  ext f : 1
  apply (vecHardyFinEquiv n).injective; apply lp.ext; funext c
  rw [ContinuousLinearMap.comp_apply, LinearIsometry.coe_toContinuousLinearMap,
    blockFiniteInclusion_apply, map_sum,
    ← lp.evalCLM_apply (𝕜 := ℂ) (E := fun _ : Fin n ↦ HardySpace) (p := 2) c, map_sum,
    vecHardyFinEquiv_blockFiniteProjection, hardyBasis.finiteProjection_apply]
  have hsum : (∑ p : Fin (m + 1) × Fin n, lp.evalCLM ℂ (fun _ : Fin n ↦ HardySpace) 2 c
      (vecHardyFinEquiv n (blockCoordinateCutoff n m f p •
        (vecHardyFinEquiv n).symm (lp.single 2 p.2 (hardyBasis (p.1 : ℕ)))))) =
      ∑ p : Fin (m + 1) × Fin n, if p.2 = c then
        hardyBasis.repr (vecHardyFinEquiv n f p.2) p.1 • hardyBasis (p.1 : ℕ) else 0 :=
    Finset.sum_congr rfl fun p _ ↦ by
      rw [map_smul, map_smul, lp.evalCLM_apply, blockCoordinateCutoff_apply,
        vecHardyFinEquiv_symm_lp_single]
      split_ifs <;> simp
  rw [hsum, Fintype.sum_prod_type, Finset.sum_comm, Finset.sum_eq_single c]
  · exact Finset.sum_congr rfl fun r _ ↦ by simp
  · intro b _ hbc; exact Finset.sum_eq_zero fun r _ ↦ by simp [hbc]
  · intro hm; exact absurd (Finset.mem_univ _) hm

@[simp]
theorem blockFiniteProjection_comp_self (n m : ℕ) :
    blockFiniteProjection n m ∘L blockFiniteProjection n m = blockFiniteProjection n m := by
  rw [blockFiniteProjection_def, blockDiagOp_comp, hardyBasis.finiteProjection_comp_self]

@[simp]
theorem adjoint_blockFiniteProjection (n m : ℕ) :
    (blockFiniteProjection n m).adjoint = blockFiniteProjection n m := by
  rw [blockFiniteProjection_def, adjoint_blockDiagOp, hardyBasis.adjoint_finiteProjection]

theorem norm_blockFiniteProjection_le (n m : ℕ) : ‖blockFiniteProjection n m‖ ≤ 1 := by
  rw [blockFiniteProjection_def]
  exact (norm_blockDiagOp_le n _).trans (hardyBasis.norm_finiteProjection_le m)

theorem tendsto_blockFiniteProjection (n : ℕ)
    (f : VecHardySpace (EuclideanSpace ℂ (Fin n))) :
    Tendsto (fun m ↦ blockFiniteProjection n m f) atTop (𝓝 f) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hsq (m : ℕ) : ‖blockFiniteProjection n m f - f‖ ^ 2 =
      ∑ c : Fin n, ‖hardyBasis.finiteProjection m (vecHardyFinEquiv n f c) -
        vecHardyFinEquiv n f c‖ ^ 2 := by
    have hp : (0 : ℝ) < (2 : ℝ≥0∞).toReal := by norm_num
    have h2eq : (2 : ℝ≥0∞).toReal = (2 : ℝ) := by norm_num
    have hl := lp.norm_rpow_eq_tsum hp (vecHardyFinEquiv n (blockFiniteProjection n m f - f))
    rw [(vecHardyFinEquiv n).norm_map] at hl
    simpa only [map_sub, FunLike.coe_sub, Pi.sub_apply,
      vecHardyFinEquiv_blockFiniteProjection, h2eq, Real.rpow_two, tsum_fintype] using hl
  have hsum : Tendsto (fun m ↦ ‖blockFiniteProjection n m f - f‖ ^ 2) atTop (𝓝 0) := by
    simp_rw [hsq]
    have h0 : (∑ _ : Fin n, (0 : ℝ)) = 0 := Finset.sum_const_zero
    rw [← h0]
    refine tendsto_finsetSum Finset.univ fun c _ ↦ ?_
    have hsub := (hardyBasis.tendsto_finiteProjection (vecHardyFinEquiv n f c)).sub_const
      (vecHardyFinEquiv n f c)
    simpa using hsub.norm.pow 2
  simpa [Real.sqrt_sq (norm_nonneg _)] using hsum.sqrt

/-- Block reflection `W_m` reversing the first `m + 1` frequency blocks on
`VecHardySpace (EuclideanSpace ℂ (Fin n))`. -/
def blockFiniteReflection (n m : ℕ) :
    VecHardySpace (EuclideanSpace ℂ (Fin n)) →L[ℂ]
      VecHardySpace (EuclideanSpace ℂ (Fin n)) :=
  blockDiagOp n (hardyBasis.finiteReflection m)

private lemma blockFiniteReflection_def (n m : ℕ) :
    blockFiniteReflection n m = blockDiagOp n (hardyBasis.finiteReflection m) := rfl

@[simp]
theorem vecHardyFinEquiv_blockFiniteReflection (n m : ℕ)
    (f : VecHardySpace (EuclideanSpace ℂ (Fin n))) (c : Fin n) :
    vecHardyFinEquiv n (blockFiniteReflection n m f) c =
      hardyBasis.finiteReflection m (vecHardyFinEquiv n f c) := by
  rw [blockFiniteReflection_def, vecHardyFinEquiv_blockDiagOp]

@[simp]
theorem adjoint_blockFiniteReflection (n m : ℕ) :
    (blockFiniteReflection n m).adjoint = blockFiniteReflection n m := by
  rw [blockFiniteReflection_def, adjoint_blockDiagOp, hardyBasis.adjoint_finiteReflection]

@[simp]
theorem blockFiniteReflection_comp_self (n m : ℕ) :
    blockFiniteReflection n m ∘L blockFiniteReflection n m = blockFiniteProjection n m := by
  rw [blockFiniteReflection_def, blockDiagOp_comp, hardyBasis.finiteReflection_comp_self,
    ← blockFiniteProjection_def]

@[simp]
theorem blockFiniteProjection_comp_blockFiniteReflection (n m : ℕ) :
    blockFiniteProjection n m ∘L blockFiniteReflection n m = blockFiniteReflection n m := by
  rw [blockFiniteProjection_def, blockFiniteReflection_def, blockDiagOp_comp,
    hardyBasis.finiteProjection_comp_finiteReflection]

@[simp]
theorem blockFiniteReflection_comp_blockFiniteProjection (n m : ℕ) :
    blockFiniteReflection n m ∘L blockFiniteProjection n m = blockFiniteReflection n m := by
  rw [blockFiniteReflection_def, blockFiniteProjection_def, blockDiagOp_comp,
    hardyBasis.finiteReflection_comp_finiteProjection]

theorem norm_blockFiniteReflection_le (n m : ℕ) : ‖blockFiniteReflection n m‖ ≤ 1 := by
  rw [blockFiniteReflection_def]
  exact (norm_blockDiagOp_le n _).trans (hardyBasis.norm_finiteReflection_le m)

theorem tendsto_norm_blockFiniteReflection_apply (n : ℕ)
    (f : VecHardySpace (EuclideanSpace ℂ (Fin n))) :
    Tendsto (fun m ↦ ‖blockFiniteReflection n m f‖) atTop (𝓝 ‖f‖) := by
  have hnorm (m : ℕ) : ‖blockFiniteReflection n m f‖ = ‖blockFiniteProjection n m f‖ := by
    have hp : (0 : ℝ) < (2 : ℝ≥0∞).toReal := by norm_num
    have h2eq : (2 : ℝ≥0∞).toReal = (2 : ℝ) := by norm_num
    have h1 := lp.norm_rpow_eq_tsum hp (vecHardyFinEquiv n (blockFiniteReflection n m f))
    have h2 := lp.norm_rpow_eq_tsum hp (vecHardyFinEquiv n (blockFiniteProjection n m f))
    simp only [(vecHardyFinEquiv n).norm_map, vecHardyFinEquiv_blockFiniteReflection,
      vecHardyFinEquiv_blockFiniteProjection, hardyBasis.norm_finiteReflection_apply,
      tsum_fintype, h2eq, Real.rpow_two] at h1 h2
    exact (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).mp (h1.trans h2.symm)
  simp_rw [hnorm]
  exact (tendsto_blockFiniteProjection n f).norm

theorem tendsto_inner_blockFiniteReflection (n : ℕ)
    (f g : VecHardySpace (EuclideanSpace ℂ (Fin n))) :
    Tendsto (fun m ↦ ⟪g, blockFiniteReflection n m f⟫_ℂ) atTop (𝓝 0) := by
  have heq (m : ℕ) : ⟪g, blockFiniteReflection n m f⟫_ℂ =
      ∑ c : Fin n, ⟪vecHardyFinEquiv n g c,
        hardyBasis.finiteReflection m (vecHardyFinEquiv n f c)⟫_ℂ := by
    rw [← (vecHardyFinEquiv n).inner_map_map, lp.inner_eq_tsum, tsum_fintype]
    refine Finset.sum_congr rfl fun c _ ↦ ?_
    rw [vecHardyFinEquiv_blockFiniteReflection]
  simp_rw [heq]
  have h0 : (∑ _ : Fin n, (0 : ℂ)) = 0 := Finset.sum_const_zero
  rw [← h0]
  exact tendsto_finsetSum Finset.univ fun c _ ↦
    hardyBasis.tendsto_inner_finiteReflection (vecHardyFinEquiv n f c) (vecHardyFinEquiv n g c)

theorem tendsto_compact_comp_blockFiniteReflection_apply {n : ℕ} {G : Type*}
    [NormedAddCommGroup G] [NormedSpace ℂ G]
    (K : VecHardySpace (EuclideanSpace ℂ (Fin n)) →L[ℂ] G) (hK : IsCompactOperator ⇑K)
    (f : VecHardySpace (EuclideanSpace ℂ (Fin n))) :
    Tendsto (fun m ↦ K (blockFiniteReflection n m f)) atTop (𝓝 0) := by
  let K' : lp (fun _ : Fin n ↦ HardySpace) 2 →L[ℂ] G :=
    K ∘L (vecHardyFinEquiv n).symm.toContinuousLinearEquiv.toContinuousLinearMap
  have heq (m : ℕ) : K (blockFiniteReflection n m f) =
      ∑ c : Fin n, (K' ∘L lp.singleContinuousLinearMap ℂ (fun _ : Fin n ↦ HardySpace) 2 c)
        (hardyBasis.finiteReflection m (vecHardyFinEquiv n f c)) := by
    have hvec : vecHardyFinEquiv n (blockFiniteReflection n m f) =
        ∑ c : Fin n, lp.singleContinuousLinearMap ℂ (fun _ : Fin n ↦ HardySpace) 2 c
          (hardyBasis.finiteReflection m (vecHardyFinEquiv n f c)) := by
      apply lp.ext; funext i; rw [vecHardyFinEquiv_blockFiniteReflection]
      have hl : (∑ c : Fin n, lp.singleContinuousLinearMap ℂ (fun _ : Fin n ↦ HardySpace) 2 c
          (hardyBasis.finiteReflection m (vecHardyFinEquiv n f c))) i =
          ∑ c : Fin n, (lp.single 2 c (hardyBasis.finiteReflection m
            (vecHardyFinEquiv n f c)) : Fin n → HardySpace) i := by
        rw [← lp.evalCLM_apply (𝕜 := ℂ) (E := fun _ : Fin n ↦ HardySpace) (p := 2) i, map_sum]
        rfl
      rw [hl, Finset.sum_eq_single i]
      · simp [lp.single_apply]
      · intro c _ hci; simp [lp.single_apply, hci]
      · intro hm; exact absurd (Finset.mem_univ _) hm
    have hK' : K (blockFiniteReflection n m f) =
        K' (vecHardyFinEquiv n (blockFiniteReflection n m f)) := by simp [K']
    rw [hK', hvec, map_sum]; rfl
  simp_rw [heq]; rw [← (Finset.sum_const_zero : (∑ _ : Fin n, (0 : G)) = 0)]
  refine tendsto_finsetSum Finset.univ fun c _ ↦
    hardyBasis.tendsto_compact_comp_finiteReflection_apply _ ((hK.comp_clm _).comp_clm _) _

/-- Finite block Toeplitz section `H_m` on `EuclideanSpace ℂ (Fin (m + 1) × Fin n)` obtained by
compressing `continuousBlockToeplitz A` along `blockFiniteInclusion n m`. -/
@[expose] def blockFiniteSection {n : ℕ}
    (A : C(UnitAddCircle, Matrix (Fin n) (Fin n) ℂ)) (m : ℕ) :
    EuclideanSpace ℂ (Fin (m + 1) × Fin n) →L[ℂ]
      EuclideanSpace ℂ (Fin (m + 1) × Fin n) :=
  (continuousBlockToeplitz A).compression (blockFiniteInclusion n m).toContinuousLinearMap

theorem blockFiniteSection_def {n : ℕ}
    (A : C(UnitAddCircle, Matrix (Fin n) (Fin n) ℂ)) (m : ℕ) :
    blockFiniteSection A m =
      (continuousBlockToeplitz A).compression
        (blockFiniteInclusion n m).toContinuousLinearMap := rfl

@[simp]
theorem blockFiniteSection_apply {n : ℕ}
    (A : C(UnitAddCircle, Matrix (Fin n) (Fin n) ℂ)) (m : ℕ)
    (x : EuclideanSpace ℂ (Fin (m + 1) × Fin n)) :
    blockFiniteSection A m x =
      blockCoordinateCutoff n m (continuousBlockToeplitz A (blockFiniteInclusion n m x)) := by
  rw [blockFiniteSection_def, ContinuousLinearMap.compression_apply]
  rfl

@[simp]
theorem adjoint_blockFiniteSection {n : ℕ}
    (A : C(UnitAddCircle, Matrix (Fin n) (Fin n) ℂ)) (m : ℕ) :
    (blockFiniteSection A m).adjoint = blockFiniteSection (star A) m := by
  rw [blockFiniteSection_def, blockFiniteSection_def,
    ContinuousLinearMap.adjoint_compression, adjoint_continuousBlockToeplitz]

theorem norm_blockFiniteSection_le {n : ℕ}
    (A : C(UnitAddCircle, Matrix (Fin n) (Fin n) ℂ)) (m : ℕ) :
    ‖blockFiniteSection A m‖ ≤ ‖continuousBlockToeplitz A‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg (continuousBlockToeplitz A)) fun x ↦ ?_
  rw [blockFiniteSection_apply]
  have h1 := (blockCoordinateCutoff n m).le_opNorm
    (continuousBlockToeplitz A (blockFiniteInclusion n m x))
  have h2 := mul_le_mul_of_nonneg_left
    ((continuousBlockToeplitz A).le_opNorm (blockFiniteInclusion n m x))
    (norm_nonneg (blockCoordinateCutoff n m))
  have h3 := mul_le_mul_of_nonneg_right (norm_blockCoordinateCutoff_le n m)
    (mul_nonneg (norm_nonneg (continuousBlockToeplitz A))
      (norm_nonneg (blockFiniteInclusion n m x)))
  simpa only [one_mul, (blockFiniteInclusion n m).norm_map] using h1.trans (h2.trans h3)

theorem zeroExtended_blockFiniteSection_eq {n : ℕ}
    (A : C(UnitAddCircle, Matrix (Fin n) (Fin n) ℂ)) (m : ℕ) :
    (blockFiniteInclusion n m).toContinuousLinearMap ∘L blockFiniteSection A m ∘L
        blockCoordinateCutoff n m =
      blockFiniteProjection n m ∘L continuousBlockToeplitz A ∘L
        blockFiniteProjection n m := by
  ext f : 1
  have hid (g) : (blockFiniteInclusion n m).toContinuousLinearMap (blockCoordinateCutoff n m g) =
      blockFiniteProjection n m g :=
    DFunLike.congr_fun (blockFiniteInclusion_comp_blockCoordinateCutoff n m) g
  simp only [ContinuousLinearMap.comp_apply, blockFiniteSection_apply]
  rw [LinearIsometry.coe_toContinuousLinearMap] at hid ⊢
  rw [hid, hid]

/-- Matrix entries of `blockFiniteSection A m` in the standard basis `Fin (m + 1) × Fin n` equal
the Fourier coefficients `fourierCoeff (A_{a,b}) (r - c) = h_{c - r}(a, b)`. -/
theorem blockFiniteSection_single_inner {n : ℕ}
    (A : C(UnitAddCircle, Matrix (Fin n) (Fin n) ℂ)) (m : ℕ)
    (r c : Fin (m + 1)) (a b : Fin n) :
    ⟪PiLp.single 2 (r, a) (1 : ℂ),
        blockFiniteSection A m (PiLp.single 2 (c, b) (1 : ℂ))⟫_ℂ =
      AddCircle.fourierCoeff (continuousMatrixEntry A a b : UnitAddCircle → ℂ) ((r : ℤ) - c) := by
  rw [blockFiniteSection_apply, blockFiniteInclusion_single,
    ← adjoint_blockFiniteInclusion, ContinuousLinearMap.adjoint_inner_right,
    LinearIsometry.coe_toContinuousLinearMap, blockFiniteInclusion_single,
    ← (vecHardyFinEquiv n).inner_map_map, (vecHardyFinEquiv n).apply_symm_apply,
    lp.inner_eq_tsum, tsum_fintype, Finset.sum_eq_single a]
  · rw [vecHardyFinEquiv_continuousBlockToeplitz_apply, (vecHardyFinEquiv n).apply_symm_apply]
    simp only [lp.single_apply, Pi.single_eq_same]
    rw [Finset.sum_eq_single b]
    · simp only [Pi.single_eq_same, continuousToeplitz_apply,
        inner_hardyBasis_toeplitz_hardyBasis]
      exact congrFun (AddCircle.fourierCoeff_congr_ae
        (ContinuousMap.coeFn_toLp (p := ∞) (𝕜 := ℂ) (AddCircle.haarAddCircle (T := 1))
          (continuousMatrixEntry A a b))) _
    · intro k _ hkb; simp [hkb]
    · intro hm; exact absurd (Finset.mem_univ _) hm
  · intro d _ hda; simp [lp.single_apply, hda]
  · intro hm; exact absurd (Finset.mem_univ _) hm

/-- Reversing block coordinates conjugates the block Toeplitz finite section to the finite section
of the reflected symbol: `W_m T_A W_m = P_m T_{\widetilde{A}} P_m`. -/
theorem blockFiniteReflection_comp_toeplitz_comp_blockFiniteReflection {n : ℕ}
    (A : C(UnitAddCircle, Matrix (Fin n) (Fin n) ℂ)) (m : ℕ) :
    blockFiniteReflection n m ∘L continuousBlockToeplitz A ∘L blockFiniteReflection n m =
      blockFiniteProjection n m ∘L continuousBlockToeplitz (reflectedSymbol A) ∘L
        blockFiniteProjection n m := by
  ext f : 1
  apply (vecHardyFinEquiv n).injective; apply lp.ext; funext i
  rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
    vecHardyFinEquiv_blockFiniteReflection, vecHardyFinEquiv_continuousBlockToeplitz_apply,
    vecHardyFinEquiv_blockFiniteProjection, vecHardyFinEquiv_continuousBlockToeplitz_apply,
    map_sum, map_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [vecHardyFinEquiv_blockFiniteReflection, vecHardyFinEquiv_blockFiniteProjection]
  have hs := congrArg (fun T : HardySpace →L[ℂ] HardySpace ↦ T (vecHardyFinEquiv n f j))
    (TauCeti.finiteReflection_comp_toeplitz_comp_finiteReflection
      (continuousMatrixLpSymbol A i j) m)
  rw [ContinuousLinearMap.zeroExtendedFiniteSection_eq] at hs
  simp only [ContinuousLinearMap.comp_apply] at hs
  rw [← continuousMatrixLpSymbol_reflectedSymbol A i j] at hs
  simpa only [continuousToeplitz_apply, continuousMatrixLpSymbol_def, Matrix.of_apply] using hs

end FiniteSections

section WidomSilbermann

private def scalarReflect (a : C(UnitAddCircle, ℂ)) : C(UnitAddCircle, ℂ) :=
  ⟨fun t ↦ a (-t), a.continuous.comp continuous_neg⟩

private lemma tsum_int_eq_add_negSucc {g : ℤ → ℂ} (hg : Summable g) :
    ∑' z : ℤ, g z = (∑' r : ℕ, g (r : ℤ)) + ∑' k : ℕ, g (Int.negSucc k) := by
  let s : Set ℤ := {z : ℤ | (0 : ℤ) ≤ z}
  have hsplit := ((hg.subtype (· ∈ s)).tsum_add_tsum_compl (hg.subtype (· ∈ sᶜ))).symm
  let e₁ : ℕ ≃ ↥s :=
    { toFun := fun r ↦ ⟨(r : ℤ), Int.natCast_nonneg r⟩, invFun := fun x ↦ x.val.toNat,
      left_inv := fun r ↦ by simp,
      right_inv := fun x ↦ Subtype.ext (Int.toNat_of_nonneg x.property) }
  let e₂ : ℕ ≃ ↥sᶜ :=
    { toFun := fun k ↦ ⟨Int.negSucc k, by simp [s]⟩,
      invFun := fun x ↦ match x.val with | Int.ofNat _ => 0 | Int.negSucc k => k,
      left_inv := fun _ ↦ rfl,
      right_inv := fun ⟨z, hz⟩ ↦ Subtype.ext <| by
        cases z with | ofNat a => exact False.elim (hz (Int.natCast_nonneg a)) | negSucc _ => rfl }
  have h1 : (∑' x : ↥s, g x) = ∑' r : ℕ, g (r : ℤ) := (e₁.tsum_eq (fun x : ↥s ↦ g x)).symm
  have h2 : (∑' x : ↥sᶜ, g x) = ∑' k : ℕ, g (Int.negSucc k) :=
    (e₂.tsum_eq (fun x : ↥sᶜ ↦ g x)).symm
  rw [hsplit, h1, h2]

private lemma scalar_widom_LHS (a b : C(UnitAddCircle, ℂ)) (m : ℕ) {i j : ℕ}
    (hi : i < m + 1) (hj : j < m + 1) :
    ⟪hardyBasis i, (hardyBasis.finiteProjection m ∘L continuousToeplitz a ∘L
        (ContinuousLinearMap.id ℂ HardySpace - hardyBasis.finiteProjection m) ∘L
        continuousToeplitz b ∘L hardyBasis.finiteProjection m) (hardyBasis j)⟫_ℂ =
      ∑' k : ℕ, AddCircle.fourierCoeff (a : UnitAddCircle → ℂ) ((i : ℤ) - ((m + 1 + k : ℕ) : ℤ)) *
        AddCircle.fourierCoeff (b : UnitAddCircle → ℂ) (((m + 1 + k : ℕ) : ℤ) - j) := by
  let Qm := ContinuousLinearMap.id ℂ HardySpace - hardyBasis.finiteProjection m
  have hPi : hardyBasis.finiteProjection m (hardyBasis i) = hardyBasis i := by simp [hi]
  have hPj : hardyBasis.finiteProjection m (hardyBasis j) = hardyBasis j := by simp [hj]
  simp only [ContinuousLinearMap.comp_apply]
  rw [← ContinuousLinearMap.adjoint_inner_left (hardyBasis.finiteProjection m),
    hardyBasis.adjoint_finiteProjection, hPi, hPj,
    ← ContinuousLinearMap.adjoint_inner_left (continuousToeplitz a),
    ← hardyBasis.tsum_inner_mul_inner ((continuousToeplitz a).adjoint (hardyBasis i))
      (Qm (continuousToeplitz b (hardyBasis j)))]
  have hterm (r : ℕ) :
      ⟪(continuousToeplitz a).adjoint (hardyBasis i), hardyBasis r⟫_ℂ *
        ⟪hardyBasis r, Qm (continuousToeplitz b (hardyBasis j))⟫_ℂ =
      if m + 1 ≤ r then AddCircle.fourierCoeff (a : UnitAddCircle → ℂ) ((i : ℤ) - r) *
        AddCircle.fourierCoeff (b : UnitAddCircle → ℂ) ((r : ℤ) - j) else 0 := by
    rw [ContinuousLinearMap.adjoint_inner_left]
    have h1 : ⟪hardyBasis i, continuousToeplitz a (hardyBasis r)⟫_ℂ =
        AddCircle.fourierCoeff (a : UnitAddCircle → ℂ) ((i : ℤ) - r) := by
      rw [continuousToeplitz_apply, inner_hardyBasis_toeplitz_hardyBasis]
      exact congrFun (AddCircle.fourierCoeff_congr_ae
        (ContinuousMap.coeFn_toLp (p := ∞) (𝕜 := ℂ) _ a)) _
    have h2 : ⟪hardyBasis r, Qm (continuousToeplitz b (hardyBasis j))⟫_ℂ =
        if m + 1 ≤ r then AddCircle.fourierCoeff (b : UnitAddCircle → ℂ) ((r : ℤ) - j) else 0 := by
      simp only [Qm, sub_apply, ContinuousLinearMap.id_apply, inner_sub_right,
        ← ContinuousLinearMap.adjoint_inner_left (hardyBasis.finiteProjection m),
        hardyBasis.adjoint_finiteProjection, hardyBasis.finiteProjection_basis]
      by_cases hr : r < m + 1
      · simp [hr, not_le.mpr hr]
      · simp only [hr, ite_false, inner_zero_left, sub_zero, show m + 1 ≤ r by omega, ite_true]
        rw [continuousToeplitz_apply, inner_hardyBasis_toeplitz_hardyBasis]
        exact congrFun (AddCircle.fourierCoeff_congr_ae
          (ContinuousMap.coeFn_toLp (p := ∞) (𝕜 := ℂ) _ b)) _
    rw [h1, h2]; split_ifs <;> simp
  simp_rw [hterm]
  have hs : Summable fun r : ℕ ↦ if m + 1 ≤ r then
      AddCircle.fourierCoeff (a : UnitAddCircle → ℂ) ((i : ℤ) - r) *
        AddCircle.fourierCoeff (b : UnitAddCircle → ℂ) ((r : ℤ) - j) else 0 := by
    simpa only [hterm] using hardyBasis.summable_inner_mul_inner
      ((continuousToeplitz a).adjoint (hardyBasis i)) (Qm (continuousToeplitz b (hardyBasis j)))
  have hsh := (hasSum_nat_add_iff' (m + 1) (f := fun r : ℕ ↦ if m + 1 ≤ r then
      AddCircle.fourierCoeff (a : UnitAddCircle → ℂ) ((i : ℤ) - r) *
        AddCircle.fourierCoeff (b : UnitAddCircle → ℂ) ((r : ℤ) - j) else 0)).mpr hs.hasSum
  have hpre : ∑ r ∈ Finset.range (m + 1), (if m + 1 ≤ r then
      AddCircle.fourierCoeff (a : UnitAddCircle → ℂ) ((i : ℤ) - r) *
        AddCircle.fourierCoeff (b : UnitAddCircle → ℂ) ((r : ℤ) - j) else 0) = 0 :=
    Finset.sum_eq_zero fun r hr ↦ by simp [not_le.mpr (Finset.mem_range.mp hr)]
  rw [hpre, sub_zero] at hsh
  exact (hsh.congr_fun fun k ↦ by simp [Nat.add_comm k (m + 1)]).tsum_eq.symm

private lemma scalar_widom_RHS (a b : C(UnitAddCircle, ℂ)) (m : ℕ) {i j : ℕ}
    (hi : i < m + 1) (hj : j < m + 1) :
    ⟪hardyBasis i, (hardyBasis.finiteReflection m ∘L
        (continuousToeplitz (scalarReflect a * scalarReflect b) -
          continuousToeplitz (scalarReflect a) ∘L continuousToeplitz (scalarReflect b)) ∘L
        hardyBasis.finiteReflection m) (hardyBasis j)⟫_ℂ =
      ∑' k : ℕ, AddCircle.fourierCoeff (a : UnitAddCircle → ℂ) ((i : ℤ) - ((m + 1 + k : ℕ) : ℤ)) *
        AddCircle.fourierCoeff (b : UnitAddCircle → ℂ) (((m + 1 + k : ℕ) : ℤ) - j) := by
  have hWi : hardyBasis.finiteReflection m (hardyBasis i) = hardyBasis (m - i) := by
    simpa [Fin.rev] using hardyBasis.finiteReflection_basis m ⟨i, hi⟩
  have hWj : hardyBasis.finiteReflection m (hardyBasis j) = hardyBasis (m - j) := by
    simpa [Fin.rev] using hardyBasis.finiteReflection_basis m ⟨j, hj⟩
  simp only [ContinuousLinearMap.comp_apply]
  rw [← ContinuousLinearMap.adjoint_inner_left (hardyBasis.finiteReflection m),
    hardyBasis.adjoint_finiteReflection, hWi, hWj]
  simp only [sub_apply, ContinuousLinearMap.comp_apply, inner_sub_right]
  let μ := AddCircle.haarAddCircle (T := 1)
  let aTilLp := ContinuousMap.toLp (E := ℂ) ∞ μ ℂ (scalarReflect a)
  let bTilLp := ContinuousMap.toLp (E := ℂ) ∞ μ ℂ (scalarReflect b)
  let u : Lp ℂ 2 μ := (star aTilLp) • AddCircle.fourierBasis (T := 1) ((m - i : ℕ) : ℤ)
  let v : Lp ℂ 2 μ := bTilLp • AddCircle.fourierBasis (T := 1) ((m - j : ℕ) : ℤ)
  let g : ℤ → ℂ := fun s ↦ AddCircle.fourierCoeff (a : UnitAddCircle → ℂ) (s - ((m - i : ℕ) : ℤ)) *
    AddCircle.fourierCoeff (b : UnitAddCircle → ℂ) (((m - j : ℕ) : ℤ) - s)
  have ha_til (k : ℤ) : AddCircle.fourierCoeff (scalarReflect a : UnitAddCircle → ℂ) k =
      AddCircle.fourierCoeff (a : UnitAddCircle → ℂ) (-k) := TauCeti.fourierCoeff_comp_neg _ k
  have hb_til (k : ℤ) : AddCircle.fourierCoeff (scalarReflect b : UnitAddCircle → ℂ) k =
      AddCircle.fourierCoeff (b : UnitAddCircle → ℂ) (-k) := TauCeti.fourierCoeff_comp_neg _ k
  have hterm_s (s : ℤ) : ⟪u, AddCircle.fourierBasis (T := 1) s⟫_ℂ *
      ⟪AddCircle.fourierBasis (T := 1) s, v⟫_ℂ = g s := by
    have hu_s : ⟪u, AddCircle.fourierBasis (T := 1) s⟫_ℂ =
        AddCircle.fourierCoeff (a : UnitAddCircle → ℂ) (s - ((m - i : ℕ) : ℤ)) := by
      rw [← inner_conj_symm, ← (AddCircle.fourierBasis (T := 1)).repr_apply_apply,
        AddCircle.fourierBasis_repr]
      change star (AddCircle.fourierCoeff ((star aTilLp) •
        AddCircle.fourierBasis (T := 1) ((m - i : ℕ) : ℤ) : Lp ℂ 2 μ) s) = _
      rw [TauCeti.fourierCoeff_smul_fourierBasis, Lp.fourierCoeff_star]
      change starRingEnd ℂ (starRingEnd ℂ (AddCircle.fourierCoeff (aTilLp : UnitAddCircle → ℂ)
        (-(s - ((m - i : ℕ) : ℤ))))) = _
      rw [starRingEnd_self_apply, congrFun (AddCircle.fourierCoeff_congr_ae
        (ContinuousMap.coeFn_toLp (p := ∞) (𝕜 := ℂ) μ (scalarReflect a))) _, ha_til, neg_neg]
    have hv_s : ⟪AddCircle.fourierBasis (T := 1) s, v⟫_ℂ =
        AddCircle.fourierCoeff (b : UnitAddCircle → ℂ) (((m - j : ℕ) : ℤ) - s) := by
      rw [← (AddCircle.fourierBasis (T := 1)).repr_apply_apply, AddCircle.fourierBasis_repr]
      change AddCircle.fourierCoeff
        (bTilLp • AddCircle.fourierBasis (T := 1) ((m - j : ℕ) : ℤ) : Lp ℂ 2 μ) s = _
      rw [TauCeti.fourierCoeff_smul_fourierBasis, congrFun (AddCircle.fourierCoeff_congr_ae
        (ContinuousMap.coeFn_toLp (p := ∞) (𝕜 := ℂ) μ (scalarReflect b))) _, hb_til]
      ring_nf
    rw [hu_s, hv_s]
  have hg_sum : Summable g := by
    simpa only [hterm_s] using (AddCircle.fourierBasis (T := 1)).summable_inner_mul_inner u v
  have htot : ⟪hardyBasis (m - i), continuousToeplitz (scalarReflect a * scalarReflect b)
      (hardyBasis (m - j))⟫_ℂ = ∑' s : ℤ, g s := by
    have huv : ⟪hardyBasis (m - i), continuousToeplitz (scalarReflect a * scalarReflect b)
        (hardyBasis (m - j))⟫_ℂ = ⟪u, v⟫_ℂ := by
      rw [continuousToeplitz_apply, inner_toeplitz_apply, coe_hardyBasis, coe_hardyBasis,
        L2.inner_def, L2.inner_def]
      refine integral_congr_ae ?_
      filter_upwards [
        Lp.coeFn_lpSMul (r := 2) (ContinuousMap.toLp (E := ℂ) ∞ μ ℂ
          (scalarReflect a * scalarReflect b))
          (AddCircle.fourierBasis (T := 1) ((m - j : ℕ) : ℤ)),
        ContinuousMap.coeFn_toLp (p := ∞) (𝕜 := ℂ) μ (scalarReflect a * scalarReflect b),
        Lp.coeFn_lpSMul (r := 2) (star aTilLp)
          (AddCircle.fourierBasis (T := 1) ((m - i : ℕ) : ℤ)),
        Lp.coeFn_star aTilLp, ContinuousMap.coeFn_toLp (p := ∞) (𝕜 := ℂ) μ (scalarReflect a),
        Lp.coeFn_lpSMul (r := 2) bTilLp (AddCircle.fourierBasis (T := 1) ((m - j : ℕ) : ℤ)),
        ContinuousMap.coeFn_toLp (p := ∞) (𝕜 := ℂ) μ (scalarReflect b)] with t h1 h2 h3 h4 h5 h6 h7
      rw [h1, h3, h6, Pi.smul_apply', Pi.smul_apply', Pi.smul_apply', smul_eq_mul, smul_eq_mul,
        smul_eq_mul, h2, h4, Pi.star_apply, h5, h7, mul_apply, RCLike.inner_apply,
        RCLike.inner_apply, RCLike.star_def, map_mul, starRingEnd_self_apply]; ring
    rw [huv, ← (AddCircle.fourierBasis (T := 1)).tsum_inner_mul_inner u v]
    exact tsum_congr hterm_s
  have hcomp : ⟪hardyBasis (m - i), continuousToeplitz (scalarReflect a)
      (continuousToeplitz (scalarReflect b) (hardyBasis (m - j)))⟫_ℂ = ∑' r : ℕ, g (r : ℤ) := by
    rw [← ContinuousLinearMap.adjoint_inner_left (continuousToeplitz (scalarReflect a)),
      ← hardyBasis.tsum_inner_mul_inner]; refine tsum_congr fun r ↦ ?_
    rw [ContinuousLinearMap.adjoint_inner_left, continuousToeplitz_apply, continuousToeplitz_apply,
      inner_hardyBasis_toeplitz_hardyBasis, inner_hardyBasis_toeplitz_hardyBasis,
      congrFun (AddCircle.fourierCoeff_congr_ae
        (ContinuousMap.coeFn_toLp (p := ∞) (𝕜 := ℂ) μ (scalarReflect a))) _,
      congrFun (AddCircle.fourierCoeff_congr_ae
        (ContinuousMap.coeFn_toLp (p := ∞) (𝕜 := ℂ) μ (scalarReflect b))) _, ha_til, hb_til]
    simp [g, neg_sub]
  rw [htot, hcomp, tsum_int_eq_add_negSucc hg_sum, add_sub_cancel_left]
  refine tsum_congr fun k ↦ ?_
  have hidx1 : Int.negSucc k - ((m - i : ℕ) : ℤ) = (i : ℤ) - ((m + 1 + k : ℕ) : ℤ) := by omega
  have hidx2 : ((m - j : ℕ) : ℤ) - Int.negSucc k = ((m + 1 + k : ℕ) : ℤ) - j := by omega
  simp only [g, hidx1, hidx2]

private lemma scalar_widom_silbermann (a b : C(UnitAddCircle, ℂ)) (m : ℕ) :
    hardyBasis.finiteProjection m ∘L continuousToeplitz (a * b) ∘L hardyBasis.finiteProjection m -
      (hardyBasis.finiteProjection m ∘L continuousToeplitz a ∘L hardyBasis.finiteProjection m) ∘L
        (hardyBasis.finiteProjection m ∘L continuousToeplitz b ∘L hardyBasis.finiteProjection m) =
      hardyBasis.finiteProjection m ∘L
        (continuousToeplitz (a * b) - continuousToeplitz a ∘L continuousToeplitz b) ∘L
        hardyBasis.finiteProjection m +
      hardyBasis.finiteReflection m ∘L
        (continuousToeplitz (scalarReflect a * scalarReflect b) -
          continuousToeplitz (scalarReflect a) ∘L continuousToeplitz (scalarReflect b)) ∘L
        hardyBasis.finiteReflection m := by
  let Qm := ContinuousLinearMap.id ℂ HardySpace - hardyBasis.finiteProjection m
  have hL :
      hardyBasis.finiteProjection m ∘L continuousToeplitz (a * b) ∘L hardyBasis.finiteProjection m -
        (hardyBasis.finiteProjection m ∘L continuousToeplitz a ∘L hardyBasis.finiteProjection m) ∘L
          (hardyBasis.finiteProjection m ∘L continuousToeplitz b ∘L hardyBasis.finiteProjection m) =
        hardyBasis.finiteProjection m ∘L
          (continuousToeplitz (a * b) - continuousToeplitz a ∘L continuousToeplitz b) ∘L
          hardyBasis.finiteProjection m +
        hardyBasis.finiteProjection m ∘L continuousToeplitz a ∘L Qm ∘L
          continuousToeplitz b ∘L hardyBasis.finiteProjection m := by
    ext x : 1
    simp only [sub_apply, add_apply, ContinuousLinearMap.comp_apply, Qm,
      ContinuousLinearMap.id_apply, map_sub]
    have hp (y : HardySpace) : hardyBasis.finiteProjection m (hardyBasis.finiteProjection m y) =
        hardyBasis.finiteProjection m y :=
      DFunLike.congr_fun (hardyBasis.finiteProjection_comp_self m) y
    rw [hp]; abel
  rw [hL]; congr 1
  apply hardyBasis.ext_inner_apply hardyBasis; intro i j
  by_cases hi : i < m + 1
  · by_cases hj : j < m + 1
    · exact (scalar_widom_LHS a b m hi hj).trans (scalar_widom_RHS a b m hi hj).symm
    · have hpj : hardyBasis.finiteProjection m (hardyBasis j) = 0 := by simp [hj]
      have hwj : hardyBasis.finiteReflection m (hardyBasis j) = 0 :=
        hardyBasis.finiteReflection_basis_eq_zero m (by omega)
      simp only [ContinuousLinearMap.comp_apply, hpj, hwj, map_zero, inner_zero_right]
  · have hpi : (hardyBasis.finiteProjection m).adjoint (hardyBasis i) = 0 := by
      rw [hardyBasis.adjoint_finiteProjection]; simp [hi]
    have hwi : (hardyBasis.finiteReflection m).adjoint (hardyBasis i) = 0 := by
      rw [hardyBasis.adjoint_finiteReflection]
      exact hardyBasis.finiteReflection_basis_eq_zero m (by omega)
    simp only [ContinuousLinearMap.comp_apply,
      ← ContinuousLinearMap.adjoint_inner_left (hardyBasis.finiteProjection m), hpi,
      ← ContinuousLinearMap.adjoint_inner_left (hardyBasis.finiteReflection m), hwi,
      inner_zero_left]

private lemma vecHardy_sub_apply {n : ℕ}
    (f g : VecHardySpace (EuclideanSpace ℂ (Fin n))) (i : Fin n) :
    vecHardyFinEquiv n (f - g) i = vecHardyFinEquiv n f i - vecHardyFinEquiv n g i :=
  congrArg (fun x : lp (fun _ : Fin n ↦ HardySpace) 2 ↦ x i) (map_sub (vecHardyFinEquiv n) f g)

private lemma vecHardy_add_apply {n : ℕ}
    (f g : VecHardySpace (EuclideanSpace ℂ (Fin n))) (i : Fin n) :
    vecHardyFinEquiv n (f + g) i = vecHardyFinEquiv n f i + vecHardyFinEquiv n g i :=
  congrArg (fun x : lp (fun _ : Fin n ↦ HardySpace) 2 ↦ x i) (map_add (vecHardyFinEquiv n) f g)

private lemma vecHardyFinEquiv_blockDiag_toeplitz_blockDiag {n : ℕ}
    (S : HardySpace →L[ℂ] HardySpace) (A : C(UnitAddCircle, Matrix (Fin n) (Fin n) ℂ))
    (x : VecHardySpace (EuclideanSpace ℂ (Fin n))) (i : Fin n) :
    vecHardyFinEquiv n ((blockDiagOp n S ∘L continuousBlockToeplitz A ∘L blockDiagOp n S) x) i =
      ∑ j : Fin n, (S ∘L continuousToeplitz (continuousMatrixEntry A i j) ∘L S)
        (vecHardyFinEquiv n x j) := by
  simp only [ContinuousLinearMap.comp_apply, vecHardyFinEquiv_blockDiagOp,
    vecHardyFinEquiv_continuousBlockToeplitz_apply, map_sum]

private lemma vecHardyFinEquiv_blockDiag_toeplitz_mul_blockDiag {n : ℕ}
    (S : HardySpace →L[ℂ] HardySpace) (A B : C(UnitAddCircle, Matrix (Fin n) (Fin n) ℂ))
    (x : VecHardySpace (EuclideanSpace ℂ (Fin n))) (i : Fin n) :
    vecHardyFinEquiv n ((blockDiagOp n S ∘L
        continuousBlockToeplitz (A * B) ∘L blockDiagOp n S) x) i =
      ∑ k : Fin n, ∑ j : Fin n,
        (S ∘L continuousToeplitz (continuousMatrixEntry A i k * continuousMatrixEntry B k j) ∘L S)
          (vecHardyFinEquiv n x j) := by
  rw [vecHardyFinEquiv_blockDiag_toeplitz_blockDiag]
  have hterm (j : Fin n) : (S ∘L continuousToeplitz (continuousMatrixEntry (A * B) i j) ∘L S)
        (vecHardyFinEquiv n x j) = ∑ k : Fin n, (S ∘L continuousToeplitz
          (continuousMatrixEntry A i k * continuousMatrixEntry B k j) ∘L S)
        (vecHardyFinEquiv n x j) := by
    simp only [ContinuousLinearMap.comp_apply, continuousMatrixEntry_mul, map_sum, sum_apply]
  simp_rw [hterm]; exact Finset.sum_comm

private lemma vecHardyFinEquiv_blockDiag_toeplitz_comp_toeplitz_blockDiag {n : ℕ}
    (S : HardySpace →L[ℂ] HardySpace) (A B : C(UnitAddCircle, Matrix (Fin n) (Fin n) ℂ))
    (x : VecHardySpace (EuclideanSpace ℂ (Fin n))) (i : Fin n) :
    vecHardyFinEquiv n ((blockDiagOp n S ∘L
        (continuousBlockToeplitz A ∘L continuousBlockToeplitz B) ∘L blockDiagOp n S) x) i =
      ∑ k : Fin n, ∑ j : Fin n, (S ∘L continuousToeplitz (continuousMatrixEntry A i k) ∘L
          continuousToeplitz (continuousMatrixEntry B k j) ∘L S) (vecHardyFinEquiv n x j) := by
  rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.comp_apply, vecHardyFinEquiv_blockDiagOp,
    vecHardyFinEquiv_continuousBlockToeplitz_apply, map_sum S]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [vecHardyFinEquiv_continuousBlockToeplitz_apply,
    map_sum (continuousToeplitz (continuousMatrixEntry A i k)), map_sum S]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [vecHardyFinEquiv_blockDiagOp]; rfl

private lemma vecHardy_blockDiag_toeplitz_sub_apply {n : ℕ} (S : HardySpace →L[ℂ] HardySpace)
    (A B : C(UnitAddCircle, Matrix (Fin n) (Fin n) ℂ))
    (x : VecHardySpace (EuclideanSpace ℂ (Fin n))) (i : Fin n) :
    vecHardyFinEquiv n ((blockDiagOp n S ∘L (continuousBlockToeplitz (A * B) -
          continuousBlockToeplitz A ∘L continuousBlockToeplitz B) ∘L blockDiagOp n S) x) i =
      ∑ k : Fin n, ∑ j : Fin n,
        (S ∘L (continuousToeplitz (continuousMatrixEntry A i k * continuousMatrixEntry B k j) -
          continuousToeplitz (continuousMatrixEntry A i k) ∘L
          continuousToeplitz (continuousMatrixEntry B k j)) ∘L S) (vecHardyFinEquiv n x j) := by
  have hsub : blockDiagOp n S ∘L (continuousBlockToeplitz (A * B) -
      continuousBlockToeplitz A ∘L continuousBlockToeplitz B) ∘L blockDiagOp n S =
      blockDiagOp n S ∘L continuousBlockToeplitz (A * B) ∘L blockDiagOp n S -
      blockDiagOp n S ∘L (continuousBlockToeplitz A ∘L continuousBlockToeplitz B) ∘L
        blockDiagOp n S := by
    ext y : 1; simp [ContinuousLinearMap.comp_apply]
  rw [hsub, sub_apply, vecHardy_sub_apply, vecHardyFinEquiv_blockDiag_toeplitz_mul_blockDiag,
    vecHardyFinEquiv_blockDiag_toeplitz_comp_toeplitz_blockDiag, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp only [ContinuousLinearMap.comp_apply, sub_apply, map_sub]

private lemma scalar_widom_silbermann_mat {n : ℕ}
    (A B : C(UnitAddCircle, Matrix (Fin n) (Fin n) ℂ)) (m : ℕ) (i k j : Fin n) :
    hardyBasis.finiteProjection m ∘L
        continuousToeplitz (continuousMatrixEntry A i k * continuousMatrixEntry B k j) ∘L
        hardyBasis.finiteProjection m -
      (hardyBasis.finiteProjection m ∘L continuousToeplitz (continuousMatrixEntry A i k) ∘L
        hardyBasis.finiteProjection m) ∘L (hardyBasis.finiteProjection m ∘L
        continuousToeplitz (continuousMatrixEntry B k j) ∘L hardyBasis.finiteProjection m) =
      hardyBasis.finiteProjection m ∘L (continuousToeplitz
        (continuousMatrixEntry A i k * continuousMatrixEntry B k j) -
          continuousToeplitz (continuousMatrixEntry A i k) ∘L
          continuousToeplitz (continuousMatrixEntry B k j)) ∘L hardyBasis.finiteProjection m +
      hardyBasis.finiteReflection m ∘L (continuousToeplitz
        (continuousMatrixEntry (reflectedSymbol A) i k *
          continuousMatrixEntry (reflectedSymbol B) k j) -
          continuousToeplitz (continuousMatrixEntry (reflectedSymbol A) i k) ∘L
          continuousToeplitz (continuousMatrixEntry (reflectedSymbol B) k j)) ∘L
        hardyBasis.finiteReflection m := by
  have hs := scalar_widom_silbermann (continuousMatrixEntry A i k) (continuousMatrixEntry B k j) m
  have hae : scalarReflect (continuousMatrixEntry A i k) =
      continuousMatrixEntry (reflectedSymbol A) i k := ContinuousMap.ext fun _ ↦ rfl
  have hbe : scalarReflect (continuousMatrixEntry B k j) =
      continuousMatrixEntry (reflectedSymbol B) k j := ContinuousMap.ext fun _ ↦ rfl
  rwa [hae, hbe] at hs

private lemma vecHardy_blockFinite_comp_apply {n : ℕ}
    (A B : C(UnitAddCircle, Matrix (Fin n) (Fin n) ℂ)) (m : ℕ)
    (x : VecHardySpace (EuclideanSpace ℂ (Fin n))) (i : Fin n) :
    vecHardyFinEquiv n (((blockFiniteProjection n m ∘L continuousBlockToeplitz A ∘L
      blockFiniteProjection n m) ∘L (blockFiniteProjection n m ∘L continuousBlockToeplitz B ∘L
      blockFiniteProjection n m)) x) i =
      ∑ k : Fin n, ∑ j : Fin n, ((hardyBasis.finiteProjection m ∘L
          continuousToeplitz (continuousMatrixEntry A i k) ∘L hardyBasis.finiteProjection m) ∘L
          (hardyBasis.finiteProjection m ∘L continuousToeplitz (continuousMatrixEntry B k j) ∘L
          hardyBasis.finiteProjection m)) (vecHardyFinEquiv n x j) := by
  rw [ContinuousLinearMap.comp_apply, blockFiniteProjection_def,
    vecHardyFinEquiv_blockDiag_toeplitz_blockDiag]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [vecHardyFinEquiv_blockDiag_toeplitz_blockDiag, map_sum]
  exact Finset.sum_congr rfl fun j _ ↦ (ContinuousLinearMap.comp_apply _ _ _).symm

private lemma widom_silbermann_blockFiniteProjection_coord {n : ℕ}
    (A B : C(UnitAddCircle, Matrix (Fin n) (Fin n) ℂ)) (m : ℕ)
    (x : VecHardySpace (EuclideanSpace ℂ (Fin n))) (i : Fin n) :
    vecHardyFinEquiv n ((blockFiniteProjection n m ∘L continuousBlockToeplitz (A * B) ∘L
        blockFiniteProjection n m -
      (blockFiniteProjection n m ∘L continuousBlockToeplitz A ∘L blockFiniteProjection n m) ∘L
        (blockFiniteProjection n m ∘L continuousBlockToeplitz B ∘L
          blockFiniteProjection n m)) x) i =
      vecHardyFinEquiv n ((blockFiniteProjection n m ∘L (continuousBlockToeplitz (A * B) -
            continuousBlockToeplitz A ∘L continuousBlockToeplitz B) ∘L
          blockFiniteProjection n m +
        blockFiniteReflection n m ∘L (continuousBlockToeplitz
            (reflectedSymbol A * reflectedSymbol B) -
            continuousBlockToeplitz (reflectedSymbol A) ∘L
              continuousBlockToeplitz (reflectedSymbol B)) ∘L
          blockFiniteReflection n m) x) i := by
  have hL : vecHardyFinEquiv n ((blockFiniteProjection n m ∘L continuousBlockToeplitz (A * B) ∘L
        blockFiniteProjection n m -
      (blockFiniteProjection n m ∘L continuousBlockToeplitz A ∘L blockFiniteProjection n m) ∘L
        (blockFiniteProjection n m ∘L continuousBlockToeplitz B ∘L
          blockFiniteProjection n m)) x) i =
      (∑ k : Fin n, ∑ j : Fin n, (hardyBasis.finiteProjection m ∘L
          continuousToeplitz (continuousMatrixEntry A i k * continuousMatrixEntry B k j) ∘L
          hardyBasis.finiteProjection m) (vecHardyFinEquiv n x j)) -
      (∑ k : Fin n, ∑ j : Fin n, ((hardyBasis.finiteProjection m ∘L
            continuousToeplitz (continuousMatrixEntry A i k) ∘L hardyBasis.finiteProjection m) ∘L
          (hardyBasis.finiteProjection m ∘L continuousToeplitz (continuousMatrixEntry B k j) ∘L
            hardyBasis.finiteProjection m)) (vecHardyFinEquiv n x j)) := by
    rw [sub_apply, vecHardy_sub_apply]
    exact congrArg₂ (· - ·) (vecHardyFinEquiv_blockDiag_toeplitz_mul_blockDiag
      (hardyBasis.finiteProjection m) A B x i) (vecHardy_blockFinite_comp_apply A B m x i)
  have hR : vecHardyFinEquiv n ((blockFiniteProjection n m ∘L (continuousBlockToeplitz (A * B) -
            continuousBlockToeplitz A ∘L continuousBlockToeplitz B) ∘L
          blockFiniteProjection n m +
        blockFiniteReflection n m ∘L (continuousBlockToeplitz
            (reflectedSymbol A * reflectedSymbol B) -
            continuousBlockToeplitz (reflectedSymbol A) ∘L
              continuousBlockToeplitz (reflectedSymbol B)) ∘L
          blockFiniteReflection n m) x) i =
      (∑ k : Fin n, ∑ j : Fin n, (hardyBasis.finiteProjection m ∘L
          (continuousToeplitz (continuousMatrixEntry A i k * continuousMatrixEntry B k j) -
            continuousToeplitz (continuousMatrixEntry A i k) ∘L
            continuousToeplitz (continuousMatrixEntry B k j)) ∘L hardyBasis.finiteProjection m)
          (vecHardyFinEquiv n x j)) +
      (∑ k : Fin n, ∑ j : Fin n, (hardyBasis.finiteReflection m ∘L (continuousToeplitz
            (continuousMatrixEntry (reflectedSymbol A) i k *
              continuousMatrixEntry (reflectedSymbol B) k j) -
            continuousToeplitz (continuousMatrixEntry (reflectedSymbol A) i k) ∘L
            continuousToeplitz (continuousMatrixEntry (reflectedSymbol B) k j)) ∘L
          hardyBasis.finiteReflection m) (vecHardyFinEquiv n x j)) := by
    rw [add_apply, vecHardy_add_apply]
    exact congrArg₂ (· + ·)
      (vecHardy_blockDiag_toeplitz_sub_apply (hardyBasis.finiteProjection m) A B x i)
      (vecHardy_blockDiag_toeplitz_sub_apply (hardyBasis.finiteReflection m)
        (reflectedSymbol A) (reflectedSymbol B) x i)
  refine hL.trans (Eq.trans ?_ hR.symm)
  rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hs := congrArg (fun T : HardySpace →L[ℂ] HardySpace ↦ T (vecHardyFinEquiv n x j))
    (scalar_widom_silbermann_mat A B m i k j)
  rwa [sub_apply, add_apply] at hs

/-- **Exact Widom--Silbermann block finite-section product formula**:
`P_m T_{AB} P_m - (P_m T_A P_m)(P_m T_B P_m) =`
`  P_m (T_{AB} - T_A T_B) P_m +`
`  W_m (T_{\widetilde{A}\widetilde{B}} - T_{\widetilde{A}} T_{\widetilde{B}}) W_m`. -/
theorem widom_silbermann_blockFiniteProjection {n : ℕ}
    (A B : C(UnitAddCircle, Matrix (Fin n) (Fin n) ℂ)) (m : ℕ) :
    blockFiniteProjection n m ∘L continuousBlockToeplitz (A * B) ∘L blockFiniteProjection n m -
      (blockFiniteProjection n m ∘L continuousBlockToeplitz A ∘L blockFiniteProjection n m) ∘L
        (blockFiniteProjection n m ∘L continuousBlockToeplitz B ∘L
          blockFiniteProjection n m) =
      blockFiniteProjection n m ∘L
        (continuousBlockToeplitz (A * B) -
          continuousBlockToeplitz A ∘L continuousBlockToeplitz B) ∘L
        blockFiniteProjection n m +
      blockFiniteReflection n m ∘L
        (continuousBlockToeplitz (reflectedSymbol A * reflectedSymbol B) -
          continuousBlockToeplitz (reflectedSymbol A) ∘L
            continuousBlockToeplitz (reflectedSymbol B)) ∘L
        blockFiniteReflection n m := by
  ext x : 1; apply (vecHardyFinEquiv n).injective; apply lp.ext; funext i
  exact widom_silbermann_blockFiniteProjection_coord A B m x i

end WidomSilbermann

end PaperLib.BlockToeplitz
