/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Geometry.Lorentzian.Basic
public import PaperLib.Geometry.PseudoRiemannian.Curvature
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Hom
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Trivial
public import TauCeti.Geometry.Manifold.VectorBundle.NondegenerateMetric.Musical

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.LinearAlgebra.Basis.SMul
import Mathlib.LinearAlgebra.QuadraticForm.Signature
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.LeviCivita.Nondegenerate.Existence
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.LeviCivita.Nondegenerate.Regularity
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Regularity
import TauCeti.Geometry.Manifold.VectorBundle.Hom.Basic
import TauCeti.Geometry.Manifold.VectorBundle.Hom.Complex
import TauCeti.Geometry.Manifold.VectorBundle.Hom.Prod
import TauCeti.Geometry.Manifold.VectorBundle.Hom.Splitting
import TauCeti.Geometry.Manifold.VectorBundle.Section.Extension
import TauCeti.Geometry.Manifold.VectorField.LieBracket
import TauCeti.Geometry.Manifold.VectorField.Regularity
import TauCeti.LinearAlgebra.BilinearForm.Orthogonal
import TauCeti.LinearAlgebra.QuadraticForm.OrthogonalBasis
import TauCeti.LinearAlgebra.QuadraticForm.Radical
import TauCeti.LinearAlgebra.QuadraticForm.Real

/-!
# Flatness of Ricci-Flat 4-Manifolds Admitting a Non-Null Parallel Field

On a four-dimensional pseudo-Riemannian manifold `(M, g)` (of arbitrary signature, and in
particular on a four-dimensional Lorentzian spacetime), if `(M, g)` is Ricci-flat and admits a
parallel non-null vector field or a parallel nowhere-null 1-form, then `(M, g)` is flat: its
Riemann curvature tensor vanishes identically.

The argument proceeds in four steps:
1. **Weighted dimension-three algebraic curvature vanishing**
   (`LinearMap.eq_zero_of_weighted_sum_basis_eq_zero_of_card_eq_three`): a quadrilinear form on a
   rank-3 module over a commutative ring with `2` left-regular, antisymmetric in its first pair and
   last pair, whose weighted contraction `∑ i, ε i * T (b i) y z (b i)` against signs `ε i ^ 2 = 1`
   vanishes, must vanish identically.
2. **Algebraic orthogonal splitting along a non-null vector**
   (`LinearMap.BilinForm.IsSymm.exists_pseudoOrthonormal_basis_of_nonnull`): any non-null vector
   normalizes to unit self-pairing `±1` and complements its nondegenerate orthogonal hyperplane `W`,
   which carries a pseudo-orthonormal basis extending with the normalized vector to a
   pseudo-orthonormal basis of the tangent space.
3. **Parallel fields kill curvature along their direction and yield 4D flatness**
   (`CovariantDerivative.curvatureTensor_apply_parallel_eq_zero`, and in
   `TauCeti.Manifold.ContMDiffNondegenerateMetric`,
   `curvatureTensor_eq_zero_of_ricciTensor_eq_zero_of_parallel_vectorField`,
   `curvatureTensor_eq_zero_of_ricciTensor_eq_zero_of_parallel_oneForm`, plus the 2D helper without
   Ricci-flatness and 4D Lorentzian corollaries): metric compatibility and the pair symmetries
   force `g(R(a, b)c, d) = 0` whenever any argument lies along the parallel non-null direction; in
   dimension 4, `W` has dimension 3 and Ricci-flatness reduces to the weighted dimension-3
   vanishing theorem on `W`.
4. **Sharpness in dimension 5** (`PseudoRiemannian.ppWaveMetric5`): the 5D Lorentzian plane-wave
   metric `-2 du dv + (x² - y²) du² + dx² + dy² + dz²` on `Fin 5 → ℝ` has signature `(4, 1)`, is
   Ricci-flat, admits the parallel spacelike vector field `∂_z`, and has nonvanishing curvature.

## Main declarations

* `LinearMap.eq_zero_of_weighted_sum_basis_eq_zero_of_card_eq_three`: weighted algebraic
  dimension-3 curvature vanishing over any commutative ring with `IsLeftRegular (2 : R)`.
* `LinearMap.BilinForm.IsSymm.nondegenerate_restrict_orthogonal_span_singleton`,
  `LinearMap.BilinForm.IsSymm.exists_pseudoOrthonormal_basis_of_nonnull`: nondegenerate orthogonal
  splitting and pseudo-orthonormal basis extension from a non-null vector.
* `CovariantDerivative.curvatureTensor_apply_parallel_eq_zero`: a smooth parallel vector field
  near `x` lies in the kernel of `cov.curvatureTensor x u v`.
* Under `TauCeti.Manifold.ContMDiffNondegenerateMetric`:
  * `IsLeviCivitaConnection.apply_curvatureTensor_eq_zero_of_mem_span_parallel`:
    vanishing of `g(R(a, b)c, d)` when any argument lies in the span of a parallel vector field.
  * `curvatureTensor_eq_zero_of_finrank_eq_two_of_parallel_vectorField`:
    any 2-manifold with a non-null parallel vector field is flat.
  * `curvatureTensor_eq_zero_at_of_ricciTensor_eq_zero_of_parallel_vectorField`,
    `curvatureTensor_eq_zero_of_ricciTensor_eq_zero_of_parallel_vectorField`:
    pointwise and global flatness of Ricci-flat 4-manifolds with a parallel non-null vector field.
  * `IsMetricCompatible.apply_covariantDerivative_sharp_eq_hom`,
    `curvatureTensor_eq_zero_at_of_ricciTensor_eq_zero_of_parallel_oneForm`,
    `curvatureTensor_eq_zero_of_ricciTensor_eq_zero_of_parallel_oneForm`:
    compatibility of the sharp isomorphism with covariant differentiation and flatness for a
    parallel nowhere-null 1-form.
  * `curvatureTensor_eq_zero_of_lorentzian_ricciFlat_of_parallel_vectorField`,
    `curvatureTensor_eq_zero_of_lorentzian_ricciFlat_of_parallel_oneForm`:
    4D Lorentzian spacetime corollaries (`IsLorentzianMetric 3 g`).
* `PseudoRiemannian.ppWaveMetric5`, `PseudoRiemannian.isLorentzianMetric_ppWaveMetric5`,
  `PseudoRiemannian.ppWaveMetric5_ricciTensor_eq_zero`,
  `PseudoRiemannian.ppWaveMetric5_parallelVec5_isParallel`,
  `PseudoRiemannian.ppWaveMetric5_curvatureTensor_ne_zero`: 5D sharpness counterexample.

## References

* Sjors Heefer, *Berwald m-Kropina spaces of arbitrary signature: Metrizability and
  Ricci-flatness*, arXiv:2407.00094 (2024) (source licensed under CC BY 4.0).
-/

@[expose] public section

noncomputable section

/-! ### 1. Weighted Dimension-Three Algebraic Curvature Vanishing -/

namespace LinearMap

variable {R M ι : Type*} [CommRing R] [AddCommGroup M] [Module R M] [Fintype ι]

private theorem eq_zero_of_weighted_sum_fin_three
    (h2 : ∀ a : R, a + a = 0 → a = 0) (e : Module.Basis (Fin 3) R M)
    (w : Fin 3 → R) (hw : ∀ i, w i ^ 2 = 1)
    {T : M →ₗ[R] M →ₗ[R] M →ₗ[R] M →ₗ[R] R}
    (h₁ : ∀ x y z w, T x y z w = -T y x z w)
    (h₂ : ∀ x y z w, T x y z w = -T x y w z)
    (he : ∀ y z,
      w 0 * T (e 0) y z (e 0) + w 1 * T (e 1) y z (e 1) + w 2 * T (e 2) y z (e 2) = 0) :
    T = 0 := by
  have hd₁ : ∀ x z w, T x x z w = 0 := fun x z w ↦ h2 _ (by linear_combination h₁ x x z w)
  have hd₂ : ∀ x y z, T x y z z = 0 := fun x y z ↦ h2 _ (by linear_combination h₂ x y z z)
  have hs : ∀ x y, T x y y x = T y x x y := fun x y ↦ by
    linear_combination h₁ x y y x - h₂ y x y x
  have hcancel : ∀ (i : Fin 3) (a : R), w i * a = 0 → a = 0 := fun i a ha ↦ by
    calc a = w i ^ 2 * a := by rw [hw i, one_mul]
      _ = w i * (w i * a) := by ring
      _ = 0 := by rw [ha, mul_zero]
  have r₀ := he (e 0) (e 0)
  have r₁ := he (e 1) (e 1)
  have r₂ := he (e 2) (e 2)
  simp only [hd₁, mul_zero] at r₀ r₁ r₂
  have hs₀₁ : T (e 0) (e 1) (e 1) (e 0) = 0 := by
    have h01 : w 0 * (w 1 * T (e 0) (e 1) (e 1) (e 0)) = 0 := h2 _ <| by
      linear_combination w 0 * r₀ + w 1 * r₁ - w 2 * r₂ +
        w 0 * w 1 * hs (e 0) (e 1) + w 0 * w 2 * hs (e 0) (e 2) +
        w 1 * w 2 * hs (e 1) (e 2)
    exact hcancel 1 _ (hcancel 0 _ h01)
  have hs₀₂ : T (e 0) (e 2) (e 2) (e 0) = 0 := by
    have h02 : w 0 * (w 2 * T (e 0) (e 2) (e 2) (e 0)) = 0 := h2 _ <| by
      linear_combination w 0 * r₀ + w 2 * r₂ - w 1 * r₁ +
        w 0 * w 1 * hs (e 0) (e 1) + w 0 * w 2 * hs (e 0) (e 2) -
        w 1 * w 2 * hs (e 1) (e 2)
    exact hcancel 2 _ (hcancel 0 _ h02)
  have hs₁₂ : T (e 1) (e 2) (e 2) (e 1) = 0 :=
    hcancel 1 _ (by linear_combination r₂ - w 0 * hs₀₂)
  have hs₁₀ : T (e 1) (e 0) (e 0) (e 1) = 0 := by rw [← hs]; exact hs₀₁
  have hs₂₀ : T (e 2) (e 0) (e 0) (e 2) = 0 := by rw [← hs]; exact hs₀₂
  have hs₂₁ : T (e 2) (e 1) (e 1) (e 2) = 0 := by rw [← hs]; exact hs₁₂
  have hm₀₁ := he (e 0) (e 1)
  have hm₁₀ := he (e 1) (e 0)
  have hm₀₂ := he (e 0) (e 2)
  have hm₂₀ := he (e 2) (e 0)
  have hm₁₂ := he (e 1) (e 2)
  have hm₂₁ := he (e 2) (e 1)
  simp only [hd₁, hd₂, mul_zero, zero_add, add_zero] at hm₀₁ hm₁₀ hm₀₂ hm₂₀ hm₁₂ hm₂₁
  have m₀₁ : T (e 2) (e 0) (e 1) (e 2) = 0 := hcancel 2 _ hm₀₁
  have m₁₀ : T (e 2) (e 1) (e 0) (e 2) = 0 := hcancel 2 _ hm₁₀
  have m₀₂ : T (e 1) (e 0) (e 2) (e 1) = 0 := hcancel 1 _ hm₀₂
  have m₂₀ : T (e 1) (e 2) (e 0) (e 1) = 0 := hcancel 1 _ hm₂₀
  have m₁₂ : T (e 0) (e 1) (e 2) (e 0) = 0 := hcancel 0 _ hm₁₂
  have m₂₁ : T (e 0) (e 2) (e 1) (e 0) = 0 := hcancel 0 _ hm₂₁
  have hmix : ∀ k i j : Fin 3, T (e k) (e i) (e j) (e k) = 0 := by
    intro k i j
    fin_cases k <;> fin_cases i <;> fin_cases j <;>
      first
      | exact hd₁ _ _ _
      | exact hd₂ _ _ _
      | exact hs₀₁ | exact hs₀₂ | exact hs₁₂ | exact hs₁₀ | exact hs₂₀ | exact hs₂₁
      | exact m₀₁ | exact m₁₀ | exact m₀₂ | exact m₂₀ | exact m₁₂ | exact m₂₁
  refine e.ext fun i ↦ e.ext fun j ↦ e.ext fun k ↦ e.ext fun l ↦ ?_
  simp only [LinearMap.zero_apply]
  by_cases hij : i = j
  · subst hij; exact hd₁ _ _ _
  · by_cases hkl : k = l
    · subst hkl; exact hd₂ _ _ _
    · by_cases hik : i = k
      · subst hik; rw [h₂, neg_eq_zero]; exact hmix i j l
      · by_cases hil : i = l
        · subst hil; exact hmix i j k
        · by_cases hjk : j = k
          · subst hjk; rw [h₁, h₂, neg_neg]; exact hmix j i l
          · have hjl : j = l := by ext; omega
            subst hjl; rw [h₁, neg_eq_zero]; exact hmix j i k

/-- A quadrilinear form `T` on a module with a basis `(bᵢ)` of three elements which is
antisymmetric in its first and in its last pair of arguments, and whose weighted contraction
`∑ i, ε i * T (b i) y z (b i)` against signs `ε i ^ 2 = 1` vanishes, is zero, provided
multiplication by `2` is injective on the scalars. -/
theorem eq_zero_of_weighted_sum_basis_eq_zero_of_card_eq_three
    (h2 : IsLeftRegular (2 : R)) (b : Module.Basis ι R M) (hι : Fintype.card ι = 3)
    (ε : ι → R) (hε : ∀ i, ε i ^ 2 = 1)
    {T : M →ₗ[R] M →ₗ[R] M →ₗ[R] M →ₗ[R] R}
    (h₁ : ∀ x y z w, T x y z w = -T y x z w)
    (h₂ : ∀ x y z w, T x y z w = -T x y w z)
    (hT : ∀ y z, ∑ i, ε i * T (b i) y z (b i) = 0) : T = 0 := by
  replace h2 : ∀ a : R, a + a = 0 → a = 0 := fun a ha ↦
    h2 <| by simpa only [mul_zero, two_mul] using ha
  let eqv := Fintype.equivFinOfCardEq hι
  let e := b.reindex eqv
  let w : Fin 3 → R := fun i ↦ ε (eqv.symm i)
  refine eq_zero_of_weighted_sum_fin_three h2 e w (fun i ↦ hε (eqv.symm i)) h₁ h₂ fun y z ↦ ?_
  rw [← Fin.sum_univ_three (fun i ↦ w i * T (e i) y z (e i)), ← hT y z]
  simp only [e, w, Module.Basis.reindex_apply]
  exact eqv.symm.sum_comp (fun i ↦ ε i * T (b i) y z (b i))

end LinearMap

/-! ### 2. Algebraic Non-Null Orthogonal Splitting and Pseudo-Orthonormal Bases -/

namespace LinearMap.BilinForm

section PseudoOrthonormalSplit

variable {V : Type*} [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]

/-- Restricting a nondegenerate symmetric real bilinear form to the orthogonal complement of a
non-null vector remains nondegenerate. -/
theorem IsSymm.nondegenerate_restrict_orthogonal_span_singleton
    {B : LinearMap.BilinForm ℝ V} (hB : B.IsSymm) (hnd : B.Nondegenerate)
    {v₀ : V} (hv₀ : B v₀ v₀ ≠ 0) :
    (B.restrict (B.orthogonal (ℝ ∙ v₀))).Nondegenerate := by
  refine B.nondegenerate_restrict_of_disjoint_orthogonal hB.isRefl ?_
  rw [B.orthogonal_orthogonal hnd hB.isRefl (ℝ ∙ v₀)]
  exact (B.isCompl_span_singleton_orthogonal hv₀).symm.disjoint

/-- Given a non-null vector `v₀` for a nondegenerate symmetric real bilinear form `B` on `V`,
normalize `v₀` to `e₀` (`B e₀ e₀ = ±1`) and extend it by a pseudo-orthonormal basis `u` of
`W = B.orthogonal (ℝ ∙ v₀)` to a pseudo-orthonormal basis `b` of `V`. -/
theorem IsSymm.exists_pseudoOrthonormal_basis_of_nonnull
    {B : LinearMap.BilinForm ℝ V} (hB : B.IsSymm) (hnd : B.Nondegenerate)
    {v₀ : V} (hv₀ : B v₀ v₀ ≠ 0) :
    ∃ (n : ℕ) (u : Module.Basis (Fin n) ℝ (B.orthogonal (ℝ ∙ v₀)))
      (b : Module.Basis (Fin (n + 1)) ℝ V) (ε : Fin (n + 1) → ℝ),
      n + 1 = Module.finrank ℝ V ∧
      b 0 = (Real.sqrt |B v₀ v₀|)⁻¹ • v₀ ∧
      (∀ i : Fin n, b i.succ = (u i : V)) ∧
      (∀ i : Fin (n + 1), ε i ^ 2 = 1) ∧
      (∀ i j : Fin (n + 1), B (b i) (b j) = if i = j then ε i else 0) := by
  let W := B.orthogonal (ℝ ∙ v₀)
  have hndW : (B.restrict W).Nondegenerate :=
    hB.nondegenerate_restrict_orthogonal_span_singleton hnd hv₀
  have hsymmW : (B.restrict W).IsSymm := ⟨fun x y ↦ hB.eq x y⟩
  let n := Module.finrank ℝ W
  have hn : n + 1 = Module.finrank ℝ V := B.finrank_orthogonal_span_singleton_add_one hv₀
  let c₀ : ℝ := (Real.sqrt |B v₀ v₀|)⁻¹
  let e₀ : V := c₀ • v₀
  have hc₀ : c₀ ≠ 0 := inv_ne_zero (Real.sqrt_ne_zero'.mpr (abs_pos.mpr hv₀))
  have hQ₀ : B.toQuadraticMap e₀ = 1 ∨ B.toQuadraticMap e₀ = -1 :=
    QuadraticMap.map_inv_sqrt_abs_smul_eq_one_or_neg_one (M := V) (Q := B.toQuadraticMap)
      (by simpa only [LinearMap.BilinMap.toQuadraticMap_apply] using hv₀)
  have he₀_sq : B e₀ e₀ ^ 2 = 1 := by
    rcases hQ₀ with h | h <;> rw [← LinearMap.BilinMap.toQuadraticMap_apply, h] <;> norm_num
  have he₀_ne : B e₀ e₀ ≠ 0 := fun h ↦ by simp [h] at he₀_sq
  have hspan : ℝ ∙ e₀ = ℝ ∙ v₀ := Submodule.span_singleton_smul_eq (IsUnit.mk0 c₀ hc₀) v₀
  let QW : QuadraticForm ℝ W := (B.restrict W).toQuadraticMap
  have hQW : QW.Nondegenerate := hndW.toQuadraticMap (LinearMap.BilinForm.isSymm_iff_flip.mp hsymmW)
  obtain ⟨u₀, hu₀_orth, hu₀_ne⟩ := hQW.exists_orthogonal_basis
  let c : Fin n → ℝˣ := fun i ↦
    Units.mk0 (Real.sqrt |QW (u₀ i)|)⁻¹
      (inv_ne_zero (Real.sqrt_ne_zero'.mpr (abs_pos.mpr (hu₀_ne i))))
  let u : Module.Basis (Fin n) ℝ W := u₀.unitsSMul c
  have hu_sq : ∀ i : Fin n, B (u i) (u i) ^ 2 = 1 := fun i ↦ by
    have hQi : QW ((Real.sqrt |QW (u₀ i)|)⁻¹ • u₀ i) = 1 ∨
        QW ((Real.sqrt |QW (u₀ i)|)⁻¹ • u₀ i) = -1 :=
      QuadraticMap.map_inv_sqrt_abs_smul_eq_one_or_neg_one (M := W) (Q := QW) (hu₀_ne i)
    have hu_apply : u i = (Real.sqrt |QW (u₀ i)|)⁻¹ • u₀ i := by
      simp only [u, c, Module.Basis.unitsSMul_apply, Units.smul_def, Units.val_mk0]
    rw [← hu_apply] at hQi
    have hBu : B (u i) (u i) = QW (u i) := rfl
    rw [hBu]
    rcases hQi with h | h <;> rw [h] <;> norm_num
  have hu_ortho : (B.restrict W).iIsOrtho u := by
    rw [LinearMap.BilinForm.iIsOrtho_def]
    intro i j hij
    have hpol : QW.polarBilin (u₀ i) (u₀ j) = 0 := (hu₀_orth i j hij).polar_eq_zero
    rw [LinearMap.BilinMap.polarBilin_toQuadraticMap_of_flip
      (LinearMap.BilinForm.isSymm_iff_flip.mp hsymmW), LinearMap.smul_apply,
      LinearMap.smul_apply, smul_eq_mul] at hpol
    have h0 : (B.restrict W) (u₀ i) (u₀ j) = 0 := by linarith
    simp only [u, Module.Basis.unitsSMul_apply, Units.smul_def]
    change (B.restrict W) (((c i : ℝˣ) : ℝ) • u₀ i) (((c j : ℝˣ) : ℝ) • u₀ j) = 0
    simp only [map_smul, LinearMap.smul_apply, smul_eq_mul, h0, mul_zero]
  let eW : W ≃ₗ[ℝ] B.orthogonal (ℝ ∙ e₀) :=
    LinearEquiv.ofEq W (B.orthogonal (ℝ ∙ e₀)) (by rw [hspan])
  let u_orth : Module.Basis (Fin n) ℝ (B.orthogonal (ℝ ∙ e₀)) := u.map eW
  have hu_orth' : (B.restrict (B.orthogonal (ℝ ∙ e₀))).iIsOrtho u_orth := by
    rw [LinearMap.BilinForm.iIsOrtho_def]
    intro i j hij
    exact hu_ortho hij
  obtain ⟨b, hb_ortho, hb0, hbsucc⟩ :=
    hB.isRefl.exists_orthogonal_basis_of_orthogonal_span_singleton
      (mem_nonZeroDivisors_of_ne_zero he₀_ne) (fun _ ↦ he₀_ne.isUnit.dvd) hu_orth'
  let ε : Fin (n + 1) → ℝ := fun i ↦ B (b i) (b i)
  refine ⟨n, u, b, ε, hn, hb0, fun i ↦ ?_, fun i ↦ ?_, fun i j ↦ ?_⟩
  · simpa [u_orth, eW] using hbsucc i
  · refine Fin.cases ?_ (fun j ↦ ?_) i
    · simpa [ε, hb0] using he₀_sq
    · have hj : b j.succ = (u j : V) := by simpa [u_orth, eW] using hbsucc j
      simpa [ε, hj] using hu_sq j
  · by_cases hij : i = j
    · subst hij; simp [ε]
    · rw [ite_eq_right hij]
      exact (LinearMap.BilinForm.iIsOrtho_def.mp hb_ortho) i j hij

end PseudoOrthonormalSplit

end LinearMap.BilinForm

/-! ### 3. Parallel Vector Fields, Curvature Vanishing, and 4D Ricci-Flat Rigidity -/

open Bundle CovariantDerivative FiberBundle Manifold VectorField
open scoped ContDiff Manifold Topology

namespace CovariantDerivative

section ParallelKernel

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {V : M → Type*} [TopologicalSpace (TotalSpace F V)]
  [∀ x, AddCommGroup (V x)] [∀ x, Module ℝ (V x)]
  [∀ x, TopologicalSpace (V x)] [∀ x, IsTopologicalAddGroup (V x)]
  [∀ x, ContinuousSMul ℝ (V x)]
  [FiberBundle F V] [VectorBundle ℝ F V] [ContMDiffVectorBundle ∞ F V I]

/-- If a smooth section `σ` on an open neighborhood `U` of `x` is parallel on `U` (`cov σ y = 0`),
then `cov.curvatureTensor x u v (σ x) = 0` for all tangent vectors `u, v : TangentSpace I x`. -/
theorem curvatureTensor_apply_parallel_eq_zero
    (cov : CovariantDerivative I F V) [ContMDiffCovariantDerivative cov ∞]
    {x : M} {U : Set M} (hU : IsOpen U) (hx : x ∈ U)
    {σ : Π y : M, V y} (hσ : CMDiff[U] ∞ (T% σ)) (hpar : ∀ y ∈ U, cov σ y = 0)
    (u v : TangentSpace I x) :
    cov.curvatureTensor x u v (σ x) = 0 := by
  obtain ⟨X, hX, rfl⟩ := exists_contMDiff_section_eq I E ∞ u
  obtain ⟨Y, hY, rfl⟩ := exists_contMDiff_section_eq I E ∞ v
  have hco : ContMDiffCovariantDerivativeOn F ∞ cov.toFun U :=
    contMDiffCovariantDerivativeOn_of_isOpen cov hU
  have hcovσ : ContMDiffOn I (I.prod 𝓘(ℝ, E →L[ℝ] F)) ∞
      (fun y ↦ TotalSpace.mk' (E →L[ℝ] F) (E := fun z ↦ TangentSpace I z →L[ℝ] V z) y (cov σ y))
      U := hco.contMDiff hσ
  have hvan : ∀ {Z : Π y : M, TangentSpace I y}, CMDiff ∞ (T% Z) →
      MDiffAt (T% (fun y ↦ cov σ y (Z y))) x := fun {Z} hZ ↦
    ((hcovσ.clm_bundle_apply hZ.contMDiffOn).contMDiffAt (hU.mem_nhds hx)).mdifferentiableAt
      (by simp)
  have hzero_deriv : ∀ {Z W : Π y : M, TangentSpace I y}, CMDiff ∞ (T% Z) →
      cov (fun y ↦ cov σ y (Z y)) x (W x) = 0 := by
    intro Z W hZ
    have hev : Filter.Eventually (fun y ↦ cov σ y (Z y) = 0) (𝓝 x) :=
      Filter.eventually_of_mem (hU.mem_nhds hx) fun y hy ↦ by rw [hpar y hy]; simp
    have h0 : MDiffAt (T% (0 : Π y : M, V y)) x :=
      (contMDiff_zeroSection (n := ∞) ℝ V).mdifferentiable (by simp) x
    rw [cov.isCovariantDerivativeOn.congr_of_eventuallyEq (hvan hZ) h0 Filter.univ_mem hev,
      cov.zero, Pi.zero_apply, zero_apply]
  rw [cov.curvatureTensor_apply_of_contMDiffOn x hU hx hX.contMDiffOn hY.contMDiffOn hσ,
    curvatureOperator_apply, hzero_deriv hY, hzero_deriv hX, hpar x hx]
  simp

end ParallelKernel

end CovariantDerivative

namespace TauCeti.Manifold.ContMDiffNondegenerateMetric

section FlatnessTheorems

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

/-- For a Levi-Civita connection of `g`, if a smooth local vector field `V` is parallel on an open
neighborhood `U` of `x`, then `g x (cov.curvatureTensor x a b c) d = 0` whenever any of the four
slots `a, b, c, d` lies in the span of `V x`. -/
theorem IsLeviCivitaConnection.apply_curvatureTensor_eq_zero_of_mem_span_parallel
    [T2Space M] {g : ContMDiffNondegenerateMetric (I := I) (M := M)}
    {cov : CovariantDerivative I E (fun x : M ↦ TangentSpace I x)}
    [ContMDiffCovariantDerivative cov ∞] (hcov : g.IsLeviCivitaConnection cov)
    {x : M} {U : Set M} (hU : IsOpen U) (hx : x ∈ U)
    {V : Π y : M, TangentSpace I y} (hV : CMDiff[U] ∞ (T% V))
    (hpar : ∀ y ∈ U, cov V y = 0) {a b c d : TangentSpace I x}
    (hmem : a ∈ ℝ ∙ V x ∨ b ∈ ℝ ∙ V x ∨ c ∈ ℝ ∙ V x ∨ d ∈ ℝ ∙ V x) :
    g x (cov.curvatureTensor x a b c) d = 0 := by
  have hcV : ∀ u v : TangentSpace I x, cov.curvatureTensor x u v (V x) = 0 :=
    cov.curvatureTensor_apply_parallel_eq_zero hU hx hV hpar
  have hdV : ∀ u v w : TangentSpace I x, g x (cov.curvatureTensor x u v w) (V x) = 0 := by
    intro u v w
    rw [hcov.apply_curvatureTensor_eq_neg x u v w (V x), hcV u v, map_zero, neg_zero]
  have haV : ∀ v w z : TangentSpace I x, g x (cov.curvatureTensor x (V x) v w) z = 0 := by
    intro v w z
    rw [hcov.apply_curvatureTensor_swap_pairs x (V x) v w z, hcV w z, map_zero, zero_apply]
  have hbV : ∀ u w z : TangentSpace I x, g x (cov.curvatureTensor x u (V x) w) z = 0 := by
    intro u w z
    rw [cov.curvatureTensor_antisymm x u (V x), LinearMap.neg_apply, map_neg, neg_apply,
      haV u w z, neg_zero]
  rcases hmem with ha | hb | hc | hd
  · obtain ⟨r, rfl⟩ := Submodule.mem_span_singleton.mp ha
    simp [haV]
  · obtain ⟨r, rfl⟩ := Submodule.mem_span_singleton.mp hb
    simp [hbV]
  · obtain ⟨r, rfl⟩ := Submodule.mem_span_singleton.mp hc
    simp [hcV]
  · obtain ⟨r, rfl⟩ := Submodule.mem_span_singleton.mp hd
    simp [hdV]

/-- **2D flatness helper**: on a two-dimensional pseudo-Riemannian manifold, any point admitting a
local smooth parallel non-null vector field has vanishing Riemann curvature tensor (no
Ricci-flatness assumption is needed). -/
theorem curvatureTensor_eq_zero_of_finrank_eq_two_of_parallel_vectorField
    (g : ContMDiffNondegenerateMetric (I := I) (M := M)) [T2Space M]
    {cov : CovariantDerivative I E (fun x : M ↦ TangentSpace I x)}
    [ContMDiffCovariantDerivative cov ∞] (hcov : g.IsLeviCivitaConnection cov)
    (hdim : Module.finrank ℝ E = 2) {x : M} {U : Set M} (hU : IsOpen U) (hx : x ∈ U)
    {V : Π y : M, TangentSpace I y} (hV : CMDiff[U] ∞ (T% V))
    (hpar : ∀ y ∈ U, cov V y = 0) (hnonnull : g x (V x) (V x) ≠ 0) :
    cov.curvatureTensor x = 0 := by
  obtain ⟨n, u, b, ε, hn, hb0, hbsucc, -, -⟩ :=
    (g.symm x).exists_pseudoOrthonormal_basis_of_nonnull (g.nondegenerate x) hnonnull
  have hn1 : n = 1 := by
    have htx : Module.finrank ℝ (TangentSpace I x) = 2 := hdim
    omega
  subst hn1
  have hb0_mem : b 0 ∈ ℝ ∙ V x := by
    rw [hb0]
    exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _)
  have hbasis : ∀ i j k l : Fin 2,
      g x (cov.curvatureTensor x (b i) (b j) (b k)) (b l) = 0 := by
    intro i j k l
    refine Fin.cases (hcov.apply_curvatureTensor_eq_zero_of_mem_span_parallel hU hx hV hpar
      (Or.inl hb0_mem)) (fun i' ↦ ?_) i
    refine Fin.cases (hcov.apply_curvatureTensor_eq_zero_of_mem_span_parallel hU hx hV hpar
      (Or.inr (Or.inl hb0_mem))) (fun j' ↦ ?_) j
    refine Fin.cases (hcov.apply_curvatureTensor_eq_zero_of_mem_span_parallel hU hx hV hpar
      (Or.inr (Or.inr (Or.inl hb0_mem)))) (fun k' ↦ ?_) k
    refine Fin.cases (hcov.apply_curvatureTensor_eq_zero_of_mem_span_parallel hU hx hV hpar
      (Or.inr (Or.inr (Or.inr hb0_mem)))) (fun l' ↦ ?_) l
    have hij : i' = j' := Subsingleton.elim i' j'
    subst hij
    simp [cov.curvatureTensor_self]
  ext p q r
  refine (g.nondegenerate x).1 _ fun s ↦ ?_
  rw [← b.sum_repr p, ← b.sum_repr q, ← b.sum_repr r, ← b.sum_repr s]
  simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul,
    Finset.mul_sum]
  exact Finset.sum_eq_zero fun l _ ↦ Finset.sum_eq_zero fun k _ ↦ Finset.sum_eq_zero fun j _ ↦
    Finset.sum_eq_zero fun i _ ↦ by
      simp only [ContinuousLinearMap.toBilinForm_apply, hbasis i j k l, mul_zero]

/-- **Main Theorem 1 (Pointwise 4D Ricci-flat splitting)**: on a four-dimensional
pseudo-Riemannian manifold `(M, g)` with Levi-Civita connection `cov`, if `cov.ricciTensor x = 0`
and `V` is a smooth vector field on an open neighborhood `U` of `x` that is parallel on `U` and
non-null at `x`, then the Riemann curvature tensor vanishes at `x`. -/
theorem curvatureTensor_eq_zero_at_of_ricciTensor_eq_zero_of_parallel_vectorField
    (g : ContMDiffNondegenerateMetric (I := I) (M := M)) [T2Space M]
    {cov : CovariantDerivative I E (fun x : M ↦ TangentSpace I x)}
    [ContMDiffCovariantDerivative cov ∞] (hcov : g.IsLeviCivitaConnection cov)
    (hdim : Module.finrank ℝ E = 4) {x : M} {U : Set M} (hU : IsOpen U) (hx : x ∈ U)
    {V : Π y : M, TangentSpace I y} (hV : CMDiff[U] ∞ (T% V))
    (hpar : ∀ y ∈ U, cov V y = 0) (hnonnull : g x (V x) (V x) ≠ 0)
    (hric : cov.ricciTensor x = 0) :
    cov.curvatureTensor x = 0 := by
  let W := (g x).toBilinForm.orthogonal (ℝ ∙ V x)
  obtain ⟨n, u, b, ε, hn, hb0, hbsucc, hε, hb⟩ :=
    (g.symm x).exists_pseudoOrthonormal_basis_of_nonnull (g.nondegenerate x) hnonnull
  have hn3 : n = 3 := by
    have htx : Module.finrank ℝ (TangentSpace I x) = 4 := hdim
    omega
  subst hn3
  have hb0_mem : b 0 ∈ ℝ ∙ V x := by
    rw [hb0]
    exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _)
  let T : W →ₗ[ℝ] W →ₗ[ℝ] W →ₗ[ℝ] W →ₗ[ℝ] ℝ :=
    LinearMap.mk₂ ℝ
      (fun a c ↦ LinearMap.mk₂ ℝ
        (fun d e ↦ g x (cov.curvatureTensor x a c d) e)
        (fun d₁ d₂ e ↦ by simp) (fun r d e ↦ by simp)
        (fun d e₁ e₂ ↦ by simp) (fun r d e ↦ by simp))
      (fun a₁ a₂ c ↦ by ext d e; simp) (fun r a c ↦ by ext d e; simp)
      (fun a c₁ c₂ ↦ by ext d e; simp) (fun r a c ↦ by ext d e; simp)
  have hT_apply (a c d e : W) :
      T a c d e = g x (cov.curvatureTensor x a c d) e := rfl
  have hT_first (a c d e : W) : T a c d e = -T c a d e := by
    simp only [hT_apply, cov.curvatureTensor_antisymm x (a : TangentSpace I x) c,
      LinearMap.neg_apply, map_neg, neg_apply]
  have hT_last (a c d e : W) : T a c d e = -T a c e d := by
    simp only [hT_apply, hcov.apply_curvatureTensor_eq_neg x a c d e, g.apply_comm x]
  have hT_trace (y z : W) : ∑ i : Fin 3, ε i.succ * T (u i) y z (u i) = 0 := by
    have hric_yz := g.ricciTensor_eq_sum_pseudoOrthonormal cov x b ε hε hb y z
    rw [hric, LinearMap.zero_apply, LinearMap.zero_apply, Fin.sum_univ_succ] at hric_yz
    have h0 : g x (cov.curvatureTensor x (b 0) y z) (b 0) = 0 :=
      hcov.apply_curvatureTensor_eq_zero_of_mem_span_parallel hU hx hV hpar (Or.inl hb0_mem)
    rw [h0, mul_zero, zero_add] at hric_yz
    refine (Finset.sum_congr rfl fun i _ ↦ ?_).trans hric_yz.symm
    rw [hT_apply, hbsucc i]
  have hT_zero : T = 0 :=
    LinearMap.eq_zero_of_weighted_sum_basis_eq_zero_of_card_eq_three
      (mul_right_injective₀ (by norm_num : (2 : ℝ) ≠ 0)) u (by simp)
      (fun i ↦ ε i.succ) (fun i ↦ hε i.succ) hT_first hT_last hT_trace
  have hbasis : ∀ i j k l : Fin 4,
      g x (cov.curvatureTensor x (b i) (b j) (b k)) (b l) = 0 := by
    intro i j k l
    refine Fin.cases (hcov.apply_curvatureTensor_eq_zero_of_mem_span_parallel hU hx hV hpar
      (Or.inl hb0_mem)) (fun i' ↦ ?_) i
    refine Fin.cases (hcov.apply_curvatureTensor_eq_zero_of_mem_span_parallel hU hx hV hpar
      (Or.inr (Or.inl hb0_mem))) (fun j' ↦ ?_) j
    refine Fin.cases (hcov.apply_curvatureTensor_eq_zero_of_mem_span_parallel hU hx hV hpar
      (Or.inr (Or.inr (Or.inl hb0_mem)))) (fun k' ↦ ?_) k
    refine Fin.cases (hcov.apply_curvatureTensor_eq_zero_of_mem_span_parallel hU hx hV hpar
      (Or.inr (Or.inr (Or.inr hb0_mem)))) (fun l' ↦ ?_) l
    rw [hbsucc i', hbsucc j', hbsucc k', hbsucc l', ← hT_apply, hT_zero]
    rfl
  ext p q r
  refine (g.nondegenerate x).1 _ fun s ↦ ?_
  rw [← b.sum_repr p, ← b.sum_repr q, ← b.sum_repr r, ← b.sum_repr s]
  simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul,
    Finset.mul_sum]
  exact Finset.sum_eq_zero fun l _ ↦ Finset.sum_eq_zero fun k _ ↦ Finset.sum_eq_zero fun j _ ↦
    Finset.sum_eq_zero fun i _ ↦ by
      simp only [ContinuousLinearMap.toBilinForm_apply, hbasis i j k l, mul_zero]

/-- **Main Theorem 1 (Global 4D Ricci-flat splitting)**: every four-dimensional Ricci-flat
pseudo-Riemannian manifold admitting a globally smooth parallel nowhere-null vector field is
flat. -/
theorem curvatureTensor_eq_zero_of_ricciTensor_eq_zero_of_parallel_vectorField
    (g : ContMDiffNondegenerateMetric (I := I) (M := M)) [T2Space M]
    {cov : CovariantDerivative I E (fun x : M ↦ TangentSpace I x)}
    [ContMDiffCovariantDerivative cov ∞] (hcov : g.IsLeviCivitaConnection cov)
    (hdim : Module.finrank ℝ E = 4) (hric : ∀ y, cov.ricciTensor y = 0)
    {V : Π y : M, TangentSpace I y} (hV : CMDiff ∞ (T% V))
    (hpar : ∀ y, cov V y = 0) (hnonnull : ∀ y, g y (V y) (V y) ≠ 0) :
    ∀ x, cov.curvatureTensor x = 0 := fun x ↦
  g.curvatureTensor_eq_zero_at_of_ricciTensor_eq_zero_of_parallel_vectorField hcov hdim
    isOpen_univ (Set.mem_univ x) hV.contMDiffOn (fun y _ ↦ hpar y) (hnonnull x) (hric x)

/-- Compatibility of `cov` with `g` intertwines the sharp musical isomorphism with covariant
differentiation of 1-forms: `g (cov (fun y ↦ g.sharp y (b y)) x u) w = (cov.hom trivial b x u) w`.
-/
theorem IsMetricCompatible.apply_covariantDerivative_sharp_eq_hom
    {g : ContMDiffNondegenerateMetric (I := I) (M := M)}
    {cov : CovariantDerivative I E (fun x : M ↦ TangentSpace I x)}
    (hcov : g.IsMetricCompatible cov)
    {b : (x : M) → TangentSpace I x →L[ℝ] ℝ} {x : M}
    (hb : MDiffAt (fun y ↦ TotalSpace.mk' (E →L[ℝ] ℝ)
      (E := fun z ↦ TangentSpace I z →L[ℝ] ℝ) y (b y)) x)
    (u w : TangentSpace I x) :
    g x (cov (fun y ↦ g.sharp y (b y)) x u) w =
      cov.hom (CovariantDerivative.trivial (I := I) ℝ) b x u w := by
  have hinv : MDiffAt (fun y ↦ TotalSpace.mk' ((E →L[ℝ] ℝ) →L[ℝ] E)
      (E := fun z ↦ (TangentSpace I z →L[ℝ] ℝ) →L[ℝ] TangentSpace I z) y (g y).inverse) x :=
    (g.isStrong.contMDiff_inverse.mdifferentiable (by simp)) x
  have hV : MDiffAt (T% (fun y ↦ g.sharp y (b y))) x := by
    have hcomp := hinv.clm_bundle_apply hb
    simpa only [g.inverse_apply] using hcomp
  let W : Π y : M, TangentSpace I y := extend E w
  have hW : MDiffAt (T% W) x := mdifferentiableAt_extend I E w
  have hprod := hcov.mvfderiv_eq hV hW u
  have heq : (fun y ↦ g y (g.sharp y (b y)) (W y)) = fun y ↦ b y (W y) :=
    funext fun y ↦ g.apply_sharp_apply y (b y) (W y)
  rw [heq] at hprod
  have hhom := CovariantDerivative.hom_apply cov (CovariantDerivative.trivial (I := I) ℝ) hb hW u
  have hWx : W x = w := extend_apply_self E w
  rw [hWx, g.apply_sharp_apply] at hprod
  rw [CovariantDerivative.trivial_apply, hWx, hprod] at hhom
  have hb_coe : ((b x : TangentSpace I x →ₗ[ℝ] ℝ) (cov W x u)) = b x (cov W x u) := rfl
  rw [hb_coe, add_sub_cancel_right] at hhom
  exact hhom.symm

/-- **Main Theorem 2 (Pointwise 4D Ricci-flat splitting for a 1-form)**: on a four-dimensional
pseudo-Riemannian manifold `(M, g)` with Levi-Civita connection `cov`, if `cov.ricciTensor x = 0`
and `b` is a smooth 1-form on an open neighborhood `U` of `x` that is parallel on `U` and non-null
at `x`, then `cov.curvatureTensor x = 0`. -/
theorem curvatureTensor_eq_zero_at_of_ricciTensor_eq_zero_of_parallel_oneForm
    (g : ContMDiffNondegenerateMetric (I := I) (M := M)) [T2Space M]
    {cov : CovariantDerivative I E (fun x : M ↦ TangentSpace I x)}
    [ContMDiffCovariantDerivative cov ∞] (hcov : g.IsLeviCivitaConnection cov)
    (hdim : Module.finrank ℝ E = 4) {x : M} {U : Set M} (hU : IsOpen U) (hx : x ∈ U)
    {b : (y : M) → TangentSpace I y →L[ℝ] ℝ}
    (hb : ContMDiffOn I (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) ∞
      (fun y ↦ TotalSpace.mk' (E →L[ℝ] ℝ) (E := fun z ↦ TangentSpace I z →L[ℝ] ℝ) y (b y)) U)
    (hpar : ∀ y ∈ U, cov.hom (CovariantDerivative.trivial (I := I) ℝ) b y = 0)
    (hnonnull : g x (g.sharp x (b x)) (g.sharp x (b x)) ≠ 0)
    (hric : cov.ricciTensor x = 0) :
    cov.curvatureTensor x = 0 := by
  let V : Π y : M, TangentSpace I y := fun y ↦ g.sharp y (b y)
  have hV : CMDiff[U] ∞ (T% V) := g.contMDiffOn_sharp le_rfl hb
  have hVpar : ∀ y ∈ U, cov V y = 0 := fun y hy ↦ by
    ext u
    refine (g.nondegenerate y).1 _ fun w ↦ ?_
    have hby : MDiffAt (fun z ↦ TotalSpace.mk' (E →L[ℝ] ℝ)
        (E := fun z ↦ TangentSpace I z →L[ℝ] ℝ) z (b z)) y :=
      (hb.contMDiffAt (hU.mem_nhds hy)).mdifferentiableAt (by simp)
    dsimp only [V]
    rw [ContinuousLinearMap.toBilinForm_apply,
      hcov.isMetricCompatible.apply_covariantDerivative_sharp_eq_hom (b := b) hby u w,
      hpar y hy]
    simp
  exact g.curvatureTensor_eq_zero_at_of_ricciTensor_eq_zero_of_parallel_vectorField hcov hdim
    hU hx hV hVpar hnonnull hric

/-- **Main Theorem 2 (Global 4D Ricci-flat splitting for a 1-form)**: every four-dimensional
Ricci-flat pseudo-Riemannian manifold admitting a globally smooth parallel nowhere-null 1-form
is flat. -/
theorem curvatureTensor_eq_zero_of_ricciTensor_eq_zero_of_parallel_oneForm
    (g : ContMDiffNondegenerateMetric (I := I) (M := M)) [T2Space M]
    {cov : CovariantDerivative I E (fun x : M ↦ TangentSpace I x)}
    [ContMDiffCovariantDerivative cov ∞] (hcov : g.IsLeviCivitaConnection cov)
    (hdim : Module.finrank ℝ E = 4) (hric : ∀ y, cov.ricciTensor y = 0)
    {b : (y : M) → TangentSpace I y →L[ℝ] ℝ}
    (hb : ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) ∞
      (fun y ↦ TotalSpace.mk' (E →L[ℝ] ℝ) (E := fun z ↦ TangentSpace I z →L[ℝ] ℝ) y (b y)))
    (hpar : ∀ y, cov.hom (CovariantDerivative.trivial (I := I) ℝ) b y = 0)
    (hnonnull : ∀ y, g y (g.sharp y (b y)) (g.sharp y (b y)) ≠ 0) :
    ∀ x, cov.curvatureTensor x = 0 := fun x ↦
  g.curvatureTensor_eq_zero_at_of_ricciTensor_eq_zero_of_parallel_oneForm hcov hdim
    isOpen_univ (Set.mem_univ x) hb.contMDiffOn (fun y _ ↦ hpar y) (hnonnull x) (hric x)

end FlatnessTheorems

section LorentzianDimension

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

/-- A Lorentzian metric of spatial dimension `n` at a point `x : M` implies model dimension
`n + 1`. -/
theorem finrank_eq_add_one_of_isLorentzianMetric
    (g : ContMDiffNondegenerateMetric (I := I) (M := M)) {n : ℕ}
    (hlor : TauCeti.Manifold.IsLorentzianMetric n g) (x : M) :
    Module.finrank ℝ E = n + 1 := by
  let _ : Invertible (2 : ℝ) := invertibleOfNonzero (by norm_num)
  have hQ : ((g x).toBilinForm.toQuadraticMap).Nondegenerate :=
    (g.nondegenerate x).toQuadraticMap (LinearMap.BilinForm.isSymm_iff_flip.mp (g.symm x))
  have hsum := QuadraticForm.sigPos_add_sigNeg_of_nondegenerate
    (g x).toBilinForm.toQuadraticMap hQ
  have hsig := (TauCeti.Manifold.isLorentzianMetric_iff n g).mp hlor x
  have h1 := congrArg Prod.fst hsig
  have h2 := congrArg Prod.snd hsig
  rw [g.signature_fst] at h1
  rw [g.signature_snd] at h2
  have htx : Module.finrank ℝ (TangentSpace I x) = Module.finrank ℝ E := rfl
  omega

end LorentzianDimension

section LorentzianFlatness

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

/-- **4D Lorentzian corollary (parallel vector field)**: every Ricci-flat four-dimensional
Lorentzian spacetime (`IsLorentzianMetric 3 g`) admitting a smooth parallel nowhere-null vector
field is flat. -/
theorem curvatureTensor_eq_zero_of_lorentzian_ricciFlat_of_parallel_vectorField
    (g : ContMDiffNondegenerateMetric (I := I) (M := M)) [T2Space M]
    (hlor : TauCeti.Manifold.IsLorentzianMetric 3 g)
    {cov : CovariantDerivative I E (fun x : M ↦ TangentSpace I x)}
    [ContMDiffCovariantDerivative cov ∞] (hcov : g.IsLeviCivitaConnection cov)
    (hric : ∀ y, cov.ricciTensor y = 0)
    {V : Π y : M, TangentSpace I y} (hV : CMDiff ∞ (T% V))
    (hpar : ∀ y, cov V y = 0) (hnonnull : ∀ y, g y (V y) (V y) ≠ 0) :
    ∀ x, cov.curvatureTensor x = 0 := fun x ↦
  g.curvatureTensor_eq_zero_of_ricciTensor_eq_zero_of_parallel_vectorField hcov
    (g.finrank_eq_add_one_of_isLorentzianMetric hlor x) hric hV hpar hnonnull x

/-- **4D Lorentzian corollary (parallel 1-form)**: every Ricci-flat four-dimensional Lorentzian
spacetime (`IsLorentzianMetric 3 g`) admitting a smooth parallel nowhere-null 1-form is flat. -/
theorem curvatureTensor_eq_zero_of_lorentzian_ricciFlat_of_parallel_oneForm
    (g : ContMDiffNondegenerateMetric (I := I) (M := M)) [T2Space M]
    (hlor : TauCeti.Manifold.IsLorentzianMetric 3 g)
    {cov : CovariantDerivative I E (fun x : M ↦ TangentSpace I x)}
    [ContMDiffCovariantDerivative cov ∞] (hcov : g.IsLeviCivitaConnection cov)
    (hric : ∀ y, cov.ricciTensor y = 0)
    {b : (y : M) → TangentSpace I y →L[ℝ] ℝ}
    (hb : ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) ∞
      (fun y ↦ TotalSpace.mk' (E →L[ℝ] ℝ) (E := fun z ↦ TangentSpace I z →L[ℝ] ℝ) y (b y)))
    (hpar : ∀ y, cov.hom (CovariantDerivative.trivial (I := I) ℝ) b y = 0)
    (hnonnull : ∀ y, g y (g.sharp y (b y)) (g.sharp y (b y)) ≠ 0) :
    ∀ x, cov.curvatureTensor x = 0 := fun x ↦
  g.curvatureTensor_eq_zero_of_ricciTensor_eq_zero_of_parallel_oneForm hcov
    (g.finrank_eq_add_one_of_isLorentzianMetric hlor x) hric hb hpar hnonnull x

end LorentzianFlatness

end TauCeti.Manifold.ContMDiffNondegenerateMetric

/-! ### 4. Dimension-4 Sharpness: 5D Ricci-Flat Non-Flat pp-Wave Witness -/

namespace PseudoRiemannian

/-- Coordinate projection on `Fin 5 → ℝ`. -/
def coordProj5 (i : Fin 5) : (Fin 5 → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj (R := ℝ) i

/-- The continuous bilinear form `-2 du dv + (x² - y²) du² + dx² + dy² + dz²` on `Fin 5 → ℝ` at
point `p` with coordinates `(u, v, x, y, z) = (p 0, p 1, p 2, p 3, p 4)`. -/
def ppWaveBilin5CLM (p : Fin 5 → ℝ) : (Fin 5 → ℝ) →L[ℝ] (Fin 5 → ℝ) →L[ℝ] ℝ :=
  -((coordProj5 0).smulRight (coordProj5 1) + (coordProj5 1).smulRight (coordProj5 0)) +
    (p 2 ^ 2 - p 3 ^ 2) • (coordProj5 0).smulRight (coordProj5 0) +
    (coordProj5 2).smulRight (coordProj5 2) +
    (coordProj5 3).smulRight (coordProj5 3) +
    (coordProj5 4).smulRight (coordProj5 4)

@[simp, grind =]
theorem ppWaveBilin5CLM_apply (p a b : Fin 5 → ℝ) :
    ppWaveBilin5CLM p a b =
      -(a 0 * b 1 + a 1 * b 0) + (p 2 ^ 2 - p 3 ^ 2) * (a 0 * b 0) +
        a 2 * b 2 + a 3 * b 3 + a 4 * b 4 := by
  simp only [ppWaveBilin5CLM, add_apply, neg_apply, smul_apply,
    ContinuousLinearMap.smulRight_apply, smul_eq_mul, coordProj5, ContinuousLinearMap.proj_apply]

/-- `ppWaveBilin5CLM p` is symmetric at every point `p`. -/
theorem ppWaveBilin5CLM_isSymm (p : Fin 5 → ℝ) : (ppWaveBilin5CLM p).toBilinForm.IsSymm :=
  ⟨fun a b ↦ by simp only [ContinuousLinearMap.toBilinForm_apply, ppWaveBilin5CLM_apply]; ring⟩

/-- `ppWaveBilin5CLM p` is nondegenerate at every point `p`. -/
theorem ppWaveBilin5CLM_nondegenerate (p : Fin 5 → ℝ) :
    (ppWaveBilin5CLM p).toBilinForm.Nondegenerate := by
  have hsep : ∀ a : Fin 5 → ℝ, (∀ b, ppWaveBilin5CLM p a b = 0) → a = 0 := by
    intro a ha
    have h1 : -a 0 = 0 := by simpa [ppWaveBilin5CLM_apply] using ha (Pi.single 1 1)
    have ha0 : a 0 = 0 := by linarith
    have ha2 : a 2 = 0 := by simpa [ppWaveBilin5CLM_apply] using ha (Pi.single 2 1)
    have ha3 : a 3 = 0 := by simpa [ppWaveBilin5CLM_apply] using ha (Pi.single 3 1)
    have ha4 : a 4 = 0 := by simpa [ppWaveBilin5CLM_apply] using ha (Pi.single 4 1)
    have h0 : -a 1 + (p 2 ^ 2 - p 3 ^ 2) * a 0 = 0 := by
      simpa [ppWaveBilin5CLM_apply] using ha (Pi.single 0 1)
    have ha1 : a 1 = 0 := by rw [ha0] at h0; linarith
    ext i
    fin_cases i <;> assumption
  exact ⟨hsep, fun b hb ↦ hsep b fun a ↦ by
    rw [← ContinuousLinearMap.toBilinForm_apply, (ppWaveBilin5CLM_isSymm p).eq]; exact hb a⟩

/-- The smooth 5D Lorentzian pp-wave metric `-2 du dv + (x² - y²) du² + dx² + dy² + dz²` on
`Fin 5 → ℝ`. -/
def ppWaveMetric5 :
    TauCeti.Manifold.ContMDiffNondegenerateMetric
      (I := 𝓘(ℝ, Fin 5 → ℝ)) (M := Fin 5 → ℝ) where
  toContMDiffSection :=
    ⟨fun p ↦ ppWaveBilin5CLM p, by
      refine (TauCeti.Manifold.contMDiff_hom_iff
        (V := TangentSpace 𝓘(ℝ, Fin 5 → ℝ))
        (W := fun y ↦ TangentSpace 𝓘(ℝ, Fin 5 → ℝ) y →L[ℝ] ℝ)
        (fun p ↦ (ppWaveBilin5CLM p : TangentSpace 𝓘(ℝ, Fin 5 → ℝ) p →L[ℝ]
          (TangentSpace 𝓘(ℝ, Fin 5 → ℝ) p →L[ℝ] ℝ)))).2 fun s hs ↦ ?_
      refine (TauCeti.Manifold.contMDiff_hom_iff
        (V := TangentSpace 𝓘(ℝ, Fin 5 → ℝ))
        (W := Bundle.Trivial (Fin 5 → ℝ) ℝ)
        (fun p ↦ (ppWaveBilin5CLM p (s p) :
          TangentSpace 𝓘(ℝ, Fin 5 → ℝ) p →L[ℝ] Bundle.Trivial (Fin 5 → ℝ) ℝ p))).2
        fun t ht ↦ ?_
      have hs' : ContDiff ℝ ∞ s := (contMDiff_vectorSpace_iff_contDiff.mp hs)
      have ht' : ContDiff ℝ ∞ t := (contMDiff_vectorSpace_iff_contDiff.mp ht)
      have hval : ContDiff ℝ ∞ (fun p ↦ ppWaveBilin5CLM p (s p) (t p)) := by
        have hval_eq : (fun p ↦ ppWaveBilin5CLM p (s p) (t p)) =
            fun p ↦ -(s p 0 * t p 1 + s p 1 * t p 0) + (p 2 ^ 2 - p 3 ^ 2) * (s p 0 * t p 0) +
              s p 2 * t p 2 + s p 3 * t p 3 + s p 4 * t p 4 :=
          funext fun p ↦ ppWaveBilin5CLM_apply p (s p) (t p)
        rw [hval_eq]
        have hp (i : Fin 5) : ContDiff ℝ ∞ (fun p : Fin 5 → ℝ ↦ p i) :=
          (coordProj5 i).contDiff
        have hsc (i : Fin 5) : ContDiff ℝ ∞ (fun p : Fin 5 → ℝ ↦ s p i) :=
          (coordProj5 i).contDiff.comp hs'
        have htc (i : Fin 5) : ContDiff ℝ ∞ (fun p : Fin 5 → ℝ ↦ t p i) :=
          (coordProj5 i).contDiff.comp ht'
        fun_prop
      intro x
      rw [contMDiffAt_section_iff]
      simp only [Bundle.Trivial.fiberBundle_trivializationAt', Bundle.Trivial.trivialization_apply]
      exact (contMDiff_iff_contDiff.mpr hval) x⟩
  symm := ppWaveBilin5CLM_isSymm
  nondegenerate := ppWaveBilin5CLM_nondegenerate

theorem ppWaveMetric5_apply (p : Fin 5 → ℝ)
    (a b : TangentSpace 𝓘(ℝ, Fin 5 → ℝ) p) :
    ppWaveMetric5 p a b = ppWaveBilin5CLM p a b := rfl

/-- `ppWaveMetric5` is a Lorentzian metric of signature `(4, 1)` on `Fin 5 → ℝ`. -/
theorem isLorentzianMetric_ppWaveMetric5 :
    TauCeti.Manifold.IsLorentzianMetric 4 ppWaveMetric5 := by
  refine TauCeti.Manifold.isLorentzianMetric_of_signature_eq (x₀ := (0 : Fin 5 → ℝ)) ?_
  let e : Fin 5 → Fin 5 → ℝ := fun i ↦ Pi.single i 1
  let v : Fin 5 → TangentSpace 𝓘(ℝ, Fin 5 → ℝ) (0 : Fin 5 → ℝ) :=
    ![e 2, e 3, e 4, e 0 - e 1, e 0 + e 1]
  let w : Fin 5 → ℝ := ![1, 1, 1, 2, -2]
  have hval (a b : TangentSpace 𝓘(ℝ, Fin 5 → ℝ) (0 : Fin 5 → ℝ)) :
      (ppWaveMetric5 (0 : Fin 5 → ℝ)).toBilinForm a b = ppWaveBilin5CLM 0 a b := rfl
  have hv_orth : (ppWaveMetric5 (0 : Fin 5 → ℝ)).toBilinForm.iIsOrtho v := by
    rw [LinearMap.BilinForm.iIsOrtho_def]
    intro i j hij
    rw [hval]
    fin_cases i <;> fin_cases j <;> simp_all [v, e, ppWaveBilin5CLM_apply]
  have hv_self : ∀ i, (ppWaveMetric5 (0 : Fin 5 → ℝ)).toBilinForm (v i) (v i) = w i := fun i ↦ by
    rw [hval]
    fin_cases i <;> simp [v, w, e, ppWaveBilin5CLM_apply] <;> norm_num
  have hv_ne : ∀ i, (ppWaveMetric5 (0 : Fin 5 → ℝ)).toBilinForm (v i) (v i) ≠ 0 := fun i ↦ by
    rw [hv_self i]; fin_cases i <;> norm_num [w]
  have hli : LinearIndependent ℝ v :=
    LinearMap.BilinForm.linearIndependent_of_iIsOrtho hv_orth hv_ne
  have hcard : Fintype.card (Fin 5) =
      Module.finrank ℝ (TangentSpace 𝓘(ℝ, Fin 5 → ℝ) (0 : Fin 5 → ℝ)) := by
    change Fintype.card (Fin 5) = Module.finrank ℝ (Fin 5 → ℝ)
    rw [Module.finrank_pi, Fintype.card_fin]
  let B : Module.Basis (Fin 5) ℝ (TangentSpace 𝓘(ℝ, Fin 5 → ℝ) (0 : Fin 5 → ℝ)) :=
    basisOfLinearIndependentOfCardEqFinrank hli hcard
  have hB : ⇑B = v := coe_basisOfLinearIndependentOfCardEqFinrank hli _
  let equiv : QuadraticMap.IsometryEquiv
      (ppWaveMetric5 (0 : Fin 5 → ℝ)).toBilinForm.toQuadraticMap
      (QuadraticMap.weightedSumSquares ℝ w) :=
    { toLinearEquiv := B.equivFun
      map_app' := fun x ↦ by
        rw [LinearMap.BilinMap.toQuadraticMap_apply, QuadraticMap.weightedSumSquares_apply]
        change ∑ i, w i • (B.repr x i * B.repr x i) = _
        simp only [smul_eq_mul]
        conv_rhs =>
          rw [← B.sum_repr x]
          simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul,
            Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [Finset.sum_eq_single i]
        · rw [hB, hv_self i]; ring
        · intro j _ hji
          have h0 : (ppWaveMetric5 (0 : Fin 5 → ℝ)).toBilinForm (B j) (B i) = 0 := by
            rw [hB]; exact hv_orth hji
          rw [h0, mul_zero, mul_zero]
        · intro hi; exact absurd (Finset.mem_univ i) hi }
  have hpos_set : {i : Fin 5 | 0 < w i}.toFinset = {0, 1, 2, 3} := by
    ext i; fin_cases i <;> simp [w]
  have hneg_set : {i : Fin 5 | w i < 0}.toFinset = {4} := by
    ext i; fin_cases i <;> simp [w]
  have hpos : sigPos (ppWaveMetric5 (0 : Fin 5 → ℝ)).toBilinForm.toQuadraticMap = 4 := by
    rw [QuadraticMap.Equivalent.sigPos_eq ⟨equiv⟩, QuadraticForm.sigPos_weightedSumSquares,
      Set.ncard_eq_toFinset_card', hpos_set]
    decide
  have hneg : sigNeg (ppWaveMetric5 (0 : Fin 5 → ℝ)).toBilinForm.toQuadraticMap = 1 := by
    rw [QuadraticMap.Equivalent.sigNeg_eq ⟨equiv⟩, QuadraticForm.sigNeg_weightedSumSquares,
      Set.ncard_eq_toFinset_card', hneg_set]
    decide
  refine Prod.ext ?_ ?_
  · rw [ppWaveMetric5.signature_fst]; exact hpos
  · rw [ppWaveMetric5.signature_snd]; exact hneg

/-- Explicit Christoffel symbol map `Γ_p(u, v)` of `ppWaveMetric5` on `Fin 5 → ℝ`. -/
def ppWaveGamma5 (p u v : Fin 5 → ℝ) : Fin 5 → ℝ :=
  ![0, -(p 2 * (u 2 * v 0 + v 2 * u 0) - p 3 * (u 3 * v 0 + v 3 * u 0)),
    -p 2 * (u 0 * v 0), p 3 * (u 0 * v 0), 0]

private theorem hasFDerivAt_ppWaveBilin5_apply
    {A B : (Fin 5 → ℝ) → Fin 5 → ℝ} {A' B' : (Fin 5 → ℝ) →L[ℝ] Fin 5 → ℝ} {p : Fin 5 → ℝ}
    (hA : HasFDerivAt A A' p) (hB : HasFDerivAt B B' p) :
    HasFDerivAt (fun y ↦ ppWaveBilin5CLM y (A y) (B y))
      (((ppWaveBilin5CLM p).flip (B p)).comp A' + (ppWaveBilin5CLM p (A p)).comp B' +
        (2 * (A p 0 * B p 0)) • (p 2 • coordProj5 2 - p 3 • coordProj5 3))
      p := by
  have hAc (i : Fin 5) : HasFDerivAt (fun y ↦ A y i) ((coordProj5 i).comp A') p :=
    (coordProj5 i).hasFDerivAt.comp p hA
  have hBc (i : Fin 5) : HasFDerivAt (fun y ↦ B y i) ((coordProj5 i).comp B') p :=
    (coordProj5 i).hasFDerivAt.comp p hB
  have hpc (i : Fin 5) : HasFDerivAt (fun y : Fin 5 → ℝ ↦ y i) (coordProj5 i) p :=
    (coordProj5 i).hasFDerivAt
  have hf :=
    ((((hAc 0).mul (hBc 1)).add ((hAc 1).mul (hBc 0))).neg.add
      ((((((hpc 2).mul (hpc 2)).sub ((hpc 3).mul (hpc 3)))).mul ((hAc 0).mul (hBc 0))))).add
      (((hAc 2).mul (hBc 2)).add (((hAc 3).mul (hBc 3)).add ((hAc 4).mul (hBc 4))))
  refine (hf.congr_of_eventuallyEq (Filter.Eventually.of_forall fun y ↦ ?_)).congr_fderiv
    (ContinuousLinearMap.ext fun d ↦ ?_)
  · simp only [Pi.add_apply, Pi.neg_apply, Pi.sub_apply, Pi.mul_apply, ppWaveBilin5CLM_apply]
    ring
  · simp only [add_apply, neg_apply, sub_apply, smul_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.flip_apply, coordProj5, ContinuousLinearMap.proj_apply,
      ppWaveBilin5CLM_apply, Pi.sub_apply, Pi.mul_apply, smul_eq_mul]
    ring

private theorem two_mul_ppWaveBilin5_gamma (p u v w : Fin 5 → ℝ) :
    2 * ppWaveBilin5CLM p (ppWaveGamma5 p u v) w =
      2 * (p 2 * u 2 - p 3 * u 3) * (v 0 * w 0) +
        2 * (p 2 * v 2 - p 3 * v 3) * (w 0 * u 0) -
        2 * (p 2 * w 2 - p 3 * w 3) * (u 0 * v 0) := by
  simp only [ppWaveBilin5CLM_apply, ppWaveGamma5, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val]
  ring

/-- Explicit formula for any Levi-Civita connection `cov` of `ppWaveMetric5` on differentiable
vector fields `Y : Fin 5 → ℝ → Fin 5 → ℝ`: `cov Y p u = fderiv ℝ Y p u + ppWaveGamma5 p u (Y p)`.
-/
theorem ppWaveMetric5_cov_apply
    {cov : CovariantDerivative 𝓘(ℝ, Fin 5 → ℝ) (Fin 5 → ℝ)
      (fun x : Fin 5 → ℝ ↦ TangentSpace 𝓘(ℝ, Fin 5 → ℝ) x)}
    (hcov : ppWaveMetric5.IsLeviCivitaConnection cov)
    {Y : Π y : Fin 5 → ℝ, TangentSpace 𝓘(ℝ, Fin 5 → ℝ) y} {p : Fin 5 → ℝ}
    (hY : DifferentiableAt ℝ (fun y ↦ (Y y : Fin 5 → ℝ)) p)
    (u : TangentSpace 𝓘(ℝ, Fin 5 → ℝ) p) :
    cov Y p u = fderiv ℝ (fun y ↦ (Y y : Fin 5 → ℝ)) p u + ppWaveGamma5 p u (Y p) := by
  refine sub_eq_zero.mp ((ppWaveBilin5CLM_nondegenerate p).1 _ fun w ↦ ?_)
  let u₀ : Fin 5 → ℝ := u
  let Y₀ : Fin 5 → ℝ := Y p
  let Cu : Π y : Fin 5 → ℝ, TangentSpace 𝓘(ℝ, Fin 5 → ℝ) y := fun _ ↦ u
  let Cw : Π y : Fin 5 → ℝ, TangentSpace 𝓘(ℝ, Fin 5 → ℝ) y := fun _ ↦ w
  have hCu : MDifferentiableAt 𝓘(ℝ, Fin 5 → ℝ) 𝓘(ℝ, Fin 5 → ℝ).tangent (T% Cu) p :=
    TauCeti.mdifferentiableAt_vectorSpace_iff_differentiableAt.2 (differentiableAt_const u)
  have hCw : MDifferentiableAt 𝓘(ℝ, Fin 5 → ℝ) 𝓘(ℝ, Fin 5 → ℝ).tangent (T% Cw) p :=
    TauCeti.mdifferentiableAt_vectorSpace_iff_differentiableAt.2 (differentiableAt_const w)
  have hYm : MDifferentiableAt 𝓘(ℝ, Fin 5 → ℝ) 𝓘(ℝ, Fin 5 → ℝ).tangent (T% Y) p :=
    TauCeti.mdifferentiableAt_vectorSpace_iff_differentiableAt.2 hY
  have hkos := hcov.two_apply_eq_koszul hCu hYm hCw
  rw [TauCeti.Manifold.ContMDiffNondegenerateMetric.koszul_apply] at hkos
  have hbr1 : mlieBracket 𝓘(ℝ, Fin 5 → ℝ) Cu Y p = fderiv ℝ (fun y ↦ (Y y : Fin 5 → ℝ)) p u₀ :=
    mlieBracket_const_left_model_space u₀ Y p
  have hbr2 : mlieBracket 𝓘(ℝ, Fin 5 → ℝ) Cu Cw p = 0 :=
    mlieBracket_const_model_space u₀ w p
  have hbr3 : mlieBracket 𝓘(ℝ, Fin 5 → ℝ) Y Cw p = -fderiv ℝ (fun y ↦ (Y y : Fin 5 → ℝ)) p w :=
    mlieBracket_const_right_model_space Y w p
  have hd1 : mvfderiv 𝓘(ℝ, Fin 5 → ℝ) (fun y ↦ ppWaveMetric5 y (Y y) (Cw y)) p (Cu p) =
      ppWaveBilin5CLM p (fderiv ℝ (fun y ↦ (Y y : Fin 5 → ℝ)) p u₀) w +
        2 * (p 2 * u₀ 2 - p 3 * u₀ 3) * (Y₀ 0 * w 0) := by
    rw [mvfderiv_eq_fderiv]
    have hev := congrArg (fun L : (Fin 5 → ℝ) →L[ℝ] ℝ ↦ L u₀)
      (hasFDerivAt_ppWaveBilin5_apply hY.hasFDerivAt (hasFDerivAt_const w p)).fderiv
    simp only [add_apply, sub_apply, smul_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.comp_zero, ContinuousLinearMap.flip_apply, add_zero, coordProj5,
      ContinuousLinearMap.proj_apply, smul_eq_mul] at hev
    exact hev.trans (by ring)
  have hd2 : mvfderiv 𝓘(ℝ, Fin 5 → ℝ) (fun y ↦ ppWaveMetric5 y (Cw y) (Cu y)) p (Y p) =
      2 * (p 2 * Y₀ 2 - p 3 * Y₀ 3) * (w 0 * u₀ 0) := by
    rw [mvfderiv_eq_fderiv]
    have hev := congrArg (fun L : (Fin 5 → ℝ) →L[ℝ] ℝ ↦ L Y₀)
      (hasFDerivAt_ppWaveBilin5_apply (hasFDerivAt_const w p) (hasFDerivAt_const u₀ p)).fderiv
    simp only [sub_apply, smul_apply, ContinuousLinearMap.comp_zero, zero_add, coordProj5,
      ContinuousLinearMap.proj_apply, smul_eq_mul] at hev
    exact hev.trans (by ring)
  have hd3 : mvfderiv 𝓘(ℝ, Fin 5 → ℝ) (fun y ↦ ppWaveMetric5 y (Cu y) (Y y)) p (Cw p) =
      ppWaveBilin5CLM p u₀ (fderiv ℝ (fun y ↦ (Y y : Fin 5 → ℝ)) p w) +
        2 * (p 2 * w 2 - p 3 * w 3) * (u₀ 0 * Y₀ 0) := by
    rw [mvfderiv_eq_fderiv]
    have hev := congrArg (fun L : (Fin 5 → ℝ) →L[ℝ] ℝ ↦ L w)
      (hasFDerivAt_ppWaveBilin5_apply (hasFDerivAt_const u₀ p) hY.hasFDerivAt).fderiv
    simp only [add_apply, sub_apply, smul_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.comp_zero, zero_add, coordProj5, ContinuousLinearMap.proj_apply,
      smul_eq_mul] at hev
    exact hev.trans (by ring)
  let V₁ : Fin 5 → ℝ := cov Y p u
  let V₂ : Fin 5 → ℝ := fderiv ℝ (fun y ↦ (Y y : Fin 5 → ℝ)) p u₀
  let V₃ : Fin 5 → ℝ := ppWaveGamma5 p u₀ Y₀
  change (ppWaveBilin5CLM p).toBilinForm (V₁ - (V₂ + V₃)) w = 0
  simp only [map_sub, map_add, LinearMap.sub_apply, LinearMap.add_apply,
    ContinuousLinearMap.toBilinForm_apply]
  have hsym1 : ppWaveBilin5CLM p u₀ (fderiv ℝ (fun y ↦ (Y y : Fin 5 → ℝ)) p w) =
      ppWaveBilin5CLM p (fderiv ℝ (fun y ↦ (Y y : Fin 5 → ℝ)) p w) u₀ :=
    (ppWaveBilin5CLM_isSymm p).eq u₀ _
  have hgam := two_mul_ppWaveBilin5_gamma p u₀ Y₀ w
  rw [hd1, hd2, hd3, hbr1, hbr2, hbr3] at hkos
  change 2 * ppWaveBilin5CLM p V₁ w =
    ppWaveBilin5CLM p V₂ w + 2 * (p 2 * u₀ 2 - p 3 * u₀ 3) * (Y₀ 0 * w 0) +
      2 * (p 2 * Y₀ 2 - p 3 * Y₀ 3) * (w 0 * u₀ 0) -
      (ppWaveBilin5CLM p u₀ (fderiv ℝ (fun y ↦ (Y y : Fin 5 → ℝ)) p w) +
        2 * (p 2 * w 2 - p 3 * w 3) * (u₀ 0 * Y₀ 0)) +
      ppWaveBilin5CLM p V₂ w - ppWaveBilin5CLM p 0 Y₀ -
      ppWaveBilin5CLM p (-fderiv ℝ (fun y ↦ (Y y : Fin 5 → ℝ)) p w) u₀ at hkos
  simp only [map_zero, zero_apply, map_neg, neg_apply] at hkos
  linarith

/-- The constant spacelike coordinate vector field `∂_z` on `Fin 5 → ℝ`. -/
def ppWaveParallelVec5 :
    Π y : Fin 5 → ℝ, TangentSpace 𝓘(ℝ, Fin 5 → ℝ) y := fun _ ↦ Pi.single 4 1

/-- The constant coordinate vector field `ppWaveParallelVec5` is smooth. -/
theorem contMDiff_ppWaveParallelVec5 :
    ContMDiff 𝓘(ℝ, Fin 5 → ℝ) 𝓘(ℝ, Fin 5 → ℝ).tangent ∞ (T% ppWaveParallelVec5) :=
  (contMDiff_vectorSpace_iff_contDiff (n := ∞)).2 contDiff_const

/-- `ppWaveParallelVec5` is parallel and spacelike (`g(∂_z, ∂_z) = 1 ≠ 0`) for any Levi-Civita
connection of `ppWaveMetric5`. -/
theorem ppWaveMetric5_parallelVec5_isParallel
    {cov : CovariantDerivative 𝓘(ℝ, Fin 5 → ℝ) (Fin 5 → ℝ)
      (fun x : Fin 5 → ℝ ↦ TangentSpace 𝓘(ℝ, Fin 5 → ℝ) x)}
    (hcov : ppWaveMetric5.IsLeviCivitaConnection cov) (p : Fin 5 → ℝ) :
    cov ppWaveParallelVec5 p = 0 ∧
      ppWaveMetric5 p (ppWaveParallelVec5 p) (ppWaveParallelVec5 p) = 1 := by
  refine ⟨ContinuousLinearMap.ext fun u ↦ ?_, ?_⟩
  · have hdiff : DifferentiableAt ℝ (fun y ↦ (ppWaveParallelVec5 y : Fin 5 → ℝ)) p :=
      differentiableAt_const _
    have hu₀ : fderiv ℝ (fun y ↦ (ppWaveParallelVec5 y : Fin 5 → ℝ)) p u = 0 := by
      let u₀ : Fin 5 → ℝ := u
      change fderiv ℝ (fun _ : Fin 5 → ℝ ↦ (Pi.single 4 1 : Fin 5 → ℝ)) p u₀ = 0
      rw [fderiv_const_apply, zero_apply]
    rw [ppWaveMetric5_cov_apply hcov hdiff u, hu₀, zero_add, zero_apply]
    refine funext fun i ↦ ?_
    change ppWaveGamma5 p u (Pi.single 4 1) i = (0 : Fin 5 → ℝ) i
    fin_cases i <;> simp [ppWaveGamma5]
  · change ppWaveBilin5CLM p (Pi.single 4 1) (Pi.single 4 1) = 1
    rw [ppWaveBilin5CLM_apply]
    simp

private def ppWaveGamma5Dir (u w : Fin 5 → ℝ) : (Fin 5 → ℝ) →L[ℝ] Fin 5 → ℝ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun d ↦ ppWaveGamma5 d u w
      map_add' := fun d₁ d₂ ↦ by
        ext i; fin_cases i <;> simp [ppWaveGamma5] <;> ring
      map_smul' := fun (r : ℝ) d ↦ by
        ext i; fin_cases i <;> simp [ppWaveGamma5] <;> ring }

/-- Explicit curvature tensor of `ppWaveMetric5`: the quadratic Christoffel terms cancel
identically, leaving `R(a, c)w = Γ_a(c, w) - Γ_c(a, w)`. -/
theorem ppWaveMetric5_curvatureTensor_apply
    {cov : CovariantDerivative 𝓘(ℝ, Fin 5 → ℝ) (Fin 5 → ℝ)
      (fun x : Fin 5 → ℝ ↦ TangentSpace 𝓘(ℝ, Fin 5 → ℝ) x)}
    [CovariantDerivative.ContMDiffCovariantDerivative cov ∞]
    (hcov : ppWaveMetric5.IsLeviCivitaConnection cov) (p a c w : Fin 5 → ℝ) :
    cov.curvatureTensor p a c w = ppWaveGamma5 a c w - ppWaveGamma5 c a w := by
  let Ca : Π y : Fin 5 → ℝ, TangentSpace 𝓘(ℝ, Fin 5 → ℝ) y := fun _ ↦ a
  let Cc : Π y : Fin 5 → ℝ, TangentSpace 𝓘(ℝ, Fin 5 → ℝ) y := fun _ ↦ c
  let Cw : Π y : Fin 5 → ℝ, TangentSpace 𝓘(ℝ, Fin 5 → ℝ) y := fun _ ↦ w
  have hCa : ContMDiff 𝓘(ℝ, Fin 5 → ℝ) 𝓘(ℝ, Fin 5 → ℝ).tangent ∞ (T% Ca) :=
    (contMDiff_vectorSpace_iff_contDiff (n := ∞)).2 contDiff_const
  have hCc : ContMDiff 𝓘(ℝ, Fin 5 → ℝ) 𝓘(ℝ, Fin 5 → ℝ).tangent ∞ (T% Cc) :=
    (contMDiff_vectorSpace_iff_contDiff (n := ∞)).2 contDiff_const
  have hCw : ContMDiff 𝓘(ℝ, Fin 5 → ℝ) 𝓘(ℝ, Fin 5 → ℝ).tangent ∞ (T% Cw) :=
    (contMDiff_vectorSpace_iff_contDiff (n := ∞)).2 contDiff_const
  have hbr : mlieBracket 𝓘(ℝ, Fin 5 → ℝ) Ca Cc p = 0 := mlieBracket_const_model_space a c p
  have hstep (u : Fin 5 → ℝ) :
      (fun y : Fin 5 → ℝ ↦ cov Cw y (u : TangentSpace 𝓘(ℝ, Fin 5 → ℝ) y)) =
        fun y ↦ ppWaveGamma5 y u w := by
    funext y
    have hdiff : DifferentiableAt ℝ (fun z ↦ (Cw z : Fin 5 → ℝ)) y := differentiableAt_const _
    have hcovy := ppWaveMetric5_cov_apply hcov hdiff u (p := y)
    have hfd : fderiv ℝ (fun z : Fin 5 → ℝ ↦ (Cw z : Fin 5 → ℝ)) y u = 0 := by
      change fderiv ℝ (fun _ : Fin 5 → ℝ ↦ w) y u = 0
      simp [fderiv_const_apply]
    rw [hcovy, hfd, zero_add]
  have hlin (u : Fin 5 → ℝ) :
      HasFDerivAt (fun y ↦ ppWaveGamma5 y u w) (ppWaveGamma5Dir u w) p :=
    (ppWaveGamma5Dir u w).hasFDerivAt
  have hquad : ppWaveGamma5 p a (ppWaveGamma5 p c w) = ppWaveGamma5 p c (ppWaveGamma5 p a w) := by
    ext i
    fin_cases i <;> simp [ppWaveGamma5]; ring
  change cov.curvatureTensor p (Ca p) (Cc p) (Cw p) = _
  rw [cov.curvatureTensor_apply p hCa hCc hCw, curvatureOperator_apply, hbr, map_zero, sub_zero]
  have h1 : cov (fun y ↦ cov Cw y (Cc y)) p (Ca p) =
      ppWaveGamma5 a c w + ppWaveGamma5 p a (ppWaveGamma5 p c w) := by
    change cov (fun y ↦ cov Cw y c) p a = _
    rw [hstep c, ppWaveMetric5_cov_apply hcov (hlin c).differentiableAt a, (hlin c).fderiv]
    rfl
  have h2 : cov (fun y ↦ cov Cw y (Ca y)) p (Cc p) =
      ppWaveGamma5 c a w + ppWaveGamma5 p c (ppWaveGamma5 p a w) := by
    change cov (fun y ↦ cov Cw y a) p c = _
    rw [hstep a, ppWaveMetric5_cov_apply hcov (hlin a).differentiableAt c, (hlin a).fderiv]
    rfl
  rw [h1, h2, hquad]
  abel

/-- `ppWaveMetric5` is Ricci-flat at every point `p : Fin 5 → ℝ`. -/
theorem ppWaveMetric5_ricciTensor_eq_zero
    {cov : CovariantDerivative 𝓘(ℝ, Fin 5 → ℝ) (Fin 5 → ℝ)
      (fun x : Fin 5 → ℝ ↦ TangentSpace 𝓘(ℝ, Fin 5 → ℝ) x)}
    [CovariantDerivative.ContMDiffCovariantDerivative cov ∞]
    (hcov : ppWaveMetric5.IsLeviCivitaConnection cov) (p : Fin 5 → ℝ) :
    cov.ricciTensor p = 0 := by
  ext a b
  let B : Module.Basis (Fin 5) ℝ (TangentSpace 𝓘(ℝ, Fin 5 → ℝ) p) := Pi.basisFun ℝ (Fin 5)
  have hBi (i : Fin 5) : B i = (Pi.single i 1 : TangentSpace 𝓘(ℝ, Fin 5 → ℝ) p) :=
    Pi.basisFun_apply ℝ (Fin 5) i
  have hrepr (v : TangentSpace 𝓘(ℝ, Fin 5 → ℝ) p) (i : Fin 5) :
      B.repr v i = (v : Fin 5 → ℝ) i := rfl
  rw [cov.ricciTensor_eq_sum p B a b, LinearMap.zero_apply, LinearMap.zero_apply,
    Fin.sum_univ_five]
  simp only [hrepr, hBi]
  rw [ppWaveMetric5_curvatureTensor_apply hcov p (Pi.single 0 1) a b,
    ppWaveMetric5_curvatureTensor_apply hcov p (Pi.single 1 1) a b,
    ppWaveMetric5_curvatureTensor_apply hcov p (Pi.single 2 1) a b,
    ppWaveMetric5_curvatureTensor_apply hcov p (Pi.single 3 1) a b,
    ppWaveMetric5_curvatureTensor_apply hcov p (Pi.single 4 1) a b]
  simp only [Pi.sub_apply, ppWaveGamma5, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val, Pi.single_apply, Fin.isValue]
  norm_num

/-- `ppWaveMetric5` is not flat: its curvature tensor is nonzero at every point `p : Fin 5 → ℝ`. -/
theorem ppWaveMetric5_curvatureTensor_ne_zero
    {cov : CovariantDerivative 𝓘(ℝ, Fin 5 → ℝ) (Fin 5 → ℝ)
      (fun x : Fin 5 → ℝ ↦ TangentSpace 𝓘(ℝ, Fin 5 → ℝ) x)}
    [CovariantDerivative.ContMDiffCovariantDerivative cov ∞]
    (hcov : ppWaveMetric5.IsLeviCivitaConnection cov) (p : Fin 5 → ℝ) :
    cov.curvatureTensor p ≠ 0 := by
  intro hzero
  have hcomp := congrArg (fun f : TangentSpace 𝓘(ℝ, Fin 5 → ℝ) p ↦ (f : Fin 5 → ℝ) 2)
    (congrArg (fun L ↦ L (Pi.single 2 1) (Pi.single 0 1) (Pi.single 0 1)) hzero)
  change (cov.curvatureTensor p (Pi.single 2 1) (Pi.single 0 1) (Pi.single 0 1) : Fin 5 → ℝ) 2 = 0
    at hcomp
  rw [ppWaveMetric5_curvatureTensor_apply hcov p (Pi.single 2 1) (Pi.single 0 1) (Pi.single 0 1)]
    at hcomp
  simp only [Pi.sub_apply, ppWaveGamma5, Matrix.cons_val, Pi.single_apply, Fin.isValue] at hcomp
  norm_num at hcomp

/-- Combined 5D sharpness witness: `ppWaveMetric5.leviCivitaConnection` is a Ricci-flat smooth
Levi-Civita connection for a 5D Lorentzian metric admitting a smooth parallel spacelike vector
field `ppWaveParallelVec5` (`g(V, V) = 1`), yet has nonvanishing curvature everywhere. -/
theorem exists_5d_lorentzian_ricciFlat_parallel_nonnull_nonflat :
    ∃ (cov : CovariantDerivative 𝓘(ℝ, Fin 5 → ℝ) (Fin 5 → ℝ)
        (fun x : Fin 5 → ℝ ↦ TangentSpace 𝓘(ℝ, Fin 5 → ℝ) x)),
      ∃ (_ : CovariantDerivative.ContMDiffCovariantDerivative cov ∞),
        TauCeti.Manifold.IsLorentzianMetric 4 ppWaveMetric5 ∧
        ppWaveMetric5.IsLeviCivitaConnection cov ∧
        (∀ p, cov.ricciTensor p = 0) ∧
        ContMDiff 𝓘(ℝ, Fin 5 → ℝ) 𝓘(ℝ, Fin 5 → ℝ).tangent ∞ (T% ppWaveParallelVec5) ∧
        (∀ p, cov ppWaveParallelVec5 p = 0) ∧
        (∀ p, ppWaveMetric5 p (ppWaveParallelVec5 p) (ppWaveParallelVec5 p) = 1) ∧
        (∀ p, cov.curvatureTensor p ≠ 0) := by
  let cov := ppWaveMetric5.leviCivitaConnection
  have hcov := ppWaveMetric5.isLeviCivitaConnection_leviCivitaConnection
  let _ : CovariantDerivative.ContMDiffCovariantDerivative cov ∞ :=
    hcov.contMDiffCovariantDerivative le_rfl
  exact ⟨cov, inferInstance, isLorentzianMetric_ppWaveMetric5, hcov,
    ppWaveMetric5_ricciTensor_eq_zero hcov, contMDiff_ppWaveParallelVec5,
    fun p ↦ (ppWaveMetric5_parallelVec5_isParallel hcov p).1,
    fun p ↦ (ppWaveMetric5_parallelVec5_isParallel hcov p).2,
    ppWaveMetric5_curvatureTensor_ne_zero hcov⟩

end PseudoRiemannian

end
