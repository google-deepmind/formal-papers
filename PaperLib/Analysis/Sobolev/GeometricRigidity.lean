module

public import PaperLib.Analysis.Matrix.SpecialOrthogonalDistance
public import TauCeti.Analysis.Sobolev.LipschitzDomain.Basic
public import TauCeti.Analysis.Sobolev.W1p.Basic

import PaperLib.Analysis.ConvexPolyhedronSobolev.ConvexLipschitzDomain
import TauCeti.Analysis.Sobolev.WeakDeriv.Lipschitz
import TauCeti.Analysis.Sobolev.WeakDeriv.MeasurePreserving
import TauCeti.Analysis.Sobolev.WeakDeriv.Translation.Basic
import TauCeti.Analysis.Sobolev.WeakDeriv.Translation.DifferenceQuotient
import TauCeti.Analysis.Sobolev.WeakDeriv.Translation.IntervalIndicator
import TauCeti.Analysis.Sobolev.WeakDeriv.Translation.Invariant
import TauCeti.Analysis.Sobolev.WeakDeriv.Translation.RadonNikodym

/-!
# Vector-Valued $W^{1,2}$ Geometric Rigidity, Base Cases, and Scale Invariance

This module develops vector-valued first-order Sobolev regularity, the quantitative nonlinear $L^2$
geometric rigidity predicate, unconditional base cases, disconnectedness sharpness, and homothety /
translation invariance under standard Lean axioms:

1. **Euclidean Jacobian matrix equivalence and vector-valued $W^{1,2}$ regularity**
   (`GeometricRigidity.fderivMatrix`, `GeometricRigidity.fderivMatrixCLE`,
   `GeometricRigidity.MemVectorW12`, `GeometricRigidity.memVectorW12_of_lipschitzOnWith`).
2. **Quantitative $L^2$ geometric rigidity predicate, base cases, and disconnectedness sharpness**
   (`GeometricRigidity.HasGeometricRigidityBound`,
   `GeometricRigidity.hasGeometricRigidityBound_fin_one`, `GeometricRigidity.memVectorW12_affine`,
   `GeometricRigidity.exists_mem_specialOrthogonalGroup_setIntegral_affine_eq`,
   `GeometricRigidity.twoBallOpens`,
   `GeometricRigidity.not_exists_hasGeometricRigidityBound_twoBallOpens`).
3. **Positive dilations and translations of open sets and invariance of the rigidity constant**
   (`TopologicalSpace.Opens.smulPos`, `TopologicalSpace.Opens.vadd`,
   `GeometricRigidity.MemVectorW12.smulPos_pullback`,
   `GeometricRigidity.HasGeometricRigidityBound.smulPos`,
   `GeometricRigidity.hasGeometricRigidityBound_smulPos_iff`,
   `GeometricRigidity.MemVectorW12.vadd_pullback`,
   `GeometricRigidity.HasGeometricRigidityBound.vadd`,
   `GeometricRigidity.hasGeometricRigidityBound_vadd_iff`).

## Main declarations

* `GeometricRigidity.fderivMatrix`, `GeometricRigidity.fderivMatrixCLE`,
  `GeometricRigidity.MemVectorW12`, `GeometricRigidity.MemVectorW12.integrableOn_norm_sub_sq`,
  `GeometricRigidity.MemVectorW12.integrableOn_distSpecialOrthogonal_sq`,
  `GeometricRigidity.memVectorW12_of_lipschitzOnWith`.
* `GeometricRigidity.HasGeometricRigidityBound`,
  `GeometricRigidity.HasGeometricRigidityBound.isBounded`,
  `GeometricRigidity.HasGeometricRigidityBound.exists_integral_le`,
  `GeometricRigidity.HasGeometricRigidityBound.mono`,
  `GeometricRigidity.HasGeometricRigidityBound.exists_sqrt_integral_le`,
  `GeometricRigidity.hasGeometricRigidityBound_fin_one`, `GeometricRigidity.memVectorW12_affine`,
  `GeometricRigidity.exists_mem_specialOrthogonalGroup_setIntegral_affine_eq`.
* `GeometricRigidity.euclideanSplitLinearIsometryEquiv`,
  `GeometricRigidity.euclideanSplitAffineIsometryEquiv`, `GeometricRigidity.twoBallOpens`,
  `GeometricRigidity.nonempty_twoBallOpens`, `GeometricRigidity.isBounded_twoBallOpens`,
  `GeometricRigidity.isLipschitzDomain_twoBallOpens`,
  `GeometricRigidity.not_isConnected_twoBallOpens`,
  `GeometricRigidity.not_exists_hasGeometricRigidityBound_twoBallOpens`.
* `TopologicalSpace.Opens.smulPos`, `TopologicalSpace.Opens.coe_smulPos`,
  `TopologicalSpace.Opens.mem_smulPos`, `TopologicalSpace.Opens.smulPos_one`,
  `TopologicalSpace.Opens.smulPos_smulPos`, `TopologicalSpace.Opens.smulPos_inv_cancel`,
  `TopologicalSpace.Opens.vadd`, `TopologicalSpace.Opens.coe_vadd`,
  `TopologicalSpace.Opens.mem_vadd`, `TopologicalSpace.Opens.vadd_zero`,
  `TopologicalSpace.Opens.vadd_vadd`, `TopologicalSpace.Opens.neg_vadd_cancel`.
* `GeometricRigidity.MemVectorW12.smulPos_pullback`,
  `GeometricRigidity.HasGeometricRigidityBound.smulPos`,
  `GeometricRigidity.hasGeometricRigidityBound_smulPos_iff`,
  `GeometricRigidity.MemVectorW12.vadd_pullback`,
  `GeometricRigidity.HasGeometricRigidityBound.vadd`,
  `GeometricRigidity.hasGeometricRigidityBound_vadd_iff`.

## References

* Alexisz Tamás Gaál, *Long range order in a hard disk model in statistical mechanics*,
  arXiv:1311.5523 (2013) (source licensed under CC BY 3.0).
-/

public section

open Bornology Filter MeasureTheory Metric Set TopologicalSpace
open scoped ENNReal InnerProductSpace Matrix Matrix.Norms.Frobenius NNReal Pointwise Topology

/-! ### 1. Positive Dilations and Translations of Open Sets -/

namespace TopologicalSpace.Opens

section SmulPos

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Positive scalar dilation `α • U` of an open set `U : Opens E` by `α > 0`. -/
noncomputable def smulPos {α : ℝ} (hα : 0 < α) (U : Opens E) : Opens E :=
  ⟨α • (U : Set E), (isHomeomorph_smul₀ hα.ne').isOpenMap _ U.isOpen⟩

/-- Definitional unfolding of `TopologicalSpace.Opens.smulPos`. -/
theorem smulPos_def {α : ℝ} (hα : 0 < α) (U : Opens E) :
    Opens.smulPos hα U = ⟨α • (U : Set E), (isHomeomorph_smul₀ hα.ne').isOpenMap _ U.isOpen⟩ := by
  rfl

@[simp, grind =]
theorem coe_smulPos {α : ℝ} (hα : 0 < α) (U : Opens E) :
    (Opens.smulPos hα U : Set E) = α • (U : Set E) := by
  rfl

@[simp, grind =]
theorem mem_smulPos {α : ℝ} (hα : 0 < α) {U : Opens E} {y : E} :
    y ∈ Opens.smulPos hα U ↔ α⁻¹ • y ∈ U := by
  change y ∈ α • (U : Set E) ↔ α⁻¹ • y ∈ (U : Set E)
  exact mem_smul_set_iff_inv_smul_mem₀ hα.ne' (U : Set E) y

@[simp, grind =]
theorem smulPos_one (U : Opens E) : Opens.smulPos zero_lt_one U = U := by
  ext x
  simp

/-- Iterated positive dilation multiplies the dilation factors. -/
theorem smulPos_smulPos {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) (U : Opens E) :
    Opens.smulPos hα (Opens.smulPos hβ U) = Opens.smulPos (mul_pos hα hβ) U := by
  ext x
  change x ∈ α • (β • (U : Set E)) ↔ x ∈ (α * β) • (U : Set E)
  rw [smul_smul]

/-- Dilating by `α⁻¹` cancels dilation by `α > 0`. -/
@[simp]
theorem smulPos_inv_cancel {α : ℝ} (hα : 0 < α) (U : Opens E) :
    Opens.smulPos (inv_pos.mpr hα) (Opens.smulPos hα U) = U := by
  ext x
  change x ∈ α⁻¹ • (α • (U : Set E)) ↔ x ∈ (U : Set E)
  rw [inv_smul_smul₀ hα.ne']

end SmulPos

section VAdd

variable {E : Type*} [NormedAddCommGroup E]

/-- Spatial translation `a +ᵥ U` of an open set `U : Opens E` by `a : E`. -/
noncomputable def vadd (a : E) (U : Opens E) : Opens E :=
  ⟨a +ᵥ (U : Set E), by
    have heq : a +ᵥ (U : Set E) = (a + ·) '' (U : Set E) := by
      ext x
      rw [mem_vadd_set, mem_image]
      exact ⟨fun ⟨y, hy, hx⟩ ↦ ⟨y, hy, hx⟩, fun ⟨y, hy, hx⟩ ↦ ⟨y, hy, hx⟩⟩
    rw [heq]
    exact (Homeomorph.addLeft a).isOpenMap _ U.isOpen⟩

/-- Definitional unfolding of `TopologicalSpace.Opens.vadd`. -/
theorem vadd_def (a : E) (U : Opens E) :
    (Opens.vadd a U : Set E) = a +ᵥ (U : Set E) := by
  rfl

@[simp, grind =]
theorem coe_vadd (a : E) (U : Opens E) :
    (Opens.vadd a U : Set E) = a +ᵥ (U : Set E) := by
  rfl

@[simp, grind =]
theorem mem_vadd {a : E} {U : Opens E} {y : E} :
    y ∈ Opens.vadd a U ↔ y - a ∈ U := by
  change y ∈ a +ᵥ (U : Set E) ↔ y - a ∈ (U : Set E)
  rw [mem_vadd_set]
  exact ⟨fun ⟨x, hx, hy⟩ ↦ by subst hy; simpa [vadd_eq_add] using hx,
    fun hx ↦ ⟨y - a, hx, by simp [vadd_eq_add]⟩⟩

@[simp, grind =]
theorem vadd_zero (U : Opens E) : Opens.vadd (0 : E) U = U := by
  ext x
  simp

/-- Iterated translation adds the translation vectors. -/
theorem vadd_vadd (a b : E) (U : Opens E) :
    Opens.vadd a (Opens.vadd b U) = Opens.vadd (a + b) U := by
  ext x
  change x ∈ a +ᵥ (b +ᵥ (U : Set E)) ↔ x ∈ (a + b) +ᵥ (U : Set E)
  rw [_root_.vadd_vadd]

/-- Translating by `-a` cancels translating by `a`. -/
@[simp]
theorem neg_vadd_cancel (a : E) (U : Opens E) :
    Opens.vadd (-a) (Opens.vadd a U) = U := by
  rw [vadd_vadd, neg_add_cancel, vadd_zero]

end VAdd

end TopologicalSpace.Opens

/-! ### 2. Euclidean Jacobian Matrix Isomorphism and Vector-Valued $W^{1,2}$ Maps -/

namespace GeometricRigidity

private theorem frobenius_norm_sq_eq_sum_sq_aux {m n : Type*} [Fintype m] [Fintype n]
    (A : Matrix m n ℝ) : ‖A‖ ^ 2 = ∑ i : m, ∑ j : n, A i j ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, Matrix.frobenius_real_inner_eq_sum_mul]
  exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ (sq (A i j)).symm

/-- Canonical matrix `Matrix.of fun i j ↦ L (EuclideanSpace.single j 1) i` of a continuous linear
endomorphism `L` on `EuclideanSpace ℝ (Fin n)`. -/
noncomputable def fderivMatrix {n : ℕ}
    (L : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)) :
    Matrix (Fin n) (Fin n) ℝ := Matrix.of fun i j ↦ L (EuclideanSpace.single j 1) i

/-- Definitional unfolding of `GeometricRigidity.fderivMatrix`. -/
theorem fderivMatrix_def {n : ℕ} (L : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)) :
    fderivMatrix L = Matrix.of fun i j ↦ L (EuclideanSpace.single j 1) i := by rfl

@[simp, grind =]
theorem fderivMatrix_apply {n : ℕ} (L : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n))
    (i j : Fin n) : fderivMatrix L i j = L (EuclideanSpace.single j 1) i := by rfl

/-- Applying `Matrix.toEuclideanLin` to `fderivMatrix L` recovers `L` as a linear map. -/
@[simp]
theorem toEuclideanLin_fderivMatrix {n : ℕ}
    (L : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)) :
    Matrix.toEuclideanLin (fderivMatrix L) =
      (L : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n)) := by
  ext v i
  have hv : v = ∑ j : Fin n, v j • EuclideanSpace.single j 1 := by
    ext k; rw [WithLp.ofLp_sum, Finset.sum_apply]; simp [EuclideanSpace.single]
  conv_rhs => rw [hv]
  rw [ContinuousLinearMap.coe_coe, map_sum, WithLp.ofLp_sum, Finset.sum_apply]
  change (fderivMatrix L *ᵥ v.ofLp) i = _
  simp [Matrix.mulVec, dotProduct, fderivMatrix_apply, mul_comm]

/-- Applying `(Matrix.toEuclideanLin (fderivMatrix L)).toContinuousLinearMap` recovers `L`. -/
theorem toContinuousLinearMap_toEuclideanLin_fderivMatrix {n : ℕ}
    (L : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)) :
    (Matrix.toEuclideanLin (fderivMatrix L)).toContinuousLinearMap = L := by
  ext v i; exact LinearMap.congr_fun (toEuclideanLin_fderivMatrix L) v ▸ rfl

/-- `fderivMatrix` is the left inverse of `M ↦ (Matrix.toEuclideanLin M).toContinuousLinearMap`. -/
@[simp, grind =]
theorem fderivMatrix_toEuclideanLin {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) :
    fderivMatrix (Matrix.toEuclideanLin M).toContinuousLinearMap = M := by
  ext i j
  simp only [fderivMatrix_apply, LinearMap.coe_toContinuousLinearMap']
  change (M *ᵥ (EuclideanSpace.single j (1 : ℝ)).ofLp) i = M i j
  simp [Matrix.mulVec, dotProduct]

@[simp, grind =]
theorem fderivMatrix_id {n : ℕ} :
    fderivMatrix (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n))) = 1 := by
  ext i j; simp [fderivMatrix_apply, EuclideanSpace.single, PiLp.single_apply, Matrix.one_apply]

@[simp, grind =]
theorem fderivMatrix_zero {n : ℕ} :
    fderivMatrix (0 : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)) = 0 := by
  ext i j; simp

@[simp, grind =]
theorem fderivMatrix_neg {n : ℕ} (L : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)) :
    fderivMatrix (-L) = -fderivMatrix L := by ext i j; simp

@[simp, grind =]
theorem fderivMatrix_add {n : ℕ}
    (L₁ L₂ : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)) :
    fderivMatrix (L₁ + L₂) = fderivMatrix L₁ + fderivMatrix L₂ := by ext i j; simp

@[simp, grind =]
theorem fderivMatrix_sub {n : ℕ}
    (L₁ L₂ : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)) :
    fderivMatrix (L₁ - L₂) = fderivMatrix L₁ - fderivMatrix L₂ := by ext i j; simp

@[simp, grind =]
theorem fderivMatrix_smul {n : ℕ} (c : ℝ)
    (L : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)) :
    fderivMatrix (c • L) = c • fderivMatrix L := by ext i j; simp

/-- Continuous linear equivalence between continuous linear endomorphisms of
`EuclideanSpace ℝ (Fin n)` and `Matrix (Fin n) (Fin n) ℝ` equipped with the Frobenius norm. -/
noncomputable def fderivMatrixCLE {n : ℕ} :
    (EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)) ≃L[ℝ] Matrix (Fin n) (Fin n) ℝ :=
  LinearEquiv.toContinuousLinearEquiv
    { toFun := fderivMatrix, map_add' := fderivMatrix_add, map_smul' := fderivMatrix_smul,
      invFun := fun M ↦ (Matrix.toEuclideanLin M).toContinuousLinearMap,
      left_inv := toContinuousLinearMap_toEuclideanLin_fderivMatrix,
      right_inv := fderivMatrix_toEuclideanLin }

@[simp, grind =]
theorem fderivMatrixCLE_apply {n : ℕ}
    (L : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)) :
    fderivMatrixCLE L = fderivMatrix L := by rfl

@[simp, grind =]
theorem fderivMatrixCLE_symm_apply {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) :
    fderivMatrixCLE.symm M = (Matrix.toEuclideanLin M).toContinuousLinearMap := by rfl

/-- Frobenius norm bound `‖fderivMatrix L‖ ≤ √n * ‖L‖` in terms of the operator norm of `L`. -/
theorem norm_fderivMatrix_le {n : ℕ}
    (L : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)) :
    ‖fderivMatrix L‖ ≤ √(n : ℝ) * ‖L‖ := by
  refine (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp ?_
  rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg n), frobenius_norm_sq_eq_sum_sq_aux,
    Finset.sum_comm]
  calc ∑ j : Fin n, ∑ i : Fin n, (fderivMatrix L i j) ^ 2
      = ∑ j : Fin n, ‖L (EuclideanSpace.single j 1)‖ ^ 2 := by
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [EuclideanSpace.norm_sq_eq]
        exact Finset.sum_congr rfl fun i _ ↦ by simp [Real.norm_eq_abs, sq_abs]
    _ ≤ ∑ _j : Fin n, ‖L‖ ^ 2 := Finset.sum_le_sum fun j _ ↦ by
        have hle := L.le_opNorm (EuclideanSpace.single j 1)
        have h1 : ‖(EuclideanSpace.single j (1 : ℝ) : EuclideanSpace ℝ (Fin n))‖ = 1 := by
          refine (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp ?_
          rw [EuclideanSpace.norm_sq_eq]; simp [EuclideanSpace.single]
        rw [h1, mul_one] at hle
        exact pow_le_pow_left₀ (norm_nonneg _) hle 2
    _ = (n : ℝ) * ‖L‖ ^ 2 := by rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]

section SobolevAndRigidity

variable {n : ℕ}

/-- Vector-valued Sobolev membership $(v, Dv) \in W^{1,2}(U, \mathbb{R}^n)$: `Dv` is a weak Fréchet
derivative of `v` on `U` with respect to Lebesgue `volume`, `v ∈ L²(U)`, and the Jacobian matrix
field `x ↦ fderivMatrix (Dv x)` belongs to `L²(U, ℝ^{n×n})` under the Frobenius norm. -/
def MemVectorW12 (U : Opens (EuclideanSpace ℝ (Fin n)))
    (v : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (Dv : EuclideanSpace ℝ (Fin n) →
      (EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n))) : Prop :=
  TauCeti.HasWeakFDerivOn volume U v Dv ∧
    MemLp v 2 (volume.restrict U) ∧
    MemLp (fun x ↦ fderivMatrix (Dv x)) 2 (volume.restrict U)

/-- Definitional unfolding of `GeometricRigidity.MemVectorW12`. -/
theorem memVectorW12_def (U : Opens (EuclideanSpace ℝ (Fin n)))
    (v : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (Dv : EuclideanSpace ℝ (Fin n) →
      (EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n))) :
    MemVectorW12 U v Dv =
      (TauCeti.HasWeakFDerivOn volume U v Dv ∧ MemLp v 2 (volume.restrict U) ∧
        MemLp (fun x ↦ fderivMatrix (Dv x)) 2 (volume.restrict U)) := by rfl

/-- Equivalence characterization of `GeometricRigidity.MemVectorW12`. -/
@[grind =]
theorem memVectorW12_iff {U : Opens (EuclideanSpace ℝ (Fin n))}
    {v : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {Dv : EuclideanSpace ℝ (Fin n) →
      (EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n))} :
    MemVectorW12 U v Dv ↔
      TauCeti.HasWeakFDerivOn volume U v Dv ∧ MemLp v 2 (volume.restrict U) ∧
        MemLp (fun x ↦ fderivMatrix (Dv x)) 2 (volume.restrict U) := Iff.rfl

/-- Projection to weak differentiability `TauCeti.HasWeakFDerivOn volume U v Dv`. -/
theorem MemVectorW12.hasWeakFDerivOn {U : Opens (EuclideanSpace ℝ (Fin n))}
    {v : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {Dv : EuclideanSpace ℝ (Fin n) → (EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n))}
    (h : MemVectorW12 U v Dv) : TauCeti.HasWeakFDerivOn volume U v Dv := h.1

/-- Projection to `MemLp v 2 (volume.restrict U)`. -/
theorem MemVectorW12.memLp_value {U : Opens (EuclideanSpace ℝ (Fin n))}
    {v : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {Dv : EuclideanSpace ℝ (Fin n) → (EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n))}
    (h : MemVectorW12 U v Dv) : MemLp v 2 (volume.restrict U) := h.2.1

/-- Projection to `MemLp (fun x ↦ fderivMatrix (Dv x)) 2 (volume.restrict U)`. -/
theorem MemVectorW12.memLp_fderivMatrix {U : Opens (EuclideanSpace ℝ (Fin n))}
    {v : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {Dv : EuclideanSpace ℝ (Fin n) → (EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n))}
    (h : MemVectorW12 U v Dv) : MemLp (fun x ↦ fderivMatrix (Dv x)) 2 (volume.restrict U) := h.2.2

/-- On a bounded open set `U`, `x ↦ ‖fderivMatrix (Dv x) - M‖ ^ 2` is integrable on `U`. -/
theorem MemVectorW12.integrableOn_norm_sub_sq {U : Opens (EuclideanSpace ℝ (Fin n))}
    {v : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {Dv : EuclideanSpace ℝ (Fin n) →
      (EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n))}
    (h : MemVectorW12 U v Dv) (hbdd : IsBounded (U : Set (EuclideanSpace ℝ (Fin n))))
    (M : Matrix (Fin n) (Fin n) ℝ) :
    IntegrableOn (fun x ↦ ‖fderivMatrix (Dv x) - M‖ ^ 2)
      (U : Set (EuclideanSpace ℝ (Fin n))) volume := by
  have : Fact ((volume : Measure (EuclideanSpace ℝ (Fin n))) (U : Set _) < ⊤) :=
    ⟨hbdd.measure_lt_top⟩
  exact (h.memLp_fderivMatrix.sub (memLp_const M)).norm.integrable_sq

/-- On a bounded open set `U`, `x ↦ (Matrix.distSpecialOrthogonal (fderivMatrix (Dv x))) ^ 2` is
integrable on `U`. -/
theorem MemVectorW12.integrableOn_distSpecialOrthogonal_sq {U : Opens (EuclideanSpace ℝ (Fin n))}
    {v : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {Dv : EuclideanSpace ℝ (Fin n) →
      (EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n))}
    (h : MemVectorW12 U v Dv) (hbdd : IsBounded (U : Set (EuclideanSpace ℝ (Fin n)))) :
    IntegrableOn (fun x ↦ (Matrix.distSpecialOrthogonal (fderivMatrix (Dv x))) ^ 2)
      (U : Set (EuclideanSpace ℝ (Fin n))) volume := by
  have hmeas : AEStronglyMeasurable
      (fun x ↦ (Matrix.distSpecialOrthogonal (fderivMatrix (Dv x))) ^ 2) (volume.restrict U) :=
    (Matrix.continuous_distSpecialOrthogonal.pow 2).comp_aestronglyMeasurable
      h.memLp_fderivMatrix.aestronglyMeasurable
  refine (h.integrableOn_norm_sub_sq hbdd 1).mono' hmeas (Eventually.of_forall fun x ↦ ?_)
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  exact pow_le_pow_left₀ (Matrix.distSpecialOrthogonal_nonneg _)
    (Matrix.distSpecialOrthogonal_le_norm_sub _ (Submonoid.one_mem _)) 2

/-- Every map `v` that is `K`-Lipschitz on a bounded open set `U ⊆ EuclideanSpace ℝ (Fin n)`
belongs to `W^{1,2}(U, ℝⁿ)` with its classical a.e. Fréchet derivative `fderiv ℝ v`. -/
theorem memVectorW12_of_lipschitzOnWith {U : Opens (EuclideanSpace ℝ (Fin n))}
    {v : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} {K : ℝ≥0}
    (hbdd : IsBounded (U : Set (EuclideanSpace ℝ (Fin n))))
    (hlip : LipschitzOnWith K v (U : Set (EuclideanSpace ℝ (Fin n)))) :
    MemVectorW12 U v (fderiv ℝ v) := by
  have : Fact ((volume : Measure (EuclideanSpace ℝ (Fin n))) (U : Set _) < ⊤) :=
    ⟨hbdd.measure_lt_top⟩
  have hloc : LocallyLipschitzOn (U : Set (EuclideanSpace ℝ (Fin n))) v := fun _ _ ↦
    ⟨K, U, self_mem_nhdsWithin, hlip⟩
  refine ⟨hloc.hasWeakFDerivOn_fderiv, ?_, ?_⟩
  · rcases eq_empty_or_nonempty (U : Set (EuclideanSpace ℝ (Fin n))) with hU0 | ⟨x₀, hx₀⟩
    · simp [hU0]
    · obtain ⟨R, hR⟩ := hbdd.subset_closedBall x₀
      refine MemLp.of_bound (hlip.continuousOn.aestronglyMeasurable U.isOpen.measurableSet)
        (‖v x₀‖ + K * max R 0) ?_
      filter_upwards [ae_restrict_mem U.isOpen.measurableSet] with x hx
      have hdist : dist x x₀ ≤ max R 0 :=
        (mem_closedBall.mp (hR hx)).trans (le_max_left R 0)
      calc ‖v x‖ ≤ ‖v x₀‖ + ‖v x - v x₀‖ := norm_le_insert' (v x) (v x₀)
        _ = ‖v x₀‖ + dist (v x) (v x₀) := by rw [dist_eq_norm]
        _ ≤ ‖v x₀‖ + K * dist x x₀ := by gcongr; exact hlip.dist_le_mul x hx x₀ hx₀
        _ ≤ ‖v x₀‖ + K * max R 0 := by gcongr
  · have hmeas : AEStronglyMeasurable (fun x ↦ fderivMatrix (fderiv ℝ v x))
        (volume.restrict U) :=
      (fderivMatrixCLE (n := n)).continuous.comp_aestronglyMeasurable
        (measurable_fderiv ℝ v).aestronglyMeasurable
    refine MemLp.of_bound hmeas (√(n : ℝ) * K) ?_
    filter_upwards [ae_restrict_mem U.isOpen.measurableSet] with x hx
    have hop : ‖fderiv ℝ v x‖ ≤ K := norm_fderiv_le_of_lipschitzOn ℝ (U.isOpen.mem_nhds hx) hlip
    exact (norm_fderivMatrix_le _).trans (mul_le_mul_of_nonneg_left hop (Real.sqrt_nonneg _))

/-- Quantitative $L^2$ geometric rigidity predicate on a bounded open set
`U ⊆ EuclideanSpace ℝ (Fin n)` with constant `C`: `U` is bounded (guaranteeing finite Lebesgue
measure and `L¹(U)` integrability of both integrands for every `(v, Dv) ∈ W^{1,2}(U, ℝⁿ)`),
`0 ≤ C`, and every `(v, Dv)` satisfying `MemVectorW12 U v Dv` admits `R ∈ SO(n)` with
`∫ x in U, ‖fderivMatrix (Dv x) - R‖ ^ 2 ≤ C ^ 2 * ∫ x in U, (distSpecialOrthogonal (Dv x)) ^ 2`. -/
def HasGeometricRigidityBound (U : Opens (EuclideanSpace ℝ (Fin n))) (C : ℝ) : Prop :=
  IsBounded (U : Set (EuclideanSpace ℝ (Fin n))) ∧
    0 ≤ C ∧
    ∀ (v : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
      (Dv : EuclideanSpace ℝ (Fin n) →
        (EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n))),
      MemVectorW12 U v Dv →
        ∃ R ∈ Matrix.specialOrthogonalGroup (Fin n) ℝ,
          ∫ x in (U : Set (EuclideanSpace ℝ (Fin n))), ‖fderivMatrix (Dv x) - R‖ ^ 2 ≤
            C ^ 2 * ∫ x in (U : Set (EuclideanSpace ℝ (Fin n))),
              (Matrix.distSpecialOrthogonal (fderivMatrix (Dv x))) ^ 2

/-- Definitional unfolding of `GeometricRigidity.HasGeometricRigidityBound`. -/
theorem hasGeometricRigidityBound_def (U : Opens (EuclideanSpace ℝ (Fin n))) (C : ℝ) :
    HasGeometricRigidityBound U C =
      (IsBounded (U : Set (EuclideanSpace ℝ (Fin n))) ∧
        0 ≤ C ∧ ∀ v Dv, MemVectorW12 U v Dv → ∃ R ∈ Matrix.specialOrthogonalGroup (Fin n) ℝ,
          ∫ x in (U : Set (EuclideanSpace ℝ (Fin n))), ‖fderivMatrix (Dv x) - R‖ ^ 2 ≤
            C ^ 2 * ∫ x in (U : Set (EuclideanSpace ℝ (Fin n))),
              (Matrix.distSpecialOrthogonal (fderivMatrix (Dv x))) ^ 2) := by rfl

/-- Equivalence characterization of `GeometricRigidity.HasGeometricRigidityBound`. -/
@[grind =]
theorem hasGeometricRigidityBound_iff {U : Opens (EuclideanSpace ℝ (Fin n))} {C : ℝ} :
    HasGeometricRigidityBound U C ↔
      IsBounded (U : Set (EuclideanSpace ℝ (Fin n))) ∧
        0 ≤ C ∧ ∀ v Dv, MemVectorW12 U v Dv → ∃ R ∈ Matrix.specialOrthogonalGroup (Fin n) ℝ,
          ∫ x in (U : Set (EuclideanSpace ℝ (Fin n))), ‖fderivMatrix (Dv x) - R‖ ^ 2 ≤
            C ^ 2 * ∫ x in (U : Set (EuclideanSpace ℝ (Fin n))),
              (Matrix.distSpecialOrthogonal (fderivMatrix (Dv x))) ^ 2 := Iff.rfl

/-- Any domain `U` satisfying `HasGeometricRigidityBound U C` is bounded. -/
theorem HasGeometricRigidityBound.isBounded {U : Opens (EuclideanSpace ℝ (Fin n))} {C : ℝ}
    (h : HasGeometricRigidityBound U C) : IsBounded (U : Set (EuclideanSpace ℝ (Fin n))) := h.1

/-- Any geometric rigidity constant `C` is nonnegative. -/
theorem HasGeometricRigidityBound.nonneg {U : Opens (EuclideanSpace ℝ (Fin n))} {C : ℝ}
    (h : HasGeometricRigidityBound U C) : 0 ≤ C := h.2.1

/-- Projection of `HasGeometricRigidityBound` to the rotation-existence bound for a given
`(v, Dv) ∈ W^{1,2}(U, ℝⁿ)`. -/
theorem HasGeometricRigidityBound.exists_integral_le {U : Opens (EuclideanSpace ℝ (Fin n))} {C : ℝ}
    (h : HasGeometricRigidityBound U C)
    {v : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {Dv : EuclideanSpace ℝ (Fin n) →
      (EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n))}
    (hv : MemVectorW12 U v Dv) :
    ∃ R ∈ Matrix.specialOrthogonalGroup (Fin n) ℝ,
      ∫ x in (U : Set (EuclideanSpace ℝ (Fin n))), ‖fderivMatrix (Dv x) - R‖ ^ 2 ≤
        C ^ 2 * ∫ x in (U : Set (EuclideanSpace ℝ (Fin n))),
          (Matrix.distSpecialOrthogonal (fderivMatrix (Dv x))) ^ 2 :=
  h.2.2 v Dv hv

/-- Monotonicity of `HasGeometricRigidityBound` in the constant `C`. -/
theorem HasGeometricRigidityBound.mono {U : Opens (EuclideanSpace ℝ (Fin n))}
    {C₁ C₂ : ℝ} (h : HasGeometricRigidityBound U C₁) (hC : C₁ ≤ C₂) :
    HasGeometricRigidityBound U C₂ := by
  refine ⟨h.isBounded, h.nonneg.trans hC, fun v Dv hv ↦ ?_⟩
  obtain ⟨R, hR, hbound⟩ := h.exists_integral_le hv
  exact ⟨R, hR, hbound.trans (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ h.nonneg hC 2)
    (integral_nonneg fun _ ↦ sq_nonneg _))⟩

/-- Square-root $L^2$-seminorm form of `HasGeometricRigidityBound`. -/
theorem HasGeometricRigidityBound.exists_sqrt_integral_le
    {U : Opens (EuclideanSpace ℝ (Fin n))} {C : ℝ} (h : HasGeometricRigidityBound U C)
    {v : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {Dv : EuclideanSpace ℝ (Fin n) →
      (EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n))}
    (hv : MemVectorW12 U v Dv) :
    ∃ R ∈ Matrix.specialOrthogonalGroup (Fin n) ℝ,
      √(∫ x in (U : Set (EuclideanSpace ℝ (Fin n))), ‖fderivMatrix (Dv x) - R‖ ^ 2) ≤
        C * √(∫ x in (U : Set (EuclideanSpace ℝ (Fin n))),
          (Matrix.distSpecialOrthogonal (fderivMatrix (Dv x))) ^ 2) := by
  obtain ⟨R, hR, hbound⟩ := h.exists_integral_le hv
  refine ⟨R, hR, (Real.sqrt_le_sqrt hbound).trans_eq ?_⟩
  rw [Real.sqrt_mul (sq_nonneg C), Real.sqrt_sq h.nonneg]

/-- **Affine map $W^{1,2}$ membership**: on any bounded open set `U`, `x ↦ b + A x` belongs to
`MemVectorW12` with constant weak derivative `(Matrix.toEuclideanLin A).toContinuousLinearMap`. -/
theorem memVectorW12_affine {U : Opens (EuclideanSpace ℝ (Fin n))}
    (hbdd : IsBounded (U : Set (EuclideanSpace ℝ (Fin n))))
    (A : Matrix (Fin n) (Fin n) ℝ) (b : EuclideanSpace ℝ (Fin n)) :
    MemVectorW12 U (fun x ↦ b + Matrix.toEuclideanLin A x)
      (fun _ ↦ (Matrix.toEuclideanLin A).toContinuousLinearMap) := by
  let L : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) :=
    (Matrix.toEuclideanLin A).toContinuousLinearMap
  have hfun : (fun x ↦ b + Matrix.toEuclideanLin A x) = fun x ↦ b + L x := rfl
  have hderiv : fderiv ℝ (fun y ↦ b + L y) = fun _ ↦ L := by
    ext x v
    have hd : HasFDerivAt (fun y ↦ b + L y) (0 + L) x :=
      (hasFDerivAt_const b x).add (L.hasFDerivAt (x := x))
    rw [zero_add] at hd
    rw [hd.fderiv]
  have hlip : LipschitzOnWith ‖L‖₊ (fun x ↦ b + L x) U :=
    (LipschitzWith.of_dist_le_mul fun x y ↦ by
      simpa only [dist_eq_norm, add_sub_add_left_eq_sub, ← map_sub, coe_nnNorm] using
        L.le_opNorm (x - y)).lipschitzOnWith
  rw [hfun, ← hderiv]
  exact memVectorW12_of_lipschitzOnWith hbdd hlip

/-- **Affine map base case**: on any bounded open set `U`, `x ↦ b + A x` belongs to `W^{1,2}(U, ℝⁿ)`
and attains `∫_U ‖A - R‖^2 = ∫_U (distSpecialOrthogonal A)^2` for some `R ∈ SO(n)`. -/
theorem exists_mem_specialOrthogonalGroup_setIntegral_affine_eq
    {U : Opens (EuclideanSpace ℝ (Fin n))}
    (hbdd : IsBounded (U : Set (EuclideanSpace ℝ (Fin n))))
    (A : Matrix (Fin n) (Fin n) ℝ) (b : EuclideanSpace ℝ (Fin n)) :
    MemVectorW12 U (fun x ↦ b + Matrix.toEuclideanLin A x)
        (fun _ ↦ (Matrix.toEuclideanLin A).toContinuousLinearMap) ∧
      ∃ R ∈ Matrix.specialOrthogonalGroup (Fin n) ℝ,
        ∫ _x in (U : Set (EuclideanSpace ℝ (Fin n))), ‖A - R‖ ^ 2 =
          ∫ _x in (U : Set (EuclideanSpace ℝ (Fin n))), (A.distSpecialOrthogonal) ^ 2 := by
  obtain ⟨R, hR, hAR⟩ := Matrix.exists_mem_specialOrthogonalGroup_norm_sub_eq A
  exact ⟨memVectorW12_affine hbdd A b, R, hR, by rw [hAR]⟩

end SobolevAndRigidity

/-! ### 3. Base Case $n = 1$, Splitting Isometry, and Disconnectedness Sharpness ($n = 2$) -/

/-- **Base case $n = 1$**: every bounded open set `U : Opens (EuclideanSpace ℝ (Fin 1))`
unconditionally satisfies `HasGeometricRigidityBound U 1` (since `SO(1) = {1}`). -/
theorem hasGeometricRigidityBound_fin_one (U : Opens (EuclideanSpace ℝ (Fin 1)))
    (hbdd : IsBounded (U : Set (EuclideanSpace ℝ (Fin 1)))) :
    HasGeometricRigidityBound U 1 := by
  refine ⟨hbdd, zero_le_one, fun v Dv _ ↦ ⟨1, Submonoid.one_mem _, ?_⟩⟩
  simp only [one_pow, one_mul, Matrix.distSpecialOrthogonal_fin_one, le_rfl]

/-- Canonical linear isometry splitting `EuclideanSpace ℝ (Fin n)` (`1 ≤ n`) into its `0`-th
coordinate and the remaining `n - 1` coordinates `WithLp 2 (ℝ × EuclideanSpace ℝ (Fin (n - 1)))`. -/
noncomputable def euclideanSplitLinearIsometryEquiv {n : ℕ} (hn : 1 ≤ n) :
    EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] WithLp 2 (ℝ × EuclideanSpace ℝ (Fin (n - 1))) where
  toFun x :=
    WithLp.toLp 2 (x ⟨0, by omega⟩, WithLp.toLp 2 fun i : Fin (n - 1) ↦ x ⟨i.val + 1, by omega⟩)
  map_add' x y :=
    WithLp.ofLp_injective 2 <| Prod.ext (by simp)
      (WithLp.ofLp_injective 2 <| funext fun i ↦ by simp)
  map_smul' c x :=
    WithLp.ofLp_injective 2 <| Prod.ext (by simp)
      (WithLp.ofLp_injective 2 <| funext fun i ↦ by simp)
  invFun z :=
    WithLp.toLp 2 fun j : Fin n ↦
      if hj : j.val = 0 then z.fst else z.snd ⟨j.val - 1, by omega⟩
  left_inv x := by
    ext j
    change (if hj : j.val = 0 then x.ofLp ⟨0, _⟩ else x.ofLp ⟨j.val - 1 + 1, _⟩) = x.ofLp j
    split_ifs with hj
    · exact congrArg (fun k ↦ x.ofLp k) (Fin.ext hj.symm)
    · exact congrArg (fun k ↦ x.ofLp k) (Fin.ext (Nat.sub_add_cancel (Nat.pos_of_ne_zero hj)))
  right_inv z := WithLp.ofLp_injective 2 <| Prod.ext (by simp) (by ext i; simp)
  norm_map' x := by
    refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
    rw [WithLp.prod_norm_sq_eq_of_L2, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    rw [Fin.sum_univ_succ]; rfl

/-- Canonical surjective affine isometry `EuclideanSpace ℝ (Fin n) ≃ᵃⁱ[ℝ]
WithLp 2 (ℝ × EuclideanSpace ℝ (Fin (n - 1)))` for `1 ≤ n`. -/
noncomputable def euclideanSplitAffineIsometryEquiv {n : ℕ} (hn : 1 ≤ n) :
    EuclideanSpace ℝ (Fin n) ≃ᵃⁱ[ℝ] WithLp 2 (ℝ × EuclideanSpace ℝ (Fin (n - 1))) :=
  (euclideanSplitLinearIsometryEquiv hn).toAffineIsometryEquiv

private theorem isLipschitzDomain_union_of_disjoint_closure {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {A B : Set F} (hA : A.IsLipschitzDomain E) (hB : B.IsLipschitzDomain E)
    (hdisj : Disjoint (closure A) (closure B)) :
    (A ∪ B).IsLipschitzDomain E := by
  have hopenA : IsOpen A := hA.isOpen
  have hopenB : IsOpen B := hB.isOpen
  rw [Set.isLipschitzDomain_iff_forall_exists_isLipschitzDomainAtWith] at hA hB ⊢
  have haux : ∀ {S T : Set F},
      (∀ x ∈ frontier S, ∃ L, S.IsLipschitzDomainAtWith (E := E) L x) →
        Disjoint (closure S) (closure T) →
          ∀ x ∈ frontier S, ∃ L, (S ∪ T).IsLipschitzDomainAtWith (E := E) L x := by
    intro S T hS hST x hx
    obtain ⟨L, hSL⟩ := hS x hx
    obtain ⟨e, φ, a, b, hex, hchart⟩ := (Set.isLipschitzDomainAtWith_iff ..).mp hSL
    have h0_mem : (0 : WithLp 2 (ℝ × E)) ∈ e.symm ⁻¹' (closure T)ᶜ := by
      simpa [e.symm_apply_eq.mpr hex.symm] using
        Set.disjoint_left.mp hST (frontier_subset_closure hx)
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp
      (isClosed_closure.isOpen_compl.preimage e.symm.continuous) 0 h0_mem
    refine ⟨L, (Set.isLipschitzDomainAtWith_iff ..).mpr ⟨e, φ, min a (ε / 2), min b (ε / 2), hex,
      (Set.isLipschitzChartWith_iff ..).mpr
        ⟨lt_min hchart.toIsLipschitzChart.height_pos (half_pos hε),
          lt_min hchart.toIsLipschitzChart.radius_pos (half_pos hε),
          hchart.apply_zero, hchart.lipschitzWith, fun z hz ↦ ?_⟩⟩⟩
    have hz_big : z ∈ TauCeti.normalCylinder a b :=
      TauCeti.normalCylinder_mono (min_le_left _ _) (min_le_left _ _) hz
    have hz_ball : z ∈ Metric.ball (0 : WithLp 2 (ℝ × E)) ε := by
      rw [mem_ball_zero_iff]
      rw [TauCeti.mem_normalCylinder] at hz
      have hzfst : |z.fst| < ε / 2 := abs_lt.mpr
        ⟨lt_of_le_of_lt (neg_le_neg (min_le_right _ _)) hz.1, hz.2.1.trans_le (min_le_right _ _)⟩
      have hzsnd : ‖z.snd‖ < ε / 2 := hz.2.2.trans_le (min_le_right _ _)
      refine (sq_lt_sq₀ (norm_nonneg z) hε.le).mp ?_
      rw [WithLp.prod_norm_sq_eq_of_L2, Real.norm_eq_abs]
      have h1 : |z.fst| ^ 2 < (ε / 2) ^ 2 :=
        sq_lt_sq.mpr (by rwa [abs_abs, abs_of_pos (half_pos hε)])
      have h2 : ‖z.snd‖ ^ 2 < (ε / 2) ^ 2 :=
        sq_lt_sq.mpr (by rwa [abs_of_nonneg (norm_nonneg _), abs_of_pos (half_pos hε)])
      nlinarith
    have hz_not_T : e.symm z ∉ T := fun hzT ↦ hball hz_ball (subset_closure hzT)
    simpa [hz_not_T] using hchart.symm_mem_iff hz_big
  intro x hx
  rw [(hopenA.union hopenB).frontier_eq, closure_union] at hx
  rcases hx.1 with hxA | hxB
  · exact haux hA hdisj x (hopenA.frontier_eq ▸ ⟨hxA, fun h ↦ hx.2 (Or.inl h)⟩)
  · simpa only [union_comm B A] using
      haux hB hdisj.symm x (hopenB.frontier_eq ▸ ⟨hxB, fun h ↦ hx.2 (Or.inr h)⟩)

/-- Disconnected planar domain `B(0, 1) ∪ B((4, 0), 1) ⊆ EuclideanSpace ℝ (Fin 2)` witnessing the
necessity of connectedness in Friesecke–James–Müller's geometric rigidity theorem. -/
noncomputable def twoBallOpens : Opens (EuclideanSpace ℝ (Fin 2)) :=
  ⟨Metric.ball 0 1 ∪ Metric.ball (EuclideanSpace.single 0 4) 1,
    Metric.isOpen_ball.union Metric.isOpen_ball⟩

/-- Definitional unfolding of `GeometricRigidity.twoBallOpens`. -/
theorem twoBallOpens_def :
    (twoBallOpens : Set (EuclideanSpace ℝ (Fin 2))) =
      Metric.ball 0 1 ∪ Metric.ball (EuclideanSpace.single 0 4) 1 := by
  rfl

/-- `twoBallOpens` is nonempty. -/
theorem nonempty_twoBallOpens :
    (twoBallOpens : Set (EuclideanSpace ℝ (Fin 2))).Nonempty :=
  ⟨0, Or.inl (mem_ball_self zero_lt_one)⟩

/-- `twoBallOpens` is bounded. -/
theorem isBounded_twoBallOpens :
    IsBounded (twoBallOpens : Set (EuclideanSpace ℝ (Fin 2))) :=
  Metric.isBounded_ball.union Metric.isBounded_ball

private theorem disjoint_closedBall_twoBallOpens :
    Disjoint (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1)
      (Metric.closedBall (EuclideanSpace.single 0 4) 1) := by
  let c : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 4
  refine Set.disjoint_left.mpr fun x hx1 hx2 ↦ ?_
  have hc1 : ‖x‖ ≤ 1 := mem_closedBall_zero_iff.mp hx1
  have hc2 : ‖x - c‖ ≤ 1 := by simpa only [mem_closedBall, dist_eq_norm] using hx2
  have hx0_le : |x 0| ≤ ‖x‖ := by simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le x 0
  have hxc0_le : |(x - c) 0| ≤ ‖x - c‖ := by
    simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le (x - c) 0
  have hc0 : c 0 = 4 := by simp [c, EuclideanSpace.single]
  have h1 := le_abs_self (x 0)
  have h2 := neg_abs_le ((x - c) 0)
  simp only [PiLp.sub_apply, hc0] at h2 hxc0_le
  linarith

/-- `twoBallOpens` is a Lipschitz domain in `EuclideanSpace ℝ (Fin 2)` modeled on
`ℝ × EuclideanSpace ℝ (Fin 1)`. -/
theorem isLipschitzDomain_twoBallOpens :
    (twoBallOpens : Set (EuclideanSpace ℝ (Fin 2))).IsLipschitzDomain
      (EuclideanSpace ℝ (Fin 1)) := by
  let e := euclideanSplitAffineIsometryEquiv (n := 2) (by omega)
  have hB1 := (convex_ball (0 : EuclideanSpace ℝ (Fin 2)) 1)
    |>.isLipschitzDomain_of_affineIsometryEquiv Metric.isOpen_ball e
  have hB2 := (convex_ball (EuclideanSpace.single 0 4 : EuclideanSpace ℝ (Fin 2)) 1)
    |>.isLipschitzDomain_of_affineIsometryEquiv Metric.isOpen_ball e
  exact isLipschitzDomain_union_of_disjoint_closure hB1 hB2
    (disjoint_closedBall_twoBallOpens.mono closure_ball_subset_closedBall
      closure_ball_subset_closedBall)

/-- `twoBallOpens` is disconnected (`¬ IsConnected (twoBallOpens : Set _)`). -/
theorem not_isConnected_twoBallOpens :
    ¬ IsConnected (twoBallOpens : Set (EuclideanSpace ℝ (Fin 2))) := by
  intro hconn
  let B₁ : Set (EuclideanSpace ℝ (Fin 2)) := Metric.ball 0 1
  let B₂ : Set (EuclideanSpace ℝ (Fin 2)) := Metric.ball (EuclideanSpace.single 0 4) 1
  have hdisj : Disjoint B₁ B₂ :=
    disjoint_closedBall_twoBallOpens.mono ball_subset_closedBall ball_subset_closedBall
  obtain ⟨_, -, hx1, hx2⟩ := hconn.isPreconnected B₁ B₂ Metric.isOpen_ball Metric.isOpen_ball le_rfl
    ⟨0, Or.inl (mem_ball_self zero_lt_one), mem_ball_self zero_lt_one⟩
    ⟨EuclideanSpace.single 0 4, Or.inr (mem_ball_self zero_lt_one), mem_ball_self zero_lt_one⟩
  exact Set.disjoint_left.mp hdisj hx1 hx2

/-- **Sharpness counterexample (`IsConnected U` necessity)**: although `twoBallOpens` is nonempty,
bounded, and a planar Lipschitz domain, there exists **no** constant `C : ℝ` satisfying
`HasGeometricRigidityBound twoBallOpens C`. -/
theorem not_exists_hasGeometricRigidityBound_twoBallOpens :
    ¬ ∃ C : ℝ, HasGeometricRigidityBound twoBallOpens C := by
  rintro ⟨C, hC⟩
  let B₁ : Set (EuclideanSpace ℝ (Fin 2)) := Metric.ball 0 1
  let B₂ : Set (EuclideanSpace ℝ (Fin 2)) := Metric.ball (EuclideanSpace.single 0 4) 1
  let c : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 4
  have hc_norm : ‖c‖ = 4 := by
    refine (sq_eq_sq₀ (norm_nonneg _) (by positivity)).mp ?_
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp [c, EuclideanSpace.single]
  have hB1_coord : ∀ x ∈ B₁, x 0 < 1 := fun x hx ↦ by
    rw [mem_ball_zero_iff] at hx
    have hle : |x 0| ≤ ‖x‖ := by simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le x 0
    linarith [le_abs_self (x 0)]
  have hB2_coord : ∀ x ∈ B₂, 3 < x 0 ∧ ‖x‖ < 5 := fun x hx ↦ by
    rw [mem_ball, dist_eq_norm] at hx
    have hle : |(x - c) 0| ≤ ‖x - c‖ := by
      simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le (x - c) 0
    have hc0 : c 0 = 4 := by simp [c, EuclideanSpace.single]
    have h2 := neg_abs_le ((x - c) 0)
    simp only [PiLp.sub_apply, hc0] at h2 hle
    exact ⟨by linarith, by linarith [norm_le_insert' x c]⟩
  let v : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
    fun x ↦ if x 0 < 2 then x else -x
  have hv_pos : ∀ {x : EuclideanSpace ℝ (Fin 2)}, x 0 < 2 → v x = x := fun hx ↦ by
    dsimp only [v]
    split_ifs with h
    · rfl
    · exact absurd hx h
  have hv_neg : ∀ {x : EuclideanSpace ℝ (Fin 2)}, ¬ x 0 < 2 → v x = -x := fun hx ↦ by
    dsimp only [v]
    split_ifs with h
    · exact absurd h hx
    · rfl
  have hlip : LipschitzOnWith 3 v (twoBallOpens : Set (EuclideanSpace ℝ (Fin 2))) := by
    refine LipschitzOnWith.of_dist_le_mul fun x hx y hy ↦ ?_
    simp only [NNReal.coe_ofNat]
    rcases hx with hx1 | hx2 <;> rcases hy with hy1 | hy2
    · rw [hv_pos (by linarith [hB1_coord x hx1]), hv_pos (by linarith [hB1_coord y hy1])]
      linarith [dist_nonneg (x := x) (y := y)]
    · have ⟨hy0, hy_norm⟩ := hB2_coord y hy2
      rw [hv_pos (by linarith [hB1_coord x hx1]), hv_neg (by linarith), dist_eq_norm,
        dist_eq_norm, sub_neg_eq_add]
      have hx_norm : ‖x‖ < 1 := mem_ball_zero_iff.mp hx1
      have hle : |(y - x) 0| ≤ ‖y - x‖ := by
        simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le (y - x) 0
      rw [norm_sub_rev]
      have : 2 < (y - x) 0 := by simp only [PiLp.sub_apply]; linarith [hB1_coord x hx1]
      linarith [le_abs_self ((y - x) 0), norm_add_le x y]
    · have ⟨hx0, hx_norm⟩ := hB2_coord x hx2
      rw [hv_neg (by linarith), hv_pos (by linarith [hB1_coord y hy1]), dist_eq_norm,
        dist_eq_norm]
      have hy_norm : ‖y‖ < 1 := mem_ball_zero_iff.mp hy1
      have hle : |(x - y) 0| ≤ ‖x - y‖ := by
        simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le (x - y) 0
      have : 2 < (x - y) 0 := by simp only [PiLp.sub_apply]; linarith [hB1_coord y hy1]
      have hsub : ‖-x - y‖ ≤ ‖x‖ + ‖y‖ := by
        rw [show -x - y = -(x + y) by abel, norm_neg]; exact norm_add_le x y
      linarith [le_abs_self ((x - y) 0)]
    · rw [hv_neg (by linarith [(hB2_coord x hx2).1]), hv_neg (by linarith [(hB2_coord y hy2).1]),
        dist_neg_neg]
      linarith [dist_nonneg (x := x) (y := y)]
  have hvW12 : MemVectorW12 twoBallOpens v (fderiv ℝ v) :=
    memVectorW12_of_lipschitzOnWith isBounded_twoBallOpens hlip
  have hfderiv_B1 : ∀ x ∈ B₁, fderivMatrix (fderiv ℝ v x) = 1 := fun x hx ↦ by
    have hopen_lt : IsOpen {z : EuclideanSpace ℝ (Fin 2) | z 0 < 2} :=
      isOpen_lt (PiLp.continuous_apply 2 _ 0) continuous_const
    have hx_mem : x ∈ {z : EuclideanSpace ℝ (Fin 2) | z 0 < 2} :=
      show x 0 < 2 by linarith [hB1_coord x hx]
    have hev : v =ᶠ[𝓝 x] id := by
      filter_upwards [hopen_lt.mem_nhds hx_mem] with z hz; exact hv_pos hz
    rw [hev.fderiv_eq, fderiv_id, fderivMatrix_id]
  have hfderiv_B2 : ∀ x ∈ B₂, fderivMatrix (fderiv ℝ v x) = -1 := fun x hx ↦ by
    have hopen_gt : IsOpen {z : EuclideanSpace ℝ (Fin 2) | 2 < z 0} :=
      isOpen_lt continuous_const (PiLp.continuous_apply 2 _ 0)
    have hx_mem : x ∈ {z : EuclideanSpace ℝ (Fin 2) | 2 < z 0} :=
      show 2 < x 0 by linarith [(hB2_coord x hx).1]
    have hev : v =ᶠ[𝓝 x] fun z ↦ -z := by
      filter_upwards [hopen_gt.mem_nhds hx_mem] with z hz; exact hv_neg (not_lt.mpr hz.le)
    have hneg_fderiv : fderiv ℝ (fun z : EuclideanSpace ℝ (Fin 2) ↦ -z) x =
        -ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2)) := (hasFDerivAt_id x).neg.fderiv
    rw [hev.fderiv_eq, hneg_fderiv, fderivMatrix_neg, fderivMatrix_id]
  have hneg_one_SO2 :
      (-1 : Matrix (Fin 2) (Fin 2) ℝ) ∈ Matrix.specialOrthogonalGroup (Fin 2) ℝ := by
    rw [Matrix.mem_specialOrthogonalGroup_iff]
    refine ⟨?_, by rw [Matrix.det_neg, Fintype.card_fin]; norm_num⟩
    simpa only [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using
      (Matrix.mem_unitaryGroup_iff (A := (-1 : Matrix (Fin 2) (Fin 2) ℝ))).mpr (by simp)
  obtain ⟨R, -, hbound⟩ := hC.exists_integral_le hvW12
  have hrhs : ∫ x in (twoBallOpens : Set (EuclideanSpace ℝ (Fin 2))),
      (Matrix.distSpecialOrthogonal (fderivMatrix (fderiv ℝ v x))) ^ 2 = 0 := by
    refine setIntegral_eq_zero_of_forall_eq_zero fun x hx ↦ ?_
    rcases hx with hx1 | hx2
    · rw [hfderiv_B1 x hx1, Matrix.distSpecialOrthogonal_one, zero_pow two_ne_zero]
    · rw [hfderiv_B2 x hx2, Matrix.distSpecialOrthogonal_of_mem hneg_one_SO2, zero_pow two_ne_zero]
  rw [hrhs, mul_zero] at hbound
  have hdisj : Disjoint B₁ B₂ :=
    disjoint_closedBall_twoBallOpens.mono ball_subset_closedBall ball_subset_closedBall
  have hint := hvW12.integrableOn_norm_sub_sq isBounded_twoBallOpens R
  have hsplit := setIntegral_union hdisj Metric.isOpen_ball.measurableSet
    (hint.mono_set subset_union_left) (hint.mono_set subset_union_right)
  have hint1 : ∫ x in B₁, ‖fderivMatrix (fderiv ℝ v x) - R‖ ^ 2 =
      volume.real B₁ * ‖(1 : Matrix (Fin 2) (Fin 2) ℝ) - R‖ ^ 2 := by
    rw [setIntegral_congr_fun Metric.isOpen_ball.measurableSet (fun x hx ↦ by rw [hfderiv_B1 x hx]),
      setIntegral_const, smul_eq_mul]
  have hint2 : ∫ x in B₂, ‖fderivMatrix (fderiv ℝ v x) - R‖ ^ 2 =
      volume.real B₂ * ‖(-1 : Matrix (Fin 2) (Fin 2) ℝ) - R‖ ^ 2 := by
    rw [setIntegral_congr_fun Metric.isOpen_ball.measurableSet (fun x hx ↦ by rw [hfderiv_B2 x hx]),
      setIntegral_const, smul_eq_mul]
  have hvol_eq : volume.real B₂ = volume.real B₁ := by
    simp only [B₁, B₂, Measure.real, Measure.addHaar_ball_center]
  have hvol_pos : 0 < volume.real B₁ :=
    ENNReal.toReal_pos (Metric.measure_ball_pos volume 0 zero_lt_one).ne'
      Metric.isBounded_ball.measure_lt_top.ne
  have h00_1 : (1 - R 0 0) ^ 2 ≤ ‖(1 : Matrix (Fin 2) (Fin 2) ℝ) - R‖ ^ 2 := by
    simpa only [Matrix.sub_apply, Matrix.one_apply_eq, Real.norm_eq_abs, sq_abs] using
      pow_le_pow_left₀ (abs_nonneg _)
        (Matrix.norm_apply_le_frobenius_norm ((1 : Matrix (Fin 2) (Fin 2) ℝ) - R) 0 0) 2
  have h00_2 : (-1 - R 0 0) ^ 2 ≤ ‖(-1 : Matrix (Fin 2) (Fin 2) ℝ) - R‖ ^ 2 := by
    simpa only [Matrix.sub_apply, Matrix.neg_apply, Matrix.one_apply_eq, Real.norm_eq_abs,
      sq_abs] using pow_le_pow_left₀ (abs_nonneg _)
        (Matrix.norm_apply_le_frobenius_norm ((-1 : Matrix (Fin 2) (Fin 2) ℝ) - R) 0 0) 2
  have hmat_ge : 2 ≤ ‖(1 : Matrix (Fin 2) (Fin 2) ℝ) - R‖ ^ 2 +
      ‖(-1 : Matrix (Fin 2) (Fin 2) ℝ) - R‖ ^ 2 := by nlinarith [sq_nonneg (R 0 0)]
  change ∫ x in B₁ ∪ B₂, ‖fderivMatrix (fderiv ℝ v x) - R‖ ^ 2 ≤ 0 at hbound
  rw [hsplit, hint1, hint2, hvol_eq, ← mul_add] at hbound
  nlinarith

/-! ### 4. Dilation and Translation Invariance of `HasGeometricRigidityBound` -/

private theorem continuous_frobenius_enorm {n : ℕ} :
    Continuous (eNorm : Matrix (Fin n) (Fin n) ℝ → ℝ≥0∞) := by
  have hnorm : (fun M : Matrix (Fin n) (Fin n) ℝ ↦ ‖M‖) =
      fun M ↦ √(∑ i : Fin n, ∑ j : Fin n, M i j ^ 2) := by
    funext M
    rw [← Real.sqrt_sq (norm_nonneg M), frobenius_norm_sq_eq_sum_sq_aux]
  have hc : Continuous (fun M : Matrix (Fin n) (Fin n) ℝ ↦ ‖M‖) := by
    rw [hnorm]
    exact Real.continuous_sqrt.comp (by fun_prop)
  have he : (eNorm : Matrix (Fin n) (Fin n) ℝ → ℝ≥0∞) =
      fun M ↦ ENNReal.ofReal ‖M‖ := funext fun M ↦ (ofReal_norm M).symm
  rw [he]
  exact ENNReal.continuous_ofReal.comp hc

private noncomputable local instance instContinuousENormFrobeniusMatrix {n : ℕ} :
    ContinuousENorm (Matrix (Fin n) (Fin n) ℝ) where
  continuous_eNorm := continuous_frobenius_enorm

private noncomputable def smulPosCLE {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {α : ℝ} (hα : 0 < α) : E ≃L[ℝ] E where
  toFun x := α • x
  map_add' x y := smul_add α x y
  map_smul' c x := smul_comm α c x
  invFun y := α⁻¹ • y
  left_inv x := inv_smul_smul₀ hα.ne' x
  right_inv y := smul_inv_smul₀ hα.ne' y
  continuous_toFun := continuous_const_smul α
  continuous_invFun := continuous_const_smul α⁻¹

private theorem measurePreserving_smulPosCLE {n : ℕ} {α : ℝ} (hα : 0 < α) :
    MeasurePreserving (smulPosCLE (E := EuclideanSpace ℝ (Fin n)) hα) volume
      (ENNReal.ofReal ((α ^ Module.finrank ℝ (EuclideanSpace ℝ (Fin n)))⁻¹) • volume) := by
  have hr : 0 < (α ^ Module.finrank ℝ (EuclideanSpace ℝ (Fin n)))⁻¹ :=
    inv_pos.mpr (pow_pos hα _)
  refine ⟨(smulPosCLE hα).continuous.measurable, ?_⟩
  change Measure.map (α • ·) volume = _
  rw [Measure.map_addHaar_smul volume hα.ne', abs_of_pos hr]

private theorem measurePreserving_smulPosCLE_restrict {n : ℕ} {α : ℝ} (hα : 0 < α)
    (U : Opens (EuclideanSpace ℝ (Fin n))) :
    MeasurePreserving (smulPosCLE (E := EuclideanSpace ℝ (Fin n)) hα) (volume.restrict U)
      (ENNReal.ofReal ((α ^ Module.finrank ℝ (EuclideanSpace ℝ (Fin n)))⁻¹) •
        volume.restrict (Opens.smulPos hα U)) := by
  have hmp := measurePreserving_smulPosCLE (n := n) hα
  have hpre : (smulPosCLE (E := EuclideanSpace ℝ (Fin n)) hα) ⁻¹'
       (Opens.smulPos hα U : Set (EuclideanSpace ℝ (Fin n))) =
      (U : Set (EuclideanSpace ℝ (Fin n))) := by
    ext x
    change α • x ∈ Opens.smulPos hα U ↔ x ∈ U
    rw [Opens.mem_smulPos hα, inv_smul_smul₀ hα.ne']
  have hres := hmp.restrict_preimage (Opens.smulPos hα U).isOpen.measurableSet
  rwa [hpre, Measure.restrict_smul] at hres

/-- Pulling back a vector-valued $W^{1,2}$ map `(w, Dw)` on `Opens.smulPos hα U` via
`v(x) = α⁻¹ • w(α • x)` and `Dv(x) = Dw(α • x)` yields a $W^{1,2}$ map on `U`. -/
theorem MemVectorW12.smulPos_pullback {n : ℕ} {U : Opens (EuclideanSpace ℝ (Fin n))}
    {α : ℝ} (hα : 0 < α)
    {w : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {Dw : EuclideanSpace ℝ (Fin n) →
      (EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n))}
    (hw : MemVectorW12 (Opens.smulPos hα U) w Dw) :
    MemVectorW12 U (fun x ↦ α⁻¹ • w (α • x)) (fun x ↦ Dw (α • x)) := by
  set r : ℝ := (α ^ Module.finrank ℝ (EuclideanSpace ℝ (Fin n)))⁻¹
  have hr : 0 < r := inv_pos.mpr (pow_pos hα _)
  set a : ℝ≥0∞ := ENNReal.ofReal r
  have ha0 : a ≠ 0 := ENNReal.ofReal_pos.mpr hr |>.ne'
  have hatop : a ≠ ⊤ := ENNReal.ofReal_ne_top
  have : (a • (volume : Measure (EuclideanSpace ℝ (Fin n)))).IsAddHaarMeasure :=
    Measure.IsAddHaarMeasure.smul _ ha0 hatop
  have hwa : TauCeti.HasWeakFDerivOn (a • volume) (Opens.smulPos hα U) w Dw := by
    refine TauCeti.hasWeakFDerivOn_iff.mpr fun z ↦ ?_
    obtain ⟨hcs, hwi, hDi, hint⟩ :=
      TauCeti.hasWeakLineDerivOn_iff_testFunction.mp
        (TauCeti.hasWeakFDerivOn_iff.mp hw.hasWeakFDerivOn z)
    have hsmul {g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
        (hg : LocallyIntegrableOn g (Opens.smulPos hα U) volume) :
        LocallyIntegrableOn g (Opens.smulPos hα U) (a • volume) := fun x hx ↦ by
      obtain ⟨t, ht, hti⟩ := hg x hx
      exact ⟨t, ht, by
        simpa only [IntegrableOn, Measure.restrict_smul] using hti.smul_measure hatop⟩
    refine TauCeti.hasWeakLineDerivOn_iff_testFunction.mpr ⟨hcs, hsmul hwi, hsmul hDi, fun φ ↦ ?_⟩
    rw [integral_smul_measure, integral_smul_measure, hint φ, smul_neg]
  have hmaps : MapsTo (smulPosCLE (E := EuclideanSpace ℝ (Fin n)) hα) U (Opens.smulPos hα U) :=
    fun x hx ↦ (Opens.mem_smulPos hα).mpr (by
      change α⁻¹ • (α • x) ∈ U
      rwa [inv_smul_smul₀ hα.ne'])
  have hcomp := hwa.comp_continuousLinearEquiv (smulPosCLE hα)
    (measurePreserving_smulPosCLE hα) hmaps
  have hweak : TauCeti.HasWeakFDerivOn volume U (fun x ↦ α⁻¹ • w (α • x))
      (fun x ↦ Dw (α • x)) := by
    have h1 := hcomp.const_smul α⁻¹
    have hv_eq : (α⁻¹ • (w ∘ smulPosCLE hα)) = fun x ↦ α⁻¹ • w (α • x) := rfl
    have hD_eq : (α⁻¹ • fun x ↦ (Dw (smulPosCLE hα x)).comp
        (smulPosCLE (E := EuclideanSpace ℝ (Fin n)) hα :
          EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n))) =
        fun x ↦ Dw (α • x) := by
      funext x
      apply ContinuousLinearMap.ext
      intro z
      change α⁻¹ • Dw (α • x) (α • z) = Dw (α • x) z
      rw [map_smul, inv_smul_smul₀ hα.ne']
    rwa [hv_eq, hD_eq] at h1
  have hmp_res := measurePreserving_smulPosCLE_restrict hα U
  have hmem_v : MemLp (fun x ↦ α⁻¹ • w (α • x)) 2 (volume.restrict U) :=
    ((hw.memLp_value.smul_measure hatop).comp_measurePreserving hmp_res).const_smul α⁻¹
  have hmem_D : MemLp (fun x ↦ fderivMatrix (Dw (α • x))) 2 (volume.restrict U) :=
    (hw.memLp_fderivMatrix.smul_measure hatop).comp_measurePreserving hmp_res
  exact ⟨hweak, hmem_v, hmem_D⟩

/-- **Dilation invariance of the geometric rigidity constant**: if `HasGeometricRigidityBound U C`
holds and `0 < α`, then `HasGeometricRigidityBound (Opens.smulPos hα U) C` holds with the exact
same constant `C`. -/
theorem HasGeometricRigidityBound.smulPos {n : ℕ} {U : Opens (EuclideanSpace ℝ (Fin n))}
    {C α : ℝ} (hU : HasGeometricRigidityBound U C) (hα : 0 < α) :
    HasGeometricRigidityBound (Opens.smulPos hα U) C := by
  have hbdd_smul : IsBounded (Opens.smulPos hα U : Set (EuclideanSpace ℝ (Fin n))) := by
    obtain ⟨B, hB⟩ := isBounded_iff_forall_norm_le.mp hU.isBounded
    refine isBounded_iff_forall_norm_le.mpr ⟨α * B, fun y hy ↦ ?_⟩
    rcases mem_smul_set.mp hy with ⟨x, hx, rfl⟩
    rw [norm_smul, Real.norm_of_nonneg hα.le]
    exact mul_le_mul_of_nonneg_left (hB x hx) hα.le
  refine ⟨hbdd_smul, hU.nonneg, fun w Dw hw ↦ ?_⟩
  obtain ⟨R, hR, hbound⟩ := hU.exists_integral_le (hw.smulPos_pullback hα)
  refine ⟨R, hR, ?_⟩
  set r : ℝ := (α ^ Module.finrank ℝ (EuclideanSpace ℝ (Fin n)))⁻¹
  have hr : 0 < r := inv_pos.mpr (pow_pos hα _)
  have he_emb : MeasurableEmbedding (smulPosCLE (E := EuclideanSpace ℝ (Fin n)) hα) :=
    (smulPosCLE hα).toHomeomorph.measurableEmbedding
  have hmp_res := measurePreserving_smulPosCLE_restrict hα U
  have hscale : ∀ F : EuclideanSpace ℝ (Fin n) → ℝ,
      ∫ x in (U : Set (EuclideanSpace ℝ (Fin n))), F (α • x) =
        r * ∫ y in (Opens.smulPos hα U : Set (EuclideanSpace ℝ (Fin n))), F y := fun F ↦ by
    calc ∫ x in (U : Set (EuclideanSpace ℝ (Fin n))), F (α • x)
        = ∫ y, F y ∂(Measure.map (smulPosCLE hα) (volume.restrict U)) :=
          (he_emb.integral_map F).symm
      _ = ∫ y, F y ∂(ENNReal.ofReal r • volume.restrict (Opens.smulPos hα U)) := by
          rw [hmp_res.map_eq]
      _ = r * ∫ y in (Opens.smulPos hα U : Set (EuclideanSpace ℝ (Fin n))), F y := by
          rw [integral_smul_measure, ENNReal.toReal_ofReal hr.le, smul_eq_mul]
  rw [hscale (fun y ↦ ‖fderivMatrix (Dw y) - R‖ ^ 2),
    hscale (fun y ↦ (Matrix.distSpecialOrthogonal (fderivMatrix (Dw y))) ^ 2)] at hbound
  nlinarith

/-- Equivalence form of positive dilation invariance: `Opens.smulPos hα U` satisfies
`HasGeometricRigidityBound · C` if and only if `U` does. -/
@[simp]
theorem hasGeometricRigidityBound_smulPos_iff {n : ℕ} {U : Opens (EuclideanSpace ℝ (Fin n))}
    {C α : ℝ} (hα : 0 < α) :
    HasGeometricRigidityBound (Opens.smulPos hα U) C ↔ HasGeometricRigidityBound U C :=
  ⟨fun h ↦ by simpa only [Opens.smulPos_inv_cancel] using h.smulPos (inv_pos.mpr hα),
    fun h ↦ h.smulPos hα⟩

private theorem measurePreserving_add_right_restrict {n : ℕ} (a : EuclideanSpace ℝ (Fin n))
    (U : Opens (EuclideanSpace ℝ (Fin n))) :
    MeasurePreserving (fun x ↦ x + a) (volume.restrict U)
      (volume.restrict (Opens.vadd a U)) := by
  have hmp : MeasurePreserving (fun x : EuclideanSpace ℝ (Fin n) ↦ x + a) volume volume :=
    measurePreserving_add_right volume a
  have hpre : (fun x : EuclideanSpace ℝ (Fin n) ↦ x + a) ⁻¹'
      (Opens.vadd a U : Set (EuclideanSpace ℝ (Fin n))) =
      (U : Set (EuclideanSpace ℝ (Fin n))) := by
    ext x
    change x + a ∈ Opens.vadd a U ↔ x ∈ U
    rw [Opens.mem_vadd, add_sub_cancel_right]
  have hres := hmp.restrict_preimage (Opens.vadd a U).isOpen.measurableSet
  rwa [hpre] at hres

/-- Pulling back a vector-valued $W^{1,2}$ map `(w, Dw)` on `Opens.vadd a U` via `x ↦ x + a` yields
a $W^{1,2}$ map on `U`. -/
theorem MemVectorW12.vadd_pullback {n : ℕ} {U : Opens (EuclideanSpace ℝ (Fin n))}
    (a : EuclideanSpace ℝ (Fin n))
    {w : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {Dw : EuclideanSpace ℝ (Fin n) →
      (EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n))}
    (hw : MemVectorW12 (Opens.vadd a U) w Dw) :
    MemVectorW12 U (fun x ↦ w (x + a)) (fun x ↦ Dw (x + a)) := by
  have hmaps : MapsTo (· + a) U (Opens.vadd a U) := fun x hx ↦
    (Opens.mem_vadd).mpr (by rw [add_sub_cancel_right]; exact hx)
  have hmp_res := measurePreserving_add_right_restrict a U
  exact ⟨hw.hasWeakFDerivOn.comp_add_right hmaps,
    hw.memLp_value.comp_measurePreserving hmp_res,
    hw.memLp_fderivMatrix.comp_measurePreserving hmp_res⟩

/-- **Translation invariance of the geometric rigidity constant**: if
`HasGeometricRigidityBound U C` holds, then `HasGeometricRigidityBound (Opens.vadd a U) C` holds
with the exact same constant `C`. -/
theorem HasGeometricRigidityBound.vadd {n : ℕ} {U : Opens (EuclideanSpace ℝ (Fin n))} {C : ℝ}
    (hU : HasGeometricRigidityBound U C) (a : EuclideanSpace ℝ (Fin n)) :
    HasGeometricRigidityBound (Opens.vadd a U) C := by
  have hbdd_vadd : IsBounded (Opens.vadd a U : Set (EuclideanSpace ℝ (Fin n))) := by
    have himg : (Opens.vadd a U : Set (EuclideanSpace ℝ (Fin n))) =
        (a + ·) '' (U : Set (EuclideanSpace ℝ (Fin n))) := by
      ext y
      rw [Opens.coe_vadd, mem_vadd_set, mem_image]
      exact ⟨fun ⟨x, hx, hy⟩ ↦ ⟨x, hx, hy⟩, fun ⟨x, hx, hy⟩ ↦ ⟨x, hx, hy⟩⟩
    rw [himg]
    exact (isometry_add_left a).lipschitzWith.isBounded_image hU.isBounded
  refine ⟨hbdd_vadd, hU.nonneg, fun w Dw hw ↦ ?_⟩
  obtain ⟨R, hR, hbound⟩ := hU.exists_integral_le (hw.vadd_pullback a)
  refine ⟨R, hR, ?_⟩
  have he_emb : MeasurableEmbedding (fun x : EuclideanSpace ℝ (Fin n) ↦ x + a) :=
    (Homeomorph.addRight a).measurableEmbedding
  have hmp_res := measurePreserving_add_right_restrict a U
  have htrans : ∀ F : EuclideanSpace ℝ (Fin n) → ℝ,
      ∫ x in (U : Set (EuclideanSpace ℝ (Fin n))), F (x + a) =
        ∫ y in (Opens.vadd a U : Set (EuclideanSpace ℝ (Fin n))), F y := fun F ↦ by
    calc ∫ x in (U : Set (EuclideanSpace ℝ (Fin n))), F (x + a)
        = ∫ y, F y ∂(Measure.map (· + a) (volume.restrict U)) :=
          (he_emb.integral_map F).symm
      _ = ∫ y in (Opens.vadd a U : Set (EuclideanSpace ℝ (Fin n))), F y := by
          rw [hmp_res.map_eq]
  rwa [htrans (fun y ↦ ‖fderivMatrix (Dw y) - R‖ ^ 2),
    htrans (fun y ↦ (Matrix.distSpecialOrthogonal (fderivMatrix (Dw y))) ^ 2)] at hbound

/-- Equivalence form of translation invariance: `Opens.vadd a U` satisfies
`HasGeometricRigidityBound · C` if and only if `U` does. -/
@[simp]
theorem hasGeometricRigidityBound_vadd_iff {n : ℕ} {U : Opens (EuclideanSpace ℝ (Fin n))}
    {C : ℝ} (a : EuclideanSpace ℝ (Fin n)) :
    HasGeometricRigidityBound (Opens.vadd a U) C ↔ HasGeometricRigidityBound U C :=
  ⟨fun h ↦ by simpa only [Opens.neg_vadd_cancel] using h.vadd (-a),
    fun h ↦ h.vadd a⟩

end GeometricRigidity

end
