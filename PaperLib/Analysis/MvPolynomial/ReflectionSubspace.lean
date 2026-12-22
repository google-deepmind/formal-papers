module

public import PaperLib.Analysis.MvPolynomial.SphericalHarmonic
public import Mathlib.Analysis.InnerProductSpace.Projection.Reflection

import Mathlib.Algebra.Order.Antidiag.FinsuppEquiv
import Mathlib.Data.Nat.Choose.Sum
import TauCeti.RingTheory.MvPolynomial.Harmonic.Orthogonal
import TauCeti.RingTheory.MvPolynomial.Rescale

/-!
# Reflection Averaging on Spherical Harmonics and Reflection-Symmetric Subspaces

For a vector `v : EuclideanSpace ℝ σ`, reflection across the hyperplane `(ℝ ∙ v)ᗮ` is the
involutive linear isometry `(ℝ ∙ v)ᗮ.reflection : EuclideanSpace ℝ σ ≃ₗᵢ[ℝ] EuclideanSpace ℝ σ`.
Averaging a function on `Metric.sphere (0 : EuclideanSpace ℝ σ) 1` with its pullback under this
reflection yields the continuous linear operator `reflectionAvgCLM v` on `C(sphere 0 1, ℝ)` and
`reflectionAvgLpCLM v` on `Lp ℝ 2 (uniformSphereMeasure _)`.

We show that `reflectionAvg v` preserves each spherical harmonic degree
`sphericalHarmonicSubmodule σ k`, acts as the orthogonal projection (`Submodule.starProjection`)
onto the reflection-symmetric subspace `sphericalHarmonicReflectionSubmodule σ k v`, conjugates
cleanly under orthogonal transformations (`orthogonal_conj_reflectionAvg`), satisfies the
degree-wise Parseval sum (`sq_norm_Lp_reflectionAvg_eq_tsum_sphericalHarmonic`), and computes
exact dimensions and the sharp contraction ratio `(d - 2 + k) / (d - 2 + 2k) ≤ (d - 1) / d` for
`d = Fintype.card σ ≥ 2` and `k ≥ 1`.

## Main declarations

* `MvPolynomial.sphereReflectionEquiv`: unit-sphere restriction of reflection across `(ℝ ∙ v)ᗮ`.
* `MvPolynomial.reflectionAvg`, `MvPolynomial.reflectionAvgCLM`,
  `MvPolynomial.reflectionAvgLpCLM`: hyperplane reflection-averaging operators on
  `C(sphere 0 1, ℝ)` and `Lp ℝ 2 (uniformSphereMeasure _)`.
* `MvPolynomial.reflectionAvg_mem_sphericalHarmonicSubmodule`,
  `MvPolynomial.reflectionAvgLp_mem_sphericalHarmonicLpSubmodule`: invariance of pure-degree
  spherical harmonic subspaces.
* `MvPolynomial.reflectionAvgHarmonicCLM`: restriction of `reflectionAvgLpCLM v` to
  `sphericalHarmonicLpSubmodule σ k`, together with symmetry (`reflectionAvg_isSymmetric`) and
  idempotence (`reflectionAvg_comp_self`).
* `MvPolynomial.sphericalHarmonicReflectionSubmodule`,
  `MvPolynomial.reflectionAvg_eq_starProjection`:
  identification of `reflectionAvgHarmonicCLM` with `Submodule.starProjection` onto the
  reflection-symmetric subspace.
* `MvPolynomial.orthogonal_conj_reflectionAvg`, `MvPolynomial.orthogonal_conj_starProjection`,
  `MvPolynomial.sq_norm_reflectionAvg_eq_sum_orthonormalBasis`: orthogonal conjugation and
  orthonormal-basis Parseval expansion.
* `MvPolynomial.sq_norm_Lp_reflectionAvg_eq_tsum_sphericalHarmonic`: Parseval orthogonal sum across
  all spherical harmonic degrees `k : ℕ`.
* `MvPolynomial.finrank_sphericalHarmonicSubmodule_eq`,
  `MvPolynomial.finrank_sphericalHarmonicReflectionSubmodule`,
  `MvPolynomial.finrank_sphericalHarmonicReflectionSubmodule_div_eq`,
  `MvPolynomial.finrank_sphericalHarmonicReflectionSubmodule_div_le`: exact dimension formulas and
  the `(d - 1) / d` ratio bound, with concrete `Fin 2` and `Fin 3` witnesses.
-/

@[expose] public section

noncomputable section

open MeasureTheory Metric Set TauCeti TauCeti.Probability
open scoped RealInnerProductSpace Matrix

namespace MvPolynomial

/-! ### Section 1: Hyperplane reflections and reflection-averaging operators -/

section ReflectionOperators

variable {σ : Type*} [Fintype σ]

/-- Unit-sphere restriction of the orthogonal reflection across the hyperplane `(ℝ ∙ v)ᗮ`. -/
def sphereReflectionEquiv (v : EuclideanSpace ℝ σ) :
    sphere (0 : EuclideanSpace ℝ σ) 1 ≃ᵢ sphere (0 : EuclideanSpace ℝ σ) 1 :=
  ((ℝ ∙ v)ᗮ.reflection).unitSphereIsometryEquiv

/-- Definitional unfolding of `sphereReflectionEquiv`. -/
theorem sphereReflectionEquiv_def (v : EuclideanSpace ℝ σ) :
    sphereReflectionEquiv v = ((ℝ ∙ v)ᗮ.reflection).unitSphereIsometryEquiv := rfl

/-- Coercion of `sphereReflectionEquiv v θ` to `EuclideanSpace ℝ σ` is
`(ℝ ∙ v)ᗮ.reflection θ`. -/
@[simp, grind =]
theorem coe_sphereReflectionEquiv_apply (v : EuclideanSpace ℝ σ)
    (θ : sphere (0 : EuclideanSpace ℝ σ) 1) :
    (sphereReflectionEquiv v θ : EuclideanSpace ℝ σ) = (ℝ ∙ v)ᗮ.reflection θ :=
  LinearIsometryEquiv.coe_unitSphereIsometryEquiv_apply _ θ

/-- `sphereReflectionEquiv v` is self-inverse. -/
@[simp, grind =]
theorem sphereReflectionEquiv_symm (v : EuclideanSpace ℝ σ) :
    (sphereReflectionEquiv v).symm = sphereReflectionEquiv v := by
  ext θ; simp [sphereReflectionEquiv_def]

/-- Applying `sphereReflectionEquiv v` twice is the identity on the unit sphere. -/
@[simp, grind =]
theorem sphereReflectionEquiv_apply_self (v : EuclideanSpace ℝ σ)
    (θ : sphere (0 : EuclideanSpace ℝ σ) 1) :
    sphereReflectionEquiv v (sphereReflectionEquiv v θ) = θ := by
  ext; simp [sphereReflectionEquiv_def]

/-- Orthogonal conjugation of hyperplane reflections: `U (π_v (U⁻¹ x)) = π_{U v} x`. -/
theorem reflection_orthogonal_map_apply
    (U : EuclideanSpace ℝ σ ≃ₗᵢ[ℝ] EuclideanSpace ℝ σ) (v x : EuclideanSpace ℝ σ) :
    (ℝ ∙ U v)ᗮ.reflection x = U ((ℝ ∙ v)ᗮ.reflection (U.symm x)) := by
  have hlin : (ℝ ∙ U v).reflection x = U ((ℝ ∙ v).reflection (U.symm x)) := by
    rw [Submodule.reflection_singleton_apply, Submodule.reflection_singleton_apply]
    have hnorm : ‖U v‖ = ‖v‖ := U.norm_map v
    have hinner : ⟪U v, x⟫ = ⟪v, U.symm x⟫ := by
      rw [← U.inner_map_map v (U.symm x), U.apply_symm_apply]
    rw [map_sub, map_nsmul, map_smul, U.apply_symm_apply, hnorm, hinner]
  rw [Submodule.reflection_orthogonal_apply, Submodule.reflection_orthogonal_apply, map_neg, hlin]

/-- Orthogonal conjugation on the unit sphere: `π_{U v} (U θ) = U (π_v θ)`. -/
theorem sphereReflectionEquiv_map_unitSphereEquiv
    (U : EuclideanSpace ℝ σ ≃ₗᵢ[ℝ] EuclideanSpace ℝ σ) (v : EuclideanSpace ℝ σ)
    (θ : sphere (0 : EuclideanSpace ℝ σ) 1) :
    sphereReflectionEquiv (U v) (U.unitSphereEquiv θ) =
      U.unitSphereEquiv (sphereReflectionEquiv v θ) := by
  ext
  simp only [coe_sphereReflectionEquiv_apply, LinearIsometryEquiv.coe_unitSphereEquiv_apply]
  rw [reflection_orthogonal_map_apply U v (U θ), U.symm_apply_apply]

/-- Pulling back a continuous function on the unit sphere along a linear isometry equivalence. -/
def spherePullback (U : EuclideanSpace ℝ σ ≃ₗᵢ[ℝ] EuclideanSpace ℝ σ)
    (f : C(sphere (0 : EuclideanSpace ℝ σ) 1, ℝ)) :
    C(sphere (0 : EuclideanSpace ℝ σ) 1, ℝ) :=
  f.comp ⟨U.unitSphereEquiv, U.isometry_unitSphereEquiv.continuous⟩

/-- Definitional unfolding of `spherePullback`. -/
theorem spherePullback_def (U : EuclideanSpace ℝ σ ≃ₗᵢ[ℝ] EuclideanSpace ℝ σ)
    (f : C(sphere (0 : EuclideanSpace ℝ σ) 1, ℝ)) :
    spherePullback U f =
      f.comp ⟨U.unitSphereEquiv, U.isometry_unitSphereEquiv.continuous⟩ := rfl

/-- Pointwise evaluation of `spherePullback U f` on the unit sphere. -/
@[simp, grind =]
theorem spherePullback_apply (U : EuclideanSpace ℝ σ ≃ₗᵢ[ℝ] EuclideanSpace ℝ σ)
    (f : C(sphere (0 : EuclideanSpace ℝ σ) 1, ℝ)) (θ : sphere (0 : EuclideanSpace ℝ σ) 1) :
    spherePullback U f θ = f (U.unitSphereEquiv θ) := rfl

/-- Pulling back along the identity linear isometry leaves a continuous function unchanged. -/
@[simp, grind =]
theorem spherePullback_id (f : C(sphere (0 : EuclideanSpace ℝ σ) 1, ℝ)) :
    spherePullback (LinearIsometryEquiv.refl ℝ (EuclideanSpace ℝ σ)) f = f := by
  ext θ; simp

/-- Composition of `spherePullback` operators corresponds to `LinearIsometryEquiv.trans`. -/
@[simp, grind =]
theorem spherePullback_comp (U V : EuclideanSpace ℝ σ ≃ₗᵢ[ℝ] EuclideanSpace ℝ σ)
    (f : C(sphere (0 : EuclideanSpace ℝ σ) 1, ℝ)) :
    spherePullback U (spherePullback V f) = spherePullback (U.trans V) f := by
  ext θ
  simp only [spherePullback_apply]
  congr 1
  ext; simp

/-- `spherePullback U` is additive in the function argument. -/
@[simp]
theorem spherePullback_add (U : EuclideanSpace ℝ σ ≃ₗᵢ[ℝ] EuclideanSpace ℝ σ)
    (f g : C(sphere (0 : EuclideanSpace ℝ σ) 1, ℝ)) :
    spherePullback U (f + g) = spherePullback U f + spherePullback U g := rfl

/-- `spherePullback U` commutes with scalar multiplication. -/
@[simp]
theorem spherePullback_smul (U : EuclideanSpace ℝ σ ≃ₗᵢ[ℝ] EuclideanSpace ℝ σ) (c : ℝ)
    (f : C(sphere (0 : EuclideanSpace ℝ σ) 1, ℝ)) :
    spherePullback U (c • f) = c • spherePullback U f := rfl

/-- Linear isometries preserve each pure-degree spherical harmonic subspace. -/
theorem spherePullback_mem_sphericalHarmonicSubmodule
    (U : EuclideanSpace ℝ σ ≃ₗᵢ[ℝ] EuclideanSpace ℝ σ) {k : ℕ}
    {f : C(sphere (0 : EuclideanSpace ℝ σ) 1, ℝ)} (hf : f ∈ sphericalHarmonicSubmodule σ k) :
    spherePullback U f ∈ sphericalHarmonicSubmodule σ k := by
  classical
  rcases mem_sphericalHarmonicSubmodule_iff.mp hf with ⟨p, hp, rfl⟩
  let b := EuclideanSpace.basisFun σ ℝ
  let M : Matrix σ σ ℝ := LinearMap.toMatrix b.toBasis b.toBasis U.toLinearMap
  have hMx (x : EuclideanSpace ℝ σ) : M *ᵥ x.ofLp = (U x).ofLp := by
    ext i
    have h1 := LinearMap.toMatrix_mulVec_repr b.toBasis b.toBasis U.toLinearMap x
    have hrepr : (b.toBasis.repr x : σ → ℝ) = x.ofLp := by
      ext j; simp [b]
    have hreprU : (b.toBasis.repr (U.toLinearMap x) : σ → ℝ) = (U x).ofLp := by
      ext j; simp [b]
    rw [hrepr, hreprU] at h1
    exact congrFun h1 i
  have hMM : M * Mᵀ = 1 := by
    let Ms : Matrix σ σ ℝ := LinearMap.toMatrix b.toBasis b.toBasis U.symm.toLinearMap
    have hMsx (x : EuclideanSpace ℝ σ) : Ms *ᵥ x.ofLp = (U.symm x).ofLp := by
      ext i
      have h1 := LinearMap.toMatrix_mulVec_repr b.toBasis b.toBasis U.symm.toLinearMap x
      have hrepr : (b.toBasis.repr x : σ → ℝ) = x.ofLp := by ext j; simp [b]
      have hreprU : (b.toBasis.repr (U.symm.toLinearMap x) : σ → ℝ) = (U.symm x).ofLp := by
        ext j; simp [b]
      rw [hrepr, hreprU] at h1
      exact congrFun h1 i
    have hMT : Mᵀ = Ms := by
      ext i j
      have hi : M j i = ⟪b j, U (b i)⟫ := by
        have hcol := congrFun (hMx (b i)) j
        rw [Matrix.mulVec, dotProduct] at hcol
        have hsum : ∑ l : σ, M j l * (b i).ofLp l = M j i := by
          rw [Finset.sum_eq_single i (fun l _ hli ↦ by
            simp [b, EuclideanSpace.basisFun_apply, EuclideanSpace.single, hli])
            (fun h ↦ (h (Finset.mem_univ i)).elim)]
          simp [b, EuclideanSpace.basisFun_apply, EuclideanSpace.single]
        rw [hsum] at hcol
        rw [hcol]
        simp [b, EuclideanSpace.basisFun_apply, EuclideanSpace.inner_single_left]
      have hj : Ms i j = ⟪b i, U.symm (b j)⟫ := by
        have hcol := congrFun (hMsx (b j)) i
        rw [Matrix.mulVec, dotProduct] at hcol
        have hsum : ∑ l : σ, Ms i l * (b j).ofLp l = Ms i j := by
          rw [Finset.sum_eq_single j (fun l _ hlj ↦ by
            simp [b, EuclideanSpace.basisFun_apply, EuclideanSpace.single, hlj])
            (fun h ↦ (h (Finset.mem_univ j)).elim)]
          simp [b, EuclideanSpace.basisFun_apply, EuclideanSpace.single]
        rw [hsum] at hcol
        rw [hcol]
        simp [b, EuclideanSpace.basisFun_apply, EuclideanSpace.inner_single_left]
      rw [Matrix.transpose_apply, hi, hj, ← U.inner_map_map (b i) (U.symm (b j)),
        U.apply_symm_apply, real_inner_comm]
    rw [hMT]
    ext i j
    have hmul : (M * Ms) *ᵥ (b j).ofLp = (b j).ofLp := by
      rw [← Matrix.mulVec_mulVec, hMsx, hMx, U.apply_symm_apply]
    have hcol := congrFun hmul i
    rw [Matrix.mulVec, dotProduct] at hcol
    have hsum : ∑ l : σ, (M * Ms) i l * (b j).ofLp l = (M * Ms) i j := by
      rw [Finset.sum_eq_single j (fun l _ hlj ↦ by
        simp [b, EuclideanSpace.basisFun_apply, EuclideanSpace.single, hlj])
        (fun h ↦ (h (Finset.mem_univ j)).elim)]
      simp [b, EuclideanSpace.basisFun_apply, EuclideanSpace.single]
    rw [hsum] at hcol
    rw [hcol, Matrix.one_apply]
    simp [b, EuclideanSpace.basisFun_apply, EuclideanSpace.single]
  have hpull : spherePullback U (sphereEval p) = sphereEval (linearSubst M p) := by
    ext θ
    simp only [spherePullback_apply, sphereEval_apply, Algebra.algebraMap_self,
      RingHom.id_apply, LinearIsometryEquiv.coe_unitSphereEquiv_apply]
    rw [eval_linearSubst, hMx θ.val]
  rw [hpull]
  exact sphereEval_mem_sphericalHarmonicSubmodule <|
    mem_harmonicSubmodule_iff.mpr
      ⟨(mem_harmonicSubmodule_iff.mp hp).1.linearSubst M, by
        rw [laplacian_linearSubst_of_mul_transpose_eq_one hMM,
          (mem_harmonicSubmodule_iff.mp hp).2, map_zero]⟩

/-- Unit-sphere restriction of a linear isometry equivalence preserves `uniformSphereMeasure`. -/
theorem measurePreserving_unitSphereEquiv
    (U : EuclideanSpace ℝ σ ≃ₗᵢ[ℝ] EuclideanSpace ℝ σ) :
    MeasurePreserving U.unitSphereEquiv
      (uniformSphereMeasure (EuclideanSpace ℝ σ))
      (uniformSphereMeasure (EuclideanSpace ℝ σ)) := by
  refine ⟨U.isometry_unitSphereEquiv.continuous.measurable, ?_⟩
  have hfun : (U.unitSphereEquiv : sphere (0 : EuclideanSpace ℝ σ) 1 →
      sphere (0 : EuclideanSpace ℝ σ) 1) =
      Subtype.map U (fun x hx ↦ by simpa using hx) := by
    ext θ; simp
  rw [hfun]
  exact U.map_uniformSphereMeasure

/-- Unitary pullback operator on `L²(S^{d-1}, uniformSphereMeasure)` induced by a linear isometry
equivalence `U : EuclideanSpace ℝ σ ≃ₗᵢ[ℝ] EuclideanSpace ℝ σ`. -/
def spherePullbackLp (U : EuclideanSpace ℝ σ ≃ₗᵢ[ℝ] EuclideanSpace ℝ σ) :
    Lp ℝ 2 (uniformSphereMeasure (EuclideanSpace ℝ σ)) ≃ₗᵢ[ℝ]
      Lp ℝ 2 (uniformSphereMeasure (EuclideanSpace ℝ σ)) where
  toFun := Lp.compMeasurePreserving U.unitSphereEquiv (measurePreserving_unitSphereEquiv U)
  invFun := Lp.compMeasurePreserving U.symm.unitSphereEquiv
    (measurePreserving_unitSphereEquiv U.symm)
  map_add' f g := map_add _ f g
  map_smul' c f :=
    (Lp.compMeasurePreservingₗ ℝ U.unitSphereEquiv (measurePreserving_unitSphereEquiv U)).map_smul
      c f
  norm_map' f := Lp.norm_compMeasurePreserving f (measurePreserving_unitSphereEquiv U)
  left_inv f := by
    rw [← Lp.compMeasurePreserving_comp_apply]
    have hcomp : U.unitSphereEquiv ∘ U.symm.unitSphereEquiv = id := by ext θ; simp
    simp [hcomp]
  right_inv f := by
    rw [← Lp.compMeasurePreserving_comp_apply]
    have hcomp : U.symm.unitSphereEquiv ∘ U.unitSphereEquiv = id := by ext θ; simp
    simp [hcomp]

/-- The inverse of `spherePullbackLp U` is `spherePullbackLp U.symm`. -/
@[simp, grind =]
theorem spherePullbackLp_symm (U : EuclideanSpace ℝ σ ≃ₗᵢ[ℝ] EuclideanSpace ℝ σ) :
    (spherePullbackLp U).symm = spherePullbackLp U.symm := by
  ext1 f; rfl

/-- Composition of `spherePullbackLp` operators corresponds to `LinearIsometryEquiv.trans`. -/
@[simp, grind =]
theorem spherePullbackLp_comp_apply (U V : EuclideanSpace ℝ σ ≃ₗᵢ[ℝ] EuclideanSpace ℝ σ)
    (f : Lp ℝ 2 (uniformSphereMeasure (EuclideanSpace ℝ σ))) :
    spherePullbackLp U (spherePullbackLp V f) = spherePullbackLp (U.trans V) f := by
  change Lp.compMeasurePreserving U.unitSphereEquiv (measurePreserving_unitSphereEquiv U)
    (Lp.compMeasurePreserving V.unitSphereEquiv (measurePreserving_unitSphereEquiv V) f) =
    Lp.compMeasurePreserving (U.trans V).unitSphereEquiv
      (measurePreserving_unitSphereEquiv (U.trans V)) f
  rw [← Lp.compMeasurePreserving_comp_apply]
  have hcomp : V.unitSphereEquiv ∘ U.unitSphereEquiv = (U.trans V).unitSphereEquiv := by
    ext θ; simp
  simp only [hcomp]

/-- Compatibility of `spherePullbackLp` and `spherePullback` under `ContinuousMap.toLp`. -/
@[simp, grind =]
theorem spherePullbackLp_toLp (U : EuclideanSpace ℝ σ ≃ₗᵢ[ℝ] EuclideanSpace ℝ σ)
    (f : C(sphere (0 : EuclideanSpace ℝ σ) 1, ℝ)) :
    spherePullbackLp U
        (ContinuousMap.toLp 2 (uniformSphereMeasure (EuclideanSpace ℝ σ)) ℝ f) =
      ContinuousMap.toLp 2 (uniformSphereMeasure (EuclideanSpace ℝ σ)) ℝ
        (spherePullback U f) := by
  apply Lp.ext
  have h1 := Lp.coeFn_compMeasurePreserving
    (ContinuousMap.toLp 2 (uniformSphereMeasure (EuclideanSpace ℝ σ)) ℝ f)
    (measurePreserving_unitSphereEquiv U)
  have h2 := (measurePreserving_unitSphereEquiv U).quasiMeasurePreserving.ae_eq_comp
    (f.coeFn_toLp (p := 2) (𝕜 := ℝ) (uniformSphereMeasure (EuclideanSpace ℝ σ)))
  have h3 := (spherePullback U f).coeFn_toLp (p := 2) (𝕜 := ℝ)
    (uniformSphereMeasure (EuclideanSpace ℝ σ))
  filter_upwards [h1, h2, h3] with θ ha hb hc
  change Lp.compMeasurePreserving U.unitSphereEquiv (measurePreserving_unitSphereEquiv U)
    (ContinuousMap.toLp 2 (uniformSphereMeasure (EuclideanSpace ℝ σ)) ℝ f) θ = _
  rw [ha, hc]
  exact hb

/-- `spherePullbackLp` preserves `sphericalHarmonicLpSubmodule σ k`. -/
theorem spherePullbackLp_mem_sphericalHarmonicLpSubmodule
    (U : EuclideanSpace ℝ σ ≃ₗᵢ[ℝ] EuclideanSpace ℝ σ) {k : ℕ}
    {f : Lp ℝ 2 (uniformSphereMeasure (EuclideanSpace ℝ σ))}
    (hf : f ∈ sphericalHarmonicLpSubmodule σ k) :
    spherePullbackLp U f ∈ sphericalHarmonicLpSubmodule σ k := by
  rcases mem_sphericalHarmonicLpSubmodule_iff.mp hf with ⟨Y, hY, rfl⟩
  rw [spherePullbackLp_toLp]
  exact mem_sphericalHarmonicLpSubmodule_iff.mpr
    ⟨spherePullback U Y, spherePullback_mem_sphericalHarmonicSubmodule U hY, rfl⟩

/-- Restriction of `spherePullbackLp U` to a linear isometry equivalence on
`sphericalHarmonicLpSubmodule σ k`. -/
def spherePullbackHarmonicEquiv
    (U : EuclideanSpace ℝ σ ≃ₗᵢ[ℝ] EuclideanSpace ℝ σ) (k : ℕ) :
    sphericalHarmonicLpSubmodule σ k ≃ₗᵢ[ℝ] sphericalHarmonicLpSubmodule σ k where
  toFun f := ⟨spherePullbackLp U f.val,
    spherePullbackLp_mem_sphericalHarmonicLpSubmodule U f.property⟩
  invFun f := ⟨spherePullbackLp U.symm f.val,
    spherePullbackLp_mem_sphericalHarmonicLpSubmodule U.symm f.property⟩
  map_add' f g := Subtype.ext (map_add _ _ _)
  map_smul' c f := Subtype.ext (map_smul _ _ _)
  norm_map' f := (spherePullbackLp U).norm_map f.val
  left_inv f := Subtype.ext <| by
    change spherePullbackLp U.symm (spherePullbackLp U f.val) = f.val
    rw [← spherePullbackLp_symm, LinearIsometryEquiv.symm_apply_apply]
  right_inv f := Subtype.ext <| by
    change spherePullbackLp U (spherePullbackLp U.symm f.val) = f.val
    rw [← spherePullbackLp_symm, LinearIsometryEquiv.apply_symm_apply]

/-- Coercion of `spherePullbackHarmonicEquiv U k f` to `L²` equals `spherePullbackLp U f.1`. -/
@[simp, grind =]
theorem coe_spherePullbackHarmonicEquiv_apply
    (U : EuclideanSpace ℝ σ ≃ₗᵢ[ℝ] EuclideanSpace ℝ σ) (k : ℕ)
    (f : sphericalHarmonicLpSubmodule σ k) :
    (spherePullbackHarmonicEquiv U k f :
      Lp ℝ 2 (uniformSphereMeasure (EuclideanSpace ℝ σ))) = spherePullbackLp U f.val := rfl

/-- The inverse of `spherePullbackHarmonicEquiv U k` is
`spherePullbackHarmonicEquiv U.symm k`. -/
@[simp, grind =]
theorem spherePullbackHarmonicEquiv_symm
    (U : EuclideanSpace ℝ σ ≃ₗᵢ[ℝ] EuclideanSpace ℝ σ) (k : ℕ) :
    (spherePullbackHarmonicEquiv U k).symm = spherePullbackHarmonicEquiv U.symm k := by
  ext1 f; rfl

/-- Composition of `spherePullbackHarmonicEquiv` operators corresponds to
`LinearIsometryEquiv.trans`. -/
@[simp, grind =]
theorem spherePullbackHarmonicEquiv_comp_apply
    (U V : EuclideanSpace ℝ σ ≃ₗᵢ[ℝ] EuclideanSpace ℝ σ) (k : ℕ)
    (f : sphericalHarmonicLpSubmodule σ k) :
    spherePullbackHarmonicEquiv U k (spherePullbackHarmonicEquiv V k f) =
      spherePullbackHarmonicEquiv (U.trans V) k f := by
  apply Subtype.ext
  exact spherePullbackLp_comp_apply U V f.val

/-- Hyperplane reflection-averaging operator on `C(sphere 0 1, ℝ)`:
`reflectionAvg v f θ = (f θ + f (sphereReflectionEquiv v θ)) / 2`. -/
def reflectionAvg (v : EuclideanSpace ℝ σ) (f : C(sphere (0 : EuclideanSpace ℝ σ) 1, ℝ)) :
    C(sphere (0 : EuclideanSpace ℝ σ) 1, ℝ) :=
  (2⁻¹ : ℝ) • (f + spherePullback (ℝ ∙ v)ᗮ.reflection f)

/-- Definitional unfolding of `reflectionAvg`. -/
theorem reflectionAvg_def (v : EuclideanSpace ℝ σ) (f : C(sphere (0 : EuclideanSpace ℝ σ) 1, ℝ)) :
    reflectionAvg v f = (2⁻¹ : ℝ) • (f + spherePullback (ℝ ∙ v)ᗮ.reflection f) := rfl

/-- Pointwise evaluation of `reflectionAvg v f` on the unit sphere. -/
@[simp, grind =]
theorem reflectionAvg_apply (v : EuclideanSpace ℝ σ)
    (f : C(sphere (0 : EuclideanSpace ℝ σ) 1, ℝ)) (θ : sphere (0 : EuclideanSpace ℝ σ) 1) :
    reflectionAvg v f θ = (f θ + f (sphereReflectionEquiv v θ)) / 2 := by
  have hθ : (ℝ ∙ v)ᗮ.reflection.unitSphereEquiv θ = sphereReflectionEquiv v θ := by
    ext; simp
  simp only [reflectionAvg_def, smul_apply, add_apply,
    spherePullback_apply, hθ, smul_eq_mul]
  ring

/-- `reflectionAvg v` bundled as a continuous linear map on `C(sphere 0 1, ℝ)`. -/
def reflectionAvgCLM (v : EuclideanSpace ℝ σ) :
    C(sphere (0 : EuclideanSpace ℝ σ) 1, ℝ) →L[ℝ] C(sphere (0 : EuclideanSpace ℝ σ) 1, ℝ) :=
  LinearMap.mkContinuous
    { toFun := reflectionAvg v
      map_add' := fun f g ↦ by
        ext θ; simp only [reflectionAvg_apply, add_apply]; ring
      map_smul' := fun c f ↦ by
        ext θ
        simp only [reflectionAvg_apply, smul_apply, smul_eq_mul, RingHom.id_apply]
        ring }
    1
    (fun f ↦ by
      rw [one_mul]
      refine (ContinuousMap.norm_le _ (norm_nonneg f)).mpr fun θ ↦ ?_
      change ‖reflectionAvg v f θ‖ ≤ ‖f‖
      rw [reflectionAvg_apply, Real.norm_eq_abs, abs_div, abs_of_pos (two_pos : (0 : ℝ) < 2)]
      have h1 : |f θ| ≤ ‖f‖ := ContinuousMap.norm_coe_le_norm f θ
      have h2 : |f (sphereReflectionEquiv v θ)| ≤ ‖f‖ :=
        ContinuousMap.norm_coe_le_norm f (sphereReflectionEquiv v θ)
      linarith [abs_add_le (f θ) (f (sphereReflectionEquiv v θ))])

/-- Application of `reflectionAvgCLM v` agrees with `reflectionAvg v`. -/
@[simp, grind =]
theorem reflectionAvgCLM_apply (v : EuclideanSpace ℝ σ)
    (f : C(sphere (0 : EuclideanSpace ℝ σ) 1, ℝ)) :
    reflectionAvgCLM v f = reflectionAvg v f := rfl

/-- `reflectionAvg v` preserves each pure-degree spherical harmonic subspace. -/
theorem reflectionAvg_mem_sphericalHarmonicSubmodule (v : EuclideanSpace ℝ σ)
    {k : ℕ} {f : C(sphere (0 : EuclideanSpace ℝ σ) 1, ℝ)}
    (hf : f ∈ sphericalHarmonicSubmodule σ k) :
    reflectionAvg v f ∈ sphericalHarmonicSubmodule σ k :=
  Submodule.smul_mem _ _ <| Submodule.add_mem _ hf <|
    spherePullback_mem_sphericalHarmonicSubmodule _ hf

/-- Hyperplane reflection-averaging continuous linear map on
`Lp ℝ 2 (uniformSphereMeasure (EuclideanSpace ℝ σ))`. -/
def reflectionAvgLpCLM (v : EuclideanSpace ℝ σ) :
    Lp ℝ 2 (uniformSphereMeasure (EuclideanSpace ℝ σ)) →L[ℝ]
      Lp ℝ 2 (uniformSphereMeasure (EuclideanSpace ℝ σ)) :=
  (2⁻¹ : ℝ) • (ContinuousLinearMap.id ℝ _ +
    (spherePullbackLp (ℝ ∙ v)ᗮ.reflection).toContinuousLinearEquiv.toContinuousLinearMap)

/-- Definitional unfolding of `reflectionAvgLpCLM`. -/
theorem reflectionAvgLpCLM_def (v : EuclideanSpace ℝ σ) :
    reflectionAvgLpCLM v =
      (2⁻¹ : ℝ) • (ContinuousLinearMap.id ℝ _ +
        (spherePullbackLp (ℝ ∙ v)ᗮ.reflection).toContinuousLinearEquiv.toContinuousLinearMap) :=
  rfl

/-- Application formula for `reflectionAvgLpCLM v` on `L²`. -/
@[grind =]
theorem reflectionAvgLpCLM_apply (v : EuclideanSpace ℝ σ)
    (f : Lp ℝ 2 (uniformSphereMeasure (EuclideanSpace ℝ σ))) :
    reflectionAvgLpCLM v f =
      (2⁻¹ : ℝ) • (f + spherePullbackLp (ℝ ∙ v)ᗮ.reflection f) := rfl

/-- `reflectionAvgLpCLM v` is a contraction on `L²`. -/
theorem norm_reflectionAvgLpCLM_le (v : EuclideanSpace ℝ σ)
    (f : Lp ℝ 2 (uniformSphereMeasure (EuclideanSpace ℝ σ))) :
    ‖reflectionAvgLpCLM v f‖ ≤ ‖f‖ := by
  rw [reflectionAvgLpCLM_apply, norm_smul, Real.norm_of_nonneg (by positivity)]
  have h1 := norm_add_le f (spherePullbackLp (ℝ ∙ v)ᗮ.reflection f)
  rw [(spherePullbackLp (ℝ ∙ v)ᗮ.reflection).norm_map] at h1
  linarith

/-- Compatibility of `reflectionAvgLpCLM` and `reflectionAvg` under `ContinuousMap.toLp`. -/
@[grind =]
theorem reflectionAvgLpCLM_toLp (v : EuclideanSpace ℝ σ)
    (f : C(sphere (0 : EuclideanSpace ℝ σ) 1, ℝ)) :
    reflectionAvgLpCLM v
        (ContinuousMap.toLp 2 (uniformSphereMeasure (EuclideanSpace ℝ σ)) ℝ f) =
      ContinuousMap.toLp 2 (uniformSphereMeasure (EuclideanSpace ℝ σ)) ℝ
        (reflectionAvg v f) := by
  rw [reflectionAvgLpCLM_apply, reflectionAvg_def, map_smul, map_add, spherePullbackLp_toLp]

private lemma spherePullbackLp_reflection_self (v : EuclideanSpace ℝ σ)
    (g : Lp ℝ 2 (uniformSphereMeasure (EuclideanSpace ℝ σ))) :
    spherePullbackLp (ℝ ∙ v)ᗮ.reflection (spherePullbackLp (ℝ ∙ v)ᗮ.reflection g) = g := by
  have hsymm : (ℝ ∙ v)ᗮ.reflection.symm = (ℝ ∙ v)ᗮ.reflection := Submodule.reflection_symm
  have h1 : spherePullbackLp (ℝ ∙ v)ᗮ.reflection =
      (spherePullbackLp (ℝ ∙ v)ᗮ.reflection).symm := by
    rw [spherePullbackLp_symm, hsymm]
  conv_lhs => arg 1; rw [h1]
  exact (spherePullbackLp (ℝ ∙ v)ᗮ.reflection).symm_apply_apply g

/-- `reflectionAvgLpCLM v` is idempotent on `L²`. -/
theorem reflectionAvgLpCLM_comp_self (v : EuclideanSpace ℝ σ) :
    (reflectionAvgLpCLM v).comp (reflectionAvgLpCLM v) = reflectionAvgLpCLM v := by
  ext1 f
  simp only [ContinuousLinearMap.comp_apply, reflectionAvgLpCLM_apply, map_smul, map_add,
    spherePullbackLp_reflection_self]
  module

/-- `reflectionAvgLpCLM v` is symmetric (self-adjoint) on `L²`. -/
theorem reflectionAvgLpCLM_isSymmetric (v : EuclideanSpace ℝ σ) :
    (reflectionAvgLpCLM v).toLinearMap.IsSymmetric := by
  intro f g
  have hpull_symm : ⟪spherePullbackLp (ℝ ∙ v)ᗮ.reflection f, g⟫ =
      ⟪f, spherePullbackLp (ℝ ∙ v)ᗮ.reflection g⟫ := by
    rw [← (spherePullbackLp (ℝ ∙ v)ᗮ.reflection).inner_map_map f
      (spherePullbackLp (ℝ ∙ v)ᗮ.reflection g), spherePullbackLp_reflection_self]
  change ⟪reflectionAvgLpCLM v f, g⟫ = ⟪f, reflectionAvgLpCLM v g⟫
  simp only [reflectionAvgLpCLM_apply, inner_smul_left, inner_smul_right, inner_add_left,
    inner_add_right, starRingEnd_apply, star_trivial, hpull_symm]

/-- `reflectionAvgLpCLM v` preserves `sphericalHarmonicLpSubmodule σ k`. -/
theorem reflectionAvgLp_mem_sphericalHarmonicLpSubmodule
    (v : EuclideanSpace ℝ σ) {k : ℕ} {f : Lp ℝ 2 (uniformSphereMeasure (EuclideanSpace ℝ σ))}
    (hf : f ∈ sphericalHarmonicLpSubmodule σ k) :
    reflectionAvgLpCLM v f ∈ sphericalHarmonicLpSubmodule σ k :=
  Submodule.smul_mem _ _ <| Submodule.add_mem _ hf <|
    spherePullbackLp_mem_sphericalHarmonicLpSubmodule _ hf

end ReflectionOperators

/-! ### Section 2: Orthogonal projection, conjugation, and Parseval decomposition -/

section HarmonicProjection

variable {σ : Type*} [Fintype σ]

/-- Restriction of `reflectionAvgLpCLM v` to `sphericalHarmonicLpSubmodule σ k`. -/
def reflectionAvgHarmonicCLM (v : EuclideanSpace ℝ σ) (k : ℕ) :
    sphericalHarmonicLpSubmodule σ k →L[ℝ] sphericalHarmonicLpSubmodule σ k :=
  LinearMap.mkContinuous
    { toFun := fun f ↦ ⟨reflectionAvgLpCLM v f.val,
        reflectionAvgLp_mem_sphericalHarmonicLpSubmodule v f.property⟩
      map_add' := fun f g ↦ Subtype.ext (map_add _ _ _)
      map_smul' := fun c f ↦ Subtype.ext (map_smul _ _ _) }
    1
    (fun f ↦ by
      rw [one_mul]
      exact norm_reflectionAvgLpCLM_le v f.val)

/-- Coercion of `reflectionAvgHarmonicCLM v k f` to `L²` equals `reflectionAvgLpCLM v f.1`. -/
@[simp, grind =]
theorem coe_reflectionAvgHarmonicCLM_apply (v : EuclideanSpace ℝ σ) (k : ℕ)
    (f : sphericalHarmonicLpSubmodule σ k) :
    (reflectionAvgHarmonicCLM v k f :
      Lp ℝ 2 (uniformSphereMeasure (EuclideanSpace ℝ σ))) = reflectionAvgLpCLM v f.val := rfl

/-- `reflectionAvgHarmonicCLM v k` is symmetric (self-adjoint). -/
theorem reflectionAvg_isSymmetric (v : EuclideanSpace ℝ σ) (k : ℕ) :
    (reflectionAvgHarmonicCLM v k).toLinearMap.IsSymmetric := fun f g ↦
  reflectionAvgLpCLM_isSymmetric v f.val g.val

/-- `reflectionAvgHarmonicCLM v k` is idempotent. -/
theorem reflectionAvg_comp_self (v : EuclideanSpace ℝ σ) (k : ℕ) :
    (reflectionAvgHarmonicCLM v k).comp (reflectionAvgHarmonicCLM v k) =
      reflectionAvgHarmonicCLM v k := by
  ext1 f
  apply Subtype.ext
  exact congrArg (fun T ↦ T f.val) (reflectionAvgLpCLM_comp_self v)

end HarmonicProjection

/-- The reflection-symmetric subspace `S_k^v ⊆ sphericalHarmonicLpSubmodule σ k`: spherical
harmonics of degree `k` fixed by `reflectionAvgHarmonicCLM v k`. -/
def sphericalHarmonicReflectionSubmodule (σ : Type*) [Fintype σ]
    (k : ℕ) (v : EuclideanSpace ℝ σ) : Submodule ℝ (sphericalHarmonicLpSubmodule σ k) :=
  LinearMap.ker ((reflectionAvgHarmonicCLM v k - ContinuousLinearMap.id ℝ _).toLinearMap)

section HarmonicProjection

variable {σ : Type*} [Fintype σ]

/-- Definitional unfolding of `sphericalHarmonicReflectionSubmodule`. -/
theorem sphericalHarmonicReflectionSubmodule_def (k : ℕ)
    (v : EuclideanSpace ℝ σ) :
    sphericalHarmonicReflectionSubmodule σ k v =
      LinearMap.ker ((reflectionAvgHarmonicCLM v k - ContinuousLinearMap.id ℝ _).toLinearMap) :=
  rfl

/-- Membership characterization: `f ∈ S_k^v ↔ reflectionAvgHarmonicCLM v k f = f`. -/
@[simp, grind =]
theorem mem_sphericalHarmonicReflectionSubmodule_iff {k : ℕ}
    {v : EuclideanSpace ℝ σ} {f : sphericalHarmonicLpSubmodule σ k} :
    f ∈ sphericalHarmonicReflectionSubmodule σ k v ↔ reflectionAvgHarmonicCLM v k f = f := by
  rw [sphericalHarmonicReflectionSubmodule_def, LinearMap.mem_ker]
  exact sub_eq_zero

/-- Reflection-invariance characterization: `f ∈ S_k^v` iff `f` is invariant under pullback by
`(ℝ ∙ v)ᗮ.reflection`. -/
theorem mem_sphericalHarmonicReflectionSubmodule_iff_pullback {k : ℕ}
    {v : EuclideanSpace ℝ σ} {f : sphericalHarmonicLpSubmodule σ k} :
    f ∈ sphericalHarmonicReflectionSubmodule σ k v ↔
      spherePullbackLp (ℝ ∙ v)ᗮ.reflection f.val = f.val := by
  rw [mem_sphericalHarmonicReflectionSubmodule_iff, Subtype.ext_iff,
    coe_reflectionAvgHarmonicCLM_apply, reflectionAvgLpCLM_apply]
  constructor
  · intro h
    have h2 := congrArg ((2 : ℝ) • ·) h
    rw [smul_smul, show (2 : ℝ) * 2⁻¹ = 1 by norm_num, one_smul, two_smul] at h2
    exact add_left_cancel h2
  · intro h
    rw [h, ← two_smul ℝ, smul_smul, show (2⁻¹ : ℝ) * 2 = 1 by norm_num, one_smul]

/-- `sphericalHarmonicReflectionSubmodule σ k v` is finite-dimensional. -/
instance instFiniteDimensionalSphericalHarmonicReflectionSubmodule
    (k : ℕ) (v : EuclideanSpace ℝ σ) :
    FiniteDimensional ℝ (sphericalHarmonicReflectionSubmodule σ k v) :=
  Submodule.finiteDimensional_of_le (le_top : sphericalHarmonicReflectionSubmodule σ k v ≤ ⊤)

/-- `sphericalHarmonicReflectionSubmodule σ k v` is a complete inner product subspace. -/
instance instCompleteSpaceSphericalHarmonicReflectionSubmodule
    (k : ℕ) (v : EuclideanSpace ℝ σ) :
    CompleteSpace (sphericalHarmonicReflectionSubmodule σ k v) :=
  (sphericalHarmonicReflectionSubmodule σ k v).isComplete_of_finiteDimensional.completeSpace_coe

/-- On `sphericalHarmonicLpSubmodule σ k`, the reflection-averaging operator
`reflectionAvgHarmonicCLM v k` equals the orthogonal projection (`Submodule.starProjection`) onto
`sphericalHarmonicReflectionSubmodule σ k v`. -/
theorem reflectionAvg_eq_starProjection (v : EuclideanSpace ℝ σ) (k : ℕ) :
    reflectionAvgHarmonicCLM v k =
      (sphericalHarmonicReflectionSubmodule σ k v).starProjection := by
  ext1 f
  refine (Submodule.eq_starProjection_of_mem_of_inner_eq_zero ?_ ?_).symm
  · rw [mem_sphericalHarmonicReflectionSubmodule_iff]
    exact congrArg (fun T ↦ T f) (reflectionAvg_comp_self v k)
  · intro w hw
    have hwf : reflectionAvgHarmonicCLM v k w = w :=
      mem_sphericalHarmonicReflectionSubmodule_iff.mp hw
    have hsym : ⟪reflectionAvgHarmonicCLM v k f, w⟫ = ⟪f, reflectionAvgHarmonicCLM v k w⟫ :=
      reflectionAvg_isSymmetric v k f w
    rw [inner_sub_left, hsym, hwf, sub_self]

/-- Operator conjugation on `L²`: for any linear isometry equivalence `U` and vector `v`,
`spherePullbackLp U ∘ reflectionAvgLpCLM (U v) = reflectionAvgLpCLM v ∘ spherePullbackLp U`. -/
theorem orthogonal_conj_reflectionAvgLp (U : EuclideanSpace ℝ σ ≃ₗᵢ[ℝ] EuclideanSpace ℝ σ)
    (v : EuclideanSpace ℝ σ) (f : Lp ℝ 2 (uniformSphereMeasure (EuclideanSpace ℝ σ))) :
    spherePullbackLp U (reflectionAvgLpCLM (U v) f) =
      reflectionAvgLpCLM v (spherePullbackLp U f) := by
  have hrefl' : U.trans (ℝ ∙ U v)ᗮ.reflection = (ℝ ∙ v)ᗮ.reflection.trans U := by
    ext1 x
    simp only [LinearIsometryEquiv.trans_apply]
    rw [reflection_orthogonal_map_apply U v (U x), U.symm_apply_apply]
  simp only [reflectionAvgLpCLM_apply, map_smul, map_add, spherePullbackLp_comp_apply, hrefl']

/-- Operator conjugation on `sphericalHarmonicLpSubmodule σ k`: for any linear isometry
equivalence `U` and vector `v`,
`spherePullbackHarmonicEquiv U k (reflectionAvgHarmonicCLM (U v) k f) =
reflectionAvgHarmonicCLM v k (spherePullbackHarmonicEquiv U k f)`. -/
theorem orthogonal_conj_reflectionAvg
    (U : EuclideanSpace ℝ σ ≃ₗᵢ[ℝ] EuclideanSpace ℝ σ) (v : EuclideanSpace ℝ σ) (k : ℕ)
    (f : sphericalHarmonicLpSubmodule σ k) :
    spherePullbackHarmonicEquiv U k (reflectionAvgHarmonicCLM (U v) k f) =
      reflectionAvgHarmonicCLM v k (spherePullbackHarmonicEquiv U k f) :=
  Subtype.ext (orthogonal_conj_reflectionAvgLp U v f.val)

/-- Orthogonal conjugation of `starProjection`: conjugating the orthogonal projection onto
`S_k^{Uv}` by `spherePullbackHarmonicEquiv U k` gives the orthogonal projection onto `S_k^v`. -/
theorem orthogonal_conj_starProjection
    (U : EuclideanSpace ℝ σ ≃ₗᵢ[ℝ] EuclideanSpace ℝ σ) (v : EuclideanSpace ℝ σ) (k : ℕ)
    (f : sphericalHarmonicLpSubmodule σ k) :
    spherePullbackHarmonicEquiv U k
        ((sphericalHarmonicReflectionSubmodule σ k (U v)).starProjection f) =
      (sphericalHarmonicReflectionSubmodule σ k v).starProjection
        (spherePullbackHarmonicEquiv U k f) := by
  simp_rw [← reflectionAvg_eq_starProjection]
  exact orthogonal_conj_reflectionAvg U v k f

private lemma sq_norm_starProjection_eq_sum_orthonormalBasis
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (K : Submodule ℝ E) [CompleteSpace K] {ι : Type*} [Fintype ι]
    (b : OrthonormalBasis ι ℝ K) (x : E) :
    ‖K.starProjection x‖ ^ 2 = ∑ j : ι, ⟪x, (b j : E)⟫ ^ 2 := by
  let y : K := ⟨K.starProjection x, Submodule.starProjection_apply_mem K x⟩
  have hnorm : ‖K.starProjection x‖ = ‖y‖ := rfl
  rw [hnorm, ← b.sum_sq_norm_inner_right y]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Real.norm_eq_abs, sq_abs]
  have hinner : ⟪b j, y⟫ = ⟪x, (b j : E)⟫ := by
    rw [Submodule.coe_inner, real_inner_comm]
    change ⟪K.starProjection x, (b j : E)⟫ = ⟪x, (b j : E)⟫
    have h0 := Submodule.starProjection_inner_eq_zero x (b j : E) (b j).property
    rw [inner_sub_left, sub_eq_zero] at h0
    exact h0.symm
  rw [hinner]

/-- Orthonormal-basis Parseval expansion for `reflectionAvgHarmonicCLM`: for any linear isometry
equivalence `U`, vector `v`, and orthonormal basis `b` of
`sphericalHarmonicReflectionSubmodule σ k v`,
`‖reflectionAvgHarmonicCLM (U v) k f‖² = ∑ j, ⟪spherePullbackHarmonicEquiv U k f, b j⟫²`. -/
theorem sq_norm_reflectionAvg_eq_sum_orthonormalBasis
    {ι : Type*} [Fintype ι] (U : EuclideanSpace ℝ σ ≃ₗᵢ[ℝ] EuclideanSpace ℝ σ)
    (v : EuclideanSpace ℝ σ) (k : ℕ)
    (b : OrthonormalBasis ι ℝ (sphericalHarmonicReflectionSubmodule σ k v))
    (f : sphericalHarmonicLpSubmodule σ k) :
    ‖reflectionAvgHarmonicCLM (U v) k f‖ ^ 2 =
      ∑ j : ι, ⟪spherePullbackHarmonicEquiv U k f,
        (b j : sphericalHarmonicLpSubmodule σ k)⟫ ^ 2 := by
  rw [← (spherePullbackHarmonicEquiv U k).norm_map, orthogonal_conj_reflectionAvg U v k f,
    reflectionAvg_eq_starProjection]
  exact sq_norm_starProjection_eq_sum_orthonormalBasis
    (sphericalHarmonicReflectionSubmodule σ k v) b (spherePullbackHarmonicEquiv U k f)

/-- `reflectionAvgLpCLM v` commutes with the orthogonal projection onto
`sphericalHarmonicLpSubmodule σ k`. -/
theorem reflectionAvgLpCLM_starProjection (v : EuclideanSpace ℝ σ) (k : ℕ)
    (f : Lp ℝ 2 (uniformSphereMeasure (EuclideanSpace ℝ σ))) :
    reflectionAvgLpCLM v ((sphericalHarmonicLpSubmodule σ k).starProjection f) =
      (sphericalHarmonicLpSubmodule σ k).starProjection (reflectionAvgLpCLM v f) := by
  refine (Submodule.eq_starProjection_of_mem_of_inner_eq_zero
    (reflectionAvgLp_mem_sphericalHarmonicLpSubmodule v (Submodule.starProjection_apply_mem _ f))
    fun w hw ↦ ?_).symm
  rw [← map_sub]
  have hsym : ⟪reflectionAvgLpCLM v (f - (sphericalHarmonicLpSubmodule σ k).starProjection f), w⟫ =
      ⟪f - (sphericalHarmonicLpSubmodule σ k).starProjection f, reflectionAvgLpCLM v w⟫ :=
    reflectionAvgLpCLM_isSymmetric v _ w
  rw [hsym]
  exact Submodule.starProjection_inner_eq_zero f _
    (reflectionAvgLp_mem_sphericalHarmonicLpSubmodule v hw)

/-- Degree-wise Parseval identity on `L²(S^{d-1}, uniformSphereMeasure)`:
`∑' k, ‖(sphericalHarmonicLpSubmodule σ k).starProjection f‖² = ‖f‖²`. -/
theorem hasSum_sq_norm_starProjection_sphericalHarmonic [Nonempty σ]
    (f : Lp ℝ 2 (uniformSphereMeasure (EuclideanSpace ℝ σ))) :
    HasSum (fun k : ℕ ↦ ‖(sphericalHarmonicLpSubmodule σ k).starProjection f‖ ^ 2)
      (‖f‖ ^ 2) := by
  let H := Lp ℝ 2 (uniformSphereMeasure (EuclideanSpace ℝ σ))
  let b := sphericalHarmonicHilbertBasis (σ := σ)
  let Φ (k : ℕ) (j : Fin (Module.finrank ℝ (sphericalHarmonicLpSubmodule σ k))) : ℝ :=
    ⟪b ⟨k, j⟩, f⟫ ^ 2
  have hparseval : HasSum (fun p : (k : ℕ) ×
      Fin (Module.finrank ℝ (sphericalHarmonicLpSubmodule σ k)) ↦ ⟪b p, f⟫ ^ 2) (‖f‖ ^ 2) := by
    have h := b.hasSum_inner_mul_inner f f
    rw [real_inner_self_eq_norm_sq] at h
    refine h.congr_fun fun p ↦ ?_
    rw [real_inner_comm f (b p), sq]
  have hdeg (k : ℕ) :
      ‖(sphericalHarmonicLpSubmodule σ k).starProjection f‖ ^ 2 =
        ∑ j : Fin (Module.finrank ℝ (sphericalHarmonicLpSubmodule σ k)), Φ k j := by
    let vk : Fin (Module.finrank ℝ (sphericalHarmonicLpSubmodule σ k)) →
        sphericalHarmonicLpSubmodule σ k :=
      fun j ↦ ⟨b ⟨k, j⟩, sphericalHarmonicHilbertBasis_mem ⟨k, j⟩⟩
    have hon : Orthonormal ℝ vk :=
      ⟨fun j ↦ b.orthonormal.1 ⟨k, j⟩,
       fun j₁ j₂ hne ↦ b.orthonormal.2 (by simp [hne])⟩
    have hsp : ⊤ ≤ Submodule.span ℝ (Set.range vk) := by
      refine (Submodule.eq_top_of_finrank_eq ?_).ge
      rw [finrank_span_eq_card hon.linearIndependent, Fintype.card_fin]
    let bk : OrthonormalBasis (Fin (Module.finrank ℝ (sphericalHarmonicLpSubmodule σ k))) ℝ
        (sphericalHarmonicLpSubmodule σ k) :=
      OrthonormalBasis.mk hon hsp
    have h1 := sq_norm_starProjection_eq_sum_orthonormalBasis
      (sphericalHarmonicLpSubmodule σ k) bk f
    rw [h1]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hbk : (bk j : H) = b ⟨k, j⟩ := by
      have hcoe : bk j = vk j := congrArg (fun g ↦ g j) (OrthonormalBasis.coe_mk hon hsp)
      exact congrArg Subtype.val hcoe
    rw [hbk, real_inner_comm]
  have hsigma := hparseval.sigma (fun k ↦ (hasSum_fintype fun j ↦ Φ k j))
  exact hsigma.congr_fun fun k ↦ hdeg k

/-- Parseval orthogonal sum for reflection averaging: for every `v` and every
`f : Lp ℝ 2 (uniformSphereMeasure (EuclideanSpace ℝ σ))`,
`‖reflectionAvgLpCLM v f‖² = ∑' k, ‖reflectionAvgLpCLM v (proj_k f)‖²`. -/
theorem sq_norm_Lp_reflectionAvg_eq_tsum_sphericalHarmonic [Nonempty σ]
    (v : EuclideanSpace ℝ σ) (f : Lp ℝ 2 (uniformSphereMeasure (EuclideanSpace ℝ σ))) :
    ‖reflectionAvgLpCLM v f‖ ^ 2 =
      ∑' k : ℕ,
        ‖reflectionAvgLpCLM v ((sphericalHarmonicLpSubmodule σ k).starProjection f)‖ ^ 2 := by
  have h := (hasSum_sq_norm_starProjection_sphericalHarmonic (reflectionAvgLpCLM v f)).tsum_eq
  simp_rw [← reflectionAvgLpCLM_starProjection v _ f] at h
  exact h.symm

/-- Summability of the degree-wise squared norms `‖reflectionAvgLpCLM v (proj_k f)‖²` in the
Parseval decomposition for reflection averaging. -/
theorem summable_sq_norm_Lp_reflectionAvg_sphericalHarmonic [Nonempty σ]
    (v : EuclideanSpace ℝ σ) (f : Lp ℝ 2 (uniformSphereMeasure (EuclideanSpace ℝ σ))) :
    Summable fun k : ℕ ↦
      ‖reflectionAvgLpCLM v ((sphericalHarmonicLpSubmodule σ k).starProjection f)‖ ^ 2 := by
  have h := hasSum_sq_norm_starProjection_sphericalHarmonic (reflectionAvgLpCLM v f)
  simp_rw [← reflectionAvgLpCLM_starProjection v _ f] at h
  exact h.summable

/-- The degree-`0` orthogonal projection of a mean-zero `L²` function vanishes. -/
theorem starProjection_sphericalHarmonic_zero_eq_zero
    {f : Lp ℝ 2 (uniformSphereMeasure (EuclideanSpace ℝ σ))}
    (hf : ∫ θ, f θ ∂uniformSphereMeasure (EuclideanSpace ℝ σ) = 0) :
    (sphericalHarmonicLpSubmodule σ 0).starProjection f = 0 := by
  rw [Submodule.starProjection_apply_eq_zero_iff]
  intro w hw
  rcases mem_sphericalHarmonicLpSubmodule_iff.mp hw with ⟨Y, hY, rfl⟩
  rcases mem_sphericalHarmonicSubmodule_iff.mp hY with ⟨p, hp, rfl⟩
  have hp0 : p.IsHomogeneous 0 := (mem_harmonicSubmodule_iff.mp hp).1
  rw [← totalDegree_zero_iff_isHomogeneous, totalDegree_eq_zero_iff_eq_C] at hp0
  rw [L2.inner_def]
  have hae : (fun θ ↦ inner ℝ ((ContinuousMap.toLp 2
      (uniformSphereMeasure (EuclideanSpace ℝ σ)) ℝ (sphereEval p)) θ) (f θ)) =ᵐ[
        uniformSphereMeasure (EuclideanSpace ℝ σ)] fun θ ↦ p.coeff 0 * f θ := by
    filter_upwards [(sphereEval p).coeFn_toLp (p := 2) (𝕜 := ℝ)
        (uniformSphereMeasure (EuclideanSpace ℝ σ))]
      with θ hθ
    rw [hθ, sphereEval_apply]
    simp only [Algebra.algebraMap_self, RingHom.id_apply]
    have hev : eval (fun i ↦ θ.val i) p = p.coeff 0 := by
      conv_lhs => rw [hp0]
      exact eval_C _
    rw [hev, RCLike.inner_apply, starRingEnd_apply, star_trivial, mul_comm]
  rw [integral_congr_ae hae, integral_const_mul, hf, mul_zero]

end HarmonicProjection

/-! ### Section 3: Exact dimension formulas and the contraction ratio bound -/

section Dimensions

variable {σ : Type*} [Fintype σ]

/-- Exact binomial identity `(d - 2 + k) * finrank (harmonicSubmodule σ ℝ k) =
(d - 2 + 2k) * C(d + k - 2, d - 2)` for `d = Fintype.card σ ≥ 2` and `k ≥ 1`. -/
theorem finrank_harmonicSubmodule_mul_eq {k : ℕ} (hd : 2 ≤ Fintype.card σ) (hk : 1 ≤ k) :
    (Fintype.card σ - 2 + k) * Module.finrank ℝ (harmonicSubmodule σ ℝ k) =
      (Fintype.card σ - 2 + 2 * k) * (Fintype.card σ + k - 2).choose (Fintype.card σ - 2) := by
  have : Nonempty σ := Fintype.card_pos_iff.mp (by omega)
  obtain ⟨m, hm⟩ : ∃ m, Fintype.card σ = m + 2 := ⟨Fintype.card σ - 2, by omega⟩
  cases k with
  | zero => omega
  | succ k' =>
    cases k' with
    | zero =>
      rw [finrank_harmonicSubmodule_of_le_one le_rfl, hm, Nat.multichoose_one_right]
      have h1 : m + 2 - 2 = m := by omega
      have h2 : m + 2 + 1 - 2 = m + 1 := by omega
      rw [h1, h2, Nat.choose_succ_self_right]; ring
    | succ e =>
      rw [finrank_harmonicSubmodule_add_two e, hm, Nat.multichoose_eq, Nat.multichoose_eq]
      have h1 : m + 2 - 2 = m := by omega
      have h2 : m + 2 + (e + 2) - 2 = m + e + 2 := by omega
      have h3 : m + 2 + (e + 2) - 1 = m + e + 3 := by omega
      have h4 : m + 2 + e - 1 = m + e + 1 := by omega
      rw [h1, h2, h3, h4]
      have hsym : (m + e + 2).choose m = (m + e + 2).choose (e + 2) := by
        rw [← Nat.choose_symm (show m ≤ m + e + 2 by omega),
          show m + e + 2 - m = e + 2 by omega]
      rw [hsym]
      have ha : (m + e + 3).choose (e + 2) * (m + 1) =
          (m + e + 2).choose (e + 2) * (m + e + 3) := by
        have hc := Nat.add_one_mul_choose_eq (m + e + 2) m
        have h6 : (m + e + 3).choose (m + 1) = (m + e + 3).choose (e + 2) := by
          rw [← Nat.choose_symm (show m + 1 ≤ m + e + 3 by omega),
            show m + e + 3 - (m + 1) = e + 2 by omega]
        rw [hsym, h6] at hc; linarith
      have t1 : (m + e + 1).choose e * (m + 1) = (m + e + 1).choose (e + 1) * (e + 1) := by
        have := Nat.choose_succ_right_eq (m + e + 1) e
        rw [show m + e + 1 - e = m + 1 by omega] at this
        linarith
      have t2 : (m + e + 1).choose (e + 1) * (m + e + 2) =
          (m + e + 2).choose (e + 2) * (e + 2) := by
        linarith [Nat.add_one_mul_choose_eq (m + e + 1) (e + 1)]
      have hle : (m + e + 1).choose e ≤ (m + e + 3).choose (e + 2) :=
        ((Nat.choose_succ_succ (m + e + 1) e).symm ▸ Nat.le_add_right _ _).trans
          ((Nat.choose_succ_succ (m + e + 2) (e + 1)).symm ▸ Nat.le_add_right _ _)
      zify [hle] at ha t1 t2 ⊢
      have hpos : (m + 1 : ℤ) ≠ 0 := by positivity
      apply mul_right_cancel₀ hpos
      linear_combination (m + e + 2 : ℤ) * ha - t2 * (e + 1 : ℤ) - (m + e + 2 : ℤ) * t1

/-- **Exact real dimension formula for spherical harmonics** (`d = Fintype.card σ ≥ 2`, `k ≥ 1`):
`dim S_k = ((d - 2 + 2k) / (d - 2 + k)) * C(d + k - 2, d - 2)`. -/
theorem finrank_sphericalHarmonicSubmodule_eq {k : ℕ}
    (hd : 2 ≤ Fintype.card σ) (hk : 1 ≤ k) :
    (Module.finrank ℝ (sphericalHarmonicSubmodule σ k) : ℝ) =
      (((Fintype.card σ - 2 + 2 * k : ℕ) : ℝ) / ((Fintype.card σ - 2 + k : ℕ) : ℝ)) *
        (((Fintype.card σ + k - 2).choose (Fintype.card σ - 2) : ℕ) : ℝ) := by
  have : Nonempty σ := Fintype.card_pos_iff.mp (by omega)
  rw [finrank_sphericalHarmonicSubmodule]
  have hden : ((Fintype.card σ - 2 + k : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [div_mul_eq_mul_div, eq_div_iff hden, mul_comm]
  exact_mod_cast finrank_harmonicSubmodule_mul_eq (σ := σ) hd hk

/-- A harmonic polynomial of degree `k` is symmetric in variable `i` (`p(π_{e_i} x) = p(x)`) if
and only if every monomial in `p` has even exponent in variable `i`. -/
private lemma linearSubst_single_neg_eq_self_iff [DecidableEq σ] (i : σ)
    (p : MvPolynomial σ ℝ) :
    linearSubst (Matrix.diagonal fun j : σ ↦ if j = i then (-1 : ℝ) else 1) p = p ↔
      ∀ s : σ →₀ ℕ, Odd (s i) → p.coeff s = 0 := by
  let v : σ → ℝ := fun j ↦ if j = i then (-1 : ℝ) else 1
  have hprod (s : σ →₀ ℕ) : (s.prod fun j k ↦ v j ^ k) = (-1 : ℝ) ^ (s i) := by
    rw [Finsupp.prod]
    by_cases hi : i ∈ s.support
    · rw [Finset.prod_eq_single i (fun j _ hj ↦ by simp [v, hj]) (fun h ↦ (h hi).elim)]
      simp [v]
    · have hsi : s i = 0 := Finsupp.notMem_support_iff.mp hi
      rw [hsi, pow_zero]
      exact Finset.prod_eq_one fun j hj ↦ by
        have hji : j ≠ i := fun h ↦ hi (h ▸ hj)
        simp [v, hji]
  have hcoeff (s : σ →₀ ℕ) : (linearSubst (Matrix.diagonal v) p).coeff s =
      (-1 : ℝ) ^ (s i) * p.coeff s := by
    rw [linearSubst_diagonal, coeff_rescale, hprod]
  constructor
  · intro hp s hs
    have h := congrArg (fun q : MvPolynomial σ ℝ ↦ q.coeff s) hp
    rw [hcoeff, hs.neg_one_pow] at h
    linarith
  · intro hs
    ext s
    rw [hcoeff]
    rcases Nat.even_or_odd (s i) with he | ho
    · rw [he.neg_one_pow, one_mul]
    · rw [hs s ho, mul_zero]

/-- Reflection across `(ℝ ∙ e_i)ᗮ` flips the `i`-th coordinate and fixes all other
coordinates. -/
private lemma reflection_single_apply [DecidableEq σ] (i : σ)
    (x : EuclideanSpace ℝ σ) (j : σ) :
    ((ℝ ∙ EuclideanSpace.single i (1 : ℝ))ᗮ.reflection x) j =
      (if j = i then (-1 : ℝ) else 1) * x j := by
  rw [Submodule.reflection_orthogonal_apply, Submodule.reflection_singleton_apply]
  have hnorm : ‖EuclideanSpace.single i (1 : ℝ)‖ = 1 := by simp
  have hinner : ⟪EuclideanSpace.single i (1 : ℝ), x⟫ = x i := by
    simp [EuclideanSpace.inner_single_left]
  rw [hnorm, hinner]
  have hcoord : (EuclideanSpace.single i (1 : ℝ)).ofLp j = if j = i then 1 else 0 := by
    simp [EuclideanSpace.single]
  simp only [PiLp.neg_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, hcoord]
  split_ifs with hji
  · subst hji; norm_num; ring
  · norm_num

/-- Polynomial subspace of degree-`k` harmonic polynomials even in coordinate `i`. -/
private def harmonicEvenSubmodule (k : ℕ) (i : σ) :
    Submodule ℝ (MvPolynomial σ ℝ) :=
  harmonicSubmodule σ ℝ k ⊓
    restrictSupport ℝ {s : σ →₀ ℕ | Even (s i)}

private lemma mem_harmonicEvenSubmodule_iff {k : ℕ} {i : σ}
    {p : MvPolynomial σ ℝ} :
    p ∈ harmonicEvenSubmodule k i ↔
      p ∈ harmonicSubmodule σ ℝ k ∧ ∀ s : σ →₀ ℕ, Odd (s i) → p.coeff s = 0 := by
  rw [harmonicEvenSubmodule, Submodule.mem_inf, mem_restrictSupport_iff]
  constructor
  · rintro ⟨hp, hsupp⟩
    refine ⟨hp, fun s hs ↦ ?_⟩
    by_contra hne
    have hev : Even (s i) := hsupp (mem_support_iff.mpr hne)
    exact (Nat.not_even_iff_odd.mpr hs) hev
  · rintro ⟨hp, hodd⟩
    refine ⟨hp, fun s hs ↦ ?_⟩
    rcases Nat.even_or_odd (s i) with he | ho
    · exact he
    · exact ((mem_support_iff.mp hs) (hodd s ho)).elim

/-- Exact dimension of `harmonicEvenSubmodule k i`: when `d = Fintype.card σ ≥ 2`, the space of
degree-`k` harmonic polynomials even in coordinate `i` has dimension `C(d + k - 2, d - 2)`. -/
private lemma finrank_harmonicEvenSubmodule (i : σ) (hd : 2 ≤ Fintype.card σ)
    (k : ℕ) :
    Module.finrank ℝ (harmonicEvenSubmodule (σ := σ) k i) =
      (Fintype.card σ + k - 2).choose (Fintype.card σ - 2) := by
  classical
  have : Nonempty σ := Fintype.card_pos_iff.mp (by omega)
  let σ' := {j : σ // j ≠ i}
  have hcard' : Fintype.card σ' = Fintype.card σ - 1 := by
    rw [Fintype.card_subtype_compl, Fintype.card_unique (α := {x : σ // x = i})]
  let E (m : ℕ) : Submodule ℝ (MvPolynomial σ ℝ) :=
    homogeneousSubmodule σ ℝ m ⊓ restrictSupport ℝ {s : σ →₀ ℕ | Even (s i)}
  have hfinE (m : ℕ) : Module.finrank ℝ (E m) =
      ∑ r ∈ Finset.range (m / 2 + 1), (Fintype.card σ - 1).multichoose (m - 2 * r) := by
    have hE_eq : E m = restrictSupport ℝ {s : σ →₀ ℕ | s.degree = m ∧ Even (s i)} := by
      ext p
      simp only [E, Submodule.mem_inf, mem_homogeneousSubmodule, mem_restrictSupport_iff,
        IsHomogeneous]
      constructor
      · rintro ⟨hp1, hp2⟩ s hs
        exact ⟨by
          have := hp1 (mem_support_iff.mp hs)
          rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (fun _ ↦ by simp)] at this
          simpa [Finsupp.degree_eq_sum] using this, hp2 hs⟩
      · intro h
        refine ⟨fun s hs ↦ ?_, fun s hs ↦ (h hs).2⟩
        have hdeg := (h (mem_support_iff.mpr hs)).1
        rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (fun _ ↦ by simp)]
        simpa [Finsupp.degree_eq_sum] using hdeg
    rw [hE_eq, Module.finrank_eq_nat_card_basis (basisRestrictSupport ℝ _)]
    let emb : σ' ↪ σ := Function.Embedding.subtype fun j : σ ↦ j ≠ i
    have hi_notMem : i ∉ Set.range emb := by
      rintro ⟨⟨j, hj⟩, hji⟩; exact hj hji
    let fibMap (r : ℕ) : (σ' →₀ ℕ) ↪ (σ →₀ ℕ) :=
      ⟨fun t ↦ Finsupp.single i (2 * r) + t.embDomain emb,
        fun t₁ t₂ h ↦ by
          have h' := add_left_cancel h
          ext j
          have := DFunLike.congr_fun h' (emb j)
          simpa [Finsupp.embDomain_apply_self] using this⟩
    have hfibMap_apply (r : ℕ) (t : σ' →₀ ℕ) :
        fibMap r t = Finsupp.single i (2 * r) + t.embDomain emb := rfl
    have hfibMap_i (r : ℕ) (t : σ' →₀ ℕ) : (fibMap r t) i = 2 * r := by
      rw [hfibMap_apply, add_apply, Finsupp.single_eq_same,
        Finsupp.embDomain_of_notMem_range emb t i hi_notMem, add_zero]
    let fib (r : ℕ) : Finset (σ →₀ ℕ) :=
      (Finset.univ : Finset σ').finsuppAntidiag (m - 2 * r) |>.map (fibMap r)
    have hset : ({s : σ →₀ ℕ | s.degree = m ∧ Even (s i)} : Set (σ →₀ ℕ)) =
        ↑((Finset.range (m / 2 + 1)).biUnion fib) := by
      ext s
      simp only [Set.mem_ofPred_eq, Finset.mem_coe, Finset.mem_biUnion, Finset.mem_range,
        Finset.mem_map, Finset.mem_finsuppAntidiag, fib]
      constructor
      · rintro ⟨hdeg, ⟨r, hr⟩⟩
        have hsi : s i = 2 * r := by omega
        have hle : 2 * r ≤ m := by
          rw [← hsi, ← hdeg, Finsupp.degree_eq_sum]
          exact Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)
        refine ⟨r, by omega, s.comapDomain Subtype.val Subtype.val_injective.injOn,
          ⟨?_, ?_⟩, ?_⟩
        · have hsum : ∑ j : σ', s j.val = s.degree - s i := by
            rw [Finsupp.degree_eq_sum]
            have hpart := Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset σ)
              (fun j ↦ j = i) (fun j ↦ s j)
            have h1 : ∑ j ∈ Finset.univ.filter (fun j : σ ↦ j = i), s j = s i := by
              rw [Finset.sum_filter, Finset.sum_ite_eq']
              simp
            have h2 : ∑ j ∈ Finset.univ.filter (fun j : σ ↦ ¬ j = i), s j =
                ∑ j : σ', s j.val :=
              Finset.sum_subtype (Finset.univ.filter fun j : σ ↦ ¬ j = i)
                (p := fun j : σ ↦ j ≠ i) (fun j ↦ by simp) (fun j ↦ s j)
            omega
          change ∑ j : σ', (s.comapDomain Subtype.val Subtype.val_injective.injOn) j =
            m - 2 * r
          simpa [Finsupp.comapDomain_apply, hdeg, hsi] using hsum
        · intro j _; exact Finset.mem_univ j
        · ext j
          rw [hfibMap_apply, add_apply]
          by_cases hji : j = i
          · subst hji
            rw [Finsupp.single_eq_same, hsi,
              Finsupp.embDomain_of_notMem_range emb _ j hi_notMem, add_zero]
          · simp only [Finsupp.single_apply, hji, ↓reduceIte, zero_add]
            change (Finsupp.embDomain emb
              (s.comapDomain Subtype.val Subtype.val_injective.injOn)) (emb ⟨j, hji⟩) = s j
            rw [Finsupp.embDomain_apply_self, Finsupp.comapDomain_apply]
      · rintro ⟨r, hr, t, ⟨htsum, _⟩, rfl⟩
        refine ⟨?_, ⟨r, by rw [hfibMap_i]; omega⟩⟩
        rw [Finsupp.degree_eq_sum]
        have hsum_add : (∑ j : σ, (fibMap r t) j) =
            (∑ j : σ, Finsupp.single i (2 * r) j) + ∑ j : σ, (t.embDomain emb) j := by
          simp only [hfibMap_apply, add_apply, Finset.sum_add_distrib]
        have hsum1 : ∑ j : σ, Finsupp.single i (2 * r) j = 2 * r := by
          simp [Finsupp.single_apply]
        have hsum2 : ∑ j : σ, (t.embDomain emb) j = m - 2 * r := by
          have h1 : (t.embDomain emb).sum (fun _ a ↦ a) = ∑ j : σ, (t.embDomain emb) j :=
            Finsupp.sum_fintype _ _ (fun _ ↦ rfl)
          have h2 : t.sum (fun _ a ↦ a) = ∑ j : σ', t j :=
            Finsupp.sum_fintype _ _ (fun _ ↦ rfl)
          rw [← h1, Finsupp.sum_embDomain, h2]
          exact htsum
        rw [hsum_add, hsum1, hsum2]; omega
    rw [hset, Nat.card_coe_set_eq, Set.ncard_coe_finset, Finset.card_biUnion]
    · refine Finset.sum_congr rfl fun r _ ↦ ?_
      rw [Finset.card_map, Finset.card_finsuppAntidiag_nat_eq_multichoose, Finset.card_univ,
        hcard']
    · intro r₁ _ r₂ _ hne
      refine Finset.disjoint_left.mpr fun s hs₁ hs₂ ↦ hne ?_
      rcases Finset.mem_map.mp hs₁ with ⟨t₁, _, rfl⟩
      rcases Finset.mem_map.mp hs₂ with ⟨t₂, _, hEq⟩
      have h1 := congrArg (fun f : σ →₀ ℕ ↦ f i) hEq
      rw [hfibMap_i, hfibMap_i] at h1
      omega
  let D : Matrix σ σ ℝ := Matrix.diagonal fun j : σ ↦ if j = i then (-1 : ℝ) else 1
  have hDD : D * Dᵀ = 1 := by
    ext a b
    simp only [D, Matrix.diagonal_transpose, Matrix.diagonal_mul_diagonal, Matrix.diagonal_apply,
      Matrix.one_apply]
    split_ifs <;> norm_num
  have hDD' : Dᵀ * D = 1 := by simpa [D, Matrix.diagonal_transpose] using hDD
  have hD_normSq : linearSubst D (normSq σ ℝ) = normSq σ ℝ :=
    linearSubst_normSq_of_transpose_mul_eq_one hDD'
  have hEven_normSq (q : MvPolynomial σ ℝ)
      (hq : ∀ s : σ →₀ ℕ, Odd (s i) → q.coeff s = 0) :
      ∀ s : σ →₀ ℕ, Odd (s i) → (normSq σ ℝ * q).coeff s = 0 := by
    rw [← linearSubst_single_neg_eq_self_iff] at hq ⊢
    change linearSubst D (normSq σ ℝ * q) = normSq σ ℝ * q
    rw [map_mul, hD_normSq, hq]
  rcases lt_or_ge k 2 with hk2 | hk2
  · have hEq : harmonicEvenSubmodule (σ := σ) k i = E k := by
      rw [harmonicEvenSubmodule, harmonicSubmodule_eq_of_le_one (by omega)]
    rw [hEq, hfinE, show k / 2 + 1 = 1 by omega, Finset.sum_range_one, mul_zero, Nat.sub_zero,
      Nat.multichoose_eq]
    have h1 : Fintype.card σ - 1 + k - 1 = Fintype.card σ + k - 2 := by omega
    rw [h1, ← Nat.choose_symm (show Fintype.card σ - 2 ≤ Fintype.card σ + k - 2 by omega),
      show Fintype.card σ + k - 2 - (Fintype.card σ - 2) = k by omega]
  · obtain ⟨e, rfl⟩ : ∃ e, k = e + 2 := ⟨k - 2, by omega⟩
    have hsup : harmonicEvenSubmodule (σ := σ) (e + 2) i ⊔
        (E e).map (LinearMap.mulLeft ℝ (normSq σ ℝ)) = E (e + 2) := by
      refine le_antisymm (sup_le ?_ ?_) ?_
      · exact inf_le_inf_right _ (harmonicSubmodule_le_homogeneousSubmodule (e + 2))
      · rintro _ ⟨q, hq, rfl⟩
        refine ⟨by simpa [add_comm] using (isHomogeneous_normSq σ ℝ).mul hq.1, ?_⟩
        change normSq σ ℝ * q ∈ restrictSupport ℝ {s : σ →₀ ℕ | Even (s i)}
        rw [mem_restrictSupport_iff]
        intro s hs
        rcases Nat.even_or_odd (s i) with he | ho
        · exact he
        · have hqodd : ∀ t : σ →₀ ℕ, Odd (t i) → q.coeff t = 0 := fun t ht ↦ by
            by_contra hne
            have hq2 : q ∈ restrictSupport ℝ {s : σ →₀ ℕ | Even (s i)} := hq.2
            rw [mem_restrictSupport_iff] at hq2
            exact (Nat.not_even_iff_odd.mpr ht) (hq2 (mem_support_iff.mpr hne))
          exact ((mem_support_iff.mp hs) (hEven_normSq q hqodd s ho)).elim
      · intro p hp
        have hpmem : p ∈ harmonicSubmodule σ ℝ (e + 2) ⊔
            (homogeneousSubmodule σ ℝ e).map (LinearMap.mulLeft ℝ (normSq σ ℝ)) := by
          rw [harmonicSubmodule_sup_map_mulLeft_normSq]; exact hp.1
        rcases Submodule.mem_sup.mp hpmem with ⟨h, hh, _, ⟨q, hq, rfl⟩, hadd⟩
        have hDp : linearSubst D p = p :=
          (linearSubst_single_neg_eq_self_iff i p).mpr fun s hs ↦ by
            by_contra hne
            have hp2 : p ∈ restrictSupport ℝ {s : σ →₀ ℕ | Even (s i)} := hp.2
            rw [mem_restrictSupport_iff] at hp2
            exact (Nat.not_even_iff_odd.mpr hs) (hp2 (mem_support_iff.mpr hne))
        have hdiff : linearSubst D h - h = -(normSq σ ℝ * (linearSubst D q - q)) := by
          have h1 := congrArg (linearSubst D) hadd
          simp only [map_add, map_mul, LinearMap.mulLeft_apply, hD_normSq, hDp] at h1
          have h2 : linearSubst D h + normSq σ ℝ * linearSubst D q = h + normSq σ ℝ * q := by
            rw [h1, ← hadd]; simp
          linear_combination h2
        have hmem_ker : linearSubst D h - h ∈
            LinearMap.ker (laplacian (σ := σ) (R := ℝ)) := by
          rw [LinearMap.mem_ker, map_sub, laplacian_linearSubst_of_mul_transpose_eq_one hDD,
            (mem_harmonicSubmodule_iff.mp hh).2, map_zero, sub_zero]
        have hmem_img : linearSubst D h - h ∈
            (homogeneousSubmodule σ ℝ e).map (LinearMap.mulLeft ℝ (normSq σ ℝ)) := by
          refine ⟨-(linearSubst D q - q), Submodule.neg_mem _ (Submodule.sub_mem _
            (hq.linearSubst D) hq), ?_⟩
          rw [LinearMap.mulLeft_apply, mul_neg, hdiff]
        have hzero : linearSubst D h - h = 0 :=
          Submodule.disjoint_def.mp disjoint_ker_laplacian_range_mulLeft_normSq _
            hmem_ker (let ⟨q', _, hq'⟩ := hmem_img; ⟨q', hq'⟩)
        have hDh : linearSubst D h = h := sub_eq_zero.mp hzero
        have hDq : linearSubst D q = q := by
          rw [hzero] at hdiff
          have hmul0 : normSq σ ℝ * (linearSubst D q - q) = 0 := by
            rw [← neg_eq_zero]; exact hdiff.symm
          exact sub_eq_zero.mp ((mul_eq_zero.mp hmul0).resolve_left (normSq_ne_zero σ ℝ))
        refine Submodule.mem_sup.mpr ⟨h, ?_, normSq σ ℝ * q, ⟨q, ⟨hq, ?_⟩, rfl⟩, hadd⟩
        · exact mem_harmonicEvenSubmodule_iff.mpr
            ⟨hh, (linearSubst_single_neg_eq_self_iff i h).mp hDh⟩
        · change q ∈ restrictSupport ℝ {s : σ →₀ ℕ | Even (s i)}
          rw [mem_restrictSupport_iff]
          intro s hs
          rcases Nat.even_or_odd (s i) with he | ho
          · exact he
          · exact ((mem_support_iff.mp hs)
              ((linearSubst_single_neg_eq_self_iff i q).mp hDq s ho)).elim
    have hdisj : Disjoint (harmonicEvenSubmodule (σ := σ) (e + 2) i)
        ((E e).map (LinearMap.mulLeft ℝ (normSq σ ℝ))) := by
      refine (disjoint_ker_laplacian_range_mulLeft_normSq (σ := σ) (R := ℝ)).mono ?_ ?_
      · intro p hp
        exact LinearMap.mem_ker.mpr (mem_harmonicSubmodule_iff.mp hp.1).2
      · rintro _ ⟨q, _, rfl⟩
        exact LinearMap.mem_range_self _ q
    have hfinE_fin (m : ℕ) : FiniteDimensional ℝ (E m) :=
      Submodule.finiteDimensional_of_le (inf_le_left : E m ≤ homogeneousSubmodule σ ℝ m)
    have hfinH_fin : FiniteDimensional ℝ (harmonicEvenSubmodule (σ := σ) (e + 2) i) :=
      Submodule.finiteDimensional_of_le
        (inf_le_left.trans (harmonicSubmodule_le_homogeneousSubmodule _))
    have hinj : Function.Injective (LinearMap.mulLeft ℝ (normSq σ ℝ)) :=
      mul_right_injective₀ (normSq_ne_zero σ ℝ)
    have hsum_dim := Submodule.finrank_sup_add_finrank_inf_eq
      (harmonicEvenSubmodule (σ := σ) (e + 2) i)
      ((E e).map (LinearMap.mulLeft ℝ (normSq σ ℝ)))
    rw [hsup, hdisj.eq_bot, _root_.finrank_bot, add_zero,
      ← (Submodule.equivMapOfInjective _ hinj _).finrank_eq] at hsum_dim
    have hE_diff : Module.finrank ℝ (E (e + 2)) =
        (Fintype.card σ - 1).multichoose (e + 2) + Module.finrank ℝ (E e) := by
      rw [hfinE (e + 2), hfinE e]
      have hdiv : (e + 2) / 2 + 1 = (e / 2 + 1) + 1 := by omega
      rw [hdiv, Finset.sum_range_succ', mul_zero, Nat.sub_zero, add_comm]
      congr 1
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      congr 1; omega
    have hres : Module.finrank ℝ (harmonicEvenSubmodule (σ := σ) (e + 2) i) =
        (Fintype.card σ - 1).multichoose (e + 2) := by omega
    rw [hres, Nat.multichoose_eq]
    have h1 : Fintype.card σ - 1 + (e + 2) - 1 = Fintype.card σ + (e + 2) - 2 := by omega
    have h2 : Fintype.card σ - 2 ≤ Fintype.card σ + (e + 2) - 2 := by omega
    have h3 : Fintype.card σ + (e + 2) - 2 - (Fintype.card σ - 2) = e + 2 := by omega
    rw [h1, ← Nat.choose_symm h2, h3]

/-- **Exact dimension of the reflection-symmetric subspace** for a standard basis vector `e_i`:
`dim S_k^{e_i} = C(d + k - 2, d - 2)` for `d = Fintype.card σ ≥ 2` and every `k : ℕ`. -/
theorem finrank_sphericalHarmonicReflectionSubmodule [DecidableEq σ] [Nonempty σ] (i : σ)
    (hd : 2 ≤ Fintype.card σ) (k : ℕ) :
    Module.finrank ℝ (sphericalHarmonicReflectionSubmodule σ k (EuclideanSpace.single i 1)) =
      (Fintype.card σ + k - 2).choose (Fintype.card σ - 2) := by
  let e_i : EuclideanSpace ℝ σ := EuclideanSpace.single i 1
  let toFun : harmonicEvenSubmodule (σ := σ) k i →ₗ[ℝ]
      sphericalHarmonicReflectionSubmodule σ k e_i :=
    { toFun := fun p ↦
        ⟨sphericalHarmonicEquivLp k
            ⟨sphereEval p.val, sphereEval_mem_sphericalHarmonicSubmodule p.property.1⟩,
          by
            rw [mem_sphericalHarmonicReflectionSubmodule_iff_pullback,
              coe_sphericalHarmonicEquivLp_apply, spherePullbackLp_toLp]
            congr 1
            ext θ
            simp only [spherePullback_apply, sphereEval_apply, Algebra.algebraMap_self,
              RingHom.id_apply, LinearIsometryEquiv.coe_unitSphereEquiv_apply]
            have hp_eq := (linearSubst_single_neg_eq_self_iff i p.val).mpr
              (mem_harmonicEvenSubmodule_iff.mp p.property).2
            have hvec : (fun j ↦ ((ℝ ∙ e_i)ᗮ.reflection θ.val) j) =
                (Matrix.diagonal fun j : σ ↦ if j = i then (-1 : ℝ) else 1) *ᵥ
                  (fun j ↦ θ.val j) := by
              ext j
              rw [reflection_single_apply i θ.val j, Matrix.mulVec_diagonal]
            rw [hvec, ← eval_linearSubst, hp_eq]⟩
      map_add' := fun p q ↦ Subtype.ext (Subtype.ext (by simp))
      map_smul' := fun c p ↦ Subtype.ext (Subtype.ext (by simp)) }
  have hbij : Function.Bijective toFun := by
    refine ⟨?_, ?_⟩
    · intro p q hpq
      have h1 : (sphericalHarmonicEquivLp k
          ⟨sphereEval p.val, sphereEval_mem_sphericalHarmonicSubmodule p.property.1⟩ : _) =
          sphericalHarmonicEquivLp k
          ⟨sphereEval q.val, sphereEval_mem_sphericalHarmonicSubmodule q.property.1⟩ :=
        congrArg Subtype.val hpq
      have h2 : sphereEval p.val = sphereEval q.val :=
        congrArg Subtype.val ((sphericalHarmonicEquivLp k).injective h1)
      exact Subtype.ext (((mem_harmonicSubmodule_iff.mp p.property.1).1.sphereEval_inj
        (mem_harmonicSubmodule_iff.mp q.property.1).1).mp h2)
    · rintro ⟨f, hf⟩
      obtain ⟨Y, hYf⟩ := (sphericalHarmonicEquivLp k).surjective f
      rcases mem_sphericalHarmonicSubmodule_iff.mp Y.property with ⟨p, hp, hYp⟩
      have hfix : spherePullback (ℝ ∙ e_i)ᗮ.reflection (sphereEval p) = sphereEval p := by
        have hlp := mem_sphericalHarmonicReflectionSubmodule_iff_pullback.mp hf
        rw [← hYf, coe_sphericalHarmonicEquivLp_apply, ← hYp, spherePullbackLp_toLp] at hlp
        exact ContinuousMap.toLp_injective (p := 2) (𝕜 := ℝ)
          (uniformSphereMeasure (EuclideanSpace ℝ σ)) hlp
      set D : Matrix σ σ ℝ := Matrix.diagonal fun j : σ ↦ if j = i then (-1 : ℝ) else 1
      have hDp_eval : sphereEval (linearSubst D p) = sphereEval p := by
        rw [← hfix]
        ext θ
        simp only [sphereEval_apply, spherePullback_apply, Algebra.algebraMap_self,
          RingHom.id_apply, LinearIsometryEquiv.coe_unitSphereEquiv_apply]
        have hvec : (fun j ↦ ((ℝ ∙ e_i)ᗮ.reflection θ.val) j) = D *ᵥ (fun j ↦ θ.val j) := by
          ext j; rw [reflection_single_apply i θ.val j, Matrix.mulVec_diagonal]
        rw [hvec, ← eval_linearSubst]
      have hDp : linearSubst D p = p :=
        (((mem_harmonicSubmodule_iff.mp hp).1.linearSubst D).sphereEval_inj
          (mem_harmonicSubmodule_iff.mp hp).1).mp hDp_eval
      refine ⟨⟨p, mem_harmonicEvenSubmodule_iff.mpr
        ⟨hp, (linearSubst_single_neg_eq_self_iff i p).mp hDp⟩⟩, Subtype.ext ?_⟩
      change sphericalHarmonicEquivLp k
          ⟨sphereEval p, sphereEval_mem_sphericalHarmonicSubmodule hp⟩ = f
      rw [← hYf]; congr 1; exact Subtype.ext hYp
  rw [← (LinearEquiv.ofBijective toFun hbij).finrank_eq]
  exact finrank_harmonicEvenSubmodule i hd k

/-- Exact contraction ratio for a basis vector:
`dim S_k^{e_i} / dim S_k = (d - 2 + k) / (d - 2 + 2k)` for `d = Fintype.card σ ≥ 2`, `k ≥ 1`. -/
theorem finrank_sphericalHarmonicReflectionSubmodule_div_eq [DecidableEq σ] [Nonempty σ] (i : σ)
    {k : ℕ} (hd : 2 ≤ Fintype.card σ) (hk : 1 ≤ k) :
    (Module.finrank ℝ
        (sphericalHarmonicReflectionSubmodule σ k (EuclideanSpace.single i 1)) : ℝ) /
      (Module.finrank ℝ (sphericalHarmonicSubmodule σ k) : ℝ) =
      ((Fintype.card σ - 2 + k : ℕ) : ℝ) / ((Fintype.card σ - 2 + 2 * k : ℕ) : ℝ) := by
  rw [finrank_sphericalHarmonicReflectionSubmodule i hd k,
    finrank_sphericalHarmonicSubmodule_eq (σ := σ) hd hk]
  have hchoose_pos : (0 : ℝ) < ((Fintype.card σ + k - 2).choose (Fintype.card σ - 2) : ℝ) :=
    Nat.cast_pos.mpr (Nat.choose_pos (by omega))
  have h1 : ((Fintype.card σ - 2 + k : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have h2 : ((Fintype.card σ - 2 + 2 * k : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  field_simp

/-- **Sharp contraction ratio upper bound**: for `d ≥ 2` and `k ≥ 1`,
`(d - 2 + k) / (d - 2 + 2k) ≤ (d - 1) / d`, with equality at `k = 1`. -/
theorem sphericalHarmonicContractionRatio_le {d k : ℕ} (hd : 2 ≤ d) (hk : 1 ≤ k) :
    ((d - 2 + k : ℕ) : ℝ) / ((d - 2 + 2 * k : ℕ) : ℝ) ≤ ((d : ℝ) - 1) / (d : ℝ) := by
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr (by omega)
  have hden_pos : (0 : ℝ) < ((d - 2 + 2 * k : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  rw [div_le_div_iff₀ hden_pos hd_pos]
  have hsub : ((d - 2 : ℕ) : ℝ) = (d : ℝ) - 2 := by
    rw [Nat.cast_sub hd]; norm_num
  have hcast1 : ((d - 2 + k : ℕ) : ℝ) = (d : ℝ) - 2 + (k : ℝ) := by
    push_cast; rw [hsub]
  have hcast2 : ((d - 2 + 2 * k : ℕ) : ℝ) = (d : ℝ) - 2 + 2 * (k : ℝ) := by
    push_cast; rw [hsub]
  rw [hcast1, hcast2]
  have hk' : (1 : ℝ) ≤ k := Nat.one_le_cast.mpr hk
  have hd' : (2 : ℝ) ≤ d := by exact_mod_cast hd
  nlinarith

/-- **Dimension ratio bound**: for `d = Fintype.card σ ≥ 2` and `k ≥ 1`,
`dim S_k^{e_i} / dim S_k ≤ (d - 1) / d`. -/
theorem finrank_sphericalHarmonicReflectionSubmodule_div_le [DecidableEq σ] [Nonempty σ] (i : σ)
    {k : ℕ} (hd : 2 ≤ Fintype.card σ) (hk : 1 ≤ k) :
    (Module.finrank ℝ
        (sphericalHarmonicReflectionSubmodule σ k (EuclideanSpace.single i 1)) : ℝ) /
      (Module.finrank ℝ (sphericalHarmonicSubmodule σ k) : ℝ) ≤
      ((Fintype.card σ : ℝ) - 1) / (Fintype.card σ : ℝ) := by
  rw [finrank_sphericalHarmonicReflectionSubmodule_div_eq i hd hk]
  exact sphericalHarmonicContractionRatio_le hd hk

/-! ### Section 4: Low-dimensional non-vacuity and sharpness witnesses -/

/-- Witness in dimension `2` (`Fin 2`, degree `2`): `dim S_2 = 2` and `dim S_2^{e_0} = 1`. -/
theorem finrank_sphericalHarmonicReflectionSubmodule_fin_two_two :
    Module.finrank ℝ (sphericalHarmonicSubmodule (Fin 2) 2) = 2 ∧
    Module.finrank ℝ
      (sphericalHarmonicReflectionSubmodule (Fin 2) 2 (EuclideanSpace.single 0 1)) = 1 := by
  refine ⟨?_, ?_⟩
  · rw [finrank_sphericalHarmonicSubmodule, finrank_harmonicSubmodule_add_two 0]
    simp [Nat.multichoose_two]
  · rw [finrank_sphericalHarmonicReflectionSubmodule (σ := Fin 2) 0 (by simp) 2]
    simp

/-- Witness in dimension `3` (`Fin 3`, degree `2`): `dim S_2 = 5` and `dim S_2^{e_0} = 3`. -/
theorem finrank_sphericalHarmonicReflectionSubmodule_fin_three_two :
    Module.finrank ℝ (sphericalHarmonicSubmodule (Fin 3) 2) = 5 ∧
    Module.finrank ℝ
      (sphericalHarmonicReflectionSubmodule (Fin 3) 2 (EuclideanSpace.single 0 1)) = 3 := by
  refine ⟨?_, ?_⟩
  · rw [finrank_sphericalHarmonicSubmodule, finrank_harmonicSubmodule_add_two 0]
    simp only [Fintype.card_fin, zero_add, Nat.multichoose_eq, Nat.reduceAdd]
    decide
  · rw [finrank_sphericalHarmonicReflectionSubmodule (σ := Fin 3) 0 (by simp) 2]
    simp

/-- Positive and negative membership witnesses for `sphericalHarmonicReflectionSubmodule` on `S¹`:
`X 0 ^ 2 - X 1 ^ 2` is reflection-symmetric across `e_0ᗮ`, while `X 0` is anti-symmetric (not
symmetric) across `e_0ᗮ`. -/
theorem exists_mem_and_notMem_sphericalHarmonicReflectionSubmodule_fin_two :
    (∃ f : sphericalHarmonicLpSubmodule (Fin 2) 2,
      f ≠ 0 ∧ f ∈ sphericalHarmonicReflectionSubmodule (Fin 2) 2 (EuclideanSpace.single 0 1)) ∧
    (∃ g : sphericalHarmonicLpSubmodule (Fin 2) 1,
      g ∉ sphericalHarmonicReflectionSubmodule (Fin 2) 1 (EuclideanSpace.single 0 1)) := by
  constructor
  · let Y : sphericalHarmonicSubmodule (Fin 2) 2 :=
      ⟨sphereEval (X 0 ^ 2 - X 1 ^ 2 : MvPolynomial (Fin 2) ℝ),
        sphereEval_sub_sq_mem_sphericalHarmonicSubmodule_fin_two.1⟩
    refine ⟨sphericalHarmonicEquivLp 2 Y, ?_, ?_⟩
    · intro h0
      have hY0 : Y = 0 := (sphericalHarmonicEquivLp 2).injective (by simpa using h0)
      exact sphereEval_sub_sq_mem_sphericalHarmonicSubmodule_fin_two.2 (congrArg Subtype.val hY0)
    · rw [mem_sphericalHarmonicReflectionSubmodule_iff_pullback,
        coe_sphericalHarmonicEquivLp_apply, spherePullbackLp_toLp]
      congr 1
      refine ContinuousMap.ext fun θ ↦ ?_
      rw [spherePullback_apply]
      dsimp only [Y]
      rw [sphereEval_apply, sphereEval_apply]
      simp only [LinearIsometryEquiv.coe_unitSphereEquiv_apply, map_sub, map_pow, eval_X,
        Algebra.algebraMap_self, RingHom.id_apply]
      have h0 : ((ℝ ∙ EuclideanSpace.single (0 : Fin 2) (1 : ℝ))ᗮ.reflection θ.val) 0 =
          -θ.val 0 := by
        simp
      have h1 : ((ℝ ∙ EuclideanSpace.single (0 : Fin 2) (1 : ℝ))ᗮ.reflection θ.val) 1 =
          θ.val 1 := by
        simp
      rw [h0, h1, neg_sq]
  · let hX0 : (X 0 : MvPolynomial (Fin 2) ℝ) ∈ harmonicSubmodule (Fin 2) ℝ 1 :=
      mem_harmonicSubmodule_iff.mpr ⟨isHomogeneous_X ℝ 0, laplacian_X 0⟩
    let Z : sphericalHarmonicSubmodule (Fin 2) 1 :=
      ⟨sphereEval (X 0 : MvPolynomial (Fin 2) ℝ),
        sphereEval_mem_sphericalHarmonicSubmodule hX0⟩
    refine ⟨sphericalHarmonicEquivLp 1 Z, fun hmem ↦ ?_⟩
    rw [mem_sphericalHarmonicReflectionSubmodule_iff_pullback,
      coe_sphericalHarmonicEquivLp_apply, spherePullbackLp_toLp] at hmem
    have hcont := ContinuousMap.toLp_injective (p := 2) (𝕜 := ℝ)
      (uniformSphereMeasure (EuclideanSpace ℝ (Fin 2))) hmem
    let e0 : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 :=
      ⟨EuclideanSpace.single 0 1, by simp⟩
    have hev := congrArg (fun f : C(_, ℝ) ↦ f e0) hcont
    simp only [Z, spherePullback_apply, sphereEval_apply,
      LinearIsometryEquiv.coe_unitSphereEquiv_apply, eval_X] at hev
    have href : ((ℝ ∙ EuclideanSpace.single (0 : Fin 2) (1 : ℝ))ᗮ.reflection e0.val) 0 =
        -e0.val 0 := by
      simp
    rw [href] at hev
    simp [e0] at hev
    norm_num at hev

end Dimensions

end MvPolynomial
