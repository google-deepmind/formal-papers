module

public import PaperLib.Geometry.Manifold.PoissonManifold.Basic
public import PaperLib.Geometry.Manifold.PoissonManifold.Symplectic
public import Mathlib.LinearAlgebra.CrossProduct
public import TauCeti.Geometry.Manifold.ExtChartAt
public import TauCeti.LinearAlgebra.Matrix.CrossProduct

import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.LinearAlgebra.Dimension.Finrank
import TauCeti.Geometry.Manifold.SmoothEmbedding.Basic
import TauCeti.Geometry.Manifold.VectorBundle.Tangent.Basic

/-!
# Cross-Product Poisson Brackets in Dimension Three and General Two-Dimensional Brackets

Directional derivations on open subsets of real normed spaces, explicit 3D cross-product
brackets `V · (∇f × ∇g)`, and general 2D Poisson brackets `φ (∂₀ f ∂₁ g - ∂₁ f ∂₀ g)`:

1. **Open-subset derivations**: `EuclideanSpace.opensLineDerivation`, local evaluation
   `opensLineDerivation_eq_fderiv`, and commutativity `commute_opensLineDerivation`.
2. **3D calculus**: `opensPartialDeriv`, `opensGrad`, `opensVecComponent`, and `curlVec`.
3. **3D cross-product brackets**: `crossBracket`, alternating biderivation
   `isAlternatingBiderivation_crossBracket`, Schouten–Jacobiator
   `schoutenJacobiator_crossBracket`, Frobenius integrability `isPoissonBracket_crossBracket_iff`,
   Hamiltonian vector fields, Casimirs, and the rank-`0`/rank-`2` characteristic distribution.
4. **General 2D brackets**: `twoDimBracket`, unconditional Jacobi closure
   `isPoissonBracket_twoDimBracket`, and `hamiltonianVectorField_twoDimBracket_coord`.

## Main declarations

- `EuclideanSpace.opensLineDerivation`, `EuclideanSpace.opensLineDerivation_apply_apply`,
  `EuclideanSpace.opensLineDerivation_eq_fderiv`, `EuclideanSpace.commute_opensLineDerivation`,
  `EuclideanSpace.opensPartialDeriv`, `EuclideanSpace.opensGrad`,
  `EuclideanSpace.opensVecComponent`, `EuclideanSpace.curlVec`.
- `EuclideanSpace.crossBracket`, `EuclideanSpace.crossBracket_apply`,
  `EuclideanSpace.crossBracket_skewMat_mulVec`,
  `EuclideanSpace.isAlternatingBiderivation_crossBracket`,
  `EuclideanSpace.schoutenJacobiator_crossBracket`,
  `EuclideanSpace.isPoissonBracket_crossBracket_iff`,
  `EuclideanSpace.hamiltonianVectorField_crossBracket_coord`,
  `EuclideanSpace.mem_poissonCenter_crossBracket_iff`,
  `EuclideanSpace.characteristicDist_crossBracket_eq_bot`,
  `EuclideanSpace.finrank_characteristicDist_crossBracket_eq_two`.
- `EuclideanSpace.twoDimBracket`, `EuclideanSpace.twoDimBracket_apply`,
  `EuclideanSpace.isPoissonBracket_twoDimBracket`,
  `EuclideanSpace.hamiltonianVectorField_twoDimBracket_coord`.

## References

* Philip J. Morrison, Yoshifumi Kimura, *A Hamiltonian description of finite-time singularity in
  Euler's fluid equations*, arXiv:2011.10864 (2020) (source licensed under CC BY 4.0).
-/

public section

open Bundle Filter Manifold TauCeti
open scoped ContDiff Manifold Matrix Topology

namespace EuclideanSpace

/-! ### Open-subset directional derivations -/

section OpensLineDerivation

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

private lemma exists_contDiffOn_opens {U : TopologicalSpace.Opens E}
    (f : C^∞⟮𝓘(ℝ, E), U; ℝ⟯) (x₀ : U) :
    ∃ g : E → ℝ, ContDiffOn ℝ ∞ g (U : Set E) ∧ ∀ z : U, f z = g (z : E) := by
  refine ⟨(f : U → ℝ) ∘ (extChartAt 𝓘(ℝ, E) x₀).symm, ?_, fun z ↦ ?_⟩
  · have hmd : ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞
        ((f : U → ℝ) ∘ (extChartAt 𝓘(ℝ, E) x₀).symm) (extChartAt 𝓘(ℝ, E) x₀).target :=
      f.contMDiff.comp_contMDiffOn (contMDiffOn_extChartAt_symm x₀)
    rw [U.extChartAt_opens_target x₀] at hmd
    exact contMDiffOn_iff_contDiffOn.mp hmd
  · have hz : (z : E) ∈ (extChartAt 𝓘(ℝ, E) x₀).target := by
      rw [U.extChartAt_opens_target x₀]; exact z.property
    have hcoe : ((extChartAt 𝓘(ℝ, E) x₀).symm (z : E) : E) = (z : E) := by
      rw [U.coe_extChartAt_symm_apply x₀ hz, extChartAt_model_space_eq_id]; rfl
    exact congrArg f (Subtype.ext hcoe.symm)

private lemma mvfderiv_eq_fderiv_opens {U : TopologicalSpace.Opens E} (v : E)
    {f : C^∞⟮𝓘(ℝ, E), U; ℝ⟯} {g : E → ℝ} {x : U} (hg : DifferentiableAt ℝ g (x : E))
    (hfg : ∀ᶠ y in 𝓝 (x : E), ∃ hy : y ∈ U, f ⟨y, hy⟩ = g y) :
    mvfderiv 𝓘(ℝ, E) f x v = fderiv ℝ g (x : E) v := by
  have hev : (f : U → ℝ) =ᶠ[𝓝 x] g ∘ (Subtype.val : U → E) := by
    filter_upwards [continuousAt_subtypeVal.tendsto.eventually hfg] with y ⟨_, hy⟩; exact hy
  let vt : TangentSpace 𝓘(ℝ, E) x := v
  have h1 := mvfderiv_comp_apply_of_differentiableAt hg
    (contMDiff_subtypeVal.mdifferentiableAt one_ne_zero) vt
  rw [hev.mvfderiv_eq, h1, TauCeti.Manifold.mvfderiv_subtype_val_apply x vt]

private lemma contMDiff_mvfderiv_opens {U : TopologicalSpace.Opens E} (v : E)
    (f : C^∞⟮𝓘(ℝ, E), U; ℝ⟯) :
    ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ (fun x : U ↦ mvfderiv 𝓘(ℝ, E) f x v) := by
  intro x₀; obtain ⟨g, hg, hfg⟩ := exists_contDiffOn_opens f x₀
  have hga : ContDiffAt ℝ ∞ g (x₀ : E) := hg.contDiffAt (U.isOpen.mem_nhds x₀.property)
  have hdf : ContDiffAt ℝ ∞ (fun w : E ↦ fderiv ℝ g w v) (x₀ : E) :=
    (hga.fderiv_right (m := ∞) (by simp)).clm_apply contDiffAt_const
  refine (hdf.contMDiffAt.comp x₀ contMDiff_subtypeVal.contMDiffAt).congr_of_eventuallyEq ?_
  filter_upwards with z
  refine mvfderiv_eq_fderiv_opens v
    ((hg.contDiffAt (U.isOpen.mem_nhds z.property)).differentiableAt (by simp)) ?_
  filter_upwards [U.isOpen.mem_nhds z.property] with y hy; exact ⟨hy, hfg ⟨y, hy⟩⟩

/-- Directional derivation of smooth functions on an open subset `U ⊆ E` along `v : E`. -/
noncomputable def opensLineDerivation (U : TopologicalSpace.Opens E) (v : E) :
    Derivation ℝ C^∞⟮𝓘(ℝ, E), U; ℝ⟯ C^∞⟮𝓘(ℝ, E), U; ℝ⟯ :=
  Derivation.mk'
    { toFun := fun f ↦ ⟨fun x ↦ mvfderiv 𝓘(ℝ, E) f x v, contMDiff_mvfderiv_opens v f⟩
      map_add' := fun f g ↦ ContMDiffMap.ext fun x ↦ congr($(mvfderiv_add
        (f.contMDiff.mdifferentiable (by simp)).mdifferentiableAt
        (g.contMDiff.mdifferentiable (by simp)).mdifferentiableAt) v)
      map_smul' := fun r f ↦ ContMDiffMap.ext fun x ↦
        congr($(mvfderiv_const_smul_field (I := 𝓘(ℝ, E)) (⇑f) x r) v) }
    fun f g ↦ ContMDiffMap.ext fun x ↦ by
      change mvfderiv 𝓘(ℝ, E) (⇑f * ⇑g) x v =
        f x * mvfderiv 𝓘(ℝ, E) g x v + g x * mvfderiv 𝓘(ℝ, E) f x v
      exact congr($(mvfderiv_mul
        (f.contMDiff.mdifferentiable (by simp)).mdifferentiableAt
        (g.contMDiff.mdifferentiable (by simp)).mdifferentiableAt) v)

/-- Definitional formula for `opensLineDerivation U v f`. -/
theorem opensLineDerivation_def (U : TopologicalSpace.Opens E) (v : E)
    (f : C^∞⟮𝓘(ℝ, E), U; ℝ⟯) :
    ⇑(opensLineDerivation U v f) = fun x : U ↦ mvfderiv 𝓘(ℝ, E) f x v := by rfl

/-- Pointwise evaluation of `opensLineDerivation U v f x` equals `mvfderiv 𝓘(ℝ, E) f x v`. -/
@[simp, grind =] theorem opensLineDerivation_apply_apply (U : TopologicalSpace.Opens E) (v : E)
    (f : C^∞⟮𝓘(ℝ, E), U; ℝ⟯) (x : U) :
    opensLineDerivation U v f x = mvfderiv 𝓘(ℝ, E) f x v := by rfl

/-- Local comparison of `opensLineDerivation U v f x` with `fderiv ℝ g (x : E) v` whenever `f`
agrees with a differentiable function `g : E → ℝ` near `(x : E)`. -/
theorem opensLineDerivation_eq_fderiv {U : TopologicalSpace.Opens E} (v : E)
    {f : C^∞⟮𝓘(ℝ, E), U; ℝ⟯} {g : E → ℝ} {x : U} (hg : DifferentiableAt ℝ g (x : E))
    (hfg : ∀ᶠ y in 𝓝 (x : E), ∃ hy : y ∈ U, f ⟨y, hy⟩ = g y) :
    opensLineDerivation U v f x = fderiv ℝ g (x : E) v :=
  mvfderiv_eq_fderiv_opens v hg hfg

/-- Directional derivations on an open subset `U ⊆ E` commute (`∂_v ∂_w f = ∂_w ∂_v f`). -/
theorem commute_opensLineDerivation (U : TopologicalSpace.Opens E) (v w : E) :
    Commute (opensLineDerivation U v : Module.End ℝ C^∞⟮𝓘(ℝ, E), U; ℝ⟯)
      (opensLineDerivation U w) := by
  refine LinearMap.ext fun f ↦ ContMDiffMap.ext fun x₀ ↦ ?_
  obtain ⟨g, hg, hfg⟩ := exists_contDiffOn_opens f x₀
  have hg_at : ContDiffAt ℝ ∞ g (x₀ : E) := hg.contDiffAt (U.isOpen.mem_nhds x₀.property)
  have hderiv_ev (u : E) : ∀ᶠ y in 𝓝 (x₀ : E),
      ∃ hy : y ∈ U, opensLineDerivation U u f ⟨y, hy⟩ = fderiv ℝ g y u := by
    filter_upwards [U.isOpen.mem_nhds x₀.property] with y hy
    refine ⟨hy, opensLineDerivation_eq_fderiv u
      ((hg.contDiffAt (U.isOpen.mem_nhds hy)).differentiableAt (by simp)) ?_⟩
    filter_upwards [U.isOpen.mem_nhds hy] with z hz; exact ⟨hz, hfg ⟨z, hz⟩⟩
  have hdiff_ev (u : E) : DifferentiableAt ℝ (fun y ↦ fderiv ℝ g y u) (x₀ : E) :=
    ((hg_at.fderiv_right (m := ∞) (by simp)).clm_apply contDiffAt_const).differentiableAt
      (by simp)
  have hdf : DifferentiableAt ℝ (fderiv ℝ g) (x₀ : E) :=
    (hg_at.fderiv_right (m := ∞) (by simp)).differentiableAt (by simp)
  simp only [mul_apply_eq_comp, Derivation.coeFn_coe]
  rw [opensLineDerivation_eq_fderiv v (hdiff_ev w) (hderiv_ev w),
    opensLineDerivation_eq_fderiv w (hdiff_ev v) (hderiv_ev v),
    fderiv_clm_apply hdf (differentiableAt_const w),
    fderiv_clm_apply hdf (differentiableAt_const v)]
  simp [(hg_at.isSymmSndFDerivAt (by simp)).eq v w]

private lemma deriv_mul_sub_mul {U : TopologicalSpace.Opens E}
    (dk di dj : Derivation ℝ C^∞⟮𝓘(ℝ, E), U; ℝ⟯ C^∞⟮𝓘(ℝ, E), U; ℝ⟯)
    (v a b : C^∞⟮𝓘(ℝ, E), U; ℝ⟯) (x : U) :
    dk (v * (di a * dj b - dj a * di b)) x = dk v x * (di a x * dj b x - dj a x * di b x) +
      v x * (dk (di a) x * dj b x + di a x * dk (dj b) x -
        (dk (dj a) x * di b x + dj a x * dk (di b) x)) := by
  simp only [map_sub, Derivation.leibniz, smul_eq_mul, ContMDiffMap.coe_add,
    ContMDiffMap.coe_sub, ContMDiffMap.coe_mul, Pi.add_apply, Pi.sub_apply, Pi.mul_apply]
  generalize dk v x = dv; generalize v x = vx; generalize di a x = a0; generalize dj a x = a1
  generalize di b x = b0; generalize dj b x = b1; generalize dk (di a) x = da0
  generalize dk (dj a) x = da1; generalize dk (di b) x = db0; generalize dk (dj b) x = db1
  ring

end OpensLineDerivation

/-! ### Smooth coordinate projections on open subsets of Euclidean space -/

section OpensCoords

private noncomputable def opensSmoothCoord {n : ℕ}
    (U : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin n))) (i : Fin n) :
    C^∞⟮𝓘(ℝ, EuclideanSpace ℝ (Fin n)), U; ℝ⟯ :=
  ((EuclideanSpace.basisFun (Fin n) ℝ).toBasis.smoothCoord i).comp
    ⟨Subtype.val, contMDiff_subtypeVal⟩

private lemma opensSmoothCoord_eventuallyEq {n : ℕ}
    (U : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin n))) (i : Fin n) (x : U) :
    ∀ᶠ y in 𝓝 (x : EuclideanSpace ℝ (Fin n)), ∃ hy : y ∈ U, opensSmoothCoord U i ⟨y, hy⟩ =
      LinearMap.toContinuousLinearMap
        ((EuclideanSpace.basisFun (Fin n) ℝ).toBasis.coord i) y := by
  filter_upwards [U.isOpen.mem_nhds x.property] with y hy
  refine ⟨hy, ?_⟩
  change (EuclideanSpace.basisFun (Fin n) ℝ).toBasis.smoothCoord i y = _
  rw [Module.Basis.smoothCoord_apply]; rfl

private lemma opensLineDerivation_opensSmoothCoord {n : ℕ}
    (U : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin n))) (i j : Fin n) (x : U) :
    opensLineDerivation U (EuclideanSpace.basisFun (Fin n) ℝ i)
      (opensSmoothCoord U j) x = if j = i then 1 else 0 := by
  let b := (EuclideanSpace.basisFun (Fin n) ℝ).toBasis
  let φ : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ := LinearMap.toContinuousLinearMap (b.coord j)
  rw [opensLineDerivation_eq_fderiv _ φ.differentiableAt
    (opensSmoothCoord_eventuallyEq U j x), φ.fderiv]
  change b.coord j (b i) = if j = i then 1 else 0
  rw [b.coord_apply, b.repr_self, Finsupp.single_apply]

private lemma mvfderiv_opensSmoothCoord_apply {n : ℕ}
    (U : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin n))) (i : Fin n) (x : U)
    (v : TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) x) :
    mvfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) (opensSmoothCoord U i) x v =
      EuclideanSpace.equiv (Fin n) ℝ v i := by
  let b := (EuclideanSpace.basisFun (Fin n) ℝ).toBasis
  let φ : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ := LinearMap.toContinuousLinearMap (b.coord i)
  let ve : EuclideanSpace ℝ (Fin n) := v
  change mvfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) (opensSmoothCoord U i) x ve = _
  rw [mvfderiv_eq_fderiv_opens ve φ.differentiableAt
    (opensSmoothCoord_eventuallyEq U i x), φ.fderiv]
  change b.coord i ve = EuclideanSpace.equiv (Fin n) ℝ v i
  rw [b.coord_apply, OrthonormalBasis.coe_toBasis_repr_apply, EuclideanSpace.basisFun_repr]; rfl

private lemma equiv_tangent_zero {n : ℕ}
    (U : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin n))) (x : U) :
    EuclideanSpace.equiv (Fin n) ℝ (0 : TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) x) = 0 :=
  rfl

end OpensCoords

/-! ### Three-dimensional coordinate partials, gradient, and curl -/

section ThreeDimCalculus

variable (U : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin 3)))

/-- The `i`-th coordinate partial derivative on an open subset `U ⊆ EuclideanSpace ℝ (Fin 3)`. -/
noncomputable def opensPartialDeriv (i : Fin 3) :
    Derivation ℝ C^∞⟮𝓘(ℝ, EuclideanSpace ℝ (Fin 3)), U; ℝ⟯
      C^∞⟮𝓘(ℝ, EuclideanSpace ℝ (Fin 3)), U; ℝ⟯ :=
  opensLineDerivation U (EuclideanSpace.basisFun (Fin 3) ℝ i)

/-- Definitional expansion of `opensPartialDeriv`. -/
theorem opensPartialDeriv_def (i : Fin 3) :
    opensPartialDeriv U i =
      opensLineDerivation U (EuclideanSpace.basisFun (Fin 3) ℝ i) := by rfl

/-- Pointwise evaluation of `opensPartialDeriv U i f x`. -/
@[simp, grind =] theorem opensPartialDeriv_apply (i : Fin 3)
    (f : C^∞⟮𝓘(ℝ, EuclideanSpace ℝ (Fin 3)), U; ℝ⟯) (x : U) :
    opensPartialDeriv U i f x =
      mvfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) f x (EuclideanSpace.basisFun (Fin 3) ℝ i) := by rfl

/-- Coordinate gradient `∇f(x) = (∂₀ f(x), ∂₁ f(x), ∂₂ f(x))` on `U ⊆ ℝ³`. -/
noncomputable def opensGrad (f : C^∞⟮𝓘(ℝ, EuclideanSpace ℝ (Fin 3)), U; ℝ⟯) (x : U) :
    Fin 3 → ℝ :=
  fun i ↦ opensPartialDeriv U i f x

/-- Definitional formula for `opensGrad U f x`. -/
theorem opensGrad_def (f : C^∞⟮𝓘(ℝ, EuclideanSpace ℝ (Fin 3)), U; ℝ⟯) (x : U) :
    opensGrad U f x = fun i ↦ opensPartialDeriv U i f x := by rfl

/-- The `i`-th entry of `opensGrad U f x` is `opensPartialDeriv U i f x`. -/
@[simp, grind =] theorem opensGrad_apply (f : C^∞⟮𝓘(ℝ, EuclideanSpace ℝ (Fin 3)), U; ℝ⟯)
    (x : U) (i : Fin 3) : opensGrad U f x i = opensPartialDeriv U i f x := by rfl

private lemma opensGrad_opensSmoothCoord (i : Fin 3) (x : U) :
    opensGrad U (opensSmoothCoord U i) x = Pi.single i 1 := by
  ext j
  rw [opensGrad_apply, opensPartialDeriv_apply, ← opensLineDerivation_apply_apply,
    opensLineDerivation_opensSmoothCoord, Pi.single_apply]
  by_cases hij : j = i
  · subst hij; simp
  · simp [hij, Ne.symm hij]

/-- The `i`-th smooth scalar component of a smooth vector field `V : U → ℝ³`. -/
noncomputable def opensVecComponent
    (V : C^∞⟮𝓘(ℝ, EuclideanSpace ℝ (Fin 3)), U; 𝓘(ℝ, Fin 3 → ℝ), Fin 3 → ℝ⟯)
    (i : Fin 3) : C^∞⟮𝓘(ℝ, EuclideanSpace ℝ (Fin 3)), U; ℝ⟯ :=
  ⟨fun x ↦ V x i,
    (ContinuousLinearMap.proj (R := ℝ) (ι := Fin 3) (φ := fun _ ↦ ℝ) i).contDiff.contMDiff.comp
      V.contMDiff⟩

/-- Definitional formula for `opensVecComponent U V i`. -/
theorem opensVecComponent_def
    (V : C^∞⟮𝓘(ℝ, EuclideanSpace ℝ (Fin 3)), U; 𝓘(ℝ, Fin 3 → ℝ), Fin 3 → ℝ⟯) (i : Fin 3) :
    ⇑(opensVecComponent U V i) = fun x ↦ V x i := by rfl

/-- Pointwise evaluation of `opensVecComponent U V i x`. -/
@[simp, grind =] theorem opensVecComponent_apply
    (V : C^∞⟮𝓘(ℝ, EuclideanSpace ℝ (Fin 3)), U; 𝓘(ℝ, Fin 3 → ℝ), Fin 3 → ℝ⟯)
    (i : Fin 3) (x : U) : opensVecComponent U V i x = V x i := by rfl

/-- The curl `(∂₁ V₂ - ∂₂ V₁, ∂₂ V₀ - ∂₀ V₂, ∂₀ V₁ - ∂₁ V₀)` of a smooth vector field
`V : U → ℝ³`. -/
noncomputable def curlVec
    (V : C^∞⟮𝓘(ℝ, EuclideanSpace ℝ (Fin 3)), U; 𝓘(ℝ, Fin 3 → ℝ), Fin 3 → ℝ⟯) (x : U) :
    Fin 3 → ℝ :=
  let v := opensVecComponent U V; let d := opensPartialDeriv U
  ![d 1 (v 2) x - d 2 (v 1) x, d 2 (v 0) x - d 0 (v 2) x, d 0 (v 1) x - d 1 (v 0) x]

/-- Definitional expansion of `curlVec U V x`. -/
theorem curlVec_def
    (V : C^∞⟮𝓘(ℝ, EuclideanSpace ℝ (Fin 3)), U; 𝓘(ℝ, Fin 3 → ℝ), Fin 3 → ℝ⟯) (x : U) :
    let v := opensVecComponent U V; let d := opensPartialDeriv U
    curlVec U V x =
      ![d 1 (v 2) x - d 2 (v 1) x, d 2 (v 0) x - d 0 (v 2) x, d 0 (v 1) x - d 1 (v 0) x] := by
  rfl

/-- Componentwise evaluation of `curlVec U V x` at index `0`. -/
@[simp, grind =] theorem curlVec_apply_zero
    (V : C^∞⟮𝓘(ℝ, EuclideanSpace ℝ (Fin 3)), U; 𝓘(ℝ, Fin 3 → ℝ), Fin 3 → ℝ⟯) (x : U) :
    curlVec U V x 0 =
      opensPartialDeriv U 1 (opensVecComponent U V 2) x -
        opensPartialDeriv U 2 (opensVecComponent U V 1) x := by rfl

/-- Componentwise evaluation of `curlVec U V x` at index `1`. -/
@[simp, grind =] theorem curlVec_apply_one
    (V : C^∞⟮𝓘(ℝ, EuclideanSpace ℝ (Fin 3)), U; 𝓘(ℝ, Fin 3 → ℝ), Fin 3 → ℝ⟯) (x : U) :
    curlVec U V x 1 =
      opensPartialDeriv U 2 (opensVecComponent U V 0) x -
        opensPartialDeriv U 0 (opensVecComponent U V 2) x := by rfl

/-- Componentwise evaluation of `curlVec U V x` at index `2`. -/
@[simp, grind =] theorem curlVec_apply_two
    (V : C^∞⟮𝓘(ℝ, EuclideanSpace ℝ (Fin 3)), U; 𝓘(ℝ, Fin 3 → ℝ), Fin 3 → ℝ⟯) (x : U) :
    curlVec U V x 2 =
      opensPartialDeriv U 0 (opensVecComponent U V 1) x -
        opensPartialDeriv U 1 (opensVecComponent U V 0) x := by rfl

end ThreeDimCalculus

/-! ### Three-dimensional cross-product bracket and Jacobi identity -/

section CrossBracket

/-- Cross-product `ℝ`-bilinear biderivation `{f, g}_V = V · (∇f × ∇g)` on `U ⊆ ℝ³`. -/
noncomputable def crossBracket (U : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin 3)))
    (V : C^∞⟮𝓘(ℝ, EuclideanSpace ℝ (Fin 3)), U; 𝓘(ℝ, Fin 3 → ℝ), Fin 3 → ℝ⟯) :
    C^∞⟮𝓘(ℝ, EuclideanSpace ℝ (Fin 3)), U; ℝ⟯ →ₗ[ℝ]
      C^∞⟮𝓘(ℝ, EuclideanSpace ℝ (Fin 3)), U; ℝ⟯ →ₗ[ℝ]
        C^∞⟮𝓘(ℝ, EuclideanSpace ℝ (Fin 3)), U; ℝ⟯ :=
  let v := opensVecComponent U V; let d := opensPartialDeriv U
  v 2 • (LinearMap.wedgeBiderivation (d 1) (d 0)).restrictScalars ℝ +
    v 0 • (LinearMap.wedgeBiderivation (d 2) (d 1)).restrictScalars ℝ +
    v 1 • (LinearMap.wedgeBiderivation (d 0) (d 2)).restrictScalars ℝ

/-- Expansion of `crossBracket U V f g` in coordinate partial derivatives. -/
theorem crossBracket_def (U : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin 3)))
    (V : C^∞⟮𝓘(ℝ, EuclideanSpace ℝ (Fin 3)), U; 𝓘(ℝ, Fin 3 → ℝ), Fin 3 → ℝ⟯)
    (f g : C^∞⟮𝓘(ℝ, EuclideanSpace ℝ (Fin 3)), U; ℝ⟯) :
    let v := opensVecComponent U V; let d := opensPartialDeriv U
    crossBracket U V f g = v 0 * (d 1 f * d 2 g - d 2 f * d 1 g) +
      v 1 * (d 2 f * d 0 g - d 0 f * d 2 g) + v 2 * (d 0 f * d 1 g - d 1 f * d 0 g) := by
  simp only [crossBracket, LinearMap.add_apply, LinearMap.smul_apply,
    LinearMap.restrictScalars_apply, LinearMap.wedgeBiderivation_apply, smul_eq_mul]
  ring

/-- Pointwise cross-product formula `crossBracket U V f g x = V x ⬝ᵥ (∇f(x) ⨯₃ ∇g(x))`. -/
@[simp, grind =] theorem crossBracket_apply
    (U : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin 3)))
    (V : C^∞⟮𝓘(ℝ, EuclideanSpace ℝ (Fin 3)), U; 𝓘(ℝ, Fin 3 → ℝ), Fin 3 → ℝ⟯)
    (f g : C^∞⟮𝓘(ℝ, EuclideanSpace ℝ (Fin 3)), U; ℝ⟯) (x : U) :
    crossBracket U V f g x = V x ⬝ᵥ (opensGrad U f x ⨯₃ opensGrad U g x) := by
  have h := congrArg (· x) (crossBracket_def U V f g)
  simp only [ContMDiffMap.coe_add, ContMDiffMap.coe_mul, ContMDiffMap.coe_sub, Pi.add_apply,
    Pi.mul_apply, Pi.sub_apply, opensVecComponent_apply] at h
  rw [h, Matrix.vec3_dotProduct, cross_apply]
  simp only [Matrix.cons_val, opensGrad_apply]

/-- Skew-symmetric matrix form
`V x ⬝ᵥ (∇f(x) ⨯₃ ∇g(x)) = -(∇f(x) ⬝ᵥ (crossProductMatrix ℝ (V x) *ᵥ ∇g(x)))`. -/
theorem crossBracket_skewMat_mulVec
    (U : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin 3)))
    (V : C^∞⟮𝓘(ℝ, EuclideanSpace ℝ (Fin 3)), U; 𝓘(ℝ, Fin 3 → ℝ), Fin 3 → ℝ⟯)
    (f g : C^∞⟮𝓘(ℝ, EuclideanSpace ℝ (Fin 3)), U; ℝ⟯) (x : U) :
    V x ⬝ᵥ (opensGrad U f x ⨯₃ opensGrad U g x) =
      -(opensGrad U f x ⬝ᵥ (crossProductMatrix ℝ (V x) *ᵥ opensGrad U g x)) := by
  rw [crossProductMatrix_mulVec, ← dotProduct_neg, cross_anticomm]
  exact triple_product_permutation (V x) (opensGrad U f x) (opensGrad U g x)

private lemma cross_leibniz_poly (v df dg dh : Fin 3 → ℝ) (gx hx : ℝ) :
    v 0 * (df 1 * (gx * dh 2 + hx * dg 2) - df 2 * (gx * dh 1 + hx * dg 1)) +
      v 1 * (df 2 * (gx * dh 0 + hx * dg 0) - df 0 * (gx * dh 2 + hx * dg 2)) +
      v 2 * (df 0 * (gx * dh 1 + hx * dg 1) - df 1 * (gx * dh 0 + hx * dg 0)) =
    (v 0 * (df 1 * dg 2 - df 2 * dg 1) + v 1 * (df 2 * dg 0 - df 0 * dg 2) +
        v 2 * (df 0 * dg 1 - df 1 * dg 0)) * hx +
      gx * (v 0 * (df 1 * dh 2 - df 2 * dh 1) + v 1 * (df 2 * dh 0 - df 0 * dh 2) +
        v 2 * (df 0 * dh 1 - df 1 * dh 0)) := by
  ring

/-- For every smooth vector field `V : U → ℝ³`, `crossBracket U V` is an alternating
`ℝ`-biderivation on `C^∞⟮𝓘(ℝ, EuclideanSpace ℝ (Fin 3)), U; ℝ⟯`. -/
theorem isAlternatingBiderivation_crossBracket
    (U : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin 3)))
    (V : C^∞⟮𝓘(ℝ, EuclideanSpace ℝ (Fin 3)), U; 𝓘(ℝ, Fin 3 → ℝ), Fin 3 → ℝ⟯) :
    (crossBracket U V).IsAlternatingBiderivation := by
  rw [LinearMap.isAlternatingBiderivation_iff]
  refine ⟨fun f ↦ ContMDiffMap.ext fun x ↦ ?_, fun f g h ↦ ContMDiffMap.ext fun x ↦ ?_⟩
  · simp [crossBracket_apply]
  · simp only [crossBracket_def, Derivation.leibniz, smul_eq_mul, ContMDiffMap.coe_add,
      ContMDiffMap.coe_sub, ContMDiffMap.coe_mul, Pi.add_apply, Pi.sub_apply, Pi.mul_apply,
      opensVecComponent_apply]
    exact cross_leibniz_poly (V x) (fun i ↦ opensPartialDeriv U i f x)
      (fun i ↦ opensPartialDeriv U i g x) (fun i ↦ opensPartialDeriv U i h x) (g x) (h x)

private lemma opensPartialDeriv_comm
    (U : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin 3))) (i j : Fin 3)
    (f : C^∞⟮𝓘(ℝ, EuclideanSpace ℝ (Fin 3)), U; ℝ⟯) :
    opensPartialDeriv U i (opensPartialDeriv U j f) =
      opensPartialDeriv U j (opensPartialDeriv U i f) :=
  LinearMap.congr_fun
    (commute_opensLineDerivation U (EuclideanSpace.basisFun (Fin 3) ℝ i)
      (EuclideanSpace.basisFun (Fin 3) ℝ j)) f

private lemma schouten_cross_poly_aux
    (v : Fin 3 → ℝ) (dv : Fin 3 → Fin 3 → ℝ) (df dg dh : Fin 3 → ℝ)
    (d2f d2g d2h : Fin 3 → Fin 3 → ℝ)
    (hf01 : d2f 1 0 = d2f 0 1) (hf02 : d2f 2 0 = d2f 0 2) (hf12 : d2f 2 1 = d2f 1 2)
    (hg01 : d2g 1 0 = d2g 0 1) (hg02 : d2g 2 0 = d2g 0 2) (hg12 : d2g 2 1 = d2g 1 2)
    (hh01 : d2h 1 0 = d2h 0 1) (hh02 : d2h 2 0 = d2h 0 2) (hh12 : d2h 2 1 = d2h 1 2) :
    let B (a b : Fin 3 → ℝ) :=
      v 0 * (a 1 * b 2 - a 2 * b 1) + v 1 * (a 2 * b 0 - a 0 * b 2) +
        v 2 * (a 0 * b 1 - a 1 * b 0)
    let dB (a b : Fin 3 → ℝ) (da db : Fin 3 → Fin 3 → ℝ) (k : Fin 3) :=
      dv k 0 * (a 1 * b 2 - a 2 * b 1) +
          v 0 * (da k 1 * b 2 + a 1 * db k 2 - (da k 2 * b 1 + a 2 * db k 1)) +
        (dv k 1 * (a 2 * b 0 - a 0 * b 2) +
          v 1 * (da k 2 * b 0 + a 2 * db k 0 - (da k 0 * b 2 + a 0 * db k 2))) +
        (dv k 2 * (a 0 * b 1 - a 1 * b 0) +
          v 2 * (da k 0 * b 1 + a 0 * db k 1 - (da k 1 * b 0 + a 1 * db k 0)))
    B df (dB dg dh d2g d2h) + B dg (dB dh df d2h d2f) + B dh (dB df dg d2f d2g) =
      -(v 0 * (dv 1 2 - dv 2 1) + v 1 * (dv 2 0 - dv 0 2) + v 2 * (dv 0 1 - dv 1 0)) *
        (df 0 * (dg 1 * dh 2 - dg 2 * dh 1) + df 1 * (dg 2 * dh 0 - dg 0 * dh 2) +
          df 2 * (dg 0 * dh 1 - dg 1 * dh 0)) := by
  dsimp only; rw [hf01, hf02, hf12, hg01, hg02, hg12, hh01, hh02, hh12]; ring

/-- **Cyclic Schouten–Jacobiator of `crossBracket U V`**: for every `f, g, h` and `x ∈ U`,
`S_{B_V}(f, g, h)(x) = -(V(x) · curl V(x)) (∇f(x) · (∇g(x) × ∇h(x)))`. -/
theorem schoutenJacobiator_crossBracket
    (U : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin 3)))
    (V : C^∞⟮𝓘(ℝ, EuclideanSpace ℝ (Fin 3)), U; 𝓘(ℝ, Fin 3 → ℝ), Fin 3 → ℝ⟯)
    (f g h : C^∞⟮𝓘(ℝ, EuclideanSpace ℝ (Fin 3)), U; ℝ⟯) (x : U) :
    (isAlternatingBiderivation_crossBracket U V).schoutenJacobiator f g h x =
      -(V x ⬝ᵥ curlVec U V x) *
        (opensGrad U f x ⬝ᵥ (opensGrad U g x ⨯₃ opensGrad U h x)) := by
  rw [LinearMap.IsAlternatingBiderivation.schoutenJacobiator_apply]
  simp only [ContMDiffMap.coe_add, Pi.add_apply]
  rw [crossBracket_apply U V f (crossBracket U V g h) x,
    crossBracket_apply U V g (crossBracket U V h f) x,
    crossBracket_apply U V h (crossBracket U V f g) x]
  simp only [Matrix.vec3_dotProduct, cross_apply, Matrix.cons_val, opensGrad_apply,
    crossBracket_def, map_add, ContMDiffMap.coe_add, Pi.add_apply, deriv_mul_sub_mul,
    opensVecComponent_apply, curlVec_apply_zero, curlVec_apply_one, curlVec_apply_two]
  have hc (i j : Fin 3) (a : C^∞⟮𝓘(ℝ, EuclideanSpace ℝ (Fin 3)), U; ℝ⟯) :=
    congrArg (· x) (opensPartialDeriv_comm U i j a)
  exact schouten_cross_poly_aux (V x)
    (fun i j ↦ opensPartialDeriv U i (opensVecComponent U V j) x)
    (fun i ↦ opensPartialDeriv U i f x) (fun i ↦ opensPartialDeriv U i g x)
    (fun i ↦ opensPartialDeriv U i h x)
    (fun i j ↦ opensPartialDeriv U i (opensPartialDeriv U j f) x)
    (fun i j ↦ opensPartialDeriv U i (opensPartialDeriv U j g) x)
    (fun i j ↦ opensPartialDeriv U i (opensPartialDeriv U j h) x)
    (hc 1 0 f) (hc 2 0 f) (hc 2 1 f) (hc 1 0 g) (hc 2 0 g) (hc 2 1 g)
    (hc 1 0 h) (hc 2 0 h) (hc 2 1 h)

/-- **Frobenius integrability criterion for 3D cross-product brackets**: `crossBracket U V` is a
Poisson bracket iff `V(x) · curl V(x) = 0` everywhere on `U`. -/
theorem isPoissonBracket_crossBracket_iff
    (U : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin 3)))
    (V : C^∞⟮𝓘(ℝ, EuclideanSpace ℝ (Fin 3)), U; 𝓘(ℝ, Fin 3 → ℝ), Fin 3 → ℝ⟯) :
    (crossBracket U V).IsPoissonBracket ↔ ∀ x : U, V x ⬝ᵥ curlVec U V x = 0 := by
  rw [LinearMap.isPoissonBracket_iff_isAlternatingBiderivation]
  refine ⟨fun ⟨_, hj⟩ x ↦ ?_, fun hV ↦ ⟨isAlternatingBiderivation_crossBracket U V, fun f g h ↦
    ContMDiffMap.ext fun x ↦ ?_⟩⟩
  · have hx := congrArg (· x)
      (hj (opensSmoothCoord U 0) (opensSmoothCoord U 1) (opensSmoothCoord U 2))
    rw [← LinearMap.IsAlternatingBiderivation.schoutenJacobiator_apply
      (isAlternatingBiderivation_crossBracket U V), schoutenJacobiator_crossBracket] at hx
    have hdet : opensGrad U (opensSmoothCoord U 0) x ⬝ᵥ
        (opensGrad U (opensSmoothCoord U 1) x ⨯₃ opensGrad U (opensSmoothCoord U 2) x) = 1 := by
      rw [opensGrad_opensSmoothCoord, opensGrad_opensSmoothCoord, opensGrad_opensSmoothCoord,
        Matrix.vec3_dotProduct, cross_apply]; simp
    rw [hdet, mul_one, ContMDiffMap.coe_zero, Pi.zero_apply, neg_eq_zero] at hx; exact hx
  · rw [ContMDiffMap.coe_zero, Pi.zero_apply,
      ← LinearMap.IsAlternatingBiderivation.schoutenJacobiator_apply
        (isAlternatingBiderivation_crossBracket U V),
      schoutenJacobiator_crossBracket, hV x, neg_zero, zero_mul]

section CrossPoissonGeometry

variable {U : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin 3))}
  {V : C^∞⟮𝓘(ℝ, EuclideanSpace ℝ (Fin 3)), U; 𝓘(ℝ, Fin 3 → ℝ), Fin 3 → ℝ⟯}
  (hB : (crossBracket U V).IsPoissonBracket)

/-- Coordinate formula for the Hamiltonian vector field of `crossBracket U V`: under the `B H ·`
convention `df(X_H) = {H, f}`, `X_H(x) = V(x) × ∇H(x) = -(∇H(x) × V(x))`. -/
theorem hamiltonianVectorField_crossBracket_coord
    (H : C^∞⟮𝓘(ℝ, EuclideanSpace ℝ (Fin 3)), U; ℝ⟯) (x : U) (i : Fin 3) :
    EuclideanSpace.equiv (Fin 3) ℝ (hB.hamiltonianVectorField H x) i =
      (V x ⨯₃ opensGrad U H x) i := by
  have h1 := hB.mvfderiv_hamiltonianVectorField H (opensSmoothCoord U i) x
  rw [mvfderiv_opensSmoothCoord_apply] at h1
  rw [h1, crossBracket_apply, opensGrad_opensSmoothCoord, triple_product_permutation,
    triple_product_permutation]
  fin_cases i <;> simp

/-- Skew-symmetric matrix form of `hamiltonianVectorField_crossBracket_coord`:
`X_H(x)_i = (crossProductMatrix ℝ (V x) *ᵥ ∇H(x))_i`. -/
theorem hamiltonianVectorField_crossBracket_coord_skewMat
    (H : C^∞⟮𝓘(ℝ, EuclideanSpace ℝ (Fin 3)), U; ℝ⟯) (x : U) (i : Fin 3) :
    EuclideanSpace.equiv (Fin 3) ℝ (hB.hamiltonianVectorField H x) i =
      (crossProductMatrix ℝ (V x) *ᵥ opensGrad U H x) i := by
  rw [hamiltonianVectorField_crossBracket_coord hB H x i, crossProductMatrix_mulVec]

/-- Casimir functions of `crossBracket U V` are precisely the smooth functions with
`V(x) × ∇C(x) = 0` everywhere on `U`. -/
theorem mem_poissonCenter_crossBracket_iff
    (C : C^∞⟮𝓘(ℝ, EuclideanSpace ℝ (Fin 3)), U; ℝ⟯) :
    C ∈ hB.poissonCenter ↔ ∀ x : U, V x ⨯₃ opensGrad U C x = 0 := by
  rw [hB.mem_poissonCenter_iff_hamiltonianVectorField_eq_zero]
  refine ⟨fun hC x ↦ funext fun i ↦ ?_, fun hC ↦ ContMDiffSection.ext fun x ↦
    (EuclideanSpace.equiv (Fin 3) ℝ).injective <| funext fun i ↦ ?_⟩
  · have hx := congrArg (fun X ↦ EuclideanSpace.equiv (Fin 3) ℝ (X x) i) hC
    rw [ContMDiffSection.coe_zero, Pi.zero_apply, equiv_tangent_zero, Pi.zero_apply] at hx
    simpa [hamiltonianVectorField_crossBracket_coord hB C x i] using hx
  · rw [ContMDiffSection.coe_zero, Pi.zero_apply, equiv_tangent_zero, Pi.zero_apply,
      hamiltonianVectorField_crossBracket_coord hB C x i, hC x, Pi.zero_apply]

/-- Skew-matrix form of the Casimir criterion: `C ∈ hB.poissonCenter` iff
`crossProductMatrix ℝ (V x) *ᵥ opensGrad U C x = 0` for all `x ∈ U`. -/
theorem mem_poissonCenter_crossBracket_skewMat_iff
    (C : C^∞⟮𝓘(ℝ, EuclideanSpace ℝ (Fin 3)), U; ℝ⟯) :
    C ∈ hB.poissonCenter ↔ ∀ x : U, crossProductMatrix ℝ (V x) *ᵥ opensGrad U C x = 0 := by
  simp [mem_poissonCenter_crossBracket_iff hB C, crossProductMatrix_mulVec]

private lemma mem_characteristicDist_crossBracket_iff (x : U)
    (w : TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) x) :
    w ∈ hB.characteristicDist x ↔
      EuclideanSpace.equiv (Fin 3) ℝ w ∈ LinearMap.range (crossProduct (V x)) := by
  rw [hB.mem_characteristicDist_iff_exists_hamiltonianVectorField]
  refine ⟨fun ⟨H, hH⟩ ↦ ⟨opensGrad U H x, funext fun i ↦
      hH ▸ (hamiltonianVectorField_crossBracket_coord hB H x i).symm⟩,
    fun ⟨u, hu⟩ ↦ ⟨∑ j : Fin 3, u j • opensSmoothCoord U j,
      (EuclideanSpace.equiv (Fin 3) ℝ).injective <| funext fun i ↦ ?_⟩⟩
  rw [hamiltonianVectorField_crossBracket_coord hB _ x i]
  have hgrad : opensGrad U (∑ j : Fin 3, u j • opensSmoothCoord U j) x = u := by
    ext k; rw [opensGrad_apply, map_sum, ContMDiffMap.coe_sum, Finset.sum_apply]
    have hterm (j : Fin 3) :
        opensPartialDeriv U k (u j • opensSmoothCoord U j) x = if j = k then u j else 0 := by
      rw [(opensPartialDeriv U k).map_smul, ContMDiffMap.coe_smul, Pi.smul_apply, smul_eq_mul,
        opensPartialDeriv_apply, ← opensLineDerivation_apply_apply,
        opensLineDerivation_opensSmoothCoord]
      split_ifs <;> simp
    simp only [hterm, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  rw [hgrad]; exact congrFun hu i

/-- At any zero of `V`, the characteristic distribution of `crossBracket U V` vanishes (`⊥`). -/
theorem characteristicDist_crossBracket_eq_bot {x : U} (hx : V x = 0) :
    hB.characteristicDist x = ⊥ := by
  rw [eq_bot_iff]; intro w hw; rw [Submodule.mem_bot]
  obtain ⟨u, hu⟩ := (mem_characteristicDist_crossBracket_iff hB x w).mp hw
  rw [hx, map_zero, LinearMap.zero_apply] at hu
  apply (EuclideanSpace.equiv (Fin 3) ℝ).injective; rw [equiv_tangent_zero]; exact hu.symm

/-- At any nonvanishing point `V x ≠ 0`, the characteristic distribution of `crossBracket U V`
has dimension `2`. -/
theorem finrank_characteristicDist_crossBracket_eq_two {x : U} (hx : V x ≠ 0) :
    Module.finrank ℝ (hB.characteristicDist x) = 2 := by
  let e : TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) x ≃ₗ[ℝ] (Fin 3 → ℝ) :=
    (EuclideanSpace.equiv (Fin 3) ℝ).toLinearEquiv
  have hmap : (hB.characteristicDist x).map e.toLinearMap =
      LinearMap.range (crossProduct (V x)) :=
    Submodule.ext fun y ↦ by
      rw [Submodule.mem_map]
      refine ⟨fun ⟨w, hw, hw'⟩ ↦ hw' ▸ (mem_characteristicDist_crossBracket_iff hB x w).mp hw,
        fun hy ↦ ⟨e.symm y, (mem_characteristicDist_crossBracket_iff hB x _).mpr ?_,
          e.apply_symm_apply y⟩⟩
      change EuclideanSpace.equiv (Fin 3) ℝ ((EuclideanSpace.equiv (Fin 3) ℝ).symm y) ∈ _
      rw [ContinuousLinearEquiv.apply_symm_apply]; exact hy
  have hker : LinearMap.ker (crossProduct (V x)) = Submodule.span ℝ {V x} := by
    ext u; rw [LinearMap.mem_ker, Submodule.mem_span_singleton]
    refine ⟨fun hu ↦ ?_, fun ⟨c, hc⟩ ↦ by rw [← hc, map_smul, cross_self, smul_zero]⟩
    have hnot : ¬ LinearIndependent ℝ ![V x, u] := by
      rw [← crossProduct_ne_zero_iff_linearIndependent, not_not]; exact hu
    rw [LinearIndependent.pair_iff' hx, not_forall_not] at hnot; exact hnot
  have hrk := LinearMap.finrank_range_add_finrank_ker (crossProduct (V x))
  rw [← hmap, e.finrank_map_eq, hker, finrank_span_singleton hx,
    Module.finrank_fin_fun] at hrk; omega

end CrossPoissonGeometry

end CrossBracket

/-! ### General two-dimensional Poisson brackets -/

section TwoDimBracket

variable (U : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin 2)))

/-- General two-dimensional Poisson bracket `{f, g}_φ = φ (∂₀ f ∂₁ g - ∂₁ f ∂₀ g)` on an open
subset `U ⊆ EuclideanSpace ℝ (Fin 2)`. -/
noncomputable def twoDimBracket (φ : C^∞⟮𝓘(ℝ, EuclideanSpace ℝ (Fin 2)), U; ℝ⟯) :
    C^∞⟮𝓘(ℝ, EuclideanSpace ℝ (Fin 2)), U; ℝ⟯ →ₗ[ℝ]
      C^∞⟮𝓘(ℝ, EuclideanSpace ℝ (Fin 2)), U; ℝ⟯ →ₗ[ℝ]
        C^∞⟮𝓘(ℝ, EuclideanSpace ℝ (Fin 2)), U; ℝ⟯ :=
  φ • (LinearMap.wedgeBiderivation
    (opensLineDerivation U (EuclideanSpace.basisFun (Fin 2) ℝ 1))
    (opensLineDerivation U (EuclideanSpace.basisFun (Fin 2) ℝ 0))).restrictScalars ℝ

/-- Expansion of `twoDimBracket U φ f g` in terms of coordinate directional derivations. -/
theorem twoDimBracket_def (φ f g : C^∞⟮𝓘(ℝ, EuclideanSpace ℝ (Fin 2)), U; ℝ⟯) :
    twoDimBracket U φ f g =
      φ * (opensLineDerivation U (EuclideanSpace.basisFun (Fin 2) ℝ 0) f *
            opensLineDerivation U (EuclideanSpace.basisFun (Fin 2) ℝ 1) g -
          opensLineDerivation U (EuclideanSpace.basisFun (Fin 2) ℝ 1) f *
            opensLineDerivation U (EuclideanSpace.basisFun (Fin 2) ℝ 0) g) := by
  simp only [twoDimBracket, LinearMap.smul_apply, LinearMap.restrictScalars_apply,
    LinearMap.wedgeBiderivation_apply, smul_eq_mul]

/-- Pointwise evaluation formula for `twoDimBracket U φ f g x`. -/
@[simp, grind =] theorem twoDimBracket_apply
    (φ f g : C^∞⟮𝓘(ℝ, EuclideanSpace ℝ (Fin 2)), U; ℝ⟯) (x : U) :
    twoDimBracket U φ f g x =
      φ x * (opensLineDerivation U (EuclideanSpace.basisFun (Fin 2) ℝ 0) f x *
            opensLineDerivation U (EuclideanSpace.basisFun (Fin 2) ℝ 1) g x -
          opensLineDerivation U (EuclideanSpace.basisFun (Fin 2) ℝ 1) f x *
            opensLineDerivation U (EuclideanSpace.basisFun (Fin 2) ℝ 0) g x) := by
  have h := congrArg (· x) (twoDimBracket_def U φ f g)
  simpa only [ContMDiffMap.coe_mul, ContMDiffMap.coe_sub, Pi.mul_apply, Pi.sub_apply] using h

private lemma twoDim_jacobi_poly
    (p : ℝ) (dp df dg dh : Fin 2 → ℝ) (d2f d2g d2h : Fin 2 → Fin 2 → ℝ)
    (hf : d2f 1 0 = d2f 0 1) (hg : d2g 1 0 = d2g 0 1) (hh : d2h 1 0 = d2h 0 1) :
    p * (df 0 * (dp 1 * (dg 0 * dh 1 - dg 1 * dh 0) +
          p * (d2g 1 0 * dh 1 + dg 0 * d2h 1 1 - (d2g 1 1 * dh 0 + dg 1 * d2h 1 0))) -
        df 1 * (dp 0 * (dg 0 * dh 1 - dg 1 * dh 0) +
          p * (d2g 0 0 * dh 1 + dg 0 * d2h 0 1 - (d2g 0 1 * dh 0 + dg 1 * d2h 0 0)))) +
      p * (dg 0 * (dp 1 * (dh 0 * df 1 - dh 1 * df 0) +
          p * (d2h 1 0 * df 1 + dh 0 * d2f 1 1 - (d2h 1 1 * df 0 + dh 1 * d2f 1 0))) -
        dg 1 * (dp 0 * (dh 0 * df 1 - dh 1 * df 0) +
          p * (d2h 0 0 * df 1 + dh 0 * d2f 0 1 - (d2h 0 1 * df 0 + dh 1 * d2f 0 0)))) +
      p * (dh 0 * (dp 1 * (df 0 * dg 1 - df 1 * dg 0) +
          p * (d2f 1 0 * dg 1 + df 0 * d2g 1 1 - (d2f 1 1 * dg 0 + df 1 * d2g 1 0))) -
        dh 1 * (dp 0 * (df 0 * dg 1 - df 1 * dg 0) +
          p * (d2f 0 0 * dg 1 + df 0 * d2g 0 1 - (d2f 0 1 * dg 0 + df 1 * d2g 0 0)))) = 0 := by
  rw [hf, hg, hh]; ring

private lemma twoDim_leibniz_poly (p : ℝ) (df dg dh : Fin 2 → ℝ) (gx hx : ℝ) :
    p * (df 0 * (gx * dh 1 + hx * dg 1) - df 1 * (gx * dh 0 + hx * dg 0)) =
      p * (df 0 * dg 1 - df 1 * dg 0) * hx + gx * (p * (df 0 * dh 1 - df 1 * dh 0)) := by ring

/-- For every smooth function `φ : C^∞⟮𝓘(ℝ, EuclideanSpace ℝ (Fin 2)), U; ℝ⟯`,
`twoDimBracket U φ` satisfies the Poisson bracket axioms unconditionally. -/
theorem isPoissonBracket_twoDimBracket
    (φ : C^∞⟮𝓘(ℝ, EuclideanSpace ℝ (Fin 2)), U; ℝ⟯) :
    (twoDimBracket U φ).IsPoissonBracket := by
  rw [LinearMap.isPoissonBracket_iff]
  have hcomm (a : C^∞⟮𝓘(ℝ, EuclideanSpace ℝ (Fin 2)), U; ℝ⟯) :
      opensLineDerivation U (EuclideanSpace.basisFun (Fin 2) ℝ 1)
          (opensLineDerivation U (EuclideanSpace.basisFun (Fin 2) ℝ 0) a) =
        opensLineDerivation U (EuclideanSpace.basisFun (Fin 2) ℝ 0)
          (opensLineDerivation U (EuclideanSpace.basisFun (Fin 2) ℝ 1) a) :=
    LinearMap.congr_fun (commute_opensLineDerivation U
      (EuclideanSpace.basisFun (Fin 2) ℝ 1) (EuclideanSpace.basisFun (Fin 2) ℝ 0)) a
  refine ⟨fun f ↦ ContMDiffMap.ext fun x ↦ by
      rw [twoDimBracket_apply, ContMDiffMap.coe_zero, Pi.zero_apply]; ring,
    fun f g h ↦ ContMDiffMap.ext fun x ↦ ?_, fun f g h ↦ ContMDiffMap.ext fun x ↦ ?_⟩
  · rw [ContMDiffMap.coe_add, ContMDiffMap.coe_add, Pi.add_apply, Pi.add_apply,
      ContMDiffMap.coe_zero, Pi.zero_apply,
      twoDimBracket_apply U φ f (twoDimBracket U φ g h) x,
      twoDimBracket_apply U φ g (twoDimBracket U φ h f) x,
      twoDimBracket_apply U φ h (twoDimBracket U φ f g) x]
    simp only [twoDimBracket_def, deriv_mul_sub_mul]
    let d (i : Fin 2) (a : C^∞⟮𝓘(ℝ, EuclideanSpace ℝ (Fin 2)), U; ℝ⟯) :=
      opensLineDerivation U (EuclideanSpace.basisFun (Fin 2) ℝ i) a
    exact twoDim_jacobi_poly (φ x) (fun i ↦ d i φ x) (fun i ↦ d i f x) (fun i ↦ d i g x)
      (fun i ↦ d i h x) (fun i j ↦ d i (d j f) x) (fun i j ↦ d i (d j g) x)
      (fun i j ↦ d i (d j h) x)
      (congrArg (· x) (hcomm f)) (congrArg (· x) (hcomm g)) (congrArg (· x) (hcomm h))
  · simp only [ContMDiffMap.coe_add, ContMDiffMap.coe_mul, Pi.add_apply, Pi.mul_apply,
      twoDimBracket_apply, Derivation.leibniz, smul_eq_mul]
    let d (i : Fin 2) (a : C^∞⟮𝓘(ℝ, EuclideanSpace ℝ (Fin 2)), U; ℝ⟯) :=
      opensLineDerivation U (EuclideanSpace.basisFun (Fin 2) ℝ i) a
    exact twoDim_leibniz_poly (φ x) (fun i ↦ d i f x) (fun i ↦ d i g x) (fun i ↦ d i h x)
      (g x) (h x)

/-- Explicit coordinates of the Hamiltonian vector field of `twoDimBracket U φ`: under the
`B H ·` convention `df(X_H) = {H, f}`, `X_H(x) = (-φ(x) ∂₁ H(x), φ(x) ∂₀ H(x))`. -/
theorem hamiltonianVectorField_twoDimBracket_coord
    (φ H : C^∞⟮𝓘(ℝ, EuclideanSpace ℝ (Fin 2)), U; ℝ⟯) (x : U) :
    EuclideanSpace.equiv (Fin 2) ℝ
        ((isPoissonBracket_twoDimBracket U φ).hamiltonianVectorField H x) 0 =
        -(φ x * opensLineDerivation U (EuclideanSpace.basisFun (Fin 2) ℝ 1) H x) ∧
      EuclideanSpace.equiv (Fin 2) ℝ
        ((isPoissonBracket_twoDimBracket U φ).hamiltonianVectorField H x) 1 =
        φ x * opensLineDerivation U (EuclideanSpace.basisFun (Fin 2) ℝ 0) H x := by
  have h0 := (isPoissonBracket_twoDimBracket U φ).mvfderiv_hamiltonianVectorField H
    (opensSmoothCoord U 0) x
  have h1 := (isPoissonBracket_twoDimBracket U φ).mvfderiv_hamiltonianVectorField H
    (opensSmoothCoord U 1) x
  rw [mvfderiv_opensSmoothCoord_apply] at h0 h1
  rw [h0, h1, twoDimBracket_apply, twoDimBracket_apply,
    opensLineDerivation_opensSmoothCoord, opensLineDerivation_opensSmoothCoord,
    opensLineDerivation_opensSmoothCoord, opensLineDerivation_opensSmoothCoord]
  simp only [↓reduceIte, Fin.isValue, Fin.zero_ne_one, one_ne_zero]; constructor <;> ring

end TwoDimBracket

end EuclideanSpace
