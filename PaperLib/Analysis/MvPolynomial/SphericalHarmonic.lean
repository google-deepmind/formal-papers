module

public import Mathlib.Analysis.InnerProductSpace.l2Space
public import TauCeti.Analysis.MvPolynomial.Sphere
public import TauCeti.Probability.Distributions.Uniform.Sphere.Basic

import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
import Mathlib.MeasureTheory.Function.ContinuousMapDense
import TauCeti.Analysis.MvPolynomial.Jacobian
import TauCeti.Probability.Distributions.Uniform.Sphere.Moments
import TauCeti.RingTheory.MvPolynomial.Harmonic.Orthogonal

/-!
# Spherical Harmonics, $L^2$ Orthogonality, Uniform Density, and Zonal Reproducing Kernels

On `EuclideanSpace ℝ σ` (`[Fintype σ]`) with unit sphere `Metric.sphere 0 1`, `volume.toSphere`,
and `uniformSphereMeasure`, we develop `sphericalHarmonicSubmodule σ d`, `L²` embeddings and
`zonalHarmonic d ξ`, the polar–Gaussian identity and `L²` orthogonality, Stone–Weierstrass density
and pure-degree `HilbertBasis` families, and the zonal addition theorem, `O(σ, ℝ)` invariance,
trace/Nikolskii bounds, and degree-`0` / degree-`1` formulas.

## Main declarations

* `MvPolynomial.sphericalHarmonicSubmodule`, `MvPolynomial.sphericalHarmonicLpSubmodule`,
  `MvPolynomial.sphericalHarmonicEquivLp`, `MvPolynomial.zonalHarmonic`,
  `MvPolynomial.integral_zonalHarmonic_mul`, `MvPolynomial.zonalHarmonic_symm`,
  `MvPolynomial.integral_eval_mul_eval_mul_exp_neg_norm_sq`,
  `MvPolynomial.integral_sphereEval_mul_uniformSphereMeasure_eq_zero_of_ne`,
  `MvPolynomial.orthogonalFamily_sphericalHarmonicLpSubmodule`,
  `MvPolynomial.sphereEval_range_topologicalClosure`,
  `MvPolynomial.sphereEval_mem_biSup_sphericalHarmonicSubmodule`,
  `MvPolynomial.topologicalClosure_iSup_sphericalHarmonicSubmodule`,
  `MvPolynomial.orthogonal_iSup_sphericalHarmonicLpSubmodule_eq_bot`,
  `MvPolynomial.sphericalHarmonicHilbertBasis`,
  `MvPolynomial.sphericalHarmonicToSphereHilbertBasis`,
  `MvPolynomial.zonalHarmonic_apply_eq_sum_orthonormalBasis`,
  `MvPolynomial.zonalHarmonic_map_linearIsometryEquiv`, `MvPolynomial.zonalHarmonic_apply_self`,
  `MvPolynomial.norm_toLp_zonalHarmonic`, `MvPolynomial.norm_le_sqrt_finrank_mul_norm_toLp`,
  `MvPolynomial.abs_zonalHarmonic_apply_le`, `MvPolynomial.zonalHarmonic_zero`,
  `MvPolynomial.zonalHarmonic_one_apply`.

## References

* Wanting Lu, Heping Wang, *Approximation and quadrature by weighted least squares polynomials
  on the sphere*, arXiv:2101.03658 (2021) (source licensed under CC BY 4.0).
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Metric Set TauCeti TauCeti.Probability
open scoped ENNReal Matrix RealInnerProductSpace

namespace MvPolynomial

/-! ### Section 1: Spherical harmonic subspaces, $L^2$ inner product, and zonal harmonics -/

section Definitions

variable (σ : Type*) [Fintype σ]

/-- Space of spherical harmonics of degree `d` on the unit sphere of `EuclideanSpace ℝ σ`. -/
def sphericalHarmonicSubmodule (d : ℕ) : Submodule ℝ C(sphere (0 : EuclideanSpace ℝ σ) 1, ℝ) :=
  LinearMap.range (harmonicSphereRestriction σ d)

/-- Definitional unfolding of `sphericalHarmonicSubmodule`. -/
theorem sphericalHarmonicSubmodule_def (d : ℕ) :
    sphericalHarmonicSubmodule σ d = LinearMap.range (harmonicSphereRestriction σ d) := rfl

/-- Degree-`d` spherical harmonic subspace embedded inside `L²(uniformSphereMeasure)`. -/
def sphericalHarmonicLpSubmodule (d : ℕ) :
    Submodule ℝ (Lp ℝ 2 (uniformSphereMeasure (EuclideanSpace ℝ σ))) :=
  (sphericalHarmonicSubmodule σ d).map
    (ContinuousMap.toLp 2 (uniformSphereMeasure (EuclideanSpace ℝ σ)) ℝ).toLinearMap

/-- Definitional unfolding of `sphericalHarmonicLpSubmodule`. -/
theorem sphericalHarmonicLpSubmodule_def (d : ℕ) : sphericalHarmonicLpSubmodule σ d =
    (sphericalHarmonicSubmodule σ d).map
      (ContinuousMap.toLp 2 (uniformSphereMeasure (EuclideanSpace ℝ σ)) ℝ).toLinearMap := rfl

variable {σ}

/-- Membership in `sphericalHarmonicSubmodule σ d` via `harmonicSubmodule σ ℝ d` restriction. -/
@[grind =]
theorem mem_sphericalHarmonicSubmodule_iff {d : ℕ} {f : C(sphere (0 : EuclideanSpace ℝ σ) 1, ℝ)} :
    f ∈ sphericalHarmonicSubmodule σ d ↔ ∃ p ∈ harmonicSubmodule σ ℝ d, sphereEval p = f := by
  rw [sphericalHarmonicSubmodule_def, LinearMap.mem_range]
  exact ⟨fun ⟨⟨p, hp⟩, h⟩ ↦ ⟨p, hp, (harmonicSphereRestriction_coe d ⟨p, hp⟩).symm.trans h⟩,
    fun ⟨p, hp, h⟩ ↦ ⟨⟨p, hp⟩, (harmonicSphereRestriction_coe d ⟨p, hp⟩).trans h⟩⟩

/-- Every harmonic polynomial of degree `d` restricts into `sphericalHarmonicSubmodule σ d`. -/
theorem sphereEval_mem_sphericalHarmonicSubmodule {d : ℕ} {p : MvPolynomial σ ℝ}
    (hp : p ∈ harmonicSubmodule σ ℝ d) : sphereEval p ∈ sphericalHarmonicSubmodule σ d :=
  mem_sphericalHarmonicSubmodule_iff.mpr ⟨p, hp, rfl⟩

/-- Finite-dimensionality of `sphericalHarmonicSubmodule σ d`. -/
instance instFiniteDimensionalSphericalHarmonicSubmodule (d : ℕ) :
    FiniteDimensional ℝ (sphericalHarmonicSubmodule σ d) := by
  rw [sphericalHarmonicSubmodule_def]
  exact LinearMap.finiteDimensional_range (harmonicSphereRestriction (R := ℝ) σ d)

/-- Dimension of `sphericalHarmonicSubmodule σ d` on a nonempty variable set. -/
theorem finrank_sphericalHarmonicSubmodule [Nonempty σ] (d : ℕ) :
    Module.finrank ℝ (sphericalHarmonicSubmodule σ d) =
      Module.finrank ℝ (harmonicSubmodule σ ℝ d) := finrank_range_harmonicSphereRestriction d

/-- `uniformSphereMeasure (EuclideanSpace ℝ σ)` is positive on nonempty open subsets. -/
scoped instance instIsOpenPosMeasureUniformSphereMeasure :
    (uniformSphereMeasure (EuclideanSpace ℝ σ)).IsOpenPosMeasure where
  open_pos U hU := fun ⟨x, hx⟩ ↦
    ((Measure.mem_support_iff_forall x).mp (by simp) U (hU.mem_nhds hx)).ne'

/-- `volume.toSphere` on `EuclideanSpace ℝ σ` is positive on nonempty open subsets. -/
scoped instance instIsOpenPosMeasureToSphereVolume :
    (volume : Measure (EuclideanSpace ℝ σ)).toSphere.IsOpenPosMeasure where
  open_pos U hU := fun ⟨x, hx⟩ ↦ by
    have hne : ((volume : Measure (EuclideanSpace ℝ σ)).toSphere Set.univ)⁻¹ ≠ 0 :=
      ENNReal.inv_ne_zero.mpr (measure_ne_top _ _)
    have hsupp : (volume : Measure (EuclideanSpace ℝ σ)).toSphere.support = Set.univ := by
      rw [← Measure.support_smul_measure _ _ hne, ← uniformSphereMeasure_def,
        support_uniformSphereMeasure]
    exact ((Measure.mem_support_iff_forall x).mp (by simp [hsupp]) U (hU.mem_nhds hx)).ne'

/-- Membership in `sphericalHarmonicLpSubmodule σ d` via `ContinuousMap.toLp`. -/
@[grind =]
theorem mem_sphericalHarmonicLpSubmodule_iff {d : ℕ}
    {f : Lp ℝ 2 (uniformSphereMeasure (EuclideanSpace ℝ σ))} :
    f ∈ sphericalHarmonicLpSubmodule σ d ↔ ∃ Y ∈ sphericalHarmonicSubmodule σ d,
      ContinuousMap.toLp 2 (uniformSphereMeasure (EuclideanSpace ℝ σ)) ℝ Y = f := Iff.rfl

/-- Linear equivalence between `sphericalHarmonicSubmodule σ d` and its `L²` image. -/
def sphericalHarmonicEquivLp (d : ℕ) :
    sphericalHarmonicSubmodule σ d ≃ₗ[ℝ] sphericalHarmonicLpSubmodule σ d :=
  Submodule.equivMapOfInjective _
    (ContinuousMap.toLp_injective (p := 2) (𝕜 := ℝ) (uniformSphereMeasure (EuclideanSpace ℝ σ))) _

/-- Coercing `sphericalHarmonicEquivLp d Y` to `L²(uniformSphereMeasure)` gives `toLp Y`. -/
@[simp, grind =]
theorem coe_sphericalHarmonicEquivLp_apply (d : ℕ) (Y : sphericalHarmonicSubmodule σ d) :
    (sphericalHarmonicEquivLp d Y : Lp ℝ 2 (uniformSphereMeasure (EuclideanSpace ℝ σ))) =
      ContinuousMap.toLp 2 (uniformSphereMeasure (EuclideanSpace ℝ σ)) ℝ (Y : C(_, ℝ)) := rfl

/-- Finite-dimensionality of `sphericalHarmonicLpSubmodule σ d`. -/
instance instFiniteDimensionalSphericalHarmonicLpSubmodule (d : ℕ) :
    FiniteDimensional ℝ (sphericalHarmonicLpSubmodule σ d) :=
  Module.Finite.equiv (sphericalHarmonicEquivLp d)

/-- Completeness of `sphericalHarmonicLpSubmodule σ d`. -/
instance instCompleteSpaceSphericalHarmonicLpSubmodule (d : ℕ) :
    CompleteSpace (sphericalHarmonicLpSubmodule σ d) := FiniteDimensional.completeSpace ℝ _

/-- Dimension of `sphericalHarmonicLpSubmodule σ d` on a nonempty variable set. -/
theorem finrank_sphericalHarmonicLpSubmodule [Nonempty σ] (d : ℕ) :
    Module.finrank ℝ (sphericalHarmonicLpSubmodule σ d) =
      Module.finrank ℝ (harmonicSubmodule σ ℝ d) := by
  rw [← (sphericalHarmonicEquivLp (σ := σ) d).finrank_eq, finrank_sphericalHarmonicSubmodule]

private lemma inner_toLp_eq_integral (μ : Measure (sphere (0 : EuclideanSpace ℝ σ) 1))
    [IsFiniteMeasure μ] (f g : C(sphere (0 : EuclideanSpace ℝ σ) 1, ℝ)) :
    ⟪ContinuousMap.toLp 2 μ ℝ f, ContinuousMap.toLp 2 μ ℝ g⟫ = ∫ u, f u * g u ∂μ := by
  rw [L2.inner_def]; refine integral_congr_ae ?_
  filter_upwards [f.coeFn_toAEEqFun μ, g.coeFn_toAEEqFun μ] with u h₁ h₂; simp [h₁, h₂, mul_comm]

/-- `L²(uniformSphereMeasure)` inner product of spherical harmonics as a sphere integral. -/
theorem inner_sphericalHarmonicEquivLp_eq_integral (d : ℕ)
    (Y₁ Y₂ : sphericalHarmonicSubmodule σ d) :
    ⟪sphericalHarmonicEquivLp d Y₁, sphericalHarmonicEquivLp d Y₂⟫ =
      ∫ u, (Y₁ : C(sphere (0 : EuclideanSpace ℝ σ) 1, ℝ)) u *
        (Y₂ : C(sphere (0 : EuclideanSpace ℝ σ) 1, ℝ)) u
        ∂uniformSphereMeasure (EuclideanSpace ℝ σ) := by
  rw [Submodule.coe_inner, coe_sphericalHarmonicEquivLp_apply, coe_sphericalHarmonicEquivLp_apply]
  exact inner_toLp_eq_integral _ _ _

/-- Point evaluation at `ξ` transferred to `sphericalHarmonicLpSubmodule σ d`. -/
def sphericalHarmonicEvalCLM (d : ℕ) (ξ : sphere (0 : EuclideanSpace ℝ σ) 1) :
    sphericalHarmonicLpSubmodule σ d →L[ℝ] ℝ :=
  (((ContinuousMap.evalCLM ℝ ξ).toLinearMap.comp (sphericalHarmonicSubmodule σ d).subtype).comp
    (sphericalHarmonicEquivLp d).symm.toLinearMap).toContinuousLinearMap

/-- `sphericalHarmonicEvalCLM d ξ Y` evaluates `(sphericalHarmonicEquivLp d).symm Y` at `ξ`. -/
@[simp, grind =]
theorem sphericalHarmonicEvalCLM_apply (d : ℕ) (ξ : sphere (0 : EuclideanSpace ℝ σ) 1)
    (Y : sphericalHarmonicLpSubmodule σ d) :
    sphericalHarmonicEvalCLM d ξ Y =
      ((sphericalHarmonicEquivLp d).symm Y : C(sphere (0 : EuclideanSpace ℝ σ) 1, ℝ)) ξ := rfl

/-- Zonal harmonic $Z_d(\cdot, \xi) \in \mathcal{Y}_d(\sigma)$ centered at `ξ` via Riesz duality. -/
def zonalHarmonic (d : ℕ) (ξ : sphere (0 : EuclideanSpace ℝ σ) 1) :
    sphericalHarmonicSubmodule σ d :=
  (sphericalHarmonicEquivLp d).symm
    ((InnerProductSpace.toDual ℝ (sphericalHarmonicLpSubmodule σ d)).symm
      (sphericalHarmonicEvalCLM d ξ))

/-- Definitional unfolding of `zonalHarmonic` through `InnerProductSpace.toDual`. -/
theorem zonalHarmonic_def (d : ℕ) (ξ : sphere (0 : EuclideanSpace ℝ σ) 1) :
    zonalHarmonic d ξ = (sphericalHarmonicEquivLp d).symm
      ((InnerProductSpace.toDual ℝ (sphericalHarmonicLpSubmodule σ d)).symm
        (sphericalHarmonicEvalCLM d ξ)) := rfl

/-- Inner-product reproducing identity for `zonalHarmonic` in `sphericalHarmonicLpSubmodule`. -/
@[grind =]
theorem inner_sphericalHarmonicEquivLp_zonalHarmonic (d : ℕ) (ξ : sphere (0 : EuclideanSpace ℝ σ) 1)
    (Y : sphericalHarmonicSubmodule σ d) :
    ⟪sphericalHarmonicEquivLp d (zonalHarmonic d ξ), sphericalHarmonicEquivLp d Y⟫ =
      (Y : C(sphere (0 : EuclideanSpace ℝ σ) 1, ℝ)) ξ := by simp [zonalHarmonic_def]

/-- Reproducing identity for `zonalHarmonic` under the `L²(uniformSphereMeasure)` inner product. -/
@[simp, grind =]
theorem inner_toLp_zonalHarmonic (d : ℕ) (ξ : sphere (0 : EuclideanSpace ℝ σ) 1)
    (Y : sphericalHarmonicSubmodule σ d) :
    ⟪ContinuousMap.toLp 2 (uniformSphereMeasure (EuclideanSpace ℝ σ)) ℝ
        (zonalHarmonic d ξ : C(_, ℝ)),
      ContinuousMap.toLp 2 (uniformSphereMeasure (EuclideanSpace ℝ σ)) ℝ (Y : C(_, ℝ))⟫ =
      (Y : C(sphere (0 : EuclideanSpace ℝ σ) 1, ℝ)) ξ := by
  rw [← coe_sphericalHarmonicEquivLp_apply, ← coe_sphericalHarmonicEquivLp_apply,
    ← Submodule.coe_inner, inner_sphericalHarmonicEquivLp_zonalHarmonic]

/-- Reproducing identity for `zonalHarmonic` against `uniformSphereMeasure`. -/
theorem integral_zonalHarmonic_mul (d : ℕ) (ξ : sphere (0 : EuclideanSpace ℝ σ) 1)
    (Y : sphericalHarmonicSubmodule σ d) :
    ∫ u, (zonalHarmonic d ξ : C(sphere (0 : EuclideanSpace ℝ σ) 1, ℝ)) u *
        (Y : C(sphere (0 : EuclideanSpace ℝ σ) 1, ℝ)) u ∂uniformSphereMeasure _ =
      (Y : C(sphere (0 : EuclideanSpace ℝ σ) 1, ℝ)) ξ := by
  rw [← inner_sphericalHarmonicEquivLp_eq_integral, inner_sphericalHarmonicEquivLp_zonalHarmonic]

/-- Uniqueness of `zonalHarmonic d ξ` under the `L²(uniformSphereMeasure)` reproducing identity. -/
theorem eq_zonalHarmonic_of_forall_integral_mul_eq {d : ℕ}
    {ξ : sphere (0 : EuclideanSpace ℝ σ) 1} {Z : sphericalHarmonicSubmodule σ d}
    (hZ : ∀ Y : sphericalHarmonicSubmodule σ d,
      ∫ u, (Z : C(sphere (0 : EuclideanSpace ℝ σ) 1, ℝ)) u *
          (Y : C(sphere (0 : EuclideanSpace ℝ σ) 1, ℝ)) u ∂uniformSphereMeasure _ =
        (Y : C(sphere (0 : EuclideanSpace ℝ σ) 1, ℝ)) ξ) :
    Z = zonalHarmonic d ξ := by
  refine (sphericalHarmonicEquivLp d).injective (ext_inner_right ℝ fun W ↦ ?_)
  obtain ⟨Y, rfl⟩ := (sphericalHarmonicEquivLp d).surjective W
  rw [inner_sphericalHarmonicEquivLp_eq_integral, hZ Y,
    inner_sphericalHarmonicEquivLp_zonalHarmonic]

/-- Non-trivial degree-`2` harmonic witness: `X 0 ^ 2 - X 1 ^ 2 ∈ harmonicSubmodule (Fin 2) ℝ 2`. -/
theorem sub_sq_mem_harmonicSubmodule_fin_two :
    (X 0 ^ 2 - X 1 ^ 2 : MvPolynomial (Fin 2) ℝ) ∈ harmonicSubmodule (Fin 2) ℝ 2 := by
  refine mem_harmonicSubmodule_iff.mpr
    ⟨((isHomogeneous_X ℝ (0 : Fin 2)).pow 2).sub ((isHomogeneous_X ℝ (1 : Fin 2)).pow 2), ?_⟩
  rw [map_sub, laplacian_apply, laplacian_apply, Fin.sum_univ_two, Fin.sum_univ_two]
  have hp0 : pderiv (0 : Fin 2) (X 0 ^ 2 : MvPolynomial (Fin 2) ℝ) = 2 * X 0 := by simp [sq]; ring
  have hp1 : pderiv (1 : Fin 2) (X 1 ^ 2 : MvPolynomial (Fin 2) ℝ) = 2 * X 1 := by simp [sq]; ring
  have h2 (i : Fin 2) : pderiv i (2 : MvPolynomial (Fin 2) ℝ) = 0 := by
    simpa using (pderiv i).map_natCast 2
  rw [hp0, show pderiv (1 : Fin 2) (X 0 ^ 2 : MvPolynomial (Fin 2) ℝ) = 0 by simp [sq],
    show pderiv (0 : Fin 2) (X 1 ^ 2 : MvPolynomial (Fin 2) ℝ) = 0 by simp [sq], hp1]
  simp [h2]

/-- Nonzero spherical harmonic witness `sphereEval (X 0 ^ 2 - X 1 ^ 2)` on `S¹ ⊂ ℝ²`. -/
theorem sphereEval_sub_sq_mem_sphericalHarmonicSubmodule_fin_two :
    sphereEval (X 0 ^ 2 - X 1 ^ 2 : MvPolynomial (Fin 2) ℝ) ∈
      sphericalHarmonicSubmodule (Fin 2) 2 ∧
    sphereEval (X 0 ^ 2 - X 1 ^ 2 : MvPolynomial (Fin 2) ℝ) ≠ 0 :=
  ⟨sphereEval_mem_sphericalHarmonicSubmodule sub_sq_mem_harmonicSubmodule_fin_two, fun h ↦ by
    have heval := congrArg (eval ![1, 0])
      ((mem_harmonicSubmodule_iff.mp sub_sq_mem_harmonicSubmodule_fin_two).1
        |>.eq_zero_of_sphereEval_eq_zero h)
    simp [Matrix.cons_val_zero, Matrix.cons_val_one] at heval⟩

/-- The constant function `sphereEval 1` belongs to `sphericalHarmonicSubmodule σ 0`. -/
theorem sphereEval_one_mem_sphericalHarmonicSubmodule_zero :
    sphereEval (1 : MvPolynomial σ ℝ) ∈ sphericalHarmonicSubmodule σ 0 :=
  sphereEval_mem_sphericalHarmonicSubmodule
    (mem_harmonicSubmodule_iff.mpr ⟨isHomogeneous_one σ ℝ, by simpa using laplacian_C (1 : ℝ)⟩)

/-- Negative witness: on nonempty `σ`, `sphereEval 1 ∉ sphericalHarmonicSubmodule σ 1`. -/
theorem sphereEval_one_notMem_sphericalHarmonicSubmodule_one [Nonempty σ] :
    sphereEval (1 : MvPolynomial σ ℝ) ∉ sphericalHarmonicSubmodule σ 1 := by
  rintro ⟨⟨p, hp⟩, heq⟩
  obtain ⟨u, hu⟩ := exists_norm_eq (E := EuclideanSpace ℝ σ) (by norm_num : (0 : ℝ) ≤ 1)
  let ptPos : sphere (0 : EuclideanSpace ℝ σ) 1 := ⟨u, mem_sphere_zero_iff_norm.mpr hu⟩
  let ptNeg : sphere (0 : EuclideanSpace ℝ σ) 1 := ⟨-u, by simp [hu]⟩
  have hpos : sphereEval p ptPos = 1 := by simpa using congrArg (· ptPos) heq
  have hneg : sphereEval p ptNeg = 1 := by simpa using congrArg (· ptNeg) heq
  have hpt : (fun i ↦ (ptNeg : EuclideanSpace ℝ σ) i) = (-1 : ℝ) • fun i ↦ u i := by
    ext i; simp [ptNeg]
  have hodd : sphereEval p ptNeg = -sphereEval p ptPos := by
    simp only [sphereEval_apply, Algebra.algebraMap_self, RingHom.id_apply]
    rw [hpt, (mem_harmonicSubmodule_iff.mp hp).1.eval_smul]
    simp [ptPos]
  linarith

end Definitions

/-! ### Section 2: Polar–Gaussian moment identity and $L^2$ orthogonality -/

section Orthogonality

variable {σ : Type*} [Fintype σ]

private lemma contDiff_eval_euclidean (R : MvPolynomial σ ℝ) {n : WithTop ℕ∞} :
    ContDiff ℝ n (fun x : EuclideanSpace ℝ σ ↦ eval x R) :=
  (AnalyticOnNhd.eval_continuousLinearMap
    (EuclideanSpace.equiv σ ℝ).toContinuousLinearMap R).contDiff

private lemma integrable_pow_norm_mul_exp_neg_mul_norm_sq (m : ℕ) {b : ℝ} (hb : 0 < b) :
    Integrable (fun x : EuclideanSpace ℝ σ ↦ ‖x‖ ^ m * Real.exp (-b * ‖x‖ ^ 2)) volume := by
  rcases isEmpty_or_nonempty σ with hσ | hσ
  · have : CompactSpace (EuclideanSpace ℝ σ) := Finite.compactSpace
    exact Continuous.integrable_of_hasCompactSupport (by fun_prop) (.of_compactSpace _)
  · refine (integrable_fun_norm_addHaar volume (f := fun r ↦ r ^ m * Real.exp (-b * r ^ 2))).mpr ?_
    set k : ℕ := Module.finrank ℝ (EuclideanSpace ℝ σ) - 1 + m
    refine (integrableOn_rpow_mul_exp_neg_mul_rpow (p := 2) (s := (k : ℝ)) (b := b)
      (by linarith [Nat.cast_nonneg (α := ℝ) k]) two_pos hb).congr_fun (fun r _ ↦ ?_)
      measurableSet_Ioi
    simp only [smul_eq_mul, Real.rpow_natCast, Real.rpow_two, k, pow_add]; ring

private lemma prod_abs_pow_le_norm_pow (s : σ →₀ ℕ) (x : EuclideanSpace ℝ σ) :
    ∏ i ∈ s.support, |x i| ^ s i ≤ ‖x‖ ^ (s.sum fun _ n ↦ n) := by
  classical
  have h (t : Finset σ) : ∏ i ∈ t, |x i| ^ s i ≤ ∏ i ∈ t, ‖x‖ ^ s i := by
    induction t using Finset.induction_on with
    | empty => simp
    | insert a t ha ih =>
      rw [Finset.prod_insert ha, Finset.prod_insert ha]
      exact mul_le_mul (pow_le_pow_left₀ (abs_nonneg _) (PiLp.norm_apply_le x a) _) ih
        (by positivity) (by positivity)
  exact (h s.support).trans_eq (by rw [Finset.prod_pow_eq_pow_sum, Finsupp.sum])

private lemma integrable_eval_mul_exp_neg_mul_norm_sq (R : MvPolynomial σ ℝ) {b : ℝ} (hb : 0 < b) :
    Integrable (fun x : EuclideanSpace ℝ σ ↦ eval x R * Real.exp (-b * ‖x‖ ^ 2)) volume := by
  classical
  induction R using MvPolynomial.induction_on' with
  | monomial s a =>
    refine ((integrable_pow_norm_mul_exp_neg_mul_norm_sq (σ := σ) (s.sum fun _ n ↦ n) hb).const_mul
      |a|).mono' (((contDiff_eval_euclidean (n := 1) _).continuous).mul
        (by fun_prop)).aestronglyMeasurable (Filter.Eventually.of_forall fun x ↦ ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _), eval_monomial, abs_mul,
      Finsupp.prod, mul_assoc]
    gcongr; rw [Finset.abs_prod]; simp_rw [abs_pow]; exact prod_abs_pow_le_norm_pow s x
  | add p q hp hq => exact (hp.add hq).congr (ae_of_all _ fun x ↦ by simp [add_mul])

private lemma integrable_eval_mul_exp_neg_norm_sq (R : MvPolynomial σ ℝ) :
    Integrable (fun x : EuclideanSpace ℝ σ ↦ eval x R * Real.exp (-‖x‖ ^ 2)) volume :=
  (integrable_eval_mul_exp_neg_mul_norm_sq R zero_lt_one).congr (ae_of_all _ fun x ↦ by simp)

/-- Pointwise evaluation of `P(x) Q(x) exp (-‖x‖ ^ 2)` is integrable on `EuclideanSpace ℝ σ`. -/
theorem integrable_eval_mul_eval_mul_exp_neg_norm_sq (P Q : MvPolynomial σ ℝ) :
    Integrable (fun x : EuclideanSpace ℝ σ ↦ eval x P * eval x Q * Real.exp (-‖x‖ ^ 2)) volume :=
  (integrable_eval_mul_exp_neg_norm_sq (P * Q)).congr (ae_of_all _ fun x ↦ by simp)

/-- **Polar–Gaussian moment identity**: on nonempty `σ`, `∫ P(x) Q(x) exp(-‖x‖²) =
(1/2) Γ((|σ| + a + b)/2) ∫_{S(σ)} P Q dμ_S` for homogeneous `P` (deg `a`) and `Q` (deg `b`). -/
theorem integral_eval_mul_eval_mul_exp_neg_norm_sq [Nonempty σ] {P Q : MvPolynomial σ ℝ} {a b : ℕ}
    (hP : P.IsHomogeneous a) (hQ : Q.IsHomogeneous b) :
    ∫ x : EuclideanSpace ℝ σ, eval x P * eval x Q * Real.exp (-‖x‖ ^ 2) =
      (1 / 2 : ℝ) * Real.Gamma ((Fintype.card σ + a + b : ℝ) / 2) * ∫ u,
        sphereEval P u * sphereEval Q u ∂(volume : Measure (EuclideanSpace ℝ σ)).toSphere := by
  rw [TauCeti.integral_eq_integral_Ioi_integral_toSphere _
    (integrable_eval_mul_eval_mul_exp_neg_norm_sq P Q)]
  have hn : 1 ≤ Fintype.card σ := Fintype.card_pos
  have hinner (r : ℝ) (hr : r ∈ Set.Ioi (0 : ℝ)) :
      r ^ (Module.finrank ℝ (EuclideanSpace ℝ σ) - 1) •
        (∫ u : sphere (0 : EuclideanSpace ℝ σ) 1, eval (r • u.val) P * eval (r • u.val) Q *
          Real.exp (-‖r • u.val‖ ^ 2) ∂(volume : Measure (EuclideanSpace ℝ σ)).toSphere) =
      (r ^ ((Fintype.card σ + a + b - 1 : ℕ) : ℝ) * Real.exp (-r ^ (2 : ℝ))) *
        ∫ u : sphere (0 : EuclideanSpace ℝ σ) 1,
          sphereEval P u * sphereEval Q u ∂(volume : Measure (EuclideanSpace ℝ σ)).toSphere := by
    have hru (u : sphere (0 : EuclideanSpace ℝ σ) 1) : eval (r • u.val) P * eval (r • u.val) Q *
        Real.exp (-‖r • u.val‖ ^ 2) =
        (r ^ (a + b) * Real.exp (-r ^ 2)) * (sphereEval P u * sphereEval Q u) := by
      have hc : (r • u.val).ofLp = r • fun i ↦ u.val i := rfl
      rw [hc, hP.eval_smul, hQ.eval_smul, sphereEval_apply, sphereEval_apply,
        norm_smul, norm_eq_of_mem_sphere u, mul_one,
        Real.norm_of_nonneg (Set.mem_Ioi.mp hr).le, pow_add]
      simp only [Algebra.algebraMap_self, RingHom.id_apply]; ring
    rw [integral_congr_ae (ae_of_all _ hru), integral_const_mul, smul_eq_mul,
      finrank_euclideanSpace, Real.rpow_natCast, Real.rpow_two, ← mul_assoc]
    congr 1
    rw [← mul_assoc, ← pow_add,
      show Fintype.card σ - 1 + (a + b) = Fintype.card σ + a + b - 1 by omega]
  rw [setIntegral_congr_fun measurableSet_Ioi hinner, integral_mul_const]
  congr 1
  rw [integral_rpow_mul_exp_neg_rpow two_pos (lt_of_lt_of_le (by norm_num) (Nat.cast_nonneg _)),
    show ((Fintype.card σ + a + b - 1 : ℕ) : ℝ) + 1 = Fintype.card σ + a + b from
      mod_cast Nat.sub_add_cancel (by omega)]

private lemma differentiableAt_eval_mul_exp_neg_half_norm_sq (R : MvPolynomial σ ℝ)
    (x : EuclideanSpace ℝ σ) :
    DifferentiableAt ℝ (fun y : EuclideanSpace ℝ σ ↦ eval y R * Real.exp (-‖y‖ ^ 2 / 2)) x :=
  ((contDiff_eval_euclidean (n := 1) R).differentiable one_ne_zero x).mul
    (((contDiff_norm_sq ℝ (n := 1)).neg.div_const 2).exp.differentiable one_ne_zero x)

private lemma fderiv_eval_mul_exp_neg_half_norm_sq_single [DecidableEq σ]
    (R : MvPolynomial σ ℝ) (x : EuclideanSpace ℝ σ) (i : σ) :
    fderiv ℝ (fun y : EuclideanSpace ℝ σ ↦ eval y R * Real.exp (-‖y‖ ^ 2 / 2)) x
        (EuclideanSpace.single i 1) =
      eval x (pderiv i R - X i * R) * Real.exp (-‖x‖ ^ 2 / 2) := by
  have hR := ((contDiff_eval_euclidean (n := 1) R).differentiable one_ne_zero x).hasFDerivAt
  have h1 : HasFDerivAt (fun y : EuclideanSpace ℝ σ ↦ -‖y‖ ^ 2 / 2)
      (-(1 / 2 : ℝ) • (2 • innerSL ℝ x)) x := by
    simpa [neg_div, div_eq_inv_mul] using
      (hasStrictFDerivAt_norm_sq x).hasFDerivAt.const_mul (-(1 / 2 : ℝ))
  rw [(hR.fun_mul h1.exp).fderiv]
  simp only [add_apply, smul_apply, fderiv_eval_euclidean_single, innerSL_apply_apply,
    EuclideanSpace.inner_single_right, one_mul, starRingEnd_apply, star_trivial, smul_eq_mul,
    map_sub, map_mul, eval_X]
  ring

private lemma sum_second_hermite_op {R : MvPolynomial σ ℝ} {m : ℕ}
    (hR : R.IsHomogeneous m) (hΔ : laplacian R = 0) :
    (∑ i : σ, (pderiv i (pderiv i R - X i * R) - X i * (pderiv i R - X i * R))) =
      normSq σ ℝ * R - C (2 * (m : ℝ) + Fintype.card σ) * R := by
  classical
  have hterm (i : σ) : pderiv i (pderiv i R - X i * R) - X i * (pderiv i R - X i * R) =
      pderiv i (pderiv i R) - 2 * (X i * pderiv i R) - R + X i ^ 2 * R := by
    simp only [map_sub, pderiv_mul, pderiv_X_self]; ring
  simp_rw [hterm]
  have hlap : ∑ i : σ, pderiv i (pderiv i R) = 0 := by rw [← laplacian_apply, hΔ]
  calc
    ∑ i : σ, (pderiv i (pderiv i R) - 2 * (X i * pderiv i R) - R + X i ^ 2 * R)
      = (∑ i : σ, pderiv i (pderiv i R)) - 2 * (∑ i : σ, X i * pderiv i R) -
          (∑ _i : σ, R) + (∑ i : σ, X i ^ 2) * R := by
        simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.mul_sum, Finset.sum_mul]
    _ = normSq σ ℝ * R - C (2 * (m : ℝ) + Fintype.card σ) * R := by
        rw [hlap, hR.sum_X_mul_pderiv, Finset.sum_const, Finset.card_univ, ← normSq_def]
        simp only [nsmul_eq_mul, map_add, map_mul, map_ofNat, map_natCast]; ring

private lemma integral_hermite_op_eq_neg_dirichlet (P Q : MvPolynomial σ ℝ) :
    ∫ x : EuclideanSpace ℝ σ, eval x
        (Q * ∑ i : σ, (pderiv i (pderiv i P - X i * P) - X i * (pderiv i P - X i * P))) *
        Real.exp (-‖x‖ ^ 2) = -∑ i : σ, ∫ x : EuclideanSpace ℝ σ,
      eval x ((pderiv i Q - X i * Q) * (pderiv i P - X i * P)) * Real.exp (-‖x‖ ^ 2) := by
  classical
  have hprod_exp (x : EuclideanSpace ℝ σ) :
      Real.exp (-‖x‖ ^ 2 / 2) * Real.exp (-‖x‖ ^ 2 / 2) = Real.exp (-‖x‖ ^ 2) := by
    rw [← Real.exp_add]; congr 1; ring
  have hsum_fn : (fun x : EuclideanSpace ℝ σ ↦
      eval x (Q * ∑ i : σ, (pderiv i (pderiv i P - X i * P) - X i * (pderiv i P - X i * P))) *
        Real.exp (-‖x‖ ^ 2)) = fun x : EuclideanSpace ℝ σ ↦ ∑ i : σ, eval x
          (Q * (pderiv i (pderiv i P - X i * P) - X i * (pderiv i P - X i * P))) *
            Real.exp (-‖x‖ ^ 2) := by funext x; rw [Finset.mul_sum, map_sum, Finset.sum_mul]
  rw [hsum_fn, integral_finsetSum _ fun i _ ↦ integrable_eval_mul_exp_neg_norm_sq _,
    ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  set w : EuclideanSpace ℝ σ → ℝ := fun x ↦ eval x (pderiv i P - X i * P) * Real.exp (-‖x‖ ^ 2 / 2)
  set v : EuclideanSpace ℝ σ → ℝ := fun x ↦ eval x Q * Real.exp (-‖x‖ ^ 2 / 2)
  have h1 : (fun x : EuclideanSpace ℝ σ ↦
      eval x (Q * (pderiv i (pderiv i P - X i * P) - X i * (pderiv i P - X i * P))) *
        Real.exp (-‖x‖ ^ 2)) = fun x ↦ v x * fderiv ℝ w x (EuclideanSpace.single i 1) := by
    funext x; rw [fderiv_eval_mul_exp_neg_half_norm_sq_single (pderiv i P - X i * P) x i, eval_mul]
    dsimp only [v]; linear_combination eval x Q *
      eval x (pderiv i (pderiv i P - X i * P) - X i * (pderiv i P - X i * P)) * (hprod_exp x).symm
  have h2 : (fun x : EuclideanSpace ℝ σ ↦
      eval x ((pderiv i Q - X i * Q) * (pderiv i P - X i * P)) * Real.exp (-‖x‖ ^ 2)) =
      fun x ↦ fderiv ℝ v x (EuclideanSpace.single i 1) * w x := by
    funext x; rw [fderiv_eval_mul_exp_neg_half_norm_sq_single Q x i, eval_mul]; dsimp only [w]
    linear_combination eval x (pderiv i Q - X i * Q) * eval x (pderiv i P - X i * P) *
      (hprod_exp x).symm
  have hint3 : Integrable (fun x ↦ v x * w x) volume :=
    (integrable_eval_mul_exp_neg_norm_sq (Q * (pderiv i P - X i * P))).congr (ae_of_all _ fun x ↦ by
      dsimp only [v, w]; rw [eval_mul]
      linear_combination eval x Q * eval x (pderiv i P - X i * P) * (hprod_exp x).symm)
  rw [h1, h2]
  exact integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable
    (h2 ▸ integrable_eval_mul_exp_neg_norm_sq _) (h1 ▸ integrable_eval_mul_exp_neg_norm_sq _) hint3
    (fun x _ ↦ differentiableAt_eval_mul_exp_neg_half_norm_sq Q x)
    (fun x _ ↦ differentiableAt_eval_mul_exp_neg_half_norm_sq (pderiv i P - X i * P) x)

/-- Gaussian orthogonality of homogeneous harmonic polynomials of distinct degrees. -/
theorem integral_eval_mul_eval_mul_exp_neg_norm_sq_eq_zero_of_ne {P Q : MvPolynomial σ ℝ} {a b : ℕ}
    (hP : P ∈ harmonicSubmodule σ ℝ a) (hQ : Q ∈ harmonicSubmodule σ ℝ b) (hab : a ≠ b) :
    ∫ x : EuclideanSpace ℝ σ, eval x P * eval x Q * Real.exp (-‖x‖ ^ 2) = 0 := by
  obtain ⟨hPa, hΔP⟩ := mem_harmonicSubmodule_iff.mp hP
  obtain ⟨hQb, hΔQ⟩ := mem_harmonicSubmodule_iff.mp hQ
  have hsymm : ∫ x : EuclideanSpace ℝ σ, eval x
        (Q * (normSq σ ℝ * P - C (2 * (a : ℝ) + Fintype.card σ) * P)) * Real.exp (-‖x‖ ^ 2) =
      ∫ x : EuclideanSpace ℝ σ, eval x
        (P * (normSq σ ℝ * Q - C (2 * (b : ℝ) + Fintype.card σ) * Q)) * Real.exp (-‖x‖ ^ 2) := by
    rw [← sum_second_hermite_op hPa hΔP, ← sum_second_hermite_op hQb hΔQ,
      integral_hermite_op_eq_neg_dirichlet P Q, integral_hermite_op_eq_neg_dirichlet Q P]
    congr 1; refine Finset.sum_congr rfl fun i _ ↦ ?_
    congr 1; funext x; rw [mul_comm (pderiv i Q - X i * Q)]
  have hlin (R S : MvPolynomial σ ℝ) (m : ℕ) : (fun x : EuclideanSpace ℝ σ ↦ eval x
      (S * (normSq σ ℝ * R - C (2 * (m : ℝ) + Fintype.card σ) * R)) * Real.exp (-‖x‖ ^ 2)) =
      fun x : EuclideanSpace ℝ σ ↦ eval x (normSq σ ℝ * (R * S)) * Real.exp (-‖x‖ ^ 2) -
        (2 * (m : ℝ) + Fintype.card σ) * (eval x (R * S) * Real.exp (-‖x‖ ^ 2)) := by
    funext x; simp only [map_mul, map_sub, eval_C]; ring
  have hintNorm := integrable_eval_mul_exp_neg_norm_sq (normSq σ ℝ * (P * Q))
  have hintPQ := integrable_eval_mul_exp_neg_norm_sq (P * Q)
  rw [hlin P Q a, hlin Q P b, mul_comm Q P, integral_sub hintNorm (hintPQ.const_mul _),
    integral_sub hintNorm (hintPQ.const_mul _), integral_const_mul, integral_const_mul] at hsymm
  have hdiff : 2 * ((b : ℝ) - (a : ℝ)) *
      ∫ x : EuclideanSpace ℝ σ, eval x (P * Q) * Real.exp (-‖x‖ ^ 2) = 0 := by linarith
  have h0 := (mul_eq_zero.mp hdiff).resolve_left
    (mul_ne_zero two_ne_zero (sub_ne_zero.mpr (by exact_mod_cast hab.symm)))
  simpa [map_mul, mul_assoc] using h0

/-- **Spherical orthogonality (`volume.toSphere`)**: distinct-degree harmonic polynomials are
orthogonal on the unit sphere. -/
theorem integral_sphereEval_mul_toSphere_eq_zero_of_ne {P Q : MvPolynomial σ ℝ} {a b : ℕ}
    (hP : P ∈ harmonicSubmodule σ ℝ a) (hQ : Q ∈ harmonicSubmodule σ ℝ b) (hab : a ≠ b) :
    ∫ u : sphere (0 : EuclideanSpace ℝ σ) 1,
      sphereEval P u * sphereEval Q u ∂(volume : Measure (EuclideanSpace ℝ σ)).toSphere = 0 := by
  rcases isEmpty_or_nonempty σ with hσ | hσ
  · have : Subsingleton (EuclideanSpace ℝ σ) := inferInstance
    have : IsEmpty (sphere (0 : EuclideanSpace ℝ σ) 1) := ⟨fun u ↦ by
      simpa [Subsingleton.elim u.val 0] using norm_eq_of_mem_sphere u⟩
    exact integral_of_isEmpty
  · have hgauss := integral_eval_mul_eval_mul_exp_neg_norm_sq
      (mem_harmonicSubmodule_iff.mp hP).1 (mem_harmonicSubmodule_iff.mp hQ).1
    rw [integral_eval_mul_eval_mul_exp_neg_norm_sq_eq_zero_of_ne hP hQ hab] at hgauss
    have hc : (0 : ℝ) < Fintype.card σ := Nat.cast_pos.mpr Fintype.card_pos
    exact (mul_eq_zero.mp hgauss.symm).resolve_left
      (mul_pos (by norm_num) (Real.Gamma_pos_of_pos (by positivity))).ne'

/-- **Spherical orthogonality for the uniform sphere law**: homogeneous harmonic polynomials of
distinct degrees are orthogonal under `uniformSphereMeasure`. -/
theorem integral_sphereEval_mul_uniformSphereMeasure_eq_zero_of_ne {P Q : MvPolynomial σ ℝ}
    {a b : ℕ} (hP : P ∈ harmonicSubmodule σ ℝ a) (hQ : Q ∈ harmonicSubmodule σ ℝ b) (hab : a ≠ b) :
    ∫ u, sphereEval P u * sphereEval Q u ∂uniformSphereMeasure (EuclideanSpace ℝ σ) = 0 := by
  rw [uniformSphereMeasure_def, integral_smul_measure,
    integral_sphereEval_mul_toSphere_eq_zero_of_ne hP hQ hab, smul_zero]

variable (σ) in
/-- Degree-`d` spherical harmonic subspace embedded in `Lp ℝ 2 (volume.toSphere)`. -/
def sphericalHarmonicToSphereLpSubmodule (d : ℕ) :
    Submodule ℝ (Lp ℝ 2 (volume : Measure (EuclideanSpace ℝ σ)).toSphere) :=
  (sphericalHarmonicSubmodule σ d).map
    (ContinuousMap.toLp 2 (volume : Measure (EuclideanSpace ℝ σ)).toSphere ℝ).toLinearMap

variable (σ) in
/-- Definitional unfolding of `sphericalHarmonicToSphereLpSubmodule`. -/
theorem sphericalHarmonicToSphereLpSubmodule_def (d : ℕ) :
    sphericalHarmonicToSphereLpSubmodule σ d = (sphericalHarmonicSubmodule σ d).map
      (ContinuousMap.toLp 2 (volume : Measure (EuclideanSpace ℝ σ)).toSphere ℝ).toLinearMap := rfl

/-- Membership in `sphericalHarmonicToSphereLpSubmodule σ d` via `ContinuousMap.toLp`. -/
@[grind =]
theorem mem_sphericalHarmonicToSphereLpSubmodule_iff {d : ℕ}
    {f : Lp ℝ 2 (volume : Measure (EuclideanSpace ℝ σ)).toSphere} :
    f ∈ sphericalHarmonicToSphereLpSubmodule σ d ↔ ∃ Y ∈ sphericalHarmonicSubmodule σ d,
      ContinuousMap.toLp 2 (volume : Measure (EuclideanSpace ℝ σ)).toSphere ℝ Y = f := Iff.rfl

/-- Finite-dimensionality of `sphericalHarmonicToSphereLpSubmodule σ d`. -/
instance instFiniteDimensionalSphericalHarmonicToSphereLpSubmodule (d : ℕ) :
    FiniteDimensional ℝ (sphericalHarmonicToSphereLpSubmodule σ d) := by
  rw [sphericalHarmonicToSphereLpSubmodule_def, sphericalHarmonicSubmodule_def,
    ← LinearMap.range_comp]; exact LinearMap.finiteDimensional_range _

/-- Completeness of `sphericalHarmonicToSphereLpSubmodule σ d`. -/
instance instCompleteSpaceSphericalHarmonicToSphereLpSubmodule (d : ℕ) :
    CompleteSpace (sphericalHarmonicToSphereLpSubmodule σ d) := FiniteDimensional.completeSpace ℝ _

private lemma orthogonalFamily_map_toLp
    (μ : Measure (sphere (0 : EuclideanSpace ℝ σ) 1)) [IsFiniteMeasure μ]
    (h0 : ∀ {P Q : MvPolynomial σ ℝ} {a b : ℕ},
      P ∈ harmonicSubmodule σ ℝ a → Q ∈ harmonicSubmodule σ ℝ b → a ≠ b →
        ∫ u, sphereEval P u * sphereEval Q u ∂μ = 0) :
    OrthogonalFamily ℝ
      (fun d : ℕ ↦ (sphericalHarmonicSubmodule σ d).map (ContinuousMap.toLp 2 μ ℝ).toLinearMap)
      (fun d ↦ ((sphericalHarmonicSubmodule σ d).map
        (ContinuousMap.toLp 2 μ ℝ).toLinearMap).subtypeₗᵢ) := by
  rintro a b hab ⟨f, Yf, hYf, hf⟩ ⟨g, Yg, hYg, hg⟩
  rcases mem_sphericalHarmonicSubmodule_iff.mp hYf with ⟨P, hP, hPYf⟩
  rcases mem_sphericalHarmonicSubmodule_iff.mp hYg with ⟨Q, hQ, hQYg⟩
  change ⟪f, g⟫ = 0
  rw [← hf, ← hg, ← hPYf, ← hQYg]
  exact (inner_toLp_eq_integral μ _ _).trans (h0 hP hQ hab)

/-- Pairwise orthogonality of `(sphericalHarmonicLpSubmodule σ d)` in `L²(uniformSphereMeasure)`. -/
theorem orthogonalFamily_sphericalHarmonicLpSubmodule :
    OrthogonalFamily ℝ (fun d : ℕ ↦ sphericalHarmonicLpSubmodule σ d)
      (fun d ↦ (sphericalHarmonicLpSubmodule σ d).subtypeₗᵢ) :=
  orthogonalFamily_map_toLp _ integral_sphereEval_mul_uniformSphereMeasure_eq_zero_of_ne

/-- Pairwise orthogonality of `sphericalHarmonicToSphereLpSubmodule` in `L²(volume.toSphere)`. -/
theorem orthogonalFamily_sphericalHarmonicToSphereLpSubmodule :
    OrthogonalFamily ℝ (fun d : ℕ ↦ sphericalHarmonicToSphereLpSubmodule σ d)
      (fun d ↦ (sphericalHarmonicToSphereLpSubmodule σ d).subtypeₗᵢ) :=
  orthogonalFamily_map_toLp _ integral_sphereEval_mul_toSphere_eq_zero_of_ne

end Orthogonality

/-! ### Section 3: Stone–Weierstrass uniform density and $L^2$ completeness -/

section Completeness

variable {σ : Type*} [Fintype σ]

/-- Restricted polynomials separate points on the unit sphere for every `[Fintype σ]`. -/
theorem sphereEval_range_separatesPoints : (sphereEval (σ := σ) (R := ℝ)).range.SeparatesPoints :=
  separatesPoints_range_sphereEval

/-- **Stone–Weierstrass uniform polynomial density**: polynomial restrictions are uniformly dense in
`C(sphere 0 1, ℝ)` for every finite index type `σ`. -/
theorem sphereEval_range_topologicalClosure :
    (sphereEval (σ := σ) (R := ℝ)).range.topologicalClosure = ⊤ :=
  topologicalClosure_range_sphereEval

/-- **Spherical harmonic degree reduction**: on nonempty `σ`, if `p.totalDegree ≤ D` then
`sphereEval p ∈ ⨆ d ≤ D, sphericalHarmonicSubmodule σ d`. -/
@[nolint unusedArguments]
theorem sphereEval_mem_biSup_sphericalHarmonicSubmodule [Nonempty σ]
    {p : MvPolynomial σ ℝ} {D : ℕ} (hp : p.totalDegree ≤ D) :
    sphereEval p ∈ ⨆ (d : ℕ) (_ : d ≤ D), sphericalHarmonicSubmodule σ d := by
  rw [(sum_homogeneousComponent (φ := p)).symm, map_sum]
  refine Submodule.sum_mem _ fun m hm ↦ ?_
  have hmD : m ≤ D := by have := Finset.mem_range.mp hm; omega
  have hmem : homogeneousComponent m p ∈ homogeneousSubmodule σ ℝ m :=
    homogeneousComponent_isHomogeneous m p
  rw [homogeneousSubmodule_eq_iSup_map_mulLeft_normSq_pow] at hmem
  have hle : (⨆ k ≤ m / 2,
      (harmonicSubmodule σ ℝ (m - 2 * k)).map (LinearMap.mulLeft ℝ (normSq σ ℝ ^ k))).map
        sphereEval.toLinearMap ≤ ⨆ (d : ℕ) (_ : d ≤ D), sphericalHarmonicSubmodule σ d := by
    rw [Submodule.map_iSup]; refine iSup_le fun k ↦ ?_
    rw [Submodule.map_iSup]; refine iSup_le fun _ ↦ ?_; rintro _ ⟨q, ⟨h, hh, rfl⟩, rfl⟩
    refine Submodule.mem_iSup_of_mem (m - 2 * k)
      (Submodule.mem_iSup_of_mem (Nat.sub_le_of_le_add (by omega)) ?_)
    change sphereEval (normSq σ ℝ ^ k * h) ∈ _
    rw [map_mul, map_pow, sphereEval_normSq, one_pow, one_mul]
    exact sphereEval_mem_sphericalHarmonicSubmodule hh
  exact hle (Submodule.mem_map_of_mem (f := sphereEval.toLinearMap) hmem)

/-- On nonempty `σ`, `⨆ d, sphericalHarmonicSubmodule σ d` equals the range of `sphereEval`. -/
theorem iSup_sphericalHarmonicSubmodule_eq_range_sphereEval [Nonempty σ] :
    (⨆ d : ℕ, sphericalHarmonicSubmodule σ d) = (sphereEval (σ := σ)).range.toSubmodule := by
  refine le_antisymm (iSup_le fun d f hf ↦ ?_) fun f ⟨p, hp⟩ ↦ hp ▸ ?_
  · rcases mem_sphericalHarmonicSubmodule_iff.mp hf with ⟨p, -, rfl⟩; exact ⟨p, rfl⟩
  · exact (iSup_le fun d ↦ iSup_le fun _ ↦ le_iSup (sphericalHarmonicSubmodule σ) d)
      (sphereEval_mem_biSup_sphericalHarmonicSubmodule le_rfl)

/-- **Uniform density of spherical harmonics** in `C(sphere 0 1, ℝ)` on nonempty `σ`. -/
theorem topologicalClosure_iSup_sphericalHarmonicSubmodule [Nonempty σ] :
    (⨆ d : ℕ, sphericalHarmonicSubmodule σ d).topologicalClosure = ⊤ := by
  rw [iSup_sphericalHarmonicSubmodule_eq_range_sphereEval, eq_top_iff]; rintro f -
  have hmem : f ∈ ((sphereEval (σ := σ) (R := ℝ)).range.topologicalClosure : Set C(_, ℝ)) := by
    rw [sphereEval_range_topologicalClosure]; trivial
  rw [Subalgebra.topologicalClosure_coe] at hmem
  rwa [← SetLike.mem_coe, Submodule.topologicalClosure_coe]

private lemma topologicalClosure_map_toLp_iSup_eq_top [Nonempty σ]
    (μ : Measure (sphere (0 : EuclideanSpace ℝ σ) 1)) [IsFiniteMeasure μ] :
    ((⨆ d : ℕ, sphericalHarmonicSubmodule σ d).map
      (ContinuousMap.toLp 2 μ ℝ).toLinearMap).topologicalClosure = ⊤ := by
  rw [eq_top_iff]; rintro g -
  change g ∈ (((⨆ d : ℕ, sphericalHarmonicSubmodule σ d).map
    (ContinuousMap.toLp 2 μ ℝ).toLinearMap).topologicalClosure : Set (Lp ℝ 2 μ))
  rw [Submodule.topologicalClosure_coe, Metric.mem_closure_iff]; intro ε hε
  obtain ⟨h, ⟨f, rfl⟩, hh⟩ := Metric.mem_closure_iff.mp
    (ContinuousMap.toLp_denseRange ℝ μ (p := 2) ℝ ENNReal.ofNat_ne_top g) (ε / 2) (half_pos hε)
  set Cnorm : ℝ := ‖ContinuousMap.toLp (E := ℝ) 2 μ ℝ‖ + 1
  have hCpos : 0 < Cnorm := by dsimp [Cnorm]; positivity
  have hf_mem : f ∈ closure
      ((⨆ d : ℕ, sphericalHarmonicSubmodule σ d : Submodule ℝ _) : Set C(_, ℝ)) := by
    rw [← Submodule.topologicalClosure_coe, topologicalClosure_iSup_sphericalHarmonicSubmodule]
    trivial
  obtain ⟨Y, hY, distY⟩ := Metric.mem_closure_iff.mp hf_mem ((ε / 2) / Cnorm)
    (div_pos (half_pos hε) hCpos)
  refine ⟨ContinuousMap.toLp 2 μ ℝ Y, Submodule.mem_map_of_mem hY,
    (dist_triangle g (ContinuousMap.toLp 2 μ ℝ f) _).trans_lt
      ((add_lt_add_of_lt_of_le hh ?_).trans_eq (add_halves ε))⟩
  rw [dist_eq_norm, ← map_sub]
  calc ‖ContinuousMap.toLp 2 μ ℝ (f - Y)‖
    _ ≤ ‖ContinuousMap.toLp 2 μ ℝ‖ * ‖f - Y‖ := (ContinuousMap.toLp 2 μ ℝ).le_opNorm (f - Y)
    _ ≤ Cnorm * ‖f - Y‖ := mul_le_mul_of_nonneg_right (by dsimp [Cnorm]; linarith) (norm_nonneg _)
    _ = Cnorm * dist f Y := by rw [dist_eq_norm]
    _ ≤ Cnorm * ((ε / 2) / Cnorm) := mul_le_mul_of_nonneg_left distY.le hCpos.le
    _ = ε / 2 := mul_div_cancel₀ _ hCpos.ne'

private lemma span_sigma_stdOrthonormalBasis_eq_iSup {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (V : ℕ → Submodule ℝ E) [∀ d, FiniteDimensional ℝ (V d)] :
    Submodule.span ℝ (Set.range fun a : Σ d : ℕ, Fin (Module.finrank ℝ (V d)) ↦
      (V a.1).subtypeₗᵢ (stdOrthonormalBasis ℝ (V a.1) a.2)) = ⨆ d : ℕ, V d := by
  refine le_antisymm (Submodule.span_le.mpr ?_) (iSup_le fun d f hf ↦ ?_)
  · rintro _ ⟨⟨d, j⟩,
    rfl⟩; exact Submodule.mem_iSup_of_mem d (stdOrthonormalBasis ℝ (V d) j).property
  · have hval := congrArg Subtype.val ((stdOrthonormalBasis ℝ (V d)).sum_repr' ⟨f, hf⟩)
    simp only [Submodule.coe_sum, Submodule.coe_smul_of_tower] at hval
    exact hval ▸ Submodule.sum_mem _ fun j _ ↦
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨⟨d, j⟩, rfl⟩)

/-- `(⨆ d, sphericalHarmonicLpSubmodule σ d)ᗮ = ⊥` in `L²(uniformSphereMeasure)` on nonempty `σ`. -/
theorem orthogonal_iSup_sphericalHarmonicLpSubmodule_eq_bot [Nonempty σ] :
    (⨆ d : ℕ, sphericalHarmonicLpSubmodule σ d)ᗮ = ⊥ := by
  rw [← Submodule.orthogonal_eq_top_iff, Submodule.orthogonal_orthogonal_eq_closure]
  simpa only [sphericalHarmonicLpSubmodule_def, ← Submodule.map_iSup] using
    topologicalClosure_map_toLp_iSup_eq_top (uniformSphereMeasure (EuclideanSpace ℝ σ))

/-- `(⨆ d, sphericalHarmonicToSphereLpSubmodule σ d)ᗮ = ⊥` in `L²(volume.toSphere)` on nonempty
`σ`. -/
theorem orthogonal_iSup_sphericalHarmonicToSphereLpSubmodule_eq_bot [Nonempty σ] :
    (⨆ d : ℕ, sphericalHarmonicToSphereLpSubmodule σ d)ᗮ = ⊥ := by
  rw [← Submodule.orthogonal_eq_top_iff, Submodule.orthogonal_orthogonal_eq_closure]
  simpa only [sphericalHarmonicToSphereLpSubmodule_def, ← Submodule.map_iSup] using
    topologicalClosure_map_toLp_iSup_eq_top (volume : Measure (EuclideanSpace ℝ σ)).toSphere

/-- Complete pure-degree orthonormal `HilbertBasis` of `L²(uniformSphereMeasure)`. -/
def sphericalHarmonicHilbertBasis [Nonempty σ] :
    HilbertBasis (Σ d : ℕ, Fin (Module.finrank ℝ (sphericalHarmonicLpSubmodule σ d))) ℝ
      (Lp ℝ 2 (uniformSphereMeasure (EuclideanSpace ℝ σ))) :=
  .mkOfOrthogonalEqBot (orthogonalFamily_sphericalHarmonicLpSubmodule.orthonormal_sigma_orthonormal
    fun d ↦ (stdOrthonormalBasis ℝ (sphericalHarmonicLpSubmodule σ d)).orthonormal)
    (by rw [span_sigma_stdOrthonormalBasis_eq_iSup,
      orthogonal_iSup_sphericalHarmonicLpSubmodule_eq_bot])

/-- Each element of `sphericalHarmonicHilbertBasis` belongs to its pure-degree subspace. -/
theorem sphericalHarmonicHilbertBasis_mem [Nonempty σ]
    (idx : Σ d : ℕ, Fin (Module.finrank ℝ (sphericalHarmonicLpSubmodule σ d))) :
    sphericalHarmonicHilbertBasis idx ∈ sphericalHarmonicLpSubmodule σ idx.1 := by
  rw [sphericalHarmonicHilbertBasis, HilbertBasis.coe_mkOfOrthogonalEqBot]
  exact (stdOrthonormalBasis ℝ (sphericalHarmonicLpSubmodule σ idx.1) idx.2).property

/-- Complete pure-degree orthonormal `HilbertBasis` of `L²(volume.toSphere)`. -/
def sphericalHarmonicToSphereHilbertBasis [Nonempty σ] :
    HilbertBasis (Σ d : ℕ, Fin (Module.finrank ℝ (sphericalHarmonicToSphereLpSubmodule σ d))) ℝ
      (Lp ℝ 2 (volume : Measure (EuclideanSpace ℝ σ)).toSphere) :=
  .mkOfOrthogonalEqBot
    (orthogonalFamily_sphericalHarmonicToSphereLpSubmodule.orthonormal_sigma_orthonormal fun d ↦
      (stdOrthonormalBasis ℝ (sphericalHarmonicToSphereLpSubmodule σ d)).orthonormal)
    (by rw [span_sigma_stdOrthonormalBasis_eq_iSup,
      orthogonal_iSup_sphericalHarmonicToSphereLpSubmodule_eq_bot])

/-- Each element of `sphericalHarmonicToSphereHilbertBasis` belongs to its pure-degree subspace. -/
theorem sphericalHarmonicToSphereHilbertBasis_mem [Nonempty σ]
    (idx : Σ d : ℕ, Fin (Module.finrank ℝ (sphericalHarmonicToSphereLpSubmodule σ d))) :
    sphericalHarmonicToSphereHilbertBasis idx ∈ sphericalHarmonicToSphereLpSubmodule σ idx.1 := by
  rw [sphericalHarmonicToSphereHilbertBasis, HilbertBasis.coe_mkOfOrthogonalEqBot]
  exact (stdOrthonormalBasis ℝ (sphericalHarmonicToSphereLpSubmodule σ idx.1) idx.2).property

end Completeness

/-! ### Section 4: Addition theorem, orthogonal invariance, norm bounds, and witnesses -/

section ZonalAddition

variable {σ : Type*} [Fintype σ]

/-- **Addition theorem**: `Z_d(η, ξ) = ∑ j, Y_j(η) Y_j(ξ)` in any `L²(uniformSphereMeasure)`
orthonormal basis `b` of `sphericalHarmonicLpSubmodule σ d`. -/
theorem zonalHarmonic_apply_eq_sum_orthonormalBasis {J : Type*} [Fintype J] (d : ℕ)
    (b : OrthonormalBasis J ℝ (sphericalHarmonicLpSubmodule σ d))
    (ξ η : sphere (0 : EuclideanSpace ℝ σ) 1) :
    (zonalHarmonic d ξ : C(sphere (0 : EuclideanSpace ℝ σ) 1, ℝ)) η = ∑ j : J,
      ((sphericalHarmonicEquivLp d).symm (b j) : C(sphere (0 : EuclideanSpace ℝ σ) 1, ℝ)) η *
        ((sphericalHarmonicEquivLp d).symm (b j) : C(sphere (0 : EuclideanSpace ℝ σ) 1, ℝ)) ξ := by
  have hsymm := congrArg (sphericalHarmonicEquivLp d).symm
    (b.sum_repr' (sphericalHarmonicEquivLp d (zonalHarmonic d ξ)))
  rw [LinearEquiv.symm_apply_apply, map_sum] at hsymm
  have heval := congrArg (fun Y : sphericalHarmonicSubmodule σ d ↦ (Y : C(_, ℝ)) η) hsymm
  simp only [Submodule.coe_sum, sum_apply, map_smul, Submodule.coe_smul_of_tower,
    smul_apply, smul_eq_mul] at heval
  rw [← heval]; refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [real_inner_comm, ← (sphericalHarmonicEquivLp d).apply_symm_apply (b j),
    inner_sphericalHarmonicEquivLp_zonalHarmonic, (sphericalHarmonicEquivLp d).symm_apply_apply,
    mul_comm]

/-- Symmetry of the zonal reproducing kernel: `Z_d(η, ξ) = Z_d(ξ, η)`. -/
theorem zonalHarmonic_symm (d : ℕ) (ξ η : sphere (0 : EuclideanSpace ℝ σ) 1) :
    (zonalHarmonic d ξ : C(sphere (0 : EuclideanSpace ℝ σ) 1, ℝ)) η =
      (zonalHarmonic d η : C(sphere (0 : EuclideanSpace ℝ σ) 1, ℝ)) ξ := by
  let b := stdOrthonormalBasis ℝ (sphericalHarmonicLpSubmodule σ d)
  rw [zonalHarmonic_apply_eq_sum_orthonormalBasis d b ξ η,
    zonalHarmonic_apply_eq_sum_orthonormalBasis d b η ξ]
  exact Finset.sum_congr rfl fun j _ ↦ mul_comm _ _

private lemma comp_unitSphereEquiv_mem_sphericalHarmonicSubmodule
    (U : EuclideanSpace ℝ σ ≃ₗᵢ[ℝ] EuclideanSpace ℝ σ) (d : ℕ)
    {f : C(sphere (0 : EuclideanSpace ℝ σ) 1, ℝ)} (hf : f ∈ sphericalHarmonicSubmodule σ d) :
    f.comp ⟨U.unitSphereEquiv, U.isometry_unitSphereEquiv.continuous⟩ ∈
      sphericalHarmonicSubmodule σ d := by
  classical
  rcases mem_sphericalHarmonicSubmodule_iff.mp hf with ⟨p, hp, rfl⟩
  let M : Matrix σ σ ℝ := Matrix.of fun i j ↦ (U (EuclideanSpace.single j 1)) i
  have hMx (x : EuclideanSpace ℝ σ) : M *ᵥ x.ofLp = (U x).ofLp := by
    have hx : x = ∑ j, x j • EuclideanSpace.single j 1 := by ext i; simp [Pi.single_apply]
    ext i; have hrhs : (U x).ofLp i = ∑ j, x j * (U (EuclideanSpace.single j 1)).ofLp i := by
      conv_lhs => rw [hx, map_sum]; simp
    rw [hrhs]; simp only [M, Matrix.mulVec, dotProduct, Matrix.of_apply]
    exact Finset.sum_congr rfl fun j _ ↦ mul_comm _ _
  have hMM : M * Mᵀ = 1 := by
    ext i k
    simp only [Matrix.mul_apply, Matrix.transpose_apply, M, Matrix.of_apply, Matrix.one_apply]
    have hc (r j : σ) : (U (EuclideanSpace.single j 1)).ofLp r =
        ⟪EuclideanSpace.single j 1, U.symm (EuclideanSpace.single r 1)⟫ := by
      rw [← U.inner_map_map _ (U.symm _), U.apply_symm_apply, EuclideanSpace.inner_single_right]
      simp
    simp_rw [hc i, hc k]
    have hp := (EuclideanSpace.basisFun σ ℝ).sum_inner_mul_inner
      (U.symm (EuclideanSpace.single i 1)) (U.symm (EuclideanSpace.single k 1))
    simp only [EuclideanSpace.basisFun_apply] at hp
    have hsum : ∑ x, ⟪EuclideanSpace.single x 1, U.symm (EuclideanSpace.single i 1)⟫ *
        ⟪EuclideanSpace.single x 1, U.symm (EuclideanSpace.single k 1)⟫ =
      ∑ x, ⟪U.symm (EuclideanSpace.single i 1), EuclideanSpace.single x 1⟫ *
        ⟪EuclideanSpace.single x 1, U.symm (EuclideanSpace.single k 1)⟫ :=
      Finset.sum_congr rfl fun x _ ↦ by rw [real_inner_comm]
    rw [hsum, hp, U.symm.inner_map_map, EuclideanSpace.inner_single_left]; simp
  refine mem_sphericalHarmonicSubmodule_iff.mpr
    ⟨linearSubst M p, linearSubst_mem_harmonicSubmodule hMM hp, ?_⟩
  ext u; simp only [ContinuousMap.comp_apply, ContinuousMap.coe_mk, sphereEval_apply,
    LinearIsometryEquiv.coe_unitSphereEquiv_apply]
  exact (eval_linearSubst M u.val.ofLp p).trans (congrArg (eval · p) (hMx u.val))

/-- **Orthogonal invariance**: every `LinearIsometryEquiv` preserves `zonalHarmonic d`. -/
theorem zonalHarmonic_map_linearIsometryEquiv (d : ℕ)
    (U : EuclideanSpace ℝ σ ≃ₗᵢ[ℝ] EuclideanSpace ℝ σ)
    (ξ η : sphere (0 : EuclideanSpace ℝ σ) 1) :
    (zonalHarmonic d (U.unitSphereEquiv ξ) : C(sphere (0 : EuclideanSpace ℝ σ) 1, ℝ))
        (U.unitSphereEquiv η) =
      (zonalHarmonic d ξ : C(sphere (0 : EuclideanSpace ℝ σ) 1, ℝ)) η := by
  let g : sphere (0 : EuclideanSpace ℝ σ) 1 → sphere (0 : EuclideanSpace ℝ σ) 1 :=
    Subtype.map U fun x hx ↦ by simpa using hx
  let Zpull : sphericalHarmonicSubmodule σ d :=
    ⟨(zonalHarmonic d (U.unitSphereEquiv ξ) : C(_, ℝ)).comp
        ⟨U.unitSphereEquiv, U.isometry_unitSphereEquiv.continuous⟩,
      comp_unitSphereEquiv_mem_sphericalHarmonicSubmodule U d (zonalHarmonic d _).property⟩
  suffices hEq : Zpull = zonalHarmonic d ξ by
    simpa [Zpull] using congrArg (fun Y : sphericalHarmonicSubmodule σ d ↦ (Y : C(_, ℝ)) η) hEq
  refine eq_zonalHarmonic_of_forall_integral_mul_eq fun Y ↦ ?_
  let Ypush : sphericalHarmonicSubmodule σ d :=
    ⟨(Y : C(_, ℝ)).comp ⟨U.symm.unitSphereEquiv, U.symm.isometry_unitSphereEquiv.continuous⟩,
      comp_unitSphereEquiv_mem_sphericalHarmonicSubmodule U.symm d Y.property⟩
  have hsymm_app (u : sphere (0 : EuclideanSpace ℝ σ) 1) :
      U.symm.unitSphereEquiv (U.unitSphereEquiv u) = u := by ext; simp
  have hrepro := integral_zonalHarmonic_mul d (U.unitSphereEquiv ξ) Ypush
  have hYξ : (Ypush : C(_, ℝ)) (U.unitSphereEquiv ξ) = (Y : C(_, ℝ)) ξ := by
    change (Y : C(_, ℝ)) (U.symm.unitSphereEquiv (U.unitSphereEquiv ξ)) = _; rw [hsymm_app]
  have hcont : Continuous (fun y : sphere (0 : EuclideanSpace ℝ σ) 1 ↦
      (zonalHarmonic d (U.unitSphereEquiv ξ) : C(_, ℝ)) y * (Ypush : C(_, ℝ)) y) := by fun_prop
  have hg : Measurable g := U.continuous.measurable.subtype_map fun x hx ↦ by simpa using hx
  rw [hYξ, ← U.map_uniformSphereMeasure, integral_map hg.aemeasurable hcont.aestronglyMeasurable]
    at hrepro
  refine (integral_congr_ae (ae_of_all _ fun u ↦ ?_)).trans hrepro
  have hgu : g u = U.unitSphereEquiv u := Subtype.ext (by simp [g])
  change (Zpull : C(_, ℝ)) u * (Y : C(_, ℝ)) u =
    (zonalHarmonic d (U.unitSphereEquiv ξ) : C(_, ℝ)) (g u) * (Ypush : C(_, ℝ)) (g u)
  simp [Zpull, Ypush, hgu, hsymm_app]

variable [Nonempty σ]

/-- **Diagonal trace of zonal harmonics**: `Z_d(ξ, ξ) = dim H_d(σ, ℝ)` for every pole `ξ`. -/
@[simp]
theorem zonalHarmonic_apply_self (d : ℕ) (ξ : sphere (0 : EuclideanSpace ℝ σ) 1) :
    (zonalHarmonic d ξ : C(sphere (0 : EuclideanSpace ℝ σ) 1, ℝ)) ξ =
      Module.finrank ℝ (harmonicSubmodule σ ℝ d) := by
  have hconst (u : sphere (0 : EuclideanSpace ℝ σ) 1) :
      (zonalHarmonic d u : C(_, ℝ)) u = (zonalHarmonic d ξ : C(_, ℝ)) ξ := by
    let U := (ℝ ∙ ((ξ : EuclideanSpace ℝ σ) - u))ᗮ.reflection
    have hUξ : U.unitSphereEquiv ξ = u := Subtype.ext <| by
      simpa [U] using Submodule.reflection_sub
        ((norm_eq_of_mem_sphere ξ).trans (norm_eq_of_mem_sphere u).symm)
    rw [← hUξ, zonalHarmonic_map_linearIsometryEquiv d U ξ ξ]
  let b := stdOrthonormalBasis ℝ (sphericalHarmonicLpSubmodule σ d)
  let Yb (j) : C(sphere (0 : EuclideanSpace ℝ σ) 1, ℝ) := (sphericalHarmonicEquivLp d).symm (b j)
  have hint_diag : ∫ u, (zonalHarmonic d u : C(sphere (0 : EuclideanSpace ℝ σ) 1, ℝ)) u
      ∂uniformSphereMeasure (EuclideanSpace ℝ σ) = Module.finrank ℝ (harmonicSubmodule σ ℝ d) := by
    have hexp : (fun u : sphere (0 : EuclideanSpace ℝ σ) 1 ↦
        (zonalHarmonic d u : C(sphere (0 : EuclideanSpace ℝ σ) 1, ℝ)) u) =
        fun u ↦ ∑ j, Yb j u * Yb j u :=
      funext fun u ↦ zonalHarmonic_apply_eq_sum_orthonormalBasis d b u u
    have hint_sum := integral_finsetSum Finset.univ (μ := uniformSphereMeasure (EuclideanSpace ℝ σ))
      (f := fun j (u : sphere (0 : EuclideanSpace ℝ σ) 1) ↦ Yb j u * Yb j u) fun j _ ↦
      ((Yb j).continuous.mul (Yb j).continuous).integrable_of_hasCompactSupport (.of_compactSpace _)
    have hterm (j) : ∫ u, Yb j u * Yb j u ∂uniformSphereMeasure (EuclideanSpace ℝ σ) = 1 := by
      rw [← inner_sphericalHarmonicEquivLp_eq_integral, LinearEquiv.apply_symm_apply,
        real_inner_self_eq_norm_sq, b.orthonormal.1 j, one_pow]
    rw [hexp, hint_sum]
    simp_rw [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one,
      finrank_sphericalHarmonicLpSubmodule]
  have : Nontrivial (EuclideanSpace ℝ σ) := inferInstance
  have hprob : ∫ u, (zonalHarmonic d u : C(sphere (0 : EuclideanSpace ℝ σ) 1, ℝ)) u
      ∂uniformSphereMeasure (EuclideanSpace ℝ σ) =
      (zonalHarmonic d ξ : C(sphere (0 : EuclideanSpace ℝ σ) 1, ℝ)) ξ := by
    simp_rw [hconst, integral_const, probReal_univ, one_smul]
  linarith

/-- **$L^2$ norm of zonal harmonics**: `‖Z_d(·, ξ)‖_{L²(ν_S)} = √(dim H_d(σ, ℝ))`. -/
theorem norm_sphericalHarmonicEquivLp_zonalHarmonic (d : ℕ)
    (ξ : sphere (0 : EuclideanSpace ℝ σ) 1) :
    ‖sphericalHarmonicEquivLp d (zonalHarmonic d ξ)‖ =
      Real.sqrt (Module.finrank ℝ (harmonicSubmodule σ ℝ d)) := by
  rw [← Real.sqrt_sq (norm_nonneg _), ← real_inner_self_eq_norm_sq,
    inner_sphericalHarmonicEquivLp_zonalHarmonic, zonalHarmonic_apply_self]

/-- `L²(uniformSphereMeasure)` norm of `zonalHarmonic d ξ` embedded via `ContinuousMap.toLp`. -/
@[simp, grind =]
theorem norm_toLp_zonalHarmonic (d : ℕ) (ξ : sphere (0 : EuclideanSpace ℝ σ) 1) :
    ‖ContinuousMap.toLp 2 (uniformSphereMeasure (EuclideanSpace ℝ σ)) ℝ
      (zonalHarmonic d ξ : C(_, ℝ))‖ = Real.sqrt (Module.finrank ℝ (harmonicSubmodule σ ℝ d)) := by
  rw [← coe_sphericalHarmonicEquivLp_apply, Submodule.norm_coe,
    norm_sphericalHarmonicEquivLp_zonalHarmonic]

/-- **Nikolskii $L^\infty$-to-$L^2$ bound** on `sphericalHarmonicSubmodule σ d`. -/
theorem norm_le_sqrt_finrank_mul_norm_toLp (d : ℕ) (Y : sphericalHarmonicSubmodule σ d) :
    ‖(Y : C(sphere (0 : EuclideanSpace ℝ σ) 1, ℝ))‖ ≤
      Real.sqrt (Module.finrank ℝ (harmonicSubmodule σ ℝ d)) *
        ‖ContinuousMap.toLp 2 (uniformSphereMeasure (EuclideanSpace ℝ σ)) ℝ (Y : C(_, ℝ))‖ := by
  refine (ContinuousMap.norm_le _ (by positivity)).mpr fun ξ ↦ ?_
  rw [Real.norm_eq_abs, ← inner_sphericalHarmonicEquivLp_zonalHarmonic d ξ Y]
  exact (abs_real_inner_le_norm _ _).trans_eq (by
    rw [norm_sphericalHarmonicEquivLp_zonalHarmonic, ← Submodule.norm_coe,
      coe_sphericalHarmonicEquivLp_apply])

/-- **Sharp uniform bound for zonal harmonics**: `|Z_d(η, ξ)| ≤ dim H_d(σ, ℝ)`. -/
theorem abs_zonalHarmonic_apply_le (d : ℕ) (ξ η : sphere (0 : EuclideanSpace ℝ σ) 1) :
    |(zonalHarmonic d ξ : C(sphere (0 : EuclideanSpace ℝ σ) 1, ℝ)) η| ≤
      Module.finrank ℝ (harmonicSubmodule σ ℝ d) := by
  rw [← inner_sphericalHarmonicEquivLp_zonalHarmonic d η (zonalHarmonic d ξ)]
  exact (abs_real_inner_le_norm _ _).trans_eq (by
    rw [norm_sphericalHarmonicEquivLp_zonalHarmonic, norm_sphericalHarmonicEquivLp_zonalHarmonic,
      Real.mul_self_sqrt (Nat.cast_nonneg _)])

/-- **Explicit degree-`0` zonal harmonic**: `zonalHarmonic 0 ξ` is the constant function `1`. -/
@[simp]
theorem zonalHarmonic_zero (ξ : sphere (0 : EuclideanSpace ℝ σ) 1) :
    (zonalHarmonic 0 ξ : C(sphere (0 : EuclideanSpace ℝ σ) 1, ℝ)) = 1 := by
  have : Nontrivial (EuclideanSpace ℝ σ) := inferInstance
  let Z₀ : sphericalHarmonicSubmodule σ 0 :=
    ⟨1, by simpa using sphereEval_one_mem_sphericalHarmonicSubmodule_zero (σ := σ)⟩
  suffices hEq : Z₀ = zonalHarmonic 0 ξ from congrArg Subtype.val hEq.symm
  refine eq_zonalHarmonic_of_forall_integral_mul_eq fun Y ↦ ?_
  rcases mem_sphericalHarmonicSubmodule_iff.mp Y.property with ⟨p, hp, hYp⟩
  have hp0 : p.IsHomogeneous 0 := (mem_harmonicSubmodule_iff.mp hp).1
  rw [← totalDegree_zero_iff_isHomogeneous, totalDegree_eq_zero_iff_eq_C] at hp0
  have hYconst (u : sphere (0 : EuclideanSpace ℝ σ) 1) :
      (Y : C(sphere (0 : EuclideanSpace ℝ σ) 1, ℝ)) u = p.coeff 0 := by
    rw [← hYp, sphereEval_apply]; conv_lhs => rw [hp0]; exact eval_C _
  have hZ0 (u : sphere (0 : EuclideanSpace ℝ σ) 1) :
      (Z₀ : C(sphere (0 : EuclideanSpace ℝ σ) 1, ℝ)) u = 1 := rfl
  simp_rw [hZ0, hYconst, one_mul, integral_const, probReal_univ, one_smul]

/-- **Explicit degree-`1` zonal harmonic**: `Z_1(η, ξ) = |σ| ⟪η, ξ⟫` on the unit sphere. -/
theorem zonalHarmonic_one_apply (ξ η : sphere (0 : EuclideanSpace ℝ σ) 1) :
    (zonalHarmonic 1 ξ : C(sphere (0 : EuclideanSpace ℝ σ) 1, ℝ)) η =
      (Fintype.card σ : ℝ) * ⟪(η : EuclideanSpace ℝ σ), (ξ : EuclideanSpace ℝ σ)⟫ := by
  let q : MvPolynomial σ ℝ := C (Fintype.card σ : ℝ) * ∑ i : σ, C (ξ.val i) * X i
  have hq_hom : q.IsHomogeneous 1 := (isHomogeneous_C σ _).mul (IsHomogeneous.sum _ _ _ fun i _ ↦ by
    simpa using (isHomogeneous_C σ (ξ.val i)).mul (isHomogeneous_X ℝ i))
  let Z₁ : sphericalHarmonicSubmodule σ 1 :=
    ⟨sphereEval q, sphereEval_mem_sphericalHarmonicSubmodule
      (mem_harmonicSubmodule_iff.mpr ⟨hq_hom, hq_hom.laplacian_eq_zero_of_le_one le_rfl⟩)⟩
  have hZ₁_apply (u : sphere (0 : EuclideanSpace ℝ σ) 1) :
      (Z₁ : C(_, ℝ)) u = (Fintype.card σ : ℝ) * ⟪u.val, ξ.val⟫ := by
    change sphereEval q u = _; rw [sphereEval_apply]
    simp only [q, map_mul, map_sum, eval_C, eval_X, Algebra.algebraMap_self, RingHom.id_apply,
      PiLp.inner_apply, RCLike.inner_apply, starRingEnd_apply, star_trivial, mul_comm (ξ.val _)]
  suffices hEq : Z₁ = zonalHarmonic 1 ξ by
    rw [← congrArg (fun Y : sphericalHarmonicSubmodule σ 1 ↦ (Y : C(_, ℝ)) η) hEq, hZ₁_apply]
  refine eq_zonalHarmonic_of_forall_integral_mul_eq fun Y ↦ ?_
  rcases mem_sphericalHarmonicSubmodule_iff.mp Y.property with ⟨p, hp, hYp⟩
  have hp1 : p = ∑ i : σ, p.coeff (Finsupp.single i 1) • X i := by
    rw [← homogeneousComponent_one_eq_sum p,
      homogeneousComponent_eq_self (mem_harmonicSubmodule_iff.mp hp).1]
  let v : EuclideanSpace ℝ σ := (EuclideanSpace.equiv σ ℝ).symm fun i ↦ p.coeff (Finsupp.single i 1)
  have hY_inner (u : sphere (0 : EuclideanSpace ℝ σ) 1) : (Y : C(_, ℝ)) u = ⟪v, u.val⟫ := by
    rw [← hYp, sphereEval_apply, hp1]; simp [v, PiLp.inner_apply, mul_comm]
  have hfin : (Module.finrank ℝ (EuclideanSpace ℝ σ) : ℝ) = Fintype.card σ :=
    mod_cast finrank_euclideanSpace (𝕜 := ℝ) (ι := σ)
  have hint_eq : ∫ u : sphere (0 : EuclideanSpace ℝ σ) 1,
      (Z₁ : C(sphere (0 : EuclideanSpace ℝ σ) 1, ℝ)) u *
        (Y : C(sphere (0 : EuclideanSpace ℝ σ) 1, ℝ)) u ∂uniformSphereMeasure _ =
      (Fintype.card σ : ℝ) * ∫ u : sphere (0 : EuclideanSpace ℝ σ) 1,
        ⟪(ξ : EuclideanSpace ℝ σ), u.val⟫ * ⟪v, u.val⟫ ∂uniformSphereMeasure _ := by
    rw [← integral_const_mul]; refine integral_congr_ae (ae_of_all _ fun u ↦ ?_); dsimp only
    rw [hZ₁_apply u, hY_inner u, real_inner_comm u.val (ξ : EuclideanSpace ℝ σ), mul_assoc]
  rw [hint_eq, integral_inner_mul_inner_uniformSphereMeasure, hfin,
    mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr Fintype.card_ne_zero), real_inner_comm, hY_inner]

end ZonalAddition

end MvPolynomial
