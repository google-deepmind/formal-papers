/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.MvPolynomial.SphericalHarmonic
public import PaperLib.Analysis.Sobolev.SharpSobolev.Sphere
public import PaperLib.Geometry.Riemannian.SphereLaplacian

import Mathlib.Analysis.InnerProductSpace.Projection.Basic
import PaperLib.Geometry.Riemannian.SphereMoments
import PaperLib.Probability.Distributions.UniformSphere.PolynomialMoments
import TauCeti.Geometry.Manifold.Algebra.SmoothFunctions
import TauCeti.Geometry.Manifold.Riemannian.Hessian.Isometry
import TauCeti.Geometry.Manifold.Riemannian.Isometry.Sphere.Basic
import TauCeti.Geometry.Manifold.Riemannian.VolumeDensity.Isometry
import TauCeti.MeasureTheory.Function.L2Space
import TauCeti.MeasureTheory.Integral.ContinuousMap
import TauCeti.Probability.Distributions.Uniform.Sphere.Moments
import TauCeti.RingTheory.MvPolynomial.Harmonic.Orthogonal

/-!
# Spherical Harmonic Spectral Decomposition on `H¹(S^d)`

Let `d : ℕ` and let `E` be a finite-dimensional real inner product space with
`Module.finrank ℝ E = d + 1` and unit round sphere `S^d = Metric.sphere (0 : E) 1`. This module
connects `TauCeti.Manifold.SobolevH1 (𝓡 d) S^d` to the canonical spherical harmonic decomposition
of `L²(uniformSphereMeasure E)`:

1. **Measure equality and fourth linear moment**:
   `riemannianVolume_sphere_eq_smul_uniformSphereMeasure_general`,
   `sphereProbMeasure_eq_uniformSphereMeasure`,
   `riemannianVolume_sphere_eq_ofReal_roundSphereVolume_smul`,
   `integral_riemannianVolume_sphere_eq_mul_uniformSphereMeasure`, and
   `integral_inner_pow_four_uniformSphereMeasure`.
2. **Normalized `L²` embedding on `H¹(S^d)`**:
   `toLpProb : SobolevH1 (𝓡 d) (sphere (0 : E) 1) →L[ℝ] Lp ℝ 2 (uniformSphereMeasure E)` with
   `inner_toLpProb`, `norm_toLpProb_sq`, and `toLpProb_injective`.
3. **Dirichlet form on spherical harmonics**:
   `harmonicSmoothIso`, `harmonicSmooth`, `dirichletForm_ofSmooth_harmonicSmoothIso`,
   `dirichletForm_ofSmooth_harmonicSmooth`, `dirichletForm_harmonicSmoothIso_eq_zero_of_ne`, and
   `dirichletForm_harmonicSmooth_eq`.
4. **Canonical spherical harmonic projections and spectral lower bounds**:
   `sphericalHarmonicSubmoduleOn`, `sphericalHarmonicLpSubmoduleOn`,
   `sphericalHarmonicProj d k`, `hasSum_norm_sphericalHarmonicProj_sq`, explicit `k = 0, 1`
   formulas, `dirichletForm_ge_spectral_sum_add_tail`,
   `dirichletForm_ge_two_mul_succ_norm_toLpProb_sq`, and `exists_ortho_decomp_degree_one`.

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## References

* W. Beckner, *Sharp Sobolev inequalities on the sphere and the Moser–Trudinger inequality*,
  Ann. of Math. **138** (1993), 213–242.
* E. Carlen and M. Loss, *Competing symmetries, the logarithmic HLS inequality and Onofri's
  inequality on `Sⁿ`*, Geom. Funct. Anal. **2** (1992), 90–104.
* F. Dai and Y. Xu, *Approximation Theory and Harmonic Analysis on Spheres and Balls*,
  Springer, 2013.
* E. Hebey, *Nonlinear Analysis on Manifolds: Sobolev Spaces and Inequalities*, AMS, 2000.
* Jean Dolbeault, Maria J. Esteban, Alessio Figalli, Rupert L. Frank, Michael Loss, *Sharp
  stability for Sobolev and log-Sobolev inequalities, with optimal dimensional dependence*,
  arXiv:2209.08651 (2022) (CC BY 4.0).
-/

noncomputable section

open Bundle Filter MeasureTheory Metric Module MvPolynomial Set Topology
open PaperLib.Geometry.Riemannian (riemannianTotalVolume_sphere_pos)
open TauCeti TauCeti.Manifold TauCeti.Probability
open scoped ContDiff ENNReal InnerProductSpace Manifold Matrix NNReal

namespace PaperLib.Analysis.Sobolev.SharpSobolev

/-! ### Section 1: Sphere measure equality and fourth linear moment -/

section MeasureEquality

attribute [local instance] TauCeti.finrank_euclideanSpace_fin_succ_fact

private def stdBasisEquiv (d : ℕ) (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [Fact (Module.finrank ℝ E = d + 1)] :
    E ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (d + 1)) :=
  ((stdOrthonormalBasis ℝ E).reindex (finCongr (Fact.out : Module.finrank ℝ E = d + 1))).repr

/-- On every `(d + 1)`-dimensional real inner product space `E`, `riemannianVolume (𝓡 d) S^d`
equals `ENNReal.ofReal (riemannianTotalVolume (𝓡 d) S^d) • uniformSphereMeasure E`. -/
public theorem riemannianVolume_sphere_eq_smul_uniformSphereMeasure_general (d : ℕ) (E : Type*)
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] [Fact (Module.finrank ℝ E = d + 1)] :
    riemannianVolume (𝓡 d) (sphere (0 : E) 1) =
      ENNReal.ofReal (riemannianTotalVolume (𝓡 d) (sphere (0 : E) 1)) •
        uniformSphereMeasure E := by
  let e : E ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (d + 1)) := stdBasisEquiv d E
  let Φ := e.symm.unitSphereRiemannianIsometry (n := d) (k := d)
  have hΦ_meas :
      Measurable (Φ : sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1 → sphere (0 : E) 1) :=
    Φ.toDiffeomorph.continuous.measurable
  have hmap_vol :
      (riemannianVolume (𝓡 d) (sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1)).map Φ =
        riemannianVolume (𝓡 d) (sphere (0 : E) 1) := Φ.measurePreserving_riemannianVolume.map_eq
  have hmap_unif :
      (uniformSphereMeasure (EuclideanSpace ℝ (Fin (d + 1)))).map Φ = uniformSphereMeasure E := by
    rw [show (Φ : sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1 → sphere (0 : E) 1) =
        Subtype.map e.symm (fun _ hx ↦ by simpa using hx) from
        funext fun _ ↦ Subtype.ext (by simp [Φ])]
    exact e.symm.map_uniformSphereMeasure
  have htot : riemannianTotalVolume (𝓡 d) (sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1) =
      riemannianTotalVolume (𝓡 d) (sphere (0 : E) 1) := by
    rw [riemannianTotalVolume_def, riemannianTotalVolume_def, measureReal_def, measureReal_def,
      ← hmap_vol, Measure.map_apply hΦ_meas MeasurableSet.univ, Set.preimage_univ]
  rw [← hmap_vol, PaperLib.Geometry.Riemannian.riemannianVolume_sphere_eq_smul_uniformSphereMeasure,
    Measure.map_smul _ hΦ_meas.aemeasurable, hmap_unif, htot]

/-- The normalized Riemannian probability measure `sphereProbMeasure d E` coincides with
`TauCeti.Probability.uniformSphereMeasure E` on every `(d + 1)`-dimensional real inner product
space `E`. -/
public theorem sphereProbMeasure_eq_uniformSphereMeasure (d : ℕ) (E : Type*) [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    [Fact (Module.finrank ℝ E = d + 1)] :
    sphereProbMeasure d E = uniformSphereMeasure E := by
  have : Nonempty (sphere (0 : E) 1) := nonempty_unitSphere d E
  have hpos : 0 < riemannianTotalVolume (𝓡 d) (sphere (0 : E) 1) := riemannianTotalVolume_pos
  rw [sphereProbMeasure_def, riemannianVolume_sphere_eq_smul_uniformSphereMeasure_general d E,
    smul_smul, ← ENNReal.ofReal_mul (inv_nonneg.mpr hpos.le), inv_mul_cancel₀ hpos.ne',
    ENNReal.ofReal_one, one_smul]

/-- In positive dimension `0 < d`, the Riemannian volume measure on the unit round sphere
`S^d ⊆ E` is `ENNReal.ofReal (roundSphereVolume d) • uniformSphereMeasure E`. -/
public theorem riemannianVolume_sphere_eq_ofReal_roundSphereVolume_smul {d : ℕ} (hd : 0 < d)
    (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] [Fact (Module.finrank ℝ E = d + 1)] :
    riemannianVolume (𝓡 d) (sphere (0 : E) 1) =
      ENNReal.ofReal (roundSphereVolume d) • uniformSphereMeasure E := by
  rw [riemannianVolume_sphere_eq_smul_uniformSphereMeasure_general d E,
    riemannianTotalVolume_sphere hd]

/-- Integration against `riemannianVolume (𝓡 d)` on `sphere (0 : E) 1` equals
`riemannianTotalVolume (𝓡 d) (sphere (0 : E) 1)` times integration against
`uniformSphereMeasure E`. -/
public theorem integral_riemannianVolume_sphere_eq_mul_uniformSphereMeasure (d : ℕ) (E : Type*)
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] [Fact (Module.finrank ℝ E = d + 1)]
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] (f : sphere (0 : E) 1 → F) :
    ∫ x, f x ∂riemannianVolume (𝓡 d) (sphere (0 : E) 1) =
      riemannianTotalVolume (𝓡 d) (sphere (0 : E) 1) •
        ∫ x, f x ∂uniformSphereMeasure E := by
  have : Nonempty (sphere (0 : E) 1) := nonempty_unitSphere d E
  rw [riemannianVolume_sphere_eq_smul_uniformSphereMeasure_general d E, integral_smul_measure,
    ENNReal.toReal_ofReal riemannianTotalVolume_pos.le]

/-- **Exact fourth moment of a linear observable on the unit sphere:**
`∫ ⟪a, x⟫⁴ dμ = 3 ‖a‖⁴ / ((d + 3)(d + 1))` under `uniformSphereMeasure E`. -/
public theorem integral_inner_pow_four_uniformSphereMeasure {d : ℕ} {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] [Fact (Module.finrank ℝ E = d + 1)] (a : E) :
    ∫ x : sphere (0 : E) 1, ⟪a, (x : E)⟫_ℝ ^ 4 ∂uniformSphereMeasure E =
      3 * ‖a‖ ^ 4 / (((d : ℝ) + 3) * ((d : ℝ) + 1)) := by
  have h := ProbabilityTheory.integral_inner_pow_four_uniformSphereMeasure a
  have hdim : Module.finrank ℝ E = d + 1 := Fact.out
  have hfun : (fun x : sphere (0 : E) 1 ↦ ⟪a, (x : E)⟫_ℝ ^ 4) =
      fun x : sphere (0 : E) 1 ↦ ⟪(x : E), a⟫_ℝ ^ 4 := funext fun x ↦ by rw [real_inner_comm]
  rw [hfun, h, hdim]; push_cast; ring

/-- Upper bound for the fourth moment of a linear observable on the unit sphere:
`∫ ⟪a, x⟫⁴ dμ ≤ 3 ‖a‖⁴ / (d + 1)²`. -/
public theorem integral_inner_pow_four_uniformSphereMeasure_le {d : ℕ} {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] [Fact (Module.finrank ℝ E = d + 1)] (a : E) :
    ∫ x : sphere (0 : E) 1, ⟪a, (x : E)⟫_ℝ ^ 4 ∂uniformSphereMeasure E ≤
      3 * ‖a‖ ^ 4 / ((d : ℝ) + 1) ^ 2 := by
  rw [integral_inner_pow_four_uniformSphereMeasure (d := d)]
  exact div_le_div_of_nonneg_left (by positivity) (by positivity) (by nlinarith)

end MeasureEquality

/-! ### Section 2: Normalized `L²` embedding `toLpProb` on `H¹(S^d)` -/

section SphereNormalizedL2

/-- `uniformSphereMeasure E` on `S^d` equals `(riemannianTotalVolume (𝓡 d) S^d)⁻¹` times
`riemannianVolume (𝓡 d) S^d`. -/
public theorem uniformSphereMeasure_eq_smul_riemannianVolume (d : ℕ) (E : Type*)
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] [Fact (Module.finrank ℝ E = d + 1)] :
    uniformSphereMeasure E =
      ENNReal.ofReal (riemannianTotalVolume (𝓡 d) (sphere (0 : E) 1))⁻¹ •
        riemannianVolume (𝓡 d) (sphere (0 : E) 1) := by
  rw [← sphereProbMeasure_eq_uniformSphereMeasure d E, sphereProbMeasure_def]

variable {d : ℕ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [Fact (Module.finrank ℝ E = d + 1)]

/-- Normalized `L²(uniformSphereMeasure E)` value map on `H¹(S^d)`. -/
public def toLpProb :
    SobolevH1 (𝓡 d) (sphere (0 : E) 1) →L[ℝ] Lp ℝ 2 (uniformSphereMeasure E) :=
  (Lp.LpToLpOfMeasureLeSMul (E := ℝ) (p := 2) ENNReal.ofReal_ne_top
    (le_of_eq (uniformSphereMeasure_eq_smul_riemannianVolume d E))).comp SobolevH1.toLp

/-- `toLpProb u` agrees with `SobolevH1.toLp u` almost everywhere with respect to
`uniformSphereMeasure E`. -/
public theorem toLpProb_ae_eq_toLp_uniform (u : SobolevH1 (𝓡 d) (sphere (0 : E) 1)) :
    toLpProb u =ᵐ[uniformSphereMeasure E] SobolevH1.toLp u :=
  Lp.coeFn_LpToLpOfMeasureLeSMul ENNReal.ofReal_ne_top
    (le_of_eq (uniformSphereMeasure_eq_smul_riemannianVolume d E)) (SobolevH1.toLp u)

private lemma ae_eq_of_measure_eq {α β : Type*} [MeasurableSpace α] {μ₁ μ₂ : Measure α}
    (hμ : μ₁ = μ₂) {f g : α → β} (h : f =ᵐ[μ₂] g) : f =ᵐ[μ₁] g := by subst hμ; exact h

/-- `toLpProb u` agrees with `SobolevH1.toLp u` almost everywhere with respect to
`riemannianVolume`. -/
public theorem toLpProb_ae_eq_toLp (u : SobolevH1 (𝓡 d) (sphere (0 : E) 1)) :
    toLpProb u =ᵐ[riemannianVolume (𝓡 d) (sphere (0 : E) 1)] SobolevH1.toLp u :=
  ae_eq_of_measure_eq (riemannianVolume_sphere_eq_smul_uniformSphereMeasure_general d E)
    (Measure.ae_smul_measure (toLpProb_ae_eq_toLp_uniform u) _)

/-- On a smooth function `φ`, `toLpProb (ofSmooth φ)` is its class in
`L²(uniformSphereMeasure E)`. -/
@[simp]
public theorem toLpProb_ofSmooth (φ : C^∞⟮𝓡 d, sphere (0 : E) 1; ℝ⟯) :
    toLpProb (SobolevH1.ofSmooth φ) =
      ContinuousMap.toLp 2 (uniformSphereMeasure E) ℝ ⟨φ, φ.contMDiff.continuous⟩ := by
  let φC : C(sphere (0 : E) 1, ℝ) := ⟨φ, φ.contMDiff.continuous⟩; apply Lp.ext
  have h1 : SobolevH1.toLp (SobolevH1.ofSmooth φ) =ᵐ[uniformSphereMeasure E] φC :=
    ae_eq_of_measure_eq (uniformSphereMeasure_eq_smul_riemannianVolume d E)
      (Measure.ae_smul_measure (SobolevH1.toLp_ofSmooth_ae_eq φ) _)
  exact (toLpProb_ae_eq_toLp_uniform (SobolevH1.ofSmooth φ)).trans
    (h1.trans (ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℝ) (uniformSphereMeasure E) φC).symm)

/-- On a smooth function `φ`, `toLpProb (ofSmooth φ)` agrees with `φ` a.e. under
`uniformSphereMeasure E`. -/
public theorem toLpProb_ofSmooth_ae_eq (φ : C^∞⟮𝓡 d, sphere (0 : E) 1; ℝ⟯) :
    toLpProb (SobolevH1.ofSmooth φ) =ᵐ[uniformSphereMeasure E] φ := by
  rw [toLpProb_ofSmooth]
  exact ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℝ) (uniformSphereMeasure E)
    ⟨φ, φ.contMDiff.continuous⟩

/-- The `L²(uniformSphereMeasure E)` inner product of `toLpProb u` and `toLpProb v` rescales the
Riemannian `L²` inner product by `(riemannianTotalVolume (𝓡 d) S^d)⁻¹`. -/
public theorem inner_toLpProb (u v : SobolevH1 (𝓡 d) (sphere (0 : E) 1)) :
    ⟪toLpProb u, toLpProb v⟫_ℝ =
      (riemannianTotalVolume (𝓡 d) (sphere (0 : E) 1))⁻¹ *
        ⟪SobolevH1.toLp u, SobolevH1.toLp v⟫_ℝ := by
  refine SobolevH1.induction_on u (isClosed_eq (by fun_prop) (by fun_prop)) fun φ ↦ ?_
  refine SobolevH1.induction_on v (isClosed_eq (by fun_prop) (by fun_prop)) fun ψ ↦ ?_
  have hpos := riemannianTotalVolume_sphere_pos (E := E) (d := d)
  rw [toLpProb_ofSmooth, toLpProb_ofSmooth, ContinuousMap.inner_toLp, SobolevH1.inner_toLp_ofSmooth,
    integral_riemannianVolume_sphere_eq_mul_uniformSphereMeasure d E, smul_eq_mul,
    inv_mul_cancel_left₀ hpos.ne']
  exact integral_congr_ae (.of_forall fun x ↦ by
    change ψ x * starRingEnd ℝ (φ x) = φ x * ψ x; rw [conj_trivial, mul_comm])

/-- In positive dimension `0 < d`,
`⟪toLpProb u, toLpProb v⟫ = (roundSphereVolume d)⁻¹ * ⟪SobolevH1.toLp u, SobolevH1.toLp v⟫`. -/
public theorem inner_toLpProb_eq_div_roundSphereVolume (hd : 0 < d)
    (u v : SobolevH1 (𝓡 d) (sphere (0 : E) 1)) :
    ⟪toLpProb u, toLpProb v⟫_ℝ =
      (roundSphereVolume d)⁻¹ * ⟪SobolevH1.toLp u, SobolevH1.toLp v⟫_ℝ := by
  rw [inner_toLpProb, riemannianTotalVolume_sphere hd]

/-- Squared `L²(uniformSphereMeasure E)` norm of `toLpProb u` in terms of
`riemannianTotalVolume`. -/
public theorem norm_toLpProb_sq_eq_div_totalVolume (u : SobolevH1 (𝓡 d) (sphere (0 : E) 1)) :
    ‖toLpProb u‖ ^ 2 =
      (riemannianTotalVolume (𝓡 d) (sphere (0 : E) 1))⁻¹ * ‖SobolevH1.toLp u‖ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq, inner_toLpProb]

/-- In positive dimension `0 < d`,
`‖toLpProb u‖² = (roundSphereVolume d)⁻¹ * ‖SobolevH1.toLp u‖²`. -/
public theorem norm_toLpProb_sq (hd : 0 < d) (u : SobolevH1 (𝓡 d) (sphere (0 : E) 1)) :
    ‖toLpProb u‖ ^ 2 = (roundSphereVolume d)⁻¹ * ‖SobolevH1.toLp u‖ ^ 2 := by
  rw [norm_toLpProb_sq_eq_div_totalVolume, riemannianTotalVolume_sphere hd]

/-- `toLpProb` is injective on `H¹(S^d)`. -/
public theorem toLpProb_injective : Function.Injective (toLpProb (d := d) (E := E)) := by
  rw [injective_iff_map_eq_zero]; intro u hu
  have hpos := riemannianTotalVolume_sphere_pos (E := E) (d := d)
  have h0 := norm_toLpProb_sq_eq_div_totalVolume u
  rw [hu, norm_zero, zero_pow two_ne_zero] at h0
  have hnorm := (mul_eq_zero.mp h0.symm).resolve_left (inv_ne_zero hpos.ne')
  exact SobolevH1.toLp_injective (by rw [map_zero]; exact norm_eq_zero.mp (sq_eq_zero_iff.mp hnorm))

end SphereNormalizedL2

/-! ### Section 3: Smooth polynomial restrictions and Dirichlet form on spherical harmonics -/

section HarmonicDirichlet

attribute [local instance] TauCeti.finrank_euclideanSpace_fin_succ_fact

private lemma measurePreserving_unitSphereEquiv {E F : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
    [MeasurableSpace F] [BorelSpace F] (e : E ≃ₗᵢ[ℝ] F) :
    MeasurePreserving e.unitSphereEquiv (uniformSphereMeasure E) (uniformSphereMeasure F) := by
  refine ⟨e.isometry_unitSphereEquiv.continuous.measurable, ?_⟩
  rw [show (e.unitSphereEquiv : sphere (0 : E) 1 → sphere (0 : F) 1) =
      Subtype.map e (fun _ hx ↦ by simpa using hx) from
      funext fun x ↦ Subtype.ext (e.coe_unitSphereEquiv_apply x)]
  exact e.map_uniformSphereMeasure

private def unitSphereHomeomorph {E F : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] (e : E ≃ₗᵢ[ℝ] F) :
    sphere (0 : E) 1 ≃ₜ sphere (0 : F) 1 where
  toEquiv := e.unitSphereEquiv; continuous_toFun := e.isometry_unitSphereEquiv.continuous
  continuous_invFun := show Continuous e.unitSphereEquiv.symm by
    rw [LinearIsometryEquiv.unitSphereEquiv_symm]; exact e.symm.isometry_unitSphereEquiv.continuous

section GeneralE

variable {d : ℕ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [Fact (Module.finrank ℝ E = d + 1)]

/-- Smooth pullback of a real multivariate polynomial restriction from `S^d ⊂ ℝ^{d+1}` to
`sphere (0 : E) 1` along `e : E ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (d + 1))`. -/
@[expose] public def harmonicSmoothIso (e : E ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (d + 1)))
    (p : MvPolynomial (Fin (d + 1)) ℝ) : C^∞⟮𝓡 d, sphere (0 : E) 1; ℝ⟯ :=
  ⟨fun x ↦ MvPolynomial.sphereEval p (e.unitSphereEquiv x),
    (MvPolynomial.contMDiff_sphereEval p).comp <| by
      have heq : (e.unitSphereRiemannianIsometry (n := d) (k := d) :
          sphere (0 : E) 1 → sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1) =
          e.unitSphereEquiv := funext fun x ↦ Subtype.ext
        ((e.coe_unitSphereRiemannianIsometry_apply x).trans (e.coe_unitSphereEquiv_apply x).symm)
      rw [← heq]; exact (e.unitSphereRiemannianIsometry (n := d) (k := d)).toDiffeomorph.contMDiff⟩

/-- Pointwise evaluation of `harmonicSmoothIso e p`. -/
@[simp, grind =]
public theorem harmonicSmoothIso_apply (e : E ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (d + 1)))
    (p : MvPolynomial (Fin (d + 1)) ℝ) (x : sphere (0 : E) 1) :
    harmonicSmoothIso e p x = MvPolynomial.sphereEval p (e.unitSphereEquiv x) :=
  rfl

/-- As a function on `sphere (0 : E) 1`, `harmonicSmoothIso e p` coincides with
`MvPolynomial.sphereEval p ∘ e.unitSphereEquiv`. -/
public theorem coe_harmonicSmoothIso (e : E ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (d + 1)))
    (p : MvPolynomial (Fin (d + 1)) ℝ) :
    (harmonicSmoothIso e p : sphere (0 : E) 1 → ℝ) =
      fun x ↦ MvPolynomial.sphereEval p (e.unitSphereEquiv x) :=
  rfl

@[simp]
public theorem harmonicSmoothIso_zero (e : E ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (d + 1))) :
    harmonicSmoothIso e 0 = 0 := by ext x; simp

@[simp]
public theorem harmonicSmoothIso_one (e : E ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (d + 1))) :
    harmonicSmoothIso e 1 = 1 := by ext x; simp

public theorem harmonicSmoothIso_add (e : E ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (d + 1)))
    (p q : MvPolynomial (Fin (d + 1)) ℝ) :
    harmonicSmoothIso e (p + q) = harmonicSmoothIso e p + harmonicSmoothIso e q := by
  ext x; simp

public theorem harmonicSmoothIso_smul (e : E ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (d + 1)))
    (c : ℝ) (p : MvPolynomial (Fin (d + 1)) ℝ) :
    harmonicSmoothIso e (c • p) = c • harmonicSmoothIso e p := by
  ext x; simp

public theorem harmonicSmoothIso_C (e : E ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (d + 1))) (c : ℝ) :
    harmonicSmoothIso e (MvPolynomial.C c) = ContMDiffMap.const c := by
  ext x; simp [ContMDiffMap.const]

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- **Exact Dirichlet form against a spherical harmonic on `S^d ⊂ E`.** -/
public theorem dirichletForm_ofSmooth_harmonicSmoothIso {ℓ : ℕ}
    (e : E ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (d + 1))) {p : MvPolynomial (Fin (d + 1)) ℝ}
    (hp : p ∈ MvPolynomial.harmonicSubmodule (Fin (d + 1)) ℝ ℓ)
    (u : SobolevH1 (𝓡 d) (sphere (0 : E) 1)) :
    SobolevH1.dirichletForm u (SobolevH1.ofSmooth (harmonicSmoothIso e p)) =
      (ℓ : ℝ) * ((ℓ : ℝ) + (d : ℝ) - 1) *
        ∫ x, SobolevH1.toLp u x * MvPolynomial.sphereEval p (e.unitSphereEquiv x)
          ∂riemannianVolume (𝓡 d) (sphere (0 : E) 1) := by
  rw [SobolevH1.dirichletForm_ofSmooth_right]
  have hΦ := (e.unitSphereRiemannianIsometry (n := d) (k := d)).isLocalRiemannianIsometry
  rw [LinearIsometryEquiv.coe_unitSphereRiemannianIsometry] at hΦ
  have heig (x : sphere (0 : E) 1) :
      SobolevH1.toLp u x * -laplaceBeltrami (𝓡 d) (harmonicSmoothIso e p) x =
        (ℓ : ℝ) * ((ℓ : ℝ) + (d : ℝ) - 1) *
          (SobolevH1.toLp u x * MvPolynomial.sphereEval p (e.unitSphereEquiv x)) := by
    have hlap : laplaceBeltrami (𝓡 d) (harmonicSmoothIso e p : sphere (0 : E) 1 → ℝ) x =
        laplaceBeltrami (𝓡 d)
          (MvPolynomial.sphereEval p : sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1 → ℝ)
          (e.unitSphereEquiv x) := by
      rw [coe_harmonicSmoothIso]; exact IsLocalRiemannianIsometry.laplaceBeltrami_comp hΦ
        (((MvPolynomial.contMDiff_sphereEval p).of_le (by simp)) (e.unitSphereEquiv x))
    rw [hlap, MvPolynomial.laplaceBeltrami_sphereEval_of_mem_harmonicSubmodule hp]; ring
  rw [integral_congr_ae (.of_forall heig), integral_const_mul]

/-- Dirichlet form against a spherical harmonic on `S^d ⊂ E` written in terms of `toLpProb`
and the `L²(uniformSphereMeasure E)` inner product. -/
public theorem dirichletForm_ofSmooth_harmonicSmoothIso_eq_mul_inner {ℓ : ℕ}
    (e : E ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (d + 1))) {p : MvPolynomial (Fin (d + 1)) ℝ}
    (hp : p ∈ MvPolynomial.harmonicSubmodule (Fin (d + 1)) ℝ ℓ)
    (u : SobolevH1 (𝓡 d) (sphere (0 : E) 1)) :
    SobolevH1.dirichletForm u (SobolevH1.ofSmooth (harmonicSmoothIso e p)) =
      riemannianTotalVolume (𝓡 d) (sphere (0 : E) 1) *
        ((ℓ : ℝ) * ((ℓ : ℝ) + (d : ℝ) - 1)) *
        ⟪toLpProb u, ContinuousMap.toLp 2 (uniformSphereMeasure E) ℝ
          ⟨harmonicSmoothIso e p, (harmonicSmoothIso e p).contMDiff.continuous⟩⟫_ℝ := by
  have hae : (fun x ↦ SobolevH1.toLp u x * MvPolynomial.sphereEval p (e.unitSphereEquiv x)) =ᵐ[
        riemannianVolume (𝓡 d) (sphere (0 : E) 1)]
      fun x ↦ toLpProb u x * MvPolynomial.sphereEval p (e.unitSphereEquiv x) :=
    (toLpProb_ae_eq_toLp u).mono fun x hx ↦
      congrArg (· * MvPolynomial.sphereEval p (e.unitSphereEquiv x)) hx.symm
  rw [dirichletForm_ofSmooth_harmonicSmoothIso e hp u, integral_congr_ae hae,
    integral_riemannianVolume_sphere_eq_mul_uniformSphereMeasure d E, smul_eq_mul,
    MeasureTheory.L2.inner_toLp_continuousMap]
  simp only [conj_trivial, ContinuousMap.coe_mk, harmonicSmoothIso_apply,
    mul_comm (MvPolynomial.sphereEval p _)]; ring

/-- **Dirichlet orthogonality of distinct-degree spherical harmonics on `S^d ⊂ E`.** -/
public theorem dirichletForm_harmonicSmoothIso_eq_zero_of_ne {ℓ₁ ℓ₂ : ℕ}
    (e : E ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (d + 1))) {p₁ p₂ : MvPolynomial (Fin (d + 1)) ℝ}
    (hp₁ : p₁ ∈ MvPolynomial.harmonicSubmodule (Fin (d + 1)) ℝ ℓ₁)
    (hp₂ : p₂ ∈ MvPolynomial.harmonicSubmodule (Fin (d + 1)) ℝ ℓ₂) (hne : ℓ₁ ≠ ℓ₂) :
    SobolevH1.dirichletForm (SobolevH1.ofSmooth (harmonicSmoothIso e p₁))
      (SobolevH1.ofSmooth (harmonicSmoothIso e p₂)) = 0 := by
  rw [dirichletForm_ofSmooth_harmonicSmoothIso e hp₂]
  have hae : (fun x ↦ SobolevH1.toLp (SobolevH1.ofSmooth (harmonicSmoothIso e p₁)) x *
        MvPolynomial.sphereEval p₂ (e.unitSphereEquiv x)) =ᵐ[
      riemannianVolume (𝓡 d) (sphere (0 : E) 1)] fun x ↦
      MvPolynomial.sphereEval p₁ (e.unitSphereEquiv x) *
        MvPolynomial.sphereEval p₂ (e.unitSphereEquiv x) :=
    (SobolevH1.toLp_ofSmooth_ae_eq (harmonicSmoothIso e p₁)).mono fun x hx ↦
      congrArg (· * MvPolynomial.sphereEval p₂ (e.unitSphereEquiv x))
        (hx.trans (harmonicSmoothIso_apply e p₁ x))
  have hcomp : (∫ x, MvPolynomial.sphereEval p₁ (e.unitSphereEquiv x) *
        MvPolynomial.sphereEval p₂ (e.unitSphereEquiv x) ∂uniformSphereMeasure E) =
      ∫ y, MvPolynomial.sphereEval p₁ y * MvPolynomial.sphereEval p₂ y
        ∂uniformSphereMeasure (EuclideanSpace ℝ (Fin (d + 1))) :=
    (measurePreserving_unitSphereEquiv e).integral_comp (unitSphereHomeomorph e).measurableEmbedding
      (fun y ↦ MvPolynomial.sphereEval p₁ y * MvPolynomial.sphereEval p₂ y)
  rw [integral_congr_ae hae, integral_riemannianVolume_sphere_eq_mul_uniformSphereMeasure d E,
    smul_eq_mul, hcomp,
    MvPolynomial.integral_sphereEval_mul_uniformSphereMeasure_eq_zero_of_ne hp₁ hp₂ hne,
    mul_zero, mul_zero]

/-- **Dirichlet pairing of spherical harmonics on `S^d ⊂ E`.** -/
public theorem dirichletForm_harmonicSmoothIso_eq {ℓ : ℕ}
    (e : E ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (d + 1))) (p₁ : MvPolynomial (Fin (d + 1)) ℝ)
    {p₂ : MvPolynomial (Fin (d + 1)) ℝ}
    (hp₂ : p₂ ∈ MvPolynomial.harmonicSubmodule (Fin (d + 1)) ℝ ℓ) :
    SobolevH1.dirichletForm (SobolevH1.ofSmooth (harmonicSmoothIso e p₁))
        (SobolevH1.ofSmooth (harmonicSmoothIso e p₂)) =
      (ℓ : ℝ) * ((ℓ : ℝ) + (d : ℝ) - 1) *
        ∫ x, MvPolynomial.sphereEval p₁ (e.unitSphereEquiv x) *
            MvPolynomial.sphereEval p₂ (e.unitSphereEquiv x)
          ∂riemannianVolume (𝓡 d) (sphere (0 : E) 1) := by
  rw [dirichletForm_ofSmooth_harmonicSmoothIso e hp₂]; congr 1
  refine integral_congr_ae
    ((SobolevH1.toLp_ofSmooth_ae_eq (harmonicSmoothIso e p₁)).mono fun x hx ↦ ?_)
  exact congrArg (· * MvPolynomial.sphereEval p₂ (e.unitSphereEquiv x))
    (hx.trans (harmonicSmoothIso_apply e p₁ x))

end GeneralE

/-- Smooth restriction of a real multivariate polynomial `p` to the unit round sphere
`S^d ⊂ EuclideanSpace ℝ (Fin (d + 1))`. -/
@[expose] public def harmonicSmooth (d : ℕ) (p : MvPolynomial (Fin (d + 1)) ℝ) :
    C^∞⟮𝓡 d, sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1; ℝ⟯ :=
  harmonicSmoothIso (.refl ℝ (EuclideanSpace ℝ (Fin (d + 1)))) p

/-- Pointwise evaluation of `harmonicSmooth d p` equals `MvPolynomial.sphereEval p`. -/
@[simp, grind =]
public theorem harmonicSmooth_apply (d : ℕ) (p : MvPolynomial (Fin (d + 1)) ℝ)
    (x : sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1) :
    harmonicSmooth d p x = MvPolynomial.sphereEval p x := by
  rw [harmonicSmooth, harmonicSmoothIso_apply, LinearIsometryEquiv.unitSphereEquiv_refl]; rfl

/-- As a function on `S^d`, `harmonicSmooth d p` coincides with `MvPolynomial.sphereEval p`. -/
public theorem coe_harmonicSmooth (d : ℕ) (p : MvPolynomial (Fin (d + 1)) ℝ) :
    (harmonicSmooth d p : sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1 → ℝ) =
      MvPolynomial.sphereEval p := funext fun x ↦ harmonicSmooth_apply d p x

@[simp]
public theorem harmonicSmooth_zero (d : ℕ) : harmonicSmooth d 0 = 0 := by ext x; simp

@[simp]
public theorem harmonicSmooth_one (d : ℕ) : harmonicSmooth d 1 = 1 := by ext x; simp

public theorem harmonicSmooth_add (d : ℕ) (p q : MvPolynomial (Fin (d + 1)) ℝ) :
    harmonicSmooth d (p + q) = harmonicSmooth d p + harmonicSmooth d q := by ext x; simp

public theorem harmonicSmooth_smul (d : ℕ) (c : ℝ) (p : MvPolynomial (Fin (d + 1)) ℝ) :
    harmonicSmooth d (c • p) = c • harmonicSmooth d p := by ext x; simp

public theorem harmonicSmooth_C (d : ℕ) (c : ℝ) :
    harmonicSmooth d (MvPolynomial.C c) = ContMDiffMap.const c := by
  ext x; simp [ContMDiffMap.const]

/-- **Exact Dirichlet form against a spherical harmonic.** For every `d, ℓ : ℕ`,
`p ∈ MvPolynomial.harmonicSubmodule (Fin (d + 1)) ℝ ℓ`, and `u : SobolevH1 (𝓡 d) S^d`:
`dirichletForm u (ofSmooth (harmonicSmooth d p))` equals
`ℓ (ℓ + d - 1) ∫ toLp u · sphereEval p dV`. -/
public theorem dirichletForm_ofSmooth_harmonicSmooth {d ℓ : ℕ}
    {p : MvPolynomial (Fin (d + 1)) ℝ}
    (hp : p ∈ MvPolynomial.harmonicSubmodule (Fin (d + 1)) ℝ ℓ)
    (u : SobolevH1 (𝓡 d) (sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1)) :
    SobolevH1.dirichletForm u (SobolevH1.ofSmooth (harmonicSmooth d p)) =
      (ℓ : ℝ) * ((ℓ : ℝ) + (d : ℝ) - 1) *
        ∫ x, SobolevH1.toLp u x * MvPolynomial.sphereEval p x
          ∂riemannianVolume (𝓡 d) (sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1) := by
  simpa [harmonicSmooth, LinearIsometryEquiv.unitSphereEquiv_refl] using
    dirichletForm_ofSmooth_harmonicSmoothIso (.refl ℝ _) hp u

/-- Dirichlet form against a spherical harmonic written in terms of `toLpProb` and the
`L²(uniformSphereMeasure)` inner product. -/
public theorem dirichletForm_ofSmooth_harmonicSmooth_eq_mul_inner {d ℓ : ℕ}
    {p : MvPolynomial (Fin (d + 1)) ℝ}
    (hp : p ∈ MvPolynomial.harmonicSubmodule (Fin (d + 1)) ℝ ℓ)
    (u : SobolevH1 (𝓡 d) (sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1)) :
    SobolevH1.dirichletForm u (SobolevH1.ofSmooth (harmonicSmooth d p)) =
      riemannianTotalVolume (𝓡 d) (sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1) *
        ((ℓ : ℝ) * ((ℓ : ℝ) + (d : ℝ) - 1)) *
        ⟪toLpProb u, ContinuousMap.toLp 2
          (uniformSphereMeasure (EuclideanSpace ℝ (Fin (d + 1)))) ℝ
          (MvPolynomial.sphereEval p)⟫_ℝ := by
  have h := dirichletForm_ofSmooth_harmonicSmoothIso_eq_mul_inner (.refl ℝ _) hp u
  have hmap : (⟨harmonicSmoothIso (.refl ℝ _) p,
      (harmonicSmoothIso (.refl ℝ _) p).contMDiff.continuous⟩ :
      C(sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1, ℝ)) = MvPolynomial.sphereEval p :=
    ContinuousMap.ext fun x ↦ by simp [LinearIsometryEquiv.unitSphereEquiv_refl]
  rwa [hmap] at h

/-- **Dirichlet orthogonality of distinct-degree spherical harmonics.** If `p₁` has harmonic
degree `ℓ₁`, `p₂` has harmonic degree `ℓ₂`, and `ℓ₁ ≠ ℓ₂`, then their Dirichlet pairing
vanishes. -/
public theorem dirichletForm_harmonicSmooth_eq_zero_of_ne {d ℓ₁ ℓ₂ : ℕ}
    {p₁ p₂ : MvPolynomial (Fin (d + 1)) ℝ}
    (hp₁ : p₁ ∈ MvPolynomial.harmonicSubmodule (Fin (d + 1)) ℝ ℓ₁)
    (hp₂ : p₂ ∈ MvPolynomial.harmonicSubmodule (Fin (d + 1)) ℝ ℓ₂) (hne : ℓ₁ ≠ ℓ₂) :
    SobolevH1.dirichletForm (SobolevH1.ofSmooth (harmonicSmooth d p₁))
      (SobolevH1.ofSmooth (harmonicSmooth d p₂)) = 0 :=
  dirichletForm_harmonicSmoothIso_eq_zero_of_ne (.refl ℝ _) hp₁ hp₂ hne

/-- **Dirichlet pairing of spherical harmonics.** For any polynomial `p₁` and
`p₂ ∈ MvPolynomial.harmonicSubmodule (Fin (d + 1)) ℝ ℓ`, their Dirichlet pairing is
`ℓ (ℓ + d - 1) ∫ sphereEval p₁ · sphereEval p₂ dV`. -/
public theorem dirichletForm_harmonicSmooth_eq {d ℓ : ℕ}
    (p₁ : MvPolynomial (Fin (d + 1)) ℝ) {p₂ : MvPolynomial (Fin (d + 1)) ℝ}
    (hp₂ : p₂ ∈ MvPolynomial.harmonicSubmodule (Fin (d + 1)) ℝ ℓ) :
    SobolevH1.dirichletForm (SobolevH1.ofSmooth (harmonicSmooth d p₁))
        (SobolevH1.ofSmooth (harmonicSmooth d p₂)) =
      (ℓ : ℝ) * ((ℓ : ℝ) + (d : ℝ) - 1) *
        ∫ x, MvPolynomial.sphereEval p₁ x * MvPolynomial.sphereEval p₂ x
          ∂riemannianVolume (𝓡 d) (sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1) := by
  simpa [harmonicSmooth, LinearIsometryEquiv.unitSphereEquiv_refl] using
    dirichletForm_harmonicSmoothIso_eq (.refl ℝ _) p₁ hp₂

end HarmonicDirichlet

/-! ### Section 4: Canonical spherical harmonic subspaces, projections, and spectral lower bound -/

section SpectralDecomposition

attribute [local instance] TauCeti.finrank_euclideanSpace_fin_succ_fact

private lemma comp_unitSphereEquiv_mem_sphericalHarmonicSubmodule {σ : Type*} [Fintype σ]
    (U : EuclideanSpace ℝ σ ≃ₗᵢ[ℝ] EuclideanSpace ℝ σ) (k : ℕ)
    {f : C(sphere (0 : EuclideanSpace ℝ σ) 1, ℝ)}
    (hf : f ∈ MvPolynomial.sphericalHarmonicSubmodule σ k) :
    f.comp ⟨U.unitSphereEquiv, U.isometry_unitSphereEquiv.continuous⟩ ∈
      MvPolynomial.sphericalHarmonicSubmodule σ k := by
  classical
  rcases MvPolynomial.mem_sphericalHarmonicSubmodule_iff.mp hf with ⟨p, hp, rfl⟩
  let M : Matrix σ σ ℝ := Matrix.of fun i j ↦ (U (EuclideanSpace.single j 1)) i
  have hMx (x : EuclideanSpace ℝ σ) : M *ᵥ x.ofLp = (U x).ofLp := by
    have hx : x = ∑ j, x j • EuclideanSpace.single j 1 := by ext i; simp [Pi.single_apply]
    ext i
    have hrhs : (U x).ofLp i = ∑ j, x j * (U (EuclideanSpace.single j 1)).ofLp i := by
      conv_lhs => rw [hx, map_sum]; simp
    rw [hrhs]; simp only [M, Matrix.mulVec, dotProduct, Matrix.of_apply]
    exact Finset.sum_congr rfl fun j _ ↦ mul_comm _ _
  have hMM : M * Mᵀ = 1 := by
    ext i j
    simp only [Matrix.mul_apply, Matrix.transpose_apply, M, Matrix.of_apply, Matrix.one_apply]
    have hc (r s : σ) : (U (EuclideanSpace.single s 1)).ofLp r =
        ⟪EuclideanSpace.single s 1, U.symm (EuclideanSpace.single r 1)⟫_ℝ := by
      rw [← U.inner_map_map _ (U.symm _), U.apply_symm_apply,
        EuclideanSpace.inner_single_right]; simp
    simp_rw [hc i, hc j]
    have hp := (EuclideanSpace.basisFun σ ℝ).sum_inner_mul_inner
      (U.symm (EuclideanSpace.single i 1)) (U.symm (EuclideanSpace.single j 1))
    simp only [EuclideanSpace.basisFun_apply] at hp
    have hsum : ∑ x, ⟪EuclideanSpace.single x 1, U.symm (EuclideanSpace.single i 1)⟫_ℝ *
        ⟪EuclideanSpace.single x 1, U.symm (EuclideanSpace.single j 1)⟫_ℝ =
      ∑ x, ⟪U.symm (EuclideanSpace.single i 1), EuclideanSpace.single x 1⟫_ℝ *
        ⟪EuclideanSpace.single x 1, U.symm (EuclideanSpace.single j 1)⟫_ℝ :=
      Finset.sum_congr rfl fun x _ ↦ by rw [real_inner_comm]
    rw [hsum, hp, U.symm.inner_map_map, EuclideanSpace.inner_single_left]; simp
  refine MvPolynomial.mem_sphericalHarmonicSubmodule_iff.mpr
    ⟨linearSubst M p, linearSubst_mem_harmonicSubmodule hMM hp, ?_⟩
  ext u; simp only [ContinuousMap.comp_apply, ContinuousMap.coe_mk, sphereEval_apply,
    LinearIsometryEquiv.coe_unitSphereEquiv_apply]
  exact (eval_linearSubst M u.val.ofLp p).trans (congrArg (eval · p) (hMx u.val))

private def sphereContEquiv {d : ℕ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (e : E ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (d + 1))) :
    C(sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1, ℝ) ≃ₗ[ℝ] C(sphere (0 : E) 1, ℝ) where
  toFun g := g.comp ⟨e.unitSphereEquiv, e.isometry_unitSphereEquiv.continuous⟩
  invFun f := f.comp ⟨e.symm.unitSphereEquiv, e.symm.isometry_unitSphereEquiv.continuous⟩
  left_inv g := by ext y; exact congrArg g (Subtype.ext (by simp))
  right_inv f := by ext x; exact congrArg f (Subtype.ext (by simp))
  map_add' _ _ := by ext x; simp
  map_smul' _ _ := by ext x; simp

section MeasurableE

variable {d k : ℕ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [Fact (Module.finrank ℝ E = d + 1)]

private lemma compMeasurePreservingₗᵢ_comp_cancel {α β : Type*} [MeasurableSpace α]
    [MeasurableSpace β] {μ : Measure α} {ν : Measure β} {φ : α → β} {ψ : β → α}
    (hφ : MeasurePreserving φ μ ν) (hψ : MeasurePreserving ψ ν μ) (hinv : ∀ y, φ (ψ y) = y)
    (g : Lp ℝ 2 ν) :
    Lp.compMeasurePreservingₗᵢ ℝ ψ hψ (Lp.compMeasurePreservingₗᵢ ℝ φ hφ g) = g := Lp.ext <| by
  have h1 := hψ.quasiMeasurePreserving.ae (Lp.coeFn_compMeasurePreserving g hφ)
  have h2 := Lp.coeFn_compMeasurePreserving (Lp.compMeasurePreservingₗᵢ ℝ φ hφ g) hψ
  exact h2.trans (h1.mono fun y hy ↦ by
    dsimp only [Function.comp_apply] at hy ⊢
    change (Lp.compMeasurePreserving φ hφ g : _ → ℝ) (ψ y) = (g : _ → ℝ) y; rw [hy, hinv])

private def sphereLpEquiv (e : E ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (d + 1))) :
    Lp ℝ 2 (uniformSphereMeasure (EuclideanSpace ℝ (Fin (d + 1)))) ≃ₗᵢ[ℝ]
      Lp ℝ 2 (uniformSphereMeasure E) :=
  let F := Lp.compMeasurePreservingₗᵢ (E := ℝ) (p := 2) ℝ
    (e.unitSphereEquiv : sphere (0 : E) 1 → sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1)
    (measurePreserving_unitSphereEquiv e)
  { toLinearEquiv :=
      { toFun := F, invFun := Lp.compMeasurePreservingₗᵢ (E := ℝ) (p := 2) ℝ
          (e.symm.unitSphereEquiv : _) (measurePreserving_unitSphereEquiv e.symm)
        map_add' := F.map_add, map_smul' := F.map_smul
        left_inv := compMeasurePreservingₗᵢ_comp_cancel _ _ fun y ↦ Subtype.ext (by simp)
        right_inv := compMeasurePreservingₗᵢ_comp_cancel _ _ fun x ↦ Subtype.ext (by simp) }
    norm_map' := F.norm_map }

omit [Fact (Module.finrank ℝ E = d + 1)] in
private lemma sphereLpEquiv_toLp (e : E ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (d + 1)))
    (g : C(sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1, ℝ)) :
    sphereLpEquiv e (ContinuousMap.toLp 2
        (uniformSphereMeasure (EuclideanSpace ℝ (Fin (d + 1)))) ℝ g) =
      ContinuousMap.toLp 2 (uniformSphereMeasure E) ℝ (sphereContEquiv e g) := Lp.ext <| by
  have h1 := Lp.coeFn_compMeasurePreserving
    (ContinuousMap.toLp 2 (uniformSphereMeasure (EuclideanSpace ℝ (Fin (d + 1)))) ℝ g)
    (measurePreserving_unitSphereEquiv e)
  have h2 := (measurePreserving_unitSphereEquiv e).quasiMeasurePreserving.ae
    (ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℝ) _ g)
  have h3 := ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℝ) (uniformSphereMeasure E)
    (sphereContEquiv e g)
  filter_upwards [h1, h2, h3] with x hx1 hx2 hx3
  exact hx1.trans (hx2.trans hx3.symm)

end MeasurableE

/-- Canonical degree-`k` spherical harmonic continuous-function subspace on `sphere (0 : E) 1`
for any `(d + 1)`-dimensional real inner product space `E`. -/
public def sphericalHarmonicSubmoduleOn (d k : ℕ) (E : Type*) [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [Fact (Module.finrank ℝ E = d + 1)] :
    Submodule ℝ C(sphere (0 : E) 1, ℝ) :=
  (MvPolynomial.sphericalHarmonicSubmodule (Fin (d + 1)) k).map
    (sphereContEquiv (stdBasisEquiv d E)).toLinearMap

/-- Membership in `sphericalHarmonicSubmoduleOn d k E` via any linear isometry equivalence
`e : E ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (d + 1))`. -/
public theorem mem_sphericalHarmonicSubmoduleOn_iff {d k : ℕ} {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [Fact (Module.finrank ℝ E = d + 1)]
    (e : E ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (d + 1))) {f : C(sphere (0 : E) 1, ℝ)} :
    f ∈ sphericalHarmonicSubmoduleOn d k E ↔
      f.comp ⟨e.symm.unitSphereEquiv, e.symm.isometry_unitSphereEquiv.continuous⟩ ∈
        MvPolynomial.sphericalHarmonicSubmodule (Fin (d + 1)) k := by
  let e₀ := stdBasisEquiv d E; constructor
  · rintro ⟨g, hg, rfl⟩
    have hcomp : (sphereContEquiv e).symm (sphereContEquiv e₀ g) = g.comp
        ⟨(e.symm.trans e₀).unitSphereEquiv,
          (e.symm.trans e₀).isometry_unitSphereEquiv.continuous⟩ := by
      ext y; exact congrArg g (Subtype.ext (by simp))
    change (sphereContEquiv e).symm (sphereContEquiv e₀ g) ∈ _
    rw [hcomp]; exact comp_unitSphereEquiv_mem_sphericalHarmonicSubmodule (e.symm.trans e₀) k hg
  · intro hf
    refine ⟨(sphereContEquiv e₀).symm f, ?_, (sphereContEquiv e₀).apply_symm_apply f⟩
    have hcomp : (sphereContEquiv e₀).symm f = ((sphereContEquiv e).symm f).comp
        ⟨(e₀.symm.trans e).unitSphereEquiv,
          (e₀.symm.trans e).isometry_unitSphereEquiv.continuous⟩ := by
      ext y; exact congrArg f (Subtype.ext (by simp))
    rw [hcomp]; exact comp_unitSphereEquiv_mem_sphericalHarmonicSubmodule (e₀.symm.trans e) k hf

/-- On `EuclideanSpace ℝ (Fin (d + 1))`, `sphericalHarmonicSubmoduleOn` coincides with
`MvPolynomial.sphericalHarmonicSubmodule (Fin (d + 1)) k`. -/
public theorem sphericalHarmonicSubmoduleOn_euclideanSpace (d k : ℕ) :
    sphericalHarmonicSubmoduleOn d k (EuclideanSpace ℝ (Fin (d + 1))) =
      MvPolynomial.sphericalHarmonicSubmodule (Fin (d + 1)) k := by
  ext f; rw [mem_sphericalHarmonicSubmoduleOn_iff (.refl ℝ _)]
  have hid : f.comp ⟨(LinearIsometryEquiv.refl ℝ _).symm.unitSphereEquiv,
      (LinearIsometryEquiv.refl ℝ _).symm.isometry_unitSphereEquiv.continuous⟩ = f := by
    ext x
    exact congrArg f (Subtype.ext (by simp [LinearIsometryEquiv.coe_unitSphereEquiv_apply]; rfl))
  rw [hid]

/-- Canonical degree-`k` spherical harmonic `L²(uniformSphereMeasure E)` subspace on
`sphere (0 : E) 1`. -/
public def sphericalHarmonicLpSubmoduleOn (d k : ℕ) (E : Type*) [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    [Fact (Module.finrank ℝ E = d + 1)] :
    Submodule ℝ (Lp ℝ 2 (uniformSphereMeasure E)) :=
  (sphericalHarmonicSubmoduleOn d k E).map
    (ContinuousMap.toLp 2 (uniformSphereMeasure E) ℝ).toLinearMap

section MeasurableSubmodule

variable {d k : ℕ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [Fact (Module.finrank ℝ E = d + 1)]

private lemma sphericalHarmonicLpSubmoduleOn_eq_map
    (e : E ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (d + 1))) :
    sphericalHarmonicLpSubmoduleOn d k E =
      (MvPolynomial.sphericalHarmonicLpSubmodule (Fin (d + 1)) k).map
        (sphereLpEquiv e).toLinearMap := by
  ext f; constructor
  · rintro ⟨Y, hY, rfl⟩
    change Y ∈ sphericalHarmonicSubmoduleOn d k E at hY
    rw [mem_sphericalHarmonicSubmoduleOn_iff e] at hY
    refine ⟨ContinuousMap.toLp 2 _ ℝ ((sphereContEquiv e).symm Y),
      MvPolynomial.mem_sphericalHarmonicLpSubmodule_iff.mpr ⟨_, hY, rfl⟩, ?_⟩
    change sphereLpEquiv e (ContinuousMap.toLp 2 _ ℝ ((sphereContEquiv e).symm Y)) = _
    rw [sphereLpEquiv_toLp, (sphereContEquiv e).apply_symm_apply]; rfl
  · rintro ⟨g, hg, rfl⟩
    rcases MvPolynomial.mem_sphericalHarmonicLpSubmodule_iff.mp hg with ⟨Y, hY, rfl⟩
    refine ⟨sphereContEquiv e Y, (mem_sphericalHarmonicSubmoduleOn_iff e).mpr ?_,
      (sphereLpEquiv_toLp e Y).symm⟩
    have hinv : (sphereContEquiv e Y).comp
          ⟨e.symm.unitSphereEquiv, e.symm.isometry_unitSphereEquiv.continuous⟩ = Y := by
      ext y; exact congrArg Y (Subtype.ext (by simp))
    rwa [hinv]

/-- Membership in `sphericalHarmonicLpSubmoduleOn d k E`. -/
public theorem mem_sphericalHarmonicLpSubmoduleOn_iff {f : Lp ℝ 2 (uniformSphereMeasure E)} :
    f ∈ sphericalHarmonicLpSubmoduleOn d k E ↔
      ∃ Y ∈ sphericalHarmonicSubmoduleOn d k E,
        ContinuousMap.toLp 2 (uniformSphereMeasure E) ℝ Y = f :=
  Iff.rfl

end MeasurableSubmodule

/-- On `EuclideanSpace ℝ (Fin (d + 1))`, `sphericalHarmonicLpSubmoduleOn` coincides with
`MvPolynomial.sphericalHarmonicLpSubmodule (Fin (d + 1)) k`. -/
public theorem sphericalHarmonicLpSubmoduleOn_euclideanSpace (d k : ℕ) :
    sphericalHarmonicLpSubmoduleOn d k (EuclideanSpace ℝ (Fin (d + 1))) =
      MvPolynomial.sphericalHarmonicLpSubmodule (Fin (d + 1)) k := by
  rw [sphericalHarmonicLpSubmoduleOn, sphericalHarmonicSubmoduleOn_euclideanSpace,
    MvPolynomial.sphericalHarmonicLpSubmodule_def]

private instance instFiniteDimensionalSphericalHarmonicLpSubmoduleOn (d k : ℕ) (E : Type*)
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] [Fact (Module.finrank ℝ E = d + 1)] :
    FiniteDimensional ℝ (sphericalHarmonicLpSubmoduleOn d k E) := by
  rw [sphericalHarmonicLpSubmoduleOn_eq_map (stdBasisEquiv d E)]
  exact Module.Finite.equiv <|
    (MvPolynomial.sphericalHarmonicLpSubmodule (Fin (d + 1)) k).equivMapOfInjective
      (sphereLpEquiv (stdBasisEquiv d E)).toLinearMap (sphereLpEquiv (stdBasisEquiv d E)).injective

private instance instCompleteSpaceSphericalHarmonicLpSubmoduleOn (d k : ℕ) (E : Type*)
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] [Fact (Module.finrank ℝ E = d + 1)] :
    CompleteSpace (sphericalHarmonicLpSubmoduleOn d k E) :=
  FiniteDimensional.completeSpace ℝ _

private lemma orthogonalFamily_sphericalHarmonicLpSubmoduleOn (d : ℕ) (E : Type*)
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] [Fact (Module.finrank ℝ E = d + 1)] :
    OrthogonalFamily ℝ (fun k : ℕ ↦ sphericalHarmonicLpSubmoduleOn d k E)
      (fun k ↦ (sphericalHarmonicLpSubmoduleOn d k E).subtypeₗᵢ) := by
  intro k₁ k₂ hne ⟨xv, hxv⟩ ⟨yv, hyv⟩; let e := stdBasisEquiv d E
  rw [sphericalHarmonicLpSubmoduleOn_eq_map e] at hxv hyv
  obtain ⟨x', hx', rfl⟩ := hxv; obtain ⟨y', hy', rfl⟩ := hyv
  change ⟪(sphereLpEquiv e) x', (sphereLpEquiv e) y'⟫_ℝ = 0
  rw [(sphereLpEquiv e).inner_map_map]
  exact MvPolynomial.orthogonalFamily_sphericalHarmonicLpSubmodule hne ⟨x', hx'⟩ ⟨y', hy'⟩

private lemma orthogonal_iSup_sphericalHarmonicLpSubmoduleOn_eq_bot (d : ℕ) (E : Type*)
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] [Fact (Module.finrank ℝ E = d + 1)] :
    (⨆ k : ℕ, sphericalHarmonicLpSubmoduleOn d k E)ᗮ = ⊥ := by
  let e := stdBasisEquiv d E; rw [Submodule.eq_bot_iff]; intro f hf
  have hf_orth : ∀ k, ∀ g ∈ MvPolynomial.sphericalHarmonicLpSubmodule (Fin (d + 1)) k,
      ⟪g, (sphereLpEquiv e).symm f⟫_ℝ = 0 := by
    intro k g hg
    have hg' : sphereLpEquiv e g ∈ sphericalHarmonicLpSubmoduleOn d k E := by
      rw [sphericalHarmonicLpSubmoduleOn_eq_map e]; exact ⟨g, hg, rfl⟩
    have h0 := (Submodule.mem_orthogonal _ _).mp hf (sphereLpEquiv e g)
      (Submodule.mem_iSup_of_mem k hg')
    rw [← (sphereLpEquiv e).inner_map_map g ((sphereLpEquiv e).symm f),
      (sphereLpEquiv e).apply_symm_apply]; exact h0
  have hmem : (sphereLpEquiv e).symm f ∈
      (⨆ k : ℕ, MvPolynomial.sphericalHarmonicLpSubmodule (Fin (d + 1)) k)ᗮ := by
    rw [Submodule.mem_orthogonal]; intro g hg
    induction hg using Submodule.iSup_induction' with
    | mem k x hx => exact hf_orth k x hx
    | zero => exact inner_zero_left _
    | add x y _ _ hx hy => rw [inner_add_left, hx, hy, add_zero]
  rw [MvPolynomial.orthogonal_iSup_sphericalHarmonicLpSubmodule_eq_bot, Submodule.mem_bot] at hmem
  exact (sphereLpEquiv e).symm.map_eq_zero_iff.mp hmem

/-- Orthogonal projection of `L²(uniformSphereMeasure E)` onto the degree-`k` spherical harmonic
subspace `sphericalHarmonicLpSubmoduleOn d k E`. -/
public def sphericalHarmonicProj (d k : ℕ) {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    [Fact (Module.finrank ℝ E = d + 1)] :
    Lp ℝ 2 (uniformSphereMeasure E) →L[ℝ] Lp ℝ 2 (uniformSphereMeasure E) :=
  (sphericalHarmonicLpSubmoduleOn d k E).starProjection

section ProjAPI

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- The image of `sphericalHarmonicProj d k` lies in `sphericalHarmonicLpSubmoduleOn d k E`. -/
public theorem sphericalHarmonicProj_mem (d k : ℕ) [Fact (Module.finrank ℝ E = d + 1)]
    (f : Lp ℝ 2 (uniformSphereMeasure E)) :
    sphericalHarmonicProj d k f ∈ sphericalHarmonicLpSubmoduleOn d k E :=
  Submodule.starProjection_apply_mem _ f

/-- `sphericalHarmonicProj d k` is idempotent. -/
@[simp]
public theorem sphericalHarmonicProj_idem (d k : ℕ) [Fact (Module.finrank ℝ E = d + 1)]
    (f : Lp ℝ 2 (uniformSphereMeasure E)) :
    sphericalHarmonicProj d k (sphericalHarmonicProj d k f) = sphericalHarmonicProj d k f :=
  Submodule.starProjection_eq_self_iff.mpr (sphericalHarmonicProj_mem d k f)

/-- `sphericalHarmonicProj d k` acts as the identity on degree-`k` spherical harmonics. -/
public theorem sphericalHarmonicProj_of_mem {d k : ℕ} [Fact (Module.finrank ℝ E = d + 1)]
    {f : Lp ℝ 2 (uniformSphereMeasure E)} (hf : f ∈ sphericalHarmonicLpSubmoduleOn d k E) :
    sphericalHarmonicProj d k f = f :=
  Submodule.starProjection_eq_self_iff.mpr hf

/-- `sphericalHarmonicProj d k f = 0` if and only if `f` is orthogonal to
`sphericalHarmonicLpSubmoduleOn d k E`. -/
public theorem sphericalHarmonicProj_eq_zero_iff (d k : ℕ) [Fact (Module.finrank ℝ E = d + 1)]
    (f : Lp ℝ 2 (uniformSphereMeasure E)) :
    sphericalHarmonicProj d k f = 0 ↔
      ∀ y ∈ sphericalHarmonicLpSubmoduleOn d k E, ⟪f, y⟫_ℝ = 0 := by
  change (sphericalHarmonicLpSubmoduleOn d k E).starProjection f = 0 ↔ _
  rw [Submodule.starProjection_apply_eq_zero_iff, Submodule.mem_orthogonal]
  exact ⟨fun h y hy ↦ real_inner_comm f y ▸ h y hy, fun h y hy ↦ real_inner_comm y f ▸ h y hy⟩

/-- Spherical harmonic projections of distinct degrees are orthogonal in
`L²(uniformSphereMeasure E)`. -/
public theorem inner_sphericalHarmonicProj_eq_zero_of_ne {d k₁ k₂ : ℕ}
    [Fact (Module.finrank ℝ E = d + 1)] (hk : k₁ ≠ k₂) (f g : Lp ℝ 2 (uniformSphereMeasure E)) :
    ⟪sphericalHarmonicProj d k₁ f, sphericalHarmonicProj d k₂ g⟫_ℝ = 0 :=
  orthogonalFamily_sphericalHarmonicLpSubmoduleOn d E hk
    ⟨sphericalHarmonicProj d k₁ f, sphericalHarmonicProj_mem d k₁ f⟩
    ⟨sphericalHarmonicProj d k₂ g, sphericalHarmonicProj_mem d k₂ g⟩

/-- Squared norm of `sphericalHarmonicProj d k f` as an inner product with `f`. -/
public theorem norm_sphericalHarmonicProj_sq_eq_inner (d k : ℕ) [Fact (Module.finrank ℝ E = d + 1)]
    (f : Lp ℝ 2 (uniformSphereMeasure E)) :
    ‖sphericalHarmonicProj d k f‖ ^ 2 = ⟪f, sphericalHarmonicProj d k f⟫_ℝ := by
  rw [← real_inner_self_eq_norm_sq]
  change ⟪(sphericalHarmonicLpSubmoduleOn d k E).starProjection f,
    (sphericalHarmonicLpSubmoduleOn d k E).starProjection f⟫_ℝ = _
  rw [Submodule.inner_starProjection_left_eq_right,
    Submodule.starProjection_eq_self_iff.mpr (Submodule.starProjection_apply_mem _ _)]; rfl

private lemma hasSum_norm_starProjection_sq_of_orthogonalFamily
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (V : ℕ → Submodule ℝ H) [∀ k, FiniteDimensional ℝ (V k)] [∀ k, CompleteSpace (V k)]
    (horth : OrthogonalFamily ℝ (fun k : ℕ ↦ V k) (fun k ↦ (V k).subtypeₗᵢ))
    (hbot : (⨆ k : ℕ, V k)ᗮ = ⊥) (f : H) :
    HasSum (fun k : ℕ ↦ ‖(V k).starProjection f‖ ^ 2) (‖f‖ ^ 2) := by
  have hspan : Submodule.span ℝ (Set.range fun a : Σ k : ℕ, Fin (Module.finrank ℝ (V k)) ↦
        (V a.1).subtypeₗᵢ (stdOrthonormalBasis ℝ (V a.1) a.2)) = ⨆ k : ℕ, V k := by
    refine le_antisymm (Submodule.span_le.mpr ?_) (iSup_le fun k g hg ↦ ?_)
    · rintro _ ⟨⟨k, j⟩, rfl⟩
      exact Submodule.mem_iSup_of_mem k (stdOrthonormalBasis ℝ (V k) j).property
    · have hval := congrArg Subtype.val ((stdOrthonormalBasis ℝ (V k)).sum_repr' ⟨g, hg⟩)
      simp only [Submodule.coe_sum, Submodule.coe_smul_of_tower] at hval
      exact hval ▸ Submodule.sum_mem _ fun j _ ↦
        Submodule.smul_mem _ _ (Submodule.subset_span ⟨⟨k, j⟩, rfl⟩)
  let B : HilbertBasis (Σ k : ℕ, Fin (Module.finrank ℝ (V k))) ℝ H := .mkOfOrthogonalEqBot
    (horth.orthonormal_sigma_orthonormal fun k ↦ (stdOrthonormalBasis ℝ (V k)).orthonormal)
    (by rw [hspan, hbot])
  have hfull : HasSum (fun idx : Σ k : ℕ, Fin (Module.finrank ℝ (V k)) ↦ ⟪B idx, f⟫_ℝ ^ 2)
      (‖f‖ ^ 2) := by
    have h := B.hasSum_inner_mul_inner f f; rw [real_inner_self_eq_norm_sq] at h
    exact h.congr_fun fun idx ↦ by rw [real_inner_comm f (B idx), sq]
  refine hfull.sigma fun k ↦ ?_
  let bk := stdOrthonormalBasis ℝ (V k)
  let pf : V k := ⟨(V k).starProjection f, Submodule.starProjection_apply_mem (V k) f⟩
  have hparseval := bk.sum_inner_mul_inner pf pf; rw [real_inner_self_eq_norm_sq] at hparseval
  have hsum : ∑ j : Fin (Module.finrank ℝ (V k)), ⟪B ⟨k, j⟩, f⟫_ℝ ^ 2 =
      ‖(V k).starProjection f‖ ^ 2 := by
    refine (Finset.sum_congr rfl fun j _ ↦ ?_).trans hparseval
    have hB : B ⟨k, j⟩ = (bk j : H) := by simp [B, bk, HilbertBasis.coe_mkOfOrthogonalEqBot]
    have hinner : ⟪(bk j : H), f⟫_ℝ = ⟪bk j, pf⟫_ℝ := by
      rw [← Submodule.starProjection_eq_self_iff.mpr (bk j).property,
        Submodule.inner_starProjection_left_eq_right]; rfl
    rw [hB, hinner, real_inner_comm (bk j), sq]
  exact hsum ▸ hasSum_fintype _

/-- **Parseval's identity for spherical harmonic projections:**
`∑' k, ‖sphericalHarmonicProj d k f‖² = ‖f‖²` in `L²(uniformSphereMeasure E)`. -/
public theorem hasSum_norm_sphericalHarmonicProj_sq (d : ℕ) [Fact (Module.finrank ℝ E = d + 1)]
    (f : Lp ℝ 2 (uniformSphereMeasure E)) :
    HasSum (fun k : ℕ ↦ ‖sphericalHarmonicProj d k f‖ ^ 2) (‖f‖ ^ 2) :=
  hasSum_norm_starProjection_sq_of_orthogonalFamily
    (fun k ↦ sphericalHarmonicLpSubmoduleOn d k E)
    (orthogonalFamily_sphericalHarmonicLpSubmoduleOn d E)
    (orthogonal_iSup_sphericalHarmonicLpSubmoduleOn_eq_bot d E) f

/-- **Degree-`0` spherical harmonic projection**: `sphericalHarmonicProj d 0 f` is the constant
function equal to the spherical average `∫ x, f x ∂uniformSphereMeasure E`. -/
public theorem sphericalHarmonicProj_zero (d : ℕ) [Fact (Module.finrank ℝ E = d + 1)]
    (f : Lp ℝ 2 (uniformSphereMeasure E)) :
    sphericalHarmonicProj d 0 f =
      ContinuousMap.toLp 2 (uniformSphereMeasure E) ℝ
        (ContinuousMap.const _ (∫ x, f x ∂uniformSphereMeasure E)) := by
  have : Nontrivial E :=
    Module.finrank_pos_iff.mp (by rw [(Fact.out : Module.finrank ℝ E = d + 1)]; omega)
  have := isProbabilityMeasure_uniformSphereMeasure (E := E)
  let e := stdBasisEquiv d E; let c : ℝ := ∫ x, f x ∂uniformSphereMeasure E
  let gC : C(sphere (0 : E) 1, ℝ) := ContinuousMap.const _ c
  have hv_sub : gC ∈ sphericalHarmonicSubmoduleOn d 0 E := by
    rw [mem_sphericalHarmonicSubmoduleOn_iff e]
    exact MvPolynomial.mem_sphericalHarmonicSubmodule_iff.mpr ⟨MvPolynomial.C c,
      MvPolynomial.mem_harmonicSubmodule_iff.mpr
        ⟨MvPolynomial.isHomogeneous_C _ c, MvPolynomial.laplacian_C c⟩, by ext x; simp [gC]⟩
  refine Submodule.eq_starProjection_of_mem_of_inner_eq_zero
      (mem_sphericalHarmonicLpSubmoduleOn_iff.mpr ⟨gC, hv_sub, rfl⟩) fun w hw ↦ ?_
  rcases mem_sphericalHarmonicLpSubmoduleOn_iff.mp hw with ⟨Y, hY, rfl⟩
  rw [mem_sphericalHarmonicSubmoduleOn_iff e] at hY
  rcases MvPolynomial.mem_sphericalHarmonicSubmodule_iff.mp hY with ⟨p, hp, hpY⟩
  have hp0 : p.IsHomogeneous 0 := (MvPolynomial.mem_harmonicSubmodule_iff.mp hp).1
  rw [← MvPolynomial.totalDegree_zero_iff_isHomogeneous,
    MvPolynomial.totalDegree_eq_zero_iff_eq_C] at hp0
  have hY_eq (x : sphere (0 : E) 1) : Y x = p.coeff 0 := by
    have h1 := congrArg (fun g : C(_, ℝ) ↦ g (e.unitSphereEquiv x)) hpY
    simp only [ContinuousMap.comp_apply, ContinuousMap.coe_mk, sphereEval_apply] at h1
    have h2 : e.symm.unitSphereEquiv (e.unitSphereEquiv x) = x := Subtype.ext (by simp)
    rw [h2] at h1; rw [← h1]; conv_lhs => rw [hp0]; exact eval_C _
  rw [inner_sub_left, MeasureTheory.L2.inner_toLp_continuousMap, ContinuousMap.inner_toLp]
  simp only [conj_trivial, hY_eq, ContinuousMap.const_apply]
  rw [integral_const, probReal_univ, one_smul, integral_const_mul, sub_self]

/-- Almost-everywhere evaluation of `sphericalHarmonicProj d 0 f`. -/
public theorem sphericalHarmonicProj_zero_ae (d : ℕ) [Fact (Module.finrank ℝ E = d + 1)]
    (f : Lp ℝ 2 (uniformSphereMeasure E)) :
    sphericalHarmonicProj d 0 f =ᵐ[uniformSphereMeasure E]
      fun _ ↦ ∫ x, f x ∂uniformSphereMeasure E := by
  rw [sphericalHarmonicProj_zero]; exact ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℝ) _ _

/-- Squared `L²` norm of the degree-`0` spherical harmonic projection. -/
public theorem norm_sphericalHarmonicProj_zero_sq (d : ℕ) [Fact (Module.finrank ℝ E = d + 1)]
    (f : Lp ℝ 2 (uniformSphereMeasure E)) :
    ‖sphericalHarmonicProj d 0 f‖ ^ 2 = (∫ x, f x ∂uniformSphereMeasure E) ^ 2 := by
  have : Nontrivial E :=
    Module.finrank_pos_iff.mp (by rw [(Fact.out : Module.finrank ℝ E = d + 1)]; omega)
  have := isProbabilityMeasure_uniformSphereMeasure (E := E)
  rw [← real_inner_self_eq_norm_sq, sphericalHarmonicProj_zero, ContinuousMap.inner_toLp]
  simp [ContinuousMap.const_apply, sq]

/-- `sphericalHarmonicProj d 0 f = 0` if and only if `f` has zero spherical mean. -/
public theorem sphericalHarmonicProj_zero_eq_zero_iff (d : ℕ) [Fact (Module.finrank ℝ E = d + 1)]
    (f : Lp ℝ 2 (uniformSphereMeasure E)) :
    sphericalHarmonicProj d 0 f = 0 ↔ ∫ x, f x ∂uniformSphereMeasure E = 0 := by
  rw [← norm_eq_zero, ← sq_eq_zero_iff (a := ‖sphericalHarmonicProj d 0 f‖),
    norm_sphericalHarmonicProj_zero_sq, sq_eq_zero_iff]

private lemma integrable_smul_sphere (f : Lp ℝ 2 (uniformSphereMeasure E)) :
    Integrable (fun y : sphere (0 : E) 1 ↦ f y • (y : E)) (uniformSphereMeasure E) := by
  refine Integrable.mono' ((Lp.memLp f).integrable one_le_two).norm
    ((Lp.aestronglyMeasurable f).smul continuous_subtypeVal.aestronglyMeasurable)
    (.of_forall fun y ↦ ?_)
  simp [norm_smul, mem_sphere_zero_iff_norm.mp y.property]

private lemma inner_integral_smul_sphere (f : Lp ℝ 2 (uniformSphereMeasure E)) (a : E) :
    ⟪a, ∫ y : sphere (0 : E) 1, f y • (y : E) ∂uniformSphereMeasure E⟫_ℝ =
      ∫ y : sphere (0 : E) 1, ⟪a, (y : E)⟫_ℝ * f y ∂uniformSphereMeasure E := by
  rw [← InnerProductSpace.toDual_apply_apply (𝕜 := ℝ),
    ← ContinuousLinearMap.integral_comp_comm _ (integrable_smul_sphere f)]
  refine integral_congr_ae (.of_forall fun y ↦ ?_)
  dsimp only; rw [InnerProductSpace.toDual_apply_apply, real_inner_smul_right, mul_comm]

omit [MeasurableSpace E] [BorelSpace E] in
private lemma continuous_linear_sphere_mem_submodule (d : ℕ) [Fact (Module.finrank ℝ E = d + 1)]
    (m : E) :
    (⟨fun x : sphere (0 : E) 1 ↦ ⟪m, (x : E)⟫_ℝ, by fun_prop⟩ : C(sphere (0 : E) 1, ℝ)) ∈
      sphericalHarmonicSubmoduleOn d 1 E := by
  let e := stdBasisEquiv d E; rw [mem_sphericalHarmonicSubmoduleOn_iff e]
  let q : MvPolynomial (Fin (d + 1)) ℝ :=
    ∑ j : Fin (d + 1), MvPolynomial.C (e m j) * MvPolynomial.X j
  have hq_hom : q.IsHomogeneous 1 := MvPolynomial.IsHomogeneous.sum _ _ _ fun j _ ↦ by
    simpa using (MvPolynomial.isHomogeneous_C _ (e m j)).mul (MvPolynomial.isHomogeneous_X ℝ j)
  refine MvPolynomial.mem_sphericalHarmonicSubmodule_iff.mpr ⟨q,
    MvPolynomial.mem_harmonicSubmodule_iff.mpr ⟨hq_hom, hq_hom.laplacian_eq_zero_of_le_one le_rfl⟩,
    ?_⟩
  ext y; simp only [sphereEval_apply, ContinuousMap.comp_apply, ContinuousMap.coe_mk,
    LinearIsometryEquiv.coe_unitSphereEquiv_apply]
  have hinner : ⟪m, e.symm (y : EuclideanSpace ℝ (Fin (d + 1)))⟫_ℝ =
      ⟪e m, (y : EuclideanSpace ℝ (Fin (d + 1)))⟫_ℝ := by rw [← e.inner_map_map, e.apply_symm_apply]
  rw [hinner, EuclideanSpace.inner_eq_star_dotProduct]
  simp only [q, map_sum, map_mul, eval_C, eval_X, star_trivial, dotProduct]
  exact Finset.sum_congr rfl fun j _ ↦ mul_comm _ _

/-- **Degree-`1` spherical harmonic projection**: `sphericalHarmonicProj d 1 f` is the linear
observable `x ↦ (d + 1) * ⟪∫ y, f y • y dμ, x⟫`. -/
public theorem sphericalHarmonicProj_one (d : ℕ) [Fact (Module.finrank ℝ E = d + 1)]
    (f : Lp ℝ 2 (uniformSphereMeasure E)) :
    sphericalHarmonicProj d 1 f =
      ContinuousMap.toLp 2 (uniformSphereMeasure E) ℝ
        ⟨fun x ↦ ((d : ℝ) + 1) *
            ⟪∫ y : sphere (0 : E) 1, f y • (y : E) ∂uniformSphereMeasure E, (x : E)⟫_ℝ,
          by fun_prop⟩ := by
  let e := stdBasisEquiv d E
  let m : E := ∫ y : sphere (0 : E) 1, f y • (y : E) ∂uniformSphereMeasure E
  let gC : C(sphere (0 : E) 1, ℝ) := ⟨fun x ↦ ((d : ℝ) + 1) * ⟪m, (x : E)⟫_ℝ, by fun_prop⟩
  have hg_sub : gC ∈ sphericalHarmonicSubmoduleOn d 1 E := by
    have hsm : gC = ((d : ℝ) + 1) •
        (⟨fun x : sphere (0 : E) 1 ↦ ⟪m, (x : E)⟫_ℝ, by fun_prop⟩ : C(sphere (0 : E) 1, ℝ)) := by
      ext x; simp [gC, smul_eq_mul]
    rw [hsm]; exact (sphericalHarmonicSubmoduleOn d 1 E).smul_mem _
      (continuous_linear_sphere_mem_submodule d m)
  have hv_mem : ContinuousMap.toLp 2 (uniformSphereMeasure E) ℝ gC ∈
      sphericalHarmonicLpSubmoduleOn d 1 E :=
    mem_sphericalHarmonicLpSubmoduleOn_iff.mpr ⟨gC, hg_sub, rfl⟩
  have hinner_a (a : E) :
      ⟪f - ContinuousMap.toLp 2 (uniformSphereMeasure E) ℝ gC,
        ContinuousMap.toLp 2 (uniformSphereMeasure E) ℝ
          ⟨fun x : sphere (0 : E) 1 ↦ ⟪a, (x : E)⟫_ℝ, by fun_prop⟩⟫_ℝ = 0 := by
    rw [inner_sub_left, MeasureTheory.L2.inner_toLp_continuousMap, ContinuousMap.inner_toLp]
    simp only [conj_trivial, ContinuousMap.coe_mk, gC]
    have h1 : ∫ x : sphere (0 : E) 1, ⟪a, (x : E)⟫_ℝ * f x ∂uniformSphereMeasure E = ⟪a, m⟫_ℝ :=
      (inner_integral_smul_sphere f a).symm
    have h2 : ∫ x : sphere (0 : E) 1,
          ⟪a, (x : E)⟫_ℝ * (((d : ℝ) + 1) * ⟪m, (x : E)⟫_ℝ) ∂uniformSphereMeasure E = ⟪a, m⟫_ℝ := by
      have hmul : ∀ x : sphere (0 : E) 1, ⟪a, (x : E)⟫_ℝ * (((d : ℝ) + 1) * ⟪m, (x : E)⟫_ℝ) =
          ((d : ℝ) + 1) * (⟪a, (x : E)⟫_ℝ * ⟪m, (x : E)⟫_ℝ) := fun x ↦ by ring
      simp_rw [hmul, integral_const_mul, integral_inner_mul_inner_uniformSphereMeasure a m]
      have hdim : Module.finrank ℝ E = d + 1 := Fact.out
      rw [hdim]; push_cast; field_simp [(by positivity : ((d : ℝ) + 1) ≠ 0)]
    rw [h1, h2, sub_self]
  refine Submodule.eq_starProjection_of_mem_of_inner_eq_zero hv_mem fun w hw ↦ ?_
  rcases mem_sphericalHarmonicLpSubmoduleOn_iff.mp hw with ⟨Y, hY, rfl⟩
  rw [mem_sphericalHarmonicSubmoduleOn_iff e] at hY
  rcases MvPolynomial.mem_sphericalHarmonicSubmodule_iff.mp hY with ⟨p, hp, hpY⟩
  have hp1 : p = ∑ i : Fin (d + 1), p.coeff (Finsupp.single i 1) • MvPolynomial.X i := by
    rw [← MvPolynomial.homogeneousComponent_one_eq_sum p,
      MvPolynomial.homogeneousComponent_eq_self (MvPolynomial.mem_harmonicSubmodule_iff.mp hp).1]
  let b : Fin (d + 1) → E := fun i ↦ e.symm (EuclideanSpace.single i 1)
  have hY_sum : Y = ∑ i : Fin (d + 1), p.coeff (Finsupp.single i 1) •
      (⟨fun x : sphere (0 : E) 1 ↦ ⟪b i, (x : E)⟫_ℝ, by fun_prop⟩ : C(sphere (0 : E) 1, ℝ)) := by
    ext x; have h1 := congrArg (fun g : C(_, ℝ) ↦ g (e.unitSphereEquiv x)) hpY
    simp only [ContinuousMap.comp_apply, ContinuousMap.coe_mk, sphereEval_apply] at h1
    have h2 : e.symm.unitSphereEquiv (e.unitSphereEquiv x) = x := Subtype.ext (by simp)
    rw [h2] at h1; conv_lhs => rw [← h1, hp1, map_sum]
    simp only [smul_eq_mul, FunLike.coe_sum, Finset.sum_apply, FunLike.coe_smul,
      Pi.smul_apply, ContinuousMap.coe_mk]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hi : (e (x : E)).ofLp i = ⟪b i, (x : E)⟫_ℝ := by
      have : ⟪b i, (x : E)⟫_ℝ = ⟪EuclideanSpace.single i (1 : ℝ), e (x : E)⟫_ℝ := by
        rw [← e.inner_map_map]; simp [b]
      rw [this, EuclideanSpace.inner_single_left]; simp
    rw [MvPolynomial.smul_eq_C_mul, map_mul, eval_C, eval_X,
      LinearIsometryEquiv.coe_unitSphereEquiv_apply, hi, Algebra.algebraMap_self,
      RingHom.id_apply]
  rw [hY_sum, map_sum, inner_sum]
  refine Finset.sum_eq_zero fun i _ ↦ ?_
  rw [map_smul, real_inner_smul_right, hinner_a (b i), mul_zero]

/-- Almost-everywhere evaluation of `sphericalHarmonicProj d 1 f`. -/
public theorem sphericalHarmonicProj_one_ae (d : ℕ) [Fact (Module.finrank ℝ E = d + 1)]
    (f : Lp ℝ 2 (uniformSphereMeasure E)) :
    sphericalHarmonicProj d 1 f =ᵐ[uniformSphereMeasure E]
      fun x ↦ ((d : ℝ) + 1) *
        ⟪∫ y : sphere (0 : E) 1, f y • (y : E) ∂uniformSphereMeasure E, (x : E)⟫_ℝ := by
  rw [sphericalHarmonicProj_one]
  exact ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℝ) (uniformSphereMeasure E) _

/-- Squared `L²` norm of the degree-`1` spherical harmonic projection:
`‖π₁ f‖² = (d + 1) * ‖∫ x, f x • x dμ‖²`. -/
public theorem norm_sphericalHarmonicProj_one_sq (d : ℕ) [Fact (Module.finrank ℝ E = d + 1)]
    (f : Lp ℝ 2 (uniformSphereMeasure E)) :
    ‖sphericalHarmonicProj d 1 f‖ ^ 2 =
      ((d : ℝ) + 1) * ‖∫ x : sphere (0 : E) 1, f x • (x : E) ∂uniformSphereMeasure E‖ ^ 2 := by
  let m : E := ∫ x : sphere (0 : E) 1, f x • (x : E) ∂uniformSphereMeasure E
  rw [norm_sphericalHarmonicProj_sq_eq_inner, sphericalHarmonicProj_one,
    MeasureTheory.L2.inner_toLp_continuousMap]
  have hfun (x : sphere (0 : E) 1) :
      ((d : ℝ) + 1) * ⟪m, (x : E)⟫_ℝ * starRingEnd ℝ (f x) =
        ((d : ℝ) + 1) * (⟪m, (x : E)⟫_ℝ * f x) := by rw [conj_trivial, mul_assoc]
  change ∫ x, ((d : ℝ) + 1) * ⟪m, (x : E)⟫_ℝ * starRingEnd ℝ (f x) ∂uniformSphereMeasure E = _
  rw [integral_congr_ae (.of_forall hfun), integral_const_mul, ← inner_integral_smul_sphere f m,
    real_inner_self_eq_norm_sq]

/-- `sphericalHarmonicProj d 1 f = 0` if and only if all linear first moments
`∫ ⟪a, x⟫ f(x) dμ` vanish. -/
public theorem sphericalHarmonicProj_one_eq_zero_iff (d : ℕ) [Fact (Module.finrank ℝ E = d + 1)]
    (f : Lp ℝ 2 (uniformSphereMeasure E)) :
    sphericalHarmonicProj d 1 f = 0 ↔
      ∀ a : E, ∫ x : sphere (0 : E) 1, ⟪a, (x : E)⟫_ℝ * f x ∂uniformSphereMeasure E = 0 := by
  let m : E := ∫ x : sphere (0 : E) 1, f x • (x : E) ∂uniformSphereMeasure E
  rw [← norm_eq_zero, ← sq_eq_zero_iff (a := ‖sphericalHarmonicProj d 1 f‖),
    norm_sphericalHarmonicProj_one_sq, mul_eq_zero]
  have hd1 : ((d : ℝ) + 1) ≠ 0 := by positivity
  simp only [hd1, false_or, sq_eq_zero_iff, norm_eq_zero]; constructor
  · intro hm a
    rw [← inner_integral_smul_sphere f a, show ∫ x : sphere (0 : E) 1, f x • (x : E)
      ∂uniformSphereMeasure E = 0 from hm, inner_zero_right]
  · intro ha
    have hm : ⟪m, m⟫_ℝ = 0 := by rw [inner_integral_smul_sphere f m]; exact ha m
    exact inner_self_eq_zero.mp hm

private lemma exists_harmonicH1_of_mem {d k : ℕ} [Fact (Module.finrank ℝ E = d + 1)]
    {f : Lp ℝ 2 (uniformSphereMeasure E)} (hf : f ∈ sphericalHarmonicLpSubmoduleOn d k E) :
    ∃ h : SobolevH1 (𝓡 d) (sphere (0 : E) 1),
      toLpProb h = f ∧ ∀ u : SobolevH1 (𝓡 d) (sphere (0 : E) 1),
        SobolevH1.dirichletForm u h = riemannianTotalVolume (𝓡 d) (sphere (0 : E) 1) *
          ((k : ℝ) * ((k : ℝ) + (d : ℝ) - 1)) * ⟪toLpProb u, f⟫_ℝ := by
  let e := stdBasisEquiv d E; rcases mem_sphericalHarmonicLpSubmoduleOn_iff.mp hf with ⟨Y, hY, rfl⟩
  rw [mem_sphericalHarmonicSubmoduleOn_iff e] at hY
  rcases MvPolynomial.mem_sphericalHarmonicSubmodule_iff.mp hY with ⟨p, hp, hpY⟩
  have hYeq : (⟨harmonicSmoothIso e p, (harmonicSmoothIso e p).contMDiff.continuous⟩ :
      C(sphere (0 : E) 1, ℝ)) = Y := ContinuousMap.ext fun x ↦ by
    have h1 := congrArg (fun g : C(_, ℝ) ↦ g (e.unitSphereEquiv x)) hpY
    simp only [ContinuousMap.comp_apply, ContinuousMap.coe_mk] at h1
    have h2 : e.symm.unitSphereEquiv (e.unitSphereEquiv x) = x := Subtype.ext (by simp)
    rw [h2] at h1; exact h1
  refine ⟨SobolevH1.ofSmooth (harmonicSmoothIso e p), ?_, fun u ↦ ?_⟩
  · rw [toLpProb_ofSmooth, hYeq]
  · rw [dirichletForm_ofSmooth_harmonicSmoothIso_eq_mul_inner e hp u, hYeq]

private lemma sphere_eig_mono (d : ℕ) {k ℓ : ℕ} (hkl : k ≤ ℓ) :
    (k : ℝ) * ((k : ℝ) + (d : ℝ) - 1) ≤ (ℓ : ℝ) * ((ℓ : ℝ) + (d : ℝ) - 1) := by
  rcases Nat.eq_zero_or_pos ℓ with rfl | hℓ
  · rw [Nat.eq_zero_of_le_zero hkl]
  · have : (1 : ℝ) ≤ (ℓ : ℝ) := by exact_mod_cast hℓ
    have : (k : ℝ) ≤ (ℓ : ℝ) := Nat.cast_le.mpr hkl
    nlinarith [Nat.cast_nonneg (α := ℝ) k, Nat.cast_nonneg (α := ℝ) d]

private lemma bilinear_sum_orthogonal {A : Type*} [SeminormedAddCommGroup A] [NormedSpace ℝ A]
    (B : A →L[ℝ] A →L[ℝ] ℝ) (hcomm : ∀ x y, B x y = B y x) (M : ℕ) (h : ℕ → A) (val : ℕ → ℝ)
    (hdiag : ∀ k, B (h k) (h k) = val k) (horth : ∀ k₁ k₂, k₁ ≠ k₂ → B (h k₁) (h k₂) = 0) :
    B (∑ k ∈ Finset.range M, h k) (∑ k ∈ Finset.range M, h k) = ∑ k ∈ Finset.range M, val k := by
  rw [map_sum]; refine Finset.sum_congr rfl fun k₁ hk₁ ↦ ?_
  rw [hcomm, map_sum, Finset.sum_eq_single k₁ (fun k₂ _ hne ↦ horth k₁ k₂ hne.symm)
    fun hnot ↦ (hnot hk₁).elim, hdiag]

private lemma spectral_partial_sum_le_dirichletForm (d M : ℕ) [Fact (Module.finrank ℝ E = d + 1)]
    (u : SobolevH1 (𝓡 d) (sphere (0 : E) 1)) :
    ∑ k ∈ Finset.range M,
        (k : ℝ) * ((k : ℝ) + (d : ℝ) - 1) * ‖sphericalHarmonicProj d k (toLpProb u)‖ ^ 2 ≤
      (riemannianTotalVolume (𝓡 d) (sphere (0 : E) 1))⁻¹ * SobolevH1.dirichletForm u u := by
  have hV := riemannianTotalVolume_sphere_pos (E := E) (d := d)
  choose h h_lp h_dir using fun k ↦
    exists_harmonicH1_of_mem (sphericalHarmonicProj_mem d k (toLpProb u))
  have hDuM : SobolevH1.dirichletForm u (∑ k ∈ Finset.range M, h k) =
      riemannianTotalVolume (𝓡 d) (sphere (0 : E) 1) * ∑ k ∈ Finset.range M,
        (k : ℝ) * ((k : ℝ) + (d : ℝ) - 1) * ‖sphericalHarmonicProj d k (toLpProb u)‖ ^ 2 := by
    rw [map_sum, Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [h_dir k u, ← norm_sphericalHarmonicProj_sq_eq_inner, mul_assoc]
  have hDuMuM : SobolevH1.dirichletForm (∑ k ∈ Finset.range M, h k) (∑ k ∈ Finset.range M, h k) =
      riemannianTotalVolume (𝓡 d) (sphere (0 : E) 1) * ∑ k ∈ Finset.range M,
        (k : ℝ) * ((k : ℝ) + (d : ℝ) - 1) * ‖sphericalHarmonicProj d k (toLpProb u)‖ ^ 2 := by
    rw [bilinear_sum_orthogonal SobolevH1.dirichletForm SobolevH1.dirichletForm_comm M h _
      (fun k ↦ by rw [h_dir k (h k), h_lp k, real_inner_self_eq_norm_sq, mul_assoc])
      (fun k₁ k₂ hne ↦ by
        rw [h_dir k₂ (h k₁), h_lp k₁, inner_sphericalHarmonicProj_eq_zero_of_ne hne, mul_zero]),
      ← Finset.mul_sum]
  have hnn := SobolevH1.dirichletForm_self_nonneg (u - ∑ k ∈ Finset.range M, h k)
  rw [map_sub, map_sub, FunLike.coe_sub, Pi.sub_apply, Pi.sub_apply,
    SobolevH1.dirichletForm_comm (∑ k ∈ Finset.range M, h k) u, hDuM, hDuMuM] at hnn
  rw [inv_mul_eq_div, le_div_iff₀' hV]; linarith

/-- **Spectral lower bound on `H¹(S^d)` (total Riemannian volume form).** For every `d, K : ℕ`
and `u : SobolevH1 (𝓡 d) (sphere (0 : E) 1)`, `V⁻¹ D(u, u)` dominates the finite spectral sum up
to `K` plus `K(K + d - 1)` times the `L²` tail energy. -/
public theorem dirichletForm_ge_spectral_sum_add_tail_totalVolume {d : ℕ}
    [Fact (Module.finrank ℝ E = d + 1)] (u : SobolevH1 (𝓡 d) (sphere (0 : E) 1)) (K : ℕ) :
    (∑ k ∈ Finset.range K,
        (k : ℝ) * ((k : ℝ) + (d : ℝ) - 1) * ‖sphericalHarmonicProj d k (toLpProb u)‖ ^ 2) +
      (K : ℝ) * ((K : ℝ) + (d : ℝ) - 1) *
        (‖toLpProb u‖ ^ 2 -
          ∑ k ∈ Finset.range K, ‖sphericalHarmonicProj d k (toLpProb u)‖ ^ 2) ≤
      (riemannianTotalVolume (𝓡 d) (sphere (0 : E) 1))⁻¹ *
        SobolevH1.dirichletForm u u := by
  have hparseval : Tendsto (fun M : ℕ ↦ ∑ k ∈ Finset.range M,
        ‖sphericalHarmonicProj d k (toLpProb u)‖ ^ 2) atTop (𝓝 (‖toLpProb u‖ ^ 2)) :=
    (hasSum_norm_sphericalHarmonicProj_sq d (toLpProb u)).tendsto_sum_nat
  refine le_of_tendsto (tendsto_const_nhds.add ((hparseval.sub tendsto_const_nhds).const_mul _)) ?_
  filter_upwards [eventually_ge_atTop K] with M hKM
  have hsplit_norm : (∑ k ∈ Finset.range M, ‖sphericalHarmonicProj d k (toLpProb u)‖ ^ 2) -
        ∑ k ∈ Finset.range K, ‖sphericalHarmonicProj d k (toLpProb u)‖ ^ 2 =
      ∑ k ∈ Finset.Ico K M, ‖sphericalHarmonicProj d k (toLpProb u)‖ ^ 2 := by
    rw [← Finset.sum_range_add_sum_Ico _ hKM, add_sub_cancel_left]
  change (∑ k ∈ Finset.range K,
        (k : ℝ) * ((k : ℝ) + (d : ℝ) - 1) * ‖sphericalHarmonicProj d k (toLpProb u)‖ ^ 2) +
      (K : ℝ) * ((K : ℝ) + (d : ℝ) - 1) *
        ((∑ k ∈ Finset.range M, ‖sphericalHarmonicProj d k (toLpProb u)‖ ^ 2) -
          ∑ k ∈ Finset.range K, ‖sphericalHarmonicProj d k (toLpProb u)‖ ^ 2) ≤ _
  rw [hsplit_norm, Finset.mul_sum]
  refine (add_le_add_right (Finset.sum_le_sum fun k hk ↦ mul_le_mul_of_nonneg_right
    (sphere_eig_mono d (Finset.mem_Ico.mp hk).1) (sq_nonneg _)) _).trans ?_
  rw [Finset.sum_range_add_sum_Ico _ hKM]; exact spectral_partial_sum_le_dirichletForm d M u

/-- **Spectral lower bound on `H¹(S^d)` (`d ≥ 1`).** For `0 < d`,
`u : SobolevH1 (𝓡 d) (sphere (0 : E) 1)`, and any cutoff `K : ℕ`,
`(roundSphereVolume d)⁻¹ * dirichletForm u u` dominates the finite spectral sum up to `K` plus
`K(K + d - 1)` times the `L²` tail energy. -/
public theorem dirichletForm_ge_spectral_sum_add_tail {d : ℕ}
    [Fact (Module.finrank ℝ E = d + 1)] (hd : 0 < d)
    (u : SobolevH1 (𝓡 d) (sphere (0 : E) 1)) (K : ℕ) :
    (∑ k ∈ Finset.range K,
        (k : ℝ) * ((k : ℝ) + (d : ℝ) - 1) * ‖sphericalHarmonicProj d k (toLpProb u)‖ ^ 2) +
      (K : ℝ) * ((K : ℝ) + (d : ℝ) - 1) *
        (‖toLpProb u‖ ^ 2 -
          ∑ k ∈ Finset.range K, ‖sphericalHarmonicProj d k (toLpProb u)‖ ^ 2) ≤
      (roundSphereVolume d)⁻¹ * SobolevH1.dirichletForm u u := by
  simpa only [riemannianTotalVolume_sphere hd] using
    dirichletForm_ge_spectral_sum_add_tail_totalVolume u K

/-- **`K = 2` spectral gap on `H¹(S^d)`.** For `0 < d`, if
`u : SobolevH1 (𝓡 d) (sphere (0 : E) 1)` has zero spherical mean and vanishing first moments
`∫ ⟪a, x⟫ u(x) dμ = 0` for all `a : E`, then
`2 (d + 1) ‖toLpProb u‖² ≤ (roundSphereVolume d)⁻¹ * dirichletForm u u`. -/
public theorem dirichletForm_ge_two_mul_succ_norm_toLpProb_sq {d : ℕ}
    [Fact (Module.finrank ℝ E = d + 1)] (hd : 0 < d)
    (u : SobolevH1 (𝓡 d) (sphere (0 : E) 1))
    (h0 : ∫ x, toLpProb u x ∂uniformSphereMeasure E = 0)
    (h1 : ∀ a : E, ∫ x, ⟪a, (x : E)⟫_ℝ * toLpProb u x ∂uniformSphereMeasure E = 0) :
    2 * ((d : ℝ) + 1) * ‖toLpProb u‖ ^ 2 ≤
      (roundSphereVolume d)⁻¹ * SobolevH1.dirichletForm u u := by
  have hp0 := (sphericalHarmonicProj_zero_eq_zero_iff d (toLpProb u)).mpr h0
  have hp1 := (sphericalHarmonicProj_one_eq_zero_iff d (toLpProb u)).mpr h1
  have hspec := dirichletForm_ge_spectral_sum_add_tail hd u 2
  rw [Finset.sum_range_succ, Finset.sum_range_one, Finset.sum_range_succ, Finset.sum_range_one,
    hp0, hp1] at hspec
  simp only [norm_zero, zero_pow two_ne_zero, mul_zero, add_zero, sub_zero, Nat.cast_ofNat] at hspec
  linarith

private lemma sphericalHarmonicProj_comp_eq_zero_of_ne {d k₁ k₂ : ℕ}
    [Fact (Module.finrank ℝ E = d + 1)] (hk : k₁ ≠ k₂)
    (f : Lp ℝ 2 (uniformSphereMeasure E)) :
    sphericalHarmonicProj d k₁ (sphericalHarmonicProj d k₂ f) = 0 := by
  change (sphericalHarmonicLpSubmoduleOn d k₁ E).starProjection (sphericalHarmonicProj d k₂ f) = 0
  rw [Submodule.starProjection_apply_eq_zero_iff, Submodule.mem_orthogonal]
  intro w hw; exact orthogonalFamily_sphericalHarmonicLpSubmoduleOn d E hk
    ⟨w, hw⟩ ⟨sphericalHarmonicProj d k₂ f, sphericalHarmonicProj_mem d k₂ f⟩

omit [MeasurableSpace E] [BorelSpace E] in
private def linearSphereSmooth (d : ℕ) [Fact (Module.finrank ℝ E = d + 1)] (m : E) :
    C^∞⟮𝓡 d, sphere (0 : E) 1; ℝ⟯ :=
  ⟨fun x ↦ ((d : ℝ) + 1) * ⟪m, (x : E)⟫_ℝ,
    contMDiff_const.mul ((innerSL ℝ m).contDiff.contMDiff.comp contMDiff_coe_sphere)⟩

private lemma dirichletForm_linearSphereSmooth_right (d : ℕ) [Fact (Module.finrank ℝ E = d + 1)]
    (m : E) (v : SobolevH1 (𝓡 d) (sphere (0 : E) 1)) :
    SobolevH1.dirichletForm v (SobolevH1.ofSmooth (linearSphereSmooth d m)) =
      riemannianTotalVolume (𝓡 d) (sphere (0 : E) 1) * (d : ℝ) *
        ⟪toLpProb v, toLpProb (SobolevH1.ofSmooth (linearSphereSmooth d m))⟫_ℝ := by
  let e := stdBasisEquiv d E
  let q : MvPolynomial (Fin (d + 1)) ℝ :=
    MvPolynomial.C ((d : ℝ) + 1) * ∑ j : Fin (d + 1), MvPolynomial.C (e m j) * MvPolynomial.X j
  have hq_hom : q.IsHomogeneous 1 := (MvPolynomial.isHomogeneous_C _ _).mul
    (MvPolynomial.IsHomogeneous.sum _ _ _ fun j _ ↦ by
      simpa using (MvPolynomial.isHomogeneous_C _ (e m j)).mul (MvPolynomial.isHomogeneous_X ℝ j))
  have hq_harm : q ∈ MvPolynomial.harmonicSubmodule (Fin (d + 1)) ℝ 1 :=
    MvPolynomial.mem_harmonicSubmodule_iff.mpr ⟨hq_hom, hq_hom.laplacian_eq_zero_of_le_one le_rfl⟩
  have hlin : linearSphereSmooth d m = harmonicSmoothIso e q := by
    ext x; change ((d : ℝ) + 1) * ⟪m, (x : E)⟫_ℝ = MvPolynomial.sphereEval q (e.unitSphereEquiv x)
    simp only [sphereEval_apply, LinearIsometryEquiv.coe_unitSphereEquiv_apply]
    have hinner : ⟪m, (x : E)⟫_ℝ = ⟪e m, e (x : E)⟫_ℝ := (e.inner_map_map m (x : E)).symm
    rw [hinner, EuclideanSpace.inner_eq_star_dotProduct]
    simp only [q, map_mul, map_sum, eval_C, eval_X, star_trivial, dotProduct]
    congr 1; exact Finset.sum_congr rfl fun j _ ↦ mul_comm _ _
  rw [hlin, dirichletForm_ofSmooth_harmonicSmoothIso_eq_mul_inner e hq_harm v, toLpProb_ofSmooth]
  ring

private lemma inner_sphericalHarmonicProj_self_right (d k : ℕ) [Fact (Module.finrank ℝ E = d + 1)]
    (v g : Lp ℝ 2 (uniformSphereMeasure E)) :
    ⟪v, sphericalHarmonicProj d k g⟫_ℝ =
      ⟪sphericalHarmonicProj d k v, sphericalHarmonicProj d k g⟫_ℝ := by
  change ⟪v, (sphericalHarmonicLpSubmoduleOn d k E).starProjection g⟫_ℝ =
    ⟪(sphericalHarmonicLpSubmoduleOn d k E).starProjection v,
      (sphericalHarmonicLpSubmoduleOn d k E).starProjection g⟫_ℝ
  rw [Submodule.inner_starProjection_left_eq_right,
    Submodule.starProjection_eq_self_iff.mpr (Submodule.starProjection_apply_mem _ _)]

private lemma dirichletForm_add_add_of_ortho {d : ℕ} [Fact (Module.finrank ℝ E = d + 1)]
    {r u₀ u₁ : SobolevH1 (𝓡 d) (sphere (0 : E) 1)}
    (h0 : ∀ w, SobolevH1.dirichletForm w u₀ = 0) (hr1 : SobolevH1.dirichletForm r u₁ = 0) :
    SobolevH1.dirichletForm (r + u₀ + u₁) (r + u₀ + u₁) =
      SobolevH1.dirichletForm r r + SobolevH1.dirichletForm u₁ u₁ := by
  have h0l : ∀ w, SobolevH1.dirichletForm u₀ w = 0 := fun w ↦
    (SobolevH1.dirichletForm_comm u₀ w).trans (h0 w)
  have h1r : SobolevH1.dirichletForm u₁ r = 0 := (SobolevH1.dirichletForm_comm u₁ r).trans hr1
  simp only [map_add, add_apply, h0, h0l, hr1, h1r, add_zero, zero_add]

private lemma norm_sq_add_add_of_ortho {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] {a b c : H}
    (hab : ⟪a, b⟫_ℝ = 0) (hac : ⟪a, c⟫_ℝ = 0) (hbc : ⟪b, c⟫_ℝ = 0) :
    ‖a + b + c‖ ^ 2 = ‖a‖ ^ 2 + ‖b‖ ^ 2 + ‖c‖ ^ 2 := by
  have h1 : ‖a + b‖ ^ 2 = ‖a‖ ^ 2 + ‖b‖ ^ 2 := by rw [norm_add_sq_real, hab]; ring
  have h2 : ⟪a + b, c⟫_ℝ = 0 := by rw [inner_add_left, hac, hbc, add_zero]
  rw [norm_add_sq_real (a + b) c, h2, h1]; ring

/-- **Exact degree-`≤ 1` orthogonal decomposition in `H¹(S^d)`.** For `0 < d` and every
`u : SobolevH1 (𝓡 d) (sphere (0 : E) 1)`, setting `c₀ = ∫ u dμ` and `m = ∫ u(x) x dμ ∈ E`,
there exists `uTilde : SobolevH1 (𝓡 d) (sphere (0 : E) 1)` with vanishing `0`-th and `1`-st
spherical moments such that `u = uTilde + c₀ + (d + 1) ⟪m, ·⟫`,
`D(u, u) = D(uTilde, uTilde) + d(d + 1) ‖m‖² ω_d`, and
`‖toLpProb u‖² = ‖toLpProb uTilde‖² + c₀² + (d + 1) ‖m‖²`. -/
public theorem exists_ortho_decomp_degree_one {d : ℕ} [Fact (Module.finrank ℝ E = d + 1)]
    (hd : 0 < d) (u : SobolevH1 (𝓡 d) (sphere (0 : E) 1)) :
    let c₀ : ℝ := ∫ x, toLpProb u x ∂uniformSphereMeasure E
    let m : E := ∫ x : sphere (0 : E) 1, toLpProb u x • (x : E) ∂uniformSphereMeasure E
    ∃ uTilde : SobolevH1 (𝓡 d) (sphere (0 : E) 1),
      u = uTilde + SobolevH1.ofSmooth (ContMDiffMap.const c₀) +
          SobolevH1.ofSmooth
            ⟨fun x : sphere (0 : E) 1 ↦ ((d : ℝ) + 1) * ⟪m, (x : E)⟫_ℝ,
              contMDiff_const.mul
                ((innerSL ℝ m).contDiff.contMDiff.comp contMDiff_coe_sphere)⟩ ∧
      (∫ x, toLpProb uTilde x ∂uniformSphereMeasure E = 0) ∧
      (∀ a : E, ∫ x, ⟪a, (x : E)⟫_ℝ * toLpProb uTilde x ∂uniformSphereMeasure E = 0) ∧
      SobolevH1.dirichletForm u u = SobolevH1.dirichletForm uTilde uTilde +
        (d : ℝ) * ((d : ℝ) + 1) * ‖m‖ ^ 2 * roundSphereVolume d ∧
      ‖toLpProb u‖ ^ 2 = ‖toLpProb uTilde‖ ^ 2 + c₀ ^ 2 + ((d : ℝ) + 1) * ‖m‖ ^ 2 := by
  intro c₀ m
  let u₀ : SobolevH1 (𝓡 d) (sphere (0 : E) 1) := SobolevH1.ofSmooth (ContMDiffMap.const c₀)
  let u₁ : SobolevH1 (𝓡 d) (sphere (0 : E) 1) := SobolevH1.ofSmooth (linearSphereSmooth d m)
  let r : SobolevH1 (𝓡 d) (sphere (0 : E) 1) := u - u₀ - u₁
  have hu₀ : toLpProb u₀ = sphericalHarmonicProj d 0 (toLpProb u) := by
    rw [toLpProb_ofSmooth, sphericalHarmonicProj_zero]; rfl
  have hu₁ : toLpProb u₁ = sphericalHarmonicProj d 1 (toLpProb u) := by
    rw [toLpProb_ofSmooth, sphericalHarmonicProj_one]; rfl
  have hfr : toLpProb r = toLpProb u - toLpProb u₀ - toLpProb u₁ := by
    change toLpProb (u - u₀ - u₁) = _; rw [map_sub, map_sub]
  have hp_rem0 : sphericalHarmonicProj d 0 (toLpProb r) = 0 := by
    rw [hfr, map_sub, map_sub, hu₀, hu₁, sphericalHarmonicProj_idem,
      sphericalHarmonicProj_comp_eq_zero_of_ne (by decide), sub_self, sub_zero]
  have hp_rem1 : sphericalHarmonicProj d 1 (toLpProb r) = 0 := by
    rw [hfr, map_sub, map_sub, hu₀, hu₁, sphericalHarmonicProj_comp_eq_zero_of_ne (by decide),
      sphericalHarmonicProj_idem, sub_zero, sub_self]
  have hT0 : ⟪toLpProb r, toLpProb u₀⟫_ℝ = 0 := by
    rw [hu₀, inner_sphericalHarmonicProj_self_right, hp_rem0, inner_zero_left]
  have hT1 : ⟪toLpProb r, toLpProb u₁⟫_ℝ = 0 := by
    rw [hu₁, inner_sphericalHarmonicProj_self_right, hp_rem1, inner_zero_left]
  have h01 : ⟪toLpProb u₀, toLpProb u₁⟫_ℝ = 0 := by
    rw [hu₀, hu₁, inner_sphericalHarmonicProj_self_right,
      sphericalHarmonicProj_comp_eq_zero_of_ne (by decide), inner_zero_left]
  have hDuT1 : SobolevH1.dirichletForm r u₁ = 0 := by
    rw [dirichletForm_linearSphereSmooth_right d m r, hT1, mul_zero]
  have hn0 : ‖toLpProb u₀‖ ^ 2 = c₀ ^ 2 := by rw [hu₀, norm_sphericalHarmonicProj_zero_sq]
  have hn1 : ‖toLpProb u₁‖ ^ 2 = ((d : ℝ) + 1) * ‖m‖ ^ 2 := by
    rw [hu₁, norm_sphericalHarmonicProj_one_sq]
  have hDu₁ : SobolevH1.dirichletForm u₁ u₁ =
      (d : ℝ) * ((d : ℝ) + 1) * ‖m‖ ^ 2 * roundSphereVolume d := by
    rw [dirichletForm_linearSphereSmooth_right d m u₁, riemannianTotalVolume_sphere hd,
      real_inner_self_eq_norm_sq, hn1]; ring
  have hdec : u = r + u₀ + u₁ := by
    change u = u - u₀ - u₁ + u₀ + u₁; rw [add_right_comm, sub_add_cancel, sub_add_cancel]
  have hDu₀ : ∀ w, SobolevH1.dirichletForm w u₀ = 0 := fun w ↦ by
    have hc : u₀ = c₀ • SobolevH1.ofSmooth (1 : C^∞⟮𝓡 d, sphere (0 : E) 1; ℝ⟯) := by
      rw [← map_smul]; exact congrArg SobolevH1.ofSmooth (ContMDiffMap.ext fun _ ↦ (mul_one _).symm)
    rw [hc, map_smul, SobolevH1.dirichletForm_ofSmooth_one, smul_zero]
  refine ⟨r, hdec, (sphericalHarmonicProj_zero_eq_zero_iff d _).mp hp_rem0,
    (sphericalHarmonicProj_one_eq_zero_iff d _).mp hp_rem1, ?_, ?_⟩
  · conv_lhs => rw [hdec]
    rw [dirichletForm_add_add_of_ortho hDu₀ hDuT1, hDu₁]
  · conv_lhs => rw [hdec]
    rw [map_add, map_add, norm_sq_add_add_of_ortho hT0 hT1 h01, hn0, hn1]

private lemma proj_add_add_of_mem {d : ℕ} [Fact (Module.finrank ℝ E = d + 1)]
    {u₀ u₁ u₂ : SobolevH1 (𝓡 d) (sphere (0 : E) 1)}
    (hf₀ : toLpProb u₀ ∈ sphericalHarmonicLpSubmoduleOn d 0 E)
    (hf₁ : toLpProb u₁ ∈ sphericalHarmonicLpSubmoduleOn d 1 E)
    (hf₂ : toLpProb u₂ ∈ sphericalHarmonicLpSubmoduleOn d 2 E) :
    sphericalHarmonicProj d 0 (toLpProb (u₀ + u₁ + u₂)) = toLpProb u₀ ∧
      sphericalHarmonicProj d 1 (toLpProb (u₀ + u₁ + u₂)) = toLpProb u₁ ∧
      sphericalHarmonicProj d 2 (toLpProb (u₀ + u₁ + u₂)) = toLpProb u₂ := by
  have hne : ∀ {j k : ℕ}, j ≠ k → ∀ {f : Lp ℝ 2 (uniformSphereMeasure E)},
      f ∈ sphericalHarmonicLpSubmoduleOn d k E → sphericalHarmonicProj d j f = 0 :=
    fun hjk _ hf ↦
      (congrArg (sphericalHarmonicProj d _) (sphericalHarmonicProj_of_mem hf).symm).trans
        (sphericalHarmonicProj_comp_eq_zero_of_ne hjk _)
  have hfu : toLpProb (u₀ + u₁ + u₂) = toLpProb u₀ + toLpProb u₁ + toLpProb u₂ := by simp
  simp only [hfu, map_add, sphericalHarmonicProj_of_mem hf₀, sphericalHarmonicProj_of_mem hf₁,
    sphericalHarmonicProj_of_mem hf₂, hne (j := 1) (by decide) hf₀, hne (j := 2) (by decide) hf₀,
    hne (j := 0) (by decide) hf₁, hne (j := 2) (by decide) hf₁, hne (j := 0) (by decide) hf₂,
    hne (j := 1) (by decide) hf₂, add_zero, zero_add, and_self]

private lemma nonvacuity_of_proj_ne_zero {d : ℕ} [Fact (Module.finrank ℝ E = d + 1)]
    (hd : 0 < d) (u : SobolevH1 (𝓡 d) (sphere (0 : E) 1))
    (hp0 : sphericalHarmonicProj d 0 (toLpProb u) ≠ 0)
    (hp1 : sphericalHarmonicProj d 1 (toLpProb u) ≠ 0)
    (hp2 : sphericalHarmonicProj d 2 (toLpProb u) ≠ 0) :
    let c₀ : ℝ := ∫ x, toLpProb u x ∂uniformSphereMeasure E
    let m : E := ∫ x : sphere (0 : E) 1, toLpProb u x • (x : E) ∂uniformSphereMeasure E
    c₀ ≠ 0 ∧ m ≠ 0 ∧ ∃ uTilde : SobolevH1 (𝓡 d) (sphere (0 : E) 1), toLpProb uTilde ≠ 0 ∧
      u = uTilde + SobolevH1.ofSmooth (ContMDiffMap.const c₀) +
          SobolevH1.ofSmooth ⟨fun x : sphere (0 : E) 1 ↦ ((d : ℝ) + 1) * ⟪m, (x : E)⟫_ℝ,
            contMDiff_const.mul ((innerSL ℝ m).contDiff.contMDiff.comp contMDiff_coe_sphere)⟩ ∧
      SobolevH1.dirichletForm u u = SobolevH1.dirichletForm uTilde uTilde +
        (d : ℝ) * ((d : ℝ) + 1) * ‖m‖ ^ 2 * roundSphereVolume d ∧
      ‖toLpProb u‖ ^ 2 = ‖toLpProb uTilde‖ ^ 2 + c₀ ^ 2 + ((d : ℝ) + 1) * ‖m‖ ^ 2 := by
  obtain ⟨uTilde, hdecomp, _, _, hD, hN⟩ := exists_ortho_decomp_degree_one hd u
  refine ⟨?_, ?_, uTilde, ?_, hdecomp, hD, hN⟩
  · intro hc; have hsq := norm_sphericalHarmonicProj_zero_sq d (toLpProb u)
    rw [hc, zero_pow two_ne_zero, sq_eq_zero_iff, norm_eq_zero] at hsq; exact hp0 hsq
  · intro hm; have hsq := norm_sphericalHarmonicProj_one_sq d (toLpProb u)
    rw [hm, norm_zero, zero_pow two_ne_zero, mul_zero, sq_eq_zero_iff, norm_eq_zero] at hsq
    exact hp1 hsq
  · intro huT; have hsum := sum_le_hasSum (Finset.range 3) (fun k _ ↦ sq_nonneg _)
      (hasSum_norm_sphericalHarmonicProj_sq d (toLpProb u))
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add,
      norm_sphericalHarmonicProj_zero_sq, norm_sphericalHarmonicProj_one_sq] at hsum
    rw [huT, norm_zero, zero_pow two_ne_zero, zero_add] at hN
    exact hp2 (norm_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm (by linarith) (sq_nonneg _))))

end ProjAPI

/-! ### Non-vacuity sanity check on `S²` -/

private lemma sphereTwo_harmonic_mem {k : ℕ} {p : MvPolynomial (Fin 3) ℝ}
    (hp : p ∈ MvPolynomial.harmonicSubmodule (Fin 3) ℝ k) :
    toLpProb (SobolevH1.ofSmooth (harmonicSmooth 2 p)) ∈
      sphericalHarmonicLpSubmoduleOn 2 k (EuclideanSpace ℝ (Fin 3)) := by
  rw [sphericalHarmonicLpSubmoduleOn_euclideanSpace, toLpProb_ofSmooth]
  exact MvPolynomial.mem_sphericalHarmonicLpSubmodule_iff.mpr
    ⟨MvPolynomial.sphereEval p, MvPolynomial.sphereEval_mem_sphericalHarmonicSubmodule hp,
      congrArg (ContinuousMap.toLp 2 _ ℝ)
        (ContinuousMap.ext fun x ↦ (harmonicSmooth_apply 2 p x).symm)⟩

private lemma sphereTwo_harmonic_ne_zero {k : ℕ} {p : MvPolynomial (Fin 3) ℝ}
    (hp : p ∈ MvPolynomial.harmonicSubmodule (Fin 3) ℝ k)
    (hev : MvPolynomial.eval (EuclideanSpace.single (0 : Fin 3) (1 : ℝ)) p ≠ 0) :
    toLpProb (SobolevH1.ofSmooth (harmonicSmooth 2 p)) ≠ 0 := fun h0 ↦ by
  have hmemS := MvPolynomial.sphereEval_mem_sphericalHarmonicSubmodule hp
  have hlp0 : (MvPolynomial.sphericalHarmonicEquivLp k ⟨MvPolynomial.sphereEval p, hmemS⟩ :
      Lp ℝ 2 (uniformSphereMeasure (EuclideanSpace ℝ (Fin 3)))) = 0 := by
    rw [MvPolynomial.coe_sphericalHarmonicEquivLp_apply, ← h0, toLpProb_ofSmooth]
    exact congrArg (ContinuousMap.toLp 2 _ ℝ)
      (ContinuousMap.ext fun x ↦ (harmonicSmooth_apply 2 p x).symm)
  have hse0 := (map_eq_zero_iff _ (MvPolynomial.sphericalHarmonicEquivLp k).injective).mp
    (Subtype.ext hlp0)
  have hval := congrArg (fun f ↦ f.val ⟨EuclideanSpace.single (0 : Fin 3) (1 : ℝ), by simp⟩) hse0
  rw [sphereEval_apply] at hval; exact hev hval

private lemma sphereTwo_deg2_harm :
    (MvPolynomial.X 0 ^ 2 - MvPolynomial.X 1 ^ 2 : MvPolynomial (Fin 3) ℝ) ∈
      MvPolynomial.harmonicSubmodule (Fin 3) ℝ 2 := by
  refine MvPolynomial.mem_harmonicSubmodule_iff.mpr ⟨((MvPolynomial.isHomogeneous_X ℝ 0).pow 2).sub
    ((MvPolynomial.isHomogeneous_X ℝ 1).pow 2), ?_⟩
  rw [map_sub, MvPolynomial.laplacian_apply, MvPolynomial.laplacian_apply,
    Fin.sum_univ_three, Fin.sum_univ_three]; simp [sq, pderiv_X]

example :
    (∫ x : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1,
        ⟪EuclideanSpace.single (0 : Fin 3) (1 : ℝ), (x : EuclideanSpace ℝ (Fin 3))⟫_ℝ ^ 4
        ∂uniformSphereMeasure (EuclideanSpace ℝ (Fin 3)) = 1 / 5) ∧
    (∃ u : SobolevH1 (𝓡 2) (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1),
      let c₀ : ℝ := ∫ x, toLpProb u x ∂uniformSphereMeasure (EuclideanSpace ℝ (Fin 3))
      let m : EuclideanSpace ℝ (Fin 3) := ∫ x : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1,
        toLpProb u x • (x : EuclideanSpace ℝ (Fin 3))
          ∂uniformSphereMeasure (EuclideanSpace ℝ (Fin 3))
      c₀ ≠ 0 ∧ m ≠ 0 ∧
      ∃ uTilde : SobolevH1 (𝓡 2) (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1), toLpProb uTilde ≠ 0 ∧
        u = uTilde + SobolevH1.ofSmooth (ContMDiffMap.const c₀) + SobolevH1.ofSmooth
          ⟨fun x : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 ↦
              ((2 : ℕ) + 1 : ℝ) * ⟪m, (x : EuclideanSpace ℝ (Fin 3))⟫_ℝ,
            contMDiff_const.mul ((innerSL ℝ m).contDiff.contMDiff.comp contMDiff_coe_sphere)⟩ ∧
        SobolevH1.dirichletForm u u = SobolevH1.dirichletForm uTilde uTilde +
          (2 : ℕ) * ((2 : ℕ) + 1 : ℝ) * ‖m‖ ^ 2 * roundSphereVolume 2 ∧
        ‖toLpProb u‖ ^ 2 = ‖toLpProb uTilde‖ ^ 2 + c₀ ^ 2 + ((2 : ℕ) + 1 : ℝ) * ‖m‖ ^ 2) := by
  refine ⟨by rw [integral_inner_pow_four_uniformSphereMeasure (d := 2)]; simp; norm_num, ?_⟩
  have hp₀ : (1 : MvPolynomial (Fin 3) ℝ) ∈ MvPolynomial.harmonicSubmodule (Fin 3) ℝ 0 :=
    MvPolynomial.mem_harmonicSubmodule_iff.mpr ⟨MvPolynomial.isHomogeneous_one (Fin 3) ℝ,
      (MvPolynomial.isHomogeneous_one (Fin 3) ℝ).laplacian_eq_zero_of_le_one (by decide)⟩
  have hp₁ : (MvPolynomial.X 0 : MvPolynomial (Fin 3) ℝ) ∈
      MvPolynomial.harmonicSubmodule (Fin 3) ℝ 1 :=
    MvPolynomial.mem_harmonicSubmodule_iff.mpr ⟨MvPolynomial.isHomogeneous_X ℝ 0,
      (MvPolynomial.isHomogeneous_X ℝ 0).laplacian_eq_zero_of_le_one le_rfl⟩
  obtain ⟨hp0u, hp1u, hp2u⟩ := proj_add_add_of_mem
    (sphereTwo_harmonic_mem hp₀) (sphereTwo_harmonic_mem hp₁)
    (sphereTwo_harmonic_mem sphereTwo_deg2_harm)
  let u := SobolevH1.ofSmooth (harmonicSmooth 2 (1 : MvPolynomial (Fin 3) ℝ)) +
    SobolevH1.ofSmooth (harmonicSmooth 2 (MvPolynomial.X 0)) +
    SobolevH1.ofSmooth (harmonicSmooth 2 (MvPolynomial.X 0 ^ 2 - MvPolynomial.X 1 ^ 2))
  refine ⟨u, nonvacuity_of_proj_ne_zero zero_lt_two u ?_ ?_ ?_⟩
  · rw [hp0u]; exact sphereTwo_harmonic_ne_zero hp₀ (by simp)
  · rw [hp1u]; exact sphereTwo_harmonic_ne_zero hp₁ (by simp)
  · rw [hp2u]; exact sphereTwo_harmonic_ne_zero sphereTwo_deg2_harm (by simp)

end SpectralDecomposition

end PaperLib.Analysis.Sobolev.SharpSobolev
