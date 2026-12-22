/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Def
public import Mathlib.Probability.Independence.Basic
public import TauCeti.Probability.Distributions.Chi.Moments
public import TauCeti.Probability.Distributions.Uniform.Sphere.Moments

import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.Probability.Distributions.Gaussian.Fernique
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Independence
import TauCeti.Analysis.SpecialFunctions.Gamma.Real
public import TauCeti.Analysis.SpecialFunctions.Gamma.LogConvex

/-!
# Wendel Gamma Inequalities and Isotropic Spherical Gaussian Law

This module establishes Wendel's Gamma-ratio inequalities and defines and characterizes the
canonical isotropic spherical Gaussian law $\gamma_{S(E)} = \mathcal{N}(0, d^{-1} I_E)$ and
ambient uniform spherical law on a finite-dimensional real inner product space $E$.

## Main declarations

* `Real.Gamma_add_one_le_rpow_mul_Gamma_add`,
  `Real.rpow_div_le_Gamma_add_div_rpow_mul_Gamma`, `Real.Gamma_add_div_rpow_mul_Gamma_le_one`,
  `Real.rpow_le_Gamma_add_div_Gamma_add_one`, `Real.Gamma_add_div_Gamma_add_one_le_rpow`:
  Wendel's convexity bounds for shifted Gamma ratios on $(0, \infty) \times [0, 1]$.
* `ProbabilityTheory.isotropicSphereGaussian`, `ProbabilityTheory.uniformSphereAmbientMeasure`:
  the isotropic spherical Gaussian measure $\mathcal{N}(0, d^{-1} I_E)$ and ambient pushforward of
  `uniformSphereMeasure E` on $E$, with covariance characterization, polar factorization, exact
  real-power and polynomial radial moments, and linear-combination stability.

## References

* Jacek Jakimiuk, Colin Tang, Tomasz Tkocz, *Khinchin inequalities for uniforms on spheres with
  a deficit*, arXiv:2506.22040 (2025) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Filter MeasureTheory Metric Module ProbabilityTheory Set
open TauCeti.Probability
open scoped ENNReal NNReal RealInnerProductSpace Topology

/-! ### 1. Wendel's Gamma Ratio Inequalities -/

namespace Real

/-- **Wendel's lower Gamma inequality.** For $x > 0$ and $s \in [0, 1]$,
$\Gamma(x + 1) \le (x + s)^{1 - s} \Gamma(x + s)$. -/
theorem Gamma_add_one_le_rpow_mul_Gamma_add {x s : ℝ} (hx : 0 < x) (hs0 : 0 ≤ s) (hs1 : s ≤ 1) :
    Gamma (x + 1) ≤ (x + s) ^ (1 - s) * Gamma (x + s) := by
  have h := Gamma_add_le_rpow_mul_Gamma (show 0 < x + s by linarith)
    (sub_nonneg.mpr hs1) (by linarith)
  rwa [show x + s + (1 - s) = x + 1 by ring] at h

/-- **Wendel's normalized lower Gamma-ratio bound.** For $x > 0$ and $s \in [0, 1]$,
$(x / (x + s))^{1 - s} \le \Gamma(x + s) / (x^s \Gamma(x))$. -/
theorem rpow_div_le_Gamma_add_div_rpow_mul_Gamma {x s : ℝ} (hx : 0 < x) (hs0 : 0 ≤ s)
    (hs1 : s ≤ 1) :
    (x / (x + s)) ^ (1 - s) ≤ Gamma (x + s) / (x ^ s * Gamma x) := by
  have hxs : 0 < x + s := by linarith
  have hGx : 0 < Gamma x := Gamma_pos_of_pos hx
  have hden : 0 < x ^ s * Gamma x := mul_pos (rpow_pos_of_pos hx s) hGx
  rw [le_div_iff₀ hden, div_rpow hx.le hxs.le]
  have h := Gamma_add_one_le_rpow_mul_Gamma_add hx hs0 hs1
  rw [Gamma_add_one hx.ne'] at h
  have hmul : x ^ (1 - s) * x ^ s = x := by
    rw [← rpow_add hx, show 1 - s + s = 1 by ring, rpow_one]
  calc (x ^ (1 - s) / (x + s) ^ (1 - s)) * (x ^ s * Gamma x)
      = ((x ^ (1 - s) * x ^ s) * Gamma x) / (x + s) ^ (1 - s) := by ring
    _ = (x * Gamma x) / (x + s) ^ (1 - s) := by rw [hmul]
    _ ≤ Gamma (x + s) := (div_le_iff₀' (rpow_pos_of_pos hxs (1 - s))).mpr h

/-- **Wendel's normalized upper Gamma-ratio bound.** For $x > 0$ and $s \in [0, 1]$,
$\Gamma(x + s) / (x^s \Gamma(x)) \le 1$. -/
theorem Gamma_add_div_rpow_mul_Gamma_le_one {x s : ℝ} (hx : 0 < x) (hs0 : 0 ≤ s) (hs1 : s ≤ 1) :
    Gamma (x + s) / (x ^ s * Gamma x) ≤ 1 :=
  (div_le_one (mul_pos (rpow_pos_of_pos hx s) (Gamma_pos_of_pos hx))).mpr
    (Gamma_add_le_rpow_mul_Gamma hx hs0 hs1)

/-- **Wendel's lower Gamma-ratio bound.** For $x > 0$ and $s \in [0, 1]$,
$(x + s)^{s - 1} \le \Gamma(x + s) / \Gamma(x + 1)$. -/
theorem rpow_le_Gamma_add_div_Gamma_add_one {x s : ℝ} (hx : 0 < x) (hs0 : 0 ≤ s) (hs1 : s ≤ 1) :
    (x + s) ^ (s - 1) ≤ Gamma (x + s) / Gamma (x + 1) := by
  have hxs : 0 < x + s := by linarith
  have hG1 : 0 < Gamma (x + 1) := Gamma_pos_of_pos (by linarith)
  rw [le_div_iff₀ hG1]
  have h := Gamma_add_one_le_rpow_mul_Gamma_add hx hs0 hs1
  have hrp : (x + s) ^ (s - 1) * (x + s) ^ (1 - s) = 1 := by
    rw [← rpow_add hxs, show s - 1 + (1 - s) = 0 by ring, rpow_zero]
  calc (x + s) ^ (s - 1) * Gamma (x + 1)
      ≤ (x + s) ^ (s - 1) * ((x + s) ^ (1 - s) * Gamma (x + s)) :=
        mul_le_mul_of_nonneg_left h (rpow_nonneg hxs.le _)
    _ = ((x + s) ^ (s - 1) * (x + s) ^ (1 - s)) * Gamma (x + s) := by ring
    _ = Gamma (x + s) := by rw [hrp, one_mul]

/-- **Wendel's upper Gamma-ratio bound.** For $x > 0$ and $s \in [0, 1]$,
$\Gamma(x + s) / \Gamma(x + 1) \le x^{s - 1}$. -/
theorem Gamma_add_div_Gamma_add_one_le_rpow {x s : ℝ} (hx : 0 < x) (hs0 : 0 ≤ s) (hs1 : s ≤ 1) :
    Gamma (x + s) / Gamma (x + 1) ≤ x ^ (s - 1) := by
  have hG1 : 0 < Gamma (x + 1) := Gamma_pos_of_pos (by linarith)
  rw [div_le_iff₀ hG1, Gamma_add_one hx.ne']
  calc Gamma (x + s) ≤ x ^ s * Gamma x := Gamma_add_le_rpow_mul_Gamma hx hs0 hs1
    _ = x ^ (s - 1) * (x * Gamma x) := by
      rw [← mul_assoc, ← rpow_add_one hx.ne', show s - 1 + 1 = s by ring]

end Real

/-! ### 2. Isotropic Spherical Gaussian and Ambient Uniform Spherical Laws -/

namespace ProbabilityTheory

section IsotropicSphereGaussian

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E]

variable (E) in
/-- The **isotropic spherical Gaussian measure** $\gamma_{S(E)} = \mathcal{N}(0, d^{-1} I_E)$ on a
finite-dimensional real inner product space $E$ of dimension $d = \mathrm{finrank}_{\mathbb{R}} E$:
the pushforward of `stdGaussian E` under scalar multiplication by $d^{-1/2}$ (with $0^{-1/2} = 0$,
giving $\delta_0$ in dimension zero). -/
def isotropicSphereGaussian : Measure E :=
  (stdGaussian E).map (fun x ↦ ((finrank ℝ E : ℝ)⁻¹).sqrt • x)

variable (E) in
/-- Explicit pushforward formula for `isotropicSphereGaussian`. -/
theorem isotropicSphereGaussian_def :
    isotropicSphereGaussian E =
      (stdGaussian E).map (fun x ↦ ((finrank ℝ E : ℝ)⁻¹).sqrt • x) := by
  rw [isotropicSphereGaussian]

variable (E) in
/-- In a zero-dimensional space, `isotropicSphereGaussian E` is the Dirac mass at `0`. -/
@[simp, grind =]
theorem isotropicSphereGaussian_of_subsingleton [Subsingleton E] :
    isotropicSphereGaussian E = Measure.dirac 0 := by
  rw [isotropicSphereGaussian_def, finrank_zero_of_subsingleton]
  simp [Measure.map_const]

variable [BorelSpace E]

variable (E) in
/-- The **ambient uniform spherical measure** on $E$: the pushforward of `uniformSphereMeasure E`
along the subtype inclusion `sphere (0 : E) 1 → E`. -/
def uniformSphereAmbientMeasure : Measure E :=
  (uniformSphereMeasure E).map Subtype.val

variable (E) in
/-- Explicit pushforward formula for `uniformSphereAmbientMeasure`. -/
theorem uniformSphereAmbientMeasure_def :
    uniformSphereAmbientMeasure E = (uniformSphereMeasure E).map Subtype.val := by
  rw [uniformSphereAmbientMeasure]

variable (E) in
/-- In a zero-dimensional space, `uniformSphereAmbientMeasure E` is the zero measure. -/
@[simp, grind =]
theorem uniformSphereAmbientMeasure_of_subsingleton [Subsingleton E] :
    uniformSphereAmbientMeasure E = 0 := by
  have h0 : uniformSphereMeasure E = 0 := Subsingleton.elim _ _
  simp [uniformSphereAmbientMeasure_def]

instance isFiniteMeasure_uniformSphereAmbientMeasure :
    IsFiniteMeasure (uniformSphereAmbientMeasure E) := by
  rw [uniformSphereAmbientMeasure_def]
  exact Measure.isFiniteMeasure_map _ _

instance isProbabilityMeasure_uniformSphereAmbientMeasure [Nontrivial E] :
    IsProbabilityMeasure (uniformSphereAmbientMeasure E) := by
  rw [uniformSphereAmbientMeasure_def]
  exact (Measure.isProbabilityMeasure_map_iff measurable_subtypeVal.aemeasurable).mpr
    inferInstance

/-- Under `uniformSphereAmbientMeasure E`, vectors have unit norm almost everywhere. -/
theorem ae_norm_eq_one_uniformSphereAmbientMeasure :
    ∀ᵐ x ∂uniformSphereAmbientMeasure E, ‖x‖ = 1 := by
  rw [uniformSphereAmbientMeasure_def,
    ae_map_iff measurable_subtypeVal.aemeasurable
      (measurableSet_eq_fun measurable_norm measurable_const)]
  exact Eventually.of_forall fun u ↦ norm_eq_of_mem_sphere u

/-- `uniformSphereAmbientMeasure E` has mean zero. -/
@[simp]
theorem integral_id_uniformSphereAmbientMeasure :
    ∫ x, x ∂uniformSphereAmbientMeasure E = 0 := by
  rw [uniformSphereAmbientMeasure_def,
    integral_map measurable_subtypeVal.aemeasurable (by fun_prop),
    integral_coe_uniformSphereMeasure]

/-- `uniformSphereAmbientMeasure E` has covariance $(1 / d) \langle \cdot, \cdot \rangle$. -/
@[simp]
theorem covarianceBilin_uniformSphereAmbientMeasure :
    covarianceBilin (uniformSphereAmbientMeasure E) =
      (1 / (finrank ℝ E : ℝ)) • innerSL ℝ := by
  rw [uniformSphereAmbientMeasure_def, covarianceBilin_map_coe_uniformSphereMeasure]

/-- `uniformSphereAmbientMeasure E` is invariant under linear isometric equivalences. -/
@[simp]
theorem map_linearIsometryEquiv_uniformSphereAmbientMeasure (U : E ≃ₗᵢ[ℝ] E) :
    (uniformSphereAmbientMeasure E).map U = uniformSphereAmbientMeasure E := by
  let g : sphere (0 : E) 1 → sphere (0 : E) 1 := Subtype.map U fun x hx ↦ by simpa using hx
  have hg : Measurable g := U.continuous.measurable.subtype_map _
  rw [uniformSphereAmbientMeasure_def,
    Measure.map_map U.continuous.measurable measurable_subtypeVal]
  calc (uniformSphereMeasure E).map (U ∘ Subtype.val)
      = ((uniformSphereMeasure E).map g).map Subtype.val := by
        rw [Measure.map_map measurable_subtypeVal hg]; rfl
    _ = uniformSphereAmbientMeasure E := by
        rw [U.map_uniformSphereMeasure, uniformSphereAmbientMeasure_def]

/-- `isotropicSphereGaussian E` is a Gaussian measure on `E`. -/
instance isGaussian_isotropicSphereGaussian : IsGaussian (isotropicSphereGaussian E) := by
  have hclm : (fun x : E ↦ ((finrank ℝ E : ℝ)⁻¹).sqrt • x) =
      ⇑(((finrank ℝ E : ℝ)⁻¹).sqrt • ContinuousLinearMap.id ℝ E) := rfl
  rw [isotropicSphereGaussian_def, hclm]
  infer_instance

/-- `isotropicSphereGaussian E` is a probability measure in every dimension (including $d = 0$). -/
instance isProbabilityMeasure_isotropicSphereGaussian :
    IsProbabilityMeasure (isotropicSphereGaussian E) :=
  inferInstance

/-- `isotropicSphereGaussian E` has mean zero. -/
@[simp]
theorem integral_id_isotropicSphereGaussian :
    ∫ x, x ∂isotropicSphereGaussian E = 0 := by
  let L : E →L[ℝ] E := ((finrank ℝ E : ℝ)⁻¹).sqrt • ContinuousLinearMap.id ℝ E
  have h1 : isotropicSphereGaussian E = (stdGaussian E).map L := isotropicSphereGaussian_def E
  rw [h1, integral_map (by fun_prop) (by fun_prop),
    L.integral_comp_id_comm IsGaussian.integrable_id, integral_id_stdGaussian, map_zero]

/-- **Orthogonal invariance of `isotropicSphereGaussian`.** Every linear isometric equivalence
preserves `isotropicSphereGaussian E`. -/
@[simp]
theorem map_linearIsometryEquiv_isotropicSphereGaussian (U : E ≃ₗᵢ[ℝ] E) :
    (isotropicSphereGaussian E).map U = isotropicSphereGaussian E := by
  rw [isotropicSphereGaussian_def,
    Measure.map_map U.continuous.measurable (measurable_const_smul _)]
  have hcomm : (U ∘ fun x : E ↦ ((finrank ℝ E : ℝ)⁻¹).sqrt • x) =
      (fun x : E ↦ ((finrank ℝ E : ℝ)⁻¹).sqrt • x) ∘ U := by
    funext x; simp [map_smul]
  rw [hcomm, ← Measure.map_map (measurable_const_smul _) U.continuous.measurable,
    stdGaussian_map U, ← isotropicSphereGaussian_def]

/-- **Radial chi law of `isotropicSphereGaussian`.** In positive dimension $d$, the norm under
`isotropicSphereGaussian E` has the scaled chi distribution $\chi_d(d^{-1/2})$. -/
@[simp]
theorem map_norm_isotropicSphereGaussian [Nontrivial E] :
    (isotropicSphereGaussian E).map (fun x ↦ ‖x‖) =
      chiMeasure (finrank ℝ E) ((finrank ℝ E : ℝ)⁻¹).sqrt := by
  have hd : 0 < (finrank ℝ E : ℝ) := Nat.cast_pos.mpr finrank_pos
  have hs : 0 < ((finrank ℝ E : ℝ)⁻¹).sqrt := Real.sqrt_pos.mpr (inv_pos.mpr hd)
  rw [isotropicSphereGaussian_def, Measure.map_map measurable_norm (measurable_const_smul _)]
  have hcomp : ((fun x : E ↦ ‖x‖) ∘ fun x : E ↦ ((finrank ℝ E : ℝ)⁻¹).sqrt • x) =
      fun x : E ↦ ((finrank ℝ E : ℝ)⁻¹).sqrt * ‖x‖ := by
    funext x
    rw [Function.comp_apply, norm_smul, Real.norm_of_nonneg hs.le]
  rw [hcomp, stdGaussian_map_const_mul_norm E hs]

/-- The second radial moment of `isotropicSphereGaussian E` in positive dimension equals `1`. -/
@[simp]
theorem integral_norm_sq_isotropicSphereGaussian [Nontrivial E] :
    ∫ x, ‖x‖ ^ 2 ∂isotropicSphereGaussian E = 1 := by
  have hd : 0 < (finrank ℝ E : ℝ) := Nat.cast_pos.mpr finrank_pos
  have hs : 0 < ((finrank ℝ E : ℝ)⁻¹).sqrt := Real.sqrt_pos.mpr (inv_pos.mpr hd)
  have hmap : ∫ x, ‖x‖ ^ 2 ∂isotropicSphereGaussian E =
      ∫ r, r ^ 2 ∂(isotropicSphereGaussian E).map (fun x ↦ ‖x‖) :=
    (integral_map measurable_norm.aemeasurable
      (continuous_id.pow 2).aestronglyMeasurable).symm
  rw [hmap, map_norm_isotropicSphereGaussian, integral_sq_chiMeasure hd.le hs,
    Real.sq_sqrt (inv_nonneg.mpr hd.le), inv_mul_cancel₀ hd.ne']

/-- `isotropicSphereGaussian E` has covariance bilinear form
$d^{-1} \langle \cdot, \cdot \rangle$. -/
@[simp]
theorem covarianceBilin_isotropicSphereGaussian :
    covarianceBilin (isotropicSphereGaussian E) = (finrank ℝ E : ℝ)⁻¹ • innerSL ℝ := by
  rcases subsingleton_or_nontrivial E with hE | hE
  · ext x y
    simp [Subsingleton.elim x 0]
  rw [TauCeti.covarianceBilin_eq_smul_innerSL map_linearIsometryEquiv_isotropicSphereGaussian,
    integral_norm_sq_isotropicSphereGaussian, one_div]

/-- **Gaussian characterization of `isotropicSphereGaussian`.** A measure $\mu$ on $E$ equals
`isotropicSphereGaussian E` if and only if $\mu$ is Gaussian with mean $0$ and covariance
$d^{-1} \langle \cdot, \cdot \rangle$. -/
theorem eq_isotropicSphereGaussian_iff {μ : Measure E} :
    μ = isotropicSphereGaussian E ↔
      IsGaussian μ ∧ (∫ x, x ∂μ = 0) ∧
        covarianceBilin μ = (finrank ℝ E : ℝ)⁻¹ • innerSL ℝ := by
  refine ⟨?_, ?_⟩
  · rintro rfl
    exact ⟨inferInstance, integral_id_isotropicSphereGaussian,
      covarianceBilin_isotropicSphereGaussian⟩
  · rintro ⟨hG, hm, hcov⟩
    exact IsGaussian.ext (μ := μ) (ν := isotropicSphereGaussian E)
      (by simpa using hm) (by rw [hcov, covarianceBilin_isotropicSphereGaussian])

/-- **Random-variable characterization of `isotropicSphereGaussian`.** An a.e.-measurable random
vector $Z : \Omega \to E$ has law `isotropicSphereGaussian E` under $P$ if and only if
$P.\mathrm{map}\,Z$ is Gaussian, $\mathbb{E}[Z] = 0$, and
$\mathrm{Cov}(P.\mathrm{map}\,Z) = d^{-1}\langle \cdot, \cdot \rangle$. -/
theorem hasLaw_isotropicSphereGaussian_iff {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {Z : Ω → E} (hZ : AEMeasurable Z P) :
    HasLaw Z (isotropicSphereGaussian E) P ↔
      IsGaussian (P.map Z) ∧ (∫ ω, Z ω ∂P = 0) ∧
        covarianceBilin (P.map Z) = (finrank ℝ E : ℝ)⁻¹ • innerSL ℝ := by
  have hmean : ∫ x, x ∂P.map Z = ∫ ω, Z ω ∂P := integral_map hZ (by fun_prop)
  rw [← hmean, ← eq_isotropicSphereGaussian_iff]
  exact ⟨fun h ↦ h.map_eq, fun h ↦ ⟨hZ, h⟩⟩

/-- In positive dimension, `isotropicSphereGaussian E` assigns zero mass to the origin. -/
@[simp]
theorem isotropicSphereGaussian_singleton_zero [Nontrivial E] :
    isotropicSphereGaussian E ({0} : Set E) = 0 := by
  have hd : 0 < (finrank ℝ E : ℝ) := Nat.cast_pos.mpr finrank_pos
  have hpre : (fun x : E ↦ ‖x‖) ⁻¹' ({0} : Set ℝ) = ({0} : Set E) := by
    ext x; simp
  rw [← hpre, ← Measure.map_apply measurable_norm (measurableSet_singleton 0),
    map_norm_isotropicSphereGaussian]
  have hae := ae_pos_chiMeasure (s := ((finrank ℝ E : ℝ)⁻¹).sqrt) hd
  rw [ae_iff] at hae
  refine measure_mono_null (fun r (hr : r ∈ ({0} : Set ℝ)) ↦ ?_) hae
  rw [mem_singleton_iff] at hr
  simp [hr]

/-- **Polar factorization of `isotropicSphereGaussian`.** In positive dimension $d$,
`isotropicSphereGaussian E` is the pushforward of
`chiMeasure d (d⁻¹).sqrt × uniformSphereMeasure E` under $(r, u) \mapsto r \cdot u$. -/
theorem map_smul_prod_chiMeasure_uniformSphereMeasure [Nontrivial E] :
    ((chiMeasure (finrank ℝ E) ((finrank ℝ E : ℝ)⁻¹).sqrt).prod (uniformSphereMeasure E)).map
      (fun p : ℝ × sphere (0 : E) 1 ↦ p.1 • (p.2 : E)) = isotropicSphereGaussian E := by
  have hd : 0 < (finrank ℝ E : ℝ) := Nat.cast_pos.mpr finrank_pos
  set s := ((finrank ℝ E : ℝ)⁻¹).sqrt
  have hs : 0 < s := Real.sqrt_pos.mpr (inv_pos.mpr hd)
  obtain ⟨v, hv⟩ := exists_norm_eq E zero_le_one
  let e : sphere (0 : E) 1 := ⟨v, mem_sphere_zero_iff_norm.mpr hv⟩
  have hchi : (chiMeasure (finrank ℝ E) 1).map (fun r ↦ s * r) = chiMeasure (finrank ℝ E) s := by
    simpa using chiMeasure_map_const_mul (k := finrank ℝ E) (s := 1) hs
  have hprod : ((uniformSphereMeasure E).prod (chiMeasure (finrank ℝ E) 1)).map
      (fun q : sphere (0 : E) 1 × ℝ ↦ (s * q.2, q.1)) =
        (chiMeasure (finrank ℝ E) s).prod (uniformSphereMeasure E) := by
    have h1 : (fun q : sphere (0 : E) 1 × ℝ ↦ (s * q.2, q.1)) =
        Prod.map (fun r ↦ s * r) id ∘ Prod.swap := rfl
    have : IsProbabilityMeasure (chiMeasure (finrank ℝ E) 1) :=
      isProbabilityMeasure_chiMeasure hd.le one_pos
    rw [h1, ← Measure.map_map (by fun_prop) measurable_swap, Measure.prod_swap,
      ← Measure.map_prod_map _ _ (by fun_prop) measurable_id, hchi, Measure.map_id]
  rw [← hprod, ← stdGaussian_map_sphereDirection_prod_norm e,
    Measure.map_map (by fun_prop) (by fun_prop),
    Measure.map_map (by fun_prop) ((TauCeti.measurable_sphereDirection e).prodMk measurable_norm),
    isotropicSphereGaussian_def]
  congr 1
  funext x
  simp only [Function.comp_apply]
  rcases eq_or_ne x 0 with rfl | hx
  · simp
  · rw [mul_smul, TauCeti.norm_smul_sphereDirection e x]

/-- **Integrability domain of radial powers under `isotropicSphereGaussian`.** In positive
dimension $d$, $x \mapsto \|x\|^q$ is integrable under `isotropicSphereGaussian E` iff $q > -d$. -/
@[simp]
theorem integrable_rpow_norm_isotropicSphereGaussian_iff [Nontrivial E] (q : ℝ) :
    Integrable (fun x : E ↦ ‖x‖ ^ q) (isotropicSphereGaussian E) ↔ -(finrank ℝ E : ℝ) < q := by
  have hd : 0 < (finrank ℝ E : ℝ) := Nat.cast_pos.mpr finrank_pos
  have hs : 0 < ((finrank ℝ E : ℝ)⁻¹).sqrt := Real.sqrt_pos.mpr (inv_pos.mpr hd)
  rw [← integrable_rpow_chiMeasure_iff hd hs q, ← map_norm_isotropicSphereGaussian,
    integrable_map_measure (f := fun x : E ↦ ‖x‖) (g := fun r : ℝ ↦ r ^ q)
      (measurable_id.pow_const q).aestronglyMeasurable measurable_norm.aemeasurable]
  rfl

/-- **Exact real-power radial moments of `isotropicSphereGaussian`.** For $d \ge 1$ and $q > -d$,
$\int_E \|x\|^q\,\mathrm{d}\gamma_{S(E)}(x) =
(2 / d)^{q / 2} \Gamma((d + q) / 2) / \Gamma(d / 2)$. -/
theorem integral_rpow_norm_isotropicSphereGaussian [Nontrivial E] {q : ℝ}
    (hq : -(finrank ℝ E : ℝ) < q) :
    ∫ x, ‖x‖ ^ q ∂isotropicSphereGaussian E =
      (2 / (finrank ℝ E : ℝ)) ^ (q / 2) *
        Real.Gamma (((finrank ℝ E : ℝ) + q) / 2) / Real.Gamma ((finrank ℝ E : ℝ) / 2) := by
  have hd : 0 < (finrank ℝ E : ℝ) := Nat.cast_pos.mpr finrank_pos
  set s := ((finrank ℝ E : ℝ)⁻¹).sqrt
  have hs : 0 < s := Real.sqrt_pos.mpr (inv_pos.mpr hd)
  have hmap : ∫ x, ‖x‖ ^ q ∂isotropicSphereGaussian E =
      ∫ r, r ^ q ∂(isotropicSphereGaussian E).map (fun x ↦ ‖x‖) :=
    (integral_map measurable_norm.aemeasurable
      (measurable_id.pow_const q).aestronglyMeasurable).symm
  rw [hmap, map_norm_isotropicSphereGaussian, integral_rpow_chiMeasure hd hs hq]
  have hsq : s ^ q * (2 : ℝ) ^ (q / 2) = (2 / (finrank ℝ E : ℝ)) ^ (q / 2) := by
    have hs_rpow : s ^ q = ((finrank ℝ E : ℝ)⁻¹) ^ (q / 2) := by
      rw [show s = ((finrank ℝ E : ℝ)⁻¹) ^ (1 / 2 : ℝ) from Real.sqrt_eq_rpow _,
        ← Real.rpow_mul (inv_nonneg.mpr hd.le), show (1 / 2 : ℝ) * q = q / 2 by ring]
    rw [hs_rpow, ← Real.mul_rpow (inv_nonneg.mpr hd.le) zero_le_two,
      show (finrank ℝ E : ℝ)⁻¹ * 2 = 2 / (finrank ℝ E : ℝ) by ring]
  rw [hsq]

private lemma integrable_pow_norm_isotropicSphereGaussian (n : ℕ) :
    Integrable (fun x : E ↦ ‖x‖ ^ n) (isotropicSphereGaussian E) := by
  rcases subsingleton_or_nontrivial E with hE | hE
  · rw [isotropicSphereGaussian_of_subsingleton]
    exact integrable_dirac (by simp)
  · simpa only [Real.rpow_natCast] using
      (integrable_rpow_norm_isotropicSphereGaussian_iff (E := E) (n : ℝ)).mpr
        (by
          have hd : 0 < (finrank ℝ E : ℝ) := Nat.cast_pos.mpr finrank_pos
          linarith [Nat.cast_nonneg (α := ℝ) n])

/-- The fourth radial moment of `isotropicSphereGaussian E` in positive dimension is
$(d + 2) / d$. -/
theorem integral_norm_pow_four_isotropicSphereGaussian [Nontrivial E] :
    ∫ x, ‖x‖ ^ 4 ∂isotropicSphereGaussian E =
      ((finrank ℝ E : ℝ) + 2) / (finrank ℝ E : ℝ) := by
  have hd : 0 < (finrank ℝ E : ℝ) := Nat.cast_pos.mpr finrank_pos
  have h := integral_rpow_norm_isotropicSphereGaussian (E := E) (q := (4 : ℝ)) (by linarith)
  simp_rw [show (4 : ℝ) = ((4 : ℕ) : ℝ) from by norm_num, Real.rpow_natCast] at h
  rw [h]
  set d : ℝ := (finrank ℝ E : ℝ)
  have hexp : ((4 : ℕ) : ℝ) / 2 = ((2 : ℕ) : ℝ) := by norm_num
  have hG : Real.Gamma ((d + ((4 : ℕ) : ℝ)) / 2) =
      (d / 2 + 1) * (d / 2) * Real.Gamma (d / 2) := by
    rw [show (d + ((4 : ℕ) : ℝ)) / 2 = d / 2 + 1 + 1 by push_cast; ring,
      Real.Gamma_add_one (by positivity), Real.Gamma_add_one (by positivity)]
    ring
  have hGd : Real.Gamma (d / 2) ≠ 0 := (Real.Gamma_pos_of_pos (half_pos hd)).ne'
  rw [hexp, Real.rpow_natCast, hG]
  field_simp

private lemma integral_norm_pow_six_isotropicSphereGaussian [Nontrivial E] :
    ∫ x, ‖x‖ ^ 6 ∂isotropicSphereGaussian E =
      ((finrank ℝ E : ℝ) + 2) * ((finrank ℝ E : ℝ) + 4) / (finrank ℝ E : ℝ) ^ 2 := by
  have hd : 0 < (finrank ℝ E : ℝ) := Nat.cast_pos.mpr finrank_pos
  have h := integral_rpow_norm_isotropicSphereGaussian (E := E) (q := (6 : ℝ)) (by linarith)
  simp_rw [show (6 : ℝ) = ((6 : ℕ) : ℝ) from by norm_num, Real.rpow_natCast] at h
  rw [h]
  set d : ℝ := (finrank ℝ E : ℝ)
  have hexp : ((6 : ℕ) : ℝ) / 2 = ((3 : ℕ) : ℝ) := by norm_num
  have hG : Real.Gamma ((d + ((6 : ℕ) : ℝ)) / 2) =
      (d / 2 + 2) * (d / 2 + 1) * (d / 2) * Real.Gamma (d / 2) := by
    rw [show (d + ((6 : ℕ) : ℝ)) / 2 = d / 2 + 1 + 1 + 1 by push_cast; ring,
      Real.Gamma_add_one (by positivity), Real.Gamma_add_one (by positivity),
      Real.Gamma_add_one (by positivity)]
    ring
  have hGd : Real.Gamma (d / 2) ≠ 0 := (Real.Gamma_pos_of_pos (half_pos hd)).ne'
  rw [hexp, Real.rpow_natCast, hG]
  field_simp
  ring

/-- The centered fourth-order radial variance $\int (\|x\|^2 - 1)^2\,\mathrm{d}\gamma_{S(E)}(x)$
equals $2 / d$. -/
theorem integral_sq_norm_sq_sub_one_isotropicSphereGaussian [Nontrivial E] :
    ∫ x, (‖x‖ ^ 2 - 1) ^ 2 ∂isotropicSphereGaussian E = 2 / (finrank ℝ E : ℝ) := by
  have hd : (finrank ℝ E : ℝ) ≠ 0 := (Nat.cast_pos.mpr finrank_pos).ne'
  have h2 := integrable_pow_norm_isotropicSphereGaussian (E := E) 2
  have h4 := integrable_pow_norm_isotropicSphereGaussian (E := E) 4
  have hpoly : (fun x : E ↦ (‖x‖ ^ 2 - 1) ^ 2) =
      fun x ↦ (‖x‖ ^ 4 - 2 * ‖x‖ ^ 2) + 1 := by ext x; ring
  rw [hpoly, integral_add (μ := isotropicSphereGaussian E)
      (f := fun x ↦ ‖x‖ ^ 4 - 2 * ‖x‖ ^ 2) (g := fun _ ↦ (1 : ℝ))
      (h4.sub (h2.const_mul 2)) (integrable_const 1),
    integral_sub h4 (h2.const_mul 2), integral_const_mul, integral_const, probReal_univ,
    smul_eq_mul, mul_one, integral_norm_pow_four_isotropicSphereGaussian (E := E),
    integral_norm_sq_isotropicSphereGaussian (E := E)]
  field_simp
  ring

/-- The weighted radial moment $\int \|x\|^2 (\|x\|^2 - 1)^2\,\mathrm{d}\gamma_{S(E)}(x)$ equals
$2(d + 4) / d^2$. -/
theorem integral_norm_sq_mul_sq_norm_sq_sub_one_isotropicSphereGaussian [Nontrivial E] :
    ∫ x, ‖x‖ ^ 2 * (‖x‖ ^ 2 - 1) ^ 2 ∂isotropicSphereGaussian E =
      2 * ((finrank ℝ E : ℝ) + 4) / (finrank ℝ E : ℝ) ^ 2 := by
  have hd : (finrank ℝ E : ℝ) ≠ 0 := (Nat.cast_pos.mpr finrank_pos).ne'
  have h2 := integrable_pow_norm_isotropicSphereGaussian (E := E) 2
  have h4 := integrable_pow_norm_isotropicSphereGaussian (E := E) 4
  have h6 := integrable_pow_norm_isotropicSphereGaussian (E := E) 6
  have hpoly : (fun x : E ↦ ‖x‖ ^ 2 * (‖x‖ ^ 2 - 1) ^ 2) =
      fun x ↦ (‖x‖ ^ 6 - 2 * ‖x‖ ^ 4) + ‖x‖ ^ 2 := by ext x; ring
  rw [hpoly, integral_add (μ := isotropicSphereGaussian E)
      (f := fun x ↦ ‖x‖ ^ 6 - 2 * ‖x‖ ^ 4) (g := fun x ↦ ‖x‖ ^ 2)
      (h6.sub (h4.const_mul 2)) h2,
    integral_sub h6 (h4.const_mul 2),
    integral_const_mul, integral_norm_pow_six_isotropicSphereGaussian (E := E),
    integral_norm_pow_four_isotropicSphereGaussian (E := E),
    integral_norm_sq_isotropicSphereGaussian (E := E)]
  field_simp
  ring

private lemma charFun_isotropicSphereGaussian (t : E) :
    charFun (isotropicSphereGaussian E) t =
      Complex.exp (-((finrank ℝ E : ℝ)⁻¹ * ‖t‖ ^ 2) / 2) := by
  have h0 : (isotropicSphereGaussian E)[id] = 0 := by
    simp
  rw [IsGaussian.charFun_eq', h0, inner_zero_right,
    Complex.ofReal_zero, zero_mul, zero_sub, covarianceBilin_isotropicSphereGaussian]
  simp [innerSL_apply_apply (𝕜 := ℝ), neg_div]

/-- **Linear-combination stability of `isotropicSphereGaussian`.** If $(Z_i)_{i \in \iota}$ are
independent random vectors with law `isotropicSphereGaussian E` under $P$, then for any scalars
$a : \iota \to \mathbb{R}$, $\sum_i a_i Z_i$ has the law of $\sqrt{\sum_i a_i^2}\,Z$ with
$Z \sim \gamma_{S(E)}$. -/
theorem hasLaw_sum_smul_isotropicSphereGaussian {ι Ω : Type*} [Fintype ι] [MeasurableSpace Ω]
    {P : Measure Ω} {Z : ι → Ω → E} (hind : iIndepFun Z P)
    (hZ : ∀ i, HasLaw (Z i) (isotropicSphereGaussian E) P) (a : ι → ℝ) :
    HasLaw (fun ω ↦ ∑ i, a i • Z i ω)
      ((isotropicSphereGaussian E).map (fun x ↦ Real.sqrt (∑ i, a i ^ 2) • x)) P := by
  have : IsProbabilityMeasure P := hind.isProbabilityMeasure
  have hpi := hind.hasLaw_pi hZ
  let S : (ι → E) → E := fun z ↦ ∑ i, a i • z i
  have hS : Measurable S :=
    Finset.measurable_sum _ fun i _ ↦ (measurable_pi_apply i).const_smul (a i)
  suffices hmap : (Measure.pi fun _ : ι ↦ isotropicSphereGaussian E).map S =
      (isotropicSphereGaussian E).map (fun x ↦ Real.sqrt (∑ i, a i ^ 2) • x) by
    exact (HasLaw.mk hS.aemeasurable hmap).fun_comp hpi
  apply Measure.ext_of_charFun
  ext t
  set σ := Real.sqrt (∑ i, a i ^ 2)
  have hσ0 : 0 ≤ σ := Real.sqrt_nonneg _
  have hσ2 : σ ^ 2 = ∑ i, a i ^ 2 :=
    Real.sq_sqrt (Finset.sum_nonneg fun i _ ↦ sq_nonneg (a i))
  rw [charFun_apply, integral_map hS.aemeasurable (by fun_prop)]
  have hprod_pt : ∀ z : ι → E,
      Complex.exp (↑⟪S z, t⟫ * Complex.I) =
        ∏ i : ι, Complex.exp (↑⟪z i, a i • t⟫ * Complex.I) := fun z ↦ by
    simp only [S, sum_inner, real_inner_smul_left, real_inner_smul_right,
      Complex.ofReal_sum, Finset.sum_mul, Complex.exp_sum]
  simp_rw [hprod_pt,
    integral_fintype_prod_eq_prod (f := fun i x ↦ Complex.exp (↑⟪x, a i • t⟫ * Complex.I)),
    ← charFun_apply, charFun_isotropicSphereGaussian]
  rw [← Complex.exp_sum, charFun_apply,
    integral_map (measurable_const_smul σ).aemeasurable (by fun_prop)]
  have hrhs : (∫ x : E, Complex.exp (↑⟪σ • x, t⟫ * Complex.I) ∂isotropicSphereGaussian E) =
      charFun (isotropicSphereGaussian E) (σ • t) := by
    rw [charFun_apply]
    refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
    dsimp only
    rw [real_inner_smul_left, real_inner_smul_right]
  rw [hrhs, charFun_isotropicSphereGaussian]
  congr 1
  have hnorm_a : ∀ i : ι, ‖a i • t‖ ^ 2 = a i ^ 2 * ‖t‖ ^ 2 := fun i ↦ by
    rw [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
  have hnorm_σ : ‖σ • t‖ ^ 2 = (∑ i, a i ^ 2) * ‖t‖ ^ 2 := by
    rw [norm_smul, Real.norm_of_nonneg hσ0, mul_pow, hσ2]
  have hsum_eq : (∑ i : ι, -(↑(finrank ℝ E : ℝ)⁻¹ * (↑‖a i • t‖ : ℂ) ^ 2) / 2) =
      -(↑(finrank ℝ E : ℝ)⁻¹ * (↑‖σ • t‖ : ℂ) ^ 2) / 2 := by
    simp_rw [← Complex.ofReal_pow, hnorm_a, hnorm_σ]
    rw [← Finset.sum_div, Finset.sum_neg_distrib]
    congr 2
    push_cast
    rw [← Finset.mul_sum, ← Finset.sum_mul]
  exact hsum_eq

/-- **Radial moments of linear combinations of independent `isotropicSphereGaussian` vectors.**
For every $p \in \mathbb{R}$,
$\mathbb{E}\|\sum_i a_i Z_i\|^p =
(\sum_i a_i^2)^{p/2} \int_E \|x\|^p\,\mathrm{d}\gamma_{S(E)}(x)$. -/
theorem integral_rpow_norm_sum_smul_isotropicSphereGaussian {ι Ω : Type*} [Fintype ι]
    [MeasurableSpace Ω] {P : Measure Ω} {Z : ι → Ω → E} (hind : iIndepFun Z P)
    (hZ : ∀ i, HasLaw (Z i) (isotropicSphereGaussian E) P) (a : ι → ℝ) (p : ℝ) :
    ∫ ω, ‖∑ i, a i • Z i ω‖ ^ p ∂P =
      (∑ i, a i ^ 2) ^ (p / 2) * ∫ x, ‖x‖ ^ p ∂isotropicSphereGaussian E := by
  have hlaw := hasLaw_sum_smul_isotropicSphereGaussian hind hZ a
  set σ := Real.sqrt (∑ i, a i ^ 2)
  have hσ : 0 ≤ σ := Real.sqrt_nonneg _
  have h1 := hlaw.integral_comp (f := fun y : E ↦ ‖y‖ ^ p)
    (continuous_norm.measurable.pow_const p).aestronglyMeasurable
  simp only [Function.comp_def] at h1
  rw [h1, integral_map (measurable_const_smul σ).aemeasurable
    (continuous_norm.measurable.pow_const p).aestronglyMeasurable]
  have hpt : ∀ x : E, ‖σ • x‖ ^ p = σ ^ p * ‖x‖ ^ p := fun x ↦ by
    rw [norm_smul, Real.norm_of_nonneg hσ, Real.mul_rpow hσ (norm_nonneg x)]
  simp_rw [hpt, integral_const_mul]
  congr 1
  have hsum : 0 ≤ ∑ i, a i ^ 2 := Finset.sum_nonneg fun i _ ↦ sq_nonneg (a i)
  rw [show σ = (∑ i, a i ^ 2) ^ (1 / 2 : ℝ) from Real.sqrt_eq_rpow _,
    ← Real.rpow_mul hsum, show (1 / 2 : ℝ) * p = p / 2 by ring]

end IsotropicSphereGaussian

end ProbabilityTheory
