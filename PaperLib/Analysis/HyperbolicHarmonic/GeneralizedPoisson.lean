module

public import PaperLib.Geometry.Sphere.BallVolumeRatio
public import TauCeti.Analysis.PDE.PoissonIntegral.Ball

import PaperLib.Geometry.Sphere.VoronoiComparison
import TauCeti.MeasureTheory.Measure.Lebesgue.VolumeOfBalls

/-!
# Generalized Poisson Kernels, Origin Gradients, and Spherical-Cap Extremals

In a real inner product space `E`, the generalized `(α, β)`-Poisson kernel
`InnerProductSpace.genPoissonKernel α β x y = (1 - ‖x‖ ^ 2) ^ α / ‖x - y‖ ^ (2 * β)` unifies the
classical Euclidean harmonic Poisson kernel `(α, β) = (1, dim E / 2)` and the hyperbolic-harmonic
Poisson-Szegő kernel `(α, β) = (dim E - 1, dim E - 1)` on the unit ball `Metric.ball (0 : E) 1`.

Integrating boundary data `f : Metric.sphere (0 : E) 1 → ℝ` against
`TauCeti.Probability.uniformSphereMeasure E` defines the generalized `(α, β)`-Poisson integral
`InnerProductSpace.genPoissonIntegral α β f`. Differentiating under the integral sign at the origin
yields the exact first-moment gradient formula
`gradient (genPoissonIntegral α β f) 0 = (2 * β) • ∫ y, f y • (y : E) ∂uniformSphereMeasure E`.

Comparing arbitrary `[-1, 1]`-valued boundary data of prescribed mean `a = h 0` against the
spherical-cap bang-bang profile `InnerProductSpace.sphericalCapExtremalData v γ` at colatitude
angle `γ = Metric.sphericalCapAngle (Module.finrank ℝ E) a` establishes the sharp Burgeth and
Khalfallah–Mateljević–Mhamdi origin gradient inequality
`‖gradient h 0‖ ≤ InnerProductSpace.genPoissonOriginGradBound (Module.finrank ℝ E) γ β`, together
with attainment by `InnerProductSpace.genPoissonCapExtremal α β v γ` and the small-cap ratio
factorization via `InnerProductSpace.sphericalCapOriginRatio`.

## Main declarations

* `InnerProductSpace.genPoissonKernel`, `InnerProductSpace.genPoissonIntegral`: the generalized
  `(α, β)`-Poisson kernel and integral against `TauCeti.Probability.uniformSphereMeasure E`, with
  isometry invariance and the Euclidean harmonic bridge
  `InnerProductSpace.genPoissonIntegral_one_half_dim_eq_ballPoissonIntegral`.
* `InnerProductSpace.hasFDerivAt_genPoissonIntegral_zero`,
  `InnerProductSpace.hasGradientAt_genPoissonIntegral_zero`,
  `InnerProductSpace.gradient_genPoissonIntegral_zero`,
  `InnerProductSpace.inner_gradient_genPoissonIntegral_zero`: exact Fréchet derivative, gradient,
  and directional derivative of `genPoissonIntegral α β f` at the origin.
* `InnerProductSpace.sphericalCapExtremalData`, `InnerProductSpace.genPoissonCapExtremal`,
  `InnerProductSpace.genPoissonOriginGradBound`: spherical-cap `±1` boundary data, its generalized
  Poisson extension, and the sharp origin gradient bound `D_n(γ, β)`, with
  `InnerProductSpace.genPoissonCapExtremal_zero`,
  `InnerProductSpace.integral_inner_openSphericalCap_uniformSphereMeasure`,
  `InnerProductSpace.gradient_genPoissonCapExtremal_zero`,
  `InnerProductSpace.norm_gradient_genPoissonCapExtremal_zero`, and
  `InnerProductSpace.genPoissonCapExtremal_mem_Ioo_of_integral_eq_one`.
* `InnerProductSpace.norm_gradient_genPoissonIntegral_zero_le_of_ae`,
  `InnerProductSpace.norm_gradient_genPoissonIntegral_zero_le`,
  `InnerProductSpace.isGreatest_norm_gradient_genPoissonIntegral_zero`,
  `InnerProductSpace.csSup_norm_gradient_genPoissonIntegral_zero`: sharp origin gradient bound and
  supremum attainment over measurable `[-1, 1]`-valued boundary data with prescribed origin value.
* `InnerProductSpace.sphericalCapOriginRatio`,
  `InnerProductSpace.genPoissonOriginGradBound_eq_mul_sphericalCapOriginRatio`,
  `InnerProductSpace.tendsto_sphericalCapOriginRatio_nhdsGT_zero`: normalized small-cap origin
  ratio `C_n(γ)` factoring `D_n(γ, β) = β * C_n(γ) * (1 - a ^ 2)` and converging to `1` as
  `γ → 0⁺`.

## References

* Adel Khalfallah, Bojana Purtić, Miodrag Mateljević, *Schwarz-Pick Lemma for Harmonic and
  Hyperbolic Harmonic Functions*, arXiv:2111.02618 (2021) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

namespace InnerProductSpace

open Filter MeasureTheory Metric ProbabilityTheory Real Set
open scoped ENNReal RealInnerProductSpace Topology

/-! ### Generalized `(α, β)`-Poisson Kernel -/

section Kernel

variable {E : Type*} [NormedAddCommGroup E]

/-- The generalized `(α, β)`-Poisson kernel `(1 - ‖x‖ ^ 2) ^ α / ‖x - y‖ ^ (2 * β)` on a normed
additive group `E`. -/
def genPoissonKernel (α β : ℝ) (x y : E) : ℝ :=
  (1 - ‖x‖ ^ 2) ^ α / ‖x - y‖ ^ (2 * β)

/-- Definitional unfolding of `InnerProductSpace.genPoissonKernel`. -/
theorem genPoissonKernel_def (α β : ℝ) (x y : E) :
    genPoissonKernel α β x y = (1 - ‖x‖ ^ 2) ^ α / ‖x - y‖ ^ (2 * β) := by
  rfl

/-- At `x = 0` and any unit vector `y` (`‖y‖ = 1`), the generalized `(α, β)`-Poisson kernel
evaluates to `1`. -/
@[simp, grind =]
theorem genPoissonKernel_zero_left (α β : ℝ) {y : E} (hy : ‖y‖ = 1) :
    genPoissonKernel α β 0 y = 1 := by
  rw [genPoissonKernel_def, norm_zero, zero_sub, norm_neg, hy]
  simp

/-- On `x ∈ Metric.ball (0 : E) 1` and `y ∈ Metric.sphere (0 : E) 1`, the generalized
`(α, β)`-Poisson kernel is strictly positive. -/
theorem genPoissonKernel_pos (α β : ℝ) {x y : E}
    (hx : x ∈ ball (0 : E) 1) (hy : y ∈ sphere (0 : E) 1) :
    0 < genPoissonKernel α β x y := by
  have hx' : ‖x‖ < 1 := mem_ball_zero_iff.mp hx
  have hy' : ‖y‖ = 1 := mem_sphere_zero_iff_norm.mp hy
  have h1 : 0 < 1 - ‖x‖ ^ 2 := by nlinarith [norm_nonneg x]
  have h2 : 0 < ‖x - y‖ := by
    have hle : 1 - ‖x‖ ≤ ‖x - y‖ := by
      simpa only [hy', norm_sub_rev] using norm_sub_norm_le y x
    linarith
  rw [genPoissonKernel_def]
  exact div_pos (Real.rpow_pos_of_pos h1 α) (Real.rpow_pos_of_pos h2 (2 * β))

/-- On `x ∈ Metric.ball (0 : E) 1` and `y ∈ Metric.sphere (0 : E) 1`, the generalized
`(α, β)`-Poisson kernel is nonnegative. -/
theorem genPoissonKernel_nonneg (α β : ℝ) {x y : E}
    (hx : x ∈ ball (0 : E) 1) (hy : y ∈ sphere (0 : E) 1) :
    0 ≤ genPoissonKernel α β x y :=
  (genPoissonKernel_pos α β hx hy).le

/-- For any pole `x ∈ Metric.ball (0 : E) 1`, the generalized `(α, β)`-Poisson kernel is continuous
as a function of the boundary point `y : Metric.sphere (0 : E) 1`. -/
theorem continuous_genPoissonKernel_on_sphere (α β : ℝ) {x : E} (hx : x ∈ ball (0 : E) 1) :
    Continuous (fun y : sphere (0 : E) 1 ↦ genPoissonKernel α β x (y : E)) := by
  have hx' : ‖x‖ < 1 := mem_ball_zero_iff.mp hx
  have hne : ∀ y : sphere (0 : E) 1, ‖x - (y : E)‖ ^ (2 * β) ≠ 0 := fun y ↦ by
    have hpos : 0 < ‖x - (y : E)‖ := by
      have hle : 1 - ‖x‖ ≤ ‖x - (y : E)‖ := by
        simpa only [norm_eq_of_mem_sphere y, norm_sub_rev] using norm_sub_norm_le (y : E) x
      linarith
    exact (Real.rpow_pos_of_pos hpos (2 * β)).ne'
  have hden : Continuous (fun y : sphere (0 : E) 1 ↦ ‖x - (y : E)‖ ^ (2 * β)) := by
    refine Continuous.rpow_const
      (continuous_norm.comp (continuous_const.sub continuous_subtypeVal)) fun y ↦ Or.inl ?_
    intro h0
    have hy : ‖(y : E)‖ = 1 := norm_eq_of_mem_sphere y
    have hxy : x = (y : E) := sub_eq_zero.mp (norm_eq_zero.mp h0)
    rw [← hxy] at hy
    exact hx'.ne hy
  have hcont : Continuous
      (fun y : sphere (0 : E) 1 ↦ (1 - ‖x‖ ^ 2) ^ α / ‖x - (y : E)‖ ^ (2 * β)) :=
    continuous_const.div hden hne
  simpa only [genPoissonKernel_def] using hcont

end Kernel

section KernelIsometry

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Every linear isometric equivalence preserves `InnerProductSpace.genPoissonKernel`. -/
@[simp, grind =]
theorem genPoissonKernel_linearIsometryEquiv (α β : ℝ) (L : E ≃ₗᵢ[ℝ] F) (x y : E) :
    genPoissonKernel α β (L x) (L y) = genPoissonKernel α β x y := by
  rw [genPoissonKernel_def, genPoissonKernel_def, L.norm_map, ← map_sub, L.norm_map]

end KernelIsometry

/-! ### Generalized `(α, β)`-Poisson Integral and Operator API -/

section Integral

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- The generalized `(α, β)`-Poisson integral of boundary data `f : Metric.sphere (0 : E) 1 → ℝ`
against the normalized uniform surface measure `TauCeti.Probability.uniformSphereMeasure E`. -/
def genPoissonIntegral (α β : ℝ) (f : sphere (0 : E) 1 → ℝ) (x : E) : ℝ :=
  ∫ y : sphere (0 : E) 1,
    genPoissonKernel α β x (y : E) * f y ∂TauCeti.Probability.uniformSphereMeasure E

/-- Definitional unfolding of `InnerProductSpace.genPoissonIntegral`. -/
theorem genPoissonIntegral_def (α β : ℝ) (f : sphere (0 : E) 1 → ℝ) (x : E) :
    genPoissonIntegral α β f x =
      ∫ y : sphere (0 : E) 1,
        genPoissonKernel α β x (y : E) * f y ∂TauCeti.Probability.uniformSphereMeasure E := by
  rfl

/-- For `x ∈ Metric.ball (0 : E) 1` and integrable boundary data `f`, the product
`y ↦ genPoissonKernel α β x y * f y` is integrable against `uniformSphereMeasure E`. -/
theorem integrable_genPoissonKernel_mul (α β : ℝ) {x : E} (hx : x ∈ ball (0 : E) 1)
    {f : sphere (0 : E) 1 → ℝ} (hf : Integrable f (TauCeti.Probability.uniformSphereMeasure E)) :
    Integrable (fun y : sphere (0 : E) 1 ↦ genPoissonKernel α β x (y : E) * f y)
      (TauCeti.Probability.uniformSphereMeasure E) := by
  have : CompactSpace (sphere (0 : E) 1) := isCompact_iff_compactSpace.mp (isCompact_sphere 0 1)
  have hK := continuous_genPoissonKernel_on_sphere α β hx
  obtain ⟨C, hC⟩ := isCompact_univ.exists_bound_of_continuousOn hK.continuousOn
  exact hf.bdd_mul hK.aestronglyMeasurable (ae_of_all _ fun y ↦ hC y (mem_univ y))

/-- At `x = 0`, the generalized `(α, β)`-Poisson integral equals the uniform sphere average of `f`.
-/
@[simp, grind =]
theorem genPoissonIntegral_zero_left (α β : ℝ) (f : sphere (0 : E) 1 → ℝ) :
    genPoissonIntegral α β f 0 =
      ∫ y : sphere (0 : E) 1, f y ∂TauCeti.Probability.uniformSphereMeasure E := by
  rw [genPoissonIntegral_def]
  refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
  dsimp only
  rw [genPoissonKernel_zero_left α β (norm_eq_of_mem_sphere y), one_mul]

/-- The generalized `(α, β)`-Poisson integral of identically zero boundary data is zero. -/
@[simp, grind =]
theorem genPoissonIntegral_zero (α β : ℝ) (x : E) :
    genPoissonIntegral α β (fun _ : sphere (0 : E) 1 ↦ 0) x = 0 := by
  simp [genPoissonIntegral_def]

/-- In positive dimension `1 ≤ Module.finrank ℝ E`, the generalized `(α, β)`-Poisson integral of
constant boundary data `c` evaluates to `c` at `x = 0`. -/
theorem genPoissonIntegral_const_zero (hd : 1 ≤ Module.finrank ℝ E) (α β c : ℝ) :
    genPoissonIntegral α β (fun _ : sphere (0 : E) 1 ↦ c) 0 = c := by
  have : Nontrivial E := Module.nontrivial_of_finrank_pos (R := ℝ) (by omega)
  rw [genPoissonIntegral_zero_left, integral_const, probReal_univ, one_smul]

/-- Additivity of `InnerProductSpace.genPoissonIntegral` on integrable boundary data for poles in
`Metric.ball (0 : E) 1`. -/
theorem genPoissonIntegral_add (α β : ℝ) {x : E} (hx : x ∈ ball (0 : E) 1)
    {f₁ f₂ : sphere (0 : E) 1 → ℝ}
    (hf₁ : Integrable f₁ (TauCeti.Probability.uniformSphereMeasure E))
    (hf₂ : Integrable f₂ (TauCeti.Probability.uniformSphereMeasure E)) :
    genPoissonIntegral α β (f₁ + f₂) x =
      genPoissonIntegral α β f₁ x + genPoissonIntegral α β f₂ x := by
  simp only [genPoissonIntegral_def, Pi.add_apply, mul_add]
  exact integral_add (integrable_genPoissonKernel_mul α β hx hf₁)
    (integrable_genPoissonKernel_mul α β hx hf₂)

/-- Subtraction of `InnerProductSpace.genPoissonIntegral` on integrable boundary data for poles in
`Metric.ball (0 : E) 1`. -/
theorem genPoissonIntegral_sub (α β : ℝ) {x : E} (hx : x ∈ ball (0 : E) 1)
    {f₁ f₂ : sphere (0 : E) 1 → ℝ}
    (hf₁ : Integrable f₁ (TauCeti.Probability.uniformSphereMeasure E))
    (hf₂ : Integrable f₂ (TauCeti.Probability.uniformSphereMeasure E)) :
    genPoissonIntegral α β (f₁ - f₂) x =
      genPoissonIntegral α β f₁ x - genPoissonIntegral α β f₂ x := by
  simp only [genPoissonIntegral_def, Pi.sub_apply, mul_sub]
  exact integral_sub (integrable_genPoissonKernel_mul α β hx hf₁)
    (integrable_genPoissonKernel_mul α β hx hf₂)

/-- `InnerProductSpace.genPoissonIntegral` commutes with negation of boundary data. -/
@[simp, grind =]
theorem genPoissonIntegral_neg (α β : ℝ) (f : sphere (0 : E) 1 → ℝ) (x : E) :
    genPoissonIntegral α β (-f) x = -genPoissonIntegral α β f x := by
  simp only [genPoissonIntegral_def, Pi.neg_apply, mul_neg, integral_neg]

/-- `InnerProductSpace.genPoissonIntegral` commutes with real scalar multiplication of boundary
data. -/
@[simp, grind =]
theorem genPoissonIntegral_smul (α β c : ℝ) (f : sphere (0 : E) 1 → ℝ) (x : E) :
    genPoissonIntegral α β (c • f) x = c • genPoissonIntegral α β f x := by
  simp only [genPoissonIntegral_def, Pi.smul_apply, smul_eq_mul, mul_left_comm _ c,
    integral_const_mul]

/-- Almost-everywhere equal boundary data have equal generalized `(α, β)`-Poisson integrals. -/
theorem genPoissonIntegral_congr_ae (α β : ℝ) {f₁ f₂ : sphere (0 : E) 1 → ℝ}
    (h : f₁ =ᶠ[ae (TauCeti.Probability.uniformSphereMeasure E)] f₂) (x : E) :
    genPoissonIntegral α β f₁ x = genPoissonIntegral α β f₂ x := by
  rw [genPoissonIntegral_def, genPoissonIntegral_def]
  exact integral_congr_ae (h.mono fun y hy ↦ by dsimp only; rw [hy])

end Integral

section IntegralIsometry

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  [FiniteDimensional ℝ F] [MeasurableSpace F] [BorelSpace F]

/-- Precomposing boundary data with a linear isometric equivalence `L : E ≃ₗᵢ[ℝ] F` evaluates the
generalized `(α, β)`-Poisson integral at `L x`. -/
theorem genPoissonIntegral_comp_linearIsometryEquiv (α β : ℝ) (L : E ≃ₗᵢ[ℝ] F)
    (f : sphere (0 : F) 1 → ℝ) (x : E) :
    genPoissonIntegral α β
        (fun y : sphere (0 : E) 1 ↦ f ⟨L y, by simp⟩) x =
      genPoissonIntegral α β f (L x) := by
  let e : sphere (0 : E) 1 ≃ₜ sphere (0 : F) 1 :=
    { toFun := Subtype.map L fun y hy ↦ by simpa using hy
      invFun := Subtype.map L.symm fun y hy ↦ by simpa using hy
      left_inv y := Subtype.ext (L.symm_apply_apply y)
      right_inv y := Subtype.ext (L.apply_symm_apply y)
      continuous_toFun := L.continuous.subtype_map _
      continuous_invFun := L.symm.continuous.subtype_map _ }
  have hmap : (TauCeti.Probability.uniformSphereMeasure E).map e.toMeasurableEquiv =
      TauCeti.Probability.uniformSphereMeasure F := L.map_uniformSphereMeasure
  rw [genPoissonIntegral_def, genPoissonIntegral_def, ← hmap,
    integral_map_equiv e.toMeasurableEquiv]
  refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
  change genPoissonKernel α β x (y : E) * f ⟨L y, _⟩ =
    genPoissonKernel α β (L x) (L y) * f ⟨L y, _⟩
  rw [genPoissonKernel_linearIsometryEquiv]

end IntegralIsometry

/-! ### Bridge to `TauCeti.ballPoissonIntegral` -/

section BallBridge

/-- At parameters `(α, β) = (1, n / 2)`, the generalized Poisson integral on
`EuclideanSpace ℝ (Fin n)` coincides identically with `TauCeti.ballPoissonIntegral`. -/
@[simp, grind =]
theorem genPoissonIntegral_one_half_dim_eq_ballPoissonIntegral (n : ℕ)
    (g : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 → ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    genPoissonIntegral 1 ((n : ℝ) / 2) g x = TauCeti.ballPoissonIntegral g x := by
  rw [genPoissonIntegral_def, TauCeti.ballPoissonIntegral_def,
    TauCeti.Probability.uniformSphereMeasure_def, integral_smul_measure, ENNReal.toReal_inv,
    Measure.toSphere_apply_univ, ENNReal.toReal_mul, ENNReal.toReal_natCast,
    finrank_euclideanSpace_fin, ← Measure.real_def, smul_eq_mul, ← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
  dsimp only
  rw [genPoissonKernel_def, TauCeti.ballPoissonKernel_def, Real.rpow_one,
    show 2 * ((n : ℝ) / 2) = (n : ℝ) by ring, Real.rpow_natCast]
  ring

/-- In positive dimension `1 ≤ Module.finrank ℝ E`, the harmonic Poisson kernel
`genPoissonKernel 1 (dim E / 2) x` integrates to `1` against `uniformSphereMeasure E` for every
`x ∈ Metric.ball (0 : E) 1`. -/
theorem integral_genPoissonKernel_one_half_dim {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (hd : 1 ≤ Module.finrank ℝ E) {x : E} (hx : x ∈ ball (0 : E) 1) :
    ∫ y : sphere (0 : E) 1,
        genPoissonKernel 1 ((Module.finrank ℝ E : ℝ) / 2) x (y : E)
          ∂TauCeti.Probability.uniformSphereMeasure E = 1 := by
  let L := (stdOrthonormalBasis ℝ E).repr
  have hLx : L x ∈ ball (0 : EuclideanSpace ℝ (Fin (Module.finrank ℝ E))) 1 := by
    rwa [mem_ball_zero_iff, L.norm_map, ← mem_ball_zero_iff]
  have h := genPoissonIntegral_comp_linearIsometryEquiv 1 ((Module.finrank ℝ E : ℝ) / 2) L
    (fun _ ↦ (1 : ℝ)) x
  rw [genPoissonIntegral_one_half_dim_eq_ballPoissonIntegral,
    TauCeti.ballPoissonIntegral_const (by omega) (mem_ball_zero_iff.mp hLx) 1] at h
  simpa only [genPoissonIntegral_def, mul_one] using h

end BallBridge

/-! ### Exact Fréchet Derivative and Gradient at the Origin -/

section KernelDeriv

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

private lemma rpow_le_max_of_mem_Icc {a b t : ℝ} (ha : 0 < a) (ht : t ∈ Icc a b) (p : ℝ) :
    t ^ p ≤ max (a ^ p) (b ^ p) := by
  rcases le_or_gt 0 p with hp | hp
  · exact (Real.rpow_le_rpow (ha.le.trans ht.1) ht.2 hp).trans (le_max_right _ _)
  · have hq : 0 ≤ -p := by linarith
    have hle : a ^ (-p) ≤ t ^ (-p) := Real.rpow_le_rpow ha.le ht.1 hq
    have hinv : (t ^ (-p))⁻¹ ≤ (a ^ (-p))⁻¹ :=
      inv_anti₀ (Real.rpow_pos_of_pos ha (-p)) hle
    rw [← Real.rpow_neg (ha.le.trans ht.1), ← Real.rpow_neg ha.le, neg_neg] at hinv
    exact hinv.trans (le_max_left _ _)

private def kernelFDerivAux (α β : ℝ) (x z : E) : E →L[ℝ] ℝ :=
  ((1 - ‖x‖ ^ 2) ^ α) •
      (((-β) * (‖x - z‖ ^ 2) ^ (-β - 1)) • (2 • innerSL ℝ (x - z))) +
    ((‖x - z‖ ^ 2) ^ (-β)) •
      ((α * (1 - ‖x‖ ^ 2) ^ (α - 1)) • (-(2 • innerSL ℝ x)))

private def kernelFDerivBoundConst (α β : ℝ) : ℝ :=
  max ((3 / 4 : ℝ) ^ α) (1 ^ α) *
      (|β| * max ((1 / 4 : ℝ) ^ (-β - 1)) ((9 / 4 : ℝ) ^ (-β - 1)) * 3) +
    max ((1 / 4 : ℝ) ^ (-β)) ((9 / 4 : ℝ) ^ (-β)) *
      (|α| * max ((3 / 4 : ℝ) ^ (α - 1)) (1 ^ (α - 1)) * 1)

private lemma hasFDerivAt_genPoissonKernel_ball_half (α β : ℝ) {x z : E}
    (hx : x ∈ ball (0 : E) (1 / 2)) (hz : ‖z‖ = 1) :
    HasFDerivAt (fun w : E ↦ genPoissonKernel α β w z) (kernelFDerivAux α β x z) x := by
  have hx_norm : ‖x‖ < 1 / 2 := mem_ball_zero_iff.mp hx
  have hg1_pos : 0 < 1 - ‖x‖ ^ 2 := by nlinarith [norm_nonneg x]
  have hxz_pos : 0 < ‖x - z‖ := by
    have hle : 1 - ‖x‖ ≤ ‖x - z‖ := by
      simpa only [hz, norm_sub_rev] using norm_sub_norm_le z x
    linarith
  have hg2_pos : 0 < ‖x - z‖ ^ 2 := sq_pos_of_pos hxz_pos
  have hfun : (fun w : E ↦ genPoissonKernel α β w z) =
      fun w : E ↦ (1 - ‖w‖ ^ 2) ^ α * (‖w - z‖ ^ 2) ^ (-β) := by
    ext w
    rw [genPoissonKernel_def, div_eq_mul_inv, Real.rpow_mul (norm_nonneg (w - z)), Real.rpow_two,
      Real.rpow_neg (sq_nonneg ‖w - z‖)]
  have hd0 : HasFDerivAt (fun w : E ↦ ‖w‖ ^ 2) (2 • innerSL ℝ x) x := by
    simpa only [id_eq, ContinuousLinearMap.comp_id] using (hasFDerivAt_id x).norm_sq
  have hd1 : HasFDerivAt (fun w : E ↦ 1 - ‖w‖ ^ 2) (-(2 • innerSL ℝ x)) x := by
    simpa only [Pi.neg_apply, ← sub_eq_add_neg] using hd0.neg.const_add (1 : ℝ)
  have hd2 : HasFDerivAt (fun w : E ↦ ‖w - z‖ ^ 2) (2 • innerSL ℝ (x - z)) x := by
    simpa only [id_eq, ContinuousLinearMap.comp_id] using
      ((hasFDerivAt_id x).sub_const z).norm_sq
  rw [hfun]
  exact ((hd1.rpow_const (Or.inl hg1_pos.ne')).mul
    (hd2.rpow_const (Or.inl hg2_pos.ne'))).congr_fderiv (by rw [kernelFDerivAux, add_comm])

private lemma norm_kernelFDerivAux_le (α β : ℝ) {x z : E}
    (hx : x ∈ ball (0 : E) (1 / 2)) (hz : ‖z‖ = 1) :
    ‖kernelFDerivAux α β x z‖ ≤ kernelFDerivBoundConst α β := by
  have hx_norm : ‖x‖ < 1 / 2 := mem_ball_zero_iff.mp hx
  have hg1_mem : 1 - ‖x‖ ^ 2 ∈ Icc (3 / 4 : ℝ) 1 :=
    ⟨by nlinarith [norm_nonneg x], by nlinarith [sq_nonneg ‖x‖]⟩
  have hxz_low : 1 / 2 ≤ ‖x - z‖ := by
    have hle : 1 - ‖x‖ ≤ ‖x - z‖ := by
      simpa only [hz, norm_sub_rev] using norm_sub_norm_le z x
    linarith
  have hxz_high : ‖x - z‖ ≤ 3 / 2 := by
    calc ‖x - z‖ ≤ ‖x‖ + ‖z‖ := norm_sub_le x z
      _ ≤ 1 / 2 + 1 := by linarith
      _ = 3 / 2 := by norm_num
  have hg2_mem : ‖x - z‖ ^ 2 ∈ Icc (1 / 4 : ℝ) (9 / 4) :=
    ⟨by nlinarith, by nlinarith [norm_nonneg (x - z)]⟩
  have hb1 := rpow_le_max_of_mem_Icc (by norm_num) hg1_mem α
  have hb2 := rpow_le_max_of_mem_Icc (by norm_num) hg2_mem (-β - 1)
  have hb3 := rpow_le_max_of_mem_Icc (by norm_num) hg2_mem (-β)
  have hb4 := rpow_le_max_of_mem_Icc (by norm_num) hg1_mem (α - 1)
  have hg1_nn : 0 ≤ (1 - ‖x‖ ^ 2) ^ α := Real.rpow_nonneg (by linarith [hg1_mem.1]) _
  have hg1'_nn : 0 ≤ (1 - ‖x‖ ^ 2) ^ (α - 1) := Real.rpow_nonneg (by linarith [hg1_mem.1]) _
  have hg2_nn : 0 ≤ (‖x - z‖ ^ 2) ^ (-β) := Real.rpow_nonneg (sq_nonneg _) _
  have hg2'_nn : 0 ≤ (‖x - z‖ ^ 2) ^ (-β - 1) := Real.rpow_nonneg (sq_nonneg _) _
  have hnorm_inner_xz : ‖2 • innerSL ℝ (x - z)‖ ≤ 3 := by
    rw [two_nsmul]
    exact (norm_add_le _ _).trans (by rw [innerSL_apply_norm]; linarith)
  have hnorm_inner_x : ‖-(2 • innerSL ℝ x)‖ ≤ 1 := by
    rw [norm_neg, two_nsmul]
    exact (norm_add_le _ _).trans (by rw [innerSL_apply_norm]; linarith)
  dsimp only [kernelFDerivAux, kernelFDerivBoundConst]
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [norm_smul, norm_smul, Real.norm_of_nonneg hg1_nn, Real.norm_eq_abs, abs_mul, abs_neg,
      abs_of_nonneg hg2'_nn, mul_assoc (|β|)]
    refine mul_le_mul hb1 ?_ (by positivity) (hg1_nn.trans hb1)
    rw [← mul_assoc]
    exact mul_le_mul (mul_le_mul_of_nonneg_left hb2 (abs_nonneg β)) hnorm_inner_xz
      (norm_nonneg _) (by positivity)
  · rw [norm_smul, norm_smul, Real.norm_of_nonneg hg2_nn, Real.norm_eq_abs, abs_mul,
      abs_of_nonneg hg1'_nn, mul_assoc (|α|)]
    refine mul_le_mul hb3 ?_ (by positivity) (hg2_nn.trans hb3)
    rw [← mul_assoc]
    exact mul_le_mul (mul_le_mul_of_nonneg_left hb4 (abs_nonneg α)) hnorm_inner_x
      (norm_nonneg _) (by positivity)

private lemma kernelFDerivAux_zero (α β : ℝ) {z : E} (hz : ‖z‖ = 1) :
    kernelFDerivAux α β 0 z = (2 * β) • innerSL ℝ z := by
  ext v
  simp [kernelFDerivAux, hz]
  ring

end KernelDeriv

section OriginGradient

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- For integrable scalar data `f` on the unit sphere, the vector-valued integrand
`y ↦ f y • (y : E)` is integrable against `TauCeti.Probability.uniformSphereMeasure E`. -/
theorem integrable_smul_coe_uniformSphereMeasure {f : sphere (0 : E) 1 → ℝ}
    (hf : Integrable f (TauCeti.Probability.uniformSphereMeasure E)) :
    Integrable (fun y : sphere (0 : E) 1 ↦ f y • (y : E))
      (TauCeti.Probability.uniformSphereMeasure E) := by
  refine hf.norm.mono' (hf.aestronglyMeasurable.smul continuous_subtypeVal.aestronglyMeasurable)
    (ae_of_all _ fun y ↦ ?_)
  rw [norm_smul, norm_eq_of_mem_sphere, mul_one]

/-- Exact Fréchet derivative of `InnerProductSpace.genPoissonIntegral α β f` at the origin for
integrable boundary data `f`. -/
theorem hasFDerivAt_genPoissonIntegral_zero (α β : ℝ) {f : sphere (0 : E) 1 → ℝ}
    (hf : Integrable f (TauCeti.Probability.uniformSphereMeasure E)) :
    HasFDerivAt (genPoissonIntegral α β f)
      (toDual ℝ E ((2 * β) • ∫ y : sphere (0 : E) 1, f y • (y : E)
        ∂TauCeti.Probability.uniformSphereMeasure E)) 0 := by
  set μ := TauCeti.Probability.uniformSphereMeasure E
  let F : E → sphere (0 : E) 1 → ℝ := fun x y ↦ genPoissonKernel α β x (y : E) * f y
  let F' : E → sphere (0 : E) 1 → StrongDual ℝ E := fun x y ↦ f y • kernelFDerivAux α β x (y : E)
  let bound : sphere (0 : E) 1 → ℝ := fun y ↦ kernelFDerivBoundConst α β * ‖f y‖
  let L : E →L[ℝ] StrongDual ℝ E := (toDual ℝ E).toLinearIsometry.toContinuousLinearMap
  have hs : ball (0 : E) (1 / 2) ∈ 𝓝 (0 : E) := ball_mem_nhds 0 (by norm_num)
  have hF_meas : ∀ᶠ x in 𝓝 (0 : E), AEStronglyMeasurable (F x) μ := by
    filter_upwards [ball_mem_nhds (0 : E) one_pos] with x hx
    exact (continuous_genPoissonKernel_on_sphere α β hx).aestronglyMeasurable.mul
      hf.aestronglyMeasurable
  have hF_int : Integrable (F 0) μ :=
    integrable_genPoissonKernel_mul α β (mem_ball_self one_pos) hf
  have hF'0_eq : F' 0 = fun y : sphere (0 : E) 1 ↦ L ((2 * β) • (f y • (y : E))) := by
    ext y v
    dsimp only [F', L]
    rw [kernelFDerivAux_zero α β (norm_eq_of_mem_sphere y)]
    change (f y • (2 * β) • innerSL ℝ (y : E)) v = (toDual ℝ E ((2 * β) • (f y • (y : E)))) v
    simp only [FunLike.coe_smul, Pi.smul_apply, innerSL_apply_apply, smul_eq_mul,
      toDual_apply_apply, real_inner_smul_left]
    ring
  have hvec_int : Integrable (fun y : sphere (0 : E) 1 ↦ (2 * β) • (f y • (y : E))) μ :=
    (integrable_smul_coe_uniformSphereMeasure hf).smul (2 * β)
  have hF'_meas : AEStronglyMeasurable (F' 0) μ := by
    rw [hF'0_eq]
    exact L.continuous.comp_aestronglyMeasurable hvec_int.aestronglyMeasurable
  have h_bound : ∀ᵐ y ∂μ, ∀ x ∈ ball (0 : E) (1 / 2), ‖F' x y‖ ≤ bound y :=
    ae_of_all _ fun y x hx ↦ by
      dsimp only [F', bound]
      rw [norm_smul, mul_comm]
      exact mul_le_mul_of_nonneg_right
        (norm_kernelFDerivAux_le α β hx (norm_eq_of_mem_sphere y)) (norm_nonneg (f y))
  have h_diff : ∀ᵐ y ∂μ, ∀ x ∈ ball (0 : E) (1 / 2), HasFDerivAt (F · y) (F' x y) x :=
    ae_of_all _ fun y x hx ↦ by
      dsimp only [F, F']
      simpa only [mul_comm _ (f y), ← smul_eq_mul] using
        (hasFDerivAt_genPoissonKernel_ball_half α β hx (norm_eq_of_mem_sphere y)).const_mul (f y)
  have hmain := hasFDerivAt_integral_of_dominated_of_fderiv_le hs hF_meas hF_int hF'_meas h_bound
    (hf.norm.const_mul (kernelFDerivBoundConst α β)) h_diff
  have hint_eq : ∫ y : sphere (0 : E) 1, F' 0 y ∂μ =
      toDual ℝ E ((2 * β) • ∫ y : sphere (0 : E) 1, f y • (y : E) ∂μ) := by
    rw [hF'0_eq, L.integral_comp_comm hvec_int, integral_smul]
    rfl
  rw [← hint_eq]
  exact hmain

/-- Exact gradient of `InnerProductSpace.genPoissonIntegral α β f` at the origin for integrable
boundary data `f`. -/
theorem hasGradientAt_genPoissonIntegral_zero (α β : ℝ) {f : sphere (0 : E) 1 → ℝ}
    (hf : Integrable f (TauCeti.Probability.uniformSphereMeasure E)) :
    HasGradientAt (genPoissonIntegral α β f)
      ((2 * β) • ∫ y : sphere (0 : E) 1, f y • (y : E)
        ∂TauCeti.Probability.uniformSphereMeasure E) 0 :=
  hasGradientAt_iff_hasFDerivAt.mpr (hasFDerivAt_genPoissonIntegral_zero α β hf)

/-- Formula for `gradient (genPoissonIntegral α β f) 0` as `(2 * β)` times the first spherical
moment of `f`. -/
theorem gradient_genPoissonIntegral_zero (α β : ℝ) {f : sphere (0 : E) 1 → ℝ}
    (hf : Integrable f (TauCeti.Probability.uniformSphereMeasure E)) :
    gradient (genPoissonIntegral α β f) 0 =
      (2 * β) • ∫ y : sphere (0 : E) 1, f y • (y : E)
        ∂TauCeti.Probability.uniformSphereMeasure E :=
  (hasGradientAt_genPoissonIntegral_zero α β hf).gradient

/-- Directional derivative formula `⟪gradient (genPoissonIntegral α β f) 0, v⟫` at the origin for
integrable boundary data `f` and any vector `v : E`. -/
theorem inner_gradient_genPoissonIntegral_zero (α β : ℝ) {f : sphere (0 : E) 1 → ℝ}
    (hf : Integrable f (TauCeti.Probability.uniformSphereMeasure E)) (v : E) :
    ⟪gradient (genPoissonIntegral α β f) 0, v⟫ =
      2 * β * ∫ y : sphere (0 : E) 1, f y * ⟪(y : E), v⟫
        ∂TauCeti.Probability.uniformSphereMeasure E := by
  rw [gradient_genPoissonIntegral_zero α β hf, real_inner_smul_left]
  congr 1
  have hvec := integrable_smul_coe_uniformSphereMeasure hf
  have hcomm := (innerSL ℝ v).integral_comp_comm hvec
  rw [real_inner_comm]
  simpa only [innerSL_apply_apply, real_inner_smul_right, real_inner_comm v] using hcomm.symm

end OriginGradient

/-! ### Spherical-Cap Extremal Data, Cap Moment, and Origin Gradient Bound -/

section CapExtremalData

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Spherical-cap bang-bang boundary data on `Metric.sphere (0 : E) 1`, equal to `+1` on
`Metric.openSphericalCap v (Real.cos γ)` and `-1` on its complement. -/
def sphericalCapExtremalData (v : E) (γ : ℝ) : sphere (0 : E) 1 → ℝ :=
  (openSphericalCap v (Real.cos γ)).indicator (fun _ ↦ (1 : ℝ)) -
    (openSphericalCap v (Real.cos γ))ᶜ.indicator (fun _ ↦ (1 : ℝ))

/-- Definitional unfolding of `InnerProductSpace.sphericalCapExtremalData`. -/
theorem sphericalCapExtremalData_def (v : E) (γ : ℝ) :
    sphericalCapExtremalData v γ =
      (openSphericalCap v (Real.cos γ)).indicator (fun _ ↦ (1 : ℝ)) -
        (openSphericalCap v (Real.cos γ))ᶜ.indicator (fun _ ↦ (1 : ℝ)) := by
  rfl

/-- On `Metric.openSphericalCap v (Real.cos γ)`, `sphericalCapExtremalData v γ` evaluates to `1`. -/
theorem sphericalCapExtremalData_of_mem {v : E} {γ : ℝ} {y : sphere (0 : E) 1}
    (hy : y ∈ openSphericalCap v (Real.cos γ)) :
    sphericalCapExtremalData v γ y = 1 := by
  have hnot : y ∉ (openSphericalCap v (Real.cos γ))ᶜ := fun hc ↦ hc hy
  simp [sphericalCapExtremalData_def, hy, hnot]

/-- Outside `Metric.openSphericalCap v (Real.cos γ)`, `sphericalCapExtremalData v γ` evaluates to
`-1`. -/
theorem sphericalCapExtremalData_of_notMem {v : E} {γ : ℝ} {y : sphere (0 : E) 1}
    (hy : y ∉ openSphericalCap v (Real.cos γ)) :
    sphericalCapExtremalData v γ y = -1 := by
  have hmem : y ∈ (openSphericalCap v (Real.cos γ))ᶜ := hy
  simp [sphericalCapExtremalData_def, hy, hmem]

/-- Pointwise unit modulus `|sphericalCapExtremalData v γ y| = 1` on the unit sphere. -/
@[simp, grind =]
theorem abs_sphericalCapExtremalData_eq_one (v : E) (γ : ℝ) (y : sphere (0 : E) 1) :
    |sphericalCapExtremalData v γ y| = 1 := by
  by_cases hy : y ∈ openSphericalCap v (Real.cos γ)
  · rw [sphericalCapExtremalData_of_mem hy, abs_one]
  · rw [sphericalCapExtremalData_of_notMem hy, abs_neg, abs_one]

/-- Every value of `InnerProductSpace.sphericalCapExtremalData v γ` lies in `[-1, 1]`. -/
theorem sphericalCapExtremalData_mem_Icc (v : E) (γ : ℝ) (y : sphere (0 : E) 1) :
    sphericalCapExtremalData v γ y ∈ Icc (-1 : ℝ) 1 :=
  abs_le.mp (abs_sphericalCapExtremalData_eq_one v γ y).le

/-- `InnerProductSpace.sphericalCapExtremalData v γ` is Borel measurable on the unit sphere. -/
theorem measurable_sphericalCapExtremalData [MeasurableSpace E] [BorelSpace E]
    (v : E) (γ : ℝ) : Measurable (sphericalCapExtremalData v γ) := by
  rw [sphericalCapExtremalData_def]
  have hs : MeasurableSet (openSphericalCap v (Real.cos γ)) :=
    (isOpen_openSphericalCap v (Real.cos γ)).measurableSet
  exact (measurable_const.indicator hs).sub (measurable_const.indicator hs.compl)

end CapExtremalData

/-- Sharp Burgeth–Khalfallah–Mateljević–Mhamdi upper bound
`D_n(γ, β) = (4 * β / n) * unitBallVolumeRatio n * sin γ ^ (n - 1)` on the norm of the gradient at
the origin of `(α, β)`-Poisson integrals of `[-1, 1]`-valued boundary data. -/
def genPoissonOriginGradBound (n : ℕ) (γ β : ℝ) : ℝ :=
  (4 * β / n) * unitBallVolumeRatio n * Real.sin γ ^ (n - 1)

/-- Definitional unfolding of `InnerProductSpace.genPoissonOriginGradBound`. -/
theorem genPoissonOriginGradBound_def (n : ℕ) (γ β : ℝ) :
    genPoissonOriginGradBound n γ β =
      (4 * β / n) * unitBallVolumeRatio n * Real.sin γ ^ (n - 1) := by
  rfl

/-- Sphere-area-ratio form of `InnerProductSpace.genPoissonOriginGradBound` in dimension `n ≥ 2`:
`genPoissonOriginGradBound n γ β = (4 * β / (n - 1)) * unitSphereAreaRatio n * sin γ ^ (n - 1)`. -/
theorem genPoissonOriginGradBound_eq_unitSphereAreaRatio {n : ℕ} (hn : 2 ≤ n) (γ β : ℝ) :
    genPoissonOriginGradBound n γ β =
      (4 * β / ((n : ℝ) - 1)) * unitSphereAreaRatio n * Real.sin γ ^ (n - 1) := by
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hn1 : (n : ℝ) - 1 ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast (show n ≠ 1 by omega))
  rw [genPoissonOriginGradBound_def, unitSphereAreaRatio_eq_mul_unitBallVolumeRatio (by omega)]
  field_simp [hn0, hn1]

/-- For `γ ∈ [0, π]` and `0 ≤ β`, `InnerProductSpace.genPoissonOriginGradBound n γ β` is
nonnegative. -/
theorem genPoissonOriginGradBound_nonneg (n : ℕ) {γ β : ℝ}
    (hγ : γ ∈ Icc 0 Real.pi) (hβ : 0 ≤ β) :
    0 ≤ genPoissonOriginGradBound n γ β := by
  rw [genPoissonOriginGradBound_def]
  exact mul_nonneg (mul_nonneg (div_nonneg (by positivity) (Nat.cast_nonneg n))
    (unitBallVolumeRatio_pos n).le)
    (pow_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi hγ.1 hγ.2) _)

/-- At `β = 0`, `InnerProductSpace.genPoissonOriginGradBound n γ 0 = 0`. -/
@[simp, grind =]
theorem genPoissonOriginGradBound_zero_right (n : ℕ) (γ : ℝ) :
    genPoissonOriginGradBound n γ 0 = 0 := by
  simp [genPoissonOriginGradBound_def]

/-- At `γ = 0` in dimension `n ≥ 2`, `InnerProductSpace.genPoissonOriginGradBound n 0 β = 0`. -/
@[simp, grind =]
theorem genPoissonOriginGradBound_zero_angle {n : ℕ} (hn : 2 ≤ n) (β : ℝ) :
    genPoissonOriginGradBound n 0 β = 0 := by
  rw [genPoissonOriginGradBound_def, Real.sin_zero, zero_pow (by omega), mul_zero]

/-- At `γ = π` in dimension `n ≥ 2`, `InnerProductSpace.genPoissonOriginGradBound n π β = 0`. -/
@[simp, grind =]
theorem genPoissonOriginGradBound_pi_angle {n : ℕ} (hn : 2 ≤ n) (β : ℝ) :
    genPoissonOriginGradBound n Real.pi β = 0 := by
  rw [genPoissonOriginGradBound_def, Real.sin_pi, zero_pow (by omega), mul_zero]

private lemma integral_sin_pow_mul_cos {n : ℕ} (hn : 2 ≤ n) (γ : ℝ) :
    ∫ θ in (0 : ℝ)..γ, Real.sin θ ^ (n - 2) * Real.cos θ =
      Real.sin γ ^ (n - 1) / ((n : ℝ) - 1) := by
  have hn1 : (n : ℝ) - 1 ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast (show n ≠ 1 by omega))
  have hcast : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega), Nat.cast_one]
  have hderiv : ∀ θ ∈ uIcc (0 : ℝ) γ,
      HasDerivAt (fun t : ℝ ↦ Real.sin t ^ (n - 1) / ((n : ℝ) - 1))
        (Real.sin θ ^ (n - 2) * Real.cos θ) θ := fun θ _ ↦ by
    have hp := ((Real.hasDerivAt_sin θ).pow (n - 1)).div_const ((n : ℝ) - 1)
    rw [show n - 1 - 1 = n - 2 by omega, hcast, mul_assoc, mul_div_cancel_left₀ _ hn1] at hp
    exact hp
  have hint : IntervalIntegrable (fun θ : ℝ ↦ Real.sin θ ^ (n - 2) * Real.cos θ) volume 0 γ :=
    (by fun_prop : Continuous fun θ : ℝ ↦ Real.sin θ ^ (n - 2) * Real.cos θ).intervalIntegrable 0 γ
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint, Real.sin_zero,
    zero_pow (by omega), zero_div, sub_zero]

section CapExtremal

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- `InnerProductSpace.sphericalCapExtremalData v γ` is integrable against
`TauCeti.Probability.uniformSphereMeasure E`. -/
theorem integrable_sphericalCapExtremalData (v : E) (γ : ℝ) :
    Integrable (sphericalCapExtremalData v γ) (TauCeti.Probability.uniformSphereMeasure E) :=
  Integrable.of_bound (measurable_sphericalCapExtremalData v γ).aestronglyMeasurable 1
    (ae_of_all _ fun y ↦ by rw [Real.norm_eq_abs, abs_sphericalCapExtremalData_eq_one])

/-- The generalized `(α, β)`-Poisson extension of `InnerProductSpace.sphericalCapExtremalData v γ`.
-/
def genPoissonCapExtremal (α β : ℝ) (v : E) (γ : ℝ) : E → ℝ :=
  genPoissonIntegral α β (sphericalCapExtremalData v γ)

/-- Definitional unfolding of `InnerProductSpace.genPoissonCapExtremal`. -/
theorem genPoissonCapExtremal_def (α β : ℝ) (v : E) (γ : ℝ) :
    genPoissonCapExtremal α β v γ = genPoissonIntegral α β (sphericalCapExtremalData v γ) := by
  rfl

/-- Origin value of `InnerProductSpace.genPoissonCapExtremal`: in dimension `dim E ≥ 2`, for any
unit vector `v` (`‖v‖ = 1`) and colatitude angle `γ ∈ [0, π]`,
`genPoissonCapExtremal α β v γ 0 = 2 * normalizedSphericalCapArea (dim E) γ - 1`. -/
theorem genPoissonCapExtremal_zero (hd : 2 ≤ Module.finrank ℝ E) (α β : ℝ) {v : E} (hv : ‖v‖ = 1)
    {γ : ℝ} (hγ : γ ∈ Icc 0 Real.pi) :
    genPoissonCapExtremal α β v γ 0 =
      2 * normalizedSphericalCapArea (Module.finrank ℝ E) γ - 1 := by
  have : Nontrivial E := Module.nontrivial_of_finrank_pos (R := ℝ) (by omega)
  set μ := TauCeti.Probability.uniformSphereMeasure E
  set S : Set (sphere (0 : E) 1) := openSphericalCap v (Real.cos γ)
  have hS : MeasurableSet S := (isOpen_openSphericalCap v (Real.cos γ)).measurableSet
  have h1 : Integrable (S.indicator fun _ ↦ (1 : ℝ)) μ := (integrable_const 1).indicator hS
  have h2 : Integrable (Sᶜ.indicator fun _ ↦ (1 : ℝ)) μ := (integrable_const 1).indicator hS.compl
  rw [genPoissonCapExtremal_def, genPoissonIntegral_zero_left, sphericalCapExtremalData_def]
  change ∫ y : sphere (0 : E) 1,
      (S.indicator (fun _ ↦ (1 : ℝ)) y - Sᶜ.indicator (fun _ ↦ (1 : ℝ)) y) ∂μ = _
  rw [integral_sub h1 h2, integral_indicator_const _ hS, integral_indicator_const _ hS.compl,
    smul_eq_mul, mul_one, smul_eq_mul, mul_one, Measure.real_def, Measure.real_def,
    prob_compl_eq_one_sub hS, ENNReal.toReal_sub_of_le prob_le_one ENNReal.one_ne_top,
    ENNReal.toReal_one, uniformSphereMeasure_openSphericalCap_toReal hd hv hγ]
  ring

/-- Normalized cap-area constraint at the origin: in dimension `dim E ≥ 2`, for `‖v‖ = 1` and
`γ ∈ [0, π]`, `(1 + genPoissonCapExtremal α β v γ 0) / 2 = normalizedSphericalCapArea (dim E) γ`.
-/
theorem one_add_genPoissonCapExtremal_zero_div_two (hd : 2 ≤ Module.finrank ℝ E) (α β : ℝ)
    {v : E} (hv : ‖v‖ = 1) {γ : ℝ} (hγ : γ ∈ Icc 0 Real.pi) :
    (1 + genPoissonCapExtremal α β v γ 0) / 2 =
      normalizedSphericalCapArea (Module.finrank ℝ E) γ := by
  rw [genPoissonCapExtremal_zero hd α β hv hγ]
  ring

private lemma toSphere_univ_toReal_eq_unitSphereArea {F : Type*} [NormedAddCommGroup F]
    [InnerProductSpace ℝ F] [FiniteDimensional ℝ F] [MeasurableSpace F] [BorelSpace F] :
    ((volume : Measure F).toSphere univ).toReal = unitSphereArea (Module.finrank ℝ F) := by
  rw [Measure.toSphere_apply_univ, ENNReal.toReal_mul, ENNReal.toReal_natCast,
    ← Measure.real_def, TauCeti.volume_real_unitBall, ← unitBallVolume_def, unitSphereArea_def]

/-- Exact polar moment of `⟪y, v⟫` over `Metric.openSphericalCap v (Real.cos γ)` against
`TauCeti.Probability.uniformSphereMeasure E`: for `2 ≤ Module.finrank ℝ E`, `‖v‖ = 1`, and
`γ ∈ [0, π]`, the cap moment equals `(unitSphereAreaRatio d / (d - 1)) * sin γ ^ (d - 1)`. -/
theorem integral_inner_openSphericalCap_uniformSphereMeasure (hd : 2 ≤ Module.finrank ℝ E)
    {v : E} (hv : ‖v‖ = 1) {γ : ℝ} (hγ : γ ∈ Icc 0 Real.pi) :
    ∫ y in openSphericalCap v (Real.cos γ), ⟪(y : E), v⟫
        ∂TauCeti.Probability.uniformSphereMeasure E =
      (unitSphereAreaRatio (Module.finrank ℝ E) / ((Module.finrank ℝ E : ℝ) - 1)) *
        Real.sin γ ^ (Module.finrank ℝ E - 1) := by
  set n : ℕ := Module.finrank ℝ E
  let x₀ : sphere (0 : E) 1 := ⟨v, mem_sphere_zero_iff_norm.mpr hv⟩
  let W := (ℝ ∙ (x₀ : E))ᗮ
  have hW_dim : Module.finrank ℝ W = n - 1 := by
    have hv0 : (x₀ : E) ≠ 0 :=
      norm_ne_zero_iff.mp (by rw [show (x₀ : E) = v from rfl, hv]; exact one_ne_zero)
    have h := (ℝ ∙ (x₀ : E)).finrank_add_finrank_orthogonal
    rw [finrank_span_singleton hv0] at h
    change 1 + Module.finrank ℝ W = n at h
    omega
  let S : Set (sphere (0 : E) 1) := openSphericalCap v (Real.cos γ)
  have hS_meas : MeasurableSet S := (isOpen_openSphericalCap v (Real.cos γ)).measurableSet
  have : CompactSpace (sphere (0 : E) 1) := isCompact_iff_compactSpace.mp (isCompact_sphere 0 1)
  have hf_int : Integrable (S.indicator fun y : sphere (0 : E) 1 ↦ ⟪(y : E), v⟫)
      (volume : Measure E).toSphere :=
    ((continuous_subtypeVal.inner continuous_const).integrable_of_hasCompactSupport
      (.of_compactSpace _)).indicator hS_meas
  have hslice : ∀ θ : sphere (0 : W) 1,
      ∫ t in Ioo (0 : ℝ) Real.pi,
          Real.sin t ^ (n - 2) •
            (S.indicator (fun y : sphere (0 : E) 1 ↦ ⟪(y : E), v⟫) (polarSphere x₀ (θ, t))) =
        Real.sin γ ^ (n - 1) / ((n : ℝ) - 1) := fun θ ↦ by
    have hcongr : ∀ t ∈ Ioo (0 : ℝ) Real.pi,
        Real.sin t ^ (n - 2) •
            (S.indicator (fun y : sphere (0 : E) 1 ↦ ⟪(y : E), v⟫) (polarSphere x₀ (θ, t))) =
          (Iio γ).indicator (fun t ↦ Real.sin t ^ (n - 2) * Real.cos t) t := fun t ht ↦ by
      have hmem : polarSphere x₀ (θ, t) ∈ S ↔ t < γ := by
        simp only [S, mem_openSphericalCap]
        change Real.cos γ < ⟪(polarSphere x₀ (θ, t) : E), (x₀ : E)⟫ ↔ t < γ
        rw [inner_polarSphere_self x₀ θ t]
        refine ⟨fun hlt ↦ ?_, fun hlt ↦ Real.strictAntiOn_cos ⟨ht.1.le, ht.2.le⟩ hγ hlt⟩
        by_contra hge
        exact not_le_of_gt hlt
          (Real.strictAntiOn_cos.antitoneOn hγ ⟨ht.1.le, ht.2.le⟩ (not_lt.mp hge))
      by_cases htγ : t < γ
      · rw [indicator_of_mem (hmem.mpr htγ), indicator_of_mem (mem_Iio.mpr htγ),
          smul_eq_mul, show v = (x₀ : E) from rfl, inner_polarSphere_self]
      · rw [indicator_of_notMem (mt hmem.mp htγ), indicator_of_notMem htγ, smul_zero]
    have hinter : Iio γ ∩ Ioo (0 : ℝ) Real.pi = Ioo (0 : ℝ) γ := by
      ext t
      simp only [mem_inter_iff, mem_Iio, mem_Ioo]
      exact ⟨fun ⟨h1, h2, _⟩ ↦ ⟨h2, h1⟩, fun ⟨h1, h2⟩ ↦ ⟨h2, h1, lt_of_lt_of_le h2 hγ.2⟩⟩
    rw [setIntegral_congr_fun measurableSet_Ioo hcongr, integral_indicator measurableSet_Iio,
      Measure.restrict_restrict measurableSet_Iio, hinter, ← integral_Ioc_eq_integral_Ioo,
      ← intervalIntegral.integral_of_le hγ.1, integral_sin_pow_mul_cos hd]
  rw [← integral_indicator hS_meas, TauCeti.Probability.uniformSphereMeasure_def,
    integral_smul_measure, ENNReal.toReal_inv, integral_toSphere_eq_integral_polar hd x₀ hf_int,
    integral_congr_ae (ae_of_all _ hslice), integral_const, Measure.real_def, smul_eq_mul,
    toSphere_univ_toReal_eq_unitSphereArea (F := E),
    toSphere_univ_toReal_eq_unitSphereArea (F := W), hW_dim, unitSphereAreaRatio_def]
  ring

private lemma integral_sphericalCapExtremalData_mul_inner_orth (v : E) (γ : ℝ) {w : E}
    (hvw : ⟪v, w⟫ = 0) :
    ∫ y : sphere (0 : E) 1, sphericalCapExtremalData v γ y * ⟪(y : E), w⟫
        ∂TauCeti.Probability.uniformSphereMeasure E = 0 := by
  set μ := TauCeti.Probability.uniformSphereMeasure E
  let R : E ≃ₗᵢ[ℝ] E := (ℝ ∙ w)ᗮ.reflection
  have hRv : R v = v := Submodule.reflection_mem_subspace_eq_self
    (Submodule.mem_orthogonal_singleton_iff_inner_left.mpr hvw)
  have hRw : R w = -w := Submodule.reflection_orthogonalComplement_singleton_eq_neg w
  let e : sphere (0 : E) 1 ≃ₜ sphere (0 : E) 1 :=
    { toFun := Subtype.map R fun y hy ↦ by simpa using hy
      invFun := Subtype.map R.symm fun y hy ↦ by simpa using hy
      left_inv y := Subtype.ext (R.symm_apply_apply y)
      right_inv y := Subtype.ext (R.apply_symm_apply y)
      continuous_toFun := R.continuous.subtype_map _
      continuous_invFun := R.symm.continuous.subtype_map _ }
  have hmap : μ.map e.toMeasurableEquiv = μ := R.map_uniformSphereMeasure
  have hcap : ∀ y : sphere (0 : E) 1,
      sphericalCapExtremalData v γ (e y) = sphericalCapExtremalData v γ y := fun y ↦ by
    have hmem : e y ∈ openSphericalCap v (Real.cos γ) ↔ y ∈ openSphericalCap v (Real.cos γ) := by
      simp only [mem_openSphericalCap]
      change Real.cos γ < ⟪R (y : E), v⟫ ↔ Real.cos γ < ⟪(y : E), v⟫
      rw [← hRv, R.inner_map_map, hRv]
    by_cases hy : y ∈ openSphericalCap v (Real.cos γ)
    · rw [sphericalCapExtremalData_of_mem (hmem.mpr hy), sphericalCapExtremalData_of_mem hy]
    · rw [sphericalCapExtremalData_of_notMem (mt hmem.mp hy), sphericalCapExtremalData_of_notMem hy]
  have hinner : ∀ y : sphere (0 : E) 1, ⟪(e y : E), w⟫ = -⟪(y : E), w⟫ := fun y ↦ by
    calc ⟪(e y : E), w⟫ = ⟪R (y : E), R (R w)⟫ := by
          change ⟪R (y : E), w⟫ = _; rw [Submodule.reflection_reflection]
      _ = ⟪(y : E), R w⟫ := R.inner_map_map (y : E) (R w)
      _ = -⟪(y : E), w⟫ := by rw [hRw, inner_neg_right]
  set I := ∫ y : sphere (0 : E) 1, sphericalCapExtremalData v γ y * ⟪(y : E), w⟫ ∂μ
  have hneg : I = -I := by
    calc I = ∫ y : sphere (0 : E) 1, sphericalCapExtremalData v γ y * ⟪(y : E), w⟫
            ∂(μ.map e.toMeasurableEquiv) := by rw [hmap]
      _ = ∫ y : sphere (0 : E) 1,
            sphericalCapExtremalData v γ (e y) * ⟪(e y : E), w⟫ ∂μ :=
          integral_map_equiv e.toMeasurableEquiv _
      _ = ∫ y : sphere (0 : E) 1,
            -(sphericalCapExtremalData v γ y * ⟪(y : E), w⟫) ∂μ := by
          refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
          dsimp only
          rw [hcap y, hinner y, mul_neg]
      _ = -I := integral_neg _
  linarith

/-- Exact gradient at the origin of the spherical-cap extremal function: in dimension `dim E ≥ 2`,
for `‖v‖ = 1` and `γ ∈ [0, π]`,
`gradient (genPoissonCapExtremal α β v γ) 0 = genPoissonOriginGradBound (dim E) γ β • v`. -/
theorem gradient_genPoissonCapExtremal_zero (hd : 2 ≤ Module.finrank ℝ E) (α β : ℝ)
    {v : E} (hv : ‖v‖ = 1) {γ : ℝ} (hγ : γ ∈ Icc 0 Real.pi) :
    gradient (genPoissonCapExtremal α β v γ) 0 =
      genPoissonOriginGradBound (Module.finrank ℝ E) γ β • v := by
  set μ := TauCeti.Probability.uniformSphereMeasure E
  let S : Set (sphere (0 : E) 1) := openSphericalCap v (Real.cos γ)
  have hS : MeasurableSet S := (isOpen_openSphericalCap v (Real.cos γ)).measurableSet
  have hg_int := integrable_sphericalCapExtremalData v γ
  have hinner_int : Integrable (fun y : sphere (0 : E) 1 ↦ ⟪(y : E), v⟫) μ :=
    Integrable.of_bound (continuous_subtypeVal.inner continuous_const).aestronglyMeasurable 1
      (ae_of_all _ fun y ↦ by
        rw [Real.norm_eq_abs]
        simpa only [norm_eq_of_mem_sphere, hv, mul_one] using abs_real_inner_le_norm (y : E) v)
  have hmean_zero : ∫ y : sphere (0 : E) 1, ⟪(y : E), v⟫ ∂μ = 0 := by
    have hcoe_int : Integrable (fun y : sphere (0 : E) 1 ↦ (y : E)) μ := by
      simpa only [one_smul] using
        integrable_smul_coe_uniformSphereMeasure (E := E) (integrable_const (1 : ℝ))
    calc ∫ y : sphere (0 : E) 1, ⟪(y : E), v⟫ ∂μ
        = ∫ y : sphere (0 : E) 1, innerSL ℝ v (y : E) ∂μ :=
          integral_congr_ae (ae_of_all _ fun y ↦ real_inner_comm v (y : E))
      _ = innerSL ℝ v (∫ y : sphere (0 : E) 1, (y : E) ∂μ) :=
          (innerSL ℝ v).integral_comp_comm hcoe_int
      _ = 0 := by rw [TauCeti.Probability.integral_coe_uniformSphereMeasure, map_zero]
  have hpoint : (fun y : sphere (0 : E) 1 ↦ sphericalCapExtremalData v γ y * ⟪(y : E), v⟫) =
      fun y : sphere (0 : E) 1 ↦
        2 * S.indicator (fun z : sphere (0 : E) 1 ↦ ⟪(z : E), v⟫) y - ⟪(y : E), v⟫ := by
    ext y
    by_cases hy : y ∈ S
    · rw [sphericalCapExtremalData_of_mem hy, indicator_of_mem hy]; ring
    · rw [sphericalCapExtremalData_of_notMem hy, indicator_of_notMem hy]; ring
  have hgrad_v : ⟪gradient (genPoissonCapExtremal α β v γ) 0, v⟫ =
      genPoissonOriginGradBound (Module.finrank ℝ E) γ β := by
    rw [genPoissonCapExtremal_def, inner_gradient_genPoissonIntegral_zero α β hg_int v, hpoint,
      integral_sub ((hinner_int.indicator hS).const_mul 2) hinner_int, integral_const_mul,
      integral_indicator hS, hmean_zero, sub_zero,
      integral_inner_openSphericalCap_uniformSphereMeasure hd hv hγ,
      genPoissonOriginGradBound_eq_unitSphereAreaRatio hd]
    ring
  refine ext_inner_right ℝ fun u ↦ ?_
  let w : E := u - ⟪v, u⟫ • v
  have hvw : ⟪v, w⟫ = 0 := by
    rw [inner_sub_right, real_inner_smul_right, real_inner_self_eq_norm_sq, hv, one_pow, mul_one,
      sub_self]
  have hgrad_w : ⟪gradient (genPoissonCapExtremal α β v γ) 0, w⟫ = 0 := by
    rw [genPoissonCapExtremal_def, inner_gradient_genPoissonIntegral_zero α β hg_int w,
      integral_sphericalCapExtremalData_mul_inner_orth v γ hvw, mul_zero]
  have hu : u = ⟪v, u⟫ • v + w := by simp [w]
  rw [hu, inner_add_right, real_inner_smul_right, hgrad_v, hgrad_w, add_zero,
    inner_add_right, real_inner_smul_left, real_inner_smul_right, real_inner_self_eq_norm_sq,
    hv, one_pow, mul_one, real_inner_smul_left, hvw, mul_zero, add_zero, mul_comm]

/-- Exact norm of the gradient at the origin of `InnerProductSpace.genPoissonCapExtremal`: for
`2 ≤ Module.finrank ℝ E`, `‖v‖ = 1`, `γ ∈ [0, π]`, and `0 ≤ β`,
`‖gradient (genPoissonCapExtremal α β v γ) 0‖ = genPoissonOriginGradBound (dim E) γ β`. -/
theorem norm_gradient_genPoissonCapExtremal_zero (hd : 2 ≤ Module.finrank ℝ E) (α β : ℝ)
    {v : E} (hv : ‖v‖ = 1) {γ : ℝ} (hγ : γ ∈ Icc 0 Real.pi) (hβ : 0 ≤ β) :
    ‖gradient (genPoissonCapExtremal α β v γ) 0‖ =
      genPoissonOriginGradBound (Module.finrank ℝ E) γ β := by
  rw [gradient_genPoissonCapExtremal_zero hd α β hv hγ, norm_smul, hv, mul_one,
    Real.norm_of_nonneg (genPoissonOriginGradBound_nonneg _ hγ hβ)]

/-- Strict interior range of `InnerProductSpace.genPoissonCapExtremal`: whenever `‖v‖ = 1`,
`γ ∈ (0, π)`, `x ∈ Metric.ball (0 : E) 1`, and `genPoissonKernel α β x` has mass `1` against
`TauCeti.Probability.uniformSphereMeasure E`, `genPoissonCapExtremal α β v γ x ∈ (-1, 1)`. -/
theorem genPoissonCapExtremal_mem_Ioo_of_integral_eq_one (α β : ℝ) {v : E} (hv : ‖v‖ = 1)
    {γ : ℝ} (hγ : γ ∈ Ioo 0 Real.pi) {x : E} (hx : x ∈ ball (0 : E) 1)
    (hint : ∫ y : sphere (0 : E) 1, genPoissonKernel α β x (y : E)
      ∂TauCeti.Probability.uniformSphereMeasure E = 1) :
    genPoissonCapExtremal α β v γ x ∈ Ioo (-1 : ℝ) 1 := by
  set μ := TauCeti.Probability.uniformSphereMeasure E
  let K : sphere (0 : E) 1 → ℝ := fun y ↦ genPoissonKernel α β x (y : E)
  let S : Set (sphere (0 : E) 1) := openSphericalCap v (Real.cos γ)
  have hS_open : IsOpen S := isOpen_openSphericalCap v (Real.cos γ)
  have hS_meas : MeasurableSet S := hS_open.measurableSet
  let yPos : sphere (0 : E) 1 := ⟨v, mem_sphere_zero_iff_norm.mpr hv⟩
  let yNeg : sphere (0 : E) 1 := ⟨-v, by rw [mem_sphere_zero_iff_norm, norm_neg, hv]⟩
  have hcos_lt : Real.cos γ < 1 := by
    rw [← Real.cos_zero]
    exact Real.strictAntiOn_cos ⟨le_rfl, Real.pi_pos.le⟩ ⟨hγ.1.le, hγ.2.le⟩ hγ.1
  have hneg_lt_cos : -1 < Real.cos γ := by
    rw [← Real.cos_pi]
    exact Real.strictAntiOn_cos ⟨hγ.1.le, hγ.2.le⟩ ⟨Real.pi_pos.le, le_rfl⟩ hγ.2
  have hyPos : yPos ∈ S := by
    rw [mem_openSphericalCap]
    change Real.cos γ < ⟪v, v⟫
    rwa [real_inner_self_eq_norm_sq, hv, one_pow]
  let U : Set (sphere (0 : E) 1) := openSphericalCap (-v) (-Real.cos γ)
  have hyNeg : yNeg ∈ U := by
    rw [mem_openSphericalCap]
    change -Real.cos γ < ⟪-v, -v⟫
    rw [inner_neg_left, inner_neg_right, neg_neg, real_inner_self_eq_norm_sq, hv, one_pow]
    linarith
  have hU_sub : U ⊆ Sᶜ := by
    rw [compl_openSphericalCap]
    exact openSphericalCap_subset_closedSphericalCap (-v) (-Real.cos γ)
  have hμS_pos : 0 < μ S :=
    ((Measure.mem_support_iff_forall yPos).mp (by simp [μ])) S (hS_open.mem_nhds hyPos)
  have hμSc_pos : 0 < μ Sᶜ :=
    ((Measure.mem_support_iff_forall yNeg).mp (by simp [μ])) Sᶜ
      (Filter.mem_of_superset ((isOpen_openSphericalCap (-v) (-Real.cos γ)).mem_nhds hyNeg) hU_sub)
  have : CompactSpace (sphere (0 : E) 1) := isCompact_iff_compactSpace.mp (isCompact_sphere 0 1)
  have hK_cont : Continuous K := continuous_genPoissonKernel_on_sphere α β hx
  have hK_int : Integrable K μ := hK_cont.integrable_of_hasCompactSupport (.of_compactSpace K)
  obtain ⟨y₀, _, hy₀_min⟩ :=
    isCompact_univ.exists_isMinOn ⟨yPos, mem_univ yPos⟩ hK_cont.continuousOn
  have hm_pos : 0 < K y₀ := genPoissonKernel_pos α β hx y₀.property
  have hpos_int : ∀ {T : Set (sphere (0 : E) 1)}, 0 < μ T → 0 < ∫ y in T, K y ∂μ :=
    fun {T} hT_pos ↦ by
      have hT_real : 0 < μ.real T := ENNReal.toReal_pos hT_pos.ne' (measure_ne_top μ T)
      have hle : ∫ _y in T, K y₀ ∂μ ≤ ∫ y in T, K y ∂μ :=
        integral_mono (integrable_const _) hK_int.integrableOn fun y ↦ hy₀_min (mem_univ y)
      rw [setIntegral_const, smul_eq_mul] at hle
      exact (mul_pos hT_real hm_pos).trans_le hle
  have hI₁ : 0 < ∫ y in S, K y ∂μ := hpos_int hμS_pos
  have hI₂ : 0 < ∫ y in Sᶜ, K y ∂μ := hpos_int hμSc_pos
  have hsum : (∫ y in S, K y ∂μ) + (∫ y in Sᶜ, K y ∂μ) = 1 :=
    (integral_add_compl hS_meas hK_int).trans hint
  have hdiff : genPoissonCapExtremal α β v γ x =
      (∫ y in S, K y ∂μ) - (∫ y in Sᶜ, K y ∂μ) := by
    rw [genPoissonCapExtremal_def, genPoissonIntegral_def, sphericalCapExtremalData_def]
    change ∫ y : sphere (0 : E) 1,
        K y * (S.indicator (fun _ ↦ (1 : ℝ)) y - Sᶜ.indicator (fun _ ↦ (1 : ℝ)) y) ∂μ = _
    have hpt : (fun y : sphere (0 : E) 1 ↦
        K y * (S.indicator (fun _ ↦ (1 : ℝ)) y - Sᶜ.indicator (fun _ ↦ (1 : ℝ)) y)) =
        fun y ↦ S.indicator K y - Sᶜ.indicator K y := by
      ext y
      by_cases hy : y ∈ S
      · have hnc : y ∉ Sᶜ := fun hc ↦ hc hy
        simp [hy, hnc]
      · have hc : y ∈ Sᶜ := hy
        simp [hy, hc]
    rw [hpt, integral_sub (hK_int.indicator hS_meas) (hK_int.indicator hS_meas.compl),
      integral_indicator hS_meas, integral_indicator hS_meas.compl]
  rw [hdiff]
  exact ⟨by linarith, by linarith⟩

end CapExtremal

/-! ### Sharp Origin Gradient Inequality and Supremum Attainment -/

section SharpOriginBound

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- In positive dimension `1 ≤ Module.finrank ℝ E`, a.e.-measurable boundary data taking values a.e.
in `[-1, 1]` has generalized `(α, β)`-Poisson origin value in `[-1, 1]`. -/
theorem genPoissonIntegral_zero_mem_Icc_of_ae (hd : 1 ≤ Module.finrank ℝ E) (α β : ℝ)
    {f : sphere (0 : E) 1 → ℝ}
    (hf : AEStronglyMeasurable f (TauCeti.Probability.uniformSphereMeasure E))
    (hbdd : ∀ᵐ y ∂TauCeti.Probability.uniformSphereMeasure E, f y ∈ Icc (-1 : ℝ) 1) :
    genPoissonIntegral α β f 0 ∈ Icc (-1 : ℝ) 1 := by
  have : Nontrivial E := Module.nontrivial_of_finrank_pos (R := ℝ) (by omega)
  set μ := TauCeti.Probability.uniformSphereMeasure E
  have hf_int : Integrable f μ :=
    Integrable.of_bound hf 1 (hbdd.mono fun _ hy ↦ by rw [Real.norm_eq_abs]; exact abs_le.mpr hy)
  rw [genPoissonIntegral_zero_left]
  refine ⟨?_, ?_⟩
  · have h := integral_mono_ae (integrable_const (-1 : ℝ)) hf_int (hbdd.mono fun _ hy ↦ hy.1)
    simpa only [integral_const, probReal_univ, one_smul] using h
  · have h := integral_mono_ae hf_int (integrable_const (1 : ℝ)) (hbdd.mono fun _ hy ↦ hy.2)
    simpa only [integral_const, probReal_univ, one_smul] using h

/-- In positive dimension `1 ≤ Module.finrank ℝ E`, measurable boundary data taking values in
`[-1, 1]` has generalized `(α, β)`-Poisson origin value in `[-1, 1]`. -/
theorem genPoissonIntegral_zero_mem_Icc (hd : 1 ≤ Module.finrank ℝ E) (α β : ℝ)
    {f : sphere (0 : E) 1 → ℝ}
    (hf : AEStronglyMeasurable f (TauCeti.Probability.uniformSphereMeasure E))
    (hbdd : ∀ y, f y ∈ Icc (-1 : ℝ) 1) :
    genPoissonIntegral α β f 0 ∈ Icc (-1 : ℝ) 1 :=
  genPoissonIntegral_zero_mem_Icc_of_ae hd α β hf (ae_of_all _ hbdd)

/-- Colatitude angle specification at the origin: for `2 ≤ Module.finrank ℝ E` and a.e.-measurable
boundary data `f` valued a.e. in `[-1, 1]`, the angle
`γ = Metric.sphericalCapAngle (dim E) (genPoissonIntegral α β f 0)` lies in `[0, π]` and satisfies
`normalizedSphericalCapArea (dim E) γ = (1 + genPoissonIntegral α β f 0) / 2`. -/
theorem sphericalCapAngle_genPoissonIntegral_zero_spec (hd : 2 ≤ Module.finrank ℝ E) (α β : ℝ)
    {f : sphere (0 : E) 1 → ℝ}
    (hf : AEStronglyMeasurable f (TauCeti.Probability.uniformSphereMeasure E))
    (hbdd : ∀ᵐ y ∂TauCeti.Probability.uniformSphereMeasure E, f y ∈ Icc (-1 : ℝ) 1) :
    sphericalCapAngle (Module.finrank ℝ E) (genPoissonIntegral α β f 0) ∈ Icc 0 Real.pi ∧
      normalizedSphericalCapArea (Module.finrank ℝ E)
          (sphericalCapAngle (Module.finrank ℝ E) (genPoissonIntegral α β f 0)) =
        (1 + genPoissonIntegral α β f 0) / 2 := by
  have hh0 := genPoissonIntegral_zero_mem_Icc_of_ae (by omega) α β hf hbdd
  exact ⟨sphericalCapAngle_mem_Icc hd hh0, normalizedSphericalCapArea_sphericalCapAngle hd hh0⟩

/-- **Burgeth–Khalfallah–Mateljević–Mhamdi sharp origin gradient bound (a.e. form).** In dimension
`dim E ≥ 2`, for `0 ≤ β` and any a.e.-measurable `f : Metric.sphere (0 : E) 1 → ℝ` valued a.e. in
`[-1, 1]`, let `h = genPoissonIntegral α β f` and `γ = sphericalCapAngle (dim E) (h 0)`. Then
`‖gradient h 0‖ ≤ genPoissonOriginGradBound (dim E) γ β`. -/
theorem norm_gradient_genPoissonIntegral_zero_le_of_ae (hd : 2 ≤ Module.finrank ℝ E) (α : ℝ)
    {β : ℝ} (hβ : 0 ≤ β) {f : sphere (0 : E) 1 → ℝ}
    (hf : AEStronglyMeasurable f (TauCeti.Probability.uniformSphereMeasure E))
    (hbdd : ∀ᵐ y ∂TauCeti.Probability.uniformSphereMeasure E, f y ∈ Icc (-1 : ℝ) 1) :
    ‖gradient (genPoissonIntegral α β f) 0‖ ≤
      genPoissonOriginGradBound (Module.finrank ℝ E)
        (sphericalCapAngle (Module.finrank ℝ E) (genPoissonIntegral α β f 0)) β := by
  set μ := TauCeti.Probability.uniformSphereMeasure E
  set n := Module.finrank ℝ E
  set h := genPoissonIntegral α β f
  set γ := sphericalCapAngle n (h 0)
  obtain ⟨hγ, harea⟩ := sphericalCapAngle_genPoissonIntegral_zero_spec hd α β hf hbdd
  rcases eq_or_ne (gradient h 0) 0 with hg0 | hg0
  · rw [hg0, norm_zero]
    exact genPoissonOriginGradBound_nonneg n hγ hβ
  · let v : E := ‖gradient h 0‖⁻¹ • gradient h 0
    have hgnorm_ne : ‖gradient h 0‖ ≠ 0 := norm_ne_zero_iff.mpr hg0
    have hv : ‖v‖ = 1 := by
      rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hgnorm_ne]
    have hgv : ⟪gradient h 0, v⟫ = ‖gradient h 0‖ := by
      dsimp only [v]
      rw [real_inner_smul_right, real_inner_self_eq_norm_sq, sq, ← mul_assoc,
        inv_mul_cancel₀ hgnorm_ne, one_mul]
    have hf_int : Integrable f μ :=
      Integrable.of_bound hf 1 (hbdd.mono fun _ hy ↦ by rw [Real.norm_eq_abs]; exact abs_le.mpr hy)
    let g₀ := sphericalCapExtremalData v γ
    have hg₀_int : Integrable g₀ μ := integrable_sphericalCapExtremalData v γ
    have hmean_eq : ∫ y : sphere (0 : E) 1, (g₀ y - f y) ∂μ = 0 := by
      rw [integral_sub hg₀_int hf_int, ← genPoissonIntegral_zero_left α β g₀,
        ← genPoissonCapExtremal_def, genPoissonCapExtremal_zero hd α β hv hγ, harea,
        ← genPoissonIntegral_zero_left α β f]
      ring
    have hnp_ae : ∀ᵐ y ∂μ, 0 ≤ (g₀ y - f y) * (⟪(y : E), v⟫ - Real.cos γ) :=
      hbdd.mono fun y hy ↦ by
        dsimp only [g₀]
        by_cases hcap : y ∈ openSphericalCap v (Real.cos γ)
        · have h1 : 0 ≤ sphericalCapExtremalData v γ y - f y := by
            rw [sphericalCapExtremalData_of_mem hcap]; linarith [hy.2]
          have h2 : 0 ≤ ⟪(y : E), v⟫ - Real.cos γ := by
            linarith [mem_openSphericalCap.mp hcap]
          exact mul_nonneg h1 h2
        · have h1 : sphericalCapExtremalData v γ y - f y ≤ 0 := by
            rw [sphericalCapExtremalData_of_notMem hcap]; linarith [hy.1]
          have h2 : ⟪(y : E), v⟫ - Real.cos γ ≤ 0 := by
            have hle : ⟪(y : E), v⟫ ≤ Real.cos γ := not_lt.mp (mt mem_openSphericalCap.mpr hcap)
            linarith
          exact mul_nonneg_of_nonpos_of_nonpos h1 h2
    have hinner_bdd : ∀ (u : sphere (0 : E) 1 → ℝ), Integrable u μ →
        Integrable (fun y : sphere (0 : E) 1 ↦ u y * ⟪(y : E), v⟫) μ := fun u hu ↦ by
      have hcont : Continuous (fun y : sphere (0 : E) 1 ↦ ⟪(y : E), v⟫) :=
        continuous_subtypeVal.inner continuous_const
      have hprod : Integrable (fun y : sphere (0 : E) 1 ↦ ⟪(y : E), v⟫ * u y) μ := by
        refine hu.bdd_mul (c := 1) hcont.aestronglyMeasurable (ae_of_all _ fun y ↦ ?_)
        rw [Real.norm_eq_abs]
        simpa only [norm_eq_of_mem_sphere, hv, mul_one] using abs_real_inner_le_norm (y : E) v
      simpa only [mul_comm] using hprod
    have hint_g₀v := hinner_bdd g₀ hg₀_int
    have hint_fv := hinner_bdd f hf_int
    have hint_diff : Integrable (fun y : sphere (0 : E) 1 ↦ (g₀ y - f y) * Real.cos γ) μ :=
      (hg₀_int.sub hf_int).mul_const (Real.cos γ)
    have hnp_int : 0 ≤ ∫ y : sphere (0 : E) 1,
        (g₀ y - f y) * (⟪(y : E), v⟫ - Real.cos γ) ∂μ :=
      integral_nonneg_of_ae hnp_ae
    have hsplit : ∫ y : sphere (0 : E) 1, (g₀ y - f y) * (⟪(y : E), v⟫ - Real.cos γ) ∂μ =
        (∫ y : sphere (0 : E) 1, g₀ y * ⟪(y : E), v⟫ ∂μ) -
          (∫ y : sphere (0 : E) 1, f y * ⟪(y : E), v⟫ ∂μ) := by
      let d : sphere (0 : E) 1 → ℝ := fun y ↦ g₀ y * ⟪(y : E), v⟫ - f y * ⟪(y : E), v⟫
      have hd_int : Integrable d μ := hint_g₀v.sub hint_fv
      have hexpand : ∀ y : sphere (0 : E) 1,
          (g₀ y - f y) * (⟪(y : E), v⟫ - Real.cos γ) = d y - (g₀ y - f y) * Real.cos γ :=
        fun y ↦ by dsimp only [d]; ring
      rw [integral_congr_ae (ae_of_all _ hexpand), integral_sub hd_int hint_diff]
      dsimp only [d]
      rw [integral_sub hint_g₀v hint_fv, integral_mul_const, hmean_eq, zero_mul, sub_zero]
    have hmom_le : ∫ y : sphere (0 : E) 1, f y * ⟪(y : E), v⟫ ∂μ ≤
        ∫ y : sphere (0 : E) 1, g₀ y * ⟪(y : E), v⟫ ∂μ := by linarith
    have hmul_le := mul_le_mul_of_nonneg_left hmom_le (mul_nonneg zero_le_two hβ)
    rw [← inner_gradient_genPoissonIntegral_zero α β hf_int v, hgv,
      ← inner_gradient_genPoissonIntegral_zero α β hg₀_int v, ← genPoissonCapExtremal_def,
      gradient_genPoissonCapExtremal_zero hd α β hv hγ, real_inner_smul_left,
      real_inner_self_eq_norm_sq, hv, one_pow, mul_one] at hmul_le
    exact hmul_le

/-- **Burgeth–Khalfallah–Mateljević–Mhamdi sharp origin gradient bound.** In dimension
`dim E ≥ 2`, for `0 ≤ β` and any a.e.-measurable `f : Metric.sphere (0 : E) 1 → ℝ` with
`∀ y, f y ∈ [-1, 1]`, let `h = genPoissonIntegral α β f` and
`γ = sphericalCapAngle (dim E) (h 0)`. Then
`‖gradient h 0‖ ≤ genPoissonOriginGradBound (dim E) γ β`. -/
theorem norm_gradient_genPoissonIntegral_zero_le (hd : 2 ≤ Module.finrank ℝ E) (α : ℝ)
    {β : ℝ} (hβ : 0 ≤ β) {f : sphere (0 : E) 1 → ℝ}
    (hf : AEStronglyMeasurable f (TauCeti.Probability.uniformSphereMeasure E))
    (hbdd : ∀ y, f y ∈ Icc (-1 : ℝ) 1) :
    ‖gradient (genPoissonIntegral α β f) 0‖ ≤
      genPoissonOriginGradBound (Module.finrank ℝ E)
        (sphericalCapAngle (Module.finrank ℝ E) (genPoissonIntegral α β f 0)) β :=
  norm_gradient_genPoissonIntegral_zero_le_of_ae hd α hβ hf (ae_of_all _ hbdd)

/-- Convenience wrapper for `InnerProductSpace.norm_gradient_genPoissonIntegral_zero_le` under
Borel measurability `Measurable f`. -/
theorem norm_gradient_genPoissonIntegral_zero_le_of_measurable (hd : 2 ≤ Module.finrank ℝ E)
    (α : ℝ) {β : ℝ} (hβ : 0 ≤ β) {f : sphere (0 : E) 1 → ℝ} (hf : Measurable f)
    (hbdd : ∀ y, f y ∈ Icc (-1 : ℝ) 1) :
    ‖gradient (genPoissonIntegral α β f) 0‖ ≤
      genPoissonOriginGradBound (Module.finrank ℝ E)
        (sphericalCapAngle (Module.finrank ℝ E) (genPoissonIntegral α β f 0)) β :=
  norm_gradient_genPoissonIntegral_zero_le hd α hβ hf.aestronglyMeasurable hbdd

/-- Convenience wrapper for `InnerProductSpace.norm_gradient_genPoissonIntegral_zero_le_of_ae` under
integrability `Integrable f (uniformSphereMeasure E)`. -/
theorem norm_gradient_genPoissonIntegral_zero_le_of_integrable (hd : 2 ≤ Module.finrank ℝ E)
    (α : ℝ) {β : ℝ} (hβ : 0 ≤ β) {f : sphere (0 : E) 1 → ℝ}
    (hf : Integrable f (TauCeti.Probability.uniformSphereMeasure E))
    (hbdd : ∀ᵐ y ∂TauCeti.Probability.uniformSphereMeasure E, f y ∈ Icc (-1 : ℝ) 1) :
    ‖gradient (genPoissonIntegral α β f) 0‖ ≤
      genPoissonOriginGradBound (Module.finrank ℝ E)
        (sphericalCapAngle (Module.finrank ℝ E) (genPoissonIntegral α β f 0)) β :=
  norm_gradient_genPoissonIntegral_zero_le_of_ae hd α hβ hf.aestronglyMeasurable hbdd

/-- **Supremum attainment (`IsGreatest`) for the origin gradient norm.** In dimension `dim E ≥ 2`,
for `0 ≤ β` and any prescribed origin value `a ∈ [-1, 1]`, the bound
`genPoissonOriginGradBound (dim E) (sphericalCapAngle (dim E) a) β` is the greatest value of
`‖gradient (genPoissonIntegral α β f) 0‖` over all measurable `f : Metric.sphere (0 : E) 1 → ℝ`
taking values in `[-1, 1]` with `genPoissonIntegral α β f 0 = a`. -/
theorem isGreatest_norm_gradient_genPoissonIntegral_zero (hd : 2 ≤ Module.finrank ℝ E) (α : ℝ)
    {β : ℝ} (hβ : 0 ≤ β) {a : ℝ} (ha : a ∈ Icc (-1 : ℝ) 1) :
    IsGreatest
      ((fun f : sphere (0 : E) 1 → ℝ ↦ ‖gradient (genPoissonIntegral α β f) 0‖) ''
        {f | Measurable f ∧ (∀ y, f y ∈ Icc (-1 : ℝ) 1) ∧ genPoissonIntegral α β f 0 = a})
      (genPoissonOriginGradBound (Module.finrank ℝ E)
        (sphericalCapAngle (Module.finrank ℝ E) a) β) := by
  have : Nontrivial E := Module.nontrivial_of_finrank_pos (R := ℝ) (by omega)
  obtain ⟨v, hv⟩ := exists_norm_eq E zero_le_one
  set n := Module.finrank ℝ E
  set γ := sphericalCapAngle n a
  have hγ : γ ∈ Icc 0 Real.pi := sphericalCapAngle_mem_Icc hd ha
  refine ⟨⟨sphericalCapExtremalData v γ,
    ⟨measurable_sphericalCapExtremalData v γ, sphericalCapExtremalData_mem_Icc v γ, ?_⟩,
    norm_gradient_genPoissonCapExtremal_zero hd α β hv hγ hβ⟩, ?_⟩
  · rw [← genPoissonCapExtremal_def, genPoissonCapExtremal_zero hd α β hv hγ,
      normalizedSphericalCapArea_sphericalCapAngle hd ha]
    ring
  · rintro _ ⟨f, ⟨hf_meas, hf_bdd, hf_zero⟩, rfl⟩
    simpa only [hf_zero] using
      norm_gradient_genPoissonIntegral_zero_le_of_measurable hd α hβ hf_meas hf_bdd

/-- Conditional supremum form of
`InnerProductSpace.isGreatest_norm_gradient_genPoissonIntegral_zero`. -/
theorem csSup_norm_gradient_genPoissonIntegral_zero (hd : 2 ≤ Module.finrank ℝ E) (α : ℝ)
    {β : ℝ} (hβ : 0 ≤ β) {a : ℝ} (ha : a ∈ Icc (-1 : ℝ) 1) :
    sSup ((fun f : sphere (0 : E) 1 → ℝ ↦ ‖gradient (genPoissonIntegral α β f) 0‖) ''
        {f | Measurable f ∧ (∀ y, f y ∈ Icc (-1 : ℝ) 1) ∧ genPoissonIntegral α β f 0 = a}) =
      genPoissonOriginGradBound (Module.finrank ℝ E)
        (sphericalCapAngle (Module.finrank ℝ E) a) β :=
  (isGreatest_norm_gradient_genPoissonIntegral_zero hd α hβ ha).csSup_eq

end SharpOriginBound

/-- Euclidean specialization of `InnerProductSpace.norm_gradient_genPoissonIntegral_zero_le` on
`EuclideanSpace ℝ (Fin n)` for `2 ≤ n`. -/
theorem norm_gradient_genPoissonIntegral_zero_euclideanSpace_le {n : ℕ} (hn : 2 ≤ n) (α : ℝ)
    {β : ℝ} (hβ : 0 ≤ β) {f : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 → ℝ}
    (hf : AEStronglyMeasurable f
      (TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin n))))
    (hbdd : ∀ y, f y ∈ Icc (-1 : ℝ) 1) :
    ‖gradient (genPoissonIntegral α β f) 0‖ ≤
      genPoissonOriginGradBound n
        (sphericalCapAngle n (genPoissonIntegral α β f 0)) β := by
  simpa only [finrank_euclideanSpace_fin] using
    norm_gradient_genPoissonIntegral_zero_le
      (E := EuclideanSpace ℝ (Fin n)) (by simpa using hn) α hβ hf hbdd

/-! ### Normalized Small-Cap Origin Ratio `C_n(γ)` -/

/-- Normalized spherical-cap origin ratio `C_n(γ)`, defined as
`sin γ ^ (n - 1) / ((n - 1) * sphericalCapSineIntegral n γ * (1 - normalizedSphericalCapArea n γ))`,
governing the small-cap asymptotics of `InnerProductSpace.genPoissonOriginGradBound`. -/
def sphericalCapOriginRatio (n : ℕ) (γ : ℝ) : ℝ :=
  Real.sin γ ^ (n - 1) /
    (((n : ℝ) - 1) * sphericalCapSineIntegral n γ * (1 - normalizedSphericalCapArea n γ))

/-- Definitional unfolding of `InnerProductSpace.sphericalCapOriginRatio`. -/
theorem sphericalCapOriginRatio_def (n : ℕ) (γ : ℝ) :
    sphericalCapOriginRatio n γ =
      Real.sin γ ^ (n - 1) /
        (((n : ℝ) - 1) * sphericalCapSineIntegral n γ * (1 - normalizedSphericalCapArea n γ)) := by
  rfl

private lemma sphericalCapSineIntegral_pos {n : ℕ} (hn : 2 ≤ n) {γ : ℝ} (hγ : γ ∈ Ioo 0 Real.pi) :
    0 < sphericalCapSineIntegral n γ := by
  have hpos : 0 < normalizedSphericalCapArea n γ := by
    rw [← normalizedSphericalCapArea_zero n]
    exact strictMonoOn_normalizedSphericalCapArea hn ⟨le_rfl, Real.pi_pos.le⟩
      ⟨hγ.1.le, hγ.2.le⟩ hγ.1
  rw [normalizedSphericalCapArea_def] at hpos
  exact pos_of_mul_pos_right hpos (unitSphereAreaRatio_nonneg n)

private lemma one_sub_normalizedSphericalCapArea_pos {n : ℕ} (hn : 2 ≤ n) {γ : ℝ}
    (hγ : γ ∈ Ioo 0 Real.pi) :
    0 < 1 - normalizedSphericalCapArea n γ := by
  have hlt : normalizedSphericalCapArea n γ < 1 := by
    rw [← normalizedSphericalCapArea_pi hn]
    exact strictMonoOn_normalizedSphericalCapArea hn ⟨hγ.1.le, hγ.2.le⟩
      ⟨Real.pi_pos.le, le_rfl⟩ hγ.2
  linarith

/-- For `n ≥ 2` and `γ ∈ (0, π)`, `InnerProductSpace.sphericalCapOriginRatio n γ` is strictly
positive. -/
theorem sphericalCapOriginRatio_pos {n : ℕ} (hn : 2 ≤ n) {γ : ℝ} (hγ : γ ∈ Ioo 0 Real.pi) :
    0 < sphericalCapOriginRatio n γ := by
  have hn1 : (0 : ℝ) < (n : ℝ) - 1 := sub_pos.mpr (by exact_mod_cast (show 1 < n by omega))
  rw [sphericalCapOriginRatio_def]
  exact div_pos (pow_pos (Real.sin_pos_of_pos_of_lt_pi hγ.1 hγ.2) _)
    (mul_pos (mul_pos hn1 (sphericalCapSineIntegral_pos hn hγ))
      (one_sub_normalizedSphericalCapArea_pos hn hγ))

/-- Factorization of `InnerProductSpace.genPoissonOriginGradBound` via
`InnerProductSpace.sphericalCapOriginRatio`: for `2 ≤ n`, `γ ∈ (0, π)`, and
`a = 2 * normalizedSphericalCapArea n γ - 1`,
`genPoissonOriginGradBound n γ β = β * sphericalCapOriginRatio n γ * (1 - a ^ 2)`. -/
theorem genPoissonOriginGradBound_eq_mul_sphericalCapOriginRatio {n : ℕ} (hn : 2 ≤ n)
    {γ : ℝ} (hγ : γ ∈ Ioo 0 Real.pi) (β : ℝ) {a : ℝ}
    (ha : a = 2 * normalizedSphericalCapArea n γ - 1) :
    genPoissonOriginGradBound n γ β = β * sphericalCapOriginRatio n γ * (1 - a ^ 2) := by
  have hn1 : (n : ℝ) - 1 ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast (show n ≠ 1 by omega))
  have hI_ne : sphericalCapSineIntegral n γ ≠ 0 := (sphericalCapSineIntegral_pos hn hγ).ne'
  have hA_ne : 1 - normalizedSphericalCapArea n γ ≠ 0 :=
    (one_sub_normalizedSphericalCapArea_pos hn hγ).ne'
  have hsq : 1 - a ^ 2 =
      4 * (unitSphereAreaRatio n * sphericalCapSineIntegral n γ) *
        (1 - normalizedSphericalCapArea n γ) := by
    rw [ha, ← normalizedSphericalCapArea_def]
    ring
  rw [genPoissonOriginGradBound_eq_unitSphereAreaRatio hn, sphericalCapOriginRatio_def, hsq]
  field_simp [hn1, hI_ne, hA_ne]

/-- Specialization of `InnerProductSpace.genPoissonOriginGradBound_eq_mul_sphericalCapOriginRatio`
at `γ = Metric.sphericalCapAngle n a` for `a ∈ (-1, 1)` and `2 ≤ n`. -/
theorem genPoissonOriginGradBound_sphericalCapAngle_eq_mul_sphericalCapOriginRatio {n : ℕ}
    (hn : 2 ≤ n) {a : ℝ} (ha : a ∈ Ioo (-1 : ℝ) 1) (β : ℝ) :
    genPoissonOriginGradBound n (sphericalCapAngle n a) β =
      β * sphericalCapOriginRatio n (sphericalCapAngle n a) * (1 - a ^ 2) := by
  refine genPoissonOriginGradBound_eq_mul_sphericalCapOriginRatio hn
    (sphericalCapAngle_mem_Ioo hn ha) β ?_
  rw [normalizedSphericalCapArea_sphericalCapAngle hn ⟨ha.1.le, ha.2.le⟩]
  ring

/-- Explicit two-sided squeeze bounds on `InnerProductSpace.sphericalCapOriginRatio n γ` for
`2 ≤ n` and `γ ∈ (0, π / 2)`:
`cos γ / (1 - A_n(γ)) ≤ sphericalCapOriginRatio n γ ≤ 1 / (1 - A_n(γ))`. -/
theorem sphericalCapOriginRatio_bounds_of_mem_Ioo_pi_div_two {n : ℕ} (hn : 2 ≤ n) {γ : ℝ}
    (hγ : γ ∈ Ioo 0 (Real.pi / 2)) :
    Real.cos γ / (1 - normalizedSphericalCapArea n γ) ≤ sphericalCapOriginRatio n γ ∧
      sphericalCapOriginRatio n γ ≤ 1 / (1 - normalizedSphericalCapArea n γ) := by
  have hn1_pos : (0 : ℝ) < (n : ℝ) - 1 := sub_pos.mpr (by exact_mod_cast (show 1 < n by omega))
  have hγ_pi : γ ∈ Ioo 0 Real.pi := ⟨hγ.1, by linarith [Real.pi_pos, hγ.2]⟩
  have hI_pos := sphericalCapSineIntegral_pos hn hγ_pi
  have hA_pos := one_sub_normalizedSphericalCapArea_pos hn hγ_pi
  have hcont_cos_sin : Continuous (fun θ : ℝ ↦ Real.cos γ * Real.sin θ ^ (n - 2)) := by fun_prop
  have hcont_sin_cos : Continuous (fun θ : ℝ ↦ Real.sin θ ^ (n - 2) * Real.cos θ) := by fun_prop
  have hcont_sin : Continuous (fun θ : ℝ ↦ Real.sin θ ^ (n - 2)) := by fun_prop
  refine ⟨?_, ?_⟩
  · have hint_le : Real.cos γ * sphericalCapSineIntegral n γ ≤
        Real.sin γ ^ (n - 1) / ((n : ℝ) - 1) := by
      rw [sphericalCapSineIntegral_def, ← intervalIntegral.integral_const_mul,
        ← integral_sin_pow_mul_cos hn γ]
      refine intervalIntegral.integral_mono_on hγ.1.le
        (hcont_cos_sin.intervalIntegrable 0 γ) (hcont_sin_cos.intervalIntegrable 0 γ) fun θ hθ ↦ ?_
      have hsin_nn : 0 ≤ Real.sin θ ^ (n - 2) :=
        pow_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi hθ.1 (hθ.2.trans hγ_pi.2.le)) _
      have hcos_le : Real.cos γ ≤ Real.cos θ :=
        Real.cos_le_cos_of_nonneg_of_le_pi hθ.1 hγ_pi.2.le hθ.2
      simpa only [mul_comm (Real.cos γ)] using mul_le_mul_of_nonneg_left hcos_le hsin_nn
    have hquot : Real.cos γ ≤
        Real.sin γ ^ (n - 1) / (((n : ℝ) - 1) * sphericalCapSineIntegral n γ) := by
      rw [le_div_iff₀ (mul_pos hn1_pos hI_pos)]
      have h := (le_div_iff₀ hn1_pos).mp hint_le
      linarith
    rw [sphericalCapOriginRatio_def, ← div_div]
    exact div_le_div_of_nonneg_right hquot hA_pos.le
  · have hint_le : Real.sin γ ^ (n - 1) / ((n : ℝ) - 1) ≤ sphericalCapSineIntegral n γ := by
      rw [← integral_sin_pow_mul_cos hn γ, sphericalCapSineIntegral_def]
      refine intervalIntegral.integral_mono_on hγ.1.le
        (hcont_sin_cos.intervalIntegrable 0 γ) (hcont_sin.intervalIntegrable 0 γ) fun θ hθ ↦ ?_
      have hsin_nn : 0 ≤ Real.sin θ ^ (n - 2) :=
        pow_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi hθ.1 (hθ.2.trans hγ_pi.2.le)) _
      simpa only [mul_one] using mul_le_mul_of_nonneg_left (Real.cos_le_one θ) hsin_nn
    have hquot : Real.sin γ ^ (n - 1) / (((n : ℝ) - 1) * sphericalCapSineIntegral n γ) ≤ 1 := by
      rw [div_le_one (mul_pos hn1_pos hI_pos)]
      have h := (div_le_iff₀ hn1_pos).mp hint_le
      linarith
    rw [sphericalCapOriginRatio_def, ← div_div]
    exact div_le_div_of_nonneg_right hquot hA_pos.le

/-- Right-hand limit `sphericalCapOriginRatio n γ → 1` as `γ → 0⁺` for every integer `n ≥ 2`. -/
theorem tendsto_sphericalCapOriginRatio_nhdsGT_zero {n : ℕ} (hn : 2 ≤ n) :
    Tendsto (sphericalCapOriginRatio n) (𝓝[>] 0) (𝓝 1) := by
  have hden_cont : Continuous (fun γ : ℝ ↦ 1 - normalizedSphericalCapArea n γ) :=
    continuous_const.sub (continuous_normalizedSphericalCapArea n)
  have hden_zero : 1 - normalizedSphericalCapArea n 0 = 1 := by simp
  have hden_ne : 1 - normalizedSphericalCapArea n 0 ≠ 0 := by rw [hden_zero]; exact one_ne_zero
  have hlow_lim : Tendsto (fun γ : ℝ ↦ Real.cos γ / (1 - normalizedSphericalCapArea n γ))
      (𝓝[>] 0) (𝓝 1) := by
    have h := (Real.continuous_cos.tendsto 0).div (hden_cont.tendsto 0) hden_ne
    rw [Real.cos_zero, hden_zero, div_one] at h
    exact h.mono_left nhdsWithin_le_nhds
  have hhigh_lim : Tendsto (fun γ : ℝ ↦ 1 / (1 - normalizedSphericalCapArea n γ))
      (𝓝[>] 0) (𝓝 1) := by
    have h := (tendsto_const_nhds (x := (1 : ℝ))).div (hden_cont.tendsto 0) hden_ne
    rw [hden_zero, div_one] at h
    exact h.mono_left nhdsWithin_le_nhds
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow_lim hhigh_lim ?_ ?_
  · filter_upwards [Ioo_mem_nhdsGT (half_pos Real.pi_pos)] with γ hγ
    exact (sphericalCapOriginRatio_bounds_of_mem_Ioo_pi_div_two hn hγ).1
  · filter_upwards [Ioo_mem_nhdsGT (half_pos Real.pi_pos)] with γ hγ
    exact (sphericalCapOriginRatio_bounds_of_mem_Ioo_pi_div_two hn hγ).2

end InnerProductSpace
