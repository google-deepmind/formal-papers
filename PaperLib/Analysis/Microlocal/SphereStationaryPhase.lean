module

public import PaperLib.Analysis.Microlocal.QuadraticStationaryPhase
public import Mathlib.MeasureTheory.Constructions.HaarToSphere

import PaperLib.Analysis.FourierRestriction.StationaryPhase
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.Normed.Operator.Mul
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.LinearAlgebra.Determinant
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Analysis.Calculus.ContDiff.Bounds
import TauCeti.Analysis.Calculus.Gradient
import TauCeti.LinearAlgebra.Determinant.Basic

/-!
# Lambert Cap Stationary and Non-Stationary Phase on Unit Spheres

This module develops stationary and non-stationary phase asymptotics for linear height functions on
unit spheres and products of unit spheres $S(F_-) \times S(F_+)$ via the Lambert azimuthal cap
parameterization, which straightens $\zeta \mapsto \langle \theta, \zeta \rangle$ into the exact
quadratic form $1 - \|u\|^2 / 2$ while preserving chordal distance $\|\Phi(u) - \theta\| = \|u\|$.

## Main declarations

- `Microlocal.lambertSphereCap`, `Microlocal.lambertSphereCapPoint`,
  `Microlocal.exists_orthogonal_linearIsometry`: the Lambert azimuthal sphere cap parameterization
  $\Phi_{\theta, U}(u) = (1 - \|u\|^2 / 2)\theta + \sqrt{1 - \|u\|^2 / 4}\,U(u)$, exact height and
  chordal-norm identities, and existence of orthogonal tangent linear isometries
  $\mathbb{R}^m \hookrightarrow (\mathbb{R}\theta)^\perp \subseteq F$.
- `Microlocal.integral_toSphere_coe_eq_lambertSphereCap`,
  `Microlocal.integral_toSphere_eq_lambertSphereCap`: exact surface-measure change-of-variables
  formula on the spherical cap $\{\langle \theta, \zeta \rangle > 1 / 2\}$ with Jacobian weight
  $(1 - \|u\|^2 / 4)^{(m - 2) / 2}$.
- `Microlocal.exists_sphereProd_heightDiff_stationaryPhase`,
  `Microlocal.exists_sphereProd_heightDiff_stationaryPhase_neg`: quantitative leading-order
  stationary phase asymptotics with $O(\lambda^{-(d + n + 1) / 2})$ remainder for
  $\langle \theta, \zeta \rangle - \langle \omega, \sigma \rangle$ on $S(F_-) \times S(F_+)$
  around both $(\theta, \omega)$ and $(-\theta, -\omega)$.
- `Microlocal.exists_sphere_height_nonstationary_bound`: uniform $O((1 + |\lambda|)^{-k})$
  non-stationary decay for spherical height integrals localized near any $\zeta_0 \neq \pm \theta$.

## References

* Maxim N. Demchenko, *Asymptotic properties of solutions to the characteristic problem for the
  ultrahyperbolic equation*, arXiv:2605.05839 (2026) (source licensed under CC BY 4.0).
-/

public section

namespace Microlocal

open Complex Filter Function InnerProductSpace MeasureTheory Metric Set
open scoped ContDiff Gradient InnerProductSpace Nat Topology

/-! ### Lambert azimuthal cap parameterization and orthogonal tangent isometries -/

section LambertCap

/-- The Lambert azimuthal cap map $\Phi_{\theta, U}(u) = (1 - \|u\|^2 / 2)\theta +
\sqrt{1 - \|u\|^2 / 4}\,U(u)$ associated with a pole $\theta \in S(F)$ and a linear isometry
$U \colon E \to F$. -/
noncomputable def lambertSphereCap {F E : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (θ : sphere (0 : F) 1) (U : E →ₗᵢ[ℝ] F) (u : E) : F :=
  (1 - ‖u‖ ^ 2 / 2) • (θ : F) + Real.sqrt (1 - ‖u‖ ^ 2 / 4) • U u

lemma lambertSphereCap_def {F E : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (θ : sphere (0 : F) 1) (U : E →ₗᵢ[ℝ] F) (u : E) :
    lambertSphereCap θ U u =
      (1 - ‖u‖ ^ 2 / 2) • (θ : F) + Real.sqrt (1 - ‖u‖ ^ 2 / 4) • U u := by rfl

@[simp, grind =]
lemma lambertSphereCap_zero {F E : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] (θ : sphere (0 : F) 1) (U : E →ₗᵢ[ℝ] F) :
    lambertSphereCap θ U 0 = (θ : F) := by simp [lambertSphereCap]

/-- Exact quadratic height identity $\langle \theta, \Phi_{\theta, U}(u) \rangle = 1 - \|u\|^2 / 2$
when $\mathrm{range}(U) \perp \theta$. -/
lemma inner_lambertSphereCap {F E : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {θ : sphere (0 : F) 1} {U : E →ₗᵢ[ℝ] F} (hU : ∀ u, ⟪(θ : F), U u⟫_ℝ = 0) (u : E) :
    ⟪(θ : F), lambertSphereCap θ U u⟫_ℝ = 1 - ‖u‖ ^ 2 / 2 := by
  rw [lambertSphereCap, inner_add_right, inner_smul_right, inner_smul_right,
    real_inner_self_eq_norm_sq, norm_eq_of_mem_sphere θ, hU u]
  ring

/-- Whenever $\mathrm{range}(U) \perp \theta$ and $\|u\| \le 2$, `lambertSphereCap θ U u` lies on
the unit sphere `sphere (0 : F) 1`. -/
lemma lambertSphereCap_mem_sphere {F E : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {θ : sphere (0 : F) 1} {U : E →ₗᵢ[ℝ] F} (hU : ∀ u, ⟪(θ : F), U u⟫_ℝ = 0)
    {u : E} (hu : ‖u‖ ≤ 2) :
    lambertSphereCap θ U u ∈ sphere (0 : F) 1 := by
  rw [mem_sphere_zero_iff_norm]
  have hrad_nn : 0 ≤ 1 - ‖u‖ ^ 2 / 4 := by nlinarith [norm_nonneg u]
  have horth : ⟪(1 - ‖u‖ ^ 2 / 2) • (θ : F), Real.sqrt (1 - ‖u‖ ^ 2 / 4) • U u⟫_ℝ = 0 := by
    rw [inner_smul_left, inner_smul_right, hU u, mul_zero, mul_zero]
  have hnsq : ‖lambertSphereCap θ U u‖ ^ 2 = 1 := by
    rw [lambertSphereCap, norm_add_sq_real, horth, mul_zero, add_zero, norm_smul, norm_smul,
      norm_eq_of_mem_sphere θ, U.norm_map, mul_one, Real.norm_eq_abs, Real.norm_eq_abs, mul_pow,
      sq_abs, sq_abs, Real.sq_sqrt hrad_nn]
    ring
  exact (sq_eq_one_iff.mp hnsq).resolve_right (by linarith [norm_nonneg (lambertSphereCap θ U u)])

/-- Exact chordal-norm identity $\|\Phi_{\theta, U}(u) - \theta\| = \|u\|$ for $\|u\| \le 2$. -/
lemma norm_lambertSphereCap_sub {F E : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {θ : sphere (0 : F) 1} {U : E →ₗᵢ[ℝ] F} (hU : ∀ u, ⟪(θ : F), U u⟫_ℝ = 0)
    {u : E} (hu : ‖u‖ ≤ 2) :
    ‖lambertSphereCap θ U u - (θ : F)‖ = ‖u‖ := by
  have hsq : ‖lambertSphereCap θ U u - (θ : F)‖ ^ 2 = ‖u‖ ^ 2 := by
    rw [norm_sub_sq_real, mem_sphere_zero_iff_norm.mp (lambertSphereCap_mem_sphere hU hu),
      norm_eq_of_mem_sphere θ, real_inner_comm, inner_lambertSphereCap hU u]
    ring
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq

/-- Total sphere-valued wrapper for `lambertSphereCap`, equal to `⟨lambertSphereCap θ U u, ...⟩`
whenever `‖u‖ ≤ 2` and defaulting to `-θ` outside the closed ball of radius $2$. -/
noncomputable def lambertSphereCapPoint {F E : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {θ : sphere (0 : F) 1} {U : E →ₗᵢ[ℝ] F} (hU : ∀ u, ⟪(θ : F), U u⟫_ℝ = 0) (u : E) :
    sphere (0 : F) 1 := by
  classical
  exact if hu : ‖u‖ ≤ 2 then ⟨lambertSphereCap θ U u, lambertSphereCap_mem_sphere hU hu⟩ else -θ

@[simp, grind =]
lemma coe_lambertSphereCapPoint_of_norm_le {F E : Type*}
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {θ : sphere (0 : F) 1} {U : E →ₗᵢ[ℝ] F} (hU : ∀ u, ⟪(θ : F), U u⟫_ℝ = 0)
    {u : E} (hu : ‖u‖ ≤ 2) :
    (lambertSphereCapPoint hU u : F) = lambertSphereCap θ U u := by
  classical simp [lambertSphereCapPoint, hu]

@[simp, grind =]
lemma lambertSphereCapPoint_zero {F E : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {θ : sphere (0 : F) 1} {U : E →ₗᵢ[ℝ] F} (hU : ∀ u, ⟪(θ : F), U u⟫_ℝ = 0) :
    lambertSphereCapPoint hU (0 : E) = θ := by
  classical ext; simp [lambertSphereCapPoint]

/-- Every unit vector $\theta \in S(F)$ in an $(m + 1)$-dimensional real inner product space $F$
admits an orthogonal tangent linear isometry $U \colon \mathbb{R}^m \to F$. -/
theorem exists_orthogonal_linearIsometry {F : Type*}
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
    {m : ℕ} (hF : Module.finrank ℝ F = m + 1) (θ : sphere (0 : F) 1) :
    ∃ U : EuclideanSpace ℝ (Fin m) →ₗᵢ[ℝ] F, ∀ u, ⟪(θ : F), U u⟫_ℝ = 0 := by
  let K : Submodule ℝ F := ℝ ∙ (θ : F)
  have hK : Module.finrank ℝ K = 1 := finrank_span_singleton (norm_ne_zero_iff.mp (by simp))
  have hKperp : Module.finrank ℝ ↥Kᗮ = m := by
    have := K.finrank_add_finrank_orthogonal; omega
  let b : OrthonormalBasis (Fin m) ℝ ↥Kᗮ :=
    (stdOrthonormalBasis ℝ ↥Kᗮ).reindex (finCongr hKperp)
  refine ⟨(Kᗮ : Submodule ℝ F).subtypeₗᵢ.comp b.repr.symm.toLinearIsometry, fun u ↦ ?_⟩
  simpa using (b.repr.symm u).property (θ : F) (Submodule.mem_span_singleton_self (θ : F))

end LambertCap

/-! ### Spherical cap Jacobian identity via radial cone parameterization -/

section LambertJacobian

private lemma withLp_norm_sq {A B : Type*}
    [SeminormedAddCommGroup A] [SeminormedAddCommGroup B] (z : WithLp 2 (A × B)) :
    ‖z‖ ^ 2 = ‖z.ofLp.1‖ ^ 2 + ‖z.ofLp.2‖ ^ 2 :=
  WithLp.prod_norm_sq_eq_of_L2 z

private lemma norm_ofLp_fst_le {A B : Type*}
    [SeminormedAddCommGroup A] [SeminormedAddCommGroup B] (z : WithLp 2 (A × B)) :
    ‖z.ofLp.1‖ ≤ ‖z‖ :=
  (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    (by rw [withLp_norm_sq]; linarith [sq_nonneg ‖z.ofLp.2‖])

private lemma norm_ofLp_snd_le {A B : Type*}
    [SeminormedAddCommGroup A] [SeminormedAddCommGroup B] (z : WithLp 2 (A × B)) :
    ‖z.ofLp.2‖ ≤ ‖z‖ :=
  (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    (by rw [withLp_norm_sq]; linarith [sq_nonneg ‖z.ofLp.1‖])

private noncomputable def orthogSplitEquiv {F E : Type*}
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {θ : sphere (0 : F) 1} {U : E →ₗᵢ[ℝ] F} (hU : ∀ u, ⟪(θ : F), U u⟫_ℝ = 0)
    (hdim : Module.finrank ℝ E + 1 = Module.finrank ℝ F) :
    WithLp 2 (ℝ × E) ≃ₗᵢ[ℝ] F := by
  let li : WithLp 2 (ℝ × E) →ₗᵢ[ℝ] F :=
    { toLinearMap :=
        (LinearMap.toSpanSingleton ℝ F (θ : F)).comp (WithLp.fstL 2 ℝ ℝ E).toLinearMap +
          U.toLinearMap.comp (WithLp.sndL 2 ℝ ℝ E).toLinearMap
      norm_map' := fun z ↦ by
        have horth : ⟪z.ofLp.1 • (θ : F), U z.ofLp.2⟫_ℝ = 0 := by
          rw [inner_smul_left, hU z.ofLp.2, mul_zero]
        have hsq : ‖z.ofLp.1 • (θ : F) + U z.ofLp.2‖ ^ 2 = ‖z‖ ^ 2 := by
          rw [norm_add_sq_real, horth, mul_zero, add_zero, norm_smul,
            norm_eq_of_mem_sphere θ, mul_one, U.norm_map, ← withLp_norm_sq z]
        exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq }
  refine li.toLinearIsometryEquiv ?_
  rw [(WithLp.linearEquiv 2 ℝ (ℝ × E)).finrank_eq, Module.finrank_prod, Module.finrank_self,
    add_comm, hdim]

private lemma orthogSplitEquiv_apply {F E : Type*}
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {θ : sphere (0 : F) 1} {U : E →ₗᵢ[ℝ] F} (hU : ∀ u, ⟪(θ : F), U u⟫_ℝ = 0)
    (hdim : Module.finrank ℝ E + 1 = Module.finrank ℝ F) (r : ℝ) (u : E) :
    orthogSplitEquiv hU hdim (WithLp.toLp 2 (r, u)) = r • (θ : F) + U u := by
  simp [orthogSplitEquiv]

private lemma integral_toSphere_coe_eq_unitBall_cone {F : Type*}
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
    [MeasurableSpace F] [BorelSpace F] [Nontrivial F] (g : F → ℂ) :
    ∫ ζ : sphere (0 : F) 1, g (ζ : F) ∂(volume : Measure F).toSphere =
      (Module.finrank ℝ F : ℂ) * ∫ x in ball (0 : F) 1 \ {0}, g (‖x‖⁻¹ • x) := by
  let r₁ : Ioi (0 : ℝ) := ⟨1, zero_lt_one⟩
  let n : ℕ := Module.finrank ℝ F - 1
  have hpos : 0 < Module.finrank ℝ F := Module.finrank_pos
  have hn1 : n + 1 = Module.finrank ℝ F := Nat.sub_add_cancel hpos
  let fR : Ioi (0 : ℝ) → ℂ := (Iio r₁).indicator fun _ ↦ 1
  have hmp := Measure.measurePreserving_homeomorphUnitSphereProd (volume : Measure F)
  have hprod : ∫ p : sphere (0 : F) 1 × Ioi (0 : ℝ), g (p.1 : F) * fR p.2
        ∂((volume : Measure F).toSphere.prod (Measure.volumeIoiPow n)) =
      (∫ ζ : sphere (0 : F) 1, g (ζ : F) ∂(volume : Measure F).toSphere) *
        ((1 / (Module.finrank ℝ F : ℝ) : ℝ) : ℂ) := by
    rw [integral_prod_mul (fun ζ : sphere (0 : F) 1 ↦ g (ζ : F)) fR]
    congr 1
    rw [integral_indicator_const (1 : ℂ) measurableSet_Iio, Complex.real_smul, mul_one,
      Measure.real, Measure.volumeIoiPow_apply_Iio, ENNReal.toReal_ofReal (by positivity), one_pow]
    have hcast : ((n : ℝ) + 1) = (Module.finrank ℝ F : ℝ) := by exact_mod_cast hn1
    rw [hcast]
  let H : F → ℂ := (ball (0 : F) 1 \ {0}).indicator fun x ↦ g (‖x‖⁻¹ • x)
  have hpull : ∫ p : sphere (0 : F) 1 × Ioi (0 : ℝ), g (p.1 : F) * fR p.2
        ∂((volume : Measure F).toSphere.prod (Measure.volumeIoiPow n)) =
      ∫ x in ball (0 : F) 1 \ {0}, g (‖x‖⁻¹ • x) := by
    rw [← hmp.integral_comp (homeomorphUnitSphereProd F).measurableEmbedding]
    have hcongr : (fun x : ↑(({(0 : F)}ᶜ) : Set F) ↦
          g ((homeomorphUnitSphereProd F x).1 : F) * fR (homeomorphUnitSphereProd F x).2) =
        fun x : ↑(({(0 : F)}ᶜ) : Set F) ↦ H (x : F) := by
      ext ⟨x, hx⟩
      have hx0 : x ≠ 0 := by simpa using hx
      have h2_val : ((homeomorphUnitSphereProd F ⟨x, hx⟩).2 : ℝ) = ‖x‖ := by
        simp [homeomorphUnitSphereProd, homeomorphSphereProd]
      by_cases hxb : x ∈ ball (0 : F) 1
      · have hrlt : (homeomorphUnitSphereProd F ⟨x, hx⟩).2 ∈ Iio r₁ := by
          rw [mem_Iio, ← Subtype.coe_lt_coe, h2_val]; exact mem_ball_zero_iff.mp hxb
        dsimp only [fR]; rw [indicator_of_mem hrlt, mul_one]
        simp [homeomorphUnitSphereProd, homeomorphSphereProd, H, hx0, hxb]
      · have hrnlt : (homeomorphUnitSphereProd F ⟨x, hx⟩).2 ∉ Iio r₁ := by
          rw [mem_Iio, ← Subtype.coe_lt_coe, h2_val]; simpa [mem_ball_zero_iff] using hxb
        dsimp only [fR]; rw [indicator_of_notMem hrnlt, mul_zero]; simp [H, hx0, hxb]
    rw [hcongr, integral_subtype_comap (measurableSet_singleton (0 : F)).compl H,
      ← integral_indicator (measurableSet_singleton (0 : F)).compl,
      ← integral_indicator (measurableSet_ball.diff (measurableSet_singleton (0 : F)))]
    congr 1 with x; by_cases hx0 : x = 0 <;> simp [H, hx0]
  have hfin_ne : (Module.finrank ℝ F : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hpos.ne'
  calc ∫ ζ : sphere (0 : F) 1, g (ζ : F) ∂(volume : Measure F).toSphere
      = (Module.finrank ℝ F : ℂ) *
          ((∫ ζ : sphere (0 : F) 1, g (ζ : F) ∂(volume : Measure F).toSphere) *
            ((1 / (Module.finrank ℝ F : ℝ) : ℝ) : ℂ)) := by push_cast; field_simp [hfin_ne]
    _ = _ := by rw [hprod.symm.trans hpull]

private noncomputable def ψCap {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    (p : ℝ × E) : ℝ × E :=
  (p.1 * (1 - ‖p.2‖ ^ 2 / 2), (p.1 * Real.sqrt (1 - ‖p.2‖ ^ 2 / 4)) • p.2)

private noncomputable def ψCapDeriv {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (p : ℝ × E) : (ℝ × E) →L[ℝ] (ℝ × E) :=
  let α : ℝ := 1 - ‖p.2‖ ^ 2 / 2
  let β : ℝ := Real.sqrt (1 - ‖p.2‖ ^ 2 / 4)
  let dr : (ℝ × E) →L[ℝ] ℝ := ContinuousLinearMap.fst ℝ ℝ E
  let du : (ℝ × E) →L[ℝ] E := ContinuousLinearMap.snd ℝ ℝ E
  let ip : (ℝ × E) →L[ℝ] ℝ := (innerSL ℝ p.2).comp du
  (α • dr - p.1 • ip).prod
    (dr.smulRight (β • p.2) + (p.1 * β) • du - ((p.1 / (4 * β)) • ip).smulRight p.2)

private lemma hasFDerivAt_ψCap {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {p : ℝ × E} (hu : ‖p.2‖ < 1) :
    HasFDerivAt ψCap (ψCapDeriv p) p := by
  have hpos : 0 < 1 - ‖p.2‖ ^ 2 / 4 := by nlinarith [norm_nonneg p.2]
  have hdr : HasFDerivAt Prod.fst (ContinuousLinearMap.fst ℝ ℝ E) p := hasFDerivAt_fst
  have hdu : HasFDerivAt Prod.snd (ContinuousLinearMap.snd ℝ ℝ E) p := hasFDerivAt_snd
  have hnsq : HasFDerivAt (fun q : ℝ × E ↦ ‖q.2‖ ^ 2)
      (2 • (innerSL ℝ p.2).comp (ContinuousLinearMap.snd ℝ ℝ E)) p := hdu.norm_sq
  have hα : HasFDerivAt (fun q : ℝ × E ↦ 1 - ‖q.2‖ ^ 2 / 2)
      (-((innerSL ℝ p.2).comp (ContinuousLinearMap.snd ℝ ℝ E))) p :=
    ((hasFDerivAt_const (1 : ℝ) p).sub (hnsq.mul_const (2⁻¹ : ℝ))).congr_fderiv
      (ContinuousLinearMap.ext fun ⟨dr, du⟩ ↦ by simp)
    |>.congr_of_eventuallyEq (Eventually.of_forall fun q ↦ by dsimp; ring)
  have hrad : HasFDerivAt (fun q : ℝ × E ↦ 1 - ‖q.2‖ ^ 2 / 4)
      ((-(1 / 2 : ℝ)) • (innerSL ℝ p.2).comp (ContinuousLinearMap.snd ℝ ℝ E)) p :=
    (((hasFDerivAt_const (1 : ℝ) p).sub (hnsq.mul_const (4⁻¹ : ℝ))).congr_fderiv
      (ContinuousLinearMap.ext fun ⟨dr, du⟩ ↦ by simp; ring))
      |>.congr_of_eventuallyEq (Eventually.of_forall fun q ↦ by dsimp; ring)
  have hβ : HasFDerivAt (fun q : ℝ × E ↦ Real.sqrt (1 - ‖q.2‖ ^ 2 / 4))
      (-((1 / (4 * Real.sqrt (1 - ‖p.2‖ ^ 2 / 4))) •
        (innerSL ℝ p.2).comp (ContinuousLinearMap.snd ℝ ℝ E))) p :=
    (hrad.sqrt hpos.ne').congr_fderiv (ContinuousLinearMap.ext fun ⟨dr, du⟩ ↦ by simp; ring)
  have hd1 : HasFDerivAt (fun q : ℝ × E ↦ q.1 * (1 - ‖q.2‖ ^ 2 / 2))
      ((1 - ‖p.2‖ ^ 2 / 2) • ContinuousLinearMap.fst ℝ ℝ E -
        p.1 • ((innerSL ℝ p.2).comp (ContinuousLinearMap.snd ℝ ℝ E))) p :=
    (hdr.mul hα).congr_fderiv (ContinuousLinearMap.ext fun ⟨dr, du⟩ ↦ by simp; ring)
  have hrβ : HasFDerivAt (fun q : ℝ × E ↦ q.1 * Real.sqrt (1 - ‖q.2‖ ^ 2 / 4))
      (Real.sqrt (1 - ‖p.2‖ ^ 2 / 4) • ContinuousLinearMap.fst ℝ ℝ E -
        (p.1 / (4 * Real.sqrt (1 - ‖p.2‖ ^ 2 / 4))) •
          ((innerSL ℝ p.2).comp (ContinuousLinearMap.snd ℝ ℝ E))) p :=
    (hdr.mul hβ).congr_fderiv (ContinuousLinearMap.ext fun ⟨dr, du⟩ ↦ by simp; ring)
  exact hd1.prodMk
    ((hrβ.smul hdu).congr_fderiv (ContinuousLinearMap.ext fun ⟨dr, du⟩ ↦ by simp; module))

private lemma abs_det_ψCapDeriv {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {p : ℝ × E} (hr : 0 < p.1) (hu : ‖p.2‖ < 1) :
    |(ψCapDeriv p).det| =
      p.1 ^ Module.finrank ℝ E *
        (1 - ‖p.2‖ ^ 2 / 4) ^ (((Module.finrank ℝ E : ℝ) - 2) / 2) := by
  set r := p.1; set u := p.2
  set α : ℝ := 1 - ‖u‖ ^ 2 / 2
  set β : ℝ := Real.sqrt (1 - ‖u‖ ^ 2 / 4)
  have hrad : 0 < 1 - ‖u‖ ^ 2 / 4 := by nlinarith [norm_nonneg u]
  have hβ_pos : 0 < β := Real.sqrt_pos.mpr hrad
  have hβ_sq : β ^ 2 = 1 - ‖u‖ ^ 2 / 4 := Real.sq_sqrt hrad.le
  let D_lin : (ℝ × E) →ₗ[ℝ] (ℝ × E) := LinearMap.prodMap LinearMap.id ((r * β) • LinearMap.id)
  let Y : (ℝ × E) →ₗ[ℝ] (Fin 2 → ℝ) :=
    LinearMap.pi ![LinearMap.fst ℝ ℝ E, (innerSL ℝ u).toLinearMap.comp (LinearMap.snd ℝ ℝ E)]
  let X : (Fin 2 → ℝ) →ₗ[ℝ] (ℝ × E) :=
    { toFun := fun v ↦ ((α - 1) * v 0 - β⁻¹ * v 1, (β * v 0 - (4 * β ^ 2)⁻¹ * v 1) • u)
      map_add' := fun v w ↦ Prod.ext (by simp; ring) (by simp; module)
      map_smul' := fun c v ↦ Prod.ext (by simp; ring) (by simp; module) }
  have hfac : (ψCapDeriv p).toLinearMap = (1 + X.comp Y).comp D_lin :=
    LinearMap.ext fun ⟨dr, du⟩ ↦ Prod.ext
      (by
        dsimp only [ψCapDeriv, D_lin, X, Y]
        simp only [ContinuousLinearMap.coe_coe, LinearMap.comp_apply, LinearMap.add_apply,
          one_apply_eq_self, LinearMap.prodMap_apply, LinearMap.id_apply, LinearMap.smul_apply,
          LinearMap.pi_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
          LinearMap.coe_mk, AddHom.coe_mk, ContinuousLinearMap.coe_prod, LinearMap.prod_apply,
          innerSL_apply_apply]
        change (1 - ‖u‖ ^ 2 / 2) * dr - r * ⟪u, du⟫_ℝ =
          dr + ((1 - ‖u‖ ^ 2 / 2 - 1) * dr - β⁻¹ * ⟪u, (r * β) • du⟫_ℝ)
        rw [inner_smul_right]; field_simp [hβ_pos.ne']; ring)
      (by
        dsimp only [ψCapDeriv, D_lin, X, Y]
        simp only [ContinuousLinearMap.coe_coe, LinearMap.comp_apply, LinearMap.add_apply,
          one_apply_eq_self, LinearMap.prodMap_apply, LinearMap.id_apply, LinearMap.smul_apply,
          LinearMap.pi_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
          LinearMap.coe_mk, AddHom.coe_mk, ContinuousLinearMap.coe_prod, LinearMap.prod_apply,
          innerSL_apply_apply]
        change dr • (β • u) + (r * β) • du - ((r / (4 * β)) * ⟪u, du⟫_ℝ) • u =
          (r * β) • du + (β * dr - (4 * β ^ 2)⁻¹ * ⟪u, (r * β) • du⟫_ℝ) • u
        rw [inner_smul_right]
        have hc : β * dr - (4 * β ^ 2)⁻¹ * (r * β * ⟪u, du⟫_ℝ) =
            dr * β - r / (4 * β) * ⟪u, du⟫_ℝ := by field_simp [hβ_pos.ne']
        rw [hc, sub_smul, smul_smul, add_comm ((r * β) • du)]; module)
  have hdet_D : D_lin.det = (r * β) ^ Module.finrank ℝ E := by
    rw [LinearMap.det_prodMap, LinearMap.det_id, one_mul, LinearMap.det_smul, LinearMap.det_id,
      mul_one]
  have hdet_A : (1 + X.comp Y).det = (β ^ 2)⁻¹ := by
    rw [LinearMap.det_one_add_comp_comm X Y]
    let b2 := Pi.basisFun ℝ (Fin 2)
    rw [← LinearMap.det_toMatrix b2, Matrix.det_fin_two]
    have h00 : LinearMap.toMatrix b2 b2 (1 + Y.comp X) 0 0 = α := by simp [b2, Y, X]
    have h01 : LinearMap.toMatrix b2 b2 (1 + Y.comp X) 0 1 = -β⁻¹ := by simp [b2, Y, X]
    have h10 : LinearMap.toMatrix b2 b2 (1 + Y.comp X) 1 0 = β * ‖u‖ ^ 2 := by
      simp [b2, Y, X, inner_smul_right]
    have h11 : LinearMap.toMatrix b2 b2 (1 + Y.comp X) 1 1 = 1 - (4 * β ^ 2)⁻¹ * ‖u‖ ^ 2 := by
      simp [b2, Y, X, inner_smul_right]; ring
    rw [h00, h01, h10, h11]
    have hnum : α * (β ^ 2 - ‖u‖ ^ 2 / 4) + ‖u‖ ^ 2 * β ^ 2 = 1 := by
      rw [hβ_sq]; dsimp only [α]; ring
    calc α * (1 - (4 * β ^ 2)⁻¹ * ‖u‖ ^ 2) - -β⁻¹ * (β * ‖u‖ ^ 2)
        = (α * (β ^ 2 - ‖u‖ ^ 2 / 4) + ‖u‖ ^ 2 * β ^ 2) / β ^ 2 := by
          field_simp [hβ_pos.ne']; ring
      _ = (β ^ 2)⁻¹ := by rw [hnum, one_div]
  have hdet : (ψCapDeriv p).det = r ^ Module.finrank ℝ E *
      (1 - ‖u‖ ^ 2 / 4) ^ (((Module.finrank ℝ E : ℝ) - 2) / 2) := by
    change (ψCapDeriv p).toLinearMap.det = _
    rw [hfac, LinearMap.det_comp, hdet_A, hdet_D, mul_pow]
    have hβ_pow : (β ^ 2)⁻¹ * β ^ Module.finrank ℝ E =
        (1 - ‖u‖ ^ 2 / 4) ^ (((Module.finrank ℝ E : ℝ) - 2) / 2) := by
      have hsub := Real.rpow_neg_one (1 - ‖u‖ ^ 2 / 4)
      have hpow : β ^ Module.finrank ℝ E =
          (1 - ‖u‖ ^ 2 / 4) ^ ((Module.finrank ℝ E : ℝ) / 2) := by
        rw [show β = (1 - ‖u‖ ^ 2 / 4) ^ (1 / 2 : ℝ) from Real.sqrt_eq_rpow _,
          ← Real.rpow_natCast ((1 - ‖u‖ ^ 2 / 4) ^ (1 / 2 : ℝ)),
          ← Real.rpow_mul hrad.le, one_div_mul_eq_div]
      rw [hβ_sq, ← hsub, hpow, ← Real.rpow_add hrad]
      congr 1; ring
    rw [show (β ^ 2)⁻¹ * (r ^ Module.finrank ℝ E * β ^ Module.finrank ℝ E) =
      r ^ Module.finrank ℝ E * ((β ^ 2)⁻¹ * β ^ Module.finrank ℝ E) by ring, hβ_pow]
  rw [hdet, abs_of_pos (by positivity)]

private lemma injOn_ψCap {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] :
    InjOn ψCap (Ioo (0 : ℝ) 1 ×ˢ ball (0 : E) 1) := by
  rintro ⟨r₁, u₁⟩ ⟨hr₁, hu₁⟩ ⟨r₂, u₂⟩ ⟨hr₂, hu₂⟩ heq
  rw [mem_ball_zero_iff] at hu₁ hu₂; simp only [ψCap, Prod.mk.injEq] at heq
  have hnorm_eq : ∀ r : ℝ, ∀ u : E, ‖u‖ < 1 →
      (r * (1 - ‖u‖ ^ 2 / 2)) ^ 2 + ‖(r * Real.sqrt (1 - ‖u‖ ^ 2 / 4)) • u‖ ^ 2 = r ^ 2 :=
    fun r u _ ↦ by
      have hrad : 0 ≤ 1 - ‖u‖ ^ 2 / 4 := by nlinarith [norm_nonneg u]
      simp only [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, Real.sq_sqrt hrad]; ring
  have hr_eq : r₁ = r₂ := (sq_eq_sq₀ hr₁.1.le hr₂.1.le).mp
    (by rw [← hnorm_eq r₁ u₁ hu₁, heq.1, heq.2, hnorm_eq r₂ u₂ hu₂])
  subst hr_eq
  have husq_eq : ‖u₁‖ ^ 2 = ‖u₂‖ ^ 2 := by
    have := mul_left_cancel₀ hr₁.1.ne' heq.1; linarith
  have hc_pos : 0 < r₁ * Real.sqrt (1 - ‖u₁‖ ^ 2 / 4) :=
    mul_pos hr₁.1 (Real.sqrt_pos.mpr (by nlinarith [norm_nonneg u₁]))
  exact Prod.ext rfl (smul_right_injective E hc_pos.ne' (by simpa [husq_eq] using heq.2))

private lemma image_ψCap {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] :
    ψCap '' (Ioo (0 : ℝ) 1 ×ˢ ball (0 : E) 1) =
      {q : ℝ × E | 0 < q.1 ^ 2 + ‖q.2‖ ^ 2 ∧ q.1 ^ 2 + ‖q.2‖ ^ 2 < 1 ∧
        (1 / 2 : ℝ) * Real.sqrt (q.1 ^ 2 + ‖q.2‖ ^ 2) < q.1} := by
  ext ⟨y₁, y₂⟩; constructor
  · rintro ⟨⟨r, u⟩, ⟨hr, hu⟩, heq⟩
    rw [mem_ball_zero_iff] at hu
    have hrad : 0 ≤ 1 - ‖u‖ ^ 2 / 4 := by nlinarith [norm_nonneg u]
    have hsq : (r * (1 - ‖u‖ ^ 2 / 2)) ^ 2 + ‖(r * Real.sqrt (1 - ‖u‖ ^ 2 / 4)) • u‖ ^ 2 =
        r ^ 2 := by
      simp only [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, Real.sq_sqrt hrad]; ring
    rw [← heq]; dsimp [ψCap]; rw [hsq, Real.sqrt_sq hr.1.le]
    exact ⟨sq_pos_of_pos hr.1, by nlinarith [hr.1, hr.2],
      by
        have hu2 : ‖u‖ ^ 2 < 1 := by nlinarith [norm_nonneg u]
        nlinarith [hr.1]⟩
  · rintro ⟨hpos, hlt1, hy₁⟩
    dsimp at hpos hlt1 hy₁
    set r : ℝ := Real.sqrt (y₁ ^ 2 + ‖y₂‖ ^ 2)
    have hr_pos : 0 < r := Real.sqrt_pos.mpr hpos
    have hr_sq : r ^ 2 = y₁ ^ 2 + ‖y₂‖ ^ 2 := Real.sq_sqrt hpos.le
    have hy₁_pos : 0 < y₁ := by linarith
    set c : ℝ := Real.sqrt (2 / (r * (r + y₁)))
    have hc_pos : 0 < c := Real.sqrt_pos.mpr (by positivity)
    have hc_sq : c ^ 2 = 2 / (r * (r + y₁)) := Real.sq_sqrt (by positivity)
    let u : E := c • y₂
    have hu_sq : ‖u‖ ^ 2 = 2 - 2 * y₁ / r := by
      rw [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, hc_sq,
        show ‖y₂‖ ^ 2 = r ^ 2 - y₁ ^ 2 by linarith]
      field_simp [hr_pos.ne', (by linarith : r + y₁ ≠ 0)]; ring
    have hu_lt1 : ‖u‖ < 1 := by
      have : ‖u‖ ^ 2 < 1 := by
        have hlt : 1 < 2 * y₁ / r := (lt_div_iff₀ hr_pos).mpr (by linarith)
        linarith
      nlinarith [norm_nonneg u]
    refine ⟨(r, u), ⟨⟨hr_pos, by nlinarith⟩, mem_ball_zero_iff.mpr hu_lt1⟩, Prod.ext ?_ ?_⟩
    · dsimp [ψCap]; rw [hu_sq]; field_simp [hr_pos.ne']; ring
    · change (r * Real.sqrt (1 - ‖u‖ ^ 2 / 4)) • (c • y₂) = y₂; rw [smul_smul]
      have hrad_eq : 1 - ‖u‖ ^ 2 / 4 = (r + y₁) / (2 * r) := by
        rw [hu_sq]; field_simp [hr_pos.ne']; ring
      have hrad_pos : 0 < 1 - ‖u‖ ^ 2 / 4 := by rw [hrad_eq]; positivity
      have hsq1 : (r * Real.sqrt (1 - ‖u‖ ^ 2 / 4) * c) ^ 2 = 1 := by
        rw [mul_pow, mul_pow, Real.sq_sqrt hrad_pos.le, hc_sq, hrad_eq]
        field_simp [hr_pos.ne', (by linarith : r + y₁ ≠ 0)]
      rw [(sq_eq_one_iff.mp hsq1).resolve_right
        (by linarith [mul_pos (mul_pos hr_pos (Real.sqrt_pos.mpr hrad_pos)) hc_pos]), one_smul]

/-- **Spherical cap change-of-variables formula (ambient form)**: for $g \colon F \to \mathbb{C}$
vanishing on $\{\zeta \in S(F) : \langle \theta, \zeta \rangle \le 1 / 2\}$, the surface integral
over `sphere (0 : F) 1` equals the Euclidean ball integral against `lambertSphereCap θ U` with
Jacobian weight $(1 - \|u\|^2 / 4)^{(m - 2) / 2}$. -/
theorem integral_toSphere_coe_eq_lambertSphereCap {F E : Type*}
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
    [MeasurableSpace F] [BorelSpace F]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    {θ : sphere (0 : F) 1} {U : E →ₗᵢ[ℝ] F} (hU : ∀ u, ⟪(θ : F), U u⟫_ℝ = 0)
    (hdim : Module.finrank ℝ E + 1 = Module.finrank ℝ F) {g : F → ℂ}
    (hg : ∀ ζ : sphere (0 : F) 1, ⟪(θ : F), (ζ : F)⟫_ℝ ≤ 1 / 2 → g (ζ : F) = 0) :
    ∫ ζ : sphere (0 : F) 1, g (ζ : F) ∂(volume : Measure F).toSphere =
      ∫ u in ball (0 : E) 1,
        ((1 - ‖u‖ ^ 2 / 4) ^ (((Module.finrank ℝ E : ℝ) - 2) / 2) : ℝ) •
          g (lambertSphereCap θ U u) := by
  have : Nontrivial F := ⟨⟨(θ : F), 0, norm_ne_zero_iff.mp (by simp)⟩⟩
  rw [integral_toSphere_coe_eq_unitBall_cone g]
  let T := orthogSplitEquiv hU hdim
  let e : (ℝ × E) ≃ᵐ F := (MeasurableEquiv.toLp 2 (ℝ × E)).trans T.toMeasurableEquiv
  have he_mp : MeasurePreserving e volume volume :=
    T.measurePreserving.comp (WithLp.volume_preserving_toLp ℝ E)
  have he_apply : ∀ q : ℝ × E, e q = q.1 • (θ : F) + U q.2 := fun q ↦
    orthogSplitEquiv_apply hU hdim q.1 q.2
  have he_norm_sq : ∀ q : ℝ × E, ‖e q‖ ^ 2 = q.1 ^ 2 + ‖q.2‖ ^ 2 := fun q ↦ by
    change ‖T (WithLp.toLp 2 q)‖ ^ 2 = _
    rw [T.norm_map, withLp_norm_sq]; simp [Real.norm_eq_abs, sq_abs]
  have he_inner : ∀ q : ℝ × E, ⟪(θ : F), e q⟫_ℝ = q.1 := fun q ↦ by
    rw [he_apply, inner_add_right, inner_smul_right, real_inner_self_eq_norm_sq,
      norm_eq_of_mem_sphere θ, one_pow, mul_one, hU q.2, add_zero]
  let hF : F → ℂ := fun x ↦ g (‖x‖⁻¹ • x)
  let s : Set (ℝ × E) := Ioo (0 : ℝ) 1 ×ˢ ball (0 : E) 1
  have hs_meas : MeasurableSet s := measurableSet_Ioo.prod measurableSet_ball
  let sector : Set F := e '' (ψCap '' s)
  have hsector_meas : MeasurableSet sector := by
    refine e.measurableEmbedding.measurableSet_image.mpr ?_
    change MeasurableSet (ψCap '' (Ioo (0 : ℝ) 1 ×ˢ ball (0 : E) 1)); rw [image_ψCap]
    have hc1 : Continuous fun q : ℝ × E ↦ q.1 ^ 2 + ‖q.2‖ ^ 2 := by fun_prop
    have hc2 : Continuous fun q : ℝ × E ↦ (1 / 2 : ℝ) * Real.sqrt (q.1 ^ 2 + ‖q.2‖ ^ 2) := by
      fun_prop
    exact ((isOpen_lt continuous_const hc1).inter
      ((isOpen_lt hc1 continuous_const).inter (isOpen_lt hc2 continuous_fst))).measurableSet
  have hcone_eq_sector : ∫ x in ball (0 : F) 1 \ {0}, hF x = ∫ x in sector, hF x := by
    rw [← integral_indicator (measurableSet_ball.diff (measurableSet_singleton 0)),
      ← integral_indicator hsector_meas]
    congr 1 with x
    by_cases hxs : x ∈ sector
    · have hsub : x ∈ ball (0 : F) 1 \ {0} := by
        rcases hxs with ⟨q, hq, rfl⟩
        have hq' : q ∈ ψCap '' (Ioo (0 : ℝ) 1 ×ˢ ball (0 : E) 1) := hq
        rw [image_ψCap] at hq'
        refine ⟨mem_ball_zero_iff.mpr (by nlinarith [norm_nonneg (e q), he_norm_sq q, hq'.2.1]),
          fun h0 ↦ by
            have hnsq := he_norm_sq q
            rw [mem_singleton_iff.mp h0, norm_zero, zero_pow two_ne_zero] at hnsq
            linarith [hq'.1]⟩
      simp [hxs, hsub]
    · simp only [hxs, not_false_eq_true, indicator_of_notMem]
      by_cases hxb : x ∈ ball (0 : F) 1 \ {0}
      · rw [indicator_of_mem hxb]
        have hx0 : x ≠ 0 := hxb.2; have hx_lt1 : ‖x‖ < 1 := mem_ball_zero_iff.mp hxb.1
        let q := e.symm x; have hxq : e q = x := e.apply_symm_apply x
        have hnot : q ∉ ψCap '' (Ioo (0 : ℝ) 1 ×ˢ ball (0 : E) 1) := fun hmem ↦ hxs ⟨q, hmem, hxq⟩
        rw [image_ψCap] at hnot
        have hq_le : q.1 ≤ (1 / 2 : ℝ) * Real.sqrt (q.1 ^ 2 + ‖q.2‖ ^ 2) := by
          by_contra! hgt
          exact hnot ⟨by rw [← he_norm_sq q, hxq]; exact sq_pos_of_pos (norm_pos_iff.mpr hx0),
            by rw [← he_norm_sq q, hxq]; nlinarith [norm_nonneg x], hgt⟩
        have hrad_x : q.1 ^ 2 + ‖q.2‖ ^ 2 = ‖x‖ ^ 2 := by rw [← he_norm_sq q, hxq]
        rw [hrad_x, Real.sqrt_sq (norm_nonneg x), ← he_inner q, hxq] at hq_le
        exact hg ⟨‖x‖⁻¹ • x, by simp [norm_smul, hx0]⟩
          (by rwa [inner_smul_right, inv_mul_le_iff₀ (norm_pos_iff.mpr hx0), mul_comm])
      · simp [hxb]
  have hpull_e : ∫ x in sector, hF x = ∫ q in ψCap '' s, hF (e q) := by
    rw [← integral_indicator hsector_meas,
      ← integral_indicator (e.measurableEmbedding.measurableSet_image.mp hsector_meas),
      ← he_mp.integral_comp e.measurableEmbedding]
    congr 1 with q
    by_cases hq : q ∈ ψCap '' s
    · simp [sector, hq, mem_image_of_mem e hq]
    · simp [sector, hq, mt e.injective.mem_set_image.mp hq]
  have : Measure.IsAddHaarMeasure (volume : Measure (ℝ × E)) :=
    Measure.prod.instIsAddHaarMeasure _ _
  have hjac := integral_image_eq_integral_abs_det_fderiv_smul (volume : Measure (ℝ × E)) hs_meas
    (fun p hp ↦ (hasFDerivAt_ψCap (mem_ball_zero_iff.mp hp.2)).hasFDerivWithinAt)
    injOn_ψCap (fun q ↦ hF (e q))
  have hs_congr : ∫ p in s, |(ψCapDeriv p).det| • hF (e (ψCap p)) =
      ∫ p in s, ((p.1 ^ Module.finrank ℝ E : ℝ) : ℂ) *
        ((((1 - ‖p.2‖ ^ 2 / 4) ^ (((Module.finrank ℝ E : ℝ) - 2) / 2) : ℝ) : ℂ) *
          g (lambertSphereCap θ U p.2)) := by
    refine setIntegral_congr_fun hs_meas fun ⟨r, u⟩ ⟨hr, hu⟩ ↦ ?_
    rw [abs_det_ψCapDeriv hr.1 (mem_ball_zero_iff.mp hu)]
    have heψ : e (ψCap (r, u)) = r • lambertSphereCap θ U u := by
      rw [he_apply]; dsimp [ψCap, lambertSphereCap]; rw [smul_add, smul_smul, smul_smul, map_smul]
    have hmem := lambertSphereCap_mem_sphere hU ((mem_ball_zero_iff.mp hu).le.trans (by norm_num))
    have hnorm_eψ : ‖e (ψCap (r, u))‖ = r := by
      rw [heψ, norm_smul, mem_sphere_zero_iff_norm.mp hmem, mul_one, Real.norm_eq_abs,
        abs_of_pos hr.1]
    dsimp [hF]; rw [hnorm_eψ, heψ, inv_smul_smul₀ hr.1.ne']; push_cast; ring
  have hprod_split : ∫ p in s, ((p.1 ^ Module.finrank ℝ E : ℝ) : ℂ) *
        ((((1 - ‖p.2‖ ^ 2 / 4) ^ (((Module.finrank ℝ E : ℝ) - 2) / 2) : ℝ) : ℂ) *
          g (lambertSphereCap θ U p.2)) =
      (∫ r in Ioo (0 : ℝ) 1, ((r ^ Module.finrank ℝ E : ℝ) : ℂ)) *
        ∫ u in ball (0 : E) 1,
          (((1 - ‖u‖ ^ 2 / 4) ^ (((Module.finrank ℝ E : ℝ) - 2) / 2) : ℝ) : ℂ) *
            g (lambertSphereCap θ U u) :=
    setIntegral_prod_mul (μ := (volume : Measure ℝ)) (ν := (volume : Measure E))
      (fun r : ℝ ↦ ((r ^ Module.finrank ℝ E : ℝ) : ℂ))
      (fun u : E ↦ (((1 - ‖u‖ ^ 2 / 4) ^ (((Module.finrank ℝ E : ℝ) - 2) / 2) : ℝ) : ℂ) *
        g (lambertSphereCap θ U u)) (Ioo (0 : ℝ) 1) (ball (0 : E) 1)
  have hr_int : ∫ r in Ioo (0 : ℝ) 1, ((r ^ Module.finrank ℝ E : ℝ) : ℂ) =
      ((1 / (Module.finrank ℝ E + 1 : ℝ) : ℝ) : ℂ) := by
    have hint_on : IntegrableOn (fun r : ℝ ↦ r ^ Module.finrank ℝ E) (Ioo (0 : ℝ) 1) volume :=
      (Continuous.continuousOn (by fun_prop)).integrableOn_Icc.mono_set Ioo_subset_Icc_self
    have hreal : ∫ r in Ioo (0 : ℝ) 1, r ^ Module.finrank ℝ E =
        1 / (Module.finrank ℝ E + 1 : ℝ) := by
      rw [Measure.restrict_congr_set Ioo_ae_eq_Ioc, ← intervalIntegral.integral_of_le zero_le_one,
        integral_pow]
      simp
    change (∫ r in Ioo (0 : ℝ) 1, Complex.ofRealCLM (r ^ Module.finrank ℝ E)) = _
    rw [Complex.ofRealCLM.integral_comp_comm hint_on, hreal]; rfl
  change (Module.finrank ℝ F : ℂ) * ∫ x in ball (0 : F) 1 \ {0}, hF x = _
  rw [hcone_eq_sector, hpull_e, hjac, hs_congr, hprod_split, hr_int, ← hdim]
  have hne : ((Module.finrank ℝ E : ℂ) + 1) ≠ 0 := by
    exact_mod_cast Nat.succ_ne_zero (Module.finrank ℝ E)
  simp_rw [Complex.real_smul]; push_cast; field_simp [hne]

/-- **Spherical cap change-of-variables formula**: for $g \colon S(F) \to \mathbb{C}$ vanishing
whenever $\langle \theta, \zeta \rangle \le 1 / 2$, the surface integral over `sphere (0 : F) 1`
equals the integral over `ball (0 : E) 1` against `lambertSphereCapPoint hU`. -/
theorem integral_toSphere_eq_lambertSphereCap {F E : Type*}
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
    [MeasurableSpace F] [BorelSpace F]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    {θ : sphere (0 : F) 1} {U : E →ₗᵢ[ℝ] F} (hU : ∀ u, ⟪(θ : F), U u⟫_ℝ = 0)
    (hdim : Module.finrank ℝ E + 1 = Module.finrank ℝ F) {g : sphere (0 : F) 1 → ℂ}
    (hg : ∀ ζ : sphere (0 : F) 1, ⟪(θ : F), (ζ : F)⟫_ℝ ≤ 1 / 2 → g ζ = 0) :
    ∫ ζ : sphere (0 : F) 1, g ζ ∂(volume : Measure F).toSphere =
      ∫ u in ball (0 : E) 1,
        ((1 - ‖u‖ ^ 2 / 4) ^ (((Module.finrank ℝ E : ℝ) - 2) / 2) : ℝ) •
          g (lambertSphereCapPoint hU u) := by
  classical
  let gExt : F → ℂ := fun x ↦ if hx : x ∈ sphere (0 : F) 1 then g ⟨x, hx⟩ else 0
  have h1 : (∫ ζ : sphere (0 : F) 1, g ζ ∂(volume : Measure F).toSphere) =
      ∫ ζ : sphere (0 : F) 1, gExt (ζ : F) ∂(volume : Measure F).toSphere := by
    congr 1 with ζ; exact (dite_eq_left_iff.mpr fun h ↦ absurd ζ.property h).symm
  rw [h1, integral_toSphere_coe_eq_lambertSphereCap hU hdim
    (fun ζ hζ ↦ by
      dsimp [gExt]
      exact (dite_eq_left_iff.mpr fun h ↦ absurd ζ.property h).trans (hg ζ hζ))]
  refine setIntegral_congr_fun measurableSet_ball fun u hu ↦ ?_
  have hu2 : ‖u‖ ≤ 2 := (mem_ball_zero_iff.mp hu).le.trans (by norm_num)
  have hmem := lambertSphereCap_mem_sphere hU hu2
  dsimp [gExt]; split_ifs
  congr 2; ext; simp [lambertSphereCapPoint, hu2]

end LambertJacobian

/-! ### Smooth pullback jet helper and stationary phase on $S(F_-) \times S(F_+)$ -/

section SphereProdStationary

private lemma contDiffOn_lambertSphereCap {F E : Type*}
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (θ : sphere (0 : F) 1) (U : E →ₗᵢ[ℝ] F) :
    ContDiffOn ℝ ∞ (lambertSphereCap θ U) (ball (0 : E) (7 / 4)) := fun u hu ↦ by
  rw [mem_ball_zero_iff] at hu
  have hpos : 1 - ‖u‖ ^ 2 / 4 ≠ 0 := by nlinarith [norm_nonneg u]
  have hnsq : ContDiff ℝ ∞ (fun v : E ↦ ‖v‖ ^ 2) := contDiff_norm_sq ℝ
  exact (((contDiffAt_const.sub (hnsq.contDiffAt.div_const 2)).smul contDiffAt_const).add
    (((contDiffAt_const.sub (hnsq.contDiffAt.div_const 4)).sqrt hpos).smul
      U.toContinuousLinearMap.contDiff.contDiffAt)).contDiffWithinAt

private lemma contDiffOn_capWeight {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] (p : ℝ) :
    ContDiffOn ℝ ∞ (fun u : E ↦ (1 - ‖u‖ ^ 2 / 4) ^ p) (ball (0 : E) (7 / 4)) := fun u hu ↦ by
  rw [mem_ball_zero_iff] at hu
  exact ((contDiffAt_const.sub ((contDiff_norm_sq ℝ).contDiffAt.div_const 4)).rpow_const_of_ne
    (by nlinarith [norm_nonneg u])).contDiffWithinAt

private lemma exists_pullback_jet_bound {X Y : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {O : Set X} {V : Set Y} {R : ℝ} (hO : IsOpen O) (hV : IsOpen V)
    (hRO : closedBall (0 : X) R ⊆ O)
    {W : X → ℂ} (hW : ContDiff ℝ ∞ W) (hW_supp : tsupport W ⊆ closedBall (0 : X) R)
    {Φ : X → Y} (hΦ : ContDiffOn ℝ ∞ Φ O) (hΦ_maps : MapsTo Φ O V) (m : ℕ) :
    ∃ M > 0, ∀ {G : Y → ℂ} {A : ℝ}, 0 ≤ A → ContDiffOn ℝ m G V →
      (∀ k ≤ m, ∀ y ∈ V, ‖iteratedFDeriv ℝ k G y‖ ≤ A) →
      ContDiff ℝ m (fun x ↦ W x * G (Φ x)) ∧
        tsupport (fun x ↦ W x * G (Φ x)) ⊆ closedBall (0 : X) R ∧
        ∀ k ≤ m, ∀ x, ‖iteratedFDeriv ℝ k (fun x ↦ W x * G (Φ x)) x‖ ≤ M * A := by
  let L : X → ℂ →L[ℝ] ℂ := fun x ↦ (ContinuousLinearMap.lsmul ℂ ℂ (W x)).restrictScalars ℝ
  let L_op_lm : ℂ →ₗ[ℝ] (ℂ →L[ℝ] ℂ) :=
    { toFun := fun c ↦ (ContinuousLinearMap.lsmul ℂ ℂ c).restrictScalars ℝ
      map_add' := fun a b ↦ ContinuousLinearMap.ext fun z ↦ by simp
      map_smul' := fun r a ↦ ContinuousLinearMap.ext fun z ↦ by simp [Algebra.smul_def]; ring }
  let L_op : ℂ →L[ℝ] (ℂ →L[ℝ] ℂ) := L_op_lm.mkContinuous 1 fun c ↦ by
    rw [one_mul]
    exact ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg c) fun z ↦ by
      change ‖c * z‖ ≤ ‖c‖ * ‖z‖; rw [norm_mul]
  have hL : ContDiff ℝ ∞ L := L_op.contDiff.comp hW
  choose C_seq hC_seq using fun k : ℕ ↦
    (hL.contDiffOn.of_le (by simp)).exists_norm_iteratedFDerivWithin_clm_apply_comp_le
      (hΦ.of_le (by simp)) hO.uniqueDiffOn hV.uniqueDiffOn hΦ_maps (isCompact_closedBall 0 R) hRO
  let M : ℝ := (∑ k ∈ Finset.range (m + 1), max 0 (C_seq k)) + 1
  refine ⟨M, by positivity, fun {G A} hA hG hGA ↦ ?_⟩
  have hsupp_sub : tsupport (fun x ↦ W x * G (Φ x)) ⊆ tsupport W :=
    closure_mono fun x hx ↦ left_ne_zero_of_mul hx
  have hcd : ContDiff ℝ m (fun x ↦ W x * G (Φ x)) := contDiff_iff_contDiffAt.mpr fun x ↦ by
    by_cases hx : x ∈ tsupport W
    · have hxO : x ∈ O := hRO (hW_supp hx)
      exact (hW.of_le (by simp)).contDiffAt.mul
        (((hG.comp (hΦ.of_le (by simp)) hΦ_maps) x hxO).contDiffAt (hO.mem_nhds hxO))
    · refine (contDiffAt_const (c := (0 : ℂ))).congr_of_eventuallyEq ?_
      filter_upwards [(isClosed_tsupport W).isOpen_compl.mem_nhds hx] with z hz
      rw [image_eq_zero_of_notMem_tsupport hz, zero_mul]
  refine ⟨hcd, hsupp_sub.trans hW_supp, fun k hk x ↦ ?_⟩
  by_cases hxR : x ∈ closedBall (0 : X) R
  · have h1 := hC_seq k G (hG.of_le (by exact_mod_cast hk)) A (fun i hi z hz ↦ by
      rw [iteratedFDerivWithin_of_isOpen i hV (hΦ_maps (hRO hz))]
      exact hGA i (hi.trans hk) (Φ z) (hΦ_maps (hRO hz))) x hxR
    rw [iteratedFDerivWithin_of_isOpen k hO (hRO hxR)] at h1
    have hCk_le : C_seq k ≤ M := by
      have hle_sum := Finset.single_le_sum (f := fun j ↦ max 0 (C_seq j))
        (fun _ _ ↦ le_max_left _ _) (Finset.mem_range_succ_iff.mpr hk)
      linarith [le_max_right 0 (C_seq k)]
    have h2 : ‖iteratedFDeriv ℝ k (fun x ↦ W x * G (Φ x)) x‖ ≤ C_seq k * A := by
      simpa [L, L_op, L_op_lm] using h1
    exact h2.trans (mul_le_mul_of_nonneg_right hCk_le hA)
  · have hx_not : x ∉ tsupport (fun z ↦ W z * G (Φ z)) := fun h ↦ hxR (hsupp_sub.trans hW_supp h)
    have hev : (fun z ↦ W z * G (Φ z)) =ᶠ[𝓝 x] 0 := by
      filter_upwards [(isClosed_tsupport _).isOpen_compl.mem_nhds hx_not] with z hz
      exact image_eq_zero_of_notMem_tsupport (f := fun z ↦ W z * G (Φ z)) hz
    rw [(hev.iteratedFDeriv ℝ k).eq_of_nhds]
    change ‖iteratedFDeriv ℝ k (0 : X → ℂ) x‖ ≤ _
    rw [iteratedFDeriv_zero, Pi.zero_apply, norm_zero]; exact mul_nonneg (by positivity) hA

private lemma half_lt_inner_of_norm_sub_le {F : Type*}
    [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    {θ ζ : sphere (0 : F) 1} (h : ‖(ζ : F) - (θ : F)‖ ≤ 1 / 2) :
    (1 / 2 : ℝ) < ⟪(θ : F), (ζ : F)⟫_ℝ := by
  have hsq : ‖(ζ : F) - (θ : F)‖ ^ 2 ≤ 1 / 4 := by nlinarith [norm_nonneg ((ζ : F) - (θ : F))]
  rw [norm_sub_sq_real, norm_eq_of_mem_sphere ζ, norm_eq_of_mem_sphere θ, real_inner_comm] at hsq
  linarith

/-- **Stationary phase for linear height differences on $S(F_-) \times S(F_+)$**: around the
critical point $(\theta, \omega) \in S(F_-) \times S(F_+)$ ($\dim F_- = d + 1 \ge 1$,
$\dim F_+ = n + 1 \ge 1$), the oscillatory integral of
$e^{i \lambda (\langle \theta, \zeta \rangle - \langle \omega, \sigma \rangle)} G(\zeta, \sigma)$
differs from $(2\pi / \lambda)^{(d + n) / 2} e^{i \pi (n - d) / 4} G(\theta, \omega)$ by at most
$C A \lambda^{-(d + n + 1) / 2}$. -/
theorem exists_sphereProd_heightDiff_stationaryPhase {Fm Fp : Type*}
    [NormedAddCommGroup Fm] [InnerProductSpace ℝ Fm] [FiniteDimensional ℝ Fm]
    [MeasurableSpace Fm] [BorelSpace Fm]
    [NormedAddCommGroup Fp] [InnerProductSpace ℝ Fp] [FiniteDimensional ℝ Fp]
    [MeasurableSpace Fp] [BorelSpace Fp]
    (hFm : 1 ≤ Module.finrank ℝ Fm) (hFp : 1 ≤ Module.finrank ℝ Fp)
    (θ : sphere (0 : Fm) 1) (om : sphere (0 : Fp) 1) :
    let d := Module.finrank ℝ Fm - 1
    let n := Module.finrank ℝ Fp - 1
    ∃ C > 0, ∀ {G : WithLp 2 (Fm × Fp) → ℂ} {A : ℝ},
      0 ≤ A →
      ContDiffOn ℝ (d + n + 2 : ℕ) G (ball (WithLp.toLp 2 ((θ : Fm), (om : Fp))) 1) →
      (∀ (ζ : sphere (0 : Fm) 1) (σ : sphere (0 : Fp) 1),
        G (WithLp.toLp 2 ((ζ : Fm), (σ : Fp))) ≠ 0 →
          ‖(ζ : Fm) - (θ : Fm)‖ ≤ 1 / 2 ∧ ‖(σ : Fp) - (om : Fp)‖ ≤ 1 / 2) →
      (∀ k ≤ d + n + 2, ∀ z ∈ ball (WithLp.toLp 2 ((θ : Fm), (om : Fp))) 1,
        ‖iteratedFDeriv ℝ k G z‖ ≤ A) →
      ∀ {lam : ℝ}, 0 < lam →
        ‖(∫ p : sphere (0 : Fm) 1 × sphere (0 : Fp) 1,
            Complex.exp (Complex.I *
              ((lam * (⟪(θ : Fm), (p.1 : Fm)⟫_ℝ - ⟪(om : Fp), (p.2 : Fp)⟫_ℝ) : ℝ) : ℂ)) *
              G (WithLp.toLp 2 ((p.1 : Fm), (p.2 : Fp)))
            ∂(((volume : Measure Fm).toSphere).prod ((volume : Measure Fp).toSphere))) -
          (((2 * Real.pi / lam) ^ (((d + n : ℝ) / 2)) : ℝ) : ℂ) *
            Complex.exp (Complex.I * ((Real.pi * ((n : ℝ) - (d : ℝ)) / 4 : ℝ) : ℂ)) *
            G (WithLp.toLp 2 ((θ : Fm), (om : Fp)))‖ ≤
          C * A * lam ^ (-(((d + n + 1 : ℝ) / 2))) := by
  intro d n
  have hd1 : d + 1 = Module.finrank ℝ Fm := Nat.sub_add_cancel hFm
  have hn1 : n + 1 = Module.finrank ℝ Fp := Nat.sub_add_cancel hFp
  obtain ⟨Um, hUm⟩ := exists_orthogonal_linearIsometry hd1.symm θ
  obtain ⟨Up, hUp⟩ := exists_orthogonal_linearIsometry hn1.symm om
  let Em := EuclideanSpace ℝ (Fin d); let Ep := EuclideanSpace ℝ (Fin n)
  let P := WithLp 2 (Em × Ep)
  have hfinEm : Module.finrank ℝ Em = d := finrank_euclideanSpace_fin
  have hfinEp : Module.finrank ℝ Ep = n := finrank_euclideanSpace_fin
  let p₀ : WithLp 2 (Fm × Fp) := WithLp.toLp 2 ((θ : Fm), (om : Fp))
  let Φ : P → WithLp 2 (Fm × Fp) := fun z ↦
    WithLp.toLp 2 (lambertSphereCap θ Um z.ofLp.1, lambertSphereCap om Up z.ofLp.2)
  let O : Set P := ball (0 : P) (15 / 16)
  have hRO : closedBall (0 : P) (7 / 8) ⊆ O := closedBall_subset_ball (by norm_num)
  have hΦ_smooth : ContDiffOn ℝ ∞ Φ O := fun z hz ↦ by
    have hnorm : ‖z‖ < 15 / 16 := mem_ball_zero_iff.mp hz
    have hu : z.ofLp.1 ∈ ball (0 : Em) (7 / 4) :=
      mem_ball_zero_iff.mpr ((norm_ofLp_fst_le z).trans_lt (hnorm.trans (by norm_num)))
    have hw : z.ofLp.2 ∈ ball (0 : Ep) (7 / 4) :=
      mem_ball_zero_iff.mpr ((norm_ofLp_snd_le z).trans_lt (hnorm.trans (by norm_num)))
    exact ((WithLp.prodContinuousLinearEquiv 2 ℝ Fm Fp).symm.contDiff.contDiffAt.comp z
      ((((contDiffOn_lambertSphereCap θ Um z.ofLp.1 hu).contDiffAt
          (isOpen_ball.mem_nhds hu)).comp z (WithLp.fstL 2 ℝ Em Ep).contDiff.contDiffAt).prodMk
        (((contDiffOn_lambertSphereCap om Up z.ofLp.2 hw).contDiffAt
          (isOpen_ball.mem_nhds hw)).comp z (WithLp.sndL 2 ℝ Em Ep).contDiff.contDiffAt))
      ).contDiffWithinAt
  have hΦ_maps : MapsTo Φ O (ball p₀ 1) := fun z hz ↦ by
    have hnorm : ‖z‖ < 15 / 16 := mem_ball_zero_iff.mp hz
    have hu2 : ‖z.ofLp.1‖ ≤ 2 := (norm_ofLp_fst_le z).trans (hnorm.le.trans (by norm_num))
    have hw2 : ‖z.ofLp.2‖ ≤ 2 := (norm_ofLp_snd_le z).trans (hnorm.le.trans (by norm_num))
    rw [mem_ball, dist_eq_norm]
    have hd_sq : ‖Φ z - p₀‖ ^ 2 = ‖z‖ ^ 2 := by
      rw [withLp_norm_sq]
      change ‖lambertSphereCap θ Um z.ofLp.1 - (θ : Fm)‖ ^ 2 +
          ‖lambertSphereCap om Up z.ofLp.2 - (om : Fp)‖ ^ 2 = _
      rw [norm_lambertSphereCap_sub hUm hu2, norm_lambertSphereCap_sub hUp hw2, ← withLp_norm_sq z]
    linarith [(sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hd_sq]
  let χ : ContDiffBump (0 : P) := ⟨3 / 4, 7 / 8, by norm_num, by norm_num⟩
  let J : P → ℝ := fun z ↦
    (1 - ‖z.ofLp.1‖ ^ 2 / 4) ^ (((d : ℝ) - 2) / 2) *
      (1 - ‖z.ofLp.2‖ ^ 2 / 4) ^ (((n : ℝ) - 2) / 2)
  have hJ_smooth : ContDiffOn ℝ ∞ J O := fun z hz ↦ by
    have hnorm : ‖z‖ < 15 / 16 := mem_ball_zero_iff.mp hz
    have hu : z.ofLp.1 ∈ ball (0 : Em) (7 / 4) :=
      mem_ball_zero_iff.mpr ((norm_ofLp_fst_le z).trans_lt (hnorm.trans (by norm_num)))
    have hw : z.ofLp.2 ∈ ball (0 : Ep) (7 / 4) :=
      mem_ball_zero_iff.mpr ((norm_ofLp_snd_le z).trans_lt (hnorm.trans (by norm_num)))
    exact ((((contDiffOn_capWeight (((d : ℝ) - 2) / 2) z.ofLp.1 hu).contDiffAt
      (isOpen_ball.mem_nhds hu)).comp z (WithLp.fstL 2 ℝ Em Ep).contDiff.contDiffAt).mul
      (((contDiffOn_capWeight (((n : ℝ) - 2) / 2) z.ofLp.2 hw).contDiffAt
        (isOpen_ball.mem_nhds hw)).comp z
        (WithLp.sndL 2 ℝ Em Ep).contDiff.contDiffAt)).contDiffWithinAt
  let W : P → ℂ := fun z ↦ ((χ z * J z : ℝ) : ℂ)
  have hW_supp : tsupport W ⊆ closedBall (0 : P) (7 / 8) := by
    have hsub : support W ⊆ support χ := fun z hz h0 ↦ hz (by simp [W, h0])
    exact (closure_mono hsub).trans χ.tsupport_eq.le
  have hW_smooth : ContDiff ℝ ∞ W :=
    Complex.ofRealCLM.contDiff.comp <| contDiff_iff_contDiffAt.mpr fun z ↦ by
      by_cases hz : z ∈ tsupport χ
      · have hzO : z ∈ O := hRO (χ.tsupport_eq.le hz)
        exact χ.contDiff.contDiffAt.mul ((hJ_smooth z hzO).contDiffAt (isOpen_ball.mem_nhds hzO))
      · refine (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
        filter_upwards [(isClosed_tsupport χ).isOpen_compl.mem_nhds hz] with y hy
        change χ y * J y = 0; rw [image_eq_zero_of_notMem_tsupport hy, zero_mul]
  obtain ⟨M₀, hM₀_pos, hM₀⟩ := exists_pullback_jet_bound isOpen_ball isOpen_ball hRO
    hW_smooth hW_supp hΦ_smooth hΦ_maps (d + n + 2)
  obtain ⟨C_quad, hC_quad_pos, hC_quad⟩ :=
    exists_norm_splitQuadraticIntegral_sub_leading_le Em Ep (R := 7 / 8) (by norm_num)
  refine ⟨C_quad * M₀, by positivity, fun {G A} hA hG hG_supp hGA {lam} hlam ↦ ?_⟩
  obtain ⟨hf_cd, hf_supp, hf_jet⟩ := hM₀ hA hG hGA
  let fG : P → ℂ := fun z ↦ W z * G (Φ z)
  have hfG0 : fG 0 = G p₀ := by
    simp [fG, W, J, Φ, p₀, χ.one_of_mem_closedBall (mem_closedBall_self (by norm_num))]
  let emb : sphere (0 : Fm) 1 × sphere (0 : Fp) 1 → WithLp 2 (Fm × Fp) :=
    fun p ↦ WithLp.toLp 2 ((p.1 : Fm), (p.2 : Fp))
  have hcEmb : Continuous emb :=
    (WithLp.prodContinuousLinearEquiv 2 ℝ Fm Fp).symm.continuous.comp
      ((continuous_subtypeVal.comp continuous_fst).prodMk
        (continuous_subtypeVal.comp continuous_snd))
  have hsphere_cont : Continuous fun p ↦ G (emb p) :=
    continuous_iff_continuousAt.mpr fun ⟨ζ, σ⟩ ↦ by
    by_cases hnear : ‖(ζ : Fm) - (θ : Fm)‖ ^ 2 + ‖(σ : Fp) - (om : Fp)‖ ^ 2 < 3 / 4
    · have hp_mem : emb (ζ, σ) ∈ ball p₀ 1 := by
        rw [mem_ball, dist_eq_norm]
        have hsq : ‖emb (ζ, σ) - p₀‖ ^ 2 < 3 / 4 := by rwa [withLp_norm_sq]
        nlinarith [norm_nonneg (emb (ζ, σ) - p₀)]
      exact ContinuousAt.comp (f := emb)
        ((hG _ hp_mem).continuousWithinAt.continuousAt (isOpen_ball.mem_nhds hp_mem))
        hcEmb.continuousAt
    · have hfar : 1 / 2 < ‖(ζ : Fm) - (θ : Fm)‖ ∨ 1 / 2 < ‖(σ : Fp) - (om : Fp)‖ := by
        by_contra! hle; apply hnear
        nlinarith [norm_nonneg ((ζ : Fm) - (θ : Fm)), norm_nonneg ((σ : Fp) - (om : Fp))]
      have hopen : IsOpen {p : sphere (0 : Fm) 1 × sphere (0 : Fp) 1 |
          1 / 2 < ‖(p.1 : Fm) - (θ : Fm)‖ ∨ 1 / 2 < ‖(p.2 : Fp) - (om : Fp)‖} :=
        (isOpen_lt continuous_const
          (((continuous_subtypeVal.comp continuous_fst).sub continuous_const).norm)).union
          (isOpen_lt continuous_const
            (((continuous_subtypeVal.comp continuous_snd).sub continuous_const).norm))
      refine continuousAt_const.congr (f := fun _ ↦ (0 : ℂ)) ?_
      filter_upwards [hopen.mem_nhds hfar] with q hq
      symm; by_contra hne
      obtain ⟨h1, h2⟩ := hG_supp q.1 q.2 hne
      rcases hq with hq | hq <;> linarith
  let S_int : sphere (0 : Fm) 1 × sphere (0 : Fp) 1 → ℂ := fun p ↦
    Complex.exp (Complex.I *
      ((lam * (⟪(θ : Fm), (p.1 : Fm)⟫_ℝ - ⟪(om : Fp), (p.2 : Fp)⟫_ℝ) : ℝ) : ℂ)) * G (emb p)
  have hS_int : Integrable S_int
      (((volume : Measure Fm).toSphere).prod ((volume : Measure Fp).toSphere)) :=
    ((by fun_prop : Continuous fun p : sphere (0 : Fm) 1 × sphere (0 : Fp) 1 ↦
      Complex.exp (Complex.I *
        ((lam * (⟪(θ : Fm), (p.1 : Fm)⟫_ℝ - ⟪(om : Fp), (p.2 : Fp)⟫_ℝ) : ℝ) : ℂ))).mul
      hsphere_cont).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace S_int)
  have hEq_int : (∫ p, S_int p
        ∂(((volume : Measure Fm).toSphere).prod ((volume : Measure Fp).toSphere))) =
      splitQuadraticIntegral fG lam := by
    rw [integral_prod S_int hS_int]
    have hinner : ∀ ζ : sphere (0 : Fm) 1,
        (∫ σ : sphere (0 : Fp) 1, S_int (ζ, σ) ∂(volume : Measure Fp).toSphere) =
          ∫ w in ball (0 : Ep) 1,
            (((1 - ‖w‖ ^ 2 / 4) ^ (((n : ℝ) - 2) / 2) : ℝ) : ℂ) *
              (Complex.exp (Complex.I *
                ((lam * (⟪(θ : Fm), (ζ : Fm)⟫_ℝ - (1 - ‖w‖ ^ 2 / 2)) : ℝ) : ℂ)) *
                G (WithLp.toLp 2 ((ζ : Fm), lambertSphereCap om Up w))) := fun ζ ↦ by
      have h1 := integral_toSphere_coe_eq_lambertSphereCap hUp (by rw [hfinEp, hn1])
        (g := fun y ↦
          Complex.exp (Complex.I * ((lam * (⟪(θ : Fm), (ζ : Fm)⟫_ℝ - ⟪(om : Fp), y⟫_ℝ) : ℝ) : ℂ)) *
            G (WithLp.toLp 2 ((ζ : Fm), y))) fun σ hσ ↦ by
          by_cases hG0 : G (WithLp.toLp 2 ((ζ : Fm), (σ : Fp))) = 0
          · simp [hG0]
          · exfalso; linarith [half_lt_inner_of_norm_sub_le (hG_supp ζ σ hG0).2]
      rw [hfinEp] at h1
      exact h1.trans (setIntegral_congr_fun measurableSet_ball fun w _ ↦ by
        simp [inner_lambertSphereCap hUp w, Complex.real_smul])
    simp_rw [hinner]
    let gζ : Fm → ℂ := fun x ↦ ∫ w in ball (0 : Ep) 1,
      (((1 - ‖w‖ ^ 2 / 4) ^ (((n : ℝ) - 2) / 2) : ℝ) : ℂ) *
        (Complex.exp (Complex.I * ((lam * (⟪(θ : Fm), x⟫_ℝ - (1 - ‖w‖ ^ 2 / 2)) : ℝ) : ℂ)) *
          G (WithLp.toLp 2 (x, lambertSphereCap om Up w)))
    have houter := integral_toSphere_coe_eq_lambertSphereCap hUm (by rw [hfinEm, hd1])
      (g := gζ) fun ζ hζ ↦ by
        refine (setIntegral_congr_fun measurableSet_ball fun w hw ↦ ?_).trans
          (integral_zero _ _)
        have hw2 : ‖w‖ ≤ 2 := (mem_ball_zero_iff.mp hw).le.trans (by norm_num)
        have h0 : G (WithLp.toLp 2 ((ζ : Fm), lambertSphereCap om Up w)) = 0 := by
          by_contra hne
          linarith [half_lt_inner_of_norm_sub_le
            (hG_supp ζ ⟨lambertSphereCap om Up w, lambertSphereCap_mem_sphere hUp hw2⟩ hne).1]
        simp [h0]
    change ∫ ζ : sphere (0 : Fm) 1, gζ (ζ : Fm) ∂(volume : Measure Fm).toSphere = _
    rw [houter, hfinEm]; symm
    rw [splitQuadraticIntegral_def,
      ← (WithLp.volume_preserving_toLp Em Ep).integral_comp
        (MeasurableEquiv.toLp 2 (Em × Ep)).measurableEmbedding]
    have hfG_int : Integrable (fun q : Em × Ep ↦
        Complex.exp (Complex.I * ((lam * splitQuadraticPhase (WithLp.toLp 2 q) : ℝ) : ℂ)) *
          fG (WithLp.toLp 2 q)) :=
      (WithLp.volume_preserving_toLp Em Ep).integrable_comp_emb
        (MeasurableEquiv.toLp 2 (Em × Ep)).measurableEmbedding |>.mpr <|
        ((by fun_prop : Continuous fun z : P ↦
          Complex.exp (Complex.I * ((lam * splitQuadraticPhase z : ℝ) : ℂ))).mul
          hf_cd.continuous).integrable_of_hasCompactSupport
          (HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall 0 (7 / 8))
            ((subset_tsupport _).trans
              ((closure_mono fun z hz ↦ right_ne_zero_of_mul hz).trans hf_supp)))
    change ∫ q : Em × Ep, _ ∂((volume : Measure Em).prod (volume : Measure Ep)) = _
    rw [integral_prod _ hfG_int]
    have hball_u : ∀ u : Em, u ∉ ball (0 : Em) 1 →
        (∫ w : Ep, Complex.exp (Complex.I *
            ((lam * splitQuadraticPhase (WithLp.toLp 2 (u, w)) : ℝ) : ℂ)) *
          fG (WithLp.toLp 2 (u, w))) = 0 := fun u hu ↦ by
      have hz0 : ∀ w : Ep, fG (WithLp.toLp 2 (u, w)) = 0 := fun w ↦
        image_eq_zero_of_notMem_tsupport fun hmem ↦ hu <| mem_ball_zero_iff.mpr <|
          (norm_ofLp_fst_le (WithLp.toLp 2 (u, w))).trans_lt
            ((mem_closedBall_zero_iff.mp (hf_supp hmem)).trans_lt (by norm_num))
      simp [hz0]
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hball_u]
    refine setIntegral_congr_fun measurableSet_ball fun u hu ↦ ?_
    dsimp [gζ]; rw [← integral_const_mul]
    have hball_w : ∀ w : Ep, w ∉ ball (0 : Ep) 1 →
        Complex.exp (Complex.I * ((lam * splitQuadraticPhase (WithLp.toLp 2 (u, w)) : ℝ) : ℂ)) *
          fG (WithLp.toLp 2 (u, w)) = 0 := fun w hw ↦ by
      have hz0 : fG (WithLp.toLp 2 (u, w)) = 0 :=
        image_eq_zero_of_notMem_tsupport fun hmem ↦ hw <| mem_ball_zero_iff.mpr <|
          (norm_ofLp_snd_le (WithLp.toLp 2 (u, w))).trans_lt
            ((mem_closedBall_zero_iff.mp (hf_supp hmem)).trans_lt (by norm_num))
      simp [hz0]
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hball_w]
    refine setIntegral_congr_fun measurableSet_ball fun w hw ↦ ?_
    have hu2 : ‖u‖ ≤ 2 := (mem_ball_zero_iff.mp hu).le.trans (by norm_num)
    have hw2 : ‖w‖ ≤ 2 := (mem_ball_zero_iff.mp hw).le.trans (by norm_num)
    by_cases hG0 : G (WithLp.toLp 2 (lambertSphereCap θ Um u, lambertSphereCap om Up w)) = 0
    · simp [fG, Φ, hG0]
    · obtain ⟨h1, h2⟩ := hG_supp
        ⟨lambertSphereCap θ Um u, lambertSphereCap_mem_sphere hUm hu2⟩
        ⟨lambertSphereCap om Up w, lambertSphereCap_mem_sphere hUp hw2⟩ hG0
      rw [norm_lambertSphereCap_sub hUm hu2] at h1
      rw [norm_lambertSphereCap_sub hUp hw2] at h2
      have hz_le : ‖WithLp.toLp 2 (u, w)‖ ≤ 3 / 4 :=
        (sq_le_sq₀ (norm_nonneg _) (by norm_num)).mp <| by
          rw [withLp_norm_sq]; dsimp; nlinarith [norm_nonneg u, norm_nonneg w]
      have hχ1 : χ (WithLp.toLp 2 (u, w)) = 1 :=
        χ.one_of_mem_closedBall (mem_closedBall_zero_iff.mpr hz_le)
      have hphase_eq : ⟪(θ : Fm), lambertSphereCap θ Um u⟫_ℝ - (1 - ‖w‖ ^ 2 / 2) =
          splitQuadraticPhase (WithLp.toLp 2 (u, w)) := by
        rw [inner_lambertSphereCap hUm u, splitQuadraticPhase_toLp]; ring
      dsimp [fG, W, J, Φ]; rw [hphase_eq, hχ1]; push_cast; ring
  have hquad := hC_quad (mul_nonneg hM₀_pos.le hA)
    (by simpa [hfinEm, hfinEp] using hf_cd) hf_supp
    (by simpa [hfinEm, hfinEp] using hf_jet) hlam
  change ‖∫ p, S_int p ∂(((volume : Measure Fm).toSphere).prod ((volume : Measure Fp).toSphere)) -
      (((2 * Real.pi / lam) ^ (((d + n : ℝ) / 2)) : ℝ) : ℂ) *
        Complex.exp (Complex.I * ((Real.pi * ((n : ℝ) - (d : ℝ)) / 4 : ℝ) : ℂ)) * G p₀‖ ≤ _
  simpa [hEq_int, hfG0, fG, hfinEm, hfinEp, mul_assoc] using hquad

/-- **Antipodal stationary phase on $S(F_-) \times S(F_+)$**: around $(-\theta, -\omega)$ with the
same height-difference phase $\langle \theta, \zeta \rangle - \langle \omega, \sigma \rangle$, the
leading phase conjugates to $e^{-i \pi (n - d) / 4} G(-\theta, -\omega)$ with
$O(\lambda^{-(d+n+1)/2})$ remainder. -/
theorem exists_sphereProd_heightDiff_stationaryPhase_neg {Fm Fp : Type*}
    [NormedAddCommGroup Fm] [InnerProductSpace ℝ Fm] [FiniteDimensional ℝ Fm]
    [MeasurableSpace Fm] [BorelSpace Fm]
    [NormedAddCommGroup Fp] [InnerProductSpace ℝ Fp] [FiniteDimensional ℝ Fp]
    [MeasurableSpace Fp] [BorelSpace Fp]
    (hFm : 1 ≤ Module.finrank ℝ Fm) (hFp : 1 ≤ Module.finrank ℝ Fp)
    (θ : sphere (0 : Fm) 1) (om : sphere (0 : Fp) 1) :
    let d := Module.finrank ℝ Fm - 1
    let n := Module.finrank ℝ Fp - 1
    ∃ C > 0, ∀ {G : WithLp 2 (Fm × Fp) → ℂ} {A : ℝ},
      0 ≤ A →
      ContDiffOn ℝ (d + n + 2 : ℕ) G (ball (WithLp.toLp 2 (-(θ : Fm), -(om : Fp))) 1) →
      (∀ (ζ : sphere (0 : Fm) 1) (σ : sphere (0 : Fp) 1),
        G (WithLp.toLp 2 ((ζ : Fm), (σ : Fp))) ≠ 0 →
          ‖(ζ : Fm) + (θ : Fm)‖ ≤ 1 / 2 ∧ ‖(σ : Fp) + (om : Fp)‖ ≤ 1 / 2) →
      (∀ k ≤ d + n + 2, ∀ z ∈ ball (WithLp.toLp 2 (-(θ : Fm), -(om : Fp))) 1,
        ‖iteratedFDeriv ℝ k G z‖ ≤ A) →
      ∀ {lam : ℝ}, 0 < lam →
        ‖(∫ p : sphere (0 : Fm) 1 × sphere (0 : Fp) 1,
            Complex.exp (Complex.I *
              ((lam * (⟪(θ : Fm), (p.1 : Fm)⟫_ℝ - ⟪(om : Fp), (p.2 : Fp)⟫_ℝ) : ℝ) : ℂ)) *
              G (WithLp.toLp 2 ((p.1 : Fm), (p.2 : Fp)))
            ∂(((volume : Measure Fm).toSphere).prod ((volume : Measure Fp).toSphere))) -
          (((2 * Real.pi / lam) ^ (((d + n : ℝ) / 2)) : ℝ) : ℂ) *
            Complex.exp (-Complex.I * ((Real.pi * ((n : ℝ) - (d : ℝ)) / 4 : ℝ) : ℂ)) *
            G (WithLp.toLp 2 (-(θ : Fm), -(om : Fp)))‖ ≤
          C * A * lam ^ (-(((d + n + 1 : ℝ) / 2))) := by
  intro d n
  obtain ⟨C, hC_pos, hC⟩ := exists_sphereProd_heightDiff_stationaryPhase hFm hFp (-θ) (-om)
  refine ⟨C, hC_pos, fun {G A} hA hG hG_supp hGA {lam} hlam ↦ ?_⟩
  let Gc : WithLp 2 (Fm × Fp) → ℂ := Complex.conjLIE ∘ G
  have hGc_cd : ContDiffOn ℝ (d + n + 2 : ℕ) Gc
      (ball (WithLp.toLp 2 ((↑(-θ) : Fm), (↑(-om) : Fp))) 1) :=
    Complex.conjLIE.toContinuousLinearEquiv.contDiff.comp_contDiffOn
      (by simpa [coe_neg_sphere] using hG)
  have hGc_jet : ∀ k ≤ d + n + 2,
      ∀ z ∈ ball (WithLp.toLp 2 ((↑(-θ) : Fm), (↑(-om) : Fp))) 1,
      ‖iteratedFDeriv ℝ k Gc z‖ ≤ A := fun k hk z hz ↦ by
    change ‖iteratedFDeriv ℝ k (Complex.conjLIE ∘ G) z‖ ≤ A
    rw [Complex.conjLIE.norm_iteratedFDeriv_comp_left G z k]
    exact hGA k hk z (by simpa [coe_neg_sphere] using hz)
  have hpos := hC hA hGc_cd
    (fun ζ σ hne ↦ by
      simpa [coe_neg_sphere, sub_neg_eq_add] using hG_supp ζ σ (by simpa [Gc] using hne))
    hGc_jet hlam
  rw [← Complex.conjLIE.norm_map]
  refine (le_of_eq ?_).trans hpos
  congr 1; simp only [Complex.conjLIE_apply, map_sub]; congr 1
  · have hint := (Complex.conjCLE.toContinuousLinearMap.integral_comp_comm'
      (μ := ((volume : Measure Fm).toSphere).prod ((volume : Measure Fp).toSphere))
      Complex.conjLIE.antilipschitzWith
      (fun p : sphere (0 : Fm) 1 × sphere (0 : Fp) 1 ↦
        Complex.exp (Complex.I *
          ((lam * (⟪(θ : Fm), (p.1 : Fm)⟫_ℝ - ⟪(om : Fp), (p.2 : Fp)⟫_ℝ) : ℝ) : ℂ)) *
          G (WithLp.toLp 2 ((p.1 : Fm), (p.2 : Fp))))).symm
    change Complex.conjCLE _ = _ at hint
    change starRingEnd ℂ _ = _
    rw [show (starRingEnd ℂ) (∫ p : sphere (0 : Fm) 1 × sphere (0 : Fp) 1,
          Complex.exp (Complex.I *
            ((lam * (⟪(θ : Fm), (p.1 : Fm)⟫_ℝ - ⟪(om : Fp), (p.2 : Fp)⟫_ℝ) : ℝ) : ℂ)) *
            G (WithLp.toLp 2 ((p.1 : Fm), (p.2 : Fp)))
          ∂(((volume : Measure Fm).toSphere).prod ((volume : Measure Fp).toSphere))) =
        Complex.conjCLE _ from rfl, hint]
    refine integral_congr_ae (ae_of_all _ fun p ↦ ?_)
    change (starRingEnd ℂ) (Complex.exp _ * G _) = _
    simp only [map_mul, ← Complex.exp_conj, conj_I, conj_ofReal,
      coe_neg_sphere, inner_neg_left]
    change _ = _ * Complex.conjLIE (G _)
    simp only [Complex.conjLIE_apply]
    congr 2; push_cast; ring
  · dsimp only [d, n, Gc, Function.comp_apply]
    simp only [map_mul, ← Complex.exp_conj, map_neg, conj_I, conj_ofReal,
      neg_neg, coe_neg_sphere]
    rfl

end SphereProdStationary

/-! ### Non-stationary rapid decay on $S(F)$ away from $\pm \theta$ -/

section NonstationarySphere

/-- **Non-stationary rapid decay on unit spheres**: for any pole $\theta \in S(F)$ and basepoint
$\zeta_0 \in S(F)$ with $\zeta_0 \neq \theta$ and $\zeta_0 \neq -\theta$, there exists
$\delta \in (0, 1 / 2)$ (independent of $k$) such that $C^k$ amplitudes supported within chordal
distance $\delta$ of $\zeta_0$ have $O((1 + |\lambda|)^{-k})$ spherical oscillatory integrals. -/
theorem exists_sphere_height_nonstationary_bound {F : Type*}
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
    [MeasurableSpace F] [BorelSpace F]
    {θ ζ₀ : sphere (0 : F) 1} (hζ₁ : ζ₀ ≠ θ) (hζ₂ : ζ₀ ≠ -θ) :
    ∃ δ ∈ Ioo (0 : ℝ) (1 / 2), ∀ k : ℕ, ∃ C > 0,
      ∀ {g : F → ℂ} {A : ℝ},
        0 ≤ A →
        ContDiffOn ℝ k g (ball (ζ₀ : F) (2 * δ)) →
        (∀ ζ : sphere (0 : F) 1, g (ζ : F) ≠ 0 → ‖(ζ : F) - (ζ₀ : F)‖ ≤ δ) →
        (∀ j ≤ k, ∀ x ∈ ball (ζ₀ : F) (2 * δ), ‖iteratedFDeriv ℝ j g x‖ ≤ A) →
        ∀ lam : ℝ,
          ‖∫ ζ : sphere (0 : F) 1,
              Complex.exp (Complex.I * ((lam * ⟪(θ : F), (ζ : F)⟫_ℝ : ℝ) : ℂ)) * g (ζ : F)
              ∂(volume : Measure F).toSphere‖ ≤
            C * A * (1 + |lam|) ^ (-(k : ℝ)) := by
  have : Nontrivial F := ⟨⟨(θ : F), 0, norm_ne_zero_iff.mp (by simp)⟩⟩
  let m : ℕ := Module.finrank ℝ F - 1
  have hm1 : m + 1 = Module.finrank ℝ F := Nat.sub_add_cancel Module.finrank_pos
  obtain ⟨U, hU⟩ := exists_orthogonal_linearIsometry hm1.symm ζ₀
  let E := EuclideanSpace ℝ (Fin m)
  have hfinE : Module.finrank ℝ E = m := finrank_euclideanSpace_fin
  let T := orthogSplitEquiv hU (by rw [hfinE, hm1])
  let zθ := T.symm (θ : F); let c_par : ℝ := zθ.ofLp.1; let v₀ : E := zθ.ofLp.2
  have hθ_decomp : (θ : F) = c_par • (ζ₀ : F) + U v₀ := by
    rw [← T.apply_symm_apply (θ : F)]
    exact orthogSplitEquiv_apply hU (by rw [hfinE, hm1]) c_par v₀
  have hv₀_pos : 0 < ‖v₀‖ := norm_pos_iff.mpr fun hv0 ↦ by
    have hsq : c_par ^ 2 + ‖v₀‖ ^ 2 = 1 := by
      have h1 : ‖zθ‖ ^ 2 = ‖(θ : F)‖ ^ 2 := by rw [T.symm.norm_map]
      rwa [withLp_norm_sq, Real.norm_eq_abs, sq_abs, norm_eq_of_mem_sphere θ, one_pow] at h1
    rw [hv0, norm_zero, zero_pow two_ne_zero, add_zero] at hsq
    rcases sq_eq_one_iff.mp hsq with hc | hc
    · exact hζ₁ (Subtype.ext (by rw [hθ_decomp, hc, hv0, map_zero, one_smul, add_zero]))
    · apply hζ₂; ext
      rw [coe_neg_sphere, hθ_decomp, hc, hv0, map_zero, neg_one_smul, add_zero, neg_neg]
  let ψ : E → ℝ := fun u ↦ ⟪(θ : F), lambertSphereCap ζ₀ U u⟫_ℝ
  have hψ_eq : ∀ u : E, ψ u = c_par * (1 - ‖u‖ ^ 2 / 2) +
      Real.sqrt (1 - ‖u‖ ^ 2 / 4) * ⟪v₀, u⟫_ℝ := fun u ↦ by
    dsimp [ψ]
    rw [hθ_decomp, lambertSphereCap, inner_add_left, inner_add_right, inner_add_right,
      inner_smul_left, inner_smul_right, inner_smul_left, inner_smul_right,
      inner_smul_right, inner_smul_right, real_inner_self_eq_norm_sq,
      norm_eq_of_mem_sphere ζ₀, one_pow, mul_one, hU u, real_inner_comm (ζ₀ : F) (U v₀),
      hU v₀, U.inner_map_map]
    simp
  have hψ_smooth : ContDiffOn ℝ ∞ ψ (ball (0 : E) (7 / 4)) :=
    (innerSL ℝ (θ : F)).contDiff.comp_contDiffOn (contDiffOn_lambertSphereCap ζ₀ U)
  have hgrad0 : ∇ ψ 0 = v₀ := by
    have hnsq0 : HasFDerivAt (fun u : E ↦ ‖u‖ ^ 2) (0 : E →L[ℝ] ℝ) 0 := by
      simpa using (hasStrictFDerivAt_norm_sq (0 : E)).hasFDerivAt
    have hf1 : HasFDerivAt (fun u : E ↦ c_par * (1 - ‖u‖ ^ 2 / 2)) (0 : E →L[ℝ] ℝ) 0 :=
      (((hasFDerivAt_const (1 : ℝ) (0 : E)).sub (hnsq0.mul_const (2⁻¹ : ℝ))).const_mul c_par
        |>.congr_fderiv (ContinuousLinearMap.ext fun _ ↦ by simp)
        |>.congr_of_eventuallyEq (Eventually.of_forall fun u ↦ by
          dsimp; rw [div_eq_mul_inv]))
    have hrad0 : HasFDerivAt (fun u : E ↦ 1 - ‖u‖ ^ 2 / 4) (0 : E →L[ℝ] ℝ) 0 :=
      ((hasFDerivAt_const (1 : ℝ) (0 : E)).sub (hnsq0.mul_const (4⁻¹ : ℝ))
        |>.congr_fderiv (ContinuousLinearMap.ext fun _ ↦ by simp)
        |>.congr_of_eventuallyEq (Eventually.of_forall fun u ↦ by
          dsimp; rw [div_eq_mul_inv]))
    have hsqrt0 : HasFDerivAt (fun u : E ↦ Real.sqrt (1 - ‖u‖ ^ 2 / 4)) (0 : E →L[ℝ] ℝ) 0 :=
      (hrad0.sqrt (by norm_num)).congr_fderiv (ContinuousLinearMap.ext fun _ ↦ by simp)
    have hf2 : HasFDerivAt (fun u : E ↦ Real.sqrt (1 - ‖u‖ ^ 2 / 4) * ⟪v₀, u⟫_ℝ)
        (innerSL ℝ v₀) 0 :=
      (hsqrt0.mul (innerSL ℝ v₀).hasFDerivAt).congr_fderiv
        (ContinuousLinearMap.ext fun _ ↦ by simp)
        |>.congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ rfl)
    have hfψ : HasFDerivAt ψ (toDual ℝ E v₀) 0 := by
      have hdual : toDual ℝ E v₀ = innerSL ℝ v₀ := ContinuousLinearMap.ext fun _ ↦ rfl
      rw [hdual]
      exact ((hf1.add hf2).congr_fderiv (ContinuousLinearMap.ext fun _ ↦ by simp)
        |>.congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ rfl)).congr_of_eventuallyEq
        (Eventually.of_forall hψ_eq)
    exact (hasGradientAt_iff_hasFDerivAt.mpr hfψ).gradient
  have hgrad_cont : ContinuousAt (fun u : E ↦ ‖∇ ψ u‖) 0 :=
    (((hψ_smooth 0 (mem_ball_self (by norm_num))).contDiffAt
      (isOpen_ball.mem_nhds (mem_ball_self (by norm_num)))).gradient_right (m := 0)
      (by simp)).continuousAt.norm
  obtain ⟨r₀, hr₀_pos, hr₀⟩ := Metric.eventually_nhds_iff_ball.mp
    (hgrad_cont.eventually (le_mem_nhds (by
      change ‖v₀‖ / 2 < ‖∇ ψ (0 : E)‖; rw [hgrad0]; linarith)))
  let δ : ℝ := min (1 / 4) (r₀ / 2)
  have hδ_pos : 0 < δ := lt_min (by norm_num) (by positivity)
  have hδ_le : δ ≤ 1 / 4 := min_le_left _ _
  refine ⟨δ, ⟨hδ_pos, hδ_le.trans_lt (by norm_num)⟩, fun k ↦ ?_⟩
  let R : ℝ := 3 * δ / 2; have hR_pos : 0 < R := by positivity
  let U_dom : Set E := ball (0 : E) (13 * δ / 8); let V_dom : Set E := ball (0 : E) (7 * δ / 4)
  have hRU : closedBall (0 : E) R ⊆ U_dom := closedBall_subset_ball (by dsimp [R]; linarith)
  have hUV_clos : closedBall (0 : E) (13 * δ / 8) ⊆ V_dom := closedBall_subset_ball (by linarith)
  have hRV : closedBall (0 : E) R ⊆ V_dom := closedBall_subset_ball (by dsimp [R]; linarith)
  have hV_sub_74 : V_dom ⊆ ball (0 : E) (7 / 4) := ball_subset_ball (by linarith)
  obtain ⟨B₀, _, hB₀⟩ := (hψ_smooth.mono hV_sub_74).of_le (by simp : ((k + 1 : ℕ) : _) ≤ ∞)
    |>.exists_nonneg_bound_iteratedFDeriv_of_isOpen isOpen_ball
      (isCompact_closedBall (0 : E) (13 * δ / 8)) hUV_clos
  let B : ℝ := B₀ + 1
  have hgrad_lb : ∀ u ∈ closedBall (0 : E) R, ‖v₀‖ / 2 ≤ ‖∇ ψ u‖ := fun u hu ↦
    hr₀ u (mem_ball_zero_iff.mpr <| by
      have huR : ‖u‖ ≤ 3 * δ / 2 := mem_closedBall_zero_iff.mp hu
      have hδr : δ ≤ r₀ / 2 := min_le_right _ _
      linarith)
  let χ : ContDiffBump (0 : E) := ⟨δ, R, hδ_pos, by dsimp [R]; linarith⟩
  let W : E → ℂ := fun u ↦ ((χ u * (1 - ‖u‖ ^ 2 / 4) ^ (((m : ℝ) - 2) / 2) : ℝ) : ℂ)
  have hW_supp : tsupport W ⊆ closedBall (0 : E) R := by
    have hsub : support W ⊆ support χ := fun u hu h0 ↦ hu (by simp [W, h0])
    exact (closure_mono hsub).trans χ.tsupport_eq.le
  have hW_smooth : ContDiff ℝ ∞ W :=
    Complex.ofRealCLM.contDiff.comp <| contDiff_iff_contDiffAt.mpr fun u ↦ by
      by_cases hu : u ∈ tsupport χ
      · have hu74 : u ∈ ball (0 : E) (7 / 4) := hV_sub_74 (hRV (χ.tsupport_eq.le hu))
        exact χ.contDiff.contDiffAt.mul
          ((contDiffOn_capWeight (((m : ℝ) - 2) / 2) u hu74).contDiffAt
            (isOpen_ball.mem_nhds hu74))
      · refine (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
        filter_upwards [(isClosed_tsupport χ).isOpen_compl.mem_nhds hu] with y hy
        change χ y * (1 - ‖y‖ ^ 2 / 4) ^ (((m : ℝ) - 2) / 2) = 0
        rw [image_eq_zero_of_notMem_tsupport hy, zero_mul]
  have hΦ_maps : MapsTo (lambertSphereCap ζ₀ U) V_dom (ball (ζ₀ : F) (2 * δ)) := fun u hu ↦ by
    have hu_lt : ‖u‖ < 7 * δ / 4 := mem_ball_zero_iff.mp hu
    rw [mem_ball, dist_eq_norm, norm_lambertSphereCap_sub hU (by linarith)]; linarith
  obtain ⟨M_k, hM_k_pos, hM_k⟩ := exists_pullback_jet_bound isOpen_ball isOpen_ball hRV
    hW_smooth hW_supp ((contDiffOn_lambertSphereCap ζ₀ U).mono hV_sub_74) hΦ_maps k
  obtain ⟨C_osc, hC_osc_pos, hC_osc⟩ :=
    exists_norm_oscillatoryPhaseIntegral_le_of_gradient_lower_bound (E := E) k
      (B := B) (c₀ := ‖v₀‖ / 2) (by positivity) (by positivity) hR_pos hM_k_pos
  refine ⟨C_osc, hC_osc_pos, fun {g A} hA hg hg_supp hgA lam ↦ ?_⟩
  obtain ⟨ha_cd, ha_supp, ha_jet⟩ := hM_k hA hg hgA
  let ag : E → ℂ := fun u ↦ W u * g (lambertSphereCap ζ₀ U u)
  have hEq_int : (∫ ζ : sphere (0 : F) 1,
        Complex.exp (Complex.I * ((lam * ⟪(θ : F), (ζ : F)⟫_ℝ : ℝ) : ℂ)) * g (ζ : F)
        ∂(volume : Measure F).toSphere) = oscillatoryPhaseIntegral ψ ag lam := by
    have h1 := integral_toSphere_coe_eq_lambertSphereCap hU (by rw [hfinE, hm1])
      (g := fun x ↦ Complex.exp (Complex.I * ((lam * ⟪(θ : F), x⟫_ℝ : ℝ) : ℂ)) * g x)
      fun ζ hζ ↦ by
        by_cases hg0 : g (ζ : F) = 0
        · simp [hg0]
        · exfalso; linarith [half_lt_inner_of_norm_sub_le ((hg_supp ζ hg0).trans (by linarith))]
    rw [hfinE] at h1; rw [h1, oscillatoryPhaseIntegral_def]
    have hcompl : ∀ u : E, u ∉ ball (0 : E) 1 →
        Complex.exp (Complex.I * lam * ψ u) • ag u = 0 := fun u hu ↦ by
      have hag0 : ag u = 0 := image_eq_zero_of_notMem_tsupport fun hmem ↦ hu <|
        mem_ball_zero_iff.mpr <| by
          have := mem_closedBall_zero_iff.mp (ha_supp hmem); dsimp [R] at this; linarith
      simp [hag0]
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hcompl]
    refine setIntegral_congr_fun measurableSet_ball fun u hu ↦ ?_
    have hu2 : ‖u‖ ≤ 2 := (mem_ball_zero_iff.mp hu).le.trans (by norm_num)
    by_cases hg0 : g (lambertSphereCap ζ₀ U u) = 0
    · simp [ag, hg0]
    · have hle : ‖u‖ ≤ δ := by
        have h := hg_supp ⟨lambertSphereCap ζ₀ U u, lambertSphereCap_mem_sphere hU hu2⟩ hg0
        rwa [norm_lambertSphereCap_sub hU hu2] at h
      simp only [ag, W, ψ, χ.one_of_mem_closedBall (mem_closedBall_zero_iff.mpr hle), one_mul,
        Complex.real_smul, smul_eq_mul]
      push_cast; ring_nf
  rw [hEq_int]
  rcases eq_or_lt_of_le hA with rfl | hA_pos
  · have hag_zero : ag = 0 := funext fun u ↦ norm_le_zero_iff.mp <| by
      simpa [ag] using ha_jet 0 (Nat.zero_le k) u
    simp [hag_zero]
  · let ag_norm : E → ℂ := (A⁻¹ : ℝ) • ag
    have hag_eq : ag = ((A : ℂ) • ag_norm) := funext fun u ↦ by
      simp [ag_norm, Complex.real_smul, mul_inv_cancel_left₀ (ofReal_ne_zero.mpr hA_pos.ne')]
    have hnorm_bound : ‖oscillatoryPhaseIntegral ψ ag_norm lam‖ ≤
        C_osc * (1 + |lam|) ^ (-(k : ℝ)) := by
      refine hC_osc isOpen_ball hRU
        ((hψ_smooth.mono fun z hz ↦ hV_sub_74 (hUV_clos (ball_subset_closedBall hz))).of_le
          (by simp))
        (fun j _ hj2 y hy ↦
          (hB₀ j hj2 y (ball_subset_closedBall hy)).trans (by dsimp [B]; linarith))
        hgrad_lb (ha_cd.const_smul (A⁻¹ : ℝ))
        ((tsupport_smul_subset_right _ _).trans ha_supp) (fun j hj y ↦ ?_) lam
      change ‖iteratedFDeriv ℝ j ((A⁻¹ : ℝ) • (fun x ↦ W x * g (lambertSphereCap ζ₀ U x))) y‖ ≤ M_k
      rw [iteratedFDeriv_const_smul_apply (ha_cd.contDiffAt.of_le (by exact_mod_cast hj)),
        norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hA_pos)]
      exact (inv_mul_le_iff₀ hA_pos).mpr (by simpa [mul_comm] using ha_jet j hj y)
    rw [hag_eq, oscillatoryPhaseIntegral_const_smul, norm_smul, Complex.norm_of_nonneg hA_pos.le]
    exact (mul_le_mul_of_nonneg_left hnorm_bound hA_pos.le).trans_eq (by ring)

end NonstationarySphere

end Microlocal
