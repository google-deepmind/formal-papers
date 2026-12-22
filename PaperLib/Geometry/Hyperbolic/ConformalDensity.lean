module

public import PaperLib.Topology.GeometricManifolds.VisualMeasure
public import Mathlib.Analysis.Complex.UpperHalfPlane.Metric
public import TauCeti.Analysis.Complex.UpperHalfPlane.PSL.Action
public import TauCeti.Geometry.Euclidean.Circle

import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import TauCeti.Probability.Distributions.Uniform.Sphere.Circle

/-!
# Hyperbolic Poisson Kernel, Conformal Densities, and the `ℍ ↔ HypSpace 1` Bridge

This module develops the hyperbolic Poisson kernel on `HypSpace m × HypSpace m × HypSphere m`,
the theory of `D`-conformal densities (Patterson–Sullivan densities) on the visual boundary sphere
`HypSphere m = S^m`, and the canonical isometric, equivariant bridge in dimension `m = 1` between
the complex upper half-plane `(ℍ, PSL(2, ℝ))` and `(HypSpace 1, LorentzGroup 1)`, together with
the explicit angular parametrization of
`TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin 2))`.

## Main declarations

* `PaperLib.HyperbolicConformal.poissonKernel`: hyperbolic Poisson kernel
  `P(z, z', θ) = exp(busemann z θ - busemann z' θ)`, with positivity, cocycle identity,
  `LorentzGroup m`-invariance, continuity, origin/cosine formulas, and exponential Lipschitz bounds.
* `PaperLib.HyperbolicConformal.ConformalDensity`: bundled `D`-conformal density on `HypSphere m`,
  with `ConformalDensity.ofBaseMeasure`, `ConformalDensity.totalMass`,
  `ConformalDensity.continuous_totalMass`, `ConformalDensity.IsInvariant`,
  `ConformalDensity.isInvariant_iff_of_basepoint`, `ConformalDensity.areaDensity`, and cone
  operations (`zero`, `add`, `smul`).
* `PaperLib.HyperbolicConformal.upperHalfPlaneEquivHypSpace1`: canonical homeomorphism
  `ℍ ≃ₜ HypSpace 1` sending `UpperHalfPlane.I` to `hypOrigin 1` and preserving hyperbolic distance
  (`hypDist_upperHalfPlaneEquivHypSpace1`).
* `PaperLib.HyperbolicConformal.sl2RToLorentz1`,
  `PaperLib.HyperbolicConformal.psl2RToLorentz1`: symmetric `2 × 2` matrix representation
  `SL(2, ℝ) →* LorentzGroup 1` descending to an injective homomorphism
  `PSL(2, ℝ) →* LorentzGroup 1` intertwining the `PSL(2, ℝ)`-action on `ℍ` with the
  `LorentzGroup 1`-action on `HypSpace 1` (`upperHalfPlaneEquivHypSpace1_smul`).
* `PaperLib.HyperbolicConformal.uniformSphereMeasure_fin2_eq_map_angle`,
  `PaperLib.HyperbolicConformal.integral_uniformSphereMeasure_fin2`: explicit angular pushforward
  and interval-integral formula for
  `TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin 2))` via
  `TauCeti.circleSphereHomeomorph`.

## References

* S. J. Patterson, *The limit set of a Fuchsian group*, Acta Mathematica 136 (1976), 241–273.
  DOI: `10.1007/BF02392046`.
* D. Sullivan, *The density at infinity of a discrete group of hyperbolic motions*, Publications
  Mathématiques de l'IHÉS 50 (1979), 171–202. DOI: `10.1007/BF02684773`.
* P. J. Nicholls, *The Ergodic Theory of Discrete Groups*, London Mathematical Society Lecture
  Note Series 143, Cambridge University Press, 1989. DOI: `10.1017/CBO9780511600678`.
* J. G. Ratcliffe, *Foundations of Hyperbolic Manifolds*, 2nd ed., Graduate Texts in Mathematics
  149, Springer, 2006. DOI: `10.1007/978-0-387-47322-2`.
-/

public section

noncomputable section

open MeasureTheory Set Filter Topology Metric
open scoped ENNReal NNReal Real InnerProductSpace Matrix MatrixGroups UpperHalfPlane

namespace PaperLib.HyperbolicConformal

open TauCeti TauCeti.Mostow TauCeti.Mostow.LorentzGroup

/-! ### Part 1: Hyperbolic Poisson Kernel -/

section PoissonKernel

variable {m : ℕ}

/-- The hyperbolic Poisson kernel `P(z, z', θ) = exp(B(z, θ) - B(z', θ))` on
`HypSpace m × HypSpace m × HypSphere m`. -/
def poissonKernel (z z' : HypSpace m) (θ : HypSphere m) : ℝ :=
  Real.exp (busemann z θ - busemann z' θ)

theorem poissonKernel_def (z z' : HypSpace m) (θ : HypSphere m) :
    poissonKernel z z' θ = Real.exp (busemann z θ - busemann z' θ) := by rfl

/-- The hyperbolic Poisson kernel is everywhere strictly positive. -/
theorem poissonKernel_pos (z z' : HypSpace m) (θ : HypSphere m) :
    0 < poissonKernel z z' θ := Real.exp_pos _

@[simp]
theorem poissonKernel_self (z : HypSpace m) (θ : HypSphere m) :
    poissonKernel z z θ = 1 := by simp [poissonKernel_def]

/-- Cocycle identity for the hyperbolic Poisson kernel. -/
theorem poissonKernel_mul_poissonKernel (z₁ z₂ z₃ : HypSpace m) (θ : HypSphere m) :
    poissonKernel z₁ z₂ θ * poissonKernel z₂ z₃ θ = poissonKernel z₁ z₃ θ := by
  rw [poissonKernel_def, poissonKernel_def, poissonKernel_def, ← Real.exp_add]; congr 1; ring

@[simp]
theorem poissonKernel_inv (z z' : HypSpace m) (θ : HypSphere m) :
    (poissonKernel z z' θ)⁻¹ = poissonKernel z' z θ := by
  rw [poissonKernel_def, poissonKernel_def, ← Real.exp_neg, neg_sub]

/-- `LorentzGroup m`-invariance of the hyperbolic Poisson kernel. -/
@[simp]
theorem poissonKernel_smul (g : LorentzGroup m) (z z' : HypSpace m) (θ : HypSphere m) :
    poissonKernel (g • z) (g • z') (g • θ) = poissonKernel z z' θ := by
  rw [poissonKernel_def, poissonKernel_def, busemann_smul, busemann_smul]; congr 1; ring

/-- Joint continuity of the Busemann function on `HypSpace m × HypSphere m`. -/
theorem continuous_busemann :
    Continuous (fun p : HypSpace m × HypSphere m ↦ busemann p.1 p.2) := by
  have heq : (fun p : HypSpace m × HypSphere m ↦ busemann p.1 p.2) =
      fun p ↦ Real.log (hypTime p.1.ofWithMetric -
        ⟪p.1.ofWithMetric, (p.2 : EuclideanSpace ℝ (Fin (m + 1)))⟫_ℝ) :=
    funext fun p ↦ by rw [← exp_busemann p.1 p.2, Real.log_exp]
  rw [heq]
  have hfst := WithMetric.continuous_ofWithMetric.comp (continuous_fst :
    Continuous (Prod.fst : HypSpace m × HypSphere m → HypSpace m))
  have hsnd := continuous_subtypeVal.comp (continuous_snd :
    Continuous (Prod.snd : HypSpace m × HypSphere m → HypSphere m))
  exact ((contDiff_hypTime.continuous.comp hfst).sub (hfst.inner hsnd)).log
    fun p ↦ (hypTime_sub_inner_pos p.1 p.2).ne'

/-- Continuity of `θ ↦ poissonKernel z z' θ` on `HypSphere m`. -/
theorem continuous_poissonKernel_snd (z z' : HypSpace m) :
    Continuous (fun θ : HypSphere m ↦ poissonKernel z z' θ) :=
  Real.continuous_exp.comp ((continuous_busemann_snd z).sub (continuous_busemann_snd z'))

/-- Continuity of `z ↦ poissonKernel z z' θ` on `HypSpace m`. -/
theorem continuous_poissonKernel_fst (z' : HypSpace m) (θ : HypSphere m) :
    Continuous (fun z : HypSpace m ↦ poissonKernel z z' θ) :=
  Real.continuous_exp.comp
    ((continuous_busemann.comp (continuous_id.prodMk continuous_const)).sub continuous_const)

/-- Continuity of `z' ↦ poissonKernel z z' θ` on `HypSpace m`. -/
theorem continuous_poissonKernel_mid (z : HypSpace m) (θ : HypSphere m) :
    Continuous (fun z' : HypSpace m ↦ poissonKernel z z' θ) :=
  Real.continuous_exp.comp
    (continuous_const.sub (continuous_busemann.comp (continuous_id.prodMk continuous_const)))

/-- Explicit formula for the Poisson kernel based at `hypOrigin m`. -/
theorem poissonKernel_hypOrigin (z' : HypSpace m) (θ : HypSphere m) :
    poissonKernel (hypOrigin m) z' θ =
      (hypTime z'.ofWithMetric -
        ⟪z'.ofWithMetric, (θ : EuclideanSpace ℝ (Fin (m + 1)))⟫_ℝ)⁻¹ := by
  rw [poissonKernel_def, busemann_hypOrigin, zero_sub, Real.exp_neg, exp_busemann]

/-- The hyperboloid time coordinate of `z'` equals `cosh (hypDist (hypOrigin m) z')`. -/
theorem hypTime_eq_cosh_hypDist (z' : HypSpace m) :
    hypTime z'.ofWithMetric = Real.cosh (hypDist (hypOrigin m) z') := by
  rw [cosh_hypDist_eq, ofWithMetric_hypOrigin, hypTime_zero, one_mul, inner_zero_left, sub_zero]

/-- The Euclidean norm of `z'.ofWithMetric` equals `sinh (hypDist (hypOrigin m) z')`. -/
theorem norm_eq_sinh_hypDist (z' : HypSpace m) :
    ‖z'.ofWithMetric‖ = Real.sinh (hypDist (hypOrigin m) z') :=
  (sinh_hypDist_hypOrigin z').symm

/-- Cosine formula for the Poisson kernel based at `hypOrigin m` along a unit direction `u`. -/
theorem poissonKernel_hypOrigin_of_eq_smul (z' : HypSpace m) (u : HypSphere m)
    (hu : z'.ofWithMetric = ‖z'.ofWithMetric‖ • (u : EuclideanSpace ℝ (Fin (m + 1))))
    (θ : HypSphere m) :
    poissonKernel (hypOrigin m) z' θ =
      (Real.cosh (hypDist (hypOrigin m) z') -
        Real.sinh (hypDist (hypOrigin m) z') *
          ⟪(u : EuclideanSpace ℝ (Fin (m + 1))),
            (θ : EuclideanSpace ℝ (Fin (m + 1)))⟫_ℝ)⁻¹ := by
  rw [poissonKernel_hypOrigin, hypTime_eq_cosh_hypDist, ← norm_eq_sinh_hypDist]
  conv_lhs => rw [hu]
  rw [inner_smul_left]; simp

/-- Cosine formula for the Poisson kernel based at `hypOrigin m` for any `z' ≠ hypOrigin m`. -/
theorem poissonKernel_hypOrigin_cosine {z' : HypSpace m} (hz' : z' ≠ hypOrigin m)
    (θ : HypSphere m) :
    let u : HypSphere m := ⟨‖z'.ofWithMetric‖⁻¹ • z'.ofWithMetric, by
      have hne : z'.ofWithMetric ≠ 0 := fun h0 ↦
        hz' (WithMetric.ofWithMetric_injective (by rwa [ofWithMetric_hypOrigin]))
      have hr : 0 < ‖z'.ofWithMetric‖ := norm_pos_iff.mpr hne
      rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_eq_abs,
        abs_of_pos (inv_pos.mpr hr), inv_mul_cancel₀ hr.ne']⟩
    poissonKernel (hypOrigin m) z' θ =
      (Real.cosh (hypDist (hypOrigin m) z') -
        Real.sinh (hypDist (hypOrigin m) z') *
          ⟪(u : EuclideanSpace ℝ (Fin (m + 1))),
            (θ : EuclideanSpace ℝ (Fin (m + 1)))⟫_ℝ)⁻¹ := by
  intro u
  have hne : z'.ofWithMetric ≠ 0 := fun h0 ↦
    hz' (WithMetric.ofWithMetric_injective (by rwa [ofWithMetric_hypOrigin]))
  refine poissonKernel_hypOrigin_of_eq_smul z' u ?_ θ
  simp [u, smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.mpr hne)]

/-- Lower exponential Lipschitz bound `exp(-d(z, z')) ≤ P(z, z', θ)`. -/
theorem exp_neg_hypDist_le_poissonKernel (z z' : HypSpace m) (θ : HypSphere m) :
    Real.exp (-hypDist z z') ≤ poissonKernel z z' θ := by
  have h := abs_busemann_sub_le_hypDist θ z' z; rw [hypDist_comm] at h
  exact Real.exp_le_exp.mpr (abs_le.mp h).1

/-- Upper exponential Lipschitz bound `P(z, z', θ) ≤ exp(d(z, z'))`. -/
theorem poissonKernel_le_exp_hypDist (z z' : HypSpace m) (θ : HypSphere m) :
    poissonKernel z z' θ ≤ Real.exp (hypDist z z') := by
  have h := abs_busemann_sub_le_hypDist θ z' z; rw [hypDist_comm] at h
  exact Real.exp_le_exp.mpr (abs_le.mp h).2

/-- Uniform exponential bound on real powers `P(z, z', θ) ^ D ≤ exp(|D| * d(z, z'))`. -/
theorem poissonKernel_rpow_le_exp (z z' : HypSpace m) (θ : HypSphere m) (D : ℝ) :
    poissonKernel z z' θ ^ D ≤ Real.exp (|D| * hypDist z z') := by
  rw [poissonKernel_def, ← Real.exp_mul]
  have h := abs_busemann_sub_le_hypDist θ z' z; rw [hypDist_comm] at h
  refine Real.exp_le_exp.mpr <| (le_abs_self _).trans ?_
  rw [abs_mul, mul_comm |D|]
  exact mul_le_mul_of_nonneg_right h (abs_nonneg D)

private theorem measurable_ofReal_poissonKernel_rpow (z z' : HypSpace m) (D : ℝ) :
    Measurable (fun θ : HypSphere m ↦ ENNReal.ofReal (poissonKernel z z' θ ^ D)) :=
  (((continuous_poissonKernel_snd z z').rpow_const
    fun θ ↦ Or.inl (poissonKernel_pos z z' θ).ne').measurable).ennreal_ofReal

private theorem continuous_hypDist_snd (z₀ : HypSpace m) :
    Continuous (fun z : HypSpace m ↦ hypDist z₀ z) := by
  have heq : (fun z : HypSpace m ↦ hypDist z₀ z) =
      fun z ↦ Real.arcosh (hypTime z₀.ofWithMetric * hypTime z.ofWithMetric -
        ⟪z₀.ofWithMetric, z.ofWithMetric⟫_ℝ) :=
    funext fun z ↦ by rw [← Real.arcosh_cosh (hypDist_nonneg z₀ z), cosh_hypDist_eq]
  rw [heq]
  have hht : Continuous (fun z : HypSpace m ↦ hypTime z.ofWithMetric) :=
    contDiff_hypTime.continuous.comp WithMetric.continuous_ofWithMetric
  refine Real.continuousOn_arcosh.comp_continuous
    ((continuous_const.mul hht).sub (continuous_const.inner WithMetric.continuous_ofWithMetric))
    fun z ↦ ?_
  rw [← cosh_hypDist_eq]; exact Real.one_le_cosh _

end PoissonKernel

/-! ### Part 2: `D`-Conformal Densities -/

/-- A `D`-conformal density on `HypSphere m = ∂ℍ^{m+1}`: a family of finite Borel measures
`measure z` parametrized by `z ∈ HypSpace m` satisfying the conformal transformation law
`dμ_{z'}(θ) = P(z, z', θ)^D dμ_z(θ)`. -/
@[ext]
structure ConformalDensity (m : ℕ) (D : ℝ) where
  /-- The finite Borel measure on `HypSphere m` associated with basepoint `z`. -/
  measure : HypSpace m → Measure (HypSphere m)
  /-- Each measure in the family is finite. -/
  isFiniteMeasure : ∀ z, IsFiniteMeasure (measure z)
  /-- Conformal transformation law between any two basepoints `z, z' ∈ HypSpace m`. -/
  conformal_law : ∀ z z',
    measure z' = (measure z).withDensity (fun θ ↦ ENNReal.ofReal (poissonKernel z z' θ ^ D))

namespace ConformalDensity

variable {m : ℕ} {D : ℝ}

instance instIsFiniteMeasure (M : ConformalDensity m D) (z : HypSpace m) :
    IsFiniteMeasure (M.measure z) := M.isFiniteMeasure z

/-- Construct a `D`-conformal density from a single finite base measure `μ₀` at `z₀`. -/
def ofBaseMeasure (z₀ : HypSpace m) (μ₀ : Measure (HypSphere m)) [IsFiniteMeasure μ₀]
    (D : ℝ) : ConformalDensity m D where
  measure z := μ₀.withDensity (fun θ ↦ ENNReal.ofReal (poissonKernel z₀ z θ ^ D))
  isFiniteMeasure z := ⟨by
    rw [withDensity_apply _ .univ, Measure.restrict_univ]
    calc ∫⁻ θ, ENNReal.ofReal (poissonKernel z₀ z θ ^ D) ∂μ₀
        ≤ ∫⁻ _, ENNReal.ofReal (Real.exp (|D| * hypDist z₀ z)) ∂μ₀ :=
          lintegral_mono fun θ ↦ ENNReal.ofReal_le_ofReal (poissonKernel_rpow_le_exp z₀ z θ D)
      _ = ENNReal.ofReal (Real.exp (|D| * hypDist z₀ z)) * μ₀ Set.univ := lintegral_const _
      _ < ∞ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top μ₀ Set.univ)⟩
  conformal_law z z' := by
    rw [← withDensity_mul μ₀ (measurable_ofReal_poissonKernel_rpow z₀ z D)
      (measurable_ofReal_poissonKernel_rpow z z' D)]
    congr 1; funext θ; simp only [Pi.mul_apply]
    rw [← ENNReal.ofReal_mul (Real.rpow_nonneg (poissonKernel_pos z₀ z θ).le D),
      ← Real.mul_rpow (poissonKernel_pos z₀ z θ).le (poissonKernel_pos z z' θ).le,
      poissonKernel_mul_poissonKernel]

theorem ofBaseMeasure_measure_def (z₀ : HypSpace m) (μ₀ : Measure (HypSphere m))
    [IsFiniteMeasure μ₀] (D : ℝ) (z : HypSpace m) :
    (ofBaseMeasure z₀ μ₀ D).measure z =
      μ₀.withDensity (fun θ ↦ ENNReal.ofReal (poissonKernel z₀ z θ ^ D)) := by rfl

@[simp]
theorem ofBaseMeasure_measure_self (z₀ : HypSpace m) (μ₀ : Measure (HypSphere m))
    [IsFiniteMeasure μ₀] (D : ℝ) :
    (ofBaseMeasure z₀ μ₀ D).measure z₀ = μ₀ := by simp [ofBaseMeasure_measure_def]

/-- The total mass function `z ↦ μ_z(S^m)` of a conformal density, valued in `ℝ`. -/
def totalMass (M : ConformalDensity m D) (z : HypSpace m) : ℝ :=
  (M.measure z Set.univ).toReal

theorem totalMass_def (M : ConformalDensity m D) (z : HypSpace m) :
    M.totalMass z = (M.measure z Set.univ).toReal := by rfl

/-- Total mass of a conformal density is nonnegative. -/
theorem totalMass_nonneg (M : ConformalDensity m D) (z : HypSpace m) :
    0 ≤ M.totalMass z := ENNReal.toReal_nonneg

/-- Integral representation of the total mass `M.totalMass z'` from any basepoint `z`. -/
theorem totalMass_eq_integral (M : ConformalDensity m D) (z z' : HypSpace m) :
    M.totalMass z' = ∫ θ, poissonKernel z z' θ ^ D ∂(M.measure z) := by
  rw [totalMass_def, M.conformal_law z z', withDensity_apply _ .univ, Measure.restrict_univ]
  have hcont : Continuous (fun θ : HypSphere m ↦ poissonKernel z z' θ ^ D) :=
    (continuous_poissonKernel_snd z z').rpow_const fun θ ↦ Or.inl (poissonKernel_pos z z' θ).ne'
  have hnonneg : 0 ≤ᵐ[M.measure z] fun θ : HypSphere m ↦ poissonKernel z z' θ ^ D :=
    Filter.Eventually.of_forall fun θ ↦ Real.rpow_nonneg (poissonKernel_pos z z' θ).le D
  exact (integral_eq_lintegral_of_nonneg_ae hnonneg hcont.aestronglyMeasurable).symm

/-- The total mass function `z ↦ M.totalMass z` is continuous on `HypSpace m`. -/
theorem continuous_totalMass (M : ConformalDensity m D) : Continuous M.totalMass := by
  rw [continuous_iff_continuousAt]
  intro z₀
  have heq : M.totalMass =
      fun z ↦ ∫ θ, poissonKernel (hypOrigin m) z θ ^ D ∂(M.measure (hypOrigin m)) :=
    funext fun z ↦ M.totalMass_eq_integral (hypOrigin m) z
  rw [heq]
  set C : ℝ := Real.exp (|D| * (hypDist (hypOrigin m) z₀ + 1))
  refine MeasureTheory.continuousAt_of_dominated (bound := fun _ ↦ C) ?_ ?_ (integrable_const C) ?_
  · exact Filter.Eventually.of_forall fun z ↦
      ((continuous_poissonKernel_snd (hypOrigin m) z).rpow_const
        fun θ ↦ Or.inl (poissonKernel_pos (hypOrigin m) z θ).ne').aestronglyMeasurable
  · have hmem : {z : HypSpace m | hypDist z₀ z < 1} ∈ 𝓝 z₀ :=
      (isOpen_lt (continuous_hypDist_snd z₀) continuous_const).mem_nhds (by simp)
    filter_upwards [hmem] with z hz
    refine Filter.Eventually.of_forall fun θ ↦ ?_
    rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (poissonKernel_pos _ _ _).le D)]
    exact (poissonKernel_rpow_le_exp (hypOrigin m) z θ D).trans <| Real.exp_le_exp.mpr <|
      mul_le_mul_of_nonneg_left
        (by linarith [hypDist_triangle (hypOrigin m) z₀ z, Set.mem_ofPred_eq.mp hz]) (abs_nonneg D)
  · exact Filter.Eventually.of_forall fun θ ↦
      ((continuous_poissonKernel_mid (hypOrigin m) θ).rpow_const
        fun z ↦ Or.inl (poissonKernel_pos (hypOrigin m) z θ).ne').continuousAt

/-- `Γ`-invariance (equivariance) of a conformal density: `g_* μ_z = μ_{g • z}` for all `g ∈ Γ`
and `z ∈ HypSpace m`. -/
def IsInvariant (Γ : Subgroup (LorentzGroup m)) (M : ConformalDensity m D) : Prop :=
  ∀ g ∈ Γ, ∀ z : HypSpace m,
    Measure.map (fun θ : HypSphere m ↦ g • θ) (M.measure z) = M.measure (g • z)

theorem isInvariant_def (Γ : Subgroup (LorentzGroup m)) (M : ConformalDensity m D) :
    M.IsInvariant Γ ↔
      ∀ g ∈ Γ, ∀ z : HypSpace m,
        Measure.map (fun θ : HypSphere m ↦ g • θ) (M.measure z) = M.measure (g • z) :=
  Iff.rfl

/-- Total mass of a `Γ`-invariant conformal density is `Γ`-invariant on `HypSpace m`. -/
theorem IsInvariant.totalMass_smul {Γ : Subgroup (LorentzGroup m)} {M : ConformalDensity m D}
    (hM : M.IsInvariant Γ) {g : LorentzGroup m} (hg : g ∈ Γ) (z : HypSpace m) :
    M.totalMass (g • z) = M.totalMass z := by
  rw [totalMass_def, ← hM g hg z,
    Measure.map_apply (continuous_lorentzAction_sphere g).measurable .univ, Set.preimage_univ,
    totalMass_def]

/-- `Γ`-invariance of a conformal density reduces to equivariance at a single basepoint `z₀`. -/
theorem isInvariant_iff_of_basepoint (Γ : Subgroup (LorentzGroup m)) (M : ConformalDensity m D)
    (z₀ : HypSpace m) :
    M.IsInvariant Γ ↔
      ∀ g ∈ Γ, Measure.map (fun θ : HypSphere m ↦ g • θ) (M.measure z₀) = M.measure (g • z₀) := by
  refine ⟨fun h g hg ↦ h g hg z₀, fun h g hg z ↦ ?_⟩
  ext s hs
  have hmeas_g : Measurable (fun θ : HypSphere m ↦ g • θ) :=
    (continuous_lorentzAction_sphere g).measurable
  rw [Measure.map_apply hmeas_g hs, M.conformal_law z₀ z, withDensity_apply _ (hmeas_g hs),
    M.conformal_law (g • z₀) (g • z), withDensity_apply _ hs, ← h g hg,
    setLIntegral_map hs (measurable_ofReal_poissonKernel_rpow (g • z₀) (g • z) D) hmeas_g]
  simp_rw [poissonKernel_smul]

private theorem visualMeasure_eq_withDensity (x : HypSpace m) :
    visualMeasure x =
      (Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin (m + 1)))).withDensity
        (fun θ ↦ ENNReal.ofReal (Real.exp (-((m : ℝ) * busemann x θ)))) := by
  obtain ⟨A, rfl⟩ := exists_smul_hypOrigin_eq x
  rw [visualMeasure_smul_hypOrigin A, uniformSphereMeasure_map_lorentzGroup A]
  congr 1; funext θ; congr 1
  rw [busemann_smul_hypOrigin, Real.exp_neg, Real.exp_natCast_mul,
    Real.exp_log (lorentzFactor_pos A⁻¹ θ)]

/-- The canonical `m`-dimensional area (visual) conformal density on `HypSphere m`. -/
def areaDensity (m : ℕ) : ConformalDensity m m where
  measure := visualMeasure
  isFiniteMeasure _ := inferInstance
  conformal_law z z' := by
    rw [visualMeasure_eq_withDensity z, visualMeasure_eq_withDensity z', ← withDensity_mul]
    · congr 1; funext θ; simp only [Pi.mul_apply]
      rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, poissonKernel_def, ← Real.exp_mul,
        ← Real.exp_add]
      congr 2; ring
    · exact (Real.continuous_exp.comp
        ((continuous_const.mul (continuous_busemann_snd z)).neg)).measurable.ennreal_ofReal
    · exact measurable_ofReal_poissonKernel_rpow z z' (m : ℝ)

@[simp]
theorem areaDensity_measure (m : ℕ) (z : HypSpace m) :
    (areaDensity m).measure z = visualMeasure z := by rfl

/-- The area conformal density is invariant under every subgroup `Γ ≤ LorentzGroup m`. -/
theorem areaDensity_isInvariant (m : ℕ) (Γ : Subgroup (LorentzGroup m)) :
    (areaDensity m).IsInvariant Γ := fun g _ z ↦ visualMeasure_map_lorentzGroup g z

@[simp]
theorem areaDensity_totalMass (m : ℕ) (z : HypSpace m) :
    (areaDensity m).totalMass z = 1 := by simp [totalMass_def, areaDensity_measure]

/-- The zero `D`-conformal density. -/
def zero : ConformalDensity m D where
  measure _ := 0
  isFiniteMeasure _ := inferInstance
  conformal_law _ _ := by simp

@[simp]
theorem zero_measure (z : HypSpace m) : (zero (m := m) (D := D)).measure z = 0 := by rfl

@[simp]
theorem totalMass_zero (z : HypSpace m) : (zero (m := m) (D := D)).totalMass z = 0 := by
  simp [totalMass_def]

/-- The zero conformal density is invariant under every subgroup `Γ`. -/
theorem isInvariant_zero (Γ : Subgroup (LorentzGroup m)) :
    (zero (m := m) (D := D)).IsInvariant Γ := fun _ _ _ ↦ by simp

/-- Pointwise sum of two `D`-conformal densities. -/
def add (M₁ M₂ : ConformalDensity m D) : ConformalDensity m D where
  measure z := M₁.measure z + M₂.measure z
  isFiniteMeasure _ := inferInstance
  conformal_law z z' := by
    rw [withDensity_add_measure, ← M₁.conformal_law z z', ← M₂.conformal_law z z']

@[simp]
theorem add_measure (M₁ M₂ : ConformalDensity m D) (z : HypSpace m) :
    (M₁.add M₂).measure z = M₁.measure z + M₂.measure z := by rfl

@[simp]
theorem totalMass_add (M₁ M₂ : ConformalDensity m D) (z : HypSpace m) :
    (M₁.add M₂).totalMass z = M₁.totalMass z + M₂.totalMass z := by
  simp only [totalMass_def, add_measure, add_apply]
  exact ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _)

/-- The sum of two `Γ`-invariant conformal densities is `Γ`-invariant. -/
theorem IsInvariant.add {Γ : Subgroup (LorentzGroup m)} {M₁ M₂ : ConformalDensity m D}
    (h₁ : M₁.IsInvariant Γ) (h₂ : M₂.IsInvariant Γ) : (M₁.add M₂).IsInvariant Γ := fun g hg z ↦ by
  rw [add_measure, add_measure, Measure.map_add _ _ (continuous_lorentzAction_sphere g).measurable,
    h₁ g hg z, h₂ g hg z]

/-- Nonnegative scalar multiple of a `D`-conformal density. -/
def smul (c : ℝ≥0) (M : ConformalDensity m D) : ConformalDensity m D where
  measure z := (c : ℝ≥0∞) • M.measure z
  isFiniteMeasure z := ⟨by
    simp only [smul_apply, smul_eq_mul]
    exact ENNReal.mul_lt_top ENNReal.coe_lt_top (measure_lt_top (M.measure z) Set.univ)⟩
  conformal_law z z' := by rw [withDensity_smul_measure, ← M.conformal_law z z']

@[simp]
theorem smul_measure (c : ℝ≥0) (M : ConformalDensity m D) (z : HypSpace m) :
    (M.smul c).measure z = (c : ℝ≥0∞) • M.measure z := by rfl

@[simp]
theorem totalMass_smul (c : ℝ≥0) (M : ConformalDensity m D) (z : HypSpace m) :
    (M.smul c).totalMass z = (c : ℝ) * M.totalMass z := by
  simp only [totalMass_def, smul_measure, smul_apply, smul_eq_mul, ENNReal.toReal_mul,
    ENNReal.coe_toReal]

/-- A nonnegative scalar multiple of a `Γ`-invariant conformal density is `Γ`-invariant. -/
theorem IsInvariant.smul {Γ : Subgroup (LorentzGroup m)} {M : ConformalDensity m D}
    (c : ℝ≥0) (hM : M.IsInvariant Γ) : (M.smul c).IsInvariant Γ := fun g hg z ↦ by
  rw [smul_measure, smul_measure, Measure.map_smul, hM g hg z]
  exact (continuous_lorentzAction_sphere g).measurable.aemeasurable

end ConformalDensity

/-! ### Part 3: Canonical `m = 1` Bridge (`ℍ` / `PSL(2, ℝ)` ↔ `HypSpace 1` / `LorentzGroup 1`) -/

private theorem norm_sq_euclid_fin2 (v : EuclideanSpace ℝ (Fin 2)) :
    ‖v‖ ^ 2 = v 0 ^ 2 + v 1 ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp [Real.norm_eq_abs, sq_abs]

private theorem hypTime_sub_coord0_pos (p : HypSpace 1) :
    0 < hypTime p.ofWithMetric - p.ofWithMetric 0 := by
  have h0 : |p.ofWithMetric 0| ≤ ‖p.ofWithMetric‖ := by
    simpa [Real.norm_eq_abs] using PiLp.norm_apply_le p.ofWithMetric (0 : Fin 2)
  linarith [le_abs_self (p.ofWithMetric 0), norm_lt_hypTime p.ofWithMetric]

private theorem hypTime_upperCoords (z : ℍ) :
    hypTime (WithLp.toLp 2 (Fin.cons ((z.re ^ 2 + z.im ^ 2 - 1) / (2 * z.im))
      (fun _ : Fin 1 ↦ z.re / z.im)) : EuclideanSpace ℝ (Fin 2)) =
      (z.re ^ 2 + z.im ^ 2 + 1) / (2 * z.im) := by
  have hy : 0 < z.im := z.im_pos
  rw [hypTime_def, norm_sq_euclid_fin2]
  have hid : 1 + (((z.re ^ 2 + z.im ^ 2 - 1) / (2 * z.im)) ^ 2 + (z.re / z.im) ^ 2) =
      ((z.re ^ 2 + z.im ^ 2 + 1) / (2 * z.im)) ^ 2 := by field_simp [hy.ne']; ring
  change Real.sqrt (1 + (((z.re ^ 2 + z.im ^ 2 - 1) / (2 * z.im)) ^ 2 + (z.re / z.im) ^ 2)) = _
  rw [hid, Real.sqrt_sq (by positivity)]

/-- Canonical homeomorphism `ℍ ≃ₜ HypSpace 1` given by
`z ↦ ((|z|² - 1) / (2 Im z), Re z / Im z)` in hyperboloid graph coordinates. -/
def upperHalfPlaneEquivHypSpace1 : ℍ ≃ₜ HypSpace 1 where
  toFun z := WithMetric.toWithMetric (hypMetric 1)
    (WithLp.toLp 2 (Fin.cons ((z.re ^ 2 + z.im ^ 2 - 1) / (2 * z.im)) (fun _ ↦ z.re / z.im)))
  invFun p := UpperHalfPlane.mk
    (Complex.equivRealProdCLM.symm (p.ofWithMetric 1 / (hypTime p.ofWithMetric - p.ofWithMetric 0),
      (hypTime p.ofWithMetric - p.ofWithMetric 0)⁻¹))
    (by simpa using inv_pos.mpr (hypTime_sub_coord0_pos p))
  left_inv z := by
    have hy : 0 < z.im := z.im_pos
    set w : EuclideanSpace ℝ (Fin 2) :=
      WithLp.toLp 2 (Fin.cons ((z.re ^ 2 + z.im ^ 2 - 1) / (2 * z.im)) (fun _ ↦ z.re / z.im))
    have hsub : hypTime w - w 0 = z.im⁻¹ := by
      rw [hypTime_upperCoords z]
      change (z.re ^ 2 + z.im ^ 2 + 1) / (2 * z.im) - (z.re ^ 2 + z.im ^ 2 - 1) / (2 * z.im) = _
      field_simp [hy.ne']; ring
    apply UpperHalfPlane.ext_re_im
    · simp only [UpperHalfPlane.mk_re, Complex.equivRealProdCLM_symm_apply, Complex.add_re,
        Complex.ofReal_re, Complex.mul_re, Complex.I_re, mul_zero, Complex.ofReal_im, Complex.I_im,
        mul_one, sub_self, add_zero]
      change w 1 / (hypTime w - w 0) = z.re; rw [hsub]
      change (z.re / z.im) / z.im⁻¹ = z.re; field_simp [hy.ne']
    · simp only [UpperHalfPlane.mk_im, Complex.equivRealProdCLM_symm_apply, Complex.add_im,
        Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re, Complex.I_im, mul_one, Complex.I_re,
        mul_zero, add_zero, zero_add]
      change (hypTime w - w 0)⁻¹ = z.im; rw [hsub, inv_inv]
  right_inv p := by
    set t := hypTime p.ofWithMetric; set x := p.ofWithMetric 0; set y := p.ofWithMetric 1
    have htx : 0 < t - x := hypTime_sub_coord0_pos p
    have hsq : t ^ 2 = 1 + x ^ 2 + y ^ 2 := by
      have h := hypTime_sq p.ofWithMetric; rw [norm_sq_euclid_fin2] at h; linarith
    apply WithMetric.ofWithMetric_injective; ext i; fin_cases i
    · change ((y / (t - x)) ^ 2 + ((t - x)⁻¹) ^ 2 - 1) / (2 * (t - x)⁻¹) = x
      field_simp [htx.ne']; nlinarith
    · change (y / (t - x)) / (t - x)⁻¹ = y; field_simp [htx.ne']
  continuous_toFun := by
    refine WithMetric.continuous_toWithMetric.comp
      ((PiLp.continuous_toLp 2 (fun _ : Fin 2 ↦ ℝ)).comp (continuous_pi fun i ↦ ?_))
    fin_cases i
    · exact (((UpperHalfPlane.continuous_re.pow 2).add (UpperHalfPlane.continuous_im.pow 2)).sub
        continuous_const).div (continuous_const.mul UpperHalfPlane.continuous_im)
        fun z ↦ mul_ne_zero two_ne_zero z.im_ne_zero
    · exact UpperHalfPlane.continuous_re.div UpperHalfPlane.continuous_im fun z ↦ z.im_ne_zero
  continuous_invFun := by
    have hsub : Continuous (fun p : HypSpace 1 ↦ hypTime p.ofWithMetric - p.ofWithMetric 0) :=
      (contDiff_hypTime.continuous.comp WithMetric.continuous_ofWithMetric).sub
        ((EuclideanSpace.proj (0 : Fin 2)).continuous.comp WithMetric.continuous_ofWithMetric)
    have hre := ((EuclideanSpace.proj (1 : Fin 2)).continuous.comp
      WithMetric.continuous_ofWithMetric).div hsub fun p ↦ (hypTime_sub_coord0_pos p).ne'
    have him := hsub.inv₀ fun p ↦ (hypTime_sub_coord0_pos p).ne'
    exact (Complex.equivRealProdCLM.symm.continuous.comp (hre.prodMk him)).upperHalfPlaneMk
      fun p ↦ by simpa using inv_pos.mpr (hypTime_sub_coord0_pos p)

@[simp]
theorem upperHalfPlaneEquivHypSpace1_coord0 (z : ℍ) :
    (upperHalfPlaneEquivHypSpace1 z).ofWithMetric 0 = (z.re ^ 2 + z.im ^ 2 - 1) / (2 * z.im) := by
  rfl

@[simp]
theorem upperHalfPlaneEquivHypSpace1_coord1 (z : ℍ) :
    (upperHalfPlaneEquivHypSpace1 z).ofWithMetric 1 = z.re / z.im := by rfl

/-- The hyperboloid time coordinate of `upperHalfPlaneEquivHypSpace1 z`. -/
theorem hypTime_upperHalfPlaneEquivHypSpace1 (z : ℍ) :
    hypTime (upperHalfPlaneEquivHypSpace1 z).ofWithMetric =
      (z.re ^ 2 + z.im ^ 2 + 1) / (2 * z.im) := hypTime_upperCoords z

@[simp]
theorem upperHalfPlaneEquivHypSpace1_I :
    upperHalfPlaneEquivHypSpace1 UpperHalfPlane.I = hypOrigin 1 := by
  apply WithMetric.ofWithMetric_injective; ext i; fin_cases i <;> simp

/-- `upperHalfPlaneEquivHypSpace1` is an isometry between `ℍ` and `HypSpace 1`. -/
theorem hypDist_upperHalfPlaneEquivHypSpace1 (z w : ℍ) :
    hypDist (upperHalfPlaneEquivHypSpace1 z) (upperHalfPlaneEquivHypSpace1 w) = dist z w := by
  have hcosh : Real.cosh (hypDist (upperHalfPlaneEquivHypSpace1 z)
      (upperHalfPlaneEquivHypSpace1 w)) = Real.cosh (dist z w) := by
    rw [cosh_hypDist_eq, UpperHalfPlane.cosh_dist', hypTime_upperHalfPlaneEquivHypSpace1,
      hypTime_upperHalfPlaneEquivHypSpace1, PiLp.inner_apply, Fin.sum_univ_two]
    simp only [RCLike.inner_apply, conj_trivial, upperHalfPlaneEquivHypSpace1_coord0,
      upperHalfPlaneEquivHypSpace1_coord1]
    field_simp [z.im_ne_zero, w.im_ne_zero]; ring
  exact Real.cosh_injOn (hypDist_nonneg _ _) dist_nonneg hcosh

/-! #### Symmetric `2 × 2` Matrix Model for `SL(2, ℝ) →* LorentzGroup 1` -/

/-- Identify `(t, (x, y)) ∈ ℝ × ℝ²` with the symmetric `2 × 2` matrix `[[t + x, y], [y, t - x]]`,
whose determinant equals the Minkowski quadratic form `t² - x² - y²`. -/
def lorentzSymMatrix (v : ℝ × EuclideanSpace ℝ (Fin 2)) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦ match i, j with
    | ⟨0, _⟩, ⟨0, _⟩ => v.1 + v.2 0 | ⟨0, _⟩, ⟨1, _⟩ => v.2 1
    | ⟨1, _⟩, ⟨0, _⟩ => v.2 1 | ⟨1, _⟩, ⟨1, _⟩ => v.1 - v.2 0

theorem lorentzSymMatrix_def (v : ℝ × EuclideanSpace ℝ (Fin 2)) :
    lorentzSymMatrix v = Matrix.of fun i j ↦ match i, j with
      | ⟨0, _⟩, ⟨0, _⟩ => v.1 + v.2 0 | ⟨0, _⟩, ⟨1, _⟩ => v.2 1
      | ⟨1, _⟩, ⟨0, _⟩ => v.2 1 | ⟨1, _⟩, ⟨1, _⟩ => v.1 - v.2 0 := by rfl

private def matToVec (M : Matrix (Fin 2) (Fin 2) ℝ) : ℝ × EuclideanSpace ℝ (Fin 2) :=
  ((M 0 0 + M 1 1) / 2, WithLp.toLp 2 (Fin.cons ((M 0 0 - M 1 1) / 2) (fun _ ↦ M 0 1)))

private theorem lorentzSymMatrix_transpose (v : ℝ × EuclideanSpace ℝ (Fin 2)) :
    (lorentzSymMatrix v)ᵀ = lorentzSymMatrix v := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [lorentzSymMatrix_def]

private theorem matToVec_lorentzSymMatrix (v : ℝ × EuclideanSpace ℝ (Fin 2)) :
    matToVec (lorentzSymMatrix v) = v := by
  refine Prod.ext (by simp [matToVec, lorentzSymMatrix_def]) ?_
  ext i; fin_cases i <;> simp [matToVec, lorentzSymMatrix_def]

private theorem lorentzSymMatrix_matToVec {M : Matrix (Fin 2) (Fin 2) ℝ} (hM : Mᵀ = M) :
    lorentzSymMatrix (matToVec M) = M := by
  have hsym : M 1 0 = M 0 1 := by
    simpa [Matrix.transpose_apply] using congrArg (fun N : Matrix (Fin 2) (Fin 2) ℝ ↦ N 0 1) hM
  ext i j; fin_cases i <;> fin_cases j <;> simp [lorentzSymMatrix_def, matToVec, hsym] <;> ring

private theorem det_lorentzSymMatrix (v : ℝ × EuclideanSpace ℝ (Fin 2)) :
    (lorentzSymMatrix v).det = minkowskiNormSq v := by
  rw [Matrix.det_fin_two, minkowskiNormSq_def, norm_sq_euclid_fin2]
  simp only [lorentzSymMatrix_def, Matrix.of_apply]; ring

private def sl2ActionFun (g : SL(2, ℝ)) (v : ℝ × EuclideanSpace ℝ (Fin 2)) :
    ℝ × EuclideanSpace ℝ (Fin 2) :=
  matToVec ((g : Matrix (Fin 2) (Fin 2) ℝ) * lorentzSymMatrix v * (g : Matrix (Fin 2) (Fin 2) ℝ)ᵀ)

private theorem lorentzSymMatrix_sl2ActionFun (g : SL(2, ℝ))
    (v : ℝ × EuclideanSpace ℝ (Fin 2)) :
    lorentzSymMatrix (sl2ActionFun g v) =
      (g : Matrix (Fin 2) (Fin 2) ℝ) * lorentzSymMatrix v * (g : Matrix (Fin 2) (Fin 2) ℝ)ᵀ :=
  lorentzSymMatrix_matToVec <| by
    rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
      lorentzSymMatrix_transpose, Matrix.mul_assoc]

private theorem sl2ActionFun_add (g : SL(2, ℝ)) (u v : ℝ × EuclideanSpace ℝ (Fin 2)) :
    sl2ActionFun g (u + v) = sl2ActionFun g u + sl2ActionFun g v := by
  have hadd : lorentzSymMatrix (u + v) = lorentzSymMatrix u + lorentzSymMatrix v := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [lorentzSymMatrix_def] <;> ring
  rw [sl2ActionFun, hadd, Matrix.mul_add, Matrix.add_mul]
  refine Prod.ext (by simp [sl2ActionFun, matToVec]; ring) ?_
  ext i; fin_cases i <;> simp [sl2ActionFun, matToVec]; ring

private theorem sl2ActionFun_smul (g : SL(2, ℝ)) (c : ℝ) (v : ℝ × EuclideanSpace ℝ (Fin 2)) :
    sl2ActionFun g (c • v) = c • sl2ActionFun g v := by
  have hsmul : lorentzSymMatrix (c • v) = c • lorentzSymMatrix v := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [lorentzSymMatrix_def] <;> ring
  rw [sl2ActionFun, hsmul, Matrix.mul_smul, Matrix.smul_mul]
  refine Prod.ext (by simp [sl2ActionFun, matToVec]; ring) ?_
  ext i; fin_cases i <;> simp [sl2ActionFun, matToVec]; ring

private theorem sl2ActionFun_one (v : ℝ × EuclideanSpace ℝ (Fin 2)) :
    sl2ActionFun 1 v = v := by simp [sl2ActionFun, matToVec_lorentzSymMatrix]

private theorem sl2ActionFun_mul (g h : SL(2, ℝ)) (v : ℝ × EuclideanSpace ℝ (Fin 2)) :
    sl2ActionFun (g * h) v = sl2ActionFun g (sl2ActionFun h v) := by
  rw [sl2ActionFun, sl2ActionFun, lorentzSymMatrix_sl2ActionFun]
  simp only [Matrix.SpecialLinearGroup.coe_mul, Matrix.transpose_mul, Matrix.mul_assoc]

/-- The canonical homomorphism `SL(2, ℝ) →* LorentzGroup 1` induced by `X ↦ g * X * gᵀ` on
symmetric `2 × 2` matrices. -/
def sl2RToLorentz1 : SL(2, ℝ) →* LorentzGroup 1 where
  toFun g :=
    { toLinearEquiv :=
        { toFun := sl2ActionFun g
          invFun := sl2ActionFun g⁻¹
          map_add' := sl2ActionFun_add g
          map_smul' := sl2ActionFun_smul g
          left_inv := fun v ↦ by rw [← sl2ActionFun_mul, inv_mul_cancel, sl2ActionFun_one]
          right_inv := fun v ↦ by rw [← sl2ActionFun_mul, mul_inv_cancel, sl2ActionFun_one] }
      map_lorentzForm' := fun u v ↦ by
        have hsq : ∀ w : ℝ × EuclideanSpace ℝ (Fin 2),
            minkowskiNormSq (sl2ActionFun g w) = minkowskiNormSq w := fun w ↦ by
          rw [← det_lorentzSymMatrix, lorentzSymMatrix_sl2ActionFun, Matrix.det_mul,
            Matrix.det_mul, Matrix.det_transpose, g.det_coe, det_lorentzSymMatrix, one_mul, mul_one]
        have hpol : ∀ a b : ℝ × EuclideanSpace ℝ (Fin 2),
            2 * lorentzForm a b = minkowskiNormSq a + minkowskiNormSq b - minkowskiNormSq (a + b) :=
          fun a b ↦ by
            simp only [lorentzForm_apply, minkowskiNormSq_def, Prod.fst_add, Prod.snd_add,
              norm_add_sq_real]
            ring
        change lorentzForm (sl2ActionFun g u) (sl2ActionFun g v) = lorentzForm u v
        have h1 := hpol (sl2ActionFun g u) (sl2ActionFun g v)
        rw [← sl2ActionFun_add g u v, hsq u, hsq v, hsq (u + v)] at h1
        linarith [hpol u v]
      time_pos' := by
        change 0 < (sl2ActionFun g (1, 0)).1
        have h10 : lorentzSymMatrix ((1 : ℝ), (0 : EuclideanSpace ℝ (Fin 2))) = 1 := by
          ext i j; fin_cases i <;> fin_cases j <;> simp [lorentzSymMatrix_def]
        have hdet : g 0 0 * g 1 1 - g 0 1 * g 1 0 = 1 := by
          have := g.det_coe; rwa [Matrix.det_fin_two] at this
        simp only [sl2ActionFun, h10, Matrix.mul_one, matToVec, Matrix.mul_apply,
          Matrix.transpose_apply, Fin.sum_univ_two]
        nlinarith [sq_nonneg (g 0 0 - g 1 1), sq_nonneg (g 0 1 + g 1 0)] }
  map_one' := LorentzGroup.ext (LinearEquiv.ext sl2ActionFun_one)
  map_mul' g h := LorentzGroup.ext (LinearEquiv.ext (sl2ActionFun_mul g h))

/-- `sl2RToLorentz1 g` acts on symmetric `2 × 2` matrices by congruence `X ↦ g * X * gᵀ`. -/
@[simp]
theorem lorentzSymMatrix_sl2RToLorentz1 (g : SL(2, ℝ)) (v : ℝ × EuclideanSpace ℝ (Fin 2)) :
    lorentzSymMatrix (sl2RToLorentz1 g v) =
      (g : Matrix (Fin 2) (Fin 2) ℝ) * lorentzSymMatrix v * (g : Matrix (Fin 2) (Fin 2) ℝ)ᵀ :=
  lorentzSymMatrix_sl2ActionFun g v

/-- Descent of `sl2RToLorentz1` along the central quotient `SL(2, ℝ) → PSL(2, ℝ)`. -/
def psl2RToLorentz1 : PSL(2, ℝ) →* LorentzGroup 1 :=
  QuotientGroup.lift (Subgroup.center SL(2, ℝ)) sl2RToLorentz1 fun c hc ↦ by
    obtain ⟨r, hr, hrc⟩ := Matrix.SpecialLinearGroup.mem_center_iff.mp hc
    have hr2 : r ^ 2 = 1 := by simpa using hr
    apply LorentzGroup.ext; refine LinearEquiv.ext fun v ↦ ?_
    change sl2ActionFun c v = v
    have hmat : (c : Matrix (Fin 2) (Fin 2) ℝ) = r • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
      rw [← hrc]; ext i j; simp [Matrix.scalar, Matrix.diagonal_apply, Matrix.one_apply]
    simp only [sl2ActionFun, hmat, Matrix.transpose_smul, Matrix.transpose_one, Matrix.smul_mul,
      Matrix.mul_smul, Matrix.one_mul, Matrix.mul_one, smul_smul, ← sq, hr2, one_smul,
      matToVec_lorentzSymMatrix]

@[simp]
theorem psl2RToLorentz1_mk (g : SL(2, ℝ)) :
    psl2RToLorentz1 (g : PSL(2, ℝ)) = sl2RToLorentz1 g := by rfl

private theorem lorentzSymMatrix_hypLift_upperHalfPlaneEquivHypSpace1 (z : ℍ) :
    lorentzSymMatrix (hypLift (upperHalfPlaneEquivHypSpace1 z).ofWithMetric) =
      Matrix.of fun i j ↦ match i, j with
        | ⟨0, _⟩, ⟨0, _⟩ => (z.re ^ 2 + z.im ^ 2) / z.im | ⟨0, _⟩, ⟨1, _⟩ => z.re / z.im
        | ⟨1, _⟩, ⟨0, _⟩ => z.re / z.im | ⟨1, _⟩, ⟨1, _⟩ => 1 / z.im := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [lorentzSymMatrix_def, Matrix.of_apply, hypLift_fst, hypLift_snd,
      hypTime_upperHalfPlaneEquivHypSpace1, upperHalfPlaneEquivHypSpace1_coord0,
      upperHalfPlaneEquivHypSpace1_coord1] <;> (field_simp [z.im_ne_zero]; ring)

private theorem upperHalfPlaneEquivHypSpace1_sl2_smul (g : SL(2, ℝ)) (z : ℍ) :
    upperHalfPlaneEquivHypSpace1 (g • z) =
      sl2RToLorentz1 g • upperHalfPlaneEquivHypSpace1 z := by
  set a := g 0 0; set b := g 0 1
  set c := g 1 0; set d := g 1 1
  set u := z.re with hu; set v := z.im with hv_eq
  have hv : 0 < v := z.im_pos
  have hdet : a * d - b * c = 1 := by
    have := g.det_coe; rwa [Matrix.det_fin_two] at this
  set D := (c * u + d) ^ 2 + (c * v) ^ 2 with hD_eq
  have hD : 0 < D := by
    by_contra hle; push Not at hle
    have h1 : c * u + d = 0 := by nlinarith
    have hc0 : c = 0 := (mul_eq_zero.mp (by nlinarith : c * v = 0)).resolve_right hv.ne'
    have hd0 : d = 0 := by simpa [hc0] using h1
    rw [hc0, hd0] at hdet; norm_num at hdet
  have hcoe : ((g • z : ℍ) : ℂ) = ((a : ℂ) * z + b) / ((c : ℂ) * z + d) := by
    simp [UpperHalfPlane.coe_specialLinearGroup_apply, a, b, c, d]
  have hre : (g • z).re = ((a * u + b) * (c * u + d) + (a * v) * (c * v)) / D := by
    rw [← UpperHalfPlane.coe_re, hcoe, Complex.div_re, Complex.normSq_apply, hD_eq]
    simp [u, v, sq]; ring
  have him : (g • z).im = v / D := by
    rw [← UpperHalfPlane.coe_im, hcoe, Complex.div_im, Complex.normSq_apply, hD_eq]
    simp only [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
      Complex.ofReal_re, Complex.ofReal_im, UpperHalfPlane.coe_re, UpperHalfPlane.coe_im,
      ← hu, ← hv_eq, zero_mul, sub_zero, add_zero, ← sq]
    rw [← sub_div]; congr 1; linear_combination v * hdet
  have hmat : lorentzSymMatrix (hypLift (upperHalfPlaneEquivHypSpace1 (g • z)).ofWithMetric) =
      lorentzSymMatrix (sl2RToLorentz1 g
        (hypLift (upperHalfPlaneEquivHypSpace1 z).ofWithMetric)) := by
    rw [lorentzSymMatrix_sl2RToLorentz1, lorentzSymMatrix_hypLift_upperHalfPlaneEquivHypSpace1,
      lorentzSymMatrix_hypLift_upperHalfPlaneEquivHypSpace1]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply, Fin.sum_univ_two,
        hre, him, ← hu, ← hv_eq]
    · change ((((a * u + b) * (c * u + d) + a * v * (c * v)) / D) ^ 2 + (v / D) ^ 2) / (v / D) =
        (a * ((u ^ 2 + v ^ 2) / v) + b * (u / v)) * a + (a * (u / v) + b * (1 / v)) * b
      have hsq : ((a * u + b) * (c * u + d) + a * v * (c * v)) ^ 2 + v ^ 2 =
          ((a * u + b) ^ 2 + (a * v) ^ 2) * D := by
        rw [hD_eq]; linear_combination -(v ^ 2 * (a * d - b * c + 1)) * hdet
      rw [div_pow, div_pow, ← add_div, hsq]; field_simp [hv.ne', hD.ne']; ring
    · change (((a * u + b) * (c * u + d) + a * v * (c * v)) / D) / (v / D) =
        (a * ((u ^ 2 + v ^ 2) / v) + b * (u / v)) * c + (a * (u / v) + b * (1 / v)) * d
      field_simp [hv.ne', hD.ne']; ring
    · change (((a * u + b) * (c * u + d) + a * v * (c * v)) / D) / (v / D) =
        (c * ((u ^ 2 + v ^ 2) / v) + d * (u / v)) * a + (c * (u / v) + d * (1 / v)) * b
      field_simp [hv.ne', hD.ne']; ring
    · change 1 / (v / D) =
        (c * ((u ^ 2 + v ^ 2) / v) + d * (u / v)) * c + (c * (u / v) + d * (1 / v)) * d
      rw [hD_eq]; field_simp [hv.ne', hD.ne']; ring
  have hvec : hypLift (upperHalfPlaneEquivHypSpace1 (g • z)).ofWithMetric =
      sl2RToLorentz1 g (hypLift (upperHalfPlaneEquivHypSpace1 z).ofWithMetric) := by
    have := congrArg matToVec hmat
    rwa [matToVec_lorentzSymMatrix, matToVec_lorentzSymMatrix] at this
  apply WithMetric.ofWithMetric_injective
  simpa [LorentzGroup.ofWithMetric_smul] using congrArg Prod.snd hvec

/-- `upperHalfPlaneEquivHypSpace1` intertwines the `PSL(2, ℝ)`-action on `ℍ` with the
`LorentzGroup 1`-action on `HypSpace 1` along `psl2RToLorentz1`. -/
theorem upperHalfPlaneEquivHypSpace1_smul (g : PSL(2, ℝ)) (z : ℍ) :
    upperHalfPlaneEquivHypSpace1 (g • z) =
      psl2RToLorentz1 g • upperHalfPlaneEquivHypSpace1 z :=
  QuotientGroup.induction_on g fun a ↦ by
    rw [UpperHalfPlane.pslMk_smul, psl2RToLorentz1_mk]
    exact upperHalfPlaneEquivHypSpace1_sl2_smul a z

/-- The representation `psl2RToLorentz1 : PSL(2, ℝ) →* LorentzGroup 1` is injective. -/
theorem psl2RToLorentz1_injective : Function.Injective psl2RToLorentz1 := by
  intro g₁ g₂ h
  refine eq_of_smul_eq_smul (α := ℍ) fun z ↦ upperHalfPlaneEquivHypSpace1.injective ?_
  rw [upperHalfPlaneEquivHypSpace1_smul, upperHalfPlaneEquivHypSpace1_smul, h]

/-! #### Angular Parametrization of `Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin 2))` -/

/-- Exact pushforward formula for the normalized round measure
`Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin 2))` on `S¹` as the image of normalized
Lebesgue measure on `(-π, π]` under `fun φ : ℝ ↦ circleSphereHomeomorph ↑φ`. -/
theorem uniformSphereMeasure_fin2_eq_map_angle :
    Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin 2)) =
      (ENNReal.ofReal (2 * Real.pi))⁻¹ •
        Measure.map (fun φ : ℝ ↦ circleSphereHomeomorph (φ : AddCircle (2 * Real.pi)))
          (volume.restrict (Set.Ioc (-Real.pi) Real.pi)) := by
  have hfact : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩
  rw [← Probability.map_circleSphereHomeomorph_haarAddCircle]
  have hhaar : (AddCircle.haarAddCircle : Measure (AddCircle (2 * Real.pi))) =
      (ENNReal.ofReal (2 * Real.pi))⁻¹ • (volume : Measure (AddCircle (2 * Real.pi))) := by
    rw [AddCircle.volume_eq_smul_haarAddCircle (T := 2 * Real.pi), smul_smul,
      ENNReal.inv_mul_cancel (by positivity) ENNReal.ofReal_ne_top, one_smul]
  have hvol : (volume : Measure (AddCircle (2 * Real.pi))) =
      Measure.map ((↑) : ℝ → AddCircle (2 * Real.pi))
        (volume.restrict (Set.Ioc (-Real.pi) Real.pi)) := by
    have hmp := AddCircle.measurePreserving_mk (2 * Real.pi) (-Real.pi)
    rw [show -Real.pi + 2 * Real.pi = Real.pi by ring] at hmp
    exact hmp.map_eq.symm
  rw [hhaar, Measure.map_smul, hvol,
    Measure.map_map circleSphereHomeomorph.continuous.measurable
      (AddCircle.measurable_mk' (a := 2 * Real.pi))]
  · rfl
  · exact circleSphereHomeomorph.continuous.measurable.aemeasurable

/-- Integration on `HypSphere 1` against
`Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin 2))` equals the normalized angular
integral over `[-π, π]`. -/
theorem integral_uniformSphereMeasure_fin2 {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : HypSphere 1 → E) :
    ∫ θ, f θ ∂(Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin 2))) =
      (2 * Real.pi)⁻¹ •
        ∫ φ in (-Real.pi)..Real.pi,
          f (circleSphereHomeomorph (φ : AddCircle (2 * Real.pi))) := by
  have hfact : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩
  rw [← Probability.map_circleSphereHomeomorph_haarAddCircle,
    circleSphereHomeomorph.measurableEmbedding.integral_map,
    AddCircle.integral_haarAddCircle,
    ← AddCircle.intervalIntegral_preimage (2 * Real.pi) (-Real.pi)]
  congr 2; ring

end PaperLib.HyperbolicConformal

end
