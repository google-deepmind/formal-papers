module

public import PaperLib.Topology.GeometricManifolds.LorentzGeometry
public import TauCeti.Probability.Distributions.Uniform.Sphere.Basic
import TauCeti.MeasureTheory.Constructions.HaarToSphere
import Mathlib.Analysis.InnerProductSpace.NormDet
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Visual Measures and Conformal Transformation Law on `∂ℍ^{m+1}`

This file develops the family of visual (Patterson–Sullivan) probability measures
`visualMeasure x` on the visual boundary sphere `HypSphere m = S^m ⊂ ℝ^{m+1}` parametrized by
`x ∈ HypSpace m`:
`d(visualMeasure x)(θ) = exp(-m · busemann x θ) dσ(θ)`, where
`σ = uniformSphereMeasure (EuclideanSpace ℝ (Fin (m + 1)))`.

Using the radial-cone Jacobian change-of-variables formula on `ℝ^{m+1} \ {0}`, we prove:
* `uniformSphereMeasure_image_lorentzGroup` and `uniformSphereMeasure_map_lorentzGroup`: exact
  conformal transformation law under `LorentzGroup m`,
* `uniformSphereMeasure_map_ofOrthogonal`: `O(m + 1)`-invariance under `LorentzGroup.ofOrthogonal`,
* `visualMeasure_smul_hypOrigin` and `visualMeasure_map_lorentzGroup`: `LorentzGroup m`-equivariance
  of the visual measure family, plus `IsProbabilityMeasure` and `NullSingletonClass` (for `1 ≤ m`).
-/

public section

noncomputable section

open scoped Topology ENNReal InnerProductSpace Pointwise
open MeasureTheory Metric Set TauCeti.Probability

namespace TauCeti.Mostow

open LorentzGroup

/-! ### Part 1: Lorentz Sphere Homeomorphisms and Continuity -/

/-- Continuity of the Lorentz boundary action `θ ↦ A • θ` on `HypSphere m`. -/
theorem continuous_lorentzAction_sphere {m : ℕ} (A : LorentzGroup m) :
    Continuous (fun θ : HypSphere m ↦ A • θ) := by
  have hA : Continuous (fun v : ℝ × EuclideanSpace ℝ (Fin (m + 1)) ↦ A v) := by
    simpa only [LorentzGroup.coe_toContinuousLinearEquiv] using
      A.toContinuousLinearEquiv.continuous
  have hnull : Continuous (fun θ : HypSphere m ↦
      A (1, (θ : EuclideanSpace ℝ (Fin (m + 1))))) :=
    hA.comp (continuous_const.prodMk continuous_subtypeVal)
  have hfac : Continuous (fun θ : HypSphere m ↦ lorentzFactor A θ) :=
    (continuous_fst.comp hnull).congr fun θ ↦ by
      have h1 := congrArg Prod.fst (lorentz_apply_null A θ)
      simpa using h1
  have hcoe : Continuous (fun θ : HypSphere m ↦
      ((A • θ : HypSphere m) : EuclideanSpace ℝ (Fin (m + 1)))) := by
    have heq : (fun θ : HypSphere m ↦
        ((A • θ : HypSphere m) : EuclideanSpace ℝ (Fin (m + 1)))) =
        fun θ ↦ (lorentzFactor A θ)⁻¹ •
          (A (1, (θ : EuclideanSpace ℝ (Fin (m + 1))))).2 := by
      funext θ
      exact smul_sphere_coe A θ
    rw [heq]
    exact (hfac.inv₀ fun θ ↦ (lorentzFactor_pos A θ).ne').smul (continuous_snd.comp hnull)
  exact hcoe.subtype_mk _

/-- Homeomorphism of `HypSphere m` induced by `A : LorentzGroup m`. -/
def lorentzSphereHomeo {m : ℕ} (A : LorentzGroup m) : HypSphere m ≃ₜ HypSphere m where
  toFun θ := A • θ
  invFun θ := A⁻¹ • θ
  left_inv θ := by simp
  right_inv θ := by simp
  continuous_toFun := continuous_lorentzAction_sphere A
  continuous_invFun := continuous_lorentzAction_sphere A⁻¹

@[simp]
theorem lorentzSphereHomeo_apply {m : ℕ} (A : LorentzGroup m) (θ : HypSphere m) :
    lorentzSphereHomeo A θ = A • θ := by rfl

@[simp]
theorem lorentzSphereHomeo_symm {m : ℕ} (A : LorentzGroup m) :
    (lorentzSphereHomeo A).symm = lorentzSphereHomeo A⁻¹ := by rfl

/-- Continuity of `θ ↦ busemann x θ` on `HypSphere m`. -/
theorem continuous_busemann_snd {m : ℕ} (x : HypSpace m) :
    Continuous (fun θ : HypSphere m ↦ busemann x θ) := by
  have heq : (fun θ : HypSphere m ↦ busemann x θ) =
      fun θ : HypSphere m ↦ Real.log (hypTime x.ofWithMetric -
        ⟪x.ofWithMetric, (θ : EuclideanSpace ℝ (Fin (m + 1)))⟫_ℝ) := by
    funext θ
    rw [← exp_busemann x θ, Real.log_exp]
  rw [heq]
  exact (continuous_const.sub
    (continuous_const.inner continuous_subtypeVal)).log fun θ ↦
      (hypTime_sub_inner_pos x θ).ne'

/-- Continuity of `θ ↦ lorentzFactor A θ` on `HypSphere m`. -/
theorem continuous_lorentzFactor {m : ℕ} (A : LorentzGroup m) :
    Continuous (fun θ : HypSphere m ↦ lorentzFactor A θ) := by
  have hA : Continuous (fun v : ℝ × EuclideanSpace ℝ (Fin (m + 1)) ↦ A v) := by
    simpa only [LorentzGroup.coe_toContinuousLinearEquiv] using
      A.toContinuousLinearEquiv.continuous
  have hnull : Continuous (fun θ : HypSphere m ↦
      A (1, (θ : EuclideanSpace ℝ (Fin (m + 1))))) :=
    hA.comp (continuous_const.prodMk continuous_subtypeVal)
  exact (continuous_fst.comp hnull).congr fun θ ↦ by
    have h1 := congrArg Prod.fst (lorentz_apply_null A θ)
    simpa using h1

/-! ### Part 2: Support and Atomlessness of `uniformSphereMeasure` -/

instance isOpenPosMeasure_uniformSphereMeasure (E : Type*) [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] :
    Measure.IsOpenPosMeasure (uniformSphereMeasure E) := by
  rw [uniformSphereMeasure_def]
  exact Measure.isOpenPosMeasure_smul _ (ENNReal.inv_ne_zero.mpr (measure_ne_top _ _))

/-- When `dim E ≥ 2` (i.e. `dim S(E) ≥ 1`), `uniformSphereMeasure E` has no atoms. -/
theorem nullSingletonClass_uniformSphereMeasure {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (hdim : 1 < Module.finrank ℝ E) :
    NullSingletonClass (uniformSphereMeasure E) where
  measure_singleton θ := by
    rw [uniformSphereMeasure_def, smul_apply, smul_eq_mul,
      Measure.toSphere_singleton volume hdim θ, mul_zero]

/-! ### Part 3: Radial-Cone Map and Conformal Jacobian Calculation -/

/-- Radial extension `F_A(r · θ) = r · (A • θ)` of the Lorentz boundary map to `ℝ^{m+1}`. -/
private def lorentzRadialMap {m : ℕ} (A : LorentzGroup m)
    (x : EuclideanSpace ℝ (Fin (m + 1))) : EuclideanSpace ℝ (Fin (m + 1)) :=
  (‖x‖ / (A (‖x‖, x)).1) • (A (‖x‖, x)).2

private theorem lorentzRadialMap_smul_sphere {m : ℕ} (A : LorentzGroup m)
    {r : ℝ} (hr : 0 < r) (θ : HypSphere m) :
    lorentzRadialMap A (r • (θ : EuclideanSpace ℝ (Fin (m + 1)))) =
      r • ((A • θ : HypSphere m) : EuclideanSpace ℝ (Fin (m + 1))) := by
  have hnorm : ‖r • (θ : EuclideanSpace ℝ (Fin (m + 1)))‖ = r := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos hr, hypSphere_norm, mul_one]
  have hpair : ((r : ℝ), r • (θ : EuclideanSpace ℝ (Fin (m + 1)))) =
      r • ((1 : ℝ), (θ : EuclideanSpace ℝ (Fin (m + 1)))) := by
    ext <;> simp
  have hA : A (r, r • (θ : EuclideanSpace ℝ (Fin (m + 1)))) =
      (r * lorentzFactor A θ) •
        ((1 : ℝ), ((A • θ : HypSphere m) : EuclideanSpace ℝ (Fin (m + 1)))) := by
    rw [hpair, map_smul, lorentz_apply_null A θ, smul_smul]
  have h1 : (A (r, r • (θ : EuclideanSpace ℝ (Fin (m + 1))))).1 = r * lorentzFactor A θ := by
    rw [hA]; simp
  have h2 : (A (r, r • (θ : EuclideanSpace ℝ (Fin (m + 1))))).2 =
      (r * lorentzFactor A θ) • ((A • θ : HypSphere m) : EuclideanSpace ℝ (Fin (m + 1))) := by
    rw [hA]; simp
  have hrc : r * lorentzFactor A θ ≠ 0 :=
    mul_ne_zero hr.ne' (lorentzFactor_pos A θ).ne'
  rw [lorentzRadialMap, hnorm, h1, h2, smul_smul, div_mul_cancel₀ r hrc]

private theorem lorentzRadialMap_inv_apply {m : ℕ} (A : LorentzGroup m)
    {x : EuclideanSpace ℝ (Fin (m + 1))} (hx : x ≠ 0) :
    lorentzRadialMap A⁻¹ (lorentzRadialMap A x) = x := by
  have hr : 0 < ‖x‖ := norm_pos_iff.mpr hx
  let θ : HypSphere m := ⟨‖x‖⁻¹ • x, by
    rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_eq_abs,
      abs_of_pos (inv_pos.mpr hr), inv_mul_cancel₀ hr.ne']⟩
  have hx_eq : x = ‖x‖ • (θ : EuclideanSpace ℝ (Fin (m + 1))) := by
    simp [θ, smul_smul, mul_inv_cancel₀ hr.ne']
  conv_lhs => rw [hx_eq]
  rw [lorentzRadialMap_smul_sphere A hr θ, lorentzRadialMap_smul_sphere A⁻¹ hr (A • θ),
    inv_smul_smul]
  exact hx_eq.symm

private theorem injOn_lorentzRadialMap {m : ℕ} (A : LorentzGroup m) :
    Set.InjOn (lorentzRadialMap A) ({0}ᶜ : Set (EuclideanSpace ℝ (Fin (m + 1)))) := by
  intro x hx y hy hxy
  have hx0 : x ≠ 0 := hx
  have hy0 : y ≠ 0 := hy
  calc x = lorentzRadialMap A⁻¹ (lorentzRadialMap A x) :=
        (lorentzRadialMap_inv_apply A hx0).symm
    _ = lorentzRadialMap A⁻¹ (lorentzRadialMap A y) := by rw [hxy]
    _ = y := lorentzRadialMap_inv_apply A hy0

private theorem image_lorentzRadialMap_cone {m : ℕ} (A : LorentzGroup m) (s : Set (HypSphere m)) :
    lorentzRadialMap A '' (Set.Ioo (0 : ℝ) 1 • (Subtype.val '' s)) =
      Set.Ioo (0 : ℝ) 1 • (Subtype.val '' ((fun θ : HypSphere m ↦ A • θ) '' s)) := by
  ext y
  constructor
  · rintro ⟨x, ⟨r, hr, _, ⟨θ, hθ, rfl⟩, rfl⟩, rfl⟩
    rw [lorentzRadialMap_smul_sphere A hr.1 θ]
    exact ⟨r, hr, _, ⟨A • θ, ⟨θ, hθ, rfl⟩, rfl⟩, rfl⟩
  · rintro ⟨r, hr, _, ⟨_, ⟨θ, hθ, rfl⟩, rfl⟩, rfl⟩
    refine ⟨r • (θ : EuclideanSpace ℝ (Fin (m + 1))),
      ⟨r, hr, _, ⟨θ, hθ, rfl⟩, rfl⟩, lorentzRadialMap_smul_sphere A hr.1 θ⟩

/-- Fréchet derivative of the Euclidean norm at a nonzero point. -/
private theorem hasFDerivAt_norm_of_ne_zero {m : ℕ}
    {x : EuclideanSpace ℝ (Fin (m + 1))} (hx : x ≠ 0) :
    HasFDerivAt (fun y : EuclideanSpace ℝ (Fin (m + 1)) ↦ ‖y‖)
      (‖x‖⁻¹ • innerSL ℝ x) x := by
  have hpos : 0 < ‖x‖ := norm_pos_iff.mpr hx
  have hsq : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin (m + 1)) ↦ ‖y‖ ^ 2)
      (2 • innerSL ℝ x) x := (hasStrictFDerivAt_norm_sq x).hasFDerivAt
  have hsqrt := (Real.hasDerivAt_sqrt (pow_pos hpos 2).ne').hasFDerivAt
  have hcomp := hsqrt.comp x hsq
  have heq : (Real.sqrt ∘ fun y : EuclideanSpace ℝ (Fin (m + 1)) ↦ ‖y‖ ^ 2) =
      fun y ↦ ‖y‖ := by
    funext y
    exact Real.sqrt_sq (norm_nonneg y)
  rw [heq] at hcomp
  have hder_eq : (ContinuousLinearMap.toSpanSingleton ℝ (1 / (2 * Real.sqrt (‖x‖ ^ 2)))).comp
      (2 • innerSL ℝ x) = ‖x‖⁻¹ • innerSL ℝ x := by
    ext v
    simp only [ContinuousLinearMap.comp_apply, smul_apply,
      ContinuousLinearMap.toSpanSingleton_apply, smul_eq_mul, Real.sqrt_sq hpos.le,
      innerSL_apply_apply]
    have h2 : (2 : ℕ) • ⟪x, v⟫_ℝ = 2 * ⟪x, v⟫_ℝ := by simp [nsmul_eq_mul]
    rw [h2]
    field_simp [hpos.ne']
  rwa [hder_eq] at hcomp

/-- The orthogonal factor `S` in the polar factorization `D(F_A) = S ∘ D`. -/
private def radialOrthFactor {m : ℕ} (A : LorentzGroup m) (θ : HypSphere m) :
    EuclideanSpace ℝ (Fin (m + 1)) →ₗ[ℝ] EuclideanSpace ℝ (Fin (m + 1)) where
  toFun w :=
    let wPerp := w - ⟪(θ : EuclideanSpace ℝ (Fin (m + 1))), w⟫_ℝ •
      (θ : EuclideanSpace ℝ (Fin (m + 1)))
    ⟪(θ : EuclideanSpace ℝ (Fin (m + 1))), w⟫_ℝ •
      ((A • θ : HypSphere m) : EuclideanSpace ℝ (Fin (m + 1))) +
    ((A (0, wPerp)).2 - (A (0, wPerp)).1 •
      ((A • θ : HypSphere m) : EuclideanSpace ℝ (Fin (m + 1))))
  map_add' w₁ w₂ := by
    dsimp only
    have hp : (w₁ + w₂) - ⟪(θ : EuclideanSpace ℝ (Fin (m + 1))), w₁ + w₂⟫_ℝ •
        (θ : EuclideanSpace ℝ (Fin (m + 1))) =
        (w₁ - ⟪(θ : EuclideanSpace ℝ (Fin (m + 1))), w₁⟫_ℝ •
          (θ : EuclideanSpace ℝ (Fin (m + 1)))) +
        (w₂ - ⟪(θ : EuclideanSpace ℝ (Fin (m + 1))), w₂⟫_ℝ •
          (θ : EuclideanSpace ℝ (Fin (m + 1)))) := by
      rw [inner_add_right, add_smul]
      abel
    have h0 : ((0 : ℝ), (w₁ + w₂) - ⟪(θ : EuclideanSpace ℝ (Fin (m + 1))), w₁ + w₂⟫_ℝ •
        (θ : EuclideanSpace ℝ (Fin (m + 1)))) =
        ((0 : ℝ), w₁ - ⟪(θ : EuclideanSpace ℝ (Fin (m + 1))), w₁⟫_ℝ •
          (θ : EuclideanSpace ℝ (Fin (m + 1)))) +
        ((0 : ℝ), w₂ - ⟪(θ : EuclideanSpace ℝ (Fin (m + 1))), w₂⟫_ℝ •
          (θ : EuclideanSpace ℝ (Fin (m + 1)))) := by
      rw [hp]; ext <;> simp
    rw [h0, map_add, inner_add_right, add_smul]
    simp only [Prod.fst_add, Prod.snd_add, add_smul]
    abel
  map_smul' a w := by
    dsimp only
    have hp : a • w - ⟪(θ : EuclideanSpace ℝ (Fin (m + 1))), a • w⟫_ℝ •
        (θ : EuclideanSpace ℝ (Fin (m + 1))) =
        a • (w - ⟪(θ : EuclideanSpace ℝ (Fin (m + 1))), w⟫_ℝ •
          (θ : EuclideanSpace ℝ (Fin (m + 1)))) := by
      rw [inner_smul_right, smul_sub, smul_smul]
    have h0 : ((0 : ℝ), a • w - ⟪(θ : EuclideanSpace ℝ (Fin (m + 1))), a • w⟫_ℝ •
        (θ : EuclideanSpace ℝ (Fin (m + 1)))) =
        a • ((0 : ℝ), w - ⟪(θ : EuclideanSpace ℝ (Fin (m + 1))), w⟫_ℝ •
          (θ : EuclideanSpace ℝ (Fin (m + 1)))) := by
      rw [hp]; ext <;> simp
    rw [h0, map_smul, inner_smul_right]
    simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul, RingHom.id_apply, smul_add, smul_sub,
      smul_smul]

/-- `radialOrthFactor A θ` preserves Euclidean norms, hence has `|det| = 1`. -/
private theorem abs_det_radialOrthFactor {m : ℕ} (A : LorentzGroup m) (θ : HypSphere m) :
    |(radialOrthFactor A θ).det| = 1 := by
  set θ' : EuclideanSpace ℝ (Fin (m + 1)) :=
    ((A • θ : HypSphere m) : EuclideanSpace ℝ (Fin (m + 1)))
  have hnorm_eq : ∀ w : EuclideanSpace ℝ (Fin (m + 1)),
      ‖radialOrthFactor A θ w‖ = ‖w‖ := by
    intro w
    set a : ℝ := ⟪(θ : EuclideanSpace ℝ (Fin (m + 1))), w⟫_ℝ
    set wPerp : EuclideanSpace ℝ (Fin (m + 1)) :=
      w - a • (θ : EuclideanSpace ℝ (Fin (m + 1)))
    set b : ℝ := (A (0, wPerp)).1
    set T : EuclideanSpace ℝ (Fin (m + 1)) := (A (0, wPerp)).2 - b • θ'
    have hwPerp_orth : ⟪(θ : EuclideanSpace ℝ (Fin (m + 1))), wPerp⟫_ℝ = 0 := by
      simp [wPerp, inner_sub_right, inner_smul_right, a]
    have h0T : ((0 : ℝ), T) = A (0, wPerp) - b • ((1 : ℝ), θ') := by
      ext
      · simp [b]
      · simp [T]
    have hnull_self : lorentzForm ((1 : ℝ), θ') ((1 : ℝ), θ') = 0 := by
      rw [lorentzForm_apply]
      simp [θ']
    have hnull_orth : lorentzForm ((1 : ℝ), θ') (A (0, wPerp)) = 0 := by
      have h1 : ((1 : ℝ), θ') = (lorentzFactor A θ)⁻¹ •
          A (1, (θ : EuclideanSpace ℝ (Fin (m + 1)))) := by
        rw [lorentz_apply_null A θ, smul_smul, inv_mul_cancel₀ (lorentzFactor_pos A θ).ne',
          one_smul]
      rw [h1, map_smul, smul_apply, smul_eq_mul, A.map_lorentzForm, lorentzForm_apply]
      simp [hwPerp_orth]
    have hT_orth : ⟪θ', T⟫_ℝ = 0 := by
      have h1 : lorentzForm ((1 : ℝ), θ') ((0 : ℝ), T) = ⟪θ', T⟫_ℝ := by
        rw [lorentzForm_apply]; simp
      rw [← h1, h0T, map_sub, map_smul, hnull_orth, hnull_self, smul_zero, sub_zero]
    have hT_norm_sq : ‖T‖ ^ 2 = ‖wPerp‖ ^ 2 := by
      have h1 : lorentzForm ((0 : ℝ), T) ((0 : ℝ), T) = ‖T‖ ^ 2 := by
        rw [lorentzForm_apply]; simp
      have h2 : lorentzForm ((0 : ℝ), wPerp) ((0 : ℝ), wPerp) = ‖wPerp‖ ^ 2 := by
        rw [lorentzForm_apply]; simp
      have hsym : lorentzForm (A (0, wPerp)) ((1 : ℝ), θ') = 0 := by
        rw [lorentzForm_apply, mul_comm, real_inner_comm]
        simpa [lorentzForm_apply] using hnull_orth
      rw [← h1, h0T, map_sub, map_smul, map_sub, map_smul]
      simp only [sub_apply, smul_apply, smul_eq_mul, hnull_orth, hnull_self, hsym,
        mul_zero, sub_zero, A.map_lorentzForm, h2]
    have hSw_sq : ‖radialOrthFactor A θ w‖ ^ 2 = a ^ 2 + ‖T‖ ^ 2 := by
      change ‖a • θ' + T‖ ^ 2 = a ^ 2 + ‖T‖ ^ 2
      rw [norm_add_sq_real, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs,
        show ‖θ'‖ = 1 from hypSphere_norm (A • θ), inner_smul_left]
      simp [hT_orth]
    have hw_sq : ‖w‖ ^ 2 = a ^ 2 + ‖wPerp‖ ^ 2 := by
      have hw_split : w = a • (θ : EuclideanSpace ℝ (Fin (m + 1))) + wPerp := by
        simp [wPerp]
      conv_lhs => rw [hw_split]
      rw [norm_add_sq_real, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, hypSphere_norm,
        inner_smul_left]
      simp [hwPerp_orth]
    have hsq : ‖radialOrthFactor A θ w‖ ^ 2 = ‖w‖ ^ 2 := by
      rw [hSw_sq, hw_sq, hT_norm_sq]
    nlinarith [norm_nonneg (radialOrthFactor A θ w), norm_nonneg w]
  let Sli : EuclideanSpace ℝ (Fin (m + 1)) →ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (m + 1)) :=
    { toLinearMap := radialOrthFactor A θ
      norm_map' := hnorm_eq }
  exact (LinearMap.normDet_eq_abs_det Sli.toLinearMap).symm.trans Sli.normDet_eq_one

/-- The diagonal dilation factor `D` in `D(F_A) = S ∘ D`: eigenvalue `1` along `θ`,
eigenvalue `c⁻¹` on `θ^⊥`. -/
private def radialDiagFactor {m : ℕ} (c : ℝ) (θ : HypSphere m) :
    EuclideanSpace ℝ (Fin (m + 1)) →ₗ[ℝ] EuclideanSpace ℝ (Fin (m + 1)) where
  toFun v :=
    ⟪(θ : EuclideanSpace ℝ (Fin (m + 1))), v⟫_ℝ • (θ : EuclideanSpace ℝ (Fin (m + 1))) +
      c⁻¹ • (v - ⟪(θ : EuclideanSpace ℝ (Fin (m + 1))), v⟫_ℝ •
        (θ : EuclideanSpace ℝ (Fin (m + 1))))
  map_add' v₁ v₂ := by
    set u : EuclideanSpace ℝ (Fin (m + 1)) := (θ : EuclideanSpace ℝ (Fin (m + 1)))
    have hsub : (v₁ + v₂) - ⟪u, v₁ + v₂⟫_ℝ • u =
        (v₁ - ⟪u, v₁⟫_ℝ • u) + (v₂ - ⟪u, v₂⟫_ℝ • u) := by
      rw [inner_add_right, add_smul]
      abel
    change ⟪u, v₁ + v₂⟫_ℝ • u + c⁻¹ • ((v₁ + v₂) - ⟪u, v₁ + v₂⟫_ℝ • u) =
      (⟪u, v₁⟫_ℝ • u + c⁻¹ • (v₁ - ⟪u, v₁⟫_ℝ • u)) +
      (⟪u, v₂⟫_ℝ • u + c⁻¹ • (v₂ - ⟪u, v₂⟫_ℝ • u))
    rw [hsub, inner_add_right, add_smul, smul_add]
    abel
  map_smul' a v := by
    set u : EuclideanSpace ℝ (Fin (m + 1)) := (θ : EuclideanSpace ℝ (Fin (m + 1)))
    change ⟪u, a • v⟫_ℝ • u + c⁻¹ • (a • v - ⟪u, a • v⟫_ℝ • u) =
      a • (⟪u, v⟫_ℝ • u + c⁻¹ • (v - ⟪u, v⟫_ℝ • u))
    rw [inner_smul_right, smul_add, smul_smul,
      show a • v - (a * ⟪u, v⟫_ℝ) • u = a • (v - ⟪u, v⟫_ℝ • u) by rw [smul_sub, smul_smul],
      smul_smul, smul_smul, mul_comm c⁻¹ a]

private theorem det_radialDiagFactor {m : ℕ} (c : ℝ) (θ : HypSphere m) :
    (radialDiagFactor c θ).det = (c ^ m)⁻¹ := by
  obtain ⟨U, hU⟩ := exists_linearIsometryEquiv_single_zero
    (show ‖(θ : EuclideanSpace ℝ (Fin (m + 1)))‖ = 1 from hypSphere_norm θ)
  let b := (EuclideanSpace.basisFun (Fin (m + 1)) ℝ).toBasis
  let Dconj := U.symm.toLinearEquiv.toLinearMap ∘ₗ radialDiagFactor c θ ∘ₗ
    U.toLinearEquiv.toLinearMap
  have hdet_conj : Dconj.det = (radialDiagFactor c θ).det := by
    simpa [Dconj, LinearMap.comp_assoc] using
      LinearMap.det_conj (radialDiagFactor c θ) U.symm.toLinearEquiv
  rw [← hdet_conj, ← LinearMap.det_toMatrix b]
  have hmat : LinearMap.toMatrix b b Dconj =
      Matrix.diagonal (fun i : Fin (m + 1) ↦ if i = 0 then (1 : ℝ) else c⁻¹) := by
    ext i j
    rw [LinearMap.toMatrix_apply, Matrix.diagonal_apply]
    have hbj : b j = EuclideanSpace.single j (1 : ℝ) := by
      simp [b, EuclideanSpace.basisFun_apply]
    have hinner : ⟪(θ : EuclideanSpace ℝ (Fin (m + 1))), U (b j)⟫_ℝ =
        if j = 0 then (1 : ℝ) else 0 := by
      rw [← hU, U.inner_map_map, hbj, EuclideanSpace.inner_single_left]
      by_cases hj : j = 0
      · subst hj; simp
      · simp [hj, EuclideanSpace.single, Ne.symm hj]
    have hD : Dconj (b j) = (if j = 0 then (1 : ℝ) else c⁻¹) • b j := by
      change U.symm (radialDiagFactor c θ (U (b j))) = _
      simp only [radialDiagFactor, LinearMap.coe_mk, AddHom.coe_mk, hinner]
      by_cases hj : j = 0
      · subst hj
        simp only [↓reduceIte, one_smul, ← hU, hbj, sub_self, smul_zero, add_zero,
          U.symm_apply_apply]
      · simp only [hj, ↓reduceIte, zero_smul, sub_zero, zero_add, map_smul, U.symm_apply_apply]
    rw [hD, map_smul, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, b.repr_self,
      Finsupp.single_apply]
    by_cases hij : i = j
    · subst hij; simp
    · simp [hij]
  rw [hmat, Matrix.det_diagonal]
  rw [Fin.prod_univ_succ]
  simp only [↓reduceIte, one_mul, Fin.succ_ne_zero, Finset.prod_const, Finset.card_univ,
    Fintype.card_fin, inv_pow]

/-- Exact Fréchet derivative and Jacobian determinant of `lorentzRadialMap A` at `x ≠ 0`. -/
private theorem hasFDerivAt_lorentzRadialMap {m : ℕ} (A : LorentzGroup m)
    {x : EuclideanSpace ℝ (Fin (m + 1))} (hx : x ≠ 0) :
    let θ : HypSphere m := ⟨‖x‖⁻¹ • x, by
      have hr : 0 < ‖x‖ := norm_pos_iff.mpr hx
      rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_eq_abs,
        abs_of_pos (inv_pos.mpr hr), inv_mul_cancel₀ hr.ne']⟩
    let L : EuclideanSpace ℝ (Fin (m + 1)) →L[ℝ] EuclideanSpace ℝ (Fin (m + 1)) :=
      ((radialOrthFactor A θ).comp (radialDiagFactor (lorentzFactor A θ) θ)).toContinuousLinearMap
    HasFDerivAt (lorentzRadialMap A) L x ∧ |L.det| = (lorentzFactor A θ ^ m)⁻¹ := by
  intro θ L
  have hr : 0 < ‖x‖ := norm_pos_iff.mpr hx
  set r : ℝ := ‖x‖
  set c : ℝ := lorentzFactor A θ
  have hc : 0 < c := lorentzFactor_pos A θ
  set θ' : EuclideanSpace ℝ (Fin (m + 1)) :=
    ((A • θ : HypSphere m) : EuclideanSpace ℝ (Fin (m + 1)))
  have hx_eq : x = r • (θ : EuclideanSpace ℝ (Fin (m + 1))) := by
    simp [θ, r, smul_smul, mul_inv_cancel₀ hr.ne']
  have hnorm_deriv : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin (m + 1)) ↦ ‖y‖)
      (innerSL ℝ (θ : EuclideanSpace ℝ (Fin (m + 1)))) x := by
    have h := hasFDerivAt_norm_of_ne_zero hx
    have hder : ‖x‖⁻¹ • innerSL ℝ x = innerSL ℝ (θ : EuclideanSpace ℝ (Fin (m + 1))) := by
      ext v
      simp [θ, smul_apply, innerSL_apply_apply]
    rwa [hder] at h
  have hpair_deriv : HasFDerivAt
      (fun y : EuclideanSpace ℝ (Fin (m + 1)) ↦ (‖y‖, y))
      ((innerSL ℝ (θ : EuclideanSpace ℝ (Fin (m + 1)))).prod (ContinuousLinearMap.id ℝ _)) x :=
    hnorm_deriv.prodMk (hasFDerivAt_id x)
  have hA_lin : HasFDerivAt A.toContinuousLinearEquiv.toContinuousLinearMap
      A.toContinuousLinearEquiv.toContinuousLinearMap (‖x‖, x) :=
    A.toContinuousLinearEquiv.toContinuousLinearMap.hasFDerivAt
  have hA_deriv : HasFDerivAt
      (fun y : EuclideanSpace ℝ (Fin (m + 1)) ↦ A (‖y‖, y))
      (A.toContinuousLinearEquiv.toContinuousLinearMap.comp
        ((innerSL ℝ (θ : EuclideanSpace ℝ (Fin (m + 1)))).prod
          (ContinuousLinearMap.id ℝ _))) x := by
    have h1 := HasFDerivAt.comp (g := A.toContinuousLinearEquiv.toContinuousLinearMap)
      (f := fun y ↦ (‖y‖, y)) x hA_lin hpair_deriv
    refine h1.congr_of_eventuallyEq (Filter.Eventually.of_forall fun y ↦ ?_)
    exact (LorentzGroup.coe_toContinuousLinearEquiv A).symm ▸ rfl
  have hAx : A (‖x‖, x) = (r * c) • ((1 : ℝ), θ') := by
    have hpair : ((r : ℝ), r • (θ : EuclideanSpace ℝ (Fin (m + 1)))) =
        r • ((1 : ℝ), (θ : EuclideanSpace ℝ (Fin (m + 1)))) := by
      ext <;> simp
    conv_lhs => rw [hx_eq]
    rw [show ‖r • (θ : EuclideanSpace ℝ (Fin (m + 1)))‖ = r by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos hr, hypSphere_norm, mul_one],
      hpair, map_smul, lorentz_apply_null A θ, smul_smul]
  have hAx1 : (A (‖x‖, x)).1 = r * c := by rw [hAx]; simp
  have hAx2 : (A (‖x‖, x)).2 = (r * c) • θ' := by rw [hAx]; simp
  have hrc : r * c ≠ 0 := mul_ne_zero hr.ne' hc.ne'
  have hA1_deriv := (ContinuousLinearMap.fst ℝ ℝ _).hasFDerivAt.comp x hA_deriv
  have hA2_deriv := (ContinuousLinearMap.snd ℝ ℝ _).hasFDerivAt.comp x hA_deriv
  have hA1_inv_deriv := (hasDerivAt_inv (by
    change (A (‖x‖, x)).1 ≠ 0
    rw [hAx1]; exact hrc)).hasFDerivAt.comp x hA1_deriv
  have hq_deriv := hnorm_deriv.mul hA1_inv_deriv
  have hF_deriv := hq_deriv.smul hA2_deriv
  refine ⟨?_, ?_⟩
  · have hF_fun : HasFDerivAt (lorentzRadialMap A) _ x :=
      hF_deriv.congr_of_eventuallyEq (Filter.Eventually.of_forall fun y ↦ by
        simp [lorentzRadialMap, div_eq_mul_inv])
    convert hF_fun using 1
    symm
    refine ContinuousLinearMap.ext fun v ↦ ?_
    simp only [L, LinearMap.coe_toContinuousLinearMap', LinearMap.comp_apply,
      add_apply, smul_apply, ContinuousLinearMap.smulRight_apply,
      ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_fst',
      ContinuousLinearMap.coe_snd', ContinuousLinearMap.prod_apply,
      ContinuousLinearMap.id_apply, ContinuousLinearMap.toSpanSingleton_apply,
      ContinuousLinearEquiv.coe_coe, LorentzGroup.coe_toContinuousLinearEquiv,
      innerSL_apply_apply, smul_eq_mul, Pi.mul_apply, Function.comp_apply]
    set a : ℝ := ⟪(θ : EuclideanSpace ℝ (Fin (m + 1))), v⟫_ℝ
    set vPerp : EuclideanSpace ℝ (Fin (m + 1)) :=
      v - a • (θ : EuclideanSpace ℝ (Fin (m + 1)))
    have hD_inner : ⟪(θ : EuclideanSpace ℝ (Fin (m + 1))), radialDiagFactor c θ v⟫_ℝ = a := by
      simp [radialDiagFactor, inner_add_right, inner_smul_right, inner_sub_right, a]
    have hD_perp : radialDiagFactor c θ v -
        ⟪(θ : EuclideanSpace ℝ (Fin (m + 1))), radialDiagFactor c θ v⟫_ℝ •
          (θ : EuclideanSpace ℝ (Fin (m + 1))) = c⁻¹ • vPerp := by
      rw [hD_inner]
      simp [radialDiagFactor, vPerp, a]
    have hRHS : radialOrthFactor A θ (radialDiagFactor c θ v) =
        a • θ' + c⁻¹ • ((A (0, vPerp)).2 - (A (0, vPerp)).1 • θ') := by
      simp only [radialOrthFactor, LinearMap.coe_mk, AddHom.coe_mk]
      rw [hD_perp, hD_inner]
      have h0 : ((0 : ℝ), c⁻¹ • vPerp) = c⁻¹ • ((0 : ℝ), vPerp) := by ext <;> simp
      rw [h0, map_smul]
      simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul, smul_sub, smul_smul]
      rfl
    have hAv_split : A (a, v) = (a * c) • ((1 : ℝ), θ') + A (0, vPerp) := by
      have hv_pair : ((a : ℝ), v) =
          a • ((1 : ℝ), (θ : EuclideanSpace ℝ (Fin (m + 1)))) + ((0 : ℝ), vPerp) := by
        ext
        · simp
        · simp [vPerp]
      rw [hv_pair, map_add, map_smul, lorentz_apply_null A θ, smul_smul]
    have hAv1 : (A (a, v)).1 = a * c + (A (0, vPerp)).1 := by rw [hAv_split]; simp
    have hAv2 : (A (a, v)).2 = (a * c) • θ' + (A (0, vPerp)).2 := by rw [hAv_split]; simp
    change (r * (A (‖x‖, x)).1⁻¹) • (A (a, v)).2 +
        (r * ((A (a, v)).1 * -((A (‖x‖, x)).1 ^ 2)⁻¹) + (A (‖x‖, x)).1⁻¹ * a) •
          (A (‖x‖, x)).2 =
      radialOrthFactor A θ (radialDiagFactor c θ v)
    rw [hRHS, hAx1, hAx2, hAv1, hAv2, smul_smul, smul_add, smul_smul, smul_sub, smul_smul]
    have hcoef : r * (r * c)⁻¹ * (a * c) +
        (r * ((a * c + (A (0, vPerp)).1) * -((r * c) ^ 2)⁻¹) + (r * c)⁻¹ * a) * (r * c) =
        a - c⁻¹ * (A (0, vPerp)).1 := by
      field_simp [hr.ne', hc.ne']
      ring
    have hcoef2 : r * (r * c)⁻¹ = c⁻¹ := by field_simp [hr.ne', hc.ne']
    rw [add_right_comm, ← add_smul, hcoef, hcoef2, sub_smul]
    abel
  · have hLdet : L.det = (radialOrthFactor A θ).det * (radialDiagFactor c θ).det := by
      change ((radialOrthFactor A θ).comp (radialDiagFactor c θ)).det = _
      exact LinearMap.det_comp _ _
    rw [hLdet, abs_mul, abs_det_radialOrthFactor, one_mul, det_radialDiagFactor,
      abs_of_pos (inv_pos.mpr (pow_pos hc m))]

/-! ### Part 4: Conformal Transformation Law and `O(m+1)`-Invariance -/

/-- Exact conformal transformation law of `uniformSphereMeasure` under `LorentzGroup m`. -/
theorem uniformSphereMeasure_image_lorentzGroup {m : ℕ} (A : LorentzGroup m)
    {s : Set (HypSphere m)} (hs : MeasurableSet s) :
    uniformSphereMeasure (EuclideanSpace ℝ (Fin (m + 1))) ((fun θ : HypSphere m ↦ A • θ) '' s) =
      ∫⁻ θ in s, ENNReal.ofReal ((lorentzFactor A θ ^ m)⁻¹)
        ∂(uniformSphereMeasure (EuclideanSpace ℝ (Fin (m + 1)))) := by
  let E := EuclideanSpace ℝ (Fin (m + 1))
  let r₁ : Set.Ioi (0 : ℝ) := ⟨1, one_pos⟩
  let C : Set E := Set.Ioo (0 : ℝ) 1 • (Subtype.val '' s)
  have hC_eq : C = Subtype.val '' ((homeomorphUnitSphereProd E) ⁻¹' (s ×ˢ Set.Iio r₁)) := by
    ext x
    constructor
    · rintro ⟨r, hr, _, ⟨θ, hθ, rfl⟩, rfl⟩
      have hne : r • (θ : E) ≠ 0 := by
        intro h0
        have := congrArg norm h0
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos hr.1, hypSphere_norm, mul_one, norm_zero]
          at this
        linarith [hr.1]
      refine ⟨⟨r • (θ : E), hne⟩, ⟨?_, ?_⟩, rfl⟩
      · have hfst : ((homeomorphUnitSphereProd E ⟨r • (θ : E), hne⟩).1 : E) = (θ : E) := by
          simp [homeomorphUnitSphereProd_apply_fst_coe, norm_smul, Real.norm_eq_abs,
            abs_of_pos hr.1, smul_smul, inv_mul_cancel₀ hr.1.ne']
        have : (homeomorphUnitSphereProd E ⟨r • (θ : E), hne⟩).1 = θ := Subtype.ext hfst
        rwa [this]
      · change ((homeomorphUnitSphereProd E ⟨r • (θ : E), hne⟩).2 : ℝ) < 1
        simp [homeomorphUnitSphereProd_apply_snd_coe, norm_smul, Real.norm_eq_abs,
          abs_of_pos hr.1, hr.2]
    · rintro ⟨⟨x, hx⟩, ⟨hθ, hr⟩, rfl⟩
      have hpos : 0 < ‖x‖ := norm_pos_iff.mpr hx
      have hlt : ‖x‖ < 1 := by
        simpa [homeomorphUnitSphereProd_apply_snd_coe, r₁] using Subtype.coe_lt_coe.mpr hr
      refine ⟨‖x‖, ⟨hpos, hlt⟩, _, ⟨(homeomorphUnitSphereProd E ⟨x, hx⟩).1, hθ, rfl⟩, ?_⟩
      simp [homeomorphUnitSphereProd_apply_fst_coe, smul_smul, mul_inv_cancel₀ hpos.ne']
  have hC_sub : C ⊆ ({0}ᶜ : Set E) := by
    rw [hC_eq]
    rintro _ ⟨⟨x, hx⟩, _, rfl⟩
    exact hx
  have hC_meas : MeasurableSet C := by
    rw [hC_eq]
    exact (MeasurableEmbedding.subtypeVal
        (measurableSet_singleton _).compl).measurableSet_image.mpr
      ((homeomorphUnitSphereProd E).continuous.measurable (hs.prod measurableSet_Iio))
  have hs_im_meas : MeasurableSet ((fun θ : HypSphere m ↦ A • θ) '' s) :=
    (lorentzSphereHomeo A).measurableEmbedding.measurableSet_image.mpr hs
  let f' : E → E →L[ℝ] E := fun x ↦
    if hx : x = 0 then 0 else
      let θ : HypSphere m := ⟨‖x‖⁻¹ • x, by
        have hr : 0 < ‖x‖ := norm_pos_iff.mpr hx
        rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_eq_abs,
          abs_of_pos (inv_pos.mpr hr), inv_mul_cancel₀ hr.ne']⟩
      ((radialOrthFactor A θ).comp (radialDiagFactor (lorentzFactor A θ) θ)).toContinuousLinearMap
  have hf' : ∀ x ∈ C, HasFDerivWithinAt (lorentzRadialMap A) (f' x) C x := by
    intro x hx
    have hx0 : x ≠ 0 := hC_sub hx
    have hfd := (hasFDerivAt_lorentzRadialMap A hx0).1
    have hf'x : f' x = _ := dite_eq_right_of_eq_false (eq_false hx0)
    rw [hf'x]
    exact hfd.hasFDerivWithinAt
  have hinj : Set.InjOn (lorentzRadialMap A) C := (injOn_lorentzRadialMap A).mono hC_sub
  have hjac := MeasureTheory.lintegral_image_eq_lintegral_abs_det_fderiv_mul
    (μ := (volume : Measure E)) hC_meas hf' hinj (fun _ ↦ (1 : ℝ≥0∞))
  simp only [mul_one, setLIntegral_one] at hjac
  rw [image_lorentzRadialMap_cone A s] at hjac
  have hrhs : ∫⁻ x in C, ENNReal.ofReal |(f' x).det| ∂(volume : Measure E) =
      (∫⁻ θ in s, ENNReal.ofReal ((lorentzFactor A θ ^ m)⁻¹)
        ∂(volume : Measure E).toSphere) *
      Measure.volumeIoiPow m (Set.Iio r₁) := by
    have hemb : MeasurableEmbedding (Subtype.val : ({0}ᶜ : Set E) → E) :=
      MeasurableEmbedding.subtypeVal (measurableSet_singleton _).compl
    have hpre : ∫⁻ x in C, ENNReal.ofReal |(f' x).det| ∂(volume : Measure E) =
        ∫⁻ x in (homeomorphUnitSphereProd E) ⁻¹' (s ×ˢ Set.Iio r₁),
          ENNReal.ofReal |(f' x.val).det| ∂((volume : Measure E).comap Subtype.val) := by
      have hmap_res : Measure.map (Subtype.val : ({0}ᶜ : Set E) → E)
          (((volume : Measure E).comap Subtype.val).restrict
            ((homeomorphUnitSphereProd E) ⁻¹' (s ×ˢ Set.Iio r₁))) =
          (volume : Measure E).restrict C := by
        ext U hU
        rw [Measure.map_apply hemb.measurable hU,
          Measure.restrict_apply (hemb.measurable hU), Measure.restrict_apply hU,
          hemb.comap_apply, Set.image_inter Subtype.val_injective,
          Set.image_preimage_eq_inter_range, Subtype.range_coe, ← hC_eq,
          Set.inter_assoc, Set.inter_eq_right.mpr hC_sub]
      rw [← hmap_res, hemb.lintegral_map]
    rw [hpre]
    have hmp := Measure.measurePreserving_homeomorphUnitSphereProd
      (μ := (volume : Measure E))
    have hdim : Module.finrank ℝ E - 1 = m := by
      simp [E]
    rw [hdim] at hmp
    have hfun : ∀ z : ({0}ᶜ : Set E),
        ENNReal.ofReal |(f' z.val).det| =
          (fun p : HypSphere m × Set.Ioi (0 : ℝ) ↦
            ENNReal.ofReal ((lorentzFactor A p.1 ^ m)⁻¹)) (homeomorphUnitSphereProd E z) := by
      intro ⟨x, hx⟩
      have hx0 : x ≠ 0 := hx
      have hdet := (hasFDerivAt_lorentzRadialMap A hx0).2
      have hf'x : f' x = _ := dite_eq_right_of_eq_false (eq_false hx0)
      rw [hf'x, hdet]
      congr 2
      have hfst : (homeomorphUnitSphereProd E ⟨x, hx⟩).1 =
          ⟨‖x‖⁻¹ • x, by
            have hr : 0 < ‖x‖ := norm_pos_iff.mpr hx0
            rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_eq_abs,
              abs_of_pos (inv_pos.mpr hr), inv_mul_cancel₀ hr.ne']⟩ := by
        ext i; simp [homeomorphUnitSphereProd_apply_fst_coe]
      rw [hfst]
    simp_rw [hfun]
    have hmeas_g : Measurable (fun p : HypSphere m × Set.Ioi (0 : ℝ) ↦
        ENNReal.ofReal ((lorentzFactor A p.1 ^ m)⁻¹)) :=
      (((continuous_lorentzFactor A).pow m).inv₀
        (fun θ ↦ pow_ne_zero m (lorentzFactor_pos A θ).ne')).measurable.comp measurable_fst
        |>.ennreal_ofReal
    rw [hmp.setLIntegral_comp_preimage_emb (homeomorphUnitSphereProd E).measurableEmbedding
      (fun p : HypSphere m × Set.Ioi (0 : ℝ) ↦ ENNReal.ofReal ((lorentzFactor A p.1 ^ m)⁻¹))
      (s ×ˢ Set.Iio r₁)]
    rw [MeasureTheory.setLIntegral_prod _ hmeas_g.aemeasurable]
    simp only [lintegral_const, Measure.restrict_apply_univ]
    have hmeas_f : Measurable (fun θ : HypSphere m ↦
        ENNReal.ofReal ((lorentzFactor A θ ^ m)⁻¹)) :=
      (((continuous_lorentzFactor A).pow m).inv₀
        (fun θ ↦ pow_ne_zero m (lorentzFactor_pos A θ).ne')).measurable.ennreal_ofReal
    rw [lintegral_mul_const _ hmeas_f]
  have hioi : Measure.volumeIoiPow m (Set.Iio r₁) = ((m + 1 : ℕ) : ℝ≥0∞)⁻¹ := by
    rw [Measure.volumeIoiPow_apply_Iio]
    simp only [r₁, one_pow, one_div]
    rw [ENNReal.ofReal_inv_of_pos (by positivity)]
    congr 1
    exact_mod_cast ENNReal.ofReal_natCast (m + 1)
  have htoSphere : (volume : Measure E).toSphere ((fun θ : HypSphere m ↦ A • θ) '' s) =
      ∫⁻ θ in s, ENNReal.ofReal ((lorentzFactor A θ ^ m)⁻¹)
        ∂(volume : Measure E).toSphere := by
    rw [Measure.toSphere_apply' (volume : Measure E) hs_im_meas, hjac, hrhs, hioi,
      show Module.finrank ℝ E = m + 1 from finrank_euclideanSpace_fin]
    rw [mul_comm _ ((m + 1 : ℕ) : ℝ≥0∞)⁻¹, ← mul_assoc,
      ENNReal.mul_inv_cancel (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero m)) (ENNReal.natCast_ne_top _),
      one_mul]
  simp only [uniformSphereMeasure_def, smul_apply, smul_eq_mul, Measure.restrict_smul,
    lintegral_smul_measure, htoSphere]

/-- Pushforward of `uniformSphereMeasure` by `A` has density `(lorentzFactor A⁻¹ θ ^ m)⁻¹`. -/
theorem uniformSphereMeasure_map_lorentzGroup {m : ℕ} (A : LorentzGroup m) :
    Measure.map (fun θ : HypSphere m ↦ A • θ)
        (uniformSphereMeasure (EuclideanSpace ℝ (Fin (m + 1)))) =
      (uniformSphereMeasure (EuclideanSpace ℝ (Fin (m + 1)))).withDensity
        (fun θ ↦ ENNReal.ofReal ((lorentzFactor A⁻¹ θ ^ m)⁻¹)) := by
  ext s hs
  rw [Measure.map_apply (continuous_lorentzAction_sphere A).measurable hs,
    withDensity_apply _ hs]
  have hpre : (fun θ : HypSphere m ↦ A • θ) ⁻¹' s =
      (fun θ : HypSphere m ↦ A⁻¹ • θ) '' s := by
    ext θ
    constructor
    · intro hθ
      exact ⟨A • θ, hθ, by simp⟩
    · rintro ⟨ψ, hψ, rfl⟩
      simpa using hψ
  rw [hpre, uniformSphereMeasure_image_lorentzGroup A⁻¹ hs]

/-- `O(m + 1)`-invariance of the round sphere measure under `LorentzGroup.ofOrthogonal`. -/
theorem uniformSphereMeasure_map_ofOrthogonal {m : ℕ}
    (U : EuclideanSpace ℝ (Fin (m + 1)) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (m + 1))) :
    Measure.map (fun θ : HypSphere m ↦ ofOrthogonal U • θ)
        (uniformSphereMeasure (EuclideanSpace ℝ (Fin (m + 1)))) =
      uniformSphereMeasure (EuclideanSpace ℝ (Fin (m + 1))) := by
  convert U.map_uniformSphereMeasure using 2
  funext θ
  exact Subtype.ext (ofOrthogonal_smul_sphere U θ)

/-! ### Part 5: Visual Measure Family `visualMeasure x` and Equivariance -/

/-- The visual (Patterson–Sullivan) measure on `HypSphere m` seen from `x ∈ HypSpace m`:
`dν_x(θ) = exp(-m · busemann x θ) dσ(θ)`. -/
def visualMeasure {m : ℕ} (x : HypSpace m) : Measure (HypSphere m) :=
  (uniformSphereMeasure (EuclideanSpace ℝ (Fin (m + 1)))).withDensity
    (fun θ ↦ ENNReal.ofReal (Real.exp (-((m : ℝ) * busemann x θ))))

@[simp]
theorem visualMeasure_hypOrigin (m : ℕ) :
    visualMeasure (hypOrigin m) = uniformSphereMeasure (EuclideanSpace ℝ (Fin (m + 1))) := by
  simp [visualMeasure]

/-- Exact density relation between `busemann (A • hypOrigin m) θ` and `lorentzFactor A⁻¹ θ`. -/
theorem busemann_smul_hypOrigin {m : ℕ} (A : LorentzGroup m) (θ : HypSphere m) :
    busemann (A • hypOrigin m) θ = Real.log (lorentzFactor A⁻¹ θ) := by
  have h1 := busemann_smul A⁻¹ (A • hypOrigin m) θ
  rw [inv_smul_smul, busemann_hypOrigin] at h1
  linarith

/-- Visual measure at `A • hypOrigin m` is the pushforward of `uniformSphereMeasure` by `A`. -/
theorem visualMeasure_smul_hypOrigin {m : ℕ} (A : LorentzGroup m) :
    visualMeasure (A • hypOrigin m) =
      Measure.map (fun θ : HypSphere m ↦ A • θ)
        (uniformSphereMeasure (EuclideanSpace ℝ (Fin (m + 1)))) := by
  rw [uniformSphereMeasure_map_lorentzGroup A, visualMeasure]
  congr 1
  funext θ
  congr 1
  rw [busemann_smul_hypOrigin, Real.exp_neg, Real.exp_natCast_mul,
    Real.exp_log (lorentzFactor_pos A⁻¹ θ)]

/-- `LorentzGroup m`-equivariance of the visual measure family: `A_* ν_x = ν_{A • x}`. -/
theorem visualMeasure_map_lorentzGroup {m : ℕ} (A : LorentzGroup m) (x : HypSpace m) :
    Measure.map (fun θ : HypSphere m ↦ A • θ) (visualMeasure x) = visualMeasure (A • x) := by
  obtain ⟨B, hB⟩ := exists_smul_hypOrigin_eq x
  rw [← hB, visualMeasure_smul_hypOrigin B,
    Measure.map_map (continuous_lorentzAction_sphere A).measurable
      (continuous_lorentzAction_sphere B).measurable,
    ← mul_smul, visualMeasure_smul_hypOrigin (A * B)]
  congr 1
  funext θ
  simp [mul_smul]

/-- Every visual measure `visualMeasure x` is a probability measure on `HypSphere m`. -/
instance isProbabilityMeasure_visualMeasure {m : ℕ} (x : HypSpace m) :
    IsProbabilityMeasure (visualMeasure x) := by
  obtain ⟨A, hA⟩ := exists_smul_hypOrigin_eq x
  rw [← hA, visualMeasure_smul_hypOrigin A]
  refine ⟨by rw [Measure.map_apply (continuous_lorentzAction_sphere A).measurable .univ]; simp⟩

/-- Every visual measure `visualMeasure x` is atomless when `1 ≤ m`. -/
theorem nullSingletonClass_visualMeasure {m : ℕ} (hm : 1 ≤ m) (x : HypSpace m) :
    NullSingletonClass (visualMeasure x) where
  measure_singleton θ := by
    rw [visualMeasure, withDensity_apply _ (measurableSet_singleton θ)]
    have h0 : uniformSphereMeasure (EuclideanSpace ℝ (Fin (m + 1))) {θ} = 0 :=
      (nullSingletonClass_uniformSphereMeasure
        (by rw [finrank_euclideanSpace_fin]; omega)).measure_singleton θ
    rw [Measure.restrict_eq_zero.mpr h0, lintegral_zero_measure]

/-- Bochner integral with respect to `visualMeasure x` expressed as an integral against
`uniformSphereMeasure` weighted by the Poisson kernel `exp(-m · busemann x θ)`. -/
theorem integral_visualMeasure {m : ℕ} {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (x : HypSpace m) (f : HypSphere m → F) :
    ∫ θ, f θ ∂(visualMeasure x) =
      ∫ θ, Real.exp (-((m : ℝ) * busemann x θ)) • f θ
        ∂(uniformSphereMeasure (EuclideanSpace ℝ (Fin (m + 1)))) := by
  have hmeas : Measurable (fun θ : HypSphere m ↦
      ENNReal.ofReal (Real.exp (-((m : ℝ) * busemann x θ)))) :=
    (Real.continuous_exp.comp
      (continuous_const.mul (continuous_busemann_snd x)).neg).measurable.ennreal_ofReal
  have hlt : ∀ᵐ θ ∂(uniformSphereMeasure (EuclideanSpace ℝ (Fin (m + 1)))),
      ENNReal.ofReal (Real.exp (-((m : ℝ) * busemann x θ))) < ∞ :=
    Filter.Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top
  rw [visualMeasure, integral_withDensity_eq_integral_toReal_smul hmeas hlt]
  congr 1
  funext θ
  rw [ENNReal.toReal_ofReal (Real.exp_pos _).le]

end TauCeti.Mostow

end
