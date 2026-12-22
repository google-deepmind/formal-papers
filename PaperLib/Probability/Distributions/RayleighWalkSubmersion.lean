module

public import PaperLib.Probability.Distributions.RayleighWalk
public import Mathlib.Geometry.Manifold.Instances.Sphere
public import TauCeti.Geometry.Manifold.ContMDiff.Pi

import PaperLib.MeasureTheory.Constructions.MeasureDisintegration
import PaperLib.Probability.Distributions.RayleighWalkFourier
import Mathlib.Analysis.InnerProductSpace.Projection.Reflection
import Mathlib.MeasureTheory.Measure.Haar.Basic
import TauCeti.Analysis.Matrix.EuclideanLin
import TauCeti.Geometry.Manifold.Instances.Sphere
import TauCeti.Geometry.Manifold.IsManifold.Pi
import TauCeti.Geometry.Manifold.MFDeriv.NormedSpace
import TauCeti.Geometry.Manifold.MFDeriv.Pi
import TauCeti.Geometry.Sphere.LinearIsometry
import Mathlib.Probability.HasLaw
import Mathlib.Probability.Density
import TauCeti.Probability.Distributions.Beta.Uniform
import TauCeti.Probability.Distributions.Uniform.Sphere.Coordinate
import TauCeti.Topology.Algebra.UnitaryGroup

/-!
# Submersion Geometry, Support, and Two-Step Kernel of the Rayleigh Sphere Walk

This module establishes the smooth submersion locus of the `n`-step unit-sphere vector-sum map
`(S²)ⁿ → ℝ³`, identifies the topological support of `ProbabilityTheory.uniformSphereSumMeasure n`
for `n ≥ 3` as the closed ball `Metric.closedBall 0 n`, and constructs the coordinate-free two-step
circle kernel `ProbabilityTheory.twoStepCircleMap` with radial density
`ProbabilityTheory.twoStepDensity`, proving Haar-averaging invariance and the two-step
disintegration identity for `(uniformSphereMeasure ℝ³)⊗²`.

## Main declarations

* `ProbabilityTheory.IsCollinearSphereTuple`, `ProbabilityTheory.contMDiff_sum_unitSphere`,
  `ProbabilityTheory.surjective_mfderiv_sum_unitSphere_iff`: smoothness of the vector-sum map
  `(S²)ⁿ → ℝ³` and characterization of its submersion locus as the complement of collinear tuples
  for `2 ≤ n`.
* `ProbabilityTheory.support_uniformSphereSumMeasure`: for `3 ≤ n`, the topological support of
  `uniformSphereSumMeasure n` is `Metric.closedBall 0 (n : ℝ)`.
* `ProbabilityTheory.twoStepDensity`, `ProbabilityTheory.twoStepOrthVec`,
  `ProbabilityTheory.twoStepCircleMap`: coordinate-free two-step circle parametrization of fibers
  of `x₁ + x₂ = z` on `(S²)²`, its singular weight `(8 * π * ‖z‖)⁻¹` on `0 < ‖z‖ < 2`, regularity,
  small-ball `O(δ)` integrability estimates, and `O(3)`-equivariance.
* `ProbabilityTheory.map_twoStepCircleMap_prod_eq_pi`,
  `ProbabilityTheory.integral_twoStepDensity_twoStepCircleMap`: exact disintegration of
  `(uniformSphereMeasure ℝ³)⊗²` into `(uniformSphereSumMeasure 2) ⊗ uniformSphereMeasure ℝ³` via
  `twoStepCircleMap`.

## References

* Jason Cantarella, Tetsuo Deguchi, Clayton Shonkwiler, Erica Uehara, *Random graph embeddings
  with general edge potentials*, arXiv:2205.09049 (2022) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Filter Function Manifold MeasureTheory Metric Set
open scoped ENNReal NNReal ContDiff InnerProductSpace Manifold Topology CompactlySupported

namespace ProbabilityTheory

/-! ### Section 1: Smoothness and submersion locus of the unit-sphere sum map -/

/-- A tuple `x : Fin n → S²` of unit vectors in `EuclideanSpace ℝ (Fin 3)` is **collinear** if all
its entries lie in a single one-dimensional real subspace `ℝ ∙ u`. -/
def IsCollinearSphereTuple {n : ℕ}
    (x : Fin n → Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) : Prop :=
  ∃ u : EuclideanSpace ℝ (Fin 3),
    ∀ i : Fin n, (x i : EuclideanSpace ℝ (Fin 3)) ∈ Submodule.span ℝ {u}

/-- Unapplied unfolding formula for `ProbabilityTheory.IsCollinearSphereTuple`. -/
theorem isCollinearSphereTuple_def {n : ℕ}
    (x : Fin n → Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :
    IsCollinearSphereTuple x =
      (∃ u : EuclideanSpace ℝ (Fin 3),
        ∀ i : Fin n, (x i : EuclideanSpace ℝ (Fin 3)) ∈ Submodule.span ℝ {u}) := by
  rfl

@[simp]
theorem isCollinearSphereTuple_iff {n : ℕ}
    {x : Fin n → Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1} :
    IsCollinearSphereTuple x ↔
      ∃ u : EuclideanSpace ℝ (Fin 3),
        ∀ i : Fin n, (x i : EuclideanSpace ℝ (Fin 3)) ∈ Submodule.span ℝ {u} := by
  rfl

/-- The vector-sum map `(S²)ⁿ → ℝ³` is smooth of every differentiability order with respect to the
product manifold structure on `(S²)ⁿ`. -/
theorem contMDiff_sum_unitSphere (n : ℕ) {m : ℕ∞ω} :
    ContMDiff (ModelWithCorners.pi fun _ : Fin n ↦ 𝓡 2) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) m
      (fun y : Fin n → Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 ↦
        ∑ i, (y i : EuclideanSpace ℝ (Fin 3))) := by
  have : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 2 + 1) :=
    TauCeti.finrank_euclideanSpace_fin_succ_fact 2
  exact ContMDiff.sum fun i _ ↦ contMDiff_coe_sphere.comp contMDiff_apply

/-- For `2 ≤ n`, the manifold differential of the vector-sum map `(S²)ⁿ → ℝ³` at `x` is surjective
if and only if `x` is not a collinear tuple. -/
theorem surjective_mfderiv_sum_unitSphere_iff {n : ℕ} (hn : 2 ≤ n)
    (x : Fin n → Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :
    Function.Surjective
        (mfderiv (ModelWithCorners.pi fun _ : Fin n ↦ 𝓡 2) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))
          (fun y ↦ ∑ i, (y i : EuclideanSpace ℝ (Fin 3))) x) ↔
      ¬ IsCollinearSphereTuple x := by
  classical
  have : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 2 + 1) :=
    TauCeti.finrank_euclideanSpace_fin_succ_fact 2
  let E := EuclideanSpace ℝ (Fin 3)
  let S := Metric.sphere (0 : E) 1
  let IPi := ModelWithCorners.pi fun _ : Fin n ↦ 𝓡 2
  let g : (Fin n → S) → E := fun y ↦ ∑ i, (y i : E)
  have hcoe : ∀ u : S, MDifferentiableAt (𝓡 2) 𝓘(ℝ, E) ((↑) : S → E) u :=
    fun u ↦ (contMDiff_coe_sphere (m := 1) u).mdifferentiableAt one_ne_zero
  have hcoord : ∀ i : Fin n, HasMFDerivAt IPi 𝓘(ℝ, E) (fun y : Fin n → S ↦ (y i : E)) x
      ((mvfderiv (𝓡 2) ((↑) : S → E) (x i)).comp (ContinuousLinearMap.proj i)) := fun i ↦
    (hcoe (x i)).hasMFDerivAt.comp x (TauCeti.hasMFDerivAt_apply i x)
  have hsum_eval : ∀ v : TangentSpace IPi x,
      mvfderiv IPi g x v = ∑ i : Fin n, mvfderiv (𝓡 2) ((↑) : S → E) (x i) (v i) := fun v ↦ by
    rw [show g = (fun y : Fin n → S ↦ ∑ i ∈ Finset.univ, (y i : E)) from rfl,
      TauCeti.mvfderiv_fun_sum fun i _ ↦ (hcoord i).mdifferentiableAt, sum_apply]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [mvfderiv_apply_eq_fromTangentSpace_mfderiv_apply, (hcoord i).mfderiv,
      NormedSpace.fromTangentSpace_apply]
    rfl
  have hrange : (mvfderiv IPi g x).range = ⨆ i : Fin n, (ℝ ∙ (x i : E))ᗮ := by
    apply le_antisymm
    · rintro _ ⟨v, rfl⟩
      change mvfderiv IPi g x v ∈ ⨆ i : Fin n, (ℝ ∙ (x i : E))ᗮ
      rw [hsum_eval v]
      refine Submodule.sum_mem _ fun i _ ↦ Submodule.mem_iSup_of_mem i ?_
      rw [← range_mvfderiv_subtypeVal (n := 2) (x i)]
      exact LinearMap.mem_range_self _ _
    · refine iSup_le fun i w hw ↦ ?_
      rw [← range_mvfderiv_subtypeVal (n := 2) (x i)] at hw
      obtain ⟨vi, rfl⟩ := hw
      let v : TangentSpace IPi x := fun j ↦ if j = i then vi else 0
      refine ⟨v, ?_⟩
      change mvfderiv IPi g x v = _
      rw [hsum_eval v, Finset.sum_eq_single i]
      · exact congrArg _ (ite_eq_left rfl)
      · intro j _ hji
        have hvj : (v j : EuclideanSpace ℝ (Fin 2)) = (0 : TangentSpace (𝓡 2) (x j)) :=
          ite_eq_right hji
        exact (congrArg (mfderiv (𝓡 2) 𝓘(ℝ, E) ((↑) : S → E) (x j)) hvj).trans (map_zero _)
      · intro hi
        exact absurd (Finset.mem_univ i) hi
  have hsurj :
      Function.Surjective (mfderiv IPi 𝓘(ℝ, E) g x) ↔ (mvfderiv IPi g x).range = ⊤ := by
    have h1 := TauCeti.range_mvfderiv (I := IPi) (g := g) (x := x)
    let e := (NormedSpace.fromTangentSpace (𝕜 := ℝ) (g x)).toLinearEquiv
    have h1' : (mvfderiv IPi g x).range =
        Submodule.map (e : TangentSpace 𝓘(ℝ, E) (g x) →ₗ[ℝ] E)
          (mfderiv IPi 𝓘(ℝ, E) g x : TangentSpace IPi x →ₗ[ℝ] _).range := h1
    rw [h1', ← e.range, ← Submodule.map_top (e : TangentSpace 𝓘(ℝ, E) (g x) →ₗ[ℝ] E),
      (Submodule.map_injective_of_injective e.injective).eq_iff, LinearMap.range_eq_top]
    rfl
  rw [hsurj, hrange, ← Submodule.orthogonal_eq_bot_iff, Submodule.eq_bot_iff]
  have horth_mem : ∀ u : E,
      u ∈ (⨆ i : Fin n, (ℝ ∙ (x i : E))ᗮ)ᗮ ↔ ∀ i : Fin n, u ∈ ℝ ∙ (x i : E) := fun u ↦ by
    rw [Submodule.mem_orthogonal]
    constructor
    · intro hu i
      rw [← Submodule.orthogonal_orthogonal (K := ℝ ∙ (x i : E)), Submodule.mem_orthogonal]
      exact fun w hw ↦ hu w (Submodule.mem_iSup_of_mem i hw)
    · intro hu w hw
      refine Submodule.iSup_induction (fun i ↦ (ℝ ∙ (x i : E))ᗮ)
        (motive := fun w' ↦ ⟪w', u⟫_ℝ = 0) hw (fun i w' hw' ↦ ?_) (by simp)
        fun w₁ w₂ hw₁ hw₂ ↦ by rw [inner_add_left, hw₁, hw₂, add_zero]
      rw [real_inner_comm]
      exact (Submodule.mem_orthogonal (ℝ ∙ (x i : E)) w').mp hw' u (hu i)
  rw [isCollinearSphereTuple_iff]
  constructor
  · rintro hbot ⟨u, hu⟩
    let i₀ : Fin n := ⟨0, by omega⟩
    obtain ⟨c₀, hc₀⟩ := Submodule.mem_span_singleton.mp (hu i₀)
    have hu_ne : u ≠ 0 := by
      rintro rfl
      exact ne_zero_of_mem_unit_sphere (x i₀) (by simpa using hc₀.symm)
    refine hu_ne (hbot u ((horth_mem u).mpr fun i ↦ ?_))
    obtain ⟨ci, hci⟩ := Submodule.mem_span_singleton.mp (hu i)
    have hci_ne : ci ≠ 0 := by
      rintro rfl
      exact ne_zero_of_mem_unit_sphere (x i) (by simpa using hci.symm)
    exact Submodule.mem_span_singleton.mpr ⟨ci⁻¹, by rw [← hci, inv_smul_smul₀ hci_ne]⟩
  · intro hnot u hu_orth
    by_contra hu_ne
    refine hnot ⟨u, fun i ↦ ?_⟩
    obtain ⟨ci, hci⟩ := Submodule.mem_span_singleton.mp ((horth_mem u).mp hu_orth i)
    have hci_ne : ci ≠ 0 := by
      rintro rfl
      exact hu_ne (by simpa using hci.symm)
    exact Submodule.mem_span_singleton.mpr ⟨ci⁻¹, by rw [← hci, inv_smul_smul₀ hci_ne]⟩

/-! ### Section 2: Topological support of `uniformSphereSumMeasure` -/

/-- For `3 ≤ n`, the topological support of `uniformSphereSumMeasure n` is the closed Euclidean ball
`Metric.closedBall 0 (n : ℝ)`. -/
theorem support_uniformSphereSumMeasure {n : ℕ} (hn : 3 ≤ n) :
    (uniformSphereSumMeasure n).support =
      Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) (n : ℝ) := by
  let E := EuclideanSpace ℝ (Fin 3)
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  apply Subset.antisymm
  · intro y hy
    by_contra hnot
    have hpos := (Measure.mem_support_iff_forall y).mp hy
      (Metric.closedBall (0 : E) (n : ℝ))ᶜ (isClosed_closedBall.isOpen_compl.mem_nhds hnot)
    have hzero : uniformSphereSumMeasure n (Metric.closedBall (0 : E) (n : ℝ))ᶜ = 0 := by
      rw [uniformSphereSumMeasure_eq_withDensity hn,
        withDensity_apply _ isClosed_closedBall.isOpen_compl.measurableSet]
      refine (setLIntegral_eq_zero_iff isClosed_closedBall.isOpen_compl.measurableSet
        (((continuous_rayleighWalkDensity hn).comp continuous_norm).measurable.ennreal_ofReal)).mpr
        (Eventually.of_forall fun z hz ↦ ?_)
      simp only [mem_compl_iff, mem_closedBall_zero_iff, not_le] at hz
      change ENNReal.ofReal (rayleighWalkDensity n ‖z‖) = 0
      rw [rayleighWalkDensity_eq_zero_of_natCast_le hn (hz.le.trans (le_abs_self _)),
        ENNReal.ofReal_zero]
    exact hpos.ne' hzero
  · have hball_sub : Metric.ball (0 : E) (n : ℝ) ⊆ (uniformSphereSumMeasure n).support := by
      intro y hy
      rw [Measure.mem_support_iff_forall]
      intro V hV
      have hy_lt : ‖y‖ < (n : ℝ) := by simpa using hy
      have hpos : 0 < rayleighWalkDensity n ‖y‖ :=
        rayleighWalkDensity_pos_of_lt hn (norm_nonneg y) hy_lt
      have hcont : Continuous fun z : E ↦ rayleighWalkDensity n ‖z‖ :=
        (continuous_rayleighWalkDensity hn).comp continuous_norm
      have hnhds : V ∩ {z : E | rayleighWalkDensity n ‖y‖ / 2 < rayleighWalkDensity n ‖z‖} ∈ 𝓝 y :=
        Filter.inter_mem hV ((isOpen_lt continuous_const hcont).mem_nhds (half_lt_self hpos))
      obtain ⟨r, hr_pos, hr_sub⟩ := Metric.mem_nhds_iff.mp hnhds
      have hvol_pos : 0 < (volume : Measure E) (Metric.ball y r) :=
        Metric.measure_ball_pos volume y hr_pos
      calc (0 : ℝ≥0∞)
          < ENNReal.ofReal (rayleighWalkDensity n ‖y‖ / 2) * volume (Metric.ball y r) :=
            ENNReal.mul_pos (ENNReal.ofReal_pos.mpr (half_pos hpos)).ne' hvol_pos.ne'
        _ = ∫⁻ _ in Metric.ball y r, ENNReal.ofReal (rayleighWalkDensity n ‖y‖ / 2) ∂volume := by
            rw [setLIntegral_const]
        _ ≤ ∫⁻ z in Metric.ball y r, ENNReal.ofReal (rayleighWalkDensity n ‖z‖) ∂volume :=
            setLIntegral_mono
              (((continuous_rayleighWalkDensity hn).comp continuous_norm).measurable.ennreal_ofReal)
              fun z hz ↦ ENNReal.ofReal_le_ofReal (hr_sub hz).2.le
        _ = uniformSphereSumMeasure n (Metric.ball y r) := by
            rw [uniformSphereSumMeasure_eq_withDensity hn,
              withDensity_apply _ Metric.isOpen_ball.measurableSet]
        _ ≤ uniformSphereSumMeasure n V := measure_mono fun z hz ↦ (hr_sub hz).1
    calc Metric.closedBall (0 : E) (n : ℝ)
        = closure (Metric.ball (0 : E) (n : ℝ)) := (closure_ball (0 : E) hn_pos.ne').symm
      _ ⊆ (uniformSphereSumMeasure n).support :=
          closure_minimal hball_sub Measure.isClosed_support

/-! ### Section 3: Coordinate-free two-step circle kernel and `(S²)²` disintegration -/

private lemma norm_inv_smul_mem_unitSphere {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {v : E} (hv : 0 < ‖v‖) :
    ‖v‖⁻¹ • v ∈ Metric.sphere (0 : E) 1 := by
  rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hv.le),
    inv_mul_cancel₀ hv.ne']

private lemma orthCombo_mem_unitSphere {e w : EuclideanSpace ℝ (Fin 3)} (he : ‖e‖ = 1)
    (hw : ‖w‖ = 1) (hew : ⟪e, w⟫_ℝ = 0) {h : ℝ} (hh0 : 0 ≤ h) (hh1 : h ≤ 1) :
    h • e + Real.sqrt (1 - h ^ 2) • w ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 := by
  rw [mem_sphere_zero_iff_norm]
  have hsq : ‖h • e + Real.sqrt (1 - h ^ 2) • w‖ ^ 2 = 1 := by
    rw [norm_add_sq_real, norm_smul, norm_smul, Real.norm_of_nonneg hh0,
      Real.norm_of_nonneg (Real.sqrt_nonneg _), he, hw, mul_one, mul_one,
      real_inner_smul_left, real_inner_smul_right, hew, mul_zero, mul_zero, mul_zero, add_zero,
      Real.sq_sqrt (by nlinarith)]
    ring
  nlinarith [norm_nonneg (h • e + Real.sqrt (1 - h ^ 2) • w)]

/-- Radial Lebesgue density `(8 * π * ‖z‖)⁻¹` (supported on `0 < ‖z‖ < 2`) of the two-step
unit-sphere walk `uniformSphereSumMeasure 2` in `ℝ³`. -/
def twoStepDensity (z : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  if 0 < ‖z‖ ∧ ‖z‖ < 2 then (8 * Real.pi * ‖z‖)⁻¹ else 0

/-- Unapplied unfolding formula for `ProbabilityTheory.twoStepDensity`. -/
theorem twoStepDensity_def :
    twoStepDensity = fun z : EuclideanSpace ℝ (Fin 3) ↦
      if 0 < ‖z‖ ∧ ‖z‖ < 2 then (8 * Real.pi * ‖z‖)⁻¹ else 0 := by
  rfl

/-- Nonnegativity of `ProbabilityTheory.twoStepDensity`. -/
theorem twoStepDensity_nonneg (z : EuclideanSpace ℝ (Fin 3)) : 0 ≤ twoStepDensity z := by
  unfold twoStepDensity
  split_ifs <;> positivity

/-- Borel measurability of `ProbabilityTheory.twoStepDensity`. -/
theorem measurable_twoStepDensity : Measurable twoStepDensity := by
  unfold twoStepDensity
  refine Measurable.ite ?_ ((measurable_const.mul measurable_norm).inv) measurable_const
  exact ((isOpen_lt continuous_const continuous_norm).inter
    (isOpen_lt continuous_norm continuous_const)).measurableSet

/-- Continuity of `ProbabilityTheory.twoStepDensity` away from `z = 0` and `‖z‖ = 2`. -/
theorem continuousAt_twoStepDensity {z₀ : EuclideanSpace ℝ (Fin 3)}
    (hz₀ : 0 < ‖z₀‖) (hz₂ : ‖z₀‖ ≠ 2) : ContinuousAt twoStepDensity z₀ := by
  rcases lt_or_gt_of_ne hz₂ with hlt | hgt
  · have hopen : {z : EuclideanSpace ℝ (Fin 3) | 0 < ‖z‖ ∧ ‖z‖ < 2} ∈ 𝓝 z₀ :=
      ((isOpen_lt continuous_const continuous_norm).inter
        (isOpen_lt continuous_norm continuous_const)).mem_nhds ⟨hz₀, hlt⟩
    refine (((continuous_const.mul continuous_norm).continuousAt.inv₀
      (mul_ne_zero (by positivity) hz₀.ne')) : ContinuousAt
        (fun z : EuclideanSpace ℝ (Fin 3) ↦ (8 * Real.pi * ‖z‖)⁻¹) z₀).congr ?_
    exact Filter.Eventually.mono hopen fun z hz ↦ (ite_eq_left_iff.mpr fun h ↦ absurd hz h).symm
  · have hopen : {z : EuclideanSpace ℝ (Fin 3) | 2 < ‖z‖} ∈ 𝓝 z₀ :=
      (isOpen_lt continuous_const continuous_norm).mem_nhds hgt
    refine (continuousAt_const (y := (0 : ℝ))).congr (Filter.Eventually.mono hopen fun z hz ↦ ?_)
    have hnot : ¬ (0 < ‖z‖ ∧ ‖z‖ < 2) := fun h ↦ absurd h.2 (not_lt.mpr hz.le)
    exact (ite_eq_right_iff.mpr fun h ↦ absurd h hnot).symm

/-- Orthogonal projection of a unit vector `u ∈ S²` onto the hyperplane orthogonal to `z ∈ ℝ³`. -/
def twoStepOrthVec (z : EuclideanSpace ℝ (Fin 3))
    (u : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) : EuclideanSpace ℝ (Fin 3) :=
  (u : EuclideanSpace ℝ (Fin 3)) -
    ⟪‖z‖⁻¹ • z, (u : EuclideanSpace ℝ (Fin 3))⟫_ℝ • (‖z‖⁻¹ • z)

/-- Unapplied unfolding formula for `ProbabilityTheory.twoStepOrthVec`. -/
theorem twoStepOrthVec_def :
    twoStepOrthVec = fun (z : EuclideanSpace ℝ (Fin 3))
        (u : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) ↦
      (u : EuclideanSpace ℝ (Fin 3)) -
        ⟪‖z‖⁻¹ • z, (u : EuclideanSpace ℝ (Fin 3))⟫_ℝ • (‖z‖⁻¹ • z) := by
  rfl

private def twoStepVec (sgn : ℝ) (z : EuclideanSpace ℝ (Fin 3))
    (u : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) : EuclideanSpace ℝ (Fin 3) :=
  if (0 < ‖z‖ ∧ ‖z‖ < 2) ∧ 0 < ‖twoStepOrthVec z u‖ then
    (‖z‖ / 2) • (‖z‖⁻¹ • z) +
      Real.sqrt (1 - (‖z‖ / 2) ^ 2) • (sgn • (‖twoStepOrthVec z u‖⁻¹ • twoStepOrthVec z u))
  else
    sgn • (u : EuclideanSpace ℝ (Fin 3))

private lemma twoStepVec_mem_unitSphere {sgn : ℝ} (hsgn : |sgn| = 1)
    (z : EuclideanSpace ℝ (Fin 3)) (u : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :
    twoStepVec sgn z u ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 := by
  unfold twoStepVec
  split_ifs with h
  · obtain ⟨⟨hz0, hz2⟩, hv⟩ := h
    have he : ‖‖z‖⁻¹ • z‖ = 1 := mem_sphere_zero_iff_norm.mp (norm_inv_smul_mem_unitSphere hz0)
    have hw0 : ‖‖twoStepOrthVec z u‖⁻¹ • twoStepOrthVec z u‖ = 1 :=
      mem_sphere_zero_iff_norm.mp (norm_inv_smul_mem_unitSphere hv)
    have hw : ‖sgn • (‖twoStepOrthVec z u‖⁻¹ • twoStepOrthVec z u)‖ = 1 := by
      rw [norm_smul, Real.norm_eq_abs, hsgn, one_mul, hw0]
    have hev : ⟪‖z‖⁻¹ • z, twoStepOrthVec z u⟫_ℝ = 0 := by
      unfold twoStepOrthVec
      rw [inner_sub_right, real_inner_smul_right, real_inner_self_eq_norm_sq, he]
      ring
    have hew : ⟪‖z‖⁻¹ • z, sgn • (‖twoStepOrthVec z u‖⁻¹ • twoStepOrthVec z u)⟫_ℝ = 0 := by
      rw [real_inner_smul_right, real_inner_smul_right, hev, mul_zero, mul_zero]
    exact orthCombo_mem_unitSphere he hw hew (by positivity) (by linarith)
  · rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_eq_abs, hsgn, one_mul]
    exact mem_sphere_zero_iff_norm.mp u.property

/-- Coordinate-free circle parametrization `Ψ(z, u) ∈ (S²)²` of pairs of unit vectors summing to
`z` (with antipodal fallback `(u, -u)` on the degenerate locus `z = 0`, `‖z‖ ≥ 2`, or
`u ∈ ℝ ∙ z`). -/
def twoStepCircleMap (z : EuclideanSpace ℝ (Fin 3))
    (u : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :
    Fin 2 → Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 :=
  ![⟨twoStepVec 1 z u, twoStepVec_mem_unitSphere (by norm_num) z u⟩,
    ⟨twoStepVec (-1) z u, twoStepVec_mem_unitSphere (by norm_num) z u⟩]

/-- Explicit coordinate formula for `ProbabilityTheory.twoStepCircleMap`. -/
theorem twoStepCircleMap_def (z : EuclideanSpace ℝ (Fin 3))
    (u : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :
    ((twoStepCircleMap z u 0 : EuclideanSpace ℝ (Fin 3)),
        (twoStepCircleMap z u 1 : EuclideanSpace ℝ (Fin 3))) =
      if (0 < ‖z‖ ∧ ‖z‖ < 2) ∧ 0 < ‖twoStepOrthVec z u‖ then
        ((‖z‖ / 2) • (‖z‖⁻¹ • z) +
            Real.sqrt (1 - (‖z‖ / 2) ^ 2) •
              (‖twoStepOrthVec z u‖⁻¹ • twoStepOrthVec z u),
          (‖z‖ / 2) • (‖z‖⁻¹ • z) -
            Real.sqrt (1 - (‖z‖ / 2) ^ 2) •
              (‖twoStepOrthVec z u‖⁻¹ • twoStepOrthVec z u))
      else ((u : EuclideanSpace ℝ (Fin 3)), -(u : EuclideanSpace ℝ (Fin 3))) := by
  change (twoStepVec 1 z u, twoStepVec (-1) z u) = _
  unfold twoStepVec
  split_ifs <;> simp [sub_eq_add_neg]

/-- Joint Borel measurability of `Function.uncurry ProbabilityTheory.twoStepOrthVec`. -/
theorem measurable_twoStepOrthVec_uncurry :
    Measurable (Function.uncurry twoStepOrthVec) := by
  let E := EuclideanSpace ℝ (Fin 3)
  let S := Metric.sphere (0 : E) 1
  have he : Measurable fun p : E × S ↦ ‖p.1‖⁻¹ • p.1 :=
    (measurable_norm.comp measurable_fst).inv.smul measurable_fst
  have hu : Measurable fun p : E × S ↦ (p.2 : E) := measurable_subtypeVal.comp measurable_snd
  exact hu.sub (((continuous_inner (𝕜 := ℝ) (E := E)).measurable.comp (he.prodMk hu)).smul he)

/-- Joint Borel measurability of `Function.uncurry ProbabilityTheory.twoStepCircleMap`. -/
theorem measurable_twoStepCircleMap_uncurry :
    Measurable (Function.uncurry twoStepCircleMap) := by
  let E := EuclideanSpace ℝ (Fin 3)
  let S := Metric.sphere (0 : E) 1
  rw [measurable_pi_iff]
  intro i
  rw [← (MeasurableEmbedding.subtypeVal isClosed_sphere.measurableSet).measurable_comp_iff]
  have hcond : MeasurableSet
      {p : E × S | (0 < ‖p.1‖ ∧ ‖p.1‖ < 2) ∧ 0 < ‖twoStepOrthVec p.1 p.2‖} :=
    (((isOpen_lt continuous_const continuous_norm).inter
      (isOpen_lt continuous_norm continuous_const)).measurableSet.preimage measurable_fst).inter
      ((isOpen_lt continuous_const continuous_norm).measurableSet.preimage
        measurable_twoStepOrthVec_uncurry)
  have hvec : ∀ sgn : ℝ, Measurable (Function.uncurry (twoStepVec sgn)) := fun sgn ↦ by
    refine Measurable.ite hcond ?_
      ((measurable_const (a := sgn)).smul (measurable_subtypeVal.comp measurable_snd))
    have hnorm : Measurable fun p : E × S ↦ ‖p.1‖ := measurable_norm.comp measurable_fst
    exact ((hnorm.div_const 2).smul (hnorm.inv.smul measurable_fst)).add
      ((Real.continuous_sqrt.measurable.comp
        (measurable_const.sub ((hnorm.div_const 2).pow_const 2))).smul
        ((measurable_const (a := sgn)).smul
          ((measurable_norm.comp measurable_twoStepOrthVec_uncurry).inv.smul
            measurable_twoStepOrthVec_uncurry)))
  fin_cases i <;> exact hvec _

/-- Fiber-sum identity: away from the collinear locus, `twoStepCircleMap z u` sums to `z`. -/
theorem twoStepCircleMap_sum {z : EuclideanSpace ℝ (Fin 3)} (hz : 0 < ‖z‖ ∧ ‖z‖ < 2)
    {u : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1} (hv : 0 < ‖twoStepOrthVec z u‖) :
    (twoStepCircleMap z u 0 : EuclideanSpace ℝ (Fin 3)) +
      (twoStepCircleMap z u 1 : EuclideanSpace ℝ (Fin 3)) = z := by
  change twoStepVec 1 z u + twoStepVec (-1) z u = z
  unfold twoStepVec
  rw [ite_eq_left_iff.mpr fun h ↦ absurd ⟨hz, hv⟩ h,
    ite_eq_left_iff.mpr fun h ↦ absurd ⟨hz, hv⟩ h, one_smul, neg_one_smul, smul_neg]
  calc (‖z‖ / 2) • (‖z‖⁻¹ • z) +
          Real.sqrt (1 - (‖z‖ / 2) ^ 2) • (‖twoStepOrthVec z u‖⁻¹ • twoStepOrthVec z u) +
        ((‖z‖ / 2) • (‖z‖⁻¹ • z) +
          -(Real.sqrt (1 - (‖z‖ / 2) ^ 2) • (‖twoStepOrthVec z u‖⁻¹ • twoStepOrthVec z u)))
      = (‖z‖ / 2) • (‖z‖⁻¹ • z) + (‖z‖ / 2) • (‖z‖⁻¹ • z) := by abel
    _ = ((‖z‖ / 2 + ‖z‖ / 2) * ‖z‖⁻¹) • z := by rw [← add_smul, smul_smul]
    _ = z := by rw [add_halves, mul_inv_cancel₀ hz.1.ne', one_smul]

private lemma twoStepCircleMap_diff {z : EuclideanSpace ℝ (Fin 3)} (hz : 0 < ‖z‖ ∧ ‖z‖ < 2)
    {u : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1} (hv : 0 < ‖twoStepOrthVec z u‖) :
    (2 : ℝ)⁻¹ • ((twoStepCircleMap z u 0 : EuclideanSpace ℝ (Fin 3)) -
      (twoStepCircleMap z u 1 : EuclideanSpace ℝ (Fin 3))) =
      Real.sqrt (1 - (‖z‖ / 2) ^ 2) • (‖twoStepOrthVec z u‖⁻¹ • twoStepOrthVec z u) := by
  change (2 : ℝ)⁻¹ • (twoStepVec 1 z u - twoStepVec (-1) z u) = _
  unfold twoStepVec
  rw [ite_eq_left_iff.mpr fun h ↦ absurd ⟨hz, hv⟩ h,
    ite_eq_left_iff.mpr fun h ↦ absurd ⟨hz, hv⟩ h, one_smul, neg_one_smul, smul_neg]
  set a : EuclideanSpace ℝ (Fin 3) :=
    Real.sqrt (1 - (‖z‖ / 2) ^ 2) • (‖twoStepOrthVec z u‖⁻¹ • twoStepOrthVec z u)
  have hsub : ((‖z‖ / 2) • (‖z‖⁻¹ • z) + a) - ((‖z‖ / 2) • (‖z‖⁻¹ • z) + -a) = (2 : ℝ) • a := by
    rw [two_smul]; abel
  rw [hsub, inv_smul_smul₀ two_ne_zero]

private lemma map_sphere_mem {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (Q : E ≃ₗᵢ[ℝ] E) (u : Metric.sphere (0 : E) 1) : Q u ∈ Metric.sphere (0 : E) 1 := by
  rw [mem_sphere_zero_iff_norm, Q.norm_map]
  exact mem_sphere_zero_iff_norm.mp u.property

private lemma twoStepOrthVec_orthEquiv
    (Q : EuclideanSpace ℝ (Fin 3) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 3))
    (z : EuclideanSpace ℝ (Fin 3)) (u : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :
    twoStepOrthVec (Q z) ⟨Q u, map_sphere_mem Q u⟩ = Q (twoStepOrthVec z u) := by
  unfold twoStepOrthVec
  dsimp only
  rw [Q.norm_map]
  simp only [map_sub, map_smul, Q.inner_map_map, real_inner_smul_left]

/-- Orthogonal equivariance of `ProbabilityTheory.twoStepCircleMap`. -/
theorem twoStepCircleMap_orthEquiv
    (Q : EuclideanSpace ℝ (Fin 3) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 3))
    (z : EuclideanSpace ℝ (Fin 3)) (u : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)
    (i : Fin 2) :
    twoStepCircleMap (Q z) ⟨Q u, by
        rw [mem_sphere_zero_iff_norm, Q.norm_map]
        exact mem_sphere_zero_iff_norm.mp u.property⟩ i =
      ⟨Q (twoStepCircleMap z u i), by
        rw [mem_sphere_zero_iff_norm, Q.norm_map]
        exact mem_sphere_zero_iff_norm.mp (twoStepCircleMap z u i).property⟩ := by
  have hvec : ∀ sgn : ℝ,
      twoStepVec sgn (Q z) ⟨Q u, map_sphere_mem Q u⟩ = Q (twoStepVec sgn z u) := fun sgn ↦ by
    unfold twoStepVec
    have hcond : ((0 < ‖Q z‖ ∧ ‖Q z‖ < 2) ∧
          0 < ‖twoStepOrthVec (Q z) ⟨Q u, map_sphere_mem Q u⟩‖) ↔
        ((0 < ‖z‖ ∧ ‖z‖ < 2) ∧ 0 < ‖twoStepOrthVec z u‖) := by
      rw [Q.norm_map, twoStepOrthVec_orthEquiv, Q.norm_map]
    by_cases hc : (0 < ‖z‖ ∧ ‖z‖ < 2) ∧ 0 < ‖twoStepOrthVec z u‖
    · rw [ite_eq_left_iff.mpr fun h ↦ absurd (hcond.mpr hc) h,
        ite_eq_left_iff.mpr fun h ↦ absurd hc h, Q.norm_map, twoStepOrthVec_orthEquiv, Q.norm_map]
      simp [map_add, map_smul]
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd (hcond.mp h) hc,
        ite_eq_right_iff.mpr fun h ↦ absurd h hc]
      change sgn • Q (u : EuclideanSpace ℝ (Fin 3)) = Q (sgn • (u : EuclideanSpace ℝ (Fin 3)))
      rw [map_smul]
  fin_cases i <;> exact Subtype.ext (hvec _)

/-- Continuity of `z ↦ twoStepCircleMap z u` on the nondegenerate locus. -/
theorem continuousAt_twoStepCircleMap {z₀ : EuclideanSpace ℝ (Fin 3)}
    (hz₀ : 0 < ‖z₀‖ ∧ ‖z₀‖ < 2) {u : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1}
    (hv₀ : 0 < ‖twoStepOrthVec z₀ u‖) : ContinuousAt (fun z ↦ twoStepCircleMap z u) z₀ := by
  let E := EuclideanSpace ℝ (Fin 3)
  rw [continuousAt_pi]
  intro i
  rw [Topology.IsInducing.subtypeVal.continuousAt_iff]
  have he_cont : ContinuousAt (fun z : E ↦ ‖z‖⁻¹ • z) z₀ :=
    (continuous_norm.continuousAt.inv₀ hz₀.1.ne').smul continuousAt_id
  have hv_cont : ContinuousAt (fun z : E ↦ twoStepOrthVec z u) z₀ :=
    continuousAt_const.sub
      ((ContinuousAt.inner (𝕜 := ℝ) (f := fun z : E ↦ ‖z‖⁻¹ • z) (g := fun _ : E ↦ (u : E))
        he_cont continuousAt_const).smul he_cont)
  have hopen : {z : E | (0 < ‖z‖ ∧ ‖z‖ < 2) ∧ 0 < ‖twoStepOrthVec z u‖} ∈ 𝓝 z₀ :=
    Filter.inter_mem
      (((isOpen_lt continuous_const continuous_norm).inter
        (isOpen_lt continuous_norm continuous_const)).mem_nhds hz₀)
      (hv_cont.norm.preimage_mem_nhds (isOpen_Ioi.mem_nhds hv₀))
  have hvec_cont : ∀ sgn : ℝ, ContinuousAt (fun z : E ↦ twoStepVec sgn z u) z₀ := fun sgn ↦ by
    have hmain : ContinuousAt (fun z : E ↦
        (‖z‖ / 2) • (‖z‖⁻¹ • z) +
          Real.sqrt (1 - (‖z‖ / 2) ^ 2) •
            (sgn • (‖twoStepOrthVec z u‖⁻¹ • twoStepOrthVec z u))) z₀ :=
      ((continuous_norm.continuousAt.div_const 2).smul he_cont).add
        ((Real.continuous_sqrt.continuousAt.comp
          (continuousAt_const.sub ((continuous_norm.continuousAt.div_const 2).pow 2))).smul
          ((continuousAt_const (y := sgn)).smul ((hv_cont.norm.inv₀ hv₀.ne').smul hv_cont)))
    exact hmain.congr (Filter.Eventually.mono hopen fun z hz ↦
      (ite_eq_left_iff.mpr fun h ↦ absurd hz h).symm)
  fin_cases i <;> exact hvec_cont _

private lemma uniformMeasure_singleton_eq_zero (c : ℝ) :
    TauCeti.Probability.uniformMeasure 0 1 {c} = 0 := by
  rw [TauCeti.Probability.uniformMeasure_eq_smul, smul_apply, smul_eq_mul,
    Measure.restrict_apply (measurableSet_singleton c),
    measure_mono_null inter_subset_left Real.volume_singleton, mul_zero]

/-- For every nonzero `z ∈ ℝ³`, the locus `{u ∈ S² | twoStepOrthVec z u = 0}` has
`uniformSphereMeasure` zero. -/
theorem measure_orthProj_eq_zero {z : EuclideanSpace ℝ (Fin 3)} (hz : z ≠ 0) :
    TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin 3))
      {u : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 | ¬ 0 < ‖twoStepOrthVec z u‖} = 0 := by
  let E := EuclideanSpace ℝ (Fin 3)
  let S := Metric.sphere (0 : E) 1
  let e : E := ‖z‖⁻¹ • z
  have he : ‖e‖ = 1 :=
    mem_sphere_zero_iff_norm.mp (norm_inv_smul_mem_unitSphere (norm_pos_iff.mpr hz))
  have hsub : {u : S | ¬ 0 < ‖twoStepOrthVec z u‖} ⊆
      (fun u : S ↦ ⟪e, (u : E)⟫_ℝ) ⁻¹' ({-1, 1} : Set ℝ) := by
    intro u hu
    simp only [twoStepOrthVec, mem_ofPred_eq, not_lt, norm_le_zero_iff, sub_eq_zero] at hu
    have hnorm := mem_sphere_zero_iff_norm.mp u.property
    rw [hu, norm_smul, he, mul_one, Real.norm_eq_abs] at hnorm
    simpa [Set.mem_insert_iff, Set.mem_singleton_iff, Or.comm] using
      (abs_eq (by norm_num : (0 : ℝ) ≤ 1)).mp hnorm
  refine measure_mono_null hsub ?_
  have hmeas : MeasurableSet ({-1, 1} : Set ℝ) :=
    (Set.Finite.insert (-1) (Set.finite_singleton 1)).measurableSet
  have hmap := TauCeti.Probability.map_inner_uniformSphereMeasure
    (show 2 ≤ Module.finrank ℝ E by rw [finrank_euclideanSpace_fin]; decide) e
  rw [← Measure.map_apply (by fun_prop) hmeas, hmap, he,
    show ((Module.finrank ℝ E : ℝ) - 1) / 2 = 1 by rw [finrank_euclideanSpace_fin]; norm_num,
    TauCeti.Probability.betaMeasure_one_one, Measure.map_apply (by fun_prop) hmeas]
  have hpre : (fun x : ℝ ↦ 1 * (-1 + 2 * x)) ⁻¹' ({-1, 1} : Set ℝ) = {0, 1} := by
    ext x
    simp only [one_mul, mem_preimage, mem_insert_iff, mem_singleton_iff]
    constructor <;> intro hx <;> rcases hx with h | h <;> [left; right; left; right] <;> linarith
  rw [hpre, ← Set.singleton_union]
  have hU := measure_union_le (μ := TauCeti.Probability.uniformMeasure 0 1) {0} {1}
  rw [uniformMeasure_singleton_eq_zero 0, uniformMeasure_singleton_eq_zero 1, add_zero] at hU
  exact le_antisymm hU bot_le

/-- For `z₀ ∈ ℝ³` and `c ≠ 1`, `{v ∈ S² | ‖z₀ - v‖ = c}` has `uniformSphereMeasure` zero. -/
theorem measure_norm_sub_eq_zero_of_ne_one (z₀ : EuclideanSpace ℝ (Fin 3))
    {c : ℝ} (hc : c ≠ 1) :
    TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin 3))
      {v : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 |
        ‖z₀ - (v : EuclideanSpace ℝ (Fin 3))‖ = c} = 0 := by
  let E := EuclideanSpace ℝ (Fin 3)
  let S := Metric.sphere (0 : E) 1
  by_cases hz₀ : z₀ = 0
  · subst hz₀
    have hemp : {v : S | ‖(0 : E) - (v : E)‖ = c} = ∅ := by
      ext v
      simp only [zero_sub, norm_neg, mem_sphere_zero_iff_norm.mp v.property, mem_ofPred_eq,
        mem_empty_iff_false, iff_false]
      exact Ne.symm hc
    rw [hemp, measure_empty]
  have hr_pos : 0 < ‖z₀‖ := norm_pos_iff.mpr hz₀
  let e : E := ‖z₀‖⁻¹ • z₀
  have he : ‖e‖ = 1 := mem_sphere_zero_iff_norm.mp (norm_inv_smul_mem_unitSphere hr_pos)
  let t : ℝ := (‖z₀‖ ^ 2 + 1 - c ^ 2) / (2 * ‖z₀‖)
  have hsub : {v : S | ‖z₀ - (v : E)‖ = c} ⊆ (fun v : S ↦ ⟪e, (v : E)⟫_ℝ) ⁻¹' {t} := by
    intro v hv
    simp only [mem_ofPred_eq, mem_preimage, mem_singleton_iff] at hv ⊢
    have hsq : ‖z₀ - (v : E)‖ ^ 2 = c ^ 2 := by rw [hv]
    have hnorm_v : ‖(v : E)‖ = 1 := mem_sphere_zero_iff_norm.mp v.property
    have hz_eq : z₀ = ‖z₀‖ • e := by dsimp only [e]; rw [smul_inv_smul₀ hr_pos.ne']
    rw [norm_sub_sq_real, hnorm_v, hz_eq, real_inner_smul_left, norm_smul,
      Real.norm_of_nonneg hr_pos.le, he, mul_one] at hsq
    rw [show t = (‖z₀‖ ^ 2 + 1 - c ^ 2) / (2 * ‖z₀‖) from rfl, eq_div_iff (by positivity)]
    linarith
  refine measure_mono_null hsub ?_
  have hmap := TauCeti.Probability.map_inner_uniformSphereMeasure
    (show 2 ≤ Module.finrank ℝ E by rw [finrank_euclideanSpace_fin]; decide) e
  rw [← Measure.map_apply (by fun_prop) (measurableSet_singleton t), hmap, he,
    show ((Module.finrank ℝ E : ℝ) - 1) / 2 = 1 by rw [finrank_euclideanSpace_fin]; norm_num,
    TauCeti.Probability.betaMeasure_one_one,
    Measure.map_apply (by fun_prop) (measurableSet_singleton t)]
  have hpre : (fun x : ℝ ↦ 1 * (-1 + 2 * x)) ⁻¹' {t} = {(t + 1) / 2} := by
    ext x
    simp only [one_mul, mem_preimage, mem_singleton_iff]
    constructor <;> intro h <;> linarith
  rw [hpre]
  exact uniformMeasure_singleton_eq_zero ((t + 1) / 2)

private lemma measure_ball_sub_sphere_le (w : EuclideanSpace ℝ (Fin 3))
    (hw : 1 / 2 < ‖w‖) {R : ℝ} (hR : 0 ≤ R) :
    TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin 3))
      {v : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 |
        ‖w - (v : EuclideanSpace ℝ (Fin 3))‖ < R} ≤ ENNReal.ofReal (R ^ 2) := by
  let E := EuclideanSpace ℝ (Fin 3)
  let S := Metric.sphere (0 : E) 1
  by_cases hR0 : R = 0
  · subst hR0
    have hemp : {v : S | ‖w - (v : E)‖ < 0} = ∅ :=
      Set.eq_empty_of_forall_notMem fun _ hv ↦ not_lt_of_ge (norm_nonneg _) hv
    rw [hemp, measure_empty]
    exact bot_le
  have hR_pos : 0 < R := lt_of_le_of_ne hR (Ne.symm hR0)
  let r : ℝ := ‖w‖
  have hr_pos : 0 < r := by linarith
  let e : E := r⁻¹ • w
  have he : ‖e‖ = 1 := mem_sphere_zero_iff_norm.mp (norm_inv_smul_mem_unitSphere hr_pos)
  have hsub : {v : S | ‖w - (v : E)‖ < R} ⊆
      (fun v : S ↦ ⟪e, (v : E)⟫_ℝ) ⁻¹' Set.Ioi ((r ^ 2 + 1 - R ^ 2) / (2 * r)) := by
    intro v hv
    simp only [mem_ofPred_eq, mem_preimage, mem_Ioi] at hv ⊢
    have hsq : ‖w - (v : E)‖ ^ 2 < R ^ 2 :=
      sq_lt_sq.mpr (by rwa [abs_of_nonneg (norm_nonneg _), abs_of_pos hR_pos])
    have hw_eq : w = r • e := by dsimp only [e]; rw [smul_inv_smul₀ hr_pos.ne']
    rw [norm_sub_sq_real, mem_sphere_zero_iff_norm.mp v.property, hw_eq, real_inner_smul_left,
      norm_smul, Real.norm_of_nonneg hr_pos.le, he, mul_one] at hsq
    change r ^ 2 - 2 * (r * ⟪e, (v : E)⟫_ℝ) + 1 ^ 2 < R ^ 2 at hsq
    rw [div_lt_iff₀ (by positivity)]
    linarith
  have hmap := TauCeti.Probability.map_inner_uniformSphereMeasure
    (show 2 ≤ Module.finrank ℝ E by rw [finrank_euclideanSpace_fin]; decide) e
  refine (measure_mono hsub).trans ?_
  rw [← Measure.map_apply (by fun_prop) measurableSet_Ioi, hmap, he,
    show ((Module.finrank ℝ E : ℝ) - 1) / 2 = 1 by rw [finrank_euclideanSpace_fin]; norm_num,
    TauCeti.Probability.betaMeasure_one_one, Measure.map_apply (by fun_prop) measurableSet_Ioi,
    TauCeti.Probability.uniformMeasure_eq_smul, smul_apply, smul_eq_mul,
    Measure.restrict_apply (measurableSet_Ioi.preimage (by fun_prop))]
  have hpre : (fun x : ℝ ↦ 1 * (-1 + 2 * x)) ⁻¹' Set.Ioi ((r ^ 2 + 1 - R ^ 2) / (2 * r)) ∩
        Set.Ioc 0 1 ⊆
      Set.Ioc (1 - R ^ 2 / (4 * r)) 1 := by
    intro x ⟨hx1, _, hx2⟩
    simp only [one_mul, mem_preimage, mem_Ioi] at hx1
    refine ⟨?_, hx2⟩
    have hmul : r ^ 2 + 1 - R ^ 2 < (-1 + 2 * x) * (2 * r) := (div_lt_iff₀ (by positivity)).mp hx1
    have hstrict : 4 * r - R ^ 2 < x * (4 * r) := by nlinarith [sq_nonneg (r - 1)]
    rw [show 1 - R ^ 2 / (4 * r) = (4 * r - R ^ 2) / (4 * r) by field_simp [hr_pos.ne']]
    exact (div_lt_iff₀ (by positivity)).mpr hstrict
  rw [sub_zero, ENNReal.ofReal_one, inv_one, one_mul]
  refine (measure_mono hpre).trans ?_
  rw [Real.volume_Ioc]
  refine ENNReal.ofReal_le_ofReal ?_
  have hdiv_le : R ^ 2 / (4 * r) ≤ R ^ 2 := by rw [div_le_iff₀ (by positivity)]; nlinarith
  linarith

/-- Uniform `O(δ)` Lebesgue-integral bound on `twoStepDensity (w - v)` over `{v ∈ S² | ‖w - v‖ < δ}`
for `0 < δ ≤ 1/2`. -/
theorem setLIntegral_twoStepDensity_lt_le (w : EuclideanSpace ℝ (Fin 3))
    {δ : ℝ} (hδ0 : 0 < δ) (hδ : δ ≤ 1 / 2) :
    ∫⁻ v in {v : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 |
        ‖w - (v : EuclideanSpace ℝ (Fin 3))‖ < δ},
      ENNReal.ofReal (twoStepDensity (w - (v : EuclideanSpace ℝ (Fin 3))))
      ∂TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin 3)) ≤
      ENNReal.ofReal (δ / (2 * Real.pi)) := by
  let E := EuclideanSpace ℝ (Fin 3)
  let S := Metric.sphere (0 : E) 1
  let σ : Measure S := TauCeti.Probability.uniformSphereMeasure E
  by_cases hw : ‖w‖ ≤ 1 / 2
  · have hemp : {v : S | ‖w - (v : E)‖ < δ} = ∅ := by
      ext v
      simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false, not_lt]
      have htri := norm_sub_norm_le (v : E) w
      rw [mem_sphere_zero_iff_norm.mp v.property, norm_sub_rev] at htri
      linarith
    rw [hemp, setLIntegral_empty]
    exact bot_le
  push Not at hw
  let B : ℕ → Set S := fun k ↦
    {v : S | δ / 2 ^ (k + 1) ≤ ‖w - (v : E)‖ ∧ ‖w - (v : E)‖ < δ / 2 ^ k}
  have hB_meas : ∀ k : ℕ, MeasurableSet (B k) := fun k ↦
    (isClosed_le continuous_const
      ((continuous_const.sub continuous_subtypeVal).norm)).measurableSet.inter
      (isOpen_lt
        ((continuous_const.sub continuous_subtypeVal).norm) continuous_const).measurableSet
  have hcov : {v : S | 0 < ‖w - (v : E)‖ ∧ ‖w - (v : E)‖ < δ} ⊆ ⋃ k : ℕ, B k := by
    intro v ⟨hv_pos, hv_lt⟩
    have hex : ∃ k : ℕ, δ / 2 ^ (k + 1) ≤ ‖w - (v : E)‖ := by
      obtain ⟨N, hN⟩ := exists_nat_gt (δ / ‖w - (v : E)‖)
      refine ⟨N, (div_le_iff₀ (by positivity)).mpr ?_⟩
      have h1 : δ < (N : ℝ) * ‖w - (v : E)‖ := (div_lt_iff₀ hv_pos).mp hN
      have h2 : (N : ℝ) ≤ (2 : ℝ) ^ (N + 1) := by
        exact_mod_cast (Nat.lt_two_pow_self (n := N + 1)).le.trans' (Nat.le_succ N)
      nlinarith
    classical
    refine mem_iUnion.mpr ⟨Nat.find hex, Nat.find_spec hex, ?_⟩
    cases hk₀ : Nat.find hex with
    | zero => simpa using hv_lt
    | succ m => exact lt_of_not_ge (Nat.find_min hex (hk₀ ▸ Nat.lt_succ_self m))
  have hzero_eq : ∫⁻ v in {v : S | ‖w - (v : E)‖ < δ},
        ENNReal.ofReal (twoStepDensity (w - (v : E))) ∂σ =
      ∫⁻ v in {v : S | 0 < ‖w - (v : E)‖ ∧ ‖w - (v : E)‖ < δ},
        ENNReal.ofReal (twoStepDensity (w - (v : E))) ∂σ := by
    have hmeas1 : MeasurableSet {v : S | ‖w - (v : E)‖ < δ} :=
      (isOpen_lt
        ((continuous_const.sub continuous_subtypeVal).norm) continuous_const).measurableSet
    have hmeas2 : MeasurableSet {v : S | 0 < ‖w - (v : E)‖ ∧ ‖w - (v : E)‖ < δ} :=
      (isOpen_lt continuous_const
        ((continuous_const.sub continuous_subtypeVal).norm)).measurableSet.inter hmeas1
    rw [← lintegral_indicator hmeas1, ← lintegral_indicator hmeas2]
    refine lintegral_congr fun v ↦ ?_
    by_cases hv0 : 0 < ‖w - (v : E)‖ <;> by_cases hvδ : ‖w - (v : E)‖ < δ
    · have hm1 : v ∈ {v : S | ‖w - (v : E)‖ < δ} := hvδ
      have hm2 : v ∈ {v : S | 0 < ‖w - (v : E)‖ ∧ ‖w - (v : E)‖ < δ} := ⟨hv0, hvδ⟩
      rw [Set.indicator_of_mem hm1, Set.indicator_of_mem hm2]
    · have hm1 : v ∉ {v : S | ‖w - (v : E)‖ < δ} := hvδ
      have hm2 : v ∉ {v : S | 0 < ‖w - (v : E)‖ ∧ ‖w - (v : E)‖ < δ} := fun h ↦ hvδ h.2
      rw [Set.indicator_of_notMem hm1, Set.indicator_of_notMem hm2]
    · have hm1 : v ∈ {v : S | ‖w - (v : E)‖ < δ} := hvδ
      have hm2 : v ∉ {v : S | 0 < ‖w - (v : E)‖ ∧ ‖w - (v : E)‖ < δ} := fun h ↦ hv0 h.1
      rw [Set.indicator_of_mem hm1, Set.indicator_of_notMem hm2]
      have hz : ‖w - (v : E)‖ = 0 := le_antisymm (not_lt.mp hv0) (norm_nonneg _)
      simp [twoStepDensity, hz]
    · have hm1 : v ∉ {v : S | ‖w - (v : E)‖ < δ} := hvδ
      have hm2 : v ∉ {v : S | 0 < ‖w - (v : E)‖ ∧ ‖w - (v : E)‖ < δ} := fun h ↦ hvδ h.2
      rw [Set.indicator_of_notMem hm1, Set.indicator_of_notMem hm2]
  rw [hzero_eq]
  calc ∫⁻ v in {v : S | 0 < ‖w - (v : E)‖ ∧ ‖w - (v : E)‖ < δ},
          ENNReal.ofReal (twoStepDensity (w - (v : E))) ∂σ
      ≤ ∫⁻ v in ⋃ k : ℕ, B k, ENNReal.ofReal (twoStepDensity (w - (v : E))) ∂σ :=
        lintegral_mono_set hcov
    _ ≤ ∑' k : ℕ, ∫⁻ v in B k, ENNReal.ofReal (twoStepDensity (w - (v : E))) ∂σ :=
        lintegral_iUnion_le _ _
    _ ≤ ∑' k : ℕ, ENNReal.ofReal (δ / (4 * Real.pi) * (1 / 2 : ℝ) ^ k) := by
        refine tsum_le_tsum (fun k ↦ ?_)
        have hsup_bound : ∀ v ∈ B k,
            ENNReal.ofReal (twoStepDensity (w - (v : E))) ≤
              ENNReal.ofReal ((8 * Real.pi * (δ / 2 ^ (k + 1)))⁻¹) := fun v hv ↦ by
          refine ENNReal.ofReal_le_ofReal ?_
          unfold twoStepDensity
          split_ifs
          · exact inv_anti₀ (by positivity) (mul_le_mul_of_nonneg_left hv.1 (by positivity))
          · positivity
        have hvol_B : σ (B k) ≤ ENNReal.ofReal ((δ / 2 ^ k) ^ 2) :=
          (measure_mono fun v (hv : v ∈ B k) ↦ hv.2).trans
            (measure_ball_sub_sphere_le w hw (by positivity))
        calc ∫⁻ v in B k, ENNReal.ofReal (twoStepDensity (w - (v : E))) ∂σ
            ≤ ∫⁻ _ in B k, ENNReal.ofReal ((8 * Real.pi * (δ / 2 ^ (k + 1)))⁻¹) ∂σ :=
              setLIntegral_mono' (hB_meas k) hsup_bound
          _ = ENNReal.ofReal ((8 * Real.pi * (δ / 2 ^ (k + 1)))⁻¹) * σ (B k) :=
              setLIntegral_const _ _
          _ ≤ ENNReal.ofReal ((8 * Real.pi * (δ / 2 ^ (k + 1)))⁻¹) *
                ENNReal.ofReal ((δ / 2 ^ k) ^ 2) := by gcongr
          _ = ENNReal.ofReal (δ / (4 * Real.pi) * (1 / 2 : ℝ) ^ k) := by
              rw [← ENNReal.ofReal_mul (by positivity)]
              congr 1
              rw [pow_succ, one_div, inv_pow]
              field_simp [hδ0.ne', Real.pi_ne_zero]
              norm_num
    _ = ENNReal.ofReal (δ / (2 * Real.pi)) := by
        rw [← ENNReal.ofReal_tsum_of_nonneg (fun k ↦ by positivity)
          ((summable_geometric_two).mul_left _), tsum_mul_left, tsum_geometric_two]
        congr 1; ring

/-- Coordinatewise `O(3)`-invariance of the `k`-fold product uniform sphere measure on `(S²)ᵏ`. -/
theorem map_pi_uniformSphereMeasure_orthEquiv (k : ℕ)
    (Q : EuclideanSpace ℝ (Fin 3) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 3)) :
    (Measure.pi fun _ : Fin k ↦
        TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin 3))).map
      (fun x i ↦ ⟨Q (x i), by
        rw [mem_sphere_zero_iff_norm, Q.norm_map]
        exact mem_sphere_zero_iff_norm.mp (x i).property⟩) =
      Measure.pi fun _ : Fin k ↦
        TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin 3)) := by
  exact (MeasureTheory.measurePreserving_pi _ _ fun _ ↦
    ⟨Q.continuous.measurable.subtype_map _, Q.map_uniformSphereMeasure⟩).map_eq

/-- Pushforward of `((uniformSphereSumMeasure 2).prod σ)` under `twoStepCircleMap` equals the
product measure `σ⊗²` on `(S²)²`. -/
theorem map_twoStepCircleMap_prod_eq_pi :
    ((uniformSphereSumMeasure 2).prod
        (TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin 3)))).map
      (Function.uncurry twoStepCircleMap) =
      Measure.pi fun _ : Fin 2 ↦
        TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin 3)) := by
  let E := EuclideanSpace ℝ (Fin 3)
  let S := Metric.sphere (0 : E) 1
  let σ : Measure S := TauCeti.Probability.uniformSphereMeasure E
  let G := Matrix.unitaryGroup (Fin 3) ℝ
  let toQ : G → E ≃ₗᵢ[ℝ] E := Matrix.UnitaryGroup.toLinearIsometryEquiv
  let μH : Measure G := (Measure.haar : Measure G)
  have hμH_ne_zero : μH Set.univ ≠ 0 := IsOpen.measure_ne_zero μH isOpen_univ ⟨1, mem_univ 1⟩
  let μR : Measure G := ((μH Set.univ)⁻¹ • μH).map Inv.inv
  have hμL_prob : IsProbabilityMeasure ((μH Set.univ)⁻¹ • μH) :=
    ⟨by rw [smul_apply, smul_eq_mul, ENNReal.inv_mul_cancel hμH_ne_zero (measure_ne_top μH univ)]⟩
  have hμR_prob : IsProbabilityMeasure μR :=
    (Measure.isProbabilityMeasure_map_iff continuous_inv.measurable.aemeasurable).mpr hμL_prob
  have hμR_right : ∀ r₀ : G, μR.map (· * r₀) = μR := fun r₀ ↦ by
    dsimp only [μR]
    rw [Measure.map_map (continuous_mul_const r₀).measurable continuous_inv.measurable]
    have hcomp : ((· * r₀) ∘ Inv.inv : G → G) = Inv.inv ∘ (r₀⁻¹ * ·) := by
      ext g; simp [mul_inv_rev]
    rw [hcomp, ← Measure.map_map continuous_inv.measurable (continuous_const_mul r₀⁻¹).measurable,
      Measure.map_smul _ (continuous_const_mul r₀⁻¹).measurable.aemeasurable, map_mul_left_eq_self]
  let actS : G → S → S := fun g u ↦ ⟨toQ g u, map_sphere_mem (toQ g) u⟩
  let act2 : G → (Fin 2 → S) → (Fin 2 → S) := fun g x i ↦ actS g (x i)
  have hactS_cont : Continuous (Function.uncurry actS) := by
    have h := Matrix.UnitaryGroup.continuous_toLinearIsometryEquiv_smul_unitSphere
      (𝕜 := ℝ) (ι := Fin 3)
    refine h.congr fun ⟨g, u⟩ ↦ Subtype.ext ?_
    exact LinearIsometryEquiv.coe_smul_unitSphere (toQ g) u
  have hact2_cont : Continuous (Function.uncurry act2) :=
    continuous_pi fun i ↦ hactS_cont.comp
      (continuous_fst.prodMk ((continuous_apply i).comp continuous_snd))
  let μLHS : Measure (Fin 2 → S) :=
    ((uniformSphereSumMeasure 2).prod σ).map (Function.uncurry twoStepCircleMap)
  let μRHS : Measure (Fin 2 → S) := Measure.pi fun _ : Fin 2 ↦ σ
  have hLHS_prob : IsProbabilityMeasure μLHS :=
    (Measure.isProbabilityMeasure_map_iff measurable_twoStepCircleMap_uncurry.aemeasurable).mpr
      inferInstance
  refine ext_of_isInductiveLimitDenseSeq_real
    (isInductiveLimitDenseSeq_inductiveLimitDenseSeq (Fin 2 → S) ℝ) fun m ↦ ?_
  let f : C_c(Fin 2 → S, ℝ) := inductiveLimitDenseSeq (Fin 2 → S) ℝ m
  have hRHS_inv : ∀ g : G, μRHS.map (act2 g) = μRHS :=
    fun g ↦ map_pi_uniformSphereMeasure_orthEquiv 2 (toQ g)
  have hsum2_inv : ∀ g : G,
      (uniformSphereSumMeasure 2).map (toQ g) = uniformSphereSumMeasure 2 := fun g ↦ by
    rw [uniformSphereSumMeasure_def, Measure.map_map (toQ g).continuous.measurable (by fun_prop)]
    conv_rhs => rw [show (Measure.pi fun _ : Fin 2 ↦ σ) = μRHS from rfl, ← hRHS_inv g]
    have hactg : Measurable (act2 g) :=
      (hact2_cont.comp (continuous_const.prodMk continuous_id)).measurable
    rw [Measure.map_map (by fun_prop) hactg]
    congr 1
    ext x i
    change ((toQ g) (∑ j, (x j : E))).ofLp i = (∑ j, (toQ g) (x j : E)).ofLp i
    rw [map_sum]
  have hLHS_inv : ∀ g : G, μLHS.map (act2 g) = μLHS := fun g ↦ by
    have hactg_meas : Measurable (act2 g) :=
      (hact2_cont.comp (continuous_const.prodMk continuous_id)).measurable
    dsimp only [μLHS]
    rw [Measure.map_map hactg_meas measurable_twoStepCircleMap_uncurry]
    have hprod : ((uniformSphereSumMeasure 2).prod σ).map (Prod.map (toQ g) (actS g)) =
        (uniformSphereSumMeasure 2).prod σ := by
      have hmp1 : MeasurePreserving (toQ g) (uniformSphereSumMeasure 2)
          (uniformSphereSumMeasure 2) :=
        ⟨(toQ g).continuous.measurable, hsum2_inv g⟩
      have hmp2 : MeasurePreserving (actS g) σ σ := by
        refine ⟨(toQ g).continuous.measurable.subtype_map fun x hx ↦
          map_sphere_mem (toQ g) ⟨x, hx⟩, ?_⟩
        exact (toQ g).map_uniformSphereMeasure
      exact (hmp1.prod hmp2).map_eq
    have hprod_meas : Measurable (Prod.map (toQ g) (actS g)) :=
      (toQ g).continuous.measurable.prodMap
        ((toQ g).continuous.measurable.subtype_map fun x hx ↦ map_sphere_mem (toQ g) ⟨x, hx⟩)
    have hcomp : act2 g ∘ Function.uncurry twoStepCircleMap =
        Function.uncurry twoStepCircleMap ∘ Prod.map (toQ g) (actS g) := by
      ext ⟨z, u⟩ i : 2
      apply Subtype.ext
      exact congrArg Subtype.val (twoStepCircleMap_orthEquiv (toQ g) z u i).symm
    rw [hcomp, ← Measure.map_map measurable_twoStepCircleMap_uncurry hprod_meas, hprod]
  have hRHS_avg : ∫ x, f x ∂μRHS =
      ∫ x : Fin 2 → S, ∫ _ : S, (∫ g : G, f (act2 g x) ∂μR) ∂σ ∂μRHS := by
    have hstep : ∀ g : G, ∫ x, f x ∂μRHS = ∫ x, f (act2 g x) ∂μRHS := fun g ↦ by
      have hm := integral_map
        (hact2_cont.comp (continuous_const.prodMk continuous_id)).measurable.aemeasurable
        f.continuous.aestronglyMeasurable (μ := μRHS) (φ := act2 g) (f := f)
      rw [hRHS_inv g] at hm
      exact hm
    calc ∫ x, f x ∂μRHS
        = ∫ _ : G, (∫ x, f x ∂μRHS) ∂μR := by simp
      _ = ∫ g : G, (∫ x, f (act2 g x) ∂μRHS) ∂μR := integral_congr_ae (Eventually.of_forall hstep)
      _ = ∫ x : Fin 2 → S, (∫ g : G, f (act2 g x) ∂μR) ∂μRHS := by
          rw [integral_integral_swap]
          exact (f.continuous.comp hact2_cont).integrable_of_hasCompactSupport
            (HasCompactSupport.of_compactSpace _)
      _ = ∫ x : Fin 2 → S, ∫ _ : S, (∫ g : G, f (act2 g x) ∂μR) ∂σ ∂μRHS := by simp
  have hLHS_avg : ∫ x, f x ∂μLHS =
      ∫ x : Fin 2 → S, ∫ u : S,
        (∫ g : G, f (act2 g (twoStepCircleMap ((x 0 : E) + (x 1 : E)) u)) ∂μR) ∂σ ∂μRHS := by
    have hstep : ∀ g : G, ∫ x, f x ∂μLHS = ∫ x, f (act2 g x) ∂μLHS := fun g ↦ by
      have hm := integral_map
        (hact2_cont.comp (continuous_const.prodMk continuous_id)).measurable.aemeasurable
        f.continuous.aestronglyMeasurable (μ := μLHS) (φ := act2 g) (f := f)
      rw [hLHS_inv g] at hm
      exact hm
    have hmeas_sum_u : Measurable fun p : (Fin 2 → S) × S ↦ ((p.1 0 : E) + (p.1 1 : E), p.2) :=
      ((measurable_subtypeVal.comp ((measurable_pi_apply 0).comp measurable_fst)).add
        (measurable_subtypeVal.comp ((measurable_pi_apply 1).comp measurable_fst))).prodMk
          measurable_snd
    have hmeas_comb : Measurable fun p : G × ((Fin 2 → S) × S) ↦
        f (act2 p.1 (twoStepCircleMap ((p.2.1 0 : E) + (p.2.1 1 : E)) p.2.2)) :=
      f.continuous.measurable.comp <| hact2_cont.measurable.comp <|
        measurable_fst.prodMk <|
          measurable_twoStepCircleMap_uncurry.comp (hmeas_sum_u.comp measurable_snd)
    have hint_comb : Integrable (fun p : G × ((Fin 2 → S) × S) ↦
        f (act2 p.1 (twoStepCircleMap ((p.2.1 0 : E) + (p.2.1 1 : E)) p.2.2)))
        (μR.prod (μRHS.prod σ)) :=
      Integrable.of_bound hmeas_comb.aestronglyMeasurable ‖f.toBoundedContinuousFunction‖
        (Eventually.of_forall fun p ↦ f.toBoundedContinuousFunction.norm_coe_le_norm _)
    have hmap_zu : ∀ g : G, ∫ x, f (act2 g x) ∂μLHS =
        ∫ p : (Fin 2 → S) × S,
          f (act2 g (twoStepCircleMap ((p.1 0 : E) + (p.1 1 : E)) p.2)) ∂(μRHS.prod σ) := by
      intro g
      have hact_g : Continuous (act2 g) :=
        hact2_cont.comp ((continuous_const (y := g)).prodMk continuous_id)
      have hm1 : ∫ x, f (act2 g x) ∂μLHS =
          ∫ x : E × S, f (act2 g (twoStepCircleMap x.1 x.2))
            ∂((uniformSphereSumMeasure 2).prod σ) :=
        integral_map measurable_twoStepCircleMap_uncurry.aemeasurable
          (f.continuous.comp hact_g).aestronglyMeasurable
      rw [hm1]
      have hprod_map : (uniformSphereSumMeasure 2).prod σ =
          (μRHS.prod σ).map (fun p : (Fin 2 → S) × S ↦ ((p.1 0 : E) + (p.1 1 : E), p.2)) := by
        have hmp1 : MeasurePreserving (fun x : Fin 2 → S ↦ ∑ i, (x i : E)) μRHS
            (uniformSphereSumMeasure 2) := ⟨by fun_prop, (uniformSphereSumMeasure_def 2).symm⟩
        rw [← (hmp1.prod (MeasurePreserving.id σ)).map_eq]
        congr 1
        ext ⟨x, u⟩ <;> simp [Fin.sum_univ_two]
      rw [hprod_map]
      exact integral_map (μ := μRHS.prod σ) hmeas_sum_u.aemeasurable
        ((f.continuous.comp hact_g).measurable.comp
          measurable_twoStepCircleMap_uncurry).aestronglyMeasurable
    calc ∫ x, f x ∂μLHS
        = ∫ _ : G, (∫ x, f x ∂μLHS) ∂μR := by simp
      _ = ∫ g : G, (∫ x, f (act2 g x) ∂μLHS) ∂μR := integral_congr_ae (Eventually.of_forall hstep)
      _ = ∫ g : G, (∫ p : (Fin 2 → S) × S,
            f (act2 g (twoStepCircleMap ((p.1 0 : E) + (p.1 1 : E)) p.2))
              ∂(μRHS.prod σ)) ∂μR := integral_congr_ae (Eventually.of_forall hmap_zu)
      _ = ∫ p : (Fin 2 → S) × S,
            (∫ g : G, f (act2 g (twoStepCircleMap ((p.1 0 : E) + (p.1 1 : E)) p.2)) ∂μR)
              ∂(μRHS.prod σ) := integral_integral_swap hint_comb
      _ = _ := by
          rw [integral_prod _ hint_comb.integral_prod_right]
  rw [hLHS_avg, hRHS_avg]
  have hbad_x : μRHS {x : Fin 2 → S |
      ¬ (0 < ‖(x 0 : E) + (x 1 : E)‖ ∧ ‖(x 0 : E) + (x 1 : E)‖ < 2)} = 0 := by
    have hsum_eq : (fun x : Fin 2 → S ↦ (x 0 : E) + (x 1 : E)) =
        fun x : Fin 2 → S ↦ ∑ i, (x i : E) := by ext x; simp [Fin.sum_univ_two]
    have hset : MeasurableSet {z : E | ¬ (0 < ‖z‖ ∧ ‖z‖ < 2)} :=
      ((isOpen_lt continuous_const continuous_norm).inter
        (isOpen_lt continuous_norm continuous_const)).measurableSet.compl
    change μRHS ((fun x : Fin 2 → S ↦ (x 0 : E) + (x 1 : E)) ⁻¹'
      {z : E | ¬ (0 < ‖z‖ ∧ ‖z‖ < 2)}) = 0
    rw [hsum_eq, ← uniformSphereSumMeasure_apply hset, uniformSphereSumMeasure_two_eq_withDensity,
      withDensity_apply _ hset]
    refine (setLIntegral_eq_zero_iff hset (Measurable.ite
      ((isOpen_lt continuous_const continuous_norm).inter
        (isOpen_lt continuous_norm continuous_const)).measurableSet
      ((measurable_const.mul measurable_norm).inv) measurable_const).ennreal_ofReal).mpr ?_
    refine Eventually.of_forall fun z hz ↦ ?_
    have hnz : ¬ (0 < ‖z‖ ∧ ‖z‖ < 2) := mem_ofPred_eq.mp hz
    split_ifs with h
    · exact absurd h hnz
    · rw [ENNReal.ofReal_zero]
  refine integral_congr_ae ((ae_iff.mpr hbad_x).mono fun x hx ↦ ?_)
  have hbad_u : σ {u : S | ¬ 0 < ‖twoStepOrthVec ((x 0 : E) + (x 1 : E)) u‖} = 0 :=
    measure_orthProj_eq_zero (norm_pos_iff.mp hx.1)
  refine integral_congr_ae ((ae_iff.mpr hbad_u).mono fun u hu ↦ ?_)
  set z : E := (x 0 : E) + (x 1 : E)
  set d₁ : E := (2 : ℝ)⁻¹ • ((x 0 : E) - (x 1 : E))
  set d₂ : E := (2 : ℝ)⁻¹ • ((twoStepCircleMap z u 0 : E) - (twoStepCircleMap z u 1 : E))
  have hx0_norm : ‖(x 0 : E)‖ = 1 := mem_sphere_zero_iff_norm.mp (x 0).property
  have hx1_norm : ‖(x 1 : E)‖ = 1 := mem_sphere_zero_iff_norm.mp (x 1).property
  have hd₁_orth : ⟪z, d₁⟫_ℝ = 0 := by
    dsimp only [z, d₁]
    rw [real_inner_smul_right, inner_add_left, inner_sub_right, inner_sub_right,
      real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, hx0_norm, hx1_norm,
      real_inner_comm (x 1 : E) (x 0 : E)]
    ring
  have hd₂_eq : d₂ =
      Real.sqrt (1 - (‖z‖ / 2) ^ 2) • (‖twoStepOrthVec z u‖⁻¹ • twoStepOrthVec z u) :=
    twoStepCircleMap_diff hx hu
  have hd₂_orth : ⟪z, d₂⟫_ℝ = 0 := by
    rw [hd₂_eq, real_inner_smul_right, real_inner_smul_right]
    have he : ‖‖z‖⁻¹ • z‖ = 1 := mem_sphere_zero_iff_norm.mp (norm_inv_smul_mem_unitSphere hx.1)
    have hev : ⟪‖z‖⁻¹ • z, twoStepOrthVec z u⟫_ℝ = 0 := by
      unfold twoStepOrthVec
      rw [inner_sub_right, real_inner_smul_right, real_inner_self_eq_norm_sq, he]
      ring
    have hz_eq : z = ‖z‖ • (‖z‖⁻¹ • z) := (smul_inv_smul₀ hx.1.ne' z).symm
    have hzv : ⟪z, twoStepOrthVec z u⟫_ℝ = 0 := by
      calc ⟪z, twoStepOrthVec z u⟫_ℝ
          = ⟪‖z‖ • (‖z‖⁻¹ • z), twoStepOrthVec z u⟫_ℝ := by rw [← hz_eq]
        _ = ‖z‖ * ⟪‖z‖⁻¹ • z, twoStepOrthVec z u⟫_ℝ := real_inner_smul_left _ _ _
        _ = 0 := by rw [hev, mul_zero]
    rw [hzv, mul_zero, mul_zero]
  have hd_norm : ‖d₁‖ = ‖d₂‖ := by
    have hsq1 : ‖d₁‖ ^ 2 = 1 - (‖z‖ / 2) ^ 2 := by
      have hp := parallelogram_law_with_norm ℝ (x 0 : E) (x 1 : E)
      have h2d : (x 0 : E) - (x 1 : E) = (2 : ℝ) • d₁ := by
        dsimp only [d₁]; rw [smul_inv_smul₀ two_ne_zero]
      rw [hx0_norm, hx1_norm, h2d, norm_smul, Real.norm_of_nonneg zero_le_two] at hp
      nlinarith
    have hsq2 : ‖d₂‖ ^ 2 = 1 - (‖z‖ / 2) ^ 2 := by
      rw [hd₂_eq, norm_smul, norm_smul, Real.norm_of_nonneg (Real.sqrt_nonneg _),
        Real.norm_of_nonneg (inv_nonneg.mpr hu.le), inv_mul_cancel₀ hu.ne', mul_one,
        Real.sq_sqrt (by nlinarith [hx.2])]
    nlinarith [norm_nonneg d₁, norm_nonneg d₂]
  let R : E ≃ₗᵢ[ℝ] E := Submodule.reflection (ℝ ∙ (d₁ - d₂))ᗮ
  have hRd₁ : R d₁ = d₂ := Submodule.reflection_sub hd_norm
  have hRz : R z = z := by
    refine (Submodule.reflection_eq_self_iff z).mpr ?_
    rw [Submodule.mem_orthogonal_singleton_iff_inner_left, inner_sub_right, hd₁_orth, hd₂_orth,
      sub_zero]
  have hsum : (twoStepCircleMap z u 0 : E) + (twoStepCircleMap z u 1 : E) = z :=
    twoStepCircleMap_sum hx hu
  have hRx0 : R (x 0 : E) = (twoStepCircleMap z u 0 : E) := by
    have hx0_decomp : (x 0 : E) = (2 : ℝ)⁻¹ • z + d₁ := by
      dsimp only [z, d₁]
      rw [← smul_add, add_add_sub_cancel, ← two_smul ℝ (x 0 : E), inv_smul_smul₀ two_ne_zero]
    have ha_decomp : (twoStepCircleMap z u 0 : E) = (2 : ℝ)⁻¹ • z + d₂ := by
      dsimp only [d₂]
      calc (twoStepCircleMap z u 0 : E)
          = (2 : ℝ)⁻¹ • ((2 : ℝ) • (twoStepCircleMap z u 0 : E)) :=
            (inv_smul_smul₀ two_ne_zero _).symm
        _ = (2 : ℝ)⁻¹ • (((twoStepCircleMap z u 0 : E) + (twoStepCircleMap z u 1 : E)) +
              ((twoStepCircleMap z u 0 : E) - (twoStepCircleMap z u 1 : E))) := by
            rw [two_smul]; abel_nf
        _ = (2 : ℝ)⁻¹ • z + (2 : ℝ)⁻¹ •
              ((twoStepCircleMap z u 0 : E) - (twoStepCircleMap z u 1 : E)) := by
            rw [hsum, smul_add]
    rw [hx0_decomp, map_add, map_smul, hRz, hRd₁, ← ha_decomp]
  have hRx1 : R (x 1 : E) = (twoStepCircleMap z u 1 : E) := by
    have hx1_decomp : (x 1 : E) = (2 : ℝ)⁻¹ • z - d₁ := by
      dsimp only [z, d₁]
      rw [← smul_sub, add_sub_sub_cancel, ← two_smul ℝ (x 1 : E), inv_smul_smul₀ two_ne_zero]
    have hb_decomp : (twoStepCircleMap z u 1 : E) = (2 : ℝ)⁻¹ • z - d₂ := by
      dsimp only [d₂]
      calc (twoStepCircleMap z u 1 : E)
          = (2 : ℝ)⁻¹ • ((2 : ℝ) • (twoStepCircleMap z u 1 : E)) :=
            (inv_smul_smul₀ two_ne_zero _).symm
        _ = (2 : ℝ)⁻¹ • (((twoStepCircleMap z u 0 : E) + (twoStepCircleMap z u 1 : E)) -
              ((twoStepCircleMap z u 0 : E) - (twoStepCircleMap z u 1 : E))) := by
            rw [two_smul]; abel_nf
        _ = (2 : ℝ)⁻¹ • z - (2 : ℝ)⁻¹ •
              ((twoStepCircleMap z u 0 : E) - (twoStepCircleMap z u 1 : E)) := by
            rw [hsum, smul_sub]
    rw [hx1_decomp, map_sub, map_smul, hRz, hRd₁, ← hb_decomp]
  obtain ⟨r₀, hr₀_eq⟩ := Matrix.UnitaryGroup.toLinearIsometryEquiv.surjective R
  have hact_mul : ∀ g : G, act2 (g * r₀) x = act2 g (twoStepCircleMap z u) := fun g ↦ by
    ext i : 1
    apply Subtype.ext
    change toQ (g * r₀) (x i : E) = toQ g (twoStepCircleMap z u i : E)
    rw [Matrix.UnitaryGroup.toLinearIsometryEquiv_mul_apply, hr₀_eq]
    fin_cases i
    · exact congrArg (toQ g) hRx0
    · exact congrArg (toQ g) hRx1
  have hm : ∫ g : G, f (act2 g x) ∂μR = ∫ g : G, f (act2 (g * r₀) x) ∂μR := by
    simpa [hμR_right r₀] using
      (integral_map (continuous_mul_const r₀).measurable.aemeasurable
        (f.continuous.comp (hact2_cont.comp
          (continuous_id.prodMk (continuous_const (y := x))))).aestronglyMeasurable
        (μ := μR) (φ := (· * r₀)))
  exact (integral_congr_ae (Eventually.of_forall fun g ↦ congrArg f (hact_mul g).symm)).trans
    hm.symm

/-- Two-step disintegration identity: integrating `twoStepDensity z * ∫ u, G (twoStepCircleMap z u)`
against three-dimensional Lebesgue measure reproduces `∫ x : (S²)², G x dσ⊗²` for every
continuous function `G : (Fin 2 → S²) → ℝ`. -/
theorem integral_twoStepDensity_twoStepCircleMap
    {G : (Fin 2 → Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) → ℝ}
    (hG_cont : Continuous G) :
    ∫ z : EuclideanSpace ℝ (Fin 3),
        twoStepDensity z *
          (∫ u : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1,
            G (twoStepCircleMap z u)
            ∂TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin 3))) ∂volume =
      ∫ x : Fin 2 → Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1, G x
        ∂Measure.pi fun _ : Fin 2 ↦
          TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin 3)) := by
  let E := EuclideanSpace ℝ (Fin 3)
  let S := Metric.sphere (0 : E) 1
  let σ : Measure S := TauCeti.Probability.uniformSphereMeasure E
  rw [← map_twoStepCircleMap_prod_eq_pi,
    integral_map measurable_twoStepCircleMap_uncurry.aemeasurable hG_cont.aestronglyMeasurable]
  obtain ⟨C, hC⟩ := (isCompact_univ.image hG_cont).isBounded.exists_norm_le
  have hint_prod : Integrable (fun p : E × S ↦ G (twoStepCircleMap p.1 p.2))
      ((uniformSphereSumMeasure 2).prod σ) :=
    Integrable.of_bound
      (hG_cont.measurable.comp measurable_twoStepCircleMap_uncurry).aestronglyMeasurable C
      (Eventually.of_forall fun p ↦ hC _ ⟨_, mem_univ _, rfl⟩)
  rw [show (∫ x : E × S, G (Function.uncurry twoStepCircleMap x)
        ∂((uniformSphereSumMeasure 2).prod σ)) =
      ∫ p : E × S, G (twoStepCircleMap p.1 p.2) ∂((uniformSphereSumMeasure 2).prod σ) from rfl,
    integral_prod _ hint_prod, uniformSphereSumMeasure_two_eq_withDensity]
  have hwd : (fun z : E ↦
        ENNReal.ofReal (if 0 < ‖z‖ ∧ ‖z‖ < 2 then (8 * Real.pi * ‖z‖)⁻¹ else 0)) =
      fun z : E ↦ ENNReal.ofReal (twoStepDensity z) := rfl
  rw [hwd, integral_withDensity_eq_integral_toReal_smul measurable_twoStepDensity.ennreal_ofReal
    (Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
  refine integral_congr_ae (Eventually.of_forall fun z ↦ ?_)
  dsimp only
  rw [ENNReal.toReal_ofReal (twoStepDensity_nonneg z), smul_eq_mul]

end ProbabilityTheory

end
