/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.MeasureTheory.Constructions.HaarToSphere
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import TauCeti.Analysis.Normed.Module.Normalize.Measurable
public import TauCeti.Geometry.Euclidean.Volume.Sphere

import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.PolarCoord
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.MeasureTheory.Constructions.HaarToSphere

/-!
# Orthogonal Sphere Slice Integration and Axis-Invariant Dimensional Reductions

This module develops codimension-1 latitude-slice integration on unit Euclidean spheres against
Mathlib's polar surface measure `MeasureTheory.Measure.toSphere` (`volume.toSphere`), both for a
general orthogonal product `WithLp 2 (E' × ℝ)` over a nontrivial finite-dimensional real inner
product space `E'` and specialized uniformly to `EuclideanSpace ℝ (Fin (n + 2))` for all `n : ℕ`.
It also establishes continuous-integrability on spheres, Wallis cosine-power integrals on
`[-π / 2, π / 2]`, and the cylindrical / axis-invariant dimensional reduction formula for
`2`-homogeneous and `0`-homogeneous integrands.

## Main declarations

- `MeasureTheory.sphereSliceProd`, `MeasureTheory.euclideanSpaceSuccEquiv`,
  `MeasureTheory.euclideanDropLast`, `MeasureTheory.sphereSlice`: orthogonal latitude slice map
  `(η, s) ↦ (cos s • η, sin s)`, linear isometric splitting of `EuclideanSpace ℝ (Fin (d + 1))`,
  last-coordinate projection, and Euclidean slice embedding `S^{d-1} × ℝ → S^d`.
- `Continuous.integrable_toSphere`, `ContinuousOn.integrable_toSphere`: `volume.toSphere`
  integrability for continuous functions on compact finite-dimensional unit spheres.
- `MeasureTheory.integral_cos_pow_neg_pi_div_two_pos`,
  `MeasureTheory.integral_cos_pow_neg_pi_div_two_succ`: positivity and Wallis two-step recursion
  for `∫ s in (-π / 2)..(π / 2), cos s ^ n`.
- `MeasureTheory.toSphere_withLp_prod_eq_map`, `MeasureTheory.lintegral_toSphere_withLp_prod`,
  `MeasureTheory.integrable_toSphere_withLp_prod_iff`,
  `MeasureTheory.integral_toSphere_withLp_prod`: general orthogonal codimension-1 unit sphere
  slice formula for `WithLp 2 (E' × ℝ)`.
- `MeasureTheory.toSphere_fin_succ_eq_map_sphereSlice`,
  `MeasureTheory.lintegral_toSphere_fin_succ`, `MeasureTheory.integrable_toSphere_fin_succ_iff`,
  `MeasureTheory.integral_toSphere_fin_succ`,
  `MeasureTheory.integral_toSphere_fin_succ_of_continuous`: uniform Euclidean specialization to
  `EuclideanSpace ℝ (Fin (n + 2))` for all `n : ℕ`.
- `MeasureTheory.integral_toSphere_fin_succ_comp`,
  `MeasureTheory.integral_toSphere_fin_succ_mul_cos_pow`,
  `MeasureTheory.toSphere_real_univ_fin_succ`,
  `MeasureTheory.integral_toSphere_fin_succ_axisInvariant_sub`,
  `MeasureTheory.integral_toSphere_fin_succ_axisInvariant_sub_of_continuousOn`: separated-product
  and axis-invariant dimensional reduction formulas across `S^{n+1}` and `S^n`.
- `MeasureTheory.toSphere_real_univ_fin_two`, `MeasureTheory.toSphere_real_univ_fin_three`,
  `MeasureTheory.axisInvariant_reduction_witness_fin_two`,
  `MeasureTheory.not_axisInvariant_reduction_fin_two`,
  `MeasureTheory.toSphere_fin_one_ne_slice_fin_zero`: `S^1` / `S^2` mass checks, active
  dimensional reduction witness, non-axis-invariant failure witness, and `d = 0` contrast.

## References

* Ovidiu Savin, Hui Yu, *Concentration of cones in the Alt-Phillips problem*, arXiv:2503.03626
  (2025) (source licensed under CC BY 4.0).
-/

@[expose] public section

noncomputable section

open Filter Metric Set
open scoped ENNReal RealInnerProductSpace Topology

namespace MeasureTheory

/-! ### Section 1: Orthogonal slice embeddings and Euclidean coordinate splitting -/

section SplittingAndSlice

/-- Latitude slice embedding sending an equatorial unit vector `η ∈ S(E')` and latitude `s ∈ ℝ`
to `((cos s) • η, sin s)` on the unit sphere of `WithLp 2 (E' × ℝ)`. -/
def sphereSliceProd {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
    (η : sphere (0 : E') 1) (s : ℝ) : sphere (0 : WithLp 2 (E' × ℝ)) 1 :=
  ⟨WithLp.toLp 2 (Real.cos s • (η : E'), Real.sin s), by
    rw [mem_sphere_zero_iff_norm, ← pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero,
      WithLp.prod_norm_sq_eq_of_L2]
    change ‖Real.cos s • (η : E')‖ ^ 2 + ‖Real.sin s‖ ^ 2 = 1
    simp only [norm_smul, norm_eq_of_mem_sphere η, mul_one, Real.norm_eq_abs, sq_abs]
    exact Real.cos_sq_add_sin_sq s⟩

/-- Definitional unfolding of `MeasureTheory.sphereSliceProd`. -/
theorem sphereSliceProd_def {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
    (η : sphere (0 : E') 1) (s : ℝ) :
    (sphereSliceProd η s : WithLp 2 (E' × ℝ)) =
      WithLp.toLp 2 (Real.cos s • (η : E'), Real.sin s) :=
  rfl

@[simp, grind =]
theorem sphereSliceProd_fst {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
    (η : sphere (0 : E') 1) (s : ℝ) :
    (sphereSliceProd η s : WithLp 2 (E' × ℝ)).fst = Real.cos s • (η : E') :=
  rfl

@[simp, grind =]
theorem sphereSliceProd_snd {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
    (η : sphere (0 : E') 1) (s : ℝ) :
    (sphereSliceProd η s : WithLp 2 (E' × ℝ)).snd = Real.sin s :=
  rfl

/-- Joint continuity of the orthogonal latitude slice map `sphereSliceProd`. -/
@[fun_prop]
theorem continuous_sphereSliceProd {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] :
    Continuous (fun p : sphere (0 : E') 1 × ℝ ↦ sphereSliceProd p.1 p.2) := by
  refine Continuous.subtype_mk ((WithLp.prod_continuous_toLp 2 E' ℝ).comp ?_) _
  exact ((Real.continuous_cos.comp continuous_snd).smul
    (continuous_subtypeVal.comp continuous_fst)).prodMk (Real.continuous_sin.comp continuous_snd)

/-- Joint Borel measurability of the orthogonal latitude slice map `sphereSliceProd`. -/
@[fun_prop]
theorem measurable_sphereSliceProd {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
    [MeasurableSpace E'] [BorelSpace E'] :
    Measurable (fun p : sphere (0 : E') 1 × ℝ ↦ sphereSliceProd p.1 p.2) :=
  continuous_sphereSliceProd.measurable

/-- Linear isometric equivalence splitting `EuclideanSpace ℝ (Fin (d + 1))` into its first `d`
coordinates in `EuclideanSpace ℝ (Fin d)` and its last coordinate in `ℝ`, equipped with the `L²`
product norm. -/
def euclideanSpaceSuccEquiv (d : ℕ) :
    EuclideanSpace ℝ (Fin (d + 1)) ≃ₗᵢ[ℝ] WithLp 2 (EuclideanSpace ℝ (Fin d) × ℝ) where
  toFun x := WithLp.toLp 2 (WithLp.toLp 2 (Fin.init x.ofLp), x (Fin.last d))
  invFun p := WithLp.toLp 2 (Fin.snoc (α := fun _ ↦ ℝ) p.fst.ofLp p.snd)
  map_add' x y := by
    apply WithLp.ofLp_injective 2
    ext i : 2 <;> simp [Fin.init]
  map_smul' c x := by
    apply WithLp.ofLp_injective 2
    ext i : 2 <;> simp [Fin.init]
  left_inv x := by
    ext i
    exact congrFun (Fin.snoc_init_self x.ofLp) i
  right_inv p := by
    apply WithLp.ofLp_injective 2
    ext i : 2 <;> simp [Fin.init]
  norm_map' x := by
    change ‖WithLp.toLp 2 (WithLp.toLp 2 (Fin.init x.ofLp), x (Fin.last d))‖ = ‖x‖
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), WithLp.prod_norm_sq_eq_of_L2,
      EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_castSucc]
    simp [Fin.init]

/-- Definitional unfolding of `MeasureTheory.euclideanSpaceSuccEquiv`. -/
theorem euclideanSpaceSuccEquiv_def (d : ℕ) (x : EuclideanSpace ℝ (Fin (d + 1))) :
    euclideanSpaceSuccEquiv d x =
      WithLp.toLp 2 (WithLp.toLp 2 (Fin.init x.ofLp), x (Fin.last d)) :=
  rfl

@[simp, grind =]
theorem euclideanSpaceSuccEquiv_apply_fst_apply (d : ℕ)
    (x : EuclideanSpace ℝ (Fin (d + 1))) (i : Fin d) :
    (euclideanSpaceSuccEquiv d x).fst i = x i.castSucc :=
  rfl

@[simp, grind =]
theorem euclideanSpaceSuccEquiv_apply_snd (d : ℕ) (x : EuclideanSpace ℝ (Fin (d + 1))) :
    (euclideanSpaceSuccEquiv d x).snd = x (Fin.last d) :=
  rfl

theorem euclideanSpaceSuccEquiv_symm_apply (d : ℕ)
    (p : WithLp 2 (EuclideanSpace ℝ (Fin d) × ℝ)) :
    (euclideanSpaceSuccEquiv d).symm p =
      WithLp.toLp 2 (Fin.snoc (α := fun _ ↦ ℝ) p.fst.ofLp p.snd) :=
  rfl

@[simp, grind =]
theorem euclideanSpaceSuccEquiv_symm_apply_castSucc (d : ℕ)
    (p : WithLp 2 (EuclideanSpace ℝ (Fin d) × ℝ)) (i : Fin d) :
    (euclideanSpaceSuccEquiv d).symm p i.castSucc = p.fst i := by
  simp [euclideanSpaceSuccEquiv_symm_apply]

@[simp, grind =]
theorem euclideanSpaceSuccEquiv_symm_apply_last (d : ℕ)
    (p : WithLp 2 (EuclideanSpace ℝ (Fin d) × ℝ)) :
    (euclideanSpaceSuccEquiv d).symm p (Fin.last d) = p.snd := by
  simp [euclideanSpaceSuccEquiv_symm_apply]

/-- The coordinate splitting `euclideanSpaceSuccEquiv d` preserves Lebesgue volume. -/
theorem measurePreserving_euclideanSpaceSuccEquiv (d : ℕ) :
    MeasurePreserving (euclideanSpaceSuccEquiv d) volume volume :=
  (euclideanSpaceSuccEquiv d).measurePreserving

/-- The inverse coordinate splitting `(euclideanSpaceSuccEquiv d).symm` preserves Lebesgue
volume. -/
theorem measurePreserving_euclideanSpaceSuccEquiv_symm (d : ℕ) :
    MeasurePreserving (euclideanSpaceSuccEquiv d).symm volume volume :=
  (euclideanSpaceSuccEquiv d).symm.measurePreserving

/-- Orthogonal projection dropping the last coordinate of `EuclideanSpace ℝ (Fin (d + 1))`. -/
def euclideanDropLast (d : ℕ) (x : EuclideanSpace ℝ (Fin (d + 1))) :
    EuclideanSpace ℝ (Fin d) :=
  (euclideanSpaceSuccEquiv d x).fst

/-- Definitional unfolding of `MeasureTheory.euclideanDropLast`. -/
theorem euclideanDropLast_def (d : ℕ) (x : EuclideanSpace ℝ (Fin (d + 1))) :
    euclideanDropLast d x = (euclideanSpaceSuccEquiv d x).fst :=
  rfl

@[simp, grind =]
theorem euclideanDropLast_apply (d : ℕ) (x : EuclideanSpace ℝ (Fin (d + 1))) (i : Fin d) :
    euclideanDropLast d x i = x i.castSucc :=
  rfl

@[simp, grind =]
theorem euclideanDropLast_smul (d : ℕ) (c : ℝ) (x : EuclideanSpace ℝ (Fin (d + 1))) :
    euclideanDropLast d (c • x) = c • euclideanDropLast d x := by
  ext i
  simp

/-- Continuity and measurability of the coordinate-drop projection `euclideanDropLast d`. -/
@[fun_prop]
theorem continuous_euclideanDropLast (d : ℕ) : Continuous (euclideanDropLast d) :=
  ((WithLp.prod_continuous_ofLp 2 _ _).fst).comp (euclideanSpaceSuccEquiv d).continuous

@[fun_prop]
theorem measurable_euclideanDropLast (d : ℕ) : Measurable (euclideanDropLast d) :=
  (continuous_euclideanDropLast d).measurable

/-- Euclidean latitude slice embedding sending `(η, s) ∈ S^{d-1} × ℝ` to
`(cos s • η, sin s) ∈ S^d` via `(euclideanSpaceSuccEquiv d).symm`. -/
def sphereSlice {d : ℕ} (η : sphere (0 : EuclideanSpace ℝ (Fin d)) 1) (s : ℝ) :
    sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1 :=
  Subtype.map (euclideanSpaceSuccEquiv d).symm (fun _ hx ↦ by simpa using hx)
    (sphereSliceProd η s)

/-- Definitional unfolding of `MeasureTheory.sphereSlice`. -/
theorem sphereSlice_def {d : ℕ} (η : sphere (0 : EuclideanSpace ℝ (Fin d)) 1) (s : ℝ) :
    (sphereSlice η s : EuclideanSpace ℝ (Fin (d + 1))) =
      (euclideanSpaceSuccEquiv d).symm (sphereSliceProd η s : _) :=
  rfl

@[simp, grind =]
theorem sphereSlice_castSucc {d : ℕ} (η : sphere (0 : EuclideanSpace ℝ (Fin d)) 1) (s : ℝ)
    (i : Fin d) :
    (sphereSlice η s : EuclideanSpace ℝ (Fin (d + 1))) i.castSucc =
      Real.cos s * (η : EuclideanSpace ℝ (Fin d)) i := by
  rw [sphereSlice_def, euclideanSpaceSuccEquiv_symm_apply_castSucc, sphereSliceProd_fst,
    PiLp.smul_apply, smul_eq_mul]

@[simp, grind =]
theorem sphereSlice_last {d : ℕ} (η : sphere (0 : EuclideanSpace ℝ (Fin d)) 1) (s : ℝ) :
    (sphereSlice η s : EuclideanSpace ℝ (Fin (d + 1))) (Fin.last d) = Real.sin s := by
  rw [sphereSlice_def, euclideanSpaceSuccEquiv_symm_apply_last, sphereSliceProd_snd]

@[simp, grind =]
theorem euclideanDropLast_sphereSlice {d : ℕ}
    (η : sphere (0 : EuclideanSpace ℝ (Fin d)) 1) (s : ℝ) :
    euclideanDropLast d (sphereSlice η s : EuclideanSpace ℝ (Fin (d + 1))) =
      Real.cos s • (η : EuclideanSpace ℝ (Fin d)) := by
  ext i
  simp

/-- Joint continuity and Borel measurability of the Euclidean latitude slice map `sphereSlice`. -/
@[fun_prop]
theorem continuous_sphereSlice {d : ℕ} :
    Continuous (fun p : sphere (0 : EuclideanSpace ℝ (Fin d)) 1 × ℝ ↦ sphereSlice p.1 p.2) :=
  ((euclideanSpaceSuccEquiv d).symm.continuous.comp continuous_subtypeVal).subtype_mk _ |>.comp
    continuous_sphereSliceProd

@[fun_prop]
theorem measurable_sphereSlice {d : ℕ} :
    Measurable (fun p : sphere (0 : EuclideanSpace ℝ (Fin d)) 1 × ℝ ↦ sphereSlice p.1 p.2) :=
  continuous_sphereSlice.measurable

end SplittingAndSlice

/-! ### Section 2: Continuous integrability on spheres and Wallis cosine integrals -/

section SphereIntegrability

/-- Every continuous function on the unit sphere of a finite-dimensional real inner product space
is integrable against `volume.toSphere`. -/
theorem _root_.Continuous.integrable_toSphere {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {F : Type*} [NormedAddCommGroup F] {g : sphere (0 : E) 1 → F} (hg : Continuous g) :
    Integrable g (volume : Measure E).toSphere :=
  hg.integrable_of_hasCompactSupport (.of_compactSpace _)

/-- Every function continuous on `sphere (0 : E) 1` in a finite-dimensional real inner product
space is integrable on the unit sphere against `volume.toSphere`. -/
theorem _root_.ContinuousOn.integrable_toSphere {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {F : Type*} [NormedAddCommGroup F] {g : E → F} (hg : ContinuousOn g (sphere (0 : E) 1)) :
    Integrable (fun ω : sphere (0 : E) 1 ↦ g ω) (volume : Measure E).toSphere :=
  (continuousOn_iff_continuous_domRestrict.mp hg).integrable_toSphere

end SphereIntegrability

section CosinePowerIntegrals

/-- Integral of `cos s ^ 0` over `[-π / 2, π / 2]` equals `π`. -/
@[grind =]
theorem integral_cos_pow_neg_pi_div_two_zero :
    ∫ s in (-Real.pi / 2)..(Real.pi / 2), Real.cos s ^ 0 = Real.pi := by
  simp
  ring

/-- Integral of `cos s` over `[-π / 2, π / 2]` equals `2`. -/
@[grind =]
theorem integral_cos_neg_pi_div_two :
    ∫ s in (-Real.pi / 2)..(Real.pi / 2), Real.cos s = 2 := by
  rw [integral_cos, neg_div, Real.sin_neg, Real.sin_pi_div_two]
  ring

/-- Integral of `cos s ^ 1` over `[-π / 2, π / 2]` equals `2`. -/
@[grind =]
theorem integral_cos_pow_neg_pi_div_two_one :
    ∫ s in (-Real.pi / 2)..(Real.pi / 2), Real.cos s ^ 1 = 2 := by
  simpa using integral_cos_neg_pi_div_two

/-- Every natural cosine power has strictly positive integral on `[-π / 2, π / 2]`. -/
theorem integral_cos_pow_neg_pi_div_two_pos (n : ℕ) :
    0 < ∫ s in (-Real.pi / 2)..(Real.pi / 2), Real.cos s ^ n := by
  have hab : -Real.pi / 2 < Real.pi / 2 := by linarith [Real.pi_pos]
  have hcont : Continuous (fun s : ℝ ↦ Real.cos s ^ n) := by fun_prop
  rw [intervalIntegral.integral_pos_iff_support_of_nonneg_ae' _ (hcont.intervalIntegrable _ _)]
  · refine ⟨hab, ?_⟩
    have hsub : Set.Ioo (-Real.pi / 2) (Real.pi / 2) ⊆
        Function.support (fun s : ℝ ↦ Real.cos s ^ n) ∩ Set.Ioc (-Real.pi / 2) (Real.pi / 2) := by
      intro s hs
      refine ⟨?_, hs.1, hs.2.le⟩
      rw [Function.mem_support]
      exact pow_ne_zero n (Real.cos_pos_of_mem_Ioo ⟨by linarith [hs.1], hs.2⟩).ne'
    exact (Real.volume_Ioo ▸ ENNReal.ofReal_pos.mpr (sub_pos.mpr hab)).trans_le (measure_mono hsub)
  · rw [Filter.EventuallyLE, ae_restrict_iff' measurableSet_uIoc]
    refine Eventually.of_forall fun s hs ↦ ?_
    rw [Set.uIoc_of_le hab.le] at hs
    exact pow_nonneg (Real.cos_nonneg_of_mem_Icc ⟨by linarith [hs.1], hs.2⟩) n

/-- **Wallis two-step recursion on `[-π / 2, π / 2]`**:
`∫_{-π/2}^{π/2} cos^{n+2}(s) ds = ((n + 1) / (n + 2)) ∫_{-π/2}^{π/2} cos^n(s) ds`. -/
theorem integral_cos_pow_neg_pi_div_two_succ (n : ℕ) :
    ∫ s in (-Real.pi / 2)..(Real.pi / 2), Real.cos s ^ (n + 2) =
      ((n + 1 : ℝ) / (n + 2)) * ∫ s in (-Real.pi / 2)..(Real.pi / 2), Real.cos s ^ n := by
  rw [integral_cos_pow]
  have hcos_neg : Real.cos (-Real.pi / 2) = 0 := by
    rw [neg_div, Real.cos_neg, Real.cos_pi_div_two]
  simp [Real.cos_pi_div_two, hcos_neg]

end CosinePowerIntegrals

/-! ### Section 3: Orthogonal sphere slice integration (`WithLp 2 (E' × ℝ)` and `Fin (n + 2)`) -/

section OrthogonalSphereSlice

private lemma measurable_cos_pow (k : ℕ) : Measurable (fun s : ℝ ↦ Real.cos s ^ k) := by
  fun_prop

private lemma isFiniteMeasure_latitudeWithDensity (k : ℕ) :
    IsFiniteMeasure ((volume.restrict (Ioo (-Real.pi / 2) (Real.pi / 2))).withDensity
      (fun s ↦ ENNReal.ofReal (Real.cos s ^ k))) where
  measure_univ_lt_top := by
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
    refine (setLIntegral_mono (measurable_const (a := (1 : ℝ≥0∞))) fun s hs ↦ ?_).trans_lt ?_
    · rw [← ENNReal.ofReal_one]
      exact ENNReal.ofReal_le_ofReal (pow_le_one₀
        (Real.cos_nonneg_of_mem_Icc ⟨by linarith [hs.1], hs.2.le⟩) (Real.cos_le_one s))
    · simp [Real.volume_Ioo]

private lemma ae_latitudeWithDensity_mem_Ioo (k : ℕ) :
    ∀ᵐ s ∂((volume.restrict (Ioo (-Real.pi / 2) (Real.pi / 2))).withDensity
      (fun s ↦ ENNReal.ofReal (Real.cos s ^ k))), s ∈ Ioo (-Real.pi / 2) (Real.pi / 2) := by
  rw [ae_withDensity_iff (measurable_cos_pow _).ennreal_ofReal]
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs _
  exact hs

private lemma integral_latitudeWithDensity_eq_intervalIntegral {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F] (k : ℕ) (h : ℝ → F) :
    ∫ s, h s ∂((volume.restrict (Ioo (-Real.pi / 2) (Real.pi / 2))).withDensity
        (fun s ↦ ENNReal.ofReal (Real.cos s ^ k))) =
      ∫ s in (-Real.pi / 2)..(Real.pi / 2), Real.cos s ^ k • h s := by
  have hab : -Real.pi / 2 ≤ Real.pi / 2 := by linarith [Real.pi_pos]
  rw [integral_withDensity_eq_integral_toReal_smul (measurable_cos_pow k).ennreal_ofReal
    (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top),
    ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hab]
  refine intervalIntegral.integral_congr_ae ?_
  filter_upwards with s hs
  rw [Set.uIoc_of_le hab] at hs
  rw [ENNReal.toReal_ofReal (pow_nonneg (Real.cos_nonneg_of_mem_Icc ⟨by linarith [hs.1], hs.2⟩) _)]

private lemma integrable_latitudeWithDensity_iff_intervalIntegrable {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F] (k : ℕ) {h : ℝ → F} :
    Integrable h ((volume.restrict (Ioo (-Real.pi / 2) (Real.pi / 2))).withDensity
      (fun s ↦ ENNReal.ofReal (Real.cos s ^ k))) ↔
      IntervalIntegrable (fun s ↦ Real.cos s ^ k • h s) volume (-Real.pi / 2) (Real.pi / 2) := by
  have hab : -Real.pi / 2 ≤ Real.pi / 2 := by linarith [Real.pi_pos]
  rw [integrable_withDensity_iff_integrable_smul' (measurable_cos_pow k).ennreal_ofReal
    (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top),
    intervalIntegrable_iff_integrableOn_Ioc_of_le hab, IntegrableOn,
    Measure.restrict_congr_set Ioo_ae_eq_Ioc]
  refine integrable_congr ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
  rw [ENNReal.toReal_ofReal (pow_nonneg (Real.cos_nonneg_of_mem_Icc ⟨by linarith [hs.1], hs.2⟩) _)]

private lemma latitudeWithDensity_univ_ne_zero (k : ℕ) :
    ((volume.restrict (Ioo (-Real.pi / 2) (Real.pi / 2))).withDensity
      (fun s ↦ ENNReal.ofReal (Real.cos s ^ k))) univ ≠ 0 := by
  intro hzero
  have hint := integral_latitudeWithDensity_eq_intervalIntegral k (fun _ ↦ (1 : ℝ))
  have h0 : (∫ _, (1 : ℝ) ∂((volume.restrict (Ioo (-Real.pi / 2) (Real.pi / 2))).withDensity
      (fun s ↦ ENNReal.ofReal (Real.cos s ^ k)))) = 0 := by
    simp [integral_const, Measure.real, hzero]
  rw [h0] at hint
  have hpos := integral_cos_pow_neg_pi_div_two_pos k
  simp only [smul_eq_mul, mul_one] at hint
  linarith

private lemma image_polarCoord_symm_rightHalfPlane :
    polarCoord.symm '' (Ioi (0 : ℝ) ×ˢ Ioo (-Real.pi / 2) (Real.pi / 2)) =
      Ioi (0 : ℝ) ×ˢ (univ : Set ℝ) := by
  ext ⟨ρ, y⟩
  simp only [mem_image, mem_prod, mem_Ioi, mem_Ioo, mem_univ, and_true]
  constructor
  · rintro ⟨⟨r, s⟩, ⟨hr, _, hs₂⟩, hEq⟩
    have hρ : r * Real.cos s = ρ := congrArg Prod.fst hEq
    rw [← hρ]
    exact mul_pos hr (Real.cos_pos_of_mem_Ioo ⟨by linarith, hs₂⟩)
  · intro hρ
    let r := Real.sqrt (ρ ^ 2 + y ^ 2)
    let s := Real.arctan (y / ρ)
    have hr : 0 < r := Real.sqrt_pos.mpr (by positivity)
    have hsqrt : Real.sqrt (1 + (y / ρ) ^ 2) = r / ρ := by
      have hsq : 1 + (y / ρ) ^ 2 = (r / ρ) ^ 2 := by
        dsimp only [r]
        rw [div_pow, div_pow, Real.sq_sqrt (by positivity)]
        field_simp [hρ.ne']
      rw [hsq, Real.sqrt_sq (by positivity)]
    refine ⟨⟨r, s⟩, ⟨hr, by linarith [Real.neg_pi_div_two_lt_arctan (y / ρ)],
      Real.arctan_lt_pi_div_two _⟩, ?_⟩
    ext
    · change r * Real.cos s = ρ
      dsimp only [s]; rw [Real.cos_arctan, hsqrt]; field_simp [hρ.ne', hr.ne']
    · change r * Real.sin s = y
      dsimp only [s]; rw [Real.sin_arctan, hsqrt]; field_simp [hρ.ne', hr.ne']

private lemma setLIntegral_rightHalfPlane_polarCoord (h : ℝ × ℝ → ℝ≥0∞) :
    ∫⁻ z in Ioi (0 : ℝ) ×ˢ (univ : Set ℝ), h z =
      ∫⁻ p in Ioi (0 : ℝ) ×ˢ Ioo (-Real.pi / 2) (Real.pi / 2),
        ENNReal.ofReal p.1 * h (p.1 * Real.cos p.2, p.1 * Real.sin p.2) := by
  have hsub : Ioi (0 : ℝ) ×ˢ Ioo (-Real.pi / 2) (Real.pi / 2) ⊆ polarCoord.target := by
    rintro ⟨r, s⟩ ⟨hr, _, _⟩
    exact ⟨hr, by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
  have hmeas : MeasurableSet (Ioi (0 : ℝ) ×ˢ Ioo (-Real.pi / 2) (Real.pi / 2)) :=
    measurableSet_Ioi.prod measurableSet_Ioo
  rw [← image_polarCoord_symm_rightHalfPlane,
    lintegral_image_eq_lintegral_abs_det_fderiv_mul volume hmeas
      (fun p _ ↦ (hasFDerivAt_polarCoord_symm p).hasFDerivWithinAt)
      (polarCoord.symm.injOn.mono hsub)]
  refine setLIntegral_congr_fun hmeas fun p hp ↦ ?_
  rw [det_fderivPolarCoordSymm, abs_of_pos hp.1]
  rfl

private lemma radialGaussianMoment_pos_and_lt_top (d : ℕ) :
    0 < ∫⁻ r in Ioi (0 : ℝ), ENNReal.ofReal (r ^ d * Real.exp (-r ^ 2)) ∧
      (∫⁻ r in Ioi (0 : ℝ), ENNReal.ofReal (r ^ d * Real.exp (-r ^ 2))) < ⊤ := by
  have hint : IntegrableOn (fun r : ℝ ↦ r ^ d * Real.exp (-r ^ 2)) (Ioi 0) := by
    simpa only [Real.rpow_natCast, neg_one_mul] using
      integrableOn_rpow_mul_exp_neg_mul_sq (b := 1) one_pos (s := (d : ℝ))
        (by linarith [Nat.cast_nonneg (α := ℝ) d])
  have hfin : (∫⁻ r in Ioi (0 : ℝ), ENNReal.ofReal (r ^ d * Real.exp (-r ^ 2))) < ⊤ := by
    refine (setLIntegral_mono' measurableSet_Ioi fun r (hr : 0 < r) ↦ ?_).trans_lt
      hint.hasFiniteIntegral
    rw [← ofReal_norm, Real.norm_of_nonneg (mul_nonneg (pow_nonneg hr.le d) (Real.exp_pos _).le)]
  have hpos : 0 < ∫⁻ r in Ioi (0 : ℝ), ENNReal.ofReal (r ^ d * Real.exp (-r ^ 2)) := by
    have hsub : Ioo (1 : ℝ) 2 ⊆ Ioi (0 : ℝ) := fun r hr ↦ mem_Ioi.mpr (by linarith [hr.1])
    calc
      (0 : ℝ≥0∞) < ∫⁻ _ in Ioo (1 : ℝ) 2, ENNReal.ofReal (Real.exp (-4)) := by
        simp [Real.volume_Ioo, Real.exp_pos]
      _ ≤ ∫⁻ r in Ioo (1 : ℝ) 2, ENNReal.ofReal (r ^ d * Real.exp (-r ^ 2)) := by
        refine setLIntegral_mono' measurableSet_Ioo fun r hr ↦ ENNReal.ofReal_le_ofReal ?_
        have h1 : (1 : ℝ) ≤ r ^ d := one_le_pow₀ hr.1.le
        have h2 : Real.exp (-4) ≤ Real.exp (-r ^ 2) :=
          Real.exp_le_exp.mpr (by nlinarith [hr.1, hr.2])
        nlinarith [Real.exp_pos (-4)]
      _ ≤ ∫⁻ r in Ioi (0 : ℝ), ENNReal.ofReal (r ^ d * Real.exp (-r ^ 2)) :=
        lintegral_mono_set hsub
  exact ⟨hpos, hfin⟩

private lemma toLp_cos_smul_sin_eq_smul_sphereSliceProd {E' : Type*}
    [NormedAddCommGroup E'] [NormedSpace ℝ E'] (η : sphere (0 : E') 1) (r s : ℝ) :
    WithLp.toLp 2 ((r * Real.cos s) • (η : E'), r * Real.sin s) =
      r • (sphereSliceProd η s : WithLp 2 (E' × ℝ)) := by
  apply WithLp.ofLp_injective 2
  ext
  · change (r * Real.cos s) • (η : E') = r • (Real.cos s • (η : E'))
    rw [mul_smul]
  · rfl

/-- **General orthogonal codimension-1 pushforward measure identity**: on `WithLp 2 (E' × ℝ)` for
any nontrivial finite-dimensional real inner product space `E'`, `volume.toSphere` is the
pushforward along `sphereSliceProd` of `volume.toSphere` on `S(E')` times the latitude measure
`(cos s) ^ (finrank ℝ E' - 1) ds` on `(-π / 2, π / 2)`. -/
theorem toSphere_withLp_prod_eq_map (E' : Type*) [NormedAddCommGroup E'] [InnerProductSpace ℝ E']
    [FiniteDimensional ℝ E'] [Nontrivial E'] [MeasurableSpace E'] [BorelSpace E'] :
    (volume : Measure (WithLp 2 (E' × ℝ))).toSphere =
      ((volume : Measure E').toSphere.prod
        ((volume.restrict (Ioo (-Real.pi / 2) (Real.pi / 2))).withDensity
          (fun s ↦ ENNReal.ofReal (Real.cos s ^ (Module.finrank ℝ E' - 1))))).map
        (fun p ↦ sphereSliceProd p.1 p.2) := by
  have hd_pos : 0 < Module.finrank ℝ E' := Module.finrank_pos
  let d := Module.finrank ℝ E'
  have hfinrank_prod : Module.finrank ℝ (WithLp 2 (E' × ℝ)) = d + 1 := by
    rw [(WithLp.linearEquiv 2 ℝ (E' × ℝ)).finrank_eq, Module.finrank_prod, Module.finrank_self]
  let ν : Measure ℝ := (volume.restrict (Ioo (-Real.pi / 2) (Real.pi / 2))).withDensity
    (fun s ↦ ENNReal.ofReal (Real.cos s ^ (d - 1)))
  have : IsFiniteMeasure ν := isFiniteMeasure_latitudeWithDensity (d - 1)
  let e₀ : sphere (0 : WithLp 2 (E' × ℝ)) 1 := ⟨WithLp.toLp 2 (0, 1), by
    rw [mem_sphere_zero_iff_norm, ← pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero,
      WithLp.prod_norm_sq_eq_of_L2]
    simp⟩
  obtain ⟨hI_pos, hI_top⟩ := radialGaussianMoment_pos_and_lt_top d
  ext S hS
  rw [Measure.map_apply measurable_sphereSliceProd hS]
  let G : WithLp 2 (E' × ℝ) → ℝ≥0∞ := fun x ↦
    ENNReal.ofReal (Real.exp (-‖x‖ ^ 2)) *
      S.indicator (fun _ ↦ (1 : ℝ≥0∞)) (TauCeti.sphereDirection e₀ x)
  have hG_meas : Measurable G :=
    (Real.continuous_exp.comp (continuous_norm.pow 2).neg).measurable.ennreal_ofReal.mul
      ((measurable_const.indicator hS).comp (TauCeti.measurable_sphereDirection e₀))
  have hWay1 : ∫⁻ x, G x =
      (volume : Measure (WithLp 2 (E' × ℝ))).toSphere S *
        ∫⁻ r in Ioi (0 : ℝ), ENNReal.ofReal (r ^ d * Real.exp (-r ^ 2)) := by
    rw [TauCeti.lintegral_eq_lintegral_toSphere_lintegral_Ioi hG_meas,
      hfinrank_prod, Nat.add_sub_cancel]
    have hray (θ : sphere (0 : WithLp 2 (E' × ℝ)) 1) :
        ∫⁻ r in Ioi (0 : ℝ), ENNReal.ofReal (r ^ d) *
            G (r • (θ : WithLp 2 (E' × ℝ))) =
          S.indicator (fun _ ↦ (1 : ℝ≥0∞)) θ *
            ∫⁻ r in Ioi (0 : ℝ), ENNReal.ofReal (r ^ d * Real.exp (-r ^ 2)) := by
      rw [← lintegral_const_mul _ (by fun_prop)]
      refine setLIntegral_congr_fun measurableSet_Ioi fun r (hr : 0 < r) ↦ ?_
      dsimp only [G]
      rw [TauCeti.sphereDirection_smul_of_pos e₀ hr θ, norm_smul, norm_eq_of_mem_sphere θ,
        mul_one, Real.norm_of_nonneg hr.le, ← mul_assoc,
        ← ENNReal.ofReal_mul (pow_nonneg hr.le d),
        mul_comm (S.indicator (fun _ ↦ (1 : ℝ≥0∞)) θ)]
    simp_rw [hray]
    rw [lintegral_mul_const _ (measurable_const.indicator hS)]
    change (∫⁻ a, S.indicator 1 a ∂volume.toSphere) * _ = _
    rw [MeasureTheory.lintegral_indicator_one hS]
  have hWay2 : ∫⁻ x, G x =
      (((volume : Measure E').toSphere.prod ν) ((fun p ↦ sphereSliceProd p.1 p.2) ⁻¹' S)) *
        ∫⁻ r in Ioi (0 : ℝ), ENNReal.ofReal (r ^ d * Real.exp (-r ^ 2)) := by
    rw [← (WithLp.volume_preserving_toLp E' ℝ).lintegral_comp_emb
      (MeasurableEquiv.toLp 2 (E' × ℝ)).measurableEmbedding,
      Measure.volume_eq_prod,
      lintegral_prod_symm (fun p : E' × ℝ ↦ G (WithLp.toLp 2 p))
        (hG_meas.comp (MeasurableEquiv.toLp 2 (E' × ℝ)).measurable).aemeasurable]
    have hinner_E' (y : ℝ) :
        ∫⁻ u : E', G (WithLp.toLp 2 (u, y)) =
          ∫⁻ η : sphere (0 : E') 1,
            (∫⁻ ρ : ℝ in Ioi (0 : ℝ), ENNReal.ofReal (ρ ^ (d - 1)) *
              G (WithLp.toLp 2 (ρ • (η : E'), y)))
            ∂(volume : Measure E').toSphere := by
      have hm : Measurable (fun u : E' ↦ G (WithLp.toLp 2 (u, y))) :=
        hG_meas.comp ((MeasurableEquiv.toLp 2 (E' × ℝ)).measurable.comp
          (measurable_id.prodMk measurable_const))
      simpa only [d] using TauCeti.lintegral_eq_lintegral_toSphere_lintegral_Ioi hm
    simp_rw [hinner_E']
    rw [lintegral_lintegral_swap]
    · have hη_eval (η : sphere (0 : E') 1) :
          (∫⁻ y : ℝ, ∫⁻ ρ : ℝ in Ioi (0 : ℝ), ENNReal.ofReal (ρ ^ (d - 1)) *
              G (WithLp.toLp 2 (ρ • (η : E'), y))) =
            (∫⁻ s : ℝ, S.indicator (fun _ ↦ (1 : ℝ≥0∞)) (sphereSliceProd η s) ∂ν) *
              ∫⁻ r in Ioi (0 : ℝ), ENNReal.ofReal (r ^ d * Real.exp (-r ^ 2)) := by
        let H : ℝ × ℝ → ℝ≥0∞ := fun z ↦
          ENNReal.ofReal (z.1 ^ (d - 1)) * G (WithLp.toLp 2 (z.1 • (η : E'), z.2))
        have hH_meas : Measurable H := by
          refine ((measurable_fst.pow_const _).ennreal_ofReal).mul
            (hG_meas.comp ((MeasurableEquiv.toLp 2 (E' × ℝ)).measurable.comp ?_))
          exact (measurable_fst.smul measurable_const).prodMk measurable_snd
        calc
          (∫⁻ y : ℝ, ∫⁻ ρ : ℝ in Ioi (0 : ℝ), ENNReal.ofReal (ρ ^ (d - 1)) *
              G (WithLp.toLp 2 (ρ • (η : E'), y)))
            = ∫⁻ z in Ioi (0 : ℝ) ×ˢ (univ : Set ℝ), H z := by
              rw [Measure.volume_eq_prod, ← Measure.prod_restrict, Measure.restrict_univ,
                lintegral_prod_symm H hH_meas.aemeasurable]
          _ = ∫⁻ p in Ioi (0 : ℝ) ×ˢ Ioo (-Real.pi / 2) (Real.pi / 2),
                ENNReal.ofReal p.1 * H (p.1 * Real.cos p.2, p.1 * Real.sin p.2) :=
              setLIntegral_rightHalfPlane_polarCoord H
          _ = ∫⁻ p in Ioi (0 : ℝ) ×ˢ Ioo (-Real.pi / 2) (Real.pi / 2),
                ENNReal.ofReal (p.1 ^ d * Real.exp (-p.1 ^ 2)) *
                  (ENNReal.ofReal (Real.cos p.2 ^ (d - 1)) *
                    S.indicator (fun _ ↦ (1 : ℝ≥0∞)) (sphereSliceProd η p.2)) := by
              refine setLIntegral_congr_fun (measurableSet_Ioi.prod measurableSet_Ioo)
                fun ⟨r, s⟩ ⟨hr, _, _⟩ ↦ ?_
              have hr_pos : 0 < r := hr
              dsimp only [H, G]
              rw [toLp_cos_smul_sin_eq_smul_sphereSliceProd,
                TauCeti.sphereDirection_smul_of_pos e₀ hr_pos (sphereSliceProd η s),
                norm_smul, norm_eq_of_mem_sphere (sphereSliceProd η s), mul_one,
                Real.norm_of_nonneg hr_pos.le]
              have hpow : r * (r * Real.cos s) ^ (d - 1) = r ^ d * Real.cos s ^ (d - 1) := by
                rw [mul_pow, ← mul_assoc, ← pow_succ', Nat.sub_add_cancel hd_pos]
              have hmul :
                  ENNReal.ofReal r * ENNReal.ofReal ((r * Real.cos s) ^ (d - 1)) *
                    ENNReal.ofReal (Real.exp (-r ^ 2)) =
                  ENNReal.ofReal (r ^ d * Real.exp (-r ^ 2)) *
                    ENNReal.ofReal (Real.cos s ^ (d - 1)) := by
                have hcos_nn : 0 ≤ Real.cos s :=
                  Real.cos_nonneg_of_mem_Icc ⟨by linarith, by linarith⟩
                rw [← ENNReal.ofReal_mul hr_pos.le,
                  ← ENNReal.ofReal_mul (mul_nonneg hr_pos.le (pow_nonneg (mul_nonneg hr_pos.le
                    hcos_nn) _))]
                have : r * (r * Real.cos s) ^ (d - 1) * Real.exp (-r ^ 2) =
                    (r ^ d * Real.exp (-r ^ 2)) * Real.cos s ^ (d - 1) := by
                  rw [hpow]; ring
                rw [this, ENNReal.ofReal_mul (mul_nonneg (pow_nonneg hr_pos.le d)
                  (Real.exp_pos _).le)]
              rw [← mul_assoc, ← mul_assoc (ENNReal.ofReal r * _), hmul, mul_assoc]
          _ = (∫⁻ s : ℝ, S.indicator (fun _ ↦ (1 : ℝ≥0∞)) (sphereSliceProd η s) ∂ν) *
                ∫⁻ r in Ioi (0 : ℝ), ENNReal.ofReal (r ^ d * Real.exp (-r ^ 2)) := by
              have hr_meas : AEMeasurable
                  (fun r : ℝ ↦ ENNReal.ofReal (r ^ d * Real.exp (-r ^ 2)))
                  (volume.restrict (Ioi (0 : ℝ))) := (by fun_prop : Measurable _).aemeasurable
              have hs_meas : AEMeasurable (fun s : ℝ ↦
                  ENNReal.ofReal (Real.cos s ^ (d - 1)) *
                    S.indicator (fun _ ↦ (1 : ℝ≥0∞)) (sphereSliceProd η s))
                  (volume.restrict (Ioo (-Real.pi / 2) (Real.pi / 2))) :=
                (((measurable_cos_pow _).ennreal_ofReal).mul
                  ((measurable_const.indicator hS).comp
                    (measurable_sphereSliceProd.comp
                      (measurable_const.prodMk measurable_id)))).aemeasurable
              rw [Measure.volume_eq_prod, ← Measure.prod_restrict,
                lintegral_prod_mul hr_meas hs_meas, mul_comm]
              congr 1
              dsimp only [ν]
              symm
              exact lintegral_withDensity_eq_lintegral_mul _ (measurable_cos_pow _).ennreal_ofReal
                ((measurable_const.indicator hS).comp
                  (measurable_sphereSliceProd.comp (measurable_const.prodMk measurable_id)))
      simp_rw [hη_eval]
      rw [lintegral_mul_const _ (by
        have hm : Measurable (fun p : sphere (0 : E') 1 × ℝ ↦
            S.indicator (fun _ ↦ (1 : ℝ≥0∞)) (sphereSliceProd p.1 p.2)) :=
          (measurable_const.indicator hS).comp measurable_sphereSliceProd
        exact hm.lintegral_prod_right')]
      congr 1
      rw [← lintegral_prod (fun p ↦ S.indicator (fun _ ↦ (1 : ℝ≥0∞)) (sphereSliceProd p.1 p.2))
        ((measurable_const.indicator hS).comp measurable_sphereSliceProd).aemeasurable]
      have hpre_ind : (fun p : sphere (0 : E') 1 × ℝ ↦
          S.indicator (fun _ ↦ (1 : ℝ≥0∞)) (sphereSliceProd p.1 p.2)) =
          ((fun p : sphere (0 : E') 1 × ℝ ↦ sphereSliceProd p.1 p.2) ⁻¹' S).indicator 1 := by
        ext p
        by_cases hp : sphereSliceProd p.1 p.2 ∈ S <;> simp [hp]
      rw [hpre_ind, MeasureTheory.lintegral_indicator_one (measurable_sphereSliceProd hS)]
    · have hm : Measurable (fun p : (ℝ × sphere (0 : E') 1) × ℝ ↦
          (Ioi (0 : ℝ)).indicator (fun ρ ↦
            ENNReal.ofReal (ρ ^ (d - 1)) *
              G (WithLp.toLp 2 (ρ • (p.1.2 : E'), p.1.1))) p.2) := by
        refine Measurable.indicator ?_ (measurableSet_Ioi.preimage measurable_snd)
        refine ((measurable_snd.pow_const _).ennreal_ofReal).mul
          (hG_meas.comp ((MeasurableEquiv.toLp 2 (E' × ℝ)).measurable.comp ?_))
        exact (measurable_snd.smul
          (measurable_subtypeVal.comp (measurable_snd.comp measurable_fst))).prodMk
          (measurable_fst.comp measurable_fst)
      have hcur : Measurable (fun p : ℝ × sphere (0 : E') 1 ↦
          ∫⁻ ρ : ℝ in Ioi (0 : ℝ), ENNReal.ofReal (ρ ^ (d - 1)) *
            G (WithLp.toLp 2 (ρ • (p.2 : E'), p.1))) := by
        simpa only [lintegral_indicator measurableSet_Ioi] using hm.lintegral_prod_right'
      exact hcur.aemeasurable
  exact (ENNReal.mul_left_inj hI_pos.ne' hI_top.ne).mp (hWay1.symm.trans hWay2)

/-- **General orthogonal sphere slice integration for `ℝ≥0∞`-valued functions**:
for any nontrivial finite-dimensional real inner product space `E'` and Borel measurable
`g : S(WithLp 2 (E' × ℝ)) → ℝ≥0∞`, `∫⁻ ω, g ω ∂volume.toSphere` equals the latitude integral over
`s ∈ (-π / 2, π / 2)` weighted by `(cos s) ^ (finrank ℝ E' - 1)` of `∫⁻ η, g (cos s • η, sin s)`.
-/
theorem lintegral_toSphere_withLp_prod {E' : Type*} [NormedAddCommGroup E']
    [InnerProductSpace ℝ E'] [FiniteDimensional ℝ E'] [Nontrivial E']
    [MeasurableSpace E'] [BorelSpace E']
    {g : sphere (0 : WithLp 2 (E' × ℝ)) 1 → ℝ≥0∞} (hg : Measurable g) :
    ∫⁻ ω, g ω ∂(volume : Measure (WithLp 2 (E' × ℝ))).toSphere =
      ∫⁻ s in Ioo (-Real.pi / 2) (Real.pi / 2),
        ENNReal.ofReal (Real.cos s ^ (Module.finrank ℝ E' - 1)) *
          ∫⁻ η, g (sphereSliceProd η s) ∂(volume : Measure E').toSphere := by
  have := isFiniteMeasure_latitudeWithDensity (Module.finrank ℝ E' - 1)
  rw [toSphere_withLp_prod_eq_map E',
    lintegral_map hg measurable_sphereSliceProd,
    lintegral_prod_symm (fun p ↦ g (sphereSliceProd p.1 p.2))
      (hg.comp measurable_sphereSliceProd).aemeasurable,
    lintegral_withDensity_eq_lintegral_mul _ (measurable_cos_pow _).ennreal_ofReal]
  · rfl
  · exact (hg.comp measurable_sphereSliceProd).lintegral_prod_left'

/-- Characterization of `volume.toSphere` integrability on `S(WithLp 2 (E' × ℝ))` via the
product of `volume.toSphere` on `S(E')` and the weighted latitude measure on `(-π / 2, π / 2)`. -/
theorem integrable_toSphere_withLp_prod_iff {E' : Type*} [NormedAddCommGroup E']
    [InnerProductSpace ℝ E'] [FiniteDimensional ℝ E'] [Nontrivial E']
    [MeasurableSpace E'] [BorelSpace E']
    {F : Type*} [NormedAddCommGroup F]
    {g : sphere (0 : WithLp 2 (E' × ℝ)) 1 → F}
    (hg_meas : AEStronglyMeasurable g (volume : Measure (WithLp 2 (E' × ℝ))).toSphere) :
    Integrable g (volume : Measure (WithLp 2 (E' × ℝ))).toSphere ↔
      Integrable (fun p : sphere (0 : E') 1 × ℝ ↦ g (sphereSliceProd p.1 p.2))
        ((volume : Measure E').toSphere.prod
          ((volume.restrict (Ioo (-Real.pi / 2) (Real.pi / 2))).withDensity
            (fun s ↦ ENNReal.ofReal (Real.cos s ^ (Module.finrank ℝ E' - 1))))) := by
  rw [toSphere_withLp_prod_eq_map E'] at hg_meas ⊢
  exact integrable_map_measure hg_meas measurable_sphereSliceProd.aemeasurable

/-- If `g : S(WithLp 2 (E' × ℝ)) → F` is `volume.toSphere`-integrable, then the weighted slice
integral `s ↦ (cos s) ^ (finrank ℝ E' - 1) • ∫ η, g (sphereSliceProd η s)` is interval
integrable on `[-π / 2, π / 2]`. -/
theorem intervalIntegrable_cos_pow_smul_integral_sphereSliceProd {E' : Type*}
    [NormedAddCommGroup E'] [InnerProductSpace ℝ E'] [FiniteDimensional ℝ E'] [Nontrivial E']
    [MeasurableSpace E'] [BorelSpace E']
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {g : sphere (0 : WithLp 2 (E' × ℝ)) 1 → F}
    (hg : Integrable g (volume : Measure (WithLp 2 (E' × ℝ))).toSphere) :
    IntervalIntegrable
      (fun s ↦ Real.cos s ^ (Module.finrank ℝ E' - 1) •
        ∫ η : sphere (0 : E') 1, g (sphereSliceProd η s) ∂(volume : Measure E').toSphere)
      volume (-Real.pi / 2) (Real.pi / 2) := by
  have := isFiniteMeasure_latitudeWithDensity (Module.finrank ℝ E' - 1)
  have hint := (integrable_toSphere_withLp_prod_iff hg.1).mp hg
  exact (integrable_latitudeWithDensity_iff_intervalIntegrable _).mp hint.integral_prod_right

/-- **General orthogonal codimension-1 unit sphere slice integration formula**:
for any nontrivial finite-dimensional real inner product space `E'` and any
`volume.toSphere`-integrable function `g : S(WithLp 2 (E' × ℝ)) → F`,
`∫_{S(E' ×₂ ℝ)} g dσ = ∫_{-π/2}^{π/2} (cos s)^{dim E' - 1} •`
`(∫_{S(E')} g(cos s • η, sin s) dσ') ds`. -/
theorem integral_toSphere_withLp_prod {E' : Type*} [NormedAddCommGroup E']
    [InnerProductSpace ℝ E'] [FiniteDimensional ℝ E'] [Nontrivial E']
    [MeasurableSpace E'] [BorelSpace E']
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {g : sphere (0 : WithLp 2 (E' × ℝ)) 1 → F}
    (hg : Integrable g (volume : Measure (WithLp 2 (E' × ℝ))).toSphere) :
    ∫ ω : sphere (0 : WithLp 2 (E' × ℝ)) 1, g ω
        ∂(volume : Measure (WithLp 2 (E' × ℝ))).toSphere =
      ∫ s in (-Real.pi / 2)..(Real.pi / 2), Real.cos s ^ (Module.finrank ℝ E' - 1) •
        ∫ η : sphere (0 : E') 1, g (sphereSliceProd η s) ∂(volume : Measure E').toSphere := by
  have := isFiniteMeasure_latitudeWithDensity (Module.finrank ℝ E' - 1)
  have hint := (integrable_toSphere_withLp_prod_iff hg.1).mp hg
  have hg' := hg
  rw [toSphere_withLp_prod_eq_map E'] at hg' ⊢
  rw [integral_map measurable_sphereSliceProd.aemeasurable hg'.1,
    integral_prod_symm (fun p ↦ g (sphereSliceProd p.1 p.2)) hint,
    integral_latitudeWithDensity_eq_intervalIntegral]

/-- General orthogonal codimension-1 unit sphere slice formula for continuous functions. -/
theorem integral_toSphere_withLp_prod_of_continuous {E' : Type*} [NormedAddCommGroup E']
    [InnerProductSpace ℝ E'] [FiniteDimensional ℝ E'] [Nontrivial E']
    [MeasurableSpace E'] [BorelSpace E']
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {g : sphere (0 : WithLp 2 (E' × ℝ)) 1 → F} (hg : Continuous g) :
    ∫ ω : sphere (0 : WithLp 2 (E' × ℝ)) 1, g ω
        ∂(volume : Measure (WithLp 2 (E' × ℝ))).toSphere =
      ∫ s in (-Real.pi / 2)..(Real.pi / 2), Real.cos s ^ (Module.finrank ℝ E' - 1) •
        ∫ η : sphere (0 : E') 1, g (sphereSliceProd η s) ∂(volume : Measure E').toSphere :=
  integral_toSphere_withLp_prod hg.integrable_toSphere

/-- Pushforward measure identity on `S^{n+1} ⊂ ℝ^{n+2}` for all `n : ℕ` (including `n = 0`). -/
theorem toSphere_fin_succ_eq_map_sphereSlice (n : ℕ) :
    (volume : Measure (EuclideanSpace ℝ (Fin (n + 2)))).toSphere =
      ((volume : Measure (EuclideanSpace ℝ (Fin (n + 1)))).toSphere.prod
        ((volume.restrict (Ioo (-Real.pi / 2) (Real.pi / 2))).withDensity
          (fun s ↦ ENNReal.ofReal (Real.cos s ^ n)))).map
        (fun p ↦ sphereSlice p.1 p.2) := by
  have : Nontrivial (EuclideanSpace ℝ (Fin (n + 1))) :=
    Module.nontrivial_of_finrank_pos (R := ℝ) (by simp)
  have hmap_equiv :
      ((volume : Measure (WithLp 2 (EuclideanSpace ℝ (Fin (n + 1)) × ℝ))).toSphere).map
          (Subtype.map (euclideanSpaceSuccEquiv (n + 1)).symm (fun _ hx ↦ by simpa using hx)) =
        (volume : Measure (EuclideanSpace ℝ (Fin (n + 2)))).toSphere := by
    rw [LinearIsometryEquiv.map_toSphere,
      (measurePreserving_euclideanSpaceSuccEquiv_symm (n + 1)).map_eq]
  rw [← hmap_equiv, toSphere_withLp_prod_eq_map (EuclideanSpace ℝ (Fin (n + 1))),
    Measure.map_map ((euclideanSpaceSuccEquiv (n + 1)).symm.continuous.measurable.subtype_map _)
      measurable_sphereSliceProd]
  simp only [finrank_euclideanSpace_fin, Nat.add_sub_cancel]
  rfl

/-- Euclidean slice integration for `ℝ≥0∞`-valued functions on `S^{n+1}` (`n : ℕ`). -/
theorem lintegral_toSphere_fin_succ (n : ℕ)
    {g : sphere (0 : EuclideanSpace ℝ (Fin (n + 2))) 1 → ℝ≥0∞} (hg : Measurable g) :
    ∫⁻ ω, g ω ∂(volume : Measure (EuclideanSpace ℝ (Fin (n + 2)))).toSphere =
      ∫⁻ s in Ioo (-Real.pi / 2) (Real.pi / 2),
        ENNReal.ofReal (Real.cos s ^ n) *
          ∫⁻ η, g (sphereSlice η s)
            ∂(volume : Measure (EuclideanSpace ℝ (Fin (n + 1)))).toSphere := by
  have := isFiniteMeasure_latitudeWithDensity n
  rw [toSphere_fin_succ_eq_map_sphereSlice n,
    lintegral_map hg measurable_sphereSlice,
    lintegral_prod_symm (fun p ↦ g (sphereSlice p.1 p.2))
      (hg.comp measurable_sphereSlice).aemeasurable,
    lintegral_withDensity_eq_lintegral_mul _ (measurable_cos_pow n).ennreal_ofReal]
  · rfl
  · exact (hg.comp measurable_sphereSlice).lintegral_prod_left'

/-- Characterization of `volume.toSphere` integrability on `S^{n+1} ⊂ ℝ^{n+2}` (`n : ℕ`). -/
theorem integrable_toSphere_fin_succ_iff (n : ℕ)
    {F : Type*} [NormedAddCommGroup F]
    {g : sphere (0 : EuclideanSpace ℝ (Fin (n + 2))) 1 → F}
    (hg_meas : AEStronglyMeasurable g
      (volume : Measure (EuclideanSpace ℝ (Fin (n + 2)))).toSphere) :
    Integrable g (volume : Measure (EuclideanSpace ℝ (Fin (n + 2)))).toSphere ↔
      Integrable (fun p : sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 × ℝ ↦
          g (sphereSlice p.1 p.2))
        ((volume : Measure (EuclideanSpace ℝ (Fin (n + 1)))).toSphere.prod
          ((volume.restrict (Ioo (-Real.pi / 2) (Real.pi / 2))).withDensity
            (fun s ↦ ENNReal.ofReal (Real.cos s ^ n)))) := by
  rw [toSphere_fin_succ_eq_map_sphereSlice n] at hg_meas ⊢
  exact integrable_map_measure hg_meas measurable_sphereSlice.aemeasurable

/-- **Euclidean sphere slice integration formula**: for every `n : ℕ` (uniformly including
`n = 0`) and every `volume.toSphere`-integrable `g : S^{n+1} → F`,
`∫_{S^{n+1}} g dσ = ∫_{-π/2}^{π/2} (cos s)^n • (∫_{S^n} g(sphereSlice η s) dσ) ds`. -/
theorem integral_toSphere_fin_succ (n : ℕ)
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {g : sphere (0 : EuclideanSpace ℝ (Fin (n + 2))) 1 → F}
    (hg : Integrable g (volume : Measure (EuclideanSpace ℝ (Fin (n + 2)))).toSphere) :
    ∫ ω : sphere (0 : EuclideanSpace ℝ (Fin (n + 2))) 1, g ω
        ∂(volume : Measure (EuclideanSpace ℝ (Fin (n + 2)))).toSphere =
      ∫ s in (-Real.pi / 2)..(Real.pi / 2), Real.cos s ^ n •
        ∫ η : sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1, g (sphereSlice η s)
          ∂(volume : Measure (EuclideanSpace ℝ (Fin (n + 1)))).toSphere := by
  have := isFiniteMeasure_latitudeWithDensity n
  have hint := (integrable_toSphere_fin_succ_iff n hg.1).mp hg
  have hg' := hg
  rw [toSphere_fin_succ_eq_map_sphereSlice n] at hg' ⊢
  rw [integral_map measurable_sphereSlice.aemeasurable hg'.1,
    integral_prod_symm (fun p ↦ g (sphereSlice p.1 p.2)) hint,
    integral_latitudeWithDensity_eq_intervalIntegral]

/-- Euclidean sphere slice integration formula for continuous functions `g : S^{n+1} → F`. -/
theorem integral_toSphere_fin_succ_of_continuous (n : ℕ)
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {g : sphere (0 : EuclideanSpace ℝ (Fin (n + 2))) 1 → F} (hg : Continuous g) :
    ∫ ω : sphere (0 : EuclideanSpace ℝ (Fin (n + 2))) 1, g ω
        ∂(volume : Measure (EuclideanSpace ℝ (Fin (n + 2)))).toSphere =
      ∫ s in (-Real.pi / 2)..(Real.pi / 2), Real.cos s ^ n •
        ∫ η : sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1, g (sphereSlice η s)
          ∂(volume : Measure (EuclideanSpace ℝ (Fin (n + 1)))).toSphere :=
  integral_toSphere_fin_succ n hg.integrable_toSphere

/-- Real-valued Euclidean sphere slice integration formula written with `*`. -/
theorem integral_toSphere_fin_succ_real (n : ℕ)
    {g : sphere (0 : EuclideanSpace ℝ (Fin (n + 2))) 1 → ℝ}
    (hg : Integrable g (volume : Measure (EuclideanSpace ℝ (Fin (n + 2)))).toSphere) :
    ∫ ω : sphere (0 : EuclideanSpace ℝ (Fin (n + 2))) 1, g ω
        ∂(volume : Measure (EuclideanSpace ℝ (Fin (n + 2)))).toSphere =
      ∫ s in (-Real.pi / 2)..(Real.pi / 2), Real.cos s ^ n *
        ∫ η : sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1, g (sphereSlice η s)
          ∂(volume : Measure (EuclideanSpace ℝ (Fin (n + 1)))).toSphere := by
  simpa only [smul_eq_mul] using integral_toSphere_fin_succ n hg

end OrthogonalSphereSlice

/-! ### Section 4: Separated-product and axis-invariant dimensional reductions -/

section AxisInvariantReduction

/-- Automatic `volume.toSphere` integrability on `S^{n+1}` for an a.e. strongly measurable
function factoring as `g (sphereSlice η s) = f η * φ s` on `(-π / 2, π / 2)`. -/
theorem integrable_toSphere_fin_succ_of_sphereSlice_eq (n : ℕ)
    {g : sphere (0 : EuclideanSpace ℝ (Fin (n + 2))) 1 → ℝ}
    {f : sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 → ℝ} {φ : ℝ → ℝ}
    (hg_meas : AEStronglyMeasurable g
      (volume : Measure (EuclideanSpace ℝ (Fin (n + 2)))).toSphere)
    (hf : Integrable f (volume : Measure (EuclideanSpace ℝ (Fin (n + 1)))).toSphere)
    (hφ : IntervalIntegrable (fun s ↦ Real.cos s ^ n * φ s) volume (-Real.pi / 2) (Real.pi / 2))
    (h_eq : ∀ (η : sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1),
      ∀ s ∈ Ioo (-Real.pi / 2) (Real.pi / 2), g (sphereSlice η s) = f η * φ s) :
    Integrable g (volume : Measure (EuclideanSpace ℝ (Fin (n + 2)))).toSphere := by
  have := isFiniteMeasure_latitudeWithDensity n
  rw [integrable_toSphere_fin_succ_iff n hg_meas]
  have hφ_lat : Integrable φ ((volume.restrict (Ioo (-Real.pi / 2) (Real.pi / 2))).withDensity
      (fun s ↦ ENNReal.ofReal (Real.cos s ^ n))) :=
    (integrable_latitudeWithDensity_iff_intervalIntegrable n).mpr (by simpa using hφ)
  refine (hf.mul_prod hφ_lat).congr ?_
  filter_upwards [Measure.quasiMeasurePreserving_snd.ae (ae_latitudeWithDensity_mem_Ioo n)]
    with ⟨η, s⟩ hs
  exact (h_eq η s hs).symm

/-- **Separated-product spherical slice formula**: if `g : S^{n+1} → ℝ` factors on open latitudes
`s ∈ (-π / 2, π / 2)` as `g (sphereSlice η s) = f η * φ s`, then its integral factors as
`(∫_{-π/2}^{π/2} (cos s)^n * φ s ds) * ∫_{S^n} f dσ`. -/
theorem integral_toSphere_fin_succ_comp (n : ℕ)
    {g : sphere (0 : EuclideanSpace ℝ (Fin (n + 2))) 1 → ℝ}
    {f : sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 → ℝ} {φ : ℝ → ℝ}
    (hg_meas : AEStronglyMeasurable g
      (volume : Measure (EuclideanSpace ℝ (Fin (n + 2)))).toSphere)
    (hf : Integrable f (volume : Measure (EuclideanSpace ℝ (Fin (n + 1)))).toSphere)
    (hφ : IntervalIntegrable (fun s ↦ Real.cos s ^ n * φ s) volume (-Real.pi / 2) (Real.pi / 2))
    (h_eq : ∀ (η : sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1),
      ∀ s ∈ Ioo (-Real.pi / 2) (Real.pi / 2), g (sphereSlice η s) = f η * φ s) :
    ∫ ω : sphere (0 : EuclideanSpace ℝ (Fin (n + 2))) 1, g ω
        ∂(volume : Measure (EuclideanSpace ℝ (Fin (n + 2)))).toSphere =
      (∫ s in (-Real.pi / 2)..(Real.pi / 2), Real.cos s ^ n * φ s) *
        ∫ η : sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1, f η
          ∂(volume : Measure (EuclideanSpace ℝ (Fin (n + 1)))).toSphere := by
  have hg := integrable_toSphere_fin_succ_of_sphereSlice_eq n hg_meas hf hφ h_eq
  rw [integral_toSphere_fin_succ_real n hg]
  have hab : -Real.pi / 2 ≤ Real.pi / 2 := by linarith [Real.pi_pos]
  have hae : ∀ᵐ s ∂volume, s ∈ Set.uIoc (-Real.pi / 2) (Real.pi / 2) →
      Real.cos s ^ n *
        (∫ η : sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1, g (sphereSlice η s)
          ∂(volume : Measure (EuclideanSpace ℝ (Fin (n + 1)))).toSphere) =
        (Real.cos s ^ n * φ s) *
          ∫ η : sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1, f η
            ∂(volume : Measure (EuclideanSpace ℝ (Fin (n + 1)))).toSphere := by
    filter_upwards [(volume : Measure ℝ).ae_ne (Real.pi / 2)] with s hne hs
    rw [Set.uIoc_of_le hab] at hs
    have hs_ioo : s ∈ Ioo (-Real.pi / 2) (Real.pi / 2) := ⟨hs.1, lt_of_le_of_ne hs.2 hne⟩
    simp_rw [h_eq _ s hs_ioo, integral_mul_const]
    ring
  rw [intervalIntegral.integral_congr_ae hae, intervalIntegral.integral_mul_const]

/-- Integrability on `S^{n+1}` for `g` factoring as `g (sphereSlice η s) = f η * cos s ^ k`. -/
theorem integrable_toSphere_fin_succ_of_mul_cos_pow (n k : ℕ)
    {g : sphere (0 : EuclideanSpace ℝ (Fin (n + 2))) 1 → ℝ}
    {f : sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 → ℝ}
    (hg_meas : AEStronglyMeasurable g
      (volume : Measure (EuclideanSpace ℝ (Fin (n + 2)))).toSphere)
    (hf : Integrable f (volume : Measure (EuclideanSpace ℝ (Fin (n + 1)))).toSphere)
    (h_eq : ∀ (η : sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1),
      ∀ s ∈ Ioo (-Real.pi / 2) (Real.pi / 2), g (sphereSlice η s) = f η * Real.cos s ^ k) :
    Integrable g (volume : Measure (EuclideanSpace ℝ (Fin (n + 2)))).toSphere :=
  integrable_toSphere_fin_succ_of_sphereSlice_eq n hg_meas hf
    ((by fun_prop : Continuous fun s : ℝ ↦ Real.cos s ^ n * Real.cos s ^ k).intervalIntegrable _ _)
    h_eq

/-- **Cosine-power dimensional reduction on `S^{n+1}`**: if `g (sphereSlice η s) = f η * cos s ^ k`
on `s ∈ (-π / 2, π / 2)`, then
`∫_{S^{n+1}} g dσ = (∫_{-π/2}^{π/2} cos^{n + k}(s) ds) * ∫_{S^n} f dσ`. -/
theorem integral_toSphere_fin_succ_mul_cos_pow (n k : ℕ)
    {g : sphere (0 : EuclideanSpace ℝ (Fin (n + 2))) 1 → ℝ}
    {f : sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 → ℝ}
    (hg_meas : AEStronglyMeasurable g
      (volume : Measure (EuclideanSpace ℝ (Fin (n + 2)))).toSphere)
    (hf : Integrable f (volume : Measure (EuclideanSpace ℝ (Fin (n + 1)))).toSphere)
    (h_eq : ∀ (η : sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1),
      ∀ s ∈ Ioo (-Real.pi / 2) (Real.pi / 2), g (sphereSlice η s) = f η * Real.cos s ^ k) :
    ∫ ω : sphere (0 : EuclideanSpace ℝ (Fin (n + 2))) 1, g ω
        ∂(volume : Measure (EuclideanSpace ℝ (Fin (n + 2)))).toSphere =
      (∫ s in (-Real.pi / 2)..(Real.pi / 2), Real.cos s ^ (n + k)) *
        ∫ η : sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1, f η
          ∂(volume : Measure (EuclideanSpace ℝ (Fin (n + 1)))).toSphere := by
  rw [integral_toSphere_fin_succ_comp n hg_meas hf
    ((by fun_prop : Continuous fun s : ℝ ↦ Real.cos s ^ n * Real.cos s ^ k).intervalIntegrable _ _)
    h_eq]
  simp_rw [← pow_add]

/-- Surface-area recursion across dimensions:
`|S^{n+1}| = (∫_{-π/2}^{π/2} cos^n(s) ds) * |S^n|` for all `n : ℕ`. -/
theorem toSphere_real_univ_fin_succ (n : ℕ) :
    (volume : Measure (EuclideanSpace ℝ (Fin (n + 2)))).toSphere.real univ =
      (∫ s in (-Real.pi / 2)..(Real.pi / 2), Real.cos s ^ n) *
        (volume : Measure (EuclideanSpace ℝ (Fin (n + 1)))).toSphere.real univ := by
  have h := integral_toSphere_fin_succ_mul_cos_pow n 0
    (g := fun _ ↦ (1 : ℝ)) (f := fun _ ↦ (1 : ℝ))
    aestronglyMeasurable_const (integrable_const 1) (fun _ _ _ ↦ by simp)
  simpa only [integral_const, smul_eq_mul, mul_one, add_zero] using h

private lemma toSphere_fin_succ_dropLast_eq_zero (n : ℕ) :
    (volume : Measure (EuclideanSpace ℝ (Fin (n + 2)))).toSphere
      {ω : sphere (0 : EuclideanSpace ℝ (Fin (n + 2))) 1 |
        euclideanDropLast (n + 1) (ω : EuclideanSpace ℝ (Fin (n + 2))) = 0} = 0 := by
  have := isFiniteMeasure_latitudeWithDensity n
  have hmeas_zero : MeasurableSet
      {ω : sphere (0 : EuclideanSpace ℝ (Fin (n + 2))) 1 |
        euclideanDropLast (n + 1) (ω : EuclideanSpace ℝ (Fin (n + 2))) = 0} :=
    (isClosed_eq ((continuous_euclideanDropLast (n + 1)).comp continuous_subtypeVal)
      continuous_const).measurableSet
  rw [toSphere_fin_succ_eq_map_sphereSlice n, Measure.map_apply measurable_sphereSlice hmeas_zero]
  refine measure_mono_null (fun p hp ↦ ?_)
    (Measure.quasiMeasurePreserving_snd.ae (ae_latitudeWithDensity_mem_Ioo n))
  simp only [mem_preimage, mem_ofPred_eq, euclideanDropLast_sphereSlice, smul_eq_zero] at hp
  rcases hp with hcos | hη
  · exact fun hs ↦ (Real.cos_pos_of_mem_Ioo ⟨by linarith [hs.1], hs.2⟩).ne' hcos
  · have h1 := norm_eq_of_mem_sphere p.1
    simp [hη] at h1

private lemma quasiMeasurePreserving_sphereDirection_dropLast (n : ℕ)
    (e₀ : sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) :
    QuasiMeasurePreserving
      (fun ω : sphere (0 : EuclideanSpace ℝ (Fin (n + 2))) 1 ↦
        TauCeti.sphereDirection e₀ (euclideanDropLast (n + 1) ω))
      (volume : Measure (EuclideanSpace ℝ (Fin (n + 2)))).toSphere
      (volume : Measure (EuclideanSpace ℝ (Fin (n + 1)))).toSphere := by
  have := isFiniteMeasure_latitudeWithDensity n
  let projEq : sphere (0 : EuclideanSpace ℝ (Fin (n + 2))) 1 →
      sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 :=
    fun ω ↦ TauCeti.sphereDirection e₀ (euclideanDropLast (n + 1) ω)
  have hproj_meas : Measurable projEq :=
    (TauCeti.measurable_sphereDirection e₀).comp
      ((measurable_euclideanDropLast (n + 1)).comp measurable_subtypeVal)
  refine ⟨hproj_meas.aemeasurable, ?_⟩
  rw [toSphere_fin_succ_eq_map_sphereSlice n, Measure.map_map hproj_meas measurable_sphereSlice]
  have hmap_eq : ((volume : Measure (EuclideanSpace ℝ (Fin (n + 1)))).toSphere.prod
      ((volume.restrict (Ioo (-Real.pi / 2) (Real.pi / 2))).withDensity
        (fun s ↦ ENNReal.ofReal (Real.cos s ^ n)))).map
      (projEq ∘ fun p ↦ sphereSlice p.1 p.2) =
      ((volume : Measure (EuclideanSpace ℝ (Fin (n + 1)))).toSphere.prod
        ((volume.restrict (Ioo (-Real.pi / 2) (Real.pi / 2))).withDensity
          (fun s ↦ ENNReal.ofReal (Real.cos s ^ n)))).map Prod.fst := by
    refine Measure.map_congr ?_
    filter_upwards [Measure.quasiMeasurePreserving_snd.ae (ae_latitudeWithDensity_mem_Ioo n)]
      with ⟨η, s⟩ hs
    dsimp only [Function.comp_apply, projEq]
    rw [euclideanDropLast_sphereSlice,
      TauCeti.sphereDirection_smul_of_pos e₀
        (Real.cos_pos_of_mem_Ioo ⟨by linarith [hs.1], hs.2⟩) η]
  rw [hmap_eq, Measure.map_fst_prod]
  exact Measure.smul_absolutelyContinuous

/-- **Axis-invariant / cylindrical dimensional reduction on `S^{n+1}`**:
if `p, h : EuclideanSpace ℝ (Fin (n + 2)) → ℝ` depend only on the first `n + 1` coordinates
(`p x = q (euclideanDropLast (n + 1) x)` and `h x = h₀ (euclideanDropLast (n + 1) x)`), where `q`
is positively `2`-homogeneous off `0` and `h₀` is positively `0`-homogeneous off `0` with
`h₀, h₀ * q ∈ L¹(S^n)`, then for every `c : ℝ`, `ω ↦ h ω * (p ω - c)` is integrable on `S^{n+1}`
and satisfies
`∫_{S^{n+1}} h(ω)(p(ω) - c) dσ_{n+1} = α * ∫_{S^n} h₀(η)(q(η) - ((n + 2) / (n + 1)) * c) dσ_n`,
where `α = ∫_{-π/2}^{π/2} cos^{n+2}(s) ds > 0`. -/
theorem integral_toSphere_fin_succ_axisInvariant_sub (n : ℕ) (c : ℝ)
    {p h : EuclideanSpace ℝ (Fin (n + 2)) → ℝ}
    {q h₀ : EuclideanSpace ℝ (Fin (n + 1)) → ℝ}
    (hp : ∀ x, p x = q (euclideanDropLast (n + 1) x))
    (hh : ∀ x, h x = h₀ (euclideanDropLast (n + 1) x))
    (hq_hom : ∀ ⦃η : EuclideanSpace ℝ (Fin (n + 1))⦄, η ≠ 0 → ∀ ⦃t : ℝ⦄, 0 < t →
      q (t • η) = t ^ 2 * q η)
    (hh₀_hom : ∀ ⦃η : EuclideanSpace ℝ (Fin (n + 1))⦄, η ≠ 0 → ∀ ⦃t : ℝ⦄, 0 < t →
      h₀ (t • η) = h₀ η)
    (hh₀_int : Integrable (fun η : sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 ↦ h₀ η)
      (volume : Measure (EuclideanSpace ℝ (Fin (n + 1)))).toSphere)
    (hh₀q_int : Integrable (fun η : sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 ↦ h₀ η * q η)
      (volume : Measure (EuclideanSpace ℝ (Fin (n + 1)))).toSphere) :
    Integrable (fun ω : sphere (0 : EuclideanSpace ℝ (Fin (n + 2))) 1 ↦ h ω * (p ω - c))
      (volume : Measure (EuclideanSpace ℝ (Fin (n + 2)))).toSphere ∧
    ∫ ω : sphere (0 : EuclideanSpace ℝ (Fin (n + 2))) 1, h ω * (p ω - c)
        ∂(volume : Measure (EuclideanSpace ℝ (Fin (n + 2)))).toSphere =
      (∫ s in (-Real.pi / 2)..(Real.pi / 2), Real.cos s ^ (n + 2)) *
        ∫ η : sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1,
          h₀ η * (q η - ((n + 2 : ℝ) / (n + 1)) * c)
          ∂(volume : Measure (EuclideanSpace ℝ (Fin (n + 1)))).toSphere := by
  let e₀ : sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 := ⟨EuclideanSpace.single 0 1, by simp⟩
  let projEq : sphere (0 : EuclideanSpace ℝ (Fin (n + 2))) 1 →
      sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 :=
    fun ω ↦ TauCeti.sphereDirection e₀ (euclideanDropLast (n + 1) ω)
  have hqmp := quasiMeasurePreserving_sphereDirection_dropLast n e₀
  have hne_ae : ∀ᵐ ω : sphere (0 : EuclideanSpace ℝ (Fin (n + 2))) 1
      ∂(volume : Measure (EuclideanSpace ℝ (Fin (n + 2)))).toSphere,
      euclideanDropLast (n + 1) (ω : EuclideanSpace ℝ (Fin (n + 2))) ≠ 0 :=
    ae_iff.mpr (by simpa [not_not] using toSphere_fin_succ_dropLast_eq_zero n)
  have hsphere_ne (u : sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) :
      (u : EuclideanSpace ℝ (Fin (n + 1))) ≠ 0 := fun h0 ↦ by
    have h1 := norm_eq_of_mem_sphere u
    simp [h0] at h1
  have hh_meas : AEStronglyMeasurable
      (fun ω : sphere (0 : EuclideanSpace ℝ (Fin (n + 2))) 1 ↦ h ω)
      (volume : Measure (EuclideanSpace ℝ (Fin (n + 2)))).toSphere := by
    refine (hh₀_int.1.comp_quasiMeasurePreserving hqmp).congr ?_
    filter_upwards [hne_ae] with ω hω
    have hdir_ne := hsphere_ne (projEq ω)
    rw [hh ω, ← TauCeti.norm_smul_sphereDirection e₀ (euclideanDropLast (n + 1) ω),
      hh₀_hom hdir_ne (norm_pos_iff.mpr hω)]
    rfl
  have hhp_meas : AEStronglyMeasurable
      (fun ω : sphere (0 : EuclideanSpace ℝ (Fin (n + 2))) 1 ↦ h ω * p ω)
      (volume : Measure (EuclideanSpace ℝ (Fin (n + 2)))).toSphere := by
    refine ((Continuous.pow ((continuous_norm.comp
      ((continuous_euclideanDropLast (n + 1)).comp continuous_subtypeVal))) 2)
      |>.aestronglyMeasurable.mul (hh₀q_int.1.comp_quasiMeasurePreserving hqmp)).congr ?_
    filter_upwards [hne_ae] with ω hω
    have hdir_ne := hsphere_ne (projEq ω)
    have hnorm_pos : 0 < ‖euclideanDropLast (n + 1) (ω : EuclideanSpace ℝ (Fin (n + 2)))‖ :=
      norm_pos_iff.mpr hω
    change _ = h ω * p ω
    rw [hh ω, hp ω]
    nth_rw 1 2 [← TauCeti.norm_smul_sphereDirection e₀ (euclideanDropLast (n + 1) ω)]
    rw [hh₀_hom hdir_ne hnorm_pos, hq_hom hdir_ne hnorm_pos]
    change ‖euclideanDropLast (n + 1) ↑ω‖ ^ 2 * (h₀ ↑(projEq ω) * q ↑(projEq ω)) = _
    ring
  have hslice_h : ∀ (η : sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1),
      ∀ s ∈ Ioo (-Real.pi / 2) (Real.pi / 2),
        h (sphereSlice η s) = h₀ η * Real.cos s ^ 0 := by
    intro η s hs
    have hcos_pos : 0 < Real.cos s := Real.cos_pos_of_mem_Ioo ⟨by linarith [hs.1], hs.2⟩
    rw [hh, euclideanDropLast_sphereSlice, hh₀_hom (hsphere_ne η) hcos_pos, pow_zero, mul_one]
  have hslice_hp : ∀ (η : sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1),
      ∀ s ∈ Ioo (-Real.pi / 2) (Real.pi / 2),
        h (sphereSlice η s) * p (sphereSlice η s) = (h₀ η * q η) * Real.cos s ^ 2 := by
    intro η s hs
    have hcos_pos : 0 < Real.cos s := Real.cos_pos_of_mem_Ioo ⟨by linarith [hs.1], hs.2⟩
    rw [hh, hp, euclideanDropLast_sphereSlice, hh₀_hom (hsphere_ne η) hcos_pos,
      hq_hom (hsphere_ne η) hcos_pos]
    ring
  have hint_h : Integrable (fun ω : sphere (0 : EuclideanSpace ℝ (Fin (n + 2))) 1 ↦ h ω)
      (volume : Measure (EuclideanSpace ℝ (Fin (n + 2)))).toSphere :=
    integrable_toSphere_fin_succ_of_mul_cos_pow n 0 hh_meas hh₀_int hslice_h
  have hint_hp : Integrable (fun ω : sphere (0 : EuclideanSpace ℝ (Fin (n + 2))) 1 ↦ h ω * p ω)
      (volume : Measure (EuclideanSpace ℝ (Fin (n + 2)))).toSphere :=
    integrable_toSphere_fin_succ_of_mul_cos_pow n 2 hhp_meas hh₀q_int hslice_hp
  have hint_sub : Integrable
      (fun ω : sphere (0 : EuclideanSpace ℝ (Fin (n + 2))) 1 ↦ h ω * (p ω - c))
      (volume : Measure (EuclideanSpace ℝ (Fin (n + 2)))).toSphere :=
    (hint_hp.sub (hint_h.const_mul c)).congr
      (Eventually.of_forall fun ω ↦ by simp only [Pi.sub_apply]; ring)
  refine ⟨hint_sub, ?_⟩
  have h_eq_hp := integral_toSphere_fin_succ_mul_cos_pow n 2 hhp_meas hh₀q_int hslice_hp
  have h_eq_h := integral_toSphere_fin_succ_mul_cos_pow n 0 hh_meas hh₀_int hslice_h
  have hwallis := integral_cos_pow_neg_pi_div_two_succ n
  have hwallis_inv : ∫ s in (-Real.pi / 2)..(Real.pi / 2), Real.cos s ^ n =
      ((n + 2 : ℝ) / (n + 1)) *
        ∫ s in (-Real.pi / 2)..(Real.pi / 2), Real.cos s ^ (n + 2) := by
    rw [hwallis]
    have hn1 : (n + 1 : ℝ) ≠ 0 := by positivity
    have hn2 : (n + 2 : ℝ) ≠ 0 := by positivity
    field_simp [hn1, hn2]
  have h_split :
      (∫ ω : sphere (0 : EuclideanSpace ℝ (Fin (n + 2))) 1, h ω * (p ω - c)
          ∂(volume : Measure (EuclideanSpace ℝ (Fin (n + 2)))).toSphere) =
        (∫ ω : sphere (0 : EuclideanSpace ℝ (Fin (n + 2))) 1, h ω * p ω
          ∂(volume : Measure (EuclideanSpace ℝ (Fin (n + 2)))).toSphere) -
          c * ∫ ω : sphere (0 : EuclideanSpace ℝ (Fin (n + 2))) 1, h ω
            ∂(volume : Measure (EuclideanSpace ℝ (Fin (n + 2)))).toSphere := by
    simpa only [mul_sub, mul_comm _ c, integral_const_mul] using
      integral_sub hint_hp (hint_h.const_mul c)
  have h_rhs_split :
      (∫ η : sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1,
          h₀ η * (q η - ((n + 2 : ℝ) / (n + 1)) * c)
          ∂(volume : Measure (EuclideanSpace ℝ (Fin (n + 1)))).toSphere) =
        (∫ η : sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1, h₀ η * q η
          ∂(volume : Measure (EuclideanSpace ℝ (Fin (n + 1)))).toSphere) -
          ((n + 2 : ℝ) / (n + 1)) * c *
            ∫ η : sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1, h₀ η
              ∂(volume : Measure (EuclideanSpace ℝ (Fin (n + 1)))).toSphere := by
    simpa only [mul_sub, mul_comm _ (((n + 2 : ℝ) / (n + 1)) * c), integral_const_mul] using
      integral_sub hh₀q_int (hh₀_int.const_mul (((n + 2 : ℝ) / (n + 1)) * c))
  rw [h_split, h_eq_hp, h_eq_h, add_zero, hwallis_inv, h_rhs_split]
  ring

/-- Continuous-integrand specialization of `integral_toSphere_fin_succ_axisInvariant_sub`. -/
theorem integral_toSphere_fin_succ_axisInvariant_sub_of_continuousOn (n : ℕ) (c : ℝ)
    {p h : EuclideanSpace ℝ (Fin (n + 2)) → ℝ}
    {q h₀ : EuclideanSpace ℝ (Fin (n + 1)) → ℝ}
    (hp : ∀ x, p x = q (euclideanDropLast (n + 1) x))
    (hh : ∀ x, h x = h₀ (euclideanDropLast (n + 1) x))
    (hq_hom : ∀ ⦃η : EuclideanSpace ℝ (Fin (n + 1))⦄, η ≠ 0 → ∀ ⦃t : ℝ⦄, 0 < t →
      q (t • η) = t ^ 2 * q η)
    (hh₀_hom : ∀ ⦃η : EuclideanSpace ℝ (Fin (n + 1))⦄, η ≠ 0 → ∀ ⦃t : ℝ⦄, 0 < t →
      h₀ (t • η) = h₀ η)
    (hq_cont : ContinuousOn q (sphere 0 1)) (hh₀_cont : ContinuousOn h₀ (sphere 0 1)) :
    Integrable (fun ω : sphere (0 : EuclideanSpace ℝ (Fin (n + 2))) 1 ↦ h ω * (p ω - c))
      (volume : Measure (EuclideanSpace ℝ (Fin (n + 2)))).toSphere ∧
    ∫ ω : sphere (0 : EuclideanSpace ℝ (Fin (n + 2))) 1, h ω * (p ω - c)
        ∂(volume : Measure (EuclideanSpace ℝ (Fin (n + 2)))).toSphere =
      (∫ s in (-Real.pi / 2)..(Real.pi / 2), Real.cos s ^ (n + 2)) *
        ∫ η : sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1,
          h₀ η * (q η - ((n + 2 : ℝ) / (n + 1)) * c)
          ∂(volume : Measure (EuclideanSpace ℝ (Fin (n + 1)))).toSphere :=
  integral_toSphere_fin_succ_axisInvariant_sub n c hp hh hq_hom hh₀_hom
    hh₀_cont.integrable_toSphere (hh₀_cont.mul hq_cont).integrable_toSphere

end AxisInvariantReduction

/-! ### Section 5: Non-vacuity witnesses, low-dimensional checks, and sharpness contrasts -/

section Witnesses

private lemma toSphere_real_univ_eq_roundSphereVolume (m : ℕ) :
    (volume : Measure (EuclideanSpace ℝ (Fin (m + 1)))).toSphere.real univ =
      TauCeti.roundSphereVolume m := by
  rw [Measure.real, TauCeti.toSphere_volume_apply_univ, finrank_euclideanSpace_fin,
    Nat.cast_add, Nat.cast_one, ← TauCeti.roundSphereVolume_eq_two_mul_pi_rpow_div_Gamma,
    ENNReal.toReal_ofReal (TauCeti.roundSphereVolume_pos m).le]

/-- Concrete `S^0 ⊂ ℝ^1` mass check: `|S^0| = 2`. -/
theorem toSphere_real_univ_fin_one :
    (volume : Measure (EuclideanSpace ℝ (Fin 1))).toSphere.real univ = 2 := by
  rw [toSphere_real_univ_eq_roundSphereVolume 0,
    TauCeti.roundSphereVolume_eq_two_mul_pi_rpow_div_Gamma]
  norm_num [Real.Gamma_one_half_eq, ← Real.sqrt_eq_rpow]
  field_simp [(Real.sqrt_pos.mpr Real.pi_pos).ne']

/-- Concrete `d = 2` (`S^1 ⊂ ℝ^2`) mass check via `toSphere_real_univ_fin_succ`:
the perimeter of the unit circle `S^1` equals `2 * π`. -/
theorem toSphere_real_univ_fin_two :
    (volume : Measure (EuclideanSpace ℝ (Fin 2))).toSphere.real univ = 2 * Real.pi := by
  rw [toSphere_real_univ_fin_succ 0, integral_cos_pow_neg_pi_div_two_zero,
    toSphere_real_univ_fin_one]
  ring

/-- Concrete `d = 3` (`S^2 ⊂ ℝ^3`) mass check via `toSphere_real_univ_fin_succ`:
the surface area of the unit `2`-sphere `S^2` equals `4 * π`. -/
theorem toSphere_real_univ_fin_three :
    (volume : Measure (EuclideanSpace ℝ (Fin 3))).toSphere.real univ = 4 * Real.pi := by
  rw [toSphere_real_univ_fin_succ 1, integral_cos_pow_neg_pi_div_two_one,
    toSphere_real_univ_fin_two]
  ring

/-- **Positive non-vacuity witness for axis-invariant dimensional reduction (`S^1 → S^0`)**:
taking `h₀ ≡ 1`, `q x₀ = (x₀ 0)^2`, and `c = 1 / 4` on `ℝ^2` yields explicit nonzero value `π / 2`
on both sides of `integral_toSphere_fin_succ_axisInvariant_sub`. -/
theorem axisInvariant_reduction_witness_fin_two :
    let p : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦ x 0 ^ 2
    let h : EuclideanSpace ℝ (Fin 2) → ℝ := fun _ ↦ 1
    let q : EuclideanSpace ℝ (Fin 1) → ℝ := fun y ↦ y 0 ^ 2
    let h₀ : EuclideanSpace ℝ (Fin 1) → ℝ := fun _ ↦ 1
    (∫ ω : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1, h ω * (p ω - (1 / 4 : ℝ))
        ∂(volume : Measure (EuclideanSpace ℝ (Fin 2))).toSphere = Real.pi / 2) ∧
    ((∫ s in (-Real.pi / 2)..(Real.pi / 2), Real.cos s ^ 2) *
        ∫ η : sphere (0 : EuclideanSpace ℝ (Fin 1)) 1,
          h₀ η * (q η - ((0 + 2 : ℝ) / (0 + 1)) * (1 / 4 : ℝ))
          ∂(volume : Measure (EuclideanSpace ℝ (Fin 1))).toSphere = Real.pi / 2) := by
  intro p h q h₀
  have hred := (integral_toSphere_fin_succ_axisInvariant_sub_of_continuousOn 0 (1 / 4 : ℝ)
    (p := p) (h := h) (q := q) (h₀ := h₀)
    (fun _ ↦ rfl) (fun _ ↦ rfl)
    (fun y _ t _ ↦ by simp [q, mul_pow])
    (fun _ _ _ _ ↦ rfl)
    (by fun_prop : Continuous q).continuousOn
    continuous_const.continuousOn).2
  have hcos2 : ∫ s in (-Real.pi / 2)..(Real.pi / 2), Real.cos s ^ 2 = Real.pi / 2 := by
    rw [integral_cos_pow_neg_pi_div_two_succ 0, integral_cos_pow_neg_pi_div_two_zero]
    ring
  have hq_on_S0 : ∀ η : sphere (0 : EuclideanSpace ℝ (Fin 1)) 1, q η = 1 := by
    intro η
    have hnorm := congrArg (· ^ 2) (norm_eq_of_mem_sphere η)
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_one, one_pow] at hnorm
    simpa [q, Real.norm_eq_abs, sq_abs] using hnorm
  have hS0 : ∫ η : sphere (0 : EuclideanSpace ℝ (Fin 1)) 1,
      h₀ η * (q η - ((0 + 2 : ℝ) / (0 + 1)) * (1 / 4 : ℝ))
      ∂(volume : Measure (EuclideanSpace ℝ (Fin 1))).toSphere = 1 := by
    have hcon : (fun η : sphere (0 : EuclideanSpace ℝ (Fin 1)) 1 ↦
        h₀ η * (q η - ((0 + 2 : ℝ) / (0 + 1)) * (1 / 4 : ℝ))) = fun _ ↦ (1 / 2 : ℝ) := by
      ext η
      rw [hq_on_S0 η]
      norm_num [h₀]
    rw [hcon, integral_const, smul_eq_mul, toSphere_real_univ_fin_one]
    norm_num
  have hrhs : (∫ s in (-Real.pi / 2)..(Real.pi / 2), Real.cos s ^ 2) *
      ∫ η : sphere (0 : EuclideanSpace ℝ (Fin 1)) 1,
        h₀ η * (q η - ((0 + 2 : ℝ) / (0 + 1)) * (1 / 4 : ℝ))
        ∂(volume : Measure (EuclideanSpace ℝ (Fin 1))).toSphere = Real.pi / 2 := by
    rw [hcos2, hS0, mul_one]
  exact ⟨by simpa using hred.trans (by simpa using hrhs), hrhs⟩

/-- **Sharpness witness (failure of dimensional reduction without axis invariance)**:
`p x = ‖x‖^2` on `ℝ^2` and `q y = ‖y‖^2` on `ℝ^1` are both smooth and `2`-homogeneous and agree
on `{x₁ = 0}`, yet `p` depends on the last coordinate `x₁`, so the reduced formula fails
(`2 * π ≠ π`). -/
theorem not_axisInvariant_reduction_fin_two :
    let p : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦ ‖x‖ ^ 2
    let h : EuclideanSpace ℝ (Fin 2) → ℝ := fun _ ↦ 1
    let q : EuclideanSpace ℝ (Fin 1) → ℝ := fun y ↦ ‖y‖ ^ 2
    let h₀ : EuclideanSpace ℝ (Fin 1) → ℝ := fun _ ↦ 1
    (∫ ω : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1, h ω * (p ω - 0)
        ∂(volume : Measure (EuclideanSpace ℝ (Fin 2))).toSphere) ≠
      (∫ s in (-Real.pi / 2)..(Real.pi / 2), Real.cos s ^ 2) *
        ∫ η : sphere (0 : EuclideanSpace ℝ (Fin 1)) 1,
          h₀ η * (q η - ((0 + 2 : ℝ) / (0 + 1)) * 0)
          ∂(volume : Measure (EuclideanSpace ℝ (Fin 1))).toSphere := by
  intro p h q h₀
  have hlhs : ∫ ω : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1, h ω * (p ω - 0)
      ∂(volume : Measure (EuclideanSpace ℝ (Fin 2))).toSphere = 2 * Real.pi := by
    have hcon : (fun ω : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 ↦ h ω * (p ω - 0)) =
        fun _ ↦ (1 : ℝ) := by
      ext ω
      simp [h, p, norm_eq_of_mem_sphere ω]
    rw [hcon, integral_const, smul_eq_mul, mul_one, toSphere_real_univ_fin_two]
  have hcos2 : ∫ s in (-Real.pi / 2)..(Real.pi / 2), Real.cos s ^ 2 = Real.pi / 2 := by
    rw [integral_cos_pow_neg_pi_div_two_succ 0, integral_cos_pow_neg_pi_div_two_zero]
    ring
  have hrhs_s0 : ∫ η : sphere (0 : EuclideanSpace ℝ (Fin 1)) 1,
      h₀ η * (q η - ((0 + 2 : ℝ) / (0 + 1)) * 0)
      ∂(volume : Measure (EuclideanSpace ℝ (Fin 1))).toSphere = 2 := by
    have hcon : (fun η : sphere (0 : EuclideanSpace ℝ (Fin 1)) 1 ↦
        h₀ η * (q η - ((0 + 2 : ℝ) / (0 + 1)) * 0)) = fun _ ↦ (1 : ℝ) := by
      ext η
      simp [h₀, q, norm_eq_of_mem_sphere η]
    rw [hcon, integral_const, smul_eq_mul, mul_one, toSphere_real_univ_fin_one]
  rw [hlhs, hcos2, hrhs_s0]
  have hpi : 0 < Real.pi := Real.pi_pos
  linarith

/-- In ambient dimension `0`, the unit sphere `S^{-1} ⊂ ℝ^0` is empty. -/
theorem isEmpty_sphere_fin_zero :
    IsEmpty (sphere (0 : EuclideanSpace ℝ (Fin 0)) 1) :=
  ⟨fun x ↦ by simpa [Subsingleton.elim (x : EuclideanSpace ℝ (Fin 0)) 0] using x.property⟩

/-- **Hypothesis-sharpness witness (`Nontrivial E'` / `d = 0` empty-equator contrast)**:
splitting `ℝ^1 = ℝ^0 × ℝ` violates the slice formula for `g = 1` on `S^0 ⊂ ℝ^1`, where the
`S^0` integral equals `2` while the slice integral over the empty sphere `S^{-1} ⊂ ℝ^0` vanishes.
-/
theorem toSphere_fin_one_ne_slice_fin_zero :
    (∫ _ : sphere (0 : EuclideanSpace ℝ (Fin 1)) 1, (1 : ℝ)
        ∂(volume : Measure (EuclideanSpace ℝ (Fin 1))).toSphere) ≠
      ∫ s in (-Real.pi / 2)..(Real.pi / 2), Real.cos s ^ (0 - 1) •
        ∫ _ : sphere (0 : EuclideanSpace ℝ (Fin 0)) 1, (1 : ℝ)
          ∂(volume : Measure (EuclideanSpace ℝ (Fin 0))).toSphere := by
  have : IsEmpty (sphere (0 : EuclideanSpace ℝ (Fin 0)) 1) := isEmpty_sphere_fin_zero
  have hlhs : (∫ _ : sphere (0 : EuclideanSpace ℝ (Fin 1)) 1, (1 : ℝ)
      ∂(volume : Measure (EuclideanSpace ℝ (Fin 1))).toSphere) = 2 := by
    rw [integral_const, smul_eq_mul, mul_one, toSphere_real_univ_fin_one]
  have hrhs : (∫ s in (-Real.pi / 2)..(Real.pi / 2), Real.cos s ^ (0 - 1) •
      ∫ _ : sphere (0 : EuclideanSpace ℝ (Fin 0)) 1, (1 : ℝ)
        ∂(volume : Measure (EuclideanSpace ℝ (Fin 0))).toSphere) = 0 := by
    simp [integral_of_isEmpty]
  rw [hlhs, hrhs]
  norm_num

end Witnesses

end MeasureTheory

end
