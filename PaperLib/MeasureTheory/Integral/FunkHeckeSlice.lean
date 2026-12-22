/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Constructions.HaarToSphere
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

import PaperLib.MeasureTheory.Integral.SphereSlice
import Mathlib.Analysis.InnerProductSpace.Projection.Reflection
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import TauCeti.MeasureTheory.Constructions.HaarToSphere

/-!
# Orthogonal Sphere Invariance and the Funk–Hecke Axial Slice Formula

Establishes orthogonal rotation invariance of zonal integrals on unit spheres in
finite-dimensional real inner product spaces, the pushforward law of `y ↦ ⟪x, y⟫` under the
spherical surface measure `volume.toSphere` on `S^{n-1} ⊂ ℝ^n` (`2 ≤ n`), extended-nonnegative
and Bochner Funk–Hecke axial slice formulas, polar radial convolution reductions for power kernels
`‖x - y‖ ^ γ`, and explicit quadratic evaluations in dimensions `n = 2` and `n = 3`.

## Main declarations

- Orthogonal invariance of zonal spherical integrals:
  `MeasureTheory.exists_linearIsometryEquiv_sphere_eq`,
  `MeasureTheory.lintegral_toSphere_inner_eq_const`,
  `MeasureTheory.integrable_toSphere_inner_iff_of_sphere`,
  `MeasureTheory.integral_toSphere_inner_eq_const`.
- Axial inner-product pushforward and Funk–Hecke slice formulas on `S^{n-1}` (`2 ≤ n`):
  `MeasureTheory.map_inner_toSphere`,
  `MeasureTheory.lintegral_toSphere_inner`,
  `MeasureTheory.integrable_toSphere_inner_iff`,
  `MeasureTheory.intervalIntegrable_toSphere_inner_iff`,
  `MeasureTheory.integral_toSphere_inner`,
  `MeasureTheory.intervalIntegral_toSphere_inner`,
  `MeasureTheory.integral_toSphere_inner_of_continuousOn`.
- Polar radial convolution reductions for `‖x - y‖ ^ γ`:
  `MeasureTheory.lintegral_rpow_norm_sub_mul_radial`,
  `MeasureTheory.lintegral_rpow_norm_sub_mul_radial_factored`.
- Low-dimensional quadratic Funk–Hecke witnesses:
  `MeasureTheory.funkHecke_fin_two_sq_witness`,
  `MeasureTheory.funkHecke_fin_three_sq_witness`.

## References

* Tiantian Zhou, Yutian Lei, *Reversed inequality of the Herbst-type and the related
  Euler-Lagrange system*, arXiv:2607.05928 (2026) (source licensed under CC0 1.0).
-/

public section

noncomputable section

open Filter Metric Set
open scoped ENNReal RealInnerProductSpace Topology

namespace MeasureTheory

/-! ### Orthogonal invariance of zonal spherical integrals -/

section OrthogonalSphereInvariance

private def unitSphereHomeomorph {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (T : E ≃ₗᵢ[ℝ] F) :
    sphere (0 : E) 1 ≃ₜ sphere (0 : F) 1 where
  toFun x := ⟨T x, by simp⟩
  invFun y := ⟨T.symm y, by simp⟩
  left_inv x := Subtype.ext (T.symm_apply_apply x)
  right_inv y := Subtype.ext (T.apply_symm_apply y)
  continuous_toFun := (T.continuous.comp continuous_subtypeVal).subtype_mk _
  continuous_invFun := (T.symm.continuous.comp continuous_subtypeVal).subtype_mk _

private lemma coe_unitSphereHomeomorph_apply {E F : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] (T : E ≃ₗᵢ[ℝ] F)
    (x : sphere (0 : E) 1) : (unitSphereHomeomorph T x : F) = T x := rfl

private lemma coe_unitSphereHomeomorph_symm_apply {E F : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] (T : E ≃ₗᵢ[ℝ] F)
    (y : sphere (0 : F) 1) : ((unitSphereHomeomorph T).symm y : E) = T.symm y := rfl

private lemma measurePreserving_unitSphereHomeomorph {E F : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F] [MeasurableSpace F]
    [BorelSpace F] (T : E ≃ₗᵢ[ℝ] F) :
    MeasurePreserving (unitSphereHomeomorph T)
      (volume : Measure E).toSphere (volume : Measure F).toSphere := by
  refine ⟨(unitSphereHomeomorph T).continuous.measurable, ?_⟩
  change ((volume : Measure E).toSphere).map (Subtype.map T fun x hx ↦ by simpa using hx) =
    (volume : Measure F).toSphere
  rw [T.map_toSphere volume, T.measurePreserving.map_eq]

/-- Any two unit vectors in a real inner product space are related by a reflection isometry. -/
theorem exists_linearIsometryEquiv_sphere_eq {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (x₁ x₂ : sphere (0 : E) 1) :
    ∃ T : E ≃ₗᵢ[ℝ] E, T (x₁ : E) = (x₂ : E) :=
  ⟨Submodule.reflection (ℝ ∙ ((x₁ : E) - (x₂ : E)))ᗮ,
    Submodule.reflection_sub (by rw [norm_eq_of_mem_sphere x₁, norm_eq_of_mem_sphere x₂])⟩

private lemma sphere_inner_rot {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] (x₁ x₂ : sphere (0 : E) 1) :
    ∃ T : E ≃ₗᵢ[ℝ] E, MeasurePreserving (unitSphereHomeomorph T)
        (volume : Measure E).toSphere (volume : Measure E).toSphere ∧
      ∀ y : sphere (0 : E) 1,
        ⟪(x₂ : E), (unitSphereHomeomorph T y : E)⟫ = ⟪(x₁ : E), (y : E)⟫ := by
  obtain ⟨T, hT⟩ := exists_linearIsometryEquiv_sphere_eq x₁ x₂
  exact ⟨T, measurePreserving_unitSphereHomeomorph T, fun y ↦ by
    rw [← hT, coe_unitSphereHomeomorph_apply, T.inner_map_map]⟩

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- Orthogonal rotation invariance of extended nonnegative spherical integrals of
`y ↦ φ ⟪x, y⟫` under standard Lean axioms. -/
theorem lintegral_toSphere_inner_eq_const (x₁ x₂ : sphere (0 : E) 1) (φ : ℝ → ℝ≥0∞) :
    ∫⁻ y : sphere (0 : E) 1, φ ⟪(x₁ : E), (y : E)⟫ ∂(volume : Measure E).toSphere =
      ∫⁻ y : sphere (0 : E) 1, φ ⟪(x₂ : E), (y : E)⟫ ∂(volume : Measure E).toSphere := by
  obtain ⟨T, hmp, hinner⟩ := sphere_inner_rot x₁ x₂
  rw [← hmp.lintegral_comp_emb (unitSphereHomeomorph T).measurableEmbedding
    (fun y ↦ φ ⟪(x₂ : E), (y : E)⟫)]
  exact lintegral_congr fun y ↦ congrArg φ (hinner y).symm

/-- Orthogonal rotation invariance of real-valued Bochner spherical integrability of
`y ↦ φ ⟪x, y⟫`. -/
theorem integrable_toSphere_inner_iff_of_sphere (x₁ x₂ : sphere (0 : E) 1) (φ : ℝ → ℝ) :
    Integrable (fun y : sphere (0 : E) 1 ↦ φ ⟪(x₁ : E), (y : E)⟫) (volume : Measure E).toSphere ↔
      Integrable (fun y : sphere (0 : E) 1 ↦ φ ⟪(x₂ : E), (y : E)⟫)
        (volume : Measure E).toSphere := by
  obtain ⟨T, hmp, hinner⟩ := sphere_inner_rot x₁ x₂
  rw [← hmp.integrable_comp_emb (unitSphereHomeomorph T).measurableEmbedding
    (g := fun y ↦ φ ⟪(x₂ : E), (y : E)⟫)]
  exact integrable_congr (.of_forall fun y ↦ congrArg φ (hinner y).symm)

/-- Orthogonal rotation invariance of real-valued Bochner spherical integrals of
`y ↦ φ ⟪x, y⟫`. -/
theorem integral_toSphere_inner_eq_const (x₁ x₂ : sphere (0 : E) 1) (φ : ℝ → ℝ) :
    ∫ y : sphere (0 : E) 1, φ ⟪(x₁ : E), (y : E)⟫ ∂(volume : Measure E).toSphere =
      ∫ y : sphere (0 : E) 1, φ ⟪(x₂ : E), (y : E)⟫ ∂(volume : Measure E).toSphere := by
  obtain ⟨T, hmp, hinner⟩ := sphere_inner_rot x₁ x₂
  rw [← hmp.integral_comp (unitSphereHomeomorph T).measurableEmbedding
    (fun y ↦ φ ⟪(x₂ : E), (y : E)⟫)]
  exact integral_congr_ae (.of_forall fun y ↦ congrArg φ (hinner y).symm)

end OrthogonalSphereInvariance

/-! ### Funk–Hecke axial slice formula and polar radial convolution reduction -/

section FunkHeckeSphere

private lemma norm_euclideanSpace_single_one {n : ℕ} (i : Fin n) :
    ‖EuclideanSpace.single i (1 : ℝ)‖ = 1 := (PiLp.norm_single 2 _ i 1).trans norm_one

private lemma image_sin_Ioo : Real.sin '' Ioo (-Real.pi / 2) (Real.pi / 2) = Ioo (-1 : ℝ) 1 := by
  ext t; simp only [mem_image, mem_Ioo]
  refine ⟨?_, fun ⟨ht₁, ht₂⟩ ↦ ⟨Real.arcsin t,
    ⟨by linarith [Real.neg_pi_div_two_lt_arcsin.mpr ht₁], Real.arcsin_lt_pi_div_two.mpr ht₂⟩,
    Real.sin_arcsin ht₁.le ht₂.le⟩⟩
  rintro ⟨s, ⟨hs₁, hs₂⟩, rfl⟩; have h1 : -(Real.pi / 2) < s := by linarith
  have h2 : Real.sin (-(Real.pi / 2)) < Real.sin s :=
    Real.strictMonoOn_sin ⟨le_rfl, by linarith [Real.pi_pos]⟩ ⟨h1.le, hs₂.le⟩ h1
  have h3 : Real.sin s < Real.sin (Real.pi / 2) :=
    Real.strictMonoOn_sin ⟨h1.le, hs₂.le⟩ ⟨by linarith [Real.pi_pos], le_rfl⟩ hs₂
  exact ⟨by simpa [Real.sin_neg, Real.sin_pi_div_two] using h2,
    by simpa [Real.sin_pi_div_two] using h3⟩

private lemma sin_latitude_density_eq (m : ℕ) :
    ((volume.restrict (Ioo (-Real.pi / 2) (Real.pi / 2))).withDensity
        (fun s ↦ ENNReal.ofReal (Real.cos s ^ m))).map Real.sin =
      (volume.restrict (Ioo (-1 : ℝ) 1)).withDensity
        (fun t ↦ ENNReal.ofReal ((1 - t ^ 2) ^ (((m : ℝ) - 1) / 2))) := by
  let w : ℝ → ℝ := fun t ↦ (1 - t ^ 2) ^ (((m : ℝ) - 1) / 2); ext A hA
  rw [Measure.map_apply Real.continuous_sin.measurable hA,
    withDensity_apply _ (Real.continuous_sin.measurable hA), withDensity_apply _ hA,
    ← lintegral_indicator (Real.continuous_sin.measurable hA), ← lintegral_indicator hA,
    ← image_sin_Ioo, lintegral_image_eq_lintegral_deriv_mul_of_monotoneOn measurableSet_Ioo
      (fun s _ ↦ (Real.hasDerivAt_sin s).hasDerivWithinAt)
      (Real.strictMonoOn_sin.monotoneOn.mono fun s hs ↦ ⟨by linarith [hs.1], hs.2.le⟩)]
  refine setLIntegral_congr_fun measurableSet_Ioo fun s hs ↦ ?_
  have hcos : 0 < Real.cos s := Real.cos_pos_of_mem_Ioo ⟨by linarith [hs.1], hs.2⟩
  have hpow : Real.cos s * w (Real.sin s) = Real.cos s ^ m := by
    dsimp only [w]
    rw [show 1 - Real.sin s ^ 2 = Real.cos s ^ 2 by linarith [Real.sin_sq_add_cos_sq s],
      ← Real.rpow_two (Real.cos s), ← Real.rpow_mul hcos.le,
      show (2 : ℝ) * (((m : ℝ) - 1) / 2) = (m : ℝ) - 1 by ring]
    calc Real.cos s * Real.cos s ^ ((m : ℝ) - 1)
        = Real.cos s ^ (1 : ℝ) * Real.cos s ^ ((m : ℝ) - 1) := by
            nth_rw 1 [← Real.rpow_one (Real.cos s)]
      _ = Real.cos s ^ (1 + ((m : ℝ) - 1)) := (Real.rpow_add hcos 1 _).symm
      _ = Real.cos s ^ m := by rw [add_sub_cancel, Real.rpow_natCast]
  by_cases hA_sin : Real.sin s ∈ A
  · rw [Set.indicator_of_mem (show s ∈ Real.sin ⁻¹' A from hA_sin), Set.indicator_of_mem hA_sin,
      ← ENNReal.ofReal_mul hcos.le, hpow]
  · rw [Set.indicator_of_notMem (show s ∉ Real.sin ⁻¹' A from hA_sin),
      Set.indicator_of_notMem hA_sin, mul_zero]

private lemma map_inner_toSphere_fin_succ (m : ℕ)
    (x : sphere (0 : EuclideanSpace ℝ (Fin (m + 2))) 1) :
    ((volume : Measure (EuclideanSpace ℝ (Fin (m + 2)))).toSphere).map
        (fun y : sphere (0 : EuclideanSpace ℝ (Fin (m + 2))) 1 ↦
          ⟪(x : EuclideanSpace ℝ (Fin (m + 2))), (y : EuclideanSpace ℝ (Fin (m + 2)))⟫) =
      ((volume : Measure (EuclideanSpace ℝ (Fin (m + 1)))).toSphere univ) •
        ((volume.restrict (Ioo (-1 : ℝ) 1)).withDensity
          (fun t ↦ ENNReal.ofReal ((1 - t ^ 2) ^ (((m : ℝ) - 1) / 2)))) := by
  let E := EuclideanSpace ℝ (Fin (m + 2))
  let eLast : sphere (0 : E) 1 := ⟨EuclideanSpace.single (Fin.last (m + 1)) 1,
    mem_sphere_zero_iff_norm.mpr (norm_euclideanSpace_single_one _)⟩
  have hrot :
      ((volume : Measure E).toSphere).map (fun y : sphere (0 : E) 1 ↦ ⟪(x : E), (y : E)⟫) =
        ((volume : Measure E).toSphere).map
          (fun y : sphere (0 : E) 1 ↦ ⟪(eLast : E), (y : E)⟫) := by
    obtain ⟨T, hT⟩ := exists_linearIsometryEquiv_sphere_eq eLast x
    conv_lhs => rw [← (measurePreserving_unitSphereHomeomorph T).map_eq]
    rw [Measure.map_map (by fun_prop) (unitSphereHomeomorph T).continuous.measurable]
    congr 1; ext y; simp [← hT, coe_unitSphereHomeomorph_apply, T.inner_map_map]
  rw [hrot, toSphere_fin_succ_eq_map_sphereSlice m,
    Measure.map_map (by fun_prop) measurable_sphereSlice,
    show (fun y : sphere (0 : E) 1 ↦ ⟪(eLast : E), (y : E)⟫) ∘
      (fun p : sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1 × ℝ ↦ sphereSlice p.1 p.2) =
      Real.sin ∘ Prod.snd by
      ext ⟨η, s⟩; change ⟪EuclideanSpace.single (Fin.last (m + 1)) 1,
        (sphereSlice η s : E)⟫ = Real.sin s
      rw [EuclideanSpace.inner_single_left, map_one, one_mul]; exact sphereSlice_last η s,
    ← Measure.map_map Real.continuous_sin.measurable measurable_snd, Measure.map_snd_prod,
    Measure.map_smul _ Real.continuous_sin.measurable.aemeasurable, sin_latitude_density_eq m]

/-- Pushforward law of the axial inner product on `S^{n-1}`: for `2 ≤ n` and `x ∈ S^{n-1}`,
the pushforward of `volume.toSphere` along `y ↦ ⟪x, y⟫` equals `|S^{n-2}|` times the measure
with density `(1 - t ^ 2) ^ ((n - 3) / 2)` on `(-1, 1)`. -/
theorem map_inner_toSphere {n : ℕ} (hn : 2 ≤ n) (x : sphere (0 : EuclideanSpace ℝ (Fin n)) 1) :
    ((volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere).map
        (fun y : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 ↦
          ⟪(x : EuclideanSpace ℝ (Fin n)), (y : EuclideanSpace ℝ (Fin n))⟫) =
      ((volume : Measure (EuclideanSpace ℝ (Fin (n - 1)))).toSphere univ) •
        ((volume.restrict (Ioo (-1 : ℝ) 1)).withDensity
          (fun t ↦ ENNReal.ofReal ((1 - t ^ 2) ^ (((n : ℝ) - 3) / 2)))) := by
  let m := n - 2
  have hm2 : m + 2 = n := by omega
  have hm1 : m + 1 = n - 1 := by omega
  let T₀ := LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ (finCongr hm2)
  let T₁ := LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ (finCongr hm1)
  let x₀ : sphere (0 : EuclideanSpace ℝ (Fin (m + 2))) 1 := (unitSphereHomeomorph T₀).symm x
  have hmass : (volume : Measure (EuclideanSpace ℝ (Fin (m + 1)))).toSphere univ =
      (volume : Measure (EuclideanSpace ℝ (Fin (n - 1)))).toSphere univ := by
    rw [← (measurePreserving_unitSphereHomeomorph T₁).map_eq,
      Measure.map_apply (unitSphereHomeomorph T₁).continuous.measurable .univ, preimage_univ]
  have hx₀ : (x : EuclideanSpace ℝ (Fin n)) = T₀ x₀ := by
    simp [x₀, coe_unitSphereHomeomorph_symm_apply]
  rw [← (measurePreserving_unitSphereHomeomorph T₀).map_eq,
    Measure.map_map (by fun_prop) (unitSphereHomeomorph T₀).continuous.measurable,
    show ((fun y : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 ↦
        ⟪(x : EuclideanSpace ℝ (Fin n)), (y : EuclideanSpace ℝ (Fin n))⟫) ∘
        unitSphereHomeomorph T₀) = fun y : sphere (0 : EuclideanSpace ℝ (Fin (m + 2))) 1 ↦
      ⟪(x₀ : EuclideanSpace ℝ (Fin (m + 2))), (y : EuclideanSpace ℝ (Fin (m + 2)))⟫ by
      ext y; simp [hx₀, coe_unitSphereHomeomorph_apply, T₀.inner_map_map],
    map_inner_toSphere_fin_succ m x₀, hmass, show (((m : ℝ) - 1) / 2) = ((n : ℝ) - 3) / 2 by
      rw [show (n : ℝ) = (m : ℝ) + 2 by exact_mod_cast hm2.symm]; ring]

/-- Extended-nonnegative Funk–Hecke axial slice formula: for `2 ≤ n`, `x ∈ S^{n-1}`, and Borel
measurable `φ : ℝ → ℝ≥0∞`, the spherical integral of `y ↦ φ ⟪x, y⟫` equals `|S^{n-2}|` times
`∫⁻ t in Ioo (-1) 1, φ t * ENNReal.ofReal ((1 - t ^ 2) ^ ((n - 3) / 2))`. -/
theorem lintegral_toSphere_inner {n : ℕ} (hn : 2 ≤ n)
    (x : sphere (0 : EuclideanSpace ℝ (Fin n)) 1) {φ : ℝ → ℝ≥0∞} (hφ : Measurable φ) :
    ∫⁻ y : sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
        φ ⟪(x : EuclideanSpace ℝ (Fin n)), (y : EuclideanSpace ℝ (Fin n))⟫
        ∂(volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere =
      (volume : Measure (EuclideanSpace ℝ (Fin (n - 1)))).toSphere univ *
        ∫⁻ t in Ioo (-1 : ℝ) 1, φ t * ENNReal.ofReal ((1 - t ^ 2) ^ (((n : ℝ) - 3) / 2)) := by
  rw [← lintegral_map hφ (by fun_prop), map_inner_toSphere hn x, lintegral_smul_measure,
    smul_eq_mul, lintegral_withDensity_eq_lintegral_mul _ (by fun_prop) hφ]
  exact congrArg (_ * ·) (setLIntegral_congr_fun measurableSet_Ioo fun t _ ↦ mul_comm _ _)

private lemma cos_pow_eq_one_sub_sin_sq_mul_cos {n : ℕ} (hn : 2 ≤ n) {s : ℝ}
    (hs : s ∈ Ioo (-Real.pi / 2) (Real.pi / 2)) :
    (1 - Real.sin s ^ 2) ^ (((n : ℝ) - 3) / 2) * Real.cos s = Real.cos s ^ (n - 2) := by
  have hcos : 0 < Real.cos s := Real.cos_pos_of_mem_Ioo ⟨by linarith [hs.1], hs.2⟩
  have hn_cast : (n : ℝ) - 2 = ((n - 2 : ℕ) : ℝ) := by rw [Nat.cast_sub hn]; norm_num
  rw [show 1 - Real.sin s ^ 2 = Real.cos s ^ 2 by linarith [Real.sin_sq_add_cos_sq s],
    ← Real.rpow_two (Real.cos s), ← Real.rpow_mul hcos.le,
    show (2 : ℝ) * (((n : ℝ) - 3) / 2) = (n : ℝ) - 3 by ring]
  calc Real.cos s ^ ((n : ℝ) - 3) * Real.cos s
      = Real.cos s ^ ((n : ℝ) - 3) * Real.cos s ^ (1 : ℝ) := by
          nth_rw 2 [← Real.rpow_one (Real.cos s)]
    _ = Real.cos s ^ ((n : ℝ) - 3 + 1) := (Real.rpow_add hcos _ 1).symm
    _ = Real.cos s ^ (n - 2) := by
        rw [show (n : ℝ) - 3 + 1 = (n : ℝ) - 2 by ring, hn_cast, Real.rpow_natCast]

private lemma integrableOn_toSphere_inner_of_integrable {n : ℕ} (hn : 2 ≤ n)
    (x : sphere (0 : EuclideanSpace ℝ (Fin n)) 1) {φ : ℝ → ℝ}
    (hφ : Integrable (fun y : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 ↦
      φ ⟪(x : EuclideanSpace ℝ (Fin n)), (y : EuclideanSpace ℝ (Fin n))⟫)
      (volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere) :
    IntegrableOn (fun t ↦ φ t * (1 - t ^ 2) ^ (((n : ℝ) - 3) / 2)) (Ioo (-1 : ℝ) 1) := by
  let m := n - 2; have hm2 : m + 2 = n := by omega
  let T₀ := LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ (finCongr hm2)
  let eLast : sphere (0 : EuclideanSpace ℝ (Fin (m + 2))) 1 := ⟨EuclideanSpace.single
    (Fin.last (m + 1)) 1, mem_sphere_zero_iff_norm.mpr (norm_euclideanSpace_single_one _)⟩
  have hrot : Integrable (fun y : sphere (0 : EuclideanSpace ℝ (Fin (m + 2))) 1 ↦
      φ ⟪(eLast : EuclideanSpace ℝ (Fin (m + 2))), (y : EuclideanSpace ℝ (Fin (m + 2)))⟫)
      (volume : Measure (EuclideanSpace ℝ (Fin (m + 2)))).toSphere := by
    have h1 :=
      (integrable_toSphere_inner_iff_of_sphere x (unitSphereHomeomorph T₀ eLast) φ).mp hφ
    rw [← (measurePreserving_unitSphereHomeomorph T₀).integrable_comp_emb
      (unitSphereHomeomorph T₀).measurableEmbedding] at h1
    exact h1.congr (.of_forall fun y ↦ by simp [coe_unitSphereHomeomorph_apply, T₀.inner_map_map])
  have hprod := (integrable_toSphere_fin_succ_iff m hrot.1).mp hrot
  rw [show (fun p : sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1 × ℝ ↦
      φ ⟪(eLast : EuclideanSpace ℝ (Fin (m + 2))),
        (sphereSlice p.1 p.2 : EuclideanSpace ℝ (Fin (m + 2)))⟫) = fun p ↦ φ (Real.sin p.2) by
    ext ⟨η, s⟩; change φ ⟪EuclideanSpace.single (Fin.last (m + 1)) 1,
      (sphereSlice η s : EuclideanSpace ℝ (Fin (m + 2)))⟫ = φ (Real.sin s)
    rw [EuclideanSpace.inner_single_left, map_one, one_mul, sphereSlice_last]] at hprod
  have : Nontrivial (EuclideanSpace ℝ (Fin (m + 1))) :=
    Module.nontrivial_of_finrank_pos (R := ℝ) (by simp)
  have : (ae (volume : Measure (EuclideanSpace ℝ (Fin (m + 1)))).toSphere).NeBot :=
    ae_neBot.mpr (Measure.toSphere_ne_zero _)
  obtain ⟨_, hη_int⟩ := (hprod.prod_right_ae).exists
  have hab : -Real.pi / 2 ≤ Real.pi / 2 := by linarith [Real.pi_pos]
  rw [integrable_withDensity_iff_integrable_smul' (by fun_prop)
    (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)] at hη_int
  have hη_on : IntegrableOn (fun s ↦ (ENNReal.ofReal (Real.cos s ^ m)).toReal • φ (Real.sin s))
      (Ioo (-Real.pi / 2) (Real.pi / 2)) := hη_int
  have h_ii : IntervalIntegrable (fun s ↦
      (φ (Real.sin s) * (1 - Real.sin s ^ 2) ^ (((n : ℝ) - 3) / 2)) * Real.cos s)
      volume (-Real.pi / 2) (Real.pi / 2) := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hab]
    exact (hη_on.congr_fun (fun s hs ↦ by
      rw [smul_eq_mul, ENNReal.toReal_ofReal (pow_nonneg (Real.cos_nonneg_of_mem_Icc
        ⟨by linarith [hs.1], hs.2.le⟩) m), mul_assoc,
        cos_pow_eq_one_sub_sin_sq_mul_cos hn hs, mul_comm]) measurableSet_Ioo).congr_set_ae
      Ioo_ae_eq_Ioc.symm
  have h_sub := (intervalIntegral.integrable_comp_mul_deriv_iff_of_deriv_nonneg
    (a := -Real.pi / 2) (b := Real.pi / 2) (f := Real.sin) (f' := Real.cos)
    (g := fun t ↦ φ t * (1 - t ^ 2) ^ (((n : ℝ) - 3) / 2))
    Real.continuous_sin.continuousOn (fun s _ ↦ Real.hasDerivAt_sin s) fun s hs ↦ by
      rw [min_eq_left hab, max_eq_right hab] at hs
      exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [hs.1], hs.2⟩).le).mp h_ii
  rw [show Real.sin (-Real.pi / 2) = -1 by rw [neg_div, Real.sin_neg, Real.sin_pi_div_two],
    Real.sin_pi_div_two, intervalIntegrable_iff_integrableOn_Ioc_of_le (by norm_num)] at h_sub
  exact h_sub.congr_set_ae Ioo_ae_eq_Ioc

private lemma aestronglyMeasurable_map_inner_toSphere {n : ℕ} (hn : 2 ≤ n)
    (x : sphere (0 : EuclideanSpace ℝ (Fin n)) 1) {φ : ℝ → ℝ}
    (hφ : IntegrableOn (fun t ↦ φ t * (1 - t ^ 2) ^ (((n : ℝ) - 3) / 2)) (Ioo (-1 : ℝ) 1)) :
    AEStronglyMeasurable φ (((volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere).map
      fun y : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 ↦
        ⟪(x : EuclideanSpace ℝ (Fin n)), (y : EuclideanSpace ℝ (Fin n))⟫) := by
  let invW : ℝ → ℝ := fun t ↦ (1 - t ^ 2) ^ (-(((n : ℝ) - 3) / 2))
  have hφ_meas : AEStronglyMeasurable φ (volume.restrict (Ioo (-1 : ℝ) 1)) := by
    refine (hφ.aestronglyMeasurable.mul
      (by fun_prop : Measurable invW).aestronglyMeasurable).congr ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    have h1t : 0 < 1 - t ^ 2 := by nlinarith [ht.1, ht.2]
    dsimp only [Pi.mul_apply, invW]
    rw [mul_assoc, ← Real.rpow_add h1t, add_neg_cancel, Real.rpow_zero, mul_one]
  rw [map_inner_toSphere hn x]
  exact (hφ_meas.mono_ac (withDensity_absolutelyContinuous _ _)).mono_ac
    Measure.smul_absolutelyContinuous

/-- Integrability characterization for the Bochner Funk–Hecke formula: for `2 ≤ n`,
`x ∈ S^{n-1}`, and `φ : ℝ → ℝ`, `y ↦ φ ⟪x, y⟫` is `volume.toSphere`-integrable if and only if
`t ↦ φ t * (1 - t ^ 2) ^ ((n - 3) / 2)` is Lebesgue integrable on `(-1, 1)`. -/
theorem integrable_toSphere_inner_iff {n : ℕ} (hn : 2 ≤ n)
    (x : sphere (0 : EuclideanSpace ℝ (Fin n)) 1) (φ : ℝ → ℝ) :
    Integrable (fun y : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 ↦
        φ ⟪(x : EuclideanSpace ℝ (Fin n)), (y : EuclideanSpace ℝ (Fin n))⟫)
        (volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere ↔
      IntegrableOn (fun t ↦ φ t * (1 - t ^ 2) ^ (((n : ℝ) - 3) / 2)) (Ioo (-1 : ℝ) 1) := by
  refine ⟨integrableOn_toSphere_inner_of_integrable hn x, fun h_int ↦ ?_⟩
  have : Nontrivial (EuclideanSpace ℝ (Fin (n - 1))) :=
    Module.nontrivial_of_finrank_pos (R := ℝ) (by simp; omega)
  have hc0 : (volume : Measure (EuclideanSpace ℝ (Fin (n - 1)))).toSphere univ ≠ 0 :=
    Measure.measure_univ_ne_zero.mpr (Measure.toSphere_ne_zero _)
  change Integrable (φ ∘ fun y : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 ↦
      ⟪(x : EuclideanSpace ℝ (Fin n)), (y : EuclideanSpace ℝ (Fin n))⟫)
      (volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere
  rw [← integrable_map_measure (aestronglyMeasurable_map_inner_toSphere hn x h_int) (by fun_prop),
    map_inner_toSphere hn x, integrable_smul_measure hc0 (measure_ne_top _ _),
    integrable_withDensity_iff_integrable_smul' (by fun_prop)
      (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
  exact h_int.congr_fun (fun t ht ↦ by
    rw [smul_eq_mul, ENNReal.toReal_ofReal (Real.rpow_nonneg (by nlinarith [ht.1, ht.2]) _),
      mul_comm]) measurableSet_Ioo

/-- Interval-integrability characterization for the Bochner Funk–Hecke formula on `[-1, 1]`. -/
theorem intervalIntegrable_toSphere_inner_iff {n : ℕ} (hn : 2 ≤ n)
    (x : sphere (0 : EuclideanSpace ℝ (Fin n)) 1) (φ : ℝ → ℝ) :
    Integrable (fun y : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 ↦
        φ ⟪(x : EuclideanSpace ℝ (Fin n)), (y : EuclideanSpace ℝ (Fin n))⟫)
        (volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere ↔
      IntervalIntegrable (fun t ↦ φ t * (1 - t ^ 2) ^ (((n : ℝ) - 3) / 2)) volume (-1) 1 := by
  rw [integrable_toSphere_inner_iff hn x φ,
    intervalIntegrable_iff_integrableOn_Ioc_of_le (by norm_num)]
  exact ⟨fun h ↦ h.congr_set_ae Ioo_ae_eq_Ioc.symm, fun h ↦ h.congr_set_ae Ioo_ae_eq_Ioc⟩

/-- Real-valued Bochner Funk–Hecke axial slice formula: for `2 ≤ n`, `x ∈ S^{n-1}`, and
`volume.toSphere`-integrable `y ↦ φ ⟪x, y⟫`, the spherical integral equals `|S^{n-2}|` times
`∫ t in Ioo (-1) 1, φ t * (1 - t ^ 2) ^ ((n - 3) / 2)`. -/
theorem integral_toSphere_inner {n : ℕ} (hn : 2 ≤ n)
    (x : sphere (0 : EuclideanSpace ℝ (Fin n)) 1) {φ : ℝ → ℝ}
    (hφ : Integrable (fun y : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 ↦
      φ ⟪(x : EuclideanSpace ℝ (Fin n)), (y : EuclideanSpace ℝ (Fin n))⟫)
      (volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere) :
    ∫ y : sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
        φ ⟪(x : EuclideanSpace ℝ (Fin n)), (y : EuclideanSpace ℝ (Fin n))⟫
        ∂(volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere =
      (volume : Measure (EuclideanSpace ℝ (Fin (n - 1)))).toSphere.real univ *
        ∫ t in Ioo (-1 : ℝ) 1, φ t * (1 - t ^ 2) ^ (((n : ℝ) - 3) / 2) := by
  rw [← integral_map (by fun_prop) (aestronglyMeasurable_map_inner_toSphere hn x
      ((integrable_toSphere_inner_iff hn x φ).mp hφ)),
    map_inner_toSphere hn x, integral_smul_measure, smul_eq_mul, Measure.real,
    integral_withDensity_eq_integral_toReal_smul (by fun_prop)
      (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
  refine congrArg (_ * ·) (setIntegral_congr_fun measurableSet_Ioo fun t ht ↦ ?_)
  rw [smul_eq_mul, ENNReal.toReal_ofReal (Real.rpow_nonneg (by nlinarith [ht.1, ht.2]) _),
    mul_comm]

/-- Interval-integral version of the Bochner Funk–Hecke axial slice formula over `[-1, 1]`. -/
theorem intervalIntegral_toSphere_inner {n : ℕ} (hn : 2 ≤ n)
    (x : sphere (0 : EuclideanSpace ℝ (Fin n)) 1) {φ : ℝ → ℝ}
    (hφ : Integrable (fun y : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 ↦
      φ ⟪(x : EuclideanSpace ℝ (Fin n)), (y : EuclideanSpace ℝ (Fin n))⟫)
      (volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere) :
    ∫ y : sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
        φ ⟪(x : EuclideanSpace ℝ (Fin n)), (y : EuclideanSpace ℝ (Fin n))⟫
        ∂(volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere =
      (volume : Measure (EuclideanSpace ℝ (Fin (n - 1)))).toSphere.real univ *
        ∫ t in (-1 : ℝ)..1, φ t * (1 - t ^ 2) ^ (((n : ℝ) - 3) / 2) := by
  rw [integral_toSphere_inner hn x hφ, intervalIntegral.integral_of_le (by norm_num),
    integral_Ioc_eq_integral_Ioo]

/-- Continuous-integrand specialization of the Bochner Funk–Hecke axial slice formula. -/
theorem integral_toSphere_inner_of_continuousOn {n : ℕ} (hn : 2 ≤ n)
    (x : sphere (0 : EuclideanSpace ℝ (Fin n)) 1) {φ : ℝ → ℝ}
    (hφ : ContinuousOn φ (Icc (-1 : ℝ) 1)) :
    ∫ y : sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
        φ ⟪(x : EuclideanSpace ℝ (Fin n)), (y : EuclideanSpace ℝ (Fin n))⟫
        ∂(volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere =
      (volume : Measure (EuclideanSpace ℝ (Fin (n - 1)))).toSphere.real univ *
        ∫ t in (-1 : ℝ)..1, φ t * (1 - t ^ 2) ^ (((n : ℝ) - 3) / 2) := by
  refine intervalIntegral_toSphere_inner hn x (Continuous.integrable_toSphere
    (hφ.comp_continuous (by fun_prop) fun y ↦ ?_))
  have hcs :=
    abs_real_inner_le_norm (x : EuclideanSpace ℝ (Fin n)) (y : EuclideanSpace ℝ (Fin n))
  rw [norm_eq_of_mem_sphere x, norm_eq_of_mem_sphere y, mul_one] at hcs; exact abs_le.mp hcs

private lemma rpow_eq_sq_rpow_half {a : ℝ} (ha : 0 ≤ a) (γ : ℝ) : a ^ γ = (a ^ 2) ^ (γ / 2) := by
  rcases eq_or_ne a 0 with rfl | ha0
  · rcases eq_or_ne γ 0 with rfl | hγ
    · simp
    · rw [Real.zero_rpow hγ, zero_pow two_ne_zero, Real.zero_rpow (div_ne_zero hγ two_ne_zero)]
  · rw [← Real.rpow_two a, ← Real.rpow_mul (lt_of_le_of_ne ha (Ne.symm ha0)).le,
      show (2 : ℝ) * (γ / 2) = γ by ring]

/-- Polar radial convolution reduction for `‖x - y‖ ^ γ`: for `2 ≤ n`, `γ : ℝ`, Borel measurable
`W : ℝ → ℝ≥0∞`, and `x : EuclideanSpace ℝ (Fin n)`, decomposes `∫⁻ y, ‖x - y‖ ^ γ * W ‖y‖` into
`|S^{n-2}|` times the radial-axial integral over `(r, t) ∈ (0, ∞) × (-1, 1)`. -/
theorem lintegral_rpow_norm_sub_mul_radial {n : ℕ} (hn : 2 ≤ n) (γ : ℝ)
    {W : ℝ → ℝ≥0∞} (hW : Measurable W) (x : EuclideanSpace ℝ (Fin n)) :
    ∫⁻ y : EuclideanSpace ℝ (Fin n), ENNReal.ofReal (‖x - y‖ ^ γ) * W ‖y‖ =
      (volume : Measure (EuclideanSpace ℝ (Fin (n - 1)))).toSphere univ *
        ∫⁻ r in Ioi (0 : ℝ), W r * ENNReal.ofReal (r ^ (n - 1)) *
          ∫⁻ t in Ioo (-1 : ℝ) 1,
            ENNReal.ofReal ((1 - t ^ 2) ^ (((n : ℝ) - 3) / 2) *
              (r ^ 2 - 2 * r * ‖x‖ * t + ‖x‖ ^ 2) ^ (γ / 2)) := by
  let E := EuclideanSpace ℝ (Fin n)
  have : Nontrivial E := Module.nontrivial_of_finrank_pos (R := ℝ)
    (by rw [finrank_euclideanSpace_fin]; omega)
  let e₀ : sphere (0 : E) 1 := ⟨EuclideanSpace.single ⟨0, by omega⟩ 1,
    mem_sphere_zero_iff_norm.mpr (norm_euclideanSpace_single_one _)⟩
  let u : sphere (0 : E) 1 := if hx : x = 0 then e₀ else ⟨‖x‖⁻¹ • x, by
    rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm,
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr hx)]⟩
  have hu_smul : ‖x‖ • (u : E) = x := by by_cases hx : x = 0 <;> simp [u, hx, smul_smul]
  rw [TauCeti.lintegral_eq_lintegral_toSphere_lintegral_Ioi (by fun_prop),
    finrank_euclideanSpace_fin, lintegral_lintegral_swap (by fun_prop)]
  have h_radial : ∀ r ∈ Ioi (0 : ℝ),
      (∫⁻ ω : sphere (0 : E) 1, ENNReal.ofReal (r ^ (n - 1)) *
        (ENNReal.ofReal (‖x - r • (ω : E)‖ ^ γ) * W ‖r • (ω : E)‖)
        ∂(volume : Measure E).toSphere) =
      (volume : Measure (EuclideanSpace ℝ (Fin (n - 1)))).toSphere univ *
        (W r * ENNReal.ofReal (r ^ (n - 1)) * ∫⁻ t in Ioo (-1 : ℝ) 1,
          ENNReal.ofReal ((1 - t ^ 2) ^ (((n : ℝ) - 3) / 2) *
            (r ^ 2 - 2 * r * ‖x‖ * t + ‖x‖ ^ 2) ^ (γ / 2))) := by
    intro r (hr : 0 < r)
    have hinner : ∀ ω : sphere (0 : E) 1, ENNReal.ofReal (r ^ (n - 1)) *
          (ENNReal.ofReal (‖x - r • (ω : E)‖ ^ γ) * W ‖r • (ω : E)‖) =
        (W r * ENNReal.ofReal (r ^ (n - 1))) *
          ENNReal.ofReal ((r ^ 2 - 2 * r * ‖x‖ * ⟪(u : E), (ω : E)⟫ + ‖x‖ ^ 2) ^ (γ / 2)) := by
      intro ω
      have hnrm : ‖r • (ω : E)‖ = r := by
        rw [norm_smul, norm_eq_of_mem_sphere ω, mul_one, Real.norm_of_nonneg hr.le]
      have hsq : ‖x - r • (ω : E)‖ ^ 2 =
          r ^ 2 - 2 * r * ‖x‖ * ⟪(u : E), (ω : E)⟫ + ‖x‖ ^ 2 := by
        rw [norm_sub_sq_real, hnrm]; nth_rw 2 [← hu_smul]
        rw [real_inner_smul_left, real_inner_smul_right]; ring
      rw [hnrm, rpow_eq_sq_rpow_half (norm_nonneg _) γ, hsq, mul_comm _ (W r), ← mul_assoc,
        mul_comm (W r) (ENNReal.ofReal (r ^ (n - 1)))]
    simp_rw [hinner]
    rw [lintegral_const_mul _ (by fun_prop), lintegral_toSphere_inner hn u (φ := fun t ↦
        ENNReal.ofReal ((r ^ 2 - 2 * r * ‖x‖ * t + ‖x‖ ^ 2) ^ (γ / 2))) (by fun_prop),
      setLIntegral_congr_fun measurableSet_Ioo (fun t ht ↦ by
        have hq : 0 ≤ r ^ 2 - 2 * r * ‖x‖ * t + ‖x‖ ^ 2 := by
          have : 0 ≤ (r - ‖x‖) ^ 2 := sq_nonneg _
          have : 0 ≤ 2 * r * ‖x‖ * (1 - t) := mul_nonneg
            (mul_nonneg (mul_nonneg zero_le_two hr.le) (norm_nonneg x)) (sub_nonneg.mpr ht.2.le)
          linarith
        rw [← ENNReal.ofReal_mul (Real.rpow_nonneg hq _), mul_comm] :
        ∀ t ∈ Ioo (-1 : ℝ) 1,
          ENNReal.ofReal ((r ^ 2 - 2 * r * ‖x‖ * t + ‖x‖ ^ 2) ^ (γ / 2)) *
            ENNReal.ofReal ((1 - t ^ 2) ^ (((n : ℝ) - 3) / 2)) =
          ENNReal.ofReal ((1 - t ^ 2) ^ (((n : ℝ) - 3) / 2) *
            (r ^ 2 - 2 * r * ‖x‖ * t + ‖x‖ ^ 2) ^ (γ / 2)))]
    ring
  rw [setLIntegral_congr_fun measurableSet_Ioi h_radial, lintegral_const_mul _ (by fun_prop)]

/-- Factored polar radial convolution reduction for `‖x - y‖ ^ γ`, isolating the scale-invariant
axial kernel `∫_{-1}^1 (1 - t ^ 2) ^ ((n - 3) / 2) * (1 - 2 * (‖x‖ / r) * t + (‖x‖ / r) ^ 2) ^
(γ / 2) dt`. -/
theorem lintegral_rpow_norm_sub_mul_radial_factored {n : ℕ} (hn : 2 ≤ n) (γ : ℝ)
    {W : ℝ → ℝ≥0∞} (hW : Measurable W) (x : EuclideanSpace ℝ (Fin n)) :
    ∫⁻ y : EuclideanSpace ℝ (Fin n), ENNReal.ofReal (‖x - y‖ ^ γ) * W ‖y‖ =
      (volume : Measure (EuclideanSpace ℝ (Fin (n - 1)))).toSphere univ *
        ∫⁻ r in Ioi (0 : ℝ), W r * ENNReal.ofReal (r ^ (n - 1) * r ^ γ) *
          ∫⁻ t in Ioo (-1 : ℝ) 1,
            ENNReal.ofReal ((1 - t ^ 2) ^ (((n : ℝ) - 3) / 2) *
              (1 - 2 * (‖x‖ / r) * t + (‖x‖ / r) ^ 2) ^ (γ / 2)) := by
  rw [lintegral_rpow_norm_sub_mul_radial hn γ hW x]
  refine congrArg (_ * ·) (setLIntegral_congr_fun measurableSet_Ioi fun r (hr : 0 < r) ↦ ?_)
  rw [show (∫⁻ t in Ioo (-1 : ℝ) 1, ENNReal.ofReal ((1 - t ^ 2) ^ (((n : ℝ) - 3) / 2) *
        (r ^ 2 - 2 * r * ‖x‖ * t + ‖x‖ ^ 2) ^ (γ / 2))) =
      ENNReal.ofReal (r ^ γ) * ∫⁻ t in Ioo (-1 : ℝ) 1,
        ENNReal.ofReal ((1 - t ^ 2) ^ (((n : ℝ) - 3) / 2) *
          (1 - 2 * (‖x‖ / r) * t + (‖x‖ / r) ^ 2) ^ (γ / 2)) by
    rw [← lintegral_const_mul _ (by fun_prop)]
    refine setLIntegral_congr_fun measurableSet_Ioo fun t ht ↦ ?_
    have hquad_nn : 0 ≤ 1 - 2 * (‖x‖ / r) * t + (‖x‖ / r) ^ 2 := by
      have : 0 ≤ (1 - ‖x‖ / r) ^ 2 := sq_nonneg _
      have : 0 ≤ 2 * (‖x‖ / r) * (1 - t) := mul_nonneg
        (mul_nonneg zero_le_two (div_nonneg (norm_nonneg x) hr.le)) (sub_nonneg.mpr ht.2.le)
      linarith
    rw [show r ^ 2 - 2 * r * ‖x‖ * t + ‖x‖ ^ 2 =
        r ^ 2 * (1 - 2 * (‖x‖ / r) * t + (‖x‖ / r) ^ 2) by field_simp [hr.ne'],
      Real.mul_rpow (sq_nonneg r) hquad_nn, (rpow_eq_sq_rpow_half hr.le γ).symm,
      ← ENNReal.ofReal_mul (Real.rpow_nonneg hr.le γ)]
    exact congrArg ENNReal.ofReal (by ring),
    ENNReal.ofReal_mul (pow_nonneg hr.le _)]; ring

/-! ### Low-dimensional quadratic Funk–Hecke witnesses -/

/-- Concrete `n = 2` (`S¹ ⊂ ℝ²`) quadratic Funk–Hecke evaluation: for every unit vector
`x ∈ S¹`, `∫_{S¹} ⟪x, y⟫ ^ 2 dσ = π` and `∫_{-1}^1 t ^ 2 * (1 - t ^ 2) ^ (-1 / 2) dt = π / 2`. -/
theorem funkHecke_fin_two_sq_witness (x : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) :
    (∫ y : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1,
        ⟪(x : EuclideanSpace ℝ (Fin 2)), (y : EuclideanSpace ℝ (Fin 2))⟫ ^ 2
        ∂(volume : Measure (EuclideanSpace ℝ (Fin 2))).toSphere = Real.pi) ∧
      (∫ t in (-1 : ℝ)..1, t ^ 2 * (1 - t ^ 2) ^ (((2 : ℝ) - 3) / 2) = Real.pi / 2) := by
  let eLast : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 := ⟨EuclideanSpace.single (Fin.last 1) 1,
    mem_sphere_zero_iff_norm.mpr (norm_euclideanSpace_single_one _)⟩
  have hint_e : Integrable (fun y : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 ↦
      ⟪(eLast : EuclideanSpace ℝ (Fin 2)), (y : EuclideanSpace ℝ (Fin 2))⟫ ^ 2)
      (volume : Measure (EuclideanSpace ℝ (Fin 2))).toSphere :=
    Continuous.integrable_toSphere (by fun_prop)
  have hS1 : (∫ y : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1,
        ⟪(eLast : EuclideanSpace ℝ (Fin 2)), (y : EuclideanSpace ℝ (Fin 2))⟫ ^ 2
        ∂(volume : Measure (EuclideanSpace ℝ (Fin 2))).toSphere) = Real.pi := by
    rw [integral_toSphere_fin_succ_real 0 hint_e]
    have hinner : ∀ s : ℝ, (∫ η : sphere (0 : EuclideanSpace ℝ (Fin 1)) 1,
          ⟪(eLast : EuclideanSpace ℝ (Fin 2)), (sphereSlice η s : EuclideanSpace ℝ (Fin 2))⟫ ^ 2
          ∂(volume : Measure (EuclideanSpace ℝ (Fin 1))).toSphere) =
        2 * Real.sin s ^ 2 := fun s ↦ by
      rw [show (fun η : sphere (0 : EuclideanSpace ℝ (Fin 1)) 1 ↦
          ⟪(eLast : EuclideanSpace ℝ (Fin 2)),
            (sphereSlice η s : EuclideanSpace ℝ (Fin 2))⟫ ^ 2) =
          fun _ ↦ Real.sin s ^ 2 by
        ext η; change ⟪EuclideanSpace.single (Fin.last 1) 1,
          (sphereSlice η s : EuclideanSpace ℝ (Fin 2))⟫ ^ 2 = Real.sin s ^ 2
        rw [EuclideanSpace.inner_single_left, map_one, one_mul, sphereSlice_last],
        integral_const, smul_eq_mul, toSphere_real_univ_fin_one, mul_comm]
    simp_rw [pow_zero, one_mul, hinner, intervalIntegral.integral_const_mul, integral_sin_sq]
    rw [show Real.sin (-Real.pi / 2) = -1 by rw [neg_div, Real.sin_neg, Real.sin_pi_div_two],
      show Real.cos (-Real.pi / 2) = 0 by rw [neg_div, Real.cos_neg, Real.cos_pi_div_two],
      Real.sin_pi_div_two, Real.cos_pi_div_two]; ring
  have hFH :=
    intervalIntegral_toSphere_inner (by omega : 2 ≤ 2) eLast (φ := fun t ↦ t ^ 2) hint_e
  rw [hS1, show (2 - 1 : ℕ) = 1 by rfl, toSphere_real_univ_fin_one] at hFH
  exact ⟨(integral_toSphere_inner_eq_const x eLast (fun t ↦ t ^ 2)).trans hS1, by linarith⟩

/-- Concrete `n = 3` (`S² ⊂ ℝ³`) quadratic Funk–Hecke evaluation: for every unit vector
`x ∈ S²`, `∫_{S²} ⟪x, y⟫ ^ 2 dσ = (4 / 3) * π` and `∫_{-1}^1 t ^ 2 * (1 - t ^ 2) ^ 0 dt = 2 / 3`.
-/
theorem funkHecke_fin_three_sq_witness (x : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :
    (∫ y : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1,
        ⟪(x : EuclideanSpace ℝ (Fin 3)), (y : EuclideanSpace ℝ (Fin 3))⟫ ^ 2
        ∂(volume : Measure (EuclideanSpace ℝ (Fin 3))).toSphere = (4 / 3 : ℝ) * Real.pi) ∧
      (∫ t in (-1 : ℝ)..1, t ^ 2 * (1 - t ^ 2) ^ (((3 : ℝ) - 3) / 2) = (2 / 3 : ℝ)) := by
  have hFH := integral_toSphere_inner_of_continuousOn (by omega : 2 ≤ 3) x
    (φ := fun t : ℝ ↦ t ^ 2) (by fun_prop : Continuous (fun t : ℝ ↦ t ^ 2)).continuousOn
  have h1d : ∫ t in (-1 : ℝ)..1, t ^ 2 * (1 - t ^ 2) ^ (((3 : ℝ) - 3) / 2) = (2 / 3 : ℝ) := by
    rw [show (fun t : ℝ ↦ t ^ 2 * (1 - t ^ 2) ^ (((3 : ℝ) - 3) / 2)) = fun t ↦ t ^ 2 by
      ext t; rw [show ((3 : ℝ) - 3) / 2 = 0 by norm_num, Real.rpow_zero, mul_one], integral_pow]
    norm_num
  rw [show ∫ t in (-1 : ℝ)..1, t ^ 2 * (1 - t ^ 2) ^ (((3 : ℕ) - 3 : ℝ) / 2) = (2 / 3 : ℝ) by
      simpa using h1d, show (3 - 1 : ℕ) = 2 by rfl, toSphere_real_univ_fin_two] at hFH
  exact ⟨by linarith, h1d⟩

end FunkHeckeSphere

end MeasureTheory

end
