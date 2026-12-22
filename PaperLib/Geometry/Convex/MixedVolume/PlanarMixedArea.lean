module

public import PaperLib.Geometry.Convex.Blaschke
public import PaperLib.Geometry.Convex.SupportFunction
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

import PaperLib.MeasureTheory.Measure.HaarBrunnMinkowski
import Mathlib.MeasureTheory.Measure.Continuity
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import TauCeti.Analysis.Convex.Measure

/-!
# Planar Mixed Area, Unit Directions, Cauchy Perimeter, and Continuity

This module develops convex-body translation (`ConvexBody.translateBody`), planar mixed area
(`ConvexBody.planarMixedVolume`), unit-circle direction parametrization (`ConvexBody.planarDir`),
planar Cauchy perimeter (`ConvexBody.cauchyPerimeter`), and Hausdorff-metric continuity of area,
mixed area, and Cauchy perimeter on `ConvexBody (EuclideanSpace ℝ (Fin 2))` under standard Lean
axioms.

## Main declarations

- `ConvexBody.translateBody`, `ConvexBody.translateBody_def`, `ConvexBody.coe_translateBody`,
  `ConvexBody.mem_translateBody`: translation of a convex body `K` by a vector `v` without orphan
  typeclass instances.
- `ConvexBody.planarMixedVolume`, `ConvexBody.planarMixedVolume_def`,
  `ConvexBody.planarMixedVolume_comm`, `ConvexBody.planarMixedVolume_self`,
  `ConvexBody.planarMixedVolume_zero_left`, `ConvexBody.planarMixedVolume_zero_right`,
  `ConvexBody.planarMixedVolume_translateBody_left`,
  `ConvexBody.planarMixedVolume_translateBody_right`,
  `ConvexBody.planarMixedVolume_closedBall_self`, `ConvexBody.planarMixedVolume_nonneg`,
  `ConvexBody.planarMixedVolume_aleksandrovFenchel`: symmetric planar mixed area via polarization
  of `volume.real`, symmetry, scaling/translation/disk evaluations, nonnegativity, and the planar
  Aleksandrov–Fenchel (Minkowski) inequality.
- `ConvexBody.planarDir`, `ConvexBody.planarDir_def`, `ConvexBody.planarDir_apply_zero`,
  `ConvexBody.planarDir_apply_one`, `ConvexBody.continuous_planarDir`,
  `ConvexBody.planarDir_add_two_pi`, `ConvexBody.planarDir_add_pi`, `ConvexBody.norm_planarDir`,
  `ConvexBody.exists_planarDir_of_norm_eq_one`: planar unit-direction parameterization.
- `ConvexBody.continuous_innerSupportFun_planar`, `ConvexBody.innerSupportFun_translateBody`,
  `ConvexBody.abs_supportFun_sub_le_dist`: continuity, translation, and Hausdorff stability of
  support functions.
- `ConvexBody.cauchyPerimeter`, `ConvexBody.cauchyPerimeter_def`,
  `ConvexBody.cauchyPerimeter_eq_half_integral_width`, `ConvexBody.cauchyPerimeter_nonneg`,
  `ConvexBody.cauchyPerimeter_zero`, `ConvexBody.cauchyPerimeter_translateBody`,
  `ConvexBody.cauchyPerimeter_add`, `ConvexBody.cauchyPerimeter_smul`,
  `ConvexBody.cauchyPerimeter_closedBall`: planar Cauchy perimeter integral and Minkowski linearity.
- `ConvexBody.continuous_measureReal_convexBody`, `ConvexBody.continuous_planarMixedVolume`,
  `ConvexBody.continuous_cauchyPerimeter`: Hausdorff continuity of planar area, mixed area, and
  Cauchy perimeter.

## References

* Daoji Huang, June Huh, Daniel Soskin, Botong Wang, *Bounded ratios for Lorentzian matrices*,
  arXiv:2510.25030 (2025) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Filter MeasureTheory Metric Module Set
open scoped ENNReal Pointwise RealInnerProductSpace Topology

namespace ConvexBody

local notation "E₂" => EuclideanSpace ℝ (Fin 2)

/-! ### 0. Convex-Body Translation -/

/-- Translate a convex body `K : ConvexBody V` by a vector `v : V`, producing `v +ᵥ K`. -/
def translateBody {V : Type*} [TopologicalSpace V] [AddCommGroup V] [Module ℝ V]
    [ContinuousVAdd V V] (v : V) (K : ConvexBody V) : ConvexBody V where
  carrier := v +ᵥ (K : Set V)
  convex' := K.convex.translate v
  isCompact' := K.isCompact.vadd v
  nonempty' := K.nonempty.vadd_set

/-- Definitional unfolding of `ConvexBody.translateBody`. -/
theorem translateBody_def {V : Type*} [TopologicalSpace V] [AddCommGroup V] [Module ℝ V]
    [ContinuousVAdd V V] (v : V) (K : ConvexBody V) :
    K.translateBody v =
      ⟨v +ᵥ (K : Set V), K.convex.translate v, K.isCompact.vadd v, K.nonempty.vadd_set⟩ :=
  (rfl)

/-- Underlying carrier set of `ConvexBody.translateBody`. -/
@[simp]
theorem coe_translateBody {V : Type*} [TopologicalSpace V] [AddCommGroup V] [Module ℝ V]
    [ContinuousVAdd V V] (v : V) (K : ConvexBody V) :
    (K.translateBody v : Set V) = v +ᵥ (K : Set V) :=
  (rfl)

/-- Membership criterion for `ConvexBody.translateBody`. -/
@[simp]
theorem mem_translateBody {V : Type*} [TopologicalSpace V] [AddCommGroup V] [Module ℝ V]
    [ContinuousVAdd V V] {v : V} {K : ConvexBody V} {x : V} :
    x ∈ K.translateBody v ↔ x - v ∈ K := by
  rw [← SetLike.mem_coe, coe_translateBody, Set.mem_vadd_set]
  exact ⟨fun ⟨y, hy, hyx⟩ ↦ (show x - v = y by rw [← hyx, vadd_eq_add]; abel) ▸ hy,
    fun hx ↦ ⟨x - v, hx, by rw [vadd_eq_add]; abel⟩⟩

/-! ### 1. Planar Mixed Volume and Brunn–Minkowski / Aleksandrov–Fenchel -/

private lemma add_self_eq_two_smul {V : Type*} [TopologicalSpace V] [AddCommGroup V] [Module ℝ V]
    [T2Space V] [IsTopologicalAddGroup V] [ContinuousSMul ℝ V] [LocallyConvexSpace ℝ V]
    (K : ConvexBody V) : K + K = (2 : ℝ) • K := by
  refine eq_iff_supportFun_eq.mpr ?_
  ext f
  rw [supportFun_add, supportFun_smul_eq_mul_of_nonneg (by positivity)]
  ring

private lemma translateBody_add_eq {V : Type*} [TopologicalSpace V] [AddCommGroup V] [Module ℝ V]
    [ContinuousVAdd V V] [ContinuousAdd V] (v : V) (K L : ConvexBody V) :
    K.translateBody v + L = (K + L).translateBody v := by
  apply ConvexBody.ext
  ext x
  simp only [coe_add, coe_translateBody, Set.mem_add, Set.mem_vadd_set, vadd_eq_add]
  exact ⟨by rintro ⟨_, ⟨a, ha, rfl⟩, b, hb, h⟩; exact ⟨a + b, ⟨a, ha, b, hb, rfl⟩,
      by rw [← h]; abel⟩,
    by rintro ⟨_, ⟨a, ha, b, hb, rfl⟩, h⟩; exact ⟨v + a, ⟨a, ha, rfl⟩, b, hb,
      by rw [← h]; abel⟩⟩

/-- The planar mixed volume (mixed area) of two planar convex bodies `K` and `L`, defined by
polarization of `volume.real`. -/
def planarMixedVolume (K L : ConvexBody E₂) : ℝ :=
  (1 / 2 : ℝ) *
    (volume.real ((K + L : ConvexBody E₂) : Set E₂) - volume.real (K : Set E₂) -
      volume.real (L : Set E₂))

/-- Definitional unfolding of `ConvexBody.planarMixedVolume`. -/
theorem planarMixedVolume_def (K L : ConvexBody E₂) :
    planarMixedVolume K L =
      (1 / 2 : ℝ) *
        (volume.real ((K + L : ConvexBody E₂) : Set E₂) - volume.real (K : Set E₂) -
          volume.real (L : Set E₂)) :=
  (rfl)

/-- Symmetry of `ConvexBody.planarMixedVolume`. -/
theorem planarMixedVolume_comm (K L : ConvexBody E₂) :
    planarMixedVolume K L = planarMixedVolume L K := by
  rw [planarMixedVolume_def, planarMixedVolume_def, add_comm K L]
  ring

/-- The diagonal planar mixed volume `planarMixedVolume K K` equals `volume.real (K : Set E₂)`. -/
@[simp]
theorem planarMixedVolume_self (K : ConvexBody E₂) :
    planarMixedVolume K K = volume.real (K : Set E₂) := by
  rw [planarMixedVolume_def, add_self_eq_two_smul, coe_smul, measureReal_def]
  have hvol : volume ((2 : ℝ) • (K : Set E₂)) =
      ENNReal.ofReal ((2 : ℝ) ^ 2) * volume (K : Set E₂) := by
    have h := Measure.addHaar_smul_of_nonneg (μ := volume) (r := (2 : ℝ)) (by positivity)
      (K : Set E₂)
    rwa [finrank_euclideanSpace_fin] at h
  rw [hvol, ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity), ← measureReal_def]
  ring

/-- Planar mixed volume with the zero body `{0}` on the left vanishes. -/
@[simp]
theorem planarMixedVolume_zero_left (K : ConvexBody E₂) : planarMixedVolume 0 K = 0 := by
  rw [planarMixedVolume_def, zero_add, coe_zero]
  have h0 : volume.real ((0 : Set E₂)) = 0 := by
    change volume.real ({(0 : E₂)} : Set E₂) = 0
    rw [measureReal_def, measure_singleton, ENNReal.toReal_zero]
  rw [h0]
  ring

/-- Planar mixed volume with the zero body `{0}` on the right vanishes. -/
@[simp]
theorem planarMixedVolume_zero_right (K : ConvexBody E₂) : planarMixedVolume K 0 = 0 := by
  rw [planarMixedVolume_comm, planarMixedVolume_zero_left]

/-- Translation invariance of `ConvexBody.planarMixedVolume` in the left argument. -/
@[simp]
theorem planarMixedVolume_translateBody_left (v : E₂) (K L : ConvexBody E₂) :
    planarMixedVolume (K.translateBody v) L = planarMixedVolume K L := by
  simp only [planarMixedVolume_def, translateBody_add_eq, coe_translateBody, measureReal_def,
    measure_vadd]

/-- Translation invariance of `ConvexBody.planarMixedVolume` in the right argument. -/
@[simp]
theorem planarMixedVolume_translateBody_right (v : E₂) (K L : ConvexBody E₂) :
    planarMixedVolume K (L.translateBody v) = planarMixedVolume K L := by
  rw [planarMixedVolume_comm, planarMixedVolume_translateBody_left, planarMixedVolume_comm]

/-- The diagonal planar mixed volume of a closed disk of radius `r ≥ 0` is `π * r ^ 2`. -/
theorem planarMixedVolume_closedBall_self (x₀ : E₂) {r : ℝ} (hr : 0 ≤ r) :
    planarMixedVolume (closedBall x₀ r hr) (closedBall x₀ r hr) = Real.pi * r ^ 2 := by
  rw [planarMixedVolume_self, coe_closedBall, measureReal_def,
    EuclideanSpace.volume_closedBall_fin_two, ENNReal.toReal_mul, ENNReal.toReal_pow,
    ENNReal.toReal_ofReal hr, ENNReal.toReal_ofReal Real.pi_nonneg]
  ring

private lemma sqrt_area_mul_sqrt_area_le_planarMixedVolume (K L : ConvexBody E₂) :
    Real.sqrt (volume.real (K : Set E₂) * volume.real (L : Set E₂)) ≤ planarMixedVolume K L := by
  have hfinK : volume (K : Set E₂) ≠ ⊤ := K.isCompact.measure_lt_top.ne
  have hfinL : volume (L : Set E₂) ≠ ⊤ := L.isCompact.measure_lt_top.ne
  have hfinKL : volume ((K + L : ConvexBody E₂) : Set E₂) ≠ ⊤ :=
    (K + L).isCompact.measure_lt_top.ne
  have hbm := Measure.addHaar_rpow_add_rpow_le (volume : Measure E₂)
    (by rw [finrank_euclideanSpace_fin]; norm_num) K.nonempty
    K.isCompact.measurableSet.nullMeasurableSet L.nonempty
    L.isCompact.measurableSet.nullMeasurableSet
  rw [finrank_euclideanSpace_fin] at hbm
  have hsum : (K : Set E₂) + (L : Set E₂) = ((K + L : ConvexBody E₂) : Set E₂) := (coe_add K L).symm
  rw [hsum] at hbm
  have hbm' : volume.real (K : Set E₂) ^ (2⁻¹ : ℝ) + volume.real (L : Set E₂) ^ (2⁻¹ : ℝ) ≤
      volume.real ((K + L : ConvexBody E₂) : Set E₂) ^ (2⁻¹ : ℝ) := by
    have hto := ENNReal.toReal_mono (ENNReal.rpow_ne_top_of_nonneg (by positivity) hfinKL) hbm
    rw [ENNReal.toReal_add (ENNReal.rpow_ne_top_of_nonneg (by positivity) hfinK)
        (ENNReal.rpow_ne_top_of_nonneg (by positivity) hfinL),
      ← ENNReal.toReal_rpow, ← ENNReal.toReal_rpow, ← ENNReal.toReal_rpow,
      ← measureReal_def, ← measureReal_def, ← measureReal_def] at hto
    exact hto
  rw [show (2⁻¹ : ℝ) = 1 / 2 by norm_num, ← Real.sqrt_eq_rpow, ← Real.sqrt_eq_rpow,
    ← Real.sqrt_eq_rpow] at hbm'
  have hsq : (Real.sqrt (volume.real (K : Set E₂)) + Real.sqrt (volume.real (L : Set E₂))) ^ 2 ≤
      Real.sqrt (volume.real ((K + L : ConvexBody E₂) : Set E₂)) ^ 2 := by
    nlinarith [Real.sqrt_nonneg (volume.real (K : Set E₂)),
      Real.sqrt_nonneg (volume.real (L : Set E₂)),
      Real.sqrt_nonneg (volume.real ((K + L : ConvexBody E₂) : Set E₂))]
  rw [Real.sq_sqrt measureReal_nonneg, add_sq, Real.sq_sqrt measureReal_nonneg,
    Real.sq_sqrt measureReal_nonneg] at hsq
  rw [planarMixedVolume_def, Real.sqrt_mul measureReal_nonneg]
  linarith

/-- Nonnegativity of `ConvexBody.planarMixedVolume` for any two planar convex bodies. -/
theorem planarMixedVolume_nonneg (K L : ConvexBody E₂) : 0 ≤ planarMixedVolume K L :=
  (Real.sqrt_nonneg _).trans (sqrt_area_mul_sqrt_area_le_planarMixedVolume K L)

/-- **Planar Aleksandrov–Fenchel (Minkowski) inequality**:
`planarMixedVolume K K * planarMixedVolume L L ≤ planarMixedVolume K L ^ 2`. -/
theorem planarMixedVolume_aleksandrovFenchel (K L : ConvexBody E₂) :
    planarMixedVolume K K * planarMixedVolume L L ≤ planarMixedVolume K L ^ 2 := by
  have h := sqrt_area_mul_sqrt_area_le_planarMixedVolume K L
  have hsq := pow_le_pow_left₀ (Real.sqrt_nonneg _) h 2
  rw [Real.sq_sqrt (mul_nonneg measureReal_nonneg measureReal_nonneg)] at hsq
  simpa only [planarMixedVolume_self] using hsq

/-! ### 2. Planar Directions, Cauchy Perimeter, and Continuity -/

/-- The planar unit vector `u(θ) = (cos θ, sin θ)` in `EuclideanSpace ℝ (Fin 2)`. -/
def planarDir (θ : ℝ) : E₂ := WithLp.toLp 2 ![Real.cos θ, Real.sin θ]

/-- Definitional unfolding of `ConvexBody.planarDir`. -/
theorem planarDir_def (θ : ℝ) : planarDir θ = WithLp.toLp 2 ![Real.cos θ, Real.sin θ] := (rfl)

/-- The zeroth coordinate of `planarDir θ` is `Real.cos θ`. -/
@[simp]
theorem planarDir_apply_zero (θ : ℝ) : planarDir θ 0 = Real.cos θ := by rw [planarDir_def]; rfl

/-- The first coordinate of `planarDir θ` is `Real.sin θ`. -/
@[simp]
theorem planarDir_apply_one (θ : ℝ) : planarDir θ 1 = Real.sin θ := by rw [planarDir_def]; rfl

/-- Continuity of the planar unit direction map `θ ↦ planarDir θ`. -/
theorem continuous_planarDir : Continuous planarDir := by
  have heq : planarDir =
      fun θ : ℝ ↦ (EuclideanSpace.equiv (Fin 2) ℝ).symm ![Real.cos θ, Real.sin θ] := by
    ext θ i
    fin_cases i <;> simp
  rw [heq]
  refine (EuclideanSpace.equiv (Fin 2) ℝ).symm.continuous.comp (continuous_pi_iff.mpr fun i ↦ ?_)
  fin_cases i <;> [exact Real.continuous_cos; exact Real.continuous_sin]

/-- `2π`-periodicity of `ConvexBody.planarDir`. -/
theorem planarDir_add_two_pi (θ : ℝ) : planarDir (θ + 2 * Real.pi) = planarDir θ := by
  ext i
  fin_cases i
  · change planarDir (θ + 2 * Real.pi) 0 = planarDir θ 0
    rw [planarDir_apply_zero, planarDir_apply_zero, Real.cos_add_two_pi]
  · change planarDir (θ + 2 * Real.pi) 1 = planarDir θ 1
    rw [planarDir_apply_one, planarDir_apply_one, Real.sin_add_two_pi]

/-- Half-period antipodality `planarDir (θ + π) = -planarDir θ`. -/
theorem planarDir_add_pi (θ : ℝ) : planarDir (θ + Real.pi) = -planarDir θ := by
  ext i
  fin_cases i
  · change planarDir (θ + Real.pi) 0 = (-planarDir θ) 0
    rw [PiLp.neg_apply, planarDir_apply_zero, planarDir_apply_zero, Real.cos_add_pi]
  · change planarDir (θ + Real.pi) 1 = (-planarDir θ) 1
    rw [PiLp.neg_apply, planarDir_apply_one, planarDir_apply_one, Real.sin_add_pi]

/-- Every `planarDir θ` is a unit vector in `EuclideanSpace ℝ (Fin 2)`. -/
@[simp]
theorem norm_planarDir (θ : ℝ) : ‖planarDir θ‖ = 1 := by
  have hsq : ‖planarDir θ‖ ^ 2 = 1 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    simp only [Fin.isValue, planarDir_apply_zero, Real.norm_eq_abs, sq_abs, planarDir_apply_one,
      Real.cos_sq_add_sin_sq]
  nlinarith [norm_nonneg (planarDir θ)]

/-- Every unit vector `u` in `EuclideanSpace ℝ (Fin 2)` has the form `planarDir θ`. -/
theorem exists_planarDir_of_norm_eq_one {u : E₂} (hu : ‖u‖ = 1) : ∃ θ : ℝ, planarDir θ = u := by
  let z : ℂ := ⟨u 0, u 1⟩
  have hns : Complex.normSq z = 1 := by
    have h := EuclideanSpace.norm_sq_eq u
    rw [hu, one_pow, Fin.sum_univ_two] at h
    simp only [Real.norm_eq_abs, sq_abs] at h
    rw [Complex.normSq_apply, ← sq, ← sq]
    exact h.symm
  have hznorm : ‖z‖ = 1 := by
    have h1 : ‖z‖ ^ 2 = 1 := by rw [Complex.sq_norm]; exact hns
    nlinarith [norm_nonneg z]
  have hz0 : z ≠ 0 := fun h0 ↦ by rw [h0, norm_zero] at hznorm; norm_num at hznorm
  refine ⟨z.arg, ?_⟩
  ext i
  fin_cases i
  · change planarDir z.arg 0 = u 0
    rw [planarDir_apply_zero, Complex.cos_arg hz0, hznorm, div_one]
  · change planarDir z.arg 1 = u 1
    rw [planarDir_apply_one, Complex.sin_arg, hznorm, div_one]

/-- Continuity of the inner-product support function `u ↦ K.innerSupportFun u` on
`EuclideanSpace ℝ (Fin 2)`. -/
theorem continuous_innerSupportFun_planar (K : ConvexBody E₂) : Continuous K.innerSupportFun := by
  have hlip : LipschitzWith ⟨sSup ((‖·‖) '' (K : Set E₂)), K.sSup_norm_image_nonneg⟩
      K.supportFun := LipschitzWith.of_dist_le_mul fun f g ↦ by
    rw [Real.dist_eq, dist_eq_norm]; exact K.abs_supportFun_sub_le f g
  exact (funext K.innerSupportFun_eq_supportFun_toDual) ▸
    hlip.continuous.comp (InnerProductSpace.toDual ℝ E₂).continuous

/-- Translating a convex body by `v` adds `⟪v, u⟫` to its inner support function. -/
@[simp]
theorem innerSupportFun_translateBody {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (v : E) (K : ConvexBody E) (u : E) :
    (K.translateBody v).innerSupportFun u = ⟪v, u⟫ + K.innerSupportFun u := by
  refine le_antisymm ?_ ?_
  · refine (K.translateBody v).innerSupportFun_le_iff.mpr fun y hy ↦ ?_
    rw [← SetLike.mem_coe, coe_translateBody] at hy
    obtain ⟨x, hx, rfl⟩ := Set.mem_vadd_set.mp hy
    rw [vadd_eq_add, inner_add_left]
    exact add_le_add le_rfl (K.inner_le_innerSupportFun u hx)
  · obtain ⟨x₀, hx₀, hval⟩ := K.exists_mem_inner_eq_innerSupportFun u
    rw [← hval, ← inner_add_left]
    refine (K.translateBody v).inner_le_innerSupportFun u ?_
    rw [← SetLike.mem_coe, coe_translateBody]
    exact Set.mem_vadd_set.mpr ⟨x₀, hx₀, vadd_eq_add v x₀⟩

private lemma innerSupportFun_add (K L : ConvexBody E₂) (u : E₂) :
    (K + L).innerSupportFun u = K.innerSupportFun u + L.innerSupportFun u := by
  rw [innerSupportFun_eq_supportFun_toDual, supportFun_add,
    ← innerSupportFun_eq_supportFun_toDual, ← innerSupportFun_eq_supportFun_toDual]

private lemma innerSupportFun_smul_eq_mul_of_nonneg {c : ℝ} (hc : 0 ≤ c) (K : ConvexBody E₂)
    (u : E₂) : (c • K).innerSupportFun u = c * K.innerSupportFun u := by
  rw [innerSupportFun_eq_supportFun_toDual, supportFun_smul_eq_mul_of_nonneg hc,
    ← innerSupportFun_eq_supportFun_toDual]

/-- The planar Cauchy perimeter of `K`, defined by integrating the support function over angles
`0 ≤ θ ≤ 2 * π`. -/
def cauchyPerimeter (K : ConvexBody E₂) : ℝ :=
  ∫ θ in (0 : ℝ)..(2 * Real.pi), K.innerSupportFun (planarDir θ)

/-- Definitional unfolding of `ConvexBody.cauchyPerimeter`. -/
theorem cauchyPerimeter_def (K : ConvexBody E₂) :
    K.cauchyPerimeter = ∫ θ in (0 : ℝ)..(2 * Real.pi), K.innerSupportFun (planarDir θ) :=
  (rfl)

/-- Half-width integral representation of `ConvexBody.cauchyPerimeter`. -/
theorem cauchyPerimeter_eq_half_integral_width (K : ConvexBody E₂) :
    K.cauchyPerimeter =
      (1 / 2 : ℝ) * ∫ θ in (0 : ℝ)..(2 * Real.pi),
        K.width (InnerProductSpace.toDual ℝ E₂ (planarDir θ)) := by
  let f : ℝ → ℝ := fun θ ↦ K.innerSupportFun (planarDir θ)
  have hf_cont : Continuous f := (continuous_innerSupportFun_planar K).comp continuous_planarDir
  have hf_per : Function.Periodic f (2 * Real.pi) := fun θ ↦ by
    dsimp [f]
    rw [planarDir_add_two_pi]
  have hshift : ∫ θ in (0 : ℝ)..(2 * Real.pi), f (θ + Real.pi) =
      ∫ θ in (0 : ℝ)..(2 * Real.pi), f θ := by
    have hper_eq := hf_per.intervalIntegral_add_eq Real.pi 0
    rw [zero_add] at hper_eq
    rw [intervalIntegral.integral_comp_add_right f Real.pi, zero_add,
      add_comm (2 * Real.pi) Real.pi, hper_eq]
  have hw : (fun θ : ℝ ↦ K.width (InnerProductSpace.toDual ℝ E₂ (planarDir θ))) =
      fun θ : ℝ ↦ f θ + f (θ + Real.pi) := by
    ext θ
    rw [width_def, ← map_neg, ← innerSupportFun_eq_supportFun_toDual,
      ← innerSupportFun_eq_supportFun_toDual]
    dsimp [f]
    rw [planarDir_add_pi]
  have h1 : IntervalIntegrable f volume 0 (2 * Real.pi) := hf_cont.intervalIntegrable 0 _
  have h2 : IntervalIntegrable (fun θ ↦ f (θ + Real.pi)) volume 0 (2 * Real.pi) :=
    (hf_cont.comp (continuous_id.add continuous_const)).intervalIntegrable 0 _
  rw [hw, intervalIntegral.integral_add h1 h2, hshift, ← cauchyPerimeter_def]
  ring

/-- Planar Cauchy perimeter is nonnegative for every convex body. -/
theorem cauchyPerimeter_nonneg (K : ConvexBody E₂) : 0 ≤ K.cauchyPerimeter := by
  rw [cauchyPerimeter_eq_half_integral_width]
  exact mul_nonneg (by positivity)
    (intervalIntegral.integral_nonneg (by positivity) fun θ _ ↦ K.width_nonneg _)

/-- The zero convex body `{0}` has zero Cauchy perimeter. -/
@[simp]
theorem cauchyPerimeter_zero : (0 : ConvexBody E₂).cauchyPerimeter = 0 := by
  rw [cauchyPerimeter_def]
  simp_rw [innerSupportFun_eq_supportFun_toDual, supportFun_zero]
  exact intervalIntegral.integral_zero

/-- Translation invariance of `ConvexBody.cauchyPerimeter`. -/
@[simp]
theorem cauchyPerimeter_translateBody (v : E₂) (K : ConvexBody E₂) :
    (K.translateBody v).cauchyPerimeter = K.cauchyPerimeter := by
  have hfn : (fun θ : ℝ ↦ (K.translateBody v).innerSupportFun (planarDir θ)) =
      fun θ ↦ (v 0 * Real.cos θ + v 1 * Real.sin θ) + K.innerSupportFun (planarDir θ) := by
    ext θ
    rw [innerSupportFun_translateBody, EuclideanSpace.inner_eq_star_dotProduct, dotProduct,
      Fin.sum_univ_two]
    simp [mul_comm]
  have hcos : ∫ θ in (0 : ℝ)..(2 * Real.pi), v 0 * Real.cos θ = 0 := by
    rw [intervalIntegral.integral_const_mul, integral_cos, Real.sin_two_pi, Real.sin_zero,
      sub_self, mul_zero]
  have hsin : ∫ θ in (0 : ℝ)..(2 * Real.pi), v 1 * Real.sin θ = 0 := by
    rw [intervalIntegral.integral_const_mul, integral_sin, Real.cos_zero, Real.cos_two_pi,
      sub_self, mul_zero]
  have hlin : ∫ θ in (0 : ℝ)..(2 * Real.pi), (v 0 * Real.cos θ + v 1 * Real.sin θ) = 0 := by
    rw [intervalIntegral.integral_add (Continuous.intervalIntegrable (by fun_prop) 0 _)
      (Continuous.intervalIntegrable (by fun_prop) 0 _), hcos, hsin, add_zero]
  have h1 : IntervalIntegrable (fun θ ↦ v 0 * Real.cos θ + v 1 * Real.sin θ) volume 0
      (2 * Real.pi) := Continuous.intervalIntegrable (by fun_prop) 0 _
  have h2 : IntervalIntegrable (fun θ ↦ K.innerSupportFun (planarDir θ)) volume 0
      (2 * Real.pi) :=
        ((continuous_innerSupportFun_planar K).comp continuous_planarDir).intervalIntegrable 0 _
  rw [cauchyPerimeter_def, hfn, intervalIntegral.integral_add h1 h2, hlin, zero_add,
    ← cauchyPerimeter_def]

/-- Minkowski additivity of `ConvexBody.cauchyPerimeter`. -/
@[simp]
theorem cauchyPerimeter_add (K L : ConvexBody E₂) :
    (K + L).cauchyPerimeter = K.cauchyPerimeter + L.cauchyPerimeter := by
  have h1 : IntervalIntegrable (fun θ ↦ K.innerSupportFun (planarDir θ)) volume 0
      (2 * Real.pi) :=
        ((continuous_innerSupportFun_planar K).comp continuous_planarDir).intervalIntegrable 0 _
  have h2 : IntervalIntegrable (fun θ ↦ L.innerSupportFun (planarDir θ)) volume 0
      (2 * Real.pi) :=
        ((continuous_innerSupportFun_planar L).comp continuous_planarDir).intervalIntegrable 0 _
  rw [cauchyPerimeter_def, cauchyPerimeter_def, cauchyPerimeter_def]
  simp_rw [innerSupportFun_add]
  exact intervalIntegral.integral_add h1 h2

/-- Positive homogeneity of `ConvexBody.cauchyPerimeter` for `0 ≤ c`. -/
theorem cauchyPerimeter_smul {c : ℝ} (hc : 0 ≤ c) (K : ConvexBody E₂) :
    (c • K).cauchyPerimeter = c * K.cauchyPerimeter := by
  simp only [cauchyPerimeter_def, innerSupportFun_smul_eq_mul_of_nonneg hc,
    intervalIntegral.integral_const_mul]

/-- The Cauchy perimeter of a closed disk of radius `r ≥ 0` is `2 * π * r`. -/
@[simp]
theorem cauchyPerimeter_closedBall (x₀ : E₂) {r : ℝ} (hr : 0 ≤ r) :
    (closedBall x₀ r hr).cauchyPerimeter = 2 * Real.pi * r := by
  rw [cauchyPerimeter_eq_half_integral_width]
  have hw : (fun θ : ℝ ↦ (closedBall x₀ r hr).width (InnerProductSpace.toDual ℝ E₂ (planarDir θ))) =
      fun _ ↦ 2 * r := by
    ext θ; rw [width_closedBall, LinearIsometryEquiv.norm_map, norm_planarDir, mul_one]
  rw [hw, intervalIntegral.integral_const, sub_zero, smul_eq_mul]
  ring

/-- Uniform bound on support-function differences on the dual unit ball by Hausdorff distance. -/
theorem abs_supportFun_sub_le_dist {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (K L : ConvexBody V) {f : StrongDual ℝ V} (hf : ‖f‖ ≤ 1) :
    |K.supportFun f - L.supportFun f| ≤ dist K L := by
  have hmem : f ∈ Metric.closedBall (0 : StrongDual ℝ V) 1 := mem_closedBall_zero_iff.mpr hf
  have h1 : |K.radstromEmbedding ⟨f, hmem⟩ - L.radstromEmbedding ⟨f, hmem⟩| ≤
      dist K.radstromEmbedding L.radstromEmbedding := by
    rw [← Real.dist_eq]; exact BoundedContinuousFunction.dist_coe_le_dist _
  simpa only [radstromEmbedding_apply, isometry_radstromEmbedding.dist_eq] using h1

private lemma le_add_smul_closedBall_of_dist_le {K L : ConvexBody E₂} {δ : ℝ} (hδ : 0 ≤ δ)
    (hKL : dist K L ≤ δ) : L ≤ K + δ • closedBall (0 : E₂) 1 zero_le_one := by
  refine le_iff_forall_supportFun_le.mpr fun f ↦ ?_
  rw [supportFun_add, supportFun_smul_eq_mul_of_nonneg hδ, supportFun_closedBall,
    map_zero, zero_add, one_mul]
  by_cases hf : f = 0
  · simp [hf]
  · have hfn : 0 < ‖f‖ := norm_pos_iff.mpr hf
    let g : StrongDual ℝ E₂ := ‖f‖⁻¹ • f
    have hg : ‖g‖ ≤ 1 := by
      rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_norm, inv_mul_cancel₀ hfn.ne']
    have hdiff : L.supportFun g - K.supportFun g ≤ δ := by
      have h := (le_abs_self _).trans (abs_supportFun_sub_le_dist L K hg)
      rw [dist_comm] at h; exact h.trans hKL
    have hf_eq : f = ‖f‖ • g := by simp [g, smul_smul, mul_inv_cancel₀ hfn.ne']
    have hL : L.supportFun f = ‖f‖ * L.supportFun g := by
      conv_lhs => rw [hf_eq]; exact L.supportFun_smul_of_nonneg g hfn.le
    have hK : K.supportFun f = ‖f‖ * K.supportFun g := by
      conv_lhs => rw [hf_eq]; exact K.supportFun_smul_of_nonneg g hfn.le
    rw [hL, hK]; nlinarith [norm_nonneg f]

private lemma dist_translateBody_translateBody (v : E₂) (K L : ConvexBody E₂) :
    dist (K.translateBody v) (L.translateBody v) = dist K L := by
  rw [← hausdorffDist_coe, coe_translateBody, coe_translateBody]
  have h1 : v +ᵥ (K : Set E₂) = (v + ·) '' (K : Set E₂) := by
    ext x; simp only [Set.mem_vadd_set, vadd_eq_add, Set.mem_image, SetLike.mem_coe]
  have h2 : v +ᵥ (L : Set E₂) = (v + ·) '' (L : Set E₂) := by
    ext x; simp only [Set.mem_vadd_set, vadd_eq_add, Set.mem_image, SetLike.mem_coe]
  rw [h1, h2, hausdorffDist_image (isometry_add_left v), hausdorffDist_coe]

private lemma iInter_add_inv_succ_smul_closedBall (K : ConvexBody E₂) :
    ⋂ k : ℕ, ((K + ((k : ℝ) + 1)⁻¹ • closedBall (0 : E₂) 1 zero_le_one : ConvexBody E₂) :
      Set E₂) = (K : Set E₂) := by
  ext x
  simp only [Set.mem_iInter, coe_add, coe_smul, coe_closedBall, Set.mem_add, Set.mem_smul_set,
    Metric.mem_closedBall, dist_zero_right]
  refine ⟨fun hx ↦ ?_, fun hx k ↦ ⟨x, hx, 0, ⟨0, by norm_num, smul_zero _⟩, add_zero x⟩⟩
  rw [← K.isClosed.closure_eq, Metric.mem_closure_iff]
  intro ε hε
  obtain ⟨k, hk⟩ := exists_nat_one_div_lt hε
  obtain ⟨y, hy, _, ⟨z, hz, rfl⟩, rfl⟩ := hx k
  refine ⟨y, hy, ?_⟩
  rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg (by positivity)]
  calc ((k : ℝ) + 1)⁻¹ * ‖z‖ ≤ ((k : ℝ) + 1)⁻¹ * 1 := mul_le_mul_of_nonneg_left hz (by positivity)
    _ = 1 / ((k : ℝ) + 1) := by ring
    _ < ε := hk

/-- Planar Lebesgue area `volume.real (K : Set _)` is continuous on `ConvexBody (ℝ²)` with respect
to the Hausdorff metric. -/
theorem continuous_measureReal_convexBody :
    Continuous fun K : ConvexBody E₂ ↦ (volume : Measure E₂).real (K : Set E₂) := by
  rw [Metric.continuous_iff]
  intro K η hη
  let B : ConvexBody E₂ := closedBall 0 1 zero_le_one
  let Kseq : ℕ → ConvexBody E₂ := fun k ↦ K + ((k : ℝ) + 1)⁻¹ • B
  have hanti : Antitone fun k : ℕ ↦ (Kseq k : Set E₂) := fun a b hab ↦ by
    change Kseq b ≤ Kseq a
    refine le_iff_forall_supportFun_le.mpr fun f ↦ ?_
    change (K + ((b : ℝ) + 1)⁻¹ • B).supportFun f ≤ (K + ((a : ℝ) + 1)⁻¹ • B).supportFun f
    dsimp only [B]
    rw [supportFun_add, supportFun_add, supportFun_smul_eq_mul_of_nonneg (by positivity),
      supportFun_smul_eq_mul_of_nonneg (by positivity), supportFun_closedBall, map_zero,
      zero_add, one_mul]
    have hle : ((b : ℝ) + 1)⁻¹ ≤ ((a : ℝ) + 1)⁻¹ := by gcongr
    nlinarith [norm_nonneg f]
  have htend_vol : Tendsto (fun k : ℕ ↦ volume (Kseq k : Set E₂)) atTop
      (𝓝 (volume (K : Set E₂))) := by
    rw [← iInter_add_inv_succ_smul_closedBall K]
    exact tendsto_measure_iInter_atTop
      (fun k ↦ (Kseq k).isCompact.measurableSet.nullMeasurableSet)
      hanti ⟨0, (Kseq 0).isCompact.measure_lt_top.ne⟩
  have htend_real : Tendsto (fun k : ℕ ↦ volume.real (Kseq k : Set E₂)) atTop
      (𝓝 (volume.real (K : Set E₂))) :=
    (ENNReal.tendsto_toReal K.isCompact.measure_lt_top.ne).comp htend_vol
  obtain ⟨k₀, hk₀⟩ := Metric.tendsto_atTop.mp htend_real η hη
  have hupper_k : volume.real (Kseq k₀ : Set E₂) < volume.real (K : Set E₂) + η := by
    have h0 := hk₀ k₀ le_rfl
    rw [Real.dist_eq, abs_lt] at h0
    linarith [h0.2]
  let δ₁ : ℝ := ((k₀ : ℝ) + 1)⁻¹
  have hδ₁ : 0 < δ₁ := by positivity
  have hlower : ∃ δ₂ > 0, ∀ L : ConvexBody E₂, dist L K < δ₂ →
      volume.real (K : Set E₂) - η < volume.real (L : Set E₂) := by
    rcases (interior (K : Set E₂)).eq_empty_or_nonempty with hempty | hKi
    · refine ⟨1, zero_lt_one, fun L _ ↦ ?_⟩
      have hK0 : volume (K : Set E₂) = 0 :=
        (K.convex.addHaar_eq_zero_iff_interior_eq_empty).mpr hempty
      rw [measureReal_def, hK0, ENNReal.toReal_zero]
      linarith [measureReal_nonneg (μ := (volume : Measure E₂)) (s := (L : Set E₂))]
    · obtain ⟨c, hc⟩ := hKi
      obtain ⟨r, hr, hball⟩ := nhds_basis_closedBall.mem_iff.mp (mem_interior_iff_mem_nhds.mp hc)
      let K₀ : ConvexBody E₂ := K.translateBody (-c)
      have hB_le : closedBall (0 : E₂) r hr.le ≤ K₀ := by
        intro x hx
        rw [ConvexBody.mem_closedBall, dist_zero_right] at hx
        change x ∈ (K₀ : Set E₂)
        rw [coe_translateBody, Set.mem_vadd_set]; simp_rw [vadd_eq_add]
        refine ⟨c + x, hball ?_, by abel⟩
        rw [Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_left]
        exact hx
      have hsup_lb : ∀ f : StrongDual ℝ E₂, r * ‖f‖ ≤ K₀.supportFun f := fun f ↦ by
        have h := le_iff_forall_supportFun_le.mp hB_le f
        rwa [supportFun_closedBall, map_zero, zero_add] at h
      let A : ℝ := volume.real (K : Set E₂)
      let ε : ℝ := min (r / 2) (r * (η / (2 * (A + 1))))
      have hε_pos : 0 < ε := by positivity
      have hscale_nonneg : 0 ≤ 1 - ε / r := by
        have : ε / r ≤ 1 / 2 := by
          rw [div_le_iff₀ hr]; linarith [min_le_left (r / 2) (r * (η / (2 * (A + 1))))]
        linarith
      refine ⟨ε, hε_pos, fun L hLK ↦ ?_⟩
      let L₀ : ConvexBody E₂ := L.translateBody (-c)
      have hd0 : dist L₀ K₀ ≤ ε := by rw [dist_translateBody_translateBody]; exact hLK.le
      have hle_L₀ : (1 - ε / r) • K₀ ≤ L₀ := by
        refine le_iff_forall_supportFun_le.mpr fun f ↦ ?_
        have hk_le : K₀.supportFun f ≤ (L₀ + ε • B).supportFun f :=
          le_iff_forall_supportFun_le.mp (le_add_smul_closedBall_of_dist_le hε_pos.le hd0) f
        dsimp only [B] at hk_le
        rw [supportFun_add, supportFun_smul_eq_mul_of_nonneg hε_pos.le, supportFun_closedBall,
          map_zero, zero_add, one_mul] at hk_le
        rw [supportFun_smul_eq_mul_of_nonneg hscale_nonneg]
        have hfr : ε * ‖f‖ ≤ (ε / r) * K₀.supportFun f := by
          have h1 := mul_le_mul_of_nonneg_left (hsup_lb f) (div_nonneg hε_pos.le hr.le)
          have heq : (ε / r) * (r * ‖f‖) = ε * ‖f‖ := by field_simp [hr.ne']
          linarith
        linarith
      have hvol_le : volume.real (((1 - ε / r) • K₀ : ConvexBody E₂) : Set E₂) ≤
          volume.real (L₀ : Set E₂) :=
        measureReal_mono (SetLike.coe_subset_coe.mpr hle_L₀) L₀.isCompact.measure_lt_top.ne
      have hvol_smul : volume.real (((1 - ε / r) • K₀ : ConvexBody E₂) : Set E₂) =
          (1 - ε / r) ^ 2 * A := by
        rw [coe_smul, measureReal_def]
        have hvol : volume ((1 - ε / r) • (K₀ : Set E₂)) =
            ENNReal.ofReal ((1 - ε / r) ^ 2) * volume (K₀ : Set E₂) := by
          have h := Measure.addHaar_smul_of_nonneg (μ := volume) hscale_nonneg (K₀ : Set E₂)
          rwa [finrank_euclideanSpace_fin] at h
        rw [hvol, ENNReal.toReal_mul, ENNReal.toReal_ofReal (sq_nonneg _), ← measureReal_def]
        dsimp only [K₀, A]
        rw [coe_translateBody, measureReal_def, measure_vadd, ← measureReal_def]
      have hvol_L₀ : volume.real (L₀ : Set E₂) = volume.real (L : Set E₂) := by
        dsimp only [L₀]
        rw [coe_translateBody, measureReal_def, measure_vadd, ← measureReal_def]
      have hA_diff : A - η < (1 - ε / r) ^ 2 * A := by
        have h2e : 2 * (ε / r) * A < η := by
          have her : ε / r ≤ η / (2 * (A + 1)) :=
            (div_le_iff₀ hr).mpr (by linarith [min_le_right (r / 2) (r * (η / (2 * (A + 1))))])
          have hA0 : 0 ≤ A := measureReal_nonneg
          calc 2 * (ε / r) * A ≤ 2 * (η / (2 * (A + 1))) * A := by gcongr
            _ = η * (A / (A + 1)) := by field_simp
            _ < η * 1 := mul_lt_mul_of_pos_left ((div_lt_one (by positivity)).mpr (by linarith)) hη
            _ = η := mul_one η
        nlinarith [sq_nonneg (ε / r), show 0 ≤ A from measureReal_nonneg]
      linarith
  obtain ⟨δ₂, hδ₂, hlower_fn⟩ := hlower
  refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun L hLK ↦ ?_⟩
  have hLK1 : dist K L ≤ δ₁ := by
    rw [dist_comm]; exact (lt_of_lt_of_le hLK (min_le_left _ _)).le
  have hupper_L : volume.real (L : Set E₂) < volume.real (K : Set E₂) + η :=
    (measureReal_mono (SetLike.coe_subset_coe.mpr (le_add_smul_closedBall_of_dist_le hδ₁.le hLK1))
      (Kseq k₀).isCompact.measure_lt_top.ne).trans_lt hupper_k
  rw [Real.dist_eq, abs_lt]
  exact ⟨by linarith [hlower_fn L (lt_of_lt_of_le hLK (min_le_right _ _))], by linarith⟩

/-- Joint continuity of `ConvexBody.planarMixedVolume` in both arguments. -/
theorem continuous_planarMixedVolume : Continuous (Function.uncurry planarMixedVolume) := by
  have hfun : Function.uncurry planarMixedVolume = fun p : ConvexBody E₂ × ConvexBody E₂ ↦
      (1 / 2 : ℝ) * (volume.real ((p.1 + p.2 : ConvexBody E₂) : Set E₂) -
        volume.real (p.1 : Set E₂) - volume.real (p.2 : Set E₂)) := by
    ext ⟨K, L⟩; exact planarMixedVolume_def K L
  rw [hfun]
  exact continuous_const.mul
    (((continuous_measureReal_convexBody.comp continuous_add).sub
      (continuous_measureReal_convexBody.comp continuous_fst)).sub
      (continuous_measureReal_convexBody.comp continuous_snd))

/-- Continuity of `ConvexBody.cauchyPerimeter` with respect to the Hausdorff metric. -/
theorem continuous_cauchyPerimeter : Continuous cauchyPerimeter := by
  rw [Metric.continuous_iff]
  intro K ε hε
  refine ⟨ε / (2 * Real.pi + 1), div_pos hε (by positivity), fun L hLK ↦ ?_⟩
  have hL : IntervalIntegrable (fun θ ↦ L.innerSupportFun (planarDir θ)) volume 0 (2 * Real.pi) :=
    ((continuous_innerSupportFun_planar L).comp continuous_planarDir).intervalIntegrable 0 _
  have hK : IntervalIntegrable (fun θ ↦ K.innerSupportFun (planarDir θ)) volume 0 (2 * Real.pi) :=
    ((continuous_innerSupportFun_planar K).comp continuous_planarDir).intervalIntegrable 0 _
  have hbound : ∀ θ ∈ Set.uIoc (0 : ℝ) (2 * Real.pi),
      ‖L.innerSupportFun (planarDir θ) - K.innerSupportFun (planarDir θ)‖ ≤ dist L K :=
    fun θ _ ↦ by
      rw [Real.norm_eq_abs, innerSupportFun_eq_supportFun_toDual,
        innerSupportFun_eq_supportFun_toDual]
      exact abs_supportFun_sub_le_dist L K (by rw [LinearIsometryEquiv.norm_map, norm_planarDir])
  have hint_le : |L.cauchyPerimeter - K.cauchyPerimeter| ≤ 2 * Real.pi * dist L K := by
    rw [cauchyPerimeter_def, cauchyPerimeter_def, ← intervalIntegral.integral_sub hL hK,
      ← Real.norm_eq_abs]
    calc ‖∫ θ in (0 : ℝ)..(2 * Real.pi),
          (L.innerSupportFun (planarDir θ) - K.innerSupportFun (planarDir θ))‖
        ≤ dist L K * |(2 * Real.pi) - 0| :=
          intervalIntegral.norm_integral_le_of_norm_le_const hbound
      _ = 2 * Real.pi * dist L K := by rw [sub_zero, abs_of_nonneg (by positivity), mul_comm]
  rw [Real.dist_eq]
  calc |L.cauchyPerimeter - K.cauchyPerimeter| ≤ 2 * Real.pi * dist L K := hint_le
    _ ≤ 2 * Real.pi * (ε / (2 * Real.pi + 1)) := by gcongr
    _ < ε := by rw [mul_div_assoc', div_lt_iff₀ (by positivity)]; linarith

end ConvexBody
