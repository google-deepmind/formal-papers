module

public import PaperLib.Geometry.Sphere.CoveringRadius

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Complex

/-!
# Optimal Spherical Coverings on the Unit Circle

This module develops the exact spherical covering theory on the planar unit circle
`Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1` under standard Lean axioms. Parametrizing the
circle via `PaperLib.InnerProductGeometry.circlePoint θ` from the standard orthonormal basis
`{(1, 0), (0, 1)}`, every unit vector in `EuclideanSpace ℝ (Fin 2)` has a unique angle
representative in `[0, 2π)`, and the unoriented angle between `circlePoint θ` and `circlePoint φ`
for `|θ - φ| ≤ 2π` equals `min |θ - φ| (2π - |θ - φ|)`.

For every nonempty finite code `C` on `Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1`, ordering
the shifted angles in `[0, 2π)` and evaluating `sphericalAngleDist` at the `C.card` angular gap
midpoints yields the sharp lower bound `π / C.card ≤ sphericalCovRad (C : Set _)`, with equality
if and only if `C` is equally spaced (`PaperLib.InnerProductGeometry.IsEquallySpacedOnCircle C`).
Consequently, `optSphericalCovRad 2 m = π / m` for every `1 ≤ m`, certified concretely at `m = 4`
alongside an explicit non-equally-spaced three-point configuration with covering radius
`π / 2 > π / 3`.

## Main definitions

* `PaperLib.InnerProductGeometry.circleEast`, `PaperLib.InnerProductGeometry.circleNorth`:
  standard orthonormal basis vectors `(1, 0)` and `(0, 1)` on
  `Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1`.
* `PaperLib.InnerProductGeometry.circlePoint`: great-circle parametrization of `S¹` sending
  `θ ↦ (cos θ, sin θ)`.
* `PaperLib.InnerProductGeometry.IsEquallySpacedOnCircle`: predicate for equally spaced `m`-point
  configurations on `S¹`.
* `PaperLib.InnerProductGeometry.nonEquallySpacedThreeCode`: explicit non-equally-spaced
  three-point witness `{circlePoint 0, circlePoint (π / 2), circlePoint π}` on `S¹`.

## Main results

* `PaperLib.InnerProductGeometry.inner_circlePoint`,
  `PaperLib.InnerProductGeometry.circlePoint_eq_iff`,
  `PaperLib.InnerProductGeometry.circlePoint_injOn_Ico_add`,
  `PaperLib.InnerProductGeometry.exists_angle_mem_Ico_circlePoint_eq`,
  `PaperLib.InnerProductGeometry.angle_circlePoint_eq_min`: inner product, periodicity, angle
  extraction in `[0, 2π)`, and geodesic angle formula on `S¹`.
* `PaperLib.InnerProductGeometry.injective_circlePoint_equallySpaced`,
  `PaperLib.InnerProductGeometry.card_image_circlePoint_equallySpaced`: injectivity and
  cardinality of regular `m`-gons on `S¹`.
* `PaperLib.InnerProductGeometry.pi_div_card_le_sphericalCovRad`,
  `PaperLib.InnerProductGeometry.sphericalCovRad_eq_pi_div_card_of_isEquallySpacedOnCircle`,
  `PaperLib.InnerProductGeometry.sphericalCovRad_eq_pi_div_card_iff`,
  `PaperLib.InnerProductGeometry.pi_div_card_lt_sphericalCovRad_iff`: sharp spherical covering
  radius lower bound and rigidity characterization by equally spaced configurations.
* `PaperLib.InnerProductGeometry.optSphericalCovRad_two_eq`,
  `PaperLib.InnerProductGeometry.optSphericalCovRad_two_four_eq`,
  `PaperLib.InnerProductGeometry.sphericalCovRad_nonEquallySpacedThreeCode`,
  `PaperLib.InnerProductGeometry.pi_div_three_lt_sphericalCovRad_nonEquallySpacedThreeCode`,
  `PaperLib.InnerProductGeometry.not_isEquallySpacedOnCircle_nonEquallySpacedThreeCode`: optimal
  covering radius `optSphericalCovRad 2 m = π / m` for `1 ≤ m` and concrete witnesses on
  `EuclideanSpace ℝ (Fin 2)`.

## References

* L. Fejes Tóth, *Lagerungen in der Ebene auf der Kugel und im Raum*, Springer, 1972,
  doi:10.1007/978-3-642-65234-9.
* T. Ericson and V. Zinoviev, *Codes on Euclidean Spheres*, North-Holland Mathematical Library,
  Elsevier, 2001, doi:10.1016/s0924-6509(01)x8044-6, Ch. 1–2.
* K. Böröczky, Jr., *Finite Packing and Covering*, Cambridge University Press, 2004,
  doi:10.1017/cbo9780511546587, Ch. 6.
* Bardia Zadeh, George A. Constantinides, *Direction-Preserving Number Representations*,
  arXiv:2605.07662 (2026) (source licensed under CC BY 4.0).
-/

public section

open scoped InnerProductSpace
open InnerProductGeometry

namespace PaperLib.InnerProductGeometry

/-! ### 1. Circle Parametrization and Angle Extraction -/

section CircleParametrization

/-- The east unit vector `(1, 0)` on `Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1`. -/
@[expose] noncomputable def circleEast : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 :=
  ⟨EuclideanSpace.single 0 1, by simp⟩

/-- Definitional unfolding of `PaperLib.InnerProductGeometry.circleEast`. -/
theorem circleEast_def :
    circleEast = (⟨EuclideanSpace.single 0 1, by simp⟩ :
      Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) :=
  rfl

/-- Coercion of `circleEast` to `EuclideanSpace ℝ (Fin 2)`. -/
@[simp]
theorem coe_circleEast :
    (circleEast : EuclideanSpace ℝ (Fin 2)) = EuclideanSpace.single 0 1 :=
  rfl

/-- The north unit vector `(0, 1)` on `Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1`. -/
@[expose] noncomputable def circleNorth : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 :=
  ⟨EuclideanSpace.single 1 1, by simp⟩

/-- Definitional unfolding of `PaperLib.InnerProductGeometry.circleNorth`. -/
theorem circleNorth_def :
    circleNorth = (⟨EuclideanSpace.single 1 1, by simp⟩ :
      Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) :=
  rfl

/-- Coercion of `circleNorth` to `EuclideanSpace ℝ (Fin 2)`. -/
@[simp]
theorem coe_circleNorth :
    (circleNorth : EuclideanSpace ℝ (Fin 2)) = EuclideanSpace.single 1 1 :=
  rfl

/-- Orthogonality of `circleEast` and `circleNorth` in `EuclideanSpace ℝ (Fin 2)`. -/
theorem circleEast_inner_north :
    ⟪(circleEast : EuclideanSpace ℝ (Fin 2)),
      (circleNorth : EuclideanSpace ℝ (Fin 2))⟫_ℝ = 0 := by
  norm_num [EuclideanSpace.inner_single_right]

/-- Parametrization of the unit circle `Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1` by angle
`θ : ℝ`, sending `θ ↦ (cos θ, sin θ)`. -/
@[expose] noncomputable def circlePoint (θ : ℝ) :
    Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 :=
  TauCeti.greatCircle circleEast circleNorth circleEast_inner_north θ

/-- Definitional unfolding of `PaperLib.InnerProductGeometry.circlePoint`. -/
theorem circlePoint_def (θ : ℝ) :
    circlePoint θ = TauCeti.greatCircle circleEast circleNorth circleEast_inner_north θ :=
  rfl

/-- Ambient vector formula for `PaperLib.InnerProductGeometry.circlePoint`. -/
@[simp, grind =]
theorem coe_circlePoint (θ : ℝ) :
    (circlePoint θ : EuclideanSpace ℝ (Fin 2)) =
      Real.cos θ • EuclideanSpace.single 0 1 + Real.sin θ • EuclideanSpace.single 1 1 := by
  rw [circlePoint_def, TauCeti.coe_greatCircle_apply, coe_circleEast, coe_circleNorth]

/-- At `θ = 0`, `circlePoint` evaluates to `circleEast`. -/
theorem circlePoint_zero : circlePoint 0 = circleEast :=
  TauCeti.greatCircle_zero circleEast circleNorth circleEast_inner_north

/-- At `θ = π / 2`, `circlePoint` evaluates to `circleNorth`. -/
theorem circlePoint_pi_div_two : circlePoint (Real.pi / 2) = circleNorth :=
  TauCeti.greatCircle_pi_div_two circleEast circleNorth circleEast_inner_north

/-- At `θ = π`, `circlePoint` evaluates to `-circleEast`. -/
theorem circlePoint_pi : circlePoint Real.pi = -circleEast := by
  rw [circlePoint_def, ← zero_add Real.pi, TauCeti.greatCircle_add_pi, TauCeti.greatCircle_zero]

/-- The inner product between `circlePoint θ` and `circlePoint φ` equals `Real.cos (θ - φ)`. -/
theorem inner_circlePoint (θ φ : ℝ) :
    ⟪(circlePoint θ : EuclideanSpace ℝ (Fin 2)),
      (circlePoint φ : EuclideanSpace ℝ (Fin 2))⟫_ℝ = Real.cos (θ - φ) :=
  TauCeti.inner_greatCircle circleEast circleNorth circleEast_inner_north θ φ

/-- `circlePoint` is periodic with period `2π`. -/
theorem circlePoint_add_two_pi (θ : ℝ) :
    circlePoint (θ + 2 * Real.pi) = circlePoint θ := by
  rw [circlePoint_def, circlePoint_def, TauCeti.greatCircle_eq_iff]
  exact ⟨Real.cos_add_two_pi θ, Real.sin_add_two_pi θ⟩

/-- Two angles determine the same point on `S¹` if and only if they differ by an integer
multiple of `2π`. -/
theorem circlePoint_eq_iff (θ φ : ℝ) :
    circlePoint θ = circlePoint φ ↔ ∃ k : ℤ, θ = φ + k * (2 * Real.pi) := by
  rw [circlePoint_def, circlePoint_def, TauCeti.greatCircle_eq_iff]
  refine ⟨fun ⟨hcos, hsin⟩ ↦ ?_, ?_⟩
  · have hsub : Real.cos (θ - φ) = Real.cos 0 := by
      rw [Real.cos_sub, hcos, hsin, Real.cos_zero]
      nlinarith [Real.sin_sq_add_cos_sq φ]
    rw [Real.cos_eq_cos_iff] at hsub
    obtain ⟨k, hk | hk⟩ := hsub
    · refine ⟨-k, ?_⟩
      push_cast
      linarith
    · refine ⟨k, ?_⟩
      linarith
  · rintro ⟨k, rfl⟩
    exact ⟨Real.cos_add_int_mul_two_pi φ k, Real.sin_add_int_mul_two_pi φ k⟩

/-- `circlePoint` is injective on every half-open interval `[θ₀, θ₀ + 2π)`. -/
theorem circlePoint_injOn_Ico_add (θ₀ : ℝ) :
    Set.InjOn circlePoint (Set.Ico θ₀ (θ₀ + 2 * Real.pi)) := by
  intro θ hθ φ hφ h
  rw [circlePoint_eq_iff] at h
  obtain ⟨k, rfl⟩ := h
  have hk0 : (k : ℝ) = 0 := by
    by_contra hk
    have hk_ne : k ≠ 0 := fun h0 ↦ hk (by simp [h0])
    have hk1 : (1 : ℝ) ≤ |(k : ℝ)| := by exact_mod_cast Int.one_le_abs hk_ne
    rcases le_total 0 (k : ℝ) with hkpos | hkneg
    · rw [abs_of_nonneg hkpos] at hk1
      nlinarith [Real.pi_pos, hθ.2, hφ.1]
    · rw [abs_of_nonpos hkneg] at hk1
      nlinarith [Real.pi_pos, hθ.1, hφ.2]
  have hkint : k = 0 := Int.cast_eq_zero.1 hk0
  simp [hkint]

/-- `circlePoint` is injective on `[0, 2π)`. -/
theorem circlePoint_injOn_Ico :
    Set.InjOn circlePoint (Set.Ico 0 (2 * Real.pi)) := by
  simpa using circlePoint_injOn_Ico_add 0

/-- Every point on `Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1` is `circlePoint θ` for some
angle `θ ∈ [0, 2π)`. -/
theorem exists_angle_mem_Ico_circlePoint_eq
    (x : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) :
    ∃ θ ∈ Set.Ico 0 (2 * Real.pi), circlePoint θ = x := by
  set a : ℝ := (x : EuclideanSpace ℝ (Fin 2)) 0
  set b : ℝ := (x : EuclideanSpace ℝ (Fin 2)) 1
  have hx_eq : (x : EuclideanSpace ℝ (Fin 2)) =
      a • EuclideanSpace.single 0 1 + b • EuclideanSpace.single 1 1 := by
    ext i
    fin_cases i <;> simp [a, b]
  have hab : a ^ 2 + b ^ 2 = 1 := by
    have hnorm : ‖(x : EuclideanSpace ℝ (Fin 2))‖ ^ 2 = 1 := by
      rw [norm_eq_of_mem_sphere x, one_pow]
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two] at hnorm
    simpa only [Real.norm_eq_abs, sq_abs, a, b] using hnorm
  have ha1 : -1 ≤ a := by nlinarith [sq_nonneg b]
  have ha2 : a ≤ 1 := by nlinarith [sq_nonneg b]
  have hsin : Real.sin (Real.arccos a) = |b| := by
    rw [Real.sin_arccos, show 1 - a ^ 2 = b ^ 2 by linarith, Real.sqrt_sq_eq_abs]
  rcases le_or_gt 0 b with hb | hb
  · refine ⟨Real.arccos a, ⟨Real.arccos_nonneg a, ?_⟩, Subtype.ext ?_⟩
    · exact (Real.arccos_le_pi a).trans_lt (by linarith [Real.pi_pos])
    · rw [coe_circlePoint, Real.cos_arccos ha1 ha2, hsin, abs_of_nonneg hb, ← hx_eq]
  · have ha_lt : a < 1 := by nlinarith [sq_pos_of_neg hb]
    have harccos_pos : 0 < Real.arccos a := Real.arccos_pos.2 ha_lt
    refine ⟨2 * Real.pi - Real.arccos a, ⟨?_, ?_⟩, Subtype.ext ?_⟩
    · linarith [Real.arccos_le_pi a, Real.pi_pos]
    · linarith
    · rw [coe_circlePoint, Real.cos_two_pi_sub, Real.cos_arccos ha1 ha2,
        Real.sin_two_pi_sub, hsin, abs_of_neg hb, neg_neg, ← hx_eq]

/-- For angles `θ, φ : ℝ` with `|θ - φ| ≤ 2π`, the unoriented angle between `circlePoint θ` and
`circlePoint φ` equals `min |θ - φ| (2π - |θ - φ|)`. -/
theorem angle_circlePoint_eq_min {θ φ : ℝ} (h : |θ - φ| ≤ 2 * Real.pi) :
    angle (circlePoint θ : EuclideanSpace ℝ (Fin 2))
      (circlePoint φ : EuclideanSpace ℝ (Fin 2)) =
      min |θ - φ| (2 * Real.pi - |θ - φ|) := by
  let d := min |θ - φ| (2 * Real.pi - |θ - φ|)
  have hd0 : 0 ≤ d := le_min (abs_nonneg _) (sub_nonneg.2 h)
  have hdpi : d ≤ Real.pi := by
    linarith [min_le_left |θ - φ| (2 * Real.pi - |θ - φ|),
      min_le_right |θ - φ| (2 * Real.pi - |θ - φ|)]
  have hcos : Real.cos d = Real.cos (θ - φ) := by
    rcases min_cases |θ - φ| (2 * Real.pi - |θ - φ|) with ⟨hd, _⟩ | ⟨hd, _⟩
    · dsimp only [d]
      rw [hd, Real.cos_abs]
    · dsimp only [d]
      rw [hd, Real.cos_two_pi_sub, Real.cos_abs]
  have hang : Real.arccos ⟪(circlePoint θ : EuclideanSpace ℝ (Fin 2)),
      (circlePoint φ : EuclideanSpace ℝ (Fin 2))⟫_ℝ =
      angle (circlePoint θ : EuclideanSpace ℝ (Fin 2))
        (circlePoint φ : EuclideanSpace ℝ (Fin 2)) := by
    rw [inner_eq_cos_angle_of_norm_eq_one (norm_eq_of_mem_sphere _) (norm_eq_of_mem_sphere _),
      Real.arccos_cos (angle_nonneg _ _) (angle_le_pi _ _)]
  rw [← hang, inner_circlePoint, ← hcos, Real.arccos_cos hd0 hdpi]

end CircleParametrization

/-! ### 2. Equally Spaced Configurations on `S¹` -/

section EquallySpaced

/-- A finite configuration `C` on `Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1` is equally
spaced if it is the image of `Fin C.card` under `k ↦ circlePoint (θ₀ + 2π * k / C.card)` for some
initial angle `θ₀ : ℝ`. -/
@[expose] def IsEquallySpacedOnCircle
    (C : Finset (Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1)) : Prop :=
  ∃ θ₀ : ℝ, C = (Finset.univ : Finset (Fin C.card)).image
    (fun k : Fin C.card ↦ circlePoint (θ₀ + 2 * Real.pi * (k : ℝ) / (C.card : ℝ)))

/-- Definitional unfolding of `PaperLib.InnerProductGeometry.IsEquallySpacedOnCircle`. -/
theorem isEquallySpacedOnCircle_def
    (C : Finset (Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1)) :
    IsEquallySpacedOnCircle C ↔
      ∃ θ₀ : ℝ, C = (Finset.univ : Finset (Fin C.card)).image
        (fun k : Fin C.card ↦ circlePoint (θ₀ + 2 * Real.pi * (k : ℝ) / (C.card : ℝ))) :=
  Iff.rfl

private theorem isEquallySpacedOnCircle_iff_exists_eq_image
    (C : Finset (Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1))
    {m : ℕ} (hm : C.card = m) :
    IsEquallySpacedOnCircle C ↔
      ∃ θ₀ : ℝ, C = (Finset.univ : Finset (Fin m)).image
        (fun k : Fin m ↦ circlePoint (θ₀ + 2 * Real.pi * (k : ℝ) / (m : ℝ))) := by
  subst hm
  rfl

/-- The empty configuration on `S¹` is equally spaced. -/
@[simp]
theorem isEquallySpacedOnCircle_empty :
    IsEquallySpacedOnCircle (∅ : Finset (Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1)) := by
  refine ⟨0, ?_⟩
  ext y
  simp

/-- Every singleton configuration on `S¹` is equally spaced. -/
@[simp]
theorem isEquallySpacedOnCircle_singleton
    (x : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) :
    IsEquallySpacedOnCircle ({x} : Finset (Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1)) := by
  obtain ⟨θ₀, _, rfl⟩ := exists_angle_mem_Ico_circlePoint_eq x
  have hcard :
      ({circlePoint θ₀} : Finset (Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1)).card = 1 :=
    Finset.card_singleton _
  rw [isEquallySpacedOnCircle_iff_exists_eq_image _ hcard]
  refine ⟨θ₀, ?_⟩
  ext y
  simp

/-- The antipodal two-point code `antipodalCodeFinTwo` on `S¹` is equally spaced. -/
theorem isEquallySpacedOnCircle_antipodalCodeFinTwo :
    IsEquallySpacedOnCircle antipodalCodeFinTwo := by
  rw [isEquallySpacedOnCircle_iff_exists_eq_image antipodalCodeFinTwo antipodalCodeFinTwo_card]
  refine ⟨0, ?_⟩
  ext y
  simp only [antipodalCodeFinTwo_def, Finset.mem_insert, Finset.mem_singleton, Finset.mem_image,
    Finset.mem_univ, true_and, Fin.exists_fin_two, Fin.val_zero, CharP.cast_eq_zero, mul_zero,
    zero_div, add_zero, Fin.val_one, Nat.cast_one]
  rw [show (0 + 2 * Real.pi * 1 / (2 : ℕ) : ℝ) = Real.pi by ring, circlePoint_zero, circlePoint_pi]
  simp only [Subtype.ext_iff, coe_neg_sphere, coe_circleEast]
  tauto

/-- For `1 ≤ m` and any `θ₀ : ℝ`, the map `k ↦ circlePoint (θ₀ + 2π * k / m)` is injective on
`Fin m`. -/
theorem injective_circlePoint_equallySpaced {m : ℕ} (hm : 1 ≤ m) (θ₀ : ℝ) :
    Function.Injective
      (fun k : Fin m ↦ circlePoint (θ₀ + 2 * Real.pi * (k : ℝ) / (m : ℝ))) := by
  intro j k hjk
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
  have mem_Ico (i : Fin m) :
      θ₀ + 2 * Real.pi * (i : ℝ) / (m : ℝ) ∈ Set.Ico θ₀ (θ₀ + 2 * Real.pi) := by
    have hi_nonneg : 0 ≤ 2 * Real.pi * (i : ℝ) / (m : ℝ) := by positivity
    refine ⟨by linarith, ?_⟩
    have hi_lt : (i : ℝ) < (m : ℝ) := by exact_mod_cast i.isLt
    have hdiv : 2 * Real.pi * (i : ℝ) / (m : ℝ) < 2 * Real.pi := by
      rw [div_lt_iff₀ hm_pos]
      nlinarith [Real.pi_pos]
    linarith
  have heq := circlePoint_injOn_Ico_add θ₀ (mem_Ico j) (mem_Ico k) hjk
  have hcast : (j : ℝ) = (k : ℝ) := by
    have hmul : 2 * Real.pi * (j : ℝ) / (m : ℝ) = 2 * Real.pi * (k : ℝ) / (m : ℝ) := by
      linarith
    rw [div_eq_div_iff hm_pos.ne' hm_pos.ne'] at hmul
    have h2pi : (2 * Real.pi : ℝ) ≠ 0 := by positivity
    exact mul_left_cancel₀ h2pi (mul_right_cancel₀ hm_pos.ne' hmul)
  exact Fin.ext (by exact_mod_cast hcast)

/-- For `1 ≤ m` and any `θ₀ : ℝ`, the image of `Fin m` under
`k ↦ circlePoint (θ₀ + 2π * k / m)` has cardinality `m`. -/
theorem card_image_circlePoint_equallySpaced {m : ℕ} (hm : 1 ≤ m) (θ₀ : ℝ) :
    ((Finset.univ : Finset (Fin m)).image
      (fun k : Fin m ↦ circlePoint (θ₀ + 2 * Real.pi * (k : ℝ) / (m : ℝ)))).card = m := by
  rw [Finset.card_image_of_injective _ (injective_circlePoint_equallySpaced hm θ₀), Finset.card_fin]

end EquallySpaced

/-! ### 3. Exact Spherical Covering Radius and Equality Characterization on `S¹` -/

section CircleCoveringOptimum

private noncomputable def shiftedAngle (θ₀ : ℝ)
    (x : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) : ℝ :=
  let ψ := Classical.choose (exists_angle_mem_Ico_circlePoint_eq x)
  (ψ - θ₀) - (⌊(ψ - θ₀) / (2 * Real.pi)⌋ : ℤ) * (2 * Real.pi)

private lemma shiftedAngle_mem_Ico (θ₀ : ℝ)
    (x : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) :
    shiftedAngle θ₀ x ∈ Set.Ico 0 (2 * Real.pi) := by
  dsimp only [shiftedAngle]
  set ψ := Classical.choose (exists_angle_mem_Ico_circlePoint_eq x)
  set t := ψ - θ₀
  have h2pi : (0 : ℝ) < 2 * Real.pi := by positivity
  have hle : (⌊t / (2 * Real.pi)⌋ : ℝ) * (2 * Real.pi) ≤ t := by
    rw [← le_div_iff₀ h2pi]
    exact Int.floor_le (t / (2 * Real.pi))
  have hlt : t < ((⌊t / (2 * Real.pi)⌋ : ℝ) + 1) * (2 * Real.pi) := by
    rw [← div_lt_iff₀ h2pi]
    exact Int.lt_floor_add_one (t / (2 * Real.pi))
  exact ⟨by linarith, by linarith⟩

private lemma circlePoint_add_shiftedAngle (θ₀ : ℝ)
    (x : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) :
    circlePoint (θ₀ + shiftedAngle θ₀ x) = x := by
  dsimp only [shiftedAngle]
  set ψ := Classical.choose (exists_angle_mem_Ico_circlePoint_eq x)
  have hψ : circlePoint ψ = x := (Classical.choose_spec (exists_angle_mem_Ico_circlePoint_eq x)).2
  have heq : θ₀ + ((ψ - θ₀) - (⌊(ψ - θ₀) / (2 * Real.pi)⌋ : ℤ) * (2 * Real.pi)) =
      ψ + ((-⌊(ψ - θ₀) / (2 * Real.pi)⌋ : ℤ) : ℝ) * (2 * Real.pi) := by
    push_cast
    ring
  rw [heq, (circlePoint_eq_iff _ ψ).2 ⟨-⌊(ψ - θ₀) / (2 * Real.pi)⌋, rfl⟩, hψ]

private lemma shiftedAngle_circlePoint_add {θ₀ α : ℝ} (hα : α ∈ Set.Ico 0 (2 * Real.pi)) :
    shiftedAngle θ₀ (circlePoint (θ₀ + α)) = α := by
  have h1 : θ₀ + shiftedAngle θ₀ (circlePoint (θ₀ + α)) ∈ Set.Ico θ₀ (θ₀ + 2 * Real.pi) :=
    ⟨by linarith [(shiftedAngle_mem_Ico θ₀ (circlePoint (θ₀ + α))).1],
      by linarith [(shiftedAngle_mem_Ico θ₀ (circlePoint (θ₀ + α))).2]⟩
  have h2 : θ₀ + α ∈ Set.Ico θ₀ (θ₀ + 2 * Real.pi) :=
    ⟨by linarith [hα.1], by linarith [hα.2]⟩
  have heq : circlePoint (θ₀ + shiftedAngle θ₀ (circlePoint (θ₀ + α))) =
      circlePoint (θ₀ + α) :=
    circlePoint_add_shiftedAngle θ₀ (circlePoint (θ₀ + α))
  linarith [circlePoint_injOn_Ico_add θ₀ h1 h2 heq]

private lemma shiftedAngle_self (θ₀ : ℝ) :
    shiftedAngle θ₀ (circlePoint θ₀) = 0 := by
  simpa using shiftedAngle_circlePoint_add (θ₀ := θ₀) ⟨le_rfl, by positivity⟩

private lemma shiftedAngle_injective (θ₀ : ℝ) :
    Function.Injective (shiftedAngle θ₀) := by
  intro x y hxy
  rw [← circlePoint_add_shiftedAngle θ₀ x, ← circlePoint_add_shiftedAngle θ₀ y, hxy]

private theorem circle_gap_midpoint_setup
    (C : Finset (Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1))
    {n : ℕ} (hC : C.card = n + 1) :
    ∃ (θ₀ : ℝ) (φ : Fin (n + 1) ↪o ℝ) (γ : Fin (n + 1) → ℝ),
      (∀ i, circlePoint (θ₀ + φ i) ∈ C) ∧
      (∀ c ∈ C, ∃ i, circlePoint (θ₀ + φ i) = c) ∧
      (φ ⟨0, Nat.zero_lt_succ n⟩ = 0) ∧
      (∀ i, 0 < γ i) ∧
      (∑ i, γ i = 2 * Real.pi) ∧
      (∀ i, γ i / 2 ≤ sphericalCovRad (C : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1))) ∧
      ((∀ i, γ i = 2 * Real.pi / ((n + 1 : ℕ) : ℝ)) →
        ∀ i : Fin (n + 1), φ i = 2 * Real.pi * (i : ℝ) / ((n + 1 : ℕ) : ℝ)) := by
  -- Step 1: Anchor shifted angles in `[0, 2π)` at an arbitrary code point `c₀ ∈ C` and sort them.
  have hCpos : 0 < C.card := by omega
  obtain ⟨c₀, hc₀⟩ := Finset.card_pos.1 hCpos
  obtain ⟨θ₀, _, rfl⟩ := exists_angle_mem_Ico_circlePoint_eq c₀
  set A : Finset ℝ := C.image (shiftedAngle θ₀)
  have hA : A.card = n + 1 :=
    (Finset.card_image_of_injective C (shiftedAngle_injective θ₀)).trans hC
  let φ : Fin (n + 1) ↪o ℝ := A.orderEmbOfFin hA
  have hφ_mem : ∀ i, φ i ∈ A := fun i ↦ A.orderEmbOfFin_mem hA i
  have hφ_bounds : ∀ i, 0 ≤ φ i ∧ φ i < 2 * Real.pi := by
    intro i
    obtain ⟨c, _, hci⟩ := Finset.mem_image.1 (hφ_mem i)
    rw [← hci]
    exact shiftedAngle_mem_Ico θ₀ c
  have hφ0 : φ ⟨0, Nat.zero_lt_succ n⟩ = 0 := by
    refine le_antisymm ?_ (hφ_bounds _).1
    rw [Finset.orderEmbOfFin_zero hA (Nat.zero_lt_succ n)]
    refine Finset.min'_le A 0 (Finset.mem_image.2 ⟨circlePoint θ₀, hc₀, shiftedAngle_self θ₀⟩)
  -- Step 2: Extend `φ` by `φ_{n+1} = 2π` and form positive gaps `γ i` summing to `2π`.
  let extAngle : ℕ → ℝ := fun k ↦ if hk : k < n + 1 then φ ⟨k, hk⟩ else 2 * Real.pi
  have hext_fin : ∀ i : Fin (n + 1), extAngle i = φ i := by
    intro i
    dsimp only [extAngle]
    split_ifs with h
    · rfl
    · exact absurd i.isLt h
  have hext_last : extAngle (n + 1) = 2 * Real.pi := by
    dsimp only [extAngle]
    split_ifs with h
    · exact absurd h (Nat.lt_irrefl _)
    · rfl
  let γ : Fin (n + 1) → ℝ := fun i ↦ extAngle (i + 1) - extAngle i
  have hγ_pos : ∀ i : Fin (n + 1), 0 < γ i := by
    intro i
    dsimp only [γ]
    rw [hext_fin i]
    by_cases hi : (i : ℕ) + 1 < n + 1
    · have heq : extAngle ((i : ℕ) + 1) = φ ⟨(i : ℕ) + 1, hi⟩ := by
        dsimp only [extAngle]
        split_ifs
        rfl
      rw [heq, sub_pos]
      exact φ.strictMono (Fin.mk_lt_mk.2 (Nat.lt_succ_self _))
    · have hin : (i : ℕ) + 1 = n + 1 := by omega
      have heq : extAngle ((i : ℕ) + 1) = 2 * Real.pi := by
        rw [hin, hext_last]
      rw [heq, sub_pos]
      exact (hφ_bounds i).2
  refine ⟨θ₀, φ, γ, ?_, ?_, hφ0, hγ_pos, ?_, ?_, ?_⟩
  · intro i
    obtain ⟨c, hc, hci⟩ := Finset.mem_image.1 (hφ_mem i)
    rw [← hci, circlePoint_add_shiftedAngle]
    exact hc
  · intro c hc
    have hmem : shiftedAngle θ₀ c ∈ Finset.image φ Finset.univ := by
      rw [Finset.image_orderEmbOfFin_univ]
      exact Finset.mem_image_of_mem _ hc
    obtain ⟨i, _, hi⟩ := Finset.mem_image.1 hmem
    exact ⟨i, by rw [hi, circlePoint_add_shiftedAngle]⟩
  · have hsum_range : (∑ i : Fin (n + 1), (extAngle ((i : ℕ) + 1) - extAngle (i : ℕ))) =
        ∑ k ∈ Finset.range (n + 1), (extAngle (k + 1) - extAngle k) :=
      Fin.sum_univ_eq_sum_range (fun k ↦ extAngle (k + 1) - extAngle k) (n + 1)
    change (∑ i : Fin (n + 1), (extAngle ((i : ℕ) + 1) - extAngle (i : ℕ))) = 2 * Real.pi
    rw [hsum_range, Finset.sum_range_sub extAngle (n + 1), hext_last]
    have hext0 : extAngle 0 = 0 := by
      simpa [extAngle] using hφ0
    rw [hext0, sub_zero]
  · -- Step 3: Evaluate angular distance at each gap midpoint `(extAngle i + extAngle (i + 1)) / 2`.
    intro i
    let a := extAngle i
    let b := extAngle (i + 1)
    let mid := (a + b) / 2
    have ha0 : 0 ≤ a := by
      dsimp only [a]
      rw [hext_fin i]
      exact (hφ_bounds i).1
    have hab : a < b := by
      have hpos := hγ_pos i
      dsimp only [γ, a, b] at hpos ⊢
      linarith
    have hb2pi : b ≤ 2 * Real.pi := by
      dsimp only [b]
      by_cases hi : (i : ℕ) + 1 < n + 1
      · have heq : extAngle ((i : ℕ) + 1) = φ ⟨(i : ℕ) + 1, hi⟩ := by
          dsimp only [extAngle]
          split_ifs
          rfl
        rw [heq]
        exact (hφ_bounds _).2.le
      · have hin : (i : ℕ) + 1 = n + 1 := by omega
        rw [hin, hext_last]
    have hCne : C.Nonempty := Finset.card_pos.1 hCpos
    refine le_trans ?_ (sphericalAngleDist_le_sphericalCovRad (C : Set _) (circlePoint (θ₀ + mid)))
    rw [sphericalAngleDist_eq_finset_inf' C hCne (circlePoint (θ₀ + mid))]
    refine Finset.le_inf' hCne _ fun c hc ↦ ?_
    set ψ := shiftedAngle θ₀ c
    have hψ_mem : ψ ∈ Set.Ico 0 (2 * Real.pi) := shiftedAngle_mem_Ico θ₀ c
    have hc_eq : circlePoint (θ₀ + ψ) = c := circlePoint_add_shiftedAngle θ₀ c
    have hψ_in : ψ ∈ Finset.image φ Finset.univ := by
      rw [Finset.image_orderEmbOfFin_univ]
      exact Finset.mem_image_of_mem _ hc
    obtain ⟨j, _, hj⟩ := Finset.mem_image.1 hψ_in
    rw [← hc_eq]
    have hmid_def : mid = (a + b) / 2 := rfl
    have hγ_def : γ i = b - a := rfl
    rw [hγ_def]
    rcases le_or_gt j i with hji | hij
    · have hψa : ψ ≤ a := by
        dsimp only [a]
        rw [← hj, hext_fin i]
        exact φ.monotone hji
      have habs : |(θ₀ + mid) - (θ₀ + ψ)| = mid - ψ := by
        rw [show (θ₀ + mid) - (θ₀ + ψ) = mid - ψ by ring, abs_of_nonneg (by linarith)]
      rw [angle_circlePoint_eq_min (by rw [habs]; linarith [hψ_mem.1]), habs]
      exact le_min (by linarith) (by linarith [hψ_mem.1])
    · have hi1 : (i : ℕ) + 1 < n + 1 := by omega
      have hb_eq : b = φ ⟨(i : ℕ) + 1, hi1⟩ := by
        dsimp only [b, extAngle]
        split_ifs
        rfl
      have hbψ : b ≤ ψ := by
        rw [hb_eq, ← hj]
        exact φ.monotone (Fin.mk_le_mk.2 hij)
      have habs : |(θ₀ + mid) - (θ₀ + ψ)| = ψ - mid := by
        rw [show (θ₀ + mid) - (θ₀ + ψ) = -(ψ - mid) by ring, abs_neg,
          abs_of_nonneg (by linarith)]
      rw [angle_circlePoint_eq_min (by rw [habs]; linarith [hψ_mem.2]), habs]
      exact le_min (by linarith) (by linarith [hψ_mem.2])
  · -- Step 4: Equal gaps force equally spaced angles `φ i = 2π * i / (n + 1)` by induction.
    intro hγ
    have hind : ∀ k : ℕ, k ≤ n + 1 →
        extAngle k = 2 * Real.pi * (k : ℝ) / ((n + 1 : ℕ) : ℝ) := by
      intro k
      induction k with
      | zero =>
        intro _
        have hext0 : extAngle 0 = 0 := by simpa [extAngle] using hφ0
        simp [hext0]
      | succ k ih =>
        intro hk
        have hk' : k ≤ n + 1 := Nat.le_of_succ_le hk
        have hstep := hγ ⟨k, hk⟩
        dsimp only [γ, Fin.val_mk] at hstep
        have ihk := ih hk'
        have hsplit : 2 * Real.pi * ((k + 1 : ℕ) : ℝ) / ((n + 1 : ℕ) : ℝ) =
            2 * Real.pi * (k : ℝ) / ((n + 1 : ℕ) : ℝ) +
            2 * Real.pi / ((n + 1 : ℕ) : ℝ) := by
          push_cast
          ring
        linarith
    intro i
    rw [← hext_fin i]
    exact hind i i.isLt.le

private lemma angle_circlePoint_add_le_abs_sub {θ₀ α β : ℝ}
    (h : |α - β| ≤ 2 * Real.pi) :
    angle (circlePoint (θ₀ + α) : EuclideanSpace ℝ (Fin 2))
      (circlePoint (θ₀ + β) : EuclideanSpace ℝ (Fin 2)) ≤ |α - β| := by
  have hsub : |(θ₀ + α) - (θ₀ + β)| = |α - β| := by ring_nf
  exact (angle_circlePoint_eq_min (hsub ▸ h)).trans_le (hsub ▸ min_le_left _ _)

/-- For every nonempty finite code `C` on `Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1`,
`π / C.card ≤ sphericalCovRad (C : Set _)`. -/
theorem pi_div_card_le_sphericalCovRad
    (C : Finset (Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1)) (hC : 1 ≤ C.card) :
    Real.pi / (C.card : ℝ) ≤
      sphericalCovRad (C : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1)) := by
  obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : C.card ≠ 0)
  obtain ⟨_, _, γ, _, _, _, _, hsum, hcov, _⟩ := circle_gap_midpoint_setup C hn
  have hn' : (C.card : ℝ) = ((n + 1 : ℕ) : ℝ) := by exact_mod_cast hn
  rw [hn']
  by_contra! hlt
  have hlt_each : ∀ i ∈ (Finset.univ : Finset (Fin (n + 1))),
      γ i < 2 * Real.pi / ((n + 1 : ℕ) : ℝ) := by
    intro i _
    have hci := hcov i
    have h2 : 2 * Real.pi / ((n + 1 : ℕ) : ℝ) = 2 * (Real.pi / ((n + 1 : ℕ) : ℝ)) :=
      mul_div_assoc 2 Real.pi _
    linarith
  have hsum_lt := Finset.sum_lt_sum_of_nonempty (Finset.univ_nonempty (α := Fin (n + 1))) hlt_each
  rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul,
    mul_div_cancel₀ _ (by positivity : ((n + 1 : ℕ) : ℝ) ≠ 0)] at hsum_lt
  linarith

/-- Every equally spaced nonempty finite configuration `C` on `S¹` achieves covering radius
`π / C.card`. -/
theorem sphericalCovRad_eq_pi_div_card_of_isEquallySpacedOnCircle
    (C : Finset (Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1))
    (hC : 1 ≤ C.card) (hEq : IsEquallySpacedOnCircle C) :
    sphericalCovRad (C : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1)) =
      Real.pi / (C.card : ℝ) := by
  refine le_antisymm ?_ (pi_div_card_le_sphericalCovRad C hC)
  set m := C.card
  obtain ⟨θ₀, hC_eq⟩ := hEq
  rw [sphericalCovRad_le_iff]
  intro u
  have hCne : C.Nonempty := Finset.card_pos.1 hC
  rw [sphericalAngleDist_le_iff_of_finset C hCne u]
  set α := shiftedAngle θ₀ u
  have hα : α ∈ Set.Ico 0 (2 * Real.pi) := shiftedAngle_mem_Ico θ₀ u
  have hu : circlePoint (θ₀ + α) = u := circlePoint_add_shiftedAngle θ₀ u
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hC
  set step : ℝ := 2 * Real.pi / (m : ℝ)
  have hstep_pos : 0 < step := div_pos (by positivity) hm_pos
  have hstep_half : step / 2 = Real.pi / (m : ℝ) := by
    dsimp only [step]
    ring
  have hstep_le : Real.pi / (m : ℝ) ≤ 2 * Real.pi := by
    have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hC
    rw [div_le_iff₀ hm_pos]
    nlinarith [Real.pi_pos]
  set j : ℕ := Nat.floor (α / step)
  have hj_lt : j < m := by
    rw [Nat.floor_lt (div_nonneg hα.1 hstep_pos.le), div_lt_iff₀ hstep_pos]
    have hmstep : (m : ℝ) * step = 2 * Real.pi := mul_div_cancel₀ _ hm_pos.ne'
    linarith [hα.2]
  have hj_le_α : (j : ℝ) * step ≤ α := by
    rw [← le_div_iff₀ hstep_pos]
    exact Nat.floor_le (div_nonneg hα.1 hstep_pos.le)
  have hα_lt_j1 : α < ((j : ℝ) + 1) * step := by
    rw [← div_lt_iff₀ hstep_pos]
    exact Nat.lt_floor_add_one (α / step)
  rcases le_total α (((j : ℝ) + 1 / 2) * step) with hhalf | hhalf
  · let k : Fin m := ⟨j, hj_lt⟩
    refine ⟨circlePoint (θ₀ + 2 * Real.pi * (k : ℝ) / (m : ℝ)), ?_, ?_⟩
    · rw [hC_eq]
      exact Finset.mem_image_of_mem _ (Finset.mem_univ k)
    · have hk_eq : 2 * Real.pi * (k : ℝ) / (m : ℝ) = (j : ℝ) * step := by
        dsimp only [k, step]
        ring
      have hbd : |α - (j : ℝ) * step| ≤ Real.pi / (m : ℝ) := by
        rw [abs_of_nonneg (by linarith)]
        linarith
      rw [← hu, hk_eq]
      exact (angle_circlePoint_add_le_abs_sub (hbd.trans hstep_le)).trans hbd
  · by_cases hj1 : j + 1 < m
    · let k : Fin m := ⟨j + 1, hj1⟩
      refine ⟨circlePoint (θ₀ + 2 * Real.pi * (k : ℝ) / (m : ℝ)), ?_, ?_⟩
      · rw [hC_eq]
        exact Finset.mem_image_of_mem _ (Finset.mem_univ k)
      · have hk_eq : 2 * Real.pi * (k : ℝ) / (m : ℝ) = ((j : ℝ) + 1) * step := by
          dsimp only [k, step]
          push_cast
          ring
        have hbd : |α - ((j : ℝ) + 1) * step| ≤ Real.pi / (m : ℝ) := by
          rw [abs_sub_comm, abs_of_nonneg (by linarith)]
          linarith
        rw [← hu, hk_eq]
        exact (angle_circlePoint_add_le_abs_sub (hbd.trans hstep_le)).trans hbd
    · have hjm : ((j : ℝ) + 1) * step = 2 * Real.pi := by
        have hnat : j + 1 = m := by omega
        have hreal : (j : ℝ) + 1 = (m : ℝ) := by exact_mod_cast hnat
        rw [hreal]
        exact mul_div_cancel₀ _ hm_pos.ne'
      let k : Fin m := ⟨0, hC⟩
      refine ⟨circlePoint (θ₀ + 2 * Real.pi * (k : ℝ) / (m : ℝ)), ?_, ?_⟩
      · rw [hC_eq]
        exact Finset.mem_image_of_mem _ (Finset.mem_univ k)
      · have hk_eq : circlePoint (θ₀ + 2 * Real.pi * (k : ℝ) / (m : ℝ)) =
            circlePoint (θ₀ + 2 * Real.pi) := by
          simp [k, circlePoint_add_two_pi]
        have hbd : |α - 2 * Real.pi| ≤ Real.pi / (m : ℝ) := by
          rw [abs_sub_comm, abs_of_nonneg (by linarith [hα.2])]
          linarith
        rw [← hu, hk_eq]
        exact (angle_circlePoint_add_le_abs_sub (hbd.trans hstep_le)).trans hbd

/-- A nonempty finite configuration `C` on `S¹` achieves covering radius `π / C.card` if and
only if `C` is equally spaced. -/
theorem sphericalCovRad_eq_pi_div_card_iff
    (C : Finset (Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1)) (hC : 1 ≤ C.card) :
    sphericalCovRad (C : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1)) =
      Real.pi / (C.card : ℝ) ↔ IsEquallySpacedOnCircle C := by
  refine ⟨fun hrad ↦ ?_, sphericalCovRad_eq_pi_div_card_of_isEquallySpacedOnCircle C hC⟩
  obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : C.card ≠ 0)
  obtain ⟨θ₀, φ, γ, hmem, hsurj, _, _, hsum, hcov, heq⟩ := circle_gap_midpoint_setup C hn
  have hn' : (C.card : ℝ) = ((n + 1 : ℕ) : ℝ) := by exact_mod_cast hn
  have hle_each : ∀ i ∈ (Finset.univ : Finset (Fin (n + 1))),
      γ i ≤ 2 * Real.pi / ((n + 1 : ℕ) : ℝ) := by
    intro i _
    have hci := hcov i
    rw [hrad, hn'] at hci
    have h2 : 2 * Real.pi / ((n + 1 : ℕ) : ℝ) = 2 * (Real.pi / ((n + 1 : ℕ) : ℝ)) :=
      mul_div_assoc 2 Real.pi _
    linarith
  have hsum_eq : ∑ i ∈ (Finset.univ : Finset (Fin (n + 1))), γ i =
      ∑ _i ∈ (Finset.univ : Finset (Fin (n + 1))), 2 * Real.pi / ((n + 1 : ℕ) : ℝ) := by
    rw [hsum, Finset.sum_const, Finset.card_fin, nsmul_eq_mul,
      mul_div_cancel₀ _ (by positivity : ((n + 1 : ℕ) : ℝ) ≠ 0)]
  have hγ_eq : ∀ i : Fin (n + 1), γ i = 2 * Real.pi / ((n + 1 : ℕ) : ℝ) := by
    intro i
    exact (Finset.sum_eq_sum_iff_of_le hle_each).1 hsum_eq i (Finset.mem_univ i)
  have hφ_eq := heq hγ_eq
  rw [isEquallySpacedOnCircle_iff_exists_eq_image C hn]
  refine ⟨θ₀, ?_⟩
  ext c
  simp only [Finset.mem_image, Finset.mem_univ, true_and]
  refine ⟨fun hc ↦ ?_, ?_⟩
  · obtain ⟨i, rfl⟩ := hsurj c hc
    exact ⟨i, by rw [hφ_eq i]⟩
  · rintro ⟨i, rfl⟩
    rw [← hφ_eq i]
    exact hmem i

/-- A nonempty finite configuration `C` on `S¹` has covering radius strictly greater than
`π / C.card` if and only if `C` is not equally spaced. -/
theorem pi_div_card_lt_sphericalCovRad_iff
    (C : Finset (Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1)) (hC : 1 ≤ C.card) :
    Real.pi / (C.card : ℝ) <
      sphericalCovRad (C : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1)) ↔
      ¬ IsEquallySpacedOnCircle C := by
  rw [← sphericalCovRad_eq_pi_div_card_iff C hC, lt_iff_le_and_ne, ne_comm]
  exact and_iff_right (pi_div_card_le_sphericalCovRad C hC)

/-- For every `1 ≤ m`, the optimal `m`-point spherical covering radius on
`Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1` equals `π / m`. -/
theorem optSphericalCovRad_two_eq {m : ℕ} (hm : 1 ≤ m) :
    optSphericalCovRad 2 m = Real.pi / (m : ℝ) := by
  refine le_antisymm ?_ ?_
  · let C : Finset (Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) :=
      (Finset.univ : Finset (Fin m)).image
        (fun k : Fin m ↦ circlePoint (0 + 2 * Real.pi * (k : ℝ) / (m : ℝ)))
    have hcard : C.card = m := card_image_circlePoint_equallySpaced hm 0
    have hEq : IsEquallySpacedOnCircle C :=
      (isEquallySpacedOnCircle_iff_exists_eq_image C hcard).2 ⟨0, rfl⟩
    have hrad := sphericalCovRad_eq_pi_div_card_of_isEquallySpacedOnCircle C (hcard ▸ hm) hEq
    rw [hcard] at hrad
    exact (optSphericalCovRad_le_of_card_eq hcard).trans hrad.le
  · refine le_optSphericalCovRad (by norm_num) fun C hC ↦ ?_
    simpa [hC] using pi_div_card_le_sphericalCovRad C (hC ▸ hm)

end CircleCoveringOptimum

/-! ### 4. Concrete Witnesses on `EuclideanSpace ℝ (Fin 2)` -/

section CircleConcreteWitnesses

/-- The optimal `4`-point spherical covering radius on `S¹` equals `π / 4`. -/
theorem optSphericalCovRad_two_four_eq :
    optSphericalCovRad 2 4 = Real.pi / 4 := by
  simpa using optSphericalCovRad_two_eq (m := 4) (by norm_num)

/-- An explicit non-equally-spaced three-point configuration
`{circlePoint 0, circlePoint (π / 2), circlePoint π}` on
`Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1`. -/
@[expose] noncomputable def nonEquallySpacedThreeCode :
    Finset (Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) :=
  {circlePoint 0, circlePoint (Real.pi / 2), circlePoint Real.pi}

/-- Definitional unfolding of `PaperLib.InnerProductGeometry.nonEquallySpacedThreeCode`. -/
theorem nonEquallySpacedThreeCode_def :
    nonEquallySpacedThreeCode =
      {circlePoint 0, circlePoint (Real.pi / 2), circlePoint Real.pi} :=
  rfl

/-- The configuration `nonEquallySpacedThreeCode` has cardinality `3`. -/
theorem nonEquallySpacedThreeCode_card :
    nonEquallySpacedThreeCode.card = 3 := by
  have h0_mem : (0 : ℝ) ∈ Set.Ico 0 (2 * Real.pi) := ⟨le_rfl, by positivity⟩
  have h1_mem : Real.pi / 2 ∈ Set.Ico 0 (2 * Real.pi) :=
    ⟨by positivity, by linarith [Real.pi_pos]⟩
  have h2_mem : Real.pi ∈ Set.Ico 0 (2 * Real.pi) :=
    ⟨Real.pi_pos.le, by linarith [Real.pi_pos]⟩
  have h01 : circlePoint 0 ≠ circlePoint (Real.pi / 2) :=
    fun h ↦ by linarith [circlePoint_injOn_Ico h0_mem h1_mem h, Real.pi_pos]
  have h02 : circlePoint 0 ≠ circlePoint Real.pi :=
    fun h ↦ by linarith [circlePoint_injOn_Ico h0_mem h2_mem h, Real.pi_pos]
  have h12 : circlePoint (Real.pi / 2) ≠ circlePoint Real.pi :=
    fun h ↦ by linarith [circlePoint_injOn_Ico h1_mem h2_mem h, Real.pi_pos]
  rw [nonEquallySpacedThreeCode_def, Finset.card_insert_of_notMem,
    Finset.card_insert_of_notMem, Finset.card_singleton]
  · simp [h12]
  · simp [h01, h02]

/-- The configuration `nonEquallySpacedThreeCode` has covering radius `π / 2`. -/
theorem sphericalCovRad_nonEquallySpacedThreeCode :
    sphericalCovRad
      (nonEquallySpacedThreeCode : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1)) =
      Real.pi / 2 := by
  refine le_antisymm ?_ ?_
  · have hsub : (antipodalCodeFinTwo : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1)) ⊆
        (nonEquallySpacedThreeCode : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1)) := by
      intro x hx
      simp only [Finset.mem_coe, antipodalCodeFinTwo_def, Finset.mem_insert, Finset.mem_singleton]
        at hx
      simp only [Finset.mem_coe, nonEquallySpacedThreeCode_def, Finset.mem_insert,
        Finset.mem_singleton]
      rw [circlePoint_zero, circlePoint_pi]
      rcases hx with rfl | rfl
      · exact Or.inl rfl
      · exact Or.inr (Or.inr rfl)
    exact (sphericalCovRad_antitone hsub).trans_eq sphericalCovRad_antipodalCodeFinTwo
  · let south := circlePoint (3 * Real.pi / 2)
    refine le_trans ?_ (sphericalAngleDist_le_sphericalCovRad _ south)
    have hne : nonEquallySpacedThreeCode.Nonempty :=
      ⟨circlePoint 0, by simp [nonEquallySpacedThreeCode_def]⟩
    rw [sphericalAngleDist_eq_finset_inf' nonEquallySpacedThreeCode hne south]
    refine Finset.le_inf' hne _ fun c hc ↦ ?_
    simp only [nonEquallySpacedThreeCode_def, Finset.mem_insert, Finset.mem_singleton] at hc
    dsimp only [south]
    have hbound : ∀ {φ : ℝ}, Real.pi / 2 ≤ 3 * Real.pi / 2 - φ →
        3 * Real.pi / 2 - φ ≤ 3 * Real.pi / 2 →
        Real.pi / 2 ≤ angle (circlePoint (3 * Real.pi / 2) : EuclideanSpace ℝ (Fin 2))
          (circlePoint φ : EuclideanSpace ℝ (Fin 2)) := by
      intro φ hlo hhi
      have habs : |3 * Real.pi / 2 - φ| = 3 * Real.pi / 2 - φ :=
        abs_of_nonneg (by linarith [Real.pi_pos])
      rw [angle_circlePoint_eq_min (by rw [habs]; linarith [Real.pi_pos]), habs]
      exact le_min hlo (by linarith)
    rcases hc with rfl | rfl | rfl
    · exact hbound (by linarith [Real.pi_pos]) (by linarith)
    · exact hbound (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])
    · exact hbound (by linarith) (by linarith [Real.pi_pos])

/-- The configuration `nonEquallySpacedThreeCode` has covering radius strictly greater than
`π / 3`. -/
theorem pi_div_three_lt_sphericalCovRad_nonEquallySpacedThreeCode :
    Real.pi / 3 <
      sphericalCovRad
        (nonEquallySpacedThreeCode : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1)) := by
  rw [sphericalCovRad_nonEquallySpacedThreeCode]
  linarith [Real.pi_pos]

/-- The configuration `nonEquallySpacedThreeCode` is not equally spaced on `S¹`. -/
theorem not_isEquallySpacedOnCircle_nonEquallySpacedThreeCode :
    ¬ IsEquallySpacedOnCircle nonEquallySpacedThreeCode := by
  have h := (pi_div_card_lt_sphericalCovRad_iff nonEquallySpacedThreeCode
    (by rw [nonEquallySpacedThreeCode_card]; norm_num)).1
  rw [nonEquallySpacedThreeCode_card] at h
  exact h (by simpa using pi_div_three_lt_sphericalCovRad_nonEquallySpacedThreeCode)

end CircleConcreteWitnesses

end PaperLib.InnerProductGeometry

end
