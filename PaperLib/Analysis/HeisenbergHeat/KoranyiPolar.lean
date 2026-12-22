module

public import PaperLib.Analysis.HeisenbergHeat.Group
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.MeasureTheory.Constructions.HaarToSphere

import TauCeti.Analysis.SpecialFunctions.Beta.Basic
import TauCeti.Analysis.SpecialFunctions.Pow.Integral
import TauCeti.Geometry.Euclidean.Volume.Sphere
import TauCeti.MeasureTheory.Constructions.HaarToSphere

/-!
# Korányi Polar Coordinates and Exact Unit-Ball Volume on $\mathbf{H}_n$

This module develops Korányi polar coordinates on the $n$-dimensional real Heisenberg group
`HeisenbergGroupN n` for every $n \in \mathbb{N}$ (including $n = 0$), constructs the homogeneous
Korányi polar surface measure `HeisenbergGroupN.koranyiSurfaceMeasure` on the unit Korányi sphere
$\mathbf{S}_{\mathbf{H}_n} = \{\eta \in \mathbf{H}_n : |\eta|_{\mathbf{H}_n} = 1\}$, proves
the polar-coordinate measure-preservation and Tonelli/Fubini integration formulas in both orders,
and evaluates the closed-form Gamma formulas for `HeisenbergGroupN.unitKoranyiBallVol n` and
`HeisenbergGroupN.koranyiSphereArea n`.

## Main declarations

- `HeisenbergGroupN.mem_sphere_one_iff`, `HeisenbergGroupN.koranyiNorm_pos_of_ne_one`,
  `HeisenbergGroupN.instCompactSpaceSphereOne`,
  `HeisenbergGroupN.measurable_koranyiNorm`,
  `HeisenbergGroupN.continuous_dilation_prod`
- `HeisenbergGroupN.koranyiDirection`, `HeisenbergGroupN.koranyiDirection_def`,
  `HeisenbergGroupN.measurable_koranyiDirection`,
  `HeisenbergGroupN.koranyiDirection_dilation_of_pos`,
  `HeisenbergGroupN.koranyiDirection_eq_of_mem_sphere`,
  `HeisenbergGroupN.dilation_koranyiNorm_mul_koranyiDirection`,
  `HeisenbergGroupN.homeomorphKoranyiSphereProd`,
  `HeisenbergGroupN.measurableEquivKoranyiSphereProd`
- `HeisenbergGroupN.koranyiSurfaceMeasure`, `HeisenbergGroupN.koranyiSurfaceMeasure_def`,
  `HeisenbergGroupN.volume_ball_eq_closedBall`, `HeisenbergGroupN.volume_ball_one_one_eq`,
  `HeisenbergGroupN.koranyiSurfaceMeasure_apply`, `HeisenbergGroupN.koranyiSurfaceMeasure_univ`,
  `HeisenbergGroupN.instIsFiniteMeasureKoranyiSurfaceMeasure`,
  `HeisenbergGroupN.koranyiSurfaceMeasure_ne_zero`, `HeisenbergGroupN.koranyiSurfaceMeasure_pos`,
  `HeisenbergGroupN.koranyiSphereArea`, `HeisenbergGroupN.koranyiSphereArea_eq`,
  `HeisenbergGroupN.koranyiSphereArea_pos`
- `HeisenbergGroupN.measurePreserving_homeomorphKoranyiSphereProd`,
  `HeisenbergGroupN.lintegral_eq_lintegral_koranyiSurface_lintegral_Ioi`,
  `HeisenbergGroupN.lintegral_eq_lintegral_koranyiSurface_lintegral_Ioi_of_aemeasurable`,
  `HeisenbergGroupN.lintegral_eq_lintegral_Ioi_lintegral_koranyiSurface`,
  `HeisenbergGroupN.lintegral_eq_lintegral_Ioi_lintegral_koranyiSurface_of_aemeasurable`,
  `HeisenbergGroupN.integrable_and_integral_eq_integral_prod_koranyiSurface`,
  `HeisenbergGroupN.integrable_iff_integrable_prod_koranyiSurface`,
  `HeisenbergGroupN.integral_eq_integral_koranyiSurface_integral_Ioi`,
  `HeisenbergGroupN.integral_eq_integral_Ioi_integral_koranyiSurface`,
  `HeisenbergGroupN.setLIntegral_ball_eq_lintegral_Ioo`,
  `HeisenbergGroupN.setLIntegral_compl_ball_eq_lintegral_Ioi`,
  `HeisenbergGroupN.setIntegral_ball_eq_integral_Ioo`,
  `HeisenbergGroupN.ae_koranyiSurface_prod_volumeIoiPow_of_ae`,
  `HeisenbergGroupN.ae_koranyiSurface_ae_Ioi_of_ae`,
  `HeisenbergGroupN.ae_Ioi_ae_koranyiSurface_of_ae`
- `HeisenbergGroupN.unitKoranyiBallVol_zero`, `HeisenbergGroupN.unitKoranyiBallVol_toReal_zero`,
  `HeisenbergGroupN.koranyiSphereArea_zero`, `HeisenbergGroupN.unitKoranyiBallVol_toReal_eq_gamma`,
  `HeisenbergGroupN.koranyiSphereArea_eq_gamma`, `HeisenbergGroupN.unitKoranyiBallVol_toReal_one`,
  `HeisenbergGroupN.koranyiSphereArea_one`,
  `HeisenbergGroupN.setLIntegral_ball_one_koranyiNorm_neg_two`

## References

* Zhongci Hang, Xiang Li, Dunyan Yan, *Mixed radial-angular bounds for Hardy-type operators on
  Heisenberg groups*, arXiv:2304.11792 (2023) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Filter Function MeasureTheory Metric Set Topology
open scoped ENNReal NNReal

namespace HeisenbergGroupN

/-! ### 1. Korányi Unit Sphere, Direction Map, and Polar Homeomorphism -/

section PolarHomeomorphism
variable {n : ℕ}

@[simp high, grind =]
theorem mem_sphere_one_iff {η : HeisenbergGroupN n} :
    η ∈ Metric.sphere (1 : HeisenbergGroupN n) 1 ↔ koranyiNorm η = 1 := by
  rw [Metric.mem_sphere, dist_one_right]

/-- Strict positivity of `koranyiNorm η` away from the group identity $1$. -/
theorem koranyiNorm_pos_of_ne_one {η : HeisenbergGroupN n} (hη : η ≠ 1) :
    0 < koranyiNorm η :=
  lt_of_le_of_ne (koranyiNorm_nonneg η) (Ne.symm (mt koranyiNorm_eq_zero_iff.mp hη))

@[simp]
theorem koranyiNorm_coe_sphere (ω : Metric.sphere (1 : HeisenbergGroupN n) 1) :
    koranyiNorm (ω : HeisenbergGroupN n) = 1 :=
  mem_sphere_one_iff.mp ω.property

private theorem continuous_koranyiNorm : Continuous (koranyiNorm : HeisenbergGroupN n → ℝ) := by
  have hfun : (koranyiNorm : HeisenbergGroupN n → ℝ) = fun η ↦ dist η 1 :=
    funext fun η ↦ (dist_one_right η).symm
  rw [hfun]
  exact continuous_id.dist continuous_const

/-- Measurability of the Korányi homogeneous gauge `koranyiNorm`. -/
theorem measurable_koranyiNorm : Measurable (koranyiNorm : HeisenbergGroupN n → ℝ) :=
  continuous_koranyiNorm.measurable

/-- Joint continuity of the parabolic dilation `(r, η) ↦ dilation r η` on
`ℝ × HeisenbergGroupN n`. -/
theorem continuous_dilation_prod :
    Continuous (fun p : ℝ × HeisenbergGroupN n ↦ dilation p.1 p.2) := by
  rw [← homeomorphProd.comp_continuous_iff]
  have hfun : (homeomorphProd ∘ fun p : ℝ × HeisenbergGroupN n ↦ dilation p.1 p.2) =
      fun p ↦ (p.1 • (homeomorphProd p.2).1, p.1 • (homeomorphProd p.2).2.1,
        p.1 ^ 2 * (homeomorphProd p.2).2.2) :=
    funext fun p ↦ by
      simp only [Function.comp_def, homeomorphProd_apply, dilation_x, dilation_y, dilation_τ]
  rw [hfun]
  have hsnd : Continuous (fun p : ℝ × HeisenbergGroupN n ↦ homeomorphProd p.2) :=
    homeomorphProd.continuous.comp continuous_snd
  have hx : Continuous (fun p : ℝ × HeisenbergGroupN n ↦ p.1 • (homeomorphProd p.2).1) :=
    continuous_fst.smul (continuous_fst.comp hsnd)
  have hy : Continuous (fun p : ℝ × HeisenbergGroupN n ↦ p.1 • (homeomorphProd p.2).2.1) :=
    continuous_fst.smul (continuous_fst.comp (continuous_snd.comp hsnd))
  have hτ : Continuous (fun p : ℝ × HeisenbergGroupN n ↦ p.1 ^ 2 * (homeomorphProd p.2).2.2) :=
    (continuous_fst.pow 2).mul (continuous_snd.comp (continuous_snd.comp hsnd))
  exact hx.prodMk (hy.prodMk hτ)

private theorem isCompact_closedBall_one (n : ℕ) (r : ℝ) :
    IsCompact (Metric.closedBall (1 : HeisenbergGroupN n) r) := by
  rcases lt_or_ge r 0 with hr | hr
  · rw [Metric.closedBall_eq_empty.mpr hr]
    exact isCompact_empty
  · have hK : IsCompact (homeomorphProd.symm ''
        ((Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) r) ×ˢ
          (Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) r) ×ˢ
          Metric.closedBall (0 : ℝ) (r ^ 2))) :=
      ((isCompact_closedBall _ _).prod ((isCompact_closedBall _ _).prod
        (isCompact_closedBall _ _))).image homeomorphProd.symm.continuous
    refine hK.of_isClosed_subset Metric.isClosed_closedBall fun η hη ↦ ?_
    have hnorm : koranyiNorm η ≤ r := by simpa [Metric.mem_closedBall] using hη
    refine ⟨homeomorphProd η, ⟨?_, ?_, ?_⟩, homeomorphProd.symm_apply_apply η⟩
    · rw [Metric.mem_closedBall, dist_zero_right]
      exact (norm_x_le_koranyiNorm η).trans hnorm
    · rw [Metric.mem_closedBall, dist_zero_right]
      exact (norm_y_le_koranyiNorm η).trans hnorm
    · rw [Metric.mem_closedBall, Real.dist_eq, sub_zero]
      exact (abs_τ_le_koranyiNorm_sq η).trans (by nlinarith [koranyiNorm_nonneg η])

/-- The unit Korányi sphere `Metric.sphere (1 : HeisenbergGroupN n) 1` is compact. -/
instance instCompactSpaceSphereOne (n : ℕ) :
    CompactSpace (Metric.sphere (1 : HeisenbergGroupN n) 1) :=
  isCompact_iff_compactSpace.mp <|
    (isCompact_closedBall_one n 1).of_isClosed_subset
      Metric.isClosed_sphere Metric.sphere_subset_closedBall

/-- The **Korányi radial direction map** sending $\eta \neq 1$ to
$\delta_{|\eta|_{\mathbf{H}_n}^{-1}}(\eta) \in \mathbf{S}_{\mathbf{H}_n}$ and sending the
identity $1$ to the canonical vertical pole $(0, 0, 1) \in \mathbf{S}_{\mathbf{H}_n}$. -/
noncomputable def koranyiDirection (η : HeisenbergGroupN n) :
    Metric.sphere (1 : HeisenbergGroupN n) 1 :=
  if h : koranyiNorm η = 0 then
    ⟨⟨0, 0, 1⟩, mem_sphere_one_iff.mpr <| by rw [koranyiNorm_def]; simp⟩
  else
    ⟨dilation (koranyiNorm η)⁻¹ η, mem_sphere_one_iff.mpr <| by
      have hpos : 0 < koranyiNorm η := lt_of_le_of_ne (koranyiNorm_nonneg η) (Ne.symm h)
      rw [koranyiNorm_dilation, abs_of_pos (inv_pos.mpr hpos), inv_mul_cancel₀ h]⟩

/-- Definitional unfolding of `HeisenbergGroupN.koranyiDirection`. -/
theorem koranyiDirection_def (η : HeisenbergGroupN n) :
    (koranyiDirection η : HeisenbergGroupN n) =
      if koranyiNorm η = 0 then ⟨0, 0, 1⟩ else dilation (koranyiNorm η)⁻¹ η := by
  rw [koranyiDirection]
  split_ifs <;> rfl

@[simp]
theorem koranyiDirection_one :
    (koranyiDirection (1 : HeisenbergGroupN n) : HeisenbergGroupN n) = ⟨0, 0, 1⟩ := by
  simp [koranyiDirection_def]

/-- Formula for `koranyiDirection` away from the group identity $1$. -/
theorem koranyiDirection_of_ne_one {η : HeisenbergGroupN n} (hη : η ≠ 1) :
    (koranyiDirection η : HeisenbergGroupN n) = dilation (koranyiNorm η)⁻¹ η := by
  simp [koranyiDirection_def, hη]

/-- Measurability of `HeisenbergGroupN.koranyiDirection`. -/
theorem measurable_koranyiDirection :
    Measurable
      (koranyiDirection : HeisenbergGroupN n → Metric.sphere (1 : HeisenbergGroupN n) 1) := by
  have hm : Measurable (Subtype.val ∘ (koranyiDirection : HeisenbergGroupN n →
      Metric.sphere (1 : HeisenbergGroupN n) 1)) := by
    rw [show (Subtype.val ∘ koranyiDirection : HeisenbergGroupN n → HeisenbergGroupN n) =
        fun η ↦ if koranyiNorm η = 0 then (⟨0, 0, 1⟩ : HeisenbergGroupN n)
        else dilation (koranyiNorm η)⁻¹ η from funext koranyiDirection_def]
    exact Measurable.ite (measurableSet_eq_fun measurable_koranyiNorm measurable_const)
      measurable_const (continuous_dilation_prod.measurable.comp
        ((measurable_koranyiNorm.inv).prodMk measurable_id))
  exact Measurable.subtype_mk hm

@[simp]
theorem koranyiDirection_dilation_of_pos {r : ℝ} (hr : 0 < r) (η : HeisenbergGroupN n) :
    koranyiDirection (dilation r η) = koranyiDirection η := by
  apply Subtype.ext
  by_cases hη : η = 1
  · subst hη
    simp
  · have hrη : dilation r η ≠ 1 := by
      intro h
      have hnorm : koranyiNorm (dilation r η) = 0 := by simp [h]
      rw [koranyiNorm_dilation, abs_of_pos hr] at hnorm
      rcases mul_eq_zero.mp hnorm with r0 | η0
      · exact hr.ne' r0
      · exact hη (koranyiNorm_eq_zero_iff.mp η0)
    rw [koranyiDirection_of_ne_one hrη, koranyiDirection_of_ne_one hη,
      koranyiNorm_dilation, abs_of_pos hr, dilation_dilation]
    congr 1
    have hne : koranyiNorm η ≠ 0 := mt koranyiNorm_eq_zero_iff.mp hη
    field_simp [hr.ne', hne]

@[simp]
theorem koranyiDirection_eq_of_mem_sphere (ω : Metric.sphere (1 : HeisenbergGroupN n) 1) :
    koranyiDirection (ω : HeisenbergGroupN n) = ω := by
  apply Subtype.ext
  have hne : (ω : HeisenbergGroupN n) ≠ 1 := fun h ↦ by
    have hnorm := koranyiNorm_coe_sphere ω
    rw [h, koranyiNorm_one] at hnorm
    exact zero_ne_one hnorm
  rw [koranyiDirection_of_ne_one hne, koranyiNorm_coe_sphere, inv_one, dilation_one]

@[simp]
theorem dilation_koranyiNorm_mul_koranyiDirection (η : HeisenbergGroupN n) :
    dilation (koranyiNorm η) (koranyiDirection η : HeisenbergGroupN n) = η := by
  by_cases hη : η = 1
  · subst hη
    simp
  · rw [koranyiDirection_of_ne_one hη, dilation_dilation,
      mul_inv_cancel₀ (mt koranyiNorm_eq_zero_iff.mp hη), dilation_one]

/-- Positive dilations of unit Korányi sphere elements remain away from the identity $1$. -/
theorem dilation_mem_compl_one {r : ℝ} (hr : 0 < r)
    {ω : HeisenbergGroupN n} (hω : ω ∈ Metric.sphere (1 : HeisenbergGroupN n) 1) :
    dilation r ω ∈ ({(1 : HeisenbergGroupN n)}ᶜ : Set (HeisenbergGroupN n)) := by
  rw [mem_compl_iff, mem_singleton_iff]
  intro h
  have hnorm : koranyiNorm (dilation r ω) = 0 := by simp [h]
  rw [koranyiNorm_dilation, abs_of_pos hr, mem_sphere_one_iff.mp hω, mul_one] at hnorm
  exact hr.ne' hnorm

/-- **Korányi polar homeomorphism**:
$\mathbf{H}_n \setminus \{1\} \simeq_t \mathbf{S}_{\mathbf{H}_n} \times (0, \infty)$ via
$\eta \mapsto (\omega(\eta), |\eta|_{\mathbf{H}_n})$ and $(\omega, r) \mapsto \delta_r(\omega)$. -/
noncomputable def homeomorphKoranyiSphereProd (n : ℕ) :
    ({(1 : HeisenbergGroupN n)}ᶜ : Set (HeisenbergGroupN n)) ≃ₜ
      Metric.sphere (1 : HeisenbergGroupN n) 1 × Set.Ioi (0 : ℝ) where
  toFun η := (koranyiDirection (η : HeisenbergGroupN n),
    ⟨koranyiNorm (η : HeisenbergGroupN n), koranyiNorm_pos_of_ne_one η.property⟩)
  invFun p := ⟨dilation (p.2 : ℝ) (p.1 : HeisenbergGroupN n),
    dilation_mem_compl_one p.2.property p.1.property⟩
  left_inv η := Subtype.ext (dilation_koranyiNorm_mul_koranyiDirection η.val)
  right_inv p := Prod.ext
    (Subtype.ext <| by
      change (koranyiDirection (dilation (p.2 : ℝ) (p.1 : HeisenbergGroupN n)) :
        HeisenbergGroupN n) = p.1
      rw [koranyiDirection_dilation_of_pos p.2.property, koranyiDirection_eq_of_mem_sphere])
    (Subtype.ext <| by
      change koranyiNorm (dilation (p.2 : ℝ) (p.1 : HeisenbergGroupN n)) = p.2
      rw [koranyiNorm_dilation, abs_of_pos p.2.property, koranyiNorm_coe_sphere, mul_one])
  continuous_toFun := by
    refine Continuous.prodMk ?_ ((continuous_koranyiNorm.comp continuous_subtypeVal).subtype_mk _)
    have hnorm_ne : ∀ η : ({(1 : HeisenbergGroupN n)}ᶜ : Set (HeisenbergGroupN n)),
        koranyiNorm (η : HeisenbergGroupN n) ≠ 0 :=
      fun η ↦ (koranyiNorm_pos_of_ne_one η.property).ne'
    have hcont_coe : Continuous (fun η : ({(1 : HeisenbergGroupN n)}ᶜ : Set (HeisenbergGroupN n)) ↦
        (koranyiDirection (η : HeisenbergGroupN n) : HeisenbergGroupN n)) := by
      have heq : (fun η : ({(1 : HeisenbergGroupN n)}ᶜ : Set (HeisenbergGroupN n)) ↦
          (koranyiDirection (η : HeisenbergGroupN n) : HeisenbergGroupN n)) =
          fun η : ({(1 : HeisenbergGroupN n)}ᶜ : Set (HeisenbergGroupN n)) ↦
            dilation (koranyiNorm (η : HeisenbergGroupN n))⁻¹ (η : HeisenbergGroupN n) :=
        funext fun η ↦ koranyiDirection_of_ne_one η.property
      rw [heq]
      exact continuous_dilation_prod.comp
        (((continuous_koranyiNorm.comp continuous_subtypeVal).inv₀ hnorm_ne).prodMk
          continuous_subtypeVal)
    exact hcont_coe.subtype_mk _
  continuous_invFun :=
    (continuous_dilation_prod.comp
      ((continuous_subtypeVal.comp continuous_snd).prodMk
        (continuous_subtypeVal.comp continuous_fst))).subtype_mk _

@[simp, grind =]
theorem homeomorphKoranyiSphereProd_apply
    (η : ({(1 : HeisenbergGroupN n)}ᶜ : Set (HeisenbergGroupN n))) :
    homeomorphKoranyiSphereProd n η =
      (koranyiDirection (η : HeisenbergGroupN n),
        ⟨koranyiNorm (η : HeisenbergGroupN n), koranyiNorm_pos_of_ne_one η.property⟩) := rfl

@[simp, grind =]
theorem homeomorphKoranyiSphereProd_symm_apply
    (p : Metric.sphere (1 : HeisenbergGroupN n) 1 × Set.Ioi (0 : ℝ)) :
    (homeomorphKoranyiSphereProd n).symm p =
      ⟨dilation (p.2 : ℝ) (p.1 : HeisenbergGroupN n), dilation_mem_compl_one p.2.property
          p.1.property⟩ := rfl

/-- Korányi polar measurable equivalence
$\mathbf{H}_n \setminus \{1\} \simeq_m \mathbf{S}_{\mathbf{H}_n} \times (0, \infty)$. -/
noncomputable def measurableEquivKoranyiSphereProd (n : ℕ) :
    ({(1 : HeisenbergGroupN n)}ᶜ : Set (HeisenbergGroupN n)) ≃ᵐ
      Metric.sphere (1 : HeisenbergGroupN n) 1 × Set.Ioi (0 : ℝ) :=
  (homeomorphKoranyiSphereProd n).toMeasurableEquiv

@[simp, grind =]
theorem measurableEquivKoranyiSphereProd_apply
    (η : ({(1 : HeisenbergGroupN n)}ᶜ : Set (HeisenbergGroupN n))) :
    measurableEquivKoranyiSphereProd n η = homeomorphKoranyiSphereProd n η := rfl

@[simp, grind =]
theorem measurableEquivKoranyiSphereProd_symm_apply
    (p : Metric.sphere (1 : HeisenbergGroupN n) 1 × Set.Ioi (0 : ℝ)) :
    (measurableEquivKoranyiSphereProd n).symm p = (homeomorphKoranyiSphereProd n).symm p := rfl

end PolarHomeomorphism

/-! ### 2. Korányi Polar Surface Measure and Total Sphere Area -/

section SurfaceMeasure
variable {n : ℕ}

/-- **Korányi polar surface measure** $\sigma_n$ on the unit sphere $\mathbf{S}_{\mathbf{H}_n}$,
defined by the homogeneous cone normalization
$\sigma_n(S) = Q \cdot \mathrm{vol}(\{\delta_r(\omega) : r \in (0, 1), \omega \in S\})$. -/
noncomputable def koranyiSurfaceMeasure (n : ℕ) :
    Measure (Metric.sphere (1 : HeisenbergGroupN n) 1) :=
  ((homDimNat n : ℝ≥0∞) •
    (((volume : Measure (HeisenbergGroupN n)).comap Subtype.val).map
      (homeomorphKoranyiSphereProd n)).restrict
        (Set.univ ×ˢ Set.Iio ⟨1, Set.mem_Ioi.mpr one_pos⟩)).fst

/-- Definitional unfolding of `HeisenbergGroupN.koranyiSurfaceMeasure`. -/
theorem koranyiSurfaceMeasure_def (n : ℕ) :
    koranyiSurfaceMeasure n =
      ((homDimNat n : ℝ≥0∞) •
        (((volume : Measure (HeisenbergGroupN n)).comap Subtype.val).map
          (homeomorphKoranyiSphereProd n)).restrict
            (Set.univ ×ˢ Set.Iio ⟨1, Set.mem_Ioi.mpr one_pos⟩)).fst := rfl

/-- Open and closed Korányi balls have identical Haar volume for every center
$\eta \in \mathbf{H}_n$ and radius $r \ge 0$. -/
theorem volume_ball_eq_closedBall (η : HeisenbergGroupN n) {r : ℝ} (hr : 0 ≤ r) :
    volume (Metric.ball η r) = volume (Metric.closedBall η r) := by
  rcases hr.eq_or_lt with rfl | hpos
  · simp
  · refine le_antisymm (measure_mono Metric.ball_subset_closedBall) ?_
    have htend : Tendsto
        (fun k : ℕ ↦ unitKoranyiBallVol n *
          ENNReal.ofReal (((1 - 1 / ((k : ℝ) + 2)) * r) ^ (2 * n + 2)))
        atTop (𝓝 (unitKoranyiBallVol n * ENNReal.ofReal (r ^ (2 * n + 2)))) := by
      refine ENNReal.Tendsto.const_mul ?_ (Or.inl (ENNReal.ofReal_pos.mpr (pow_pos hpos _)).ne')
      have hsub : Tendsto (fun k : ℕ ↦ (1 - 1 / ((k : ℝ) + 2)) * r) atTop (𝓝 r) := by
        have hk : Tendsto (fun k : ℕ ↦ (1 : ℝ) - 1 / ((k : ℝ) + 2)) atTop (𝓝 1) := by
          have hinv : Tendsto (fun k : ℕ ↦ (1 : ℝ) / ((k : ℝ) + 2)) atTop (𝓝 0) :=
            tendsto_const_nhds.div_atTop
              (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
          simpa using tendsto_const_nhds.sub hinv
        simpa using hk.mul_const r
      exact ENNReal.continuous_ofReal.continuousAt.tendsto.comp
        ((continuous_id.pow (2 * n + 2)).continuousAt.tendsto.comp hsub)
    rw [volume_closedBall_eq η hpos.le]
    refine le_of_tendsto htend (Eventually.of_forall fun k ↦ ?_)
    have hcoeff : 0 ≤ (1 : ℝ) - 1 / ((k : ℝ) + 2) := by
      have hk2 : (2 : ℝ) ≤ (k : ℝ) + 2 := by linarith [Nat.cast_nonneg (α := ℝ) k]
      have : 1 / ((k : ℝ) + 2) ≤ 1 := div_le_one_of_le₀ (by linarith) (by positivity)
      linarith
    have hlt : (1 - 1 / ((k : ℝ) + 2)) * r < r := by
      have hkpos : (0 : ℝ) < 1 / ((k : ℝ) + 2) := by positivity
      nlinarith
    rw [← volume_closedBall_eq η (mul_nonneg hcoeff hpos.le)]
    exact measure_mono fun ζ hζ ↦ lt_of_le_of_lt (Metric.mem_closedBall.mp hζ) hlt

/-- Open unit Korányi ball volume equals `unitKoranyiBallVol n`. -/
theorem volume_ball_one_one_eq (n : ℕ) :
    volume (Metric.ball (1 : HeisenbergGroupN n) 1) = unitKoranyiBallVol n := by
  rw [volume_ball_eq_closedBall 1 zero_le_one, unitKoranyiBallVol_def]

private theorem coe_image_preimage_cone (S : Set (Metric.sphere (1 : HeisenbergGroupN n) 1))
    (r : Set.Ioi (0 : ℝ)) :
    Subtype.val '' ((homeomorphKoranyiSphereProd n) ⁻¹' (S ×ˢ Set.Iio r)) =
      {η : HeisenbergGroupN n | η ≠ 1 ∧ koranyiNorm η < (r : ℝ) ∧ koranyiDirection η ∈ S} := by
  ext η
  constructor
  · rintro ⟨⟨ζ, hζ⟩, hmem, rfl⟩
    simp only [mem_preimage, mem_prod, homeomorphKoranyiSphereProd_apply, mem_Iio,
      ← Subtype.coe_lt_coe] at hmem
    exact ⟨hζ, hmem.2, hmem.1⟩
  · rintro ⟨hη, hlt, hS⟩
    refine ⟨⟨η, hη⟩, ?_, rfl⟩
    simpa [mem_preimage, mem_prod, homeomorphKoranyiSphereProd_apply, mem_Iio,
      ← Subtype.coe_lt_coe] using ⟨hS, hlt⟩

private theorem dilation_image_unit_cone (S : Set (Metric.sphere (1 : HeisenbergGroupN n) 1))
    {r : ℝ} (hr : 0 < r) :
    dilation r ''
        {η : HeisenbergGroupN n | η ≠ 1 ∧ koranyiNorm η < 1 ∧ koranyiDirection η ∈ S} =
      {η : HeisenbergGroupN n | η ≠ 1 ∧ koranyiNorm η < r ∧ koranyiDirection η ∈ S} := by
  ext η
  constructor
  · rintro ⟨ζ, ⟨hζ, hlt, hS⟩, rfl⟩
    refine ⟨?_, ?_, ?_⟩
    · intro h
      have hnorm : koranyiNorm (dilation r ζ) = 0 := by simp [h]
      rw [koranyiNorm_dilation, abs_of_pos hr] at hnorm
      exact hζ (koranyiNorm_eq_zero_iff.mp ((mul_eq_zero.mp hnorm).resolve_left hr.ne'))
    · rw [koranyiNorm_dilation, abs_of_pos hr]
      nlinarith
    · simpa [koranyiDirection_dilation_of_pos hr] using hS
  · rintro ⟨hη, hlt, hS⟩
    refine ⟨dilation r⁻¹ η, ⟨?_, ?_, ?_⟩, ?_⟩
    · intro h
      have hnorm : koranyiNorm (dilation r⁻¹ η) = 0 := by simp [h]
      rw [koranyiNorm_dilation, abs_of_pos (inv_pos.mpr hr)] at hnorm
      exact hη (koranyiNorm_eq_zero_iff.mp
        ((mul_eq_zero.mp hnorm).resolve_left (inv_pos.mpr hr).ne'))
    · rw [koranyiNorm_dilation, abs_of_pos (inv_pos.mpr hr), inv_mul_lt_iff₀ hr, mul_one]
      exact hlt
    · simpa [koranyiDirection_dilation_of_pos (inv_pos.mpr hr)] using hS
    · rw [dilation_dilation, mul_inv_cancel₀ hr.ne', dilation_one]

/-- Evaluation of `HeisenbergGroupN.koranyiSurfaceMeasure` on a measurable subset of the Korányi
unit sphere via the homogeneous cone over `S`. -/
theorem koranyiSurfaceMeasure_apply {S : Set (Metric.sphere (1 : HeisenbergGroupN n) 1)}
    (hS : MeasurableSet S) :
    koranyiSurfaceMeasure n S =
      (homDimNat n : ℝ≥0∞) *
        volume {η : HeisenbergGroupN n | η ≠ 1 ∧ koranyiNorm η < 1 ∧ koranyiDirection η ∈ S} := by
  rw [koranyiSurfaceMeasure_def, Measure.fst_apply hS, smul_apply,
    Measure.restrict_apply (measurable_fst hS), smul_eq_mul,
    ← Set.prod_univ, prod_inter_prod, inter_univ, univ_inter,
    (homeomorphKoranyiSphereProd n).measurableEmbedding.map_apply,
    (MeasurableEmbedding.subtypeVal (measurableSet_singleton _).compl).comap_apply,
    coe_image_preimage_cone]

/-- Total mass of the Korányi polar surface measure:
$\sigma_n(\mathbf{S}_{\mathbf{H}_n}) = (2n + 2)\,\omega_n$. -/
@[simp]
theorem koranyiSurfaceMeasure_univ (n : ℕ) :
    koranyiSurfaceMeasure n Set.univ = (homDimNat n : ℝ≥0∞) * unitKoranyiBallVol n := by
  rw [koranyiSurfaceMeasure_apply MeasurableSet.univ]
  have hset : {η : HeisenbergGroupN n | η ≠ 1 ∧ koranyiNorm η < 1 ∧ koranyiDirection η ∈ univ} =
      Metric.ball (1 : HeisenbergGroupN n) 1 \ {1} := by
    ext η
    simp [Metric.mem_ball, dist_one_right, and_comm]
  rw [hset, measure_sdiff_null (measure_singleton (1 : HeisenbergGroupN n)),
    volume_ball_one_one_eq]

/-- `koranyiSurfaceMeasure n` is a finite Borel measure on `Metric.sphere 1 1`. -/
instance instIsFiniteMeasureKoranyiSurfaceMeasure (n : ℕ) :
    IsFiniteMeasure (koranyiSurfaceMeasure n) where
  measure_univ_lt_top := by
    rw [koranyiSurfaceMeasure_univ]
    exact ENNReal.mul_lt_top (ENNReal.natCast_lt_top _) (unitKoranyiBallVol_lt_top n)

/-- `koranyiSurfaceMeasure n` is nonzero for every $n \in \mathbb{N}$. -/
theorem koranyiSurfaceMeasure_ne_zero (n : ℕ) : koranyiSurfaceMeasure n ≠ 0 := by
  intro h
  have h0 : koranyiSurfaceMeasure n Set.univ = 0 := by simp [h]
  rw [koranyiSurfaceMeasure_univ] at h0
  rcases mul_eq_zero.mp h0 with hdim | hvol
  · simp at hdim
  · exact (unitKoranyiBallVol_pos n).ne' hvol

/-- The total Korányi surface measure of $\mathbf{S}_{\mathbf{H}_n}$ is strictly positive. -/
theorem koranyiSurfaceMeasure_pos (n : ℕ) : 0 < koranyiSurfaceMeasure n Set.univ := by
  rw [koranyiSurfaceMeasure_univ]
  exact ENNReal.mul_pos (by simp) (unitKoranyiBallVol_pos n).ne'

/-- The real-valued **Korányi unit-sphere area**
$|\mathbf{S}_{\mathbf{H}_n}| := \sigma_n(\mathbf{S}_{\mathbf{H}_n})$. -/
noncomputable def koranyiSphereArea (n : ℕ) : ℝ :=
  (koranyiSurfaceMeasure n).real Set.univ

/-- Definitional unfolding of `HeisenbergGroupN.koranyiSphereArea`. -/
theorem koranyiSphereArea_def (n : ℕ) :
    koranyiSphereArea n = (koranyiSurfaceMeasure n).real Set.univ := rfl

/-- Exact relation between Korányi sphere area and unit-ball volume:
$|\mathbf{S}_{\mathbf{H}_n}| = (2n + 2)\,\omega_n$. -/
theorem koranyiSphereArea_eq (n : ℕ) :
    koranyiSphereArea n = (2 * n + 2 : ℝ) * (unitKoranyiBallVol n).toReal := by
  rw [koranyiSphereArea_def, Measure.real, koranyiSurfaceMeasure_univ, ENNReal.toReal_mul,
    ENNReal.toReal_natCast]
  push_cast
  ring

/-- Positivity of `HeisenbergGroupN.koranyiSphereArea n` for every $n \in \mathbb{N}$. -/
theorem koranyiSphereArea_pos (n : ℕ) : 0 < koranyiSphereArea n := by
  rw [koranyiSphereArea_eq]
  have hvol : 0 < (unitKoranyiBallVol n).toReal :=
    ENNReal.toReal_pos (unitKoranyiBallVol_pos n).ne' (unitKoranyiBallVol_lt_top n).ne
  positivity

end SurfaceMeasure

/-! ### 3. Polar-Coordinate Measure Preservation and Integration Formulas -/

section PolarIntegration
variable {n : ℕ}

/-- **Korányi polar-coordinate measure preservation**: for every $n \in \mathbb{N}$ (including
$n = 0$), `homeomorphKoranyiSphereProd n` identifies `volume` on $\mathbf{H}_n \setminus \{1\}$ with
$\sigma_n \otimes r^{2n+1}\,dr$ on $\mathbf{S}_{\mathbf{H}_n} \times (0, \infty)$. -/
theorem measurePreserving_homeomorphKoranyiSphereProd (n : ℕ) :
    MeasurePreserving (homeomorphKoranyiSphereProd n)
      ((volume : Measure (HeisenbergGroupN n)).comap Subtype.val)
      ((koranyiSurfaceMeasure n).prod (Measure.volumeIoiPow (2 * n + 1))) := by
  refine ⟨(homeomorphKoranyiSphereProd n).measurable, .symm ?_⟩
  refine Measure.prod_eq_generateFrom MeasurableSpace.generateFrom_measurableSet
    ((borel_eq_generateFrom_Iio _).symm.trans BorelSpace.measurable_eq.symm)
    MeasurableSpace.isPiSystem_measurableSet isPiSystem_Iio
    (koranyiSurfaceMeasure n).toFiniteSpanningSetsIn
    (Measure.finiteSpanningSetsIn_volumeIoiPow_range_Iio (2 * n + 1))
    fun S hS ↦ forall_mem_range.2 fun r ↦ ?_
  rw [(homeomorphKoranyiSphereProd n).measurableEmbedding.map_apply,
    (MeasurableEmbedding.subtypeVal (measurableSet_singleton _).compl).comap_apply,
    coe_image_preimage_cone, ← dilation_image_unit_cone S r.property, volume_image_dilation
        r.property,
    koranyiSurfaceMeasure_apply hS, Measure.volumeIoiPow_apply_Iio]
  have hrpos : (0 : ℝ) < (r : ℝ) := r.property
  have hdim_ne : (2 * (n : ℝ) + 2) ≠ 0 := by positivity
  have hpow : (r : ℝ) ^ (2 * n + 2 : ℝ) = (r : ℝ) ^ (2 * n + 1 + 1) := by
    rw [← Real.rpow_natCast]
    congr 1
    push_cast
    ring
  rw [hpow, mul_assoc, mul_comm (volume _), ← mul_assoc]
  congr 1
  have hcast : ((homDimNat n : ℕ) : ℝ≥0∞) = ENNReal.ofReal (2 * (n : ℝ) + 2) := by
    rw [ENNReal.ofReal_eq_coe_nnreal (by positivity)]
    push_cast
    rfl
  rw [hcast, show ((2 * n + 1 : ℕ) : ℝ) + 1 = 2 * (n : ℝ) + 2 by push_cast; ring,
    ← ENNReal.ofReal_mul (by positivity), mul_div_cancel₀ _ hdim_ne]

/-- **Almost-everywhere transfer to the Korányi polar product measure** (no measurability needed).
-/
theorem ae_koranyiSurface_prod_volumeIoiPow_of_ae {P : HeisenbergGroupN n → Prop}
    (hP : ∀ᵐ η ∂(volume : Measure (HeisenbergGroupN n)), P η) :
    ∀ᵐ p : Metric.sphere (1 : HeisenbergGroupN n) 1 × Set.Ioi (0 : ℝ)
      ∂((koranyiSurfaceMeasure n).prod (Measure.volumeIoiPow (2 * n + 1))),
      P (dilation (p.2 : ℝ) (p.1 : HeisenbergGroupN n)) := by
  rw [← (measurePreserving_homeomorphKoranyiSphereProd n).map_eq,
    (homeomorphKoranyiSphereProd n).measurableEmbedding.ae_map_iff]
  have hsub := (ae_restrict_iff_subtype (measurableSet_singleton (1 : HeisenbergGroupN n)).compl).mp
    (ae_restrict_of_ae hP)
  filter_upwards [hsub] with η hη
  simpa only [Function.comp_apply, homeomorphKoranyiSphereProd_apply,
    dilation_koranyiNorm_mul_koranyiDirection] using hη

/-- **Almost-everywhere transfer to sphere directions and positive radii**. -/
theorem ae_koranyiSurface_ae_Ioi_of_ae {P : HeisenbergGroupN n → Prop}
    (hP : ∀ᵐ η ∂(volume : Measure (HeisenbergGroupN n)), P η) :
    ∀ᵐ ω : Metric.sphere (1 : HeisenbergGroupN n) 1 ∂koranyiSurfaceMeasure n,
      ∀ᵐ r : ℝ, 0 < r → P (dilation r (ω : HeisenbergGroupN n)) := by
  have hp := Measure.ae_ae_of_ae_prod (ae_koranyiSurface_prod_volumeIoiPow_of_ae hP)
  filter_upwards [hp] with ω hω
  exact (TauCeti.ae_volumeIoiPow_iff (2 * n + 1)
    (fun r ↦ P (dilation r (ω : HeisenbergGroupN n)))).mp hω

/-- **Almost-everywhere transfer to positive radii and sphere directions**. -/
theorem ae_Ioi_ae_koranyiSurface_of_ae {P : HeisenbergGroupN n → Prop}
    (hP : ∀ᵐ η ∂(volume : Measure (HeisenbergGroupN n)), P η) :
    ∀ᵐ r : ℝ, 0 < r →
      ∀ᵐ ω : Metric.sphere (1 : HeisenbergGroupN n) 1 ∂koranyiSurfaceMeasure n,
        P (dilation r (ω : HeisenbergGroupN n)) := by
  have hswap : ∀ᵐ q : Set.Ioi (0 : ℝ) × Metric.sphere (1 : HeisenbergGroupN n) 1
      ∂((Measure.volumeIoiPow (2 * n + 1)).prod (koranyiSurfaceMeasure n)),
      P (dilation (q.1 : ℝ) (q.2 : HeisenbergGroupN n)) :=
    (Measure.measurePreserving_swap).quasiMeasurePreserving.ae
      (ae_koranyiSurface_prod_volumeIoiPow_of_ae hP)
  exact (TauCeti.ae_volumeIoiPow_iff (2 * n + 1) _).mp (Measure.ae_ae_of_ae_prod hswap)

private theorem measurable_dilation_polarProd :
    Measurable fun p : Metric.sphere (1 : HeisenbergGroupN n) 1 × Set.Ioi (0 : ℝ) ↦
      dilation (p.2 : ℝ) (p.1 : HeisenbergGroupN n) :=
  continuous_dilation_prod.measurable.comp
    ((measurable_subtypeVal.comp measurable_snd).prodMk
      (measurable_subtypeVal.comp measurable_fst))

/-- **Korányi polar Tonelli formula** (sphere outermost) for measurable `ℝ≥0∞`-valued functions. -/
theorem lintegral_eq_lintegral_koranyiSurface_lintegral_Ioi
    {f : HeisenbergGroupN n → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ η : HeisenbergGroupN n, f η =
      ∫⁻ ω : Metric.sphere (1 : HeisenbergGroupN n) 1,
        (∫⁻ r in Set.Ioi (0 : ℝ),
          ENNReal.ofReal (r ^ (2 * n + 1)) * f (dilation r (ω : HeisenbergGroupN n)))
        ∂koranyiSurfaceMeasure n := by
  calc ∫⁻ η : HeisenbergGroupN n, f η
      = ∫⁻ η : ({(1 : HeisenbergGroupN n)}ᶜ : Set (HeisenbergGroupN n)), f η
          ∂((volume : Measure (HeisenbergGroupN n)).comap Subtype.val) := by
        rw [lintegral_subtype_comap (measurableSet_singleton _).compl, restrict_compl_singleton]
    _ = ∫⁻ p : Metric.sphere (1 : HeisenbergGroupN n) 1 × Set.Ioi (0 : ℝ),
          f (dilation (p.2 : ℝ) (p.1 : HeisenbergGroupN n))
          ∂((koranyiSurfaceMeasure n).prod (Measure.volumeIoiPow (2 * n + 1))) := by
        rw [← (measurePreserving_homeomorphKoranyiSphereProd n).lintegral_comp_emb
          (homeomorphKoranyiSphereProd n).measurableEmbedding]
        refine lintegral_congr fun η ↦ ?_
        exact (congrArg f (dilation_koranyiNorm_mul_koranyiDirection η.val)).symm
    _ = _ := by
        refine (lintegral_prod _ (hf.comp measurable_dilation_polarProd).aemeasurable).trans
          (lintegral_congr fun ω ↦ ?_)
        exact TauCeti.lintegral_volumeIoiPow (2 * n + 1) fun r ↦
          f (dilation r (ω : HeisenbergGroupN n))

/-- **Korányi polar Tonelli formula** (sphere outermost) for a.e.-measurable `ℝ≥0∞`-valued
functions. -/
theorem lintegral_eq_lintegral_koranyiSurface_lintegral_Ioi_of_aemeasurable
    {f : HeisenbergGroupN n → ℝ≥0∞} (hf : AEMeasurable f volume) :
    ∫⁻ η : HeisenbergGroupN n, f η =
      ∫⁻ ω : Metric.sphere (1 : HeisenbergGroupN n) 1,
        (∫⁻ r in Set.Ioi (0 : ℝ),
          ENNReal.ofReal (r ^ (2 * n + 1)) * f (dilation r (ω : HeisenbergGroupN n)))
        ∂koranyiSurfaceMeasure n := by
  rw [lintegral_congr_ae hf.ae_eq_mk,
    lintegral_eq_lintegral_koranyiSurface_lintegral_Ioi hf.measurable_mk]
  refine lintegral_congr_ae ?_
  filter_upwards [ae_koranyiSurface_ae_Ioi_of_ae hf.ae_eq_mk] with ω hω
  refine setLIntegral_congr_fun_ae measurableSet_Ioi ?_
  filter_upwards [hω] with r hr hr_pos
  rw [hr hr_pos]

/-- **Korányi polar Tonelli formula** (radius outermost) for measurable `ℝ≥0∞`-valued functions. -/
theorem lintegral_eq_lintegral_Ioi_lintegral_koranyiSurface
    {f : HeisenbergGroupN n → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ η : HeisenbergGroupN n, f η =
      ∫⁻ r in Set.Ioi (0 : ℝ), ENNReal.ofReal (r ^ (2 * n + 1)) *
        ∫⁻ ω : Metric.sphere (1 : HeisenbergGroupN n) 1,
          f (dilation r (ω : HeisenbergGroupN n)) ∂koranyiSurfaceMeasure n := by
  calc ∫⁻ η : HeisenbergGroupN n, f η
      = ∫⁻ η : ({(1 : HeisenbergGroupN n)}ᶜ : Set (HeisenbergGroupN n)), f η
          ∂((volume : Measure (HeisenbergGroupN n)).comap Subtype.val) := by
        rw [lintegral_subtype_comap (measurableSet_singleton _).compl, restrict_compl_singleton]
    _ = ∫⁻ p : Metric.sphere (1 : HeisenbergGroupN n) 1 × Set.Ioi (0 : ℝ),
          f (dilation (p.2 : ℝ) (p.1 : HeisenbergGroupN n))
          ∂((koranyiSurfaceMeasure n).prod (Measure.volumeIoiPow (2 * n + 1))) := by
        rw [← (measurePreserving_homeomorphKoranyiSphereProd n).lintegral_comp_emb
          (homeomorphKoranyiSphereProd n).measurableEmbedding]
        refine lintegral_congr fun η ↦ ?_
        exact (congrArg f (dilation_koranyiNorm_mul_koranyiDirection η.val)).symm
    _ = ∫⁻ r : Set.Ioi (0 : ℝ),
          (∫⁻ ω : Metric.sphere (1 : HeisenbergGroupN n) 1,
            f (dilation (r : ℝ) (ω : HeisenbergGroupN n)) ∂koranyiSurfaceMeasure n)
          ∂(Measure.volumeIoiPow (2 * n + 1)) :=
        lintegral_prod_symm _ (hf.comp measurable_dilation_polarProd).aemeasurable
    _ = _ :=
        TauCeti.lintegral_volumeIoiPow (2 * n + 1) fun r ↦
          ∫⁻ ω : Metric.sphere (1 : HeisenbergGroupN n) 1,
            f (dilation r (ω : HeisenbergGroupN n)) ∂koranyiSurfaceMeasure n

/-- **Korányi polar Tonelli formula** (radius outermost) for a.e.-measurable `ℝ≥0∞`-valued
functions. -/
theorem lintegral_eq_lintegral_Ioi_lintegral_koranyiSurface_of_aemeasurable
    {f : HeisenbergGroupN n → ℝ≥0∞} (hf : AEMeasurable f volume) :
    ∫⁻ η : HeisenbergGroupN n, f η =
      ∫⁻ r in Set.Ioi (0 : ℝ), ENNReal.ofReal (r ^ (2 * n + 1)) *
        ∫⁻ ω : Metric.sphere (1 : HeisenbergGroupN n) 1,
          f (dilation r (ω : HeisenbergGroupN n)) ∂koranyiSurfaceMeasure n := by
  rw [lintegral_congr_ae hf.ae_eq_mk,
    lintegral_eq_lintegral_Ioi_lintegral_koranyiSurface hf.measurable_mk]
  refine setLIntegral_congr_fun_ae measurableSet_Ioi ?_
  filter_upwards [ae_Ioi_ae_koranyiSurface_of_ae hf.ae_eq_mk] with r hr hr_pos
  congr 1
  exact lintegral_congr_ae ((hr hr_pos).mono fun ω hω ↦ hω.symm)

/-- **Korányi polar integrability equivalence**: a function on `HeisenbergGroupN n` is integrable
against Haar measure if and only if its polar pullback is integrable against
$\sigma_n \otimes r^{2n+1}\,dr$. -/
theorem integrable_iff_integrable_prod_koranyiSurface
    {E : Type*} [NormedAddCommGroup E]
    (f : HeisenbergGroupN n → E) :
    Integrable f (volume : Measure (HeisenbergGroupN n)) ↔
      Integrable (fun p : Metric.sphere (1 : HeisenbergGroupN n) 1 × Set.Ioi (0 : ℝ) ↦
          f (dilation (p.2 : ℝ) (p.1 : HeisenbergGroupN n)))
        ((koranyiSurfaceMeasure n).prod (Measure.volumeIoiPow (2 * n + 1))) := by
  rw [← restrict_compl_singleton (μ := (volume : Measure (HeisenbergGroupN n))) 1,
    ← IntegrableOn, integrableOn_iff_comap_subtypeVal (measurableSet_singleton _).compl,
    ← (measurePreserving_homeomorphKoranyiSphereProd n).integrable_comp_emb
      (homeomorphKoranyiSphereProd n).measurableEmbedding]
  have hfun : (fun p : Metric.sphere (1 : HeisenbergGroupN n) 1 × Set.Ioi (0 : ℝ) ↦
      f (dilation (p.2 : ℝ) (p.1 : HeisenbergGroupN n))) ∘ homeomorphKoranyiSphereProd n =
      fun η : ({(1 : HeisenbergGroupN n)}ᶜ : Set (HeisenbergGroupN n)) ↦
        f (η : HeisenbergGroupN n) := by
    ext η
    exact congrArg f (dilation_koranyiNorm_mul_koranyiDirection η.val)
  rw [hfun]
  rfl

/-- **Korányi polar product-measure Fubini bridge** for integrable functions. -/
theorem integrable_and_integral_eq_integral_prod_koranyiSurface
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : HeisenbergGroupN n → E) (hf : Integrable f (volume : Measure (HeisenbergGroupN n))) :
    Integrable (fun p : Metric.sphere (1 : HeisenbergGroupN n) 1 × Set.Ioi (0 : ℝ) ↦
        f (dilation (p.2 : ℝ) (p.1 : HeisenbergGroupN n)))
      ((koranyiSurfaceMeasure n).prod (Measure.volumeIoiPow (2 * n + 1))) ∧
    ∫ η : HeisenbergGroupN n, f η =
      ∫ p : Metric.sphere (1 : HeisenbergGroupN n) 1 × Set.Ioi (0 : ℝ),
        f (dilation (p.2 : ℝ) (p.1 : HeisenbergGroupN n))
      ∂((koranyiSurfaceMeasure n).prod (Measure.volumeIoiPow (2 * n + 1))) := by
  refine ⟨(integrable_iff_integrable_prod_koranyiSurface f).mp hf, ?_⟩
  let g : Metric.sphere (1 : HeisenbergGroupN n) 1 × Set.Ioi (0 : ℝ) → E :=
    fun p ↦ f (dilation (p.2 : ℝ) (p.1 : HeisenbergGroupN n))
  have hg : g ∘ homeomorphKoranyiSphereProd n = fun η : ({(1 : HeisenbergGroupN n)}ᶜ : Set _) ↦
      f (η : HeisenbergGroupN n) := by
    ext η
    exact congrArg f (dilation_koranyiNorm_mul_koranyiDirection η.val)
  calc ∫ η : HeisenbergGroupN n, f η
      = ∫ η : ({(1 : HeisenbergGroupN n)}ᶜ : Set (HeisenbergGroupN n)), f η
          ∂((volume : Measure (HeisenbergGroupN n)).comap Subtype.val) := by
        rw [integral_subtype_comap (measurableSet_singleton _).compl f, restrict_compl_singleton]
    _ = ∫ p, g p ∂((koranyiSurfaceMeasure n).prod (Measure.volumeIoiPow (2 * n + 1))) := by
        rw [← (measurePreserving_homeomorphKoranyiSphereProd n).integral_comp
          (homeomorphKoranyiSphereProd n).measurableEmbedding g]
        exact integral_congr_ae (ae_of_all _ fun η ↦ (congrFun hg η).symm)

/-- **Korányi polar Fubini formula** (sphere outermost) for integrable functions. -/
theorem integral_eq_integral_koranyiSurface_integral_Ioi
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : HeisenbergGroupN n → E) (hf : Integrable f (volume : Measure (HeisenbergGroupN n))) :
    ∫ η : HeisenbergGroupN n, f η =
      ∫ ω : Metric.sphere (1 : HeisenbergGroupN n) 1,
        (∫ r in Set.Ioi (0 : ℝ),
          r ^ (2 * n + 1) • f (dilation r (ω : HeisenbergGroupN n)))
        ∂koranyiSurfaceMeasure n := by
  obtain ⟨hint, heq⟩ := integrable_and_integral_eq_integral_prod_koranyiSurface f hf
  rw [heq, integral_prod _ hint]
  exact integral_congr_ae (ae_of_all _ fun ω ↦
    TauCeti.integral_volumeIoiPow (2 * n + 1) fun r ↦ f (dilation r (ω : HeisenbergGroupN n)))

/-- **Korányi polar Fubini formula** (radius outermost) for integrable functions. -/
theorem integral_eq_integral_Ioi_integral_koranyiSurface
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : HeisenbergGroupN n → E) (hf : Integrable f (volume : Measure (HeisenbergGroupN n))) :
    ∫ η : HeisenbergGroupN n, f η =
      ∫ r in Set.Ioi (0 : ℝ), r ^ (2 * n + 1) •
        ∫ ω : Metric.sphere (1 : HeisenbergGroupN n) 1,
          f (dilation r (ω : HeisenbergGroupN n)) ∂koranyiSurfaceMeasure n := by
  obtain ⟨hint, heq⟩ := integrable_and_integral_eq_integral_prod_koranyiSurface f hf
  rw [heq, integral_prod_symm _ hint]
  exact TauCeti.integral_volumeIoiPow (2 * n + 1)
    fun r ↦ ∫ ω : Metric.sphere (1 : HeisenbergGroupN n) 1,
      f (dilation r (ω : HeisenbergGroupN n)) ∂koranyiSurfaceMeasure n

/-- **Korányi polar Tonelli integration over an open ball** $B(1, R)$ ($R \in \mathbb{R}$). -/
theorem setLIntegral_ball_eq_lintegral_Ioo
    {f : HeisenbergGroupN n → ℝ≥0∞} (hf : Measurable f) (R : ℝ) :
    ∫⁻ η in Metric.ball (1 : HeisenbergGroupN n) R, f η =
      ∫⁻ r in Set.Ioo (0 : ℝ) R, ENNReal.ofReal (r ^ (2 * n + 1)) *
        ∫⁻ ω : Metric.sphere (1 : HeisenbergGroupN n) 1,
          f (dilation r (ω : HeisenbergGroupN n)) ∂koranyiSurfaceMeasure n := by
  rw [← lintegral_indicator measurableSet_ball,
    lintegral_eq_lintegral_Ioi_lintegral_koranyiSurface (hf.indicator measurableSet_ball)]
  have hinner : ∀ r ∈ Set.Ioi (0 : ℝ),
      ENNReal.ofReal (r ^ (2 * n + 1)) *
        ∫⁻ ω : Metric.sphere (1 : HeisenbergGroupN n) 1,
          (Metric.ball (1 : HeisenbergGroupN n) R).indicator f
            (dilation r (ω : HeisenbergGroupN n)) ∂koranyiSurfaceMeasure n =
        (Set.Iio R).indicator (fun r ↦ ENNReal.ofReal (r ^ (2 * n + 1)) *
          ∫⁻ ω : Metric.sphere (1 : HeisenbergGroupN n) 1,
            f (dilation r (ω : HeisenbergGroupN n)) ∂koranyiSurfaceMeasure n) r := by
    intro r hr
    have hmem : ∀ ω : Metric.sphere (1 : HeisenbergGroupN n) 1,
        dilation r (ω : HeisenbergGroupN n) ∈ Metric.ball (1 : HeisenbergGroupN n) R ↔ r < R := by
      intro ω
      rw [Metric.mem_ball, dist_one_right, koranyiNorm_dilation, abs_of_pos hr,
        koranyiNorm_coe_sphere, mul_one]
    by_cases hrR : r < R
    · rw [indicator_of_mem (mem_Iio.mpr hrR)]
      simp_rw [indicator_of_mem ((hmem _).mpr hrR)]
    · rw [indicator_of_notMem (by simpa using hrR)]
      simp_rw [indicator_of_notMem ((not_congr (hmem _)).mpr hrR)]
      simp
  rw [setLIntegral_congr_fun measurableSet_Ioi hinner, setLIntegral_indicator measurableSet_Iio,
    Iio_inter_Ioi]

/-- **Korányi polar Tonelli integration over the exterior of a ball**
$\mathbf{H}_n \setminus B(1, R)$ ($R \ge 0$). -/
theorem setLIntegral_compl_ball_eq_lintegral_Ioi
    {f : HeisenbergGroupN n → ℝ≥0∞} (hf : Measurable f) {R : ℝ} (hR : 0 ≤ R) :
    ∫⁻ η in (Metric.ball (1 : HeisenbergGroupN n) R)ᶜ, f η =
      ∫⁻ r in Set.Ioi R, ENNReal.ofReal (r ^ (2 * n + 1)) *
        ∫⁻ ω : Metric.sphere (1 : HeisenbergGroupN n) 1,
          f (dilation r (ω : HeisenbergGroupN n)) ∂koranyiSurfaceMeasure n := by
  have hmeas : MeasurableSet (Metric.ball (1 : HeisenbergGroupN n) R)ᶜ :=
    measurableSet_ball.compl
  rw [← lintegral_indicator hmeas,
    lintegral_eq_lintegral_Ioi_lintegral_koranyiSurface (hf.indicator hmeas)]
  have hinner : ∀ r ∈ Set.Ioi (0 : ℝ),
      ENNReal.ofReal (r ^ (2 * n + 1)) *
        ∫⁻ ω : Metric.sphere (1 : HeisenbergGroupN n) 1,
          (Metric.ball (1 : HeisenbergGroupN n) R)ᶜ.indicator f
            (dilation r (ω : HeisenbergGroupN n)) ∂koranyiSurfaceMeasure n =
        (Set.Ici R).indicator (fun r ↦ ENNReal.ofReal (r ^ (2 * n + 1)) *
          ∫⁻ ω : Metric.sphere (1 : HeisenbergGroupN n) 1,
            f (dilation r (ω : HeisenbergGroupN n)) ∂koranyiSurfaceMeasure n) r := by
    intro r hr
    have hmem : ∀ ω : Metric.sphere (1 : HeisenbergGroupN n) 1,
        dilation r (ω : HeisenbergGroupN n) ∈ (Metric.ball (1 : HeisenbergGroupN n) R)ᶜ ↔
          R ≤ r := by
      intro ω
      rw [mem_compl_iff, Metric.mem_ball, dist_one_right, koranyiNorm_dilation, abs_of_pos hr,
        koranyiNorm_coe_sphere, mul_one, not_lt]
    by_cases hRr : R ≤ r
    · rw [indicator_of_mem (mem_Ici.mpr hRr)]
      simp_rw [indicator_of_mem ((hmem _).mpr hRr)]
    · rw [indicator_of_notMem (by simpa using hRr)]
      simp_rw [indicator_of_notMem ((not_congr (hmem _)).mpr hRr)]
      simp
  rw [setLIntegral_congr_fun measurableSet_Ioi hinner, setLIntegral_indicator measurableSet_Ici]
  rcases hR.eq_or_lt with rfl | hRpos
  · simp
  · rw [Set.inter_eq_left.mpr (Set.Ici_subset_Ioi.mpr hRpos)]
    exact setLIntegral_congr Ioi_ae_eq_Ici.symm

/-- **Korányi polar Fubini integration over an open ball** $B(1, R)$ ($R \in \mathbb{R}$). -/
theorem setIntegral_ball_eq_integral_Ioo
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : HeisenbergGroupN n → E} {R : ℝ}
    (hf : IntegrableOn f (Metric.ball (1 : HeisenbergGroupN n) R) volume) :
    ∫ η in Metric.ball (1 : HeisenbergGroupN n) R, f η =
      ∫ r in Set.Ioo (0 : ℝ) R, r ^ (2 * n + 1) •
        ∫ ω : Metric.sphere (1 : HeisenbergGroupN n) 1,
          f (dilation r (ω : HeisenbergGroupN n)) ∂koranyiSurfaceMeasure n := by
  have hint : Integrable ((Metric.ball (1 : HeisenbergGroupN n) R).indicator f) volume :=
    hf.integrable_indicator measurableSet_ball
  rw [← integral_indicator measurableSet_ball,
    integral_eq_integral_Ioi_integral_koranyiSurface _ hint]
  have hinner : ∀ r ∈ Set.Ioi (0 : ℝ), r ^ (2 * n + 1) •
      ∫ ω : Metric.sphere (1 : HeisenbergGroupN n) 1,
        (Metric.ball (1 : HeisenbergGroupN n) R).indicator f
          (dilation r (ω : HeisenbergGroupN n)) ∂koranyiSurfaceMeasure n =
        (Set.Iio R).indicator (fun r ↦ r ^ (2 * n + 1) •
          ∫ ω : Metric.sphere (1 : HeisenbergGroupN n) 1,
            f (dilation r (ω : HeisenbergGroupN n)) ∂koranyiSurfaceMeasure n) r := by
    intro r hr
    have hmem : ∀ ω : Metric.sphere (1 : HeisenbergGroupN n) 1,
        dilation r (ω : HeisenbergGroupN n) ∈ Metric.ball (1 : HeisenbergGroupN n) R ↔ r < R := by
      intro ω
      rw [Metric.mem_ball, dist_one_right, koranyiNorm_dilation, abs_of_pos hr,
        koranyiNorm_coe_sphere, mul_one]
    by_cases hrR : r < R
    · rw [indicator_of_mem (mem_Iio.mpr hrR)]
      simp_rw [indicator_of_mem ((hmem _).mpr hrR)]
    · rw [indicator_of_notMem (by simpa using hrR)]
      simp_rw [indicator_of_notMem ((not_congr (hmem _)).mpr hrR)]
      simp
  rw [setIntegral_congr_fun measurableSet_Ioi hinner, setIntegral_indicator measurableSet_Iio,
    Ioi_inter_Iio]

end PolarIntegration

/-! ### 4. Closed-Form Gamma Formula for Unit-Ball Volume and Sphere Area -/

section UnitBallVolume

/-- Exact Korányi unit-ball volume on $\mathbf{H}_0$: $\omega_0 = 2$. -/
theorem unitKoranyiBallVol_zero : unitKoranyiBallVol 0 = 2 := by
  rw [unitKoranyiBallVol_def, volume_def,
    Measure.map_apply measurableEquivProd.symm.measurable measurableSet_closedBall]
  have hpre : measurableEquivProd.symm ⁻¹' Metric.closedBall (1 : HeisenbergGroupN 0) 1 =
      Set.univ ×ˢ (Set.univ ×ˢ Set.Icc (-1 : ℝ) 1) := by
    ext ⟨x, y, τ⟩
    have hx : x = 0 := Subsingleton.elim x 0
    have hy : y = 0 := Subsingleton.elim y 0
    simp only [mem_preimage, measurableEquivProd_symm_apply, Metric.mem_closedBall, dist_one_right,
      koranyiNorm_def, hx, hy, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
      add_zero, zero_add, Real.sqrt_sq_eq_abs, mem_prod, mem_univ, true_and, mem_Icc]
    constructor
    · intro h
      have hsq : |τ| ≤ 1 := by
        have := Real.sqrt_le_iff.mp h
        linarith
      exact abs_le.mp hsq
    · intro h
      rw [Real.sqrt_le_iff]
      exact ⟨by norm_num, by rw [one_pow]; exact abs_le.mpr h⟩
  have hfin0 : (volume : Measure (EuclideanSpace ℝ (Fin 0))) Set.univ = 1 := by
    rw [← (PiLp.volume_preserving_toLp (Fin 0)).map_eq,
      Measure.map_apply (PiLp.volume_preserving_toLp (Fin 0)).measurable MeasurableSet.univ,
      preimage_univ, volume_pi, Measure.pi_univ]
    simp
  rw [hpre, Measure.volume_eq_prod, Measure.volume_eq_prod, Measure.prod_prod, Measure.prod_prod,
    hfin0, Real.volume_Icc]
  norm_num

/-- Real-valued Korányi unit-ball volume on $\mathbf{H}_0$: $\omega_0 = 2$. -/
theorem unitKoranyiBallVol_toReal_zero : (unitKoranyiBallVol 0).toReal = 2 := by
  rw [unitKoranyiBallVol_zero]
  norm_num

/-- Exact Korányi unit-sphere area on $\mathbf{H}_0$: $|\mathbf{S}_{\mathbf{H}_0}| = 4$. -/
theorem koranyiSphereArea_zero : koranyiSphereArea 0 = 4 := by
  rw [koranyiSphereArea_eq, unitKoranyiBallVol_toReal_zero]
  norm_num

private noncomputable def horizPairEquiv (n : ℕ) :
    HeisenbergGroupN n ≃ᵐ
      WithLp 2 (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) × ℝ :=
  measurableEquivProd.trans <|
    MeasurableEquiv.prodAssoc.symm.trans <|
      MeasurableEquiv.prodCongr (MeasurableEquiv.toLp 2 _) (.refl ℝ)

private theorem measurePreserving_horizPairEquiv_symm (n : ℕ) :
    MeasurePreserving (horizPairEquiv n).symm volume volume := by
  have h1 : MeasurePreserving (measurableEquivProd (n := n)).symm
      volume (volume : Measure (HeisenbergGroupN n)) := by
    rw [volume_def]
    exact measurableEquivProd.symm.measurable.measurePreserving volume
  have h2 : MeasurePreserving
      (MeasurableEquiv.prodAssoc :
        (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) × ℝ ≃ᵐ
          EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) × ℝ) volume volume :=
    volume_preserving_prodAssoc
  have h3 : MeasurePreserving
      (MeasurableEquiv.prodCongr
        (MeasurableEquiv.toLp 2 (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n))).symm
        (MeasurableEquiv.refl ℝ)) volume volume :=
    (WithLp.volume_preserving_ofLp (EuclideanSpace ℝ (Fin n))
      (EuclideanSpace ℝ (Fin n))).prod (MeasurePreserving.id volume)
  exact h1.comp (h2.comp h3)

private theorem horizPairEquiv_symm_mem_closedBall {n : ℕ}
    (p : WithLp 2 (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) × ℝ) :
    (horizPairEquiv n).symm p ∈ Metric.closedBall (1 : HeisenbergGroupN n) 1 ↔
      ‖p.1‖ ^ 4 + p.2 ^ 2 ≤ 1 := by
  have hnorm : ‖(WithLp.ofLp p.1).1‖ ^ 2 + ‖(WithLp.ofLp p.1).2‖ ^ 2 = ‖p.1‖ ^ 2 :=
    (WithLp.prod_norm_sq_eq_of_L2 p.1).symm
  have heq : ((horizPairEquiv n).symm p) =
      ⟨(WithLp.ofLp p.1).1, (WithLp.ofLp p.1).2, p.2⟩ := rfl
  rw [Metric.mem_closedBall, dist_one_right, heq, koranyiNorm_def]
  have h4 : (‖(WithLp.ofLp p.1).1‖ ^ 2 + ‖(WithLp.ofLp p.1).2‖ ^ 2) ^ 2 + p.2 ^ 2 =
      ‖p.1‖ ^ 4 + p.2 ^ 2 := by
    rw [hnorm]; ring
  rw [h4]
  constructor
  · intro h
    have h2 : Real.sqrt (‖p.1‖ ^ 4 + p.2 ^ 2) ≤ 1 := by
      have := Real.sqrt_le_iff.mp h
      simpa using this.2
    have := Real.sqrt_le_iff.mp h2
    simpa using this.2
  · intro h
    refine Real.sqrt_le_iff.mpr ⟨by norm_num, ?_⟩
    rw [one_pow]
    exact Real.sqrt_le_iff.mpr ⟨by norm_num, by simpa using h⟩

private theorem unitKoranyiBallVol_toReal_eq_integral_horiz (n : ℕ) :
    (unitKoranyiBallVol n).toReal =
      ∫ z in Metric.ball (0 : WithLp 2 (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n))) 1,
        2 * Real.sqrt (1 - ‖z‖ ^ 4) := by
  let E := WithLp 2 (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n))
  have hball : unitKoranyiBallVol n =
      (volume : Measure (E × ℝ)) {p : E × ℝ | ‖p.1‖ ^ 4 + p.2 ^ 2 ≤ 1} := by
    rw [unitKoranyiBallVol_def, ← (measurePreserving_horizPairEquiv_symm n).measure_preimage
      measurableSet_closedBall.nullMeasurableSet]
    congr 1
    ext p
    exact horizPairEquiv_symm_mem_closedBall p
  have hmeas_set : MeasurableSet {p : E × ℝ | ‖p.1‖ ^ 4 + p.2 ^ 2 ≤ 1} := by
    have hc : Continuous fun p : E × ℝ ↦ ‖p.1‖ ^ 4 + p.2 ^ 2 :=
      ((continuous_norm.comp continuous_fst).pow 4).add (continuous_snd.pow 2)
    exact (isClosed_le hc continuous_const).measurableSet
  have hslice : ∀ z : E, volume {τ : ℝ | ‖z‖ ^ 4 + τ ^ 2 ≤ 1} =
      (Metric.ball (0 : E) 1).indicator
        (fun z ↦ ENNReal.ofReal (2 * Real.sqrt (1 - ‖z‖ ^ 4))) z := by
    intro z
    by_cases hz : z ∈ Metric.ball (0 : E) 1
    · rw [indicator_of_mem hz]
      have hz1 : ‖z‖ < 1 := by simpa [Metric.mem_ball] using hz
      have hsub_pos : 0 < 1 - ‖z‖ ^ 4 := by
        have hpow : ‖z‖ ^ 4 < 1 := pow_lt_one₀ (norm_nonneg z) hz1 (by norm_num)
        linarith
      have hset : {τ : ℝ | ‖z‖ ^ 4 + τ ^ 2 ≤ 1} =
          Set.Icc (-Real.sqrt (1 - ‖z‖ ^ 4)) (Real.sqrt (1 - ‖z‖ ^ 4)) := by
        ext τ
        simp only [mem_ofPred_eq, mem_Icc, ← abs_le, ← sq_le_sq₀ (abs_nonneg τ)
          (Real.sqrt_nonneg _), sq_abs, Real.sq_sqrt hsub_pos.le]
        constructor <;> intro h <;> linarith
      rw [hset, Real.volume_Icc]
      congr 1
      ring
    · rw [indicator_of_notMem hz]
      have hz1 : 1 ≤ ‖z‖ := by simpa [Metric.mem_ball] using hz
      have hpow : 1 ≤ ‖z‖ ^ 4 := one_le_pow₀ hz1
      have hsub : {τ : ℝ | ‖z‖ ^ 4 + τ ^ 2 ≤ 1} ⊆ ({0} : Set ℝ) := fun τ hτ ↦ by
        have hτ0 : τ ^ 2 ≤ 0 := by linarith [mem_ofPred_eq.mp hτ]
        have hsq : τ ^ 2 = 0 := le_antisymm hτ0 (sq_nonneg τ)
        exact mem_singleton_iff.mpr (sq_eq_zero_iff.mp hsq)
      exact measure_mono_null hsub (measure_singleton 0)
  have hlint : unitKoranyiBallVol n =
      ∫⁻ z in Metric.ball (0 : E) 1, ENNReal.ofReal (2 * Real.sqrt (1 - ‖z‖ ^ 4)) := by
    rw [hball, Measure.volume_eq_prod, Measure.prod_apply hmeas_set]
    simp_rw [show ∀ z : E, Prod.mk z ⁻¹' {p : E × ℝ | ‖p.1‖ ^ 4 + p.2 ^ 2 ≤ 1} =
        {τ : ℝ | ‖z‖ ^ 4 + τ ^ 2 ≤ 1} from fun _ ↦ rfl, hslice,
      lintegral_indicator measurableSet_ball]
  have hint : IntegrableOn (fun z : E ↦ 2 * Real.sqrt (1 - ‖z‖ ^ 4)) (Metric.ball (0 : E) 1) := by
    have hc : Continuous fun z : E ↦ 2 * Real.sqrt (1 - ‖z‖ ^ 4) := by fun_prop
    exact (hc.continuousOn.integrableOn_compact (isCompact_closedBall 0 1)).mono_set
      Metric.ball_subset_closedBall
  have hnn : 0 ≤ᵐ[volume.restrict (Metric.ball (0 : E) 1)] fun z : E ↦
      2 * Real.sqrt (1 - ‖z‖ ^ 4) :=
    ae_of_all _ fun z ↦ mul_nonneg zero_le_two (Real.sqrt_nonneg _)
  rw [hlint, ← ofReal_integral_eq_lintegral_ofReal hint hnn,
    ENNReal.toReal_ofReal (integral_nonneg fun _ ↦ mul_nonneg zero_le_two (Real.sqrt_nonneg _))]

private theorem integral_Ioo_rpow_sqrt_one_sub_pow_four {n : ℕ} (hn : 1 ≤ n) :
    ∫ r in Set.Ioo (0 : ℝ) 1, r ^ (2 * n - 1) * Real.sqrt (1 - r ^ 4) =
      ProbabilityTheory.beta ((n : ℝ) / 2) (3 / 2) / 4 := by
  have hchart : (fun r : ℝ ↦ r ^ (4 : ℕ)) '' Set.Ioo (0 : ℝ) 1 = Set.Ioo (0 : ℝ) 1 := by
    ext u
    constructor
    · rintro ⟨r, hr, rfl⟩
      exact ⟨pow_pos hr.1 4, pow_lt_one₀ hr.1.le hr.2 (by norm_num)⟩
    · intro hu
      refine ⟨u ^ (1 / 4 : ℝ), ⟨Real.rpow_pos_of_pos hu.1 _,
        Real.rpow_lt_one hu.1.le hu.2 (by norm_num)⟩, ?_⟩
      dsimp only
      rw [← Real.rpow_natCast, ← Real.rpow_mul hu.1.le]
      norm_num
  have hderiv : ∀ r ∈ Set.Ioo (0 : ℝ) 1,
      HasDerivWithinAt (fun r : ℝ ↦ r ^ (4 : ℕ)) (4 * r ^ 3) (Set.Ioo 0 1) r := fun r _ ↦ by
    simpa using (hasDerivAt_pow 4 r).hasDerivWithinAt
  have hinj : InjOn (fun r : ℝ ↦ r ^ (4 : ℕ)) (Set.Ioo 0 1) := fun x hx y hy hxy ↦
    (pow_left_inj₀ hx.1.le hy.1.le (by norm_num)).mp hxy
  have hsub := integral_image_eq_integral_abs_deriv_smul measurableSet_Ioo hderiv hinj
    (fun u : ℝ ↦ u ^ ((n : ℝ) / 2 - 1) * (1 - u) ^ ((3 : ℝ) / 2 - 1))
  rw [hchart] at hsub
  have hcongr : ∀ r ∈ Set.Ioo (0 : ℝ) 1,
      |4 * r ^ 3| • ((r ^ 4) ^ ((n : ℝ) / 2 - 1) * (1 - r ^ 4) ^ ((3 : ℝ) / 2 - 1)) =
        4 * (r ^ (2 * n - 1) * Real.sqrt (1 - r ^ 4)) := by
    intro r hr
    have hr0 : 0 < r := hr.1
    have hpow4 : (r ^ 4) ^ ((n : ℝ) / 2 - 1) = r ^ (2 * (n : ℝ) - 4) := by
      rw [← Real.rpow_natCast r 4, ← Real.rpow_mul hr0.le]
      congr 1
      push_cast
      ring
    have hr_exp : r ^ 3 * r ^ (2 * (n : ℝ) - 4) = r ^ (2 * n - 1) := by
      rw [← Real.rpow_natCast r 3, ← Real.rpow_add hr0, ← Real.rpow_natCast r (2 * n - 1)]
      congr 1
      have h2n : 1 ≤ 2 * n := by omega
      rw [Nat.cast_sub h2n]
      push_cast
      ring
    have hsqrt : (1 - r ^ 4) ^ ((3 : ℝ) / 2 - 1) = Real.sqrt (1 - r ^ 4) := by
      rw [show (3 : ℝ) / 2 - 1 = 1 / 2 by norm_num, Real.sqrt_eq_rpow]
    rw [smul_eq_mul, abs_of_pos (by positivity), hpow4, hsqrt]
    calc (4 * r ^ 3) * (r ^ (2 * (n : ℝ) - 4) * Real.sqrt (1 - r ^ 4))
        = 4 * ((r ^ 3 * r ^ (2 * (n : ℝ) - 4)) * Real.sqrt (1 - r ^ 4)) := by ring
      _ = 4 * (r ^ (2 * n - 1) * Real.sqrt (1 - r ^ 4)) := by rw [hr_exp]
  rw [setIntegral_congr_fun measurableSet_Ioo hcongr, integral_const_mul,
    ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le zero_le_one,
    TauCeti.integral_rpow_mul_one_sub_rpow (by positivity) (by norm_num)] at hsub
  linarith

/-- **Closed-form Gamma formula for the Korányi unit-ball volume** ($n \ge 1$):
$$\omega_n = \frac{\pi^{n + 1/2}\,\Gamma(n/2)}{(n + 1)\,\Gamma(n)\,\Gamma((n + 1)/2)}.$$ -/
theorem unitKoranyiBallVol_toReal_eq_gamma {n : ℕ} (hn : 1 ≤ n) :
    (unitKoranyiBallVol n).toReal =
      Real.pi ^ ((n : ℝ) + 1 / 2) * Real.Gamma ((n : ℝ) / 2) /
        ((n + 1 : ℝ) * Real.Gamma n * Real.Gamma (((n : ℝ) + 1) / 2)) := by
  let E := WithLp 2 (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n))
  have hfin : Module.finrank ℝ E = 2 * n := by
    rw [(WithLp.linearEquiv 2 ℝ _).finrank_eq, Module.finrank_prod,
      finrank_euclideanSpace_fin, two_mul]
  have hn_pos : 0 < 2 * n := by omega
  have : Nontrivial E := Module.nontrivial_of_finrank_pos (hfin ▸ hn_pos)
  have hint : IntegrableOn (fun z : E ↦ 2 * Real.sqrt (1 - ‖z‖ ^ 4)) (Metric.ball (0 : E) 1) := by
    have hc : Continuous fun z : E ↦ 2 * Real.sqrt (1 - ‖z‖ ^ 4) := by fun_prop
    exact (hc.continuousOn.integrableOn_compact (isCompact_closedBall 0 1)).mono_set
      Metric.ball_subset_closedBall
  have hpol := TauCeti.setIntegral_ball_zero_eq_integral_Ioo hint
  rw [hfin] at hpol
  have hsphere : ∀ r ∈ Set.Ioo (0 : ℝ) 1,
      r ^ (2 * n - 1) • ∫ u : Metric.sphere (0 : E) 1,
        2 * Real.sqrt (1 - ‖r • (u : E)‖ ^ 4) ∂(volume : Measure E).toSphere =
      (2 * (volume : Measure E).toSphere.real Set.univ) *
        (r ^ (2 * n - 1) * Real.sqrt (1 - r ^ 4)) := by
    intro r hr
    have hnorm : ∀ u : Metric.sphere (0 : E) 1, ‖r • (u : E)‖ = r := fun u ↦ by
      rw [norm_smul, Real.norm_of_nonneg hr.1.le, norm_eq_of_mem_sphere u, mul_one]
    simp_rw [hnorm, integral_const, smul_eq_mul]
    ring
  rw [setIntegral_congr_fun measurableSet_Ioo hsphere] at hpol
  have hpol' : ∫ z in Metric.ball (0 : E) 1, 2 * Real.sqrt (1 - ‖z‖ ^ 4) =
      (2 * (volume : Measure E).toSphere.real Set.univ) *
        (ProbabilityTheory.beta ((n : ℝ) / 2) (3 / 2) / 4) := by
    rw [hpol, integral_const_mul, integral_Ioo_rpow_sqrt_one_sub_pow_four hn]
  have hσ : (volume : Measure E).toSphere.real Set.univ =
      2 * Real.pi ^ (n : ℝ) / Real.Gamma n := by
    have hto := TauCeti.toSphere_volume_apply_univ (E := E)
    rw [hfin] at hto
    have htwo : ((2 * n : ℕ) : ℝ) / 2 = (n : ℝ) := by push_cast; ring
    rw [htwo] at hto
    rw [Measure.real, hto, ENNReal.toReal_ofReal (by positivity)]
  rw [unitKoranyiBallVol_toReal_eq_integral_horiz, hpol', hσ,
    ProbabilityTheory.beta]
  have hG32 : Real.Gamma (3 / 2 : ℝ) = Real.sqrt Real.pi / 2 := by
    rw [show (3 / 2 : ℝ) = (1 / 2 : ℝ) + 1 by norm_num,
      Real.Gamma_add_one (by norm_num), Real.Gamma_one_half_eq]
    ring
  have hGstep : Real.Gamma ((n : ℝ) / 2 + 3 / 2) =
      (((n : ℝ) + 1) / 2) * Real.Gamma (((n : ℝ) + 1) / 2) := by
    rw [show (n : ℝ) / 2 + 3 / 2 = ((n : ℝ) + 1) / 2 + 1 by ring,
      Real.Gamma_add_one (by positivity)]
  have hpi : Real.pi ^ (n : ℝ) * Real.sqrt Real.pi = Real.pi ^ ((n : ℝ) + 1 / 2) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_add Real.pi_pos]
  have hGn : Real.Gamma (n : ℝ) ≠ 0 := (Real.Gamma_pos_of_pos (by positivity)).ne'
  have hGnh : Real.Gamma (((n : ℝ) + 1) / 2) ≠ 0 := (Real.Gamma_pos_of_pos (by positivity)).ne'
  have hn1 : (n : ℝ) + 1 ≠ 0 := by positivity
  rw [hG32, hGstep]
  calc (2 * (2 * Real.pi ^ (n : ℝ) / Real.Gamma n)) *
        (Real.Gamma ((n : ℝ) / 2) * (Real.sqrt Real.pi / 2) /
          (((n : ℝ) + 1) / 2 * Real.Gamma (((n : ℝ) + 1) / 2)) / 4)
      = (Real.pi ^ (n : ℝ) * Real.sqrt Real.pi) * Real.Gamma ((n : ℝ) / 2) /
          ((n + 1 : ℝ) * Real.Gamma n * Real.Gamma (((n : ℝ) + 1) / 2)) := by
        field_simp [hGn, hGnh, hn1]
        norm_num
    _ = _ := by rw [hpi]

/-- **Closed-form Gamma formula for the Korányi unit-sphere area** ($n \ge 1$). -/
theorem koranyiSphereArea_eq_gamma {n : ℕ} (hn : 1 ≤ n) :
    koranyiSphereArea n =
      (2 * n + 2 : ℝ) * (Real.pi ^ ((n : ℝ) + 1 / 2) * Real.Gamma ((n : ℝ) / 2) /
        ((n + 1 : ℝ) * Real.Gamma n * Real.Gamma (((n : ℝ) + 1) / 2))) := by
  rw [koranyiSphereArea_eq, unitKoranyiBallVol_toReal_eq_gamma hn]

/-- Concrete $n = 1$ witness: the Korányi unit ball in $\mathbf{H}_1$ has volume $\pi^2 / 2$. -/
theorem unitKoranyiBallVol_toReal_one : (unitKoranyiBallVol 1).toReal = Real.pi ^ 2 / 2 := by
  rw [unitKoranyiBallVol_toReal_eq_gamma le_rfl]
  norm_num [Real.Gamma_one_half_eq]
  have hpi : Real.pi ^ (3 / 2 : ℝ) * Real.sqrt Real.pi = Real.pi ^ 2 := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_add Real.pi_pos]
    norm_num
  linarith

/-- Concrete $n = 1$ witness: the Korányi unit sphere in $\mathbf{H}_1$ has area $2\pi^2$. -/
theorem koranyiSphereArea_one : koranyiSphereArea 1 = 2 * Real.pi ^ 2 := by
  rw [koranyiSphereArea_eq, unitKoranyiBallVol_toReal_one]
  ring

/-- Concrete polar-integration witness on $\mathbf{H}_1$:
$\int_{B(1, 1)} |\eta|_{\mathbf{H}_1}^{-2}\,d\eta = \pi^2$. -/
theorem setLIntegral_ball_one_koranyiNorm_neg_two :
    ∫⁻ η in Metric.ball (1 : HeisenbergGroupN 1) 1,
      ENNReal.ofReal (koranyiNorm η ^ (-2 : ℝ)) = ENNReal.ofReal (Real.pi ^ 2) := by
  have hf : Measurable fun η : HeisenbergGroupN 1 ↦ ENNReal.ofReal (koranyiNorm η ^ (-2 : ℝ)) :=
    (measurable_koranyiNorm.pow_const (-2 : ℝ)).ennreal_ofReal
  rw [setLIntegral_ball_eq_lintegral_Ioo hf 1]
  have hsurf1 : koranyiSurfaceMeasure 1 Set.univ = ENNReal.ofReal (2 * Real.pi ^ 2) := by
    rw [← ENNReal.ofReal_toReal (measure_ne_top (koranyiSurfaceMeasure 1) Set.univ),
      ← Measure.real, ← koranyiSphereArea_def, koranyiSphereArea_one]
  have hcongr : ∀ r ∈ Set.Ioo (0 : ℝ) 1,
      ENNReal.ofReal (r ^ (2 * 1 + 1)) *
        ∫⁻ ω : Metric.sphere (1 : HeisenbergGroupN 1) 1,
          ENNReal.ofReal (koranyiNorm (dilation r (ω : HeisenbergGroupN 1)) ^ (-2 : ℝ))
          ∂koranyiSurfaceMeasure 1 =
        ENNReal.ofReal (2 * Real.pi ^ 2) * ENNReal.ofReal (r ^ (1 : ℕ)) := by
    intro r hr
    have hr0 : 0 < r := hr.1
    have hinner : ∀ ω : Metric.sphere (1 : HeisenbergGroupN 1) 1,
        ENNReal.ofReal (koranyiNorm (dilation r (ω : HeisenbergGroupN 1)) ^ (-2 : ℝ)) =
          ENNReal.ofReal (r ^ (-2 : ℝ)) := fun ω ↦ by
      rw [koranyiNorm_dilation, abs_of_pos hr0, koranyiNorm_coe_sphere, mul_one]
    simp_rw [hinner, lintegral_const, hsurf1]
    have hpow : r ^ (2 * 1 + 1 : ℕ) * r ^ (-2 : ℝ) = r ^ (1 : ℕ) := by
      rw [← Real.rpow_natCast r (2 * 1 + 1), ← Real.rpow_add hr0, ← Real.rpow_natCast r 1]
      congr 1
      norm_num
    rw [← mul_assoc, ← ENNReal.ofReal_mul (pow_nonneg hr0.le _), hpow, mul_comm]
  rw [setLIntegral_congr_fun measurableSet_Ioo hcongr,
    lintegral_const_mul _ (by fun_prop),
    TauCeti.lintegral_ofReal_pow_Ioo 1 zero_le_one,
    ← ENNReal.ofReal_mul (by positivity)]
  congr 1
  norm_num
  ring

end UnitBallVolume

end HeisenbergGroupN
