module

public import PaperLib.Topology.JordanCurve.Enclosure
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.SpecialFunctions.Complex.CircleMap
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.RingTheory.Polynomial.Basic
public import TauCeti.Topology.JordanCurve.Length
public import TauCeti.Topology.MetricSpace.Arclength.Basic

import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.Complex.RemovableSingularity
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.Contour.Dixon.Def
import TauCeti.Analysis.Contour.Dixon.FunctionDiff
import TauCeti.Analysis.Contour.Primitive
import TauCeti.Analysis.Contour.Winding.AbsolutelyContinuous.Jordan.Basic
import TauCeti.Analysis.Contour.Winding.AbsolutelyContinuous.Jordan.Stability
import TauCeti.MeasureTheory.Function.AbsolutelyContinuous.Comp
import TauCeti.MeasureTheory.Function.AreaFormula.Circle
import TauCeti.MeasureTheory.Function.MetricDerivative.ConstantSpeed
import TauCeti.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
import TauCeti.Topology.MetricSpace.Arclength.SimpleClosed

/-!
# Normalized Arclength $L^2(\Gamma)$ Polynomial Norms and Root-Product Bounds on Jordan Curves

For a planar curve $\Gamma \subseteq \mathbb{C}$ of finite positive one-dimensional Hausdorff
measure $\mathcal{H}^1(\Gamma)$, this module introduces the normalized arclength inner product
`Complex.curveL2Inner` and norm `Complex.curveL2Norm` on $\mathbb{C}[X]$, constructs the measure
and Bochner-integral bridge to unit-speed arclength parametrizations of rectifiable Jordan curves,
proves the hierarchical orthonormal polynomial expansion and Parseval identity on
`Polynomial.degreeLE`, establishes interior Cauchy point-evaluation and higher-derivative bounds on
`TauCeti.jordanInside`, derives degree-independent two-sided monic root-product bounds, and
provides explicit circle orthonormal polynomial witnesses alongside an exterior sharpness
counterexample.

## Main declarations

- `Complex.curveL2Inner`, `Complex.curveL2Norm`: normalized $\mathcal{H}^1(\Gamma)$ inner product
  and $L^2(\Gamma)$ norm on $\mathbb{C}[X]$.
- `Complex.map_restrict_Ico_eq_restrict_hausdorffMeasure_of_lipschitzOnWith_one`,
  `Complex.map_restrict_Ico_naturalParameterization_eq_restrict_hausdorffMeasure`,
  `Complex.setIntegral_hausdorffMeasure_eq_intervalIntegral_naturalParameterization`,
  `Complex.exists_arclength_param_hausdorffMeasure`: pushforward measure identity and interval
  integral formula along unit-speed arclength parametrizations.
- `Complex.hausdorffMeasure_toReal_pos`, `Complex.curveL2Norm_one`,
  `Complex.norm_curveL2Inner_le`, `Complex.curveL2Norm_add_le`,
  `Complex.curveL2Norm_eq_zero_iff`: pre-Hilbert norm structure and definiteness on rectifiable
  Jordan curves.
- `Complex.eq_sum_curveL2Inner_mul_of_degreeLE`,
  `Complex.curveL2Norm_eq_sqrt_sum_of_degreeLE`: Fourier expansion and Parseval identity for
  degree-graded orthonormal polynomial families.
- `Complex.two_pi_mul_norm_le_setIntegral_hausdorffMeasure_of_mem_jordanInside`,
  `Complex.norm_eval_le_sqrt_cauchyKernel_mul_curveL2Norm`,
  `Complex.norm_eval_le_div_infDist_mul_curveL2Norm`,
  `Complex.norm_iteratedDeriv_eval_le_of_lt_infDist`,
  `Complex.norm_iteratedDeriv_eval_le_curveL2Norm`: Cauchy interior evaluation and derivative
  estimates in terms of `Complex.curveL2Norm`.
- `Complex.mul_prod_norm_sub_le_curveL2Norm`, `Complex.curveL2Norm_prod_X_sub_C_le`,
  `Complex.exists_root_prod_bounds_curveL2Norm`: degree-independent monic root-product bounds.
- `Complex.circleOrthonormalPoly`, `Complex.curveL2Inner_circleOrthonormalPoly`,
  `Complex.curveL2Inner_sphere_C_inv_pow_mul_X_sub_C_pow`,
  `Complex.not_exists_root_prod_lower_bound_sphere_outside`,
  `Complex.not_exists_root_prod_lower_bound_unitSphere_two`: explicit circle orthonormal basis and
  exterior hypothesis-sharpness refutation.

## References

* Davide Pradovera, *Interpolatory rational model order reduction of parametric problems lacking
  uniform inf-sup stability*, arXiv:1905.12954 (2019) (source licensed under CC BY 4.0).
-/

public section

namespace Complex

open Bornology Filter MeasureTheory Metric Polynomial Set Topology
open scoped ENNReal NNReal Real Interval

/-! ### 1. Normalized arclength $L^2(\Gamma)$ inner product and norm -/

/-- Normalized arclength $L^2(\Gamma)$ inner product on $\mathbb{C}[X]$ with respect to
one-dimensional Hausdorff measure on $\Gamma \subseteq \mathbb{C}$, conjugate-linear in the first
argument and complex-linear in the second. -/
noncomputable def curveL2Inner (Γ : Set ℂ) (P Q : ℂ[X]) : ℂ :=
  (((μH[1] : Measure ℂ) Γ).toReal : ℂ)⁻¹ *
    ∫ z in Γ, starRingEnd ℂ (P.eval z) * Q.eval z ∂(μH[1] : Measure ℂ)

/-- Explicit formula for `Complex.curveL2Inner`. -/
theorem curveL2Inner_def (Γ : Set ℂ) (P Q : ℂ[X]) :
    curveL2Inner Γ P Q = (((μH[1] : Measure ℂ) Γ).toReal : ℂ)⁻¹ *
      ∫ z in Γ, starRingEnd ℂ (P.eval z) * Q.eval z ∂(μH[1] : Measure ℂ) := by rfl

/-- Normalized arclength $L^2(\Gamma)$ norm on $\mathbb{C}[X]$. -/
noncomputable def curveL2Norm (Γ : Set ℂ) (P : ℂ[X]) : ℝ :=
  Real.sqrt ((((μH[1] : Measure ℂ) Γ).toReal)⁻¹ *
    ∫ z in Γ, ‖P.eval z‖ ^ 2 ∂(μH[1] : Measure ℂ))

/-- Explicit formula for `Complex.curveL2Norm`. -/
theorem curveL2Norm_def (Γ : Set ℂ) (P : ℂ[X]) :
    curveL2Norm Γ P = Real.sqrt ((((μH[1] : Measure ℂ) Γ).toReal)⁻¹ *
      ∫ z in Γ, ‖P.eval z‖ ^ 2 ∂(μH[1] : Measure ℂ)) := by rfl

/-! ### 2. Arclength parameterization measure and integral bridge -/

section ArclengthBridge

/-- If `g : ℝ → ℂ` is `1`-Lipschitz on `[0, L]`, maps `[0, L)` onto `Γ`, and
`μH[1] Γ = ENNReal.ofReal L`, then pushing forward restricted Lebesgue measure on `[0, L)` along
`g` recovers `(μH[1] : Measure ℂ).restrict Γ`. -/
theorem map_restrict_Ico_eq_restrict_hausdorffMeasure_of_lipschitzOnWith_one
    {Γ : Set ℂ} {g : ℝ → ℂ} {L : ℝ}
    (hg : LipschitzOnWith 1 g (Icc 0 L)) (himg : g '' Ico 0 L = Γ)
    (hmeas : (μH[1] : Measure ℂ) Γ = ENNReal.ofReal L) :
    (volume.restrict (Ico (0 : ℝ) L)).map g = (μH[1] : Measure ℂ).restrict Γ := by
  set ν₁ : Measure ℂ := (volume.restrict (Ico (0 : ℝ) L)).map g
  set ν₂ : Measure ℂ := (μH[1] : Measure ℂ).restrict Γ
  have hae : AEMeasurable g (volume.restrict (Ico (0 : ℝ) L)) :=
    (hg.continuousOn.mono Ico_subset_Icc_self).aemeasurable measurableSet_Ico
  have hν₁_univ : ν₁ univ = ENNReal.ofReal L := by
    rw [Measure.map_apply_of_aemeasurable hae MeasurableSet.univ, preimage_univ,
      Measure.restrict_apply_univ, Real.volume_Ico, sub_zero]
  have hν₂_univ : ν₂ univ = ENNReal.ofReal L := by rw [Measure.restrict_apply_univ, hmeas]
  have : IsFiniteMeasure ν₂ := ⟨by rw [hν₂_univ]; exact ENNReal.ofReal_lt_top⟩
  have hle : ν₂ ≤ ν₁ := Measure.le_iff.mpr fun B hB ↦ by
    rw [Measure.map_apply_of_aemeasurable hae hB, Measure.restrict_apply hB,
      Measure.restrict_apply' measurableSet_Ico]
    have himg_inter : g '' (g ⁻¹' B ∩ Ico 0 L) = B ∩ Γ := by
      rw [inter_comm, image_inter_preimage, himg, inter_comm]
    have hlip_sub : LipschitzOnWith 1 g (g ⁻¹' B ∩ Ico 0 L) :=
      hg.mono (inter_subset_right.trans Ico_subset_Icc_self)
    calc (μH[1] : Measure ℂ) (B ∩ Γ)
        = (μH[1] : Measure ℂ) (g '' (g ⁻¹' B ∩ Ico 0 L)) := by rw [himg_inter]
      _ ≤ (1 : ℝ≥0∞) ^ (1 : ℝ) * (μH[1] : Measure ℝ) (g ⁻¹' B ∩ Ico 0 L) :=
          hlip_sub.hausdorffMeasure_image_le zero_le_one
      _ = volume (g ⁻¹' B ∩ Ico 0 L) := by simp [MeasureTheory.hausdorffMeasure_real]
  exact (Measure.eq_of_le_of_measure_univ_eq hle (hν₂_univ.trans hν₁_univ.symm)).symm

/-- Bochner integral transfer along a `1`-Lipschitz parametrization `g : ℝ → ℂ` on `[0, L]`
(`0 ≤ L`) mapping `[0, L)` onto `Γ` with `μH[1] Γ = ENNReal.ofReal L`. -/
theorem setIntegral_hausdorffMeasure_eq_intervalIntegral_of_lipschitzOnWith_one
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {Γ : Set ℂ} {g : ℝ → ℂ} {L : ℝ} (hL0 : 0 ≤ L)
    (hg : LipschitzOnWith 1 g (Icc 0 L)) (himg : g '' Ico 0 L = Γ)
    (hmeas : (μH[1] : Measure ℂ) Γ = ENNReal.ofReal L)
    {F : ℂ → E} (hF : AEStronglyMeasurable F ((μH[1] : Measure ℂ).restrict Γ)) :
    ∫ z in Γ, F z ∂(μH[1] : Measure ℂ) = ∫ s in (0 : ℝ)..L, F (g s) := by
  have hmap := map_restrict_Ico_eq_restrict_hausdorffMeasure_of_lipschitzOnWith_one hg himg hmeas
  have hae : AEMeasurable g (volume.restrict (Ico (0 : ℝ) L)) :=
    (hg.continuousOn.mono Ico_subset_Icc_self).aemeasurable measurableSet_Ico
  rw [← hmap, integral_map hae (hmap ▸ hF), integral_Ico_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le hL0]

private lemma image_Ico_eq_image_Icc_of_closed {X : Type*} {g : ℝ → X} {L : ℝ} (hL : 0 < L)
    (hclosed : g 0 = g L) : g '' Ico 0 L = g '' Icc 0 L := by
  refine Subset.antisymm (image_mono Ico_subset_Icc_self) ?_
  rintro _ ⟨t, ht, rfl⟩
  rcases eq_or_lt_of_le ht.2 with rfl | hlt
  · exact ⟨0, ⟨le_rfl, hL⟩, hclosed⟩
  · exact ⟨t, ⟨ht.1, hlt⟩, rfl⟩

/-- For any continuous simple closed curve `γ : ℝ → ℂ` of bounded variation on `[a, b]` (`a < b`)
with trace `Γ = γ '' [a, b]`, its unit-speed arclength parametrization
`naturalParameterization γ (Icc a b) a` pushes restricted Lebesgue measure on
`[0, ((μH[1] : Measure ℂ) Γ).toReal)` onto `(μH[1] : Measure ℂ).restrict Γ`. -/
theorem map_restrict_Ico_naturalParameterization_eq_restrict_hausdorffMeasure
    {Γ : Set ℂ} {γ : ℝ → ℂ} {a b : ℝ} (hab : a < b)
    (hcont : ContinuousOn γ (Icc a b)) (hclosed : γ a = γ b)
    (hinj : InjOn γ (Ico a b)) (hbv : BoundedVariationOn γ (Icc a b))
    (htrace : γ '' Icc a b = Γ) :
    (volume.restrict (Ico (0 : ℝ) ((μH[1] : Measure ℂ) Γ).toReal)).map
      (naturalParameterization γ (Icc a b) a) = (μH[1] : Measure ℂ).restrict Γ := by
  have hvar : eVariationOn γ (Icc a b) = (μH[1] : Measure ℂ) Γ :=
    htrace ▸ hcont.eVariationOn_eq_hausdorffMeasure_image (hinj.mono Ioo_subset_Ico_self)
  have hfin : (μH[1] : Measure ℂ) Γ < ⊤ := hvar ▸ hbv.lt_top
  set L : ℝ := ((μH[1] : Measure ℂ) Γ).toReal
  have hL_eq : (eVariationOn γ (Icc a b)).toReal = L := congrArg ENNReal.toReal hvar
  have hL_pos : 0 < L := hL_eq ▸
    hbv.toReal_eVariationOn_pos_of_injOn_Ioo hab (hinj.mono Ioo_subset_Ico_self)
  have hg_lip : LipschitzOnWith 1 (naturalParameterization γ (Icc a b) a) (Icc 0 L) :=
    hL_eq ▸ (hbv.hasUnitSpeedOn_naturalParameterization hcont hab.le).lipschitzOnWith
  have hg_closed : naturalParameterization γ (Icc a b) a 0 =
      naturalParameterization γ (Icc a b) a L :=
    hL_eq ▸ hbv.naturalParameterization_zero_eq_naturalParameterization_toReal_eVariationOn
      hab.le hclosed
  have hg_img_Ico : naturalParameterization γ (Icc a b) a '' Ico 0 L = Γ := by
    rw [image_Ico_eq_image_Icc_of_closed hL_pos hg_closed, ← hL_eq,
      hbv.image_naturalParameterization_Icc hcont hab.le, htrace]
  exact map_restrict_Ico_eq_restrict_hausdorffMeasure_of_lipschitzOnWith_one
    hg_lip hg_img_Ico (ENNReal.ofReal_toReal hfin.ne).symm

/-- Along the unit-speed arclength parametrization `naturalParameterization γ (Icc a b) a` of a
rectifiable simple closed curve `γ` (`a < b`) with trace `Γ`, Hausdorff integration over `Γ`
equals interval integration over `0..((μH[1] : Measure ℂ) Γ).toReal` for every function `F`
continuous on `Γ`. -/
theorem setIntegral_hausdorffMeasure_eq_intervalIntegral_naturalParameterization
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {Γ : Set ℂ} {γ : ℝ → ℂ} {a b : ℝ} (hab : a < b)
    (hcont : ContinuousOn γ (Icc a b)) (hclosed : γ a = γ b)
    (hinj : InjOn γ (Ico a b)) (hbv : BoundedVariationOn γ (Icc a b))
    (htrace : γ '' Icc a b = Γ) {F : ℂ → E} (hF : ContinuousOn F Γ) :
    ∫ z in Γ, F z ∂(μH[1] : Measure ℂ) =
      ∫ s in (0 : ℝ)..((μH[1] : Measure ℂ) Γ).toReal,
        F (naturalParameterization γ (Icc a b) a s) := by
  have hΓ_meas : MeasurableSet Γ :=
    htrace ▸ (isCompact_Icc.image_of_continuousOn hcont).measurableSet
  have hmap := map_restrict_Ico_naturalParameterization_eq_restrict_hausdorffMeasure
    hab hcont hclosed hinj hbv htrace
  have hvar : eVariationOn γ (Icc a b) = (μH[1] : Measure ℂ) Γ :=
    htrace ▸ hcont.eVariationOn_eq_hausdorffMeasure_image (hinj.mono Ioo_subset_Ico_self)
  have hL_eq : (eVariationOn γ (Icc a b)).toReal = ((μH[1] : Measure ℂ) Γ).toReal :=
    congrArg ENNReal.toReal hvar
  have hg_lip : LipschitzOnWith 1 (naturalParameterization γ (Icc a b) a)
      (Icc 0 ((μH[1] : Measure ℂ) Γ).toReal) :=
    hL_eq ▸ (hbv.hasUnitSpeedOn_naturalParameterization hcont hab.le).lipschitzOnWith
  have hae : AEMeasurable (naturalParameterization γ (Icc a b) a)
      (volume.restrict (Ico (0 : ℝ) ((μH[1] : Measure ℂ) Γ).toReal)) :=
    (hg_lip.continuousOn.mono Ico_subset_Icc_self).aemeasurable measurableSet_Ico
  rw [← hmap, integral_map hae (hmap ▸ hF.aestronglyMeasurable hΓ_meas),
    integral_Ico_eq_integral_Ioc, ← intervalIntegral.integral_of_le ENNReal.toReal_nonneg]

/-- Every rectifiable Jordan curve `Γ ⊆ ℂ` admits a closed, half-open injective, unit-speed
`1`-Lipschitz arclength parametrization `g : ℝ → ℂ` on
`[0, ((μH[1] : Measure ℂ) Γ).toReal]` pushing restricted Lebesgue measure onto
`(μH[1] : Measure ℂ).restrict Γ` and evaluating Hausdorff integrals of functions continuous on
`Γ`. -/
theorem exists_arclength_param_hausdorffMeasure {Γ : Set ℂ} (hΓ : TauCeti.IsJordanCurve Γ)
    (hfin : (μH[1] : Measure ℂ) Γ < ⊤) :
    ∃ g : ℝ → ℂ,
      LipschitzOnWith 1 g (Icc 0 ((μH[1] : Measure ℂ) Γ).toReal) ∧
      HasUnitSpeedOn g (Icc 0 ((μH[1] : Measure ℂ) Γ).toReal) ∧
      g 0 = g ((μH[1] : Measure ℂ) Γ).toReal ∧
      InjOn g (Ico 0 ((μH[1] : Measure ℂ) Γ).toReal) ∧
      g '' Icc 0 ((μH[1] : Measure ℂ) Γ).toReal = Γ ∧
      (volume.restrict (Ico (0 : ℝ) ((μH[1] : Measure ℂ) Γ).toReal)).map g =
        (μH[1] : Measure ℂ).restrict Γ ∧
      ∀ {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {F : ℂ → E},
        ContinuousOn F Γ → ∫ z in Γ, F z ∂(μH[1] : Measure ℂ) =
          ∫ s in (0 : ℝ)..((μH[1] : Measure ℂ) Γ).toReal, F (g s) := by
  obtain ⟨γ, hcont, hclosed, hinj, hbv, htrace⟩ :=
    (TauCeti.isJordanCurve_and_hausdorffMeasure_lt_top_iff (a := (0 : ℝ)) (b := 1)
      zero_lt_one).mp ⟨hΓ, hfin⟩
  have hL : (eVariationOn γ (Icc 0 1)).toReal = ((μH[1] : Measure ℂ) Γ).toReal :=
    congrArg ENNReal.toReal
      (htrace ▸ hcont.eVariationOn_eq_hausdorffMeasure_image (hinj.mono Ioo_subset_Ico_self))
  exact ⟨naturalParameterization γ (Icc 0 1) 0,
    hL ▸ (hbv.hasUnitSpeedOn_naturalParameterization hcont zero_le_one).lipschitzOnWith,
    hL ▸ hbv.hasUnitSpeedOn_naturalParameterization hcont zero_le_one,
    hL ▸ hbv.naturalParameterization_zero_eq_naturalParameterization_toReal_eVariationOn
      zero_le_one hclosed,
    hL ▸ hbv.injOn_naturalParameterization_Ico hcont hinj zero_le_one,
    by rw [← hL, hbv.image_naturalParameterization_Icc hcont zero_le_one, htrace],
    map_restrict_Ico_naturalParameterization_eq_restrict_hausdorffMeasure zero_lt_one hcont
      hclosed hinj hbv htrace,
    fun hF ↦ setIntegral_hausdorffMeasure_eq_intervalIntegral_naturalParameterization zero_lt_one
      hcont hclosed hinj hbv htrace hF⟩

end ArclengthBridge

/-! ### 3. Algebraic properties, Cauchy–Schwarz, triangle inequality, and Parseval identity -/

section PreHilbertAndParseval

/-- Zero polynomial in the first slot gives `0`. -/
@[simp, grind =]
theorem curveL2Inner_zero_left (Γ : Set ℂ) (Q : ℂ[X]) : curveL2Inner Γ 0 Q = 0 := by
  simp [curveL2Inner_def]

/-- Zero polynomial in the second slot gives `0`. -/
@[simp, grind =]
theorem curveL2Inner_zero_right (Γ : Set ℂ) (P : ℂ[X]) : curveL2Inner Γ P 0 = 0 := by
  simp [curveL2Inner_def]

/-- Conjugate symmetry of `Complex.curveL2Inner`. -/
@[simp, grind =]
theorem curveL2Inner_conj_symm (Γ : Set ℂ) (P Q : ℂ[X]) :
    starRingEnd ℂ (curveL2Inner Γ P Q) = curveL2Inner Γ Q P := by
  rw [curveL2Inner_def, curveL2Inner_def, map_mul, map_inv₀, conj_ofReal, ← integral_conj]
  congr 1
  refine integral_congr_ae (Eventually.of_forall fun z ↦ ?_)
  dsimp only
  rw [map_mul, RingHomCompTriple.comp_apply, RingHom.id_apply, mul_comm]

/-- Complex scalar homogeneity of `Complex.curveL2Inner` in the second slot. -/
@[simp, grind =]
theorem curveL2Inner_smul_right (Γ : Set ℂ) (c : ℂ) (P Q : ℂ[X]) :
    curveL2Inner Γ P (c • Q) = c * curveL2Inner Γ P Q := by
  rw [curveL2Inner_def, curveL2Inner_def]
  simp only [Polynomial.eval_smul, smul_eq_mul, mul_left_comm _ c, integral_const_mul]

/-- Constant-polynomial multiplication in the second slot of `Complex.curveL2Inner`. -/
theorem curveL2Inner_C_mul_right (Γ : Set ℂ) (c : ℂ) (P Q : ℂ[X]) :
    curveL2Inner Γ P (Polynomial.C c * Q) = c * curveL2Inner Γ P Q := by
  rw [← Polynomial.smul_eq_C_mul, curveL2Inner_smul_right]

/-- Conjugate-linear scalar homogeneity of `Complex.curveL2Inner` in the first slot. -/
theorem curveL2Inner_smul_left (Γ : Set ℂ) (c : ℂ) (P Q : ℂ[X]) :
    curveL2Inner Γ (c • P) Q = starRingEnd ℂ c * curveL2Inner Γ P Q := by
  rw [← curveL2Inner_conj_symm, curveL2Inner_smul_right, map_mul, curveL2Inner_conj_symm]

/-- Constant-polynomial multiplication in the first slot of `Complex.curveL2Inner`. -/
theorem curveL2Inner_C_mul_left (Γ : Set ℂ) (c : ℂ) (P Q : ℂ[X]) :
    curveL2Inner Γ (Polynomial.C c * P) Q = starRingEnd ℂ c * curveL2Inner Γ P Q := by
  rw [← Polynomial.smul_eq_C_mul, curveL2Inner_smul_left]

private lemma integrableOn_continuous_of_isBounded_of_lt_top {E : Type*} [NormedAddCommGroup E]
    {Γ : Set ℂ} (hΓ : IsBounded Γ) (hfin : (μH[1] : Measure ℂ) Γ < ⊤)
    {f : ℂ → E} (hf : Continuous f) :
    IntegrableOn f Γ (μH[1] : Measure ℂ) := by
  have : IsFiniteMeasure ((μH[1] : Measure ℂ).restrict Γ) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact hfin⟩
  obtain ⟨C, hC⟩ := hΓ.isCompact_closure.exists_bound_of_continuousOn hf.continuousOn
  have hcl : ∀ᵐ z ∂(μH[1] : Measure ℂ).restrict (closure Γ), ‖f z‖ ≤ C :=
    ae_restrict_of_forall_mem isClosed_closure.measurableSet hC
  exact Integrable.of_bound hf.aestronglyMeasurable C
    (hcl.filter_mono (ae_mono (Measure.restrict_mono subset_closure le_rfl)))

private lemma integrableOn_of_continuousOn_isCompact {E : Type*} [NormedAddCommGroup E]
    {Γ : Set ℂ} (hΓ : IsCompact Γ) (hfin : (μH[1] : Measure ℂ) Γ < ⊤)
    {f : ℂ → E} (hf : ContinuousOn f Γ) :
    IntegrableOn f Γ (μH[1] : Measure ℂ) := by
  have : IsFiniteMeasure ((μH[1] : Measure ℂ).restrict Γ) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact hfin⟩
  obtain ⟨C, hC⟩ := hΓ.exists_bound_of_continuousOn hf
  exact Integrable.of_bound (hf.aestronglyMeasurable hΓ.isClosed.measurableSet) C
    (ae_restrict_of_forall_mem hΓ.isClosed.measurableSet hC)

/-- Additivity of `Complex.curveL2Inner` in the second slot on any bounded set `Γ ⊆ ℂ`. -/
@[simp, grind =]
theorem curveL2Inner_add_right {Γ : Set ℂ} (hΓ : IsBounded Γ) (P Q₁ Q₂ : ℂ[X]) :
    curveL2Inner Γ P (Q₁ + Q₂) = curveL2Inner Γ P Q₁ + curveL2Inner Γ P Q₂ := by
  by_cases hfin : (μH[1] : Measure ℂ) Γ < ⊤
  · rw [curveL2Inner_def, curveL2Inner_def, curveL2Inner_def]
    have h₁ : IntegrableOn (fun z ↦ starRingEnd ℂ (P.eval z) * Q₁.eval z) Γ
        (μH[1] : Measure ℂ) :=
      integrableOn_continuous_of_isBounded_of_lt_top hΓ hfin (by fun_prop)
    have h₂ : IntegrableOn (fun z ↦ starRingEnd ℂ (P.eval z) * Q₂.eval z) Γ
        (μH[1] : Measure ℂ) :=
      integrableOn_continuous_of_isBounded_of_lt_top hΓ hfin (by fun_prop)
    simp only [Polynomial.eval_add, mul_add]
    rw [integral_add h₁ h₂, mul_add]
  · simp [curveL2Inner_def, top_unique (le_of_not_gt hfin)]

/-- Additivity of `Complex.curveL2Inner` in the first slot on any bounded set `Γ ⊆ ℂ`. -/
theorem curveL2Inner_add_left {Γ : Set ℂ} (hΓ : IsBounded Γ) (P₁ P₂ Q : ℂ[X]) :
    curveL2Inner Γ (P₁ + P₂) Q = curveL2Inner Γ P₁ Q + curveL2Inner Γ P₂ Q := by
  rw [← curveL2Inner_conj_symm, curveL2Inner_add_right hΓ, map_add,
    curveL2Inner_conj_symm, curveL2Inner_conj_symm]

private lemma curveL2Inner_sum_right {ι : Type*} {Γ : Set ℂ} (hΓ : IsBounded Γ)
    (s : Finset ι) (P : ℂ[X]) (f : ι → ℂ[X]) :
    curveL2Inner Γ P (∑ i ∈ s, f i) = ∑ i ∈ s, curveL2Inner Γ P (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, curveL2Inner_add_right hΓ, ih, Finset.sum_insert ha]

private lemma curveL2Inner_sum_left {ι : Type*} {Γ : Set ℂ} (hΓ : IsBounded Γ)
    (s : Finset ι) (f : ι → ℂ[X]) (Q : ℂ[X]) :
    curveL2Inner Γ (∑ i ∈ s, f i) Q = ∑ i ∈ s, curveL2Inner Γ (f i) Q := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, curveL2Inner_add_left hΓ, ih, Finset.sum_insert ha]

/-- Nonnegativity of `Complex.curveL2Norm`. -/
@[simp]
theorem curveL2Norm_nonneg (Γ : Set ℂ) (P : ℂ[X]) : 0 ≤ curveL2Norm Γ P :=
  Real.sqrt_nonneg _

/-- The zero polynomial has `Complex.curveL2Norm` equal to `0`. -/
@[simp, grind =]
theorem curveL2Norm_zero (Γ : Set ℂ) : curveL2Norm Γ 0 = 0 := by
  simp [curveL2Norm_def]

/-- Self-inner product identity `curveL2Inner Γ P P = (curveL2Norm Γ P : ℂ) ^ 2`. -/
@[simp, grind =]
theorem curveL2Inner_self_eq_norm_sq (Γ : Set ℂ) (P : ℂ[X]) :
    curveL2Inner Γ P P = (curveL2Norm Γ P : ℂ) ^ 2 := by
  have hnonneg : 0 ≤ (((μH[1] : Measure ℂ) Γ).toReal)⁻¹ *
      ∫ z in Γ, ‖P.eval z‖ ^ 2 ∂(μH[1] : Measure ℂ) :=
    mul_nonneg (inv_nonneg.mpr ENNReal.toReal_nonneg) (integral_nonneg fun _ ↦ sq_nonneg _)
  rw [curveL2Inner_def, curveL2Norm_def, ← ofReal_pow, Real.sq_sqrt hnonneg, ofReal_mul,
    ofReal_inv]
  congr 1
  have heq : (fun z : ℂ ↦ starRingEnd ℂ (P.eval z) * P.eval z) =
      fun z ↦ ((‖P.eval z‖ ^ 2 : ℝ) : ℂ) := by
    ext z; rw [RCLike.conj_mul]; norm_cast
  rw [heq]
  exact integral_ofReal

/-- Norm homogeneity `curveL2Norm Γ (c • P) = ‖c‖ * curveL2Norm Γ P`. -/
@[simp, grind =]
theorem curveL2Norm_smul (Γ : Set ℂ) (c : ℂ) (P : ℂ[X]) :
    curveL2Norm Γ (c • P) = ‖c‖ * curveL2Norm Γ P := by
  rw [curveL2Norm_def, curveL2Norm_def]
  have heq : (fun z : ℂ ↦ ‖(c • P).eval z‖ ^ 2) = fun z ↦ ‖c‖ ^ 2 * ‖P.eval z‖ ^ 2 := by
    ext z; simp [Polynomial.eval_smul, mul_pow]
  rw [heq, integral_const_mul, mul_left_comm _ (‖c‖ ^ 2), Real.sqrt_mul (sq_nonneg ‖c‖),
    Real.sqrt_sq (norm_nonneg c)]

/-- Norm of `Polynomial.C c * P` under `Complex.curveL2Norm`. -/
theorem curveL2Norm_C_mul (Γ : Set ℂ) (c : ℂ) (P : ℂ[X]) :
    curveL2Norm Γ (Polynomial.C c * P) = ‖c‖ * curveL2Norm Γ P := by
  rw [← Polynomial.smul_eq_C_mul, curveL2Norm_smul]

/-- Norm of a constant polynomial `Polynomial.C c` under `Complex.curveL2Norm`. -/
@[simp, grind =]
theorem curveL2Norm_C (Γ : Set ℂ) (c : ℂ) :
    curveL2Norm Γ (Polynomial.C c) = ‖c‖ * curveL2Norm Γ 1 := by
  have hc : Polynomial.C c = c • (1 : ℂ[X]) := by rw [Polynomial.smul_eq_C_mul, mul_one]
  rw [hc, curveL2Norm_smul]

/-- Every rectifiable Jordan curve `Γ ⊆ ℂ` has strictly positive real length
`0 < ((μH[1] : Measure ℂ) Γ).toReal`. -/
theorem hausdorffMeasure_toReal_pos {Γ : Set ℂ} (hΓ : TauCeti.IsJordanCurve Γ)
    (hfin : (μH[1] : Measure ℂ) Γ < ⊤) :
    0 < ((μH[1] : Measure ℂ) Γ).toReal :=
  ENNReal.toReal_pos hΓ.hausdorffMeasure_pos.ne' hfin.ne

/-- On any rectifiable Jordan curve `Γ ⊆ ℂ`, `curveL2Inner Γ 1 1 = 1`. -/
@[grind =]
theorem curveL2Inner_one {Γ : Set ℂ} (hΓ : TauCeti.IsJordanCurve Γ)
    (hfin : (μH[1] : Measure ℂ) Γ < ⊤) :
    curveL2Inner Γ 1 1 = 1 := by
  have hpos := hausdorffMeasure_toReal_pos hΓ hfin
  rw [curveL2Inner_def]
  simp only [Polynomial.eval_one, map_one, setIntegral_const, Measure.real_def, mul_one,
    real_smul]
  exact inv_mul_cancel₀ (ofReal_ne_zero.mpr hpos.ne')

/-- On any rectifiable Jordan curve `Γ ⊆ ℂ`, the unit polynomial has normalized $L^2(\Gamma)$ norm
equal to `1`. -/
@[simp, grind =]
theorem curveL2Norm_one {Γ : Set ℂ} (hΓ : TauCeti.IsJordanCurve Γ)
    (hfin : (μH[1] : Measure ℂ) Γ < ⊤) :
    curveL2Norm Γ 1 = 1 := by
  have hpos := hausdorffMeasure_toReal_pos hΓ hfin
  rw [curveL2Norm_def]
  simp only [Polynomial.eval_one, norm_one, one_pow, setIntegral_const, Measure.real_def,
    smul_eq_mul, mul_one, inv_mul_cancel₀ hpos.ne', Real.sqrt_one]

/-- On any rectifiable Jordan curve `Γ ⊆ ℂ`, `curveL2Norm Γ (Polynomial.C c) = ‖c‖`. -/
theorem curveL2Norm_C_of_isJordanCurve {Γ : Set ℂ} (hΓ : TauCeti.IsJordanCurve Γ)
    (hfin : (μH[1] : Measure ℂ) Γ < ⊤) (c : ℂ) :
    curveL2Norm Γ (Polynomial.C c) = ‖c‖ := by
  rw [curveL2Norm_C, curveL2Norm_one hΓ hfin, mul_one]

/-- Sup-norm domination of `Complex.curveL2Norm`: if `‖P.eval z‖ ≤ B` for every `z ∈ Γ` (`0 ≤ B`)
on a rectifiable Jordan curve `Γ`, then `curveL2Norm Γ P ≤ B`. -/
theorem curveL2Norm_le_of_forall_mem_norm_le {Γ : Set ℂ} (hΓ : TauCeti.IsJordanCurve Γ)
    (hfin : (μH[1] : Measure ℂ) Γ < ⊤) {P : ℂ[X]} {B : ℝ} (hB : 0 ≤ B)
    (hle : ∀ z ∈ Γ, ‖P.eval z‖ ≤ B) :
    curveL2Norm Γ P ≤ B := by
  have hpos := hausdorffMeasure_toReal_pos hΓ hfin
  have hint := integrableOn_of_continuousOn_isCompact hΓ.isCompact hfin
    (P.continuous.norm.pow 2).continuousOn
  have hconst := integrableOn_of_continuousOn_isCompact hΓ.isCompact hfin
    (continuousOn_const : ContinuousOn (fun _ : ℂ ↦ B ^ 2) Γ)
  have hint_le : ∫ z in Γ, ‖P.eval z‖ ^ 2 ∂(μH[1] : Measure ℂ) ≤
      ((μH[1] : Measure ℂ) Γ).toReal * B ^ 2 :=
    (setIntegral_mono_on hint hconst hΓ.isClosed.measurableSet fun z hz ↦
      pow_le_pow_left₀ (norm_nonneg _) (hle z hz) 2).trans_eq (by simp [Measure.real_def])
  rw [curveL2Norm_def, ← Real.sqrt_sq hB]
  exact Real.sqrt_le_sqrt <|
    (mul_le_mul_of_nonneg_left hint_le (inv_nonneg.mpr hpos.le)).trans_eq
      (inv_mul_cancel_left₀ hpos.ne' (B ^ 2))

private lemma sq_le_mul_of_forall_quad_nonneg {A B I : ℝ} (hB0 : 0 ≤ B)
    (hquad : ∀ t : ℝ, 0 ≤ A - 2 * t * I + t ^ 2 * B) : I ^ 2 ≤ A * B := by
  rcases eq_or_lt_of_le hB0 with rfl | hB_pos
  · by_cases hI : I = 0
    · simp [hI]
    · exfalso
      have h := hquad ((A + 1) / (2 * I))
      have hcancel : 2 * ((A + 1) / (2 * I)) * I = A + 1 := by field_simp [hI]
      linarith
  · have h := mul_le_mul_of_nonneg_right (hquad (I / B)) hB_pos.le
    have hsimp : (A - 2 * (I / B) * I + (I / B) ^ 2 * B) * B = A * B - I ^ 2 := by
      field_simp [hB_pos.ne']; ring
    linarith

/-- **Cauchy–Schwarz inequality** for `Complex.curveL2Inner` on any bounded planar set `Γ ⊆ ℂ`
(and in particular on any Jordan curve via `hΓ.isCompact.isBounded`). -/
theorem norm_curveL2Inner_le {Γ : Set ℂ} (hΓ : IsBounded Γ) (P Q : ℂ[X]) :
    ‖curveL2Inner Γ P Q‖ ≤ curveL2Norm Γ P * curveL2Norm Γ Q := by
  set α : ℂ := curveL2Inner Γ P Q
  by_cases hα : α = 0
  · rw [hα, norm_zero]
    exact mul_nonneg (curveL2Norm_nonneg Γ P) (curveL2Norm_nonneg Γ Q)
  have hα_pos : 0 < ‖α‖ := norm_pos_iff.mpr hα
  set u : ℂ := starRingEnd ℂ α / ‖α‖
  have hu_norm : ‖u‖ = 1 := by simp [u, hα_pos.ne']
  have hu_mul_α : u * α = (‖α‖ : ℂ) := by
    rw [div_mul_eq_mul_div, RCLike.conj_mul, sq]
    exact mul_div_cancel_right₀ (‖α‖ : ℂ) (ofReal_ne_zero.mpr hα_pos.ne')
  have huu : starRingEnd ℂ u * u = 1 := by rw [RCLike.conj_mul, hu_norm]; norm_num
  have hquad : ∀ t : ℝ, 0 ≤ curveL2Norm Γ P ^ 2 - 2 * t * ‖α‖ + t ^ 2 * curveL2Norm Γ Q ^ 2 := by
    intro t
    set R : ℂ[X] := P + (-(t : ℂ) * u) • Q
    have hexp : curveL2Inner Γ R R = (curveL2Norm Γ P : ℂ) ^ 2 + (-(t : ℂ) * u) * α +
        starRingEnd ℂ (-(t : ℂ) * u) * starRingEnd ℂ α +
        (t : ℂ) ^ 2 * (curveL2Norm Γ Q : ℂ) ^ 2 := by
      simp only [R, α]
      rw [curveL2Inner_add_left hΓ, curveL2Inner_add_right hΓ, curveL2Inner_add_right hΓ,
        curveL2Inner_smul_right, curveL2Inner_smul_left, curveL2Inner_smul_left,
        curveL2Inner_smul_right, curveL2Inner_self_eq_norm_sq, curveL2Inner_self_eq_norm_sq,
        ← curveL2Inner_conj_symm Γ P Q]
      have hsq_u : starRingEnd ℂ (-(t : ℂ) * u) * (-(t : ℂ) * u) = (t : ℂ) ^ 2 := by
        rw [map_mul, map_neg, conj_ofReal]
        linear_combination (t : ℂ) ^ 2 * huu
      linear_combination (curveL2Norm Γ Q : ℂ) ^ 2 * hsq_u
    have hterm : (-(t : ℂ) * u) * α + starRingEnd ℂ (-(t : ℂ) * u) * starRingEnd ℂ α =
        ((-2 * t * ‖α‖ : ℝ) : ℂ) := by
      have hconj : starRingEnd ℂ u * starRingEnd ℂ α = (‖α‖ : ℂ) := by
        simpa [map_mul, conj_ofReal] using congrArg (starRingEnd ℂ) hu_mul_α
      rw [map_mul, map_neg, conj_ofReal, mul_assoc, mul_assoc, hu_mul_α, hconj]
      push_cast; ring
    have hre : (curveL2Inner Γ R R).re =
        curveL2Norm Γ P ^ 2 - 2 * t * ‖α‖ + t ^ 2 * curveL2Norm Γ Q ^ 2 := by
      rw [hexp, add_assoc (_ ^ 2) _ (_ * starRingEnd ℂ _), hterm]
      simp only [add_re, mul_re, ← ofReal_pow, ofReal_re, ofReal_im]; ring
    have hRR : (curveL2Inner Γ R R).re = curveL2Norm Γ R ^ 2 := by
      rw [curveL2Inner_self_eq_norm_sq, ← ofReal_pow, ofReal_re]
    linarith [sq_nonneg (curveL2Norm Γ R)]
  have hsq := sq_le_mul_of_forall_quad_nonneg (sq_nonneg (curveL2Norm Γ Q)) hquad
  exact le_of_sq_le_sq (by simpa [mul_pow] using hsq)
    (mul_nonneg (curveL2Norm_nonneg Γ P) (curveL2Norm_nonneg Γ Q))

/-- **Triangle inequality** (Minkowski inequality) for `Complex.curveL2Norm` on any bounded planar
set `Γ ⊆ ℂ`. -/
theorem curveL2Norm_add_le {Γ : Set ℂ} (hΓ : IsBounded Γ) (P Q : ℂ[X]) :
    curveL2Norm Γ (P + Q) ≤ curveL2Norm Γ P + curveL2Norm Γ Q := by
  have hsq : curveL2Norm Γ (P + Q) ^ 2 ≤ (curveL2Norm Γ P + curveL2Norm Γ Q) ^ 2 := by
    have hid : (curveL2Inner Γ (P + Q) (P + Q)).re = curveL2Norm Γ (P + Q) ^ 2 := by
      rw [curveL2Inner_self_eq_norm_sq, ← ofReal_pow, ofReal_re]
    rw [curveL2Inner_add_left hΓ, curveL2Inner_add_right hΓ, curveL2Inner_add_right hΓ,
      curveL2Inner_self_eq_norm_sq, curveL2Inner_self_eq_norm_sq, ← curveL2Inner_conj_symm Γ P Q]
      at hid
    have hre : ((curveL2Norm Γ P : ℂ) ^ 2 + curveL2Inner Γ P Q +
        (starRingEnd ℂ (curveL2Inner Γ P Q) + (curveL2Norm Γ Q : ℂ) ^ 2)).re =
        curveL2Norm Γ P ^ 2 + 2 * (curveL2Inner Γ P Q).re + curveL2Norm Γ Q ^ 2 := by
      simp only [add_re, conj_re, ← ofReal_pow, ofReal_re]; ring
    rw [hre] at hid
    have hcs := (le_abs_self (curveL2Inner Γ P Q).re).trans
      ((Complex.abs_re_le_norm _).trans (norm_curveL2Inner_le hΓ P Q))
    linarith
  exact le_of_sq_le_sq hsq (add_nonneg (curveL2Norm_nonneg Γ P) (curveL2Norm_nonneg Γ Q))

/-- **Definiteness of `Complex.curveL2Norm`** on a rectifiable Jordan curve `Γ ⊆ ℂ`:
`curveL2Norm Γ P = 0` if and only if `P = 0`. -/
theorem curveL2Norm_eq_zero_iff {Γ : Set ℂ} (hΓ : TauCeti.IsJordanCurve Γ)
    (hfin : (μH[1] : Measure ℂ) Γ < ⊤) {P : ℂ[X]} :
    curveL2Norm Γ P = 0 ↔ P = 0 := by
  refine ⟨fun h0 ↦ ?_, fun hP ↦ by rw [hP, curveL2Norm_zero]⟩
  have hL_pos := hausdorffMeasure_toReal_pos hΓ hfin
  set L : ℝ := ((μH[1] : Measure ℂ) Γ).toReal
  obtain ⟨g, hg_lip, -, -, -, hg_img, -, hg_int⟩ := exists_arclength_param_hausdorffMeasure hΓ hfin
  have hint0 : ∫ z in Γ, ‖P.eval z‖ ^ 2 ∂(μH[1] : Measure ℂ) = 0 := by
    have hsq := congrArg (· ^ 2) h0
    rw [curveL2Norm_def, Real.sq_sqrt (mul_nonneg (inv_nonneg.mpr hL_pos.le)
      (integral_nonneg fun _ ↦ sq_nonneg _)), zero_pow two_ne_zero, mul_eq_zero] at hsq
    exact hsq.resolve_left (inv_ne_zero hL_pos.ne')
  have hcont_P : Continuous (fun z : ℂ ↦ ‖P.eval z‖ ^ 2) := (P.continuous.norm).pow 2
  rw [hg_int hcont_P.continuousOn, intervalIntegral.integral_of_le hL_pos.le,
    ← integral_Icc_eq_integral_Ioc] at hint0
  have hcont_g : ContinuousOn (fun s : ℝ ↦ ‖P.eval (g s)‖ ^ 2) (Icc 0 L) :=
    hcont_P.comp_continuousOn hg_lip.continuousOn
  have hae : (fun s : ℝ ↦ ‖P.eval (g s)‖ ^ 2) =ᵐ[volume.restrict (Icc 0 L)] 0 :=
    (integral_eq_zero_iff_of_nonneg_ae
      (Eventually.of_forall fun _ ↦ sq_nonneg _) hcont_g.integrableOn_Icc).mp hint0
  have hval_zero : ∀ s ∈ Icc 0 L, P.eval (g s) = 0 := by
    intro s hs
    by_contra hne
    obtain ⟨δ, hδ_pos, hball⟩ := Metric.mem_nhdsWithin_iff.mp
      (hcont_g s hs (Ioi_mem_nhds (sq_pos_of_pos (norm_pos_iff.mpr hne))))
    set u : ℝ := max 0 (s - δ / 2)
    set v : ℝ := min L (s + δ / 2)
    have huv : u < v := by
      simp only [u, v, lt_min_iff, max_lt_iff]
      exact ⟨⟨hL_pos, by linarith [hs.1, hs.2]⟩, ⟨by linarith [hs.1, hs.2], by linarith⟩⟩
    have hsub_Icc : Icc u v ⊆ Icc 0 L := Icc_subset_Icc (le_max_left _ _) (min_le_left _ _)
    have hsub_pos : Icc u v ⊆ {x | ¬ ‖P.eval (g x)‖ ^ 2 = 0} := fun x hx hzero ↦ by
      have hmem : x ∈ ball s δ ∩ Icc 0 L := ⟨Metric.mem_ball.mpr (by
        rw [Real.dist_eq, abs_lt]
        exact ⟨by linarith [le_max_right 0 (s - δ / 2), hx.1],
          by linarith [min_le_right L (s + δ / 2), hx.2]⟩), hsub_Icc hx⟩
      exact (lt_irrefl (0 : ℝ)) (hzero ▸ hball hmem)
    have hvol_pos : 0 < volume (Icc u v) := by
      rw [Real.volume_Icc]; exact ENNReal.ofReal_pos.mpr (sub_pos.mpr huv)
    have hnull_res : (volume.restrict (Icc 0 L)) {x | ¬ ‖P.eval (g x)‖ ^ 2 = 0} = 0 :=
      ae_iff.mp hae
    rw [Measure.restrict_apply' measurableSet_Icc] at hnull_res
    exact hvol_pos.ne' (measure_mono_null (subset_inter hsub_pos hsub_Icc) hnull_res)
  by_contra hP
  have hsub_roots : Γ ⊆ (P.roots.toFinset : Set ℂ) := by
    rw [← hg_img]
    rintro _ ⟨s, hs, rfl⟩
    exact Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hP).mpr (hval_zero s hs))
  have := Measure.nullSingletonClass_hausdorff ℂ (show (0 : ℝ) < 1 by norm_num)
  exact hΓ.hausdorffMeasure_pos.ne'
    ((P.roots.toFinset.finite_toSet.subset hsub_roots).measure_zero (μH[1] : Measure ℂ))

private lemma exists_linear_comb_of_degreeLE {φ : ℕ → ℂ[X]} (hdeg : ∀ j, (φ j).natDegree = j)
    (hne : ∀ j, φ j ≠ 0) :
    ∀ (N : ℕ) {Q : ℂ[X]}, Q ∈ Polynomial.degreeLE ℂ N →
      ∃ c : ℕ → ℂ, Q = ∑ j ∈ Finset.range (N + 1), Polynomial.C (c j) * φ j
  | 0, Q, hQ => by
      have hQ0 : Q = Polynomial.C (Q.coeff 0) :=
        Polynomial.eq_C_of_degree_le_zero (Polynomial.mem_degreeLE.mp hQ)
      have hφ0 : φ 0 = Polynomial.C ((φ 0).coeff 0) :=
        Polynomial.eq_C_of_natDegree_eq_zero (hdeg 0)
      have hc0 : (φ 0).coeff 0 ≠ 0 := fun hc ↦ hne 0 (by rw [hφ0, hc, map_zero])
      set α₀ : ℂ := Q.coeff 0 / (φ 0).coeff 0
      refine ⟨fun _ ↦ α₀, ?_⟩
      rw [Finset.sum_range_one, hQ0, hφ0, ← map_mul]
      exact congrArg Polynomial.C (div_mul_cancel₀ _ hc0).symm
  | N + 1, Q, hQ => by
      have hlc : (φ (N + 1)).leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr (hne (N + 1))
      have hcoeff : (φ (N + 1)).coeff (N + 1) = (φ (N + 1)).leadingCoeff := by
        rw [← Polynomial.coeff_natDegree, hdeg (N + 1)]
      set α : ℂ := Q.coeff (N + 1) / (φ (N + 1)).leadingCoeff
      set R : ℂ[X] := Q - Polynomial.C α * φ (N + 1)
      have hR_deg : R ∈ Polynomial.degreeLE ℂ N := by
        rw [Polynomial.mem_degreeLE, Polynomial.degree_le_iff_coeff_zero]
        intro k hk
        rcases eq_or_lt_of_le (Nat.succ_le_of_lt (WithBot.coe_lt_coe.mp hk)) with rfl | hgt
        · simp [R, α, hcoeff, div_mul_cancel₀ _ hlc]
        · have hQ_k : Q.coeff k = 0 := Polynomial.coeff_eq_zero_of_degree_lt
            (lt_of_le_of_lt (Polynomial.mem_degreeLE.mp hQ) (WithBot.coe_lt_coe.mpr hgt))
          have hφ_k : (φ (N + 1)).coeff k = 0 :=
            Polynomial.coeff_eq_zero_of_natDegree_lt (by rw [hdeg (N + 1)]; exact hgt)
          simp [R, hQ_k, hφ_k]
      obtain ⟨c, hc⟩ := exists_linear_comb_of_degreeLE hdeg hne N hR_deg
      set c' : ℕ → ℂ := fun j ↦ if j = N + 1 then α else c j
      refine ⟨c', ?_⟩
      rw [Finset.sum_range_succ]
      have hlast : c' (N + 1) = α := by simp [c']
      have hsum_eq : ∑ x ∈ Finset.range (N + 1), Polynomial.C (c' x) * φ x =
          ∑ x ∈ Finset.range (N + 1), Polynomial.C (c x) * φ x :=
        Finset.sum_congr rfl fun x hx ↦ by
          simp [c', Nat.ne_of_lt (Finset.mem_range.mp hx)]
      rw [hlast, hsum_eq, ← hc]
      simp [R]

/-- **Hierarchical orthonormal polynomial Fourier expansion.** If `Γ ⊆ ℂ` is bounded and
`φ : ℕ → ℂ[X]` is a degree-graded (`(φ j).natDegree = j`) orthonormal family with respect to
`Complex.curveL2Inner Γ`, then every polynomial `Q ∈ Polynomial.degreeLE ℂ N` expands into its
orthogonal projection onto `{φ 0, ..., φ N}`. -/
theorem eq_sum_curveL2Inner_mul_of_degreeLE {Γ : Set ℂ} (hΓ : IsBounded Γ) {φ : ℕ → ℂ[X]}
    (hdeg : ∀ j, (φ j).natDegree = j)
    (horth : ∀ i j, curveL2Inner Γ (φ i) (φ j) = if i = j then 1 else 0)
    {N : ℕ} {Q : ℂ[X]} (hQ : Q ∈ Polynomial.degreeLE ℂ N) :
    Q = ∑ j ∈ Finset.range (N + 1), Polynomial.C (curveL2Inner Γ (φ j) Q) * φ j := by
  have hne : ∀ j, φ j ≠ 0 := fun j hj ↦ by
    have h1 := horth j j
    simp [hj] at h1
  obtain ⟨c, rfl⟩ := exists_linear_comb_of_degreeLE hdeg hne N hQ
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  congr 1
  rw [curveL2Inner_sum_right hΓ]
  have hterm : ∀ j ∈ Finset.range (N + 1),
      curveL2Inner Γ (φ i) (Polynomial.C (c j) * φ j) = if i = j then c j else 0 := by
    intro j _
    rw [curveL2Inner_C_mul_right, horth i j]
    split_ifs <;> ring
  rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq]
  simp [hi]

/-- **Hierarchical orthonormal polynomial Parseval identity.** Under the hypotheses of
`Complex.eq_sum_curveL2Inner_mul_of_degreeLE`, for every `Q ∈ Polynomial.degreeLE ℂ N`,
`curveL2Norm Γ Q = Real.sqrt (∑ j ∈ Finset.range (N + 1), ‖curveL2Inner Γ (φ j) Q‖ ^ 2)`. -/
theorem curveL2Norm_eq_sqrt_sum_of_degreeLE {Γ : Set ℂ} (hΓ : IsBounded Γ) {φ : ℕ → ℂ[X]}
    (hdeg : ∀ j, (φ j).natDegree = j)
    (horth : ∀ i j, curveL2Inner Γ (φ i) (φ j) = if i = j then 1 else 0)
    {N : ℕ} {Q : ℂ[X]} (hQ : Q ∈ Polynomial.degreeLE ℂ N) :
    curveL2Norm Γ Q =
      Real.sqrt (∑ j ∈ Finset.range (N + 1), ‖curveL2Inner Γ (φ j) Q‖ ^ 2) := by
  have hexp := eq_sum_curveL2Inner_mul_of_degreeLE hΓ hdeg horth hQ
  have hinner : curveL2Inner Γ Q Q =
      ((∑ j ∈ Finset.range (N + 1), ‖curveL2Inner Γ (φ j) Q‖ ^ 2 : ℝ) : ℂ) := by
    nth_rw 1 [hexp]
    rw [curveL2Inner_sum_left hΓ, ofReal_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [curveL2Inner_C_mul_left, RCLike.conj_mul]; norm_cast
  rw [curveL2Inner_self_eq_norm_sq, ← ofReal_pow] at hinner
  rw [← ofReal_inj.mp hinner, Real.sqrt_sq (curveL2Norm_nonneg Γ Q)]

end PreHilbertAndParseval

/-! ### 4. Cauchy interior evaluation & derivative bounds, and monic root-product inequalities -/

section CauchyAndRootProductBounds

/-- For any planar Jordan curve `Γ ⊆ ℂ` and interior point `μ₀ ∈ TauCeti.jordanInside Γ`, the
metric distance `Metric.infDist μ₀ Γ` from `μ₀` to `Γ` is strictly positive. -/
theorem infDist_pos_of_mem_jordanInside {Γ : Set ℂ} (hΓ : TauCeti.IsJordanCurve Γ)
    {μ₀ : ℂ} (hμ₀ : μ₀ ∈ TauCeti.jordanInside Γ) :
    0 < Metric.infDist μ₀ Γ :=
  (hΓ.isClosed.notMem_iff_infDist_pos hΓ.nonempty).mp (TauCeti.mem_jordanInside_iff.mp hμ₀).2

/-- For any planar Jordan curve `Γ ⊆ ℂ` and `μ₀ ∈ TauCeti.jordanInside Γ`, the open disc
`Metric.ball μ₀ (Metric.infDist μ₀ Γ)` lies entirely inside `TauCeti.jordanInside Γ`. -/
theorem ball_infDist_subset_jordanInside {Γ : Set ℂ} (hΓ : TauCeti.IsJordanCurve Γ)
    {μ₀ : ℂ} (hμ₀ : μ₀ ∈ TauCeti.jordanInside Γ) :
    Metric.ball μ₀ (Metric.infDist μ₀ Γ) ⊆ TauCeti.jordanInside Γ := by
  have hd : 0 < Metric.infDist μ₀ Γ := infDist_pos_of_mem_jordanInside hΓ hμ₀
  rw [← hΓ.connectedComponentIn_compl_eq_jordanInside hμ₀]
  exact ((convex_ball μ₀ (Metric.infDist μ₀ Γ)).isConnected
    ⟨μ₀, Metric.mem_ball_self hd⟩).isPreconnected.subset_connectedComponentIn
    (Metric.mem_ball_self hd) Metric.ball_infDist_subset_compl

/-- **Cauchy arclength inequality on rectifiable Jordan curves.** For any rectifiable Jordan curve
`Γ ⊆ ℂ`, any entire function `f : ℂ → ℂ`, and any interior point `μ₀ ∈ TauCeti.jordanInside Γ`,
`2 * π * ‖f μ₀‖ ≤ ∫ z in Γ, ‖f z‖ / ‖z - μ₀‖ ∂μH[1]`. -/
theorem two_pi_mul_norm_le_setIntegral_hausdorffMeasure_of_mem_jordanInside
    {Γ : Set ℂ} (hΓ : TauCeti.IsJordanCurve Γ) (hfin : (μH[1] : Measure ℂ) Γ < ⊤)
    {f : ℂ → ℂ} (hf : Differentiable ℂ f) {μ₀ : ℂ} (hμ₀ : μ₀ ∈ TauCeti.jordanInside Γ) :
    2 * Real.pi * ‖f μ₀‖ ≤ ∫ z in Γ, ‖f z‖ / ‖z - μ₀‖ ∂(μH[1] : Measure ℂ) := by
  obtain ⟨γ, hcont, hclosed, hinj, hbv, htrace⟩ :=
    (TauCeti.isJordanCurve_and_hausdorffMeasure_lt_top_iff (a := (0 : ℝ)) (b := 1)
      zero_lt_one).mp ⟨hΓ, hfin⟩
  have hvar : eVariationOn γ (Icc 0 1) = (μH[1] : Measure ℂ) Γ :=
    htrace ▸ hcont.eVariationOn_eq_hausdorffMeasure_image (hinj.mono Ioo_subset_Ico_self)
  set L : ℝ := ((μH[1] : Measure ℂ) Γ).toReal
  have hL_eq : (eVariationOn γ (Icc 0 1)).toReal = L := congrArg ENNReal.toReal hvar
  have hL_pos : 0 < L := hausdorffMeasure_toReal_pos hΓ hfin
  set g : ℝ → ℂ := naturalParameterization γ (Icc 0 1) 0
  have hg_ac : AbsolutelyContinuousOnInterval g 0 L :=
    hL_eq ▸ hbv.absolutelyContinuousOnInterval_naturalParameterization hcont zero_le_one
  have hg_unit : HasConstantSpeedOnWith g (uIcc 0 L) 1 := by
    rw [uIcc_of_le hL_pos.le, ← hL_eq]
    exact hbv.hasUnitSpeedOn_naturalParameterization hcont zero_le_one
  have hg_closed : g 0 = g L :=
    hL_eq ▸ hbv.naturalParameterization_zero_eq_naturalParameterization_toReal_eVariationOn
      zero_le_one hclosed
  have hg_img : g '' uIcc 0 L = Γ := by
    rw [uIcc_of_le hL_pos.le, ← hL_eq, hbv.image_naturalParameterization_Icc hcont zero_le_one,
      htrace]
  have hμ₀_notMem : μ₀ ∉ Γ := (TauCeti.mem_jordanInside_iff.mp hμ₀).2
  have hoff : ∀ t ∈ uIcc 0 L, g t ≠ μ₀ := fun t ht heq ↦
    hμ₀_notMem (heq ▸ hg_img ▸ mem_image_of_mem g ht)
  have hd₁ : TauCeti.Contour.dixonH1 f g 0 L μ₀ = 0 := by
    set h : ℂ → ℂ := dslope f μ₀
    have hh : DifferentiableOn ℂ h univ :=
      (Complex.differentiableOn_dslope Filter.univ_mem).mpr hf.differentiableOn
    obtain ⟨H, hH⟩ := TauCeti.Contour.isExactOn_of_starConvex isOpen_univ
      (convex_univ.starConvex (mem_univ (0 : ℂ))) hh
    have hHd : Differentiable ℂ H := fun z ↦ (hH z (mem_univ z)).differentiableAt
    have hH_c1 : ContDiff ℝ 1 H := (hHd.contDiff (n := 1)).restrict_scalars ℝ
    have hHg_ac : AbsolutelyContinuousOnInterval (H ∘ g) 0 L :=
      hg_ac.comp_of_contDiffAt fun _ _ ↦ hH_c1.contDiffAt
    have hae : ∀ᵐ t, t ∈ uIoc 0 L → HasDerivAt (H ∘ g) (h (g t) * deriv g t) t := by
      filter_upwards [hg_ac.boundedVariationOn.ae_differentiableAt_of_mem_uIcc] with t hgt ht
      convert (hH (g t) (mem_univ _)).scomp t (hgt (uIoc_subset_uIcc ht)).hasDerivAt using 1
      rw [smul_eq_mul, mul_comm]
    rw [TauCeti.Contour.dixonH1_def]
    exact (hHg_ac.integral_eq_sub_of_ae_hasDerivAt hae).trans
      (by simp [Function.comp_apply, hg_closed])
  have hg_deriv_int : IntervalIntegrable (deriv g) volume 0 L :=
    hg_ac.intervalIntegrable_deriv_of_finiteDimensional
  have hd₂ : TauCeti.Contour.dixonH2 f g 0 L μ₀ =
      2 * (Real.pi : ℂ) * I * TauCeti.Contour.windingNumber g 0 L μ₀ * f μ₀ := by
    have hid := TauCeti.Contour.dixonH1_eq_dixonH2_sub_windingNumber_mul_f hg_ac.continuousOn hoff
      (TauCeti.Contour.cauchy_integrand_intervalIntegrable hf.continuous.continuousOn
        hg_ac.continuousOn (fun _ _ ↦ mem_univ _) hg_deriv_int hoff)
      (TauCeti.Contour.intervalIntegrable_inv_sub_mul_deriv hg_ac.continuousOn hoff hg_deriv_int)
    rw [hd₁] at hid
    exact sub_eq_zero.mp hid.symm
  have hwind_norm : ‖TauCeti.Contour.windingNumber g 0 L μ₀‖ = 1 := by
    have hμ₀_trace : μ₀ ∈ TauCeti.filledHull (γ '' Icc 0 1) \ (γ '' Icc 0 1) := by
      rwa [htrace, ← TauCeti.jordanInside_def]
    have hw := hL_eq ▸ hcont.windingNumber_naturalParameterization_eq_jordanSign
      hclosed hinj hμ₀_trace
    have hs := hL_eq ▸
      BoundedVariationOn.jordanSign_naturalParameterization_eq_one_or_neg_one
        zero_lt_one hbv hcont hclosed hinj
    rw [hw]
    rcases hs with h1 | hn1
    · simp [h1]
    · simp [hn1]
  have hnorm_d₂ : ‖TauCeti.Contour.dixonH2 f g 0 L μ₀‖ = 2 * Real.pi * ‖f μ₀‖ := by
    rw [hd₂, norm_mul, norm_mul, norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_real,
      Real.norm_of_nonneg Real.pi_pos.le, norm_I, hwind_norm, mul_one, mul_one]
  rw [← hnorm_d₂, TauCeti.Contour.dixonH2_def]
  have hae_speed : ∀ᵐ t, t ∈ uIoc 0 L →
      ‖f (g t) / (g t - μ₀) * deriv g t‖ = ‖f (g t)‖ / ‖g t - μ₀‖ := by
    filter_upwards [(ae_restrict_iff' measurableSet_uIcc).mp hg_unit.ae_norm_deriv_eq] with t ht hm
    rw [norm_mul, norm_div, (ht (uIoc_subset_uIcc hm)).2, NNReal.coe_one, mul_one]
  have hcont_F : ContinuousOn (fun z : ℂ ↦ ‖f z‖ / ‖z - μ₀‖) Γ :=
    hf.continuous.norm.continuousOn.div
      ((continuous_id.sub continuous_const).norm.continuousOn) fun z hz ↦
      norm_ne_zero_iff.mpr (sub_ne_zero.mpr fun heq : z = μ₀ ↦ hμ₀_notMem (heq ▸ hz))
  calc ‖∫ t in (0 : ℝ)..L, f (g t) / (g t - μ₀) * deriv g t‖
      ≤ ∫ t in (0 : ℝ)..L, ‖f (g t) / (g t - μ₀) * deriv g t‖ :=
        intervalIntegral.norm_integral_le_integral_norm hL_pos.le
    _ = ∫ t in (0 : ℝ)..L, ‖f (g t)‖ / ‖g t - μ₀‖ :=
        intervalIntegral.integral_congr_ae hae_speed
    _ = ∫ z in Γ, ‖f z‖ / ‖z - μ₀‖ ∂(μH[1] : Measure ℂ) :=
        (setIntegral_hausdorffMeasure_eq_intervalIntegral_naturalParameterization
          zero_lt_one hcont hclosed hinj hbv htrace hcont_F).symm

private lemma real_setIntegral_mul_le_sqrt {Γ : Set ℂ} {u v : ℂ → ℝ}
    (hu2 : IntegrableOn (fun z ↦ u z ^ 2) Γ (μH[1] : Measure ℂ))
    (hv2 : IntegrableOn (fun z ↦ v z ^ 2) Γ (μH[1] : Measure ℂ))
    (huv : IntegrableOn (fun z ↦ u z * v z) Γ (μH[1] : Measure ℂ)) :
    ∫ z in Γ, u z * v z ∂(μH[1] : Measure ℂ) ≤
      Real.sqrt (∫ z in Γ, u z ^ 2 ∂(μH[1] : Measure ℂ)) *
        Real.sqrt (∫ z in Γ, v z ^ 2 ∂(μH[1] : Measure ℂ)) := by
  set A : ℝ := ∫ z in Γ, u z ^ 2 ∂(μH[1] : Measure ℂ)
  set B : ℝ := ∫ z in Γ, v z ^ 2 ∂(μH[1] : Measure ℂ)
  set I : ℝ := ∫ z in Γ, u z * v z ∂(μH[1] : Measure ℂ)
  rcases le_or_gt I 0 with hI0 | hI_pos
  · exact hI0.trans (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
  have hA0 : 0 ≤ A := integral_nonneg fun _ ↦ sq_nonneg _
  have hB0 : 0 ≤ B := integral_nonneg fun _ ↦ sq_nonneg _
  have hquad : ∀ t : ℝ, 0 ≤ A - 2 * t * I + t ^ 2 * B := fun t ↦ by
    have h1 := integral_add (hu2.sub (huv.const_mul (2 * t))) (hv2.const_mul (t ^ 2))
    simp only [Pi.sub_apply] at h1
    have hexp : (fun z : ℂ ↦ u z ^ 2 - 2 * t * (u z * v z) + t ^ 2 * v z ^ 2) =
        fun z ↦ (u z - t * v z) ^ 2 := by ext z; ring
    rw [hexp, integral_sub hu2 (huv.const_mul (2 * t)), integral_const_mul,
      integral_const_mul] at h1
    have hnn : 0 ≤ ∫ z in Γ, (u z - t * v z) ^ 2 ∂(μH[1] : Measure ℂ) :=
      integral_nonneg fun _ ↦ sq_nonneg _
    linarith
  have hsq : I ^ 2 ≤ (Real.sqrt A * Real.sqrt B) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt hA0, Real.sq_sqrt hB0]
    exact sq_le_mul_of_forall_quad_nonneg hB0 hquad
  exact le_of_sq_le_sq hsq (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))

/-- **Cauchy–Schwarz $L^2(\Gamma)$ kernel point-evaluation bound.** For any rectifiable Jordan
curve `Γ ⊆ ℂ`, interior point `μ₀ ∈ TauCeti.jordanInside Γ`, and polynomial `P : ℂ[X]`,
`‖P.eval μ₀‖ ≤ (√(L * ∫ z in Γ, (‖z - μ₀‖ ^ 2)⁻¹ ∂μH[1]) / (2 * π)) * curveL2Norm Γ P`. -/
theorem norm_eval_le_sqrt_cauchyKernel_mul_curveL2Norm
    {Γ : Set ℂ} (hΓ : TauCeti.IsJordanCurve Γ) (hfin : (μH[1] : Measure ℂ) Γ < ⊤)
    {μ₀ : ℂ} (hμ₀ : μ₀ ∈ TauCeti.jordanInside Γ) (P : ℂ[X]) :
    ‖P.eval μ₀‖ ≤
      (Real.sqrt (((μH[1] : Measure ℂ) Γ).toReal *
        ∫ z in Γ, (‖z - μ₀‖ ^ 2)⁻¹ ∂(μH[1] : Measure ℂ)) / (2 * Real.pi)) *
          curveL2Norm Γ P := by
  have hL_pos := hausdorffMeasure_toReal_pos hΓ hfin
  set L : ℝ := ((μH[1] : Measure ℂ) Γ).toReal
  have hcauchy := two_pi_mul_norm_le_setIntegral_hausdorffMeasure_of_mem_jordanInside
    hΓ hfin P.differentiable hμ₀
  have hv_cont : ContinuousOn (fun z : ℂ ↦ ‖z - μ₀‖⁻¹) Γ :=
    ((continuous_id.sub continuous_const).norm.continuousOn).inv₀ fun z hz ↦
      norm_ne_zero_iff.mpr (sub_ne_zero.mpr fun heq : z = μ₀ ↦
        (TauCeti.mem_jordanInside_iff.mp hμ₀).2 (heq ▸ hz))
  have hu2 := integrableOn_of_continuousOn_isCompact hΓ.isCompact hfin
    (P.continuous.norm.pow 2).continuousOn
  have hv2 := integrableOn_of_continuousOn_isCompact hΓ.isCompact hfin (hv_cont.pow 2)
  have huv := integrableOn_of_continuousOn_isCompact hΓ.isCompact hfin
    (P.continuous.norm.continuousOn.mul hv_cont)
  have hcs := real_setIntegral_mul_le_sqrt hu2 hv2 huv
  simp_rw [← div_eq_mul_inv, inv_pow] at hcs
  have hrew : Real.sqrt (∫ z in Γ, ‖P.eval z‖ ^ 2 ∂(μH[1] : Measure ℂ)) *
      Real.sqrt (∫ z in Γ, (‖z - μ₀‖ ^ 2)⁻¹ ∂(μH[1] : Measure ℂ)) =
      Real.sqrt (L * ∫ z in Γ, (‖z - μ₀‖ ^ 2)⁻¹ ∂(μH[1] : Measure ℂ)) * curveL2Norm Γ P := by
    have h1 : ∫ z in Γ, ‖P.eval z‖ ^ 2 ∂(μH[1] : Measure ℂ) =
        L * (L⁻¹ * ∫ z in Γ, ‖P.eval z‖ ^ 2 ∂(μH[1] : Measure ℂ)) := by
      rw [← mul_assoc, mul_inv_cancel₀ hL_pos.ne', one_mul]
    nth_rw 1 [h1]
    rw [Real.sqrt_mul hL_pos.le, ← curveL2Norm_def, Real.sqrt_mul hL_pos.le]
    ring
  have hcomb := hcauchy.trans (hcs.trans_eq hrew)
  rw [div_mul_eq_mul_div, le_div_iff₀ Real.two_pi_pos]
  linarith

/-- **Interior point-evaluation bound in terms of `Metric.infDist`.** For any rectifiable Jordan
curve `Γ ⊆ ℂ`, interior point `μ₀ ∈ TauCeti.jordanInside Γ`, and polynomial `P : ℂ[X]`,
`‖P.eval μ₀‖` is at most `(L / (2 * π * Metric.infDist μ₀ Γ)) * curveL2Norm Γ P`. -/
theorem norm_eval_le_div_infDist_mul_curveL2Norm
    {Γ : Set ℂ} (hΓ : TauCeti.IsJordanCurve Γ) (hfin : (μH[1] : Measure ℂ) Γ < ⊤)
    {μ₀ : ℂ} (hμ₀ : μ₀ ∈ TauCeti.jordanInside Γ) (P : ℂ[X]) :
    ‖P.eval μ₀‖ ≤ ((((μH[1] : Measure ℂ) Γ).toReal) /
      (2 * Real.pi * Metric.infDist μ₀ Γ)) * curveL2Norm Γ P := by
  have hL_pos := hausdorffMeasure_toReal_pos hΓ hfin
  set L : ℝ := ((μH[1] : Measure ℂ) Γ).toReal
  set d : ℝ := Metric.infDist μ₀ Γ
  have hd : 0 < d := infDist_pos_of_mem_jordanInside hΓ hμ₀
  have hv_cont : ContinuousOn (fun z : ℂ ↦ (‖z - μ₀‖ ^ 2)⁻¹) Γ :=
    (((continuous_id.sub continuous_const).norm.pow 2).continuousOn).inv₀ fun z hz ↦
      pow_ne_zero 2 (norm_ne_zero_iff.mpr (sub_ne_zero.mpr fun heq : z = μ₀ ↦
        (TauCeti.mem_jordanInside_iff.mp hμ₀).2 (heq ▸ hz)))
  have hint_v := integrableOn_of_continuousOn_isCompact hΓ.isCompact hfin hv_cont
  have hconst := integrableOn_of_continuousOn_isCompact hΓ.isCompact hfin
    (continuousOn_const (c := (d ^ 2)⁻¹))
  have hint_le : ∫ z in Γ, (‖z - μ₀‖ ^ 2)⁻¹ ∂(μH[1] : Measure ℂ) ≤ L * (d ^ 2)⁻¹ :=
    (setIntegral_mono_on hint_v hconst hΓ.isClosed.measurableSet fun z hz ↦
      inv_anti₀ (sq_pos_of_pos hd)
        (pow_le_pow_left₀ hd.le ((Metric.infDist_le_dist_of_mem hz).trans_eq (dist_eq_norm' μ₀ z))
          2)).trans_eq (by simp [L, Measure.real_def])
  have hsqrt_le : Real.sqrt (L * ∫ z in Γ, (‖z - μ₀‖ ^ 2)⁻¹ ∂(μH[1] : Measure ℂ)) ≤ L / d := by
    calc Real.sqrt (L * ∫ z in Γ, (‖z - μ₀‖ ^ 2)⁻¹ ∂(μH[1] : Measure ℂ))
        ≤ Real.sqrt (L * (L * (d ^ 2)⁻¹)) :=
          Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hint_le hL_pos.le)
      _ = Real.sqrt ((L / d) ^ 2) := by congr 1; field_simp [hd.ne']
      _ = L / d := Real.sqrt_sq (div_nonneg hL_pos.le hd.le)
  refine (norm_eval_le_sqrt_cauchyKernel_mul_curveL2Norm hΓ hfin hμ₀ P).trans ?_
  refine mul_le_mul_of_nonneg_right ?_ (curveL2Norm_nonneg Γ P)
  exact (div_le_div_of_nonneg_right hsqrt_le Real.two_pi_pos.le).trans_eq
    (by rw [div_div, mul_comm d (2 * Real.pi)])

/-- **Interior Cauchy derivative bound on a sub-disc `0 < r < Metric.infDist μ₀ Γ`.** For any
rectifiable Jordan curve `Γ ⊆ ℂ`, `μ₀ ∈ TauCeti.jordanInside Γ`, `0 < r < Metric.infDist μ₀ Γ`,
`m : ℕ`, and `P : ℂ[X]`, `iteratedDeriv m P.eval μ₀` is bounded in norm by a geometric multiple of
`curveL2Norm Γ P`. -/
theorem norm_iteratedDeriv_eval_le_of_lt_infDist
    {Γ : Set ℂ} (hΓ : TauCeti.IsJordanCurve Γ) (hfin : (μH[1] : Measure ℂ) Γ < ⊤)
    {μ₀ : ℂ} (hμ₀ : μ₀ ∈ TauCeti.jordanInside Γ) {r : ℝ} (hr0 : 0 < r)
    (hrd : r < Metric.infDist μ₀ Γ) (m : ℕ) (P : ℂ[X]) :
    ‖iteratedDeriv m (fun z ↦ P.eval z) μ₀‖ ≤
      (m.factorial * ((μH[1] : Measure ℂ) Γ).toReal /
        (2 * Real.pi * (Metric.infDist μ₀ Γ - r) * r ^ m)) * curveL2Norm Γ P := by
  set L : ℝ := ((μH[1] : Measure ℂ) Γ).toReal
  set d : ℝ := Metric.infDist μ₀ Γ
  have hsub_pos : 0 < d - r := sub_pos.mpr hrd
  have hsphere_bound : ∀ w ∈ Metric.sphere μ₀ r,
      ‖P.eval w‖ ≤ (L / (2 * Real.pi * (d - r))) * curveL2Norm Γ P := fun w hw ↦ by
    have hw_in : w ∈ TauCeti.jordanInside Γ := ball_infDist_subset_jordanInside hΓ hμ₀
      (by rw [Metric.mem_ball, Metric.mem_sphere.mp hw]; exact hrd)
    have hdist_w : d - r ≤ Metric.infDist w Γ := by
      have htri := Metric.infDist_le_infDist_add_dist (x := μ₀) (y := w) (s := Γ)
      rw [dist_comm, Metric.mem_sphere.mp hw] at htri; linarith
    refine (norm_eval_le_div_infDist_mul_curveL2Norm hΓ hfin hw_in P).trans ?_
    exact mul_le_mul_of_nonneg_right
      (div_le_div_of_nonneg_left (hausdorffMeasure_toReal_pos hΓ hfin).le
        (mul_pos Real.two_pi_pos hsub_pos)
        (mul_le_mul_of_nonneg_left hdist_w Real.two_pi_pos.le))
      (curveL2Norm_nonneg Γ P)
  have hcauchy := Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le m hr0
    P.differentiable.diffContOnCl hsphere_bound
  refine hcauchy.trans_eq ?_
  field_simp [Real.pi_ne_zero, hsub_pos.ne', hr0.ne']

/-- **Canonical interior Cauchy higher-derivative bound** (choosing `r = Metric.infDist μ₀ Γ / 2`).
For any rectifiable Jordan curve `Γ ⊆ ℂ`, `μ₀ ∈ TauCeti.jordanInside Γ`, `m : ℕ`, and `P : ℂ[X]`,
`‖iteratedDeriv m P.eval μ₀‖ ≤ (m! * 2 ^ m * L / (π * d ^ (m + 1))) * curveL2Norm Γ P`. -/
theorem norm_iteratedDeriv_eval_le_curveL2Norm
    {Γ : Set ℂ} (hΓ : TauCeti.IsJordanCurve Γ) (hfin : (μH[1] : Measure ℂ) Γ < ⊤)
    {μ₀ : ℂ} (hμ₀ : μ₀ ∈ TauCeti.jordanInside Γ) (m : ℕ) (P : ℂ[X]) :
    ‖iteratedDeriv m (fun z ↦ P.eval z) μ₀‖ ≤
      (m.factorial * (2 : ℝ) ^ m * ((μH[1] : Measure ℂ) Γ).toReal /
        (Real.pi * Metric.infDist μ₀ Γ ^ (m + 1))) * curveL2Norm Γ P := by
  set d : ℝ := Metric.infDist μ₀ Γ
  have hd : 0 < d := infDist_pos_of_mem_jordanInside hΓ hμ₀
  refine (norm_iteratedDeriv_eval_le_of_lt_infDist hΓ hfin hμ₀ (r := d / 2)
    (half_pos hd) (half_lt_self hd) m P).trans_eq ?_
  rw [sub_half d, div_pow]
  field_simp [Real.pi_ne_zero, hd.ne']
  ring

/-- **Explicit degree-independent monic root-product lower bound.** For any rectifiable Jordan
curve `Γ ⊆ ℂ`, `μ₀ ∈ TauCeti.jordanInside Γ`, `D : ℕ`, and `z : Fin D → ℂ`,
`(2 * π * Metric.infDist μ₀ Γ / L) * ∏ j, ‖μ₀ - z j‖ ≤ curveL2Norm Γ (∏ j, (X - C (z j)))`. -/
theorem mul_prod_norm_sub_le_curveL2Norm
    {Γ : Set ℂ} (hΓ : TauCeti.IsJordanCurve Γ) (hfin : (μH[1] : Measure ℂ) Γ < ⊤)
    {μ₀ : ℂ} (hμ₀ : μ₀ ∈ TauCeti.jordanInside Γ) (D : ℕ) (z : Fin D → ℂ) :
    (2 * Real.pi * Metric.infDist μ₀ Γ / ((μH[1] : Measure ℂ) Γ).toReal) *
        (∏ j : Fin D, ‖μ₀ - z j‖) ≤
      curveL2Norm Γ (∏ j : Fin D, (Polynomial.X - Polynomial.C (z j))) := by
  have hL_pos := hausdorffMeasure_toReal_pos hΓ hfin
  have hd : 0 < Metric.infDist μ₀ Γ := infDist_pos_of_mem_jordanInside hΓ hμ₀
  set P : ℂ[X] := ∏ j : Fin D, (Polynomial.X - Polynomial.C (z j))
  have heval : ‖P.eval μ₀‖ = ∏ j : Fin D, ‖μ₀ - z j‖ := by
    simp [P, Polynomial.eval_prod, norm_prod]
  have hbound := norm_eval_le_div_infDist_mul_curveL2Norm hΓ hfin hμ₀ P
  rw [heval, div_mul_eq_mul_div, le_div_iff₀ (mul_pos Real.two_pi_pos hd)] at hbound
  rw [div_mul_eq_mul_div, div_le_iff₀ hL_pos]
  linarith

/-- **Explicit degree-independent monic root-product upper bound.** For any rectifiable Jordan
curve `Γ ⊆ ℂ`, `μ₀ : ℂ`, `D : ℕ`, and `z : Fin D → ℂ`,
`curveL2Norm Γ (∏ j, (X - C (z j))) ≤ ∏ j, (Metric.infDist μ₀ Γ + Metric.diam Γ + ‖μ₀ - z j‖)`. -/
theorem curveL2Norm_prod_X_sub_C_le
    {Γ : Set ℂ} (hΓ : TauCeti.IsJordanCurve Γ) (hfin : (μH[1] : Measure ℂ) Γ < ⊤)
    (μ₀ : ℂ) (D : ℕ) (z : Fin D → ℂ) :
    curveL2Norm Γ (∏ j : Fin D, (Polynomial.X - Polynomial.C (z j))) ≤
      ∏ j : Fin D, (Metric.infDist μ₀ Γ + Metric.diam Γ + ‖μ₀ - z j‖) := by
  set R₀ : ℝ := Metric.infDist μ₀ Γ + Metric.diam Γ
  have hR₀ : 0 ≤ R₀ := add_nonneg Metric.infDist_nonneg Metric.diam_nonneg
  refine curveL2Norm_le_of_forall_mem_norm_le hΓ hfin
    (Finset.prod_nonneg fun j _ ↦ add_nonneg hR₀ (norm_nonneg _)) fun w hw ↦ ?_
  simp only [Polynomial.eval_prod, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C,
    norm_prod]
  have hw_dist : ‖w - μ₀‖ ≤ R₀ := by
    rw [← dist_eq_norm']
    exact Metric.dist_le_infDist_add_diam hΓ.isCompact.isBounded hw
  gcongr with j
  calc ‖w - z j‖ = ‖(w - μ₀) + (μ₀ - z j)‖ := by ring_nf
    _ ≤ ‖w - μ₀‖ + ‖μ₀ - z j‖ := norm_add_le _ _
    _ ≤ R₀ + ‖μ₀ - z j‖ := by gcongr

/-- **Degree-independent two-sided monic root-product bounds on rectifiable Jordan curves.**
For every rectifiable Jordan curve `Γ ⊆ ℂ` and every `μ₀ ∈ TauCeti.jordanInside Γ`, there exist
`R₀ > 0`, `c₀ > 0`, and `C₀ > 0` independent of `D` and `z` such that for all `D : ℕ` and
`z : Fin D → ℂ`,
`c₀ * ∏ j, ‖μ₀ - z j‖ ≤ curveL2Norm Γ (∏ j, (X - C (z j))) ≤ C₀ * ∏ j, (R₀ + ‖μ₀ - z j‖)`. -/
theorem exists_root_prod_bounds_curveL2Norm
    {Γ : Set ℂ} (hΓ : TauCeti.IsJordanCurve Γ) (hfin : (μH[1] : Measure ℂ) Γ < ⊤)
    {μ₀ : ℂ} (hμ₀ : μ₀ ∈ TauCeti.jordanInside Γ) :
    ∃ R₀ > 0, ∃ c₀ > 0, ∃ C₀ > 0, ∀ (D : ℕ) (z : Fin D → ℂ),
      c₀ * (∏ j : Fin D, ‖μ₀ - z j‖) ≤
        curveL2Norm Γ (∏ j : Fin D, (Polynomial.X - Polynomial.C (z j))) ∧
      curveL2Norm Γ (∏ j : Fin D, (Polynomial.X - Polynomial.C (z j))) ≤
        C₀ * ∏ j : Fin D, (R₀ + ‖μ₀ - z j‖) := by
  have hL_pos := hausdorffMeasure_toReal_pos hΓ hfin
  have hd : 0 < Metric.infDist μ₀ Γ := infDist_pos_of_mem_jordanInside hΓ hμ₀
  refine ⟨Metric.infDist μ₀ Γ + Metric.diam Γ,
    add_pos_of_pos_of_nonneg hd Metric.diam_nonneg,
    2 * Real.pi * Metric.infDist μ₀ Γ / ((μH[1] : Measure ℂ) Γ).toReal,
    div_pos (mul_pos Real.two_pi_pos hd) hL_pos,
    1, zero_lt_one, fun D z ↦ ⟨mul_prod_norm_sub_le_curveL2Norm hΓ hfin hμ₀ D z, ?_⟩⟩
  rw [one_mul]
  exact curveL2Norm_prod_X_sub_C_le hΓ hfin μ₀ D z

end CauchyAndRootProductBounds

/-! ### 5. Concrete circle orthonormal polynomial basis and exterior sharpness counterexample -/

section CircleBasisAndSharpness

/-- Hausdorff integration on a circle `Metric.sphere c r` (`0 < r`) reduces to angular integration
along `circleMap c r` over `0..(2 * Real.pi)` weighted by the radius `r`. -/
theorem setIntegral_sphere_hausdorffMeasure_eq_intervalIntegral
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (c : ℂ) {r : ℝ} (hr : 0 < r) {F : ℂ → E} (hF : ContinuousOn F (Metric.sphere c r)) :
    ∫ z in Metric.sphere c r, F z ∂(μH[1] : Measure ℂ) =
      r • ∫ θ in (0 : ℝ)..(2 * Real.pi), F (circleMap c r θ) := by
  set L : ℝ := 2 * Real.pi * r
  have hL_pos : 0 < L := mul_pos Real.two_pi_pos hr
  set g : ℝ → ℂ := fun s ↦ circleMap c r (s / r)
  have hg_deriv : ∀ s : ℝ, HasDerivAt g ((r⁻¹ : ℝ) • (circleMap 0 r (s / r) * I)) s := fun s ↦ by
    have h1 : HasDerivAt (fun x : ℝ ↦ x / r) r⁻¹ s := by
      simpa [div_eq_mul_inv] using (hasDerivAt_id s).mul_const r⁻¹
    exact (hasDerivAt_circleMap c r (s / r)).scomp s h1
  have hg_lip : LipschitzOnWith 1 g (Icc 0 L) := by
    refine Convex.lipschitzOnWith_of_nnNorm_deriv_le (fun s _ ↦ (hg_deriv s).differentiableAt)
      (fun s _ ↦ ?_) (convex_Icc 0 L)
    rw [← NNReal.coe_le_coe, coe_nnNorm, (hg_deriv s).deriv, norm_smul, Real.norm_eq_abs,
      abs_of_pos (inv_pos.mpr hr), norm_mul, norm_circleMap_zero, abs_of_pos hr, norm_I, mul_one,
      inv_mul_cancel₀ hr.ne', NNReal.coe_one]
  have hg_closed : g 0 = g L := by
    simp only [g, L, zero_div, mul_div_cancel_right₀ _ hr.ne']
    simpa using (periodic_circleMap c r 0).symm
  have hg_img_Icc : g '' Icc 0 L = Metric.sphere c r := by
    refine Subset.antisymm ?_ ?_
    · rintro _ ⟨s, -, rfl⟩
      have h := circleMap_mem_sphere' c r (s / r)
      rwa [abs_of_pos hr] at h
    · intro z hz
      have hz' : z ∈ Metric.sphere c |r| := by rwa [abs_of_pos hr]
      obtain ⟨θ, hθ, rfl⟩ := (image_circleMap_Ioc c r).symm.subset hz'
      exact ⟨θ * r, ⟨mul_nonneg hθ.1.le hr.le, mul_le_mul_of_nonneg_right hθ.2 hr.le⟩,
        by simp [g, mul_div_cancel_right₀ _ hr.ne']⟩
  have hg_img_Ico : g '' Ico 0 L = Metric.sphere c r := by
    rw [image_Ico_eq_image_Icc_of_closed hL_pos hg_closed, hg_img_Icc]
  have hmeas : (μH[1] : Measure ℂ) (Metric.sphere c r) = ENNReal.ofReal L := by
    rw [← Measure.euclideanHausdorffMeasure_one, Complex.euclideanHausdorffMeasure_sphere]
  rw [setIntegral_hausdorffMeasure_eq_intervalIntegral_of_lipschitzOnWith_one hL_pos.le hg_lip
    hg_img_Ico hmeas (hF.aestronglyMeasurable isClosed_sphere.measurableSet)]
  have hsub := intervalIntegral.integral_comp_mul_right (fun θ ↦ F (circleMap c r θ))
    (inv_ne_zero hr.ne') (a := 0) (b := L)
  have hrL : L * r⁻¹ = 2 * Real.pi := by dsimp [L]; field_simp [hr.ne']
  dsimp only [g]
  simp_rw [div_eq_mul_inv]
  rw [inv_inv, zero_mul, hrL] at hsub
  exact hsub

/-- Canonical degree-`j` orthonormal polynomial on the circle `Metric.sphere c r`:
`circleOrthonormalPoly c r j = C ((r : ℂ)⁻¹ ^ j) * (X - C c) ^ j`. -/
noncomputable def circleOrthonormalPoly (c : ℂ) (r : ℝ) (j : ℕ) : ℂ[X] :=
  Polynomial.C ((r : ℂ)⁻¹ ^ j) * (Polynomial.X - Polynomial.C c) ^ j

/-- Explicit formula for `Complex.circleOrthonormalPoly`. -/
theorem circleOrthonormalPoly_def (c : ℂ) (r : ℝ) (j : ℕ) :
    circleOrthonormalPoly c r j =
      Polynomial.C ((r : ℂ)⁻¹ ^ j) * (Polynomial.X - Polynomial.C c) ^ j := by rfl

/-- At degree `0`, `circleOrthonormalPoly c r 0 = 1`. -/
@[simp, grind =]
theorem circleOrthonormalPoly_zero (c : ℂ) (r : ℝ) : circleOrthonormalPoly c r 0 = 1 := by
  simp [circleOrthonormalPoly_def]

/-- For `r ≠ 0`, `(circleOrthonormalPoly c r j).natDegree = j`. -/
@[simp, grind =]
theorem natDegree_circleOrthonormalPoly (c : ℂ) {r : ℝ} (hr : r ≠ 0) (j : ℕ) :
    (circleOrthonormalPoly c r j).natDegree = j := by
  have hc_ne : ((r : ℂ)⁻¹ ^ j) ≠ 0 := pow_ne_zero j (inv_ne_zero (ofReal_ne_zero.mpr hr))
  rw [circleOrthonormalPoly_def, Polynomial.natDegree_C_mul hc_ne,
    Polynomial.natDegree_pow' (by
      rw [Polynomial.leadingCoeff_X_sub_C, one_pow]; exact one_ne_zero),
    Polynomial.natDegree_X_sub_C, mul_one]

/-- **Orthonormality of scaled centered monomials on `Metric.sphere c r` (`0 < r`).** -/
theorem curveL2Inner_sphere_C_inv_pow_mul_X_sub_C_pow (c : ℂ) {r : ℝ} (hr : 0 < r) (i j : ℕ) :
    curveL2Inner (Metric.sphere c r)
      (Polynomial.C ((r : ℂ)⁻¹ ^ i) * (Polynomial.X - Polynomial.C c) ^ i)
      (Polynomial.C ((r : ℂ)⁻¹ ^ j) * (Polynomial.X - Polynomial.C c) ^ j) =
      if i = j then 1 else 0 := by
  have hrC : (r : ℂ) ≠ 0 := ofReal_ne_zero.mpr hr.ne'
  have hmeas : ((μH[1] : Measure ℂ) (Metric.sphere c r)).toReal = 2 * Real.pi * r := by
    rw [← Measure.euclideanHausdorffMeasure_one, Complex.euclideanHausdorffMeasure_sphere,
      ENNReal.toReal_ofReal (mul_pos Real.two_pi_pos hr).le]
  set Pᵢ : ℂ[X] := Polynomial.C ((r : ℂ)⁻¹ ^ i) * (Polynomial.X - Polynomial.C c) ^ i
  set Pⱼ : ℂ[X] := Polynomial.C ((r : ℂ)⁻¹ ^ j) * (Polynomial.X - Polynomial.C c) ^ j
  have heval_circle : ∀ (k : ℕ) (θ : ℝ),
      (Polynomial.C ((r : ℂ)⁻¹ ^ k) * (Polynomial.X - Polynomial.C c) ^ k).eval
        (circleMap c r θ) = exp ((k : ℂ) * (θ : ℂ) * I) := fun k θ ↦ by
    simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_sub,
      Polynomial.eval_X, circleMap, add_sub_cancel_left, mul_pow, ← mul_assoc]
    rw [← mul_pow, inv_mul_cancel₀ hrC, one_pow, one_mul, ← exp_natCast_mul]
    ring_nf
  have hcont : ContinuousOn (fun z : ℂ ↦ starRingEnd ℂ (Pᵢ.eval z) * Pⱼ.eval z)
      (Metric.sphere c r) :=
    ((continuous_conj.comp Pᵢ.continuous).mul Pⱼ.continuous).continuousOn
  rw [curveL2Inner_def, hmeas,
    setIntegral_sphere_hausdorffMeasure_eq_intervalIntegral c hr hcont]
  by_cases hij : i = j
  · subst hij
    simp only [↓reduceIte]
    have hint1 : (fun θ : ℝ ↦ starRingEnd ℂ (Pᵢ.eval (circleMap c r θ)) *
        Pᵢ.eval (circleMap c r θ)) = fun _ ↦ (1 : ℂ) := by
      ext θ
      dsimp only [Pᵢ]
      rw [heval_circle i θ, RCLike.conj_mul,
        show (i : ℂ) * (θ : ℂ) * I = ((i * θ : ℝ) : ℂ) * I by push_cast; ring,
        norm_exp_ofReal_mul_I]
      norm_num
    rw [hint1, intervalIntegral.integral_const, sub_zero, real_smul, real_smul, mul_one,
      ofReal_mul, ofReal_mul, ofReal_ofNat]
    have h2pi_ne : (2 * (Real.pi : ℂ) * (r : ℂ)) ≠ 0 := by
      exact_mod_cast (mul_pos Real.two_pi_pos hr).ne'
    calc (2 * (Real.pi : ℂ) * (r : ℂ))⁻¹ * ((r : ℂ) * (2 * (Real.pi : ℂ)))
        = (2 * (Real.pi : ℂ) * (r : ℂ))⁻¹ * (2 * (Real.pi : ℂ) * (r : ℂ)) := by ring
      _ = 1 := inv_mul_cancel₀ h2pi_ne
  · simp only [hij, ↓reduceIte]
    set k : ℤ := (j : ℤ) - (i : ℤ)
    have hk_ne : (k : ℂ) ≠ 0 := Int.cast_ne_zero.mpr (sub_ne_zero.mpr fun h ↦
      hij (Int.ofNat.inj h.symm))
    have hkI_ne : (k : ℂ) * I ≠ 0 := mul_ne_zero hk_ne I_ne_zero
    have hint_exp : (fun θ : ℝ ↦ starRingEnd ℂ (Pᵢ.eval (circleMap c r θ)) *
        Pⱼ.eval (circleMap c r θ)) = fun (θ : ℝ) ↦ exp ((k : ℂ) * (θ : ℂ) * I) := by
      ext θ
      dsimp only [Pᵢ, Pⱼ]
      rw [heval_circle i θ, heval_circle j θ, ← exp_conj]
      simp only [map_mul, conj_natCast, conj_ofReal, conj_I, mul_neg, ← Complex.exp_add, k]
      congr 1; push_cast; ring
    have hprim : ∀ θ ∈ uIcc (0 : ℝ) (2 * Real.pi),
        HasDerivAt (fun t : ℝ ↦ exp ((k : ℂ) * (t : ℂ) * I) / ((k : ℂ) * I))
          (exp ((k : ℂ) * (θ : ℂ) * I)) θ := fun θ _ ↦ by
      have hlin : HasDerivAt (fun t : ℝ ↦ (k : ℂ) * (t : ℂ) * I) ((k : ℂ) * I) θ := by
        simpa [mul_assoc, mul_comm I] using
          ((Complex.ofRealCLM.hasDerivAt (x := θ)).const_mul (k : ℂ)).mul_const I
      simpa [mul_div_cancel_right₀ _ hkI_ne] using (hlin.cexp).div_const ((k : ℂ) * I)
    have hint_cont : Continuous (fun θ : ℝ ↦ exp ((k : ℂ) * (θ : ℂ) * I)) := by fun_prop
    rw [hint_exp, intervalIntegral.integral_eq_sub_of_hasDerivAt hprim
      (hint_cont.intervalIntegrable 0 (2 * Real.pi))]
    have hsub_zero : exp ((k : ℂ) * ((2 * Real.pi : ℝ) : ℂ) * I) / ((k : ℂ) * I) -
        exp ((k : ℂ) * ((0 : ℝ) : ℂ) * I) / ((k : ℂ) * I) = 0 := by
      have hper : exp ((k : ℂ) * ((2 * Real.pi : ℝ) : ℂ) * I) = 1 := by
        rw [show (k : ℂ) * ((2 * Real.pi : ℝ) : ℂ) * I = (k : ℂ) * (2 * Real.pi * I) by
          push_cast; ring]
        exact Complex.exp_int_mul_two_pi_mul_I k
      rw [hper, ofReal_zero, mul_zero, zero_mul, exp_zero, sub_self]
    rw [hsub_zero, smul_zero, mul_zero]

/-- `Complex.circleOrthonormalPoly c r` forms an orthonormal sequence with respect to
`Complex.curveL2Inner (Metric.sphere c r)` whenever `0 < r`. -/
@[simp, grind =]
theorem curveL2Inner_circleOrthonormalPoly (c : ℂ) {r : ℝ} (hr : 0 < r) (i j : ℕ) :
    curveL2Inner (Metric.sphere c r) (circleOrthonormalPoly c r i) (circleOrthonormalPoly c r j) =
      if i = j then 1 else 0 :=
  curveL2Inner_sphere_C_inv_pow_mul_X_sub_C_pow c hr i j

/-- **Exterior hypothesis-sharpness on circles.** If `μ₀` lies in
`TauCeti.jordanOutside (Metric.sphere c r)` (`0 < r`), no positive degree-independent constant
`c₀ > 0` can satisfy the monic root-product lower bound along the constant root tuple `z _ = c`. -/
theorem not_exists_root_prod_lower_bound_sphere_outside {c μ₀ : ℂ} {r : ℝ} (hr : 0 < r)
    (hμ₀ : μ₀ ∈ TauCeti.jordanOutside (Metric.sphere c r)) :
    ¬ ∃ c₀ > 0, ∀ D : ℕ,
      c₀ * (∏ _ : Fin D, ‖μ₀ - c‖) ≤
        curveL2Norm (Metric.sphere c r) (∏ _ : Fin D, (Polynomial.X - Polynomial.C c)) := by
  rw [TauCeti.mem_jordanOutside_sphere_iff hr.le] at hμ₀
  rintro ⟨c₀, hc₀, hbound⟩
  have hnorm_pow : ∀ D : ℕ,
      curveL2Norm (Metric.sphere c r) ((Polynomial.X - Polynomial.C c) ^ D) = r ^ D := by
    intro D
    have hdecomp : (Polynomial.X - Polynomial.C c) ^ D =
        ((r : ℂ) ^ D) • circleOrthonormalPoly c r D := by
      rw [circleOrthonormalPoly_def, Polynomial.smul_eq_C_mul, ← mul_assoc, ← map_mul,
        ← mul_pow, mul_inv_cancel₀ (ofReal_ne_zero.mpr hr.ne'), one_pow, map_one, one_mul]
    have hnorm1 : curveL2Norm (Metric.sphere c r) (circleOrthonormalPoly c r D) = 1 := by
      have hsq := curveL2Inner_self_eq_norm_sq (Metric.sphere c r) (circleOrthonormalPoly c r D)
      rw [curveL2Inner_circleOrthonormalPoly c hr D D, ← ofReal_pow] at hsq
      simp only [↓reduceIte] at hsq
      have hsq_r : curveL2Norm (Metric.sphere c r) (circleOrthonormalPoly c r D) ^ 2 = 1 ^ 2 := by
        simpa using ofReal_inj.mp hsq.symm
      exact (sq_eq_sq₀ (curveL2Norm_nonneg _ _) zero_le_one).mp hsq_r
    rw [hdecomp, curveL2Norm_smul, hnorm1, mul_one, norm_pow, Complex.norm_real,
      Real.norm_of_nonneg hr.le]
  set q : ℝ := ‖μ₀ - c‖ / r
  have hq_gt : 1 < q := (one_lt_div hr).mpr hμ₀
  obtain ⟨D, hD⟩ := exists_nat_gt (c₀⁻¹ / (q - 1))
  have hbernoulli : 1 + (D : ℝ) * (q - 1) ≤ q ^ D :=
    one_add_mul_sub_le_pow (by linarith : (-1 : ℝ) ≤ q) D
  have hgt : c₀⁻¹ < q ^ D := by
    have h1 : c₀⁻¹ < (D : ℝ) * (q - 1) := (div_lt_iff₀ (sub_pos.mpr hq_gt)).mp hD
    linarith
  have hle := hbound D
  simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin] at hle
  rw [hnorm_pow D] at hle
  have h1 : c₀ * q ^ D ≤ 1 := by
    rw [div_pow, mul_div_assoc', div_le_one (pow_pos hr D)]
    exact hle
  have hqD_le : q ^ D ≤ c₀⁻¹ := by
    rw [inv_eq_one_div, le_div_iff₀' hc₀]
    exact h1
  linarith

/-- **Sharpness witness on the unit circle at `μ₀ = 2`.** The point `(2 : ℂ)` lies outside
`TauCeti.jordanInside (Metric.sphere (0 : ℂ) 1)` and refutes the existence of any `c₀ > 0`
bounding `c₀ * ∏ _ : Fin D, ‖(2 : ℂ) - 0‖ ≤ curveL2Norm (Metric.sphere 0 1) (∏ _, (X - C 0))`
uniformly in `D : ℕ`. -/
theorem not_exists_root_prod_lower_bound_unitSphere_two :
    (2 : ℂ) ∉ TauCeti.jordanInside (Metric.sphere (0 : ℂ) 1) ∧
      ¬ ∃ c₀ > 0, ∀ D : ℕ,
        c₀ * (∏ _ : Fin D, ‖(2 : ℂ) - 0‖) ≤
          curveL2Norm (Metric.sphere (0 : ℂ) 1)
            (∏ _ : Fin D, (Polynomial.X - Polynomial.C 0)) :=
  ⟨TauCeti.two_notMem_jordanInside_unitSphere,
    not_exists_root_prod_lower_bound_sphere_outside zero_lt_one
      TauCeti.two_mem_jordanOutside_unitSphere⟩

end CircleBasisAndSharpness

end Complex
