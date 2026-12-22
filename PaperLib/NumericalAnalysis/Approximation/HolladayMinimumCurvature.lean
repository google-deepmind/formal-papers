module

public import PaperLib.NumericalAnalysis.Approximation.NaturalCubicSpline

import PaperLib.Analysis.Sobolev.DirichletCurvature.GreenIsometry
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Holladay's Minimum-Curvature Theorem and Spline Optimality

This module establishes Holladay's Pythagorean curvature decomposition and strict minimum-curvature
optimality theorem for natural cubic splines over `DirichletCurvature.HasCurvatureSobolev a b`,
together with an explicit non-affine three-knot spline benchmark on $[0, 2]$.

## Main declarations

* Holladay's minimum-curvature theorem (`thm:dc-holladay`):
  `DirichletCurvature.hasDirichletCurvature_sub_of_isNaturalCubicSpline`,
  `DirichletCurvature.integral_deriv2_sq_eq_add_of_isNaturalCubicSpline`,
  `DirichletCurvature.integral_deriv2_sq_le_of_isNaturalCubicSpline`,
  `DirichletCurvature.integral_deriv2_sq_eq_iff_eqOn_of_isNaturalCubicSpline`,
  `DirichletCurvature.integral_deriv2_sq_lt_of_isNaturalCubicSpline`.
* Explicit three-knot spline benchmark (`prop:dc-spline-witness`):
  `DirichletCurvature.threeKnotPartition`, `DirichletCurvature.threeKnotSpline`,
  `DirichletCurvature.isNaturalCubicSpline_threeKnotSpline`,
  `DirichletCurvature.integral_deriv2_sq_threeKnotSpline`,
  `DirichletCurvature.threeKnotSineInterp`,
  `DirichletCurvature.integral_deriv2_sq_threeKnotSineInterp`,
  `DirichletCurvature.integral_deriv2_sq_threeKnotSpline_lt_sineInterp`.

## References

* Patricia Díaz de Alba, Luisa Fermo, Federica Pes, Giuseppe Rodriguez, *Regularized
  minimal-norm solution of an overdetermined system of first kind integral equations*,
  arXiv:2201.12054 (2022) (source licensed under CC BY 4.0).
-/

@[expose] public noncomputable section

open MeasureTheory Set Filter
open scoped InnerProductSpace Real Topology

namespace DirichletCurvature


section Holladay

/-- If `s` is a natural cubic spline on a strict partition `a = t 0 < ⋯ < t m = b` (`m ≥ 1`) and
`F : ℝ → ℝ` has `HasCurvatureSobolev a b F` with `F (t i) = s (t i)` at every knot, then `F - s`
belongs to `HasDirichletCurvature a b`. -/
theorem hasDirichletCurvature_sub_of_isNaturalCubicSpline {m : ℕ} (hm : 1 ≤ m)
    {a b : ℝ} {t : Fin (m + 1) → ℝ} (ht0 : t 0 = a) (htm : t (Fin.last m) = b)
    (ht_strict : StrictMono t) {s F : ℝ → ℝ}
    (hs : IsNaturalCubicSpline a b t s) (hF : HasCurvatureSobolev a b F)
    (h_interp : ∀ i : Fin (m + 1), F (t i) = s (t i)) :
    HasDirichletCurvature a b (F - s) := by
  have hab : a < b := by
    rw [← ht0, ← htm]
    exact ht_strict (show (0 : Fin (m + 1)) < Fin.last m from Fin.mk_lt_mk.mpr hm)
  refine ⟨?_, ?_, hasCurvatureSobolev_sub hab hF hs.hasCurvatureSobolev⟩
  · rw [Pi.sub_apply, ← ht0, h_interp 0, sub_self]
  · rw [Pi.sub_apply, ← htm, h_interp (Fin.last m), sub_self]

/-- **Holladay's Pythagorean curvature decomposition**: for a natural cubic spline `s` on a strict
partition `a = t 0 < ⋯ < t m = b` (`m ≥ 1`) and any `F` satisfying `HasCurvatureSobolev a b F` and
interpolating `s` at every knot,
`∫_a^b (D² F)² = ∫_a^b (D² s)² + ∫_a^b (D² F - D² s)²`. -/
theorem integral_deriv2_sq_eq_add_of_isNaturalCubicSpline {m : ℕ} (hm : 1 ≤ m)
    {a b : ℝ} {t : Fin (m + 1) → ℝ} (ht0 : t 0 = a) (htm : t (Fin.last m) = b)
    (ht_strict : StrictMono t) {s F : ℝ → ℝ}
    (hs : IsNaturalCubicSpline a b t s) (hF : HasCurvatureSobolev a b F)
    (h_interp : ∀ i : Fin (m + 1), F (t i) = s (t i)) :
    (∫ x in a..b, (derivWithin (derivWithin F (Icc a b)) (Icc a b) x) ^ 2) =
      (∫ x in a..b, (derivWithin (derivWithin s (Icc a b)) (Icc a b) x) ^ 2) +
        ∫ x in a..b,
          (derivWithin (derivWithin F (Icc a b)) (Icc a b) x -
            derivWithin (derivWithin s (Icc a b)) (Icc a b) x) ^ 2 := by
  have hab : a < b := by
    rw [← ht0, ← htm]
    exact ht_strict (show (0 : Fin (m + 1)) < Fin.last m from Fin.mk_lt_mk.mpr hm)
  let g : ℝ → ℝ := F - s
  have hg_dir : HasDirichletCurvature a b g :=
    hasDirichletCurvature_sub_of_isNaturalCubicSpline hm ht0 htm ht_strict hs hF h_interp
  have hg_knots : ∀ i : Fin (m + 1), g (t i) = 0 := fun i ↦ by
    simp [g, h_interp i]
  have horth := integral_deriv2_mul_eq_zero_of_isNaturalCubicSpline
    hm ht0 htm ht_strict hs hg_dir.2.2 hg_knots
  have hsub_ae := derivWithin_derivWithin_sub_ae hab hF hs.hasCurvatureSobolev
  let s₂ : ℝ → ℝ := derivWithin (derivWithin s (Icc a b)) (Icc a b)
  let F₂ : ℝ → ℝ := derivWithin (derivWithin F (Icc a b)) (Icc a b)
  let g₂ : ℝ → ℝ := derivWithin (derivWithin g (Icc a b)) (Icc a b)
  have : IsFiniteMeasure (volume.restrict (Icc a b)) :=
    isFiniteMeasure_restrict.mpr measure_Icc_lt_top.ne
  have hs₂_int_sq : IntervalIntegrable (fun x ↦ (s₂ x) ^ 2) volume a b := by
    have hi : IntegrableOn (fun x ↦ (s₂ x) ^ 2) (Icc a b) :=
      hs.hasCurvatureSobolev.2.2.integrable_sq
    exact (intervalIntegrable_iff_integrableOn_Ioc_of_le hab.le).mpr
      (hi.mono_set Ioc_subset_Icc_self)
  have hdiff_memLp : MemLp (fun x ↦ F₂ x - s₂ x) 2 (volume.restrict (Icc a b)) :=
    hF.2.2.sub hs.hasCurvatureSobolev.2.2
  have hdiff_int_sq : IntervalIntegrable (fun x ↦ (F₂ x - s₂ x) ^ 2) volume a b := by
    have hi : IntegrableOn (fun x ↦ (F₂ x - s₂ x) ^ 2) (Icc a b) := hdiff_memLp.integrable_sq
    exact (intervalIntegrable_iff_integrableOn_Ioc_of_le hab.le).mpr
      (hi.mono_set Ioc_subset_Icc_self)
  have hcross_int : IntervalIntegrable (fun x ↦ 2 * (s₂ x * (F₂ x - s₂ x))) volume a b := by
    have h1 : IntervalIntegrable (fun x ↦ F₂ x - s₂ x) volume a b := by
      have hi : IntegrableOn (fun x ↦ F₂ x - s₂ x) (Icc a b) := hdiff_memLp.integrable one_le_two
      exact (intervalIntegrable_iff_integrableOn_Ioc_of_le hab.le).mpr
        (hi.mono_set Ioc_subset_Icc_self)
    exact (h1.continuousOn_mul (uIcc_of_le hab.le ▸ hs.2.2.1)).const_mul 2
  have horth_diff : (∫ x in a..b, s₂ x * (F₂ x - s₂ x)) = 0 := by
    rw [← horth]
    refine intervalIntegral.integral_congr_ae ?_
    rw [uIoc_of_le hab.le]
    have hae_ioc : ∀ᵐ x ∂(volume.restrict (Ioc a b)), g₂ x = F₂ x - s₂ x :=
      ae_restrict_of_ae_restrict_of_subset Ioc_subset_Icc_self hsub_ae
    rw [ae_restrict_iff' measurableSet_Ioc] at hae_ioc
    filter_upwards [hae_ioc] with x hx hx_mem
    change s₂ x * (F₂ x - s₂ x) = s₂ x * g₂ x
    rw [hx hx_mem]
  have hexpand : (fun x ↦ (F₂ x) ^ 2) =
      fun x ↦ ((s₂ x) ^ 2 + (F₂ x - s₂ x) ^ 2) + 2 * (s₂ x * (F₂ x - s₂ x)) := by
    ext x; ring
  change (∫ x in a..b, (F₂ x) ^ 2) =
    (∫ x in a..b, (s₂ x) ^ 2) + ∫ x in a..b, (F₂ x - s₂ x) ^ 2
  rw [hexpand, intervalIntegral.integral_add (hs₂_int_sq.add hdiff_int_sq) hcross_int,
    intervalIntegral.integral_add hs₂_int_sq hdiff_int_sq,
    intervalIntegral.integral_const_mul, horth_diff, mul_zero, add_zero]

/-- **Holladay's minimum-curvature inequality**: among all `HasCurvatureSobolev a b` functions `F`
interpolating a natural cubic spline `s` on `a = t 0 < ⋯ < t m = b` (`m ≥ 1`), `s` minimizes the
integrated squared second derivative `∫ x in a..b, (D² F x) ^ 2`. -/
theorem integral_deriv2_sq_le_of_isNaturalCubicSpline {m : ℕ} (hm : 1 ≤ m)
    {a b : ℝ} {t : Fin (m + 1) → ℝ} (ht0 : t 0 = a) (htm : t (Fin.last m) = b)
    (ht_strict : StrictMono t) {s F : ℝ → ℝ}
    (hs : IsNaturalCubicSpline a b t s) (hF : HasCurvatureSobolev a b F)
    (h_interp : ∀ i : Fin (m + 1), F (t i) = s (t i)) :
    (∫ x in a..b, (derivWithin (derivWithin s (Icc a b)) (Icc a b) x) ^ 2) ≤
      ∫ x in a..b, (derivWithin (derivWithin F (Icc a b)) (Icc a b) x) ^ 2 := by
  have hab : a < b := by
    rw [← ht0, ← htm]
    exact ht_strict (show (0 : Fin (m + 1)) < Fin.last m from Fin.mk_lt_mk.mpr hm)
  rw [integral_deriv2_sq_eq_add_of_isNaturalCubicSpline hm ht0 htm ht_strict hs hF h_interp]
  have hnonneg : 0 ≤ ∫ x in a..b,
      (derivWithin (derivWithin F (Icc a b)) (Icc a b) x -
        derivWithin (derivWithin s (Icc a b)) (Icc a b) x) ^ 2 :=
    intervalIntegral.integral_nonneg hab.le fun _ _ ↦ sq_nonneg _
  linarith

/-- **Holladay's equality rigidity**: equality holds in Holladay's minimum-curvature inequality if
and only if `F` agrees with `s` everywhere on `[a, b]`. -/
theorem integral_deriv2_sq_eq_iff_eqOn_of_isNaturalCubicSpline {m : ℕ} (hm : 1 ≤ m)
    {a b : ℝ} {t : Fin (m + 1) → ℝ} (ht0 : t 0 = a) (htm : t (Fin.last m) = b)
    (ht_strict : StrictMono t) {s F : ℝ → ℝ}
    (hs : IsNaturalCubicSpline a b t s) (hF : HasCurvatureSobolev a b F)
    (h_interp : ∀ i : Fin (m + 1), F (t i) = s (t i)) :
    (∫ x in a..b, (derivWithin (derivWithin s (Icc a b)) (Icc a b) x) ^ 2) =
      (∫ x in a..b, (derivWithin (derivWithin F (Icc a b)) (Icc a b) x) ^ 2) ↔
      EqOn F s (Icc a b) := by
  have hab : a < b := by
    rw [← ht0, ← htm]
    exact ht_strict (show (0 : Fin (m + 1)) < Fin.last m from Fin.mk_lt_mk.mpr hm)
  constructor
  · intro hEqInt
    have hpyth := integral_deriv2_sq_eq_add_of_isNaturalCubicSpline
      hm ht0 htm ht_strict hs hF h_interp
    have hrem_zero : (∫ x in a..b,
        (derivWithin (derivWithin F (Icc a b)) (Icc a b) x -
          derivWithin (derivWithin s (Icc a b)) (Icc a b) x) ^ 2) = 0 := by
      linarith
    have hg_dir : HasDirichletCurvature a b (F - s) :=
      hasDirichletCurvature_sub_of_isNaturalCubicSpline hm ht0 htm ht_strict hs hF h_interp
    let fg : DirichletCurvatureSpace a b hab :=
      DirichletCurvatureSpace.ofHasDirichletCurvature hg_dir
    have hsub_ae := derivWithin_derivWithin_sub_ae hab hF hs.hasCurvatureSobolev
    have hfg_deriv2_ae : fg.deriv2 =ᵐ[volume.restrict (Icc a b)]
        fun x ↦ derivWithin (derivWithin F (Icc a b)) (Icc a b) x -
          derivWithin (derivWithin s (Icc a b)) (Icc a b) x := by
      refine EventuallyEq.trans ?_ hsub_ae
      rw [← restrict_Ioo_eq_restrict_Icc, Filter.EventuallyEq, ae_restrict_iff' measurableSet_Ioo]
      filter_upwards with x hx
      exact derivWithin_congr (fun _ hy ↦ derivWithin_zeroExtend_eq (F - s) hy)
        (derivWithin_zeroExtend_eq (F - s) (Ioo_subset_Icc_self hx))
    have hnorm_sq : ‖fg‖ ^ 2 = 0 := by
      rw [DirichletCurvatureSpace.norm_sq_eq, ← hrem_zero]
      refine intervalIntegral.integral_congr_ae ?_
      rw [uIoc_of_le hab.le]
      have hae_ioc := ae_restrict_of_ae_restrict_of_subset Ioc_subset_Icc_self hfg_deriv2_ae
      rw [ae_restrict_iff' measurableSet_Ioc] at hae_ioc
      filter_upwards [hae_ioc] with x hx hx_mem
      rw [hx hx_mem]
    have hfg_zero : fg = 0 := norm_eq_zero.mp (sq_eq_zero_iff.mp hnorm_sq)
    intro x hx
    have hval : fg ⟨x, hx⟩ = 0 := by rw [hfg_zero]; rfl
    change (F - s) x = 0 at hval
    exact sub_eq_zero.mp hval
  · intro hEqOn
    have hD1 : EqOn (derivWithin s (Icc a b)) (derivWithin F (Icc a b)) (Icc a b) :=
      fun x hx ↦ derivWithin_congr hEqOn.symm (hEqOn.symm hx)
    have hD2 : EqOn (derivWithin (derivWithin s (Icc a b)) (Icc a b))
        (derivWithin (derivWithin F (Icc a b)) (Icc a b)) (Icc a b) :=
      fun x hx ↦ derivWithin_congr hD1 (hD1 hx)
    refine intervalIntegral.integral_congr fun x hx ↦ ?_
    rw [uIcc_of_le hab.le] at hx
    rw [hD2 hx]

/-- **Strict Holladay curvature optimality**: if `F` satisfies `HasCurvatureSobolev a b F`,
interpolates `s` at every knot, and differs from `s` at some point in `[a, b]`, then
`∫ x in a..b, (D² s x) ^ 2 < ∫ x in a..b, (D² F x) ^ 2`. -/
theorem integral_deriv2_sq_lt_of_isNaturalCubicSpline {m : ℕ} (hm : 1 ≤ m)
    {a b : ℝ} {t : Fin (m + 1) → ℝ} (ht0 : t 0 = a) (htm : t (Fin.last m) = b)
    (ht_strict : StrictMono t) {s F : ℝ → ℝ}
    (hs : IsNaturalCubicSpline a b t s) (hF : HasCurvatureSobolev a b F)
    (h_interp : ∀ i : Fin (m + 1), F (t i) = s (t i))
    (hne : ¬ EqOn F s (Icc a b)) :
    (∫ x in a..b, (derivWithin (derivWithin s (Icc a b)) (Icc a b) x) ^ 2) <
      ∫ x in a..b, (derivWithin (derivWithin F (Icc a b)) (Icc a b) x) ^ 2 :=
  lt_of_le_of_ne
    (integral_deriv2_sq_le_of_isNaturalCubicSpline hm ht0 htm ht_strict hs hF h_interp)
    (fun hEq ↦ hne ((integral_deriv2_sq_eq_iff_eqOn_of_isNaturalCubicSpline
      hm ht0 htm ht_strict hs hF h_interp).mp hEq))

end Holladay

/-! ### Section 3: Explicit three-knot natural cubic spline witness on `[0, 2]` -/

section Witness

/-- Three-knot strict partition `(0, 1, 2)` of `[0, 2]`. -/
def threeKnotPartition : Fin 3 → ℝ := ![0, 1, 2]

/-- Definitional unfolding of `threeKnotPartition`. -/
theorem threeKnotPartition_def : threeKnotPartition = ![0, 1, 2] := rfl

@[simp] theorem threeKnotPartition_zero : threeKnotPartition 0 = 0 := rfl

@[simp] theorem threeKnotPartition_one : threeKnotPartition 1 = 1 := rfl

@[simp] theorem threeKnotPartition_two : threeKnotPartition 2 = 2 := rfl

/-- Strict monotonicity of `threeKnotPartition`. -/
theorem strictMono_threeKnotPartition : StrictMono threeKnotPartition := fun i j hij ↦ by
  fin_cases i <;> fin_cases j <;> simp_all [threeKnotPartition]

/-- Explicit non-affine natural cubic spline on `(0, 1, 2)` interpolating `(0, 1/2, 0)`:
`s(x) = x * (3 - x^2) / 4` for `x ≤ 1` and `(2 - x) * (3 - (2 - x)^2) / 4` for `x > 1`. -/
def threeKnotSpline (x : ℝ) : ℝ :=
  if x ≤ 1 then x * (3 - x ^ 2) / 4 else (2 - x) * (3 - (2 - x) ^ 2) / 4

/-- Definitional unfolding of `threeKnotSpline`. -/
theorem threeKnotSpline_def (x : ℝ) :
    threeKnotSpline x =
      if x ≤ 1 then x * (3 - x ^ 2) / 4 else (2 - x) * (3 - (2 - x) ^ 2) / 4 := rfl

@[simp]
theorem threeKnotSpline_zero : threeKnotSpline 0 = 0 := by
  norm_num [threeKnotSpline]

@[simp]
theorem threeKnotSpline_one : threeKnotSpline 1 = 1 / 2 := by
  norm_num [threeKnotSpline]

@[simp]
theorem threeKnotSpline_two : threeKnotSpline 2 = 0 := by
  norm_num [threeKnotSpline]

private def threeKnotSplineDeriv1 (x : ℝ) : ℝ :=
  if x ≤ 1 then 3 * (1 - x ^ 2) / 4 else -(3 * (1 - (2 - x) ^ 2) / 4)

private def threeKnotSplineDeriv2 (x : ℝ) : ℝ :=
  if x ≤ 1 then -(3 / 2) * x else -(3 / 2) * (2 - x)

private lemma continuous_threeKnotSplineDeriv2 : Continuous threeKnotSplineDeriv2 :=
  continuous_if_le continuous_id continuous_const (by fun_prop) (by fun_prop)
    (fun x hx ↦ by rw [hx]; ring)

private lemma hasDerivAt_if_le_one {f fL fR f' : ℝ → ℝ}
    (hf : ∀ x : ℝ, f x = if x ≤ 1 then fL x else fR x)
    (h_val1 : fL 1 = fR 1)
    (hdL_all : ∀ x ≤ 1, HasDerivAt fL (f' x) x)
    (hdR_all : ∀ x ≥ 1, HasDerivAt fR (f' x) x) (x : ℝ) :
    HasDerivAt f (f' x) x := by
  rcases lt_trichotomy x 1 with hlt | rfl | hgt
  · refine (hdL_all x hlt.le).congr_of_eventuallyEq ?_
    filter_upwards [gt_mem_nhds hlt] with t ht
    simp [hf t, ht.le]
  · rw [← hasDerivWithinAt_univ, ← Iic_union_Ici (a := (1 : ℝ))]
    have hwL : HasDerivWithinAt f (f' 1) (Iic 1) 1 :=
      (hdL_all 1 le_rfl).hasDerivWithinAt.congr
        (fun t (ht : t ≤ 1) ↦ by simp [hf t, ht])
        (by simp [hf 1])
    have hwR : HasDerivWithinAt f (f' 1) (Ici 1) 1 :=
      (hdR_all 1 le_rfl).hasDerivWithinAt.congr
        (fun t (ht : 1 ≤ t) ↦ by
          by_cases h1 : t ≤ 1
          · have ht1 : t = 1 := le_antisymm h1 ht
            subst ht1
            simp [hf 1, h_val1]
          · simp [hf t, h1])
        (by simp [hf 1, h_val1])
    exact hwL.union hwR
  · refine (hdR_all x hgt.le).congr_of_eventuallyEq ?_
    filter_upwards [lt_mem_nhds hgt] with t ht
    simp [hf t, not_le.mpr ht]

private lemma hasDerivAt_threeKnotSpline (x : ℝ) :
    HasDerivAt threeKnotSpline (threeKnotSplineDeriv1 x) x := by
  refine hasDerivAt_if_le_one
    (fL := fun t ↦ t * (3 - t ^ 2) / 4)
    (fR := fun t ↦ (2 - t) * (3 - (2 - t) ^ 2) / 4)
    (fun _ ↦ rfl) (by norm_num)
    (fun t ht ↦ ?_) (fun t ht ↦ ?_) x
  · have h1 : HasDerivAt (fun u : ℝ ↦ (3 / 4 : ℝ) * u - (1 / 4 : ℝ) * u ^ 3)
        ((3 / 4 : ℝ) * 1 - (1 / 4 : ℝ) * (3 * t ^ 2)) t := by
      have ha : HasDerivAt (fun u : ℝ ↦ (3 / 4 : ℝ) * u) ((3 / 4 : ℝ) * 1) t :=
        (hasDerivAt_id t).const_mul (3 / 4 : ℝ)
      have hb : HasDerivAt (fun u : ℝ ↦ (1 / 4 : ℝ) * u ^ 3) ((1 / 4 : ℝ) * (3 * t ^ 2)) t := by
        simpa using (hasDerivAt_pow 3 t).const_mul (1 / 4 : ℝ)
      exact ha.sub hb
    rw [show threeKnotSplineDeriv1 t = 3 * (1 - t ^ 2) / 4 by simp [threeKnotSplineDeriv1, ht]]
    exact (h1.congr_of_eventuallyEq (Eventually.of_forall fun u ↦ by ring)).congr_deriv (by ring)
  · have h1 : HasDerivAt
        (fun u : ℝ ↦ (-1 / 2 : ℝ) + (9 / 4) * u + (-3 / 2) * u ^ 2 + (1 / 4) * u ^ 3)
        (0 + (9 / 4) * 1 + (-3 / 2) * (2 * t ^ 1) + (1 / 4) * (3 * t ^ 2)) t := by
      have hc0 : HasDerivAt (fun _ : ℝ ↦ (-1 / 2 : ℝ)) 0 t := hasDerivAt_const t (-1 / 2)
      have hc1 : HasDerivAt (fun u : ℝ ↦ (9 / 4) * u) ((9 / 4) * 1) t :=
        (hasDerivAt_id t).const_mul (9 / 4)
      have hc2 : HasDerivAt (fun u : ℝ ↦ (-3 / 2) * u ^ 2) ((-3 / 2) * (2 * t ^ 1)) t := by
        simpa using (hasDerivAt_pow 2 t).const_mul (-3 / 2 : ℝ)
      have hc3 : HasDerivAt (fun u : ℝ ↦ (1 / 4) * u ^ 3) ((1 / 4) * (3 * t ^ 2)) t := by
        simpa using (hasDerivAt_pow 3 t).const_mul (1 / 4 : ℝ)
      exact ((hc0.add hc1).add hc2).add hc3
    have hval : threeKnotSplineDeriv1 t = -(3 * (1 - (2 - t) ^ 2) / 4) := by
      by_cases hle : t ≤ 1
      · have ht1 : t = 1 := le_antisymm hle ht
        subst ht1
        norm_num [threeKnotSplineDeriv1]
      · simp [threeKnotSplineDeriv1, hle]
    rw [hval]
    exact (h1.congr_of_eventuallyEq (Eventually.of_forall fun u ↦ by ring)).congr_deriv (by ring)

private lemma hasDerivAt_threeKnotSplineDeriv1 (x : ℝ) :
    HasDerivAt threeKnotSplineDeriv1 (threeKnotSplineDeriv2 x) x := by
  refine hasDerivAt_if_le_one
    (fL := fun t ↦ 3 * (1 - t ^ 2) / 4)
    (fR := fun t ↦ -(3 * (1 - (2 - t) ^ 2) / 4))
    (fun _ ↦ rfl) (by norm_num)
    (fun t ht ↦ ?_) (fun t ht ↦ ?_) x
  · have h1 : HasDerivAt (fun u : ℝ ↦ (3 / 4 : ℝ) + (-3 / 4) * u ^ 2)
        (0 + (-3 / 4) * (2 * t ^ 1)) t := by
      have ha : HasDerivAt (fun _ : ℝ ↦ (3 / 4 : ℝ)) 0 t := hasDerivAt_const t (3 / 4)
      have hb : HasDerivAt (fun u : ℝ ↦ (-3 / 4) * u ^ 2) ((-3 / 4) * (2 * t ^ 1)) t := by
        simpa using (hasDerivAt_pow 2 t).const_mul (-3 / 4 : ℝ)
      exact ha.add hb
    rw [show threeKnotSplineDeriv2 t = -(3 / 2) * t by simp [threeKnotSplineDeriv2, ht]]
    exact (h1.congr_of_eventuallyEq (Eventually.of_forall fun u ↦ by ring)).congr_deriv (by ring)
  · have h1 : HasDerivAt (fun u : ℝ ↦ (9 / 4 : ℝ) + (-3) * u + (3 / 4) * u ^ 2)
        (0 + (-3) * 1 + (3 / 4) * (2 * t ^ 1)) t := by
      have hc0 : HasDerivAt (fun _ : ℝ ↦ (9 / 4 : ℝ)) 0 t := hasDerivAt_const t (9 / 4)
      have hc1 : HasDerivAt (fun u : ℝ ↦ (-3) * u) ((-3) * 1) t :=
        (hasDerivAt_id t).const_mul (-3)
      have hc2 : HasDerivAt (fun u : ℝ ↦ (3 / 4) * u ^ 2) ((3 / 4) * (2 * t ^ 1)) t := by
        simpa using (hasDerivAt_pow 2 t).const_mul (3 / 4 : ℝ)
      exact (hc0.add hc1).add hc2
    have hval : threeKnotSplineDeriv2 t = -(3 / 2) * (2 - t) := by
      by_cases hle : t ≤ 1
      · have ht1 : t = 1 := le_antisymm hle ht
        subst ht1
        norm_num [threeKnotSplineDeriv2]
      · simp [threeKnotSplineDeriv2, hle]
    rw [hval]
    exact (h1.congr_of_eventuallyEq (Eventually.of_forall fun u ↦ by ring)).congr_deriv (by ring)

private lemma derivWithin_derivWithin_threeKnotSpline_eq {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 2) :
    derivWithin (derivWithin threeKnotSpline (Icc 0 2)) (Icc 0 2) x =
      threeKnotSplineDeriv2 x := by
  have h02 : (0 : ℝ) < 2 := by norm_num
  have hD1 : EqOn (derivWithin threeKnotSpline (Icc 0 2)) threeKnotSplineDeriv1 (Icc 0 2) :=
    fun y hy ↦ (hasDerivAt_threeKnotSpline y).hasDerivWithinAt.derivWithin
      (uniqueDiffOn_Icc h02 y hy)
  rw [derivWithin_congr hD1 (hD1 hx)]
  exact (hasDerivAt_threeKnotSplineDeriv1 x).hasDerivWithinAt.derivWithin
    (uniqueDiffOn_Icc h02 x hx)

/-- `threeKnotSpline` is a natural cubic spline on `threeKnotPartition` (`(0, 1, 2)`). -/
theorem isNaturalCubicSpline_threeKnotSpline :
    IsNaturalCubicSpline 0 2 threeKnotPartition threeKnotSpline := by
  have h02 : (0 : ℝ) < 2 := by norm_num
  have hS : HasCurvatureSobolev 0 2 threeKnotSpline :=
    hasCurvatureSobolev_of_hasDerivWithinAt h02
      (fun x _ ↦ (hasDerivAt_threeKnotSpline x).hasDerivWithinAt)
      (fun x _ ↦ (hasDerivAt_threeKnotSplineDeriv1 x).hasDerivWithinAt)
      continuous_threeKnotSplineDeriv2.continuousOn
  refine ⟨hS.1, hS.2.1,
    continuous_threeKnotSplineDeriv2.continuousOn.congr
      (fun x hx ↦ derivWithin_derivWithin_threeKnotSpline_eq hx),
    by rw [derivWithin_derivWithin_threeKnotSpline_eq ⟨le_rfl, by norm_num⟩];
       norm_num [threeKnotSplineDeriv2],
    by rw [derivWithin_derivWithin_threeKnotSpline_eq ⟨by norm_num, le_rfl⟩];
       norm_num [threeKnotSplineDeriv2],
    fun k ↦ ?_⟩
  fin_cases k
  · refine ⟨-(3 / 2), 0, fun x hx ↦ ?_⟩
    change x ∈ Icc 0 1 at hx
    rw [derivWithin_derivWithin_threeKnotSpline_eq ⟨hx.1, hx.2.trans (by norm_num)⟩,
      show threeKnotSplineDeriv2 x = -(3 / 2) * x by simp [threeKnotSplineDeriv2, hx.2]]
    ring
  · refine ⟨3 / 2, -3, fun x hx ↦ ?_⟩
    change x ∈ Icc 1 2 at hx
    rw [derivWithin_derivWithin_threeKnotSpline_eq ⟨(by norm_num : (0 : ℝ) ≤ 1).trans hx.1, hx.2⟩]
    by_cases hle : x ≤ 1
    · have hx1 : x = 1 := le_antisymm hle hx.1
      subst hx1
      norm_num [threeKnotSplineDeriv2]
    · rw [show threeKnotSplineDeriv2 x = -(3 / 2) * (2 - x) by simp [threeKnotSplineDeriv2, hle]]
      ring

/-- `threeKnotSpline` is genuinely non-affine on `[0, 2]`: it does not agree with its affine
boundary interpolant. -/
theorem not_eqOn_threeKnotSpline_affineBoundaryInterp :
    ¬ EqOn threeKnotSpline (affineBoundaryInterp 0 2 threeKnotSpline) (Icc 0 2) := by
  intro hEq
  have h1 := hEq (show (1 : ℝ) ∈ Icc (0 : ℝ) 2 by norm_num)
  rw [affineBoundaryInterp_def] at h1
  norm_num [threeKnotSpline] at h1

/-- Exact curvature energy of `threeKnotSpline` on `[0, 2]`:
`∫ x in 0..2, (derivWithin² threeKnotSpline x) ^ 2 = 3 / 2`. -/
theorem integral_deriv2_sq_threeKnotSpline :
    (∫ x in (0 : ℝ)..2,
      (derivWithin (derivWithin threeKnotSpline (Icc 0 2)) (Icc 0 2) x) ^ 2) = 3 / 2 := by
  have hcongr : EqOn
      (fun x ↦ (derivWithin (derivWithin threeKnotSpline (Icc 0 2)) (Icc 0 2) x) ^ 2)
      (fun x ↦ (threeKnotSplineDeriv2 x) ^ 2) (uIcc (0 : ℝ) 2) := fun x hx ↦ by
    rw [uIcc_of_le (by norm_num)] at hx
    dsimp only
    rw [derivWithin_derivWithin_threeKnotSpline_eq hx]
  have hint01 : IntervalIntegrable (fun x ↦ (threeKnotSplineDeriv2 x) ^ 2) volume 0 1 :=
    (continuous_threeKnotSplineDeriv2.pow 2).intervalIntegrable 0 1
  have hint12 : IntervalIntegrable (fun x ↦ (threeKnotSplineDeriv2 x) ^ 2) volume 1 2 :=
    (continuous_threeKnotSplineDeriv2.pow 2).intervalIntegrable 1 2
  rw [intervalIntegral.integral_congr hcongr,
    ← intervalIntegral.integral_add_adjacent_intervals hint01 hint12]
  have hL : (∫ x in (0 : ℝ)..1, (threeKnotSplineDeriv2 x) ^ 2) = 3 / 4 := by
    have hcL : EqOn (fun x ↦ (threeKnotSplineDeriv2 x) ^ 2)
        (fun x ↦ (9 / 4 : ℝ) * x ^ 2) (uIcc (0 : ℝ) 1) := fun x hx ↦ by
      rw [uIcc_of_le (by norm_num)] at hx
      dsimp only
      rw [show threeKnotSplineDeriv2 x = -(3 / 2) * x by simp [threeKnotSplineDeriv2, hx.2]]
      ring
    rw [intervalIntegral.integral_congr hcL, intervalIntegral.integral_const_mul, integral_pow]
    norm_num
  have hR : (∫ x in (1 : ℝ)..2, (threeKnotSplineDeriv2 x) ^ 2) = 3 / 4 := by
    have hcR : EqOn (fun x ↦ (threeKnotSplineDeriv2 x) ^ 2)
        (fun x ↦ (9 : ℝ) + ((-9 : ℝ) * x + (9 / 4 : ℝ) * x ^ 2)) (uIcc (1 : ℝ) 2) :=
      fun x hx ↦ by
        rw [uIcc_of_le (by norm_num)] at hx
        dsimp only
        by_cases hle : x ≤ 1
        · have hx1 : x = 1 := le_antisymm hle hx.1
          subst hx1
          norm_num [threeKnotSplineDeriv2]
        · rw [show threeKnotSplineDeriv2 x = -(3 / 2) * (2 - x) by
            simp [threeKnotSplineDeriv2, hle]]
          ring
    have hi1 : IntervalIntegrable (fun _ : ℝ ↦ (9 : ℝ)) volume 1 2 := intervalIntegrable_const
    have hi2 : IntervalIntegrable (fun x : ℝ ↦ (-9 : ℝ) * x) volume 1 2 :=
      (continuous_const.mul continuous_id).intervalIntegrable 1 2
    have hi3 : IntervalIntegrable (fun x : ℝ ↦ (9 / 4 : ℝ) * x ^ 2) volume 1 2 :=
      (continuous_const.mul (continuous_pow 2)).intervalIntegrable 1 2
    rw [intervalIntegral.integral_congr hcR,
      intervalIntegral.integral_add hi1 (hi2.add hi3),
      intervalIntegral.integral_add hi2 hi3,
      intervalIntegral.integral_const, smul_eq_mul,
      intervalIntegral.integral_const_mul, integral_id,
      intervalIntegral.integral_const_mul, integral_pow]
    norm_num
  rw [hL, hR]
  norm_num

/-- Smooth trigonometric competitor $F(x) = \frac{1}{2}\sin(\frac{\pi x}{2})$ interpolating the
same values $(0, 1/2, 0)$ at $(0, 1, 2)$. -/
def threeKnotSineInterp (x : ℝ) : ℝ :=
  Real.sin (π / 2 * x) / 2

/-- Definitional unfolding of `threeKnotSineInterp`. -/
theorem threeKnotSineInterp_def (x : ℝ) :
    threeKnotSineInterp x = Real.sin (π / 2 * x) / 2 := rfl

@[simp]
theorem threeKnotSineInterp_zero : threeKnotSineInterp 0 = 0 := by
  simp [threeKnotSineInterp]

@[simp]
theorem threeKnotSineInterp_one : threeKnotSineInterp 1 = 1 / 2 := by
  simp [threeKnotSineInterp]

@[simp]
theorem threeKnotSineInterp_two : threeKnotSineInterp 2 = 0 := by
  rw [threeKnotSineInterp, show π / 2 * 2 = π by ring, Real.sin_pi, zero_div]

/-- `threeKnotSineInterp` agrees with `threeKnotSpline` at all three knots `(0, 1, 2)`. -/
theorem threeKnotSineInterp_knots (i : Fin 3) :
    threeKnotSineInterp (threeKnotPartition i) = threeKnotSpline (threeKnotPartition i) := by
  fin_cases i <;> simp

private lemma hasDerivAt_threeKnotSineInterp (x : ℝ) :
    HasDerivAt threeKnotSineInterp (π / 4 * Real.cos (π / 2 * x)) x := by
  have h1 : HasDerivAt (fun t : ℝ ↦ π / 2 * t) (π / 2) x := by
    simpa using (hasDerivAt_id x).const_mul (π / 2)
  have h2 := ((Real.hasDerivAt_sin (π / 2 * x)).comp x h1).div_const 2
  exact h2.congr_deriv (by ring)

private lemma hasDerivAt_threeKnotSineInterp_deriv1 (x : ℝ) :
    HasDerivAt (fun t : ℝ ↦ π / 4 * Real.cos (π / 2 * t))
      (-(π ^ 2 / 8) * Real.sin (π / 2 * x)) x := by
  have h1 : HasDerivAt (fun t : ℝ ↦ π / 2 * t) (π / 2) x := by
    simpa using (hasDerivAt_id x).const_mul (π / 2)
  have h2 := ((Real.hasDerivAt_cos (π / 2 * x)).comp x h1).const_mul (π / 4)
  exact h2.congr_deriv (by ring)

private lemma derivWithin_derivWithin_threeKnotSineInterp_eq {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 2) :
    derivWithin (derivWithin threeKnotSineInterp (Icc 0 2)) (Icc 0 2) x =
      -(π ^ 2 / 8) * Real.sin (π / 2 * x) := by
  have h02 : (0 : ℝ) < 2 := by norm_num
  have hD1 : EqOn (derivWithin threeKnotSineInterp (Icc 0 2))
      (fun t : ℝ ↦ π / 4 * Real.cos (π / 2 * t)) (Icc 0 2) :=
    fun y hy ↦ (hasDerivAt_threeKnotSineInterp y).hasDerivWithinAt.derivWithin
      (uniqueDiffOn_Icc h02 y hy)
  rw [derivWithin_congr hD1 (hD1 hx)]
  exact (hasDerivAt_threeKnotSineInterp_deriv1 x).hasDerivWithinAt.derivWithin
    (uniqueDiffOn_Icc h02 x hx)

/-- `threeKnotSineInterp` satisfies `HasCurvatureSobolev 0 2`. -/
theorem hasCurvatureSobolev_threeKnotSineInterp :
    HasCurvatureSobolev 0 2 threeKnotSineInterp :=
  hasCurvatureSobolev_of_hasDerivWithinAt (by norm_num)
    (fun x _ ↦ (hasDerivAt_threeKnotSineInterp x).hasDerivWithinAt)
    (fun x _ ↦ (hasDerivAt_threeKnotSineInterp_deriv1 x).hasDerivWithinAt)
    (by fun_prop)

/-- Exact curvature energy of `threeKnotSineInterp` on `[0, 2]`:
`∫ x in 0..2, (derivWithin² threeKnotSineInterp x) ^ 2 = π ^ 4 / 64`. -/
theorem integral_deriv2_sq_threeKnotSineInterp :
    (∫ x in (0 : ℝ)..2,
      (derivWithin (derivWithin threeKnotSineInterp (Icc 0 2)) (Icc 0 2) x) ^ 2) =
      π ^ 4 / 64 := by
  have hcongr : EqOn
      (fun x ↦ (derivWithin (derivWithin threeKnotSineInterp (Icc 0 2)) (Icc 0 2) x) ^ 2)
      (fun x ↦ (π ^ 4 / 64) * (Real.sin (π / 2 * x)) ^ 2) (uIcc (0 : ℝ) 2) := fun x hx ↦ by
    rw [uIcc_of_le (by norm_num)] at hx
    dsimp only
    rw [derivWithin_derivWithin_threeKnotSineInterp_eq hx]
    ring
  have hpi_ne : π / 2 ≠ 0 := div_ne_zero Real.pi_ne_zero two_ne_zero
  rw [intervalIntegral.integral_congr hcongr, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_comp_mul_left (fun u ↦ (Real.sin u) ^ 2) hpi_ne,
    show π / 2 * 0 = 0 by ring, show π / 2 * 2 = π by ring,
    integral_sin_sq, Real.sin_zero, zero_mul, Real.sin_pi, zero_mul, smul_eq_mul]
  field_simp [Real.pi_ne_zero]
  ring

/-- **Explicit strict Holladay comparison** on `[0, 2]`:
`∫_0^2 (D² threeKnotSpline)² = 3 / 2 < π ^ 4 / 64 = ∫_0^2 (D² threeKnotSineInterp)²`. -/
theorem integral_deriv2_sq_threeKnotSpline_lt_sineInterp :
    (∫ x in (0 : ℝ)..2,
      (derivWithin (derivWithin threeKnotSpline (Icc 0 2)) (Icc 0 2) x) ^ 2) <
    (∫ x in (0 : ℝ)..2,
      (derivWithin (derivWithin threeKnotSineInterp (Icc 0 2)) (Icc 0 2) x) ^ 2) := by
  rw [integral_deriv2_sq_threeKnotSpline, integral_deriv2_sq_threeKnotSineInterp]
  have hpi : (3.14 : ℝ) < π := Real.pi_gt_d2
  have hpi2 : (3.14 : ℝ) ^ 2 < π ^ 2 := by nlinarith
  nlinarith

end Witness

end DirichletCurvature

