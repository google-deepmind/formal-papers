module

public import PaperLib.Analysis.HarmonicAnalysis.PeriodicHilbertPV.Basic
public import PaperLib.Analysis.HarmonicAnalysis.PeriodicHilbertPV.RealLinePower

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Cotangent
import Mathlib.MeasureTheory.Measure.Haar.Unique

/-!
# Periodic Power and Logarithmic Hilbert Transforms via Moment Recurrence

Parity-preserving `2π`-periodic extension from `(-π, π)` to `ℝ`, multiplication-by-`y` Cauchy
principal-value recurrence on `(-π, π)`, and explicit pointwise `2π`-periodic Hilbert
principal-value decompositions into singular leading terms plus $C^\infty((-π, π))$ remainders of
definite parity for `|y| ^ (ν - 1)` (`ν ∈ (0, 1)`), `|y| ^ (α - 1) * Real.sign y`
(`α ∈ (0, 3) \ {1}`), `Real.sign`, and `abs`.

## Main declarations

* `PaperLib.MeasureTheory.periodicSymmExt` (`periodicSymmExt_def`, `periodic_periodicSymmExt`,
  `periodicSymmExt_of_mem_Ioo`, `periodicSymmExt_pi`, `periodicSymmExt_neg_pi`,
  `integrableOn_periodicSymmExt_Ioo_iff`, `aestronglyMeasurable_periodicSymmExt_iff`,
  `aestronglyMeasurable_periodicSymmExt`, `periodicHilbertCorrection_periodicSymmExt`,
  `even_periodicSymmExt`, `even_periodicSymmExt_of_even`, `odd_periodicSymmExt`,
  `odd_periodicSymmExt_of_odd`, `ae_eq_periodicSymmExt_of_periodic`,
  `ae_eq_periodicSymmExt_of_eqOn`, `periodicHilbertPV_congr_ae`,
  `hasPeriodicHilbertPV_periodicSymmExt_iff_of_ae_eq`,
  `hasPeriodicHilbertPV_periodicSymmExt_iff`, `periodicHilbertPV_eq_periodicSymmExt_of_ae_eq`,
  `periodicHilbertPV_eq_periodicSymmExt`): parity-preserving `2π`-periodic extension.
* `PaperLib.MeasureTheory.integrableOn_mul_id_Ioo`,
  `PaperLib.MeasureTheory.hasCauchyPV_indicator_Ioo_mul_id`: multiplication-by-`y` Cauchy
  principal-value recurrence on `(-π, π)`.
* `PaperLib.MeasureTheory.periodicEvenPowerRem`,
  `PaperLib.MeasureTheory.hasPeriodicHilbertPV_periodicSymmExt_abs_rpow`,
  `PaperLib.MeasureTheory.periodicHilbertPV_periodicSymmExt_abs_rpow`,
  `PaperLib.MeasureTheory.exists_contDiffOn_Ioo_periodicHilbertPV_abs_rpow`: even singular power
  kernel.
* `PaperLib.MeasureTheory.periodicOddPowerRem`,
  `PaperLib.MeasureTheory.hasPeriodicHilbertPV_periodicSymmExt_abs_rpow_sign`,
  `PaperLib.MeasureTheory.periodicHilbertPV_periodicSymmExt_abs_rpow_sign`,
  `PaperLib.MeasureTheory.exists_contDiffOn_periodicHilbertPV_abs_rpow_sign`,
  `PaperLib.MeasureTheory.exists_contDiffOn_Ioo_ae_periodicHilbertPV_abs_rpow_sign`: odd power
  kernel for `α ∈ (0, 3) \ {1}` and `∀ᵐ` subinterval corollary.
* `PaperLib.MeasureTheory.periodicSignRem`,
  `PaperLib.MeasureTheory.hasPeriodicHilbertPV_periodicSymmExt_sign`,
  `PaperLib.MeasureTheory.periodicAbsRem`,
  `PaperLib.MeasureTheory.hasPeriodicHilbertPV_periodicSymmExt_abs`,
  `PaperLib.MeasureTheory.HasPeriodicHilbertPV.zero_of_even`,
  `PaperLib.MeasureTheory.hasPeriodicHilbertPV_periodicSymmExt_abs_zero`,
  `PaperLib.MeasureTheory.periodicHilbertPV_periodicSymmExt_abs_zero`,
  `PaperLib.MeasureTheory.periodicHilbertPV_periodicSymmExt_inv_sqrt`,
  `PaperLib.MeasureTheory.periodicHilbertPV_periodicSymmExt_inv_sqrt_sign`,
  `PaperLib.MeasureTheory.tendsto_periodicHilbertPV_periodicSymmExt_sign_nhdsNE_zero`,
  `PaperLib.MeasureTheory.exists_periodicHilbertPV_periodicSymmExt_sign_ne_zero`: `Real.sign`,
  `abs`, and concrete benchmarks.

## References

* Spencer Locke, Dmitry E. Pelinovsky, *Peaked Stokes waves as solutions of Babenko's equation*,
  arXiv:2410.20452 (2024) (source licensed under CC BY 4.0).
-/

public section

open Filter MeasureTheory Set Topology

namespace PaperLib.MeasureTheory

/-! ### 1. Parity-Preserving `2π`-Periodic Extension from `(-π, π)` -/

section PeriodicSymmExt

private lemma neg_pi_add_two_pi : -Real.pi + 2 * Real.pi = Real.pi := by ring

private lemma toIcoMod_neg_pi_mem_Ico (x : ℝ) :
    toIcoMod Real.two_pi_pos (-Real.pi) x ∈ Ico (-Real.pi) Real.pi := by
  have h := toIcoMod_mem_Ico Real.two_pi_pos (-Real.pi) x; rwa [neg_pi_add_two_pi] at h

private lemma toIcoMod_neg_pi_neg (x : ℝ) :
    toIcoMod Real.two_pi_pos (-Real.pi) (-x) =
      if toIcoMod Real.two_pi_pos (-Real.pi) x = -Real.pi then -Real.pi
      else -toIcoMod Real.two_pi_pos (-Real.pi) x := by
  set r := toIcoMod Real.two_pi_pos (-Real.pi) x
  set k := toIcoDiv Real.two_pi_pos (-Real.pi) x
  have hx : r + k • (2 * Real.pi) = x := toIcoMod_add_toIcoDiv_zsmul Real.two_pi_pos (-Real.pi) x
  have hr := toIcoMod_neg_pi_mem_Ico x
  by_cases h : r = -Real.pi
  · simp only [h, ↓reduceIte]; rw [(toIcoMod_eq_iff Real.two_pi_pos).mpr]
    refine ⟨left_mem_Ico.mpr (lt_add_of_pos_right _ Real.two_pi_pos), 1 - k, ?_⟩
    rw [← hx, h, zsmul_eq_mul, zsmul_eq_mul]; push_cast; ring
  · simp only [h, ↓reduceIte]; rw [(toIcoMod_eq_iff Real.two_pi_pos).mpr]
    have hr_gt : -Real.pi < r := lt_of_le_of_ne hr.1 (Ne.symm h)
    exact ⟨⟨by linarith [hr.2], by linarith [hr_gt]⟩, -k, by rw [← hx, neg_add, neg_smul]⟩

/-- Parity-preserving `2π`-periodic extension of `g : ℝ → ℝ` from `(-π, π)` to `ℝ`:
equals `g (toIcoMod Real.two_pi_pos (-Real.pi) x)` when the reduced representative lies in
`(-π, π)` and `0` on `π + 2πℤ`. -/
@[expose] noncomputable def periodicSymmExt (g : ℝ → ℝ) (x : ℝ) : ℝ :=
  let r := toIcoMod Real.two_pi_pos (-Real.pi) x; if r = -Real.pi then 0 else g r

/-- Definitional expansion of `PaperLib.MeasureTheory.periodicSymmExt`. -/
theorem periodicSymmExt_def (g : ℝ → ℝ) (x : ℝ) :
    periodicSymmExt g x =
      (let r := toIcoMod Real.two_pi_pos (-Real.pi) x; if r = -Real.pi then 0 else g r) := rfl

private lemma periodicSymmExt_eq_indicator_toIcoMod (g : ℝ → ℝ) (x : ℝ) :
    periodicSymmExt g x =
      (Ioo (-Real.pi) Real.pi).indicator g (toIcoMod Real.two_pi_pos (-Real.pi) x) := by
  rw [periodicSymmExt_def]; set r := toIcoMod Real.two_pi_pos (-Real.pi) x
  have hr := toIcoMod_neg_pi_mem_Ico x
  by_cases h : r = -Real.pi
  · simp [h]
  · simp [h, indicator_of_mem (show r ∈ Ioo (-Real.pi) Real.pi from
      ⟨lt_of_le_of_ne hr.1 (Ne.symm h), hr.2⟩)]

/-- `periodicSymmExt g` is `2π`-periodic on `ℝ`. -/
theorem periodic_periodicSymmExt (g : ℝ → ℝ) :
    Function.Periodic (periodicSymmExt g) (2 * Real.pi) := fun x ↦ by
  simp only [periodicSymmExt_def, toIcoMod_add_right]

/-- On `(-π, π)`, `periodicSymmExt g` agrees pointwise with `g`. -/
@[simp, grind =]
theorem periodicSymmExt_of_mem_Ioo {g : ℝ → ℝ} {x : ℝ} (hx : x ∈ Ioo (-Real.pi) Real.pi) :
    periodicSymmExt g x = g x := by
  have hx_ico : x ∈ Ico (-Real.pi) (-Real.pi + 2 * Real.pi) := by
    rw [neg_pi_add_two_pi]; exact ⟨hx.1.le, hx.2⟩
  simp [periodicSymmExt_def, (toIcoMod_eq_self Real.two_pi_pos).mpr hx_ico, hx.1.ne']

/-- At `-π`, `periodicSymmExt g (-π) = 0`. -/
@[simp, grind =]
theorem periodicSymmExt_neg_pi (g : ℝ → ℝ) : periodicSymmExt g (-Real.pi) = 0 := by
  simp [periodicSymmExt_def, toIcoMod_apply_left]

/-- At `π`, `periodicSymmExt g π = 0`. -/
@[simp, grind =]
theorem periodicSymmExt_pi (g : ℝ → ℝ) : periodicSymmExt g Real.pi = 0 := by
  rw [← neg_pi_add_two_pi, periodic_periodicSymmExt g (-Real.pi), periodicSymmExt_neg_pi]

/-- `periodicSymmExt g` is integrable on `(-π, π)` if and only if `g` is integrable on
`(-π, π)`. -/
theorem integrableOn_periodicSymmExt_Ioo_iff {g : ℝ → ℝ} :
    IntegrableOn (periodicSymmExt g) (Ioo (-Real.pi) Real.pi) ↔
      IntegrableOn g (Ioo (-Real.pi) Real.pi) :=
  integrableOn_congr_fun (fun _ hx ↦ periodicSymmExt_of_mem_Ioo hx) measurableSet_Ioo

/-- `periodicSymmExt g` is almost-everywhere strongly measurable on `ℝ` if and only if `g` is
almost-everywhere strongly measurable on `(-π, π)`. -/
theorem aestronglyMeasurable_periodicSymmExt_iff {g : ℝ → ℝ} :
    AEStronglyMeasurable (periodicSymmExt g) volume ↔
      AEStronglyMeasurable g (volume.restrict (Ioo (-Real.pi) Real.pi)) := by
  refine ⟨fun h ↦ h.restrict.congr (ae_restrict_of_forall_mem measurableSet_Ioo
    fun _ hx ↦ periodicSymmExt_of_mem_Ioo hx), fun hg ↦ ?_⟩
  set g₀ : ℝ → ℝ := (Ioo (-Real.pi) Real.pi).indicator g
  have hg₀ : AEStronglyMeasurable g₀ volume :=
    (aestronglyMeasurable_indicator_iff measurableSet_Ioo).mpr hg
  let s : ℤ → Set ℝ := fun k ↦
    Ico (-Real.pi + k • (2 * Real.pi)) (-Real.pi + 2 * Real.pi + k • (2 * Real.pi))
  have hcov : (⋃ k : ℤ, s k) = univ := by
    ext x; simp only [mem_iUnion, mem_univ, iff_true]
    refine ⟨toIcoDiv Real.two_pi_pos (-Real.pi) x, ?_⟩
    have hm := toIcoMod_mem_Ico Real.two_pi_pos (-Real.pi) x
    have hx := toIcoMod_add_toIcoDiv_zsmul Real.two_pi_pos (-Real.pi) x
    exact ⟨by linarith [hm.1], by linarith [hm.2]⟩
  rw [← Measure.restrict_univ (μ := volume), ← hcov, aestronglyMeasurable_iUnion_iff]
  intro k
  refine (hg₀.comp_measurePreserving
    (measurePreserving_sub_right volume (k • (2 * Real.pi)))).restrict.congr
      (ae_restrict_of_forall_mem measurableSet_Ico fun x hx ↦ ?_)
  have hmod : toIcoMod Real.two_pi_pos (-Real.pi) x = x - k • (2 * Real.pi) :=
    (toIcoMod_eq_iff Real.two_pi_pos).mpr
      ⟨⟨by linarith [hx.1], by linarith [hx.2]⟩, k, (sub_add_cancel x _).symm⟩
  rw [periodicSymmExt_eq_indicator_toIcoMod, hmod]; rfl

/-- If `g` is almost-everywhere strongly measurable on `(-π, π)`, then `periodicSymmExt g` is
almost-everywhere strongly measurable on `ℝ`. -/
theorem aestronglyMeasurable_periodicSymmExt {g : ℝ → ℝ}
    (hg : AEStronglyMeasurable g (volume.restrict (Ioo (-Real.pi) Real.pi))) :
    AEStronglyMeasurable (periodicSymmExt g) volume :=
  aestronglyMeasurable_periodicSymmExt_iff.mpr hg

/-- Replacing `g` by `periodicSymmExt g` leaves `periodicHilbertCorrection` unchanged. -/
@[simp, grind =]
theorem periodicHilbertCorrection_periodicSymmExt (g : ℝ → ℝ) (u : ℝ) :
    periodicHilbertCorrection (periodicSymmExt g) u = periodicHilbertCorrection g u := by
  rw [periodicHilbertCorrection_def, periodicHilbertCorrection_def]; congr 1
  exact setIntegral_congr_fun measurableSet_Ioo fun _ hy ↦ by rw [periodicSymmExt_of_mem_Ioo hy]

private lemma periodicSymmExt_neg_eq_mul {g : ℝ → ℝ} {ε : ℝ}
    (hε : ε * 0 = 0) (hg : ∀ u ∈ Ioo (-Real.pi) Real.pi, g (-u) = ε * g u) (x : ℝ) :
    periodicSymmExt g (-x) = ε * periodicSymmExt g x := by
  rw [periodicSymmExt_def, periodicSymmExt_def, toIcoMod_neg_pi_neg]
  set r := toIcoMod Real.two_pi_pos (-Real.pi) x
  have hr := toIcoMod_neg_pi_mem_Ico x
  by_cases h : r = -Real.pi
  · simp [h, hε]
  · have hr_mem : r ∈ Ioo (-Real.pi) Real.pi := ⟨lt_of_le_of_ne hr.1 (Ne.symm h), hr.2⟩
    simp [h, show -r ≠ -Real.pi by linarith [hr.2], hg r hr_mem]

/-- If `g` is even on `(-π, π)`, then `periodicSymmExt g` is even on all of `ℝ`. -/
theorem even_periodicSymmExt {g : ℝ → ℝ} (hg : ∀ u ∈ Ioo (-Real.pi) Real.pi, g (-u) = g u) :
    Function.Even (periodicSymmExt g) := fun x ↦ by
  simpa using periodicSymmExt_neg_eq_mul (mul_zero 1) (fun u hu ↦ by simp [hg u hu]) x

/-- If `g : ℝ → ℝ` is even, then `periodicSymmExt g` is even on `ℝ`. -/
theorem even_periodicSymmExt_of_even {g : ℝ → ℝ} (hg : Function.Even g) :
    Function.Even (periodicSymmExt g) := even_periodicSymmExt fun u _ ↦ hg u

/-- If `g` is odd on `(-π, π)`, then `periodicSymmExt g` is odd on all of `ℝ`. -/
theorem odd_periodicSymmExt {g : ℝ → ℝ} (hg : ∀ u ∈ Ioo (-Real.pi) Real.pi, g (-u) = -g u) :
    Function.Odd (periodicSymmExt g) := fun x ↦ by
  simpa using periodicSymmExt_neg_eq_mul (mul_zero (-1)) (fun u hu ↦ by simp [hg u hu]) x

/-- If `g : ℝ → ℝ` is odd, then `periodicSymmExt g` is odd on `ℝ`. -/
theorem odd_periodicSymmExt_of_odd {g : ℝ → ℝ} (hg : Function.Odd g) :
    Function.Odd (periodicSymmExt g) := odd_periodicSymmExt fun u _ ↦ hg u

/-- Any `2π`-periodic function `f` agreeing almost everywhere with `g` on `(-π, π)` agrees
almost everywhere on `ℝ` with `periodicSymmExt g`. -/
theorem ae_eq_periodicSymmExt_of_periodic {f g : ℝ → ℝ} (hf : Function.Periodic f (2 * Real.pi))
    (hfg : f =ᵐ[volume.restrict (Ioo (-Real.pi) Real.pi)] g) :
    f =ᵐ[volume] periodicSymmExt g := by
  have hae := (ae_restrict_iff' measurableSet_Ioo).mp hfg
  have hdiff_null : volume {y : ℝ | y ∈ Ioo (-Real.pi) Real.pi ∧ f y ≠ g y} = 0 :=
    measure_mono_null (t := {y : ℝ | ¬(y ∈ Ioo (-Real.pi) Real.pi → f y = g y)})
      (fun _ hy h ↦ hy.2 (h hy.1)) (ae_iff.mp hae)
  set N₀ : Set ℝ := {-Real.pi} ∪ {y : ℝ | y ∈ Ioo (-Real.pi) Real.pi ∧ f y ≠ g y}
  have hN₀ : volume N₀ = 0 := measure_union_null (measure_singleton _) hdiff_null
  have hN_all : volume (⋃ k : ℤ, (fun x : ℝ ↦ x + -(k • (2 * Real.pi))) ⁻¹' N₀) = 0 :=
    measure_iUnion_null fun k ↦ by rw [measure_preimage_add_right, hN₀]
  filter_upwards [compl_mem_ae_iff.mpr hN_all] with x hx
  set k := toIcoDiv Real.two_pi_pos (-Real.pi) x
  set r := toIcoMod Real.two_pi_pos (-Real.pi) x
  have hx_not : r ∉ N₀ := fun hrN ↦ hx <| mem_iUnion.mpr ⟨k, by
    change x + -(k • (2 * Real.pi)) ∈ N₀
    rwa [← sub_eq_add_neg, self_sub_toIcoDiv_zsmul]⟩
  have hr_ne : r ≠ -Real.pi := fun h ↦ hx_not (Or.inl h)
  have hr_ico := toIcoMod_neg_pi_mem_Ico x
  have hr_ioo : r ∈ Ioo (-Real.pi) Real.pi := ⟨lt_of_le_of_ne hr_ico.1 (Ne.symm hr_ne), hr_ico.2⟩
  have hfr : f r = g r := by by_contra hne; exact hx_not (Or.inr ⟨hr_ioo, hne⟩)
  have hfx : f x = f r := by
    rw [(toIcoMod_add_toIcoDiv_zsmul Real.two_pi_pos (-Real.pi) x).symm, zsmul_eq_mul]
    exact hf.int_mul k r
  rw [hfx, hfr, periodicSymmExt_def]; simp [r, hr_ne]

/-- Any `2π`-periodic function `f` agreeing pointwise with `g` on `(-π, π)` agrees almost
everywhere on `ℝ` with `periodicSymmExt g`. -/
theorem ae_eq_periodicSymmExt_of_eqOn {f g : ℝ → ℝ} (hf : Function.Periodic f (2 * Real.pi))
    (hfg : EqOn f g (Ioo (-Real.pi) Real.pi)) : f =ᵐ[volume] periodicSymmExt g :=
  ae_eq_periodicSymmExt_of_periodic hf (ae_restrict_of_forall_mem measurableSet_Ioo hfg)

/-- Congruence of `periodicHilbertPV` under almost-everywhere equality on `ℝ`. -/
theorem periodicHilbertPV_congr_ae {f g : ℝ → ℝ} (hfg : f =ᵐ[volume] g) (u : ℝ) :
    periodicHilbertPV f u = periodicHilbertPV g u := by
  have hshift := (measurePreserving_add_left volume u).quasiMeasurePreserving.ae_eq_comp hfg
  have htrunc : periodicHilbertPVTrunc f u = periodicHilbertPVTrunc g u := funext fun η ↦ by
    rw [periodicHilbertPVTrunc_def, periodicHilbertPVTrunc_def]; congr 1
    exact integral_congr_ae (ae_restrict_of_ae (hshift.mono fun t (ht : f (u + t) = g (u + t)) ↦ by
      dsimp only; rw [ht]))
  rw [periodicHilbertPV_def, periodicHilbertPV_def, htrunc]

/-- Equivalence of `HasPeriodicHilbertPV` between `periodicSymmExt g` and any `2π`-periodic `f`
agreeing almost everywhere with `g` on `(-π, π)`. -/
theorem hasPeriodicHilbertPV_periodicSymmExt_iff_of_ae_eq {f g : ℝ → ℝ}
    (hf : Function.Periodic f (2 * Real.pi))
    (hfg : f =ᵐ[volume.restrict (Ioo (-Real.pi) Real.pi)] g) (u L : ℝ) :
    HasPeriodicHilbertPV (periodicSymmExt g) u L ↔ HasPeriodicHilbertPV f u L := by
  have hae := ae_eq_periodicSymmExt_of_periodic hf hfg
  exact ⟨fun h ↦ h.congr_ae hae.symm, fun h ↦ h.congr_ae hae⟩

/-- Equivalence of `HasPeriodicHilbertPV` between `periodicSymmExt g` and any `2π`-periodic `f`
agreeing pointwise with `g` on `(-π, π)`. -/
theorem hasPeriodicHilbertPV_periodicSymmExt_iff {f g : ℝ → ℝ}
    (hf : Function.Periodic f (2 * Real.pi)) (hfg : EqOn f g (Ioo (-Real.pi) Real.pi)) (u L : ℝ) :
    HasPeriodicHilbertPV (periodicSymmExt g) u L ↔ HasPeriodicHilbertPV f u L :=
  hasPeriodicHilbertPV_periodicSymmExt_iff_of_ae_eq hf
    (ae_restrict_of_forall_mem measurableSet_Ioo hfg) u L

/-- Equality of `periodicHilbertPV` between any `2π`-periodic `f` agreeing almost everywhere with
`g` on `(-π, π)` and `periodicSymmExt g`. -/
theorem periodicHilbertPV_eq_periodicSymmExt_of_ae_eq {f g : ℝ → ℝ}
    (hf : Function.Periodic f (2 * Real.pi))
    (hfg : f =ᵐ[volume.restrict (Ioo (-Real.pi) Real.pi)] g) (u : ℝ) :
    periodicHilbertPV f u = periodicHilbertPV (periodicSymmExt g) u :=
  periodicHilbertPV_congr_ae (ae_eq_periodicSymmExt_of_periodic hf hfg) u

/-- Equality of `periodicHilbertPV` between any `2π`-periodic `f` agreeing pointwise with `g` on
`(-π, π)` and `periodicSymmExt g`. -/
theorem periodicHilbertPV_eq_periodicSymmExt {f g : ℝ → ℝ} (hf : Function.Periodic f (2 * Real.pi))
    (hfg : EqOn f g (Ioo (-Real.pi) Real.pi)) (u : ℝ) :
    periodicHilbertPV f u = periodicHilbertPV (periodicSymmExt g) u :=
  periodicHilbertPV_congr_ae (ae_eq_periodicSymmExt_of_eqOn hf hfg) u

private lemma hasPeriodicHilbertPV_periodicSymmExt_of_hasCauchyPV {g : ℝ → ℝ}
    (hg : IntegrableOn g (Ioo (-Real.pi) Real.pi)) {u L M : ℝ} (hu : u ∈ Ioo (-Real.pi) Real.pi)
    (hpv : HasCauchyPV ((Ioo (-Real.pi) Real.pi).indicator fun y ↦ g y / (y - u)) u M)
    (hL : M = Real.pi * (L - periodicHilbertCorrection g u)) :
    HasPeriodicHilbertPV (periodicSymmExt g) u L := by
  rw [hasPeriodicHilbertPV_iff_hasCauchyPV (periodic_periodicSymmExt g)
      (integrableOn_periodicSymmExt_Ioo_iff.mpr hg) hu,
    periodicHilbertCorrection_periodicSymmExt, ← hL]
  exact hpv.congr_ae (Eventually.of_forall fun y ↦ by
    by_cases hy : y ∈ Ioo (-Real.pi) Real.pi <;> simp [hy])

end PeriodicSymmExt

/-! ### 2. Multiplication-by-`y` Principal-Value Recurrence on `(-π, π)` -/

section MulIdRecurrence

private lemma measurableSet_gt_abs_sub (u η : ℝ) : MeasurableSet {y : ℝ | η < |u - y|} :=
  (isOpen_lt continuous_const (continuous_abs.comp (continuous_const.sub continuous_id)))
    |>.measurableSet

/-- If `g` is integrable on `(-π, π)`, then `y ↦ y * g y` is integrable on `(-π, π)`. -/
theorem integrableOn_mul_id_Ioo {g : ℝ → ℝ} (hg : IntegrableOn g (Ioo (-Real.pi) Real.pi)) :
    IntegrableOn (fun y ↦ y * g y) (Ioo (-Real.pi) Real.pi) := by
  refine (hg.norm.const_mul Real.pi).mono'
    (measurable_id.aestronglyMeasurable.mul hg.aestronglyMeasurable) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with y hy
  rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_right (abs_lt.mpr hy).le (abs_nonneg _)

/-- Multiplication-by-`y` symmetric Cauchy principal-value recurrence on `(-π, π)`: if `g` is
integrable on `(-π, π)` and `(Ioo (-π) π).indicator (fun y ↦ g y / (y - u))` has Cauchy principal
value `L` at `u`, then `(Ioo (-π) π).indicator (fun y ↦ (y * g y) / (y - u))` has Cauchy
principal value `(∫ y in Ioo (-π) π, g y) + u * L` at `u`. -/
theorem hasCauchyPV_indicator_Ioo_mul_id {g : ℝ → ℝ}
    (hg : IntegrableOn g (Ioo (-Real.pi) Real.pi)) {u L : ℝ}
    (hpv : HasCauchyPV ((Ioo (-Real.pi) Real.pi).indicator fun y ↦ g y / (y - u)) u L) :
    HasCauchyPV ((Ioo (-Real.pi) Real.pi).indicator fun y ↦ (y * g y) / (y - u)) u
      ((∫ y in Ioo (-Real.pi) Real.pi, g y) + u * L) := by
  set g_ind : ℝ → ℝ := (Ioo (-Real.pi) Real.pi).indicator g
  set k_ind : ℝ → ℝ := (Ioo (-Real.pi) Real.pi).indicator fun y ↦ g y / (y - u)
  have hg_ind : Integrable g_ind volume := (integrable_indicator_iff measurableSet_Ioo).mpr hg
  have hpv1 : HasCauchyPV g_ind u (∫ y in Ioo (-Real.pi) Real.pi, g y) := by
    have h := HasCauchyPV.of_integrable hg_ind u; rwa [integral_indicator measurableSet_Ioo] at h
  have hk_int : ∀ᶠ η in 𝓝[>] (0 : ℝ),
      IntegrableOn (fun y ↦ u • k_ind y) {y : ℝ | η < |u - y|} := by
    filter_upwards [self_mem_nhdsWithin] with η (hη : 0 < η)
    have hk_eq : (fun y : ℝ ↦ u • k_ind y) = fun y ↦ u * (g_ind y / (y - u)) := funext fun y ↦ by
      by_cases hy : y ∈ Ioo (-Real.pi) Real.pi <;> simp [g_ind, k_ind, hy]
    rw [hk_eq]
    refine (hg_ind.norm.const_mul (|u| * η⁻¹)).integrableOn.mono'
      (((hg_ind.aestronglyMeasurable.aemeasurable.div
        (measurable_id.sub measurable_const).aemeasurable).aestronglyMeasurable.const_mul
          u).restrict) ?_
    filter_upwards [ae_restrict_mem (measurableSet_gt_abs_sub u η)] with y hy
    have hlow : η ≤ |y - u| := (by simpa [abs_sub_comm] using hy : η < |y - u|).le
    rw [Real.norm_eq_abs, abs_mul, abs_div, Real.norm_eq_abs, div_eq_mul_inv,
      show |u| * η⁻¹ * |g_ind y| = |u| * (|g_ind y| * η⁻¹) by ring]
    exact mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left (inv_anti₀ hη hlow) (abs_nonneg _)) (abs_nonneg u)
  have hsum := hpv1.add (hpv.smul u) (Eventually.of_forall fun _ ↦ hg_ind.integrableOn) hk_int
  rw [smul_eq_mul] at hsum
  refine hsum.congr_of_eventuallyEq fun y hy ↦ ?_
  by_cases hy_mem : y ∈ Ioo (-Real.pi) Real.pi
  · simp only [g_ind, k_ind, indicator_of_mem hy_mem, smul_eq_mul]
    field_simp [sub_ne_zero.mpr hy]; ring
  · simp [g_ind, k_ind, indicator_of_notMem hy_mem]

end MulIdRecurrence

/-! ### 3. Periodic Hilbert Transform of `|u| ^ (ν - 1)` on `(-π, π)` -/

section PeriodicEvenPower

private lemma measurable_realSign : Measurable Real.sign :=
  Measurable.ite (measurableSet_lt measurable_id measurable_const) measurable_const
    (Measurable.ite (measurableSet_lt measurable_const measurable_id)
      measurable_const measurable_const)

private lemma abs_realSign_le_one (y : ℝ) : |Real.sign y| ≤ 1 := by
  rcases Real.sign_apply_eq y with h | h | h <;> rw [h] <;> norm_num

private lemma integrableOn_abs_rpow_Ioo {p : ℝ} (hp : -1 < p) :
    IntegrableOn (fun y : ℝ ↦ |y| ^ p) (Ioo (-Real.pi) Real.pi) := by
  have hpos : Integrable ((Ioo 0 Real.pi).indicator fun y : ℝ ↦ y ^ p) volume :=
    (integrable_indicator_iff measurableSet_Ioo).2
      ((intervalIntegral.integrableOn_Ioo_rpow_iff (s := p) Real.pi_pos).2 hp)
  refine Integrable.congr ((hpos.add hpos.comp_neg).integrableOn (s := Ioo (-Real.pi) Real.pi)) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo,
    ae_mono Measure.restrict_le_self (compl_mem_ae_iff.2 (measure_singleton (0 : ℝ)))]
    with y hy hne
  rcases lt_or_gt_of_ne (show y ≠ 0 from hne) with hlt | hgt
  · rw [Pi.add_apply, indicator_of_notMem (fun h ↦ by linarith [h.1]),
      indicator_of_mem (show -y ∈ Ioo 0 Real.pi from ⟨by linarith, by linarith [hy.1]⟩),
      zero_add, abs_of_neg hlt]
  · rw [Pi.add_apply, indicator_of_mem (show y ∈ Ioo 0 Real.pi from ⟨hgt, hy.2⟩),
      indicator_of_notMem (fun h ↦ by linarith [h.1]), add_zero, abs_of_pos hgt]

private lemma integrableOn_abs_rpow_sign_Ioo {p : ℝ} (hp : -1 < p) :
    IntegrableOn (fun y : ℝ ↦ |y| ^ p * Real.sign y) (Ioo (-Real.pi) Real.pi) := by
  refine (integrableOn_abs_rpow_Ioo hp).mono'
    (((continuous_abs.measurable.pow_const p).mul measurable_realSign).aestronglyMeasurable) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with y _
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (Real.rpow_nonneg (abs_nonneg y) _)]
  exact mul_le_of_le_one_right (Real.rpow_nonneg (abs_nonneg y) _) (abs_realSign_le_one y)

/-- Explicit smooth odd remainder in the `2π`-periodic Hilbert transform of `|y| ^ (ν - 1)` on
`(-π, π)`:
`periodicHilbertCorrection (fun y ↦ |y| ^ (ν - 1)) u - (1 / π) * powerTailIntegralEven ν u`. -/
@[expose] noncomputable def periodicEvenPowerRem (ν u : ℝ) : ℝ :=
  periodicHilbertCorrection (fun y ↦ |y| ^ (ν - 1)) u - (1 / Real.pi) * powerTailIntegralEven ν u

/-- Definitional expansion of `PaperLib.MeasureTheory.periodicEvenPowerRem`. -/
theorem periodicEvenPowerRem_def (ν u : ℝ) :
    periodicEvenPowerRem ν u =
      periodicHilbertCorrection (fun y ↦ |y| ^ (ν - 1)) u -
        (1 / Real.pi) * powerTailIntegralEven ν u := rfl

/-- `periodicEvenPowerRem ν` is odd in `u`. -/
@[simp, grind =]
theorem periodicEvenPowerRem_neg (ν u : ℝ) :
    periodicEvenPowerRem ν (-u) = -periodicEvenPowerRem ν u := by
  rw [periodicEvenPowerRem_def, periodicEvenPowerRem_def,
    periodicHilbertCorrection_neg_of_even (fun y ↦ by simp [abs_neg]) u,
    powerTailIntegralEven_neg]; ring

/-- `periodicEvenPowerRem ν` is an odd function on `ℝ`. -/
theorem odd_periodicEvenPowerRem (ν : ℝ) : Function.Odd (periodicEvenPowerRem ν) :=
  periodicEvenPowerRem_neg ν

/-- For `0 < ν < 1`, `periodicEvenPowerRem ν` is $C^\infty$-smooth on `(-π, π)`. -/
theorem contDiffOn_periodicEvenPowerRem {ν : ℝ} (hν₀ : 0 < ν) (hν₁ : ν < 1) :
    ContDiffOn ℝ (⊤ : ℕ∞) (periodicEvenPowerRem ν) (Ioo (-Real.pi) Real.pi) :=
  (contDiffOn_periodicHilbertCorrection (integrableOn_abs_rpow_Ioo (by linarith))).sub
    (contDiffOn_const.mul (contDiffOn_powerTailIntegralEven hν₁))

/-- For `0 < ν < 1` and every `u ∈ (-π, π)` (including `u = 0`), the `2π`-periodic extension of
`y ↦ |y| ^ (ν - 1)` has periodic Hilbert principal value
`-cot(π * ν / 2) * |u| ^ (ν - 1) * sign(u) + periodicEvenPowerRem ν u` at `u`. -/
theorem hasPeriodicHilbertPV_periodicSymmExt_abs_rpow {ν u : ℝ} (hν₀ : 0 < ν) (hν₁ : ν < 1)
    (hu : u ∈ Ioo (-Real.pi) Real.pi) :
    HasPeriodicHilbertPV (periodicSymmExt fun y ↦ |y| ^ (ν - 1)) u
      (-Real.cot (Real.pi * ν / 2) * |u| ^ (ν - 1) * Real.sign u + periodicEvenPowerRem ν u) :=
  hasPeriodicHilbertPV_periodicSymmExt_of_hasCauchyPV
    (integrableOn_abs_rpow_Ioo (by linarith)) hu (hasCauchyPV_abs_rpow_div_sub_Ioo hν₀ hν₁ hu)
    (by rw [periodicEvenPowerRem_def]; field_simp [Real.pi_ne_zero]; ring)

/-- Pointwise `periodicHilbertPV` evaluation for `periodicSymmExt (fun y ↦ |y| ^ (ν - 1))` on
`(-π, π)`. -/
theorem periodicHilbertPV_periodicSymmExt_abs_rpow {ν u : ℝ} (hν₀ : 0 < ν) (hν₁ : ν < 1)
    (hu : u ∈ Ioo (-Real.pi) Real.pi) :
    periodicHilbertPV (periodicSymmExt fun y ↦ |y| ^ (ν - 1)) u =
      -Real.cot (Real.pi * ν / 2) * |u| ^ (ν - 1) * Real.sign u + periodicEvenPowerRem ν u :=
  (hasPeriodicHilbertPV_periodicSymmExt_abs_rpow hν₀ hν₁ hu).periodicHilbertPV_eq

/-- Smooth odd-remainder decomposition on `Ioo (-u₀) u₀` (`u₀ ∈ (0, π)`) for the periodic Hilbert
transform of `periodicSymmExt (fun y ↦ |y| ^ (ν - 1))` (`ν ∈ (0, 1)`). -/
theorem exists_contDiffOn_Ioo_periodicHilbertPV_abs_rpow {ν u₀ : ℝ}
    (hν : ν ∈ Ioo (0 : ℝ) 1) (hu₀ : u₀ ∈ Ioo (0 : ℝ) Real.pi) :
    ∃ G : ℝ → ℝ, ContDiffOn ℝ (⊤ : ℕ∞) G (Ioo (-u₀) u₀) ∧ Function.Odd G ∧
      ∀ u ∈ Ioo (-u₀) u₀,
        HasPeriodicHilbertPV (periodicSymmExt fun y ↦ |y| ^ (ν - 1)) u
          (-Real.cot (Real.pi * ν / 2) * |u| ^ (ν - 1) * Real.sign u + G u) := by
  have hsub : Ioo (-u₀) u₀ ⊆ Ioo (-Real.pi) Real.pi :=
    Ioo_subset_Ioo (by linarith [hu₀.2]) hu₀.2.le
  exact ⟨periodicEvenPowerRem ν, (contDiffOn_periodicEvenPowerRem hν.1 hν.2).mono hsub,
    odd_periodicEvenPowerRem ν,
    fun _ hu ↦ hasPeriodicHilbertPV_periodicSymmExt_abs_rpow hν.1 hν.2 (hsub hu)⟩

end PeriodicEvenPower

/-! ### 4. Periodic Hilbert Transform of `|u| ^ (α - 1) * sgn(u)` for `α ∈ (0, 3) \ {1}` -/

section PeriodicOddPower

private lemma mul_abs_rpow_eq_abs_rpow_sign (p y : ℝ) :
    y * |y| ^ p = |y| ^ (p + 1) * Real.sign y := by
  rcases lt_trichotomy y 0 with hy | rfl | hy
  · rw [Real.rpow_add (abs_pos.mpr hy.ne), Real.rpow_one, Real.sign_of_neg hy, abs_of_neg hy]; ring
  · rw [abs_zero, zero_mul, Real.sign_zero, mul_zero]
  · rw [Real.rpow_add (abs_pos.mpr hy.ne'), Real.rpow_one, Real.sign_of_pos hy, abs_of_pos hy]; ring

private lemma mul_abs_rpow_sign_eq_abs_rpow {p : ℝ} (hp : 0 < p + 1) (y : ℝ) :
    y * (|y| ^ p * Real.sign y) = |y| ^ (p + 1) := by
  rcases lt_trichotomy y 0 with hy | rfl | hy
  · rw [Real.rpow_add (abs_pos.mpr hy.ne), Real.rpow_one, Real.sign_of_neg hy]
    nth_rw 1 [show y = -|y| by rw [abs_of_neg hy, neg_neg]]; ring
  · rw [zero_mul, abs_zero, Real.zero_rpow hp.ne']
  · rw [Real.rpow_add (abs_pos.mpr hy.ne'), Real.rpow_one, Real.sign_of_pos hy]
    nth_rw 1 [show y = |y| by rw [abs_of_pos hy]]; ring

private lemma neg_cot_sub_half_pi (α : ℝ) :
    -Real.cot (Real.pi * (α - 1) / 2) = Real.tan (Real.pi * α / 2) := by
  rw [show Real.pi * (α - 1) / 2 = Real.pi * α / 2 - Real.pi / 2 by ring,
    Real.cot_eq_cos_div_sin, Real.tan_eq_sin_div_cos, Real.cos_sub, Real.sin_sub,
    Real.cos_pi_div_two, Real.sin_pi_div_two]
  simp [div_neg]

private lemma tan_sub_pi_mul_div_two (α : ℝ) :
    Real.tan (Real.pi * (α - 2) / 2) = Real.tan (Real.pi * α / 2) := by
  rw [show Real.pi * (α - 2) / 2 = Real.pi * α / 2 - Real.pi by ring,
    Real.tan_eq_sin_div_cos, Real.tan_eq_sin_div_cos, Real.sin_sub_pi, Real.cos_sub_pi,
    neg_div_neg_eq]

private lemma integral_symm_eq_zero_of_odd {S : Set ℝ} (hS : MeasurableSet S)
    (hS_symm : ∀ y : ℝ, -y ∈ S ↔ y ∈ S) {g : ℝ → ℝ} (hg : ∀ y, g (-y) = -g y) :
    ∫ y in S, g y = 0 := by
  have h1 : ∫ y in S, g (-y) = ∫ y in S, g y := by
    rw [← integral_indicator hS, ← integral_indicator hS, ← integral_neg_eq_self (S.indicator g)]
    congr 1; funext y
    by_cases hy : y ∈ S
    · rw [indicator_of_mem ((hS_symm y).mpr hy), indicator_of_mem hy]
    · rw [indicator_of_notMem (mt (hS_symm y).mp hy), indicator_of_notMem hy]
  have h2 : ∫ y in S, g (-y) = -(∫ y in S, g y) := by simp_rw [hg, integral_neg]
  linarith

/-- Explicit smooth even remainder in the `2π`-periodic Hilbert transform of
`y ↦ |y| ^ (α - 1) * Real.sign y` on `(-π, π)` across the four regimes `α < 1`, `1 ≤ α < 2`,
`α = 2`, and `α > 2`. -/
@[expose] noncomputable def periodicOddPowerRem (α u : ℝ) : ℝ :=
  periodicHilbertCorrection (fun y ↦ |y| ^ (α - 1) * Real.sign y) u +
    if α < 1 then -(1 / Real.pi) * powerTailIntegralOdd α u
    else if α < 2 then (1 / Real.pi) * ((∫ y in Ioo (-Real.pi) Real.pi, |y| ^ (α - 2)) -
      u * powerTailIntegralEven (α - 1) u)
    else if α = 2 then 2 + (1 / Real.pi) * u * (Real.log (Real.pi - u) - Real.log (Real.pi + u))
    else (1 / Real.pi) * ((∫ y in Ioo (-Real.pi) Real.pi, |y| ^ (α - 2)) -
      u ^ 2 * powerTailIntegralOdd (α - 2) u)

/-- Definitional expansion of `PaperLib.MeasureTheory.periodicOddPowerRem`. -/
theorem periodicOddPowerRem_def (α u : ℝ) :
    periodicOddPowerRem α u =
      periodicHilbertCorrection (fun y ↦ |y| ^ (α - 1) * Real.sign y) u +
        if α < 1 then -(1 / Real.pi) * powerTailIntegralOdd α u
        else if α < 2 then (1 / Real.pi) * ((∫ y in Ioo (-Real.pi) Real.pi, |y| ^ (α - 2)) -
          u * powerTailIntegralEven (α - 1) u)
        else if α = 2 then
          2 + (1 / Real.pi) * u * (Real.log (Real.pi - u) - Real.log (Real.pi + u))
        else (1 / Real.pi) * ((∫ y in Ioo (-Real.pi) Real.pi, |y| ^ (α - 2)) -
          u ^ 2 * powerTailIntegralOdd (α - 2) u) := rfl

/-- `periodicOddPowerRem α` is even in `u`. -/
@[simp, grind =]
theorem periodicOddPowerRem_neg (α u : ℝ) :
    periodicOddPowerRem α (-u) = periodicOddPowerRem α u := by
  have hodd : Function.Odd (fun y : ℝ ↦ |y| ^ (α - 1) * Real.sign y) := fun y ↦ by
    dsimp only; rw [abs_neg, Real.sign_neg, mul_neg]
  rw [periodicOddPowerRem_def, periodicOddPowerRem_def,
    periodicHilbertCorrection_neg_of_odd hodd u]
  congr 1; split_ifs
  · rw [powerTailIntegralOdd_neg]
  · rw [powerTailIntegralEven_neg]; ring
  · rw [sub_neg_eq_add, show Real.pi + -u = Real.pi - u by ring]; ring
  · rw [neg_sq, powerTailIntegralOdd_neg]

/-- `periodicOddPowerRem α` is an even function on `ℝ`. -/
theorem even_periodicOddPowerRem (α : ℝ) : Function.Even (periodicOddPowerRem α) :=
  periodicOddPowerRem_neg α

/-- For `α ∈ (0, 3)` with `α ≠ 1`, `periodicOddPowerRem α` is $C^\infty$-smooth on `(-π, π)`. -/
theorem contDiffOn_periodicOddPowerRem {α : ℝ} (hα : α ∈ Ioo (0 : ℝ) 3) (_hα1 : α ≠ 1) :
    ContDiffOn ℝ (⊤ : ℕ∞) (periodicOddPowerRem α) (Ioo (-Real.pi) Real.pi) := by
  have hcorr : ContDiffOn ℝ (⊤ : ℕ∞)
      (periodicHilbertCorrection fun y ↦ |y| ^ (α - 1) * Real.sign y)
      (Ioo (-Real.pi) Real.pi) :=
    contDiffOn_periodicHilbertCorrection (integrableOn_abs_rpow_sign_Ioo (by linarith [hα.1]))
  have hrem : ContDiffOn ℝ (⊤ : ℕ∞)
      (fun u ↦ periodicOddPowerRem α u -
        periodicHilbertCorrection (fun y ↦ |y| ^ (α - 1) * Real.sign y) u)
      (Ioo (-Real.pi) Real.pi) := by
    by_cases h1 : α < 1
    · refine ((contDiffOn_const (c := -(1 / Real.pi))).mul
        (contDiffOn_powerTailIntegralOdd h1)).congr fun u _ ↦ ?_
      simp [periodicOddPowerRem_def, h1]
    · by_cases h2 : α < 2
      · have hev := contDiffOn_powerTailIntegralEven (ν := α - 1) (by linarith)
        refine ((contDiffOn_const (c := 1 / Real.pi)).mul
          ((contDiffOn_const (c := ∫ y in Ioo (-Real.pi) Real.pi, |y| ^ (α - 2))).sub
            (contDiffOn_fun_id.mul hev))).congr fun u _ ↦ ?_
        simp [periodicOddPowerRem_def, h1, h2]
      · by_cases h_eq2 : α = 2
        · have hlog1 : ContDiffOn ℝ (⊤ : ℕ∞) (fun u ↦ Real.log (Real.pi - u))
              (Ioo (-Real.pi) Real.pi) :=
            ((contDiffOn_const (c := Real.pi)).sub contDiffOn_fun_id).log
              fun _ hu ↦ by linarith [hu.2]
          have hlog2 : ContDiffOn ℝ (⊤ : ℕ∞) (fun u ↦ Real.log (Real.pi + u))
              (Ioo (-Real.pi) Real.pi) :=
            ((contDiffOn_const (c := Real.pi)).add contDiffOn_fun_id).log
              fun _ hu ↦ by linarith [hu.1]
          refine ((contDiffOn_const (c := (2 : ℝ))).add
              (((contDiffOn_const (c := 1 / Real.pi)).mul contDiffOn_fun_id).mul
                (hlog1.sub hlog2))).congr fun u _ ↦ ?_
          simp [periodicOddPowerRem_def, h_eq2]
        · have hodd_tail := contDiffOn_powerTailIntegralOdd (ν := α - 2) (by linarith [hα.2])
          refine ((contDiffOn_const (c := 1 / Real.pi)).mul
            ((contDiffOn_const (c := ∫ y in Ioo (-Real.pi) Real.pi, |y| ^ (α - 2))).sub
              ((contDiffOn_fun_id.pow 2).mul hodd_tail))).congr fun u _ ↦ ?_
          simp [periodicOddPowerRem_def, h1, h2, h_eq2]
  exact (hcorr.add hrem).congr fun u _ ↦ by ring

/-- For `α ∈ (0, 3)` with `α ≠ 1` and every nonzero `u ∈ (-π, π)`, the `2π`-periodic extension of
`y ↦ |y| ^ (α - 1) * Real.sign y` has periodic Hilbert principal value
`tan(π * α / 2) * |u| ^ (α - 1) + periodicOddPowerRem α u` at `u`. -/
theorem hasPeriodicHilbertPV_periodicSymmExt_abs_rpow_sign {α u : ℝ}
    (hα : α ∈ Ioo (0 : ℝ) 3) (hα1 : α ≠ 1) (hu : u ∈ Ioo (-Real.pi) Real.pi) (hu0 : u ≠ 0) :
    HasPeriodicHilbertPV (periodicSymmExt fun y ↦ |y| ^ (α - 1) * Real.sign y) u
      (Real.tan (Real.pi * α / 2) * |u| ^ (α - 1) + periodicOddPowerRem α u) := by
  by_cases h1 : α < 1
  · exact hasPeriodicHilbertPV_periodicSymmExt_of_hasCauchyPV
      (integrableOn_abs_rpow_sign_Ioo (by linarith [hα.1])) hu
      (hasCauchyPV_abs_rpow_sign_div_sub_Ioo hα.1 h1 hu hu0)
      (by simp only [periodicOddPowerRem_def, h1, ↓reduceIte]; field_simp [Real.pi_ne_zero]; ring)
  · have hα_gt1 : 1 < α := lt_of_le_of_ne (not_lt.mp h1) hα1.symm
    by_cases h2 : α < 2
    · set ν : ℝ := α - 1
      have hν₀ : 0 < ν := by dsimp [ν]; linarith
      have hν₁ : ν < 1 := by dsimp [ν]; linarith
      have hstep := hasCauchyPV_indicator_Ioo_mul_id
        (integrableOn_abs_rpow_Ioo (p := ν - 1) (by linarith))
        (hasCauchyPV_abs_rpow_div_sub_Ioo hν₀ hν₁ hu)
      simp_rw [mul_abs_rpow_eq_abs_rpow_sign, show ν - 1 + 1 = α - 1 by dsimp [ν]; ring,
        show ν - 1 = α - 2 by dsimp [ν]; ring] at hstep
      have hu_pow : u * (|u| ^ (α - 2) * Real.sign u) = |u| ^ (α - 1) := by
        simpa [show α - 2 + 1 = α - 1 by ring] using
          mul_abs_rpow_sign_eq_abs_rpow (p := α - 2) (by linarith) u
      refine hasPeriodicHilbertPV_periodicSymmExt_of_hasCauchyPV
        (integrableOn_abs_rpow_sign_Ioo (by linarith [hα.1])) hu hstep ?_
      simp only [periodicOddPowerRem_def, h1, h2, ↓reduceIte]; dsimp only [ν]
      field_simp [Real.pi_ne_zero]
      linear_combination Real.pi * Real.tan (Real.pi * α / 2) * hu_pow +
        Real.pi * u * |u| ^ (α - 2) * Real.sign u * neg_cot_sub_half_pi α
    · by_cases h_eq2 : α = 2
      · subst h_eq2
        have hfun2 : (fun y : ℝ ↦ |y| ^ ((2 : ℝ) - 1) * Real.sign y / (y - u)) =
            fun y ↦ y / (y - u) := funext fun y ↦ by
          have hy_id := mul_abs_rpow_eq_abs_rpow_sign 0 y
          rw [Real.rpow_zero, mul_one, zero_add] at hy_id
          rw [show (2 : ℝ) - 1 = 1 by norm_num, ← hy_id]
        refine hasPeriodicHilbertPV_periodicSymmExt_of_hasCauchyPV
          (integrableOn_abs_rpow_sign_Ioo (by norm_num)) hu
          (hfun2.symm ▸ hasCauchyPV_id_div_sub_Ioo hu) ?_
        rw [periodicOddPowerRem_def, show Real.pi * 2 / 2 = Real.pi by ring, Real.tan_pi,
          zero_mul, Real.log_div (by linarith [hu.2]) (by linarith [hu.1])]
        simp only [show ¬((2 : ℝ) < 1) by norm_num, show ¬((2 : ℝ) < 2) by norm_num, ↓reduceIte]
        field_simp [Real.pi_ne_zero]; ring
      · have hα_gt2 : 2 < α := lt_of_le_of_ne (not_lt.mp h2) (Ne.symm h_eq2)
        set ν : ℝ := α - 2
        have hν₀ : 0 < ν := by dsimp [ν]; linarith
        have hν₁ : ν < 1 := by dsimp [ν]; linarith [hα.2]
        have hg1_zero : ∫ y in Ioo (-Real.pi) Real.pi, |y| ^ (ν - 1) * Real.sign y = 0 :=
          integral_symm_eq_zero_of_odd measurableSet_Ioo
            (fun y ↦ ⟨fun h ↦ ⟨by linarith [h.2], by linarith [h.1]⟩,
              fun h ↦ ⟨by linarith [h.2], by linarith [h.1]⟩⟩)
            fun y ↦ by rw [abs_neg, Real.sign_neg, mul_neg]
        have hstep1 := hasCauchyPV_indicator_Ioo_mul_id
          (integrableOn_abs_rpow_sign_Ioo (by linarith))
          (hasCauchyPV_abs_rpow_sign_div_sub_Ioo hν₀ hν₁ hu hu0)
        rw [hg1_zero, zero_add] at hstep1
        simp_rw [mul_abs_rpow_sign_eq_abs_rpow (p := ν - 1) (by linarith), sub_add_cancel]
          at hstep1
        have hstep2 := hasCauchyPV_indicator_Ioo_mul_id
          (integrableOn_abs_rpow_Ioo (p := ν) (by linarith)) hstep1
        simp_rw [mul_abs_rpow_eq_abs_rpow_sign, show ν + 1 = α - 1 by dsimp [ν]; ring] at hstep2
        have hu_pow : u ^ 2 * |u| ^ (ν - 1) = |u| ^ (α - 1) := by
          rw [show u ^ 2 = |u| ^ (2 : ℝ) by rw [← sq_abs, Real.rpow_two],
            ← Real.rpow_add (abs_pos.mpr hu0), show (2 : ℝ) + (ν - 1) = α - 1 by dsimp [ν]; ring]
        refine hasPeriodicHilbertPV_periodicSymmExt_of_hasCauchyPV
          (integrableOn_abs_rpow_sign_Ioo (by linarith [hα.1])) hu hstep2 ?_
        simp only [periodicOddPowerRem_def, h1, h2, h_eq2, ↓reduceIte]; dsimp only [ν]
        field_simp [Real.pi_ne_zero]
        linear_combination Real.pi * Real.tan (Real.pi * α / 2) * hu_pow +
          Real.pi * u ^ 2 * |u| ^ (α - 2 - 1) * tan_sub_pi_mul_div_two α

/-- Pointwise `periodicHilbertPV` evaluation for
`periodicSymmExt (fun y ↦ |y| ^ (α - 1) * Real.sign y)` at nonzero `u ∈ (-π, π)` for
`α ∈ (0, 3) \ {1}`. -/
theorem periodicHilbertPV_periodicSymmExt_abs_rpow_sign {α u : ℝ}
    (hα : α ∈ Ioo (0 : ℝ) 3) (hα1 : α ≠ 1) (hu : u ∈ Ioo (-Real.pi) Real.pi) (hu0 : u ≠ 0) :
    periodicHilbertPV (periodicSymmExt fun y ↦ |y| ^ (α - 1) * Real.sign y) u =
      Real.tan (Real.pi * α / 2) * |u| ^ (α - 1) + periodicOddPowerRem α u :=
  (hasPeriodicHilbertPV_periodicSymmExt_abs_rpow_sign hα hα1 hu hu0).periodicHilbertPV_eq

/-- Unified smooth even-remainder theorem for the periodic Hilbert transform of
`periodicSymmExt (fun y ↦ |y| ^ (α - 1) * Real.sign y)` across all `α ∈ (0, 3) \ {1}`. -/
theorem exists_contDiffOn_periodicHilbertPV_abs_rpow_sign {α : ℝ}
    (hα : α ∈ Ioo (0 : ℝ) 3) (hα1 : α ≠ 1) :
    ∃ F : ℝ → ℝ, ContDiffOn ℝ (⊤ : ℕ∞) F (Ioo (-Real.pi) Real.pi) ∧ Function.Even F ∧
      ∀ u ∈ Ioo (-Real.pi) Real.pi, u ≠ 0 →
        HasPeriodicHilbertPV (periodicSymmExt fun y ↦ |y| ^ (α - 1) * Real.sign y) u
          (Real.tan (Real.pi * α / 2) * |u| ^ (α - 1) + F u) :=
  ⟨periodicOddPowerRem α, contDiffOn_periodicOddPowerRem hα hα1, even_periodicOddPowerRem α,
    fun _ hu hu0 ↦ hasPeriodicHilbertPV_periodicSymmExt_abs_rpow_sign hα hα1 hu hu0⟩

/-- Almost-everywhere smooth even-remainder corollary on `Ioo (-u₀) u₀` (`u₀ ∈ (0, π)`) for
`ν ∈ (0, 1)`, requiring no `u ≠ 0` hypothesis. -/
theorem exists_contDiffOn_Ioo_ae_periodicHilbertPV_abs_rpow_sign {ν u₀ : ℝ}
    (hν : ν ∈ Ioo (0 : ℝ) 1) (hu₀ : u₀ ∈ Ioo (0 : ℝ) Real.pi) :
    ∃ F : ℝ → ℝ, ContDiffOn ℝ (⊤ : ℕ∞) F (Ioo (-u₀) u₀) ∧ Function.Even F ∧
      ∀ᵐ u ∂volume, u ∈ Ioo (-u₀) u₀ →
        HasPeriodicHilbertPV (periodicSymmExt fun y ↦ |y| ^ (ν - 1) * Real.sign y) u
          (Real.tan (Real.pi * ν / 2) * |u| ^ (ν - 1) + F u) := by
  have hsub : Ioo (-u₀) u₀ ⊆ Ioo (-Real.pi) Real.pi :=
    Ioo_subset_Ioo (by linarith [hu₀.2]) hu₀.2.le
  have hν_mem : ν ∈ Ioo (0 : ℝ) 3 := ⟨hν.1, by linarith [hν.2]⟩
  have hν_ne : ν ≠ 1 := hν.2.ne
  refine ⟨periodicOddPowerRem ν, (contDiffOn_periodicOddPowerRem hν_mem hν_ne).mono hsub,
    even_periodicOddPowerRem ν, ?_⟩
  filter_upwards [compl_mem_ae_iff.mpr (measure_singleton (0 : ℝ))] with u hu0 hu
  exact hasPeriodicHilbertPV_periodicSymmExt_abs_rpow_sign hν_mem hν_ne (hsub hu)
    (by simpa using hu0)

end PeriodicOddPower

/-! ### 5. Periodic Hilbert Transforms of `sgn(u)` and `|u|` and Concrete Benchmarks -/

section SignAndAbs

private lemma integrableOn_realSign_Ioo : IntegrableOn Real.sign (Ioo (-Real.pi) Real.pi) := by
  refine (integrableOn_const (C := (1 : ℝ)) measure_Ioo_lt_top.ne).mono'
    measurable_realSign.aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with y _
  simpa [Real.norm_eq_abs] using abs_realSign_le_one y

private lemma integrableOn_abs_Ioo : IntegrableOn abs (Ioo (-Real.pi) Real.pi) :=
  continuous_abs.continuousOn.integrableOn_Icc.mono_set Ioo_subset_Icc_self

private lemma contDiffOn_log_pi_sq_sub_sq :
    ContDiffOn ℝ (⊤ : ℕ∞) (fun u ↦ Real.log (Real.pi ^ 2 - u ^ 2)) (Ioo (-Real.pi) Real.pi) := by
  refine ((contDiffOn_const (c := Real.pi ^ 2)).sub (contDiffOn_fun_id.pow 2)).log fun u hu ↦ ?_
  have hu_sq : u ^ 2 < Real.pi ^ 2 :=
    sq_lt_sq.mpr (by rw [abs_of_pos Real.pi_pos]; exact abs_lt.mpr hu)
  linarith

/-- Explicit smooth even remainder in the `2π`-periodic Hilbert transform of `Real.sign` on
`(-π, π)`: `(1 / π) * log (π ^ 2 - u ^ 2) + periodicHilbertCorrection Real.sign u`. -/
@[expose] noncomputable def periodicSignRem (u : ℝ) : ℝ :=
  (1 / Real.pi) * Real.log (Real.pi ^ 2 - u ^ 2) + periodicHilbertCorrection Real.sign u

/-- Definitional expansion of `PaperLib.MeasureTheory.periodicSignRem`. -/
theorem periodicSignRem_def (u : ℝ) :
    periodicSignRem u =
      (1 / Real.pi) * Real.log (Real.pi ^ 2 - u ^ 2) + periodicHilbertCorrection Real.sign u := rfl

/-- `periodicSignRem` is even in `u`. -/
@[simp, grind =]
theorem periodicSignRem_neg (u : ℝ) : periodicSignRem (-u) = periodicSignRem u := by
  rw [periodicSignRem_def, periodicSignRem_def, neg_sq,
    periodicHilbertCorrection_neg_of_odd (fun y ↦ by simp [Real.sign_neg]) u]

/-- `periodicSignRem` is an even function on `ℝ`. -/
theorem even_periodicSignRem : Function.Even periodicSignRem := periodicSignRem_neg

/-- `periodicSignRem` is $C^\infty$-smooth on `(-π, π)`. -/
theorem contDiffOn_periodicSignRem :
    ContDiffOn ℝ (⊤ : ℕ∞) periodicSignRem (Ioo (-Real.pi) Real.pi) :=
  ((contDiffOn_const (c := 1 / Real.pi)).mul contDiffOn_log_pi_sq_sub_sq).add
    (contDiffOn_periodicHilbertCorrection integrableOn_realSign_Ioo)

/-- For nonzero `u ∈ (-π, π)`, `periodicSymmExt Real.sign` has periodic Hilbert principal value
`-(2 / π) * log |u| + periodicSignRem u` at `u`. -/
theorem hasPeriodicHilbertPV_periodicSymmExt_sign {u : ℝ} (hu : u ∈ Ioo (-Real.pi) Real.pi)
    (hu0 : u ≠ 0) :
    HasPeriodicHilbertPV (periodicSymmExt Real.sign) u
      (-(2 / Real.pi) * Real.log |u| + periodicSignRem u) :=
  hasPeriodicHilbertPV_periodicSymmExt_of_hasCauchyPV integrableOn_realSign_Ioo hu
    (hasCauchyPV_sign_div_sub_Ioo hu hu0)
    (by rw [periodicSignRem_def]; field_simp [Real.pi_ne_zero]; ring)

/-- Pointwise `periodicHilbertPV` evaluation for `periodicSymmExt Real.sign` at nonzero
`u ∈ (-π, π)`. -/
theorem periodicHilbertPV_periodicSymmExt_sign {u : ℝ} (hu : u ∈ Ioo (-Real.pi) Real.pi)
    (hu0 : u ≠ 0) :
    periodicHilbertPV (periodicSymmExt Real.sign) u =
      -(2 / Real.pi) * Real.log |u| + periodicSignRem u :=
  (hasPeriodicHilbertPV_periodicSymmExt_sign hu hu0).periodicHilbertPV_eq

/-- Explicit smooth odd remainder in the `2π`-periodic Hilbert transform of `abs` on `(-π, π)`:
`(1 / π) * u * log (π ^ 2 - u ^ 2) + periodicHilbertCorrection abs u`. -/
@[expose] noncomputable def periodicAbsRem (u : ℝ) : ℝ :=
  (1 / Real.pi) * u * Real.log (Real.pi ^ 2 - u ^ 2) + periodicHilbertCorrection abs u

/-- Definitional expansion of `PaperLib.MeasureTheory.periodicAbsRem`. -/
theorem periodicAbsRem_def (u : ℝ) :
    periodicAbsRem u =
      (1 / Real.pi) * u * Real.log (Real.pi ^ 2 - u ^ 2) + periodicHilbertCorrection abs u := rfl

/-- `periodicAbsRem` is odd in `u`. -/
@[simp, grind =]
theorem periodicAbsRem_neg (u : ℝ) : periodicAbsRem (-u) = -periodicAbsRem u := by
  rw [periodicAbsRem_def, periodicAbsRem_def, neg_sq,
    periodicHilbertCorrection_neg_of_even abs_neg u]; ring

/-- `periodicAbsRem` is an odd function on `ℝ`. -/
theorem odd_periodicAbsRem : Function.Odd periodicAbsRem := periodicAbsRem_neg

/-- `periodicAbsRem` is $C^\infty$-smooth on `(-π, π)`. -/
theorem contDiffOn_periodicAbsRem :
    ContDiffOn ℝ (⊤ : ℕ∞) periodicAbsRem (Ioo (-Real.pi) Real.pi) :=
  (((contDiffOn_const (c := 1 / Real.pi)).mul contDiffOn_fun_id).mul
    contDiffOn_log_pi_sq_sub_sq).add
    (contDiffOn_periodicHilbertCorrection integrableOn_abs_Ioo)

/-- For nonzero `u ∈ (-π, π)`, `periodicSymmExt abs` has periodic Hilbert principal value
`-(2 / π) * u * log |u| + periodicAbsRem u` at `u`. -/
theorem hasPeriodicHilbertPV_periodicSymmExt_abs {u : ℝ} (hu : u ∈ Ioo (-Real.pi) Real.pi)
    (hu0 : u ≠ 0) :
    HasPeriodicHilbertPV (periodicSymmExt abs) u
      (-(2 / Real.pi) * u * Real.log |u| + periodicAbsRem u) :=
  hasPeriodicHilbertPV_periodicSymmExt_of_hasCauchyPV integrableOn_abs_Ioo hu
    (hasCauchyPV_abs_div_sub_Ioo hu hu0)
    (by rw [periodicAbsRem_def]; field_simp [Real.pi_ne_zero]; ring)

/-- Pointwise `periodicHilbertPV` evaluation for `periodicSymmExt abs` at nonzero
`u ∈ (-π, π)`. -/
theorem periodicHilbertPV_periodicSymmExt_abs {u : ℝ} (hu : u ∈ Ioo (-Real.pi) Real.pi)
    (hu0 : u ≠ 0) :
    periodicHilbertPV (periodicSymmExt abs) u =
      -(2 / Real.pi) * u * Real.log |u| + periodicAbsRem u :=
  (hasPeriodicHilbertPV_periodicSymmExt_abs hu hu0).periodicHilbertPV_eq

/-- Every even function `f : ℝ → ℝ` has periodic Hilbert principal value `0` at `u = 0`. -/
theorem HasPeriodicHilbertPV.zero_of_even {f : ℝ → ℝ} (hf : Function.Even f) :
    HasPeriodicHilbertPV f 0 0 := by
  rw [hasPeriodicHilbertPV_def]; refine tendsto_const_nhds.congr fun η ↦ ?_
  rw [periodicHilbertPVTrunc_def, integral_symm_eq_zero_of_odd
    (S := {t : ℝ | η < |t| ∧ |t| < Real.pi})
    (((isOpen_lt continuous_const continuous_abs).inter
      (isOpen_lt continuous_abs continuous_const)).measurableSet) (fun t ↦ by simp [abs_neg])
    (fun t ↦ by rw [zero_add, zero_add, hf t, neg_div, Real.cot_eq_cos_div_sin,
      Real.cot_eq_cos_div_sin, Real.cos_neg, Real.sin_neg, div_neg, mul_neg]), mul_zero]

/-- At `u = 0`, `periodicSymmExt abs` has periodic Hilbert principal value `0`. -/
theorem hasPeriodicHilbertPV_periodicSymmExt_abs_zero :
    HasPeriodicHilbertPV (periodicSymmExt abs) 0 0 :=
  HasPeriodicHilbertPV.zero_of_even (even_periodicSymmExt_of_even abs_neg)

/-- Benchmark evaluation at `u = 0`: `periodicHilbertPV (periodicSymmExt abs) 0 = 0`. -/
@[simp]
theorem periodicHilbertPV_periodicSymmExt_abs_zero :
    periodicHilbertPV (periodicSymmExt abs) 0 = 0 :=
  hasPeriodicHilbertPV_periodicSymmExt_abs_zero.periodicHilbertPV_eq

/-- Concrete `ν = 1 / 2` benchmark for the even singular power `|y| ^ (-1 / 2)` on `(-π, π)`. -/
theorem periodicHilbertPV_periodicSymmExt_inv_sqrt {u : ℝ} (hu : u ∈ Ioo (-Real.pi) Real.pi) :
    periodicHilbertPV (periodicSymmExt fun y ↦ |y| ^ (-(1 / 2 : ℝ))) u =
      -(|u| ^ (-(1 / 2 : ℝ)) * Real.sign u) + periodicEvenPowerRem (1 / 2) u := by
  have heq : (fun y : ℝ ↦ |y| ^ (-(1 / 2 : ℝ))) = fun y ↦ |y| ^ ((1 / 2 : ℝ) - 1) :=
    funext fun _ ↦ by norm_num
  rw [heq, periodicHilbertPV_periodicSymmExt_abs_rpow (by norm_num) (by norm_num) hu,
    show Real.pi * (1 / 2 : ℝ) / 2 = Real.pi / 4 by ring, Real.cot_eq_cos_div_sin,
    Real.cos_pi_div_four, Real.sin_pi_div_four, div_self (by positivity),
    show (1 / 2 : ℝ) - 1 = -(1 / 2 : ℝ) by norm_num]; ring

/-- Concrete `ν = 1 / 2` benchmark for the odd singular power `|y| ^ (-1 / 2) * Real.sign y` at
nonzero `u ∈ (-π, π)`. -/
theorem periodicHilbertPV_periodicSymmExt_inv_sqrt_sign {u : ℝ}
    (hu : u ∈ Ioo (-Real.pi) Real.pi) (hu0 : u ≠ 0) :
    periodicHilbertPV (periodicSymmExt fun y ↦ |y| ^ (-(1 / 2 : ℝ)) * Real.sign y) u =
      |u| ^ (-(1 / 2 : ℝ)) + periodicOddPowerRem (1 / 2) u := by
  have heq : (fun y : ℝ ↦ |y| ^ (-(1 / 2 : ℝ)) * Real.sign y) =
      fun y ↦ |y| ^ ((1 / 2 : ℝ) - 1) * Real.sign y := funext fun _ ↦ by norm_num
  rw [heq, periodicHilbertPV_periodicSymmExt_abs_rpow_sign ⟨by norm_num, by norm_num⟩
      (by norm_num) hu hu0,
    show Real.pi * (1 / 2 : ℝ) / 2 = Real.pi / 4 by ring, Real.tan_pi_div_four, one_mul,
    show (1 / 2 : ℝ) - 1 = -(1 / 2 : ℝ) by norm_num]

/-- Logarithmic blowup benchmark at the jump `u = 0`:
`periodicHilbertPV (periodicSymmExt Real.sign) u → +∞` as `u → 0` (`u ≠ 0`). -/
theorem tendsto_periodicHilbertPV_periodicSymmExt_sign_nhdsNE_zero :
    Tendsto (periodicHilbertPV (periodicSymmExt Real.sign)) (𝓝[≠] 0) atTop := by
  have h0_mem : (0 : ℝ) ∈ Ioo (-Real.pi) Real.pi := ⟨neg_lt_zero.mpr Real.pi_pos, Real.pi_pos⟩
  have hlog : Tendsto (fun u : ℝ ↦ -(2 / Real.pi) * Real.log |u|) (𝓝[≠] 0) atTop := by
    have habs_cont : Tendsto abs (𝓝[≠] (0 : ℝ)) (𝓝 0) := by
      simpa only [abs_zero] using
        (continuous_abs.continuousAt (x := (0 : ℝ))).tendsto.mono_left nhdsWithin_le_nhds
    have habs : Tendsto abs (𝓝[≠] (0 : ℝ)) (𝓝[>] 0) :=
      tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within abs habs_cont
        (by filter_upwards [self_mem_nhdsWithin] with u (hu : u ≠ 0); exact abs_pos.mpr hu)
    exact (Real.tendsto_log_nhdsGT_zero.comp habs).atBot_mul_const_of_neg
      (neg_neg_of_pos (div_pos two_pos Real.pi_pos))
      |>.congr fun u ↦ by dsimp only [Function.comp_apply]; ring
  have hrem : Tendsto periodicSignRem (𝓝[≠] 0) (𝓝 (periodicSignRem 0)) :=
    (contDiffOn_periodicSignRem.continuousOn.continuousAt
      (isOpen_Ioo.mem_nhds h0_mem)).tendsto.mono_left nhdsWithin_le_nhds
  refine (hlog.atTop_add hrem).congr' ?_
  filter_upwards [nhdsWithin_le_nhds (isOpen_Ioo.mem_nhds h0_mem), self_mem_nhdsWithin]
    with u hu hu0
  exact (periodicHilbertPV_periodicSymmExt_sign hu hu0).symm

/-- Positive non-vacuity witness: there exists `u ∈ (-π, π)` at which
`periodicHilbertPV (periodicSymmExt Real.sign) u ≠ 0`. -/
theorem exists_periodicHilbertPV_periodicSymmExt_sign_ne_zero :
    ∃ u ∈ Ioo (-Real.pi) Real.pi, periodicHilbertPV (periodicSymmExt Real.sign) u ≠ 0 := by
  have h0_mem : (0 : ℝ) ∈ Ioo (-Real.pi) Real.pi := ⟨neg_lt_zero.mpr Real.pi_pos, Real.pi_pos⟩
  have hmem : ∀ᶠ u in 𝓝[≠] (0 : ℝ), u ∈ Ioo (-Real.pi) Real.pi :=
    nhdsWithin_le_nhds (isOpen_Ioo.mem_nhds h0_mem)
  obtain ⟨u, hu, h1⟩ :=
    (hmem.and (tendsto_periodicHilbertPV_periodicSymmExt_sign_nhdsNE_zero.eventually_ge_atTop
      1)).exists
  exact ⟨u, hu, by linarith⟩

end SignAndAbs

end PaperLib.MeasureTheory
