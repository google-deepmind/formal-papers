/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Statistics.Survival.HazardAging
public import TauCeti.Probability.Distributions.Gompertz.PDF

import TauCeti.MeasureTheory.Integral.Bochner.WithDensity
import TauCeti.MeasureTheory.Measure.WithDensity
import TauCeti.Probability.Distributions.Gompertz.Cdf

/-!
# The Gompertz–Makeham Distribution

This module develops the three-parameter Gompertz–Makeham lifetime distribution
`ProbabilityTheory.gompertzMakehamMeasure η b lam` on `ℝ` with Gompertz shape `η > 0`,
Gompertz rate `b > 0`, and Makeham constant background hazard `lam ≥ 0`.

For `0 < η`, `0 < b`, and `0 < lam`, the law is constructed probabilistically as the pointwise
minimum `min G E` of independent components `G ~ TauCeti.Probability.gompertzMeasure η b` and
`E ~ ProbabilityTheory.expMeasure lam`; at `lam = 0` it reduces directly to
`TauCeti.Probability.gompertzMeasure η b`, while invalid parameters (`η ≤ 0`, `b ≤ 0`, or
`lam < 0`) yield the zero measure.

## Main declarations

* `ProbabilityTheory.gompertzMakehamPDFReal`, `ProbabilityTheory.gompertzMakehamPDF`,
  `ProbabilityTheory.gompertzMakehamMeasure`: real and `ℝ≥0∞`-valued densities and the
  Gompertz–Makeham measure on `ℝ`, with `_def` expansions, branch simplification lemmas,
  nonnegativity, supports, and joint measurability.
* `ProbabilityTheory.gompertzMakehamMeasure_zero_makeham`,
  `ProbabilityTheory.isProbabilityMeasure_gompertzMakehamMeasure`,
  `ProbabilityTheory.isProbabilityMeasure_gompertzMakehamMeasure_iff`,
  `ProbabilityTheory.hasLaw_min_gompertzMeasure_expMeasure`,
  `ProbabilityTheory.ae_pos_gompertzMakehamMeasure`,
  `ProbabilityTheory.gompertzMakehamMeasure_Iic_zero`: normalization, competing-risks realization,
  and support on `(0, ∞)`.
* `ProbabilityTheory.cdf_gompertzMakehamMeasure_eq`,
  `ProbabilityTheory.survivalFun_gompertzMakehamMeasure_of_nonneg`,
  `ProbabilityTheory.survivalFun_gompertzMakehamMeasure_pos`,
  `ProbabilityTheory.cumHazardFun_gompertzMakehamMeasure_of_nonneg`: closed-form CDF, survival
  function, and cumulative hazard.
* `ProbabilityTheory.integrable_gompertzMakehamPDFReal`,
  `ProbabilityTheory.integral_gompertzMakehamPDFReal_Ioc_zero`,
  `ProbabilityTheory.integral_gompertzMakehamPDFReal`,
  `ProbabilityTheory.lintegral_gompertzMakehamPDF_eq_one`,
  `ProbabilityTheory.gompertzMakehamMeasure_eq_withDensity`,
  `ProbabilityTheory.nullSingletonClass_gompertzMakehamMeasure`,
  `ProbabilityTheory.support_gompertzMakehamMeasure`,
  `ProbabilityTheory.measurable_gompertzMakehamMeasure`: density identification via FTC,
  atomlessness, topological support `[0, ∞)`, density transfer, and Giry measurability.
* `ProbabilityTheory.hazardRate_gompertzMakehamMeasure`,
  `ProbabilityTheory.survivalFun_div_gompertzMakehamMeasure`,
  `ProbabilityTheory.tendsto_survivalFun_div_gompertzMakehamMeasure_atTop`,
  `ProbabilityTheory.isIFR_gompertzMakehamMeasure`,
  `ProbabilityTheory.isIFRA_gompertzMakehamMeasure`,
  `ProbabilityTheory.isNBU_gompertzMakehamMeasure`: Makeham hazard rate `η * b * exp (b * t) + lam`,
  actuarial conditional-survival quotient and asymptotic extinction, and monotone-hazard aging.
* `ProbabilityTheory.exists_isProbabilityMeasure_gompertzMakehamMeasure`,
  `ProbabilityTheory.not_isProbabilityMeasure_gompertzMakehamMeasure_neg_makeham`,
  `ProbabilityTheory.not_isProbabilityMeasure_gompertzMakehamMeasure_zero_shape_or_rate`,
  `ProbabilityTheory.gompertzMakehamMeasure_ne_gompertzMeasure`: non-vacuity and
  parameter-sharpness witnesses.

## References

* Vladimir Gurvich, Mariya Naumova, *Supercentenarian paradox*, arXiv:2201.12647 (2022) (source
  licensed under CC BY 4.0).
-/

public section

noncomputable section

open Filter MeasureTheory Real Set
open scoped ENNReal Topology

namespace ProbabilityTheory

variable {η b lam x t Δt : ℝ}

/-! ### 1. Densities, measure definition, and branch API -/

/-- Real-valued Lebesgue density of the Gompertz–Makeham distribution with shape `η`, rate `b`,
and Makeham background hazard `lam`. It vanishes unless `0 < η`, `0 < b`, `0 ≤ lam`, and
`0 < x`. -/
def gompertzMakehamPDFReal (η b lam x : ℝ) : ℝ :=
  if 0 < η ∧ 0 < b ∧ 0 ≤ lam ∧ 0 < x then
    (η * b * Real.exp (b * x) + lam) * Real.exp (-η * (Real.exp (b * x) - 1) - lam * x)
  else 0

/-- Definitional expansion of `gompertzMakehamPDFReal`. -/
theorem gompertzMakehamPDFReal_def (η b lam x : ℝ) :
    gompertzMakehamPDFReal η b lam x =
      if 0 < η ∧ 0 < b ∧ 0 ≤ lam ∧ 0 < x then
        (η * b * Real.exp (b * x) + lam) * Real.exp (-η * (Real.exp (b * x) - 1) - lam * x)
      else 0 := by rfl

/-- Extended-nonnegative-valued Gompertz–Makeham density `ENNReal.ofReal (gompertzMakehamPDFReal
η b lam x)`. -/
def gompertzMakehamPDF (η b lam x : ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal (gompertzMakehamPDFReal η b lam x)

/-- Definitional expansion of `gompertzMakehamPDF`. -/
theorem gompertzMakehamPDF_def (η b lam x : ℝ) :
    gompertzMakehamPDF η b lam x = ENNReal.ofReal (gompertzMakehamPDFReal η b lam x) := by rfl

/-- The Gompertz–Makeham measure on `ℝ` with Gompertz shape `η > 0`, Gompertz rate `b > 0`, and
Makeham background hazard `lam ≥ 0`. For `lam > 0` it is the law of `min G E` for independent
`G ~ gompertzMeasure η b` and `E ~ expMeasure lam`; for `lam = 0` it is `gompertzMeasure η b`;
outside the valid parameter region it equals the zero measure. -/
def gompertzMakehamMeasure (η b lam : ℝ) : Measure ℝ :=
  if 0 < η ∧ 0 < b then
    if lam = 0 then TauCeti.Probability.gompertzMeasure η b
    else if 0 < lam then
      ((TauCeti.Probability.gompertzMeasure η b).prod (expMeasure lam)).map
        (fun z : ℝ × ℝ ↦ min z.1 z.2)
    else 0
  else 0

/-- Definitional expansion of `gompertzMakehamMeasure`. -/
theorem gompertzMakehamMeasure_def (η b lam : ℝ) :
    gompertzMakehamMeasure η b lam =
      if 0 < η ∧ 0 < b then
        if lam = 0 then TauCeti.Probability.gompertzMeasure η b
        else if 0 < lam then
          ((TauCeti.Probability.gompertzMeasure η b).prod (expMeasure lam)).map
            (fun z : ℝ × ℝ ↦ min z.1 z.2)
        else 0
      else 0 := by rfl

/-- On `(0, ∞)` at valid parameters, `gompertzMakehamPDFReal` takes its explicit formula. -/
@[simp]
theorem gompertzMakehamPDFReal_of_pos (hη : 0 < η) (hb : 0 < b) (hlam : 0 ≤ lam) (hx : 0 < x) :
    gompertzMakehamPDFReal η b lam x =
      (η * b * Real.exp (b * x) + lam) * Real.exp (-η * (Real.exp (b * x) - 1) - lam * x) := by
  rw [gompertzMakehamPDFReal_def, ite_eq_left ⟨hη, hb, hlam, hx⟩]

/-- The real Gompertz–Makeham density vanishes on the nonpositive half-line. -/
@[simp]
theorem gompertzMakehamPDFReal_of_nonpos (hx : x ≤ 0) (η b lam : ℝ) :
    gompertzMakehamPDFReal η b lam x = 0 := by
  rw [gompertzMakehamPDFReal_def, ite_eq_right fun h ↦ hx.not_gt h.2.2.2]

/-- The real Gompertz–Makeham density vanishes when `η ≤ 0`. -/
@[simp]
theorem gompertzMakehamPDFReal_of_shape_nonpos (hη : η ≤ 0) (b lam x : ℝ) :
    gompertzMakehamPDFReal η b lam x = 0 := by
  rw [gompertzMakehamPDFReal_def, ite_eq_right fun h ↦ hη.not_gt h.1]

/-- The real Gompertz–Makeham density vanishes when `b ≤ 0`. -/
@[simp]
theorem gompertzMakehamPDFReal_of_rate_nonpos (hb : b ≤ 0) (η lam x : ℝ) :
    gompertzMakehamPDFReal η b lam x = 0 := by
  rw [gompertzMakehamPDFReal_def, ite_eq_right fun h ↦ hb.not_gt h.2.1]

/-- The real Gompertz–Makeham density vanishes when `lam < 0`. -/
@[simp]
theorem gompertzMakehamPDFReal_of_makeham_neg (hlam : lam < 0) (η b x : ℝ) :
    gompertzMakehamPDFReal η b lam x = 0 := by
  rw [gompertzMakehamPDFReal_def, ite_eq_right fun h ↦ hlam.not_ge h.2.2.1]

/-- The real Gompertz–Makeham density vanishes outside valid parameters. -/
theorem gompertzMakehamPDFReal_of_not_valid (h : ¬ (0 < η ∧ 0 < b ∧ 0 ≤ lam)) (x : ℝ) :
    gompertzMakehamPDFReal η b lam x = 0 := by
  rw [gompertzMakehamPDFReal_def, ite_eq_right fun hx ↦ h ⟨hx.1, hx.2.1, hx.2.2.1⟩]

/-- At `lam = 0`, `gompertzMakehamPDFReal` reduces identically to `gompertzPDFReal`. -/
@[simp]
theorem gompertzMakehamPDFReal_zero_makeham (η b x : ℝ) :
    gompertzMakehamPDFReal η b 0 x = TauCeti.Probability.gompertzPDFReal η b x := by
  by_cases hvalid : 0 < η ∧ 0 < b
  · by_cases hx : 0 < x
    · rw [gompertzMakehamPDFReal_of_pos hvalid.1 hvalid.2 le_rfl hx,
        TauCeti.Probability.gompertzPDFReal_of_pos hvalid.1 hvalid.2 hx]
      simp
    · rw [gompertzMakehamPDFReal_of_nonpos (not_lt.mp hx),
        TauCeti.Probability.gompertzPDFReal_of_nonpos (not_lt.mp hx)]
  · rw [gompertzMakehamPDFReal_of_not_valid (fun h ↦ hvalid ⟨h.1, h.2.1⟩),
      TauCeti.Probability.gompertzPDFReal_of_not_pos hvalid]

/-- On `(0, ∞)` at valid parameters, `gompertzMakehamPDF` equals `ENNReal.ofReal` of its real
formula. -/
@[simp]
theorem gompertzMakehamPDF_of_pos (hη : 0 < η) (hb : 0 < b) (hlam : 0 ≤ lam) (hx : 0 < x) :
    gompertzMakehamPDF η b lam x =
      ENNReal.ofReal ((η * b * Real.exp (b * x) + lam) *
        Real.exp (-η * (Real.exp (b * x) - 1) - lam * x)) := by
  rw [gompertzMakehamPDF_def, gompertzMakehamPDFReal_of_pos hη hb hlam hx]

/-- The extended Gompertz–Makeham density vanishes on `(-∞, 0]`. -/
@[simp]
theorem gompertzMakehamPDF_of_nonpos (hx : x ≤ 0) (η b lam : ℝ) :
    gompertzMakehamPDF η b lam x = 0 := by
  rw [gompertzMakehamPDF_def, gompertzMakehamPDFReal_of_nonpos hx, ENNReal.ofReal_zero]

/-- The extended Gompertz–Makeham density vanishes when `η ≤ 0`. -/
@[simp]
theorem gompertzMakehamPDF_of_shape_nonpos (hη : η ≤ 0) (b lam x : ℝ) :
    gompertzMakehamPDF η b lam x = 0 := by
  rw [gompertzMakehamPDF_def, gompertzMakehamPDFReal_of_shape_nonpos hη, ENNReal.ofReal_zero]

/-- The extended Gompertz–Makeham density vanishes when `b ≤ 0`. -/
@[simp]
theorem gompertzMakehamPDF_of_rate_nonpos (hb : b ≤ 0) (η lam x : ℝ) :
    gompertzMakehamPDF η b lam x = 0 := by
  rw [gompertzMakehamPDF_def, gompertzMakehamPDFReal_of_rate_nonpos hb, ENNReal.ofReal_zero]

/-- The extended Gompertz–Makeham density vanishes when `lam < 0`. -/
@[simp]
theorem gompertzMakehamPDF_of_makeham_neg (hlam : lam < 0) (η b x : ℝ) :
    gompertzMakehamPDF η b lam x = 0 := by
  rw [gompertzMakehamPDF_def, gompertzMakehamPDFReal_of_makeham_neg hlam, ENNReal.ofReal_zero]

/-- The extended Gompertz–Makeham density vanishes outside valid parameters. -/
theorem gompertzMakehamPDF_of_not_valid (h : ¬ (0 < η ∧ 0 < b ∧ 0 ≤ lam)) (x : ℝ) :
    gompertzMakehamPDF η b lam x = 0 := by
  rw [gompertzMakehamPDF_def, gompertzMakehamPDFReal_of_not_valid h, ENNReal.ofReal_zero]

/-- At `lam = 0`, `gompertzMakehamPDF` reduces identically to `gompertzPDF`. -/
@[simp]
theorem gompertzMakehamPDF_zero_makeham (η b x : ℝ) :
    gompertzMakehamPDF η b 0 x = TauCeti.Probability.gompertzPDF η b x := by
  rw [gompertzMakehamPDF_def, gompertzMakehamPDFReal_zero_makeham,
    TauCeti.Probability.gompertzPDF_eq_ofReal]

/-- At valid parameters, `gompertzMakehamPDFReal` is strictly positive on `(0, ∞)`. -/
theorem gompertzMakehamPDFReal_pos (hη : 0 < η) (hb : 0 < b) (hlam : 0 ≤ lam) (hx : 0 < x) :
    0 < gompertzMakehamPDFReal η b lam x := by
  rw [gompertzMakehamPDFReal_of_pos hη hb hlam hx]
  positivity

/-- At valid parameters, `gompertzMakehamPDFReal η b lam x` is strictly positive iff `0 < x`. -/
theorem gompertzMakehamPDFReal_pos_iff (hη : 0 < η) (hb : 0 < b) (hlam : 0 ≤ lam) :
    0 < gompertzMakehamPDFReal η b lam x ↔ 0 < x := by
  constructor
  · contrapose!
    intro hx
    rw [gompertzMakehamPDFReal_of_nonpos hx]
  · exact gompertzMakehamPDFReal_pos hη hb hlam

/-- The real Gompertz–Makeham density is everywhere nonnegative. -/
theorem gompertzMakehamPDFReal_nonneg (η b lam x : ℝ) : 0 ≤ gompertzMakehamPDFReal η b lam x := by
  by_cases h : 0 < η ∧ 0 < b ∧ 0 ≤ lam
  · by_cases hx : 0 < x
    · exact (gompertzMakehamPDFReal_pos h.1 h.2.1 h.2.2 hx).le
    · rw [gompertzMakehamPDFReal_of_nonpos (not_lt.mp hx)]
  · rw [gompertzMakehamPDFReal_of_not_valid h]

/-- Converting `gompertzMakehamPDF` back to `ℝ` recovers `gompertzMakehamPDFReal`. -/
@[simp]
theorem toReal_gompertzMakehamPDF (η b lam x : ℝ) :
    (gompertzMakehamPDF η b lam x).toReal = gompertzMakehamPDFReal η b lam x :=
  ENNReal.toReal_ofReal (gompertzMakehamPDFReal_nonneg η b lam x)

/-- At valid parameters, the function support of `gompertzMakehamPDFReal` is `(0, ∞)`. -/
theorem support_gompertzMakehamPDFReal (hη : 0 < η) (hb : 0 < b) (hlam : 0 ≤ lam) :
    Function.support (gompertzMakehamPDFReal η b lam) = Ioi 0 := by
  ext x
  rw [Function.mem_support, ne_eq, mem_Ioi]
  exact ⟨fun h ↦ lt_of_not_ge fun hx ↦ h (gompertzMakehamPDFReal_of_nonpos hx η b lam),
    fun hx ↦ (gompertzMakehamPDFReal_pos hη hb hlam hx).ne'⟩

/-- At valid parameters, the function support of `gompertzMakehamPDF` is `(0, ∞)`. -/
@[simp]
theorem support_gompertzMakehamPDF (hη : 0 < η) (hb : 0 < b) (hlam : 0 ≤ lam) :
    Function.support (gompertzMakehamPDF η b lam) = Ioi 0 := by
  ext x
  rw [Function.mem_support, gompertzMakehamPDF_def, ne_eq, ENNReal.ofReal_eq_zero, not_le,
    mem_Ioi]
  exact ⟨fun h ↦ lt_of_not_ge fun hx ↦ h.ne' (gompertzMakehamPDFReal_of_nonpos hx η b lam),
    gompertzMakehamPDFReal_pos hη hb hlam⟩

/-- The real Gompertz–Makeham density is jointly measurable in parameters and argument. -/
@[fun_prop]
theorem measurable_uncurry_gompertzMakehamPDFReal :
    Measurable fun p : ((ℝ × ℝ) × ℝ) × ℝ ↦
      gompertzMakehamPDFReal p.1.1.1 p.1.1.2 p.1.2 p.2 := by
  unfold gompertzMakehamPDFReal
  exact Measurable.ite
    ((measurableSet_lt measurable_const (measurable_fst.fst.fst))
      |>.inter ((measurableSet_lt measurable_const (measurable_fst.fst.snd))
        |>.inter ((measurableSet_le measurable_const measurable_fst.snd)
          |>.inter (measurableSet_lt measurable_const measurable_snd))))
    (by fun_prop) measurable_const

/-- The extended Gompertz–Makeham density is jointly measurable in parameters and argument. -/
@[fun_prop]
theorem measurable_uncurry_gompertzMakehamPDF :
    Measurable fun p : ((ℝ × ℝ) × ℝ) × ℝ ↦
      gompertzMakehamPDF p.1.1.1 p.1.1.2 p.1.2 p.2 :=
  measurable_uncurry_gompertzMakehamPDFReal.ennreal_ofReal

/-- The real Gompertz–Makeham density is Borel measurable in its argument. -/
@[fun_prop]
theorem measurable_gompertzMakehamPDFReal (η b lam : ℝ) :
    Measurable (gompertzMakehamPDFReal η b lam) :=
  measurable_uncurry_gompertzMakehamPDFReal.comp (measurable_prodMk_left (x := ((η, b), lam)))

/-- The extended Gompertz–Makeham density is Borel measurable in its argument. -/
@[fun_prop]
theorem measurable_gompertzMakehamPDF (η b lam : ℝ) : Measurable (gompertzMakehamPDF η b lam) :=
  (measurable_gompertzMakehamPDFReal η b lam).ennreal_ofReal

/-- At `lam = 0`, `gompertzMakehamMeasure` reduces unconditionally to `gompertzMeasure`. -/
@[simp]
theorem gompertzMakehamMeasure_zero_makeham (η b : ℝ) :
    gompertzMakehamMeasure η b 0 = TauCeti.Probability.gompertzMeasure η b := by
  rw [gompertzMakehamMeasure_def]
  by_cases h : 0 < η ∧ 0 < b
  · rw [ite_eq_left h, ite_eq_left rfl]
  · rw [ite_eq_right h, TauCeti.Probability.gompertzMeasure_of_not_pos h]

/-- At strictly positive parameters, `gompertzMakehamMeasure` is the minimum pushforward of
`gompertzMeasure η b` and `expMeasure lam`. -/
theorem gompertzMakehamMeasure_of_pos (hη : 0 < η) (hb : 0 < b) (hlam : 0 < lam) :
    gompertzMakehamMeasure η b lam =
      ((TauCeti.Probability.gompertzMeasure η b).prod (expMeasure lam)).map
        (fun z : ℝ × ℝ ↦ min z.1 z.2) := by
  rw [gompertzMakehamMeasure_def, ite_eq_left ⟨hη, hb⟩, ite_eq_right hlam.ne', ite_eq_left hlam]

/-- Outside the valid parameter region `0 < η ∧ 0 < b ∧ 0 ≤ lam`, `gompertzMakehamMeasure` is
the zero measure. -/
@[simp]
theorem gompertzMakehamMeasure_of_not_valid (h : ¬ (0 < η ∧ 0 < b ∧ 0 ≤ lam)) :
    gompertzMakehamMeasure η b lam = 0 := by
  rw [gompertzMakehamMeasure_def]
  split_ifs with h1 h2 h3
  · exact False.elim (h ⟨h1.1, h1.2, h2 ▸ le_rfl⟩)
  · exact False.elim (h ⟨h1.1, h1.2, h3.le⟩)
  · rfl
  · rfl

/-- When `η ≤ 0`, `gompertzMakehamMeasure` is the zero measure. -/
theorem gompertzMakehamMeasure_of_shape_nonpos (hη : η ≤ 0) (b lam : ℝ) :
    gompertzMakehamMeasure η b lam = 0 :=
  gompertzMakehamMeasure_of_not_valid fun h ↦ hη.not_gt h.1

/-- When `b ≤ 0`, `gompertzMakehamMeasure` is the zero measure. -/
theorem gompertzMakehamMeasure_of_rate_nonpos (hb : b ≤ 0) (η lam : ℝ) :
    gompertzMakehamMeasure η b lam = 0 :=
  gompertzMakehamMeasure_of_not_valid fun h ↦ hb.not_gt h.2.1

/-- When `lam < 0`, `gompertzMakehamMeasure` is the zero measure. -/
theorem gompertzMakehamMeasure_of_makeham_neg (hlam : lam < 0) (η b : ℝ) :
    gompertzMakehamMeasure η b lam = 0 :=
  gompertzMakehamMeasure_of_not_valid fun h ↦ hlam.not_ge h.2.2

/-! ### 2. Normalization, support, CDF, survival, and cumulative hazard -/

/-- For `0 < η`, `0 < b`, and `0 ≤ lam`, `gompertzMakehamMeasure η b lam` is a probability
measure. -/
theorem isProbabilityMeasure_gompertzMakehamMeasure (hη : 0 < η) (hb : 0 < b) (hlam : 0 ≤ lam) :
    IsProbabilityMeasure (gompertzMakehamMeasure η b lam) := by
  rcases hlam.eq_or_lt with rfl | hlam_pos
  · rw [gompertzMakehamMeasure_zero_makeham]
    exact TauCeti.Probability.isProbabilityMeasure_gompertzMeasure hη hb
  · let _ := TauCeti.Probability.isProbabilityMeasure_gompertzMeasure hη hb
    let _ := isProbabilityMeasure_expMeasure hlam_pos
    rw [gompertzMakehamMeasure_of_pos hη hb hlam_pos]
    infer_instance

/-- `gompertzMakehamMeasure η b lam` is a probability measure iff `0 < η`, `0 < b`, and
`0 ≤ lam`. -/
@[simp]
theorem isProbabilityMeasure_gompertzMakehamMeasure_iff :
    IsProbabilityMeasure (gompertzMakehamMeasure η b lam) ↔ 0 < η ∧ 0 < b ∧ 0 ≤ lam := by
  refine ⟨fun h ↦ ?_, fun h ↦ isProbabilityMeasure_gompertzMakehamMeasure h.1 h.2.1 h.2.2⟩
  by_contra hnot
  rw [gompertzMakehamMeasure_of_not_valid hnot] at h
  exact not_isProbabilityMeasure_zero h

/-- Every Gompertz–Makeham measure is finite, including the zero measure at invalid parameters. -/
instance instIsFiniteMeasureGompertzMakehamMeasure (η b lam : ℝ) :
    IsFiniteMeasure (gompertzMakehamMeasure η b lam) := by
  by_cases h : 0 < η ∧ 0 < b ∧ 0 ≤ lam
  · let _ := isProbabilityMeasure_gompertzMakehamMeasure h.1 h.2.1 h.2.2
    infer_instance
  · rw [gompertzMakehamMeasure_of_not_valid h]
    infer_instance

/-- Competing-risks realization: the pointwise minimum of independent `G ~ gompertzMeasure η b`
and `E ~ expMeasure lam` (`0 < η`, `0 < b`, `0 < lam`) has law
`gompertzMakehamMeasure η b lam`. -/
theorem hasLaw_min_gompertzMeasure_expMeasure {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {G E : Ω → ℝ} (hη : 0 < η) (hb : 0 < b) (hlam : 0 < lam)
    (hGE : IndepFun G E P) (hG : HasLaw G (TauCeti.Probability.gompertzMeasure η b) P)
    (hE : HasLaw E (expMeasure lam) P) :
    HasLaw (fun ω ↦ min (G ω) (E ω)) (gompertzMakehamMeasure η b lam) P := by
  let _ := TauCeti.Probability.isProbabilityMeasure_gompertzMeasure hη hb
  let _ := isProbabilityMeasure_expMeasure hlam
  let _ : IsFiniteMeasure P := hG.isFiniteMeasure
  have hpair : HasLaw (fun ω ↦ (G ω, E ω))
      ((TauCeti.Probability.gompertzMeasure η b).prod (expMeasure lam)) P :=
    hGE.hasLaw_prod hG hE
  have hmin := (hasLaw_map (measurable_fst.min measurable_snd).aemeasurable).comp hpair
  rw [← gompertzMakehamMeasure_of_pos hη hb hlam] at hmin
  exact hmin.congr (ae_of_all _ fun _ ↦ rfl)

/-- Every Gompertz–Makeham random variable is almost surely strictly positive, including on the
invalid zero branch. -/
theorem ae_pos_gompertzMakehamMeasure (η b lam : ℝ) :
    ∀ᵐ x ∂gompertzMakehamMeasure η b lam, 0 < x := by
  by_cases h : 0 < η ∧ 0 < b ∧ 0 ≤ lam
  · rcases h with ⟨hη, hb, hlam⟩
    rcases hlam.eq_or_lt with rfl | hlam_pos
    · rw [gompertzMakehamMeasure_zero_makeham]
      exact TauCeti.Probability.ae_pos_gompertzMeasure η b
    · let _ := TauCeti.Probability.isProbabilityMeasure_gompertzMeasure hη hb
      let _ := isProbabilityMeasure_expMeasure hlam_pos
      rw [gompertzMakehamMeasure_of_pos hη hb hlam_pos,
        ae_map_iff (by fun_prop) measurableSet_Ioi]
      have hfst : ∀ᵐ z ∂((TauCeti.Probability.gompertzMeasure η b).prod (expMeasure lam)),
          0 < z.1 :=
        Measure.quasiMeasurePreserving_fst.ae (TauCeti.Probability.ae_pos_gompertzMeasure η b)
      have hsnd : ∀ᵐ z ∂((TauCeti.Probability.gompertzMeasure η b).prod (expMeasure lam)),
          0 < z.2 :=
        Measure.quasiMeasurePreserving_snd.ae (TauCeti.Probability.ae_pos_expMeasure lam)
      filter_upwards [hfst, hsnd] with z hz1 hz2
      exact lt_min hz1 hz2
  · simp [gompertzMakehamMeasure_of_not_valid h]

/-- Every Gompertz–Makeham measure assigns zero mass to `(-∞, 0]`. -/
@[simp]
theorem gompertzMakehamMeasure_Iic_zero (η b lam : ℝ) :
    gompertzMakehamMeasure η b lam (Iic 0) = 0 :=
  measure_mono_null (fun _ hy ↦ not_lt.mpr (mem_Iic.mp hy))
    (ae_iff.mp (ae_pos_gompertzMakehamMeasure η b lam))

/-- Closed-form CDF of `gompertzMakehamMeasure η b lam` on `ℝ` for `0 < η`, `0 < b`, and
`0 ≤ lam`. -/
theorem cdf_gompertzMakehamMeasure_eq (hη : 0 < η) (hb : 0 < b) (hlam : 0 ≤ lam) (x : ℝ) :
    cdf (gompertzMakehamMeasure η b lam) x =
      if x ≤ 0 then 0 else 1 - Real.exp (-η * (Real.exp (b * x) - 1) - lam * x) := by
  rcases hlam.eq_or_lt with rfl | hlam_pos
  · rw [gompertzMakehamMeasure_zero_makeham, TauCeti.Probability.cdf_gompertzMeasure_eq hη hb]
    simp
  · let _ := isProbabilityMeasure_gompertzMakehamMeasure hη hb hlam
    let _ := TauCeti.Probability.isProbabilityMeasure_gompertzMeasure hη hb
    let _ := isProbabilityMeasure_expMeasure hlam_pos
    by_cases hx : x ≤ 0
    · rw [ite_eq_left hx, cdf_eq_real, measureReal_def,
        measure_mono_null (Iic_subset_Iic.mpr hx) (gompertzMakehamMeasure_Iic_zero η b lam),
        ENNReal.toReal_zero]
    · have hx' : 0 < x := not_le.mp hx
      have hpre : (fun z : ℝ × ℝ ↦ min z.1 z.2) ⁻¹' Ioi x = Ioi x ×ˢ Ioi x := by
        ext z
        simp only [mem_preimage, mem_Ioi, mem_prod, lt_min_iff]
      have hsurv : 1 - cdf (gompertzMakehamMeasure η b lam) x =
          Real.exp (-η * (Real.exp (b * x) - 1) - lam * x) := by
        rw [← Measure.measureReal_Ioi_eq_one_sub_cdf, gompertzMakehamMeasure_of_pos hη hb hlam_pos,
          map_measureReal_apply (by fun_prop) measurableSet_Ioi, hpre, measureReal_prod_prod,
          Measure.measureReal_Ioi_eq_one_sub_cdf, Measure.measureReal_Ioi_eq_one_sub_cdf,
          TauCeti.Probability.one_sub_cdf_gompertzMeasure hη hb hx'.le, ← survivalFun_def,
          survivalFun_expMeasure_of_nonneg hlam_pos hx'.le, ← Real.exp_add]
        congr 1
        ring
      rw [ite_eq_right hx]
      linarith

/-- On `(-∞, 0]`, the CDF of a valid Gompertz–Makeham law vanishes. -/
theorem cdf_gompertzMakehamMeasure_of_nonpos (hη : 0 < η) (hb : 0 < b) (hlam : 0 ≤ lam)
    (hx : x ≤ 0) : cdf (gompertzMakehamMeasure η b lam) x = 0 := by
  rw [cdf_gompertzMakehamMeasure_eq hη hb hlam, ite_eq_left hx]

/-- On `(0, ∞)`, the CDF of a valid Gompertz–Makeham law is
`1 - Real.exp (-η * (Real.exp (b * x) - 1) - lam * x)`. -/
theorem cdf_gompertzMakehamMeasure_of_pos (hη : 0 < η) (hb : 0 < b) (hlam : 0 ≤ lam)
    (hx : 0 < x) :
    cdf (gompertzMakehamMeasure η b lam) x =
      1 - Real.exp (-η * (Real.exp (b * x) - 1) - lam * x) := by
  rw [cdf_gompertzMakehamMeasure_eq hη hb hlam, ite_eq_right hx.not_ge]

/-- On `[0, ∞)`, the survival function of a valid Gompertz–Makeham law is
`Real.exp (-η * (Real.exp (b * x) - 1) - lam * x)`. -/
theorem survivalFun_gompertzMakehamMeasure_of_nonneg (hη : 0 < η) (hb : 0 < b) (hlam : 0 ≤ lam)
    (hx : 0 ≤ x) :
    survivalFun (gompertzMakehamMeasure η b lam) x =
      Real.exp (-η * (Real.exp (b * x) - 1) - lam * x) := by
  rw [survivalFun_def, cdf_gompertzMakehamMeasure_eq hη hb hlam]
  split_ifs with h
  · have : x = 0 := le_antisymm h hx
    simp [this]
  · ring

/-- Below `0`, a valid Gompertz–Makeham law has unit survival probability. -/
theorem survivalFun_gompertzMakehamMeasure_of_neg (hη : 0 < η) (hb : 0 < b) (hlam : 0 ≤ lam)
    (hx : x < 0) : survivalFun (gompertzMakehamMeasure η b lam) x = 1 := by
  rw [survivalFun_def, cdf_gompertzMakehamMeasure_of_nonpos hη hb hlam hx.le, sub_zero]

/-- Closed-form survival function of a valid Gompertz–Makeham law on `ℝ`. -/
theorem survivalFun_gompertzMakehamMeasure_eq (hη : 0 < η) (hb : 0 < b) (hlam : 0 ≤ lam) (x : ℝ) :
    survivalFun (gompertzMakehamMeasure η b lam) x =
      if x ≤ 0 then 1 else Real.exp (-η * (Real.exp (b * x) - 1) - lam * x) := by
  split_ifs with hx
  · rcases hx.eq_or_lt with rfl | hx'
    · simpa using survivalFun_gompertzMakehamMeasure_of_nonneg hη hb hlam le_rfl
    · exact survivalFun_gompertzMakehamMeasure_of_neg hη hb hlam hx'
  · exact survivalFun_gompertzMakehamMeasure_of_nonneg hη hb hlam (not_le.mp hx).le

/-- A valid Gompertz–Makeham law has strictly positive survival at every real point. -/
theorem survivalFun_gompertzMakehamMeasure_pos (hη : 0 < η) (hb : 0 < b) (hlam : 0 ≤ lam)
    (x : ℝ) : 0 < survivalFun (gompertzMakehamMeasure η b lam) x := by
  rw [survivalFun_gompertzMakehamMeasure_eq hη hb hlam]
  split_ifs
  · exact zero_lt_one
  · exact Real.exp_pos _

/-- On `[0, ∞)`, the cumulative hazard of a valid Gompertz–Makeham law is
`η * (Real.exp (b * x) - 1) + lam * x`. -/
theorem cumHazardFun_gompertzMakehamMeasure_of_nonneg (hη : 0 < η) (hb : 0 < b) (hlam : 0 ≤ lam)
    (hx : 0 ≤ x) :
    cumHazardFun (gompertzMakehamMeasure η b lam) x = η * (Real.exp (b * x) - 1) + lam * x := by
  rw [cumHazardFun_def, survivalFun_gompertzMakehamMeasure_of_nonneg hη hb hlam hx, Real.log_exp]
  ring

/-- Below `0`, the cumulative hazard of a valid Gompertz–Makeham law vanishes. -/
theorem cumHazardFun_gompertzMakehamMeasure_of_neg (hη : 0 < η) (hb : 0 < b) (hlam : 0 ≤ lam)
    (hx : x < 0) : cumHazardFun (gompertzMakehamMeasure η b lam) x = 0 :=
  cumHazardFun_of_survivalFun_eq_one (survivalFun_gompertzMakehamMeasure_of_neg hη hb hlam hx)

/-! ### 3. Density presentation, atomlessness, and topological support -/

private def gompertzMakehamAuxCDF (η b lam t : ℝ) : ℝ :=
  1 - Real.exp (-η * (Real.exp (b * t) - 1) - lam * t)

private lemma hasDerivAt_gompertzMakehamAuxCDF (hη : 0 < η) (hb : 0 < b) (hlam : 0 ≤ lam)
    {t : ℝ} (ht : 0 < t) :
    HasDerivAt (gompertzMakehamAuxCDF η b lam) (gompertzMakehamPDFReal η b lam t) t := by
  have h1 : HasDerivAt (fun u : ℝ ↦ Real.exp (b * u) - 1) (Real.exp (b * t) * b) t := by
    simpa using (((hasDerivAt_id t).const_mul b).exp).sub_const 1
  have h2 : HasDerivAt (fun u : ℝ ↦ -η * (Real.exp (b * u) - 1) - lam * u)
      (-η * (Real.exp (b * t) * b) - lam) t := by
    simpa using (h1.const_mul (-η)).fun_sub ((hasDerivAt_id t).const_mul lam)
  have h3 := (hasDerivAt_const t (1 : ℝ)).fun_sub h2.exp
  rw [gompertzMakehamPDFReal_of_pos hη hb hlam ht]
  refine h3.congr_deriv ?_
  change 0 - Real.exp (-η * (Real.exp (b * t) - 1) - lam * t) *
    (-η * (Real.exp (b * t) * b) - lam) = _
  ring

private lemma tendsto_gompertzMakehamAuxCDF_atTop (hη : 0 < η) (hb : 0 < b) (hlam : 0 ≤ lam) :
    Tendsto (gompertzMakehamAuxCDF η b lam) atTop (𝓝 1) := by
  have hlin : Tendsto (fun t : ℝ ↦ b * t) atTop atTop :=
    Tendsto.const_mul_atTop hb tendsto_id
  have hexp : Tendsto (fun t : ℝ ↦ Real.exp (b * t) - 1) atTop atTop :=
    (Real.tendsto_exp_atTop.comp hlin).atTop_add tendsto_const_nhds
  have hneg : Tendsto (fun t : ℝ ↦ -η * (Real.exp (b * t) - 1)) atTop atBot :=
    Tendsto.const_mul_atTop_of_neg (neg_lt_zero.mpr hη) hexp
  have hu : Tendsto (fun t : ℝ ↦ -η * (Real.exp (b * t) - 1) - lam * t) atTop atBot := by
    refine tendsto_atBot_mono' atTop ?_ hneg
    filter_upwards [Ici_mem_atTop (0 : ℝ)] with t ht
    have : 0 ≤ lam * t := mul_nonneg hlam ht
    linarith
  have hsub : Tendsto (fun t : ℝ ↦ 1 - Real.exp (-η * (Real.exp (b * t) - 1) - lam * t))
      atTop (𝓝 (1 - 0)) :=
    tendsto_const_nhds.sub (Real.tendsto_exp_atBot.comp hu)
  rw [sub_zero] at hsub
  exact hsub

/-- The real Gompertz–Makeham density is Lebesgue integrable for all parameters. -/
theorem integrable_gompertzMakehamPDFReal (η b lam : ℝ) :
    Integrable (gompertzMakehamPDFReal η b lam) := by
  by_cases hvalid : 0 < η ∧ 0 < b ∧ 0 ≤ lam
  · rcases hvalid with ⟨hη, hb, hlam⟩
    have hcont : ContinuousWithinAt (gompertzMakehamAuxCDF η b lam) (Ici 0) 0 :=
      (Continuous.continuousAt (by unfold gompertzMakehamAuxCDF; fun_prop)).continuousWithinAt
    have hIoi : IntegrableOn (gompertzMakehamPDFReal η b lam) (Ioi 0) :=
      integrableOn_Ioi_deriv_of_nonneg hcont
        (fun t ht ↦ hasDerivAt_gompertzMakehamAuxCDF hη hb hlam ht)
        (fun t _ ↦ gompertzMakehamPDFReal_nonneg η b lam t)
        (tendsto_gompertzMakehamAuxCDF_atTop hη hb hlam)
    refine (integrableOn_iff_integrable_of_support_subset fun y hy ↦ ?_).mp hIoi
    by_contra hy'
    exact hy (gompertzMakehamPDFReal_of_nonpos (not_lt.mp hy') η b lam)
  · have hzero : gompertzMakehamPDFReal η b lam = fun _ ↦ 0 :=
      funext fun z ↦ gompertzMakehamPDFReal_of_not_valid hvalid z
    rw [hzero]
    exact integrable_zero ℝ ℝ volume

/-- For valid parameters and `0 < x`, the integral of `gompertzMakehamPDFReal` on `(0, x]` equals
`1 - Real.exp (-η * (Real.exp (b * x) - 1) - lam * x)`. -/
theorem integral_gompertzMakehamPDFReal_Ioc_zero (hη : 0 < η) (hb : 0 < b) (hlam : 0 ≤ lam)
    (hx : 0 < x) :
    ∫ t in Ioc 0 x, gompertzMakehamPDFReal η b lam t =
      1 - Real.exp (-η * (Real.exp (b * x) - 1) - lam * x) := by
  have hcont : ContinuousOn (gompertzMakehamAuxCDF η b lam) (Icc 0 x) := by
    unfold gompertzMakehamAuxCDF
    fun_prop
  have hderiv : ∀ t ∈ Ioo 0 x,
      HasDerivAt (gompertzMakehamAuxCDF η b lam) (gompertzMakehamPDFReal η b lam t) t :=
    fun t ht ↦ hasDerivAt_gompertzMakehamAuxCDF hη hb hlam ht.1
  have hint : IntervalIntegrable (gompertzMakehamPDFReal η b lam) volume 0 x :=
    (integrable_gompertzMakehamPDFReal η b lam).intervalIntegrable
  rw [← intervalIntegral.integral_of_le hx.le,
    intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hx.le hcont hderiv hint]
  simp [gompertzMakehamAuxCDF]

/-- For valid parameters, `gompertzMakehamPDFReal` integrates to `1` over `ℝ`. -/
theorem integral_gompertzMakehamPDFReal (hη : 0 < η) (hb : 0 < b) (hlam : 0 ≤ lam) :
    ∫ t, gompertzMakehamPDFReal η b lam t = 1 := by
  have hcont : ContinuousWithinAt (gompertzMakehamAuxCDF η b lam) (Ici 0) 0 :=
    (Continuous.continuousAt (by unfold gompertzMakehamAuxCDF; fun_prop)).continuousWithinAt
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := Ioi 0)
      (fun t ht ↦ gompertzMakehamPDFReal_of_nonpos (not_lt.mp ht) η b lam),
    integral_Ioi_of_hasDerivAt_of_nonneg hcont
      (fun t ht ↦ hasDerivAt_gompertzMakehamAuxCDF hη hb hlam ht)
      (fun t _ ↦ gompertzMakehamPDFReal_nonneg η b lam t)
      (tendsto_gompertzMakehamAuxCDF_atTop hη hb hlam)]
  simp [gompertzMakehamAuxCDF]

/-- For valid parameters, `gompertzMakehamPDF` has Lebesgue integral `1`. -/
theorem lintegral_gompertzMakehamPDF_eq_one (hη : 0 < η) (hb : 0 < b) (hlam : 0 ≤ lam) :
    ∫⁻ t, gompertzMakehamPDF η b lam t = 1 := by
  simp_rw [gompertzMakehamPDF_def]
  rw [← ofReal_integral_eq_lintegral_ofReal (integrable_gompertzMakehamPDFReal η b lam)
      (ae_of_all _ fun t ↦ gompertzMakehamPDFReal_nonneg η b lam t),
    integral_gompertzMakehamPDFReal hη hb hlam, ENNReal.ofReal_one]

/-- Every Gompertz–Makeham law is Lebesgue measure weighted by `gompertzMakehamPDF`, at all
parameters. -/
theorem gompertzMakehamMeasure_eq_withDensity (η b lam : ℝ) :
    gompertzMakehamMeasure η b lam = volume.withDensity (gompertzMakehamPDF η b lam) := by
  by_cases h : 0 < η ∧ 0 < b ∧ 0 ≤ lam
  · rcases h with ⟨hη, hb, hlam⟩
    let ν : Measure ℝ := volume.withDensity (gompertzMakehamPDF η b lam)
    have hprobν : IsProbabilityMeasure ν := by
      refine ⟨?_⟩
      rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
        lintegral_gompertzMakehamPDF_eq_one hη hb hlam]
    let _ := isProbabilityMeasure_gompertzMakehamMeasure hη hb hlam
    refine Measure.eq_of_cdf _ _ ?_
    ext x
    have hreal : ∀ {S : Set ℝ}, MeasurableSet S →
        ν.real S = ∫ y in S, gompertzMakehamPDFReal η b lam y := fun hS ↦ by
      rw [show ν = volume.withDensity fun y ↦ ENNReal.ofReal (gompertzMakehamPDFReal η b lam y) from
        rfl]
      exact TauCeti.MeasureTheory.measureReal_withDensity_ofReal
        (ae_of_all _ (gompertzMakehamPDFReal_nonneg η b lam)) hS.nullMeasurableSet
        (integrable_gompertzMakehamPDFReal η b lam).aemeasurable.restrict
    rw [cdf_gompertzMakehamMeasure_eq hη hb hlam, cdf_eq_real, hreal measurableSet_Iic]
    split_ifs with hx
    · exact (integral_eq_zero_of_ae ((ae_restrict_mem measurableSet_Iic).mono fun y hy ↦
        gompertzMakehamPDFReal_of_nonpos (hy.trans hx) η b lam)).symm
    · have hx' : 0 < x := not_le.mp hx
      rw [← Iic_union_Ioc_eq_Iic hx'.le,
        setIntegral_union (Iic_disjoint_Ioc le_rfl) measurableSet_Ioc
          (integrable_gompertzMakehamPDFReal η b lam).integrableOn
          (integrable_gompertzMakehamPDFReal η b lam).integrableOn]
      have hzero : ∫ y in Iic (0 : ℝ), gompertzMakehamPDFReal η b lam y = 0 :=
        integral_eq_zero_of_ae ((ae_restrict_mem measurableSet_Iic).mono fun y hy ↦
          gompertzMakehamPDFReal_of_nonpos hy η b lam)
      rw [hzero, zero_add, integral_gompertzMakehamPDFReal_Ioc_zero hη hb hlam hx']
  · have hz : gompertzMakehamPDF η b lam = 0 :=
      funext fun y ↦ gompertzMakehamPDF_of_not_valid h y
    rw [gompertzMakehamMeasure_of_not_valid h, hz, withDensity_zero]

/-- Every Gompertz–Makeham law is atomless (every singleton has measure zero). -/
instance nullSingletonClass_gompertzMakehamMeasure (η b lam : ℝ) :
    NullSingletonClass (gompertzMakehamMeasure η b lam) := by
  rw [gompertzMakehamMeasure_eq_withDensity]
  infer_instance

/-- At valid parameters, the topological support of `gompertzMakehamMeasure η b lam` is `[0, ∞)`.
-/
@[simp]
theorem support_gompertzMakehamMeasure (hη : 0 < η) (hb : 0 < b) (hlam : 0 ≤ lam) :
    (gompertzMakehamMeasure η b lam).support = Ici 0 := by
  rw [gompertzMakehamMeasure_eq_withDensity,
    Measure.support_withDensity_eq_closure (measurable_gompertzMakehamPDF η b lam) isOpen_Ioi
      (support_gompertzMakehamPDF hη hb hlam), closure_Ioi]

/-- For valid parameters, the CDF of `gompertzMakehamMeasure η b lam` is continuous on `ℝ`. -/
theorem continuous_cdf_gompertzMakehamMeasure (hη : 0 < η) (hb : 0 < b) (hlam : 0 ≤ lam) :
    Continuous (cdf (gompertzMakehamMeasure η b lam)) := by
  let _ := isProbabilityMeasure_gompertzMakehamMeasure hη hb hlam
  exact Measure.continuous_cdf_of_noAtoms (gompertzMakehamMeasure η b lam)

/-- For valid parameters, `survivalFun (gompertzMakehamMeasure η b lam)` is continuous on `ℝ`. -/
theorem continuous_survivalFun_gompertzMakehamMeasure (hη : 0 < η) (hb : 0 < b) (hlam : 0 ≤ lam) :
    Continuous (survivalFun (gompertzMakehamMeasure η b lam)) := by
  let _ := isProbabilityMeasure_gompertzMakehamMeasure hη hb hlam
  exact continuous_survivalFun_of_noAtoms (gompertzMakehamMeasure η b lam)

section Transfer

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- **Integrability transfer.** A function is integrable against `gompertzMakehamMeasure η b lam`
iff its density-weighted version is Lebesgue integrable. -/
theorem integrable_gompertzMakehamMeasure_iff (η b lam : ℝ) {g : ℝ → E} :
    Integrable g (gompertzMakehamMeasure η b lam) ↔
      Integrable (fun y ↦ gompertzMakehamPDFReal η b lam y • g y) := by
  rw [gompertzMakehamMeasure_eq_withDensity, funext (gompertzMakehamPDF_def η b lam)]
  exact TauCeti.MeasureTheory.integrable_withDensity_ofReal_iff
    (measurable_gompertzMakehamPDFReal η b lam).aemeasurable
    (ae_of_all _ (gompertzMakehamPDFReal_nonneg η b lam))

/-- **Integral transfer.** An integral against `gompertzMakehamMeasure η b lam` equals the
density-weighted Lebesgue integral. -/
theorem integral_gompertzMakehamMeasure_eq (η b lam : ℝ) (g : ℝ → E) :
    ∫ y, g y ∂gompertzMakehamMeasure η b lam =
      ∫ y, gompertzMakehamPDFReal η b lam y • g y := by
  rw [gompertzMakehamMeasure_eq_withDensity, funext (gompertzMakehamPDF_def η b lam)]
  exact TauCeti.MeasureTheory.integral_withDensity_ofReal
    (measurable_gompertzMakehamPDFReal η b lam).aemeasurable
    (ae_of_all _ (gompertzMakehamPDFReal_nonneg η b lam)) g

end Transfer

/-- A random variable with Gompertz–Makeham law has a Lebesgue density. -/
theorem hasPDF_of_hasLaw_gompertzMakehamMeasure {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : Ω → ℝ} (hX : HasLaw X (gompertzMakehamMeasure η b lam) P) : HasPDF X P volume :=
  HasLaw.hasPDF
    (by rwa [gompertzMakehamMeasure_eq_withDensity] at hX)
    (measurable_gompertzMakehamPDF η b lam).aemeasurable

/-- The canonical density of a Gompertz–Makeham random variable equals `gompertzMakehamPDF` almost
everywhere. -/
theorem pdf_eq_gompertzMakehamPDF_of_hasLaw_gompertzMakehamMeasure {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {X : Ω → ℝ} (hX : HasLaw X (gompertzMakehamMeasure η b lam) P) :
    pdf X P volume =ᵐ[volume] gompertzMakehamPDF η b lam :=
  HasLaw.pdf_eq
    (by rwa [gompertzMakehamMeasure_eq_withDensity] at hX)
    (measurable_gompertzMakehamPDF η b lam).aemeasurable

/-- The Radon–Nikodym derivative of `gompertzMakehamMeasure η b lam` with respect to Lebesgue
measure is `gompertzMakehamPDF η b lam`. -/
theorem rnDeriv_gompertzMakehamMeasure (η b lam : ℝ) :
    (gompertzMakehamMeasure η b lam).rnDeriv volume =ᵐ[volume] gompertzMakehamPDF η b lam := by
  rw [gompertzMakehamMeasure_eq_withDensity]
  exact Measure.rnDeriv_withDensity volume (measurable_gompertzMakehamPDF η b lam)

/-- The totalized Gompertz–Makeham family is measurable in all three parameters. -/
@[fun_prop]
theorem measurable_gompertzMakehamMeasure :
    Measurable fun p : (ℝ × ℝ) × ℝ ↦ gompertzMakehamMeasure p.1.1 p.1.2 p.2 := by
  simp_rw [gompertzMakehamMeasure_eq_withDensity]
  exact measurable_withDensity (μ := volume) measurable_uncurry_gompertzMakehamPDF

/-! ### 4. Hazard rate, conditional survival, and aging classes -/

/-- Right-hand hazard rate `η * b * Real.exp (b * t) + lam` of `gompertzMakehamMeasure η b lam`
on `[0, ∞)`. -/
theorem hazardRate_gompertzMakehamMeasure (hη : 0 < η) (hb : 0 < b) (hlam : 0 ≤ lam)
    (ht : 0 ≤ t) :
    hazardRate (gompertzMakehamMeasure η b lam) t = η * b * Real.exp (b * t) + lam := by
  have hfun : ∀ u ∈ Ici t, cumHazardFun (gompertzMakehamMeasure η b lam) u =
      η * (Real.exp (b * u) - 1) + lam * u := fun u hu ↦
    cumHazardFun_gompertzMakehamMeasure_of_nonneg hη hb hlam (ht.trans hu)
  have h1 : HasDerivAt (fun u : ℝ ↦ η * (Real.exp (b * u) - 1) + lam * u)
      (η * (Real.exp (b * t) * b) + lam) t := by
    simpa using ((((hasDerivAt_id t).const_mul b).exp.sub_const 1).const_mul η).fun_add
      ((hasDerivAt_id t).const_mul lam)
  rw [hazardRate_def, ((h1.hasDerivWithinAt.congr hfun
    (hfun t (le_rfl : t ∈ Ici t))).derivWithin (uniqueDiffWithinAt_Ici t))]
  ring

/-- Actuarial conditional-survival quotient for `0 < η`, `0 < b`, `0 ≤ lam`, `0 ≤ t`, and
`0 ≤ Δt`: `S(t + Δt) / S(t) = Real.exp (-η * Real.exp (b * t) * (Real.exp (b * Δt) - 1) -
lam * Δt)`. -/
theorem survivalFun_div_gompertzMakehamMeasure (hη : 0 < η) (hb : 0 < b) (hlam : 0 ≤ lam)
    (ht : 0 ≤ t) (hΔ : 0 ≤ Δt) :
    survivalFun (gompertzMakehamMeasure η b lam) (t + Δt) /
        survivalFun (gompertzMakehamMeasure η b lam) t =
      Real.exp (-η * Real.exp (b * t) * (Real.exp (b * Δt) - 1) - lam * Δt) := by
  rw [survivalFun_gompertzMakehamMeasure_of_nonneg hη hb hlam (add_nonneg ht hΔ),
    survivalFun_gompertzMakehamMeasure_of_nonneg hη hb hlam ht, ← Real.exp_sub]
  congr 1
  rw [mul_add, Real.exp_add]
  ring

/-- For fixed `Δt > 0`, the conditional survival probability over `[t, t + Δt]` tends to `0` as
`t → ∞`. -/
theorem tendsto_survivalFun_div_gompertzMakehamMeasure_atTop (hη : 0 < η) (hb : 0 < b)
    (hlam : 0 ≤ lam) (hΔ : 0 < Δt) :
    Tendsto (fun t ↦ survivalFun (gompertzMakehamMeasure η b lam) (t + Δt) /
        survivalFun (gompertzMakehamMeasure η b lam) t) atTop (𝓝 0) := by
  have hev : (fun t ↦ survivalFun (gompertzMakehamMeasure η b lam) (t + Δt) /
        survivalFun (gompertzMakehamMeasure η b lam) t) =ᶠ[atTop]
      fun t ↦ Real.exp (-η * Real.exp (b * t) * (Real.exp (b * Δt) - 1) - lam * Δt) := by
    filter_upwards [Ici_mem_atTop (0 : ℝ)] with t ht
    exact survivalFun_div_gompertzMakehamMeasure hη hb hlam ht hΔ.le
  refine Tendsto.congr' hev.symm ?_
  have hc : 0 < η * (Real.exp (b * Δt) - 1) :=
    mul_pos hη (sub_pos.mpr (one_lt_exp_iff.mpr (mul_pos hb hΔ)))
  have hlin : Tendsto (fun t : ℝ ↦ b * t) atTop atTop :=
    Tendsto.const_mul_atTop hb tendsto_id
  have hexp : Tendsto (fun t : ℝ ↦ Real.exp (b * t)) atTop atTop :=
    Real.tendsto_exp_atTop.comp hlin
  have hmul : Tendsto (fun t : ℝ ↦ -(η * (Real.exp (b * Δt) - 1)) * Real.exp (b * t))
      atTop atBot :=
    Tendsto.const_mul_atTop_of_neg (neg_lt_zero.mpr hc) hexp
  have hu : Tendsto (fun t : ℝ ↦ -η * Real.exp (b * t) * (Real.exp (b * Δt) - 1) - lam * Δt)
      atTop atBot :=
    (hmul.atBot_add (tendsto_const_nhds (x := -(lam * Δt)))).congr fun t ↦ by ring
  exact Real.tendsto_exp_atBot.comp hu

/-- Every valid Gompertz–Makeham distribution has increasing failure rate (`IsIFR`). -/
theorem isIFR_gompertzMakehamMeasure (hη : 0 < η) (hb : 0 < b) (hlam : 0 ≤ lam) :
    IsIFR (gompertzMakehamMeasure η b lam) := by
  rw [isIFR_iff]
  intro s t δ hs hst hδ
  rw [survivalFun_gompertzMakehamMeasure_of_nonneg hη hb hlam (add_nonneg (hs.trans hst) hδ),
    survivalFun_gompertzMakehamMeasure_of_nonneg hη hb hlam hs,
    survivalFun_gompertzMakehamMeasure_of_nonneg hη hb hlam (add_nonneg hs hδ),
    survivalFun_gompertzMakehamMeasure_of_nonneg hη hb hlam (hs.trans hst),
    ← Real.exp_add, ← Real.exp_add, Real.exp_le_exp]
  have hbt : Real.exp (b * s) ≤ Real.exp (b * t) :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hst hb.le)
  have hbδ : 0 ≤ Real.exp (b * δ) - 1 :=
    sub_nonneg.mpr (one_le_exp (mul_nonneg hb.le hδ))
  have hdiff : 0 ≤ η * (Real.exp (b * t) - Real.exp (b * s)) * (Real.exp (b * δ) - 1) :=
    mul_nonneg (mul_nonneg hη.le (sub_nonneg.mpr hbt)) hbδ
  have h1 : Real.exp (b * (s + δ)) = Real.exp (b * s) * Real.exp (b * δ) := by
    rw [mul_add, Real.exp_add]
  have h2 : Real.exp (b * (t + δ)) = Real.exp (b * t) * Real.exp (b * δ) := by
    rw [mul_add, Real.exp_add]
  have hexpand : (-η * (Real.exp (b * (s + δ)) - 1) - lam * (s + δ) +
        (-η * (Real.exp (b * t) - 1) - lam * t)) -
      (-η * (Real.exp (b * (t + δ)) - 1) - lam * (t + δ) +
        (-η * (Real.exp (b * s) - 1) - lam * s)) =
      η * (Real.exp (b * t) - Real.exp (b * s)) * (Real.exp (b * δ) - 1) := by
    rw [h1, h2]
    ring
  linarith

/-- Every valid Gompertz–Makeham distribution has increasing failure rate average (`IsIFRA`). -/
theorem isIFRA_gompertzMakehamMeasure (hη : 0 < η) (hb : 0 < b) (hlam : 0 ≤ lam) :
    IsIFRA (gompertzMakehamMeasure η b lam) := by
  let _ : IsIFR (gompertzMakehamMeasure η b lam) := isIFR_gompertzMakehamMeasure hη hb hlam
  exact isIFRA_of_isIFR
    (by simpa using survivalFun_gompertzMakehamMeasure_of_nonneg hη hb hlam le_rfl)

/-- Every valid Gompertz–Makeham distribution is new-better-than-used (`IsNBU`). -/
theorem isNBU_gompertzMakehamMeasure (hη : 0 < η) (hb : 0 < b) (hlam : 0 ≤ lam) :
    IsNBU (gompertzMakehamMeasure η b lam) := by
  let _ : IsIFR (gompertzMakehamMeasure η b lam) := isIFR_gompertzMakehamMeasure hη hb hlam
  exact isNBU_of_isIFR
    (by simpa using survivalFun_gompertzMakehamMeasure_of_nonneg hη hb hlam le_rfl)

/-! ### 5. Non-vacuity and parameter-sharpness witnesses -/

/-- Non-vacuity witness: there exist strictly positive parameters `(η, b, lam)` (for instance
`(1, 1, 1)`) for which `gompertzMakehamMeasure η b lam` is a probability measure. -/
theorem exists_isProbabilityMeasure_gompertzMakehamMeasure :
    ∃ η b lam : ℝ, 0 < η ∧ 0 < b ∧ 0 < lam ∧
      IsProbabilityMeasure (gompertzMakehamMeasure η b lam) :=
  ⟨1, 1, 1, one_pos, one_pos, one_pos,
    isProbabilityMeasure_gompertzMakehamMeasure one_pos one_pos zero_le_one⟩

/-- Sharpness witness: a negative Makeham parameter (`lam = -1`) fails to yield a probability
measure. -/
theorem not_isProbabilityMeasure_gompertzMakehamMeasure_neg_makeham :
    ¬ IsProbabilityMeasure (gompertzMakehamMeasure 1 1 (-1)) := by
  simp

/-- Sharpness witness: neither zero Gompertz shape (`η = 0`) nor zero Gompertz rate (`b = 0`)
yields a probability measure. -/
theorem not_isProbabilityMeasure_gompertzMakehamMeasure_zero_shape_or_rate :
    ¬ IsProbabilityMeasure (gompertzMakehamMeasure 0 1 1) ∧
      ¬ IsProbabilityMeasure (gompertzMakehamMeasure 1 0 1) := by
  simp

/-- Separation witness: adding a positive Makeham constant (`lam = 1`) strictly increases the
hazard at `t = 0` (`2` vs `1`) and therefore produces a measure distinct from `gompertzMeasure`.
-/
theorem gompertzMakehamMeasure_ne_gompertzMeasure :
    gompertzMakehamMeasure 1 1 1 ≠ TauCeti.Probability.gompertzMeasure 1 1 := by
  intro heq
  have h1 := hazardRate_gompertzMakehamMeasure one_pos one_pos zero_le_one le_rfl
  have h2 := hazardRate_gompertzMeasure one_pos one_pos le_rfl
  rw [heq] at h1
  norm_num at h1 h2
  linarith

end ProbabilityTheory
