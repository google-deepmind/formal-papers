/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Topology.Hyperspace.Fuzzy.SkorokhodMetric
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Topology.MetricSpace.Polish

/-!
# Billingsley Metric on Normal Fuzzy Sets and Polishness of `FuzzySkorokhodSpace`

This module introduces the group `FuzzySet.TimeIsoLip` of bi-Lipschitz order automorphisms of
`unitInterval` equipped with Billingsley's logarithmic-slope norm `logSlopeNorm` and
piecewise-linear interpolation `pwLinearTimeIsoLip`, defines the complete Billingsley metric $d_1$
on `FuzzySet.NormalFuzzySet X` packaged via `FuzzySet.FuzzyBillingsleySpace X`, proves topological
equivalence `FuzzyBillingsleySpace X ≃ₜ FuzzySkorokhodSpace X`, establishes completeness of
`FuzzyBillingsleySpace X` whenever $X$ is complete, deduces `IsCompletelyMetrizableSpace` and
`PolishSpace` for `FuzzySkorokhodSpace X`, and gives a concrete `[Nontrivial]` witness on
$\mathbb{R}$.

All results are proved under standard Lean axioms.

## Main definitions

- `FuzzySet.TimeIsoLip`: bi-Lipschitz order automorphisms of `unitInterval` with `Group`,
  `logSlopeNorm`, and piecewise-linear interpolation `pwLinearTimeIsoLip`.
- `FuzzySet.billingsleyCost`, `FuzzySet.billingsleyDist`: Billingsley transport cost and metric
  $d_1$ on `NormalFuzzySet X`.
- `FuzzySet.FuzzyBillingsleySpace`: wrapper type carrying $d_1$ with `MetricSpace`,
  `equivFuzzySkorokhodSpace`, `equivNormalFuzzySet`, and
  `homeomorphSkorokhod : FuzzyBillingsleySpace X ≃ₜ FuzzySkorokhodSpace X`.

## Main results

- `FuzzySet.TimeIsoLip.logSlopeNorm_nonneg`, `FuzzySet.TimeIsoLip.logSlopeNorm_one`,
  `FuzzySet.TimeIsoLip.logSlopeNorm_inv`, `FuzzySet.TimeIsoLip.logSlopeNorm_mul_le`,
  `FuzzySet.TimeIsoLip.abs_sub_le_exp_logSlopeNorm_sub_one`,
  `FuzzySet.TimeIsoLip.pwLinearTimeIsoLip_apply_node`,
  `FuzzySet.TimeIsoLip.logSlopeNorm_pwLinearTimeIsoLip_le`: norm, deviation, and interpolation
  bounds for `TimeIsoLip`.
- `FuzzySet.billingsleyDist_le_supDist`, `FuzzySet.billingsleyDist_comm`,
  `FuzzySet.billingsleyDist_triangle`, `FuzzySet.eq_of_billingsleyDist_eq_zero`,
  `FuzzySet.skorokhodDist_le_exp_billingsleyDist_sub_one`: metric axioms and comparison $d_0 \le
  \exp(d_1) - 1$.
- `FuzzySet.FuzzyBillingsleySpace.instCompleteSpace`,
  `FuzzySet.FuzzySkorokhodSpace.instIsCompletelyMetrizableSpace`,
  `FuzzySet.FuzzySkorokhodSpace.instPolishSpace`, `FuzzySet.FuzzyBillingsleySpace.instPolishSpace`:
  completeness of `FuzzyBillingsleySpace X` and Polishness of `FuzzySkorokhodSpace X` and
  `FuzzyBillingsleySpace X`.
- `FuzzySet.exists_nontrivial_isCompletelyMetrizable_fuzzySkorokhodSpace`: `[Nontrivial]` Polish
  witness on $\mathbb{R}$.

## References

- P. Billingsley, *Convergence of Probability Measures*, Wiley, 1999,
  doi:10.1002/9780470316962.
- P. Diamond and P. Kloeden, *Metric Spaces of Fuzzy Sets: Theory and Applications*,
  World Scientific, 1994, doi:10.1142/2326.
- S. Y. Joo and Y. K. Kim, *The Skorokhod topology on space of fuzzy numbers*,
  Fuzzy Sets and Systems (2000), doi:10.1016/s0165-0114(98)00185-7.
- H. Huang, *Some properties of Skorokhod metric on fuzzy sets*,
  Fuzzy Sets and Systems (2021), doi:10.1016/j.fss.2021.04.004.
* Illych Alvarez, Antoni López-Martínez, Alfred Peris, *Recurrence in collective dynamics: From
  the hyperspace to fuzzy dynamical systems*, arXiv:2406.15826 (2025) (source licensed under CC
  BY 4.0).
-/

public section

open Set Topology TopologicalSpace Filter Metric

open scoped Topology unitInterval

namespace FuzzySet

/-! ### Part 1: Bi-Lipschitz Time-Change Group `TimeIsoLip` -/

/-- Bi-Lipschitz order automorphisms of `unitInterval` with uniformly bounded logarithmic slopes. -/
structure TimeIsoLip where
  /-- Underlying order automorphism of `unitInterval`. -/
  toOrderIso : unitInterval ≃o unitInterval
  /-- Existence of a uniform bound on logarithmic secant slopes. -/
  exists_abs_log_slope_le : ∃ M : ℝ, ∀ s t : unitInterval, s < t →
    |Real.log (((toOrderIso t : ℝ) - (toOrderIso s : ℝ)) / ((t : ℝ) - (s : ℝ)))| ≤ M

namespace TimeIsoLip

/-- `FunLike` instance coercing `ξ : TimeIsoLip` to `unitInterval → unitInterval`. -/
instance : FunLike TimeIsoLip unitInterval unitInterval where
  coe ξ := ξ.toOrderIso
  coe_injective ξ η h := by
    cases ξ; cases η; congr; exact OrderIso.ext h

/-- Extensionality for `TimeIsoLip`: pointwise equal automorphisms are equal. -/
@[ext] lemma ext {ξ η : TimeIsoLip} (h : ∀ t : unitInterval, ξ t = η t) : ξ = η :=
  DFunLike.ext ξ η h

/-- Coercion of `ξ.toOrderIso` to a function equals `⇑ξ`. -/
@[simp, grind =] lemma coe_toOrderIso (ξ : TimeIsoLip) : ⇑ξ.toOrderIso = ξ := rfl

/-- `TimeIsoLip.toOrderIso` is injective. -/
lemma toOrderIso_injective : Function.Injective toOrderIso :=
  fun _ _ h ↦ ext fun t ↦ congrArg (fun e : unitInterval ≃o unitInterval ↦ e t) h

/-- Every `ξ : TimeIsoLip` is strictly monotone. -/
lemma strictMono (ξ : TimeIsoLip) : StrictMono ξ := ξ.toOrderIso.strictMono

/-- Every `ξ : TimeIsoLip` is monotone. -/
lemma monotone (ξ : TimeIsoLip) : Monotone ξ := ξ.toOrderIso.monotone

private lemma orderIso_zero_eq (ξ : unitInterval ≃o unitInterval) : ξ 0 = 0 :=
  le_antisymm (by simpa using ξ.le_iff_le.mpr (unitInterval.nonneg' (t := ξ.symm 0)))
    unitInterval.nonneg'

private lemma orderIso_one_eq (ξ : unitInterval ≃o unitInterval) : ξ 1 = 1 :=
  le_antisymm unitInterval.le_one'
    (by simpa using ξ.le_iff_le.mpr (unitInterval.le_one' (t := ξ.symm 1)))

/-- Every `ξ : TimeIsoLip` fixes `0`. -/
@[simp, grind =] lemma map_zero (ξ : TimeIsoLip) : ξ 0 = 0 :=
  orderIso_zero_eq ξ.toOrderIso

/-- Every `ξ : TimeIsoLip` fixes `1`. -/
@[simp, grind =] lemma map_one (ξ : TimeIsoLip) : ξ 1 = 1 :=
  orderIso_one_eq ξ.toOrderIso

/-- Group structure on `TimeIsoLip` under composition. -/
noncomputable instance : Group TimeIsoLip where
  one := ⟨OrderIso.refl unitInterval, ⟨0, fun s t hst ↦ by
    have hne : (t : ℝ) - (s : ℝ) ≠ 0 := (sub_pos.mpr (Subtype.coe_lt_coe.mpr hst)).ne'
    simp [div_self hne]⟩⟩
  mul ξ η := ⟨η.toOrderIso.trans ξ.toOrderIso, by
    obtain ⟨M₁, h1⟩ := ξ.exists_abs_log_slope_le
    obtain ⟨M₂, h2⟩ := η.exists_abs_log_slope_le
    refine ⟨M₁ + M₂, fun s t hst ↦ ?_⟩
    have hη := η.toOrderIso.strictMono hst
    have hd : 0 < (t : ℝ) - (s : ℝ) := sub_pos.mpr (Subtype.coe_lt_coe.mpr hst)
    have hm : 0 < (η.toOrderIso t : ℝ) - (η.toOrderIso s : ℝ) :=
      sub_pos.mpr (Subtype.coe_lt_coe.mpr hη)
    have hn : 0 < (ξ.toOrderIso (η.toOrderIso t) : ℝ) -
        (ξ.toOrderIso (η.toOrderIso s) : ℝ) :=
      sub_pos.mpr (Subtype.coe_lt_coe.mpr (ξ.toOrderIso.strictMono hη))
    have h_eq : ((ξ.toOrderIso (η.toOrderIso t) : ℝ) -
          (ξ.toOrderIso (η.toOrderIso s) : ℝ)) / ((t : ℝ) - (s : ℝ)) =
        (((ξ.toOrderIso (η.toOrderIso t) : ℝ) - (ξ.toOrderIso (η.toOrderIso s) : ℝ)) /
          ((η.toOrderIso t : ℝ) - (η.toOrderIso s : ℝ))) *
          (((η.toOrderIso t : ℝ) - (η.toOrderIso s : ℝ)) / ((t : ℝ) - (s : ℝ))) := by
      field_simp [hd.ne', hm.ne']
    change |Real.log (((ξ.toOrderIso (η.toOrderIso t) : ℝ) -
      (ξ.toOrderIso (η.toOrderIso s) : ℝ)) / ((t : ℝ) - (s : ℝ)))| ≤ M₁ + M₂
    rw [h_eq, Real.log_mul (div_pos hn hm).ne' (div_pos hm hd).ne']
    exact (abs_add_le _ _).trans
      (add_le_add (h1 (η.toOrderIso s) (η.toOrderIso t) hη) (h2 s t hst))⟩
  inv ξ := ⟨ξ.toOrderIso.symm, by
    obtain ⟨M, h1⟩ := ξ.exists_abs_log_slope_le
    refine ⟨M, fun s t hst ↦ ?_⟩
    have h_lt : ξ.toOrderIso.symm s < ξ.toOrderIso.symm t := ξ.toOrderIso.symm.strictMono hst
    have h_eq : ((ξ.toOrderIso.symm t : ℝ) - (ξ.toOrderIso.symm s : ℝ)) / ((t : ℝ) - (s : ℝ)) =
        (((ξ.toOrderIso (ξ.toOrderIso.symm t) : ℝ) -
          (ξ.toOrderIso (ξ.toOrderIso.symm s) : ℝ)) /
          ((ξ.toOrderIso.symm t : ℝ) - (ξ.toOrderIso.symm s : ℝ)))⁻¹ := by
      simp only [OrderIso.apply_symm_apply, inv_div]
    change |Real.log (((ξ.toOrderIso.symm t : ℝ) - (ξ.toOrderIso.symm s : ℝ)) /
      ((t : ℝ) - (s : ℝ)))| ≤ M
    rw [h_eq, Real.log_inv, abs_neg]
    exact h1 _ _ h_lt⟩
  mul_assoc _ _ _ := ext fun _ ↦ rfl
  one_mul _ := ext fun _ ↦ rfl
  mul_one _ := ext fun _ ↦ rfl
  inv_mul_cancel ξ := ext fun t ↦ ξ.toOrderIso.symm_apply_apply t

/-- `TimeIsoLip` is inhabited by the identity time-change `1`. -/
noncomputable instance : Inhabited TimeIsoLip := ⟨1⟩

/-- Pointwise evaluation of `(1 : TimeIsoLip)`. -/
@[simp, grind =] lemma one_apply (t : unitInterval) : (1 : TimeIsoLip) t = t := rfl

/-- Pointwise evaluation of `ξ * η`. -/
@[simp, grind =] lemma mul_apply (ξ η : TimeIsoLip) (t : unitInterval) : (ξ * η) t = ξ (η t) := rfl

/-- Underlying `OrderIso` of `(1 : TimeIsoLip)`. -/
@[simp] lemma toOrderIso_one : (1 : TimeIsoLip).toOrderIso = OrderIso.refl unitInterval := rfl

/-- Underlying `OrderIso` of `ξ * η`. -/
@[simp] lemma toOrderIso_mul (ξ η : TimeIsoLip) :
    (ξ * η).toOrderIso = η.toOrderIso.trans ξ.toOrderIso := rfl

/-- Underlying `OrderIso` of `ξ⁻¹`. -/
@[simp] lemma toOrderIso_inv (ξ : TimeIsoLip) : ξ⁻¹.toOrderIso = ξ.toOrderIso.symm := rfl

/-- Cancellation `ξ⁻¹ (ξ t) = t`. -/
@[simp] lemma inv_apply_apply (ξ : TimeIsoLip) (t : unitInterval) : ξ⁻¹ (ξ t) = t :=
  ξ.toOrderIso.symm_apply_apply t

/-- Cancellation `ξ (ξ⁻¹ t) = t`. -/
@[simp] lemma apply_inv_apply (ξ : TimeIsoLip) (t : unitInterval) : ξ (ξ⁻¹ t) = t :=
  ξ.toOrderIso.apply_symm_apply t

/-- Equivalence between `TimeIsoLip` and the subtype of `unitInterval ≃o unitInterval`
with uniformly bounded log-slopes. -/
@[expose] def equivSubtype :
    TimeIsoLip ≃ {ξ : unitInterval ≃o unitInterval // ∃ M : ℝ, ∀ s t : unitInterval, s < t →
      |Real.log (((ξ t : ℝ) - (ξ s : ℝ)) / ((t : ℝ) - (s : ℝ)))| ≤ M} where
  toFun ξ := ⟨ξ.toOrderIso, ξ.exists_abs_log_slope_le⟩
  invFun η := ⟨η.val, η.property⟩
  left_inv _ := rfl
  right_inv _ := rfl

private instance : Nonempty {p : unitInterval × unitInterval // p.1 < p.2} :=
  ⟨⟨(0, 1), zero_lt_one⟩⟩

/-- Billingsley's log-slope norm
`‖ξ‖° = sup_{s < t} |log ((ξ t - ξ s) / (t - s))|` on `TimeIsoLip`. -/
@[expose] noncomputable def logSlopeNorm (ξ : TimeIsoLip) : ℝ :=
  ⨆ p : {p : unitInterval × unitInterval // p.1 < p.2},
    |Real.log (((ξ p.val.2 : ℝ) - (ξ p.val.1 : ℝ)) / ((p.val.2 : ℝ) - (p.val.1 : ℝ)))|

/-- Definitional unfolding of `TimeIsoLip.logSlopeNorm`. -/
lemma logSlopeNorm_def (ξ : TimeIsoLip) :
    logSlopeNorm ξ = ⨆ p : {p : unitInterval × unitInterval // p.1 < p.2},
      |Real.log (((ξ p.val.2 : ℝ) - (ξ p.val.1 : ℝ)) / ((p.val.2 : ℝ) - (p.val.1 : ℝ)))| := rfl

/-- The set of log-slope magnitudes of `ξ : TimeIsoLip` is bounded above. -/
lemma bddAbove_logSlopeNorm (ξ : TimeIsoLip) :
    BddAbove (Set.range fun p : {p : unitInterval × unitInterval // p.1 < p.2} ↦
      |Real.log (((ξ p.val.2 : ℝ) - (ξ p.val.1 : ℝ)) / ((p.val.2 : ℝ) - (p.val.1 : ℝ)))|) := by
  obtain ⟨M, hM⟩ := ξ.exists_abs_log_slope_le
  exact ⟨M, fun _ ⟨p, hp⟩ ↦ hp ▸ hM p.val.1 p.val.2 p.property⟩

/-- `logSlopeNorm ξ` is nonnegative. -/
lemma logSlopeNorm_nonneg (ξ : TimeIsoLip) : 0 ≤ logSlopeNorm ξ :=
  le_ciSup_of_le (bddAbove_logSlopeNorm ξ) ⟨(0, 1), zero_lt_one⟩ (abs_nonneg _)

/-- The identity automorphism has `logSlopeNorm 1 = 0`. -/
@[simp] lemma logSlopeNorm_one : logSlopeNorm 1 = 0 :=
  le_antisymm (ciSup_le fun ⟨⟨_, _⟩, h⟩ ↦ by
    simp [div_self (sub_pos.mpr (Subtype.coe_lt_coe.mpr h)).ne']) (logSlopeNorm_nonneg 1)

/-- Upper bound criterion for `logSlopeNorm`. -/
lemma logSlopeNorm_le {ξ : TimeIsoLip} {M : ℝ}
    (h : ∀ s t : unitInterval, s < t →
      |Real.log (((ξ t : ℝ) - (ξ s : ℝ)) / ((t : ℝ) - (s : ℝ)))| ≤ M) :
    logSlopeNorm ξ ≤ M :=
  ciSup_le fun ⟨⟨s, t⟩, hst⟩ ↦ h s t hst

/-- Each secant log-slope magnitude is bounded above by `logSlopeNorm ξ`. -/
lemma abs_log_slope_le {ξ : TimeIsoLip} {s t : unitInterval} (hst : s < t) :
    |Real.log (((ξ t : ℝ) - (ξ s : ℝ)) / ((t : ℝ) - (s : ℝ)))| ≤ logSlopeNorm ξ :=
  le_ciSup (bddAbove_logSlopeNorm ξ) ⟨(s, t), hst⟩

private lemma logSlopeNorm_inv_le (ξ : TimeIsoLip) : logSlopeNorm ξ⁻¹ ≤ logSlopeNorm ξ :=
  logSlopeNorm_le fun s t hst ↦ by
    rw [show ((ξ⁻¹ t : ℝ) - (ξ⁻¹ s : ℝ)) / ((t : ℝ) - (s : ℝ)) =
      (((ξ (ξ⁻¹ t) : ℝ) - (ξ (ξ⁻¹ s) : ℝ)) / ((ξ⁻¹ t : ℝ) - (ξ⁻¹ s : ℝ)))⁻¹ by
        simp only [apply_inv_apply, inv_div], Real.log_inv, abs_neg]
    exact abs_log_slope_le (ξ⁻¹.strictMono hst)

/-- Invariance of `logSlopeNorm` under group inversion. -/
@[simp] lemma logSlopeNorm_inv (ξ : TimeIsoLip) : logSlopeNorm ξ⁻¹ = logSlopeNorm ξ :=
  le_antisymm (logSlopeNorm_inv_le ξ) (by simpa using logSlopeNorm_inv_le ξ⁻¹)

/-- Subadditivity of `logSlopeNorm` under composition. -/
lemma logSlopeNorm_mul_le (ξ η : TimeIsoLip) :
    logSlopeNorm (ξ * η) ≤ logSlopeNorm ξ + logSlopeNorm η :=
  logSlopeNorm_le fun s t hst ↦ by
    have hη := η.strictMono hst
    have hd : 0 < (t : ℝ) - (s : ℝ) := sub_pos.mpr hst
    have hm : 0 < (η t : ℝ) - (η s : ℝ) := sub_pos.mpr hη
    have hn : 0 < (ξ (η t) : ℝ) - (ξ (η s) : ℝ) := sub_pos.mpr (ξ.strictMono hη)
    have hp : ((ξ (η t) : ℝ) - (ξ (η s) : ℝ)) / ((t : ℝ) - (s : ℝ)) =
        (((ξ (η t) : ℝ) - (ξ (η s) : ℝ)) / ((η t : ℝ) - (η s : ℝ))) *
          (((η t : ℝ) - (η s : ℝ)) / ((t : ℝ) - (s : ℝ))) := by
      field_simp [hd.ne', hm.ne']
    simp_rw [mul_apply]; rw [hp, Real.log_mul (div_pos hn hm).ne' (div_pos hm hd).ne']
    exact (abs_add_le _ _).trans (add_le_add (abs_log_slope_le hη) (abs_log_slope_le hst))

/-- Upper Lipschitz bound for `ξ : TimeIsoLip` with constant `exp (logSlopeNorm ξ)`. -/
lemma slope_le_exp_logSlopeNorm (ξ : TimeIsoLip) {s t : unitInterval} (hst : s < t) :
    ((ξ t : ℝ) - (ξ s : ℝ)) ≤ Real.exp (logSlopeNorm ξ) * ((t : ℝ) - (s : ℝ)) := by
  have hd : 0 < (t : ℝ) - (s : ℝ) := sub_pos.mpr hst
  have hn : 0 < (ξ t : ℝ) - (ξ s : ℝ) := sub_pos.mpr (ξ.strictMono hst)
  have hx := Real.exp_le_exp.mpr (abs_le.mp (abs_log_slope_le (ξ := ξ) hst)).2
  rwa [Real.exp_log (div_pos hn hd), div_le_iff₀ hd] at hx

/-- Lower Lipschitz bound for `ξ : TimeIsoLip` with constant `exp (-logSlopeNorm ξ)`. -/
lemma exp_neg_logSlopeNorm_mul_le_slope (ξ : TimeIsoLip) {s t : unitInterval} (hst : s < t) :
    Real.exp (-logSlopeNorm ξ) * ((t : ℝ) - (s : ℝ)) ≤ (ξ t : ℝ) - (ξ s : ℝ) := by
  have hd : 0 < (t : ℝ) - (s : ℝ) := sub_pos.mpr hst
  have hn : 0 < (ξ t : ℝ) - (ξ s : ℝ) := sub_pos.mpr (ξ.strictMono hst)
  have hx := Real.exp_le_exp.mpr (abs_le.mp (abs_log_slope_le (ξ := ξ) hst)).1
  rwa [Real.exp_log (div_pos hn hd), le_div_iff₀ hd] at hx

/-- Uniform Lipschitz bound `|ξ t - ξ s| ≤ exp (logSlopeNorm ξ) * |t - s|`. -/
lemma abs_sub_apply_le_exp_logSlopeNorm (ξ : TimeIsoLip) (s t : unitInterval) :
    |(ξ t : ℝ) - (ξ s : ℝ)| ≤ Real.exp (logSlopeNorm ξ) * |(t : ℝ) - (s : ℝ)| := by
  rcases lt_trichotomy s t with hlt | rfl | hgt
  · rw [abs_of_nonneg (sub_nonneg.mpr (Subtype.coe_le_coe.mpr (ξ.monotone hlt.le))),
      abs_of_nonneg (sub_nonneg.mpr (Subtype.coe_le_coe.mpr hlt.le))]
    exact slope_le_exp_logSlopeNorm ξ hlt
  · simp
  · rw [abs_sub_comm (ξ t : ℝ), abs_sub_comm (t : ℝ),
      abs_of_nonneg (sub_nonneg.mpr (Subtype.coe_le_coe.mpr (ξ.monotone hgt.le))),
      abs_of_nonneg (sub_nonneg.mpr (Subtype.coe_le_coe.mpr hgt.le))]
    exact slope_le_exp_logSlopeNorm ξ hgt

/-- Uniform deviation bound `|(ξ t : ℝ) - (t : ℝ)| ≤ exp (logSlopeNorm ξ) - 1`. -/
lemma abs_sub_le_exp_logSlopeNorm_sub_one (ξ : TimeIsoLip) (t : unitInterval) :
    |(ξ t : ℝ) - (t : ℝ)| ≤ Real.exp (logSlopeNorm ξ) - 1 := by
  let M := Real.exp (logSlopeNorm ξ)
  have hM : 1 ≤ M := Real.one_le_exp (logSlopeNorm_nonneg ξ)
  rcases eq_or_lt_of_le t.property.1 with ht0 | ht0
  · rw [show t = 0 from Subtype.ext ht0.symm, map_zero]
    simp only [Set.Icc.coe_zero, sub_self, abs_zero]; linarith
  · have hup : (ξ t : ℝ) ≤ M * (t : ℝ) := by
      simpa using slope_le_exp_logSlopeNorm ξ (show (0 : unitInterval) < t from ht0)
    have hlow : (t : ℝ) ≤ M * (ξ t : ℝ) := by
      simpa [logSlopeNorm_inv] using
        slope_le_exp_logSlopeNorm ξ⁻¹ (ξ.strictMono (show (0 : unitInterval) < t from ht0))
    have hp : 0 < M := zero_lt_one.trans_le hM
    have hi : 1 - M⁻¹ ≤ M - 1 := by
      rw [← mul_le_mul_iff_right₀ hp, mul_sub, mul_one, mul_inv_cancel₀ hp.ne']
      nlinarith [sq_nonneg (M - 1)]
    have hlg : M⁻¹ * (t : ℝ) ≤ (ξ t : ℝ) := by rwa [inv_mul_eq_div, div_le_iff₀' hp]
    exact abs_sub_le_iff.mpr ⟨by nlinarith [t.property.2, sub_nonneg.mpr hM], by
      calc (t : ℝ) - (ξ t : ℝ) ≤ (1 - M⁻¹) * (t : ℝ) := by linarith
        _ ≤ (1 - M⁻¹) * 1 :=
          mul_le_mul_of_nonneg_left t.property.2 (sub_nonneg.mpr (inv_le_one_of_one_le₀ hM))
        _ ≤ M - 1 := by linarith⟩

/-- Uniform deviation `timeIsoDist` is bounded by `exp (logSlopeNorm ξ) - 1`. -/
lemma timeIsoDist_le_exp_logSlopeNorm_sub_one (ξ : TimeIsoLip) :
    timeIsoDist ξ.toOrderIso ≤ Real.exp (logSlopeNorm ξ) - 1 :=
  timeIsoDist_le fun t ↦ abs_sub_le_exp_logSlopeNorm_sub_one ξ t

private lemma abs_log_slope_le_of_bds {ξ : unitInterval ≃o unitInterval} {M : ℝ}
    (h1 : ∀ a b : unitInterval, a ≤ b →
      Real.exp (-M) * ((b : ℝ) - (a : ℝ)) ≤ (ξ b : ℝ) - (ξ a : ℝ) ∧
        (ξ b : ℝ) - (ξ a : ℝ) ≤ Real.exp M * ((b : ℝ) - (a : ℝ)))
    {a b : unitInterval} (hab : a < b) :
    |Real.log (((ξ b : ℝ) - (ξ a : ℝ)) / ((b : ℝ) - (a : ℝ)))| ≤ M := by
  have hd : 0 < (b : ℝ) - (a : ℝ) := sub_pos.mpr hab
  have hn : 0 < (ξ b : ℝ) - (ξ a : ℝ) := sub_pos.mpr (ξ.strictMono hab)
  exact abs_le.mpr
    ⟨(Real.log_exp (-M)).symm.trans_le (Real.log_le_log (Real.exp_pos _)
        ((le_div_iff₀ hd).mpr (h1 a b hab.le).1)),
      (Real.log_le_log (div_pos hn hd) ((div_le_iff₀ hd).mpr (h1 a b hab.le).2)).trans_eq
        (Real.log_exp M)⟩

private lemma abs_log_slope_pwLinearOrderIso_le {k : ℕ} {t s : Fin (k + 2) → ℝ}
    (ht0 : t 0 = 0) (ht1 : t (Fin.last (k + 1)) = 1) (ht : StrictMono t)
    (hs0 : s 0 = 0) (hs1 : s (Fin.last (k + 1)) = 1) (hs : StrictMono s) {M : ℝ}
    (hstep : ∀ j : Fin (k + 1),
      |Real.log ((s j.succ - s j.castSucc) / (t j.succ - t j.castSucc))| ≤ M)
    {a b : unitInterval} (hab : a < b) :
    |Real.log (((pwLinearOrderIso ht0 ht1 ht hs0 hs1 hs b : ℝ) -
        (pwLinearOrderIso ht0 ht1 ht hs0 hs1 hs a : ℝ)) / ((b : ℝ) - (a : ℝ)))| ≤ M := by
  let m : Fin (k + 1) → ℝ := fun j ↦ (s j.succ - s j.castSucc) / (t j.succ - t j.castSucc)
  have hm (j : Fin (k + 1)) : 0 < m j :=
    div_pos (sub_pos.mpr (hs j.castSucc_lt_succ)) (sub_pos.mpr (ht j.castSucc_lt_succ))
  have hmin : Real.exp (-M) ≤ Finset.univ.inf' Finset.univ_nonempty m :=
    Finset.le_inf' _ _ fun j _ ↦ by
      have h := Real.exp_le_exp.mpr (abs_le.mp (hstep j)).1
      rwa [Real.exp_log (hm j)] at h
  have hmax : Finset.univ.sup' Finset.univ_nonempty m ≤ Real.exp M :=
    Finset.sup'_le _ _ fun j _ ↦ by
      have h := Real.exp_le_exp.mpr (abs_le.mp (hstep j)).2
      rwa [Real.exp_log (hm j)] at h
  refine abs_log_slope_le_of_bds (fun u v huv ↦ ?_) hab
  have hbd := pwLinearOrderIso_sub_bds ht0 ht1 ht hs0 hs1 hs huv
  have hd : 0 ≤ (v : ℝ) - (u : ℝ) := sub_nonneg.mpr huv
  exact ⟨(mul_le_mul_of_nonneg_right hmin hd).trans hbd.1,
    hbd.2.trans (mul_le_mul_of_nonneg_right hmax hd)⟩

/-- Piecewise-linear `TimeIsoLip` interpolating strictly increasing knots `t` to `s`. -/
@[expose] noncomputable def pwLinearTimeIsoLip {k : ℕ} {t s : Fin (k + 2) → ℝ}
    (ht0 : t 0 = 0) (ht1 : t (Fin.last (k + 1)) = 1) (ht : StrictMono t)
    (hs0 : s 0 = 0) (hs1 : s (Fin.last (k + 1)) = 1) (hs : StrictMono s) : TimeIsoLip where
  toOrderIso := pwLinearOrderIso ht0 ht1 ht hs0 hs1 hs
  exists_abs_log_slope_le := by
    exact ⟨Finset.univ.sup' Finset.univ_nonempty fun j : Fin (k + 1) ↦
        |Real.log ((s j.succ - s j.castSucc) / (t j.succ - t j.castSucc))|,
      fun _ _ hab ↦ abs_log_slope_pwLinearOrderIso_le ht0 ht1 ht hs0 hs1 hs
        (fun j ↦ Finset.le_sup' (fun i : Fin (k + 1) ↦
          |Real.log ((s i.succ - s i.castSucc) / (t i.succ - t i.castSucc))|) (Finset.mem_univ j))
        hab⟩

/-- Underlying order isomorphism of `pwLinearTimeIsoLip`. -/
@[simp, grind =] lemma pwLinearTimeIsoLip_toOrderIso {k : ℕ} {t s : Fin (k + 2) → ℝ}
    (ht0 : t 0 = 0) (ht1 : t (Fin.last (k + 1)) = 1) (ht : StrictMono t)
    (hs0 : s 0 = 0) (hs1 : s (Fin.last (k + 1)) = 1) (hs : StrictMono s) :
    (pwLinearTimeIsoLip ht0 ht1 ht hs0 hs1 hs).toOrderIso =
      pwLinearOrderIso ht0 ht1 ht hs0 hs1 hs := rfl

/-- Node evaluation for `pwLinearTimeIsoLip`: the knot `t i` is mapped to `s i`. -/
lemma pwLinearTimeIsoLip_apply_node {k : ℕ} {t s : Fin (k + 2) → ℝ}
    (ht0 : t 0 = 0) (ht1 : t (Fin.last (k + 1)) = 1) (ht : StrictMono t)
    (hs0 : s 0 = 0) (hs1 : s (Fin.last (k + 1)) = 1) (hs : StrictMono s) (i : Fin (k + 2)) :
    (pwLinearTimeIsoLip ht0 ht1 ht hs0 hs1 hs
      ⟨t i, ht0 ▸ ht.monotone (Fin.zero_le i), ht1 ▸ ht.monotone (Fin.le_last i)⟩ : ℝ) = s i :=
  pwLinearOrderIso_apply_node ht0 ht1 ht hs0 hs1 hs i

/-- Log-slope norm bound for `pwLinearTimeIsoLip` in terms of its knot interval slopes. -/
theorem logSlopeNorm_pwLinearTimeIsoLip_le {k : ℕ} {t s : Fin (k + 2) → ℝ}
    (ht0 : t 0 = 0) (ht1 : t (Fin.last (k + 1)) = 1) (ht : StrictMono t)
    (hs0 : s 0 = 0) (hs1 : s (Fin.last (k + 1)) = 1) (hs : StrictMono s) {M : ℝ}
    (hstep : ∀ j : Fin (k + 1),
      |Real.log ((s j.succ - s j.castSucc) / (t j.succ - t j.castSucc))| ≤ M) :
    logSlopeNorm (pwLinearTimeIsoLip ht0 ht1 ht hs0 hs1 hs) ≤ M :=
  logSlopeNorm_le fun _ _ hab ↦
    abs_log_slope_pwLinearOrderIso_le ht0 ht1 ht hs0 hs1 hs hstep hab

end TimeIsoLip

/-! ### Part 2: Billingsley Metric $d_1$ on `NormalFuzzySet X` -/

section BillingsleyDist
variable {X : Type*} [MetricSpace X]

/-- Billingsley transport cost `max (logSlopeNorm ξ) (supDist u (v.compIso ξ.toOrderIso))`
between `u` and `v` with respect to `ξ : TimeIsoLip`. -/
@[expose] noncomputable def billingsleyCost (u v : NormalFuzzySet X) (ξ : TimeIsoLip) : ℝ :=
  max (TimeIsoLip.logSlopeNorm ξ) (supDist u (v.compIso ξ.toOrderIso))

/-- Definitional unfolding of `billingsleyCost`. -/
lemma billingsleyCost_def (u v : NormalFuzzySet X) (ξ : TimeIsoLip) :
    billingsleyCost u v ξ =
      max (TimeIsoLip.logSlopeNorm ξ) (supDist u (v.compIso ξ.toOrderIso)) := rfl

/-- `billingsleyCost` is nonnegative. -/
lemma billingsleyCost_nonneg (u v : NormalFuzzySet X) (ξ : TimeIsoLip) :
    0 ≤ billingsleyCost u v ξ :=
  le_max_of_le_left (TimeIsoLip.logSlopeNorm_nonneg ξ)

/-- `billingsleyCost` at the identity time change equals `supDist u v`. -/
lemma billingsleyCost_one (u v : NormalFuzzySet X) :
    billingsleyCost u v 1 = supDist u v := by
  simp [billingsleyCost_def, max_eq_right (supDist_nonneg u v)]

/-- Symmetry of `billingsleyCost` under swapping `u`, `v` and inverting `ξ`. -/
lemma billingsleyCost_symm (u v : NormalFuzzySet X) (ξ : TimeIsoLip) :
    billingsleyCost u v ξ = billingsleyCost v u ξ⁻¹ := by
  simp only [billingsleyCost_def, TimeIsoLip.logSlopeNorm_inv, TimeIsoLip.toOrderIso_inv]
  rw [supDist_comm u (v.compIso ξ.toOrderIso)]
  have h_eq : supDist (v.compIso ξ.toOrderIso) u = supDist v (u.compIso ξ.toOrderIso.symm) := by
    calc supDist (v.compIso ξ.toOrderIso) u
        = supDist ((v.compIso ξ.toOrderIso).compIso ξ.toOrderIso.symm)
            (u.compIso ξ.toOrderIso.symm) := (supDist_compIso ξ.toOrderIso.symm _ _).symm
      _ = supDist v (u.compIso ξ.toOrderIso.symm) := by
          rw [NormalFuzzySet.compIso_trans, OrderIso.self_trans_symm, NormalFuzzySet.compIso_refl]
  rw [h_eq]

/-- Triangle inequality for `billingsleyCost` under composition in `TimeIsoLip`. -/
lemma billingsleyCost_trans_le (u v w : NormalFuzzySet X) (ξ₁ ξ₂ : TimeIsoLip) :
    billingsleyCost u w (ξ₁ * ξ₂) ≤ billingsleyCost u v ξ₁ + billingsleyCost v w ξ₂ := by
  refine max_le ?_ ?_
  · exact (TimeIsoLip.logSlopeNorm_mul_le ξ₁ ξ₂).trans
      (add_le_add (le_max_left _ _) (le_max_left _ _))
  · calc supDist u (w.compIso (ξ₁ * ξ₂).toOrderIso)
        = supDist u ((w.compIso ξ₂.toOrderIso).compIso ξ₁.toOrderIso) := by
          rw [TimeIsoLip.toOrderIso_mul, NormalFuzzySet.compIso_trans]
      _ ≤ supDist u (v.compIso ξ₁.toOrderIso) +
          supDist (v.compIso ξ₁.toOrderIso) ((w.compIso ξ₂.toOrderIso).compIso ξ₁.toOrderIso) :=
          supDist_triangle _ _ _
      _ = supDist u (v.compIso ξ₁.toOrderIso) + supDist v (w.compIso ξ₂.toOrderIso) := by
          rw [supDist_compIso]
      _ ≤ billingsleyCost u v ξ₁ + billingsleyCost v w ξ₂ :=
          add_le_add (le_max_right _ _) (le_max_right _ _)

/-- Billingsley metric $d_1(u, v) = \inf_{\xi \in \mathrm{TimeIsoLip}}
\max(\|\xi\|^\circ, d_\infty(u, \xi \circ v))$ on `NormalFuzzySet X`. -/
@[expose] noncomputable def billingsleyDist (u v : NormalFuzzySet X) : ℝ :=
  ⨅ ξ : TimeIsoLip, billingsleyCost u v ξ

/-- Definitional unfolding of `billingsleyDist`. -/
lemma billingsleyDist_def (u v : NormalFuzzySet X) :
    billingsleyDist u v = ⨅ ξ : TimeIsoLip, billingsleyCost u v ξ := rfl

private lemma bddBelow_billingsleyCost (u v : NormalFuzzySet X) :
    BddBelow (Set.range fun ξ : TimeIsoLip ↦ billingsleyCost u v ξ) :=
  ⟨0, Set.forall_mem_range.mpr fun ξ ↦ billingsleyCost_nonneg u v ξ⟩

/-- `billingsleyDist` is nonnegative. -/
lemma billingsleyDist_nonneg (u v : NormalFuzzySet X) : 0 ≤ billingsleyDist u v :=
  le_ciInf fun ξ ↦ billingsleyCost_nonneg u v ξ

/-- The Billingsley metric is bounded above by the supremum metric. -/
lemma billingsleyDist_le_supDist (u v : NormalFuzzySet X) : billingsleyDist u v ≤ supDist u v :=
  (ciInf_le (bddBelow_billingsleyCost u v) 1).trans_eq (billingsleyCost_one u v)

/-- The Billingsley distance from `u` to itself vanishes. -/
@[simp] lemma billingsleyDist_self (u : NormalFuzzySet X) : billingsleyDist u u = 0 :=
  le_antisymm ((billingsleyDist_le_supDist u u).trans_eq (supDist_self u))
    (billingsleyDist_nonneg u u)

/-- Symmetry of `billingsleyDist`. -/
lemma billingsleyDist_comm (u v : NormalFuzzySet X) :
    billingsleyDist u v = billingsleyDist v u := by
  simp only [billingsleyDist_def]
  have h_eq : (fun ξ ↦ billingsleyCost u v ξ) = fun ξ ↦ billingsleyCost v u ξ⁻¹ :=
    funext (billingsleyCost_symm u v)
  rw [h_eq]
  exact Equiv.iInf_congr ⟨Inv.inv, Inv.inv, inv_inv, inv_inv⟩ fun _ ↦ rfl

/-- Triangle inequality for `billingsleyDist`. -/
lemma billingsleyDist_triangle (u v w : NormalFuzzySet X) :
    billingsleyDist u w ≤ billingsleyDist u v + billingsleyDist v w := by
  have h1 (ξ₂ : TimeIsoLip) :
      billingsleyDist u w - billingsleyCost v w ξ₂ ≤ billingsleyDist u v :=
    le_ciInf fun ξ₁ ↦ sub_le_iff_le_add.mpr <|
      (ciInf_le (bddBelow_billingsleyCost u w) (ξ₁ * ξ₂)).trans
        (billingsleyCost_trans_le u v w ξ₁ ξ₂)
  have h2 : billingsleyDist u w - billingsleyDist u v ≤ billingsleyDist v w :=
    le_ciInf fun ξ₂ ↦ by linarith [h1 ξ₂]
  linarith

/-- Comparison between the Skorokhod metric $d_0$ and Billingsley's metric $d_1$:
`skorokhodDist u v ≤ Real.exp (billingsleyDist u v) - 1`. -/
theorem skorokhodDist_le_exp_billingsleyDist_sub_one (u v : NormalFuzzySet X) :
    skorokhodDist u v ≤ Real.exp (billingsleyDist u v) - 1 := by
  have h_log : Real.log (skorokhodDist u v + 1) ≤ billingsleyDist u v := by
    refine le_ciInf fun ξ ↦ ?_
    change Real.log (skorokhodDist u v + 1) ≤ billingsleyCost u v ξ
    have h_cost : skorokhodDist u v ≤ Real.exp (billingsleyCost u v ξ) - 1 := by
      refine (ciInf_le ⟨0, Set.forall_mem_range.mpr (skorokhodCost_nonneg u v)⟩
        ξ.toOrderIso).trans ?_
      refine max_le ?_ ?_
      · exact (TimeIsoLip.timeIsoDist_le_exp_logSlopeNorm_sub_one ξ).trans
          (sub_le_sub_right (Real.exp_le_exp.mpr (le_max_left _ _)) 1)
      · have h_exp : billingsleyCost u v ξ ≤ Real.exp (billingsleyCost u v ξ) - 1 := by
          linarith [Real.add_one_le_exp (billingsleyCost u v ξ)]
        exact (le_max_right _ _).trans h_exp
    have h_pos : 0 < skorokhodDist u v + 1 := by linarith [skorokhodDist_nonneg u v]
    have h_le : skorokhodDist u v + 1 ≤ Real.exp (billingsleyCost u v ξ) := by linarith
    exact (Real.log_le_log h_pos h_le).trans_eq (Real.log_exp _)
  linarith [Real.exp_le_exp.mpr h_log,
    Real.exp_log (show 0 < skorokhodDist u v + 1 by linarith [skorokhodDist_nonneg u v])]

/-- Definiteness of `billingsleyDist`: if `billingsleyDist u v = 0`, then `u = v`. -/
lemma eq_of_billingsleyDist_eq_zero {u v : NormalFuzzySet X} (h : billingsleyDist u v = 0) :
    u = v := by
  apply eq_of_skorokhodDist_eq_zero
  have hle := skorokhodDist_le_exp_billingsleyDist_sub_one u v
  rw [h, Real.exp_zero, sub_self] at hle
  exact le_antisymm hle (skorokhodDist_nonneg u v)

end BillingsleyDist

/-! ### Part 3: `FuzzyBillingsleySpace` and Equivalence with `FuzzySkorokhodSpace` -/

/-- Wrapper type over `NormalFuzzySet X` carrying Billingsley's complete metric $d_1$. -/
structure FuzzyBillingsleySpace (X : Type*) [TopologicalSpace X] where
  /-- Construct a `FuzzyBillingsleySpace X` element from a `NormalFuzzySet X`. -/
  ofNormal ::
  /-- Underlying `NormalFuzzySet X`. -/
  toNormal : NormalFuzzySet X

namespace FuzzyBillingsleySpace

section Basic
variable {X : Type*} [TopologicalSpace X]

/-- `FunLike` instance coercing `u : FuzzyBillingsleySpace X` to `X → unitInterval`. -/
instance : FunLike (FuzzyBillingsleySpace X) X unitInterval where
  coe u := u.toNormal
  coe_injective u v h := by
    cases u; cases v
    exact congrArg ofNormal (DFunLike.coe_injective h)

/-- Extensionality for `FuzzyBillingsleySpace X`: pointwise equal fuzzy sets are equal. -/
@[ext] lemma ext {u v : FuzzyBillingsleySpace X} (h : ∀ x, u x = v x) : u = v :=
  DFunLike.ext u v h

/-- Extracting `toNormal` from `ofNormal u` returns `u`. -/
@[simp] lemma toNormal_ofNormal (u : NormalFuzzySet X) : (ofNormal u).toNormal = u := rfl

/-- Wrapping `u.toNormal` in `ofNormal` returns `u`. -/
@[simp, grind =] lemma ofNormal_toNormal (u : FuzzyBillingsleySpace X) :
    ofNormal u.toNormal = u := rfl

/-- Coercion of `ofNormal u` to `X → unitInterval` equals `⇑u`. -/
lemma coe_ofNormal (u : NormalFuzzySet X) : ⇑(ofNormal u) = u := rfl

/-- Pointwise evaluation of `ofNormal u` equals `u x`. -/
@[simp, grind =] lemma ofNormal_apply (u : NormalFuzzySet X) (x : X) : ofNormal u x = u x := rfl

/-- `FuzzyBillingsleySpace.ofNormal` is injective. -/
lemma ofNormal_injective :
    Function.Injective (ofNormal : NormalFuzzySet X → FuzzyBillingsleySpace X) :=
  fun _ _ h ↦ congrArg toNormal h

/-- `FuzzyBillingsleySpace.toNormal` is injective. -/
lemma toNormal_injective :
    Function.Injective (toNormal : FuzzyBillingsleySpace X → NormalFuzzySet X) :=
  fun u v h ↦ by rw [← ofNormal_toNormal u, ← ofNormal_toNormal v, h]

/-- Equivalence between `FuzzyBillingsleySpace X` and `FuzzySkorokhodSpace X`. -/
@[expose] def equivFuzzySkorokhodSpace : FuzzyBillingsleySpace X ≃ FuzzySkorokhodSpace X where
  toFun u := FuzzySkorokhodSpace.ofNormal u.toNormal
  invFun u := ofNormal u.toNormal
  left_inv _ := rfl
  right_inv _ := rfl

/-- Forward evaluation of `equivFuzzySkorokhodSpace`. -/
@[simp, grind =] lemma equivFuzzySkorokhodSpace_apply (u : FuzzyBillingsleySpace X) :
    equivFuzzySkorokhodSpace u = FuzzySkorokhodSpace.ofNormal u.toNormal := rfl

/-- Inverse evaluation of `equivFuzzySkorokhodSpace`. -/
@[simp, grind =] lemma equivFuzzySkorokhodSpace_symm_apply (u : FuzzySkorokhodSpace X) :
    equivFuzzySkorokhodSpace.symm u = ofNormal u.toNormal := rfl

/-- Equivalence between `FuzzyBillingsleySpace X` and `NormalFuzzySet X`, factored onto
`FuzzySkorokhodSpace.equivNormalFuzzySet` via `equivFuzzySkorokhodSpace`. -/
abbrev equivNormalFuzzySet : FuzzyBillingsleySpace X ≃ NormalFuzzySet X :=
  equivFuzzySkorokhodSpace.trans FuzzySkorokhodSpace.equivNormalFuzzySet

/-- Forward evaluation of `equivNormalFuzzySet`. -/
lemma equivNormalFuzzySet_apply (u : FuzzyBillingsleySpace X) :
    equivNormalFuzzySet u = u.toNormal := rfl

/-- Inverse evaluation of `equivNormalFuzzySet`. -/
lemma equivNormalFuzzySet_symm_apply (u : NormalFuzzySet X) :
    equivNormalFuzzySet.symm u = ofNormal u := rfl

end Basic

section Metric
variable {X : Type*} [MetricSpace X]

/-- `MetricSpace` instance on `FuzzyBillingsleySpace X` induced by `billingsleyDist`. -/
noncomputable instance instMetricSpace : MetricSpace (FuzzyBillingsleySpace X) where
  dist u v := billingsleyDist u.toNormal v.toNormal
  dist_self u := billingsleyDist_self u.toNormal
  dist_comm u v := billingsleyDist_comm u.toNormal v.toNormal
  dist_triangle u v w := billingsleyDist_triangle u.toNormal v.toNormal w.toNormal
  eq_of_dist_eq_zero h := toNormal_injective (eq_of_billingsleyDist_eq_zero h)

/-- The distance on `FuzzyBillingsleySpace X` equals `billingsleyDist u.toNormal v.toNormal`. -/
@[simp, grind =] lemma dist_eq (u v : FuzzyBillingsleySpace X) :
    dist u v = billingsleyDist u.toNormal v.toNormal := rfl

/-- Billingsley distance is bounded above by supremum distance. -/
lemma dist_le_supDist (u v : FuzzyBillingsleySpace X) :
    dist u v ≤ supDist u.toNormal v.toNormal :=
  billingsleyDist_le_supDist u.toNormal v.toNormal

private lemma exists_mem_Ioc_partition {k : ℕ} {α : Fin (k + 2) → unitInterval}
    (hα0 : α 0 = 0) (hα1 : α (Fin.last (k + 1)) = 1)
    {β : unitInterval} (hβ : 0 < β) :
    ∃ i : Fin (k + 1), β ∈ Set.Ioc (α i.castSucc) (α i.succ) := by
  let S : Finset (Fin (k + 1)) := Finset.univ.filter fun i ↦ α i.castSucc < β
  have hS_ne : S.Nonempty := ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa [hα0] using hβ⟩⟩
  let i₀ : Fin (k + 1) := S.max' hS_ne
  refine ⟨i₀, (Finset.mem_filter.mp (S.max'_mem hS_ne)).2, ?_⟩
  rcases eq_or_lt_of_le (Fin.le_last i₀) with hlast | hlt
  · rw [hlast, Fin.succ_last, hα1]; exact unitInterval.le_one'
  · by_contra! hgt
    let i₁ : Fin (k + 1) := ⟨i₀.val + 1, Nat.succ_lt_succ hlt⟩
    have hi1_eq : α i₁.castSucc = α i₀.succ := congrArg α (Fin.ext (by simp [i₁]))
    have hi1 : i₁ ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi1_eq ▸ hgt⟩
    exact Nat.not_succ_le_self i₀.val (Fin.le_iff_val_le_val.mp (Finset.le_max' S _ hi1))

private lemma abs_log_div_le_of_close {a b ε : ℝ} (ha : 0 < a) (hb : 0 < b) (hba : a / 2 ≤ b)
    (hdiff : |b - a| ≤ a * ε / 4) : |Real.log (a / b)| ≤ ε / 2 := by
  have hε : 0 ≤ ε :=
    nonneg_of_mul_nonneg_right (by linarith [(abs_nonneg (b - a)).trans hdiff] : 0 ≤ a * ε) ha
  have h_inv : a / b - 1 ≤ ε / 2 := by
    rw [div_sub_one hb.ne']
    have h1 : a - b ≤ a * ε / 4 := (le_abs_self _).trans (abs_sub_comm a b ▸ hdiff)
    calc (a - b) / b ≤ (a * ε / 4) / (a / 2) := div_le_div₀ (by positivity) h1 (by positivity) hba
      _ = ε / 2 := by field_simp [ha.ne']; ring
  have h_fwd : b / a - 1 ≤ ε / 2 := by
    rw [div_sub_one ha.ne']
    have h1 : b - a ≤ a * ε / 4 := (le_abs_self _).trans hdiff
    calc (b - a) / a ≤ (a * ε / 4) / a := div_le_div_of_nonneg_right h1 ha.le
      _ = ε / 4 := by field_simp [ha.ne']
      _ ≤ ε / 2 := by linarith
  rw [abs_le]
  refine ⟨?_, (Real.log_le_sub_one_of_pos (div_pos ha hb)).trans h_inv⟩
  have hneg := neg_le_neg ((Real.log_le_sub_one_of_pos (div_pos hb ha)).trans h_fwd)
  rwa [← Real.log_inv, inv_div] at hneg

/-- The canonical identity map `FuzzyBillingsleySpace X ≃ₜ FuzzySkorokhodSpace X` is a
homeomorphism: the Billingsley metric $d_1$ and Skorokhod metric $d_0$ induce the same topology. -/
@[expose] noncomputable def homeomorphSkorokhod :
    FuzzyBillingsleySpace X ≃ₜ FuzzySkorokhodSpace X where
  toEquiv := equivFuzzySkorokhodSpace
  continuous_toFun := by
    refine Metric.continuous_iff.mpr fun u ε hε ↦ ⟨Real.log (1 + ε),
      Real.log_pos (by linarith), fun v hvu ↦ ?_⟩
    rw [dist_comm] at hvu ⊢
    change dist (equivFuzzySkorokhodSpace u) (equivFuzzySkorokhodSpace v) < ε
    rw [FuzzySkorokhodSpace.dist_eq, equivFuzzySkorokhodSpace_apply,
      equivFuzzySkorokhodSpace_apply, FuzzySkorokhodSpace.toNormal_ofNormal]
    calc skorokhodDist u.toNormal v.toNormal
        ≤ Real.exp (billingsleyDist u.toNormal v.toNormal) - 1 :=
          skorokhodDist_le_exp_billingsleyDist_sub_one u.toNormal v.toNormal
      _ < Real.exp (Real.log (1 + ε)) - 1 :=
          sub_lt_sub_right (Real.exp_lt_exp.mpr hvu) 1
      _ = ε := by rw [Real.exp_log (by linarith)]; ring
  continuous_invFun := by
    refine Metric.continuous_iff.mpr fun u ε hε ↦ ?_
    -- Step 1: Choose an `ε / 4`-fine level partition of `u` and minimum step size `m`.
    obtain ⟨N, hN, α, hα0, hα1, hα_mono, hα_Ioc, _⟩ :=
      u.toNormal.exists_levelPartition_dist_lt (by positivity : 0 < ε / 4)
    cases N with
    | zero => exact absurd rfl hN.ne'
    | succ k =>
      let m : ℝ := Finset.univ.inf' Finset.univ_nonempty
        fun j : Fin (k + 1) ↦ (α j.succ : ℝ) - (α j.castSucc : ℝ)
      have hm : 0 < m :=
        (Finset.lt_inf'_iff Finset.univ_nonempty).mpr fun j _ ↦
          sub_pos.mpr (hα_mono j.castSucc_lt_succ)
      let δ : ℝ := min (ε / 4) (min (m / 4) (m * ε / 8))
      have hδ : 0 < δ := lt_min (by positivity) (lt_min (by positivity) (by positivity))
      refine ⟨δ, hδ, fun v hvu ↦ ?_⟩
      -- Step 2: From a Skorokhod witness `ξ`, build a piecewise-linear `TimeIsoLip` `μ`.
      rw [dist_comm, FuzzySkorokhodSpace.dist_eq] at hvu
      obtain ⟨ξ, hξ⟩ := exists_lt_of_ciInf_lt hvu
      have hξ_time : timeIsoDist ξ < δ :=
        (le_max_left _ _).trans_lt hξ
      have hξ_sup : supDist u.toNormal (v.toNormal.compIso ξ) < δ :=
        (le_max_right _ _).trans_lt hξ
      let t : Fin (k + 2) → ℝ := fun i ↦ (ξ.symm (α i) : ℝ)
      let s : Fin (k + 2) → ℝ := fun i ↦ (α i : ℝ)
      have ht0 : t 0 = 0 := by simp [t, hα0, TimeIsoLip.orderIso_zero_eq]
      have ht1 : t (Fin.last (k + 1)) = 1 := by
        simp only [t]; rw [Fin.last, hα1, TimeIsoLip.orderIso_one_eq]; rfl
      have ht_mono : StrictMono t := fun i j hij ↦
        Subtype.coe_lt_coe.mpr (ξ.symm.strictMono (hα_mono hij))
      have hs0 : s 0 = 0 := by simp [s, hα0]
      have hs1 : s (Fin.last (k + 1)) = 1 := by
        simp only [s]; rw [Fin.last]; exact congrArg Subtype.val hα1
      have hs_mono : StrictMono s := fun i j hij ↦ Subtype.coe_lt_coe.mpr (hα_mono hij)
      let μ : TimeIsoLip := TimeIsoLip.pwLinearTimeIsoLip ht0 ht1 ht_mono hs0 hs1 hs_mono
      -- Step 3: Bound `logSlopeNorm μ ≤ ε / 2` from the knot distortion estimates.
      have h_log : TimeIsoLip.logSlopeNorm μ ≤ ε / 2 := by
        refine TimeIsoLip.logSlopeNorm_pwLinearTimeIsoLip_le ht0 ht1 ht_mono hs0 hs1 hs_mono
          fun j ↦ ?_
        let a : ℝ := s j.succ - s j.castSucc
        let b : ℝ := t j.succ - t j.castSucc
        have ha : m ≤ a := Finset.inf'_le
          (fun r : Fin (k + 1) ↦ (α r.succ : ℝ) - (α r.castSucc : ℝ)) (Finset.mem_univ j)
        have ha_pos : 0 < a := hm.trans_le ha
        have hb_pos : 0 < b := sub_pos.mpr (ht_mono j.castSucc_lt_succ)
        have h_succ : |(ξ.symm (α j.succ) : ℝ) - (α j.succ : ℝ)| < δ :=
          (abs_sub_le_timeIsoDist ξ.symm (α j.succ)).trans_lt (by rwa [timeIsoDist_symm])
        have h_cast : |(ξ.symm (α j.castSucc) : ℝ) - (α j.castSucc : ℝ)| < δ :=
          (abs_sub_le_timeIsoDist ξ.symm (α j.castSucc)).trans_lt (by rwa [timeIsoDist_symm])
        have hdiff_lt : |b - a| < 2 * δ := by
          have h_eq : b - a = ((ξ.symm (α j.succ) : ℝ) - (α j.succ : ℝ)) -
              ((ξ.symm (α j.castSucc) : ℝ) - (α j.castSucc : ℝ)) := by
            dsimp only [a, b, t, s]; ring
          rw [h_eq]
          exact (abs_sub _ _).trans_lt (by linarith)
        have hδ_m : δ ≤ m / 4 := (min_le_right _ _).trans (min_le_left _ _)
        have hδ_eps : δ ≤ m * ε / 8 := (min_le_right _ _).trans (min_le_right _ _)
        have hba : a / 2 ≤ b := by linarith [(abs_lt.mp hdiff_lt).1]
        have hdiff_le : |b - a| ≤ a * ε / 4 := by
          have hme : m * ε ≤ a * ε := mul_le_mul_of_nonneg_right ha hε.le
          linarith
        exact abs_log_div_le_of_close ha_pos hb_pos hba hdiff_le
      -- Step 4: Bound `supDist u (v.compIso μ) ≤ 3 * ε / 4` via partition-cell preservation.
      have hμ_node (i : Fin (k + 2)) : μ.toOrderIso.symm (α i) = ξ.symm (α i) := by
        refine (μ.toOrderIso.symm_apply_eq).mpr (Subtype.ext ?_)
        have h_node := TimeIsoLip.pwLinearTimeIsoLip_apply_node ht0 ht1 ht_mono hs0 hs1 hs_mono i
        have h_eq : (⟨t i, ht0 ▸ ht_mono.monotone (Fin.zero_le i),
            ht1 ▸ ht_mono.monotone (Fin.le_last i)⟩ : unitInterval) = ξ.symm (α i) :=
          Subtype.ext rfl
        rw [h_eq] at h_node
        exact h_node.symm
      have h_sup : supDist u.toNormal (v.toNormal.compIso μ.toOrderIso) ≤ 3 * ε / 4 := by
        refine supDist_le fun β ↦ ?_
        rw [NormalFuzzySet.levelCompact_compIso]
        by_cases hβ0 : β = 0
        · subst hβ0
          have hv0 : v.toNormal.levelCompact (μ.toOrderIso.symm 0) =
              (v.toNormal.compIso ξ).levelCompact 0 := by
            rw [NormalFuzzySet.levelCompact_compIso,
              TimeIsoLip.orderIso_zero_eq μ.toOrderIso.symm, TimeIsoLip.orderIso_zero_eq ξ.symm]
          rw [hv0]
          linarith [dist_levelCompact_le_supDist u.toNormal (v.toNormal.compIso ξ) 0,
            min_le_left (ε / 4) (min (m / 4) (m * ε / 8))]
        · obtain ⟨i, hβ1, hβ2⟩ :=
            exists_mem_Ioc_partition hα0 hα1 (unitInterval.pos_iff_ne_zero.mpr hβ0)
          let γ : unitInterval := ξ (μ.toOrderIso.symm β)
          have hγ1 : α i.castSucc < γ := by
            rw [← ξ.symm.lt_iff_lt, ξ.symm_apply_apply, ← hμ_node i.castSucc]
            exact μ.toOrderIso.symm.strictMono hβ1
          have hγ2 : γ ≤ α i.succ := by
            rw [← ξ.symm.le_iff_le, ξ.symm_apply_apply, ← hμ_node i.succ]
            exact μ.toOrderIso.symm.monotone hβ2
          have h_v_eq : v.toNormal.levelCompact (μ.toOrderIso.symm β) =
              (v.toNormal.compIso ξ).levelCompact γ := by
            rw [NormalFuzzySet.levelCompact_compIso, ξ.symm_apply_apply]
          rw [h_v_eq]
          have h_uβ := hα_Ioc i β ⟨hβ1, hβ2⟩
          have h_uγ : dist (u.toNormal.levelCompact (α i.succ)) (u.toNormal.levelCompact γ) <
              ε / 4 := by
            rw [dist_comm]; exact hα_Ioc i γ ⟨hγ1, hγ2⟩
          have h_uvγ : dist (u.toNormal.levelCompact γ)
              ((v.toNormal.compIso ξ).levelCompact γ) < ε / 4 :=
            (dist_levelCompact_le_supDist u.toNormal (v.toNormal.compIso ξ) γ).trans_lt
              (hξ_sup.trans_le (min_le_left _ _))
          calc dist (u.toNormal.levelCompact β) ((v.toNormal.compIso ξ).levelCompact γ)
              ≤ dist (u.toNormal.levelCompact β) (u.toNormal.levelCompact (α i.succ)) +
                dist (u.toNormal.levelCompact (α i.succ)) (u.toNormal.levelCompact γ) +
                dist (u.toNormal.levelCompact γ) ((v.toNormal.compIso ξ).levelCompact γ) := by
                  linarith [dist_triangle (u.toNormal.levelCompact β)
                    (u.toNormal.levelCompact (α i.succ)) ((v.toNormal.compIso ξ).levelCompact γ),
                    dist_triangle (u.toNormal.levelCompact (α i.succ))
                    (u.toNormal.levelCompact γ) ((v.toNormal.compIso ξ).levelCompact γ)]
            _ ≤ ε / 4 + ε / 4 + ε / 4 := add_le_add (add_le_add h_uβ.le h_uγ.le) h_uvγ.le
            _ = 3 * ε / 4 := by ring
      rw [dist_comm]
      change dist (equivFuzzySkorokhodSpace.symm u) (equivFuzzySkorokhodSpace.symm v) < ε
      rw [dist_eq, equivFuzzySkorokhodSpace_symm_apply,
        equivFuzzySkorokhodSpace_symm_apply, toNormal_ofNormal, toNormal_ofNormal]
      exact (ciInf_le (bddBelow_billingsleyCost u.toNormal v.toNormal) μ).trans_lt
        (max_lt (h_log.trans_lt (by linarith)) (h_sup.trans_lt (by linarith)))

/-- Forward evaluation of `homeomorphSkorokhod`. -/
@[simp, grind =] lemma homeomorphSkorokhod_apply (u : FuzzyBillingsleySpace X) :
    homeomorphSkorokhod u = FuzzySkorokhodSpace.ofNormal u.toNormal := rfl

/-- Inverse evaluation of `homeomorphSkorokhod`. -/
@[simp, grind =] lemma homeomorphSkorokhod_symm_apply (u : FuzzySkorokhodSpace X) :
    homeomorphSkorokhod.symm u = ofNormal u.toNormal := rfl

/-- The equivalence `equivNormalFuzzySet` factors through `homeomorphSkorokhod` and the canonical
`FuzzySkorokhodSpace.equivNormalFuzzySet`. -/
lemma homeomorphSkorokhod_toEquiv_trans_equivNormalFuzzySet :
    homeomorphSkorokhod.toEquiv.trans FuzzySkorokhodSpace.equivNormalFuzzySet =
      (equivNormalFuzzySet : FuzzyBillingsleySpace X ≃ NormalFuzzySet X) := rfl

end Metric

end FuzzyBillingsleySpace

/-! ### Part 4: Completeness of `FuzzyBillingsleySpace X` and Polishness -/

section Complete

private lemma TimeIsoLip.exists_tendsto_of_bddAbove (f : ℕ → TimeIsoLip) {M : ℝ}
    (hM : ∀ m : ℕ, TimeIsoLip.logSlopeNorm (f m) ≤ M)
    (hcauchy : ∀ t : unitInterval, CauchySeq fun m ↦ (f m t : ℝ)) :
    ∃ μ : TimeIsoLip,
      (∀ t : unitInterval, Tendsto (fun m ↦ (f m t : ℝ)) atTop (𝓝 (μ t : ℝ))) ∧
        TimeIsoLip.logSlopeNorm μ ≤ M := by
  choose g hg using fun t : unitInterval ↦ cauchySeq_tendsto_of_complete (hcauchy t)
  have hg_mem (t : unitInterval) : g t ∈ unitInterval :=
    isClosed_Icc.mem_of_tendsto (hg t) (Eventually.of_forall fun m ↦ (f m t).property)
  let μ0 : unitInterval → unitInterval := fun t ↦ ⟨g t, hg_mem t⟩
  have h_bds (a b : unitInterval) (hab : a ≤ b) :
      Real.exp (-M) * ((b : ℝ) - (a : ℝ)) ≤ (μ0 b : ℝ) - (μ0 a : ℝ) ∧
        (μ0 b : ℝ) - (μ0 a : ℝ) ≤ Real.exp M * ((b : ℝ) - (a : ℝ)) := by
    have h_ev (m : ℕ) :
        Real.exp (-M) * ((b : ℝ) - (a : ℝ)) ≤ (f m b : ℝ) - (f m a : ℝ) ∧
          (f m b : ℝ) - (f m a : ℝ) ≤ Real.exp M * ((b : ℝ) - (a : ℝ)) := by
      rcases eq_or_lt_of_le hab with rfl | hlt
      · simp
      · have hd : 0 ≤ (b : ℝ) - (a : ℝ) := sub_nonneg.mpr (Subtype.coe_le_coe.mpr hab)
        have h_lo := TimeIsoLip.exp_neg_logSlopeNorm_mul_le_slope (f m) hlt
        have h_hi := TimeIsoLip.slope_le_exp_logSlopeNorm (f m) hlt
        exact ⟨(mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (neg_le_neg (hM m))) hd).trans
            h_lo,
          h_hi.trans (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (hM m)) hd)⟩
    have h_tend : Tendsto (fun m ↦ (f m b : ℝ) - (f m a : ℝ)) atTop
        (𝓝 ((μ0 b : ℝ) - (μ0 a : ℝ))) := (hg b).sub (hg a)
    exact ⟨ge_of_tendsto h_tend (Eventually.of_forall fun m ↦ (h_ev m).1),
      le_of_tendsto h_tend (Eventually.of_forall fun m ↦ (h_ev m).2)⟩
  have h_strict : StrictMono μ0 := fun a b hab ↦ by
    change (μ0 a : ℝ) < (μ0 b : ℝ)
    linarith [(h_bds a b hab.le).1,
      mul_pos (Real.exp_pos (-M)) (sub_pos.mpr (Subtype.coe_lt_coe.mpr hab))]
  have h_cont : Continuous μ0 := by
    refine Metric.continuous_iff.mpr fun t ε hε ↦ ?_
    refine ⟨ε / Real.exp M, div_pos hε (Real.exp_pos M), fun s hst ↦ ?_⟩
    change |(μ0 s : ℝ) - (μ0 t : ℝ)| < ε
    have h_lip : |(μ0 s : ℝ) - (μ0 t : ℝ)| ≤ Real.exp M * |(s : ℝ) - (t : ℝ)| := by
      rcases le_total s t with hle | hle
      · rw [abs_sub_comm (μ0 s : ℝ), abs_sub_comm (s : ℝ),
          abs_of_nonneg (sub_nonneg.mpr (Subtype.coe_le_coe.mpr (h_strict.monotone hle))),
          abs_of_nonneg (sub_nonneg.mpr (Subtype.coe_le_coe.mpr hle))]
        exact (h_bds s t hle).2
      · rw [abs_of_nonneg (sub_nonneg.mpr (Subtype.coe_le_coe.mpr (h_strict.monotone hle))),
          abs_of_nonneg (sub_nonneg.mpr (Subtype.coe_le_coe.mpr hle))]
        exact (h_bds t s hle).2
    have h_dist : |(s : ℝ) - (t : ℝ)| < ε / Real.exp M := hst
    calc |(μ0 s : ℝ) - (μ0 t : ℝ)| ≤ Real.exp M * |(s : ℝ) - (t : ℝ)| := h_lip
      _ < Real.exp M * (ε / Real.exp M) := mul_lt_mul_of_pos_left h_dist (Real.exp_pos M)
      _ = ε := mul_div_cancel₀ ε (Real.exp_pos M).ne'
  have h0 : μ0 0 = 0 := Subtype.ext <| tendsto_nhds_unique (hg 0) (by simp)
  have h1 : μ0 1 = 1 := Subtype.ext <| tendsto_nhds_unique (hg 1) (by simp)
  have h_surj : Function.Surjective μ0 := fun y ↦ by
    have hiv : (y : ℝ) ∈ Set.Icc ((μ0 0 : ℝ)) ((μ0 1 : ℝ)) := by simp [h0, h1]
    obtain ⟨x, _, hx⟩ := intermediate_value_Icc (zero_le_one : (0 : unitInterval) ≤ 1)
      (continuous_subtypeVal.comp h_cont).continuousOn hiv
    exact ⟨x, Subtype.ext hx⟩
  let ξ0 : unitInterval ≃o unitInterval :=
    ⟨Equiv.ofBijective μ0 ⟨h_strict.injective, h_surj⟩, h_strict.le_iff_le⟩
  have h_log_bds (s t : unitInterval) (hst : s < t) :
      |Real.log (((ξ0 t : ℝ) - (ξ0 s : ℝ)) / ((t : ℝ) - (s : ℝ)))| ≤ M := by
    have hd : 0 < (t : ℝ) - (s : ℝ) := sub_pos.mpr (Subtype.coe_lt_coe.mpr hst)
    have hn : 0 < (ξ0 t : ℝ) - (ξ0 s : ℝ) :=
      sub_pos.mpr (Subtype.coe_lt_coe.mpr (ξ0.strictMono hst))
    exact abs_le.mpr
      ⟨(Real.log_exp (-M)).symm.trans_le (Real.log_le_log (Real.exp_pos _)
          ((le_div_iff₀ hd).mpr (h_bds s t hst.le).1)),
        (Real.log_le_log (div_pos hn hd) ((div_le_iff₀ hd).mpr (h_bds s t hst.le).2)).trans_eq
          (Real.log_exp M)⟩
  exact ⟨⟨ξ0, ⟨M, h_log_bds⟩⟩, hg, TimeIsoLip.logSlopeNorm_le h_log_bds⟩

private lemma sum_pow_half_le (n m : ℕ) :
    ∑ j ∈ Finset.range m, (1 / 2 : ℝ) ^ (n + j + 1) ≤ (1 / 2 : ℝ) ^ n := by
  have h_sub (k : ℕ) : ∑ j ∈ Finset.range k, (1 / 2 : ℝ) ^ (j + 1) = 1 - (1 / 2 : ℝ) ^ k := by
    induction k with
    | zero => simp
    | succ k ih => rw [Finset.sum_range_succ, ih]; ring
  have h_eq : ∑ j ∈ Finset.range m, (1 / 2 : ℝ) ^ (n + j + 1) =
      (1 / 2 : ℝ) ^ n * ∑ j ∈ Finset.range m, (1 / 2 : ℝ) ^ (j + 1) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [← pow_add]; ring_nf
  rw [h_eq, h_sub]
  nlinarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) n,
    pow_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) m]

private lemma exp_sub_one_le_two_mul {x : ℝ} (hx0 : 0 ≤ x) (hx : x ≤ 1 / 2) :
    Real.exp x - 1 ≤ 2 * x := by
  have h_neg : 1 - x ≤ Real.exp (-x) := by linarith [Real.add_one_le_exp (-x)]
  have h_pos : 0 < 1 - x := by linarith
  have h_inv : Real.exp x ≤ (1 - x)⁻¹ := by
    rw [← inv_inv (Real.exp x), ← Real.exp_neg]
    exact inv_anti₀ h_pos h_neg
  have h_alg : (1 - x)⁻¹ - 1 ≤ 2 * x := by
    rw [sub_le_iff_le_add, inv_le_iff_one_le_mul₀ h_pos]
    nlinarith
  linarith

private noncomputable def prodTail (ξ : ℕ → TimeIsoLip) (n : ℕ) : ℕ → TimeIsoLip
  | 0 => 1
  | m + 1 => prodTail ξ n m * ξ (n + m)

private lemma prodTail_add (ξ : ℕ → TimeIsoLip) (n m : ℕ) :
    prodTail ξ 0 (n + m) = prodTail ξ 0 n * prodTail ξ n m := by
  induction m with
  | zero => simp [prodTail]
  | succ m ih => rw [← add_assoc, prodTail, prodTail, ih, mul_assoc, zero_add]

/-- Completeness of `FuzzyBillingsleySpace X` whenever the underlying metric space `X` is
complete. -/
instance FuzzyBillingsleySpace.instCompleteSpace {X : Type*} [MetricSpace X] [CompleteSpace X] :
    CompleteSpace (FuzzyBillingsleySpace X) := by
  refine Metric.complete_of_cauchySeq_tendsto fun u hu ↦ ?_
  -- Step 1: Extract a geometrically fast Cauchy subsequence `w n = u (φ n)` with `ξ n` witnesses.
  obtain ⟨φ, hφ_mono, hφ_dist⟩ :=
    hu.subseq_mem (V := fun n ↦ {p | dist p.1 p.2 < (1 / 2 : ℝ) ^ (n + 1)})
      (fun n ↦ Metric.dist_mem_uniformity (by positivity))
  let w : ℕ → NormalFuzzySet X := fun n ↦ (u (φ n)).toNormal
  have hw_dist (n : ℕ) : billingsleyDist (w n) (w (n + 1)) < (1 / 2 : ℝ) ^ (n + 1) := by
    rw [← FuzzyBillingsleySpace.dist_eq, dist_comm]; exact hφ_dist n
  have hξ_ex (n : ℕ) : ∃ ξ : TimeIsoLip, billingsleyCost (w n) (w (n + 1)) ξ <
      (1 / 2 : ℝ) ^ (n + 1) := exists_lt_of_ciInf_lt (hw_dist n)
  choose ξ hξ using hξ_ex
  have h_norm (n m : ℕ) : TimeIsoLip.logSlopeNorm (prodTail ξ n m) ≤ (1 / 2 : ℝ) ^ n := by
    have h_sum : TimeIsoLip.logSlopeNorm (prodTail ξ n m) ≤
        ∑ j ∈ Finset.range m, (1 / 2 : ℝ) ^ (n + j + 1) := by
      induction m with
      | zero => simp [prodTail]
      | succ m ih =>
        rw [prodTail, Finset.sum_range_succ]
        have hξ_lt : TimeIsoLip.logSlopeNorm (ξ (n + m)) < (1 / 2 : ℝ) ^ (n + m + 1) :=
          (le_max_left _ _).trans_lt (hξ (n + m))
        exact (TimeIsoLip.logSlopeNorm_mul_le _ _).trans (add_le_add ih hξ_lt.le)
    exact h_sum.trans (sum_pow_half_le n m)
  -- Step 2: Show the reparametrized sequence `z k` converges in `FuzzySupSpace`.
  let z : ℕ → FuzzySupSpace X := fun k ↦
    FuzzySupSpace.ofNormal ((w k).compIso (prodTail ξ 0 k).toOrderIso)
  have hz_cauchy : CauchySeq z := by
    refine cauchySeq_of_le_geometric_two (C := 1) fun k ↦ ?_
    rw [FuzzySupSpace.dist_eq, FuzzySupSpace.toNormal_ofNormal, FuzzySupSpace.toNormal_ofNormal,
      prodTail, zero_add, TimeIsoLip.toOrderIso_mul, ← NormalFuzzySet.compIso_trans,
      supDist_compIso]
    have h_sup : supDist (w k) ((w (k + 1)).compIso (ξ k).toOrderIso) < (1 / 2 : ℝ) ^ (k + 1) :=
      (le_max_right _ _).trans_lt (hξ k)
    calc supDist (w k) ((w (k + 1)).compIso (ξ k).toOrderIso) ≤ (1 / 2 : ℝ) ^ (k + 1) := h_sup.le
      _ = 1 / 2 / 2 ^ k := by
          rw [one_div, inv_pow, pow_succ, div_eq_mul_inv]; ring
  obtain ⟨zLim, hz_lim⟩ := cauchySeq_tendsto_of_complete hz_cauchy
  let wLim : NormalFuzzySet X := zLim.toNormal
  -- Step 3: Extract tail limits `μ n = lim_m prodTail ξ n m` in `TimeIsoLip`.
  have hμ_ex (n : ℕ) : ∃ μ : TimeIsoLip,
      (∀ t : unitInterval, Tendsto (fun m ↦ (prodTail ξ n m t : ℝ)) atTop (𝓝 (μ t : ℝ))) ∧
        TimeIsoLip.logSlopeNorm μ ≤ (1 / 2 : ℝ) ^ n := by
    refine TimeIsoLip.exists_tendsto_of_bddAbove (prodTail ξ n) (h_norm n) fun t ↦ ?_
    refine cauchySeq_of_le_geometric_two (C := 2 * Real.exp 1) fun m ↦ ?_
    rw [Real.dist_eq, abs_sub_comm, prodTail, TimeIsoLip.mul_apply]
    have h_lip := TimeIsoLip.abs_sub_apply_le_exp_logSlopeNorm (prodTail ξ n m) t (ξ (n + m) t)
    have h_exp_bd : Real.exp (TimeIsoLip.logSlopeNorm (prodTail ξ n m)) ≤ Real.exp 1 :=
      Real.exp_le_exp.mpr ((h_norm n m).trans (pow_le_one₀ (by norm_num) (by norm_num)))
    have h_step : |(ξ (n + m) t : ℝ) - (t : ℝ)| ≤ 2 * (1 / 2 : ℝ) ^ (n + m + 1) := by
      have hξ_n : TimeIsoLip.logSlopeNorm (ξ (n + m)) ≤ (1 / 2 : ℝ) ^ (n + m + 1) :=
        ((le_max_left _ _).trans_lt (hξ (n + m))).le
      have h_pow : (1 / 2 : ℝ) ^ (n + m + 1) ≤ 1 / 2 := by
        rw [pow_succ']
        exact mul_le_of_le_one_right (by norm_num) (pow_le_one₀ (by norm_num) (by norm_num))
      calc |(ξ (n + m) t : ℝ) - (t : ℝ)|
          ≤ Real.exp (TimeIsoLip.logSlopeNorm (ξ (n + m))) - 1 :=
            TimeIsoLip.abs_sub_le_exp_logSlopeNorm_sub_one (ξ (n + m)) t
        _ ≤ Real.exp ((1 / 2 : ℝ) ^ (n + m + 1)) - 1 :=
            sub_le_sub_right (Real.exp_le_exp.mpr hξ_n) 1
        _ ≤ 2 * (1 / 2 : ℝ) ^ (n + m + 1) := exp_sub_one_le_two_mul (by positivity) h_pow
    have h_pow_le : (1 / 2 : ℝ) ^ (n + m + 1) ≤ (1 / 2 : ℝ) ^ (m + 1) :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
    calc |(prodTail ξ n m (ξ (n + m) t) : ℝ) - (prodTail ξ n m t : ℝ)|
        ≤ Real.exp (TimeIsoLip.logSlopeNorm (prodTail ξ n m)) *
            |(ξ (n + m) t : ℝ) - (t : ℝ)| := h_lip
      _ ≤ Real.exp 1 * (2 * (1 / 2 : ℝ) ^ (n + m + 1)) :=
          mul_le_mul h_exp_bd h_step (abs_nonneg _) (Real.exp_pos 1).le
      _ ≤ Real.exp 1 * (2 * (1 / 2 : ℝ) ^ (m + 1)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h_pow_le (by norm_num))
            (Real.exp_pos 1).le
      _ = 2 * Real.exp 1 / 2 / 2 ^ m := by
          rw [one_div, inv_pow, pow_succ, div_eq_mul_inv, div_eq_mul_inv]; ring
  choose μ hμ_tend hμ_norm using hμ_ex
  have hμ_rel (n : ℕ) : prodTail ξ 0 n * μ n = μ 0 := by
    ext t
    have h_rhs : Tendsto (fun m ↦ ((prodTail ξ 0 n * prodTail ξ n m) t : ℝ)) atTop
        (𝓝 (((prodTail ξ 0 n * μ n) t : ℝ))) := by
      have h_sub : Tendsto (fun m ↦ prodTail ξ n m t) atTop (𝓝 (μ n t)) :=
        tendsto_subtype_rng.mpr (hμ_tend n t)
      have h_cont : Continuous (fun α : unitInterval ↦ ((prodTail ξ 0 n α : ℝ))) :=
        continuous_subtypeVal.comp (orderIsoContinuous (prodTail ξ 0 n).toOrderIso)
      simpa only [Function.comp_def, TimeIsoLip.mul_apply] using
        (h_cont.continuousAt.tendsto.comp h_sub)
    have h_lhs : Tendsto (fun m ↦ (prodTail ξ 0 (n + m) t : ℝ)) atTop (𝓝 (μ 0 t : ℝ)) := by
      simpa only [Function.comp_def, add_comm] using (hμ_tend 0 t).comp (tendsto_add_atTop_nat n)
    have h_eq : (fun m ↦ ((prodTail ξ 0 n * prodTail ξ n m) t : ℝ)) =
        (fun m ↦ (prodTail ξ 0 (n + m) t : ℝ)) := by
      funext m; rw [prodTail_add]
    exact tendsto_nhds_unique (h_eq ▸ h_rhs) h_lhs
  -- Step 4: Show `u (φ n)` converges in `d₁` to `vLim = (μ 0)⁻¹ ∘ wLim`, hence so does `u`.
  let vLim : NormalFuzzySet X := wLim.compIso (μ 0)⁻¹.toOrderIso
  have h_subseq_tend :
      Tendsto (fun n ↦ u (φ n)) atTop (𝓝 (FuzzyBillingsleySpace.ofNormal vLim)) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨N₁, hN₁⟩ := Metric.tendsto_atTop.mp hz_lim ε hε
    obtain ⟨N₂, hN₂⟩ := (((tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1 / 2 : ℝ))
      (by norm_num) (by norm_num))).eventually (gt_mem_nhds hε)).exists_forall_of_atTop
    refine ⟨max N₁ N₂, fun n hn ↦ ?_⟩
    have hμ_inv : μ n * (μ 0)⁻¹ = (prodTail ξ 0 n)⁻¹ := by
      rw [eq_inv_mul_iff_mul_eq.mpr (hμ_rel n), mul_assoc, mul_inv_cancel, mul_one]
    have h_sup_eq : supDist (w n) (vLim.compIso (μ n).toOrderIso) = dist (z n) zLim := by
      have h_comp : vLim.compIso (μ n).toOrderIso =
          wLim.compIso (prodTail ξ 0 n)⁻¹.toOrderIso := by
        dsimp only [vLim]
        rw [NormalFuzzySet.compIso_trans, ← TimeIsoLip.toOrderIso_mul, hμ_inv]
      rw [h_comp, TimeIsoLip.toOrderIso_inv]
      calc supDist (w n) (wLim.compIso (prodTail ξ 0 n).toOrderIso.symm)
          = supDist ((w n).compIso (prodTail ξ 0 n).toOrderIso)
              ((wLim.compIso (prodTail ξ 0 n).toOrderIso.symm).compIso
                (prodTail ξ 0 n).toOrderIso) :=
            (supDist_compIso (prodTail ξ 0 n).toOrderIso _ _).symm
        _ = supDist ((w n).compIso (prodTail ξ 0 n).toOrderIso) wLim := by
            rw [NormalFuzzySet.compIso_trans, OrderIso.symm_trans_self, NormalFuzzySet.compIso_refl]
        _ = dist (z n) zLim := rfl
    rw [FuzzyBillingsleySpace.dist_eq, FuzzyBillingsleySpace.toNormal_ofNormal]
    refine (ciInf_le (bddBelow_billingsleyCost (w n) vLim) (μ n)).trans_lt ?_
    change max (TimeIsoLip.logSlopeNorm (μ n)) (supDist (w n) (vLim.compIso (μ n).toOrderIso)) < ε
    rw [h_sup_eq]
    exact max_lt ((hμ_norm n).trans_lt (hN₂ n (le_of_max_le_right hn)))
      (hN₁ n (le_of_max_le_left hn))
  exact ⟨FuzzyBillingsleySpace.ofNormal vLim,
    tendsto_nhds_of_cauchySeq_of_subseq hu hφ_mono.tendsto_atTop h_subseq_tend⟩

/-- Complete metrizability of `FuzzySkorokhodSpace X` whenever the underlying metric space `X` is
complete, witnessed via `FuzzyBillingsleySpace.homeomorphSkorokhod`. -/
instance FuzzySkorokhodSpace.instIsCompletelyMetrizableSpace {X : Type*} [MetricSpace X]
    [CompleteSpace X] : TopologicalSpace.IsCompletelyMetrizableSpace (FuzzySkorokhodSpace X) :=
  FuzzyBillingsleySpace.homeomorphSkorokhod.symm.isClosedEmbedding.IsCompletelyMetrizableSpace

/-- Polishness of `FuzzySkorokhodSpace X` whenever `X` is a complete separable metric space. -/
instance FuzzySkorokhodSpace.instPolishSpace {X : Type*} [MetricSpace X] [CompleteSpace X]
    [SeparableSpace X] : PolishSpace (FuzzySkorokhodSpace X) :=
  inferInstance

/-- Separability of `FuzzyBillingsleySpace X` whenever the underlying metric space `X` is
separable. -/
instance FuzzyBillingsleySpace.instSeparableSpace {X : Type*} [MetricSpace X] [SeparableSpace X] :
    SeparableSpace (FuzzyBillingsleySpace X) :=
  FuzzyBillingsleySpace.homeomorphSkorokhod.isClosedEmbedding.isEmbedding.separableSpace

/-- Polishness of `FuzzyBillingsleySpace X` whenever `X` is a complete separable metric space. -/
instance FuzzyBillingsleySpace.instPolishSpace {X : Type*} [MetricSpace X] [CompleteSpace X]
    [SeparableSpace X] : PolishSpace (FuzzyBillingsleySpace X) :=
  inferInstance

end Complete

/-! ### Part 5: Concrete `[Nontrivial]` Witness on `ℝ` -/

section Witnesses

/-- Positive Polish and nontriviality witness on $\mathbb{R}$: `FuzzySkorokhodSpace ℝ` is a
nontrivial Polish space (in particular completely metrizable). -/
theorem exists_nontrivial_isCompletelyMetrizable_fuzzySkorokhodSpace :
    ∃ (X : Type) (_ : MetricSpace X) (_ : Nontrivial X),
      PolishSpace (FuzzySkorokhodSpace X) ∧ Nontrivial (FuzzySkorokhodSpace X) := by
  refine ⟨ℝ, inferInstance, inferInstance, inferInstance,
    ⟨⟨FuzzySkorokhodSpace.ofCompact {(0 : ℝ)}, FuzzySkorokhodSpace.ofCompact {(1 : ℝ)}, ?_⟩⟩⟩
  intro h
  have h01 := TopologicalSpace.NonemptyCompacts.singleton_inj.mp
    (FuzzySkorokhodSpace.ofCompact_injective h)
  norm_num at h01

end Witnesses

end FuzzySet
