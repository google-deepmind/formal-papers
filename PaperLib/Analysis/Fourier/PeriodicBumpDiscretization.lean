module

public import Mathlib.Analysis.Fourier.AddCircle
public import Mathlib.Analysis.Normed.Lp.PiLp

import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts

/-!
# Smooth Compactly-Supported Periodic Bump Discretization on `AddCircle (2 * Real.pi)`

This module constructs an explicit `C^2` periodic bump discretization on the `2π`-periodic additive
circle `AddCircle (2 * Real.pi)` equipped with the normalized Haar probability measure
`AddCircle.haarAddCircle`, establishing both the exact `ℓ_p^M ↔ L_p` norm equivalence and the
quadratic high-frequency Fourier coefficient decay:

1. **Smooth compactly-supported unit bump (`AddCircle.unitBump`)**:
   a `C^2` quintic-Hermite bump on `ℝ` supported in `[1 / 4, 3 / 4]`, nonnegative, bounded by `1`,
   and identically equal to `1` on `[3 / 8, 5 / 8]` (`AddCircle.contDiff_unitBump`,
   `AddCircle.unitBump_half`).
2. **Periodic rescaled bumps and synthesis (`AddCircle.periodicBump`,
   `AddCircle.periodicBumpSynthesis`)**:
   for `M ≥ 1` and `j : Fin M`, `AddCircle.periodicBump M j` is supported in the image of
   `[2π j / M + π / (2 M), 2π j / M + 3π / (2 M)]` with pairwise disjoint supports
   (`AddCircle.periodicBump_disjoint`). The synthesis operator `AddCircle.periodicBumpSynthesis M c`
   satisfies the exact `ℓ_p^M ↔ L_p` norm identity `AddCircle.eLpNorm_periodicBumpSynthesis` and
   uniform two-sided norm equivalence `AddCircle.eLpNorm_periodicBumpSynthesis_bounds`.
3. **Quadratic Fourier coefficient decay (`AddCircle.fourierCoeff_periodicBump_bound`,
   `AddCircle.fourierCoeff_periodicBumpSynthesis_bound`)**:
   two integrations by parts on `[0, 2π]` yield
   `‖fourierCoeff (periodicBump M j) k‖ ≤ 120 * M⁻¹ * min 1 ((M / |k|) ^ 2)` for `k ≠ 0`, and
   Hölder's inequality gives the corresponding `ℓ_p^M` synthesis bound.

All proofs use standard Lean axioms.

## References

* Alexander Kushpel, *Optimal linear approximation and isometric extensions*, arXiv:2402.05475
  (2024) (source licensed under CC0 1.0).
-/

public section

noncomputable section

open Filter MeasureTheory Metric Set Topology
open scoped ENNReal NNReal

namespace AddCircle

local instance instFactPosTwoPiPeriodicBump : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩

private def quinticHermite (u : ℝ) : ℝ := 6 * u ^ 5 - 15 * u ^ 4 + 10 * u ^ 3

private def quinticHermiteDeriv (u : ℝ) : ℝ := 30 * u ^ 4 - 60 * u ^ 3 + 30 * u ^ 2

private def quinticHermiteDeriv2 (u : ℝ) : ℝ := 120 * u ^ 3 - 180 * u ^ 2 + 60 * u

private lemma hasDerivAt_quinticHermite (u : ℝ) :
    HasDerivAt quinticHermite (quinticHermiteDeriv u) u := by
  convert (((hasDerivAt_pow 5 u).const_mul (6 : ℝ)).sub
    ((hasDerivAt_pow 4 u).const_mul (15 : ℝ))).add
    ((hasDerivAt_pow 3 u).const_mul (10 : ℝ)) using 1
  · ext y; simp [quinticHermite]
  · unfold quinticHermiteDeriv; ring

private lemma hasDerivAt_quinticHermiteDeriv (u : ℝ) :
    HasDerivAt quinticHermiteDeriv (quinticHermiteDeriv2 u) u := by
  convert (((hasDerivAt_pow 4 u).const_mul (30 : ℝ)).sub
    ((hasDerivAt_pow 3 u).const_mul (60 : ℝ))).add
    ((hasDerivAt_pow 2 u).const_mul (30 : ℝ)) using 1
  · ext y; simp [quinticHermiteDeriv]
  · unfold quinticHermiteDeriv2; ring

private lemma quinticHermite_nonneg {u : ℝ} (hu₀ : 0 ≤ u) : 0 ≤ quinticHermite u := by
  rw [show quinticHermite u = u ^ 3 * (6 * u ^ 2 - 15 * u + 10) by unfold quinticHermite; ring]
  exact mul_nonneg (pow_nonneg hu₀ 3) (by nlinarith [sq_nonneg (u - 5 / 4)])

private lemma quinticHermite_le_one {u : ℝ} (hu₁ : u ≤ 1) : quinticHermite u ≤ 1 := by
  have hnn : 0 ≤ (1 - u) ^ 3 * (6 * (1 - u) ^ 2 - 15 * (1 - u) + 10) :=
    mul_nonneg (pow_nonneg (sub_nonneg.mpr hu₁) 3) (by nlinarith [sq_nonneg ((1 - u) - 5 / 4)])
  unfold quinticHermite; linarith

private lemma abs_quinticHermiteDeriv2_le {u : ℝ} (hu₀ : 0 ≤ u) (hu₁ : u ≤ 1) :
    |quinticHermiteDeriv2 u| ≤ 15 := by
  rw [show quinticHermiteDeriv2 u = 60 * (u * (1 - u)) * (1 - 2 * u) by
      unfold quinticHermiteDeriv2; ring,
    abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 60),
    abs_of_nonneg (mul_nonneg hu₀ (sub_nonneg.mpr hu₁))]
  have h1 : u * (1 - u) ≤ 1 / 4 := by nlinarith [sq_nonneg (u - 1 / 2)]
  have h2 : |1 - 2 * u| ≤ 1 := abs_le.mpr ⟨by linarith, by linarith⟩
  calc (60 : ℝ) * (u * (1 - u)) * |1 - 2 * u| ≤ 60 * (1 / 4) * 1 := by gcongr
    _ = 15 := by norm_num

private lemma hasDerivAt_if_le {f₀ f₁ d₀ d₁ : ℝ → ℝ} {c : ℝ}
    (hd₀ : ∀ t, HasDerivAt f₀ (d₀ t) t) (hd₁ : ∀ t, HasDerivAt f₁ (d₁ t) t)
    (hm : f₀ c = f₁ c) (hdm : d₀ c = d₁ c) (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ if s ≤ c then f₀ s else f₁ s)
      (if t ≤ c then d₀ t else d₁ t) t := by
  by_cases h1 : t < c
  · rw [ite_eq_left_iff.mpr (fun h ↦ False.elim (h h1.le))]
    exact (hd₀ t).congr_of_eventuallyEq (by
      filter_upwards [Iio_mem_nhds h1] with s hs
      exact ite_eq_left_iff.mpr (fun h ↦ False.elim (h hs.le)))
  push Not at h1; rcases h1.eq_or_lt with rfl | h1'
  · rw [ite_eq_left_iff.mpr (fun h ↦ False.elim (h le_rfl))]
    have hleft : HasDerivWithinAt (fun s ↦ if s ≤ c then f₀ s else f₁ s) (d₀ c) (Set.Iic c) c :=
      (hd₀ c).hasDerivWithinAt.congr (fun s hs ↦ ite_eq_left_iff.mpr (fun h ↦ False.elim (h hs)))
        (ite_eq_left_iff.mpr (fun h ↦ False.elim (h le_rfl)))
    have hright : HasDerivWithinAt (fun s ↦ if s ≤ c then f₀ s else f₁ s) (d₀ c) (Set.Ici c) c := by
      rw [hdm]
      refine (hd₁ c).hasDerivWithinAt.congr (fun s hs ↦ ?_)
        (by rw [ite_eq_left_iff.mpr (fun h ↦ False.elim (h le_rfl)), hm])
      rcases (Set.mem_Ici.mp hs).eq_or_lt with rfl | hlt
      · rw [ite_eq_left_iff.mpr (fun h ↦ False.elim (h le_rfl)), hm]
      · exact ite_eq_right_iff.mpr (fun h ↦ False.elim (not_le.mpr hlt h))
    simpa using hleft.union hright
  · rw [ite_eq_right_iff.mpr (fun h ↦ False.elim (not_le.mpr h1' h))]
    exact (hd₁ t).congr_of_eventuallyEq (by
      filter_upwards [Ioi_mem_nhds h1'] with s hs
      exact ite_eq_right_iff.mpr (fun h ↦ False.elim (not_le.mpr hs h)))

private def stepRamp (t : ℝ) : ℝ :=
  if t ≤ 1 / 4 then 0 else if t ≤ 3 / 8 then quinticHermite (8 * (t - 1 / 4)) else 1

private def stepRampDeriv (t : ℝ) : ℝ :=
  if t ≤ 1 / 4 then 0 else if t ≤ 3 / 8 then 8 * quinticHermiteDeriv (8 * (t - 1 / 4)) else 0

private def stepRampDeriv2 (t : ℝ) : ℝ :=
  if t ≤ 1 / 4 then 0 else if t ≤ 3 / 8 then 64 * quinticHermiteDeriv2 (8 * (t - 1 / 4)) else 0

private lemma stepRamp_of_le {t : ℝ} (ht : t ≤ 1 / 4) : stepRamp t = 0 :=
  ite_eq_left_iff.mpr fun h ↦ False.elim (h ht)

private lemma stepRamp_of_ge {t : ℝ} (ht : 3 / 8 ≤ t) : stepRamp t = 1 := by
  dsimp only [stepRamp]; split_ifs with h1 h2
  · linarith
  · rw [le_antisymm h2 ht]; dsimp only [quinticHermite]; norm_num
  · rfl

private lemma stepRampDeriv_of_le {t : ℝ} (ht : t ≤ 1 / 4) : stepRampDeriv t = 0 :=
  ite_eq_left_iff.mpr fun h ↦ False.elim (h ht)

private lemma stepRampDeriv_of_ge {t : ℝ} (ht : 3 / 8 ≤ t) : stepRampDeriv t = 0 := by
  dsimp only [stepRampDeriv]; split_ifs with h1 h2
  · linarith
  · rw [le_antisymm h2 ht]; dsimp only [quinticHermiteDeriv]; norm_num
  · rfl

private lemma stepRampDeriv2_of_le {t : ℝ} (ht : t ≤ 1 / 4) : stepRampDeriv2 t = 0 :=
  ite_eq_left_iff.mpr fun h ↦ False.elim (h ht)

private lemma stepRampDeriv2_of_ge {t : ℝ} (ht : 3 / 8 ≤ t) : stepRampDeriv2 t = 0 := by
  dsimp only [stepRampDeriv2]; split_ifs with h1 h2
  · linarith
  · rw [le_antisymm h2 ht]; dsimp only [quinticHermiteDeriv2]; norm_num
  · rfl

private lemma stepRamp_bounds (t : ℝ) : 0 ≤ stepRamp t ∧ stepRamp t ≤ 1 := by
  dsimp only [stepRamp]; split_ifs with h1 h2
  · exact ⟨le_rfl, zero_le_one⟩
  · exact ⟨quinticHermite_nonneg (by linarith), quinticHermite_le_one (by linarith)⟩
  · exact ⟨zero_le_one, le_rfl⟩

private lemma hasDerivAt_stepRamp (t : ℝ) : HasDerivAt stepRamp (stepRampDeriv t) t := by
  have hd1 (s : ℝ) : HasDerivAt (fun x ↦ quinticHermite (8 * (x - 1 / 4)))
      (8 * quinticHermiteDeriv (8 * (s - 1 / 4))) s := by
    have hlin : HasDerivAt (fun x : ℝ ↦ 8 * (x - 1 / 4)) 8 s := by
      simpa using ((hasDerivAt_id s).sub_const (1 / 4 : ℝ)).const_mul 8
    convert (hasDerivAt_quinticHermite (8 * (s - 1 / 4))).comp s hlin using 1
    · rfl
    · ring
  exact hasDerivAt_if_le (fun s ↦ hasDerivAt_const s 0)
    (hasDerivAt_if_le hd1 (fun s ↦ hasDerivAt_const s (1 : ℝ))
      (by dsimp only [quinticHermite]; norm_num) (by dsimp only [quinticHermiteDeriv]; norm_num))
    (by
      rw [ite_eq_left_iff.mpr (fun h ↦ False.elim (h (by norm_num)))]
      dsimp [quinticHermite]; norm_num)
    (by
      rw [ite_eq_left_iff.mpr (fun h ↦ False.elim (h (by norm_num)))]
      dsimp [quinticHermiteDeriv]; norm_num) t

private lemma hasDerivAt_stepRampDeriv (t : ℝ) : HasDerivAt stepRampDeriv (stepRampDeriv2 t) t := by
  have hd1 (s : ℝ) : HasDerivAt (fun x ↦ 8 * quinticHermiteDeriv (8 * (x - 1 / 4)))
      (64 * quinticHermiteDeriv2 (8 * (s - 1 / 4))) s := by
    have hlin : HasDerivAt (fun x : ℝ ↦ 8 * (x - 1 / 4)) 8 s := by
      simpa using ((hasDerivAt_id s).sub_const (1 / 4 : ℝ)).const_mul 8
    have hc : HasDerivAt (fun x : ℝ ↦ quinticHermiteDeriv (8 * (x - 1 / 4)))
        (quinticHermiteDeriv2 (8 * (s - 1 / 4)) * 8) s := by
      simpa [Function.comp_def] using (hasDerivAt_quinticHermiteDeriv (8 * (s - 1 / 4))).comp s hlin
    convert hc.const_mul 8 using 1; ring
  exact hasDerivAt_if_le (fun s ↦ hasDerivAt_const s 0)
    (hasDerivAt_if_le hd1 (fun s ↦ hasDerivAt_const s 0)
      (by dsimp only [quinticHermiteDeriv]; norm_num)
      (by dsimp only [quinticHermiteDeriv2]; norm_num))
    (by
      rw [ite_eq_left_iff.mpr (fun h ↦ False.elim (h (by norm_num)))]
      dsimp [quinticHermiteDeriv]; norm_num)
    (by
      rw [ite_eq_left_iff.mpr (fun h ↦ False.elim (h (by norm_num)))]
      dsimp [quinticHermiteDeriv2]; norm_num) t

private lemma continuous_stepRampDeriv2 : Continuous stepRampDeriv2 := by
  have hc1 : Continuous fun x : ℝ ↦ 64 * quinticHermiteDeriv2 (8 * (x - 1 / 4)) := by
    unfold quinticHermiteDeriv2; fun_prop
  refine continuous_const.if_le
    (hc1.if_le continuous_const continuous_id continuous_const (fun x hx ↦ by
      rw [hx]; dsimp [quinticHermiteDeriv2]; norm_num))
    continuous_id continuous_const fun x hx ↦ ?_
  rw [hx, ite_eq_left_iff.mpr (fun h ↦ False.elim (h (by norm_num)))]
  dsimp [quinticHermiteDeriv2]; norm_num

private lemma contDiff_stepRamp : ContDiff ℝ 2 stepRamp := by
  rw [show (2 : WithTop ℕ∞) = (1 : WithTop ℕ∞) + 1 by norm_num, contDiff_succ_iff_deriv]
  refine ⟨fun t ↦ (hasDerivAt_stepRamp t).differentiableAt, fun h ↦ by simp at h, ?_⟩
  rw [show deriv stepRamp = stepRampDeriv from funext fun t ↦ (hasDerivAt_stepRamp t).deriv,
    show (1 : WithTop ℕ∞) = (0 : WithTop ℕ∞) + 1 by norm_num, contDiff_succ_iff_deriv]
  refine ⟨fun t ↦ (hasDerivAt_stepRampDeriv t).differentiableAt, fun h ↦ by simp at h, ?_⟩
  rw [show deriv stepRampDeriv = stepRampDeriv2 from
      funext fun t ↦ (hasDerivAt_stepRampDeriv t).deriv, contDiff_zero]
  exact continuous_stepRampDeriv2

/-- Explicit `C^2` quintic-Hermite **unit bump function** on `ℝ`, supported in `[1/4, 3/4]` and
identically `1` on `[3/8, 5/8]`. -/
def unitBump (t : ℝ) : ℝ :=
  if t ≤ 1 / 4 then 0
  else if t ≤ 3 / 8 then
    6 * (8 * (t - 1 / 4)) ^ 5 - 15 * (8 * (t - 1 / 4)) ^ 4 + 10 * (8 * (t - 1 / 4)) ^ 3
  else if t ≤ 5 / 8 then 1
  else if t ≤ 3 / 4 then
    6 * (8 * (3 / 4 - t)) ^ 5 - 15 * (8 * (3 / 4 - t)) ^ 4 + 10 * (8 * (3 / 4 - t)) ^ 3
  else 0

/-- Definitional formula for `AddCircle.unitBump`. -/
theorem unitBump_def :
    unitBump = fun t ↦
      if t ≤ 1 / 4 then 0
      else if t ≤ 3 / 8 then
        6 * (8 * (t - 1 / 4)) ^ 5 - 15 * (8 * (t - 1 / 4)) ^ 4 + 10 * (8 * (t - 1 / 4)) ^ 3
      else if t ≤ 5 / 8 then 1
      else if t ≤ 3 / 4 then
        6 * (8 * (3 / 4 - t)) ^ 5 - 15 * (8 * (3 / 4 - t)) ^ 4 + 10 * (8 * (3 / 4 - t)) ^ 3
      else 0 := by ext t; rw [unitBump]

private lemma unitBump_eq_stepRamp_mul (t : ℝ) : unitBump t = stepRamp t * stepRamp (1 - t) := by
  by_cases h1 : t ≤ 1 / 4
  · rw [unitBump, ite_eq_left_iff.mpr (fun h ↦ False.elim (h h1)), stepRamp_of_le h1, zero_mul]
  push Not at h1
  by_cases h2 : t ≤ 3 / 8
  · rw [show unitBump t = quinticHermite (8 * (t - 1 / 4)) by
        dsimp only [unitBump, quinticHermite]; split_ifs <;> linarith,
      show stepRamp t = quinticHermite (8 * (t - 1 / 4)) by
        dsimp only [stepRamp]; split_ifs <;> linarith,
      stepRamp_of_ge (by linarith), mul_one]
  push Not at h2
  by_cases h3 : t ≤ 5 / 8
  · rw [show unitBump t = 1 by dsimp only [unitBump]; split_ifs <;> linarith,
      stepRamp_of_ge h2.le, stepRamp_of_ge (by linarith), mul_one]
  push Not at h3
  by_cases h4 : t ≤ 3 / 4
  · rw [show unitBump t = quinticHermite (8 * (3 / 4 - t)) by
        dsimp only [unitBump, quinticHermite]; split_ifs <;> linarith,
      stepRamp_of_ge h2.le, one_mul]
    dsimp only [stepRamp]; split_ifs with ha hb
    · rw [show t = 3 / 4 by linarith]; dsimp only [quinticHermite]; norm_num
    · congr 1; ring
    · linarith
  push Not at h4
  rw [show unitBump t = 0 by dsimp only [unitBump]; split_ifs <;> linarith,
    stepRamp_of_le (by linarith : 1 - t ≤ 1 / 4), mul_zero]

/-- `AddCircle.unitBump` vanishes for `t ≤ 1 / 4`. -/
theorem unitBump_of_le_quarter {t : ℝ} (ht : t ≤ 1 / 4) : unitBump t = 0 := by
  rw [unitBump_eq_stepRamp_mul, stepRamp_of_le ht, zero_mul]

/-- `AddCircle.unitBump` vanishes for `3 / 4 ≤ t`. -/
theorem unitBump_of_three_quarters_le {t : ℝ} (ht : 3 / 4 ≤ t) : unitBump t = 0 := by
  rw [unitBump_eq_stepRamp_mul, stepRamp_of_le (by linarith : 1 - t ≤ 1 / 4), mul_zero]

/-- `AddCircle.unitBump` vanishes outside `(1 / 4, 3 / 4)`. -/
theorem unitBump_eq_zero_of_not_mem_Ioo {t : ℝ} (ht : t ∉ Set.Ioo (1 / 4) (3 / 4)) :
    unitBump t = 0 := by
  rw [Set.mem_Ioo, not_and_or, not_lt, not_lt] at ht
  exact ht.elim unitBump_of_le_quarter unitBump_of_three_quarters_le

/-- `AddCircle.unitBump` equals `1` on `[3 / 8, 5 / 8]`. -/
theorem unitBump_of_mem_Icc_core {t : ℝ} (ht : t ∈ Set.Icc (3 / 8) (5 / 8)) : unitBump t = 1 := by
  rw [Set.mem_Icc] at ht
  rw [unitBump_eq_stepRamp_mul, stepRamp_of_ge ht.1, stepRamp_of_ge (by linarith), mul_one]

/-- At `t = 1 / 2`, `AddCircle.unitBump (1 / 2) = 1`. -/
@[grind =] theorem unitBump_half : unitBump (1 / 2) = 1 :=
  unitBump_of_mem_Icc_core ⟨by norm_num, by norm_num⟩

/-- Nonnegativity `0 ≤ AddCircle.unitBump t` for all `t : ℝ`. -/
theorem unitBump_nonneg (t : ℝ) : 0 ≤ unitBump t := by
  rw [unitBump_eq_stepRamp_mul]
  exact mul_nonneg (stepRamp_bounds t).1 (stepRamp_bounds (1 - t)).1

/-- Upper bound `AddCircle.unitBump t ≤ 1` for all `t : ℝ`. -/
theorem unitBump_le_one (t : ℝ) : unitBump t ≤ 1 := by
  rw [unitBump_eq_stepRamp_mul]
  exact (mul_le_mul_of_nonneg_right (stepRamp_bounds t).2 (stepRamp_bounds (1 - t)).1).trans
    (by simpa using (stepRamp_bounds (1 - t)).2)

/-- `AddCircle.unitBump` belongs to `C^2(ℝ, ℝ)` (`ContDiff ℝ 2 unitBump`). -/
theorem contDiff_unitBump : ContDiff ℝ 2 unitBump := by
  rw [show unitBump = fun t ↦ stepRamp t * stepRamp (1 - t) from funext unitBump_eq_stepRamp_mul]
  exact contDiff_stepRamp.mul (contDiff_stepRamp.comp (contDiff_const.sub contDiff_id))

/-- Continuity of `AddCircle.unitBump`. -/
@[fun_prop] theorem continuous_unitBump : Continuous unitBump := contDiff_unitBump.continuous

private def unitBumpDeriv (t : ℝ) : ℝ :=
  stepRampDeriv t * stepRamp (1 - t) - stepRamp t * stepRampDeriv (1 - t)

private def unitBumpDeriv2 (t : ℝ) : ℝ :=
  stepRampDeriv2 t * stepRamp (1 - t) - 2 * stepRampDeriv t * stepRampDeriv (1 - t) +
    stepRamp t * stepRampDeriv2 (1 - t)

private lemma hasDerivAt_one_sub (t : ℝ) : HasDerivAt (fun s : ℝ ↦ 1 - s) (-1) t := by
  convert (hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_id t) using 1
  · ext s; simp
  · norm_num

private lemma hasDerivAt_unitBump (t : ℝ) : HasDerivAt unitBump (unitBumpDeriv t) t := by
  have hr : HasDerivAt (fun s : ℝ ↦ stepRamp (1 - s)) (-stepRampDeriv (1 - t)) t := by
    simpa [Function.comp_def] using (hasDerivAt_stepRamp (1 - t)).comp t (hasDerivAt_one_sub t)
  convert (hasDerivAt_stepRamp t).mul hr using 1
  · ext s; exact unitBump_eq_stepRamp_mul s
  · unfold unitBumpDeriv; ring

private lemma hasDerivAt_unitBumpDeriv (t : ℝ) :
    HasDerivAt unitBumpDeriv (unitBumpDeriv2 t) t := by
  have hr0 : HasDerivAt (fun s : ℝ ↦ stepRamp (1 - s)) (-stepRampDeriv (1 - t)) t := by
    simpa [Function.comp_def] using (hasDerivAt_stepRamp (1 - t)).comp t (hasDerivAt_one_sub t)
  have hr1 : HasDerivAt (fun s : ℝ ↦ stepRampDeriv (1 - s)) (-stepRampDeriv2 (1 - t)) t := by
    simpa [Function.comp_def] using (hasDerivAt_stepRampDeriv (1 - t)).comp t (hasDerivAt_one_sub t)
  convert ((hasDerivAt_stepRampDeriv t).mul hr0).sub ((hasDerivAt_stepRamp t).mul hr1) using 1
  · ext s; simp [unitBumpDeriv]
  · unfold unitBumpDeriv2; ring

private lemma continuous_unitBumpDeriv2 : Continuous unitBumpDeriv2 := by
  have hc1 : Continuous stepRamp := contDiff_stepRamp.continuous
  have hc2 : Continuous stepRampDeriv :=
    (contDiff_stepRamp.continuous_deriv (by norm_num)).congr fun t ↦ (hasDerivAt_stepRamp t).deriv
  have hc3 : Continuous stepRampDeriv2 := continuous_stepRampDeriv2
  unfold unitBumpDeriv2
  exact ((hc3.mul (hc1.comp (continuous_const.sub continuous_id))).sub
    ((continuous_const.mul hc2).mul (hc2.comp (continuous_const.sub continuous_id)))).add
    (hc1.mul (hc3.comp (continuous_const.sub continuous_id)))

private lemma unitBumpDeriv_eq_zero_of_not_mem_Ioo {t : ℝ} (ht : t ∉ Set.Ioo (1 / 4) (3 / 4)) :
    unitBumpDeriv t = 0 := by
  rw [Set.mem_Ioo, not_and_or, not_lt, not_lt] at ht; dsimp only [unitBumpDeriv]
  rcases ht with hle | hge
  · rw [stepRamp_of_le hle, stepRampDeriv_of_le hle]; ring
  · rw [stepRamp_of_le (by linarith : 1 - t ≤ 1 / 4),
      stepRampDeriv_of_le (by linarith : 1 - t ≤ 1 / 4)]; ring

private lemma unitBumpDeriv2_eq_zero_of_not_mem_Ioo {t : ℝ} (ht : t ∉ Set.Ioo (1 / 4) (3 / 4)) :
    unitBumpDeriv2 t = 0 := by
  rw [Set.mem_Ioo, not_and_or, not_lt, not_lt] at ht; dsimp only [unitBumpDeriv2]
  rcases ht with hle | hge
  · rw [stepRamp_of_le hle, stepRampDeriv_of_le hle, stepRampDeriv2_of_le hle]; ring
  · rw [stepRamp_of_le (by linarith : 1 - t ≤ 1 / 4),
      stepRampDeriv_of_le (by linarith : 1 - t ≤ 1 / 4),
      stepRampDeriv2_of_le (by linarith : 1 - t ≤ 1 / 4)]; ring

private lemma abs_unitBumpDeriv2_le (t : ℝ) : |unitBumpDeriv2 t| ≤ 960 := by
  have hs (s : ℝ) : |stepRampDeriv2 s| ≤ 960 := by
    dsimp only [stepRampDeriv2]; split_ifs with h1 h2
    · norm_num
    · rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 64)]
      linarith [abs_quinticHermiteDeriv2_le (u := 8 * (s - 1 / 4)) (by linarith) (by linarith)]
    · norm_num
  by_cases ht : t ∈ Set.Ioo (1 / 4) (3 / 4)
  · rw [Set.mem_Ioo] at ht; dsimp only [unitBumpDeriv2]
    by_cases h1 : t ≤ 3 / 8
    · rw [stepRamp_of_ge (by linarith : 3 / 8 ≤ 1 - t),
        stepRampDeriv_of_ge (by linarith : 3 / 8 ≤ 1 - t),
        stepRampDeriv2_of_ge (by linarith : 3 / 8 ≤ 1 - t)]; simpa using hs t
    · push Not at h1; by_cases h2 : t ≤ 5 / 8
      · rw [stepRampDeriv_of_ge h1.le, stepRampDeriv2_of_ge h1.le,
          stepRampDeriv_of_ge (by linarith : 3 / 8 ≤ 1 - t),
          stepRampDeriv2_of_ge (by linarith : 3 / 8 ≤ 1 - t)]; norm_num
      · push Not at h2
        rw [stepRamp_of_ge (by linarith : 3 / 8 ≤ t), stepRampDeriv_of_ge (by linarith : 3 / 8 ≤ t),
          stepRampDeriv2_of_ge (by linarith : 3 / 8 ≤ t)]; simpa using hs (1 - t)
  · rw [unitBumpDeriv2_eq_zero_of_not_mem_Ioo ht, abs_zero]; norm_num

private lemma integral_finset_sum_mem {α ι : Type*} [MeasurableSpace α] {μ : Measure α}
    (s : Finset ι) {f : ι → α → ℝ} (hf : ∀ i ∈ s, Integrable (f i) μ) :
    ∫ x, ∑ i ∈ s, f i x ∂μ = ∑ i ∈ s, ∫ x, f i x ∂μ := by
  classical
  suffices h : Integrable (fun x ↦ ∑ i ∈ s, f i x) μ ∧
      ∫ x, ∑ i ∈ s, f i x ∂μ = ∑ i ∈ s, ∫ x, f i x ∂μ from h.2
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    obtain ⟨hs, heq⟩ := ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    have ha' := hf a (Finset.mem_insert_self a s)
    refine ⟨by convert ha'.add hs using 1; ext x; simp [Finset.sum_insert ha], ?_⟩
    simp only [Finset.sum_insert ha]; rw [integral_add ha' hs, heq]

private lemma intervalIntegral_split_two {f : ℝ → ℝ} {a c d b : ℝ}
    (hac : a ≤ c) (hcd : c ≤ d) (hdb : d ≤ b) (hf : IntervalIntegrable f volume a b) :
    ∫ x in a..b, f x = (∫ x in a..c, f x) + (∫ x in c..d, f x) + (∫ x in d..b, f x) := by
  have hab : a ≤ b := hac.trans (hcd.trans hdb)
  have hsub (x y : ℝ) (h1 : a ≤ x) (h2 : x ≤ y) (h3 : y ≤ b) : Set.uIcc x y ⊆ Set.uIcc a b := by
    rw [Set.uIcc_of_le h2, Set.uIcc_of_le hab]; exact Set.Icc_subset_Icc h1 h3
  rw [← intervalIntegral.integral_add_adjacent_intervals
      (hf.mono_set (hsub a c le_rfl hac (hcd.trans hdb)))
      (hf.mono_set (hsub c b hac (hcd.trans hdb) le_rfl)),
    ← intervalIntegral.integral_add_adjacent_intervals
      (hf.mono_set (hsub c d hac hcd hdb)) (hf.mono_set (hsub d b (hac.trans hcd) hdb le_rfl)),
    add_assoc]

/-- The `p`-th power moment `I_p = ∫_0^1 (unitBump t) ^ p dt` of `AddCircle.unitBump`. -/
def unitBumpMoment (p : ℝ≥0) : ℝ := ∫ t in (0 : ℝ)..1, (unitBump t) ^ (p : ℝ)

/-- Definitional formula for `AddCircle.unitBumpMoment`. -/
theorem unitBumpMoment_def (p : ℝ≥0) :
    unitBumpMoment p = ∫ t in (0 : ℝ)..1, (unitBump t) ^ (p : ℝ) := by
  rw [unitBumpMoment]

/-- Lower bound `1 / 4 ≤ unitBumpMoment p` for every `p : ℝ≥0` (`1 ≤ p`). -/
theorem quarter_le_unitBumpMoment {p : ℝ≥0} (hp : 1 ≤ p) : 1 / 4 ≤ unitBumpMoment p := by
  have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast zero_lt_one.trans_le hp
  have hint : IntervalIntegrable (fun t : ℝ ↦ (unitBump t) ^ (p : ℝ)) volume 0 1 :=
    (continuous_unitBump.rpow_const fun _ ↦ Or.inr hp_pos.le).intervalIntegrable _ _
  have hi1 : 0 ≤ ∫ t in (0 : ℝ)..(3 / 8), (unitBump t) ^ (p : ℝ) :=
    intervalIntegral.integral_nonneg (by norm_num) fun t _ ↦ Real.rpow_nonneg (unitBump_nonneg t) _
  have hi3 : 0 ≤ ∫ t in (5 / 8 : ℝ)..1, (unitBump t) ^ (p : ℝ) :=
    intervalIntegral.integral_nonneg (by norm_num) fun t _ ↦ Real.rpow_nonneg (unitBump_nonneg t) _
  have hi2 : ∫ t in (3 / 8 : ℝ)..(5 / 8), (unitBump t) ^ (p : ℝ) = 1 / 4 := by
    rw [intervalIntegral.integral_congr (g := fun _ ↦ (1 : ℝ)) fun t ht ↦ by
      rw [Set.uIcc_of_le (by norm_num)] at ht; rw [unitBump_of_mem_Icc_core ht, Real.one_rpow],
      intervalIntegral.integral_const, smul_eq_mul]; norm_num
  rw [unitBumpMoment, intervalIntegral_split_two (c := 3 / 8) (d := 5 / 8)
    (by norm_num) (by norm_num) (by norm_num) hint]; linarith

/-- Upper bound `unitBumpMoment p ≤ 1 / 2` for every `p : ℝ≥0` (`1 ≤ p`). -/
theorem unitBumpMoment_le_half {p : ℝ≥0} (hp : 1 ≤ p) : unitBumpMoment p ≤ 1 / 2 := by
  have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast zero_lt_one.trans_le hp
  have hint : IntervalIntegrable (fun t : ℝ ↦ (unitBump t) ^ (p : ℝ)) volume 0 1 :=
    (continuous_unitBump.rpow_const fun _ ↦ Or.inr hp_pos.le).intervalIntegrable _ _
  have hi1 : ∫ t in (0 : ℝ)..(1 / 4), (unitBump t) ^ (p : ℝ) = 0 :=
    (intervalIntegral.integral_congr fun t ht ↦ by
      rw [Set.uIcc_of_le (by norm_num)] at ht
      rw [unitBump_of_le_quarter ht.2, Real.zero_rpow hp_pos.ne']).trans
      intervalIntegral.integral_zero
  have hi3 : ∫ t in (3 / 4 : ℝ)..1, (unitBump t) ^ (p : ℝ) = 0 :=
    (intervalIntegral.integral_congr fun t ht ↦ by
      rw [Set.uIcc_of_le (by norm_num)] at ht
      rw [unitBump_of_three_quarters_le ht.1, Real.zero_rpow hp_pos.ne']).trans
      intervalIntegral.integral_zero
  have hi2 : ∫ t in (1 / 4 : ℝ)..(3 / 4), (unitBump t) ^ (p : ℝ) ≤ 1 / 2 := by
    have hs3 : Set.uIcc (1 / 4 : ℝ) (3 / 4) ⊆ Set.uIcc 0 1 := by
      rw [Set.uIcc_of_le (by norm_num), Set.uIcc_of_le (by norm_num)]
      exact Set.Icc_subset_Icc (by norm_num) (by norm_num)
    exact (intervalIntegral.integral_mono_on (by norm_num) (hint.mono_set hs3)
      intervalIntegrable_const fun t _ ↦
        Real.rpow_le_one (unitBump_nonneg t) (unitBump_le_one t) hp_pos.le).trans_eq
      (by rw [intervalIntegral.integral_const, smul_eq_mul]; norm_num)
  rw [unitBumpMoment, intervalIntegral_split_two (c := 1 / 4) (d := 3 / 4)
    (by norm_num) (by norm_num) (by norm_num) hint]; linarith

/-- Rescaled smooth periodic bump `periodicBump M j : AddCircle (2 * Real.pi) → ℝ` supported on
the image of `[2π j / M + π / (2 M), 2π j / M + 3π / (2 M)]`. -/
def periodicBump (M : ℕ) (j : Fin M) (x : AddCircle (2 * Real.pi)) : ℝ :=
  unitBump ((M : ℝ) * (equivIco (2 * Real.pi) 0 x : ℝ) / (2 * Real.pi) - (j : ℝ))

/-- Definitional formula for `AddCircle.periodicBump`. -/
theorem periodicBump_def (M : ℕ) (j : Fin M) :
    periodicBump M j = fun x ↦
      unitBump ((M : ℝ) * (equivIco (2 * Real.pi) 0 x : ℝ) / (2 * Real.pi) - (j : ℝ)) := by
  ext x; rw [periodicBump]

/-- Evaluation of `AddCircle.periodicBump M j` on `[0, 2π)`. -/
theorem periodicBump_coe_of_mem_Ico (M : ℕ) (j : Fin M) {θ : ℝ}
    (hθ : θ ∈ Set.Ico 0 (2 * Real.pi)) :
    periodicBump M j (θ : AddCircle (2 * Real.pi)) =
      unitBump ((M : ℝ) * θ / (2 * Real.pi) - (j : ℝ)) := by
  rw [periodicBump, equivIco_coe_of_mem (by simpa using hθ)]

/-- Evaluation of `AddCircle.periodicBump M j` across the closed period `[0, 2π]`. -/
theorem periodicBump_coe_of_mem_Icc {M : ℕ} (hM : 1 ≤ M) (j : Fin M) {θ : ℝ}
    (hθ : θ ∈ Set.Icc 0 (2 * Real.pi)) :
    periodicBump M j (θ : AddCircle (2 * Real.pi)) =
      unitBump ((M : ℝ) * θ / (2 * Real.pi) - (j : ℝ)) := by
  rw [Set.mem_Icc] at hθ; rcases hθ.2.eq_or_lt with rfl | hlt
  · rw [show ((2 * Real.pi : ℝ) : AddCircle (2 * Real.pi)) = (0 : AddCircle (2 * Real.pi)) by simp,
      ← QuotientAddGroup.mk_zero, periodicBump_coe_of_mem_Ico M j ⟨le_rfl, by positivity⟩,
      unitBump_of_le_quarter (by have := (Nat.cast_nonneg j : (0 : ℝ) ≤ j); simp; linarith),
      unitBump_of_three_quarters_le (by
        have hj : (j : ℝ) + 1 ≤ (M : ℝ) := by exact_mod_cast j.isLt
        rw [show (M : ℝ) * (2 * Real.pi) / (2 * Real.pi) = M by field_simp [Real.pi_ne_zero]]
        linarith)]
  · exact periodicBump_coe_of_mem_Ico M j ⟨hθ.1, hlt⟩

/-- Nonnegativity `0 ≤ AddCircle.periodicBump M j x`. -/
theorem periodicBump_nonneg (M : ℕ) (j : Fin M) (x : AddCircle (2 * Real.pi)) :
    0 ≤ periodicBump M j x := unitBump_nonneg _

/-- Upper bound `AddCircle.periodicBump M j x ≤ 1`. -/
theorem periodicBump_le_one (M : ℕ) (j : Fin M) (x : AddCircle (2 * Real.pi)) :
    periodicBump M j x ≤ 1 := unitBump_le_one _

private lemma periodicBump_arg_not_mem_Ioo {M : ℕ} (hM : 1 ≤ M) (j : Fin M) {θ : ℝ}
    (hsupp : θ ∉ Set.Ioo (2 * Real.pi * (j : ℝ) / M + Real.pi / (2 * M))
      (2 * Real.pi * (j : ℝ) / M + 3 * Real.pi / (2 * M))) :
    (M : ℝ) * θ / (2 * Real.pi) - (j : ℝ) ∉ Set.Ioo (1 / 4) (3 / 4) := by
  have hMp : (0 : ℝ) < M := Nat.cast_pos.mpr hM
  rw [Set.mem_Ioo, not_and_or, not_lt, not_lt] at hsupp ⊢
  rcases hsupp with hle | hge
  · left; rw [sub_le_iff_le_add, div_le_iff₀ (by positivity)]
    have hmul := mul_le_mul_of_nonneg_left hle hMp.le
    linarith [show (M : ℝ) * (2 * Real.pi * (j : ℝ) / M + Real.pi / (2 * M)) =
      (1 / 4 + (j : ℝ)) * (2 * Real.pi) by field_simp [hMp.ne']; ring]
  · right; rw [le_sub_iff_add_le, le_div_iff₀ (by positivity)]
    have hmul := mul_le_mul_of_nonneg_left hge hMp.le
    linarith [show (M : ℝ) * (2 * Real.pi * (j : ℝ) / M + 3 * Real.pi / (2 * M)) =
      (3 / 4 + (j : ℝ)) * (2 * Real.pi) by field_simp [hMp.ne']; ring]

/-- Support localization: on `[0, 2π]`, `AddCircle.periodicBump M j` vanishes outside
`(2π j / M + π / (2 M), 2π j / M + 3π / (2 M))`. -/
theorem periodicBump_coe_eq_zero_of_not_mem_Ioo {M : ℕ} (hM : 1 ≤ M) (j : Fin M) {θ : ℝ}
    (hθ : θ ∈ Set.Icc 0 (2 * Real.pi))
    (hsupp : θ ∉ Set.Ioo (2 * Real.pi * (j : ℝ) / M + Real.pi / (2 * M))
      (2 * Real.pi * (j : ℝ) / M + 3 * Real.pi / (2 * M))) :
    periodicBump M j (θ : AddCircle (2 * Real.pi)) = 0 := by
  rw [periodicBump_coe_of_mem_Icc hM j hθ]
  exact unitBump_eq_zero_of_not_mem_Ioo (periodicBump_arg_not_mem_Ioo hM j hsupp)

/-- Center peak value: `AddCircle.periodicBump M j` attains `1` at `(2π j + π) / M`. -/
theorem periodicBump_center {M : ℕ} (hM : 1 ≤ M) (j : Fin M) :
    periodicBump M j (((2 * Real.pi * (j : ℝ) + Real.pi) / (M : ℝ) : ℝ) :
      AddCircle (2 * Real.pi)) = 1 := by
  have hMp : (0 : ℝ) < M := Nat.cast_pos.mpr hM
  have hj_lt : (j : ℝ) + 1 ≤ (M : ℝ) := by exact_mod_cast j.isLt
  rw [periodicBump_coe_of_mem_Icc hM j ⟨by positivity,
    (div_le_iff₀ hMp).mpr (by nlinarith [Real.pi_pos, (Nat.cast_nonneg j : (0 : ℝ) ≤ j)])⟩,
    show (M : ℝ) * ((2 * Real.pi * (j : ℝ) + Real.pi) / (M : ℝ)) / (2 * Real.pi) - (j : ℝ) =
      1 / 2 by field_simp [hMp.ne', Real.pi_ne_zero]; ring, unitBump_half]

/-- Pairwise disjointness of supports: for `j₁ ≠ j₂`,
`periodicBump M j₁ x * periodicBump M j₂ x = 0`. -/
theorem periodicBump_disjoint (M : ℕ) {j₁ j₂ : Fin M} (hj : j₁ ≠ j₂)
    (x : AddCircle (2 * Real.pi)) :
    periodicBump M j₁ x * periodicBump M j₂ x = 0 := by
  by_cases h1 : periodicBump M j₁ x = 0
  · simp [h1]
  by_cases h2 : periodicBump M j₂ x = 0
  · simp [h2]
  set s : ℝ := (M : ℝ) * (equivIco (2 * Real.pi) 0 x : ℝ) / (2 * Real.pi)
  have hs1 : s - (j₁ : ℝ) ∈ Set.Ioo (1 / 4) (3 / 4) :=
    by_contra fun hnot ↦ h1 (unitBump_eq_zero_of_not_mem_Ioo hnot)
  have hs2 : s - (j₂ : ℝ) ∈ Set.Ioo (1 / 4) (3 / 4) :=
    by_contra fun hnot ↦ h2 (unitBump_eq_zero_of_not_mem_Ioo hnot)
  rw [Set.mem_Ioo] at hs1 hs2
  have hdiff : |(j₁ : ℝ) - (j₂ : ℝ)| < 1 := abs_lt.mpr ⟨by linarith, by linarith⟩
  have hge1 : 1 ≤ |(j₁ : ℝ) - (j₂ : ℝ)| := by
    exact_mod_cast Int.one_le_abs (show (j₁ : ℤ) - (j₂ : ℤ) ≠ 0 by omega)
  linarith

/-- Continuity of `AddCircle.periodicBump M j` on `AddCircle (2 * Real.pi)`. -/
@[fun_prop] theorem continuous_periodicBump (M : ℕ) (j : Fin M) :
    Continuous (periodicBump M j) := by
  rcases Nat.eq_zero_or_pos M with rfl | hM
  · exact Fin.elim0 j
  rw [show periodicBump M j = liftIco (2 * Real.pi) 0
      (fun θ ↦ unitBump ((M : ℝ) * θ / (2 * Real.pi) - (j : ℝ))) by
    ext x; simp [periodicBump, liftIco]]
  refine liftIco_zero_continuous ?_ (continuous_unitBump.comp (by fun_prop)).continuousOn
  rw [unitBump_of_le_quarter (by have := (Nat.cast_nonneg j : (0 : ℝ) ≤ j); simp; linarith),
    unitBump_of_three_quarters_le (by
      have hj : (j : ℝ) + 1 ≤ (M : ℝ) := by exact_mod_cast j.isLt
      rw [show (M : ℝ) * (2 * Real.pi) / (2 * Real.pi) = M by field_simp [Real.pi_ne_zero]]
      linarith)]

/-- Synthesis operator `periodicBumpSynthesis M c x = ∑ j, c j * periodicBump M j x` mapping
coefficient vectors `c : Fin M → ℝ` to linear combinations of rescaled periodic bumps. -/
def periodicBumpSynthesis (M : ℕ) (c : Fin M → ℝ) (x : AddCircle (2 * Real.pi)) : ℝ :=
  ∑ j : Fin M, c j * periodicBump M j x

/-- Definitional formula for `AddCircle.periodicBumpSynthesis`. -/
theorem periodicBumpSynthesis_def (M : ℕ) (c : Fin M → ℝ) :
    periodicBumpSynthesis M c = fun x ↦ ∑ j : Fin M, c j * periodicBump M j x := by
  ext x; rw [periodicBumpSynthesis]

/-- Pointwise evaluation formula for `AddCircle.periodicBumpSynthesis`. -/
@[simp, grind =] theorem periodicBumpSynthesis_apply (M : ℕ) (c : Fin M → ℝ)
    (x : AddCircle (2 * Real.pi)) :
    periodicBumpSynthesis M c x = ∑ j : Fin M, c j * periodicBump M j x := by
  rw [periodicBumpSynthesis]

/-- On the zero vector `c = 0`, `AddCircle.periodicBumpSynthesis M 0` vanishes identically. -/
@[simp, grind =] theorem periodicBumpSynthesis_zero (M : ℕ) :
    periodicBumpSynthesis M 0 = 0 := by
  ext x; simp

/-- Continuity of `AddCircle.periodicBumpSynthesis M c`. -/
@[fun_prop] theorem continuous_periodicBumpSynthesis (M : ℕ) (c : Fin M → ℝ) :
    Continuous (periodicBumpSynthesis M c) := by
  rw [periodicBumpSynthesis_def]; fun_prop

private lemma intervalIntegral_periodicBump_rpow {M : ℕ} (hM : 1 ≤ M) (j : Fin M)
    {p : ℝ≥0} (hp : 1 ≤ p) :
    ∫ θ in (0 : ℝ)..(2 * Real.pi), (periodicBump M j (θ : AddCircle (2 * Real.pi))) ^ (p : ℝ) =
      2 * Real.pi / (M : ℝ) * unitBumpMoment p := by
  have hMp : (0 : ℝ) < M := Nat.cast_pos.mpr hM
  have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast zero_lt_one.trans_le hp
  have hj1_le : (j : ℝ) + 1 ≤ (M : ℝ) := by exact_mod_cast j.isLt
  have ha : 0 ≤ 2 * Real.pi * (j : ℝ) / (M : ℝ) := by positivity
  have hb : 2 * Real.pi * ((j : ℝ) + 1) / (M : ℝ) ≤ 2 * Real.pi := by
    rw [div_le_iff₀ hMp]; nlinarith [Real.pi_pos]
  have hab : 2 * Real.pi * (j : ℝ) / (M : ℝ) ≤ 2 * Real.pi * ((j : ℝ) + 1) / (M : ℝ) := by
    gcongr; linarith
  let F : ℝ → ℝ := fun θ ↦ (unitBump ((M : ℝ) * θ / (2 * Real.pi) - (j : ℝ))) ^ (p : ℝ)
  have hF_cont : Continuous F :=
    (continuous_unitBump.comp (by fun_prop)).rpow_const fun _ ↦ Or.inr hp_pos.le
  rw [intervalIntegral.integral_congr (g := F) fun θ hθ ↦ by
      rw [Set.uIcc_of_le (by positivity)] at hθ; rw [periodicBump_coe_of_mem_Icc hM j hθ],
    intervalIntegral_split_two ha hab hb (hF_cont.intervalIntegrable _ _)]
  have hleft_zero : ∫ θ in (0 : ℝ)..(2 * Real.pi * (j : ℝ) / (M : ℝ)), F θ = 0 :=
    (intervalIntegral.integral_congr fun θ hθ ↦ by
      rw [Set.uIcc_of_le ha] at hθ; dsimp [F]
      have harg : (M : ℝ) * θ / (2 * Real.pi) - (j : ℝ) ≤ 1 / 4 := by
        rw [sub_le_iff_le_add, div_le_iff₀ (by positivity)]
        have hmul := mul_le_mul_of_nonneg_left hθ.2 hMp.le
        linarith [Real.pi_pos, show (M : ℝ) * (2 * Real.pi * (j : ℝ) / (M : ℝ)) =
          (j : ℝ) * (2 * Real.pi) by field_simp [hMp.ne']]
      rw [unitBump_of_le_quarter harg, Real.zero_rpow hp_pos.ne']).trans
      intervalIntegral.integral_zero
  have hright_zero : ∫ θ in (2 * Real.pi * ((j : ℝ) + 1) / (M : ℝ))..(2 * Real.pi), F θ = 0 :=
    (intervalIntegral.integral_congr fun θ hθ ↦ by
      rw [Set.uIcc_of_le hb] at hθ; dsimp [F]
      have harg : 3 / 4 ≤ (M : ℝ) * θ / (2 * Real.pi) - (j : ℝ) := by
        rw [le_sub_iff_add_le, le_div_iff₀ (by positivity)]
        have hmul := mul_le_mul_of_nonneg_left hθ.1 hMp.le
        linarith [Real.pi_pos, show (M : ℝ) * (2 * Real.pi * ((j : ℝ) + 1) / (M : ℝ)) =
          (1 + (j : ℝ)) * (2 * Real.pi) by field_simp [hMp.ne']; ring]
      rw [unitBump_of_three_quarters_le harg, Real.zero_rpow hp_pos.ne']).trans
      intervalIntegral.integral_zero
  have hmid : ∫ θ in (2 * Real.pi * (j : ℝ) / (M : ℝ))..(2 * Real.pi * ((j : ℝ) + 1) / (M : ℝ)),
      F θ = 2 * Real.pi / (M : ℝ) * unitBumpMoment p := by
    let φ : ℝ → ℝ := fun u ↦ 2 * Real.pi / (M : ℝ) * (u + (j : ℝ))
    have hsub := intervalIntegral.integral_comp_mul_deriv' (a := 0) (b := 1) (f := φ)
      (fun u _ ↦ by
        simpa using ((hasDerivAt_id u).add_const (j : ℝ)).const_mul (2 * Real.pi / (M : ℝ)))
      continuous_const.continuousOn hF_cont.continuousOn
    rw [show φ 0 = 2 * Real.pi * (j : ℝ) / (M : ℝ) by dsimp [φ]; ring,
      show φ 1 = 2 * Real.pi * ((j : ℝ) + 1) / (M : ℝ) by dsimp [φ]; ring] at hsub
    simp_rw [Function.comp_apply, show ∀ u : ℝ, F (φ u) = (unitBump u) ^ (p : ℝ) from fun u ↦ by
      dsimp [F, φ]
      rw [show (M : ℝ) * (2 * Real.pi / (M : ℝ) * (u + (j : ℝ))) / (2 * Real.pi) - (j : ℝ) = u by
        field_simp [hMp.ne', Real.pi_ne_zero]; ring]] at hsub
    rw [← hsub, intervalIntegral.integral_mul_const, mul_comm, unitBumpMoment]
  rw [hleft_zero, hmid, hright_zero]; ring

/-- **Exact `ℓ_p^M ↔ L_p` norm identity** for `AddCircle.periodicBumpSynthesis`: for `1 ≤ M`
and `1 ≤ p` (`p : ℝ≥0`), `eLpNorm (periodicBumpSynthesis M c) p haarAddCircle` equals
`ENNReal.ofReal (unitBumpMoment p ^ (1 / p) * M ^ (-1 / p) * ‖WithLp.toLp p c‖)`. -/
theorem eLpNorm_periodicBumpSynthesis {M : ℕ} (hM : 1 ≤ M) {p : ℝ≥0} (hp : 1 ≤ p)
    (c : Fin M → ℝ) :
    eLpNorm (periodicBumpSynthesis M c) p haarAddCircle =
      ENNReal.ofReal (unitBumpMoment p ^ (1 / (p : ℝ)) * (M : ℝ) ^ (-(1 : ℝ) / p) *
        ‖WithLp.toLp (p : ℝ≥0∞) c‖) := by
  have hMp : (0 : ℝ) < M := Nat.cast_pos.mpr hM
  have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast zero_lt_one.trans_le hp
  have hp_ne : (p : ℝ≥0∞) ≠ 0 := by exact_mod_cast (zero_lt_one.trans_le hp).ne'
  have hmom_pos : 0 < unitBumpMoment p :=
    lt_of_lt_of_le (by norm_num) (quarter_le_unitBumpMoment hp)
  have hdisj_pow (x : AddCircle (2 * Real.pi)) :
      |periodicBumpSynthesis M c x| ^ (p : ℝ) =
        ∑ j : Fin M, |c j| ^ (p : ℝ) * (periodicBump M j x) ^ (p : ℝ) := by
    rw [periodicBumpSynthesis_apply]
    by_cases hex : ∃ j₀ : Fin M, periodicBump M j₀ x ≠ 0
    · obtain ⟨j₀, hj₀⟩ := hex
      have hother (j : Fin M) (hjj₀ : j ≠ j₀) : periodicBump M j x = 0 :=
        (mul_eq_zero.mp (periodicBump_disjoint M hjj₀ x)).resolve_right hj₀
      rw [Finset.sum_eq_single j₀ (fun j _ hjj₀ ↦ by simp [hother j hjj₀])
        (fun h ↦ False.elim (h (Finset.mem_univ j₀))),
        Finset.sum_eq_single j₀ (fun j _ hjj₀ ↦ by simp [hother j hjj₀, Real.zero_rpow hp_pos.ne'])
        (fun h ↦ False.elim (h (Finset.mem_univ j₀))),
        abs_mul, abs_of_nonneg (periodicBump_nonneg M j₀ x),
        Real.mul_rpow (abs_nonneg _) (periodicBump_nonneg M j₀ x)]
    · push Not at hex; simp [hex, Real.zero_rpow hp_pos.ne']
  have hint_haar : ∫ x : AddCircle (2 * Real.pi),
      |periodicBumpSynthesis M c x| ^ (p : ℝ) ∂haarAddCircle =
      unitBumpMoment p * (M : ℝ)⁻¹ * ∑ j : Fin M, |c j| ^ (p : ℝ) := by
    simp_rw [hdisj_pow]
    rw [integral_finset_sum_mem (f := fun j x ↦ |c j| ^ (p : ℝ) * (periodicBump M j x) ^ (p : ℝ))
      Finset.univ (fun j _ ↦ (continuous_const.mul
        ((continuous_periodicBump M j).rpow_const fun _ ↦ Or.inr hp_pos.le))
        |>.integrable_of_hasCompactSupport (.of_compactSpace _))]
    have hterm (j : Fin M) :
        |c j| ^ (p : ℝ) * ∫ x : AddCircle (2 * Real.pi),
          (periodicBump M j x) ^ (p : ℝ) ∂haarAddCircle =
        unitBumpMoment p * (M : ℝ)⁻¹ * |c j| ^ (p : ℝ) := by
      rw [AddCircle.integral_haarAddCircle, smul_eq_mul,
        ← AddCircle.intervalIntegral_preimage (2 * Real.pi) 0
          (fun x : AddCircle (2 * Real.pi) ↦ (periodicBump M j x) ^ (p : ℝ)),
        zero_add, intervalIntegral_periodicBump_rpow hM j hp]
      field_simp [Real.pi_ne_zero, hMp.ne']
    simp_rw [integral_const_mul, hterm, ← Finset.mul_sum]
  have hmem : MemLp (periodicBumpSynthesis M c) p haarAddCircle :=
    (continuous_periodicBumpSynthesis M c).memLp_of_hasCompactSupport (.of_compactSpace _)
  have htoReal_pow : (eLpNorm (periodicBumpSynthesis M c) p haarAddCircle).toReal ^ (p : ℝ) =
      ∫ x : AddCircle (2 * Real.pi), |periodicBumpSynthesis M c x| ^ (p : ℝ) ∂haarAddCircle := by
    rw [hmem.eLpNorm_eq_integral_rpow_norm hp_ne ENNReal.coe_ne_top, ENNReal.coe_toReal,
      ENNReal.toReal_ofReal (Real.rpow_nonneg
        (integral_nonneg fun _ ↦ Real.rpow_nonneg (norm_nonneg _) _) _),
      ← Real.rpow_mul (integral_nonneg fun _ ↦ Real.rpow_nonneg (norm_nonneg _) _),
      inv_mul_cancel₀ hp_pos.ne', Real.rpow_one]
    simp [Real.norm_eq_abs]
  rw [← ENNReal.ofReal_toReal hmem.eLpNorm_ne_top]; congr 1
  calc _ = ((eLpNorm (periodicBumpSynthesis M c) p haarAddCircle).toReal ^ (p : ℝ)) ^
          (1 / (p : ℝ)) := by
        rw [← Real.rpow_mul ENNReal.toReal_nonneg, mul_one_div_cancel hp_pos.ne', Real.rpow_one]
    _ = unitBumpMoment p ^ (1 / (p : ℝ)) * ((M : ℝ)⁻¹) ^ (1 / (p : ℝ)) *
          (∑ j : Fin M, |c j| ^ (p : ℝ)) ^ (1 / (p : ℝ)) := by
        rw [htoReal_pow, hint_haar,
          Real.mul_rpow (mul_nonneg hmom_pos.le (inv_nonneg.mpr hMp.le))
            (Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (abs_nonneg _) _),
          Real.mul_rpow hmom_pos.le (inv_nonneg.mpr hMp.le)]
    _ = _ := by
        rw [show ‖WithLp.toLp (p : ℝ≥0∞) c‖ = (∑ j : Fin M, |c j| ^ (p : ℝ)) ^ (1 / (p : ℝ)) by
            rw [PiLp.norm_eq_sum (by simpa using hp_pos)]; simp [Real.norm_eq_abs],
          Real.inv_rpow hMp.le (1 / (p : ℝ)), ← Real.rpow_neg hMp.le, neg_div]

/-- **Two-sided `ℓ_p^M ↔ L_p` norm equivalence** for `AddCircle.periodicBumpSynthesis` with
explicit uniform constants `1 / 4` and `1` independent of `p`, `M`, and `c`. -/
theorem eLpNorm_periodicBumpSynthesis_bounds {M : ℕ} (hM : 1 ≤ M) {p : ℝ≥0} (hp : 1 ≤ p)
    (c : Fin M → ℝ) :
    ENNReal.ofReal ((1 / 4 : ℝ) * (M : ℝ) ^ (-(1 : ℝ) / p) * ‖WithLp.toLp (p : ℝ≥0∞) c‖) ≤
      eLpNorm (periodicBumpSynthesis M c) p haarAddCircle ∧
    eLpNorm (periodicBumpSynthesis M c) p haarAddCircle ≤
      ENNReal.ofReal ((M : ℝ) ^ (-(1 : ℝ) / p) * ‖WithLp.toLp (p : ℝ≥0∞) c‖) := by
  let _ : Fact (1 ≤ (p : ℝ≥0∞)) := ⟨by exact_mod_cast hp⟩
  have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast zero_lt_one.trans_le hp
  have h1p_pos : 0 < 1 / (p : ℝ) := one_div_pos.mpr hp_pos
  have hmom_lo : 1 / 4 ≤ unitBumpMoment p ^ (1 / (p : ℝ)) := by
    calc (1 / 4 : ℝ) = (1 / 4 : ℝ) ^ (1 : ℝ) := (Real.rpow_one _).symm
      _ ≤ (1 / 4 : ℝ) ^ (1 / (p : ℝ)) :=
          Real.rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num)
            ((div_le_one hp_pos).mpr (by exact_mod_cast hp))
      _ ≤ unitBumpMoment p ^ (1 / (p : ℝ)) :=
          Real.rpow_le_rpow (by norm_num) (quarter_le_unitBumpMoment hp) h1p_pos.le
  have hmom_hi : unitBumpMoment p ^ (1 / (p : ℝ)) ≤ 1 :=
    Real.rpow_le_one (lt_of_lt_of_le (by norm_num) (quarter_le_unitBumpMoment hp)).le
      ((unitBumpMoment_le_half hp).trans (by norm_num)) h1p_pos.le
  rw [eLpNorm_periodicBumpSynthesis hM hp c]
  have hnn : 0 ≤ (M : ℝ) ^ (-(1 : ℝ) / p) * ‖WithLp.toLp (p : ℝ≥0∞) c‖ :=
    mul_nonneg (Real.rpow_nonneg (Nat.cast_nonneg M) _) (norm_nonneg _)
  exact ⟨ENNReal.ofReal_le_ofReal (by nlinarith), ENNReal.ofReal_le_ofReal (by nlinarith)⟩

private lemma norm_fourierCoeff_periodicBump_le_inv {M : ℕ} (hM : 1 ≤ M) (j : Fin M) (k : ℤ) :
    ‖fourierCoeff (fun x : AddCircle (2 * Real.pi) ↦ (periodicBump M j x : ℂ)) k‖ ≤
      120 * (M : ℝ)⁻¹ := by
  have hMp : (0 : ℝ) < M := Nat.cast_pos.mpr hM
  rw [fourierCoeff_eq_intervalIntegral _ _ 0, zero_add, norm_smul, Real.norm_eq_abs,
    abs_of_pos (one_div_pos.mpr (by positivity))]
  have hle_int : ‖∫ θ in (0 : ℝ)..(2 * Real.pi),
      fourier (T := 2 * Real.pi) (-k) (θ : AddCircle (2 * Real.pi)) •
        (periodicBump M j (θ : AddCircle (2 * Real.pi)) : ℂ)‖ ≤
      2 * Real.pi / (M : ℝ) * unitBumpMoment 1 := by
    refine (intervalIntegral.norm_integral_le_integral_norm (by positivity)).trans_eq ?_
    rw [intervalIntegral.integral_congr
      (g := fun θ ↦ (periodicBump M j (θ : AddCircle (2 * Real.pi))) ^ ((1 : ℝ≥0) : ℝ))
      fun θ _ ↦ by
        rw [norm_smul, fourier_apply, Circle.norm_coe, one_mul, Complex.norm_real,
          Real.norm_of_nonneg (periodicBump_nonneg M j _)]
        dsimp only; rw [NNReal.coe_one, Real.rpow_one]]
    exact intervalIntegral_periodicBump_rpow hM j le_rfl
  have hmom := unitBumpMoment_le_half (p := 1) le_rfl
  calc _ ≤ 1 / (2 * Real.pi) * (2 * Real.pi / (M : ℝ) * unitBumpMoment 1) := by gcongr
    _ ≤ 1 / (2 * Real.pi) * (2 * Real.pi / (M : ℝ) * (1 / 2)) := by gcongr
    _ = (1 / 2 : ℝ) * (M : ℝ)⁻¹ := by field_simp [Real.pi_ne_zero]
    _ ≤ 120 * (M : ℝ)⁻¹ := by gcongr; norm_num

private lemma norm_fourierCoeff_periodicBump_le_rpow_two {M : ℕ} (hM : 1 ≤ M) (j : Fin M)
    {k : ℤ} (hk : k ≠ 0) :
    ‖fourierCoeff (fun x : AddCircle (2 * Real.pi) ↦ (periodicBump M j x : ℂ)) k‖ ≤
      120 * (M : ℝ)⁻¹ * ((M : ℝ) / |(k : ℝ)|) ^ 2 := by
  have hMp : (0 : ℝ) < M := Nat.cast_pos.mpr hM
  have hk_ne : (k : ℂ) ≠ 0 := Int.cast_ne_zero.mpr hk
  have hk_abs_pos : 0 < |(k : ℝ)| := abs_pos.mpr (Int.cast_ne_zero.mpr hk)
  let c : ℝ := (M : ℝ) / (2 * Real.pi)
  have hc_pos : 0 < c := by positivity
  let ψ₀ : ℝ → ℂ := fun θ ↦ (unitBump (c * θ - (j : ℝ)) : ℂ)
  let ψ₁ : ℝ → ℂ := fun θ ↦ ((c * unitBumpDeriv (c * θ - (j : ℝ)) : ℝ) : ℂ)
  let ψ₂ : ℝ → ℂ := fun θ ↦ ((c ^ 2 * unitBumpDeriv2 (c * θ - (j : ℝ)) : ℝ) : ℂ)
  have hlin (θ : ℝ) : HasDerivAt (fun x : ℝ ↦ c * x - (j : ℝ)) c θ := by
    simpa using ((hasDerivAt_id θ).const_mul c).sub_const (j : ℝ)
  have hψ₀_deriv (θ : ℝ) : HasDerivAt ψ₀ (ψ₁ θ) θ := by
    have hr : HasDerivAt (fun x : ℝ ↦ unitBump (c * x - (j : ℝ)))
        (unitBumpDeriv (c * θ - (j : ℝ)) * c) θ := by
      simpa [Function.comp_def] using (hasDerivAt_unitBump (c * θ - (j : ℝ))).comp θ (hlin θ)
    convert hr.ofReal_comp using 1; dsimp [ψ₁]; push_cast; ring
  have hψ₁_deriv (θ : ℝ) : HasDerivAt ψ₁ (ψ₂ θ) θ := by
    have hc : HasDerivAt (fun x : ℝ ↦ unitBumpDeriv (c * x - (j : ℝ)))
        (unitBumpDeriv2 (c * θ - (j : ℝ)) * c) θ := by
      simpa [Function.comp_def] using (hasDerivAt_unitBumpDeriv (c * θ - (j : ℝ))).comp θ (hlin θ)
    convert (hc.const_mul c).ofReal_comp using 1; dsimp [ψ₂]; push_cast; ring
  have harg2pi : 3 / 4 ≤ c * (2 * Real.pi) - (j : ℝ) := by
    have hj : (j : ℝ) + 1 ≤ (M : ℝ) := by exact_mod_cast j.isLt
    rw [show c * (2 * Real.pi) = (M : ℝ) by dsimp [c]; field_simp [Real.pi_ne_zero]]; linarith
  have hψ₀_0 : ψ₀ 0 = 0 := by
    dsimp [ψ₀]; rw [unitBump_of_le_quarter (by linarith [(Nat.cast_nonneg j : (0 : ℝ) ≤ j)]),
      Complex.ofReal_zero]
  have hψ₀_2pi : ψ₀ (2 * Real.pi) = 0 := by
    dsimp [ψ₀]; rw [unitBump_of_three_quarters_le harg2pi, Complex.ofReal_zero]
  have hψ₁_0 : ψ₁ 0 = 0 := by
    dsimp [ψ₁]; rw [unitBumpDeriv_eq_zero_of_not_mem_Ioo (fun h ↦ by
      linarith [(Nat.cast_nonneg j : (0 : ℝ) ≤ j), h.1]), mul_zero, Complex.ofReal_zero]
  have hψ₁_2pi : ψ₁ (2 * Real.pi) = 0 := by
    dsimp [ψ₁]; rw [unitBumpDeriv_eq_zero_of_not_mem_Ioo (fun h ↦ by linarith [h.2]),
      mul_zero, Complex.ofReal_zero]
  let e : ℝ → ℂ := fun θ ↦ Complex.exp (-Complex.I * (k : ℂ) * (θ : ℂ))
  let E : ℝ → ℂ := fun θ ↦ e θ / (-Complex.I * (k : ℂ))
  have hIk_ne : -Complex.I * (k : ℂ) ≠ 0 := mul_ne_zero (neg_ne_zero.mpr Complex.I_ne_zero) hk_ne
  have hE_deriv (θ : ℝ) : HasDerivAt E (e θ) θ := by
    have hexp : HasDerivAt e (e θ * (-Complex.I * (k : ℂ))) θ :=
      (Complex.hasDerivAt_exp _).comp θ (by
        simpa using (Complex.ofRealCLM.hasDerivAt (x := θ)).const_mul (-Complex.I * (k : ℂ)))
    convert hexp.div_const (-Complex.I * (k : ℂ)) using 1
    exact (mul_div_cancel_right₀ _ hIk_ne).symm
  have hibp_step : ∀ {ψ ψ' : ℝ → ℂ},
      (∀ θ : ℝ, HasDerivAt ψ (ψ' θ) θ) → Continuous ψ' → ψ 0 = 0 → ψ (2 * Real.pi) = 0 →
      ∫ θ in (0 : ℝ)..(2 * Real.pi), e θ * ψ θ =
        (1 / (Complex.I * (k : ℂ))) * ∫ θ in (0 : ℝ)..(2 * Real.pi), e θ * ψ' θ := by
    intro ψ ψ' hψ hψ'_cont hψ0 hψ2pi
    have h := intervalIntegral.integral_mul_deriv_eq_deriv_mul (a := 0) (b := 2 * Real.pi)
      (fun θ _ ↦ hE_deriv θ) (fun θ _ ↦ hψ θ)
      ((Complex.continuous_exp.comp (by fun_prop)).intervalIntegrable _ _)
      (hψ'_cont.intervalIntegrable _ _)
    rw [hψ2pi, hψ0, mul_zero, mul_zero, sub_zero, zero_sub,
      show ∫ θ in (0 : ℝ)..(2 * Real.pi), E θ * ψ' θ =
          (1 / (-Complex.I * (k : ℂ))) * ∫ θ in (0 : ℝ)..(2 * Real.pi), e θ * ψ' θ by
        rw [← intervalIntegral.integral_const_mul]
        exact intervalIntegral.integral_congr fun θ _ ↦ by dsimp [E]; ring] at h
    rw [show ∫ θ in (0 : ℝ)..(2 * Real.pi), e θ * ψ θ =
        -(1 / (-Complex.I * (k : ℂ))) * ∫ θ in (0 : ℝ)..(2 * Real.pi), e θ * ψ' θ by
      field_simp [hk_ne, Complex.I_ne_zero] at h ⊢; linear_combination h]
    congr 1; field_simp [hk_ne, Complex.I_ne_zero]
  have hunitBumpDeriv_cont : Continuous unitBumpDeriv :=
    (contDiff_unitBump.continuous_deriv (by norm_num)).congr fun t ↦ (hasDerivAt_unitBump t).deriv
  have hibp1 := hibp_step hψ₀_deriv
    (Complex.continuous_ofReal.comp ((hunitBumpDeriv_cont.comp (by fun_prop)).const_mul c))
    hψ₀_0 hψ₀_2pi
  have hibp2 := hibp_step hψ₁_deriv
    (Complex.continuous_ofReal.comp
      ((continuous_unitBumpDeriv2.comp (by fun_prop)).const_mul (c ^ 2))) hψ₁_0 hψ₁_2pi
  rw [fourierCoeff_eq_intervalIntegral _ _ 0, zero_add,
    intervalIntegral.integral_congr (g := fun θ ↦ e θ * ψ₀ θ) fun θ hθ ↦ by
      rw [Set.uIcc_of_le (by positivity)] at hθ
      rw [periodicBump_coe_of_mem_Icc hM j hθ, smul_eq_mul, fourier_coe_apply,
        show 2 * (Real.pi : ℂ) * Complex.I * ((-k : ℤ) : ℂ) * (θ : ℂ) / ((2 * Real.pi : ℝ) : ℂ) =
          -Complex.I * (k : ℂ) * (θ : ℂ) by push_cast; field_simp [Real.pi_ne_zero],
        show (M : ℝ) * θ / (2 * Real.pi) - (j : ℝ) = c * θ - (j : ℝ) by dsimp [c]; ring],
    hibp1, hibp2, norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity), norm_mul, norm_mul,
    norm_div, norm_one, norm_mul, Complex.norm_I, one_mul, Complex.norm_intCast]
  let a : ℝ := 2 * Real.pi * (j : ℝ) / (M : ℝ) + Real.pi / (2 * (M : ℝ))
  let b : ℝ := 2 * Real.pi * (j : ℝ) / (M : ℝ) + 3 * Real.pi / (2 * (M : ℝ))
  have ha0 : 0 ≤ a := by dsimp [a]; positivity
  have hab : a ≤ b := by dsimp [a, b]; gcongr; linarith [Real.pi_pos]
  have hb2pi : b ≤ 2 * Real.pi := by
    dsimp [b]; have hj : (j : ℝ) + 1 ≤ (M : ℝ) := by exact_mod_cast j.isLt
    rw [div_add_div _ _ hMp.ne' (by positivity), div_le_iff₀ (by positivity)]
    have h1 : 2 * Real.pi * (j : ℝ) * (2 * (M : ℝ)) + (M : ℝ) * (3 * Real.pi) =
        Real.pi * (4 * (j : ℝ) * (M : ℝ) + 3 * (M : ℝ)) := by ring
    have h2 : 2 * Real.pi * ((M : ℝ) * (2 * (M : ℝ))) =
        Real.pi * (4 * (M : ℝ) * (M : ℝ)) := by ring
    rw [h1, h2]; exact mul_le_mul_of_nonneg_left (by nlinarith) Real.pi_pos.le
  have hcont_ψ₂ : Continuous fun θ ↦ e θ * ψ₂ θ :=
    (Complex.continuous_exp.comp (by fun_prop)).mul
      (Complex.continuous_ofReal.comp ((continuous_unitBumpDeriv2.comp (by fun_prop)).const_mul _))
  have hint_norm : ‖∫ θ in (0 : ℝ)..(2 * Real.pi), e θ * ψ₂ θ‖ ≤ (b - a) * (c ^ 2 * 960) := by
    let ind : ℝ → ℝ := (Set.Icc a b).indicator fun _ ↦ c ^ 2 * 960
    have hind_int : IntervalIntegrable ind volume 0 (2 * Real.pi) :=
      intervalIntegrable_iff.mpr ((integrableOn_const
        (hs := measure_Ioc_lt_top.ne)).indicator measurableSet_Icc)
    refine (intervalIntegral.norm_integral_le_integral_norm (by positivity)).trans
      ((intervalIntegral.integral_mono_on (g := ind) (by positivity)
        (hcont_ψ₂.norm.intervalIntegrable _ _) hind_int fun θ _ ↦ ?_).trans_eq ?_)
    · have he_norm : ‖e θ‖ = 1 := by
        dsimp [e]; rw [show -Complex.I * (k : ℂ) * (θ : ℂ) = (((-(k : ℝ) * θ : ℝ) : ℂ) * Complex.I)
          by push_cast; ring, Complex.norm_exp_ofReal_mul_I]
      rw [norm_mul, he_norm, one_mul]; dsimp [ψ₂, ind]
      rw [Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_of_pos (sq_pos_of_pos hc_pos)]
      by_cases hθab : θ ∈ Set.Icc a b
      · rw [Set.indicator_of_mem hθab]
        exact mul_le_mul_of_nonneg_left (abs_unitBumpDeriv2_le _) (sq_nonneg c)
      · rw [Set.indicator_of_notMem hθab,
          unitBumpDeriv2_eq_zero_of_not_mem_Ioo (by
            have hnot : θ ∉ Set.Ioo a b := fun h ↦ hθab (Set.Ioo_subset_Icc_self h)
            simpa [c, div_mul_eq_mul_div] using periodicBump_arg_not_mem_Ioo hM j hnot),
          abs_zero, mul_zero]
    · dsimp [ind]
      rw [intervalIntegral.integral_of_le (by positivity),
        MeasureTheory.integral_indicator_const _ measurableSet_Icc,
        Measure.real, Measure.restrict_apply measurableSet_Icc, smul_eq_mul]
      have hvol : volume (Set.Icc a b ∩ Set.Ioc 0 (2 * Real.pi)) = ENNReal.ofReal (b - a) :=
        le_antisymm ((measure_mono Set.inter_subset_left).trans_eq Real.volume_Icc)
          (Real.volume_Ioo.symm.trans_le (measure_mono fun x hx ↦
            ⟨⟨hx.1.le, hx.2.le⟩, ⟨lt_of_le_of_lt ha0 hx.1, hx.2.le.trans hb2pi⟩⟩))
      rw [hvol, ENNReal.toReal_ofReal (sub_nonneg.mpr hab)]
  calc _ ≤ 1 / (2 * Real.pi) * (1 / |(k : ℝ)| * (1 / |(k : ℝ)| *
          ((b - a) * (c ^ 2 * 960)))) := by gcongr
    _ = (120 / Real.pi ^ 2) * (M : ℝ)⁻¹ * ((M : ℝ) / |(k : ℝ)|) ^ 2 := by
        rw [show b - a = Real.pi / (M : ℝ) by dsimp [a, b]; ring]; dsimp [c]
        field_simp [Real.pi_ne_zero, hMp.ne', hk_abs_pos.ne']; ring
    _ ≤ 120 * (M : ℝ)⁻¹ * ((M : ℝ) / |(k : ℝ)|) ^ 2 := by
        have hdiv : 120 / Real.pi ^ 2 ≤ 120 :=
          div_le_self (by norm_num) (by nlinarith [Real.two_le_pi])
        gcongr

/-- **Rapid Fourier coefficient decay of a single periodic bump**: for `1 ≤ M`, `j : Fin M`, and
`k : ℤ` (`k ≠ 0`), `‖fourierCoeff (fun x ↦ (periodicBump M j x : ℂ)) k‖` is at most
`120 * (M : ℝ)⁻¹ * min 1 (((M : ℝ) / |(k : ℝ)|) ^ 2)`. -/
theorem fourierCoeff_periodicBump_bound {M : ℕ} (hM : 1 ≤ M) (j : Fin M) {k : ℤ} (hk : k ≠ 0) :
    ‖fourierCoeff (fun x : AddCircle (2 * Real.pi) ↦ (periodicBump M j x : ℂ)) k‖ ≤
      120 * (M : ℝ)⁻¹ * min 1 (((M : ℝ) / |(k : ℝ)|) ^ 2) := by
  have hMp : (0 : ℝ) < M := Nat.cast_pos.mpr hM
  rw [mul_min_of_nonneg _ _ (by positivity)]
  exact le_min (by simpa using norm_fourierCoeff_periodicBump_le_inv hM j k)
    (norm_fourierCoeff_periodicBump_le_rpow_two hM j hk)

/-- **Rapid Fourier coefficient decay of periodic bump synthesis**: for `1 ≤ M`, `1 ≤ p`
(`p : ℝ≥0`), `c : Fin M → ℝ`, and `k : ℤ` (`k ≠ 0`),
`‖fourierCoeff (fun x ↦ (periodicBumpSynthesis M c x : ℂ)) k‖` is bounded by
`120 * (M : ℝ) ^ (-(1 : ℝ) / p) * min 1 (((M : ℝ) / |(k : ℝ)|) ^ 2) * ‖WithLp.toLp p c‖`. -/
theorem fourierCoeff_periodicBumpSynthesis_bound {M : ℕ} (hM : 1 ≤ M) {p : ℝ≥0} (hp : 1 ≤ p)
    (c : Fin M → ℝ) {k : ℤ} (hk : k ≠ 0) :
    ‖fourierCoeff (fun x : AddCircle (2 * Real.pi) ↦ (periodicBumpSynthesis M c x : ℂ)) k‖ ≤
      120 * (M : ℝ) ^ (-(1 : ℝ) / p) * min 1 (((M : ℝ) / |(k : ℝ)|) ^ 2) *
        ‖WithLp.toLp (p : ℝ≥0∞) c‖ := by
  have hMp : (0 : ℝ) < M := Nat.cast_pos.mpr hM
  have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast zero_lt_one.trans_le hp
  have hsum_fc : fourierCoeff (fun x : AddCircle (2 * Real.pi) ↦
        (periodicBumpSynthesis M c x : ℂ)) k =
      ∑ j : Fin M, (c j : ℂ) *
        fourierCoeff (fun x : AddCircle (2 * Real.pi) ↦ (periodicBump M j x : ℂ)) k := by
    let F : Fin M → AddCircle (2 * Real.pi) → ℂ :=
      fun j x ↦ (c j : ℂ) * (periodicBump M j x : ℂ)
    have hF_eq : (fun x : AddCircle (2 * Real.pi) ↦ (periodicBumpSynthesis M c x : ℂ)) =
        ∑ j ∈ Finset.univ, F j := by
      ext x; simp [F, periodicBumpSynthesis_apply, Complex.ofReal_sum]
    have hF_int (j : Fin M) : Integrable (F j) haarAddCircle :=
      (by fun_prop : Continuous (F j)).integrable_of_hasCompactSupport (.of_compactSpace _)
    rw [hF_eq, congr_fun (fourierCoeff_sum Finset.univ F fun j _ ↦ hF_int j) k]
    simp only [F, Finset.sum_apply, fourierCoeff_const_mul]
  have hholder : ∑ j : Fin M, |c j| ≤ (M : ℝ) ^ (1 - 1 / (p : ℝ)) * ‖WithLp.toLp (p : ℝ≥0∞) c‖ := by
    rcases eq_or_lt_of_le hp with rfl | hp_gt
    · rw [PiLp.norm_eq_sum (by simp)]; simp
    · have hconj := Real.HolderConjugate.conjExponent (by exact_mod_cast hp_gt : 1 < (p : ℝ))
      have h := Real.inner_le_Lp_mul_Lq_of_nonneg (s := Finset.univ) hconj
        (fun j _ ↦ abs_nonneg (c j)) (fun _ _ ↦ zero_le_one)
      simp only [mul_one, Real.one_rpow, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul] at h
      rw [show (∑ j : Fin M, |c j| ^ (p : ℝ)) ^ (1 / (p : ℝ)) = ‖WithLp.toLp (p : ℝ≥0∞) c‖ by
          rw [PiLp.norm_eq_sum (by simpa using hp_pos)]; simp [Real.norm_eq_abs],
        show 1 / Real.conjExponent (p : ℝ) = 1 - 1 / (p : ℝ) by
          have := hconj.inv_add_inv_eq_one; rw [one_div, one_div]; linarith, mul_comm] at h
      exact h
  have hM_pow : (M : ℝ)⁻¹ * (M : ℝ) ^ (1 - 1 / (p : ℝ)) = (M : ℝ) ^ (-(1 : ℝ) / p) := by
    rw [← Real.rpow_neg_one, ← Real.rpow_add hMp]; congr 1; ring
  calc _ ≤ ∑ j : Fin M, |c j| * (120 * (M : ℝ)⁻¹ * min 1 (((M : ℝ) / |(k : ℝ)|) ^ 2)) := by
        rw [hsum_fc]
        exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ ↦ by
          rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
          exact mul_le_mul_of_nonneg_left (fourierCoeff_periodicBump_bound hM j hk) (abs_nonneg _))
    _ ≤ (120 * (M : ℝ)⁻¹ * min 1 (((M : ℝ) / |(k : ℝ)|) ^ 2)) *
          ((M : ℝ) ^ (1 - 1 / (p : ℝ)) * ‖WithLp.toLp (p : ℝ≥0∞) c‖) := by
        rw [← Finset.sum_mul, mul_comm]; gcongr
    _ = 120 * ((M : ℝ)⁻¹ * (M : ℝ) ^ (1 - 1 / (p : ℝ))) *
          min 1 (((M : ℝ) / |(k : ℝ)|) ^ 2) * ‖WithLp.toLp (p : ℝ≥0∞) c‖ := by ring
    _ = 120 * (M : ℝ) ^ (-(1 : ℝ) / p) * min 1 (((M : ℝ) / |(k : ℝ)|) ^ 2) *
          ‖WithLp.toLp (p : ℝ≥0∞) c‖ := by rw [hM_pow]

end AddCircle

end

end
