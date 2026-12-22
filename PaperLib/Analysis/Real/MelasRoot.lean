/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# The Melas Bellman Function, Its Inverse `ω_p`, and the Auxiliary Ratio `α_q`

This module develops the real-analysis theory of the Melas function
`Real.melasFunc p z = p * z ^ (p - 1) - (p - 1) * z ^ p`, its canonical inverse branch
`Real.melasOmega p : [0, 1] → [1, p / (p - 1)]`, and the auxiliary ratio
`Real.melasAlpha q s = melasOmega q s ^ q / s - 1` arising in sharp $L^p$ Bellman-function bounds
for the dyadic maximal operator.

For `1 < p`, `H_p(z) = p z^{p-1} - (p - 1) z^p` satisfies `H_p'(z) = p(p - 1) z^{p - 2} (1 - z)`
for `z > 0`, so `H_p` is strictly increasing on `(0, 1]`, attains its unique global maximum `1` on
`(0, ∞)` at `z = 1`, is strictly decreasing on `[1, ∞)`, and maps `[1, p / (p - 1)]` bijectively
and continuously onto `[0, 1]` with `H_p(1) = 1` and `H_p(p / (p - 1)) = 0`. Consequently, the
canonical inverse `ω_p = Real.melasOmega p` is well-defined, continuous, and strictly decreasing on
`[0, 1]`, differentiable on `(0, 1)` with exact derivative
`-(p * (p - 1) * ω_p(s) ^ (p - 2) * (ω_p(s) - 1))⁻¹`, and admits the closed quadratic formula
`ω_2(s) = 1 + √(1 - s)`. For `1 < q`, the auxiliary ratio
`α_q(s) = ω_q(s)^q / s - 1 = (q ω_q(s)⁻¹ - (q - 1))⁻¹ - 1` is strictly decreasing and positive on
`(0, 1)` with `α_q(1) = 0`.

## Main declarations

* `Real.melasFunc`: the Melas function `p * z ^ (p - 1) - (p - 1) * z ^ p`.
* `Real.melasFunc_def`, `Real.melasFunc_one`, `Real.melasFunc_conj`, `Real.hasDerivAt_melasFunc`,
  `Real.continuousOn_melasFunc_Ici`, `Real.strictMonoOn_melasFunc_Ioc`,
  `Real.strictAntiOn_melasFunc_Ici`: algebraic evaluations, derivative, continuity, and piecewise
  monotonicity of `melasFunc`.
* `Real.melasFunc_le_one`, `Real.melasFunc_lt_one_of_ne`, `Real.melasFunc_eq_one_iff`,
  `Real.melasFunc_mem_Icc`, `Real.existsUnique_melasFunc_eq`: global maximum characterization on
  `(0, ∞)` and unique solvability of `melasFunc p z = s` on `[1, p / (p - 1)]`.
* `Real.melasOmega`: canonical inverse `ω_p : [0, 1] → [1, p / (p - 1)]` of `melasFunc p`
  (totalized to `0` off `(1, ∞) × [0, 1]`).
* `Real.melasOmega_def`, `Real.melasOmega_mem_Icc`, `Real.melasOmega_mem_Ico`,
  `Real.melasOmega_mem_Ioo`, `Real.one_le_melasOmega`, `Real.one_lt_melasOmega`,
  `Real.melasOmega_le_conj`, `Real.melasOmega_lt_conj`, `Real.melasFunc_melasOmega`,
  `Real.melasOmega_melasFunc`, `Real.eq_melasOmega_iff`, `Real.melasOmega_one`,
  `Real.melasOmega_zero`: complete guarded domain, inverse, and endpoint API for `melasOmega`.
* `Real.strictAntiOn_melasOmega`, `Real.continuousOn_melasOmega`, `Real.hasDerivAt_melasOmega`,
  `Real.melasOmega_two`: strict antitonicity, continuity, exact derivative on `(0, 1)`, and
  quadratic formula `ω_2(s) = 1 + √(1 - s)`.
* `Real.melasAlpha`, `Real.melasAlpha_def`, `Real.melasAlpha_one`, `Real.melasAlpha_eq_div`,
  `Real.melasAlpha_pos`, `Real.melasAlpha_nonneg`, `Real.strictAntiOn_melasAlpha`: the auxiliary
  ratio `α_q(s) = ω_q(s) ^ q / s - 1`, its `H_q`-eliminated rational form, positivity on `(0, 1)`,
  and strict antitonicity on `(0, 1]`.
* `Real.melasOmega_two_three_fourths`, `Real.melasAlpha_two_three_fourths`,
  `Real.melasFunc_two_strict_lt_one`, `Real.melasFunc_one_eq_one`: nontrivial rational evaluation
  witnesses and sharpness at `p = 1`.

## References

* Eleftherios N. Nikolidakis, *Sharp upper bounds for integral quantities related to the Bellman
  function of three variables of the dyadic maximal operator*, arXiv:2312.05498 (2023) (source
  licensed under CC BY 4.0).
-/

@[expose] public section

open Filter Set
open scoped Topology

namespace Real

/-! ### The Melas Bellman function `melasFunc` -/

section MelasFunc

/-- The Melas Bellman function `H_p(z) = p * z ^ (p - 1) - (p - 1) * z ^ p`. -/
noncomputable def melasFunc (p z : ℝ) : ℝ :=
  p * z ^ (p - 1) - (p - 1) * z ^ p

/-- Definitional expansion of `Real.melasFunc`. -/
theorem melasFunc_def (p z : ℝ) :
    melasFunc p z = p * z ^ (p - 1) - (p - 1) * z ^ p := rfl

/-- Evaluation at `z = 1`: `melasFunc p 1 = 1` for every `p : ℝ`. -/
@[simp, grind =]
theorem melasFunc_one (p : ℝ) : melasFunc p 1 = 1 := by
  simp [melasFunc_def]

/-- Evaluation at the conjugate endpoint `z = p / (p - 1)`: `melasFunc p (p / (p - 1)) = 0` for
`1 < p`. -/
theorem melasFunc_conj {p : ℝ} (hp : 1 < p) : melasFunc p (p / (p - 1)) = 0 := by
  have hp1 : 0 < p - 1 := sub_pos.mpr hp
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hpos : 0 < p / (p - 1) := div_pos hp0 hp1
  rw [melasFunc_def]
  have hpow : (p / (p - 1)) ^ p = (p / (p - 1)) ^ (p - 1) * (p / (p - 1)) := by
    rw [Real.rpow_sub_one hpos.ne']
    field_simp [hpos.ne']
  rw [hpow]
  have hmul : (p - 1) * ((p / (p - 1)) ^ (p - 1) * (p / (p - 1))) =
      p * (p / (p - 1)) ^ (p - 1) := by
    field_simp [hp1.ne']
  linarith

/-- Exact derivative of `melasFunc p` at any `z > 0`:
`HasDerivAt (melasFunc p) (p * (p - 1) * z ^ (p - 2) * (1 - z)) z`. -/
theorem hasDerivAt_melasFunc (p : ℝ) {z : ℝ} (hz : 0 < z) :
    HasDerivAt (melasFunc p) (p * (p - 1) * z ^ (p - 2) * (1 - z)) z := by
  have h1 : HasDerivAt (fun x : ℝ ↦ x ^ (p - 1)) ((p - 1) * z ^ ((p - 1) - 1)) z :=
    Real.hasDerivAt_rpow_const (Or.inl hz.ne')
  have h2 : HasDerivAt (fun x : ℝ ↦ x ^ p) (p * z ^ (p - 1)) z :=
    Real.hasDerivAt_rpow_const (Or.inl hz.ne')
  have hcomb : HasDerivAt (fun x : ℝ ↦ p * x ^ (p - 1) - (p - 1) * x ^ p)
      (p * ((p - 1) * z ^ ((p - 1) - 1)) - (p - 1) * (p * z ^ (p - 1))) z :=
    (h1.const_mul p).sub (h2.const_mul (p - 1))
  have hfn : (fun x : ℝ ↦ p * x ^ (p - 1) - (p - 1) * x ^ p) = melasFunc p := by
    ext x
    exact (melasFunc_def p x).symm
  rw [hfn] at hcomb
  refine hcomb.congr_deriv ?_
  have hpow : z ^ (p - 1) = z ^ (p - 2) * z := by
    conv_lhs => rw [show p - 1 = (p - 2) + 1 by ring]
    rw [Real.rpow_add_one hz.ne']
  rw [show (p - 1 : ℝ) - 1 = p - 2 by ring, hpow]
  ring

/-- Continuity of `melasFunc p` on `Set.Ici 0` for `1 < p`. -/
theorem continuousOn_melasFunc_Ici {p : ℝ} (hp : 1 < p) :
    ContinuousOn (melasFunc p) (Set.Ici 0) := by
  have hfn : melasFunc p = fun z : ℝ ↦ p * z ^ (p - 1) - (p - 1) * z ^ p := by
    ext z
    exact melasFunc_def p z
  rw [hfn]
  have hp0 : 0 ≤ p := (zero_lt_one.trans hp).le
  have hp1 : 0 ≤ p - 1 := sub_nonneg.mpr hp.le
  exact (continuousOn_const.mul ((Real.continuous_rpow_const hp1).continuousOn)).sub
    (continuousOn_const.mul ((Real.continuous_rpow_const hp0).continuousOn))

/-- For `1 < p`, `melasFunc p` is strictly increasing on `(0, 1]`. -/
theorem strictMonoOn_melasFunc_Ioc {p : ℝ} (hp : 1 < p) :
    StrictMonoOn (melasFunc p) (Set.Ioc 0 1) := by
  refine strictMonoOn_of_hasDerivWithinAt_pos (convex_Ioc 0 1)
    (f' := fun z ↦ p * (p - 1) * z ^ (p - 2) * (1 - z)) ?_ ?_ ?_
  · exact (continuousOn_melasFunc_Ici hp).mono fun z hz ↦ hz.1.le
  · intro z hz
    rw [interior_Ioc] at hz
    exact (hasDerivAt_melasFunc p hz.1).hasDerivWithinAt
  · intro z hz
    rw [interior_Ioc] at hz
    have hp0 : 0 < p := zero_lt_one.trans hp
    have hp1 : 0 < p - 1 := sub_pos.mpr hp
    have hpow : 0 < z ^ (p - 2) := Real.rpow_pos_of_pos hz.1 (p - 2)
    have h1z : 0 < 1 - z := sub_pos.mpr hz.2
    positivity

/-- For `1 < p`, `melasFunc p` is strictly decreasing on `[1, ∞)`. -/
theorem strictAntiOn_melasFunc_Ici {p : ℝ} (hp : 1 < p) :
    StrictAntiOn (melasFunc p) (Set.Ici 1) := by
  refine strictAntiOn_of_hasDerivWithinAt_neg (convex_Ici 1)
    (f' := fun z ↦ p * (p - 1) * z ^ (p - 2) * (1 - z)) ?_ ?_ ?_
  · exact (continuousOn_melasFunc_Ici hp).mono (Set.Ici_subset_Ici.mpr zero_le_one)
  · intro z hz
    rw [interior_Ici] at hz
    exact (hasDerivAt_melasFunc p (zero_lt_one.trans hz)).hasDerivWithinAt
  · intro z hz
    rw [interior_Ici] at hz
    have hp0 : 0 < p := zero_lt_one.trans hp
    have hp1 : 0 < p - 1 := sub_pos.mpr hp
    have hz0 : 0 < z := zero_lt_one.trans hz
    have hpow : 0 < z ^ (p - 2) := Real.rpow_pos_of_pos hz0 (p - 2)
    have hneg : 1 - z < 0 := sub_neg.mpr hz
    exact mul_neg_of_pos_of_neg (mul_pos (mul_pos hp0 hp1) hpow) hneg

/-- Global maximum on `(0, ∞)`: for `1 < p` and `0 < z`, `melasFunc p z ≤ 1`. -/
theorem melasFunc_le_one {p z : ℝ} (hp : 1 < p) (hz : 0 < z) : melasFunc p z ≤ 1 := by
  rcases le_or_gt z 1 with hz1 | hz1
  · simpa only [melasFunc_one] using
      (strictMonoOn_melasFunc_Ioc hp).monotoneOn ⟨hz, hz1⟩ ⟨zero_lt_one, le_rfl⟩ hz1
  · simpa only [melasFunc_one] using
      (strictAntiOn_melasFunc_Ici hp).antitoneOn (Set.mem_Ici.mpr le_rfl)
        (Set.mem_Ici.mpr hz1.le) hz1.le

/-- Strict global maximum on `(0, ∞) \ {1}`: for `1 < p`, `0 < z`, and `z ≠ 1`,
`melasFunc p z < 1`. -/
theorem melasFunc_lt_one_of_ne {p z : ℝ} (hp : 1 < p) (hz : 0 < z) (hne : z ≠ 1) :
    melasFunc p z < 1 := by
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · simpa only [melasFunc_one] using
      strictMonoOn_melasFunc_Ioc hp ⟨hz, hlt.le⟩ ⟨zero_lt_one, le_rfl⟩ hlt
  · simpa only [melasFunc_one] using
      strictAntiOn_melasFunc_Ici hp (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr hgt.le) hgt

/-- Unique global maximizer characterization on `(0, ∞)`: for `1 < p` and `0 < z`,
`melasFunc p z = 1 ↔ z = 1`. -/
theorem melasFunc_eq_one_iff {p z : ℝ} (hp : 1 < p) (hz : 0 < z) :
    melasFunc p z = 1 ↔ z = 1 := by
  constructor
  · intro h
    by_contra hne
    exact (melasFunc_lt_one_of_ne hp hz hne).ne h
  · rintro rfl
    exact melasFunc_one p

/-- For `1 < p`, `melasFunc p` maps `[1, p / (p - 1)]` into `[0, 1]`. -/
theorem melasFunc_mem_Icc {p z : ℝ} (hp : 1 < p) (hz : z ∈ Set.Icc 1 (p / (p - 1))) :
    melasFunc p z ∈ Set.Icc 0 1 := by
  have hp1 : 0 < p - 1 := sub_pos.mpr hp
  have h1c : 1 ≤ p / (p - 1) := (one_le_div hp1).mpr (by linarith)
  have hanti := (strictAntiOn_melasFunc_Ici hp).antitoneOn
  have hge0 : 0 ≤ melasFunc p z := by
    rw [← melasFunc_conj hp]
    exact hanti (Set.mem_Ici.mpr hz.1) (Set.mem_Ici.mpr h1c) hz.2
  have hle1 : melasFunc p z ≤ 1 := by
    rw [← melasFunc_one p]
    exact hanti (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr hz.1) hz.1
  exact ⟨hge0, hle1⟩

/-- Existence and uniqueness of the solution to `melasFunc p z = s` on `[1, p / (p - 1)]` for
every `1 < p` and `s ∈ [0, 1]`. -/
theorem existsUnique_melasFunc_eq {p s : ℝ} (hp : 1 < p) (hs : s ∈ Set.Icc 0 1) :
    ∃! z : ℝ, z ∈ Set.Icc 1 (p / (p - 1)) ∧ melasFunc p z = s := by
  have hp1 : 0 < p - 1 := sub_pos.mpr hp
  have h1c : 1 ≤ p / (p - 1) := (one_le_div hp1).mpr (by linarith)
  have hcont : ContinuousOn (melasFunc p) (Set.Icc 1 (p / (p - 1))) :=
    (continuousOn_melasFunc_Ici hp).mono fun z hz ↦ zero_le_one.trans hz.1
  have hs' : s ∈ Set.Icc (melasFunc p (p / (p - 1))) (melasFunc p 1) := by
    rw [melasFunc_conj hp, melasFunc_one]
    exact hs
  obtain ⟨z, hz_mem, hz_eq⟩ := intermediate_value_Icc' h1c hcont hs'
  refine ⟨z, ⟨hz_mem, hz_eq⟩, fun w ⟨hw_mem, hw_eq⟩ ↦ ?_⟩
  exact (strictAntiOn_melasFunc_Ici hp).injOn hw_mem.1 hz_mem.1 (hw_eq.trans hz_eq.symm)

end MelasFunc

/-! ### The inverse branch `melasOmega` -/

section MelasOmega

/-- The canonical inverse branch `ω_p : [0, 1] → [1, p / (p - 1)]` of `melasFunc p` for `1 < p`,
characterized by `melasFunc p (melasOmega p s) = s` and `1 ≤ melasOmega p s ≤ p / (p - 1)`
(totalized to `0` off `(1, ∞) × [0, 1]`). -/
noncomputable def melasOmega (p s : ℝ) : ℝ :=
  if hp : 1 < p then
    if hs : s ∈ Set.Icc (0 : ℝ) 1 then
      Classical.choose (existsUnique_melasFunc_eq hp hs).exists
    else 0
  else 0

/-- Definitional expansion of `Real.melasOmega`. -/
theorem melasOmega_def (p s : ℝ) :
    melasOmega p s =
      if hp : 1 < p then
        if hs : s ∈ Set.Icc (0 : ℝ) 1 then
          Classical.choose (existsUnique_melasFunc_eq hp hs).exists
        else 0
      else 0 := rfl

/-- Off the parameter regime `1 < p`, `Real.melasOmega p s = 0`. -/
@[simp, grind =]
theorem melasOmega_of_le_one {p : ℝ} (hp : p ≤ 1) (s : ℝ) : melasOmega p s = 0 := by
  rw [melasOmega_def]
  split_ifs with h
  · exact False.elim ((not_lt.mpr hp) h)
  · rfl
  · rfl

/-- Off the unit interval `[0, 1]`, `Real.melasOmega p s = 0`. -/
@[simp, grind =]
theorem melasOmega_of_notMem_Icc (p : ℝ) {s : ℝ} (hs : s ∉ Set.Icc (0 : ℝ) 1) :
    melasOmega p s = 0 := by
  rw [melasOmega_def]
  split_ifs <;> simp

/-- Domain enclosure: for `1 < p` and `s ∈ [0, 1]`, `melasOmega p s ∈ [1, p / (p - 1)]`. -/
theorem melasOmega_mem_Icc {p s : ℝ} (hp : 1 < p) (hs : s ∈ Set.Icc 0 1) :
    melasOmega p s ∈ Set.Icc 1 (p / (p - 1)) := by
  simp only [melasOmega_def, hp, ↓reduceDIte, hs]
  exact (Classical.choose_spec (existsUnique_melasFunc_eq hp hs).exists).1

/-- Right-inversion identity: for `1 < p` and `s ∈ [0, 1]`,
`melasFunc p (melasOmega p s) = s`. -/
theorem melasFunc_melasOmega {p s : ℝ} (hp : 1 < p) (hs : s ∈ Set.Icc 0 1) :
    melasFunc p (melasOmega p s) = s := by
  simp only [melasOmega_def, hp, ↓reduceDIte, hs]
  exact (Classical.choose_spec (existsUnique_melasFunc_eq hp hs).exists).2

/-- Uniqueness characterization: for `1 < p`, `s ∈ [0, 1]`, and `z ∈ [1, p / (p - 1)]`,
`z = melasOmega p s ↔ melasFunc p z = s`. -/
theorem eq_melasOmega_iff {p s z : ℝ} (hp : 1 < p) (hs : s ∈ Set.Icc 0 1)
    (hz : z ∈ Set.Icc 1 (p / (p - 1))) :
    z = melasOmega p s ↔ melasFunc p z = s := by
  constructor
  · rintro rfl
    exact melasFunc_melasOmega hp hs
  · intro h
    exact (existsUnique_melasFunc_eq hp hs).unique ⟨hz, h⟩
      ⟨melasOmega_mem_Icc hp hs, melasFunc_melasOmega hp hs⟩

/-- Left-inversion identity: for `1 < p` and `z ∈ [1, p / (p - 1)]`,
`melasOmega p (melasFunc p z) = z`. -/
theorem melasOmega_melasFunc {p z : ℝ} (hp : 1 < p) (hz : z ∈ Set.Icc 1 (p / (p - 1))) :
    melasOmega p (melasFunc p z) = z :=
  ((eq_melasOmega_iff hp (melasFunc_mem_Icc hp hz) hz).mpr rfl).symm

/-- Endpoint value `melasOmega p 1 = 1` for `1 < p`. -/
@[simp, grind =]
theorem melasOmega_one {p : ℝ} (hp : 1 < p) : melasOmega p 1 = 1 := by
  have hp1 : 0 < p - 1 := sub_pos.mpr hp
  have h1c : 1 ≤ p / (p - 1) := (one_le_div hp1).mpr (by linarith)
  exact ((eq_melasOmega_iff hp ⟨zero_le_one, le_rfl⟩ ⟨le_rfl, h1c⟩).mpr (melasFunc_one p)).symm

/-- Endpoint value `melasOmega p 0 = p / (p - 1)` for `1 < p`. -/
@[simp, grind =]
theorem melasOmega_zero {p : ℝ} (hp : 1 < p) : melasOmega p 0 = p / (p - 1) := by
  have hp1 : 0 < p - 1 := sub_pos.mpr hp
  have h1c : 1 ≤ p / (p - 1) := (one_le_div hp1).mpr (by linarith)
  exact ((eq_melasOmega_iff hp ⟨le_rfl, zero_le_one⟩ ⟨h1c, le_rfl⟩).mpr
    (melasFunc_conj hp)).symm

/-- Lower bound `1 ≤ melasOmega p s` for `1 < p` and `s ∈ [0, 1]`. -/
theorem one_le_melasOmega {p s : ℝ} (hp : 1 < p) (hs : s ∈ Set.Icc 0 1) :
    1 ≤ melasOmega p s :=
  (melasOmega_mem_Icc hp hs).1

/-- Conjugate upper bound `melasOmega p s ≤ p / (p - 1)` for `1 < p` and `s ∈ [0, 1]`. -/
theorem melasOmega_le_conj {p s : ℝ} (hp : 1 < p) (hs : s ∈ Set.Icc 0 1) :
    melasOmega p s ≤ p / (p - 1) :=
  (melasOmega_mem_Icc hp hs).2

/-- Strict monotonicity (antitonicity) of `melasOmega p` on `[0, 1]` for `1 < p`. -/
theorem strictAntiOn_melasOmega {p : ℝ} (hp : 1 < p) :
    StrictAntiOn (melasOmega p) (Set.Icc 0 1) := by
  intro s₁ hs₁ s₂ hs₂ hlt
  have hz₁ := melasOmega_mem_Icc hp hs₁
  have hz₂ := melasOmega_mem_Icc hp hs₂
  have hanti := strictAntiOn_melasFunc_Ici hp
  refine (hanti.lt_iff_gt hz₁.1 hz₂.1).mp ?_
  rw [melasFunc_melasOmega hp hs₁, melasFunc_melasOmega hp hs₂]
  exact hlt

/-- Strict conjugate upper bound `melasOmega p s < p / (p - 1)` for `1 < p` and `s ∈ (0, 1]`. -/
theorem melasOmega_lt_conj {p s : ℝ} (hp : 1 < p) (hs : s ∈ Set.Ioc 0 1) :
    melasOmega p s < p / (p - 1) := by
  rw [← melasOmega_zero hp]
  exact strictAntiOn_melasOmega hp ⟨le_rfl, zero_le_one⟩ ⟨hs.1.le, hs.2⟩ hs.1

/-- Half-open enclosure `melasOmega p s ∈ [1, p / (p - 1))` for `1 < p` and `s ∈ (0, 1]`. -/
theorem melasOmega_mem_Ico {p s : ℝ} (hp : 1 < p) (hs : s ∈ Set.Ioc 0 1) :
    melasOmega p s ∈ Set.Ico 1 (p / (p - 1)) :=
  ⟨one_le_melasOmega hp ⟨hs.1.le, hs.2⟩, melasOmega_lt_conj hp hs⟩

/-- Strict lower bound `1 < melasOmega p s` for `1 < p` and `s ∈ [0, 1)`. -/
theorem one_lt_melasOmega {p s : ℝ} (hp : 1 < p) (hs : s ∈ Set.Ico 0 1) :
    1 < melasOmega p s := by
  rw [← melasOmega_one hp]
  exact strictAntiOn_melasOmega hp ⟨hs.1, hs.2.le⟩ ⟨zero_le_one, le_rfl⟩ hs.2

/-- Interior enclosure `melasOmega p s ∈ (1, p / (p - 1))` for `1 < p` and `s ∈ (0, 1)`. -/
theorem melasOmega_mem_Ioo {p s : ℝ} (hp : 1 < p) (hs : s ∈ Set.Ioo 0 1) :
    melasOmega p s ∈ Set.Ioo 1 (p / (p - 1)) :=
  ⟨one_lt_melasOmega hp ⟨hs.1.le, hs.2⟩, melasOmega_lt_conj hp ⟨hs.1, hs.2.le⟩⟩

/-- Continuity of `melasOmega p` on `[0, 1]` for `1 < p`. -/
theorem continuousOn_melasOmega {p : ℝ} (hp : 1 < p) :
    ContinuousOn (melasOmega p) (Set.Icc 0 1) := by
  have hcont_H : ContinuousOn (melasFunc p) (Set.Icc 1 (p / (p - 1))) :=
    (continuousOn_melasFunc_Ici hp).mono fun z hz ↦ zero_le_one.trans hz.1
  let e : Set.Icc (1 : ℝ) (p / (p - 1)) ≃ Set.Icc (0 : ℝ) 1 :=
    { toFun := fun z ↦ ⟨melasFunc p z.val, melasFunc_mem_Icc hp z.property⟩
      invFun := fun s ↦ ⟨melasOmega p s.val, melasOmega_mem_Icc hp s.property⟩
      left_inv := fun z ↦ Subtype.ext (melasOmega_melasFunc hp z.property)
      right_inv := fun s ↦ Subtype.ext (melasFunc_melasOmega hp s.property) }
  have he_cont : Continuous e := by
    rw [continuousOn_iff_continuous_domRestrict] at hcont_H
    exact Continuous.subtype_mk hcont_H _
  have : CompactSpace (Set.Icc (1 : ℝ) (p / (p - 1))) :=
    isCompact_iff_compactSpace.mp isCompact_Icc
  have hsymm_cont : Continuous e.symm := he_cont.continuous_symm_of_equiv_compact_to_t2
  have hsub : Continuous (fun s : Set.Icc (0 : ℝ) 1 ↦ melasOmega p s.val) :=
    continuous_subtypeVal.comp hsymm_cont
  exact continuousOn_iff_continuous_domRestrict.mpr hsub

/-- Exact derivative of `melasOmega p` on the open unit interval `(0, 1)` for `1 < p`:
`HasDerivAt (melasOmega p) (-(p * (p - 1) * (melasOmega p s) ^ (p - 2) * (melasOmega p s - 1))⁻¹)
s`. -/
theorem hasDerivAt_melasOmega {p s : ℝ} (hp : 1 < p) (hs : s ∈ Set.Ioo 0 1) :
    HasDerivAt (melasOmega p)
      (-(p * (p - 1) * (melasOmega p s) ^ (p - 2) * (melasOmega p s - 1))⁻¹) s := by
  have hz_pos : 0 < melasOmega p s := zero_lt_one.trans (one_lt_melasOmega hp ⟨hs.1.le, hs.2⟩)
  have hz_gt : 1 < melasOmega p s := one_lt_melasOmega hp ⟨hs.1.le, hs.2⟩
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hp1 : 0 < p - 1 := sub_pos.mpr hp
  have hpow_pos : 0 < (melasOmega p s) ^ (p - 2) := Real.rpow_pos_of_pos hz_pos (p - 2)
  have hsub_neg : 1 - melasOmega p s < 0 := sub_neg.mpr hz_gt
  have hderiv_ne : p * (p - 1) * (melasOmega p s) ^ (p - 2) * (1 - melasOmega p s) ≠ 0 :=
    (mul_neg_of_pos_of_neg (mul_pos (mul_pos hp0 hp1) hpow_pos) hsub_neg).ne
  have hcont_at : ContinuousAt (melasOmega p) s :=
    (continuousOn_melasOmega hp).continuousAt (Icc_mem_nhds hs.1 hs.2)
  have hfg : ∀ᶠ y in 𝓝 s, melasFunc p (melasOmega p y) = y := by
    filter_upwards [Ioo_mem_nhds hs.1 hs.2] with y hy
    exact melasFunc_melasOmega hp (Set.Ioo_subset_Icc_self hy)
  have hinv := (hasDerivAt_melasFunc p hz_pos).of_local_left_inverse hcont_at hderiv_ne hfg
  refine hinv.congr_deriv ?_
  rw [← inv_neg]
  congr 1
  ring

/-- Exact quadratic formula `melasOmega 2 s = 1 + √(1 - s)` for `s ∈ [0, 1]`. -/
theorem melasOmega_two {s : ℝ} (hs : s ∈ Set.Icc 0 1) :
    melasOmega 2 s = 1 + Real.sqrt (1 - s) := by
  have h1s_nonneg : 0 ≤ 1 - s := sub_nonneg.mpr hs.2
  have h1s_le : 1 - s ≤ 1 := by linarith [hs.1]
  have hsqrt_nonneg : 0 ≤ Real.sqrt (1 - s) := Real.sqrt_nonneg _
  have hsqrt_le : Real.sqrt (1 - s) ≤ 1 := by
    simpa [Real.sqrt_one] using Real.sqrt_le_sqrt h1s_le
  have hz_mem : 1 + Real.sqrt (1 - s) ∈ Set.Icc (1 : ℝ) ((2 : ℝ) / (2 - 1)) := by
    constructor
    · linarith [hsqrt_nonneg]
    · norm_num
      linarith [hsqrt_le]
  refine ((eq_melasOmega_iff (by norm_num : (1 : ℝ) < 2) hs hz_mem).mpr ?_).symm
  rw [melasFunc_def]
  have hsq : Real.sqrt (1 - s) ^ 2 = 1 - s := Real.sq_sqrt h1s_nonneg
  norm_num
  linarith [hsq]

end MelasOmega

/-! ### The auxiliary ratio `melasAlpha` -/

section MelasAlpha

/-- The auxiliary Melas ratio `α_q(s) = ω_q(s)^q / s - 1` appearing in the derivative and
endpoint analysis of three-variable Bellman bounds. -/
noncomputable def melasAlpha (q s : ℝ) : ℝ :=
  melasOmega q s ^ q / s - 1

/-- Definitional expansion of `Real.melasAlpha`. -/
theorem melasAlpha_def (q s : ℝ) :
    melasAlpha q s = melasOmega q s ^ q / s - 1 := rfl

/-- Evaluation at `s = 1`: `melasAlpha q 1 = 0` for `1 < q`. -/
@[simp, grind =]
theorem melasAlpha_one {q : ℝ} (hq : 1 < q) : melasAlpha q 1 = 0 := by
  rw [melasAlpha_def, melasOmega_one hq, Real.one_rpow, div_one, sub_self]

/-- Rational elimination of `s = H_q(ω_q(s))`: for `1 < q` and `s ∈ (0, 1]`,
`melasAlpha q s = 1 / (q * (melasOmega q s)⁻¹ - (q - 1)) - 1`. -/
theorem melasAlpha_eq_div {q s : ℝ} (hq : 1 < q) (hs : s ∈ Set.Ioc 0 1) :
    melasAlpha q s = 1 / (q * (melasOmega q s)⁻¹ - (q - 1)) - 1 := by
  have hs_Icc : s ∈ Set.Icc 0 1 := Set.Ioc_subset_Icc_self hs
  have hz_pos : 0 < melasOmega q s := zero_lt_one.trans_le (one_le_melasOmega hq hs_Icc)
  have hpow_pos : 0 < melasOmega q s ^ q := Real.rpow_pos_of_pos hz_pos q
  have hs_eq : s = melasFunc q (melasOmega q s) := (melasFunc_melasOmega hq hs_Icc).symm
  have hpow_sub : melasOmega q s ^ (q - 1) = melasOmega q s ^ q * (melasOmega q s)⁻¹ := by
    rw [Real.rpow_sub hz_pos, Real.rpow_one, div_eq_mul_inv]
  have hs_factor : s = melasOmega q s ^ q * (q * (melasOmega q s)⁻¹ - (q - 1)) := by
    calc
      s = melasFunc q (melasOmega q s) := hs_eq
      _ = q * melasOmega q s ^ (q - 1) - (q - 1) * melasOmega q s ^ q := melasFunc_def _ _
      _ = q * (melasOmega q s ^ q * (melasOmega q s)⁻¹) - (q - 1) * melasOmega q s ^ q := by
        rw [hpow_sub]
      _ = melasOmega q s ^ q * (q * (melasOmega q s)⁻¹ - (q - 1)) := by ring
  have hden_pos : 0 < q * (melasOmega q s)⁻¹ - (q - 1) := by
    have hmul_pos : 0 < melasOmega q s ^ q * (q * (melasOmega q s)⁻¹ - (q - 1)) := by
      rw [← hs_factor]
      exact hs.1
    exact pos_of_mul_pos_right hmul_pos hpow_pos.le
  rw [melasAlpha_def]
  have hdiv : melasOmega q s ^ q / s = 1 / (q * (melasOmega q s)⁻¹ - (q - 1)) := by
    calc
      melasOmega q s ^ q / s
          = melasOmega q s ^ q /
              (melasOmega q s ^ q * (q * (melasOmega q s)⁻¹ - (q - 1))) := by
            conv_lhs => rhs; rw [hs_factor]
      _ = 1 / (q * (melasOmega q s)⁻¹ - (q - 1)) := by
            field_simp [hpow_pos.ne', hden_pos.ne']
  rw [hdiv]

/-- Strict positivity `0 < melasAlpha q s` on the open interval `(0, 1)` for `1 < q`. -/
theorem melasAlpha_pos {q s : ℝ} (hq : 1 < q) (hs : s ∈ Set.Ioo 0 1) : 0 < melasAlpha q s := by
  have hz_gt : 1 < melasOmega q s := one_lt_melasOmega hq ⟨hs.1.le, hs.2⟩
  have hq0 : 0 < q := zero_lt_one.trans hq
  have hpow_gt : 1 < melasOmega q s ^ q := Real.one_lt_rpow hz_gt hq0
  have hdiv_gt : 1 < melasOmega q s ^ q / s :=
    (one_lt_div hs.1).mpr (hs.2.trans hpow_gt)
  rw [melasAlpha_def]
  exact sub_pos.mpr hdiv_gt

/-- Nonnegativity `0 ≤ melasAlpha q s` on `(0, 1]` for `1 < q`. -/
theorem melasAlpha_nonneg {q s : ℝ} (hq : 1 < q) (hs : s ∈ Set.Ioc 0 1) :
    0 ≤ melasAlpha q s := by
  rcases eq_or_lt_of_le hs.2 with rfl | hlt
  · simp [hq]
  · exact (melasAlpha_pos hq ⟨hs.1, hlt⟩).le

/-- Strict antitonicity of `melasAlpha q` on `(0, 1]` for `1 < q`. -/
theorem strictAntiOn_melasAlpha {q : ℝ} (hq : 1 < q) :
    StrictAntiOn (melasAlpha q) (Set.Ioc 0 1) := by
  intro s₁ hs₁ s₂ hs₂ hlt
  have hz₁_pos : 0 < melasOmega q s₁ :=
    zero_lt_one.trans_le (one_le_melasOmega hq (Set.Ioc_subset_Icc_self hs₁))
  have hz₂_pos : 0 < melasOmega q s₂ :=
    zero_lt_one.trans_le (one_le_melasOmega hq (Set.Ioc_subset_Icc_self hs₂))
  have hq0 : 0 < q := zero_lt_one.trans hq
  have homega_lt : melasOmega q s₂ < melasOmega q s₁ :=
    strictAntiOn_melasOmega hq (Set.Ioc_subset_Icc_self hs₁) (Set.Ioc_subset_Icc_self hs₂) hlt
  have hpow_lt : melasOmega q s₂ ^ q < melasOmega q s₁ ^ q :=
    Real.rpow_lt_rpow hz₂_pos.le homega_lt hq0
  have hpow₂_pos : 0 < melasOmega q s₂ ^ q := Real.rpow_pos_of_pos hz₂_pos q
  have hdiv_lt : melasOmega q s₂ ^ q / s₂ < melasOmega q s₁ ^ q / s₁ := by
    calc
      melasOmega q s₂ ^ q / s₂ < melasOmega q s₂ ^ q / s₁ :=
        div_lt_div_of_pos_left hpow₂_pos hs₁.1 hlt
      _ < melasOmega q s₁ ^ q / s₁ := div_lt_div_of_pos_right hpow_lt hs₁.1
  rw [melasAlpha_def, melasAlpha_def]
  exact sub_lt_sub_right hdiv_lt 1

end MelasAlpha

/-! ### Nontrivial Evaluation and Sharpness Witnesses -/

section Witnesses

/-- Concrete rational evaluation `melasOmega 2 (3 / 4) = 3 / 2`. -/
theorem melasOmega_two_three_fourths : melasOmega 2 (3 / 4) = 3 / 2 := by
  rw [melasOmega_two (by norm_num : (3 / 4 : ℝ) ∈ Set.Icc 0 1)]
  have hsq : Real.sqrt (1 - 3 / 4) = 1 / 2 := by
    rw [show (1 : ℝ) - 3 / 4 = (1 / 2) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  linarith

/-- Concrete rational evaluation `melasAlpha 2 (3 / 4) = 2`. -/
theorem melasAlpha_two_three_fourths : melasAlpha 2 (3 / 4) = 2 := by
  rw [melasAlpha_def, melasOmega_two_three_fourths, Real.rpow_two]
  norm_num

/-- Active non-maximality witness: `melasFunc 2 (3 / 2) < 1` (indeed `3 / 4 < 1`). -/
theorem melasFunc_two_strict_lt_one : melasFunc 2 (3 / 2) < 1 :=
  melasFunc_lt_one_of_ne (by norm_num) (by norm_num) (by norm_num)

/-- Boundary sharpness at `p = 1`: `melasFunc 1` collapses to the constant `1` on all of `ℝ`,
so strict monotonicity, strict antitonicity, and unique inversion fail when `p = 1`. -/
@[simp, grind =]
theorem melasFunc_one_eq_one (z : ℝ) : melasFunc 1 z = 1 := by
  rw [melasFunc_def]
  simp

end Witnesses

end Real
