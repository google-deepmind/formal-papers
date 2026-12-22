/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Optimization.Stochastic.PhiDivergenceDRO.Basic

import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Squared Hellinger RSOCP and Total Variation LP Reformulations

Closed-form conjugate evaluations, tractable finite-dimensional reformulations, and sharp
uniform-simplex radius bounds for discrete $\varphi$-divergence distributionally robust
optimization, proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`):

1. **Squared Hellinger divergence (`Optimization.hellingerPhi`)**:
   - Generator properties: nonnegativity, strict positivity away from $1$, epigraph convexity via
     concavity of $\sqrt{\cdot}$, and lower semicontinuity of its nonnegative-domain extension.
   - Closed-form Fenchel conjugate `Optimization.posFenchelConjugate_hellingerPhi` and perspective
     conjugates `Optimization.posPerspConjugate_hellingerPhi` ($\lambda > 0$) and
     `Optimization.posPerspConjugate_hellingerPhi_zero` ($\lambda = 0$).
   - Rotated second-order cone programming (RSOCP) reformulations
     `Optimization.phiDivDualObj_hellinger_eq_sInf_rsocp` and
     `Optimization.iSup_phiDivAmbiguityBall_hellinger_eq_sInf_rsocp` for all $\delta \ge 0$.
   - Sharp maximum squared Hellinger radius `2 * (1 - 1 / √T)` around the uniform distribution on
     a nonempty finite set of cardinality $T$
     (`Optimization.discretePhiDiv_hellinger_uniform_le`,
     `Optimization.exists_isGreatest_discretePhiDiv_hellinger_uniform`).
2. **Total variation divergence (`Optimization.variationPhi`)**:
   - Generator properties: nonnegativity, strict positivity away from $1$, epigraph convexity, and
     lower semicontinuity of its nonnegative-domain extension.
   - Closed-form Fenchel conjugate `Optimization.posFenchelConjugate_variationPhi` and perspective
     conjugate `Optimization.posPerspConjugate_variationPhi` for all $\lambda \ge 0$.
   - Linear programming (LP) reformulations
     `Optimization.phiDivDualObj_variation_eq_sInf_lp` and
     `Optimization.iSup_phiDivAmbiguityBall_variation_eq_sInf_lp` for all $\delta \ge 0$.

## Main definitions

* `Optimization.hellingerPhi`: squared Hellinger divergence generator on `[0, ∞)`.
* `Optimization.IsHellingerRSOCPFeasible`: feasibility predicate for the Hellinger RSOCP
  subproblem.
* `Optimization.variationPhi`: total variation divergence generator on `[0, ∞)`.
* `Optimization.IsVariationLPFeasible`: feasibility predicate for the total variation LP
  subproblem.

## Main results

* `Optimization.posFenchelConjugate_hellingerPhi`,
  `Optimization.posPerspConjugate_hellingerPhi`,
  `Optimization.posPerspConjugate_hellingerPhi_zero`: closed-form Fenchel and perspective
  conjugates of `Optimization.hellingerPhi`.
* `Optimization.phiDivDualObj_hellinger_eq_sInf_rsocp`,
  `Optimization.iSup_phiDivAmbiguityBall_hellinger_eq_sInf_rsocp`: exact RSOCP dual reformulation
  of squared Hellinger DRO for all $\delta \ge 0$.
* `Optimization.discretePhiDiv_hellinger_uniform_le`,
  `Optimization.exists_isGreatest_discretePhiDiv_hellinger_uniform`: sharp maximum squared
  Hellinger divergence bound `2 * (1 - 1 / √|ι|)` from the uniform distribution.
* `Optimization.posFenchelConjugate_variationPhi`,
  `Optimization.posPerspConjugate_variationPhi`: closed-form Fenchel and perspective conjugates of
  `Optimization.variationPhi`.
* `Optimization.phiDivDualObj_variation_eq_sInf_lp`,
  `Optimization.iSup_phiDivAmbiguityBall_variation_eq_sInf_lp`: exact LP dual reformulation of
  total variation DRO for all $\delta \ge 0$.

## References

* A. Ben-Tal, D. den Hertog, A. De Waegenaere, B. Melenberg, and G. Rennen, *Robust Solutions of
  Optimization Problems Affected by Uncertain Probabilities*, Management Science **59** (2013),
  no. 2, 341–357, doi:10.1287/mnsc.1120.1641.
* A. Ben-Tal, L. El Ghaoui, and A. Nemirovski, *Robust Optimization*, Princeton University Press,
  2009, doi:10.1515/9781400831050.
* S. Boyd and L. Vandenberghe, *Convex Optimization*, Cambridge University Press, 2004,
  ISBN 978-0-521-83378-3, doi:10.1017/cbo9780511804441.
* Giorgio Costa, Garud N. Iyengar, *Distributionally Robust End-to-End Portfolio Construction*,
  arXiv:2206.05134 (2022) (source licensed under CC BY 4.0).

## Tags

distributionally robust optimization, phi-divergence, Hellinger distance, total variation,
second-order cone programming, linear programming, Fenchel conjugate
-/

public section

open Finset ProbabilityTheory Set

namespace Optimization

/-! ### Private `EReal` and analytic helpers -/

private lemma coe_finset_sum {ι : Type*} (s : Finset ι) (f : ι → ℝ) :
    ((∑ j ∈ s, f j : ℝ) : EReal) = ∑ j ∈ s, (f j : EReal) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert j s hj ih =>
    rw [Finset.sum_insert hj, Finset.sum_insert hj, EReal.coe_add, ih]

private lemma finset_sum_ne_bot {ι : Type*} (s : Finset ι) {f : ι → EReal}
    (hf : ∀ j ∈ s, f j ≠ ⊥) :
    (∑ j ∈ s, f j) ≠ ⊥ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert j s hj ih =>
    rw [Finset.sum_insert hj]
    exact EReal.add_ne_bot_iff.mpr ⟨hf j (Finset.mem_insert_self j s),
      ih fun k hk ↦ hf k (Finset.mem_insert_of_mem hk)⟩

private lemma finset_sum_eq_top_of_mem {ι : Type*} (s : Finset ι) {f : ι → EReal}
    (hf : ∀ j ∈ s, f j ≠ ⊥) {j₀ : ι} (hj₀ : j₀ ∈ s) (htop : f j₀ = ⊤) :
    (∑ j ∈ s, f j) = ⊤ := by
  classical
  rw [← Finset.add_sum_erase s f hj₀, htop]
  exact EReal.top_add_of_ne_bot (finset_sum_ne_bot (s.erase j₀) fun k hk ↦
    hf k (Finset.mem_of_mem_erase hk))

private lemma ereal_le_of_forall_pos_le_add {a : EReal} {b : ℝ}
    (h : ∀ ε : ℝ, 0 < ε → a ≤ ((b + ε : ℝ) : EReal)) :
    a ≤ (b : EReal) := by
  induction a with
  | bot => exact bot_le
  | top => exact False.elim (EReal.coe_ne_top _ (top_le_iff.mp (h 1 zero_lt_one)))
  | coe r =>
    rw [EReal.coe_le_coe_iff]
    by_contra hlt
    push Not at hlt
    have hε := EReal.coe_le_coe_iff.mp (h ((r - b) / 2) (by linarith))
    linarith

private lemma ereal_eq_top_of_forall_coe_le {x : EReal}
    (h : ∀ N : ℝ, (N : EReal) ≤ x) :
    x = ⊤ := by
  induction x with
  | bot =>
    have h0 := h 0
    simp at h0
  | coe r =>
    have h1 := EReal.coe_le_coe_iff.mp (h (r + 1))
    linarith
  | top => rfl

private lemma iInf_nonneg_iInf_eq_sInf {f : ℝ → ℝ → EReal} {S : ℝ → ℝ → Set EReal}
    (h : ∀ lam : ℝ, 0 ≤ lam → ∀ xi : ℝ, f lam xi = sInf (S lam xi)) :
    (⨅ lam ≥ (0 : ℝ), ⨅ xi : ℝ, f lam xi) =
      sInf {val : EReal | ∃ lam xi : ℝ, 0 ≤ lam ∧ val ∈ S lam xi} := by
  refine le_antisymm ?_ ?_
  · refine le_sInf ?_
    rintro val ⟨lam, xi, hlam, hval⟩
    refine (iInf₂_le lam hlam).trans ((iInf_le (f lam) xi).trans ?_)
    rw [h lam hlam xi]
    exact sInf_le hval
  · refine le_iInf₂ fun lam hlam ↦ le_iInf fun xi ↦ ?_
    rw [h lam hlam xi]
    refine le_sInf fun val hval ↦ sInf_le ⟨lam, xi, hlam, hval⟩

private lemma mul_posPerspConjugate_ne_bot {φ : ℝ → EReal}
    (hdom : ∃ s, 0 ≤ s ∧ φ s ≠ ⊤) {c : ℝ} (hc : 0 ≤ c) (lam w : ℝ) :
    (c : EReal) * posPerspConjugate φ lam w ≠ ⊥ := by
  have hne := posPerspConjugate_ne_bot (φ := φ) hdom lam w
  exact (EReal.mul_ne_bot _ _).2 ⟨.inl (EReal.coe_ne_bot _), .inr hne,
    .inl (EReal.coe_ne_top _), .inl (EReal.coe_nonneg.mpr hc)⟩

private lemma lowerSemicontinuous_posExtend_of_continuous {φ : ℝ → EReal} {f : ℝ → ℝ}
    (hf : Continuous f) (hφ : ∀ {w : ℝ}, 0 ≤ w → φ w = (f w : EReal)) :
    LowerSemicontinuous (posExtend φ) := by
  rw [lowerSemicontinuous_iff_isClosed_preimage]
  intro a
  induction a with
  | bot =>
    have heq : posExtend φ ⁻¹' Set.Iic ⊥ = ∅ := by
      ext w
      simp only [Set.mem_preimage, Set.mem_Iic, Set.mem_empty_iff_false, iff_false, not_le]
      by_cases hw : 0 ≤ w
      · rw [posExtend_of_nonneg _ hw, hφ hw]
        exact EReal.bot_lt_coe _
      · rw [posExtend_of_neg _ (not_le.mp hw)]
        exact bot_lt_top
    rw [heq]
    exact isClosed_empty
  | top => simp
  | coe r =>
    have heq : posExtend φ ⁻¹' Set.Iic (r : EReal) =
        Set.Ici (0 : ℝ) ∩ {w : ℝ | f w ≤ r} := by
      ext w
      simp only [Set.mem_preimage, Set.mem_Iic, Set.mem_inter_iff, Set.mem_Ici,
        Set.mem_ofPred_eq]
      by_cases hw : 0 ≤ w
      · rw [posExtend_of_nonneg _ hw, hφ hw, EReal.coe_le_coe_iff]
        simp [hw]
      · rw [posExtend_of_neg _ (not_le.mp hw)]
        simp [hw, EReal.coe_ne_top]
    rw [heq]
    exact isClosed_Ici.inter (isClosed_le hf continuous_const)

/-! ### 1. Squared Hellinger divergence, conjugate, and RSOCP reformulation -/

section Hellinger

/-- Squared Hellinger divergence generator `w ↦ (√w - 1)^2` on `[0, ∞)`, extended by `⊤` on
`(-∞, 0)`. -/
@[expose] noncomputable def hellingerPhi (w : ℝ) : EReal :=
  if 0 ≤ w then (((√w - 1) ^ 2 : ℝ) : EReal) else ⊤

/-- Definitional unfolding of `Optimization.hellingerPhi`. -/
theorem hellingerPhi_def (w : ℝ) :
    hellingerPhi w = if 0 ≤ w then (((√w - 1) ^ 2 : ℝ) : EReal) else ⊤ :=
  rfl

/-- Evaluation of `Optimization.hellingerPhi` for `0 ≤ w`. -/
@[simp, grind =]
theorem hellingerPhi_of_nonneg {w : ℝ} (hw : 0 ≤ w) :
    hellingerPhi w = (((√w - 1) ^ 2 : ℝ) : EReal) := by
  simp [hellingerPhi_def, hw]

/-- Evaluation of `Optimization.hellingerPhi` for `w < 0`. -/
@[simp, grind =]
theorem hellingerPhi_of_neg {w : ℝ} (hw : w < 0) :
    hellingerPhi w = ⊤ := by
  simp [hellingerPhi_def, not_le.mpr hw]

/-- Normalization `hellingerPhi 1 = 0`. -/
theorem hellingerPhi_one : hellingerPhi 1 = 0 := by
  simp

/-- Nonnegativity of `Optimization.hellingerPhi` on `[0, ∞)`. -/
theorem hellingerPhi_nonneg (w : ℝ) (hw : 0 ≤ w) : 0 ≤ hellingerPhi w := by
  rw [hellingerPhi_of_nonneg hw]
  exact EReal.coe_nonneg.mpr (sq_nonneg _)

/-- Strict positivity of `Optimization.hellingerPhi w` for `0 ≤ w` with `w ≠ 1`. -/
theorem hellingerPhi_pos_of_ne_one (w : ℝ) (hw : 0 ≤ w) (hw1 : w ≠ 1) :
    0 < hellingerPhi w := by
  rw [hellingerPhi_of_nonneg hw, EReal.coe_pos]
  refine sq_pos_of_ne_zero fun h ↦ hw1 ?_
  have hsqrt : √w = 1 := sub_eq_zero.mp h
  calc
    w = √w ^ 2 := (Real.sq_sqrt hw).symm
    _ = 1 ^ 2 := by rw [hsqrt]
    _ = 1 := one_pow 2

/-- Epigraph convexity of `Optimization.hellingerPhi` on `[0, ∞)`. -/
theorem convex_epigraph_hellingerPhi :
    Convex ℝ {p : ℝ × ℝ | 0 ≤ p.1 ∧ hellingerPhi p.1 ≤ (p.2 : EReal)} := by
  intro p₁ hp₁ p₂ hp₂ a b ha hb hab
  change 0 ≤ p₁.1 ∧ hellingerPhi p₁.1 ≤ (p₁.2 : EReal) at hp₁
  change 0 ≤ p₂.1 ∧ hellingerPhi p₂.1 ≤ (p₂.2 : EReal) at hp₂
  rw [hellingerPhi_of_nonneg hp₁.1, EReal.coe_le_coe_iff] at hp₁
  rw [hellingerPhi_of_nonneg hp₂.1, EReal.coe_le_coe_iff] at hp₂
  let w : ℝ := a * p₁.1 + b * p₂.1
  have hw : 0 ≤ w := add_nonneg (mul_nonneg ha hp₁.1) (mul_nonneg hb hp₂.1)
  change 0 ≤ w ∧ hellingerPhi w ≤ ((a * p₁.2 + b * p₂.2 : ℝ) : EReal)
  rw [hellingerPhi_of_nonneg hw, EReal.coe_le_coe_iff]
  refine ⟨hw, ?_⟩
  have hconc : a * √p₁.1 + b * √p₂.1 ≤ √w := by
    refine Real.le_sqrt_of_sq_le ?_
    have hsq_diff : 0 ≤ a * b * (√p₁.1 - √p₂.1) ^ 2 :=
      mul_nonneg (mul_nonneg ha hb) (sq_nonneg _)
    have hid : (a * √p₁.1 + b * √p₂.1) ^ 2 =
        a * √p₁.1 ^ 2 + b * √p₂.1 ^ 2 - a * b * (√p₁.1 - √p₂.1) ^ 2 := by
      calc
        (a * √p₁.1 + b * √p₂.1) ^ 2
            = (a + b) * (a * √p₁.1 ^ 2 + b * √p₂.1 ^ 2) -
                a * b * (√p₁.1 - √p₂.1) ^ 2 := by ring
        _ = a * √p₁.1 ^ 2 + b * √p₂.1 ^ 2 - a * b * (√p₁.1 - √p₂.1) ^ 2 := by
              rw [hab, one_mul]
    rw [hid, Real.sq_sqrt hp₁.1, Real.sq_sqrt hp₂.1]
    dsimp [w]
    linarith
  have hexp_w : (√w - 1) ^ 2 = w - 2 * √w + 1 := by
    calc
      (√w - 1) ^ 2 = √w ^ 2 - 2 * √w + 1 := by ring
      _ = w - 2 * √w + 1 := by rw [Real.sq_sqrt hw]
  have hexp₁ : (√p₁.1 - 1) ^ 2 = p₁.1 - 2 * √p₁.1 + 1 := by
    calc
      (√p₁.1 - 1) ^ 2 = √p₁.1 ^ 2 - 2 * √p₁.1 + 1 := by ring
      _ = p₁.1 - 2 * √p₁.1 + 1 := by rw [Real.sq_sqrt hp₁.1]
  have hexp₂ : (√p₂.1 - 1) ^ 2 = p₂.1 - 2 * √p₂.1 + 1 := by
    calc
      (√p₂.1 - 1) ^ 2 = √p₂.1 ^ 2 - 2 * √p₂.1 + 1 := by ring
      _ = p₂.1 - 2 * √p₂.1 + 1 := by rw [Real.sq_sqrt hp₂.1]
  have hle_comb : (√w - 1) ^ 2 ≤ a * (√p₁.1 - 1) ^ 2 + b * (√p₂.1 - 1) ^ 2 := by
    rw [hexp_w, hexp₁, hexp₂]
    dsimp [w]
    linear_combination 2 * hconc - hab
  nlinarith [hp₁.2, hp₂.2]

/-- Lower semicontinuity of `posExtend hellingerPhi` on `ℝ`. -/
theorem lowerSemicontinuous_posExtend_hellingerPhi :
    LowerSemicontinuous (posExtend hellingerPhi) :=
  lowerSemicontinuous_posExtend_of_continuous
    ((Real.continuous_sqrt.sub continuous_const).pow 2) hellingerPhi_of_nonneg

/-- Closed-form nonnegative-domain Legendre–Fenchel conjugate of `Optimization.hellingerPhi`:
`s / (1 - s)` when `s < 1`, and `⊤` when `1 ≤ s`. -/
theorem posFenchelConjugate_hellingerPhi (s : ℝ) :
    posFenchelConjugate hellingerPhi s =
      if s < 1 then ((s / (1 - s) : ℝ) : EReal) else ⊤ := by
  split_ifs with hs
  · have h1s : 0 < 1 - s := sub_pos.mpr hs
    refine le_antisymm ?_ ?_
    · rw [posFenchelConjugate_le_iff]
      intro w hw
      rw [hellingerPhi_of_nonneg hw, ← EReal.coe_sub, EReal.coe_le_coe_iff]
      have hid : w * s - (√w - 1) ^ 2 =
          s / (1 - s) - (1 - s) * (√w - 1 / (1 - s)) ^ 2 := by
        have hne : 1 - s ≠ 0 := h1s.ne'
        calc
          w * s - (√w - 1) ^ 2
              = √w ^ 2 * s - (√w - 1) ^ 2 := by rw [Real.sq_sqrt hw]
          _ = s / (1 - s) - (1 - s) * (√w - 1 / (1 - s)) ^ 2 := by
                field_simp; ring
      have hsq : 0 ≤ (1 - s) * (√w - 1 / (1 - s)) ^ 2 :=
        mul_nonneg h1s.le (sq_nonneg _)
      linarith [hid, hsq]
    · let wStar : ℝ := (1 / (1 - s)) ^ 2
      have hwStar : 0 ≤ wStar := sq_nonneg _
      have hsqrt : √wStar = 1 / (1 - s) := Real.sqrt_sq (by positivity)
      have hle := mul_sub_le_posFenchelConjugate hellingerPhi hwStar s
      rw [hellingerPhi_of_nonneg hwStar, hsqrt, ← EReal.coe_sub] at hle
      refine le_trans (le_of_eq ?_) hle
      congr 1
      have hne : 1 - s ≠ 0 := h1s.ne'
      dsimp [wStar]
      field_simp
      ring
  · have hs1 : 1 ≤ s := not_lt.mp hs
    refine ereal_eq_top_of_forall_coe_le fun N ↦ ?_
    let r : ℝ := max 1 N
    have hr1 : 1 ≤ r := le_max_left 1 N
    have hrN : N ≤ r := le_max_right 1 N
    have hr0 : 0 ≤ r := zero_le_one.trans hr1
    let w : ℝ := r ^ 2
    have hw0 : 0 ≤ w := sq_nonneg r
    have hsqrt : √w = r := Real.sqrt_sq hr0
    have hle := mul_sub_le_posFenchelConjugate hellingerPhi hw0 s
    rw [hellingerPhi_of_nonneg hw0, hsqrt, ← EReal.coe_sub] at hle
    refine le_trans (EReal.coe_le_coe_iff.mpr ?_) hle
    have hterm1 : 0 ≤ (s - 1) * r ^ 2 := mul_nonneg (sub_nonneg.mpr hs1) (sq_nonneg r)
    rw [show w * s - (r - 1) ^ 2 = (s - 1) * r ^ 2 + r + (r - 1) by dsimp [w]; ring]
    linarith

/-- Perspective conjugate of `Optimization.hellingerPhi` for strictly positive multiplier
`0 < lam`: `(lam * w) / (lam - w)` when `w < lam`, and `⊤` when `lam ≤ w`. -/
theorem posPerspConjugate_hellingerPhi {lam : ℝ} (hlam : 0 < lam) (w : ℝ) :
    posPerspConjugate hellingerPhi lam w =
      if w < lam then (((lam * w) / (lam - w) : ℝ) : EReal) else ⊤ := by
  rw [posPerspConjugate_eq_mul_of_pos hellingerPhi_nonneg hlam w,
    posFenchelConjugate_hellingerPhi]
  have hlt_iff : w / lam < 1 ↔ w < lam := div_lt_one hlam
  by_cases hw : w < lam
  · have hdiv : w / lam < 1 := hlt_iff.mpr hw
    simp only [hdiv, hw, ↓reduceIte, ← EReal.coe_mul]
    congr 1
    have hlam_ne : lam ≠ 0 := hlam.ne'
    have hsub_ne : lam - w ≠ 0 := sub_ne_zero.mpr hw.ne'
    field_simp
  · have hdiv : ¬ w / lam < 1 := fun h ↦ hw (hlt_iff.mp h)
    simp only [hdiv, hw, ↓reduceIte, EReal.coe_mul_top_of_pos hlam]

/-- Recession perspective conjugate of `Optimization.hellingerPhi` at `lam = 0`:
`0` when `w ≤ 0`, and `⊤` when `0 < w`. -/
theorem posPerspConjugate_hellingerPhi_zero (w : ℝ) :
    posPerspConjugate hellingerPhi 0 w = if w ≤ 0 then 0 else ⊤ := by
  split_ifs with hw
  · exact posPerspConjugate_zero_of_nonpos_of_ne_top
      (by rw [hellingerPhi_of_nonneg le_rfl]; exact EReal.coe_ne_top _) hw
  · exact posPerspConjugate_zero_of_pos
      (fun M ↦ ⟨max M 0, le_max_left M 0,
        by rw [hellingerPhi_of_nonneg (le_max_right M 0)]; exact EReal.coe_ne_top _⟩)
      (not_le.mp hw)

/-- Feasibility predicate for the rotated second-order cone subproblem associated with the squared
Hellinger dual objective at multipliers `(lam, xi)`:
`0 ≤ β j`, `0 ≤ τ j`, `u j + τ j ≤ xi + lam`, and `lam ^ 2 ≤ β j * τ j` for all `j`. -/
@[expose] def IsHellingerRSOCPFeasible {ι : Type*} (u : ι → ℝ) (lam xi : ℝ) (β τ : ι → ℝ) : Prop :=
  (∀ j, 0 ≤ β j) ∧ (∀ j, 0 ≤ τ j) ∧
    (∀ j, u j + τ j ≤ xi + lam) ∧ (∀ j, lam ^ 2 ≤ β j * τ j)

/-- Definitional unfolding of `Optimization.IsHellingerRSOCPFeasible`. -/
theorem isHellingerRSOCPFeasible_def {ι : Type*} (u : ι → ℝ) (lam xi : ℝ) (β τ : ι → ℝ) :
    IsHellingerRSOCPFeasible u lam xi β τ ↔
      (∀ j, 0 ≤ β j) ∧ (∀ j, 0 ≤ τ j) ∧
        (∀ j, u j + τ j ≤ xi + lam) ∧ (∀ j, lam ^ 2 ≤ β j * τ j) :=
  Iff.rfl

/-- Componentwise characterization of `Optimization.IsHellingerRSOCPFeasible`. -/
@[simp, grind =]
theorem isHellingerRSOCPFeasible_iff {ι : Type*} (u : ι → ℝ) (lam xi : ℝ) (β τ : ι → ℝ) :
    IsHellingerRSOCPFeasible u lam xi β τ ↔
      (∀ j, 0 ≤ β j) ∧ (∀ j, 0 ≤ τ j) ∧
        (∀ j, u j + τ j ≤ xi + lam) ∧ (∀ j, lam ^ 2 ≤ β j * τ j) :=
  Iff.rfl

/-- Exact equality between the squared Hellinger dual objective `phiDivDualObj hellingerPhi` and the
rotated second-order cone infimum for every `0 ≤ lam` (including `lam = 0`) and `xi : ℝ`. -/
theorem phiDivDualObj_hellinger_eq_sInf_rsocp {ι : Type*} [Fintype ι] {q : ι → ℝ}
    (hq : ∀ j, 0 < q j) (hq_sum : ∑ j, q j = 1) (δ : ℝ) (u : ι → ℝ)
    {lam : ℝ} (hlam : 0 ≤ lam) (xi : ℝ) :
    phiDivDualObj hellingerPhi q δ u lam xi =
      sInf {val : EReal | ∃ β τ : ι → ℝ, IsHellingerRSOCPFeasible u lam xi β τ ∧
        val = ((xi + (δ - 1) * lam + ∑ j, q j * β j : ℝ) : EReal)} := by
  have hbot : ∀ j ∈ Finset.univ,
      (q j : EReal) * posPerspConjugate hellingerPhi lam (u j - xi) ≠ ⊥ := fun j _ ↦
    mul_posPerspConjugate_ne_bot ⟨1, zero_le_one, by simp⟩ (hq j).le lam (u j - xi)
  -- Step 1: Handle the recession case `lam = 0` separately from `0 < lam`.
  rcases eq_or_lt_of_le hlam with rfl | hlam_pos
  · by_cases hfeas : ∀ j, u j ≤ xi
    · have hdual : phiDivDualObj hellingerPhi q δ u 0 xi = (xi : EReal) := by
        rw [phiDivDualObj_apply, mul_zero, add_zero]
        have hsum0 : (∑ j, (q j : EReal) * posPerspConjugate hellingerPhi 0 (u j - xi)) = 0 :=
          Finset.sum_eq_zero fun j _ ↦ by
            simp [posPerspConjugate_hellingerPhi_zero, sub_nonpos.mpr (hfeas j)]
        rw [hsum0, add_zero]
      rw [hdual]
      refine le_antisymm ?_ ?_
      · refine le_sInf ?_
        rintro _ ⟨β, τ, ⟨hβ, _⟩, rfl⟩
        rw [EReal.coe_le_coe_iff]
        have hsum_nn : 0 ≤ ∑ j, q j * β j :=
          Finset.sum_nonneg fun j _ ↦ mul_nonneg (hq j).le (hβ j)
        linarith
      · refine sInf_le ⟨fun _ ↦ 0, fun j ↦ xi - u j, ⟨fun _ ↦ le_rfl,
          fun j ↦ sub_nonneg.mpr (hfeas j), fun j ↦ by linarith, fun _ ↦ by norm_num⟩, ?_⟩
        simp
    · push Not at hfeas
      obtain ⟨j₀, hj₀⟩ := hfeas
      have htop : (q j₀ : EReal) * posPerspConjugate hellingerPhi 0 (u j₀ - xi) = ⊤ := by
        have hnot : ¬ u j₀ - xi ≤ 0 := not_le.mpr (sub_pos.mpr hj₀)
        simp [posPerspConjugate_hellingerPhi_zero, hnot, EReal.coe_mul_top_of_pos (hq j₀)]
      have hsum_top := finset_sum_eq_top_of_mem Finset.univ hbot (Finset.mem_univ j₀) htop
      rw [phiDivDualObj_apply, hsum_top, EReal.coe_add_top]
      have hempty : {val : EReal | ∃ β τ : ι → ℝ, IsHellingerRSOCPFeasible u 0 xi β τ ∧
          val = ((xi + (δ - 1) * 0 + ∑ j, q j * β j : ℝ) : EReal)} = ∅ := by
        ext val
        simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_exists, not_and]
        rintro β τ ⟨_, hτ, hut, _⟩ _
        linarith [hτ j₀, hut j₀]
      rw [hempty, sInf_empty]
  -- Step 2: For `0 < lam`, split on strict feasibility `u j < xi + lam` for all `j`.
  · by_cases hfeas : ∀ j, u j < xi + lam
    · have hpersp : ∀ j : ι,
          posPerspConjugate hellingerPhi lam (u j - xi) =
            (((lam ^ 2 / (xi + lam - u j) - lam : ℝ) : EReal)) := fun j ↦ by
        have hlt : u j - xi < lam := by linarith [hfeas j]
        rw [posPerspConjugate_hellingerPhi hlam_pos]
        simp only [hlt, ↓reduceIte]
        congr 1
        have hne : xi + lam - u j ≠ 0 := (sub_pos.mpr (hfeas j)).ne'
        have hne' : lam - (u j - xi) ≠ 0 := by
          have heq : lam - (u j - xi) = xi + lam - u j := by ring
          rwa [heq]
        field_simp
        ring
      have hdual_val : phiDivDualObj hellingerPhi q δ u lam xi =
          ((xi + (δ - 1) * lam + ∑ j, q j * (lam ^ 2 / (xi + lam - u j)) : ℝ) : EReal) := by
        rw [phiDivDualObj_apply]
        simp_rw [hpersp, ← EReal.coe_mul]
        rw [← coe_finset_sum, ← EReal.coe_add]
        congr 1
        have hsum_eq : ∑ j, q j * (lam ^ 2 / (xi + lam - u j) - lam) =
            (∑ j, q j * (lam ^ 2 / (xi + lam - u j))) - lam := by
          simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hq_sum, one_mul]
        linarith
      rw [hdual_val]
      refine le_antisymm ?_ ?_
      · refine le_sInf ?_
        rintro _ ⟨β, τ, ⟨_, hτ, hut, hquad⟩, rfl⟩
        rw [EReal.coe_le_coe_iff]
        have hterm : ∀ j : ι, q j * (lam ^ 2 / (xi + lam - u j)) ≤ q j * β j := fun j ↦ by
          have hτ_pos : 0 < τ j := by
            refine lt_of_le_of_ne (hτ j) fun h0 ↦ ?_
            have hq_pos : 0 < lam ^ 2 := sq_pos_of_pos hlam_pos
            have hle := hquad j
            rw [← h0, mul_zero] at hle
            linarith
          have hτ_le : τ j ≤ xi + lam - u j := by linarith [hut j]
          have hdiv1 : lam ^ 2 / (xi + lam - u j) ≤ lam ^ 2 / τ j :=
            div_le_div_of_nonneg_left (sq_nonneg lam) hτ_pos hτ_le
          have hdiv2 : lam ^ 2 / τ j ≤ β j := by
            calc
              lam ^ 2 / τ j ≤ (β j * τ j) / τ j :=
                div_le_div_of_nonneg_right (hquad j) hτ_pos.le
              _ = β j := mul_div_cancel_right₀ (β j) hτ_pos.ne'
          exact mul_le_mul_of_nonneg_left (hdiv1.trans hdiv2) (hq j).le
        have hsum_le : (∑ j : ι, q j * (lam ^ 2 / (xi + lam - u j))) ≤ ∑ j : ι, q j * β j :=
          Finset.sum_le_sum fun j _ ↦ hterm j
        linarith
      · refine sInf_le ⟨fun j ↦ lam ^ 2 / (xi + lam - u j), fun j ↦ xi + lam - u j,
          ⟨fun j ↦ div_nonneg (sq_nonneg lam) (sub_nonneg.mpr (hfeas j).le),
            fun j ↦ sub_nonneg.mpr (hfeas j).le,
            fun j ↦ by linarith, fun j ↦ ?_⟩, rfl⟩
        have hne : xi + lam - u j ≠ 0 := (sub_pos.mpr (hfeas j)).ne'
        rw [div_mul_cancel₀ _ hne]
    -- Step 3: When some `u j₀ ≥ xi + lam`, both sides evaluate to `⊤`.
    · push Not at hfeas
      obtain ⟨j₀, hj₀⟩ := hfeas
      have htop : (q j₀ : EReal) * posPerspConjugate hellingerPhi lam (u j₀ - xi) = ⊤ := by
        have hnot : ¬ u j₀ - xi < lam := by linarith
        rw [posPerspConjugate_hellingerPhi hlam_pos]
        simp only [hnot, ↓reduceIte, EReal.coe_mul_top_of_pos (hq j₀)]
      have hsum_top := finset_sum_eq_top_of_mem Finset.univ hbot (Finset.mem_univ j₀) htop
      rw [phiDivDualObj_apply, hsum_top, EReal.coe_add_top]
      have hempty : {val : EReal | ∃ β τ : ι → ℝ, IsHellingerRSOCPFeasible u lam xi β τ ∧
          val = ((xi + (δ - 1) * lam + ∑ j, q j * β j : ℝ) : EReal)} = ∅ := by
        ext val
        simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_exists, not_and]
        rintro β τ ⟨_, hτ, hut, hquad⟩ _
        have hτ_pos : 0 < τ j₀ := by
          refine lt_of_le_of_ne (hτ j₀) fun h0 ↦ ?_
          have hq_pos : 0 < lam ^ 2 := sq_pos_of_pos hlam_pos
          have hle := hquad j₀
          rw [← h0, mul_zero] at hle
          linarith
        linarith [hut j₀]
      rw [hempty, sInf_empty]

/-- Global rotated second-order cone programming reformulation of the worst-case expectation over a
discrete squared Hellinger ambiguity ball for all radii `0 ≤ δ`. -/
theorem iSup_phiDivAmbiguityBall_hellinger_eq_sInf_rsocp {ι : Type*} [Fintype ι] {q : ι → ℝ}
    (hq_prob : ProbabilityTheory.IsProbDist q) (hq_pos : ∀ j, 0 < q j)
    {δ : ℝ} (hδ : 0 ≤ δ) (u : ι → ℝ) :
    (⨆ p ∈ phiDivAmbiguityBall hellingerPhi q δ, ((∑ j, p j * u j : ℝ) : EReal)) =
      sInf {val : EReal | ∃ (lam xi : ℝ) (β τ : ι → ℝ),
        0 ≤ lam ∧ IsHellingerRSOCPFeasible u lam xi β τ ∧
        val = ((xi + (δ - 1) * lam + ∑ j, q j * β j : ℝ) : EReal)} := by
  have hstrong : (⨆ p ∈ phiDivAmbiguityBall hellingerPhi q δ, ((∑ j, p j * u j : ℝ) : EReal)) =
      ⨅ lam ≥ (0 : ℝ), ⨅ xi : ℝ, phiDivDualObj hellingerPhi q δ u lam xi := by
    rcases eq_or_lt_of_le hδ with rfl | hδ_pos
    · exact iSup_phiDivAmbiguityBall_eq_iInf_phiDivDualObj_of_zero
        hellingerPhi_one hellingerPhi_pos_of_ne_one convex_epigraph_hellingerPhi
        lowerSemicontinuous_posExtend_hellingerPhi hq_prob hq_pos u
    · exact iSup_phiDivAmbiguityBall_eq_iInf_phiDivDualObj
        hellingerPhi_one hellingerPhi_nonneg convex_epigraph_hellingerPhi
        lowerSemicontinuous_posExtend_hellingerPhi
        ⟨0, le_rfl, zero_lt_one, by rw [hellingerPhi_of_nonneg le_rfl]; exact EReal.coe_ne_top _⟩
        ⟨2, one_lt_two, by rw [hellingerPhi_of_nonneg (by norm_num)]; exact EReal.coe_ne_top _⟩
        hq_prob hq_pos hδ_pos u
  rw [hstrong]
  have hrew := iInf_nonneg_iInf_eq_sInf (fun lam hlam xi ↦
    phiDivDualObj_hellinger_eq_sInf_rsocp hq_pos hq_prob.sum_eq_one δ u hlam xi)
  refine hrew.trans ?_
  congr 1
  ext val
  simp only [Set.mem_ofPred_eq]
  exact ⟨fun ⟨lam, xi, hlam, β, τ, hfeas, hval⟩ ↦ ⟨lam, xi, β, τ, hlam, hfeas, hval⟩,
    fun ⟨lam, xi, β, τ, hlam, hfeas, hval⟩ ↦ ⟨lam, xi, hlam, β, τ, hfeas, hval⟩⟩

end Hellinger

/-! ### 2. Sharp maximum squared Hellinger radius on the uniform simplex -/

section HellingerMaxRadius

private lemma discretePhiDiv_hellinger_uniform_eq {ι : Type*} [Fintype ι] [Nonempty ι]
    {p : ι → ℝ} (hp : ProbabilityTheory.IsProbDist p) :
    discretePhiDiv hellingerPhi p (fun _ : ι ↦ ((Fintype.card ι : ℝ)⁻¹)) =
      ((2 - 2 * (1 / √(Fintype.card ι : ℝ)) * ∑ j, √(p j) : ℝ) : EReal) := by
  let T : ℝ := (Fintype.card ι : ℝ)
  have hT_pos : 0 < T := Nat.cast_pos.mpr Fintype.card_pos
  have hsqrtT_pos : 0 < √T := Real.sqrt_pos.mpr hT_pos
  rw [discretePhiDiv_apply]
  have hterm : ∀ j : ι,
      ((T⁻¹ : ℝ) : EReal) * hellingerPhi (p j / T⁻¹) =
        ((p j - 2 * (1 / √T) * √(p j) + T⁻¹ : ℝ) : EReal) := fun j ↦ by
    have hdiv_nn : 0 ≤ p j / T⁻¹ := div_nonneg (hp.nonneg j) (inv_nonneg.mpr hT_pos.le)
    rw [hellingerPhi_of_nonneg hdiv_nn, ← EReal.coe_mul]
    congr 1
    have hdiv_eq : p j / T⁻¹ = p j * T := div_inv_eq_mul (p j) T
    rw [hdiv_eq, Real.sqrt_mul (hp.nonneg j) T]
    have hsqrtT_ne : √T ≠ 0 := hsqrtT_pos.ne'
    calc
      T⁻¹ * (√(p j) * √T - 1) ^ 2
          = T⁻¹ * (√(p j) ^ 2 * √T ^ 2 - 2 * √(p j) * √T + 1) := by ring
      _ = (√T ^ 2)⁻¹ * (p j * √T ^ 2 - 2 * √(p j) * √T + 1) := by
            rw [Real.sq_sqrt (hp.nonneg j), Real.sq_sqrt hT_pos.le]
      _ = p j - 2 * (1 / √T) * √(p j) + (√T ^ 2)⁻¹ := by
            field_simp
      _ = p j - 2 * (1 / √T) * √(p j) + T⁻¹ := by
            rw [Real.sq_sqrt hT_pos.le]
  have hsum_eq : (∑ j : ι, ((T⁻¹ : ℝ) : EReal) * hellingerPhi (p j / T⁻¹)) =
      ∑ j : ι, ((p j - 2 * (1 / √T) * √(p j) + T⁻¹ : ℝ) : EReal) :=
    Finset.sum_congr rfl fun j _ ↦ hterm j
  rw [hsum_eq, ← coe_finset_sum]
  congr 1
  have hcard : (∑ _ : ι, T⁻¹) = 1 := by
    simp [T]
  calc
    (∑ j : ι, (p j - 2 * (1 / √T) * √(p j) + T⁻¹))
        = (∑ j : ι, (p j - 2 * (1 / √T) * √(p j))) + (∑ _ : ι, T⁻¹) :=
          Finset.sum_add_distrib
    _ = (∑ j : ι, p j) - (∑ j : ι, 2 * (1 / √T) * √(p j)) + 1 := by
          rw [Finset.sum_sub_distrib, hcard]
    _ = 1 - 2 * (1 / √T) * (∑ j : ι, √(p j)) + 1 := by
          rw [hp.sum_eq_one, ← Finset.mul_sum]
    _ = 2 - 2 * (1 / √T) * ∑ j : ι, √(p j) := by ring

/-- Upper bound `2 * (1 - 1 / √|ι|)` on the squared Hellinger divergence from the uniform
distribution to any probability distribution `p` on a nonempty finite type `ι`. -/
theorem discretePhiDiv_hellinger_uniform_le {ι : Type*} [Fintype ι] [Nonempty ι]
    {p : ι → ℝ} (hp : ProbabilityTheory.IsProbDist p) :
    discretePhiDiv hellingerPhi p (fun _ : ι ↦ ((Fintype.card ι : ℝ)⁻¹)) ≤
      ((2 * (1 - 1 / √(Fintype.card ι : ℝ)) : ℝ) : EReal) := by
  rw [discretePhiDiv_hellinger_uniform_eq hp, EReal.coe_le_coe_iff]
  have hp_le_one : ∀ j : ι, p j ≤ 1 := fun j ↦ by
    have hle : p j ≤ ∑ k : ι, p k :=
      Finset.single_le_sum (fun k _ ↦ hp.nonneg k) (Finset.mem_univ j)
    linarith [hp.sum_eq_one]
  have hp_le_sqrt : ∀ j : ι, p j ≤ √(p j) := fun j ↦ by
    have hsqrt_le : √(p j) ≤ 1 := Real.sqrt_le_one.mpr (hp_le_one j)
    have hsqrt_nn : 0 ≤ √(p j) := Real.sqrt_nonneg _
    calc
      p j = √(p j) * √(p j) := (Real.mul_self_sqrt (hp.nonneg j)).symm
      _ ≤ √(p j) * 1 := mul_le_mul_of_nonneg_left hsqrt_le hsqrt_nn
      _ = √(p j) := mul_one _
  have hsum_ge : 1 ≤ ∑ j : ι, √(p j) := by
    rw [← hp.sum_eq_one]
    exact Finset.sum_le_sum fun j _ ↦ hp_le_sqrt j
  have hcoeff : 0 ≤ 2 * (1 / √(Fintype.card ι : ℝ)) := by positivity
  nlinarith

/-- Attainment of the sharp maximum squared Hellinger radius `2 * (1 - 1 / √|ι|)` around the
uniform distribution at a Dirac point mass `Pi.single j₀ 1`. -/
theorem exists_isGreatest_discretePhiDiv_hellinger_uniform {ι : Type*} [Fintype ι] [Nonempty ι] :
    ∃ pStar : ι → ℝ, ProbabilityTheory.IsProbDist pStar ∧
      discretePhiDiv hellingerPhi pStar (fun _ : ι ↦ ((Fintype.card ι : ℝ)⁻¹)) =
        ((2 * (1 - 1 / √(Fintype.card ι : ℝ)) : ℝ) : EReal) := by
  classical
  obtain ⟨j₀⟩ := ‹Nonempty ι›
  let pStar : ι → ℝ := Pi.single j₀ 1
  have hpStar : ProbabilityTheory.IsProbDist pStar := by
    refine ⟨fun j ↦ ?_, ?_⟩
    · by_cases hj : j = j₀
      · subst hj; simp [pStar]
      · simp [pStar, hj]
    · simp [pStar]
  refine ⟨pStar, hpStar, ?_⟩
  rw [discretePhiDiv_hellinger_uniform_eq hpStar]
  congr 1
  have hsqrt_sum : (∑ j : ι, √(pStar j)) = 1 := by
    have hterm : ∀ j : ι, √(pStar j) = pStar j := fun j ↦ by
      by_cases hj : j = j₀
      · subst hj; simp [pStar]
      · simp [pStar, hj]
    simp_rw [hterm]
    exact hpStar.sum_eq_one
  rw [hsqrt_sum]
  ring

end HellingerMaxRadius

/-! ### 3. Total variation divergence, conjugate, and LP reformulation -/

section Variation

/-- Total variation divergence generator `w ↦ |w - 1|` on `[0, ∞)`, extended by `⊤` on `(-∞, 0)`. -/
@[expose] noncomputable def variationPhi (w : ℝ) : EReal :=
  if 0 ≤ w then ((|w - 1| : ℝ) : EReal) else ⊤

/-- Definitional unfolding of `Optimization.variationPhi`. -/
theorem variationPhi_def (w : ℝ) :
    variationPhi w = if 0 ≤ w then ((|w - 1| : ℝ) : EReal) else ⊤ :=
  rfl

/-- Evaluation of `Optimization.variationPhi` for `0 ≤ w`. -/
@[simp, grind =]
theorem variationPhi_of_nonneg {w : ℝ} (hw : 0 ≤ w) :
    variationPhi w = ((|w - 1| : ℝ) : EReal) := by
  simp [variationPhi_def, hw]

/-- Evaluation of `Optimization.variationPhi` for `w < 0`. -/
@[simp, grind =]
theorem variationPhi_of_neg {w : ℝ} (hw : w < 0) :
    variationPhi w = ⊤ := by
  simp [variationPhi_def, not_le.mpr hw]

/-- Normalization `variationPhi 1 = 0`. -/
theorem variationPhi_one : variationPhi 1 = 0 := by
  simp

/-- Nonnegativity of `Optimization.variationPhi` on `[0, ∞)`. -/
theorem variationPhi_nonneg (w : ℝ) (hw : 0 ≤ w) : 0 ≤ variationPhi w := by
  rw [variationPhi_of_nonneg hw]
  exact EReal.coe_nonneg.mpr (abs_nonneg _)

/-- Strict positivity of `Optimization.variationPhi w` for `0 ≤ w` with `w ≠ 1`. -/
theorem variationPhi_pos_of_ne_one (w : ℝ) (hw : 0 ≤ w) (hw1 : w ≠ 1) :
    0 < variationPhi w := by
  rw [variationPhi_of_nonneg hw, EReal.coe_pos]
  exact abs_pos.mpr (sub_ne_zero.mpr hw1)

/-- Epigraph convexity of `Optimization.variationPhi` on `[0, ∞)`. -/
theorem convex_epigraph_variationPhi :
    Convex ℝ {p : ℝ × ℝ | 0 ≤ p.1 ∧ variationPhi p.1 ≤ (p.2 : EReal)} := by
  intro p₁ hp₁ p₂ hp₂ a b ha hb hab
  change 0 ≤ p₁.1 ∧ variationPhi p₁.1 ≤ (p₁.2 : EReal) at hp₁
  change 0 ≤ p₂.1 ∧ variationPhi p₂.1 ≤ (p₂.2 : EReal) at hp₂
  rw [variationPhi_of_nonneg hp₁.1, EReal.coe_le_coe_iff] at hp₁
  rw [variationPhi_of_nonneg hp₂.1, EReal.coe_le_coe_iff] at hp₂
  let w : ℝ := a * p₁.1 + b * p₂.1
  have hw : 0 ≤ w := add_nonneg (mul_nonneg ha hp₁.1) (mul_nonneg hb hp₂.1)
  change 0 ≤ w ∧ variationPhi w ≤ ((a * p₁.2 + b * p₂.2 : ℝ) : EReal)
  rw [variationPhi_of_nonneg hw, EReal.coe_le_coe_iff]
  refine ⟨hw, ?_⟩
  have hid : w - 1 = a * (p₁.1 - 1) + b * (p₂.1 - 1) := by
    dsimp [w]; linear_combination hab
  have habs : |w - 1| ≤ a * |p₁.1 - 1| + b * |p₂.1 - 1| := by
    rw [hid]
    calc
      |a * (p₁.1 - 1) + b * (p₂.1 - 1)|
          ≤ |a * (p₁.1 - 1)| + |b * (p₂.1 - 1)| := abs_add_le _ _
      _ = a * |p₁.1 - 1| + b * |p₂.1 - 1| := by
            rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb]
  nlinarith [hp₁.2, hp₂.2]

/-- Lower semicontinuity of `posExtend variationPhi` on `ℝ`. -/
theorem lowerSemicontinuous_posExtend_variationPhi :
    LowerSemicontinuous (posExtend variationPhi) :=
  lowerSemicontinuous_posExtend_of_continuous
    (continuous_abs.comp (continuous_id.sub continuous_const)) variationPhi_of_nonneg

/-- Closed-form nonnegative-domain Legendre–Fenchel conjugate of `Optimization.variationPhi`:
`-1` for `s ≤ -1`, `s` for `-1 < s ≤ 1`, and `⊤` for `1 < s`. -/
theorem posFenchelConjugate_variationPhi (s : ℝ) :
    posFenchelConjugate variationPhi s =
      if s ≤ -1 then ((-1 : ℝ) : EReal) else if s ≤ 1 then (s : EReal) else ⊤ := by
  split_ifs with hs1 hs2
  · refine le_antisymm ?_ ?_
    · rw [posFenchelConjugate_le_iff]
      intro w hw
      rw [variationPhi_of_nonneg hw, ← EReal.coe_sub, EReal.coe_le_coe_iff]
      have h1w : 1 - w ≤ |w - 1| := by
        have hneg : -(w - 1) ≤ |w - 1| := neg_le_abs (w - 1)
        linarith
      have hws : w * s ≤ -w := by nlinarith
      linarith
    · have hle := mul_sub_le_posFenchelConjugate variationPhi le_rfl s
      simpa using hle
  · refine le_antisymm ?_ ?_
    · rw [posFenchelConjugate_le_iff]
      intro w hw
      rw [variationPhi_of_nonneg hw, ← EReal.coe_sub, EReal.coe_le_coe_iff]
      rcases le_or_gt w 1 with hw1 | hw1
      · have h1w : 1 - w ≤ |w - 1| := by
          have hneg : -(w - 1) ≤ |w - 1| := neg_le_abs (w - 1)
          linarith
        have hmul : (1 - w) * (s + 1) ≥ 0 :=
          mul_nonneg (by linarith) (by linarith [not_le.mp hs1])
        linarith
      · have hw1' : w - 1 ≤ |w - 1| := le_abs_self (w - 1)
        have hmul : (w - 1) * (s - 1) ≤ 0 :=
          mul_nonpos_of_nonneg_of_nonpos (by linarith) (by linarith)
        linarith
    · have hle := mul_sub_le_posFenchelConjugate variationPhi zero_le_one s
      simpa using hle
  · have hs2' : 1 < s := not_le.mp hs2
    refine ereal_eq_top_of_forall_coe_le fun N ↦ ?_
    let w : ℝ := max 1 (N / (s - 1))
    have hw1 : 1 ≤ w := le_max_left 1 _
    have hwN : N / (s - 1) ≤ w := le_max_right 1 _
    have hw0 : 0 ≤ w := zero_le_one.trans hw1
    have hle := mul_sub_le_posFenchelConjugate variationPhi hw0 s
    rw [variationPhi_of_nonneg hw0, ← EReal.coe_sub] at hle
    refine le_trans (EReal.coe_le_coe_iff.mpr ?_) hle
    have habs : |w - 1| = w - 1 := abs_of_nonneg (sub_nonneg.mpr hw1)
    have hmul : N ≤ w * (s - 1) := (div_le_iff₀ (sub_pos.mpr hs2')).mp hwN
    rw [habs]
    linarith

/-- Perspective conjugate of `Optimization.variationPhi` for all `0 ≤ lam`:
`max (-lam) w` when `w ≤ lam`, and `⊤` when `lam < w`. -/
theorem posPerspConjugate_variationPhi {lam : ℝ} (hlam : 0 ≤ lam) (w : ℝ) :
    posPerspConjugate variationPhi lam w =
      if w ≤ lam then ((max (-lam) w : ℝ) : EReal) else ⊤ := by
  rcases eq_or_lt_of_le hlam with rfl | hlam_pos
  · split_ifs with hw
    · rw [posPerspConjugate_zero_of_nonpos_of_ne_top
        (by rw [variationPhi_of_nonneg le_rfl]; exact EReal.coe_ne_top _) hw]
      simp [hw]
    · exact posPerspConjugate_zero_of_pos
        (fun M ↦ ⟨max M 0, le_max_left M 0,
          by rw [variationPhi_of_nonneg (le_max_right M 0)]; exact EReal.coe_ne_top _⟩)
        (not_le.mp hw)
  · rw [posPerspConjugate_eq_mul_of_pos variationPhi_nonneg hlam_pos w,
      posFenchelConjugate_variationPhi]
    have hle_iff : w / lam ≤ 1 ↔ w ≤ lam := div_le_one hlam_pos
    have hneg_iff : w / lam ≤ -1 ↔ w ≤ -lam := by
      rw [div_le_iff₀ hlam_pos, neg_one_mul]
    by_cases hw1 : w ≤ -lam
    · have hdiv1 : w / lam ≤ -1 := hneg_iff.mpr hw1
      have hw : w ≤ lam := hw1.trans (by linarith)
      simp only [hdiv1, hw, ↓reduceIte, ← EReal.coe_mul]
      congr 1
      rw [mul_neg_one, max_eq_left hw1]
    · have hdiv1 : ¬ w / lam ≤ -1 := fun h ↦ hw1 (hneg_iff.mp h)
      by_cases hw : w ≤ lam
      · have hdiv2 : w / lam ≤ 1 := hle_iff.mpr hw
        simp only [hdiv1, hdiv2, hw, ↓reduceIte, ← EReal.coe_mul]
        congr 1
        rw [mul_div_cancel₀ w hlam_pos.ne', max_eq_right (not_le.mp hw1).le]
      · have hdiv2 : ¬ w / lam ≤ 1 := fun h ↦ hw (hle_iff.mp h)
        simp only [hdiv1, hdiv2, hw, ↓reduceIte, EReal.coe_mul_top_of_pos hlam_pos]

/-- Feasibility predicate for the linear programming subproblem associated with the total variation
dual objective at multipliers `(lam, xi)`:
`-lam ≤ β j`, `u j - xi ≤ β j`, and `u j - xi ≤ lam` for all `j`. -/
@[expose] def IsVariationLPFeasible {ι : Type*} (u : ι → ℝ) (lam xi : ℝ) (β : ι → ℝ) : Prop :=
  (∀ j, -lam ≤ β j) ∧ (∀ j, u j - xi ≤ β j) ∧ (∀ j, u j - xi ≤ lam)

/-- Definitional unfolding of `Optimization.IsVariationLPFeasible`. -/
theorem isVariationLPFeasible_def {ι : Type*} (u : ι → ℝ) (lam xi : ℝ) (β : ι → ℝ) :
    IsVariationLPFeasible u lam xi β ↔
      (∀ j, -lam ≤ β j) ∧ (∀ j, u j - xi ≤ β j) ∧ (∀ j, u j - xi ≤ lam) :=
  Iff.rfl

/-- Componentwise characterization of `Optimization.IsVariationLPFeasible`. -/
@[simp, grind =]
theorem isVariationLPFeasible_iff {ι : Type*} (u : ι → ℝ) (lam xi : ℝ) (β : ι → ℝ) :
    IsVariationLPFeasible u lam xi β ↔
      (∀ j, -lam ≤ β j) ∧ (∀ j, u j - xi ≤ β j) ∧ (∀ j, u j - xi ≤ lam) :=
  Iff.rfl

/-- Exact equality between the total variation dual objective `phiDivDualObj variationPhi` and the
linear programming infimum for every `0 ≤ lam` and `xi : ℝ`. -/
theorem phiDivDualObj_variation_eq_sInf_lp {ι : Type*} [Fintype ι] {q : ι → ℝ}
    (hq : ∀ j, 0 < q j) (δ : ℝ) (u : ι → ℝ) {lam : ℝ} (hlam : 0 ≤ lam) (xi : ℝ) :
    phiDivDualObj variationPhi q δ u lam xi =
      sInf {val : EReal | ∃ β : ι → ℝ, IsVariationLPFeasible u lam xi β ∧
        val = ((xi + δ * lam + ∑ j, q j * β j : ℝ) : EReal)} := by
  have hbot : ∀ j ∈ Finset.univ,
      (q j : EReal) * posPerspConjugate variationPhi lam (u j - xi) ≠ ⊥ := fun j _ ↦
    mul_posPerspConjugate_ne_bot ⟨1, zero_le_one, by simp⟩ (hq j).le lam (u j - xi)
  -- Step 1: When `u j - xi ≤ lam` for all `j`, evaluate at `β j = max (-lam) (u j - xi)`.
  by_cases hfeas : ∀ j, u j - xi ≤ lam
  · have hpersp : ∀ j : ι,
        posPerspConjugate variationPhi lam (u j - xi) =
          ((max (-lam) (u j - xi) : ℝ) : EReal) := fun j ↦ by
      rw [posPerspConjugate_variationPhi hlam]
      simp only [hfeas j, ↓reduceIte]
    have hdual_val : phiDivDualObj variationPhi q δ u lam xi =
        ((xi + δ * lam + ∑ j, q j * max (-lam) (u j - xi) : ℝ) : EReal) := by
      rw [phiDivDualObj_apply]
      simp_rw [hpersp, ← EReal.coe_mul]
      rw [← coe_finset_sum, ← EReal.coe_add]
    rw [hdual_val]
    refine le_antisymm ?_ ?_
    · refine le_sInf ?_
      rintro _ ⟨β, ⟨h1, h2, _⟩, rfl⟩
      rw [EReal.coe_le_coe_iff]
      have hterm : ∀ j : ι, q j * max (-lam) (u j - xi) ≤ q j * β j := fun j ↦
        mul_le_mul_of_nonneg_left (max_le (h1 j) (h2 j)) (hq j).le
      have hsum_le : (∑ j : ι, q j * max (-lam) (u j - xi)) ≤ ∑ j : ι, q j * β j :=
        Finset.sum_le_sum fun j _ ↦ hterm j
      linarith
    · exact sInf_le ⟨fun j ↦ max (-lam) (u j - xi),
        ⟨fun j ↦ le_max_left _ _, fun j ↦ le_max_right _ _, hfeas⟩, rfl⟩
  -- Step 2: When `u j₀ - xi > lam` for some `j₀`, both sides evaluate to `⊤`.
  · push Not at hfeas
    obtain ⟨j₀, hj₀⟩ := hfeas
    have htop : (q j₀ : EReal) * posPerspConjugate variationPhi lam (u j₀ - xi) = ⊤ := by
      have hnot : ¬ u j₀ - xi ≤ lam := not_le.mpr hj₀
      rw [posPerspConjugate_variationPhi hlam]
      simp only [hnot, ↓reduceIte, EReal.coe_mul_top_of_pos (hq j₀)]
    have hsum_top := finset_sum_eq_top_of_mem Finset.univ hbot (Finset.mem_univ j₀) htop
    rw [phiDivDualObj_apply, hsum_top, EReal.coe_add_top]
    have hempty : {val : EReal | ∃ β : ι → ℝ, IsVariationLPFeasible u lam xi β ∧
        val = ((xi + δ * lam + ∑ j, q j * β j : ℝ) : EReal)} = ∅ := by
      ext val
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_exists, not_and]
      rintro β ⟨_, _, h3⟩ _
      linarith [h3 j₀]
    rw [hempty, sInf_empty]

/-- Global linear programming reformulation of the worst-case expectation over a discrete total
variation ambiguity ball for all radii `0 ≤ δ`. -/
theorem iSup_phiDivAmbiguityBall_variation_eq_sInf_lp {ι : Type*} [Fintype ι] {q : ι → ℝ}
    (hq_prob : ProbabilityTheory.IsProbDist q) (hq_pos : ∀ j, 0 < q j)
    {δ : ℝ} (hδ : 0 ≤ δ) (u : ι → ℝ) :
    (⨆ p ∈ phiDivAmbiguityBall variationPhi q δ, ((∑ j, p j * u j : ℝ) : EReal)) =
      sInf {val : EReal | ∃ (lam xi : ℝ) (β : ι → ℝ),
        0 ≤ lam ∧ IsVariationLPFeasible u lam xi β ∧
        val = ((xi + δ * lam + ∑ j, q j * β j : ℝ) : EReal)} := by
  have hstrong : (⨆ p ∈ phiDivAmbiguityBall variationPhi q δ, ((∑ j, p j * u j : ℝ) : EReal)) =
      ⨅ lam ≥ (0 : ℝ), ⨅ xi : ℝ, phiDivDualObj variationPhi q δ u lam xi := by
    rcases eq_or_lt_of_le hδ with rfl | hδ_pos
    · exact iSup_phiDivAmbiguityBall_eq_iInf_phiDivDualObj_of_zero
        variationPhi_one variationPhi_pos_of_ne_one convex_epigraph_variationPhi
        lowerSemicontinuous_posExtend_variationPhi hq_prob hq_pos u
    · exact iSup_phiDivAmbiguityBall_eq_iInf_phiDivDualObj
        variationPhi_one variationPhi_nonneg convex_epigraph_variationPhi
        lowerSemicontinuous_posExtend_variationPhi
        ⟨0, le_rfl, zero_lt_one, by rw [variationPhi_of_nonneg le_rfl]; exact EReal.coe_ne_top _⟩
        ⟨2, one_lt_two, by rw [variationPhi_of_nonneg (by norm_num)]; exact EReal.coe_ne_top _⟩
        hq_prob hq_pos hδ_pos u
  rw [hstrong]
  have hrew := iInf_nonneg_iInf_eq_sInf (fun lam hlam xi ↦
    phiDivDualObj_variation_eq_sInf_lp hq_pos δ u hlam xi)
  refine hrew.trans ?_
  congr 1
  ext val
  simp only [Set.mem_ofPred_eq]
  exact ⟨fun ⟨lam, xi, hlam, β, hfeas, hval⟩ ↦ ⟨lam, xi, β, hlam, hfeas, hval⟩,
    fun ⟨lam, xi, β, hlam, hfeas, hval⟩ ↦ ⟨lam, xi, hlam, β, hfeas, hval⟩⟩

end Variation

/-! ### 4. Explicit `Fin 2` attainment and zero-radius non-attainment witnesses -/

section Fin2Witnesses

private lemma isProbDist_uniform_fin2 :
    ProbabilityTheory.IsProbDist (![1 / 2, 1 / 2] : Fin 2 → ℝ) := by
  refine ⟨fun j ↦ ?_, by simp [Fin.sum_univ_two]; norm_num⟩
  fin_cases j <;> norm_num

private lemma pos_uniform_fin2 :
    ∀ j : Fin 2, 0 < (![1 / 2, 1 / 2] : Fin 2 → ℝ) j := by
  intro j
  fin_cases j <;> norm_num

/-- Exact rational positive-radius squared Hellinger DRO witness on `Fin 2`:
with `q = ![1 / 2, 1 / 2]`, `u = ![0, 1]`, and `δ = 2 / 5`, the primal maximum is attained at
`pStar = ![1 / 50, 49 / 50]` and the dual/RSOCP infimum is attained at `lamStar = 7 / 30`,
`xiStar = 14 / 15`, `βStar = ![7 / 150, 49 / 150]`, `τStar = ![7 / 6, 1 / 6]`, with common optimal
value `49 / 50`. -/
theorem hellinger_dro_fin2_witness :
    let q : Fin 2 → ℝ := ![1 / 2, 1 / 2]
    let u : Fin 2 → ℝ := ![0, 1]
    let δ : ℝ := 2 / 5
    let pStar : Fin 2 → ℝ := ![1 / 50, 49 / 50]
    let βStar : Fin 2 → ℝ := ![7 / 150, 49 / 150]
    let τStar : Fin 2 → ℝ := ![7 / 6, 1 / 6]
    pStar ∈ phiDivAmbiguityBall hellingerPhi q δ ∧
      ((∑ j, pStar j * u j : ℝ) : EReal) = ((49 / 50 : ℝ) : EReal) ∧
      IsHellingerRSOCPFeasible u (7 / 30) (14 / 15) βStar τStar ∧
      ((14 / 15 + (δ - 1) * (7 / 30) + ∑ j, q j * βStar j : ℝ) : EReal) =
        ((49 / 50 : ℝ) : EReal) ∧
      (⨆ p ∈ phiDivAmbiguityBall hellingerPhi q δ, ((∑ j, p j * u j : ℝ) : EReal)) =
        ((49 / 50 : ℝ) : EReal) ∧
      sInf {val : EReal | ∃ (lam xi : ℝ) (β τ : Fin 2 → ℝ),
        0 ≤ lam ∧ IsHellingerRSOCPFeasible u lam xi β τ ∧
        val = ((xi + (δ - 1) * lam + ∑ j, q j * β j : ℝ) : EReal)} =
        ((49 / 50 : ℝ) : EReal) := by
  intro q u δ pStar βStar τStar
  have hpStar_prob : ProbabilityTheory.IsProbDist pStar := by
    refine ⟨fun j ↦ ?_, by simp [pStar, Fin.sum_univ_two]; norm_num⟩
    fin_cases j <;> norm_num [pStar]
  have hsqrt0 : √(1 / 25 : ℝ) = 1 / 5 := by
    rw [show (1 / 25 : ℝ) = (1 / 5) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hsqrt1 : √(49 / 25 : ℝ) = 7 / 5 := by
    rw [show (49 / 25 : ℝ) = (7 / 5) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hpStar_mem : pStar ∈ phiDivAmbiguityBall hellingerPhi q δ := by
    refine ⟨hpStar_prob, ?_⟩
    rw [discretePhiDiv_apply, Fin.sum_univ_two]
    have hd0 : pStar 0 / q 0 = 1 / 25 := by norm_num [pStar, q]
    have hd1 : pStar 1 / q 1 = 49 / 25 := by norm_num [pStar, q]
    rw [hd0, hd1, hellingerPhi_of_nonneg (by norm_num), hellingerPhi_of_nonneg (by norm_num),
      hsqrt0, hsqrt1]
    simp only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, q, δ]
    norm_num [← EReal.coe_add, ← EReal.coe_mul]
  have hprimal_val : ((∑ j, pStar j * u j : ℝ) : EReal) = ((49 / 50 : ℝ) : EReal) := by
    simp [pStar, u, Fin.sum_univ_two]
  have hrsocp_feas : IsHellingerRSOCPFeasible u (7 / 30) (14 / 15) βStar τStar := by
    refine ⟨fun j ↦ ?_, fun j ↦ ?_, fun j ↦ ?_, fun j ↦ ?_⟩ <;>
      fin_cases j <;> norm_num [u, βStar, τStar]
  have hrsocp_val :
      ((14 / 15 + (δ - 1) * (7 / 30) + ∑ j, q j * βStar j : ℝ) : EReal) =
        ((49 / 50 : ℝ) : EReal) := by
    simp only [Fin.sum_univ_two, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
      q, δ, βStar]
    norm_num
  have hrsocp_eq := iSup_phiDivAmbiguityBall_hellinger_eq_sInf_rsocp
    isProbDist_uniform_fin2 pos_uniform_fin2 (by norm_num : (0 : ℝ) ≤ δ) u
  have hsup_ge : ((49 / 50 : ℝ) : EReal) ≤
      ⨆ p ∈ phiDivAmbiguityBall hellingerPhi q δ, ((∑ j, p j * u j : ℝ) : EReal) :=
    hprimal_val ▸ le_iSup₂
      (f := fun p (_ : p ∈ phiDivAmbiguityBall hellingerPhi q δ) ↦ ((∑ j, p j * u j : ℝ) : EReal))
      pStar hpStar_mem
  have hsInf_le : sInf {val : EReal | ∃ (lam xi : ℝ) (β τ : Fin 2 → ℝ),
      0 ≤ lam ∧ IsHellingerRSOCPFeasible u lam xi β τ ∧
      val = ((xi + (δ - 1) * lam + ∑ j, q j * β j : ℝ) : EReal)} ≤
      ((49 / 50 : ℝ) : EReal) :=
    hrsocp_val ▸ sInf_le ⟨7 / 30, 14 / 15, βStar, τStar, by norm_num, hrsocp_feas, rfl⟩
  have hsup_eq : (⨆ p ∈ phiDivAmbiguityBall hellingerPhi q δ,
      ((∑ j, p j * u j : ℝ) : EReal)) = ((49 / 50 : ℝ) : EReal) :=
    le_antisymm (hrsocp_eq ▸ hsInf_le) hsup_ge
  exact ⟨hpStar_mem, hprimal_val, hrsocp_feas, hrsocp_val, hsup_eq, hrsocp_eq.symm.trans hsup_eq⟩

/-- Exact rational positive-radius total variation DRO witness on `Fin 2`:
with `q = ![1 / 2, 1 / 2]`, `u = ![0, 1]`, and `δ = 1 / 2`, the primal maximum is attained at
`pStar = ![1 / 4, 3 / 4]` and the dual/LP infimum is attained at `lamStar = 1 / 2`,
`xiStar = 1 / 2`, `βStar = ![-1 / 2, 1 / 2]`, with common optimal value `3 / 4`. -/
theorem variation_dro_fin2_witness :
    let q : Fin 2 → ℝ := ![1 / 2, 1 / 2]
    let u : Fin 2 → ℝ := ![0, 1]
    let δ : ℝ := 1 / 2
    let pStar : Fin 2 → ℝ := ![1 / 4, 3 / 4]
    let βStar : Fin 2 → ℝ := ![-1 / 2, 1 / 2]
    pStar ∈ phiDivAmbiguityBall variationPhi q δ ∧
      ((∑ j, pStar j * u j : ℝ) : EReal) = ((3 / 4 : ℝ) : EReal) ∧
      IsVariationLPFeasible u (1 / 2) (1 / 2) βStar ∧
      ((1 / 2 + δ * (1 / 2) + ∑ j, q j * βStar j : ℝ) : EReal) = ((3 / 4 : ℝ) : EReal) ∧
      (⨆ p ∈ phiDivAmbiguityBall variationPhi q δ, ((∑ j, p j * u j : ℝ) : EReal)) =
        ((3 / 4 : ℝ) : EReal) ∧
      sInf {val : EReal | ∃ (lam xi : ℝ) (β : Fin 2 → ℝ),
        0 ≤ lam ∧ IsVariationLPFeasible u lam xi β ∧
        val = ((xi + δ * lam + ∑ j, q j * β j : ℝ) : EReal)} =
        ((3 / 4 : ℝ) : EReal) := by
  intro q u δ pStar βStar
  have hpStar_prob : ProbabilityTheory.IsProbDist pStar := by
    refine ⟨fun j ↦ ?_, by simp [pStar, Fin.sum_univ_two]; norm_num⟩
    fin_cases j <;> norm_num [pStar]
  have hpStar_mem : pStar ∈ phiDivAmbiguityBall variationPhi q δ := by
    refine ⟨hpStar_prob, ?_⟩
    rw [discretePhiDiv_apply, Fin.sum_univ_two]
    have hd0 : pStar 0 / q 0 = 1 / 2 := by norm_num [pStar, q]
    have hd1 : pStar 1 / q 1 = 3 / 2 := by norm_num [pStar, q]
    rw [hd0, hd1, variationPhi_of_nonneg (by norm_num), variationPhi_of_nonneg (by norm_num)]
    simp only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, q, δ]
    norm_num [← EReal.coe_add, ← EReal.coe_mul]
  have hprimal_val : ((∑ j, pStar j * u j : ℝ) : EReal) = ((3 / 4 : ℝ) : EReal) := by
    simp [pStar, u, Fin.sum_univ_two]
  have hlp_feas : IsVariationLPFeasible u (1 / 2) (1 / 2) βStar := by
    refine ⟨fun j ↦ ?_, fun j ↦ ?_, fun j ↦ ?_⟩ <;>
      fin_cases j <;> norm_num [u, βStar]
  have hlp_val :
      ((1 / 2 + δ * (1 / 2) + ∑ j, q j * βStar j : ℝ) : EReal) = ((3 / 4 : ℝ) : EReal) := by
    simp only [Fin.sum_univ_two, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
      q, δ, βStar]
    norm_num
  have hlp_eq := iSup_phiDivAmbiguityBall_variation_eq_sInf_lp
    isProbDist_uniform_fin2 pos_uniform_fin2 (by norm_num : (0 : ℝ) ≤ δ) u
  have hsup_ge : ((3 / 4 : ℝ) : EReal) ≤
      ⨆ p ∈ phiDivAmbiguityBall variationPhi q δ, ((∑ j, p j * u j : ℝ) : EReal) :=
    hprimal_val ▸ le_iSup₂
      (f := fun p (_ : p ∈ phiDivAmbiguityBall variationPhi q δ) ↦ ((∑ j, p j * u j : ℝ) : EReal))
      pStar hpStar_mem
  have hsInf_le : sInf {val : EReal | ∃ (lam xi : ℝ) (β : Fin 2 → ℝ),
      0 ≤ lam ∧ IsVariationLPFeasible u lam xi β ∧
      val = ((xi + δ * lam + ∑ j, q j * β j : ℝ) : EReal)} ≤
      ((3 / 4 : ℝ) : EReal) :=
    hlp_val ▸ sInf_le ⟨1 / 2, 1 / 2, βStar, by norm_num, hlp_feas, rfl⟩
  have hsup_eq : (⨆ p ∈ phiDivAmbiguityBall variationPhi q δ,
      ((∑ j, p j * u j : ℝ) : EReal)) = ((3 / 4 : ℝ) : EReal) :=
    le_antisymm (hlp_eq ▸ hsInf_le) hsup_ge
  exact ⟨hpStar_mem, hprimal_val, hlp_feas, hlp_val, hsup_eq, hlp_eq.symm.trans hsup_eq⟩

/-- Zero-radius (`δ = 0`) squared Hellinger sharpness and non-attainment witness on `Fin 2`:
with `q = ![1 / 2, 1 / 2]` and `u = ![0, 1]`, both the zero-radius primal supremum and dual infimum
equal `1 / 2`, yet `((1 / 2 : ℝ) : EReal) < phiDivDualObj hellingerPhi q 0 u lam xi` strictly for
every `0 ≤ lam` (and in particular every `0 < lam`) and `xi : ℝ`. -/
theorem hellinger_zero_radius_nonattainment_witness :
    let q : Fin 2 → ℝ := ![1 / 2, 1 / 2]
    let u : Fin 2 → ℝ := ![0, 1]
    (⨆ p ∈ phiDivAmbiguityBall hellingerPhi q 0, ((∑ j, p j * u j : ℝ) : EReal)) =
        ((1 / 2 : ℝ) : EReal) ∧
      (⨅ lam ≥ (0 : ℝ), ⨅ xi : ℝ, phiDivDualObj hellingerPhi q 0 u lam xi) =
        ((1 / 2 : ℝ) : EReal) ∧
      ∀ lam : ℝ, 0 ≤ lam → ∀ xi : ℝ,
        ((1 / 2 : ℝ) : EReal) < phiDivDualObj hellingerPhi q 0 u lam xi := by
  intro q u
  have hstrong := iSup_phiDivAmbiguityBall_eq_iInf_phiDivDualObj_of_zero
    hellingerPhi_one hellingerPhi_pos_of_ne_one convex_epigraph_hellingerPhi
    lowerSemicontinuous_posExtend_hellingerPhi isProbDist_uniform_fin2 pos_uniform_fin2 u
  -- Step 1: Show `phiDivDualObj hellingerPhi q 0 u lam xi > 1 / 2` for every `(lam, xi)`.
  have hstrict : ∀ lam : ℝ, 0 ≤ lam → ∀ xi : ℝ,
      ((1 / 2 : ℝ) : EReal) < phiDivDualObj hellingerPhi q 0 u lam xi := by
    intro lam hlam xi
    rw [phiDivDualObj_apply, zero_mul, add_zero, Fin.sum_univ_two]
    have hu0 : u 0 - xi = -xi := by simp [u]
    have hu1 : u 1 - xi = 1 - xi := by simp [u]
    have hq0 : q 0 = 1 / 2 := rfl
    have hq1 : q 1 = 1 / 2 := rfl
    rcases eq_or_lt_of_le hlam with rfl | hlam_pos
    · by_cases hxi : 1 ≤ xi
      · have h0 : posPerspConjugate hellingerPhi 0 (u 0 - xi) = 0 := by
          rw [posPerspConjugate_hellingerPhi_zero, ite_eq_left_iff.mpr fun h ↦ by linarith]
        have h1 : posPerspConjugate hellingerPhi 0 (u 1 - xi) = 0 := by
          rw [posPerspConjugate_hellingerPhi_zero, ite_eq_left_iff.mpr fun h ↦ by linarith]
        rw [h0, h1, mul_zero, mul_zero, add_zero, add_zero, EReal.coe_lt_coe_iff]
        linarith
      · have h0_ne_bot : (q 0 : EReal) * posPerspConjugate hellingerPhi 0 (u 0 - xi) ≠ ⊥ :=
          mul_posPerspConjugate_ne_bot ⟨1, zero_le_one, by simp⟩ (pos_uniform_fin2 0).le 0
            (u 0 - xi)
        have h1_top : (q 1 : EReal) * posPerspConjugate hellingerPhi 0 (u 1 - xi) = ⊤ := by
          have : xi < 1 := not_le.mp hxi
          rw [posPerspConjugate_hellingerPhi_zero, ite_eq_right_iff.mpr fun h ↦ by linarith,
            EReal.coe_mul_top_of_pos (pos_uniform_fin2 1)]
        rw [h1_top, EReal.add_top_of_ne_bot h0_ne_bot, EReal.coe_add_top]
        exact EReal.coe_lt_top _
    · by_cases hxi : xi + lam ≤ 1
      · have h0_ne_bot : (q 0 : EReal) * posPerspConjugate hellingerPhi lam (u 0 - xi) ≠ ⊥ :=
          mul_posPerspConjugate_ne_bot ⟨1, zero_le_one, by simp⟩ (pos_uniform_fin2 0).le lam
            (u 0 - xi)
        have h1_top : (q 1 : EReal) * posPerspConjugate hellingerPhi lam (u 1 - xi) = ⊤ := by
          rw [posPerspConjugate_hellingerPhi hlam_pos, ite_eq_right_iff.mpr fun h ↦ by linarith,
            EReal.coe_mul_top_of_pos (pos_uniform_fin2 1)]
        rw [h1_top, EReal.add_top_of_ne_bot h0_ne_bot, EReal.coe_add_top]
        exact EReal.coe_lt_top _
      · have hxi' : 1 < xi + lam := not_le.mp hxi
        have h0 : posPerspConjugate hellingerPhi lam (u 0 - xi) =
            (((lam * (-xi)) / (lam + xi) : ℝ) : EReal) := by
          rw [posPerspConjugate_hellingerPhi hlam_pos, ite_eq_left_iff.mpr fun h ↦ by linarith, hu0]
          congr 1
          ring
        have h1 : posPerspConjugate hellingerPhi lam (u 1 - xi) =
            (((lam * (1 - xi)) / (lam + xi - 1) : ℝ) : EReal) := by
          rw [posPerspConjugate_hellingerPhi hlam_pos, ite_eq_left_iff.mpr fun h ↦ by linarith, hu1]
          congr 1
          ring
        rw [h0, h1, hq0, hq1, ← EReal.coe_mul, ← EReal.coe_mul, ← EReal.coe_add, ← EReal.coe_add,
          EReal.coe_lt_coe_iff]
        let t : ℝ := xi + lam - 1
        have ht : 0 < t := sub_pos.mpr hxi'
        have : 0 < t + 1 := by linarith
        have hth : 0 < t + 1 / 2 := by linarith
        have hid : xi + (1 / 2 : ℝ) * (lam * (-xi) / (lam + xi)) +
            (1 / 2 : ℝ) * (lam * (1 - xi) / (lam + xi - 1)) =
            1 / 2 + (xi - 1 / 2) ^ 2 / (t + 1 / 2) +
              lam ^ 2 / (4 * t * (t + 1) * (t + 1 / 2)) := by
          have hne1 : lam + xi ≠ 0 := by linarith
          have hne2 : lam + xi - 1 ≠ 0 := by linarith
          have : t ≠ 0 := ht.ne'
          have : t + 1 / 2 ≠ 0 := hth.ne'
          dsimp [t]
          field_simp
          ring
        have hterm1 : 0 ≤ (xi - 1 / 2) ^ 2 / (t + 1 / 2) :=
          div_nonneg (sq_nonneg _) hth.le
        have hterm2 : 0 < lam ^ 2 / (4 * t * (t + 1) * (t + 1 / 2)) := by positivity
        linarith [hid]
  -- Step 2: Show the primal supremum is at least `1 / 2` and the dual infimum is at most `1 / 2`.
  have hprimal_ge : ((1 / 2 : ℝ) : EReal) ≤
      ⨆ p ∈ phiDivAmbiguityBall hellingerPhi q 0, ((∑ j, p j * u j : ℝ) : EReal) := by
    have hq_mem : q ∈ phiDivAmbiguityBall hellingerPhi q 0 :=
      mem_phiDivAmbiguityBall_self hellingerPhi_one isProbDist_uniform_fin2 le_rfl
    have hq_val : ((∑ j, q j * u j : ℝ) : EReal) = ((1 / 2 : ℝ) : EReal) := by
      simp [q, u, Fin.sum_univ_two]
    exact hq_val ▸ le_iSup₂
      (f := fun p (_ : p ∈ phiDivAmbiguityBall hellingerPhi q 0) ↦ ((∑ j, p j * u j : ℝ) : EReal))
      q hq_mem
  have hdual_le : (⨅ lam ≥ (0 : ℝ), ⨅ xi : ℝ, phiDivDualObj hellingerPhi q 0 u lam xi) ≤
      ((1 / 2 : ℝ) : EReal) := by
    refine ereal_le_of_forall_pos_le_add fun ε hε ↦ ?_
    let lam : ℝ := 1 / 2 + 1 / ε
    have hlam_pos : 0 < lam := by positivity
    have hlam_nn : 0 ≤ lam := hlam_pos.le
    have hlam_gt : (1 / 2 : ℝ) < lam := by
      have : (0 : ℝ) < 1 / ε := div_pos zero_lt_one hε
      dsimp [lam]; linarith
    refine (iInf₂_le (f := fun l (_ : l ≥ 0) ↦ ⨅ xi : ℝ, phiDivDualObj hellingerPhi q 0 u l xi)
      lam hlam_nn).trans ((iInf_le _ (1 / 2 : ℝ)).trans ?_)
    rw [phiDivDualObj_apply, zero_mul, add_zero, Fin.sum_univ_two]
    have h0 : posPerspConjugate hellingerPhi lam (u 0 - 1 / 2) =
        (((lam * (-1 / 2)) / (lam + 1 / 2) : ℝ) : EReal) := by
      have hlt0 : u 0 - 1 / 2 < lam := by simp [u]; linarith
      rw [posPerspConjugate_hellingerPhi hlam_pos]
      simp only [hlt0, ↓reduceIte]
      congr 1; simp [u]; ring
    have h1 : posPerspConjugate hellingerPhi lam (u 1 - 1 / 2) =
        (((lam * (1 / 2)) / (lam - 1 / 2) : ℝ) : EReal) := by
      have hlt1 : u 1 - 1 / 2 < lam := by simp [u]; linarith
      rw [posPerspConjugate_hellingerPhi hlam_pos]
      simp only [hlt1, ↓reduceIte]
      congr 1; simp [u]; ring
    rw [h0, h1]
    simp only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, q]
    rw [← EReal.coe_mul, ← EReal.coe_mul, ← EReal.coe_add, ← EReal.coe_add, EReal.coe_le_coe_iff]
    have : lam + 1 / 2 ≠ 0 := by linarith
    have : lam - 1 / 2 ≠ 0 := by linarith
    have hε_ne : ε ≠ 0 := hε.ne'
    have hid : (1 / 2 : ℝ) + (1 / 2 : ℝ) * (lam * (-1 / 2) / (lam + 1 / 2)) +
        (1 / 2 : ℝ) * (lam * (1 / 2) / (lam - 1 / 2)) =
        1 / 2 + ε * (2 + ε) / (8 * (1 + ε)) := by
      dsimp [lam]
      field_simp
      ring
    have hle_eps : ε * (2 + ε) / (8 * (1 + ε)) ≤ ε := by
      rw [div_le_iff₀ (by positivity)]
      nlinarith [sq_nonneg ε]
    linarith [hid]
  have hprimal_eq : (⨆ p ∈ phiDivAmbiguityBall hellingerPhi q 0, ((∑ j, p j * u j : ℝ) : EReal)) =
      ((1 / 2 : ℝ) : EReal) :=
    le_antisymm (hstrong ▸ hdual_le) hprimal_ge
  exact ⟨hprimal_eq, hstrong.symm.trans hprimal_eq, hstrict⟩

end Fin2Witnesses

end Optimization
