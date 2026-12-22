/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.Calculus.PeriodicExtension.Gluing
public import Mathlib.Algebra.Group.EvenFunction
public import Mathlib.Analysis.Calculus.ContDiff.Defs

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Odd Periodic Extensions on `[0, L]`

This module develops the `2 * L`-periodic odd extension
`PaperLib.PeriodicExtension.oddPeriodicExtend` of a function `f : ℝ → E` defined on `[0, L]` into a
normed space `E`, obtained by specializing `PaperLib.PeriodicExtension.hermitePeriodicExtension`
with the odd reflection `y ↦ -f (2 * L - y)` on `[L, 2 * L]`.

## Main declarations

* `PaperLib.PeriodicExtension.oddPeriodicExtend`,
  `PaperLib.PeriodicExtension.oddPeriodicExtend_def`,
  `PaperLib.PeriodicExtension.oddPeriodicExtend_apply`: odd `2 * L`-periodic extension of `f` from
  `[0, L]` via Hermite gluing.
* `PaperLib.PeriodicExtension.periodic_oddPeriodicExtend`,
  `PaperLib.PeriodicExtension.eqOn_oddPeriodicExtend_Ico`,
  `PaperLib.PeriodicExtension.eqOn_oddPeriodicExtend_Icc`,
  `PaperLib.PeriodicExtension.eqOn_oddPeriodicExtend_neg_Ioo`,
  `PaperLib.PeriodicExtension.eqOn_oddPeriodicExtend_neg_Icc`,
  `PaperLib.PeriodicExtension.odd_oddPeriodicExtend`,
  `PaperLib.PeriodicExtension.oddPeriodicExtend_zero`,
  `PaperLib.PeriodicExtension.oddPeriodicExtend_length`,
  `PaperLib.PeriodicExtension.oddPeriodicExtend_int_mul`,
  `PaperLib.PeriodicExtension.oddPeriodicExtend_eq_self_of_odd_periodic`: periodicity, half-period
  agreements, odd symmetry, vanishing at `ℤ`-multiples of `L`, and uniqueness on odd periodic
  functions.
* `PaperLib.PeriodicExtension.oddPeriodicExtend_neg`,
  `PaperLib.PeriodicExtension.oddPeriodicExtend_add`,
  `PaperLib.PeriodicExtension.oddPeriodicExtend_sub`,
  `PaperLib.PeriodicExtension.oddPeriodicExtend_smul`: pointwise linearity of
  `oddPeriodicExtend L`.
* `PaperLib.PeriodicExtension.isContDiffPeriodicExtension_oddPeriodicExtend`,
  `PaperLib.PeriodicExtension.contDiff_oddPeriodicExtend`,
  `PaperLib.PeriodicExtension.contDiff_oddPeriodicExtend_one`,
  `PaperLib.PeriodicExtension.contDiff_oddPeriodicExtend_two`: `Cⁿ` regularity criterion in terms
  of vanishing even-order derivatives at `0` and `L`, together with `C¹` and `C²` specializations.
* `PaperLib.PeriodicExtension.not_contDiff_zero_oddPeriodicExtend_const`,
  `PaperLib.PeriodicExtension.contDiff_one_oddPeriodicExtend_quadratic`,
  `PaperLib.PeriodicExtension.not_contDiff_two_oddPeriodicExtend_quadratic`: sharpness and
  regularity witnesses.

## References

* Hang Zhou, Yuezhou Ma, Haixu Wu, Haowen Wang, Mingsheng Long, *Unisolver: PDE-Conditional
  Transformers Towards Universal Neural PDE Solvers*, arXiv:2405.17527 (2025) (source licensed
  under CC BY 4.0).
-/

public section

noncomputable section

open Filter Set Topology
open scoped ContDiff Pointwise

namespace PaperLib.PeriodicExtension

/-! ### 1. Definition and Algebraic Symmetry -/

section OddExtendCore

variable {E : Type*} [Neg E]

/-- Odd `2 * L`-periodic extension of `f : ℝ → E` from `[0, L]`, defined as the Hermite periodic
extension of `f` on `[0, L]` paired with its odd reflection `y ↦ -f (2 * L - y)` on
`[L, 2 * L]`. -/
def oddPeriodicExtend (L : ℝ) (f : ℝ → E) (x : ℝ) : E :=
  hermitePeriodicExtension 0 L L f (fun y ↦ -f (2 * L - y)) x

/-- Defining equation of `oddPeriodicExtend` as a `hermitePeriodicExtension`. -/
theorem oddPeriodicExtend_def (L : ℝ) (f : ℝ → E) :
    oddPeriodicExtend L f = hermitePeriodicExtension 0 L L f (fun y ↦ -f (2 * L - y)) := by
  rfl

@[simp, grind =]
theorem oddPeriodicExtend_apply (L : ℝ) (f : ℝ → E) (x : ℝ) :
    oddPeriodicExtend L f x = hermitePeriodicExtension 0 L L f (fun y ↦ -f (2 * L - y)) x := by
  rfl

/-- `oddPeriodicExtend L f` is `(2 * L)`-periodic whenever `L ≠ 0`. -/
theorem periodic_oddPeriodicExtend {L : ℝ} (hL : L ≠ 0) (f : ℝ → E) :
    Function.Periodic (oddPeriodicExtend L f) (2 * L) := by
  have hP : L - 0 + L ≠ 0 := by
    have : L - 0 + L = 2 * L := by ring
    rw [this]
    exact mul_ne_zero two_ne_zero hL
  intro x
  rw [oddPeriodicExtend_apply, hermitePeriodicExtension_apply]
  have hper := periodic_periodicExtend (a := 0) hP (glueTwo L f (fun y ↦ -f (2 * L - y))) x
  have hsum : x + (L - 0 + L) = x + 2 * L := by ring
  simpa only [hsum, oddPeriodicExtend_apply, hermitePeriodicExtension_apply] using hper

/-- On `[0, L)`, `oddPeriodicExtend L f` agrees with `f`. -/
theorem eqOn_oddPeriodicExtend_Ico {L : ℝ} (hL : 0 < L) (f : ℝ → E) :
    EqOn (oddPeriodicExtend L f) f (Ico 0 L) := by
  intro x hx
  have hP : 0 < L - 0 + L := by linarith
  have hxIco : x ∈ Ico (0 : ℝ) (0 + (L - 0 + L)) := ⟨hx.1, by linarith [hx.2]⟩
  rw [oddPeriodicExtend_apply, hermitePeriodicExtension_apply,
    eqOn_periodicExtend_Ico hP _ hxIco, glueTwo_of_lt _ _ hx.2]

/-- At `x = 0`, `oddPeriodicExtend L f 0` equals `f 0` whenever `0 < L`. -/
theorem oddPeriodicExtend_zero {L : ℝ} (hL : 0 < L) (f : ℝ → E) :
    oddPeriodicExtend L f 0 = f 0 :=
  eqOn_oddPeriodicExtend_Ico hL f ⟨le_rfl, hL⟩

/-- At `x = L`, `oddPeriodicExtend L f L` equals `-f L` whenever `0 < L`. -/
theorem oddPeriodicExtend_length {L : ℝ} (hL : 0 < L) (f : ℝ → E) :
    oddPeriodicExtend L f L = -f L := by
  have hP : 0 < L - 0 + L := by linarith
  have hL_mem : L ∈ Ico (0 : ℝ) (0 + (L - 0 + L)) := ⟨hL.le, by linarith⟩
  rw [oddPeriodicExtend_apply, hermitePeriodicExtension_apply,
    eqOn_periodicExtend_Ico hP _ hL_mem, glueTwo_of_le _ _ le_rfl]
  simp [show 2 * L - L = L by ring]

/-- On `[L, 2 * L)`, `oddPeriodicExtend L f y` equals `-f (2 * L - y)`. -/
private theorem eqOn_oddPeriodicExtend_Ico_right {L : ℝ} (hL : 0 < L) (f : ℝ → E) :
    EqOn (oddPeriodicExtend L f) (fun y ↦ -f (2 * L - y)) (Ico L (2 * L)) := by
  intro y hy
  have hP : 0 < L - 0 + L := by linarith
  have hyIco : y ∈ Ico (0 : ℝ) (0 + (L - 0 + L)) := ⟨hL.le.trans hy.1, by linarith [hy.2]⟩
  rw [oddPeriodicExtend_apply, hermitePeriodicExtension_apply,
    eqOn_periodicExtend_Ico hP _ hyIco, glueTwo_of_le _ _ hy.1]

/-- On `[-L, 0)`, `oddPeriodicExtend L f x` equals `-f (-x)`. -/
private theorem eqOn_oddPeriodicExtend_neg_Ico {L : ℝ} (hL : 0 < L) (f : ℝ → E) :
    EqOn (oddPeriodicExtend L f) (fun x ↦ -f (-x)) (Ico (-L) 0) := by
  intro x hx
  have hper := (periodic_oddPeriodicExtend hL.ne' f x).symm
  have hx' : x + 2 * L ∈ Ico L (2 * L) := ⟨by linarith [hx.1], by linarith [hx.2]⟩
  rw [hper, eqOn_oddPeriodicExtend_Ico_right hL f hx']
  simp [show 2 * L - (x + 2 * L) = -x by ring]

/-- On `(-L, 0)`, `oddPeriodicExtend L f x` equals `-f (-x)`. -/
theorem eqOn_oddPeriodicExtend_neg_Ioo {L : ℝ} (hL : 0 < L) (f : ℝ → E) :
    EqOn (oddPeriodicExtend L f) (fun x ↦ -f (-x)) (Ioo (-L) 0) :=
  (eqOn_oddPeriodicExtend_neg_Ico hL f).mono Ioo_subset_Ico_self

/-- Any `2 * L`-periodic odd function equals the odd periodic extension of itself from `[0, L]`. -/
theorem oddPeriodicExtend_eq_self_of_odd_periodic {L : ℝ} {F : ℝ → E}
    (hodd : Function.Odd F) (hper : Function.Periodic F (2 * L)) :
    oddPeriodicExtend L F = F := by
  ext x
  have hper' : Function.Periodic F (L - 0 + L) := by
    rw [show L - 0 + L = 2 * L by ring]
    exact hper
  rw [oddPeriodicExtend_apply, hermitePeriodicExtension_apply,
    ← periodicExtend_eq_self_of_periodic 0 hper' x, periodicExtend_apply, periodicExtend_apply]
  set w := periodicWrap 0 (L - 0 + L) x
  by_cases hwL : w < L
  · rw [glueTwo_of_lt _ _ hwL]
  · rw [glueTwo_of_le _ _ (not_lt.1 hwL), ← hodd (2 * L - w)]
    have hshift := hper (-(2 * L - w))
    rw [show -(2 * L - w) + 2 * L = w by ring] at hshift
    exact hshift.symm

/-- Pointwise negation compatibility of `oddPeriodicExtend L`. -/
theorem oddPeriodicExtend_neg (L : ℝ) (f : ℝ → E) (x : ℝ) :
    oddPeriodicExtend L (-f) x = -oddPeriodicExtend L f x := by
  simp only [oddPeriodicExtend_apply, hermitePeriodicExtension_apply, periodicExtend_apply,
    glueTwo_apply]
  split_ifs <;> rfl

end OddExtendCore

section OddExtendGroup

variable {E : Type*} [AddCommGroup E]

/-- On `[0, L]`, `oddPeriodicExtend L f` agrees with `f` whenever `f L = 0`. -/
theorem eqOn_oddPeriodicExtend_Icc {L : ℝ} (hL : 0 < L) {f : ℝ → E} (hfL : f L = 0) :
    EqOn (oddPeriodicExtend L f) f (Icc 0 L) := by
  intro x hx
  rcases lt_or_eq_of_le hx.2 with hlt | rfl
  · exact eqOn_oddPeriodicExtend_Ico hL f ⟨hx.1, hlt⟩
  · rw [oddPeriodicExtend_length hL f, hfL, neg_zero]

/-- On `[-L, 0]`, `oddPeriodicExtend L f x` equals `-f (-x)` whenever `f 0 = 0`. -/
theorem eqOn_oddPeriodicExtend_neg_Icc {L : ℝ} (hL : 0 < L) {f : ℝ → E} (hf0 : f 0 = 0) :
    EqOn (oddPeriodicExtend L f) (fun x ↦ -f (-x)) (Icc (-L) 0) := by
  intro x hx
  rcases lt_or_eq_of_le hx.2 with hlt | rfl
  · exact eqOn_oddPeriodicExtend_neg_Ico hL f ⟨hx.1, hlt⟩
  · dsimp only
    rw [oddPeriodicExtend_zero hL f, neg_zero, hf0, neg_zero]

/-- If `f 0 = 0` and `f L = 0`, then `oddPeriodicExtend L f` is an odd function on `ℝ`. -/
theorem odd_oddPeriodicExtend {L : ℝ} (hL : 0 < L) {f : ℝ → E}
    (hf0 : f 0 = 0) (hfL : f L = 0) : Function.Odd (oddPeriodicExtend L f) := by
  have hper := periodic_oddPeriodicExtend hL.ne' f
  have hodd_Ico : ∀ y ∈ Ico (0 : ℝ) (2 * L),
      oddPeriodicExtend L f (-y) = -oddPeriodicExtend L f y := by
    intro y hy
    rcases lt_trichotomy y L with hyL | hy_eq | hLy
    · rcases eq_or_lt_of_le hy.1 with hy0 | hy0
      · rw [← hy0, neg_zero, oddPeriodicExtend_zero hL f, hf0, neg_zero]
      · have hneg : -y ∈ Ioo (-L) 0 := ⟨by linarith, by linarith⟩
        have heq := eqOn_oddPeriodicExtend_neg_Ioo hL f hneg
        dsimp only at heq
        rw [heq, neg_neg, eqOn_oddPeriodicExtend_Ico hL f ⟨hy.1, hyL⟩]
    · rw [hy_eq]
      have hshift : -L + 2 * L = L := by ring
      rw [← hper (-L), hshift, oddPeriodicExtend_length hL f, hfL, neg_zero, neg_zero]
    · have hy_pos : 2 * L - y ∈ Ioo 0 L := ⟨by linarith [hy.2], by linarith⟩
      have hshift : -y + 2 * L = 2 * L - y := by ring
      have hr := eqOn_oddPeriodicExtend_Ico_right hL f ⟨hLy.le, hy.2⟩
      dsimp only at hr
      rw [← hper (-y), hshift, eqOn_oddPeriodicExtend_Ico hL f ⟨hy_pos.1.le, hy_pos.2⟩,
        hr, neg_neg]
  intro x
  let k : ℤ := ⌊x / (2 * L)⌋
  let y : ℝ := periodicWrap 0 (2 * L) x
  have hy_mem : y ∈ Ico (0 : ℝ) (2 * L) := by
    have hmem := periodicWrap_mem_Ico 0 (by linarith : (0 : ℝ) < 2 * L) x
    rwa [zero_add] at hmem
  have hx_eq : y + (k : ℝ) * (2 * L) = x := by
    simp only [y, k, periodicWrap_apply, sub_zero]
    ring
  have hnx_eq : -y + ((-k : ℤ) : ℝ) * (2 * L) = -x := by
    push_cast
    linarith [hx_eq]
  conv_lhs => rw [← hnx_eq, hper.int_mul (-k) (-y)]
  conv_rhs => rw [← hx_eq, hper.int_mul k y]
  exact hodd_Ico y hy_mem

/-- If `f 0 = 0` and `f L = 0`, then `oddPeriodicExtend L f` vanishes at every integer multiple
`k * L`. -/
theorem oddPeriodicExtend_int_mul {L : ℝ} (hL : 0 < L) {f : ℝ → E}
    (hf0 : f 0 = 0) (hfL : f L = 0) (k : ℤ) :
    oddPeriodicExtend L f ((k : ℝ) * L) = 0 := by
  have hper := periodic_oddPeriodicExtend hL.ne' f
  rcases Int.even_or_odd k with ⟨m, rfl⟩ | ⟨m, rfl⟩
  · have harg : ((m + m : ℤ) : ℝ) * L = 0 + (m : ℝ) * (2 * L) := by
      push_cast
      ring
    rw [harg, hper.int_mul m 0, oddPeriodicExtend_zero hL f, hf0]
  · have harg : ((2 * m + 1 : ℤ) : ℝ) * L = L + (m : ℝ) * (2 * L) := by
      push_cast
      ring
    rw [harg, hper.int_mul m L, oddPeriodicExtend_length hL f, hfL, neg_zero]

/-- Pointwise additivity of `oddPeriodicExtend L`. -/
theorem oddPeriodicExtend_add (L : ℝ) (f g : ℝ → E) (x : ℝ) :
    oddPeriodicExtend L (f + g) x = oddPeriodicExtend L f x + oddPeriodicExtend L g x := by
  simp only [oddPeriodicExtend_apply, hermitePeriodicExtension_apply, periodicExtend_apply,
    glueTwo_apply, Pi.add_apply]
  split_ifs
  · rfl
  · exact neg_add _ _

/-- Pointwise subtraction compatibility of `oddPeriodicExtend L`. -/
theorem oddPeriodicExtend_sub (L : ℝ) (f g : ℝ → E) (x : ℝ) :
    oddPeriodicExtend L (f - g) x = oddPeriodicExtend L f x - oddPeriodicExtend L g x := by
  simp only [oddPeriodicExtend_apply, hermitePeriodicExtension_apply, periodicExtend_apply,
    glueTwo_apply, Pi.sub_apply]
  split_ifs
  · rfl
  · abel

/-- Pointwise scalar-multiplication compatibility of `oddPeriodicExtend L`. -/
theorem oddPeriodicExtend_smul {R : Type*} [Monoid R] [DistribMulAction R E]
    (L : ℝ) (c : R) (f : ℝ → E) (x : ℝ) :
    oddPeriodicExtend L (c • f) x = c • oddPeriodicExtend L f x := by
  simp only [oddPeriodicExtend_apply, hermitePeriodicExtension_apply, periodicExtend_apply,
    glueTwo_apply, Pi.smul_apply]
  split_ifs
  · rfl
  · exact (smul_neg c _).symm

end OddExtendGroup

/-! ### 2. `Cⁿ` Regularity Criterion -/

section OddExtendRegularity

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

private lemma vadd_neg_Icc_right (L : ℝ) :
    (2 * L) +ᵥ -(Icc L (2 * L)) = Icc 0 L := by
  ext z
  simp only [mem_vadd_set, Set.mem_neg, mem_Icc, vadd_eq_add]
  constructor
  · rintro ⟨t, ⟨ht1, ht2⟩, rfl⟩
    exact ⟨by linarith, by linarith⟩
  · rintro ⟨hz1, hz2⟩
    exact ⟨z - 2 * L, ⟨by linarith, by linarith⟩, by ring⟩

private lemma iteratedDerivWithin_odd_reflect {L : ℝ} (f : ℝ → E) (k : ℕ) (y : ℝ) :
    iteratedDerivWithin k (fun t ↦ -f (2 * L - t)) (Icc L (2 * L)) y =
      -((-1 : ℝ) ^ k • iteratedDerivWithin k f (Icc 0 L) (2 * L - y)) := by
  rw [iteratedDerivWithin_fun_neg]
  have hcomp := congrFun (iteratedDerivWithin_comp_const_sub (𝕜 := ℝ) (f := f)
    (s := Icc L (2 * L)) (n := k) (2 * L)) y
  rw [vadd_neg_Icc_right] at hcomp
  rw [hcomp]

/-- If `f` is `Cⁿ` on `[0, L]` (`L > 0`) and its within-interval derivatives of every even order
`k ≤ n` vanish at both `0` and `L`, then `oddPeriodicExtend L f` is a `Cⁿ`-periodic extension of
`f` on `[0, L]` with extension length `L` (and period `2 * L`). -/
theorem isContDiffPeriodicExtension_oddPeriodicExtend {L : ℝ} (hL : 0 < L) {n : ℕ}
    {f : ℝ → E} (hf : ContDiffOn ℝ n f (Icc 0 L))
    (heven : ∀ k ≤ n, Even k →
      iteratedDerivWithin k f (Icc 0 L) 0 = 0 ∧
        iteratedDerivWithin k f (Icc 0 L) L = 0) :
    IsContDiffPeriodicExtension n 0 L L f (oddPeriodicExtend L f) := by
  let fH : ℝ → E := fun y ↦ -f (2 * L - y)
  have hfH : ContDiffOn ℝ n fH (Icc L (L + L)) := by
    have hmaps : MapsTo (fun y : ℝ ↦ 2 * L - y) (Icc L (L + L)) (Icc 0 L) := by
      intro y hy
      exact ⟨by linarith [hy.2], by linarith [hy.1]⟩
    exact (hf.comp (contDiff_const.sub contDiff_id).contDiffOn hmaps).neg
  have hmatch : ∀ k ≤ n,
      iteratedDerivWithin k fH (Icc L (L + L)) L = iteratedDerivWithin k f (Icc 0 L) L ∧
      iteratedDerivWithin k fH (Icc L (L + L)) (L + L) =
        iteratedDerivWithin k f (Icc 0 L) 0 := by
    have h2L : L + L = 2 * L := by ring
    intro k hk
    rw [h2L]
    rcases Nat.even_or_odd k with hk_even | hk_odd
    · have h0L := heven k hk hk_even
      constructor
      · rw [iteratedDerivWithin_odd_reflect, show 2 * L - L = L by ring, h0L.2, smul_zero,
          neg_zero]
      · rw [iteratedDerivWithin_odd_reflect, sub_self, h0L.1, smul_zero, neg_zero]
    · have hpow : (-1 : ℝ) ^ k = -1 := hk_odd.neg_one_pow
      constructor
      · rw [iteratedDerivWithin_odd_reflect, show 2 * L - L = L by ring, hpow, neg_one_smul,
          neg_neg]
      · rw [iteratedDerivWithin_odd_reflect, sub_self, hpow, neg_one_smul, neg_neg]
  rw [oddPeriodicExtend_def]
  exact isContDiffPeriodicExtension_hermitePeriodicExtension hL hL hf hfH hmatch

/-- **Smoothness of odd periodic extensions.** If `f ∈ Cⁿ[0, L]` (`L > 0`) and every even-order
derivative `f⁽ᵏ⁾` (`k ≤ n`) vanishes at `0` and `L`, then `oddPeriodicExtend L f` is globally
`Cⁿ` on `ℝ`. -/
theorem contDiff_oddPeriodicExtend {L : ℝ} (hL : 0 < L) {n : ℕ} {f : ℝ → E}
    (hf : ContDiffOn ℝ n f (Icc 0 L))
    (heven : ∀ k ≤ n, Even k →
      iteratedDerivWithin k f (Icc 0 L) 0 = 0 ∧
        iteratedDerivWithin k f (Icc 0 L) L = 0) :
    ContDiff ℝ n (oddPeriodicExtend L f) :=
  (isContDiffPeriodicExtension_oddPeriodicExtend hL hf heven).1

/-- Continuous (`C⁰`) specialization of `contDiff_oddPeriodicExtend`: if `f` is continuous on
`[0, L]` with `f 0 = 0` and `f L = 0`, then `oddPeriodicExtend L f` is continuous on `ℝ`. -/
theorem continuous_oddPeriodicExtend {L : ℝ} (hL : 0 < L) {f : ℝ → E}
    (hf : ContinuousOn f (Icc 0 L)) (hf0 : f 0 = 0) (hfL : f L = 0) :
    Continuous (oddPeriodicExtend L f) := by
  have hcd0 : ContDiff ℝ (0 : ℕ) (oddPeriodicExtend L f) := by
    refine contDiff_oddPeriodicExtend hL (contDiffOn_zero.2 hf) ?_
    intro k hk _
    obtain rfl : k = 0 := Nat.eq_zero_of_le_zero hk
    simpa [iteratedDerivWithin_zero] using And.intro hf0 hfL
  exact hcd0.continuous

/-- `C¹` specialization of `contDiff_oddPeriodicExtend`: if `f ∈ C¹[0, L]` with `f 0 = 0` and
`f L = 0`, then `oddPeriodicExtend L f` is globally `C¹` on `ℝ`. -/
theorem contDiff_oddPeriodicExtend_one {L : ℝ} (hL : 0 < L) {f : ℝ → E}
    (hf : ContDiffOn ℝ 1 f (Icc 0 L)) (hf0 : f 0 = 0) (hfL : f L = 0) :
    ContDiff ℝ 1 (oddPeriodicExtend L f) := by
  refine contDiff_oddPeriodicExtend (n := 1) hL hf ?_
  intro k hk hk_even
  have hk0 : k = 0 := by
    rcases hk_even with ⟨m, hm⟩
    omega
  subst hk0
  simpa [iteratedDerivWithin_zero] using And.intro hf0 hfL

/-- `C²` specialization of `contDiff_oddPeriodicExtend`: if `f ∈ C²[0, L]` with `f 0 = 0`,
`f L = 0`, and vanishing second derivatives within `[0, L]` at `0` and `L`, then
`oddPeriodicExtend L f` is globally `C²` on `ℝ`. -/
theorem contDiff_oddPeriodicExtend_two {L : ℝ} (hL : 0 < L) {f : ℝ → E}
    (hf : ContDiffOn ℝ 2 f (Icc 0 L)) (hf0 : f 0 = 0) (hfL : f L = 0)
    (hf0'' : iteratedDerivWithin 2 f (Icc 0 L) 0 = 0)
    (hfL'' : iteratedDerivWithin 2 f (Icc 0 L) L = 0) :
    ContDiff ℝ 2 (oddPeriodicExtend L f) := by
  refine contDiff_oddPeriodicExtend (n := 2) hL hf ?_
  intro k hk hk_even
  rcases hk_even with ⟨m, hm⟩
  have hk02 : k = 0 ∨ k = 2 := by omega
  rcases hk02 with rfl | rfl
  · simpa [iteratedDerivWithin_zero] using And.intro hf0 hfL
  · exact ⟨hf0'', hfL''⟩

end OddExtendRegularity

/-! ### 3. Non-Vacuity and Sharpness Witnesses -/

section Witnesses

private lemma tendsto_inv_add_two :
    Tendsto (fun m : ℕ ↦ ((m : ℝ) + 2)⁻¹) atTop (𝓝 (0 : ℝ)) :=
  tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)

private lemma inv_add_two_mem_Ioo (m : ℕ) : ((m : ℝ) + 2)⁻¹ ∈ Ioo (0 : ℝ) 1 := by
  have hm_pos : (0 : ℝ) < (m : ℝ) + 2 := by positivity
  have hm_gt : (1 : ℝ) < (m : ℝ) + 2 := by linarith [Nat.cast_nonneg (α := ℝ) m]
  exact ⟨inv_pos.2 hm_pos, inv_lt_one_of_one_lt₀ hm_gt⟩

/-- Positive witness: `x ↦ Real.sin (Real.pi * x / L)` is odd and `(2 * L)`-periodic, so it
coincides with its own odd periodic extension for every `L > 0`. -/
private theorem oddPeriodicExtend_sin_witness {L : ℝ} (hL : 0 < L) :
    oddPeriodicExtend L (fun x ↦ Real.sin (Real.pi * x / L)) =
      fun x ↦ Real.sin (Real.pi * x / L) := by
  refine oddPeriodicExtend_eq_self_of_odd_periodic ?_ ?_
  · intro x
    simp [mul_neg, neg_div, Real.sin_neg]
  · intro x
    have harg : Real.pi * (x + 2 * L) / L = Real.pi * x / L + 2 * Real.pi := by
      field_simp [hL.ne']
    dsimp only
    rw [harg, Real.sin_add_two_pi]

/-- Positive `C²` witness: applying `contDiff_oddPeriodicExtend_two` directly shows that
`oddPeriodicExtend L (fun x ↦ Real.sin (Real.pi * x / L))` is globally `C²` on `ℝ`. -/
private theorem contDiff_oddPeriodicExtend_sin_witness {L : ℝ} (hL : 0 < L) :
    ContDiff ℝ 2 (oddPeriodicExtend L (fun x ↦ Real.sin (Real.pi * x / L))) := by
  let g : ℝ → ℝ := fun x ↦ Real.sin (Real.pi * x / L)
  have hg_cd : ContDiff ℝ (2 : ℕ) g :=
    Real.contDiff_sin.comp ((contDiff_const.mul contDiff_id).div_const L)
  have hlin : ∀ x : ℝ, HasDerivAt (fun t ↦ Real.pi * t / L) (Real.pi / L) x := fun x ↦ by
    convert ((hasDerivAt_id' x).const_mul Real.pi).div_const L using 1
    ring
  have hderiv : deriv g = fun x ↦ (Real.pi / L) * Real.cos (Real.pi * x / L) := by
    ext x
    have hd := (hlin x).sin
    rw [mul_comm] at hd
    exact hd.deriv
  have hd2 : ∀ x : ℝ,
      iteratedDeriv 2 g x = -((Real.pi / L) ^ 2 * Real.sin (Real.pi * x / L)) := by
    intro x
    rw [iteratedDeriv_succ, iteratedDeriv_one, hderiv]
    have hdcos := ((hlin x).cos).const_mul (Real.pi / L)
    convert hdcos.deriv using 1
    ring
  refine contDiff_oddPeriodicExtend_two hL hg_cd.contDiffOn (by simp)
    (by simp [mul_div_cancel_right₀ _ hL.ne']) ?_ ?_
  · rw [iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Icc hL)
      hg_cd.contDiffAt (left_mem_Icc.2 hL.le), hd2 0]
    simp
  · rw [iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Icc hL)
      hg_cd.contDiffAt (right_mem_Icc.2 hL.le), hd2 L]
    simp [mul_div_cancel_right₀ _ hL.ne']

/-- Sharpness witness 1: extending the constant function `1` on `[0, 1]` fails continuity (`C⁰`)
on `ℝ` because `f 0 = 1 ≠ 0` and `f 1 = 1 ≠ 0` violate the zeroth-order boundary condition. -/
theorem not_contDiff_zero_oddPeriodicExtend_const :
    ¬ ContDiff ℝ (0 : ℕ) (oddPeriodicExtend 1 (fun _ : ℝ ↦ (1 : ℝ))) := by
  intro hcd
  let F := oddPeriodicExtend 1 (fun _ : ℝ ↦ (1 : ℝ))
  have htend : Tendsto (fun m : ℕ ↦ (1 : ℝ) - ((m : ℝ) + 2)⁻¹) atTop (𝓝 (1 : ℝ)) := by
    simpa using tendsto_const_nhds.sub tendsto_inv_add_two
  have hlim : Tendsto (fun m : ℕ ↦ F ((1 : ℝ) - ((m : ℝ) + 2)⁻¹)) atTop (𝓝 (F 1)) :=
    (hcd.continuous.tendsto 1).comp htend
  have hF1 : F 1 = -1 := oddPeriodicExtend_length zero_lt_one (fun _ : ℝ ↦ (1 : ℝ))
  have hlim_one : Tendsto (fun _ : ℕ ↦ (1 : ℝ)) atTop (𝓝 (-1 : ℝ)) := by
    rw [hF1] at hlim
    refine hlim.congr fun m ↦ ?_
    have hm := inv_add_two_mem_Ioo m
    have hmem : (1 : ℝ) - ((m : ℝ) + 2)⁻¹ ∈ Ico (0 : ℝ) 1 :=
      ⟨by linarith [hm.2], by linarith [hm.1]⟩
    exact eqOn_oddPeriodicExtend_Ico zero_lt_one (fun _ : ℝ ↦ (1 : ℝ)) hmem
  have h1 : (1 : ℝ) = -1 := tendsto_nhds_unique tendsto_const_nhds hlim_one
  norm_num at h1

/-- Positive `C¹` companion to sharpness witness 2: `x ↦ x * (1 - x)` vanishes at `0` and `1`, so
its odd periodic extension on `[0, 1]` is globally `C¹`. -/
theorem contDiff_one_oddPeriodicExtend_quadratic :
    ContDiff ℝ 1 (oddPeriodicExtend 1 (fun x : ℝ ↦ x * (1 - x))) := by
  have hcd : ContDiff ℝ 1 (fun x : ℝ ↦ x * (1 - x)) :=
    contDiff_id.mul (contDiff_const.sub contDiff_id)
  exact contDiff_oddPeriodicExtend_one zero_lt_one hcd.contDiffOn (by norm_num) (by norm_num)

/-- Sharpness witness 2: although `f x = x * (1 - x)` satisfies `f 0 = f 1 = 0` (making its odd
periodic extension `C¹`), its second derivative `f'' 0 = -2 ≠ 0` prevents global `C²`
regularity. -/
theorem not_contDiff_two_oddPeriodicExtend_quadratic :
    ¬ ContDiff ℝ (2 : ℕ) (oddPeriodicExtend 1 (fun x : ℝ ↦ x * (1 - x))) := by
  intro hcd
  let q : ℝ → ℝ := fun x ↦ x * (1 - x)
  let F := oddPeriodicExtend 1 q
  have hcont2 : Continuous (iteratedDeriv 2 F) := hcd.continuous_iteratedDeriv'
  have hderiv_q : deriv q = fun x ↦ 1 - 2 * x := by
    ext x
    have h1 := (hasDerivAt_id' x).mul ((hasDerivAt_id' x).const_sub 1)
    have hd : HasDerivAt q (1 - 2 * x) x := by
      convert h1 using 1
      ring
    exact hd.deriv
  have hderiv2_q : ∀ x : ℝ, iteratedDeriv 2 q x = -2 := fun x ↦ by
    rw [iteratedDeriv_succ, iteratedDeriv_one, hderiv_q]
    have hd : HasDerivAt (fun t : ℝ ↦ 1 - 2 * t) (-2) x := by
      simpa using ((hasDerivAt_id' x).const_mul (2 : ℝ)).const_sub 1
    exact hd.deriv
  let qNeg : ℝ → ℝ := fun x ↦ -q (-x)
  have hqNeg_eq : qNeg = fun x ↦ x * (1 + x) := by
    ext x
    dsimp [qNeg, q]
    ring
  have hderiv_qNeg : deriv qNeg = fun x ↦ 1 + 2 * x := by
    ext x
    rw [hqNeg_eq]
    have h1 := (hasDerivAt_id' x).mul ((hasDerivAt_id' x).const_add 1)
    have hd : HasDerivAt (fun t : ℝ ↦ t * (1 + t)) (1 + 2 * x) x := by
      convert h1 using 1
      ring
    exact hd.deriv
  have hderiv2_qNeg : ∀ x : ℝ, iteratedDeriv 2 qNeg x = 2 := fun x ↦ by
    rw [iteratedDeriv_succ, iteratedDeriv_one, hderiv_qNeg]
    have hd : HasDerivAt (fun t : ℝ ↦ 1 + 2 * t) 2 x := by
      simpa using ((hasDerivAt_id' x).const_mul (2 : ℝ)).const_add 1
    exact hd.deriv
  have hpos_val : ∀ x ∈ Ioo (0 : ℝ) 1, iteratedDeriv 2 F x = -2 := by
    intro x hx
    have hEq : EqOn F q (Ioo (0 : ℝ) 1) :=
      (eqOn_oddPeriodicExtend_Ico zero_lt_one q).mono Ioo_subset_Ico_self
    rw [hEq.iteratedDeriv_of_isOpen isOpen_Ioo 2 hx, hderiv2_q x]
  have hneg_val : ∀ x ∈ Ioo (-1 : ℝ) 0, iteratedDeriv 2 F x = 2 := by
    intro x hx
    have hEq : EqOn F qNeg (Ioo (-1 : ℝ) 0) := eqOn_oddPeriodicExtend_neg_Ioo zero_lt_one q
    rw [hEq.iteratedDeriv_of_isOpen isOpen_Ioo 2 hx, hderiv2_qNeg x]
  have htend_pos : Tendsto (fun m : ℕ ↦ iteratedDeriv 2 F (((m : ℝ) + 2)⁻¹))
      atTop (𝓝 (iteratedDeriv 2 F 0)) :=
    (hcont2.tendsto 0).comp tendsto_inv_add_two
  have htend_neg : Tendsto (fun m : ℕ ↦ iteratedDeriv 2 F (-((m : ℝ) + 2)⁻¹))
      atTop (𝓝 (iteratedDeriv 2 F 0)) := by
    have h0 : Tendsto (fun m : ℕ ↦ -((m : ℝ) + 2)⁻¹) atTop (𝓝 (0 : ℝ)) := by
      simpa using tendsto_inv_add_two.neg
    exact (hcont2.tendsto 0).comp h0
  have hF0_neg2 : (-2 : ℝ) = iteratedDeriv 2 F 0 := by
    have hcongr : Tendsto (fun _ : ℕ ↦ (-2 : ℝ)) atTop (𝓝 (iteratedDeriv 2 F 0)) :=
      htend_pos.congr fun m ↦ hpos_val _ (inv_add_two_mem_Ioo m)
    exact tendsto_nhds_unique tendsto_const_nhds hcongr
  have hF0_2 : (2 : ℝ) = iteratedDeriv 2 F 0 := by
    have hcongr : Tendsto (fun _ : ℕ ↦ (2 : ℝ)) atTop (𝓝 (iteratedDeriv 2 F 0)) :=
      htend_neg.congr fun m ↦ by
        have hm := inv_add_two_mem_Ioo m
        exact hneg_val _ ⟨by linarith [hm.2], by linarith [hm.1]⟩
    exact tendsto_nhds_unique tendsto_const_nhds hcongr
  linarith

end Witnesses

end PaperLib.PeriodicExtension
