/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Analysis.Calculus.Taylor
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import TauCeti.Analysis.Calculus.ContDiff.ClosedInterval
import TauCeti.Analysis.Calculus.PeriodicDeriv

/-!
# Piecewise `Cⁿ` Gluing and Hermite Periodic Extensions

This module develops closed-interval iterated derivative compatibility, two-piece and three-piece
`Cⁿ` gluing across adjacent closed intervals, general periodic wrapping and periodic extensions,
the Hermite boundary-value characterization of `Cⁿ`-periodic extensions, and exact iterated
derivatives of Taylor polynomials.

## Main declarations

* **Closed-interval iterated derivatives**:
  `PaperLib.PeriodicExtension.iteratedDerivWithin_Icc_eq_iteratedDeriv`,
  `PaperLib.PeriodicExtension.iteratedDerivWithin_Icc_of_subset`,
  `PaperLib.PeriodicExtension.iteratedDerivWithin_Icc_comp_add_const`.
* **Two-piece and three-piece `Cⁿ` gluing**:
  `PaperLib.PeriodicExtension.glueTwo`,
  `PaperLib.PeriodicExtension.contDiffOn_glueTwo`,
  `PaperLib.PeriodicExtension.iteratedDerivWithin_glueTwo_eqOn_left`,
  `PaperLib.PeriodicExtension.iteratedDerivWithin_glueTwo_eqOn_right`,
  `PaperLib.PeriodicExtension.glueThree`,
  `PaperLib.PeriodicExtension.contDiffOn_glueThree_of_lt`,
  `PaperLib.PeriodicExtension.contDiffOn_glueThree_of_eq`,
  `PaperLib.PeriodicExtension.contDiffOn_glueThree`,
  `PaperLib.PeriodicExtension.iteratedDerivWithin_glueThree_left`,
  `PaperLib.PeriodicExtension.iteratedDerivWithin_glueThree_mid`,
  `PaperLib.PeriodicExtension.iteratedDerivWithin_glueThree_right`.
* **Periodic wrapping and `Cⁿ`-periodic extensions**:
  `PaperLib.PeriodicExtension.periodicWrap`,
  `PaperLib.PeriodicExtension.periodicExtend`,
  `PaperLib.PeriodicExtension.contDiff_periodicExtend_of_contDiffOn_Icc`,
  `PaperLib.PeriodicExtension.contDiff_periodic_iff_contDiffOn_Icc`,
  `PaperLib.PeriodicExtension.IsContDiffPeriodicExtension`,
  `PaperLib.PeriodicExtension.hermitePeriodicExtension`,
  `PaperLib.PeriodicExtension.IsContDiffPeriodicExtension.hermite_conditions`,
  `PaperLib.PeriodicExtension.isContDiffPeriodicExtension_hermitePeriodicExtension`,
  `PaperLib.PeriodicExtension.isContDiffPeriodicExtension_iff_hermite_conditions`,
  `PaperLib.PeriodicExtension.exists_isContDiffPeriodicExtension_iff`.
* **Taylor polynomial derivatives**:
  `PaperLib.PeriodicExtension.contDiff_taylorWithinEval`,
  `PaperLib.PeriodicExtension.iteratedDeriv_taylorWithinEval`,
  `PaperLib.PeriodicExtension.iteratedDeriv_taylorWithinEval_self`.
* **Examples and counterexamples**:
  `PaperLib.PeriodicExtension.isContDiffPeriodicExtension_cos`,
  `PaperLib.PeriodicExtension.not_contDiff_zero_periodicExtend_id`,
  `PaperLib.PeriodicExtension.not_isContDiffPeriodicExtension_hermite_id_zero`.

## References

* Xiaorong Zou, *Trigonometric Interpolation Based Approach for Second Order Fredholm
  Integro-Differential Equations*, arXiv:2508.09413 (2025) (source licensed under CC BY 4.0).
-/

public section

open Set Filter Topology
open scoped ContDiff Nat Pointwise

namespace PaperLib.PeriodicExtension

/-! ### 1. Closed-Interval Iterated Derivative Helpers -/

section ClosedIntervalHelpers

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- On a nondegenerate closed interval `[a, b]`, the `k`-th iterated derivative within `[a, b]`
of a globally `Cⁿ` function agrees with its ambient `k`-th iterated derivative for `k ≤ n`. -/
theorem iteratedDerivWithin_Icc_eq_iteratedDeriv {f : ℝ → E} {a b : ℝ} (hab : a < b)
    {n k : ℕ} (hf : ContDiff ℝ n f) (hk : k ≤ n) :
    EqOn (iteratedDerivWithin k f (Icc a b)) (iteratedDeriv k f) (Icc a b) := by
  intro x hx
  exact iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Icc hab)
    ((hf.of_le (mod_cast hk)).contDiffAt) hx

/-- On a nondegenerate closed subinterval `[a, b] ⊆ [c, d]`, the `k`-th iterated derivative within
`[a, b]` of a `Cⁿ` function on `[c, d]` agrees with its `k`-th iterated derivative within `[c, d]`
for all `k ≤ n`. -/
theorem iteratedDerivWithin_Icc_of_subset {f : ℝ → E} {a b c d : ℝ} (hab : a < b)
    (hsub : Icc a b ⊆ Icc c d) {n k : ℕ} (hf : ContDiffOn ℝ n f (Icc c d)) (hk : k ≤ n) :
    EqOn (iteratedDerivWithin k f (Icc a b)) (iteratedDerivWithin k f (Icc c d)) (Icc a b) := by
  have hcd : c < d := by
    have ha : a ∈ Icc c d := hsub (left_mem_Icc.2 hab.le)
    have hb : b ∈ Icc c d := hsub (right_mem_Icc.2 hab.le)
    linarith [ha.1, hb.2]
  have hjet := TauCeti.eqOn_iteratedDerivWithin_Icc_of_continuous_jet hab (n := n)
    (J := fun j ↦ iteratedDerivWithin j f (Icc c d))
    (by simp only [iteratedDerivWithin_zero]; exact eqOn_refl _ _)
    (fun j hj ↦ (hf.continuousOn_iteratedDerivWithin (mod_cast hj) (uniqueDiffOn_Icc hcd)).mono
      hsub)
    (fun j hj x hx ↦ hf.hasDerivAt_iteratedDerivWithin (mod_cast hj)
      (mem_of_superset (Icc_mem_nhds hx.1 hx.2) hsub))
    hk
  exact hjet

/-- Translating the argument of `f` by a constant `c` shifts the closed-interval iterated
derivative accordingly on `[a, b]`. -/
theorem iteratedDerivWithin_Icc_comp_add_const {f : ℝ → E} {a b c : ℝ} (k : ℕ) (x : ℝ) :
    iteratedDerivWithin k (fun t ↦ f (t + c)) (Icc a b) x =
      iteratedDerivWithin k f (Icc (a + c) (b + c)) (x + c) := by
  rw [iteratedDerivWithin_comp_add_const]
  have hv : c +ᵥ Icc a b = Icc (a + c) (b + c) := by
    ext y
    simp only [mem_vadd_set, mem_Icc, vadd_eq_add]
    constructor
    · rintro ⟨t, ⟨ht1, ht2⟩, rfl⟩
      constructor <;> linarith
    · rintro ⟨hy1, hy2⟩
      exact ⟨y - c, ⟨by linarith, by linarith⟩, by ring⟩
  rw [hv]

end ClosedIntervalHelpers

/-! ### 2. Two-Piece and Three-Piece `Cⁿ` Gluing -/

section PiecewiseGluing

variable {E : Type*}

/-- Two-piece gluing of `f` on `(-∞, b)` and `g` on `[b, ∞)`. -/
noncomputable def glueTwo (b : ℝ) (f g : ℝ → E) (x : ℝ) : E :=
  if x < b then f x else g x

lemma glueTwo_def (b : ℝ) (f g : ℝ → E) (x : ℝ) :
    glueTwo b f g x = if x < b then f x else g x := by rfl

@[grind =]
lemma glueTwo_apply (b : ℝ) (f g : ℝ → E) (x : ℝ) :
    glueTwo b f g x = if x < b then f x else g x := by rfl

lemma glueTwo_of_lt {b x : ℝ} (f g : ℝ → E) (hx : x < b) :
    glueTwo b f g x = f x := by
  simp [glueTwo_apply, hx]

lemma glueTwo_of_le {b x : ℝ} (f g : ℝ → E) (hx : b ≤ x) :
    glueTwo b f g x = g x := by
  simp [glueTwo_apply, not_lt.2 hx]

lemma eqOn_glueTwo_left {a b : ℝ} {f g : ℝ → E} (hfb : f b = g b) :
    EqOn (glueTwo b f g) f (Icc a b) := by
  intro x hx
  rcases lt_or_eq_of_le hx.2 with hlt | rfl
  · exact glueTwo_of_lt f g hlt
  · rw [glueTwo_of_le f g le_rfl, hfb]

lemma eqOn_glueTwo_right {b c : ℝ} (f g : ℝ → E) :
    EqOn (glueTwo b f g) g (Icc b c) :=
  fun _ hx ↦ glueTwo_of_le f g hx.1

/-- Three-piece gluing of `f` on `(-∞, b)`, `g` on `[b, c]`, and `h` on `(c, ∞)`. -/
noncomputable def glueThree (b c : ℝ) (f g h : ℝ → E) (x : ℝ) : E :=
  if x < b then f x else if x ≤ c then g x else h x

lemma glueThree_def (b c : ℝ) (f g h : ℝ → E) (x : ℝ) :
    glueThree b c f g h x = if x < b then f x else if x ≤ c then g x else h x := by rfl

@[grind =]
lemma glueThree_apply (b c : ℝ) (f g h : ℝ → E) (x : ℝ) :
    glueThree b c f g h x = if x < b then f x else if x ≤ c then g x else h x := by rfl

lemma glueThree_of_lt {b c x : ℝ} (f g h : ℝ → E) (hx : x < b) :
    glueThree b c f g h x = f x := by
  simp [glueThree_apply, hx]

lemma glueThree_of_mem_Icc {b c x : ℝ} (f g h : ℝ → E) (hx : x ∈ Icc b c) :
    glueThree b c f g h x = g x := by
  simp [glueThree_apply, not_lt.2 hx.1, hx.2]

lemma glueThree_of_gt {b c x : ℝ} (f g h : ℝ → E) (hbc : b ≤ c) (hx : c < x) :
    glueThree b c f g h x = h x := by
  simp [glueThree_apply, not_lt.2 (hbc.trans hx.le), not_le.2 hx]

end PiecewiseGluing

section PiecewiseGluingRegularity

/-- Pasting lemma for two continuous functions glued at `b` across `[a, b]` and `[b, c]`. -/
private lemma continuousOn_glueTwo {E : Type*} [TopologicalSpace E] {a b c : ℝ}
    (hab : a ≤ b) (hbc : b ≤ c) {f g : ℝ → E}
    (hf : ContinuousOn f (Icc a b)) (hg : ContinuousOn g (Icc b c))
    (hmatch : f b = g b) : ContinuousOn (glueTwo b f g) (Icc a c) := by
  have hunion : Icc a c = Icc a b ∪ Icc b c := (Icc_union_Icc_eq_Icc hab hbc).symm
  rw [hunion]
  refine ContinuousOn.union_of_isClosed ?_ ?_ isClosed_Icc isClosed_Icc
  · exact hf.congr (eqOn_glueTwo_left hmatch)
  · exact hg.congr (eqOn_glueTwo_right f g)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Helper: interior derivative of a two-piece glued jet at every point of `(a, c)`. -/
private lemma hasDerivAt_glueTwo_of_contDiffOn {a b c : ℝ} (hab : a < b) (hbc : b < c)
    {n j : ℕ} (hj : j < n) {f g : ℝ → E}
    (hf : ContDiffOn ℝ n f (Icc a b)) (hg : ContDiffOn ℝ n g (Icc b c))
    (hmatch0 : iteratedDerivWithin j f (Icc a b) b = iteratedDerivWithin j g (Icc b c) b)
    (hmatch1 : iteratedDerivWithin (j + 1) f (Icc a b) b =
      iteratedDerivWithin (j + 1) g (Icc b c) b)
    {x : ℝ} (hx : x ∈ Ioo a c) :
    HasDerivAt
      (glueTwo b (iteratedDerivWithin j f (Icc a b)) (iteratedDerivWithin j g (Icc b c)))
      (glueTwo b (iteratedDerivWithin (j + 1) f (Icc a b))
        (iteratedDerivWithin (j + 1) g (Icc b c)) x) x := by
  rcases lt_trichotomy x b with hxb | hxb | hbx
  · have hmem : Ioo a b ∈ 𝓝 x := Ioo_mem_nhds hx.1 hxb
    have hd : HasDerivAt (iteratedDerivWithin j f (Icc a b))
        (iteratedDerivWithin (j + 1) f (Icc a b) x) x :=
      hf.hasDerivAt_iteratedDerivWithin (mod_cast hj) (Icc_mem_nhds hx.1 hxb)
    rw [glueTwo_of_lt _ _ hxb]
    refine hd.congr_of_eventuallyEq ?_
    filter_upwards [hmem] with y hy
    exact glueTwo_of_lt _ _ hy.2
  · subst x
    have hdL : HasDerivWithinAt (iteratedDerivWithin j f (Icc a b))
        (iteratedDerivWithin (j + 1) f (Icc a b) b) (Icc a b) b :=
      TauCeti.hasDerivWithinAt_Icc_of_continuousOn
        (hf.continuousOn_iteratedDerivWithin (mod_cast hj.le) (uniqueDiffOn_Icc hab))
        (hf.continuousOn_iteratedDerivWithin (mod_cast hj) (uniqueDiffOn_Icc hab))
        (fun y hy ↦ hf.hasDerivAt_iteratedDerivWithin (mod_cast hj) (Icc_mem_nhds hy.1 hy.2))
        (right_mem_Icc.2 hab.le)
    have hdR : HasDerivWithinAt (iteratedDerivWithin j g (Icc b c))
        (iteratedDerivWithin (j + 1) g (Icc b c) b) (Icc b c) b :=
      TauCeti.hasDerivWithinAt_Icc_of_continuousOn
        (hg.continuousOn_iteratedDerivWithin (mod_cast hj.le) (uniqueDiffOn_Icc hbc))
        (hg.continuousOn_iteratedDerivWithin (mod_cast hj) (uniqueDiffOn_Icc hbc))
        (fun y hy ↦ hg.hasDerivAt_iteratedDerivWithin (mod_cast hj) (Icc_mem_nhds hy.1 hy.2))
        (left_mem_Icc.2 hbc.le)
    have hdL' : HasDerivWithinAt
        (glueTwo b (iteratedDerivWithin j f (Icc a b)) (iteratedDerivWithin j g (Icc b c)))
        (iteratedDerivWithin (j + 1) g (Icc b c) b) (Icc a b) b := by
      rw [← hmatch1]
      exact hdL.congr (eqOn_glueTwo_left hmatch0) (by rw [glueTwo_of_le _ _ le_rfl, hmatch0])
    have hdR' : HasDerivWithinAt
        (glueTwo b (iteratedDerivWithin j f (Icc a b)) (iteratedDerivWithin j g (Icc b c)))
        (iteratedDerivWithin (j + 1) g (Icc b c) b) (Icc b c) b :=
      hdR.congr (eqOn_glueTwo_right _ _) (glueTwo_of_le _ _ le_rfl)
    have hdU : HasDerivWithinAt
        (glueTwo b (iteratedDerivWithin j f (Icc a b)) (iteratedDerivWithin j g (Icc b c)))
        (iteratedDerivWithin (j + 1) g (Icc b c) b) (Icc a b ∪ Icc b c) b :=
      hdL'.union hdR'
    rw [Icc_union_Icc_eq_Icc hab.le hbc.le] at hdU
    rw [glueTwo_of_le _ _ le_rfl]
    exact hdU.hasDerivAt (Icc_mem_nhds hab hbc)
  · have hmem : Ioo b c ∈ 𝓝 x := Ioo_mem_nhds hbx hx.2
    have hd : HasDerivAt (iteratedDerivWithin j g (Icc b c))
        (iteratedDerivWithin (j + 1) g (Icc b c) x) x :=
      hg.hasDerivAt_iteratedDerivWithin (mod_cast hj) (Icc_mem_nhds hbx hx.2)
    rw [glueTwo_of_le _ _ hbx.le]
    refine hd.congr_of_eventuallyEq ?_
    filter_upwards [hmem] with y hy
    exact glueTwo_of_le _ _ hy.1.le

/-- **Two-piece `Cⁿ` gluing.** If `f` is `Cⁿ` on `[a, b]` and `g` is `Cⁿ` on `[b, c]` with
matching one-sided derivatives through order `n` at `b`, then `glueTwo b f g` is `Cⁿ` on
`[a, c]`. -/
theorem contDiffOn_glueTwo {a b c : ℝ} (hab : a < b) (hbc : b < c) {n : ℕ} {f g : ℝ → E}
    (hf : ContDiffOn ℝ n f (Icc a b)) (hg : ContDiffOn ℝ n g (Icc b c))
    (hmatch : ∀ k ≤ n,
      iteratedDerivWithin k f (Icc a b) b = iteratedDerivWithin k g (Icc b c) b) :
    ContDiffOn ℝ n (glueTwo b f g) (Icc a c) := by
  let J : ℕ → ℝ → E := fun j ↦
    glueTwo b (iteratedDerivWithin j f (Icc a b)) (iteratedDerivWithin j g (Icc b c))
  refine TauCeti.contDiffOn_Icc_of_continuous_jet (J := J) ?_ ?_ ?_
  · intro x _
    simp [J, glueTwo_apply]
  · intro j hj
    exact continuousOn_glueTwo hab.le hbc.le
      (hf.continuousOn_iteratedDerivWithin (mod_cast hj) (uniqueDiffOn_Icc hab))
      (hg.continuousOn_iteratedDerivWithin (mod_cast hj) (uniqueDiffOn_Icc hbc))
      (hmatch j hj)
  · intro j hj x hx
    exact hasDerivAt_glueTwo_of_contDiffOn hab hbc hj hf hg
      (hmatch j hj.le) (hmatch (j + 1) hj) hx

/-- On the left piece `[a, b]`, the `k`-th iterated derivative within `[a, c]` of a glued `Cⁿ`
function agrees with `iteratedDerivWithin k f (Icc a b)` for all `k ≤ n`. -/
theorem iteratedDerivWithin_glueTwo_eqOn_left {a b c : ℝ} (hab : a < b) (hbc : b < c)
    {n k : ℕ} {f g : ℝ → E} (hf : ContDiffOn ℝ n f (Icc a b)) (hg : ContDiffOn ℝ n g (Icc b c))
    (hmatch : ∀ j ≤ n,
      iteratedDerivWithin j f (Icc a b) b = iteratedDerivWithin j g (Icc b c) b)
    (hk : k ≤ n) :
    EqOn (iteratedDerivWithin k (glueTwo b f g) (Icc a c))
      (iteratedDerivWithin k f (Icc a b)) (Icc a b) := by
  have hglue := contDiffOn_glueTwo hab hbc hf hg hmatch
  have hsub : Icc a b ⊆ Icc a c := Icc_subset_Icc_right hbc.le
  intro x hx
  rw [← iteratedDerivWithin_Icc_of_subset hab hsub hglue hk hx]
  exact iteratedDerivWithin_congr (eqOn_glueTwo_left (by simpa using hmatch 0 (Nat.zero_le n))) hx

/-- On the right piece `[b, c]`, the `k`-th iterated derivative within `[a, c]` of a glued `Cⁿ`
function agrees with `iteratedDerivWithin k g (Icc b c)` for all `k ≤ n`. -/
theorem iteratedDerivWithin_glueTwo_eqOn_right {a b c : ℝ} (hab : a < b) (hbc : b < c)
    {n k : ℕ} {f g : ℝ → E} (hf : ContDiffOn ℝ n f (Icc a b)) (hg : ContDiffOn ℝ n g (Icc b c))
    (hmatch : ∀ j ≤ n,
      iteratedDerivWithin j f (Icc a b) b = iteratedDerivWithin j g (Icc b c) b)
    (hk : k ≤ n) :
    EqOn (iteratedDerivWithin k (glueTwo b f g) (Icc a c))
      (iteratedDerivWithin k g (Icc b c)) (Icc b c) := by
  have hglue := contDiffOn_glueTwo hab hbc hf hg hmatch
  have hsub : Icc b c ⊆ Icc a c := Icc_subset_Icc_left hab.le
  intro x hx
  rw [← iteratedDerivWithin_Icc_of_subset hbc hsub hglue hk hx]
  exact iteratedDerivWithin_congr (eqOn_glueTwo_right f g) hx

/-- **Three-piece `Cⁿ` gluing (strict middle interval).** If `a < b < c < d` and `f`, `g`, `h`
are `Cⁿ` on `[a, b]`, `[b, c]`, `[c, d]` with matching derivatives through order `n` at `b` and
`c`, then `glueThree b c f g h` is `Cⁿ` on `[a, d]`. -/
theorem contDiffOn_glueThree_of_lt {a b c d : ℝ} (hab : a < b) (hbc : b < c) (hcd : c < d)
    {n : ℕ} {f g h : ℝ → E}
    (hf : ContDiffOn ℝ n f (Icc a b))
    (hg : ContDiffOn ℝ n g (Icc b c))
    (hh : ContDiffOn ℝ n h (Icc c d))
    (hmatchL : ∀ k ≤ n,
      iteratedDerivWithin k f (Icc a b) b = iteratedDerivWithin k g (Icc b c) b)
    (hmatchR : ∀ k ≤ n,
      iteratedDerivWithin k g (Icc b c) c = iteratedDerivWithin k h (Icc c d) c) :
    ContDiffOn ℝ n (glueThree b c f g h) (Icc a d) := by
  have hfg : ContDiffOn ℝ n (glueTwo b f g) (Icc a c) :=
    contDiffOn_glueTwo hab hbc hf hg hmatchL
  have hmatch_c : ∀ k ≤ n,
      iteratedDerivWithin k (glueTwo b f g) (Icc a c) c =
        iteratedDerivWithin k h (Icc c d) c := by
    intro k hk
    rw [iteratedDerivWithin_glueTwo_eqOn_right hab hbc hf hg hmatchL hk (right_mem_Icc.2 hbc.le)]
    exact hmatchR k hk
  have hfgh : ContDiffOn ℝ n (glueTwo c (glueTwo b f g) h) (Icc a d) :=
    contDiffOn_glueTwo (hab.trans hbc) hcd hfg hh hmatch_c
  refine hfgh.congr fun x _ ↦ ?_
  by_cases hxb : x < b
  · rw [glueThree_of_lt f g h hxb, glueTwo_of_lt _ _ (hxb.trans hbc), glueTwo_of_lt _ _ hxb]
  · have hbx : b ≤ x := not_lt.1 hxb
    by_cases hxc : x < c
    · rw [glueThree_of_mem_Icc f g h ⟨hbx, hxc.le⟩, glueTwo_of_lt _ _ hxc,
        glueTwo_of_le _ _ hbx]
    · rcases eq_or_lt_of_le (not_lt.1 hxc) with hxc_eq | hcx
      · subst x
        have hgc : g c = h c := by simpa using hmatchR 0 (Nat.zero_le n)
        rw [glueThree_of_mem_Icc f g h ⟨hbx, le_rfl⟩, glueTwo_of_le _ _ le_rfl, hgc]
      · rw [glueThree_of_gt f g h hbc.le hcx, glueTwo_of_le _ _ hcx.le]

/-- **Three-piece `Cⁿ` gluing (touching case `b = c`).** If `a < b < d`, `f ∈ Cⁿ[a, b]` and
`h ∈ Cⁿ[b, d]` have matching one-sided derivatives through order `n` at `b`, and `g b = h b`,
then `glueThree b b f g h` is `Cⁿ` on `[a, d]`. -/
theorem contDiffOn_glueThree_of_eq {a b d : ℝ} (hab : a < b) (hbd : b < d) {n : ℕ}
    {f g h : ℝ → E}
    (hf : ContDiffOn ℝ n f (Icc a b))
    (hh : ContDiffOn ℝ n h (Icc b d))
    (hgb : g b = h b)
    (hmatch : ∀ k ≤ n,
      iteratedDerivWithin k f (Icc a b) b = iteratedDerivWithin k h (Icc b d) b) :
    ContDiffOn ℝ n (glueThree b b f g h) (Icc a d) := by
  have hfh : ContDiffOn ℝ n (glueTwo b f h) (Icc a d) :=
    contDiffOn_glueTwo hab hbd hf hh hmatch
  refine hfh.congr fun x _ ↦ ?_
  rcases lt_trichotomy x b with hxb | hxb | hbx
  · rw [glueThree_of_lt f g h hxb, glueTwo_of_lt f h hxb]
  · subst x
    rw [glueThree_of_mem_Icc f g h ⟨le_rfl, le_rfl⟩, glueTwo_of_le f h le_rfl, hgb]
  · rw [glueThree_of_gt f g h le_rfl hbx, glueTwo_of_le f h hbx.le]

/-- **Three-piece `Cⁿ` gluing (uniform outer-interval hypothesis, `b ≤ c`).** If `a < b ≤ c < d`,
`f ∈ Cⁿ[a, b]`, `g ∈ Cⁿ[a, d]`, and `h ∈ Cⁿ[c, d]` match derivatives with `g` through order `n`
at `b` and `c`, then `glueThree b c f g h` is `Cⁿ` on `[a, d]`. See also
`contDiffOn_glueThree_of_lt` and `contDiffOn_glueThree_of_eq` for the weaker hypotheses when
`b < c` or `b = c`. -/
theorem contDiffOn_glueThree {a b c d : ℝ} (hab : a < b) (hbc : b ≤ c) (hcd : c < d)
    {n : ℕ} {f g h : ℝ → E}
    (hf : ContDiffOn ℝ n f (Icc a b))
    (hg : ContDiffOn ℝ n g (Icc a d))
    (hh : ContDiffOn ℝ n h (Icc c d))
    (hmatchL : ∀ k ≤ n,
      iteratedDerivWithin k f (Icc a b) b = iteratedDerivWithin k g (Icc a d) b)
    (hmatchR : ∀ k ≤ n,
      iteratedDerivWithin k h (Icc c d) c = iteratedDerivWithin k g (Icc a d) c) :
    ContDiffOn ℝ n (glueThree b c f g h) (Icc a d) := by
  rcases lt_or_eq_of_le hbc with hlt | rfl
  · have hg_sub : Icc b c ⊆ Icc a d := Icc_subset_Icc hab.le hcd.le
    have hg_mid : ContDiffOn ℝ n g (Icc b c) := hg.mono hg_sub
    refine contDiffOn_glueThree_of_lt hab hlt hcd hf hg_mid hh ?_ ?_
    · intro k hk
      rw [iteratedDerivWithin_Icc_of_subset hlt hg_sub hg hk (left_mem_Icc.2 hlt.le)]
      exact hmatchL k hk
    · intro k hk
      rw [iteratedDerivWithin_Icc_of_subset hlt hg_sub hg hk (right_mem_Icc.2 hlt.le)]
      exact (hmatchR k hk).symm
  · have hmatch : ∀ k ≤ n,
        iteratedDerivWithin k f (Icc a b) b = iteratedDerivWithin k h (Icc b d) b :=
      fun k hk ↦ (hmatchL k hk).trans (hmatchR k hk).symm
    have hgb : g b = h b := by simpa using (hmatchR 0 (Nat.zero_le n)).symm
    exact contDiffOn_glueThree_of_eq hab hcd hf hh hgb hmatch

/-- On the left piece `[a, b]`, the `k`-th iterated derivative within `[a, d]` of a three-piece
glued `Cⁿ` function agrees with `iteratedDerivWithin k f (Icc a b)` for `k ≤ n`. -/
theorem iteratedDerivWithin_glueThree_left {a b c d : ℝ} (hab : a < b) (hbc : b ≤ c)
    (hcd : c < d) {n k : ℕ} {f g h : ℝ → E}
    (hf : ContDiffOn ℝ n f (Icc a b))
    (hg : ContDiffOn ℝ n g (Icc a d))
    (hh : ContDiffOn ℝ n h (Icc c d))
    (hmatchL : ∀ j ≤ n,
      iteratedDerivWithin j f (Icc a b) b = iteratedDerivWithin j g (Icc a d) b)
    (hmatchR : ∀ j ≤ n,
      iteratedDerivWithin j h (Icc c d) c = iteratedDerivWithin j g (Icc a d) c)
    (hk : k ≤ n) :
    EqOn (iteratedDerivWithin k (glueThree b c f g h) (Icc a d))
      (iteratedDerivWithin k f (Icc a b)) (Icc a b) := by
  have hglue := contDiffOn_glueThree hab hbc hcd hf hg hh hmatchL hmatchR
  have hsub : Icc a b ⊆ Icc a d := Icc_subset_Icc_right (hbc.trans hcd.le)
  have hfg : EqOn (glueThree b c f g h) f (Icc a b) := by
    intro x hx
    rcases lt_or_eq_of_le hx.2 with hlt | rfl
    · exact glueThree_of_lt f g h hlt
    · rw [glueThree_of_mem_Icc f g h ⟨le_rfl, hbc⟩]
      simpa using (hmatchL 0 (Nat.zero_le n)).symm
  intro x hx
  rw [← iteratedDerivWithin_Icc_of_subset hab hsub hglue hk hx]
  exact iteratedDerivWithin_congr hfg hx

/-- On the right piece `[c, d]`, the `k`-th iterated derivative within `[a, d]` of a three-piece
glued `Cⁿ` function agrees with `iteratedDerivWithin k h (Icc c d)` for `k ≤ n`. -/
theorem iteratedDerivWithin_glueThree_right {a b c d : ℝ} (hab : a < b) (hbc : b ≤ c)
    (hcd : c < d) {n k : ℕ} {f g h : ℝ → E}
    (hf : ContDiffOn ℝ n f (Icc a b))
    (hg : ContDiffOn ℝ n g (Icc a d))
    (hh : ContDiffOn ℝ n h (Icc c d))
    (hmatchL : ∀ j ≤ n,
      iteratedDerivWithin j f (Icc a b) b = iteratedDerivWithin j g (Icc a d) b)
    (hmatchR : ∀ j ≤ n,
      iteratedDerivWithin j h (Icc c d) c = iteratedDerivWithin j g (Icc a d) c)
    (hk : k ≤ n) :
    EqOn (iteratedDerivWithin k (glueThree b c f g h) (Icc a d))
      (iteratedDerivWithin k h (Icc c d)) (Icc c d) := by
  have hglue := contDiffOn_glueThree hab hbc hcd hf hg hh hmatchL hmatchR
  have hsub : Icc c d ⊆ Icc a d := Icc_subset_Icc_left (hab.le.trans hbc)
  have hgh : EqOn (glueThree b c f g h) h (Icc c d) := by
    intro x hx
    rcases lt_or_eq_of_le hx.1 with hlt | rfl
    · exact glueThree_of_gt f g h hbc hlt
    · rw [glueThree_of_mem_Icc f g h ⟨hbc, le_rfl⟩]
      simpa using (hmatchR 0 (Nat.zero_le n)).symm
  intro x hx
  rw [← iteratedDerivWithin_Icc_of_subset hcd hsub hglue hk hx]
  exact iteratedDerivWithin_congr hgh hx

/-- On the middle piece `[b, c]` (when `b < c`), the `k`-th iterated derivative within `[a, d]`
of a three-piece glued `Cⁿ` function agrees with `iteratedDerivWithin k g (Icc b c)` for
`k ≤ n`. -/
theorem iteratedDerivWithin_glueThree_mid {a b c d : ℝ} (hab : a < b) (hbc : b < c)
    (hcd : c < d) {n k : ℕ} {f g h : ℝ → E}
    (hf : ContDiffOn ℝ n f (Icc a b))
    (hg : ContDiffOn ℝ n g (Icc b c))
    (hh : ContDiffOn ℝ n h (Icc c d))
    (hmatchL : ∀ j ≤ n,
      iteratedDerivWithin j f (Icc a b) b = iteratedDerivWithin j g (Icc b c) b)
    (hmatchR : ∀ j ≤ n,
      iteratedDerivWithin j g (Icc b c) c = iteratedDerivWithin j h (Icc c d) c)
    (hk : k ≤ n) :
    EqOn (iteratedDerivWithin k (glueThree b c f g h) (Icc a d))
      (iteratedDerivWithin k g (Icc b c)) (Icc b c) := by
  have hglue := contDiffOn_glueThree_of_lt hab hbc hcd hf hg hh hmatchL hmatchR
  have hsub : Icc b c ⊆ Icc a d := Icc_subset_Icc hab.le hcd.le
  have hmid : EqOn (glueThree b c f g h) g (Icc b c) := fun _ hx ↦ glueThree_of_mem_Icc f g h hx
  intro x hx
  rw [← iteratedDerivWithin_Icc_of_subset hbc hsub hglue hk hx]
  exact iteratedDerivWithin_congr hmid hx

end PiecewiseGluingRegularity

/-! ### 3. Periodic Wrapping and `Cⁿ`-Periodic Extensions -/

section PeriodicWrapping

variable {E : Type*}

/-- Periodic wrapping of `ℝ` into `[a, a + P)` with period `P`. -/
noncomputable def periodicWrap (a P x : ℝ) : ℝ :=
  x - (⌊(x - a) / P⌋ : ℝ) * P

lemma periodicWrap_def (a P x : ℝ) :
    periodicWrap a P x = x - (⌊(x - a) / P⌋ : ℝ) * P := by rfl

@[grind =]
lemma periodicWrap_apply (a P x : ℝ) :
    periodicWrap a P x = x - (⌊(x - a) / P⌋ : ℝ) * P := by rfl

/-- Shifting by the period `P` leaves `periodicWrap a P` invariant whenever `P ≠ 0`. -/
theorem periodic_periodicWrap {a P : ℝ} (hP : P ≠ 0) :
    Function.Periodic (periodicWrap a P) P := by
  intro x
  simp only [periodicWrap_apply]
  have hdiv : (x + P - a) / P = (x - a) / P + 1 := by
    field_simp
    ring
  rw [hdiv, Int.floor_add_one, Int.cast_add, Int.cast_one]
  ring

/-- For `P > 0`, `periodicWrap a P x` lies in `[a, a + P)` for every `x ∈ ℝ`. -/
theorem periodicWrap_mem_Ico (a : ℝ) {P : ℝ} (hP : 0 < P) (x : ℝ) :
    periodicWrap a P x ∈ Ico a (a + P) := by
  simp only [periodicWrap_apply, mem_Ico]
  have h1 : (⌊(x - a) / P⌋ : ℝ) ≤ (x - a) / P := Int.floor_le _
  have h2 : (x - a) / P < (⌊(x - a) / P⌋ : ℝ) + 1 := Int.lt_floor_add_one _
  have hm1 : (⌊(x - a) / P⌋ : ℝ) * P ≤ x - a := by
    simpa [div_mul_cancel₀ _ hP.ne'] using mul_le_mul_of_nonneg_right h1 hP.le
  have hm2 : x - a < ((⌊(x - a) / P⌋ : ℝ) + 1) * P := by
    simpa [div_mul_cancel₀ _ hP.ne'] using mul_lt_mul_of_pos_right h2 hP
  constructor <;> linarith

/-- On `[a, a + P)`, `periodicWrap a P` is the identity map. -/
theorem periodicWrap_eq_self {a P x : ℝ} (hP : 0 < P) (hx : x ∈ Ico a (a + P)) :
    periodicWrap a P x = x := by
  simp only [periodicWrap_apply]
  have hfl : ⌊(x - a) / P⌋ = 0 := by
    rw [Int.floor_eq_iff]
    constructor
    · rw [Int.cast_zero]
      exact div_nonneg (sub_nonneg.2 hx.1) hP.le
    · rw [Int.cast_zero, zero_add, div_lt_one hP]
      linarith [hx.2]
  simp [hfl]

/-- Evaluating `periodicWrap a P` at `a + P` wraps back to `a`. -/
theorem periodicWrap_add_period_eq {a P : ℝ} (hP : 0 < P) :
    periodicWrap a P (a + P) = a := by
  rw [periodic_periodicWrap hP.ne' a, periodicWrap_eq_self hP ⟨le_rfl, by linarith⟩]

/-- On `[a - P, a)`, `periodicWrap a P x` equals `x + P`. -/
private lemma periodicWrap_eq_add_period {a P x : ℝ} (hP : 0 < P) (hx : x ∈ Ico (a - P) a) :
    periodicWrap a P x = x + P := by
  have hx' : x + P ∈ Ico a (a + P) := ⟨by linarith [hx.1], by linarith [hx.2]⟩
  rw [← periodic_periodicWrap hP.ne' x, periodicWrap_eq_self hP hx']

/-- Periodic extension of `g` from `[a, a + P)` to `ℝ` with period `P`. -/
noncomputable def periodicExtend (a P : ℝ) (g : ℝ → E) (x : ℝ) : E :=
  g (periodicWrap a P x)

lemma periodicExtend_def (a P : ℝ) (g : ℝ → E) (x : ℝ) :
    periodicExtend a P g x = g (periodicWrap a P x) := by rfl

@[grind =]
lemma periodicExtend_apply (a P : ℝ) (g : ℝ → E) (x : ℝ) :
    periodicExtend a P g x = g (periodicWrap a P x) := by rfl

/-- `periodicExtend a P g` is `P`-periodic whenever `P ≠ 0`. -/
theorem periodic_periodicExtend {a P : ℝ} (hP : P ≠ 0) (g : ℝ → E) :
    Function.Periodic (periodicExtend a P g) P := fun x ↦ by
  simp only [periodicExtend_apply, periodic_periodicWrap hP x]

/-- On `[a, a + P)`, `periodicExtend a P g` agrees with `g`. -/
theorem eqOn_periodicExtend_Ico {a P : ℝ} (hP : 0 < P) (g : ℝ → E) :
    EqOn (periodicExtend a P g) g (Ico a (a + P)) := fun _ hx ↦ by
  simp only [periodicExtend_apply, periodicWrap_eq_self hP hx]

/-- On `[a, a + P]`, `periodicExtend a P g` agrees with `g` whenever `g a = g (a + P)`. -/
theorem eqOn_periodicExtend_Icc {a P : ℝ} (hP : 0 < P) {g : ℝ → E}
    (hend : g a = g (a + P)) : EqOn (periodicExtend a P g) g (Icc a (a + P)) := by
  intro x hx
  rcases lt_or_eq_of_le hx.2 with hlt | rfl
  · exact eqOn_periodicExtend_Ico hP g ⟨hx.1, hlt⟩
  · simp only [periodicExtend_apply, periodicWrap_add_period_eq hP, hend]

/-- Any `P`-periodic function equals the periodic extension of itself from `[a, a + P)`. -/
theorem periodicExtend_eq_self_of_periodic (a : ℝ) {P : ℝ} {F : ℝ → E}
    (hper : Function.Periodic F P) (x : ℝ) : periodicExtend a P F x = F x := by
  simp only [periodicExtend_apply, periodicWrap_apply]
  have hshift := hper.int_mul (⌊(x - a) / P⌋) (x - (⌊(x - a) / P⌋ : ℝ) * P)
  have harg : x - (⌊(x - a) / P⌋ : ℝ) * P + (⌊(x - a) / P⌋ : ℝ) * P = x := by ring
  simpa only [harg] using hshift.symm

/-- Periodic extension obtained by gluing `f` on `[a, b]` with a Hermite bridge `fH` on
`[b, b + ℓ]` and repeating with period `b - a + ℓ`. -/
noncomputable def hermitePeriodicExtension (a b ℓ : ℝ) (f fH : ℝ → E) (x : ℝ) : E :=
  periodicExtend a (b - a + ℓ) (glueTwo b f fH) x

lemma hermitePeriodicExtension_def (a b ℓ : ℝ) (f fH : ℝ → E) (x : ℝ) :
    hermitePeriodicExtension a b ℓ f fH x =
      periodicExtend a (b - a + ℓ) (glueTwo b f fH) x := by rfl

@[grind =]
lemma hermitePeriodicExtension_apply (a b ℓ : ℝ) (f fH : ℝ → E) (x : ℝ) :
    hermitePeriodicExtension a b ℓ f fH x =
      periodicExtend a (b - a + ℓ) (glueTwo b f fH) x := by rfl

/-- On the extension interval `[b, b + ℓ]`, `hermitePeriodicExtension a b ℓ f fH` agrees with
`fH` whenever `f a = fH (b + ℓ)`. -/
theorem eqOn_hermitePeriodicExtension_right {a b ℓ : ℝ} (hab : a < b) (hℓ : 0 < ℓ)
    {f fH : ℝ → E} (hfa : f a = fH (b + ℓ)) :
    EqOn (hermitePeriodicExtension a b ℓ f fH) fH (Icc b (b + ℓ)) := by
  have hP : 0 < b - a + ℓ := by linarith
  have haP : a + (b - a + ℓ) = b + ℓ := by ring
  intro x hx
  rcases lt_or_eq_of_le hx.2 with hlt | rfl
  · have hxIco : x ∈ Ico a (a + (b - a + ℓ)) := ⟨hab.le.trans hx.1, by linarith⟩
    rw [hermitePeriodicExtension_apply, eqOn_periodicExtend_Ico hP _ hxIco,
      glueTwo_of_le f fH hx.1]
  · rw [hermitePeriodicExtension_apply, ← haP, periodicExtend_apply,
      periodicWrap_add_period_eq hP, glueTwo_of_lt f fH hab, haP, hfa]

end PeriodicWrapping

section PeriodicExtensionRegularity

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- If `g` is `Cⁿ` on `[a, a + P]` (`P > 0`) and its one-sided derivatives of orders `0 ≤ k ≤ n`
agree at `a` and `a + P`, then `periodicExtend a P g` is globally `Cⁿ` on `ℝ`. -/
theorem contDiff_periodicExtend_of_contDiffOn_Icc {a P : ℝ} (hP : 0 < P) {n : ℕ} {g : ℝ → E}
    (hg : ContDiffOn ℝ n g (Icc a (a + P)))
    (hend : ∀ k ≤ n,
      iteratedDerivWithin k g (Icc a (a + P)) a =
        iteratedDerivWithin k g (Icc a (a + P)) (a + P)) :
    ContDiff ℝ n (periodicExtend a P g) := by
  let g_neg : ℝ → E := fun t ↦ g (t + P)
  have hg_neg : ContDiffOn ℝ n g_neg (Icc (a - P) a) := by
    refine hg.comp (contDiff_id.add contDiff_const).contDiffOn ?_
    intro t ht
    exact ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have hmatch : ∀ k ≤ n,
      iteratedDerivWithin k g_neg (Icc (a - P) a) a =
        iteratedDerivWithin k g (Icc a (a + P)) a := by
    intro k hk
    have h1 := iteratedDerivWithin_Icc_comp_add_const (f := g) (a := a - P) (b := a) (c := P)
      k a
    have hIcc : Icc (a - P + P) (a + P) = Icc a (a + P) := by ring_nf
    rw [hIcc] at h1
    exact h1.trans (hend k hk).symm
  have hglue : ContDiffOn ℝ n (glueTwo a g_neg g) (Icc (a - P) (a + P)) :=
    contDiffOn_glueTwo (by linarith) (by linarith) hg_neg hg hmatch
  have hagree : EqOn (periodicExtend a P g) (glueTwo a g_neg g) (Ioo (a - P) (a + P)) := by
    intro y hy
    by_cases hya : y < a
    · rw [glueTwo_of_lt g_neg g hya, periodicExtend_apply,
        periodicWrap_eq_add_period hP ⟨hy.1.le, hya⟩]
    · have hay : a ≤ y := not_lt.1 hya
      rw [glueTwo_of_le g_neg g hay, eqOn_periodicExtend_Ico hP g ⟨hay, hy.2⟩]
  have hper : Function.Periodic (periodicExtend a P g) P :=
    periodic_periodicExtend hP.ne' g
  rw [contDiff_iff_contDiffAt]
  intro x
  let k : ℤ := ⌊(x - a) / P⌋
  let y : ℝ := x - (k : ℝ) * P
  have hy_mem : y ∈ Ioo (a - P) (a + P) := by
    have hyIco : y ∈ Ico a (a + P) := periodicWrap_mem_Ico a hP x
    exact ⟨by linarith [hyIco.1], hyIco.2⟩
  have hy_cd : ContDiffAt ℝ n (periodicExtend a P g) y := by
    have hcd_glue : ContDiffAt ℝ n (glueTwo a g_neg g) y :=
      hglue.contDiffAt (Icc_mem_nhds hy_mem.1 hy_mem.2)
    refine hcd_glue.congr_of_eventuallyEq ?_
    filter_upwards [Ioo_mem_nhds hy_mem.1 hy_mem.2] with z hz
    exact hagree hz
  have hcomp : ContDiffAt ℝ n ((periodicExtend a P g) ∘ (fun t ↦ t - (k : ℝ) * P)) x :=
    hy_cd.comp x (contDiffAt_id.sub contDiffAt_const)
  refine hcomp.congr_of_eventuallyEq (Filter.Eventually.of_forall fun t ↦ ?_)
  have hshift := hper.int_mul k (t - (k : ℝ) * P)
  have harg : t - (k : ℝ) * P + (k : ℝ) * P = t := by ring
  simpa only [Function.comp_apply, harg] using hshift

/-- A `P`-periodic function (`P > 0`) is globally `Cⁿ` on `ℝ` if and only if it is `Cⁿ` on
`[a, a + P]` and its within-interval derivatives through order `n` match at `a` and `a + P`. -/
theorem contDiff_periodic_iff_contDiffOn_Icc {a P : ℝ} (hP : 0 < P) {n : ℕ} {F : ℝ → E}
    (hper : Function.Periodic F P) :
    ContDiff ℝ n F ↔
      ContDiffOn ℝ n F (Icc a (a + P)) ∧
        ∀ k ≤ n, iteratedDerivWithin k F (Icc a (a + P)) a =
          iteratedDerivWithin k F (Icc a (a + P)) (a + P) := by
  constructor
  · intro hF
    refine ⟨hF.contDiffOn, fun k hk ↦ ?_⟩
    have haP : a < a + P := by linarith
    rw [iteratedDerivWithin_Icc_eq_iteratedDeriv haP hF hk (left_mem_Icc.2 haP.le),
      iteratedDerivWithin_Icc_eq_iteratedDeriv haP hF hk (right_mem_Icc.2 haP.le)]
    exact (hper.iteratedDeriv k a).symm
  · rintro ⟨hF_on, hend⟩
    have hcd := contDiff_periodicExtend_of_contDiffOn_Icc hP hF_on hend
    have heq : periodicExtend a P F = F := funext (periodicExtend_eq_self_of_periodic a hper)
    rwa [heq] at hcd

/-- `IsContDiffPeriodicExtension n a b ℓ f F` asserts that `F` is a `Cⁿ`-periodic extension of
`f` from `[a, b]` with extension length `ℓ` (and hence period `b - a + ℓ`). -/
@[expose] def IsContDiffPeriodicExtension (n : ℕ) (a b ℓ : ℝ) (f F : ℝ → E) : Prop :=
  ContDiff ℝ n F ∧ Function.Periodic F (b - a + ℓ) ∧ EqOn F f (Icc a b)

lemma isContDiffPeriodicExtension_def (n : ℕ) (a b ℓ : ℝ) (f F : ℝ → E) :
    IsContDiffPeriodicExtension n a b ℓ f F ↔
      ContDiff ℝ n F ∧ Function.Periodic F (b - a + ℓ) ∧ EqOn F f (Icc a b) := Iff.rfl

@[grind =]
lemma isContDiffPeriodicExtension_iff (n : ℕ) (a b ℓ : ℝ) (f F : ℝ → E) :
    IsContDiffPeriodicExtension n a b ℓ f F ↔
      ContDiff ℝ n F ∧ Function.Periodic F (b - a + ℓ) ∧ EqOn F f (Icc a b) := Iff.rfl

/-- **Necessary Hermite endpoint conditions.** If `F` is a `Cⁿ`-periodic extension of `f` from
`[a, b]` (`a < b`) with extension length `ℓ > 0`, then `F` is `Cⁿ` on `[b, b + ℓ]` and satisfies
the two-point Hermite boundary conditions matching `f` at `b` and `a` through order `n`. -/
theorem IsContDiffPeriodicExtension.hermite_conditions {n : ℕ} {a b ℓ : ℝ}
    (hab : a < b) (hℓ : 0 < ℓ) {f F : ℝ → E}
    (hF : IsContDiffPeriodicExtension n a b ℓ f F) :
    ContDiffOn ℝ n F (Icc b (b + ℓ)) ∧
      ∀ k ≤ n,
        iteratedDerivWithin k F (Icc b (b + ℓ)) b = iteratedDerivWithin k f (Icc a b) b ∧
        iteratedDerivWithin k F (Icc b (b + ℓ)) (b + ℓ) = iteratedDerivWithin k f (Icc a b) a := by
  rcases hF with ⟨hcd, hper, heq⟩
  refine ⟨hcd.contDiffOn, fun k hk ↦ ?_⟩
  have hbl : b < b + ℓ := by linarith
  have hF_ab : ∀ x ∈ Icc a b, iteratedDeriv k F x = iteratedDerivWithin k f (Icc a b) x := by
    intro x hx
    rw [← iteratedDerivWithin_Icc_eq_iteratedDeriv hab hcd hk hx]
    exact iteratedDerivWithin_congr heq hx
  constructor
  · rw [iteratedDerivWithin_Icc_eq_iteratedDeriv hbl hcd hk (left_mem_Icc.2 hbl.le)]
    exact hF_ab b (right_mem_Icc.2 hab.le)
  · rw [iteratedDerivWithin_Icc_eq_iteratedDeriv hbl hcd hk (right_mem_Icc.2 hbl.le)]
    have hbl_eq : b + ℓ = a + (b - a + ℓ) := by ring
    rw [hbl_eq, hper.iteratedDeriv k a]
    exact hF_ab a (left_mem_Icc.2 hab.le)

/-- **Sufficient Hermite endpoint conditions.** If `f ∈ Cⁿ[a, b]` and `fH ∈ Cⁿ[b, b + ℓ]`
satisfy the Hermite endpoint conditions through order `n`, then `hermitePeriodicExtension`
yields a `Cⁿ`-periodic extension of `f`. -/
theorem isContDiffPeriodicExtension_hermitePeriodicExtension {n : ℕ} {a b ℓ : ℝ}
    (hab : a < b) (hℓ : 0 < ℓ) {f fH : ℝ → E}
    (hf : ContDiffOn ℝ n f (Icc a b))
    (hfH : ContDiffOn ℝ n fH (Icc b (b + ℓ)))
    (hmatch : ∀ k ≤ n,
      iteratedDerivWithin k fH (Icc b (b + ℓ)) b = iteratedDerivWithin k f (Icc a b) b ∧
      iteratedDerivWithin k fH (Icc b (b + ℓ)) (b + ℓ) = iteratedDerivWithin k f (Icc a b) a) :
    IsContDiffPeriodicExtension n a b ℓ f (hermitePeriodicExtension a b ℓ f fH) := by
  have hP : 0 < b - a + ℓ := by linarith
  have hbl : b < b + ℓ := by linarith
  have haP : a + (b - a + ℓ) = b + ℓ := by ring
  have hmatch_b : ∀ k ≤ n,
      iteratedDerivWithin k f (Icc a b) b = iteratedDerivWithin k fH (Icc b (b + ℓ)) b :=
    fun k hk ↦ (hmatch k hk).1.symm
  have hglue : ContDiffOn ℝ n (glueTwo b f fH) (Icc a (a + (b - a + ℓ))) := by
    rw [haP]
    exact contDiffOn_glueTwo hab hbl hf hfH hmatch_b
  have hend : ∀ k ≤ n,
      iteratedDerivWithin k (glueTwo b f fH) (Icc a (a + (b - a + ℓ))) a =
        iteratedDerivWithin k (glueTwo b f fH) (Icc a (a + (b - a + ℓ))) (a + (b - a + ℓ)) := by
    intro k hk
    rw [haP]
    rw [iteratedDerivWithin_glueTwo_eqOn_left hab hbl hf hfH hmatch_b hk (left_mem_Icc.2 hab.le),
      iteratedDerivWithin_glueTwo_eqOn_right hab hbl hf hfH hmatch_b hk (right_mem_Icc.2 hbl.le)]
    exact (hmatch k hk).2.symm
  have hcd : ContDiff ℝ n (hermitePeriodicExtension a b ℓ f fH) :=
    contDiff_periodicExtend_of_contDiffOn_Icc hP hglue hend
  have hper : Function.Periodic (hermitePeriodicExtension a b ℓ f fH) (b - a + ℓ) :=
    periodic_periodicExtend hP.ne' (glueTwo b f fH)
  have heq : EqOn (hermitePeriodicExtension a b ℓ f fH) f (Icc a b) := by
    intro x hx
    have hxIco : x ∈ Ico a (a + (b - a + ℓ)) := ⟨hx.1, by linarith [hx.2]⟩
    rw [hermitePeriodicExtension_apply, eqOn_periodicExtend_Ico hP _ hxIco]
    exact eqOn_glueTwo_left (by simpa using hmatch_b 0 (Nat.zero_le n)) hx
  exact ⟨hcd, hper, heq⟩

/-- **Hermite characterization of a given periodic function.** A `(b - a + ℓ)`-periodic function
`F` agreeing with `f ∈ Cⁿ[a, b]` on `[a, b]` is a `Cⁿ`-periodic extension of `f` if and only if
`F` is `Cⁿ` on `[b, b + ℓ]` and satisfies the Hermite endpoint conditions through order `n`. -/
theorem isContDiffPeriodicExtension_iff_hermite_conditions {n : ℕ} {a b ℓ : ℝ}
    (hab : a < b) (hℓ : 0 < ℓ) {f F : ℝ → E}
    (hf : ContDiffOn ℝ n f (Icc a b))
    (hper : Function.Periodic F (b - a + ℓ))
    (heq : EqOn F f (Icc a b)) :
    IsContDiffPeriodicExtension n a b ℓ f F ↔
      ContDiffOn ℝ n F (Icc b (b + ℓ)) ∧
        ∀ k ≤ n,
          iteratedDerivWithin k F (Icc b (b + ℓ)) b = iteratedDerivWithin k f (Icc a b) b ∧
          iteratedDerivWithin k F (Icc b (b + ℓ)) (b + ℓ) =
            iteratedDerivWithin k f (Icc a b) a := by
  constructor
  · exact fun hF ↦ hF.hermite_conditions hab hℓ
  · rintro ⟨hF_on, hmatch⟩
    have hP : 0 < b - a + ℓ := by linarith
    have hH := isContDiffPeriodicExtension_hermitePeriodicExtension hab hℓ hf hF_on hmatch
    have hF_eq : hermitePeriodicExtension a b ℓ f F = F := by
      ext x
      rw [← periodicExtend_eq_self_of_periodic a hper x, hermitePeriodicExtension_apply,
        periodicExtend_apply, periodicExtend_apply]
      have hy := periodicWrap_mem_Ico a hP x
      by_cases hyb : periodicWrap a (b - a + ℓ) x < b
      · rw [glueTwo_of_lt f F hyb]
        exact (heq ⟨hy.1, hyb.le⟩).symm
      · rw [glueTwo_of_le f F (not_lt.1 hyb)]
    rwa [hF_eq] at hH

/-- **Existence characterization of `Cⁿ`-periodic extensions.** A function `f ∈ Cⁿ[a, b]` admits a
`Cⁿ`-periodic extension of extension length `ℓ > 0` if and only if there exists `fH ∈ Cⁿ[b, b + ℓ]`
satisfying the two-point Hermite endpoint conditions through order `n`. -/
theorem exists_isContDiffPeriodicExtension_iff {n : ℕ} {a b ℓ : ℝ}
    (hab : a < b) (hℓ : 0 < ℓ) {f : ℝ → E} (hf : ContDiffOn ℝ n f (Icc a b)) :
    (∃ F : ℝ → E, IsContDiffPeriodicExtension n a b ℓ f F) ↔
      ∃ fH : ℝ → E, ContDiffOn ℝ n fH (Icc b (b + ℓ)) ∧
        ∀ k ≤ n,
          iteratedDerivWithin k fH (Icc b (b + ℓ)) b = iteratedDerivWithin k f (Icc a b) b ∧
          iteratedDerivWithin k fH (Icc b (b + ℓ)) (b + ℓ) =
            iteratedDerivWithin k f (Icc a b) a := by
  constructor
  · rintro ⟨F, hF⟩
    exact ⟨F, hF.hermite_conditions hab hℓ⟩
  · rintro ⟨fH, hfH, hmatch⟩
    exact ⟨hermitePeriodicExtension a b ℓ f fH,
      isContDiffPeriodicExtension_hermitePeriodicExtension hab hℓ hf hfH hmatch⟩

end PeriodicExtensionRegularity

/-! ### 4. Iterated Derivatives of Taylor Polynomials -/

section TaylorDerivatives

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The `n`-th Taylor polynomial `x ↦ taylorWithinEval f n s x₀ x` is infinitely differentiable
on `ℝ`. -/
theorem contDiff_taylorWithinEval (f : ℝ → E) (n : ℕ) (s : Set ℝ) (x₀ : ℝ) :
    ContDiff ℝ (⊤ : ℕ∞) (fun x ↦ taylorWithinEval f n s x₀ x) := by
  have hfun : (fun x ↦ taylorWithinEval f n s x₀ x) =
      fun x ↦ ∑ j ∈ Finset.range (n + 1),
        ((j ! : ℝ)⁻¹ * (x - x₀) ^ j) • iteratedDerivWithin j f s x₀ :=
    funext (taylor_within_apply f n s x₀)
  rw [hfun]
  refine ContDiff.sum fun j _ ↦ ?_
  exact (contDiff_const.mul ((contDiff_id.sub contDiff_const).pow j)).smul contDiff_const

/-- Helper: `k`-th iterated derivative of the monomial `x ↦ ((j !)⁻¹ * (x - x₀) ^ j) • v`. -/
private lemma iteratedDeriv_scaled_pow_smul (x₀ x : ℝ) (v : E) (j k : ℕ) :
    iteratedDeriv k (fun t : ℝ ↦ ((j ! : ℝ)⁻¹ * (t - x₀) ^ j) • v) x =
      if k ≤ j then (((j - k)! : ℝ)⁻¹ * (x - x₀) ^ (j - k)) • v else 0 := by
  induction k generalizing x with
  | zero =>
    simp
  | succ k ih =>
    rw [iteratedDeriv_succ]
    have hfun : iteratedDeriv k (fun t : ℝ ↦ ((j ! : ℝ)⁻¹ * (t - x₀) ^ j) • v) =
        fun t ↦ if k ≤ j then (((j - k)! : ℝ)⁻¹ * (t - x₀) ^ (j - k)) • v else 0 :=
      funext ih
    rw [hfun]
    by_cases hkj : k + 1 ≤ j
    · have hkj' : k ≤ j := by omega
      simp only [hkj, hkj', ↓reduceIte]
      have hsub : j - k = (j - (k + 1)) + 1 := by omega
      have hd : HasDerivAt (fun t : ℝ ↦ (((j - k)! : ℝ)⁻¹ * (t - x₀) ^ (j - k)) • v)
          ((((j - (k + 1))! : ℝ)⁻¹ * (x - x₀) ^ (j - (k + 1))) • v) x := by
        have h1 : HasDerivAt (fun t : ℝ ↦ (t - x₀) ^ (j - k))
            (((j - k : ℕ) : ℝ) * (x - x₀) ^ (j - k - 1)) x := by
          have hcomp : HasDerivAt (fun t : ℝ ↦ (t - x₀) ^ (j - k))
              (((j - k : ℕ) : ℝ) * (x - x₀) ^ (j - k - 1) * 1) x :=
            (hasDerivAt_pow (j - k) (x - x₀)).comp x ((hasDerivAt_id x).sub_const x₀)
          simpa only [mul_one] using hcomp
        have h2 := (h1.const_mul (((j - k)! : ℝ)⁻¹)).smul_const v
        convert h2 using 2
        rw [hsub, Nat.add_sub_cancel, Nat.factorial_succ, Nat.cast_mul]
        have hne : ((j - (k + 1) + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.succ_ne_zero _)
        field_simp
      exact hd.deriv
    · by_cases hkj' : k ≤ j
      · have hjk : j = k := by omega
        subst hjk
        simp only [hkj, le_refl, ↓reduceIte, Nat.sub_self, Nat.factorial_zero, Nat.cast_one,
          inv_one, pow_zero, mul_one, one_smul, deriv_const']
      · simp only [hkj, hkj', ↓reduceIte, deriv_const']

/-- Explicit formula for the `k`-th iterated derivative of `x ↦ taylorWithinEval f n s x₀ x`
at any point `x ∈ ℝ`. -/
theorem iteratedDeriv_taylorWithinEval (f : ℝ → E) (s : Set ℝ) (x₀ x : ℝ) (n k : ℕ) :
    iteratedDeriv k (fun t ↦ taylorWithinEval f n s x₀ t) x =
      ∑ j ∈ Finset.range (n + 1),
        if k ≤ j then
          (((j - k)! : ℝ)⁻¹ * (x - x₀) ^ (j - k)) • iteratedDerivWithin j f s x₀
        else 0 := by
  have hfun : (fun t ↦ taylorWithinEval f n s x₀ t) =
      fun t ↦ ∑ j ∈ Finset.range (n + 1),
        ((j ! : ℝ)⁻¹ * (t - x₀) ^ j) • iteratedDerivWithin j f s x₀ :=
    funext (taylor_within_apply f n s x₀)
  rw [hfun]
  have hsum : iteratedDeriv k (fun t ↦ ∑ j ∈ Finset.range (n + 1),
      ((j ! : ℝ)⁻¹ * (t - x₀) ^ j) • iteratedDerivWithin j f s x₀) x =
      ∑ j ∈ Finset.range (n + 1),
        iteratedDeriv k (fun t ↦ ((j ! : ℝ)⁻¹ * (t - x₀) ^ j) •
          iteratedDerivWithin j f s x₀) x := by
    have hcd : ∀ j ∈ Finset.range (n + 1),
        ContDiffWithinAt ℝ k (fun t : ℝ ↦ ((j ! : ℝ)⁻¹ * (t - x₀) ^ j) •
          iteratedDerivWithin j f s x₀) univ x := fun j _ ↦
      ((contDiff_const.mul ((contDiff_id.sub contDiff_const).pow j)).smul
        contDiff_const).contDiffWithinAt
    simpa only [iteratedDerivWithin_univ] using
      iteratedDerivWithin_fun_sum (𝕜 := ℝ) (s := univ) (x := x) (n := k)
        (mem_univ x) uniqueDiffOn_univ hcd
  rw [hsum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  exact iteratedDeriv_scaled_pow_smul x₀ x (iteratedDerivWithin j f s x₀) j k

/-- At the expansion point `x₀`, the `k`-th iterated derivative of the `n`-th Taylor polynomial
of `f` equals `iteratedDerivWithin k f s x₀` for every `k ≤ n`. -/
theorem iteratedDeriv_taylorWithinEval_self (f : ℝ → E) (s : Set ℝ) (x₀ : ℝ) {n k : ℕ}
    (hk : k ≤ n) :
    iteratedDeriv k (fun x ↦ taylorWithinEval f n s x₀ x) x₀ =
      iteratedDerivWithin k f s x₀ := by
  rw [iteratedDeriv_taylorWithinEval]
  rw [Finset.sum_eq_single k]
  · simp
  · intro j _ hjk
    by_cases hkj : k ≤ j
    · have hpos : j - k ≠ 0 := by omega
      simp [hkj, zero_pow hpos]
    · simp [hkj]
  · intro hk_not
    exact absurd (Finset.mem_range.2 (Nat.lt_succ_of_le hk)) hk_not

end TaylorDerivatives

/-! ### 5. Examples and Counterexamples -/

section Examples

private lemma tendsto_one_sub_inv_add_two :
    Tendsto (fun m : ℕ ↦ (1 : ℝ) - ((m : ℝ) + 2)⁻¹) atTop (𝓝 (1 : ℝ)) := by
  have hinv : Tendsto (fun m : ℕ ↦ ((m : ℝ) + 2)⁻¹) atTop (𝓝 (0 : ℝ)) :=
    tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  simpa using tendsto_const_nhds.sub hinv

private lemma one_sub_inv_add_two_mem_Ico (m : ℕ) :
    (1 : ℝ) - ((m : ℝ) + 2)⁻¹ ∈ Ico (0 : ℝ) 1 := by
  have hm_pos : (0 : ℝ) < (m : ℝ) + 2 := by positivity
  have hinv_le : ((m : ℝ) + 2)⁻¹ ≤ 1 := by
    rw [inv_le_one₀ hm_pos]
    linarith [Nat.cast_nonneg (α := ℝ) m]
  exact ⟨by linarith, by linarith [inv_pos.2 hm_pos]⟩

/-- Example: `Real.cos` on `[0, π]` with extension length `π` is a `Cⁿ`-periodic
extension of itself for every `n : ℕ`. -/
theorem isContDiffPeriodicExtension_cos (n : ℕ) :
    IsContDiffPeriodicExtension n 0 Real.pi Real.pi Real.cos Real.cos := by
  refine ⟨Real.contDiff_cos.of_le le_top, ?_, eqOn_refl _ _⟩
  have hper : Real.pi - 0 + Real.pi = 2 * Real.pi := by ring
  rw [hper]
  exact Real.cos_periodic

/-- Counterexample: periodically wrapping the identity map on `[0, 1)` fails to be `C⁰`
(continuous) on `ℝ`. -/
theorem not_contDiff_zero_periodicExtend_id :
    ¬ ContDiff ℝ (0 : ℕ) (periodicExtend 0 1 (id : ℝ → ℝ)) := by
  intro hcd
  have hlim : Tendsto (fun m : ℕ ↦ periodicExtend 0 1 (id : ℝ → ℝ) (1 - ((m : ℝ) + 2)⁻¹))
      atTop (𝓝 (periodicExtend 0 1 (id : ℝ → ℝ) 1)) :=
    (hcd.continuous.tendsto 1).comp tendsto_one_sub_inv_add_two
  have hval1 : periodicExtend 0 1 (id : ℝ → ℝ) 1 = 0 := by
    simp [periodicExtend_apply, periodicWrap_apply]
  rw [hval1] at hlim
  have hlim_eq : Tendsto (fun m : ℕ ↦ (1 : ℝ) - ((m : ℝ) + 2)⁻¹) atTop (𝓝 (0 : ℝ)) := by
    refine hlim.congr fun m ↦ ?_
    have hmem := one_sub_inv_add_two_mem_Ico m
    exact eqOn_periodicExtend_Ico zero_lt_one id ⟨hmem.1, by linarith [hmem.2]⟩
  have h01 : (1 : ℝ) = 0 := tendsto_nhds_unique tendsto_one_sub_inv_add_two hlim_eq
  norm_num at h01

/-- Counterexample: gluing `id` on `[0, 1]` with the constant `0` on `[1, 2]` fails to be a
`C⁰`-periodic extension because the endpoint values at `x = 1` do not match. -/
theorem not_isContDiffPeriodicExtension_hermite_id_zero :
    ¬ IsContDiffPeriodicExtension 0 0 1 1 (id : ℝ → ℝ)
        (hermitePeriodicExtension 0 1 1 (id : ℝ → ℝ) (fun _ ↦ 0)) := by
  intro h
  have hlim : Tendsto
      (fun m : ℕ ↦ hermitePeriodicExtension 0 1 1 (id : ℝ → ℝ) (fun _ ↦ 0)
        (1 - ((m : ℝ) + 2)⁻¹))
      atTop (𝓝 (hermitePeriodicExtension 0 1 1 (id : ℝ → ℝ) (fun _ ↦ 0) 1)) :=
    (h.1.continuous.tendsto 1).comp tendsto_one_sub_inv_add_two
  have hval1 : hermitePeriodicExtension 0 1 1 (id : ℝ → ℝ) (fun _ ↦ 0) 1 = 0 := by
    have hmem : (1 : ℝ) ∈ Ico (0 : ℝ) (0 + (1 - 0 + 1)) := ⟨by norm_num, by norm_num⟩
    rw [hermitePeriodicExtension_apply, eqOn_periodicExtend_Ico (by norm_num) _ hmem,
      glueTwo_of_le _ _ le_rfl]
  rw [hval1] at hlim
  have hlim_eq : Tendsto (fun m : ℕ ↦ (1 : ℝ) - ((m : ℝ) + 2)⁻¹) atTop (𝓝 (0 : ℝ)) := by
    refine hlim.congr fun m ↦ ?_
    have hmem := one_sub_inv_add_two_mem_Ico m
    have hmem2 : (1 : ℝ) - ((m : ℝ) + 2)⁻¹ ∈ Ico (0 : ℝ) (0 + (1 - 0 + 1)) :=
      ⟨hmem.1, by linarith [hmem.2]⟩
    rw [hermitePeriodicExtension_apply, eqOn_periodicExtend_Ico (by norm_num) _ hmem2,
      glueTwo_of_lt _ _ hmem.2]
    rfl
  have h01 : (1 : ℝ) = 0 := tendsto_nhds_unique tendsto_one_sub_inv_add_two hlim_eq
  norm_num at h01

end Examples

end PaperLib.PeriodicExtension
