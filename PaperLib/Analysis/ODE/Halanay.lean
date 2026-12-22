module

public import PaperLib.Analysis.Real.DiniDeriv

import PaperLib.Data.EReal.Lattice
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Perturbed and Classical Halanay-Type Delay Differential Inequalities

This module develops calculus supplements for the extended-real upper right Dini derivative
`Real.upperRightDini` and establishes the perturbed Halanay-type delay differential inequality
(along with Halanay's classical 1966 inequality as the `α = 0` specialization) on both compact
horizons `Set.Icc (-r) T` and infinite rays `Set.Ici (-r)`.

The results hold in full natural generality (`0 ≤ b`, `0 ≤ r`, `0 ≤ α`, `b + α < a`, `0 ≤ M`,
`c ≤ M`), simultaneously covering `α > 0`, classical unperturbed Halanay (`α = 0`), zero delay
(`r = 0`), delay-free ODEs (`b = 0`), and sign-changing functions `v`. The proof avoids two
common gaps in textbook sketches: (i) strict window domination at `r = 0` or `s = 0` (replaced by
weak domination `≤` with a sub-optimal rate `η' < min λ β`), and (ii) claiming local monotonicity
from `D^+ w(t*) < 0` at a touching time (replaced by `Real.nonneg_upperRightDini_of_frequently_gt`
at the infimum of `{t ∈ [0, T] | w t > 0}`).

## Main declarations

* `namespace Real`: `Real.upperRightDini_eq_limsup_Ioi_zero`,
  `Real.upperRightDini_eq_of_hasDerivWithinAt_Ioi`, `Real.upperRightDini_eq_of_hasDerivWithinAt`,
  `Real.upperRightDini_eq_of_hasDerivWithinAt_Icc`, `Real.upperRightDini_eq_of_hasDerivAt`,
  `Real.upperRightDini_add_of_hasDerivWithinAt`, `Real.upperRightDini_sub_of_hasDerivWithinAt`,
  `Real.nonneg_upperRightDini_of_frequently_ge`, `Real.nonneg_upperRightDini_of_frequently_gt`.
* `namespace ODE` (window supremum): `ODE.delayWindowSup`, `ODE.delayWindowSup_def`,
  `ODE.delayWindowSup_zero_eq`, `ODE.delayWindowSup_of_neg`, `ODE.delayWindowSup_eq_sSup_Icc`,
  `ODE.delayWindowSup_zero_time`, `ODE.delayWindowSup_const`, `ODE.le_delayWindowSup_of_bddAbove`,
  `ODE.le_delayWindowSup`, `ODE.self_le_delayWindowSup`, `ODE.delayWindowSup_le`,
  `ODE.delayWindowSup_nonneg`, `ODE.delayWindowSup_nonneg_of_exists`, `ODE.delayWindowSup_congr`,
  `ODE.delayWindowSup_mono`, `ODE.delayWindowSup_mono_right`.
* `namespace ODE` (characteristic equation & rate): `ODE.halanayCharFun`,
  `ODE.halanayCharFun_def`, `ODE.halanayCharFun_zero`, `ODE.halanayCharFun_zero_delay`,
  `ODE.halanayCharFun_zero_coeff`, `ODE.continuous_halanayCharFun`,
  `ODE.strictMono_halanayCharFun`, `ODE.tendsto_halanayCharFun_atTop`,
  `ODE.tendsto_halanayCharFun_atBot`, `ODE.existsUnique_halanayCharFun_eq`,
  `ODE.existsUnique_pos_halanayCharFun_eq`, `ODE.halanayRate`, `ODE.halanayRate_def`,
  `ODE.halanayRate_eq_of_eq`, `ODE.halanayCharFun_halanayRate`, `ODE.halanayRate_unique`,
  `ODE.halanayRate_pos_iff`, `ODE.halanayRate_pos`, `ODE.halanayRate_nonpos_of_le`,
  `ODE.halanayRate_le_sub`, `ODE.halanayRate_zero_delay`, `ODE.halanayRate_zero_coeff`,
  `ODE.halanayCharFun_lt_of_lt_halanayRate`, `ODE.halanayCharFun_le_of_le_halanayRate`,
  `ODE.halanayRate_strictAnti_alpha`, `ODE.halanayRate_antitone_delay`,
  `ODE.halanayRate_strictMono_a`, `ODE.halanayRate_mono_a`.
* `namespace ODE` (inequalities & comparison): `ODE.le_mul_exp_of_upperRightDini_le_perturbed_Icc`,
  `ODE.le_mul_exp_of_hasDerivWithinAt_perturbed_Icc`,
  `ODE.le_mul_exp_of_upperRightDini_le_perturbed`, `ODE.halanay_perturbed_of_le_initialSup`,
  `ODE.halanay_perturbed`, `ODE.halanay_classical_Icc`,
  `ODE.le_mul_exp_of_upperRightDini_le_classical`, `ODE.halanay_classical`,
  `ODE.mazencMalisoff_delay_bound_iff`.
* `namespace ODE` (witnesses): `ODE.halanay_positive_witness`,
  `ODE.halanay_zero_delay_tight_witness`, `ODE.halanay_supercritical_counterexample`,
  `ODE.halanay_critical_perturbed_counterexample`, `ODE.halanay_large_delay_witness`,
  `ODE.halanay_neg_bound_counterexample`.

## References

* Nguyen Khoa Son, Nguyen Thi Hong, *Absolute exponential stability criteria of delay
  time-varying systems with sector-bounded nonlinearity: a comparison approach*,
  arXiv:2205.08796 (2022) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Filter Set
open scoped Topology

/-! ### Part 1: Calculus Supplements for `Real.upperRightDini` -/

namespace Real

/-- Incremental-step characterization $D^+ f(t) = \limsup_{h \to 0^+} (f(t+h) - f(t)) / h$. -/
theorem upperRightDini_eq_limsup_Ioi_zero (f : ℝ → ℝ) (t : ℝ) :
    upperRightDini f t =
      Filter.limsup (fun h ↦ (((f (t + h) - f t) / h : ℝ) : EReal)) (𝓝[>] 0) := by
  have hm : Filter.map (fun h : ℝ ↦ t + h) (𝓝[>] (0 : ℝ)) = 𝓝[>] t := by
    simpa [image_const_add_Ioi, add_zero] using
      (Homeomorph.addLeft t).isEmbedding.map_nhdsWithin_eq (Set.Ioi (0 : ℝ)) 0
  rw [upperRightDini_def, ← hm]
  change Filter.limsSup (Filter.map (fun y ↦ ((slope f t y : ℝ) : EReal))
      (Filter.map (fun h ↦ t + h) (𝓝[>] (0 : ℝ)))) =
    Filter.limsSup (Filter.map (fun h ↦ (((f (t + h) - f t) / h : ℝ) : EReal)) (𝓝[>] (0 : ℝ)))
  rw [Filter.map_map]
  congr 1; ext h; simp [Function.comp_def, slope_def_field]

/-- A right derivative within `Set.Ioi t` determines `upperRightDini`. -/
theorem upperRightDini_eq_of_hasDerivWithinAt_Ioi {f : ℝ → ℝ} {t f' : ℝ}
    (h : HasDerivWithinAt f f' (Set.Ioi t) t) : upperRightDini f t = (f' : EReal) :=
  (hasDerivWithinAt_Ioi_iff_dini.mp h).1

/-- A right derivative within `Set.Ici t` determines `upperRightDini`. -/
theorem upperRightDini_eq_of_hasDerivWithinAt {f : ℝ → ℝ} {t f' : ℝ}
    (h : HasDerivWithinAt f f' (Set.Ici t) t) : upperRightDini f t = (f' : EReal) :=
  upperRightDini_eq_of_hasDerivWithinAt_Ioi (h.mono Ioi_subset_Ici_self)

/-- A derivative within `Set.Icc a b` at `t` with `a ≤ t < b` determines `upperRightDini`. -/
theorem upperRightDini_eq_of_hasDerivWithinAt_Icc {f : ℝ → ℝ} {a b t f' : ℝ}
    (hat : a ≤ t) (htb : t < b) (h : HasDerivWithinAt f f' (Set.Icc a b) t) :
    upperRightDini f t = (f' : EReal) := by
  have hmem : Set.Icc a b ∈ 𝓝[>] t :=
    mem_of_superset (Ioo_mem_nhdsGT htb) fun _ hy ↦ ⟨hat.trans hy.1.le, hy.2.le⟩
  exact upperRightDini_eq_of_hasDerivWithinAt_Ioi (h.mono_of_mem_nhdsWithin hmem)

/-- A two-sided derivative `HasDerivAt f f' t` determines `upperRightDini`. -/
theorem upperRightDini_eq_of_hasDerivAt {f : ℝ → ℝ} {t f' : ℝ} (h : HasDerivAt f f' t) :
    upperRightDini f t = (f' : EReal) :=
  (hasDerivAt_iff_dini.mp h).1

private lemma slope_add_eq (f g : ℝ → ℝ) (t y : ℝ) :
    slope (fun s ↦ f s + g s) t y = slope f t y + slope g t y := by
  simp only [slope_def_field]; ring

private lemma limsup_slope_add_const (f : ℝ → ℝ) (t c : ℝ) :
    Filter.limsup (fun y ↦ ((slope f t y : ℝ) : EReal) + (c : EReal)) (𝓝[>] t) =
      upperRightDini f t + (c : EReal) := by
  rw [upperRightDini_def]
  exact ((EReal.addRightCoeOrderIso c).limsup_apply
    (u := fun y ↦ ((slope f t y : ℝ) : EReal)) (f := 𝓝[>] t)).symm

/-- Adding a function `g` with right derivative `g'` at `t` shifts `upperRightDini` unconditionally
by `(g' : EReal)` (including when `upperRightDini f t` is `⊥` or `⊤`). -/
theorem upperRightDini_add_of_hasDerivWithinAt {f g : ℝ → ℝ} {t g' : ℝ}
    (hg : HasDerivWithinAt g g' (Set.Ici t) t) :
    upperRightDini (fun s ↦ f s + g s) t = upperRightDini f t + (g' : EReal) := by
  have hgt : Tendsto (slope g t) (𝓝[>] t) (𝓝 g') :=
    (hasDerivWithinAt_iff_tendsto_slope' (fun h : t ∈ Set.Ioi t ↦ lt_irrefl t h)).mp
      (hg.mono Ioi_subset_Ici_self)
  have hupper : ∀ ε : ℝ, 0 < ε →
      upperRightDini (fun s ↦ f s + g s) t ≤ upperRightDini f t + ((g' + ε : ℝ) : EReal) := by
    intro ε hε
    have hev : ∀ᶠ y in 𝓝[>] t, ((slope (fun s ↦ f s + g s) t y : ℝ) : EReal) ≤
        ((slope f t y : ℝ) : EReal) + ((g' + ε : ℝ) : EReal) := by
      filter_upwards [hgt.eventually (ge_mem_nhds (by linarith : g' < g' + ε))] with y hy
      rw [slope_add_eq, EReal.coe_add]
      exact add_le_add_right (EReal.coe_le_coe_iff.mpr hy) _
    simpa only [← upperRightDini_def, limsup_slope_add_const] using
      Filter.limsup_le_limsup hev (by isBoundedDefault) (by isBoundedDefault)
  have hlower : ∀ ε : ℝ, 0 < ε →
      upperRightDini f t + ((g' - ε : ℝ) : EReal) ≤ upperRightDini (fun s ↦ f s + g s) t := by
    intro ε hε
    have hev : ∀ᶠ y in 𝓝[>] t, ((slope f t y : ℝ) : EReal) + ((g' - ε : ℝ) : EReal) ≤
        ((slope (fun s ↦ f s + g s) t y : ℝ) : EReal) := by
      filter_upwards [hgt.eventually (le_mem_nhds (by linarith : g' - ε < g'))] with y hy
      rw [slope_add_eq, EReal.coe_add]
      exact add_le_add_right (EReal.coe_le_coe_iff.mpr hy) _
    simpa only [← upperRightDini_def, limsup_slope_add_const] using
      Filter.limsup_le_limsup hev (by isBoundedDefault) (by isBoundedDefault)
  by_cases hbot : upperRightDini f t = ⊥
  · have h1 := hupper 1 zero_lt_one; rw [hbot, EReal.bot_add] at h1 ⊢
    exact le_antisymm h1 bot_le
  · by_cases htop : upperRightDini f t = ⊤
    · have h1 := hlower 1 zero_lt_one; rw [htop] at h1 ⊢
      simp only [EReal.top_add_coe] at h1 ⊢
      exact le_antisymm le_top h1
    · set r : ℝ := (upperRightDini f t).toReal
      have hfu : upperRightDini f t = (r : EReal) := (EReal.coe_toReal htop hbot).symm
      have hw_ne_bot : upperRightDini (fun s ↦ f s + g s) t ≠ ⊥ := by
        intro hw; have h1 := hlower 1 zero_lt_one
        rw [hfu, hw, ← EReal.coe_add] at h1; exact EReal.coe_ne_bot _ (le_antisymm h1 bot_le)
      have hw_ne_top : upperRightDini (fun s ↦ f s + g s) t ≠ ⊤ := by
        intro hw; have h1 := hupper 1 zero_lt_one
        rw [hfu, hw, ← EReal.coe_add] at h1; exact EReal.coe_ne_top _ (le_antisymm le_top h1)
      set s : ℝ := (upperRightDini (fun s ↦ f s + g s) t).toReal
      have hwu : upperRightDini (fun s ↦ f s + g s) t = (s : EReal) :=
        (EReal.coe_toReal hw_ne_top hw_ne_bot).symm
      rw [hfu, hwu, ← EReal.coe_add, EReal.coe_eq_coe_iff]
      refine le_antisymm (le_of_forall_pos_le_add fun ε hε ↦ ?_)
        (le_of_forall_pos_le_add fun ε hε ↦ ?_)
      · have h := hupper ε hε; rw [hfu, hwu, ← EReal.coe_add, EReal.coe_le_coe_iff] at h; linarith
      · have h := hlower ε hε; rw [hfu, hwu, ← EReal.coe_add, EReal.coe_le_coe_iff] at h; linarith

/-- Subtracting a function `g` with right derivative `g'` at `t` shifts `upperRightDini`
unconditionally by `-(g' : EReal)`. -/
theorem upperRightDini_sub_of_hasDerivWithinAt {f g : ℝ → ℝ} {t g' : ℝ}
    (hg : HasDerivWithinAt g g' (Set.Ici t) t) :
    upperRightDini (fun s ↦ f s - g s) t = upperRightDini f t - (g' : EReal) := by
  simpa only [← sub_eq_add_neg, EReal.coe_neg] using
    upperRightDini_add_of_hasDerivWithinAt (f := f) (g := fun s ↦ -g s) hg.neg

/-- If `f t ≤ f y` frequently as `y → t⁺`, then `0 ≤ upperRightDini f t`. -/
theorem nonneg_upperRightDini_of_frequently_ge {f : ℝ → ℝ} {t : ℝ}
    (h : ∃ᶠ y in 𝓝[>] t, f t ≤ f y) : (0 : EReal) ≤ upperRightDini f t := by
  rw [upperRightDini_def]
  refine Filter.le_limsup_of_frequently_le ?_ (by isBoundedDefault)
  refine (h.and_eventually self_mem_nhdsWithin).mono fun y ⟨hfy, hty⟩ ↦ ?_
  rw [← EReal.coe_zero, EReal.coe_le_coe_iff, slope_def_field]
  exact div_nonneg (sub_nonneg.mpr hfy) (sub_nonneg.mpr (le_of_lt hty))

/-- If `f t < f y` frequently as `y → t⁺`, then `0 ≤ upperRightDini f t`. -/
theorem nonneg_upperRightDini_of_frequently_gt {f : ℝ → ℝ} {t : ℝ}
    (h : ∃ᶠ y in 𝓝[>] t, f t < f y) : (0 : EReal) ≤ upperRightDini f t :=
  nonneg_upperRightDini_of_frequently_ge (h.mono fun _ hy ↦ hy.le)

end Real

namespace ODE

/-! ### Part 2: Delay Window Supremum -/

section DelayWindowSup

/-- The scalar delay window supremum $\sup_{s \in [-r, 0]} v(t + s)$ without absolute values. -/
noncomputable def delayWindowSup (v : ℝ → ℝ) (r t : ℝ) : ℝ :=
  sSup ((fun s ↦ v (t + s)) '' Set.Icc (-r) 0)

/-- Definitional expansion of `ODE.delayWindowSup`. -/
theorem delayWindowSup_def (v : ℝ → ℝ) (r t : ℝ) :
    delayWindowSup v r t = sSup ((fun s ↦ v (t + s)) '' Set.Icc (-r) 0) := rfl

/-- At zero delay `r = 0`, `delayWindowSup` reduces to point evaluation `v t`. -/
@[simp, grind =]
theorem delayWindowSup_zero_eq (v : ℝ → ℝ) (t : ℝ) : delayWindowSup v 0 t = v t := by
  simp [delayWindowSup]

/-- For negative delay `r < 0`, `Set.Icc (-r) 0` is empty and `delayWindowSup` defaults to `0`. -/
theorem delayWindowSup_of_neg (v : ℝ → ℝ) {r : ℝ} (hr : r < 0) (t : ℝ) :
    delayWindowSup v r t = 0 := by
  simp [delayWindowSup, Icc_eq_empty (by linarith : ¬ (-r ≤ 0))]

/-- Reindexing `delayWindowSup` as $\sup_{u \in [t - r, t]} v(u)$. -/
theorem delayWindowSup_eq_sSup_Icc (v : ℝ → ℝ) (r t : ℝ) :
    delayWindowSup v r t = sSup (v '' Set.Icc (t - r) t) := by
  rw [delayWindowSup_def]
  refine congrArg sSup (Set.ext fun y ↦ ⟨?_, ?_⟩)
  · rintro ⟨s, ⟨hs1, hs2⟩, rfl⟩; exact ⟨t + s, ⟨by linarith, by linarith⟩, rfl⟩
  · rintro ⟨u, ⟨hu1, hu2⟩, rfl⟩; exact ⟨u - t, ⟨by linarith, by linarith⟩, by simp⟩

/-- At initial time `t = 0`, `delayWindowSup v r 0 = sSup (v '' Set.Icc (-r) 0)`. -/
theorem delayWindowSup_zero_time (v : ℝ → ℝ) (r : ℝ) :
    delayWindowSup v r 0 = sSup (v '' Set.Icc (-r) 0) := by
  simpa using delayWindowSup_eq_sSup_Icc v r 0

/-- On a nonnegative delay window, the supremum of a constant function is that constant. -/
theorem delayWindowSup_const (c : ℝ) {r : ℝ} (hr : 0 ≤ r) (t : ℝ) :
    delayWindowSup (fun _ ↦ c) r t = c := by
  rw [delayWindowSup_def, (nonempty_Icc.mpr (neg_nonpos.mpr hr)).image_const, csSup_singleton]

/-- Pointwise domination by `delayWindowSup` under an explicit `BddAbove` guard. -/
theorem le_delayWindowSup_of_bddAbove {v : ℝ → ℝ} {r t s : ℝ}
    (hbdd : BddAbove ((fun u ↦ v (t + u)) '' Set.Icc (-r) 0)) (hs : s ∈ Set.Icc (-r) 0) :
    v (t + s) ≤ delayWindowSup v r t :=
  le_csSup hbdd ⟨s, hs, rfl⟩

/-- Continuity of `v` on `[t - r, t]` yields `v (t + s) ≤ delayWindowSup v r t` on `[-r, 0]`. -/
theorem le_delayWindowSup {v : ℝ → ℝ} {r t s : ℝ}
    (hcont : ContinuousOn v (Set.Icc (t - r) t)) (hs : s ∈ Set.Icc (-r) 0) :
    v (t + s) ≤ delayWindowSup v r t := by
  rw [delayWindowSup_eq_sSup_Icc]
  exact le_csSup (isCompact_Icc.bddAbove_image hcont)
    ⟨t + s, ⟨by linarith [hs.1], by linarith [hs.2]⟩, rfl⟩

/-- Pointwise bound `v t ≤ delayWindowSup v r t` guarded by `0 ≤ r` and continuity. -/
theorem self_le_delayWindowSup {v : ℝ → ℝ} {r t : ℝ} (hr : 0 ≤ r)
    (hcont : ContinuousOn v (Set.Icc (t - r) t)) : v t ≤ delayWindowSup v r t := by
  simpa using le_delayWindowSup hcont (right_mem_Icc.mpr (neg_nonpos.mpr hr))

/-- Upper bound criterion for `delayWindowSup`, guarded by `0 ≤ r`. -/
theorem delayWindowSup_le {v : ℝ → ℝ} {r t C : ℝ} (hr : 0 ≤ r)
    (h : ∀ s ∈ Set.Icc (-r) 0, v (t + s) ≤ C) : delayWindowSup v r t ≤ C :=
  csSup_le ((nonempty_Icc.mpr (neg_nonpos.mpr hr)).image _) (forall_mem_image.mpr h)

/-- Nonnegativity of `delayWindowSup` when `v (t + s) ≥ 0` on `[-r, 0]`. -/
theorem delayWindowSup_nonneg {v : ℝ → ℝ} {r t : ℝ}
    (h : ∀ s ∈ Set.Icc (-r) 0, 0 ≤ v (t + s)) : 0 ≤ delayWindowSup v r t :=
  Real.sSup_nonneg (forall_mem_image.mpr h)

/-- Nonnegativity of `delayWindowSup` from a single nonnegative value under continuity. -/
theorem delayWindowSup_nonneg_of_exists {v : ℝ → ℝ} {r t : ℝ}
    (hcont : ContinuousOn v (Set.Icc (t - r) t))
    (h : ∃ s ∈ Set.Icc (-r) 0, 0 ≤ v (t + s)) : 0 ≤ delayWindowSup v r t := by
  obtain ⟨s, hs, h0⟩ := h; exact h0.trans (le_delayWindowSup hcont hs)

/-- Local congruence for `delayWindowSup` on `[t - r, t]`. -/
theorem delayWindowSup_congr {v w : ℝ → ℝ} {r t : ℝ}
    (h : EqOn v w (Set.Icc (t - r) t)) : delayWindowSup v r t = delayWindowSup w r t := by
  rw [delayWindowSup_eq_sSup_Icc, delayWindowSup_eq_sSup_Icc]; exact congrArg sSup (image_congr h)

/-- Pointwise monotonicity of `delayWindowSup` in the function argument. -/
theorem delayWindowSup_mono {v w : ℝ → ℝ} {r t : ℝ} (hr : 0 ≤ r)
    (hw : ContinuousOn w (Set.Icc (t - r) t))
    (hvw : ∀ s ∈ Set.Icc (-r) 0, v (t + s) ≤ w (t + s)) :
    delayWindowSup v r t ≤ delayWindowSup w r t :=
  delayWindowSup_le hr fun s hs ↦ (hvw s hs).trans (le_delayWindowSup hw hs)

/-- Enlarging the delay `r₁ ≤ r₂` increases `delayWindowSup` (guarded by `0 ≤ r₁` and continuity
on `[t - r₂, t]`). -/
theorem delayWindowSup_mono_right {v : ℝ → ℝ} {r₁ r₂ t : ℝ} (hr₁ : 0 ≤ r₁) (h : r₁ ≤ r₂)
    (hcont : ContinuousOn v (Set.Icc (t - r₂) t)) :
    delayWindowSup v r₁ t ≤ delayWindowSup v r₂ t :=
  delayWindowSup_le hr₁ fun s hs ↦ le_delayWindowSup hcont ⟨by linarith [hs.1], hs.2⟩

end DelayWindowSup

/-! ### Part 3: Characteristic Equation and Unique Halanay Rate -/

section HalanayRate

/-- Characteristic function $\Phi_{b, r, \alpha}(\mu) = b e^{\mu r} + \mu + \alpha$. -/
noncomputable def halanayCharFun (b r α μ : ℝ) : ℝ := b * Real.exp (μ * r) + μ + α

/-- Definitional expansion of `ODE.halanayCharFun`. -/
theorem halanayCharFun_def (b r α μ : ℝ) :
    halanayCharFun b r α μ = b * Real.exp (μ * r) + μ + α := rfl

/-- At `μ = 0`, `halanayCharFun b r α 0 = b + α`. -/
@[simp, grind =]
theorem halanayCharFun_zero (b r α : ℝ) : halanayCharFun b r α 0 = b + α := by
  simp [halanayCharFun]

/-- At zero delay `r = 0`, `halanayCharFun b 0 α μ = b + μ + α`. -/
@[simp, grind =]
theorem halanayCharFun_zero_delay (b α μ : ℝ) : halanayCharFun b 0 α μ = b + μ + α := by
  simp [halanayCharFun]

/-- At zero delay coefficient `b = 0`, `halanayCharFun 0 r α μ = μ + α`. -/
@[simp, grind =]
theorem halanayCharFun_zero_coeff (r α μ : ℝ) : halanayCharFun 0 r α μ = μ + α := by
  simp [halanayCharFun]

/-- The characteristic function `μ ↦ halanayCharFun b r α μ` is continuous on `ℝ`. -/
theorem continuous_halanayCharFun (b r α : ℝ) : Continuous (halanayCharFun b r α) :=
  ((continuous_const.mul (Real.continuous_exp.comp (continuous_id.mul continuous_const))).add
    continuous_id).add continuous_const

/-- For `0 ≤ b` and `0 ≤ r`, `μ ↦ halanayCharFun b r α μ` is strictly increasing on `ℝ`. -/
theorem strictMono_halanayCharFun {b r : ℝ} (hb : 0 ≤ b) (hr : 0 ≤ r) (α : ℝ) :
    StrictMono (halanayCharFun b r α) := by
  intro μ₁ μ₂ hlt
  have hmul : b * Real.exp (μ₁ * r) ≤ b * Real.exp (μ₂ * r) :=
    mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hlt.le hr)) hb
  dsimp [halanayCharFun]; linarith

/-- As `μ → +∞`, `halanayCharFun b r α μ → +∞` whenever `0 ≤ b`. -/
theorem tendsto_halanayCharFun_atTop {b : ℝ} (hb : 0 ≤ b) (r α : ℝ) :
    Tendsto (halanayCharFun b r α) atTop atTop := by
  refine tendsto_atTop_mono (fun μ ↦ ?_) (tendsto_atTop_add_const_right atTop α tendsto_id)
  have hpos : 0 ≤ b * Real.exp (μ * r) := mul_nonneg hb (Real.exp_pos _).le
  dsimp [halanayCharFun]; linarith

/-- As `μ → -∞`, `halanayCharFun b r α μ → -∞` whenever `0 ≤ b` and `0 ≤ r`. -/
theorem tendsto_halanayCharFun_atBot {b r : ℝ} (hb : 0 ≤ b) (hr : 0 ≤ r) (α : ℝ) :
    Tendsto (halanayCharFun b r α) atBot atBot := by
  have hlin : Tendsto (fun μ : ℝ ↦ b + μ + α) atBot atBot :=
    (tendsto_atBot_add_const_right atBot (b + α) tendsto_id).congr fun μ ↦ by
      dsimp only [id]; ring
  refine tendsto_atBot_mono' atBot ?_ hlin
  filter_upwards [eventually_le_atBot (0 : ℝ)] with μ hμ
  have hmul : b * Real.exp (μ * r) ≤ b := by
    have hle : Real.exp (μ * r) ≤ 1 :=
      Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg hμ hr)
    simpa only [mul_one] using mul_le_mul_of_nonneg_left hle hb
  dsimp [halanayCharFun]; linarith

/-- Global existence and uniqueness of the root of `halanayCharFun b r α μ = a` for `0 ≤ b` and
`0 ≤ r`. -/
theorem existsUnique_halanayCharFun_eq {a b r α : ℝ} (hb : 0 ≤ b) (hr : 0 ≤ r) :
    ∃! μ : ℝ, halanayCharFun b r α μ = a := by
  obtain ⟨u, hu⟩ :=
    ((tendsto_halanayCharFun_atTop hb r α).eventually (eventually_ge_atTop a)).exists
  obtain ⟨l, hl⟩ :=
    ((tendsto_halanayCharFun_atBot hb hr α).eventually (eventually_le_atBot a)).exists
  have hlu : l ≤ u := by
    by_contra! hgt; linarith [strictMono_halanayCharFun hb hr α hgt]
  obtain ⟨μ, -, hμ⟩ := intermediate_value_Icc hlu
    (continuous_halanayCharFun b r α).continuousOn ⟨hl, hu⟩
  exact ⟨μ, hμ, fun ν hν ↦ (strictMono_halanayCharFun hb hr α).injective (hν.trans hμ.symm)⟩

/-- Under `b + α < a` (with `0 ≤ b, 0 ≤ r`), the unique root of `halanayCharFun b r α μ = a` is
strictly positive. -/
theorem existsUnique_pos_halanayCharFun_eq {a b r α : ℝ} (hb : 0 ≤ b) (hr : 0 ≤ r)
    (hba : b + α < a) : ∃! μ : ℝ, 0 < μ ∧ halanayCharFun b r α μ = a := by
  obtain ⟨μ, hμ, huniq⟩ := existsUnique_halanayCharFun_eq (a := a) (α := α) hb hr
  have hpos : 0 < μ :=
    (strictMono_halanayCharFun hb hr α).lt_iff_lt.mp (by rw [halanayCharFun_zero, hμ]; exact hba)
  exact ⟨μ, ⟨hpos, hμ⟩, fun ν ⟨_, hν⟩ ↦ huniq ν hν⟩

/-- Canonical Halanay rate $\lambda(a, b, r, \alpha) = \sup\{\mu \mid \Phi_{b,r,\alpha}(\mu)
\le a\}$. When $b \ge 0$ and $r \ge 0$, this is the unique real root of
$b e^{\lambda r} + \lambda + \alpha = a$. -/
noncomputable def halanayRate (a b r α : ℝ) : ℝ :=
  sSup {μ : ℝ | halanayCharFun b r α μ ≤ a}

/-- Definitional expansion of `ODE.halanayRate`. -/
theorem halanayRate_def (a b r α : ℝ) :
    halanayRate a b r α = sSup {μ : ℝ | halanayCharFun b r α μ ≤ a} := rfl

private lemma halanayRate_sublevel_eq_Iic {a b r α μ : ℝ} (hb : 0 ≤ b) (hr : 0 ≤ r)
    (hμ : halanayCharFun b r α μ = a) : {ν : ℝ | halanayCharFun b r α ν ≤ a} = Set.Iic μ := by
  ext ν; simp only [Set.mem_ofPred_eq, Set.mem_Iic, ← hμ]
  exact (strictMono_halanayCharFun hb hr α).le_iff_le

/-- If `halanayCharFun b r α μ = a` (with `0 ≤ b, 0 ≤ r`), then `halanayRate a b r α = μ`. -/
theorem halanayRate_eq_of_eq {a b r α μ : ℝ} (hb : 0 ≤ b) (hr : 0 ≤ r)
    (hμ : halanayCharFun b r α μ = a) : halanayRate a b r α = μ := by
  rw [halanayRate_def, halanayRate_sublevel_eq_Iic hb hr hμ, csSup_Iic]

/-- `halanayRate a b r α` satisfies the characteristic equation whenever `0 ≤ b, 0 ≤ r`. -/
theorem halanayCharFun_halanayRate {a b r α : ℝ} (hb : 0 ≤ b) (hr : 0 ≤ r) :
    halanayCharFun b r α (halanayRate a b r α) = a := by
  obtain ⟨μ, hμ, _⟩ := existsUnique_halanayCharFun_eq (a := a) (α := α) hb hr
  rw [halanayRate_eq_of_eq hb hr hμ, hμ]

/-- Uniqueness equivalence: `halanayCharFun b r α μ = a ↔ μ = halanayRate a b r α`. -/
theorem halanayRate_unique {a b r α μ : ℝ} (hb : 0 ≤ b) (hr : 0 ≤ r) :
    halanayCharFun b r α μ = a ↔ μ = halanayRate a b r α :=
  ⟨fun h ↦ (halanayRate_eq_of_eq hb hr h).symm, fun h ↦ h ▸ halanayCharFun_halanayRate hb hr⟩

/-- Exact positivity criterion: `0 < halanayRate a b r α ↔ b + α < a`. -/
theorem halanayRate_pos_iff {a b r α : ℝ} (hb : 0 ≤ b) (hr : 0 ≤ r) :
    0 < halanayRate a b r α ↔ b + α < a := by
  rw [← (strictMono_halanayCharFun hb hr α).lt_iff_lt, halanayCharFun_zero,
    halanayCharFun_halanayRate hb hr]

/-- Under `b + α < a` (with `0 ≤ b, 0 ≤ r`), the Halanay rate is strictly positive. -/
theorem halanayRate_pos {a b r α : ℝ} (hb : 0 ≤ b) (hr : 0 ≤ r) (hba : b + α < a) :
    0 < halanayRate a b r α := (halanayRate_pos_iff hb hr).mpr hba

/-- Under `a ≤ b + α` (with `0 ≤ b, 0 ≤ r`), the Halanay rate is nonpositive. -/
theorem halanayRate_nonpos_of_le {a b r α : ℝ} (hb : 0 ≤ b) (hr : 0 ≤ r) (hba : a ≤ b + α) :
    halanayRate a b r α ≤ 0 := by
  rw [← not_lt, halanayRate_pos_iff hb hr]; exact not_lt_of_ge hba

/-- For `b + α ≤ a`, `halanayRate a b r α ≤ a - b - α`. -/
theorem halanayRate_le_sub {a b r α : ℝ} (hb : 0 ≤ b) (hr : 0 ≤ r) (hba : b + α ≤ a) :
    halanayRate a b r α ≤ a - b - α := by
  have hnonneg : 0 ≤ halanayRate a b r α := by
    rw [← (strictMono_halanayCharFun hb hr α).le_iff_le, halanayCharFun_zero,
      halanayCharFun_halanayRate hb hr]; exact hba
  have hmul : b ≤ b * Real.exp (halanayRate a b r α * r) := by
    simpa only [mul_one] using
      mul_le_mul_of_nonneg_left (Real.one_le_exp (mul_nonneg hnonneg hr)) hb
  have heq := halanayCharFun_halanayRate (a := a) (α := α) hb hr
  dsimp [halanayCharFun] at heq; linarith

/-- At zero delay `r = 0`, `halanayRate a b 0 α = a - b - α`. -/
@[simp, grind =]
theorem halanayRate_zero_delay (a b α : ℝ) : halanayRate a b 0 α = a - b - α := by
  have hset : {μ : ℝ | halanayCharFun b 0 α μ ≤ a} = Set.Iic (a - b - α) := by
    ext μ; simp only [Set.mem_ofPred_eq, halanayCharFun_zero_delay, Set.mem_Iic]
    exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩
  rw [halanayRate_def, hset, csSup_Iic]

/-- At zero delay coefficient `b = 0`, `halanayRate a 0 r α = a - α`. -/
@[simp, grind =]
theorem halanayRate_zero_coeff (a r α : ℝ) : halanayRate a 0 r α = a - α := by
  have hset : {μ : ℝ | halanayCharFun 0 r α μ ≤ a} = Set.Iic (a - α) := by
    ext μ; simp only [Set.mem_ofPred_eq, halanayCharFun_zero_coeff, Set.mem_Iic]
    exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩
  rw [halanayRate_def, hset, csSup_Iic]

/-- Strict sub-rate bound: `μ < halanayRate a b r α → halanayCharFun b r α μ < a`. -/
theorem halanayCharFun_lt_of_lt_halanayRate {a b r α μ : ℝ} (hb : 0 ≤ b) (hr : 0 ≤ r)
    (hμ : μ < halanayRate a b r α) : halanayCharFun b r α μ < a := by
  simpa only [halanayCharFun_halanayRate hb hr] using strictMono_halanayCharFun hb hr α hμ

/-- Weak sub-rate bound: `μ ≤ halanayRate a b r α → halanayCharFun b r α μ ≤ a`. -/
theorem halanayCharFun_le_of_le_halanayRate {a b r α μ : ℝ} (hb : 0 ≤ b) (hr : 0 ≤ r)
    (hμ : μ ≤ halanayRate a b r α) : halanayCharFun b r α μ ≤ a := by
  simpa only [halanayCharFun_halanayRate hb hr] using
    (strictMono_halanayCharFun hb hr α).monotone hμ

/-- Increasing the perturbation weight `α` strictly decreases the Halanay rate. -/
theorem halanayRate_strictAnti_alpha {a b r : ℝ} (hb : 0 ≤ b) (hr : 0 ≤ r) :
    StrictAnti (halanayRate a b r) := by
  intro α₁ α₂ hlt; by_contra! hle
  have h1 := (strictMono_halanayCharFun hb hr α₁).monotone hle
  have h2 : halanayCharFun b r α₁ (halanayRate a b r α₂) <
      halanayCharFun b r α₂ (halanayRate a b r α₂) := by dsimp [halanayCharFun]; linarith
  rw [halanayCharFun_halanayRate hb hr] at h1 h2; linarith

/-- Increasing the delay `r` cannot increase the Halanay rate when `b + α ≤ a`. -/
theorem halanayRate_antitone_delay {a b α : ℝ} (hb : 0 ≤ b) (hba : b + α ≤ a)
    {r₁ r₂ : ℝ} (hr₁ : 0 ≤ r₁) (h : r₁ ≤ r₂) :
    halanayRate a b r₂ α ≤ halanayRate a b r₁ α := by
  have hr₂ : 0 ≤ r₂ := hr₁.trans h
  have hnonneg : 0 ≤ halanayRate a b r₂ α := by
    rw [← (strictMono_halanayCharFun hb hr₂ α).le_iff_le, halanayCharFun_zero,
      halanayCharFun_halanayRate hb hr₂]; exact hba
  have hexp : Real.exp (halanayRate a b r₂ α * r₁) ≤ Real.exp (halanayRate a b r₂ α * r₂) :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left h hnonneg)
  have hle : halanayCharFun b r₁ α (halanayRate a b r₂ α) ≤
      halanayCharFun b r₂ α (halanayRate a b r₂ α) := by
    have := mul_le_mul_of_nonneg_left hexp hb; dsimp [halanayCharFun]; linarith
  have heq₁ := halanayCharFun_halanayRate (a := a) (α := α) hb hr₁
  have heq₂ := halanayCharFun_halanayRate (a := a) (α := α) hb hr₂
  exact (strictMono_halanayCharFun hb hr₁ α).le_iff_le.mp (hle.trans_eq (heq₂.trans heq₁.symm))

/-- Increasing the decay coefficient `a` strictly increases the Halanay rate. -/
theorem halanayRate_strictMono_a {b r α : ℝ} (hb : 0 ≤ b) (hr : 0 ≤ r) :
    StrictMono (fun a ↦ halanayRate a b r α) := by
  intro a₁ a₂ hlt
  rw [← (strictMono_halanayCharFun hb hr α).lt_iff_lt,
    halanayCharFun_halanayRate hb hr, halanayCharFun_halanayRate hb hr]; exact hlt

/-- Increasing the decay coefficient `a` monotonically increases the Halanay rate. -/
theorem halanayRate_mono_a {b r α : ℝ} (hb : 0 ≤ b) (hr : 0 ≤ r) :
    Monotone (fun a ↦ halanayRate a b r α) :=
  (halanayRate_strictMono_a hb hr).monotone

end HalanayRate

/-! ### Part 4: Perturbed and Classical Halanay Inequalities -/

section HalanayInequalities

private lemma hasDerivAt_mul_exp_neg (K η t : ℝ) :
    HasDerivAt (fun s ↦ K * Real.exp (-η * s)) (-η * K * Real.exp (-η * t)) t := by
  have h1 : HasDerivAt (fun s ↦ -η * s) (-η) t := by simpa using (hasDerivAt_id t).const_mul (-η)
  convert (h1.exp).const_mul K using 1; ring

private lemma init_le_delayWindowSup_zero {v : ℝ → ℝ} {r : ℝ}
    (hcont : ContinuousOn v (Set.Ici (-r))) :
    ∀ s ∈ Set.Icc (-r) 0, v s ≤ delayWindowSup v r 0 := fun s hs ↦ by
  have h0 : ContinuousOn v (Set.Icc (0 - r) 0) := by
    simpa only [zero_sub] using hcont.mono Icc_subset_Ici_self
  simpa only [zero_add] using le_delayWindowSup h0 hs

private lemma exists_crossing_time_of_gt {w : ℝ → ℝ} {T : ℝ}
    (hw_cont : ContinuousOn w (Set.Icc 0 T)) (hw0 : w 0 < 0)
    {t₀ : ℝ} (ht₀ : t₀ ∈ Set.Icc 0 T) (hgt₀ : 0 < w t₀) :
    ∃ tStar ∈ Set.Ico 0 T, w tStar = 0 ∧ (∀ t ∈ Set.Ico 0 tStar, w t ≤ 0) ∧
      (0 : EReal) ≤ Real.upperRightDini w tStar := by
  let S : Set ℝ := {t ∈ Set.Icc 0 T | 0 < w t}
  have hS_ne : S.Nonempty := ⟨t₀, ht₀, hgt₀⟩
  have hS_bdd : BddBelow S := ⟨0, fun _ ht ↦ ht.1.1⟩
  let tStar : ℝ := sInf S
  have htStar_nonneg : 0 ≤ tStar := le_csInf hS_ne fun _ ht ↦ ht.1.1
  have htStar_le_T : tStar ≤ T := (csInf_le hS_bdd ⟨ht₀, hgt₀⟩).trans ht₀.2
  have htStar_mem : tStar ∈ Set.Icc 0 T := ⟨htStar_nonneg, htStar_le_T⟩
  have hw_le_left : ∀ t ∈ Set.Ico 0 tStar, w t ≤ 0 := fun t ⟨ht0, htt⟩ ↦ by
    by_contra! hpos
    exact not_le_of_gt htt (csInf_le hS_bdd ⟨⟨ht0, htt.le.trans htStar_le_T⟩, hpos⟩)
  have hw_tStar_le : w tStar ≤ 0 := by
    rcases htStar_nonneg.eq_or_lt with hzero | hpos
    · rw [← hzero]; exact hw0.le
    · have htend : Tendsto w (𝓝[<] tStar) (𝓝 (w tStar)) :=
        (hw_cont tStar htStar_mem).mono_left <| nhdsWithin_le_iff.mpr <|
          mem_of_superset (Ioo_mem_nhdsLT hpos) fun t ht ↦
            ⟨ht.1.le, ht.2.le.trans htStar_le_T⟩
      refine le_of_tendsto htend ?_
      filter_upwards [Ioo_mem_nhdsLT hpos] with t ht
      exact hw_le_left t ⟨ht.1.le, ht.2⟩
  have hw_tStar_ge : 0 ≤ w tStar := by
    by_contra! hneg
    have hmem : {t | w t < 0} ∈ 𝓝[Set.Icc 0 T] tStar :=
      (hw_cont tStar htStar_mem).eventually (gt_mem_nhds hneg)
    obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhdsWithin_iff.mp hmem
    obtain ⟨y, hyS, hylt⟩ := exists_lt_of_csInf_lt hS_ne (lt_add_of_pos_right tStar hδ)
    have hy_ge : tStar ≤ y := csInf_le hS_bdd hyS
    have hy_ball : y ∈ Metric.ball tStar δ := by
      rw [Metric.mem_ball, Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hy_ge)]; linarith
    exact not_lt_of_gt hyS.2 (hball ⟨hy_ball, hyS.1⟩)
  have hw_tStar : w tStar = 0 := le_antisymm hw_tStar_le hw_tStar_ge
  have htStar_not_S : tStar ∉ S := fun hS ↦ by linarith [hS.2]
  have htStar_lt_T : tStar < T := lt_of_le_of_ne htStar_le_T fun heq ↦ by
    obtain ⟨y, hyS⟩ := hS_ne
    have hy_eq : y = tStar := le_antisymm (by linarith [hyS.1.2]) (csInf_le hS_bdd hyS)
    exact htStar_not_S (hy_eq ▸ hyS)
  have hfreq : ∃ᶠ y in 𝓝[>] tStar, w tStar < w y := by
    rw [Filter.frequently_iff]
    intro U hU
    obtain ⟨δ, hδ, hsub⟩ := Metric.mem_nhdsWithin_iff.mp hU
    obtain ⟨y, hyS, hylt⟩ := exists_lt_of_csInf_lt hS_ne (lt_add_of_pos_right tStar hδ)
    have hy_ge : tStar ≤ y := csInf_le hS_bdd hyS
    have hy_gt : tStar < y := lt_of_le_of_ne hy_ge fun heq ↦ htStar_not_S (heq ▸ hyS)
    have hy_ball : y ∈ Metric.ball tStar δ := by
      rw [Metric.mem_ball, Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hy_ge)]; linarith
    exact ⟨y, hsub ⟨hy_ball, hy_gt⟩, by linarith [hyS.2]⟩
  exact ⟨tStar, ⟨htStar_nonneg, htStar_lt_T⟩, hw_tStar, hw_le_left,
    Real.nonneg_upperRightDini_of_frequently_gt hfreq⟩

private lemma perturbed_barrier_le_zero {v : ℝ → ℝ} {T a b r α β M c ε η' : ℝ}
    (hb : 0 ≤ b) (hr : 0 ≤ r) (hα : 0 ≤ α)
    (hM : 0 ≤ M) (hc : c ≤ M) (hε : 0 < ε)
    (hη'_pos : 0 < η') (hη'_lt_rate : η' < halanayRate a b r α) (hη'_le_β : η' ≤ β)
    (hcont : ContinuousOn v (Set.Icc (-r) T))
    (hinit : ∀ s ∈ Set.Icc (-r) 0, v s ≤ M)
    (hdini : ∀ t ∈ Set.Ico 0 T, Real.upperRightDini v t ≤
      ((-a * v t + b * delayWindowSup v r t + α * c * Real.exp (-β * t) : ℝ) : EReal)) :
    ∀ t ∈ Set.Icc 0 T, v t ≤ (M + ε) * Real.exp (-η' * t) := by
  let K : ℝ := M + ε
  have hK_pos : 0 < K := by dsimp [K]; linarith
  let w : ℝ → ℝ := fun t ↦ v t - K * Real.exp (-η' * t)
  have hw_cont : ContinuousOn w (Set.Icc 0 T) :=
    (hcont.mono (Icc_subset_Icc_left (neg_nonpos.mpr hr))).sub
      (continuousOn_const.mul (Real.continuous_exp.comp_continuousOn
        (continuousOn_const.mul continuousOn_id)))
  have hw0 : w 0 < 0 := by
    have hv0 : v 0 ≤ M := hinit 0 (right_mem_Icc.mpr (neg_nonpos.mpr hr))
    dsimp [w, K]; simp only [mul_zero, Real.exp_zero, mul_one]; linarith
  by_contra! hnot; obtain ⟨t₀, ht₀, hgt₀⟩ := hnot
  obtain ⟨tStar, htStar, hw_tStar, hw_le_left, hdini_nonneg⟩ :=
    exists_crossing_time_of_gt hw_cont hw0 ht₀ (sub_pos.mpr hgt₀)
  have hv_tStar : v tStar = K * Real.exp (-η' * tStar) := by dsimp [w] at hw_tStar; linarith
  have hsup_le : delayWindowSup v r tStar ≤ K * Real.exp (η' * r) * Real.exp (-η' * tStar) := by
    refine delayWindowSup_le hr fun s hs ↦ ?_
    have hexp_shift : Real.exp (-η' * (tStar + s)) ≤
        Real.exp (η' * r) * Real.exp (-η' * tStar) := by
      rw [← Real.exp_add]; refine Real.exp_le_exp.mpr ?_
      have := mul_le_mul_of_nonneg_left hs.1 hη'_pos.le; linarith
    have hv_le : v (tStar + s) ≤ K * Real.exp (-η' * (tStar + s)) := by
      rcases lt_or_ge (tStar + s) 0 with hlt | hge
      · have hleM := hinit (tStar + s) ⟨by linarith [htStar.1, hs.1], hlt.le⟩
        have hexp1 : 1 ≤ Real.exp (-η' * (tStar + s)) :=
          Real.one_le_exp (mul_nonneg_of_nonpos_of_nonpos (by linarith) hlt.le)
        have hK_le : K ≤ K * Real.exp (-η' * (tStar + s)) := by
          simpa only [mul_one] using mul_le_mul_of_nonneg_left hexp1 hK_pos.le
        dsimp [K] at hK_le ⊢; linarith
      · rcases lt_or_eq_of_le (show tStar + s ≤ tStar by linarith [hs.2]) with hlt | heq
        · have := hw_le_left (tStar + s) ⟨hge, hlt⟩; dsimp [w] at this; linarith
        · rw [heq, hv_tStar]
    exact hv_le.trans (by linarith [mul_le_mul_of_nonneg_left hexp_shift hK_pos.le])
  have hdini_w : Real.upperRightDini w tStar =
      Real.upperRightDini v tStar - ((-η' * K * Real.exp (-η' * tStar) : ℝ) : EReal) :=
    Real.upperRightDini_sub_of_hasDerivWithinAt
      (hasDerivAt_mul_exp_neg K η' tStar).hasDerivWithinAt
  have hdini_le : Real.upperRightDini w tStar ≤
      ((-a * v tStar + b * delayWindowSup v r tStar + α * c * Real.exp (-β * tStar) -
        (-η' * K * Real.exp (-η' * tStar)) : ℝ) : EReal) := by
    rw [hdini_w, EReal.coe_sub]
    exact EReal.sub_le_sub (hdini tStar htStar) le_rfl
  have hexp_β : Real.exp (-β * tStar) ≤ Real.exp (-η' * tStar) :=
    Real.exp_le_exp.mpr (by nlinarith [htStar.1])
  have hc_term : α * c * Real.exp (-β * tStar) ≤ α * K * Real.exp (-η' * tStar) := by
    have h1 := mul_le_mul_of_nonneg_right hc (Real.exp_pos (-β * tStar)).le
    have h2 := mul_le_mul_of_nonneg_left hexp_β hM
    have h3 := mul_le_mul_of_nonneg_right (show M ≤ K by dsimp [K]; linarith)
      (Real.exp_pos (-η' * tStar)).le
    linarith [mul_le_mul_of_nonneg_left (h1.trans (h2.trans h3)) hα]
  have hb_term := mul_le_mul_of_nonneg_left hsup_le hb
  have hchar_lt := halanayCharFun_lt_of_lt_halanayRate hb hr hη'_lt_rate
  have hrhs_neg : -a * v tStar + b * delayWindowSup v r tStar + α * c * Real.exp (-β * tStar) -
      (-η' * K * Real.exp (-η' * tStar)) < 0 := by
    have hcomb : -a * v tStar + b * delayWindowSup v r tStar + α * c * Real.exp (-β * tStar) -
        (-η' * K * Real.exp (-η' * tStar)) ≤
        (halanayCharFun b r α η' - a) * (K * Real.exp (-η' * tStar)) := by
      rw [hv_tStar]; dsimp [halanayCharFun]; linarith
    exact hcomb.trans_lt (mul_neg_of_neg_of_pos (sub_neg.mpr hchar_lt)
      (mul_pos hK_pos (Real.exp_pos _)))
  exact not_lt_of_ge hdini_nonneg (hdini_le.trans_lt (EReal.coe_neg'.mpr hrhs_neg))

/-- **Finite-horizon perturbed Halanay inequality**: if `v` is continuous on `[-r, T]`, bounded
above by `M ≥ 0` on `[-r, 0]`, and satisfies
$D^+ v(t) \le -a v(t) + b \sup_{s \in [-r, 0]} v(t + s) + \alpha c e^{-\beta t}$
on $[0, T)$ with $b, r, \alpha \ge 0$, $\beta > 0$, $b + \alpha < a$, and $c \le M$, then
$v(t) \le M e^{-\min(\lambda, \beta) t}$ on $[0, T]$ (vacuously true when $T < 0$). -/
theorem le_mul_exp_of_upperRightDini_le_perturbed_Icc
    {v : ℝ → ℝ} {T a b r α β M c : ℝ}
    (hb : 0 ≤ b) (hr : 0 ≤ r) (hα : 0 ≤ α) (hβ : 0 < β)
    (hba : b + α < a) (hM : 0 ≤ M) (hc : c ≤ M)
    (hcont : ContinuousOn v (Set.Icc (-r) T))
    (hinit : ∀ s ∈ Set.Icc (-r) 0, v s ≤ M)
    (hdini : ∀ t ∈ Set.Ico 0 T, Real.upperRightDini v t ≤
      ((-a * v t + b * delayWindowSup v r t + α * c * Real.exp (-β * t) : ℝ) : EReal)) :
    ∀ t ∈ Set.Icc 0 T, v t ≤ M * Real.exp (-min (halanayRate a b r α) β * t) := by
  let η : ℝ := min (halanayRate a b r α) β
  have hη_pos : 0 < η := lt_min (halanayRate_pos hb hr hba) hβ
  have hsub : ∀ η' ∈ Set.Ioo (0 : ℝ) η, ∀ t ∈ Set.Icc 0 T, v t ≤ M * Real.exp (-η' * t) := by
    intro η' ⟨hη'0, hη'lt⟩ t ht
    have hdiv : v t / Real.exp (-η' * t) ≤ M := le_of_forall_pos_le_add fun ε hε ↦
      (div_le_iff₀ (Real.exp_pos _)).mpr <| perturbed_barrier_le_zero hb hr hα hM hc hε hη'0
        (hη'lt.trans_le (min_le_left _ _)) (hη'lt.le.trans (min_le_right _ _))
        hcont hinit hdini t ht
    exact (div_le_iff₀ (Real.exp_pos _)).mp hdiv
  intro t ht
  have htend : Tendsto (fun η' : ℝ ↦ M * Real.exp (-η' * t)) (𝓝[<] η)
      (𝓝 (M * Real.exp (-η * t))) :=
    ((continuous_const.mul (Real.continuous_exp.comp (continuous_neg.mul continuous_const))).tendsto
      η).mono_left nhdsWithin_le_nhds
  exact ge_of_tendsto htend <| by
    filter_upwards [Ioo_mem_nhdsLT hη_pos] with η' hη'
    exact hsub η' hη' t ht

/-- **Finite-horizon perturbed Halanay inequality (right-differentiable corollary)** when `v` has
classical right derivative `v' t` within `Set.Ici t` for `t ∈ [0, T)`. -/
theorem le_mul_exp_of_hasDerivWithinAt_perturbed_Icc
    {v v' : ℝ → ℝ} {T a b r α β M c : ℝ}
    (hb : 0 ≤ b) (hr : 0 ≤ r) (hα : 0 ≤ α) (hβ : 0 < β)
    (hba : b + α < a) (hM : 0 ≤ M) (hc : c ≤ M)
    (hcont : ContinuousOn v (Set.Icc (-r) T))
    (hinit : ∀ s ∈ Set.Icc (-r) 0, v s ≤ M)
    (hderiv : ∀ t ∈ Set.Ico 0 T, HasDerivWithinAt v (v' t) (Set.Ici t) t)
    (hineq : ∀ t ∈ Set.Ico 0 T,
      v' t ≤ -a * v t + b * delayWindowSup v r t + α * c * Real.exp (-β * t)) :
    ∀ t ∈ Set.Icc 0 T, v t ≤ M * Real.exp (-min (halanayRate a b r α) β * t) :=
  le_mul_exp_of_upperRightDini_le_perturbed_Icc hb hr hα hβ hba hM hc hcont hinit fun t ht ↦ by
    rw [Real.upperRightDini_eq_of_hasDerivWithinAt (hderiv t ht), EReal.coe_le_coe_iff]
    exact hineq t ht

/-- **Global perturbed Halanay inequality** on `Set.Ici (-r)` with explicit bound `M ≥ 0` and
perturbation coefficient `c ≤ M`. -/
theorem le_mul_exp_of_upperRightDini_le_perturbed
    {v : ℝ → ℝ} {a b r α β M c : ℝ}
    (hb : 0 ≤ b) (hr : 0 ≤ r) (hα : 0 ≤ α) (hβ : 0 < β)
    (hba : b + α < a) (hM : 0 ≤ M) (hc : c ≤ M)
    (hcont : ContinuousOn v (Set.Ici (-r)))
    (hinit : ∀ s ∈ Set.Icc (-r) 0, v s ≤ M)
    (hdini : ∀ t ∈ Set.Ici (0 : ℝ), Real.upperRightDini v t ≤
      ((-a * v t + b * delayWindowSup v r t + α * c * Real.exp (-β * t) : ℝ) : EReal)) :
    ∀ t : ℝ, 0 ≤ t → v t ≤ M * Real.exp (-min (halanayRate a b r α) β * t) :=
  fun t ht ↦ le_mul_exp_of_upperRightDini_le_perturbed_Icc hb hr hα hβ hba hM hc
    (hcont.mono Icc_subset_Ici_self) hinit (fun s hs ↦ hdini s hs.1) t (right_mem_Icc.mpr ht)

/-- **Global perturbed Halanay inequality with arbitrary `c ≤ delayWindowSup v r 0`**. -/
theorem halanay_perturbed_of_le_initialSup
    {v : ℝ → ℝ} {a b r α β c : ℝ}
    (hb : 0 ≤ b) (hr : 0 ≤ r) (hα : 0 ≤ α) (hβ : 0 < β) (hba : b + α < a)
    (hcont : ContinuousOn v (Set.Ici (-r)))
    (hM : 0 ≤ delayWindowSup v r 0) (hc : c ≤ delayWindowSup v r 0)
    (hdini : ∀ t ∈ Set.Ici (0 : ℝ), Real.upperRightDini v t ≤
      ((-a * v t + b * delayWindowSup v r t + α * c * Real.exp (-β * t) : ℝ) : EReal)) :
    ∀ t : ℝ, 0 ≤ t →
      v t ≤ delayWindowSup v r 0 * Real.exp (-min (halanayRate a b r α) β * t) :=
  le_mul_exp_of_upperRightDini_le_perturbed hb hr hα hβ hba hM hc hcont
    (init_le_delayWindowSup_zero hcont) hdini

/-- **Global perturbed Halanay inequality** with `M = c = delayWindowSup v r 0`. -/
theorem halanay_perturbed
    {v : ℝ → ℝ} {a b r α β : ℝ}
    (hb : 0 ≤ b) (hr : 0 ≤ r) (hα : 0 ≤ α) (hβ : 0 < β) (hba : b + α < a)
    (hcont : ContinuousOn v (Set.Ici (-r)))
    (hM : 0 ≤ delayWindowSup v r 0)
    (hdini : ∀ t ∈ Set.Ici (0 : ℝ), Real.upperRightDini v t ≤
      ((-a * v t + b * delayWindowSup v r t +
        α * delayWindowSup v r 0 * Real.exp (-β * t) : ℝ) : EReal)) :
    ∀ t : ℝ, 0 ≤ t →
      v t ≤ delayWindowSup v r 0 * Real.exp (-min (halanayRate a b r α) β * t) :=
  halanay_perturbed_of_le_initialSup hb hr hα hβ hba hcont hM le_rfl hdini

/-- **Classical Halanay inequality (1966), finite-horizon form (`α = 0`)**. -/
theorem halanay_classical_Icc
    {v : ℝ → ℝ} {T a b r M : ℝ}
    (hb : 0 ≤ b) (hr : 0 ≤ r) (hba : b < a) (hM : 0 ≤ M)
    (hcont : ContinuousOn v (Set.Icc (-r) T))
    (hinit : ∀ s ∈ Set.Icc (-r) 0, v s ≤ M)
    (hdini : ∀ t ∈ Set.Ico 0 T, Real.upperRightDini v t ≤
      ((-a * v t + b * delayWindowSup v r t : ℝ) : EReal)) :
    ∀ t ∈ Set.Icc 0 T, v t ≤ M * Real.exp (-halanayRate a b r 0 * t) := by
  have hba0 : b + 0 < a := by linarith
  have hβ : 0 < halanayRate a b r 0 := halanayRate_pos hb hr hba0
  simpa only [min_self] using
    le_mul_exp_of_upperRightDini_le_perturbed_Icc (α := 0) (β := halanayRate a b r 0) (c := 0)
      hb hr le_rfl hβ hba0 hM hM hcont hinit
      (fun t ht ↦ by simpa only [zero_mul, add_zero] using hdini t ht)

/-- **Classical Halanay inequality (1966), global form with explicit bound `M ≥ 0`**. -/
theorem le_mul_exp_of_upperRightDini_le_classical
    {v : ℝ → ℝ} {a b r M : ℝ}
    (hb : 0 ≤ b) (hr : 0 ≤ r) (hba : b < a) (hM : 0 ≤ M)
    (hcont : ContinuousOn v (Set.Ici (-r)))
    (hinit : ∀ s ∈ Set.Icc (-r) 0, v s ≤ M)
    (hdini : ∀ t ∈ Set.Ici (0 : ℝ), Real.upperRightDini v t ≤
      ((-a * v t + b * delayWindowSup v r t : ℝ) : EReal)) :
    ∀ t : ℝ, 0 ≤ t → v t ≤ M * Real.exp (-halanayRate a b r 0 * t) :=
  fun t ht ↦ halanay_classical_Icc hb hr hba hM (hcont.mono Icc_subset_Ici_self) hinit
    (fun s hs ↦ hdini s hs.1) t (right_mem_Icc.mpr ht)

/-- **Classical Halanay inequality (1966), global form with `M = delayWindowSup v r 0`**. -/
theorem halanay_classical
    {v : ℝ → ℝ} {a b r : ℝ}
    (hb : 0 ≤ b) (hr : 0 ≤ r) (hba : b < a)
    (hcont : ContinuousOn v (Set.Ici (-r)))
    (hM : 0 ≤ delayWindowSup v r 0)
    (hdini : ∀ t ∈ Set.Ici (0 : ℝ), Real.upperRightDini v t ≤
      ((-a * v t + b * delayWindowSup v r t : ℝ) : EReal)) :
    ∀ t : ℝ, 0 ≤ t → v t ≤ delayWindowSup v r 0 * Real.exp (-halanayRate a b r 0 * t) :=
  le_mul_exp_of_upperRightDini_le_classical hb hr hba hM hcont
    (init_le_delayWindowSup_zero hcont) hdini

/-- **Mazenc–Malisoff small-delay condition equivalence**: for `0 < a` and `0 < b`,
$b e^{a r} < a \iff r < \frac{1}{a} \log(a / b)$. -/
theorem mazencMalisoff_delay_bound_iff {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (r : ℝ) :
    b * Real.exp (a * r) < a ↔ r < (1 / a) * Real.log (a / b) := by
  have hab : 0 < a / b := div_pos ha hb
  rw [show b * Real.exp (a * r) < a ↔ Real.exp (a * r) < a / b from by
        rw [lt_div_iff₀ hb, mul_comm],
      ← Real.lt_log_iff_exp_lt hab,
      show a * r < Real.log (a / b) ↔ r < (1 / a) * Real.log (a / b) from by
        rw [one_div, inv_mul_eq_div, lt_div_iff₀' ha]]

end HalanayInequalities

/-! ### Part 5: Positive, Delay-Unboundedness, and Sharpness Witnesses -/

section Witnesses

private lemma delayWindowSup_exp_neg (r t : ℝ) (hr : 0 ≤ r) :
    delayWindowSup (fun s ↦ Real.exp (-s)) r t = Real.exp (r - t) := by
  apply le_antisymm
  · exact delayWindowSup_le hr fun s hs ↦ Real.exp_le_exp.mpr (by linarith [hs.1])
  · have hle := le_delayWindowSup (v := fun s ↦ Real.exp (-s)) (t := t)
      (Real.continuous_exp.comp continuous_neg).continuousOn
      (left_mem_Icc.mpr (neg_nonpos.mpr hr))
    simpa [show -(t + -r) = r - t by ring] using hle

/-- **Active positive witness with positive delay `r = log 2`**: for `a = 4`, `b = 1`, `α = 1`,
`β = 1`, and `r = Real.log 2`, `halanayRate 4 1 r 1 = 1 > 0` and `v(t) = exp(-t)` satisfies the
perturbed Halanay inequality with exact equality at `c = 1 ≤ 2 = delayWindowSup v r 0`. -/
theorem halanay_positive_witness :
    let r : ℝ := Real.log 2
    let v : ℝ → ℝ := fun t ↦ Real.exp (-t)
    0 < r ∧ halanayRate 4 1 r 1 = 1 ∧ delayWindowSup v r 0 = 2 ∧
      (∀ t : ℝ, Real.upperRightDini v t =
        ((-4 * v t + 1 * delayWindowSup v r t + 1 * 1 * Real.exp (-1 * t) : ℝ) : EReal)) ∧
      (∀ t : ℝ, 0 ≤ t →
        v t ≤ delayWindowSup v r 0 * Real.exp (-min (halanayRate 4 1 r 1) 1 * t)) := by
  intro r v
  have hr_pos : 0 < r := Real.log_pos (by norm_num)
  have hchar : halanayCharFun 1 r 1 1 = 4 := by
    dsimp [halanayCharFun, r]
    simp only [one_mul, Real.exp_log (by norm_num : (0 : ℝ) < 2)]
    norm_num
  have hrate : halanayRate 4 1 r 1 = 1 := halanayRate_eq_of_eq zero_le_one hr_pos.le hchar
  have hsup : ∀ t : ℝ, delayWindowSup v r t = 2 * Real.exp (-t) := fun t ↦ by
    rw [delayWindowSup_exp_neg r t hr_pos.le, sub_eq_add_neg, Real.exp_add,
      Real.exp_log (by norm_num : (0 : ℝ) < 2)]
  have hsup0 : delayWindowSup v r 0 = 2 := by simpa using hsup 0
  have hdini : ∀ t : ℝ, Real.upperRightDini v t =
      ((-4 * v t + 1 * delayWindowSup v r t + 1 * 1 * Real.exp (-1 * t) : ℝ) : EReal) := by
    intro t
    have hd : HasDerivAt v (-Real.exp (-t)) t := by simpa using (hasDerivAt_id t).neg.exp
    rw [Real.upperRightDini_eq_of_hasDerivAt hd, hsup t]
    congr 1; simp only [v, neg_mul, one_mul]; ring
  refine ⟨hr_pos, hrate, hsup0, hdini, ?_⟩
  exact halanay_perturbed_of_le_initialSup zero_le_one hr_pos.le zero_le_one zero_lt_one
    (by norm_num) (Real.continuous_exp.comp continuous_neg).continuousOn
    (by rw [hsup0]; norm_num) (by rw [hsup0]; norm_num) (fun t _ ↦ (hdini t).le)

/-- **Zero-delay exact-equality witness**: for `a = 3`, `b = 1`, `r = 0`, `α = 1`, `β = 1`,
`v(t) = exp(-t)` achieves exact equality in both the Dini inequality and the decay bound. -/
theorem halanay_zero_delay_tight_witness :
    let v : ℝ → ℝ := fun t ↦ Real.exp (-t)
    halanayRate 3 1 0 1 = 1 ∧
      (∀ t : ℝ, Real.upperRightDini v t =
        ((-3 * v t + 1 * delayWindowSup v 0 t +
          1 * delayWindowSup v 0 0 * Real.exp (-1 * t) : ℝ) : EReal)) ∧
      (∀ t : ℝ, v t = delayWindowSup v 0 0 * Real.exp (-min (halanayRate 3 1 0 1) 1 * t)) := by
  intro v
  have hrate : halanayRate 3 1 0 1 = 1 := by simp; norm_num
  refine ⟨hrate, fun t ↦ ?_, fun t ↦ ?_⟩
  · have hd : HasDerivAt v (-Real.exp (-t)) t := by simpa using (hasDerivAt_id t).neg.exp
    rw [Real.upperRightDini_eq_of_hasDerivAt hd]
    simp only [delayWindowSup_zero_eq, v, neg_zero, Real.exp_zero, mul_one, neg_mul, one_mul]
    congr 1; ring
  · simp [v, hrate]

/-- **Sharpness counterexample at `a = b` (`α = 0`)**: with `a = b = r = 1`, `α = 0`, `v ≡ 1`
satisfies the classical inequality, `halanayRate 1 1 1 0 = 0`, and no `η > 0` gives exponential
decay on `[0, ∞)`. -/
theorem halanay_supercritical_counterexample :
    let v : ℝ → ℝ := fun _ ↦ (1 : ℝ)
    halanayRate 1 1 1 0 = 0 ∧ ContinuousOn v (Set.Ici (-1)) ∧ delayWindowSup v 1 0 = 1 ∧
      (∀ t : ℝ, Real.upperRightDini v t ≤
        ((-1 * v t + 1 * delayWindowSup v 1 t : ℝ) : EReal)) ∧
      (∀ η : ℝ, 0 < η → ¬ ∀ t : ℝ, 0 ≤ t → v t ≤ delayWindowSup v 1 0 * Real.exp (-η * t)) := by
  intro v
  have hrate : halanayRate 1 1 1 0 = 0 := halanayRate_eq_of_eq zero_le_one zero_le_one (by simp)
  have hsup : ∀ t : ℝ, delayWindowSup v 1 t = 1 := fun t ↦ delayWindowSup_const 1 zero_le_one t
  refine ⟨hrate, continuousOn_const, hsup 0, fun t ↦ ?_, fun η hη hbound ↦ ?_⟩
  · rw [Real.upperRightDini_const, hsup t]; simp [v]
  · have h1 := hbound 1 zero_le_one
    rw [hsup 0, one_mul, mul_one] at h1
    linarith [Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hη)]

/-- **Sharpness counterexample at `a = b + α` (`α > 0`)**: with `a = 1`, `b = 0`, `r = 0`,
`α = 1`, `β = 1`, `halanayRate 1 0 0 1 = 0` and `v(t) = (1 + t) * exp(-t)` satisfies exact
equality in the perturbed inequality yet fails `v(t) ≤ 1 * exp(-η * t)` for every `η > 0`. -/
theorem halanay_critical_perturbed_counterexample :
    let v : ℝ → ℝ := fun t ↦ (1 + t) * Real.exp (-t)
    halanayRate 1 0 0 1 = 0 ∧ ContinuousOn v (Set.Ici 0) ∧ delayWindowSup v 0 0 = 1 ∧
      (∀ t : ℝ, Real.upperRightDini v t =
        ((-1 * v t + 0 * delayWindowSup v 0 t +
          1 * delayWindowSup v 0 0 * Real.exp (-1 * t) : ℝ) : EReal)) ∧
      (∀ η : ℝ, 0 < η → ¬ ∀ t : ℝ, 0 ≤ t → v t ≤ delayWindowSup v 0 0 * Real.exp (-η * t)) := by
  intro v
  have hrate : halanayRate 1 0 0 1 = 0 := by simp
  have hsup0 : delayWindowSup v 0 0 = 1 := by simp [v]
  have hcont : ContinuousOn v (Set.Ici 0) :=
    ((continuous_const.add continuous_id).mul
      (Real.continuous_exp.comp continuous_neg)).continuousOn
  refine ⟨hrate, hcont, hsup0, fun t ↦ ?_, fun η hη hbound ↦ ?_⟩
  · have hd1 : HasDerivAt (fun s : ℝ ↦ 1 + s) 1 t := (hasDerivAt_id t).const_add 1
    have hd2 : HasDerivAt (fun s : ℝ ↦ Real.exp (-s)) (-Real.exp (-t)) t := by
      simpa using (hasDerivAt_id t).neg.exp
    have hd : HasDerivAt v (-t * Real.exp (-t)) t := by convert hd1.mul hd2 using 1; ring
    rw [Real.upperRightDini_eq_of_hasDerivAt hd, hsup0]
    congr 1; simp only [v, zero_mul, add_zero, one_mul, neg_mul]; ring
  · rcases le_or_gt 1 η with hge | hlt
    · have h1 := hbound 1 zero_le_one
      rw [hsup0, one_mul, mul_one] at h1; dsimp [v] at h1
      linarith [Real.exp_le_exp.mpr (by linarith : -η ≤ -1), Real.exp_pos (-1)]
    · let t : ℝ := η / 2; have ht_pos : 0 < t := by dsimp [t]; linarith
      have h1 := hbound t ht_pos.le; rw [hsup0, one_mul] at h1; dsimp [v] at h1
      let x : ℝ := (1 - η) * t
      have h1mx_pos : 0 < 1 - x := by dsimp [x, t]; nlinarith
      have hexp_neg : 1 - x ≤ Real.exp (-x) := by
        simpa [sub_eq_add_neg, add_comm] using Real.add_one_le_exp (-x)
      have hprod_le : (1 - x) * Real.exp x ≤ 1 := by
        have hmul := mul_le_mul_of_nonneg_right hexp_neg (Real.exp_pos x).le
        rwa [← Real.exp_add, neg_add_cancel, Real.exp_zero] at hmul
      have hprod_gt : 1 < (1 - x) * (1 + t) := by
        have hsq : 0 < η ^ 2 * (1 + η) / 4 := by positivity
        dsimp [x, t]
        linarith [show (1 - (1 - η) * (η / 2)) * (1 + η / 2) = 1 + η ^ 2 * (1 + η) / 4 by ring]
      have hexp_lt : Real.exp x < 1 + t :=
        lt_of_mul_lt_mul_left (hprod_le.trans_lt hprod_gt) h1mx_pos.le
      have hgt : Real.exp (-η * t) < (1 + t) * Real.exp (-t) := by
        have hmul := mul_lt_mul_of_pos_right hexp_lt (Real.exp_pos (-t))
        rw [← Real.exp_add] at hmul
        rwa [show x + -t = -η * t by dsimp [x]; ring] at hmul
      linarith

/-- **Delay-unboundedness witness**: for `a = 2`, `b = 1`, `α = 1 / 2`, and `r = 100`, the
perturbed Halanay condition `b + α < a` yields `halanayRate > 0`, whereas the Mazenc–Malisoff
small-delay condition `b * exp (a * r) < a` (`r < (1 / a) * log (a / b)`) fails. -/
theorem halanay_large_delay_witness :
    0 < halanayRate 2 1 100 (1 / 2) ∧
      ¬ (1 * Real.exp (2 * 100) < (2 : ℝ)) ∧
      ¬ ((100 : ℝ) < (1 / 2) * Real.log (2 / 1)) := by
  have hexp : (2 : ℝ) ≤ 1 * Real.exp (2 * 100) := by
    linarith [Real.add_one_le_exp (200 : ℝ),
      show 1 * Real.exp (2 * 100) = Real.exp 200 by norm_num]
  have hnot_mm : ¬ (1 * Real.exp (2 * 100) < (2 : ℝ)) := not_lt_of_ge hexp
  refine ⟨halanayRate_pos zero_le_one (by norm_num) (by norm_num), hnot_mm, ?_⟩
  rwa [← mazencMalisoff_delay_bound_iff (by norm_num : (0 : ℝ) < 2) zero_lt_one 100]

/-- **Sharpness witness for the nonnegativity guard `0 ≤ M`**: for `a = 2`, `b = 1`, `r = 1`,
`α = 0`, `M = -1 < 0`, the trajectory `v(t) = -exp(-t)` satisfies `v(s) ≤ -1` on `[-1, 0]` and
`D^+ v(t) = -2 v(t) + delayWindowSup v 1 t`, yet violates `v(1) ≤ (-1) * exp (-λ * 1)`. -/
theorem halanay_neg_bound_counterexample :
    let v : ℝ → ℝ := fun t ↦ -Real.exp (-t)
    ContinuousOn v (Set.Ici (-1)) ∧
      (∀ s ∈ Set.Icc (-1 : ℝ) 0, v s ≤ -1) ∧
      (∀ t : ℝ, Real.upperRightDini v t =
        ((-2 * v t + 1 * delayWindowSup v 1 t : ℝ) : EReal)) ∧
      (-1 : ℝ) * Real.exp (-halanayRate 2 1 1 0 * 1) < v 1 := by
  intro v
  have hsup : ∀ t : ℝ, delayWindowSup v 1 t = v t := fun t ↦ le_antisymm
    (delayWindowSup_le zero_le_one fun s hs ↦ by
      dsimp [v]; linarith [Real.exp_le_exp.mpr (by linarith [hs.2] : -t ≤ -(t + s))])
    (self_le_delayWindowSup zero_le_one (Real.continuous_exp.comp continuous_neg).neg.continuousOn)
  have hrate_lt : halanayRate 2 1 1 0 < 1 := by
    rw [← (strictMono_halanayCharFun zero_le_one zero_le_one 0).lt_iff_lt,
      halanayCharFun_halanayRate zero_le_one zero_le_one]
    dsimp [halanayCharFun]; rw [one_mul, mul_one, add_zero]
    linarith [Real.add_one_le_exp (1 : ℝ)]
  refine ⟨(Real.continuous_exp.comp continuous_neg).neg.continuousOn, fun s hs ↦ ?_,
    fun t ↦ ?_, ?_⟩
  · dsimp [v]; linarith [Real.one_le_exp (by linarith [hs.2] : 0 ≤ -s)]
  · have hd : HasDerivAt v (Real.exp (-t)) t := by
      simpa using (hasDerivAt_id t).fun_neg.exp.fun_neg
    rw [Real.upperRightDini_eq_of_hasDerivAt hd, hsup t]; congr 1; dsimp [v]; ring
  · dsimp [v]
    have hlt := Real.exp_lt_exp.mpr (show -1 < -halanayRate 2 1 1 0 by linarith)
    linarith [show (-1 : ℝ) * Real.exp (-halanayRate 2 1 1 0 * 1) =
      -Real.exp (-halanayRate 2 1 1 0) by simp]

end Witnesses

end ODE
