module

public import PaperLib.Probability.OptimalStopping.BrownianOptionalSampling
public import Mathlib.Probability.Process.HittingTime

import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import TauCeti.Probability.Process.HittingTime
import TauCeti.Probability.Process.HittingTime.Countable
import TauCeti.Probability.Process.StoppedValue

/-!
# Brownian Exit and Post-Exit Stopping Times, Almost-Sure Finiteness, and Laplace Transforms

One-sided, two-sided, and two-stage post-exit hitting stopping times for a continuous adapted
process `W : ℝ≥0 → Ω → ℝ` on a raw filtration `ℱ`, together with pathwise boundary specifications,
stopping-time and measurability theorems, almost-sure finiteness, and exact one-sided Laplace
transforms for a filtered pre-Brownian motion `IsFilteredPreBrownianReal ℱ W P`.

## Main declarations

All declarations live in `ProbabilityTheory` (zero proxy structs):

* **Stopping time definitions**:
  `lowerHitTime`, `lowerHitTime_def`, `upperHitTime`, `upperHitTime_def`,
  `exitIntervalTime`, `exitIntervalTime_def`,
  `postUpperLowerHitTime`, `postUpperLowerHitTime_def`, `lowerHitTime_eq_upperHitTime_neg`.
* **Pathwise specifications and bounds**:
  `upperHitTime_spec_of_lt_top`, `lowerHitTime_spec_of_lt_top`,
  `add_le_of_le_upperHitTime`, `le_add_of_le_lowerHitTime`, `exitIntervalTime_bounds_of_le`,
  `upperHitTime_le_postUpperLowerHitTime`, `postUpperLowerHitTime_eq_upperHitTime_of_le`,
  `postUpperLowerHitTime_spec_of_lt_top`, `le_add_of_le_postUpperLowerHitTime`,
  `postUpperLowerHitTime_le_lowerHitTime_of_le`.
* **Raw-filtration stopping-time and measurability properties**:
  `isStoppingTime_upperHitTime`, `isStoppingTime_lowerHitTime`,
  `isStoppingTime_exitIntervalTime`, `isStoppingTime_postUpperLowerHitTime`,
  `measurable_upperHitTime`, `measurable_lowerHitTime`,
  `measurable_exitIntervalTime`, `measurable_postUpperLowerHitTime`.
* **One-sided Laplace transforms and almost-sure finiteness**:
  `integral_indicator_exp_neg_mul_upperHitTime`,
  `ae_upperHitTime_lt_top`, `ae_lowerHitTime_lt_top`, `ae_exitIntervalTime_lt_top`,
  `ae_postUpperLowerHitTime_lt_top`,
  `integral_exp_neg_mul_upperHitTime`, `integral_exp_neg_mul_lowerHitTime`.
* **Non-vacuity witnesses**:
  `upperHitTime_linear_witness`, `postUpperLowerHitTime_tent_witness`.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory Set TauCeti TauCeti.Probability
open scoped ENNReal NNReal Topology

namespace ProbabilityTheory

/-! ### 1. One-Sided, Two-Sided, and Two-Stage Post-Exit Hitting Times -/

section ExitTimes

variable {Ω : Type*}

/-- Lower hitting time `inf {t ≥ 0 : x + W_t ≤ a}` for `a ≤ x`, defined via `-W` hitting `x - a`. -/
def lowerHitTime (W : ℝ≥0 → Ω → ℝ) (x a : ℝ) : Ω → WithTop ℝ≥0 :=
  fun ω ↦ Function.hittingAfter (fun t ↦ -W t ω) (Ici (x - a)) 0

/-- Definitional unfolding of `lowerHitTime`. -/
lemma lowerHitTime_def (W : ℝ≥0 → Ω → ℝ) (x a : ℝ) (ω : Ω) :
    lowerHitTime W x a ω = Function.hittingAfter (fun t ↦ -W t ω) (Ici (x - a)) 0 := rfl

/-- Upper hitting time `inf {t ≥ 0 : x + W_t ≥ b}` for `x ≤ b`, defined via `W` hitting `b - x`. -/
def upperHitTime (W : ℝ≥0 → Ω → ℝ) (x b : ℝ) : Ω → WithTop ℝ≥0 :=
  fun ω ↦ Function.hittingAfter (W · ω) (Ici (b - x)) 0

/-- Definitional unfolding of `upperHitTime`. -/
lemma upperHitTime_def (W : ℝ≥0 → Ω → ℝ) (x b : ℝ) (ω : Ω) :
    upperHitTime W x b ω = Function.hittingAfter (W · ω) (Ici (b - x)) 0 := rfl

/-- Two-sided exit time from `(a, b)`: `min (lowerHitTime W x a ω) (upperHitTime W x b ω)`. -/
def exitIntervalTime (W : ℝ≥0 → Ω → ℝ) (x a b : ℝ) : Ω → WithTop ℝ≥0 :=
  fun ω ↦ min (lowerHitTime W x a ω) (upperHitTime W x b ω)

/-- Definitional unfolding of `exitIntervalTime`. -/
lemma exitIntervalTime_def (W : ℝ≥0 → Ω → ℝ) (x a b : ℝ) (ω : Ω) :
    exitIntervalTime W x a b ω = min (lowerHitTime W x a ω) (upperHitTime W x b ω) := rfl

/-- Two-stage post-exit lower-hitting time `inf {t ≥ upperHitTime W x b : x + W_t ≤ a'}`:
waits until `x + W` first reaches `b`, then stops at the first subsequent time `x + W` reaches
or falls below `a'` (and equals `⊤` if `upperHitTime W x b` is `⊤`). -/
def postUpperLowerHitTime (W : ℝ≥0 → Ω → ℝ) (x b a' : ℝ) : Ω → WithTop ℝ≥0 :=
  fun ω ↦ match upperHitTime W x b ω with
    | (s : ℝ≥0) => Function.hittingAfter (fun t ↦ -W t ω) (Ici (x - a')) s
    | ⊤ => ⊤

/-- Definitional unfolding of `postUpperLowerHitTime`. -/
lemma postUpperLowerHitTime_def (W : ℝ≥0 → Ω → ℝ) (x b a' : ℝ) (ω : Ω) :
    postUpperLowerHitTime W x b a' ω =
      match upperHitTime W x b ω with
      | (s : ℝ≥0) => Function.hittingAfter (fun t ↦ -W t ω) (Ici (x - a')) s
      | ⊤ => ⊤ := rfl

lemma lowerHitTime_eq_upperHitTime_neg (W : ℝ≥0 → Ω → ℝ) (x a : ℝ) :
    lowerHitTime W x a = upperHitTime (fun t ω ↦ -W t ω) (-x) (-a) := by
  ext ω
  rw [lowerHitTime_def, upperHitTime_def]
  have h : -a - -x = x - a := by ring
  rw [h]

@[simp]
theorem upperHitTime_of_le {W : ℝ≥0 → Ω → ℝ} {x b : ℝ} {ω : Ω}
    (h0 : W 0 ω = 0) (hbx : b ≤ x) : upperHitTime W x b ω = 0 := by
  rw [upperHitTime_def]
  exact le_antisymm
    (Function.hittingAfter_le_of_mem le_rfl (by change b - x ≤ W 0 ω; linarith)) bot_le

@[simp]
theorem lowerHitTime_of_le {W : ℝ≥0 → Ω → ℝ} {x a : ℝ} {ω : Ω}
    (h0 : W 0 ω = 0) (hxa : x ≤ a) : lowerHitTime W x a ω = 0 := by
  rw [lowerHitTime_def]
  exact le_antisymm
    (Function.hittingAfter_le_of_mem le_rfl (by change x - a ≤ -W 0 ω; linarith)) bot_le

@[simp]
theorem postUpperLowerHitTime_of_top {W : ℝ≥0 → Ω → ℝ} {x b a' : ℝ} {ω : Ω}
    (h : upperHitTime W x b ω = ⊤) : postUpperLowerHitTime W x b a' ω = ⊤ := by
  rw [postUpperLowerHitTime_def, h]

@[simp]
theorem postUpperLowerHitTime_of_zero {W : ℝ≥0 → Ω → ℝ} {x b a' : ℝ} {ω : Ω}
    (h : upperHitTime W x b ω = 0) :
    postUpperLowerHitTime W x b a' ω = lowerHitTime W x a' ω := by
  rw [postUpperLowerHitTime_def, h]
  rfl

private lemma hittingAfter_Ici_spec_of_lt_top {f : ℝ≥0 → ℝ} {s : ℝ≥0} {c : ℝ}
    (hcont : Continuous f) (hs0 : f s ≤ c)
    (hfin : Function.hittingAfter f (Ici c) s < ⊤) :
    f ((Function.hittingAfter f (Ici c) s).untopD 0) = c ∧
      ∀ t : ℝ≥0, s ≤ t → (t : WithTop ℝ≥0) ≤ Function.hittingAfter f (Ici c) s →
        f t ≤ c := by
  obtain ⟨u, hu_eq, hsu, hu_mem⟩ :=
    isClosed_Ici.exists_hittingAfter_eq_of_isRightContinuous
      (X := fun t (_ : Unit) ↦ f t) (ω := ()) hcont.isRightContinuous hfin.ne
  have huntop : (Function.hittingAfter f (Ici c) s).untopD 0 = u := by rw [hu_eq]; rfl
  have hle_before : ∀ t : ℝ≥0, s ≤ t → t < u → f t < c := fun t hst htu ↦ by
    by_contra hge
    have hhit : Function.hittingAfter f (Ici c) s ≤ t :=
      Function.hittingAfter_le_of_mem hst (not_lt.mp hge)
    exact (WithTop.coe_lt_coe.mpr htu).not_ge (hu_eq ▸ hhit)
  have heq_c : f u = c := by
    rcases eq_or_lt_of_le hsu with rfl | hsu_lt
    · exact le_antisymm hs0 hu_mem
    · refine le_antisymm ?_ hu_mem
      have hlim : Tendsto f (𝓝[<] u) (𝓝 (f u)) :=
        hcont.continuousAt.continuousWithinAt.tendsto
      have hne : (𝓝[<] u).NeBot := nhdsLT_neBot_of_exists_lt ⟨s, hsu_lt⟩
      have hev : ∀ᶠ t in 𝓝[<] u, f t ≤ c := by
        have hgt : ∀ᶠ t in 𝓝[<] u, s < t :=
          nhdsWithin_le_nhds (isOpen_Ioi.mem_nhds hsu_lt)
        filter_upwards [hgt, self_mem_nhdsWithin] with t hst htu
        exact (hle_before t hst.le htu).le
      exact le_of_tendsto hlim hev
  refine ⟨huntop ▸ heq_c, fun t hst ht ↦ ?_⟩
  rw [hu_eq, WithTop.coe_le_coe] at ht
  rcases eq_or_lt_of_le ht with rfl | htu
  · exact heq_c.le
  · exact (hle_before t hst htu).le

private lemma hittingAfter_Ici_le_of_le {f : ℝ≥0 → ℝ} {s : ℝ≥0} {c : ℝ}
    (hcont : Continuous f) (hs0 : f s ≤ c) {t : ℝ≥0} (hst : s ≤ t)
    (ht : (t : WithTop ℝ≥0) ≤ Function.hittingAfter f (Ici c) s) : f t ≤ c := by
  cases hval : Function.hittingAfter f (Ici c) s with
  | top =>
    by_contra hgt
    have hhit : Function.hittingAfter f (Ici c) s ≤ t :=
      Function.hittingAfter_le_of_mem hst (mem_Ici.mpr (not_le.mp hgt).le)
    exact WithTop.not_top_le_coe t (hval ▸ hhit)
  | coe u =>
    exact (hittingAfter_Ici_spec_of_lt_top hcont hs0 (hval ▸ WithTop.coe_lt_top u)).2 t hst ht

/-- On a continuous path with `W 0 ω = 0` and `x ≤ b`, when `upperHitTime W x b ω < ⊤`, we have
`x + W τ ω = b` and `x + W t ω ≤ b` for all `t ≤ τ`. -/
theorem upperHitTime_spec_of_lt_top {W : ℝ≥0 → Ω → ℝ} {ω : Ω} {x b : ℝ}
    (hcont : Continuous (W · ω)) (h0 : W 0 ω = 0) (hxb : x ≤ b)
    (hfin : upperHitTime W x b ω < ⊤) :
    x + W ((upperHitTime W x b ω).untopD 0) ω = b ∧
      ∀ t : ℝ≥0, (t : WithTop ℝ≥0) ≤ upperHitTime W x b ω → x + W t ω ≤ b := by
  rw [upperHitTime_def] at hfin ⊢
  have hspec := hittingAfter_Ici_spec_of_lt_top hcont (show W 0 ω ≤ b - x by linarith) hfin
  exact ⟨by linarith [hspec.1], fun t ht ↦ by linarith [hspec.2 t (zero_le : (0 : ℝ≥0) ≤ t) ht]⟩

/-- On a continuous path with `W 0 ω = 0` and `a ≤ x`, when `lowerHitTime W x a ω < ⊤`, we have
`x + W τ ω = a` and `a ≤ x + W t ω` for all `t ≤ τ`. -/
theorem lowerHitTime_spec_of_lt_top {W : ℝ≥0 → Ω → ℝ} {ω : Ω} {x a : ℝ}
    (hcont : Continuous (W · ω)) (h0 : W 0 ω = 0) (hax : a ≤ x)
    (hfin : lowerHitTime W x a ω < ⊤) :
    x + W ((lowerHitTime W x a ω).untopD 0) ω = a ∧
      ∀ t : ℝ≥0, (t : WithTop ℝ≥0) ≤ lowerHitTime W x a ω → a ≤ x + W t ω := by
  rw [lowerHitTime_def] at hfin ⊢
  have hspec := hittingAfter_Ici_spec_of_lt_top (f := fun t ↦ -W t ω) hcont.neg
    (show -W 0 ω ≤ x - a by linarith) hfin
  exact ⟨by linarith [hspec.1], fun t ht ↦ by linarith [hspec.2 t (zero_le : (0 : ℝ≥0) ≤ t) ht]⟩

/-- Pathwise upper bound `x + W t ω ≤ b` for all `t ≤ upperHitTime W x b ω`
(no finiteness needed). -/
theorem add_le_of_le_upperHitTime {W : ℝ≥0 → Ω → ℝ} {ω : Ω} {x b : ℝ}
    (hcont : Continuous (W · ω)) (h0 : W 0 ω = 0) (hxb : x ≤ b)
    {t : ℝ≥0} (ht : (t : WithTop ℝ≥0) ≤ upperHitTime W x b ω) : x + W t ω ≤ b := by
  rw [upperHitTime_def] at ht
  have := hittingAfter_Ici_le_of_le hcont (show W 0 ω ≤ b - x by linarith)
    (zero_le : (0 : ℝ≥0) ≤ t) ht
  linarith

/-- Pathwise lower bound `a ≤ x + W t ω` for all `t ≤ lowerHitTime W x a ω`
(no finiteness needed). -/
theorem le_add_of_le_lowerHitTime {W : ℝ≥0 → Ω → ℝ} {ω : Ω} {x a : ℝ}
    (hcont : Continuous (W · ω)) (h0 : W 0 ω = 0) (hax : a ≤ x)
    {t : ℝ≥0} (ht : (t : WithTop ℝ≥0) ≤ lowerHitTime W x a ω) : a ≤ x + W t ω := by
  rw [lowerHitTime_def] at ht
  have := hittingAfter_Ici_le_of_le (f := fun t ↦ -W t ω) hcont.neg
    (show -W 0 ω ≤ x - a by linarith) (zero_le : (0 : ℝ≥0) ≤ t) ht
  linarith

/-- Before the two-sided exit time `exitIntervalTime W x a b`, the shifted path remains inside
`[a, b]`. -/
theorem exitIntervalTime_bounds_of_le {W : ℝ≥0 → Ω → ℝ} {ω : Ω} {x a b : ℝ}
    (hcont : Continuous (W · ω)) (h0 : W 0 ω = 0) (hax : a ≤ x) (hxb : x ≤ b)
    {t : ℝ≥0} (ht : (t : WithTop ℝ≥0) ≤ exitIntervalTime W x a b ω) :
    a ≤ x + W t ω ∧ x + W t ω ≤ b :=
  ⟨le_add_of_le_lowerHitTime hcont h0 hax (ht.trans (min_le_left _ _)),
    add_le_of_le_upperHitTime hcont h0 hxb (ht.trans (min_le_right _ _))⟩

/-- `upperHitTime W x b ≤ postUpperLowerHitTime W x b a'` holds pointwise everywhere. -/
theorem upperHitTime_le_postUpperLowerHitTime (W : ℝ≥0 → Ω → ℝ) (x b a' : ℝ) (ω : Ω) :
    upperHitTime W x b ω ≤ postUpperLowerHitTime W x b a' ω := by
  rw [postUpperLowerHitTime_def]
  cases h : upperHitTime W x b ω with
  | top => exact le_rfl
  | coe s => exact Function.start_le_hittingAfter (fun t ↦ -W t ω) (Ici (x - a')) s

/-- If `x ≤ b ≤ a'` and `upperHitTime W x b ω < ⊤`, then the post-exit lower hitting time
stops immediately at `upperHitTime W x b ω`. -/
theorem postUpperLowerHitTime_eq_upperHitTime_of_le {W : ℝ≥0 → Ω → ℝ} {ω : Ω} {x b a' : ℝ}
    (hcont : Continuous (W · ω)) (h0 : W 0 ω = 0) (hxb : x ≤ b) (hba' : b ≤ a')
    (hfin : upperHitTime W x b ω < ⊤) :
    postUpperLowerHitTime W x b a' ω = upperHitTime W x b ω := by
  have hspec := (upperHitTime_spec_of_lt_top hcont h0 hxb hfin).1
  rw [postUpperLowerHitTime_def]
  cases h : upperHitTime W x b ω with
  | top => exact absurd h hfin.ne
  | coe s =>
    have huntop : (upperHitTime W x b ω).untopD 0 = s := by rw [h]; rfl
    rw [huntop] at hspec
    refine le_antisymm ?_ (Function.start_le_hittingAfter (fun t ↦ -W t ω) (Ici (x - a')) s)
    exact Function.hittingAfter_le_of_mem le_rfl (show x - a' ≤ -W s ω by linarith)

/-- On a continuous path with `W 0 ω = 0`, `x ≤ b`, and `a' ≤ b`, whenever
`postUpperLowerHitTime W x b a' ω < ⊤`, the shifted path hits `a'` at the post-exit time and stays
`≥ a'` throughout `[upperHitTime W x b ω, postUpperLowerHitTime W x b a' ω]`. -/
theorem postUpperLowerHitTime_spec_of_lt_top {W : ℝ≥0 → Ω → ℝ} {ω : Ω} {x b a' : ℝ}
    (hcont : Continuous (W · ω)) (h0 : W 0 ω = 0) (hxb : x ≤ b) (ha'b : a' ≤ b)
    (hfin : postUpperLowerHitTime W x b a' ω < ⊤) :
    x + W ((postUpperLowerHitTime W x b a' ω).untopD 0) ω = a' ∧
      ∀ t : ℝ≥0, upperHitTime W x b ω ≤ (t : WithTop ℝ≥0) →
        (t : WithTop ℝ≥0) ≤ postUpperLowerHitTime W x b a' ω → a' ≤ x + W t ω := by
  have hup_lt : upperHitTime W x b ω < ⊤ :=
    (upperHitTime_le_postUpperLowerHitTime W x b a' ω).trans_lt hfin
  have hup_eq := (upperHitTime_spec_of_lt_top hcont h0 hxb hup_lt).1
  rw [postUpperLowerHitTime_def] at hfin ⊢
  cases h : upperHitTime W x b ω with
  | top => exact absurd h hup_lt.ne
  | coe s =>
    rw [h] at hfin
    dsimp only at hfin ⊢
    have huntop : (upperHitTime W x b ω).untopD 0 = s := by rw [h]; rfl
    rw [huntop] at hup_eq
    have hspec := hittingAfter_Ici_spec_of_lt_top (f := fun t ↦ -W t ω) hcont.neg
      (show -W s ω ≤ x - a' by linarith) hfin
    refine ⟨by linarith [hspec.1], fun t hst ht ↦ ?_⟩
    have hst' : s ≤ t := WithTop.coe_le_coe.mp hst
    linarith [hspec.2 t hst' ht]

/-- Pathwise lower bound `a' ≤ x + W t ω` for all `t` between `upperHitTime W x b ω` and
`postUpperLowerHitTime W x b a' ω` (no finiteness assumption on `postUpperLowerHitTime`). -/
theorem le_add_of_le_postUpperLowerHitTime {W : ℝ≥0 → Ω → ℝ} {ω : Ω} {x b a' : ℝ}
    (hcont : Continuous (W · ω)) (h0 : W 0 ω = 0) (hxb : x ≤ b) (ha'b : a' ≤ b)
    {t : ℝ≥0} (hlo : upperHitTime W x b ω ≤ (t : WithTop ℝ≥0))
    (hhi : (t : WithTop ℝ≥0) ≤ postUpperLowerHitTime W x b a' ω) : a' ≤ x + W t ω := by
  have hup_lt : upperHitTime W x b ω < ⊤ := hlo.trans_lt (WithTop.coe_lt_top t)
  have hup_eq := (upperHitTime_spec_of_lt_top hcont h0 hxb hup_lt).1
  rw [postUpperLowerHitTime_def] at hhi
  cases h : upperHitTime W x b ω with
  | top => exact absurd h hup_lt.ne
  | coe s =>
    rw [h] at hlo hhi
    dsimp only at hhi
    have huntop : (upperHitTime W x b ω).untopD 0 = s := by rw [h]; rfl
    rw [huntop] at hup_eq
    have hst : s ≤ t := WithTop.coe_le_coe.mp hlo
    have := hittingAfter_Ici_le_of_le (f := fun t ↦ -W t ω) hcont.neg
      (show -W s ω ≤ x - a' by linarith) hst hhi
    linarith

/-- If `a ≤ a'`, `a ≤ x`, and the path hits `b` before (or at) hitting `a`, then the post-exit
hitting time of `a'` occurs no later than `lowerHitTime W x a`. -/
theorem postUpperLowerHitTime_le_lowerHitTime_of_le {W : ℝ≥0 → Ω → ℝ} {ω : Ω} {x a a' b : ℝ}
    (hcont : Continuous (W · ω)) (h0 : W 0 ω = 0) (hax : a ≤ x) (haa' : a ≤ a')
    (hle : upperHitTime W x b ω ≤ lowerHitTime W x a ω) :
    postUpperLowerHitTime W x b a' ω ≤ lowerHitTime W x a ω := by
  cases hlo : lowerHitTime W x a ω with
  | top => exact le_top
  | coe u =>
    have hlo_lt : lowerHitTime W x a ω < ⊤ := hlo ▸ WithTop.coe_lt_top u
    have hlo_eq := (lowerHitTime_spec_of_lt_top hcont h0 hax hlo_lt).1
    have huntop : (lowerHitTime W x a ω).untopD 0 = u := by rw [hlo]; rfl
    rw [huntop] at hlo_eq
    rw [postUpperLowerHitTime_def]
    cases hup : upperHitTime W x b ω with
    | top =>
      rw [hup, hlo] at hle
      exact False.elim (WithTop.not_top_le_coe u hle)
    | coe s =>
      rw [hup, hlo] at hle
      have hsu : s ≤ u := WithTop.coe_le_coe.mp hle
      exact Function.hittingAfter_le_of_mem hsu (show x - a' ≤ -W u ω by linarith)

end ExitTimes

/-! ### 2. Stopping Times and Measurability on Raw Filtrations -/

section StoppingAndMeasurability

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℝ≥0 mΩ} {W : ℝ≥0 → Ω → ℝ}

/-- `upperHitTime W x b` is an `ℱ`-stopping time for any continuous adapted process `W`. -/
theorem isStoppingTime_upperHitTime (hW : Adapted ℱ W) (hcont : ∀ ω, Continuous (W · ω))
    (x b : ℝ) : IsStoppingTime ℱ (upperHitTime W x b) :=
  hW.isStoppingTime_hittingAfter_of_isClosed hcont isClosed_Ici 0

/-- `lowerHitTime W x a` is an `ℱ`-stopping time for any continuous adapted process `W`. -/
theorem isStoppingTime_lowerHitTime (hW : Adapted ℱ W) (hcont : ∀ ω, Continuous (W · ω))
    (x a : ℝ) : IsStoppingTime ℱ (lowerHitTime W x a) :=
  (show Adapted ℱ (fun t ω ↦ -W t ω) from
    fun t ↦ (hW t).neg).isStoppingTime_hittingAfter_of_isClosed
    (fun ω ↦ (hcont ω).neg) isClosed_Ici 0

/-- `exitIntervalTime W x a b` is an `ℱ`-stopping time for any continuous adapted process `W`. -/
theorem isStoppingTime_exitIntervalTime (hW : Adapted ℱ W) (hcont : ∀ ω, Continuous (W · ω))
    (x a b : ℝ) : IsStoppingTime ℱ (exitIntervalTime W x a b) :=
  (isStoppingTime_lowerHitTime hW hcont x a).min (isStoppingTime_upperHitTime hW hcont x b)

/-- `postUpperLowerHitTime W x b a'` is an `ℱ`-stopping time for any continuous adapted process
`W` on an arbitrary raw filtration `ℱ` (no right-continuity or completeness needed). -/
theorem isStoppingTime_postUpperLowerHitTime (hW : Adapted ℱ W)
    (hcont : ∀ ω, Continuous (W · ω)) (x b a' : ℝ) :
    IsStoppingTime ℱ (postUpperLowerHitTime W x b a') := by
  intro t
  let K : Set (ℝ≥0 × ℝ≥0) := {p | p.1 ≤ p.2 ∧ p.2 ≤ t}
  have hK_closed : IsClosed K :=
    (isClosed_le continuous_fst continuous_snd).inter (isClosed_le continuous_snd continuous_const)
  have hK_sub : K ⊆ Icc (0 : ℝ≥0) t ×ˢ Icc (0 : ℝ≥0) t := fun p hp ↦
    ⟨⟨zero_le, hp.1.trans hp.2⟩, ⟨zero_le, hp.2⟩⟩
  have hK_compact : IsCompact K :=
    (isCompact_Icc.prod isCompact_Icc).of_isClosed_subset hK_closed hK_sub
  have : CompactSpace K := isCompact_iff_compactSpace.mp hK_compact
  have : Nonempty K := ⟨⟨(0, 0), le_rfl, zero_le⟩⟩
  let g : K → Ω → ℝ≥0∞ := fun p ω ↦
    max (ENNReal.ofReal (b - x - W p.val.1 ω)) (ENNReal.ofReal (x - a' + W p.val.2 ω))
  have hg_cont : ∀ ω, Continuous (fun p : K ↦ g p ω) := fun ω ↦
    (ENNReal.continuous_ofReal.comp
      (continuous_const.sub ((hcont ω).comp (continuous_fst.comp continuous_subtypeVal)))).max
      (ENNReal.continuous_ofReal.comp
        (continuous_const.add ((hcont ω).comp (continuous_snd.comp continuous_subtypeVal))))
  have hinf_meas : @Measurable Ω ℝ≥0∞ (ℱ t) _ (fun ω ↦ ⨅ p : K, g p ω) := by
    have hm' : @Measurable Ω ℝ≥0∞ (ℱ t) _ (⨅ p : K, fun ω ↦ g p ω) := by
      apply measurable_iInf_of_upperSemicontinuous
      · intro p
        have hm1 : Measurable[ℱ t] (W p.val.1) :=
          (hW p.val.1).mono (ℱ.mono (p.property.1.trans p.property.2)) le_rfl
        have hm2 : Measurable[ℱ t] (W p.val.2) := (hW p.val.2).mono (ℱ.mono p.property.2) le_rfl
        exact (ENNReal.measurable_ofReal.comp (measurable_const.sub hm1)).max
          (ENNReal.measurable_ofReal.comp (measurable_const.add hm2))
      · exact fun ω ↦ (hg_cont ω).upperSemicontinuous
    convert hm' using 1
    exact funext fun ω ↦ (iInf_apply (f := g) (a := ω)).symm
  convert hinf_meas (measurableSet_singleton 0) using 1
  ext ω
  rw [mem_ofPred_eq, mem_preimage, mem_singleton_iff]
  have hiff_K : postUpperLowerHitTime W x b a' ω ≤ (t : WithTop ℝ≥0) ↔
      ∃ p : K, b - x ≤ W p.val.1 ω ∧ x - a' ≤ -W p.val.2 ω := by
    constructor
    · intro hle
      rw [postUpperLowerHitTime_def] at hle
      cases hup : upperHitTime W x b ω with
      | top => rw [hup] at hle; exact False.elim (WithTop.not_top_le_coe t hle)
      | coe s =>
        rw [hup] at hle
        dsimp only at hle
        obtain ⟨u, hu, hu_mem⟩ :=
          (isClosed_Ici.hittingAfter_le_iff_of_isRightContinuous
            (X := fun t ω ↦ -W t ω) (hcont ω).neg.isRightContinuous).mp hle
        have hup_le : upperHitTime W x b ω ≤ (s : WithTop ℝ≥0) := hup ▸ le_rfl
        rw [upperHitTime_def] at hup_le
        obtain ⟨r, hr, hr_mem⟩ :=
          (isClosed_Ici.hittingAfter_le_iff_of_isRightContinuous
            (hcont ω).isRightContinuous).mp hup_le
        exact ⟨⟨(r, u), hr.2.trans hu.1, hu.2⟩, hr_mem, hu_mem⟩
    · rintro ⟨⟨⟨r, u⟩, hru, hut⟩, hr_mem, hu_mem⟩
      have hup_le : upperHitTime W x b ω ≤ (r : WithTop ℝ≥0) := by
        rw [upperHitTime_def]
        exact Function.hittingAfter_le_of_mem (zero_le : (0 : ℝ≥0) ≤ r) hr_mem
      rw [postUpperLowerHitTime_def]
      cases hup : upperHitTime W x b ω with
      | top =>
        rw [hup] at hup_le
        exact False.elim (WithTop.not_top_le_coe r hup_le)
      | coe s =>
        rw [hup] at hup_le
        have hsu : s ≤ u := (WithTop.coe_le_coe.mp hup_le).trans hru
        exact (Function.hittingAfter_le_of_mem hsu hu_mem).trans (WithTop.coe_le_coe.mpr hut)
  rw [hiff_K]
  constructor
  · rintro ⟨p, hp1, hp2⟩
    refine le_antisymm ((iInf_le (fun q : K ↦ g q ω) p).trans_eq ?_) bot_le
    dsimp only [g]
    have h1 : ENNReal.ofReal (b - x - W p.val.1 ω) = 0 :=
      ENNReal.ofReal_eq_zero.mpr (by linarith)
    have h2 : ENNReal.ofReal (x - a' + W p.val.2 ω) = 0 :=
      ENNReal.ofReal_eq_zero.mpr (by linarith)
    rw [h1, h2, max_self]
  · intro hz
    obtain ⟨p, _, hp_min⟩ := isCompact_univ.exists_isMinOn
      (Set.univ_nonempty : (Set.univ : Set K).Nonempty) (hg_cont ω).continuousOn
    have hgp : g p ω = 0 :=
      le_antisymm ((le_iInf fun q ↦ hp_min (mem_univ q)).trans_eq hz) bot_le
    have h1 : ENNReal.ofReal (b - x - W p.val.1 ω) = 0 :=
      le_antisymm ((le_max_left _ _).trans_eq hgp) bot_le
    have h2 : ENNReal.ofReal (x - a' + W p.val.2 ω) = 0 :=
      le_antisymm ((le_max_right _ _).trans_eq hgp) bot_le
    exact ⟨p, by linarith [ENNReal.ofReal_eq_zero.mp h1],
      by linarith [ENNReal.ofReal_eq_zero.mp h2]⟩

/-- Ambient measurability of `upperHitTime W x b`. -/
theorem measurable_upperHitTime (hW : ∀ t, Measurable (W t)) (hcont : ∀ ω, Continuous (W · ω))
    (x b : ℝ) : Measurable (upperHitTime W x b) :=
  TauCeti.Probability.measurable_hittingAfter_Ici hW hcont (b - x)

/-- Ambient measurability of `lowerHitTime W x a`. -/
theorem measurable_lowerHitTime (hW : ∀ t, Measurable (W t)) (hcont : ∀ ω, Continuous (W · ω))
    (x a : ℝ) : Measurable (lowerHitTime W x a) :=
  TauCeti.Probability.measurable_hittingAfter_Ici (fun t ↦ (hW t).neg)
    (fun ω ↦ (hcont ω).neg) (x - a)

/-- Ambient measurability of `exitIntervalTime W x a b`. -/
theorem measurable_exitIntervalTime (hW : ∀ t, Measurable (W t)) (hcont : ∀ ω, Continuous (W · ω))
    (x a b : ℝ) : Measurable (exitIntervalTime W x a b) :=
  (measurable_lowerHitTime hW hcont x a).min (measurable_upperHitTime hW hcont x b)

/-- Ambient measurability of `postUpperLowerHitTime W x b a'`. -/
theorem measurable_postUpperLowerHitTime (hW : ∀ t, Measurable (W t))
    (hcont : ∀ ω, Continuous (W · ω)) (x b a' : ℝ) :
    Measurable (postUpperLowerHitTime W x b a') := by
  let ℱc : Filtration ℝ≥0 mΩ := ⟨fun _ ↦ mΩ, fun _ _ _ ↦ le_rfl, fun _ ↦ le_rfl⟩
  exact (isStoppingTime_postUpperLowerHitTime (ℱ := ℱc) hW hcont x b a').measurable'

end StoppingAndMeasurability

/-! ### 3. One-Sided Laplace Transforms and Almost-Sure Finiteness -/

section OneSidedLaplace

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℝ≥0 mΩ}
  {W : ℝ≥0 → Ω → ℝ} {P : Measure Ω}

/-- Indicator Laplace transform for `upperHitTime W x b` with `0 < α` and `x ≤ b`:
`E[e^{-α τ_b} 1_{τ_b < ∞}] = e^{-(b - x) √(2α)} = ψ_α(x) / ψ_α(b)`. -/
theorem integral_indicator_exp_neg_mul_upperHitTime
    (hW : IsFilteredPreBrownianReal ℱ W P) (hcont : ∀ ω, Continuous (W · ω))
    (h0 : ∀ ω, W 0 ω = 0) {α : ℝ} (hα : 0 < α) {x b : ℝ} (hxb : x ≤ b) :
    ∫ ω, {ω' | upperHitTime W x b ω' < ⊤}.indicator
        (fun ω' ↦ Real.exp (-α * (((upperHitTime W x b ω').untopD 0 : ℝ≥0) : ℝ))) ω ∂P =
      Real.exp (-(b - x) * Real.sqrt (2 * α)) := by
  have := (hW.hasLaw_eval 0).isProbabilityMeasure
  let τ := upperHitTime W x b
  have hτ_st : IsStoppingTime ℱ τ := isStoppingTime_upperHitTime hW.adapted hcont x b
  let θ : ℝ := Real.sqrt (2 * α)
  have hθ_pos : 0 < θ := Real.sqrt_pos.mpr (by linarith)
  have hZ_eq : ∀ (t : ℝ≥0) (ω : Ω),
      exponentialMartingale θ W t ω = Real.exp (θ * W t ω - α * (t : ℝ)) := fun t ω ↦ by
    rw [exponentialMartingale_def, Real.sq_sqrt (by linarith : 0 ≤ 2 * α)]
    congr 1; ring
  have hZ_cont : ∀ ω, Continuous (exponentialMartingale θ W · ω) := fun ω ↦ by
    simp_rw [hZ_eq]
    exact Real.continuous_exp.comp
      ((continuous_const.mul (hcont ω)).sub (continuous_const.mul NNReal.continuous_coe))
  let fn : ℕ → Ω → ℝ := fun N ω ↦
    stoppedValue (exponentialMartingale θ W) (fun ω' ↦ min (τ ω') ((N : ℝ≥0) : WithTop ℝ≥0)) ω
  have hstep : ∀ N : ℕ, Integrable (fn N) P ∧ ∫ ω, fn N ω ∂P = 1 := fun N ↦ by
    obtain ⟨Z, hZ_int, hZ_bd⟩ :=
      exists_integrable_bound_exponentialMartingale hW hcont θ (N : ℝ≥0)
    have hs := integral_stoppedValue_min_eq_of_dominated
      (hW.martingale_exponentialMartingale θ) hZ_cont hτ_st (N : ℝ≥0) hZ_int hZ_bd
    exact ⟨hs.1, hs.2.trans (hW.integral_exponentialMartingale θ 0)⟩
  have hdom : ∀ N : ℕ, ∀ᵐ ω ∂P, ‖fn N ω‖ ≤ Real.exp (θ * (b - x)) := fun N ↦
    Eventually.of_forall fun ω ↦ by
      rw [Real.norm_eq_abs]
      dsimp only [fn, stoppedValue]
      rw [hZ_eq, abs_of_pos (Real.exp_pos _), Real.exp_le_exp]
      let u : ℝ≥0 := (min (τ ω) ((N : ℝ≥0) : WithTop ℝ≥0)).untopA
      have hu_le : (u : WithTop ℝ≥0) ≤ τ ω := by
        dsimp only [u]
        cases hval : min (τ ω) ((N : ℝ≥0) : WithTop ℝ≥0) with
        | top => exact False.elim (WithTop.not_top_le_coe (N : ℝ≥0) (hval ▸ min_le_right _ _))
        | coe v => exact hval ▸ min_le_left _ _
      have hWu : W u ω ≤ b - x := by
        linarith [add_le_of_le_upperHitTime (hcont ω) (h0 ω) hxb hu_le]
      nlinarith [u.coe_nonneg]
  let g : Ω → ℝ := fun ω ↦ {ω' | τ ω' < ⊤}.indicator
    (fun ω' ↦ Real.exp (θ * (b - x) - α * (((τ ω').untopD 0 : ℝ≥0) : ℝ))) ω
  have hlim : ∀ ω, Tendsto (fun N ↦ fn N ω) atTop (𝓝 (g ω)) := fun ω ↦ by
    cases hval : τ ω with
    | coe u =>
      have hfin : τ ω < ⊤ := hval ▸ WithTop.coe_lt_top u
      have hmem : ω ∈ {ω' | τ ω' < ⊤} := hfin
      have hspec := (upperHitTime_spec_of_lt_top (hcont ω) (h0 ω) hxb hfin).1
      have huntop : (τ ω).untopD 0 = u := by rw [hval]; rfl
      rw [huntop] at hspec
      simp only [g, indicator_of_mem hmem, huntop]
      refine tendsto_atTop_of_eventually_const (i₀ := ⌈(u : ℝ)⌉₊) fun N hN ↦ ?_
      have huN : u ≤ (N : ℝ≥0) :=
        NNReal.coe_le_coe.mp ((Nat.le_ceil _).trans (by exact_mod_cast hN))
      have hmin : min (τ ω) ((N : ℝ≥0) : WithTop ℝ≥0) = (u : WithTop ℝ≥0) := by
        rw [hval, min_eq_left (WithTop.coe_le_coe.mpr huN)]
      dsimp only [fn]
      rw [stoppedValue_of_eq (τ := fun ω' ↦ min (τ ω') ((N : ℝ≥0) : WithTop ℝ≥0)) hmin, hZ_eq,
        show W u ω = b - x by linarith]
    | top =>
      have hnmem : ω ∉ {ω' | τ ω' < ⊤} := fun h ↦ h.ne hval
      simp only [g, indicator_of_notMem hnmem]
      have hfn_eq : (fun N ↦ fn N ω) = fun N : ℕ ↦ Real.exp (θ * W (N : ℝ≥0) ω - α * (N : ℝ)) := by
        ext N
        have hmin : min (τ ω) ((N : ℝ≥0) : WithTop ℝ≥0) = ((N : ℝ≥0) : WithTop ℝ≥0) := by
          rw [hval, min_eq_right le_top]
        dsimp only [fn]
        rw [stoppedValue_of_eq (τ := fun ω' ↦ min (τ ω') ((N : ℝ≥0) : WithTop ℝ≥0)) hmin, hZ_eq,
          NNReal.coe_natCast]
      rw [hfn_eq]
      refine Real.tendsto_exp_atBot.comp ?_
      refine tendsto_atBot_mono (f := fun N : ℕ ↦ θ * (b - x) - α * (N : ℝ)) (fun N ↦ ?_) ?_
      · have hleN : ((N : ℝ≥0) : WithTop ℝ≥0) ≤ upperHitTime W x b ω := by
          change ((N : ℝ≥0) : WithTop ℝ≥0) ≤ τ ω; rw [hval]; exact le_top
        have hWN : W (N : ℝ≥0) ω ≤ b - x := by
          linarith [add_le_of_le_upperHitTime (hcont ω) (h0 ω) hxb hleN]
        nlinarith
      · exact tendsto_const_nhds.add_atBot
          (tendsto_neg_atTop_atBot.comp (tendsto_natCast_atTop_atTop.const_mul_atTop hα))
  have hint_lim := tendsto_integral_of_dominated_convergence (fun _ ↦ Real.exp (θ * (b - x)))
    (fun N ↦ (hstep N).1.aestronglyMeasurable) (integrable_const _) hdom (Eventually.of_forall hlim)
  simp_rw [fun N ↦ (hstep N).2] at hint_lim
  have hg_int : ∫ ω, g ω ∂P = 1 := tendsto_nhds_unique hint_lim tendsto_const_nhds
  have hg_fac : ∀ ω, g ω = Real.exp (θ * (b - x)) *
      {ω' | τ ω' < ⊤}.indicator
        (fun ω' ↦ Real.exp (-α * (((τ ω').untopD 0 : ℝ≥0) : ℝ))) ω := fun ω ↦ by
    dsimp only [g]
    by_cases hω : ω ∈ {ω' | τ ω' < ⊤}
    · rw [indicator_of_mem hω, indicator_of_mem hω, ← Real.exp_add]; ring_nf
    · rw [indicator_of_notMem hω, indicator_of_notMem hω, mul_zero]
  simp_rw [hg_fac] at hg_int
  rw [integral_const_mul] at hg_int
  have hinv := eq_inv_of_mul_eq_one_right hg_int
  rw [hinv, ← Real.exp_neg]
  congr 1; dsimp only [θ]; ring

/-- Almost-sure finiteness of `upperHitTime W x b` for `x ≤ b`. -/
theorem ae_upperHitTime_lt_top (hW : IsFilteredPreBrownianReal ℱ W P)
    (hcont : ∀ ω, Continuous (W · ω)) (h0 : ∀ ω, W 0 ω = 0) {x b : ℝ} (hxb : x ≤ b) :
    ∀ᵐ ω ∂P, upperHitTime W x b ω < ⊤ := by
  have := (hW.hasLaw_eval 0).isProbabilityMeasure
  let τ := upperHitTime W x b
  have hτ_meas : Measurable τ :=
    measurable_upperHitTime (fun t ↦ (hW.adapted t).mono (ℱ.le t) le_rfl) hcont x b
  have hset : MeasurableSet {ω | τ ω < ⊤} := measurableSet_lt hτ_meas measurable_const
  have huntop : Measurable (fun ω ↦ (((τ ω).untopD 0 : ℝ≥0) : ℝ)) :=
    NNReal.continuous_coe.measurable.comp (hτ_meas.untopD 0)
  let seq : ℕ → ℝ := fun n ↦ ((n : ℝ) + 1)⁻¹
  have hseq_pos : ∀ n, 0 < seq n := fun n ↦ by dsimp [seq]; positivity
  have hseq_lim : Tendsto seq atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  let g : ℕ → Ω → ℝ := fun n ω ↦
    {ω' | τ ω' < ⊤}.indicator (fun ω' ↦ Real.exp (-seq n * (((τ ω').untopD 0 : ℝ≥0) : ℝ))) ω
  let g0 : Ω → ℝ := {ω' | τ ω' < ⊤}.indicator (fun _ ↦ (1 : ℝ))
  have hg_meas : ∀ n, AEStronglyMeasurable (g n) P := fun n ↦
    (((Real.continuous_exp.comp (continuous_const.mul continuous_id)).measurable.comp huntop)
      |>.indicator hset).aestronglyMeasurable
  have hg_dom : ∀ n, ∀ᵐ ω ∂P, ‖g n ω‖ ≤ 1 := fun n ↦ Eventually.of_forall fun ω ↦ by
    rw [Real.norm_eq_abs]; dsimp [g]
    by_cases hω : ω ∈ {ω' | τ ω' < ⊤}
    · rw [indicator_of_mem hω, abs_of_pos (Real.exp_pos _), Real.exp_le_one_iff]
      exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (hseq_pos n).le) (NNReal.coe_nonneg _)
    · rw [indicator_of_notMem hω, abs_zero]; exact zero_le_one
  have hg_lim : ∀ ω, Tendsto (fun n ↦ g n ω) atTop (𝓝 (g0 ω)) := fun ω ↦ by
    dsimp [g, g0]
    by_cases hω : ω ∈ {ω' | τ ω' < ⊤}
    · rw [indicator_of_mem hω]; simp_rw [indicator_of_mem hω]
      have h1 : Tendsto (fun n ↦ -seq n * (((τ ω).untopD 0 : ℝ≥0) : ℝ)) atTop (𝓝 0) := by
        simpa using hseq_lim.neg.mul_const (((τ ω).untopD 0 : ℝ≥0) : ℝ)
      simpa only [Real.exp_zero, Function.comp_def] using (Real.continuous_exp.tendsto 0).comp h1
    · rw [indicator_of_notMem hω]; simp_rw [indicator_of_notMem hω]; exact tendsto_const_nhds
  have hint_lim := tendsto_integral_of_dominated_convergence (fun _ ↦ (1 : ℝ))
    hg_meas (integrable_const 1) hg_dom (Eventually.of_forall hg_lim)
  have hg_eq : ∀ n, ∫ ω, g n ω ∂P = Real.exp (-(b - x) * Real.sqrt (2 * seq n)) := fun n ↦
    integral_indicator_exp_neg_mul_upperHitTime hW hcont h0 (hseq_pos n) hxb
  simp_rw [hg_eq] at hint_lim
  have hrhs : Tendsto (fun n ↦ Real.exp (-(b - x) * Real.sqrt (2 * seq n))) atTop (𝓝 1) := by
    have h1 : Tendsto (fun n ↦ -(b - x) * Real.sqrt (2 * seq n)) atTop (𝓝 0) := by
      have h2 := ((hseq_lim.const_mul 2).sqrt).const_mul (-(b - x))
      simpa using h2
    simpa only [Real.exp_zero, Function.comp_def] using (Real.continuous_exp.tendsto 0).comp h1
  have hint_g0 : ∫ ω, g0 ω ∂P = 1 := tendsto_nhds_unique hint_lim hrhs
  rw [integral_indicator_const (1 : ℝ) hset, smul_eq_mul, mul_one] at hint_g0
  have hprob : P {ω | τ ω < ⊤} = 1 := (ENNReal.toReal_eq_one_iff _).mp hint_g0
  exact (mem_ae_iff_prob_eq_one hset).mpr hprob

/-- Almost-sure finiteness of `lowerHitTime W x a` for `a ≤ x`. -/
theorem ae_lowerHitTime_lt_top (hW : IsFilteredPreBrownianReal ℱ W P)
    (hcont : ∀ ω, Continuous (W · ω)) (h0 : ∀ ω, W 0 ω = 0) {a x : ℝ} (hax : a ≤ x) :
    ∀ᵐ ω ∂P, lowerHitTime W x a ω < ⊤ := by
  rw [lowerHitTime_eq_upperHitTime_neg]
  exact ae_upperHitTime_lt_top (isFilteredPreBrownianReal_neg hW) (fun ω ↦ (hcont ω).neg)
    (fun ω ↦ by simp [h0 ω]) (neg_le_neg hax)

/-- Almost-sure finiteness of `exitIntervalTime W x a b` for `a ≤ x`. -/
theorem ae_exitIntervalTime_lt_top (hW : IsFilteredPreBrownianReal ℱ W P)
    (hcont : ∀ ω, Continuous (W · ω)) (h0 : ∀ ω, W 0 ω = 0)
    {a x b : ℝ} (hax : a ≤ x) :
    ∀ᵐ ω ∂P, exitIntervalTime W x a b ω < ⊤ :=
  (ae_lowerHitTime_lt_top hW hcont h0 hax).mono fun _ hω ↦ (min_le_left _ _).trans_lt hω

/-- Almost-sure finiteness of `postUpperLowerHitTime W x b a'` for `x ≤ b` and any `a' : ℝ`:
follows from almost-sure finiteness of `upperHitTime W x b` and unboundedness below of Brownian
sample paths (countable intersection over all negative integer levels `-K`). -/
theorem ae_postUpperLowerHitTime_lt_top (hW : IsFilteredPreBrownianReal ℱ W P)
    (hcont : ∀ ω, Continuous (W · ω)) (h0 : ∀ ω, W 0 ω = 0) {x b : ℝ} (hxb : x ≤ b) (a' : ℝ) :
    ∀ᵐ ω ∂P, postUpperLowerHitTime W x b a' ω < ⊤ := by
  have hup : ∀ᵐ ω ∂P, upperHitTime W x b ω < ⊤ := ae_upperHitTime_lt_top hW hcont h0 hxb
  have hlo_all : ∀ᵐ ω ∂P, ∀ K : ℕ, lowerHitTime W 0 (-(K : ℝ)) ω < ⊤ :=
    ae_all_iff.mpr fun K ↦ ae_lowerHitTime_lt_top hW hcont h0 (neg_nonpos.mpr (Nat.cast_nonneg K))
  filter_upwards [hup, hlo_all] with ω hup_ω hlo_ω
  rw [postUpperLowerHitTime_def]
  cases hval : upperHitTime W x b ω with
  | top => exact absurd hval hup_ω.ne
  | coe s =>
    obtain ⟨t0, _, ht0_max⟩ := isCompact_Icc.exists_isMaxOn
      (nonempty_Icc.mpr (zero_le : (0 : ℝ≥0) ≤ s)) (hcont ω).neg.continuousOn
    let K : ℕ := ⌈max (x - a') (-W t0 ω)⌉₊ + 1
    have hK_gt1 : x - a' < (K : ℝ) := by
      have h1 : x - a' ≤ max (x - a') (-W t0 ω) := le_max_left _ _
      have h2 : max (x - a') (-W t0 ω) ≤ (⌈max (x - a') (-W t0 ω)⌉₊ : ℝ) := Nat.le_ceil _
      push_cast [K]; linarith
    have hK_gt2 : -W t0 ω < (K : ℝ) := by
      have h1 : -W t0 ω ≤ max (x - a') (-W t0 ω) := le_max_right _ _
      have h2 : max (x - a') (-W t0 ω) ≤ (⌈max (x - a') (-W t0 ω)⌉₊ : ℝ) := Nat.le_ceil _
      push_cast [K]; linarith
    have hK_spec := (lowerHitTime_spec_of_lt_top (hcont ω) (h0 ω)
      (neg_nonpos.mpr (Nat.cast_nonneg K)) (hlo_ω K)).1
    let u : ℝ≥0 := (lowerHitTime W 0 (-(K : ℝ)) ω).untopD 0
    have hWu : -W u ω = (K : ℝ) := by dsimp only [u]; linarith
    have hsu : s ≤ u := by
      by_contra hlt
      have hus : u ∈ Icc (0 : ℝ≥0) s := ⟨zero_le, le_of_not_ge hlt⟩
      have hle : -W u ω ≤ -W t0 ω := ht0_max hus
      linarith
    have hhit : Function.hittingAfter (fun t ↦ -W t ω) (Ici (x - a')) s ≤ (u : WithTop ℝ≥0) :=
      Function.hittingAfter_le_of_mem hsu (show x - a' ≤ -W u ω by linarith)
    exact hhit.trans_lt (WithTop.coe_lt_top u)

/-- One-sided upper Laplace transform (un-indicated, using a.s. finiteness):
`E[e^{-α τ_b}] = ψ_α(x) / ψ_α(b) = e^{-(b - x) √(2α)}` for `0 < α` and `x ≤ b`. -/
theorem integral_exp_neg_mul_upperHitTime
    (hW : IsFilteredPreBrownianReal ℱ W P) (hcont : ∀ ω, Continuous (W · ω))
    (h0 : ∀ ω, W 0 ω = 0) {α : ℝ} (hα : 0 < α) {x b : ℝ} (hxb : x ≤ b) :
    ∫ ω, Real.exp (-α * (((upperHitTime W x b ω).untopD 0 : ℝ≥0) : ℝ)) ∂P =
      brownianPsi α x / brownianPsi α b := by
  have hae := ae_upperHitTime_lt_top hW hcont h0 hxb
  have heq : (fun ω ↦ Real.exp (-α * (((upperHitTime W x b ω).untopD 0 : ℝ≥0) : ℝ))) =ᵐ[P]
      {ω' | upperHitTime W x b ω' < ⊤}.indicator
        (fun ω' ↦ Real.exp (-α * (((upperHitTime W x b ω').untopD 0 : ℝ≥0) : ℝ))) :=
    hae.mono fun ω hω ↦ by
      rw [indicator_of_mem (show ω ∈ {ω' | upperHitTime W x b ω' < ⊤} from hω)]
  rw [integral_congr_ae heq, integral_indicator_exp_neg_mul_upperHitTime hW hcont h0 hα hxb,
    brownianPsi_def, brownianPsi_def, ← Real.exp_sub]
  congr 1; ring

/-- One-sided lower Laplace transform:
`E[e^{-α τ_a}] = φ_α(x) / φ_α(a) = e^{-(x - a) √(2α)}` for `0 < α` and `a ≤ x`. -/
theorem integral_exp_neg_mul_lowerHitTime
    (hW : IsFilteredPreBrownianReal ℱ W P) (hcont : ∀ ω, Continuous (W · ω))
    (h0 : ∀ ω, W 0 ω = 0) {α : ℝ} (hα : 0 < α) {a x : ℝ} (hax : a ≤ x) :
    ∫ ω, Real.exp (-α * (((lowerHitTime W x a ω).untopD 0 : ℝ≥0) : ℝ)) ∂P =
      brownianPhi α x / brownianPhi α a := by
  have h := integral_exp_neg_mul_upperHitTime (isFilteredPreBrownianReal_neg hW)
    (fun ω ↦ (hcont ω).neg) (fun ω ↦ by simp [h0 ω]) hα (neg_le_neg hax)
  rw [← lowerHitTime_eq_upperHitTime_neg] at h
  rw [h, brownianPsi_def, brownianPsi_def, brownianPhi_def, brownianPhi_def,
    ← Real.exp_sub, ← Real.exp_sub]
  congr 1; ring

end OneSidedLaplace

/-! ### 4. Non-Vacuity Witnesses -/

section Witnesses

/-- Nontrivial witness for `upperHitTime` on `Ω = Bool`: a unit-slope path hits level `2` at `t = 2`
while the zero path never hits level `2` (`⊤`). -/
theorem upperHitTime_linear_witness :
    upperHitTime (fun (t : ℝ≥0) (b : Bool) ↦ if b then (t : ℝ) else 0) 0 2 true =
        ((2 : ℝ≥0) : WithTop ℝ≥0) ∧
      upperHitTime (fun (t : ℝ≥0) (b : Bool) ↦ if b then (t : ℝ) else 0) 0 2 false = ⊤ := by
  constructor
  · rw [upperHitTime_def]
    refine le_antisymm
      (Function.hittingAfter_le_of_mem (zero_le : (0 : ℝ≥0) ≤ 2) (by norm_num)) ?_
    rw [hittingAfter_eq_iInf]
    refine le_iInf fun t ↦ le_iInf fun ht ↦ ?_
    exact WithTop.coe_le_coe.mpr (by
      have h : (2 : ℝ) ≤ (t : ℝ) := by simpa using ht.2
      exact_mod_cast h)
  · rw [upperHitTime_def, Function.hittingAfter_eq_top_iff]
    intro t _ ht
    simp at ht
    linarith

/-- Nontrivial witness for `postUpperLowerHitTime` on `Ω = Bool`: a tent path `1 - |t - 1|` hits
upper level `1` at `t = 1` and then hits lower level `0` at `t = 2`, while the zero path gives
`⊤`. -/
theorem postUpperLowerHitTime_tent_witness :
    postUpperLowerHitTime (fun (t : ℝ≥0) (b : Bool) ↦ if b then 1 - |(t : ℝ) - 1| else 0)
        0 1 0 true = ((2 : ℝ≥0) : WithTop ℝ≥0) ∧
      postUpperLowerHitTime (fun (t : ℝ≥0) (b : Bool) ↦ if b then 1 - |(t : ℝ) - 1| else 0)
        0 1 0 false = ⊤ := by
  let W : ℝ≥0 → Bool → ℝ := fun t b ↦ if b then 1 - |(t : ℝ) - 1| else 0
  have hup_t : upperHitTime W 0 1 true = ((1 : ℝ≥0) : WithTop ℝ≥0) := by
    rw [upperHitTime_def]
    refine le_antisymm
      (Function.hittingAfter_le_of_mem (zero_le : (0 : ℝ≥0) ≤ 1) (by simp [W])) ?_
    rw [hittingAfter_eq_iInf]
    refine le_iInf fun t ↦ le_iInf fun ht ↦ ?_
    have h1 : 1 ≤ 1 - |(t : ℝ) - 1| := by simpa [W] using ht.2
    have h2 : |(t : ℝ) - 1| = 0 := le_antisymm (by linarith) (abs_nonneg _)
    have h3 : (t : ℝ) = 1 := sub_eq_zero.mp (abs_eq_zero.mp h2)
    exact WithTop.coe_le_coe.mpr (by exact_mod_cast h3.ge)
  have hup_f : upperHitTime W 0 1 false = ⊤ := by
    rw [upperHitTime_def, Function.hittingAfter_eq_top_iff]
    intro t _ ht; simp [W] at ht; linarith
  constructor
  · change postUpperLowerHitTime W 0 1 0 true = ((2 : ℝ≥0) : WithTop ℝ≥0)
    rw [postUpperLowerHitTime_def, hup_t]
    dsimp only
    refine le_antisymm (Function.hittingAfter_le_of_mem (by norm_num : (1 : ℝ≥0) ≤ 2) (by
      simp [W]; norm_num)) ?_
    rw [hittingAfter_eq_iInf (X := fun t b ↦ -W t b)]
    refine le_iInf fun t ↦ le_iInf fun ht ↦ ?_
    have h1 : (0 : ℝ) ≤ -(1 - |(t : ℝ) - 1|) := by simpa [W] using ht.2
    have hge : (1 : ℝ) ≤ (t : ℝ) := by exact_mod_cast ht.1
    rw [abs_of_nonneg (by linarith : 0 ≤ (t : ℝ) - 1)] at h1
    exact WithTop.coe_le_coe.mpr (by exact_mod_cast (by linarith : (2 : ℝ) ≤ (t : ℝ)))
  · change postUpperLowerHitTime W 0 1 0 false = ⊤
    rw [postUpperLowerHitTime_def, hup_f]

end Witnesses

end ProbabilityTheory
