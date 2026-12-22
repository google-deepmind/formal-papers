/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import TauCeti.Analysis.GradientFlow.Slope

/-!
# Global Descending Slope: Basic Calculus, Truncation Monotonicity, and Critical Sets

For an extended-real energy `φ : X → EReal` on an extended metric space, the *global descending
slope* of `φ` at `x` is

`|∂_G φ|(x) = sup_{y ≠ x} (φ x - φ y)⁺ / d(x, y)`,

the global supremum of the rate of decrease from `x`. Unlike the local metric descending slope
`TauCeti.descendingSlope`, it dominates `descendingSlope φ x` everywhere and is defined purely by
global difference quotients.

## Main declarations

* `VariationalAnalysis.globalDescendingSlope`: the global descending slope
  `⨆ y ≠ x, (φ x - φ y)⁺ / edist x y`.
* `VariationalAnalysis.globalDescendingSlope_def`,
  `VariationalAnalysis.globalDescendingSlope_apply`,
  `VariationalAnalysis.globalDescendingSlope_const`,
  `VariationalAnalysis.globalDescendingSlope_coe`: definitional, constant, and real-valued
  representations.
* `VariationalAnalysis.descendingSlope_le_globalDescendingSlope`: comparison
  `descendingSlope ≤ globalDescendingSlope`.
* `VariationalAnalysis.globalDescendingSlope_le_of_forall_le`,
  `VariationalAnalysis.div_edist_le_globalDescendingSlope`,
  `VariationalAnalysis.le_globalDescendingSlope_of_lt`: upper and lower bounds for the global slope.
* `VariationalAnalysis.globalDescendingSlope_const_mul`,
  `VariationalAnalysis.globalDescendingSlope_coe_mul`,
  `VariationalAnalysis.globalDescendingSlope_add_le`,
  `VariationalAnalysis.globalDescendingSlope_add_coe_le`,
  `VariationalAnalysis.globalDescendingSlope_sub_ge`,
  `VariationalAnalysis.globalDescendingSlope_coe_sub_ge`: positive homogeneity and subadditivity
  calculus.
* `VariationalAnalysis.globalDescendingSlope_min_const_le`,
  `VariationalAnalysis.descendingSlope_min_const_le`: truncation monotonicity under
  `y ↦ min (g y) c`.
* `Isometry.globalDescendingSlope_comp_le`,
  `VariationalAnalysis.globalDescendingSlope_restrict_le`: isometry pullback and subset
  restriction inequalities.
* `VariationalAnalysis.globalDescendingSlope_le_ofReal_iff`: global slope upper bound
  characterization on metric spaces.
* `VariationalAnalysis.globalSlopeCrit`, `VariationalAnalysis.globalSlopeCrit_def`,
  `VariationalAnalysis.mem_globalSlopeCrit_iff`, `VariationalAnalysis.isClosed_globalSlopeCrit`,
  `VariationalAnalysis.lipschitzOnWith_toReal_globalSlopeCrit`: the `ε`-critical set, its closedness
  under lower semicontinuity, and the `ε`-Lipschitz property of `x ↦ (f x).toReal` on
  `globalSlopeCrit f ε`.

## References

* Milen Ivanov, Nadia Zlateva, *Slopes and Moreau-Rockafellar Theorem*, arXiv:2309.03505 (2023)
  (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Filter Set Topology TauCeti
open scoped ENNReal NNReal

namespace VariationalAnalysis

section Helpers

private lemma toENNReal_add_sub_add_le (a b c d : EReal) :
    ((a + b) - (c + d)).toENNReal ≤ (a - c).toENNReal + (b - d).toENNReal := by
  cases a using EReal.rec <;> cases b using EReal.rec <;> cases c using EReal.rec <;>
    cases d using EReal.rec
  case coe.coe.coe.coe a b c d =>
    rw [← EReal.coe_add, ← EReal.coe_add, ← EReal.coe_sub, EReal.real_coe_toENNReal,
      ← EReal.coe_sub, EReal.real_coe_toENNReal, ← EReal.coe_sub, EReal.real_coe_toENNReal,
      show a + b - (c + d) = (a - c) + (b - d) by ring]
    exact ENNReal.ofReal_add_le
  all_goals simp [← EReal.coe_add, ← EReal.coe_sub]

private lemma toENNReal_min_sub_min_le (a b c : EReal) :
    (min a c - min b c).toENNReal ≤ (a - b).toENNReal := by
  rcases le_total a b with hab | hba
  · rw [EReal.toENNReal_of_nonpos (EReal.sub_nonpos.2 (min_le_min_right c hab))]
    exact zero_le
  · rcases le_total a c with hac | hca
    · rw [min_eq_left hac, min_eq_left (hba.trans hac)]
    · rcases le_total b c with hbc | hcb
      · rw [min_eq_right hca, min_eq_left hbc]
        exact EReal.toENNReal_le_toENNReal (EReal.sub_le_sub hca le_rfl)
      · rw [min_eq_right hca, min_eq_right hcb,
          EReal.toENNReal_of_nonpos EReal.sub_self_le_zero]
        exact zero_le

private lemma ereal_coe_mul_sub_coe_mul (c : ℝ) (hc : 0 < c) (a b : EReal) :
    (c : EReal) * a - (c : EReal) * b = (c : EReal) * (a - b) := by
  cases a using EReal.rec <;> cases b using EReal.rec <;>
    simp [EReal.coe_mul_top_of_pos hc, EReal.coe_mul_bot_of_pos hc, ← EReal.coe_mul,
      ← EReal.coe_sub, mul_sub]

end Helpers

section EMetricSpace

variable {X : Type*} [EMetricSpace X] {φ : X → EReal} {x : X}

/-- The *global descending slope* of an extended-real energy `φ : X → EReal` at `x : X`:
the supremum over `y ≠ x` of `(φ x - φ y)⁺ / edist x y` in `ℝ≥0∞`. -/
def globalDescendingSlope (φ : X → EReal) (x : X) : ℝ≥0∞ :=
  ⨆ (y : X) (_ : y ≠ x), (φ x - φ y).toENNReal / edist x y

/-- The defining formula of `VariationalAnalysis.globalDescendingSlope`. -/
theorem globalDescendingSlope_def (φ : X → EReal) :
    globalDescendingSlope φ =
      fun x ↦ ⨆ (y : X) (_ : y ≠ x), (φ x - φ y).toENNReal / edist x y := (rfl)

/-- Pointwise evaluation formula for `VariationalAnalysis.globalDescendingSlope`. -/
@[grind =]
theorem globalDescendingSlope_apply (φ : X → EReal) (x : X) :
    globalDescendingSlope φ x =
      ⨆ (y : X) (_ : y ≠ x), (φ x - φ y).toENNReal / edist x y := (rfl)

/-- The global descending slope of a constant energy vanishes everywhere. -/
@[simp]
theorem globalDescendingSlope_const (c : EReal) (x : X) :
    globalDescendingSlope (fun _ ↦ c) x = 0 := by
  rw [← nonpos_iff_eq_zero, globalDescendingSlope_apply]
  refine iSup₂_le fun _ _ ↦ ?_
  rw [EReal.toENNReal_of_nonpos EReal.sub_self_le_zero, ENNReal.zero_div]

/-- For a real-valued function, the positive part in the global descending slope is
`ENNReal.ofReal (f x - f y)`. -/
theorem globalDescendingSlope_coe (f : X → ℝ) (x : X) :
    globalDescendingSlope (fun y ↦ (f y : EReal)) x =
      ⨆ (y : X) (_ : y ≠ x), ENNReal.ofReal (f x - f y) / edist x y := by
  simp only [globalDescendingSlope_apply, ← EReal.coe_sub, EReal.real_coe_toENNReal]

/-- The local descending slope `TauCeti.descendingSlope` is everywhere bounded above by the global
descending slope `VariationalAnalysis.globalDescendingSlope`. -/
theorem descendingSlope_le_globalDescendingSlope (φ : X → EReal) (x : X) :
    descendingSlope φ x ≤ globalDescendingSlope φ x := by
  refine descendingSlope_le_of_eventually_le ?_
  filter_upwards [nhdsWithin_le_nhds (Metric.eball_mem_nhds x one_pos), self_mem_nhdsWithin]
    with y (hy : edist y x < 1) (hyx : y ≠ x)
  have hd0 : edist x y ≠ 0 := (edist_pos.2 hyx.symm).ne'
  have hdtop : edist x y ≠ ⊤ := (edist_comm x y ▸ hy.trans ENNReal.one_lt_top).ne
  refine (ENNReal.div_le_iff_le_mul (Or.inl hd0) (Or.inl hdtop)).1 ?_
  rw [globalDescendingSlope_apply]
  exact le_iSup_of_le y (le_iSup (fun _ : y ≠ x ↦ (φ x - φ y).toENNReal / edist x y) hyx)

/-- If `(φ x - φ y)⁺ ≤ C * edist x y` for all `y ≠ x`, then `globalDescendingSlope φ x ≤ C`. -/
theorem globalDescendingSlope_le_of_forall_le {C : ℝ≥0∞}
    (h : ∀ y : X, y ≠ x → (φ x - φ y).toENNReal ≤ C * edist x y) :
    globalDescendingSlope φ x ≤ C := by
  rw [globalDescendingSlope_apply]
  exact iSup₂_le fun y hy ↦ ENNReal.div_le_of_le_mul (h y hy)

/-- Every single difference quotient `(φ x - φ y)⁺ / edist x y` (`y ≠ x`) is at most
`globalDescendingSlope φ x`. -/
theorem div_edist_le_globalDescendingSlope {y : X} (hyx : y ≠ x) :
    (φ x - φ y).toENNReal / edist x y ≤ globalDescendingSlope φ x := by
  rw [globalDescendingSlope_apply]
  exact le_iSup_of_le y (le_iSup (fun _ : y ≠ x ↦ (φ x - φ y).toENNReal / edist x y) hyx)

/-- Lower bound on `globalDescendingSlope φ x` from a strict multiplicative gap at `y ≠ x`. -/
theorem le_globalDescendingSlope_of_lt {C : ℝ≥0∞} {y : X} (hyx : y ≠ x)
    (h : C * edist x y < (φ x - φ y).toENNReal) :
    C ≤ globalDescendingSlope φ x := by
  rcases eq_or_ne C 0 with rfl | hC0
  · exact zero_le
  · have hlt_top : C * edist x y < ⊤ := h.trans_le le_top
    have hed_top : edist x y ≠ ⊤ := fun htop ↦ by
      rw [htop, ENNReal.mul_top hC0] at hlt_top
      exact lt_irrefl ⊤ hlt_top
    have hed_pos : edist x y ≠ 0 := (edist_pos.2 hyx.symm).ne'
    exact ((ENNReal.lt_div_iff_mul_lt (Or.inl hed_pos) (Or.inl hed_top)).2 h).le.trans
      (div_edist_le_globalDescendingSlope hyx)

/-- Positive homogeneity of `globalDescendingSlope` for real-valued functions scaled by `c ≥ 0`. -/
theorem globalDescendingSlope_const_mul {c : ℝ} (hc : 0 ≤ c) (f : X → ℝ) (x : X) :
    globalDescendingSlope (fun y ↦ ((c * f y : ℝ) : EReal)) x =
      ENNReal.ofReal c * globalDescendingSlope (fun y ↦ (f y : EReal)) x := by
  rw [globalDescendingSlope_coe, globalDescendingSlope_coe, ENNReal.mul_iSup]
  refine iSup_congr fun y ↦ ?_
  rw [ENNReal.mul_iSup]
  refine iSup_congr fun _ ↦ ?_
  rw [← mul_sub, ENNReal.ofReal_mul hc, mul_div_assoc]

/-- Positive homogeneity of `globalDescendingSlope` for extended-real functions scaled by `c > 0`.
-/
theorem globalDescendingSlope_coe_mul {c : ℝ} (hc : 0 < c) (φ : X → EReal) (x : X) :
    globalDescendingSlope (fun y ↦ (c : EReal) * φ y) x =
      ENNReal.ofReal c * globalDescendingSlope φ x := by
  rw [globalDescendingSlope_apply, globalDescendingSlope_apply, ENNReal.mul_iSup]
  refine iSup_congr fun y ↦ ?_
  rw [ENNReal.mul_iSup]
  refine iSup_congr fun _ ↦ ?_
  rw [ereal_coe_mul_sub_coe_mul c hc, EReal.toENNReal_mul (EReal.coe_nonneg.2 hc.le),
    EReal.real_coe_toENNReal, mul_div_assoc]

/-- Subadditivity of `globalDescendingSlope` for extended-real functions. -/
theorem globalDescendingSlope_add_le (φ ψ : X → EReal) (x : X) :
    globalDescendingSlope (fun y ↦ φ y + ψ y) x ≤
      globalDescendingSlope φ x + globalDescendingSlope ψ x := by
  rw [globalDescendingSlope_apply]
  refine iSup₂_le fun y hyx ↦ ?_
  calc ((φ x + ψ x) - (φ y + ψ y)).toENNReal / edist x y
      ≤ ((φ x - φ y).toENNReal + (ψ x - ψ y).toENNReal) / edist x y :=
        ENNReal.div_le_div_right (toENNReal_add_sub_add_le (φ x) (ψ x) (φ y) (ψ y)) _
    _ = (φ x - φ y).toENNReal / edist x y + (ψ x - ψ y).toENNReal / edist x y :=
        ENNReal.add_div
    _ ≤ globalDescendingSlope φ x + globalDescendingSlope ψ x :=
        add_le_add (div_edist_le_globalDescendingSlope hyx)
          (div_edist_le_globalDescendingSlope hyx)

/-- Subadditivity of `globalDescendingSlope` for real-valued functions. -/
theorem globalDescendingSlope_add_coe_le (f g : X → ℝ) (x : X) :
    globalDescendingSlope (fun y ↦ ((f y + g y : ℝ) : EReal)) x ≤
      globalDescendingSlope (fun y ↦ (f y : EReal)) x +
        globalDescendingSlope (fun y ↦ (g y : EReal)) x := by
  simpa only [EReal.coe_add] using
    globalDescendingSlope_add_le (fun y ↦ (f y : EReal)) (fun y ↦ (g y : EReal)) x

/-- Reverse triangle bound for `globalDescendingSlope` with a real-valued perturbation `g`:
`|∂_G f|(x) ≤ |∂_G (f - g)|(x) + |∂_G g|(x)`. -/
theorem globalDescendingSlope_sub_ge (f : X → EReal) (g : X → ℝ) (x : X) :
    globalDescendingSlope f x ≤
      globalDescendingSlope (fun y ↦ f y - (g y : EReal)) x +
        globalDescendingSlope (fun y ↦ (g y : EReal)) x := by
  have heq : f = fun y ↦ (f y - (g y : EReal)) + (g y : EReal) :=
    funext fun y ↦ EReal.sub_add_cancel.symm
  conv_lhs => rw [heq]
  exact globalDescendingSlope_add_le (fun y ↦ f y - (g y : EReal)) (fun y ↦ (g y : EReal)) x

/-- Reverse triangle bound for `globalDescendingSlope` of real-valued functions. -/
theorem globalDescendingSlope_coe_sub_ge (f g : X → ℝ) (x : X) :
    globalDescendingSlope (fun y ↦ (f y : EReal)) x ≤
      globalDescendingSlope (fun y ↦ ((f y - g y : ℝ) : EReal)) x +
        globalDescendingSlope (fun y ↦ (g y : EReal)) x := by
  simpa only [EReal.coe_sub] using globalDescendingSlope_sub_ge (fun y ↦ (f y : EReal)) g x

/-- Truncating an extended-real energy above by `c : EReal` cannot increase its global descending
slope. -/
theorem globalDescendingSlope_min_const_le (g : X → EReal) (c : EReal) (x : X) :
    globalDescendingSlope (fun y ↦ min (g y) c) x ≤ globalDescendingSlope g x := by
  rw [globalDescendingSlope_apply]
  refine iSup₂_le fun y hyx ↦ ?_
  exact (ENNReal.div_le_div_right (toENNReal_min_sub_min_le (g x) (g y) c) _).trans
    (div_edist_le_globalDescendingSlope hyx)

/-- Truncating an extended-real energy above by `c : EReal` cannot increase its local descending
slope. -/
theorem descendingSlope_min_const_le (g : X → EReal) (c : EReal) (x : X) :
    descendingSlope (fun y ↦ min (g y) c) x ≤ descendingSlope g x := by
  rw [descendingSlope_def, descendingSlope_def]
  exact limsup_le_limsup (Eventually.of_forall fun y ↦
    ENNReal.div_le_div_right (toENNReal_min_sub_min_le (g x) (g y) c) _)

/-- Pulling an energy back along an isometry cannot increase its global descending slope. -/
theorem _root_.Isometry.globalDescendingSlope_comp_le {Y : Type*} [EMetricSpace Y]
    {f : X → Y} (hf : Isometry f) (φ : Y → EReal) (x : X) :
    globalDescendingSlope (φ ∘ f) x ≤ globalDescendingSlope φ (f x) := by
  rw [globalDescendingSlope_apply]
  refine iSup₂_le fun y hyx ↦ ?_
  have hne : f y ≠ f x := hf.injective.ne hyx
  simpa only [Function.comp_apply, hf.edist_eq] using
    div_edist_le_globalDescendingSlope (φ := φ) hne

/-- Restricting an energy to a subset `s ⊆ X` cannot increase its global descending slope. -/
theorem globalDescendingSlope_restrict_le (φ : X → EReal) (s : Set X) {x : X} (hx : x ∈ s) :
    globalDescendingSlope (fun y : s ↦ φ y.val) ⟨x, hx⟩ ≤ globalDescendingSlope φ x :=
  isometry_subtypeVal.globalDescendingSlope_comp_le φ ⟨x, hx⟩

/-- The *global `ε`-critical set* `{x | f x ≠ ⊤ ∧ globalDescendingSlope f x ≤ ENNReal.ofReal ε}`
of an extended-real functional `f : X → EReal`. -/
def globalSlopeCrit (f : X → EReal) (ε : ℝ) : Set X :=
  {x | f x ≠ ⊤ ∧ globalDescendingSlope f x ≤ ENNReal.ofReal ε}

/-- Defining set expression for `VariationalAnalysis.globalSlopeCrit`. -/
theorem globalSlopeCrit_def (f : X → EReal) (ε : ℝ) :
    globalSlopeCrit f ε = {x | f x ≠ ⊤ ∧ globalDescendingSlope f x ≤ ENNReal.ofReal ε} := (rfl)

/-- Membership characterization of `VariationalAnalysis.globalSlopeCrit`. -/
@[simp, grind =]
theorem mem_globalSlopeCrit_iff {f : X → EReal} {ε : ℝ} {x : X} :
    x ∈ globalSlopeCrit f ε ↔ f x ≠ ⊤ ∧ globalDescendingSlope f x ≤ ENNReal.ofReal ε := Iff.rfl

end EMetricSpace

section MetricSpace

variable {X : Type*} [MetricSpace X] {φ : X → EReal} {x : X}

/-- On a metric space, for `0 ≤ ε`, `globalDescendingSlope φ x ≤ ENNReal.ofReal ε` holds if and
only if `φ x ≤ φ y + ε * dist y x` for every `y : X`. -/
theorem globalDescendingSlope_le_ofReal_iff {ε : ℝ} (hε : 0 ≤ ε) :
    globalDescendingSlope φ x ≤ ENNReal.ofReal ε ↔
      ∀ y : X, φ x ≤ φ y + ((ε * dist y x : ℝ) : EReal) := by
  constructor
  · intro hle y
    rcases eq_or_ne y x with rfl | hyx
    · simp
    · have hdiv : (φ x - φ y).toENNReal / edist x y ≤ ENNReal.ofReal ε :=
        (div_edist_le_globalDescendingSlope hyx).trans hle
      have hmul : (φ x - φ y).toENNReal ≤ ENNReal.ofReal (ε * dist y x) := by
        rw [ENNReal.div_le_iff_le_mul (Or.inl (edist_pos.2 hyx.symm).ne')
          (Or.inl (edist_ne_top x y)), edist_dist, dist_comm x y, ← ENNReal.ofReal_mul hε] at hdiv
        exact hdiv
      induction hφx : φ x with
      | bot => exact bot_le
      | top =>
        induction hφy : φ y with
        | top => rw [EReal.top_add_coe]
        | bot =>
          rw [hφx, hφy, EReal.top_sub_bot, EReal.toENNReal_top, top_le_iff] at hmul
          exact (ENNReal.ofReal_ne_top hmul).elim
        | coe b =>
          rw [hφx, hφy, EReal.top_sub_coe, EReal.toENNReal_top, top_le_iff] at hmul
          exact (ENNReal.ofReal_ne_top hmul).elim
      | coe a =>
        induction hφy : φ y with
        | top => rw [EReal.top_add_coe]; exact le_top
        | bot =>
          rw [hφx, hφy, EReal.coe_sub_bot, EReal.toENNReal_top, top_le_iff] at hmul
          exact (ENNReal.ofReal_ne_top hmul).elim
        | coe b =>
          rw [hφx, hφy, ← EReal.coe_sub, EReal.real_coe_toENNReal] at hmul
          rw [← EReal.coe_add, EReal.coe_le_coe_iff]
          by_cases hab : a - b ≤ 0
          · linarith [mul_nonneg hε (dist_nonneg (x := y) (y := x))]
          · have hle' := (ENNReal.ofReal_le_ofReal_iff (mul_nonneg hε dist_nonneg)).1 hmul
            linarith
  · intro hall
    refine globalDescendingSlope_le_of_forall_le fun y _ ↦ ?_
    have hy := hall y
    rw [edist_dist, dist_comm x y, ← ENNReal.ofReal_mul hε]
    induction hφx : φ x with
    | bot => simp
    | top =>
      induction hφy : φ y with
      | top => simp
      | bot => rw [hφx, hφy, EReal.bot_add, top_le_iff] at hy; exact (bot_ne_top hy).elim
      | coe b =>
        rw [hφx, hφy, ← EReal.coe_add, top_le_iff] at hy
        exact (EReal.coe_ne_top _ hy).elim
    | coe a =>
      induction hφy : φ y with
      | top => simp
      | bot => rw [hφx, hφy, EReal.bot_add, le_bot_iff] at hy; exact (EReal.coe_ne_bot _ hy).elim
      | coe b =>
        rw [hφx, hφy, ← EReal.coe_add, EReal.coe_le_coe_iff] at hy
        rw [← EReal.coe_sub, EReal.real_coe_toENNReal]
        exact ENNReal.ofReal_le_ofReal (by linarith)

/-- For a lower semicontinuous energy `f : X → EReal` and `0 ≤ ε`, the global `ε`-critical set
`globalSlopeCrit f ε` is closed in `X`. -/
theorem isClosed_globalSlopeCrit {f : X → EReal} (hlsc : LowerSemicontinuous f)
    {ε : ℝ} (hε : 0 ≤ ε) : IsClosed (globalSlopeCrit f ε) := by
  rw [← closure_subset_iff_isClosed]
  intro x hx
  have hle : ∀ y : X, f x ≤ f y + ((ε * dist y x : ℝ) : EReal) := by
    intro y
    induction hy : f y with
    | top => rw [EReal.top_add_coe]; exact le_top
    | bot =>
      by_contra! hlt
      rw [EReal.bot_add] at hlt
      obtain ⟨t, _, htx⟩ := EReal.lt_iff_exists_real_btwn.1 hlt
      obtain ⟨z, hz_lt, hz_mem⟩ :=
        mem_closure_iff_nhds.1 hx _ ((hlsc.isOpen_preimage t).mem_nhds htx)
      have hz_le := (globalDescendingSlope_le_ofReal_iff hε).1 hz_mem.2 y
      rw [hy, EReal.bot_add] at hz_le
      exact (hz_lt.trans_le hz_le).not_ge bot_le
    | coe r =>
      by_contra! hlt
      rw [← EReal.coe_add] at hlt
      obtain ⟨t, hrt, htx⟩ := EReal.lt_iff_exists_real_btwn.1 hlt
      have hrt' : r + ε * dist y x < t := EReal.coe_lt_coe_iff.1 hrt
      have hV : {z : X | r + ε * dist y z < t} ∈ 𝓝 x :=
        ((continuous_const.add
          (continuous_const.mul (continuous_const.dist continuous_id))).tendsto x)
          (isOpen_Iio.mem_nhds hrt')
      obtain ⟨z, ⟨hz_lt, hz_V⟩, hz_mem⟩ :=
        mem_closure_iff_nhds.1 hx _ (inter_mem ((hlsc.isOpen_preimage t).mem_nhds htx) hV)
      have hz_le := (globalDescendingSlope_le_ofReal_iff hε).1 hz_mem.2 y
      rw [hy, ← EReal.coe_add] at hz_le
      exact (hz_lt.trans_le hz_le).not_ge (EReal.coe_le_coe_iff.2 hz_V.le)
  obtain ⟨y₀, -, hy₀⟩ := mem_closure_iff_nhds.1 hx univ univ_mem
  have hx_ne_top : f x ≠ ⊤ := by
    refine ne_top_of_le_ne_top ?_ (hle y₀)
    rcases eq_or_ne (f y₀) ⊥ with hy₀_bot | hy₀_bot
    · rw [hy₀_bot, EReal.bot_add]; exact bot_ne_top
    · rw [← EReal.coe_toReal hy₀.1 hy₀_bot, ← EReal.coe_add]; exact EReal.coe_ne_top _
  exact ⟨hx_ne_top, (globalDescendingSlope_le_ofReal_iff hε).2 hle⟩

/-- On `globalSlopeCrit f ε` (`0 ≤ ε`), the real representative `x ↦ (f x).toReal` is
`ε`-Lipschitz. -/
theorem lipschitzOnWith_toReal_globalSlopeCrit (f : X → EReal) {ε : ℝ} (hε : 0 ≤ ε) :
    LipschitzOnWith ⟨ε, hε⟩ (fun x ↦ (f x).toReal) (globalSlopeCrit f ε) := by
  refine LipschitzOnWith.of_dist_le_mul fun x hx y hy ↦ ?_
  rw [mem_globalSlopeCrit_iff] at hx hy
  have hxy := (globalDescendingSlope_le_ofReal_iff hε).1 hx.2 y
  have hyx := (globalDescendingSlope_le_ofReal_iff hε).1 hy.2 x
  rw [Real.dist_eq, abs_sub_le_iff]
  change _ ≤ ε * dist x y ∧ _ ≤ ε * dist x y
  rcases eq_or_ne (f x) ⊥ with hxb | hxb
  · rw [hxb, EReal.bot_add, le_bot_iff] at hyx
    rw [hxb, hyx, EReal.toReal_bot, sub_self]
    exact ⟨mul_nonneg hε dist_nonneg, mul_nonneg hε dist_nonneg⟩
  · rcases eq_or_ne (f y) ⊥ with hyb | hyb
    · rw [hyb, EReal.bot_add, le_bot_iff] at hxy
      rw [hxy, hyb, EReal.toReal_bot, sub_self]
      exact ⟨mul_nonneg hε dist_nonneg, mul_nonneg hε dist_nonneg⟩
    · rw [← EReal.coe_toReal hx.1 hxb, ← EReal.coe_toReal hy.1 hyb, ← EReal.coe_add,
        EReal.coe_le_coe_iff] at hxy hyx
      rw [dist_comm y x] at hxy
      exact ⟨by linarith, by linarith⟩

end MetricSpace

end VariationalAnalysis

end

end
