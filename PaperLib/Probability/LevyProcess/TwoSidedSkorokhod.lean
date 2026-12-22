module

public import Mathlib.Topology.EMetricSpace.BoundedVariation

import Mathlib.Analysis.BoundedVariation
import TauCeti.Topology.EMetricSpace.BoundedVariation

/-!
# Two-Sided Skorokhod Reflection on `[a, b]`

Explicit Kruk–Lehoczky–Ramanan–Shreve (2007) two-sided Skorokhod shift and reflection maps on a
closed interval `[a, b]`, supremum-norm stability, semigroup restart laws, continuity, local
monotonicity, and bounded variation, formalized under standard Lean axioms.

## Main declarations

- Explicit Kruk–Lehoczky–Ramanan–Shreve map and bounds: `twoSidedSkorokhodShift`,
  `twoSidedSkorokhodReflect`, `twoSidedSkorokhodShift_def`, `twoSidedSkorokhodShift_apply`,
  `twoSidedSkorokhodReflect_def`, `twoSidedSkorokhodReflect_apply`,
  `twoSidedSkorokhodShift_zero_eq`, `twoSidedSkorokhodReflect_zero_eq`,
  `twoSidedSkorokhodShift_zero`, `twoSidedSkorokhodReflect_zero`,
  `twoSidedSkorokhodShift_eq_of_eqOn`, `twoSidedSkorokhodReflect_eq_of_eqOn`,
  `twoSidedSkorokhodReflect_mem_Icc`.
- Stability, semigroup restart, continuity, local monotonicity, and bounded variation:
  `abs_twoSidedSkorokhodShift_sub_le`, `abs_twoSidedSkorokhodReflect_sub_le`,
  `twoSidedSkorokhodShift_add`, `twoSidedSkorokhodReflect_add`,
  `abs_twoSidedSkorokhodShift_sub_le_of_osc`, `continuousOn_twoSidedSkorokhodShift`,
  `continuousOn_twoSidedSkorokhodReflect`, `monotoneOn_twoSidedSkorokhodShift_of_gt`,
  `antitoneOn_twoSidedSkorokhodShift_of_lt`, `twoSidedSkorokhodShift_eq_of_Icc`,
  `twoSidedSkorokhodReflect_lt_of_osc`, `lt_twoSidedSkorokhodReflect_of_osc`,
  `monotoneOn_or_antitoneOn_twoSidedSkorokhodShift_of_osc`,
  `boundedVariationOn_twoSidedSkorokhodShift`.

## References

* Bowen Xie, Yijin Gao, *Joint Pricing and Innovation Control in Regulated Recycling-Rate
  Diffusion*, arXiv:2604.01402 (2026) (source licensed under CC BY 4.0).
-/

@[expose] public section

noncomputable section

open Filter Finset Function MeasureTheory Set Topology
open scoped ENNReal NNReal

namespace ProbabilityTheory

/-! ### 1. Explicit Kruk–Lehoczky–Ramanan–Shreve Two-Sided Skorokhod Map -/

section KLRSDefinition

/-- Kruk–Lehoczky–Ramanan–Shreve (2007) two-sided Skorokhod shift `Ξ(t) = U(t) - L(t)` on
`[a, b]`:
`max (min (max (x 0 - b) 0) (inf_{u ∈ [0, t]} (x u - a)))`
`    (sup_{s ∈ [0, t]} min (x s - b) (inf_{u ∈ [s, t]} (x u - a)))`. -/
def twoSidedSkorokhodShift (a b : ℝ) (x : ℝ → ℝ) (t : ℝ) : ℝ :=
  max (min (max (x 0 - b) 0) (sInf ((fun u ↦ x u - a) '' Icc 0 t)))
    (sSup ((fun s ↦ min (x s - b) (sInf ((fun u ↦ x u - a) '' Icc s t))) '' Icc 0 t))

/-- Function-level definitional identity for `twoSidedSkorokhodShift`. -/
lemma twoSidedSkorokhodShift_def (a b : ℝ) (x : ℝ → ℝ) :
    twoSidedSkorokhodShift a b x = fun t ↦
      max (min (max (x 0 - b) 0) (sInf ((fun u ↦ x u - a) '' Icc 0 t)))
        (sSup ((fun s ↦ min (x s - b) (sInf ((fun u ↦ x u - a) '' Icc s t))) '' Icc 0 t)) := rfl

/-- Pointwise evaluation formula for `twoSidedSkorokhodShift`. -/
@[simp, grind =]
lemma twoSidedSkorokhodShift_apply (a b : ℝ) (x : ℝ → ℝ) (t : ℝ) :
    twoSidedSkorokhodShift a b x t =
      max (min (max (x 0 - b) 0) (sInf ((fun u ↦ x u - a) '' Icc 0 t)))
        (sSup ((fun s ↦ min (x s - b) (sInf ((fun u ↦ x u - a) '' Icc s t))) '' Icc 0 t)) := rfl

/-- Two-sided Skorokhod reflection `Γ(t) = x(t) - Ξ(t)` on `[a, b]`. -/
def twoSidedSkorokhodReflect (a b : ℝ) (x : ℝ → ℝ) (t : ℝ) : ℝ :=
  x t - twoSidedSkorokhodShift a b x t

/-- Function-level definitional identity for `twoSidedSkorokhodReflect`. -/
lemma twoSidedSkorokhodReflect_def (a b : ℝ) (x : ℝ → ℝ) :
    twoSidedSkorokhodReflect a b x = fun t ↦ x t - twoSidedSkorokhodShift a b x t := rfl

/-- Pointwise evaluation formula for `twoSidedSkorokhodReflect`. -/
@[simp, grind =]
lemma twoSidedSkorokhodReflect_apply (a b : ℝ) (x : ℝ → ℝ) (t : ℝ) :
    twoSidedSkorokhodReflect a b x t = x t - twoSidedSkorokhodShift a b x t := rfl

private lemma bddBelow_sub_const_Icc {x : ℝ → ℝ} {s t : ℝ} (a : ℝ)
    (hb : BddBelow (x '' Icc 0 t)) (hs : 0 ≤ s) :
    BddBelow ((fun u ↦ x u - a) '' Icc s t) := by
  obtain ⟨m, hm⟩ := hb
  exact ⟨m - a, fun _ ⟨u, hu, h⟩ ↦ h ▸ sub_le_sub_right (hm ⟨u, ⟨hs.trans hu.1, hu.2⟩, rfl⟩) a⟩

private lemma bddAbove_klrs_inner {x : ℝ → ℝ} {t : ℝ} (a b : ℝ)
    (hb : BddAbove (x '' Icc 0 t)) :
    BddAbove ((fun s ↦ min (x s - b) (sInf ((fun u ↦ x u - a) '' Icc s t))) '' Icc 0 t) := by
  obtain ⟨M, hM⟩ := hb
  refine ⟨M - b, fun _ ⟨s, hs, h⟩ ↦ h ▸ ?_⟩
  exact (min_le_left _ _).trans (sub_le_sub_right (hM ⟨s, hs, rfl⟩) b)

private lemma bddBelow_klrs_inner {x : ℝ → ℝ} {t : ℝ} (a b : ℝ)
    (hb : BddBelow (x '' Icc 0 t)) :
    BddBelow ((fun s ↦ min (x s - b) (sInf ((fun u ↦ x u - a) '' Icc s t))) '' Icc 0 t) := by
  obtain ⟨m, hm⟩ := hb
  refine ⟨min (m - b) (m - a), fun _ ⟨s, hs, h⟩ ↦ h ▸ le_min ?_ ?_⟩
  · exact (min_le_left _ _).trans (sub_le_sub_right (hm ⟨s, hs, rfl⟩) b)
  · refine (min_le_right _ _).trans (le_csInf ((Set.nonempty_Icc.mpr hs.2).image _) ?_)
    rintro _ ⟨u, hu, rfl⟩
    exact sub_le_sub_right (hm ⟨u, ⟨hs.1.trans hu.1, hu.2⟩, rfl⟩) a

/-- Value of `twoSidedSkorokhodShift` at `t = 0` when `a ≤ b`: `Ξ(0) = x(0) - clamp(x(0), a, b)`. -/
theorem twoSidedSkorokhodShift_zero_eq {a b : ℝ} (hab : a ≤ b) (x : ℝ → ℝ) :
    twoSidedSkorokhodShift a b x 0 = x 0 - max a (min (x 0) b) := by
  rw [twoSidedSkorokhodShift_apply, Set.Icc_self, image_singleton, csInf_singleton,
    image_singleton, Set.Icc_self, image_singleton, csInf_singleton, csSup_singleton]
  rcases le_total (x 0) a with hxa | hax
  · rw [min_eq_left (hxa.trans hab), max_eq_left hxa,
      max_eq_right (by linarith : x 0 - b ≤ 0),
      min_eq_right (by linarith : x 0 - a ≤ 0),
      min_eq_left (by linarith : x 0 - b ≤ x 0 - a),
      max_eq_left (by linarith : x 0 - b ≤ x 0 - a)]
  · rcases le_total (x 0) b with hxb | hbx
    · rw [min_eq_left hxb, max_eq_right hax,
        max_eq_right (by linarith : x 0 - b ≤ 0),
        min_eq_left (by linarith : 0 ≤ x 0 - a),
        min_eq_left (by linarith : x 0 - b ≤ x 0 - a),
        max_eq_left (by linarith : x 0 - b ≤ 0)]; ring
    · rw [min_eq_right hbx, max_eq_right hab,
        max_eq_left (by linarith : 0 ≤ x 0 - b),
        min_eq_left (by linarith : x 0 - b ≤ x 0 - a),
        max_self]

/-- Value of `twoSidedSkorokhodReflect` at `t = 0` when `a ≤ b`: `Γ(0) = max a (min (x 0) b)`. -/
theorem twoSidedSkorokhodReflect_zero_eq {a b : ℝ} (hab : a ≤ b) (x : ℝ → ℝ) :
    twoSidedSkorokhodReflect a b x 0 = max a (min (x 0) b) := by
  rw [twoSidedSkorokhodReflect_apply, twoSidedSkorokhodShift_zero_eq hab x]; ring

/-- At `t = 0`, if `x 0 ∈ Icc a b`, then `twoSidedSkorokhodShift a b x 0 = 0`. -/
@[grind =]
theorem twoSidedSkorokhodShift_zero {a b : ℝ} {x : ℝ → ℝ} (hx0 : x 0 ∈ Icc a b) :
    twoSidedSkorokhodShift a b x 0 = 0 := by
  rw [twoSidedSkorokhodShift_zero_eq (hx0.1.trans hx0.2) x, min_eq_left hx0.2, max_eq_right hx0.1,
    sub_self]

/-- At `t = 0`, if `x 0 ∈ Icc a b`, then `twoSidedSkorokhodReflect a b x 0 = x 0`. -/
@[grind =]
theorem twoSidedSkorokhodReflect_zero {a b : ℝ} {x : ℝ → ℝ} (hx0 : x 0 ∈ Icc a b) :
    twoSidedSkorokhodReflect a b x 0 = x 0 := by
  rw [twoSidedSkorokhodReflect_apply, twoSidedSkorokhodShift_zero hx0, sub_zero]

/-- Causality of `twoSidedSkorokhodShift`: agreement of paths on `[0, t]` gives identical shift. -/
theorem twoSidedSkorokhodShift_eq_of_eqOn (a b : ℝ) {x₁ x₂ : ℝ → ℝ} {t : ℝ}
    (heq : EqOn x₁ x₂ (Icc 0 t)) :
    twoSidedSkorokhodShift a b x₁ t = twoSidedSkorokhodShift a b x₂ t := by
  by_cases ht : 0 ≤ t
  · have h0 : x₁ 0 = x₂ 0 := heq (left_mem_Icc.mpr ht)
    have hinf : EqOn (fun u ↦ x₁ u - a) (fun u ↦ x₂ u - a) (Icc 0 t) :=
      fun u hu ↦ by dsimp only; rw [heq hu]
    have hsup : EqOn (fun s ↦ min (x₁ s - b) (sInf ((fun u ↦ x₁ u - a) '' Icc s t)))
        (fun s ↦ min (x₂ s - b) (sInf ((fun u ↦ x₂ u - a) '' Icc s t))) (Icc 0 t) := by
      intro s hs
      have hs_eq : EqOn (fun u ↦ x₁ u - a) (fun u ↦ x₂ u - a) (Icc s t) :=
        fun u hu ↦ by dsimp only; rw [heq ⟨hs.1.trans hu.1, hu.2⟩]
      dsimp only; rw [heq hs, hs_eq.image_eq]
    rw [twoSidedSkorokhodShift_apply, twoSidedSkorokhodShift_apply, h0, hinf.image_eq,
      hsup.image_eq]
  · simp [twoSidedSkorokhodShift_apply, Icc_eq_empty ht]

/-- Causality of `twoSidedSkorokhodReflect`: agreement of paths on `[0, t]` (`t ≥ 0`) gives
identical reflection. -/
theorem twoSidedSkorokhodReflect_eq_of_eqOn (a b : ℝ) {x₁ x₂ : ℝ → ℝ} {t : ℝ} (ht : 0 ≤ t)
    (heq : EqOn x₁ x₂ (Icc 0 t)) :
    twoSidedSkorokhodReflect a b x₁ t = twoSidedSkorokhodReflect a b x₂ t := by
  rw [twoSidedSkorokhodReflect_apply, twoSidedSkorokhodReflect_apply,
    heq (right_mem_Icc.mpr ht), twoSidedSkorokhodShift_eq_of_eqOn a b heq]

/-- Bounds for `twoSidedSkorokhodReflect`: when `a ≤ b`, `0 ≤ t`, and `x` is bounded on `[0, t]`,
`twoSidedSkorokhodReflect a b x t ∈ Icc a b`. -/
theorem twoSidedSkorokhodReflect_mem_Icc {a b : ℝ} (hab : a ≤ b) {x : ℝ → ℝ} {t : ℝ}
    (ht : 0 ≤ t) (hbdd : Bornology.IsBounded (x '' Icc 0 t)) :
    twoSidedSkorokhodReflect a b x t ∈ Icc a b := by
  have hb_below := hbdd.bddBelow
  have hb_above := hbdd.bddAbove
  have hsup_bdd := bddAbove_klrs_inner a b hb_above
  rw [twoSidedSkorokhodReflect_apply, twoSidedSkorokhodShift_apply]
  refine ⟨?_, ?_⟩
  · have h_le_inf0 : sInf ((fun u ↦ x u - a) '' Icc 0 t) ≤ x t - a :=
      csInf_le (bddBelow_sub_const_Icc a hb_below le_rfl) ⟨t, right_mem_Icc.mpr ht, rfl⟩
    have h_first : min (max (x 0 - b) 0) (sInf ((fun u ↦ x u - a) '' Icc 0 t)) ≤ x t - a :=
      (min_le_right _ _).trans h_le_inf0
    have h_sup : sSup ((fun s ↦ min (x s - b)
        (sInf ((fun u ↦ x u - a) '' Icc s t))) '' Icc 0 t) ≤ x t - a :=
      csSup_le ((Set.nonempty_Icc.mpr ht).image _) fun _ ⟨s, hs, h⟩ ↦ h ▸
        (min_le_right _ _).trans (csInf_le (bddBelow_sub_const_Icc a hb_below hs.1)
          ⟨t, right_mem_Icc.mpr hs.2, rfl⟩)
    linarith [max_le h_first h_sup]
  · have h_self : min (x t - b) (sInf ((fun u ↦ x u - a) '' Icc t t)) ≤
        sSup ((fun s ↦ min (x s - b) (sInf ((fun u ↦ x u - a) '' Icc s t))) '' Icc 0 t) :=
      le_csSup hsup_bdd ⟨t, right_mem_Icc.mpr ht, rfl⟩
    rw [Set.Icc_self, image_singleton, csInf_singleton,
      min_eq_left (by linarith : x t - b ≤ x t - a)] at h_self
    linarith [le_max_right (min (max (x 0 - b) 0) (sInf ((fun u ↦ x u - a) '' Icc 0 t)))
      (sSup ((fun s ↦ min (x s - b) (sInf ((fun u ↦ x u - a) '' Icc s t))) '' Icc 0 t))]

end KLRSDefinition

/-! ### 2. Stability, Semigroup Restart Law, Continuity, Local Monotonicity, and BV -/

section StabilityAndSemigroup

private lemma abs_min_sub_min_le (a₁ b₁ a₂ b₂ : ℝ) :
    |min a₁ b₁ - min a₂ b₂| ≤ max |a₁ - a₂| |b₁ - b₂| := by
  refine abs_le.mpr ⟨?_, ?_⟩ <;>
    linarith [min_le_left a₁ b₁, min_le_right a₁ b₁, min_le_left a₂ b₂, min_le_right a₂ b₂,
      le_max_left |a₁ - a₂| |b₁ - b₂|, le_max_right |a₁ - a₂| |b₁ - b₂|,
      abs_le.mp (le_rfl : |a₁ - a₂| ≤ |a₁ - a₂|),
      abs_le.mp (le_rfl : |b₁ - b₂| ≤ |b₁ - b₂|),
      le_min (by linarith [min_le_left a₂ b₂, (abs_le.mp (le_rfl : |a₁ - a₂| ≤ |a₁ - a₂|)).1,
          le_max_left |a₁ - a₂| |b₁ - b₂|] :
          min a₂ b₂ - max |a₁ - a₂| |b₁ - b₂| ≤ a₁)
        (by linarith [min_le_right a₂ b₂, (abs_le.mp (le_rfl : |b₁ - b₂| ≤ |b₁ - b₂|)).1,
          le_max_right |a₁ - a₂| |b₁ - b₂|] :
          min a₂ b₂ - max |a₁ - a₂| |b₁ - b₂| ≤ b₁),
      le_min (by linarith [min_le_left a₁ b₁, (abs_le.mp (le_rfl : |a₁ - a₂| ≤ |a₁ - a₂|)).2,
          le_max_left |a₁ - a₂| |b₁ - b₂|] :
          min a₁ b₁ - max |a₁ - a₂| |b₁ - b₂| ≤ a₂)
        (by linarith [min_le_right a₁ b₁, (abs_le.mp (le_rfl : |b₁ - b₂| ≤ |b₁ - b₂|)).2,
          le_max_right |a₁ - a₂| |b₁ - b₂|] :
          min a₁ b₁ - max |a₁ - a₂| |b₁ - b₂| ≤ b₂)]

private lemma abs_max_sub_max_le' (a₁ b₁ a₂ b₂ : ℝ) :
    |max a₁ b₁ - max a₂ b₂| ≤ max |a₁ - a₂| |b₁ - b₂| := by
  have ha := abs_le.mp (le_rfl : |a₁ - a₂| ≤ |a₁ - a₂|)
  have hb := abs_le.mp (le_rfl : |b₁ - b₂| ≤ |b₁ - b₂|)
  refine abs_le.mpr ⟨?_, ?_⟩
  · have : max a₂ b₂ ≤ max a₁ b₁ + max |a₁ - a₂| |b₁ - b₂| :=
      max_le (by linarith [le_max_left a₁ b₁, le_max_left |a₁ - a₂| |b₁ - b₂|])
        (by linarith [le_max_right a₁ b₁, le_max_right |a₁ - a₂| |b₁ - b₂|])
    linarith
  · have : max a₁ b₁ ≤ max a₂ b₂ + max |a₁ - a₂| |b₁ - b₂| :=
      max_le (by linarith [le_max_left a₂ b₂, le_max_left |a₁ - a₂| |b₁ - b₂|])
        (by linarith [le_max_right a₂ b₂, le_max_right |a₁ - a₂| |b₁ - b₂|])
    linarith

private lemma abs_sInf_Icc_sub_le {f₁ f₂ : ℝ → ℝ} {s t δ : ℝ} (hst : s ≤ t)
    (hb₁ : BddBelow (f₁ '' Icc s t)) (hb₂ : BddBelow (f₂ '' Icc s t))
    (hf : ∀ u ∈ Icc s t, |f₁ u - f₂ u| ≤ δ) :
    |sInf (f₁ '' Icc s t) - sInf (f₂ '' Icc s t)| ≤ δ := by
  have hm₁ : sInf (f₂ '' Icc s t) - δ ≤ sInf (f₁ '' Icc s t) :=
    le_csInf ((Set.nonempty_Icc.mpr hst).image f₁) fun _ ⟨u, hu, h⟩ ↦
      h ▸ by linarith [(abs_le.mp (hf u hu)).1, csInf_le hb₂ ⟨u, hu, rfl⟩]
  have hm₂ : sInf (f₁ '' Icc s t) - δ ≤ sInf (f₂ '' Icc s t) :=
    le_csInf ((Set.nonempty_Icc.mpr hst).image f₂) fun _ ⟨u, hu, h⟩ ↦
      h ▸ by linarith [(abs_le.mp (hf u hu)).2, csInf_le hb₁ ⟨u, hu, rfl⟩]
  exact abs_le.mpr ⟨by linarith, by linarith⟩

private lemma abs_sSup_Icc_sub_le {f₁ f₂ : ℝ → ℝ} {s t δ : ℝ} (hst : s ≤ t)
    (hb₁ : BddAbove (f₁ '' Icc s t)) (hb₂ : BddAbove (f₂ '' Icc s t))
    (hf : ∀ u ∈ Icc s t, |f₁ u - f₂ u| ≤ δ) :
    |sSup (f₁ '' Icc s t) - sSup (f₂ '' Icc s t)| ≤ δ := by
  have hm₁ : sSup (f₁ '' Icc s t) ≤ sSup (f₂ '' Icc s t) + δ :=
    csSup_le ((Set.nonempty_Icc.mpr hst).image f₁) fun _ ⟨u, hu, h⟩ ↦
      h ▸ by linarith [(abs_le.mp (hf u hu)).2, le_csSup hb₂ ⟨u, hu, rfl⟩]
  have hm₂ : sSup (f₂ '' Icc s t) ≤ sSup (f₁ '' Icc s t) + δ :=
    csSup_le ((Set.nonempty_Icc.mpr hst).image f₂) fun _ ⟨u, hu, h⟩ ↦
      h ▸ by linarith [(abs_le.mp (hf u hu)).1, le_csSup hb₁ ⟨u, hu, rfl⟩]
  exact abs_le.mpr ⟨by linarith, by linarith⟩

/-- Sharp `1`-Lipschitz sup-norm stability of `twoSidedSkorokhodShift` on `[0, t]`. -/
theorem abs_twoSidedSkorokhodShift_sub_le (a b : ℝ) {x₁ x₂ : ℝ → ℝ} {t δ : ℝ} (ht : 0 ≤ t)
    (hb₁ : Bornology.IsBounded (x₁ '' Icc 0 t)) (hb₂ : Bornology.IsBounded (x₂ '' Icc 0 t))
    (hx : ∀ s ∈ Icc 0 t, |x₁ s - x₂ s| ≤ δ) :
    |twoSidedSkorokhodShift a b x₁ t - twoSidedSkorokhodShift a b x₂ t| ≤ δ := by
  have hδ : 0 ≤ δ := (abs_nonneg _).trans (hx 0 (left_mem_Icc.mpr ht))
  have h0 : |max (x₁ 0 - b) 0 - max (x₂ 0 - b) 0| ≤ δ := by
    refine (abs_max_sub_max_le' _ 0 _ 0).trans (max_le ?_ (by simpa using hδ))
    rw [show (x₁ 0 - b) - (x₂ 0 - b) = x₁ 0 - x₂ 0 by ring]
    exact hx 0 (left_mem_Icc.mpr ht)
  have hinf : ∀ s ∈ Icc 0 t,
      |sInf ((fun u ↦ x₁ u - a) '' Icc s t) - sInf ((fun u ↦ x₂ u - a) '' Icc s t)| ≤ δ :=
    fun s hs ↦ abs_sInf_Icc_sub_le hs.2 (bddBelow_sub_const_Icc a hb₁.bddBelow hs.1)
      (bddBelow_sub_const_Icc a hb₂.bddBelow hs.1) fun u hu ↦ by
        rw [show (x₁ u - a) - (x₂ u - a) = x₁ u - x₂ u by ring]
        exact hx u ⟨hs.1.trans hu.1, hu.2⟩
  have hfirst : |min (max (x₁ 0 - b) 0) (sInf ((fun u ↦ x₁ u - a) '' Icc 0 t)) -
      min (max (x₂ 0 - b) 0) (sInf ((fun u ↦ x₂ u - a) '' Icc 0 t))| ≤ δ :=
    (abs_min_sub_min_le _ _ _ _).trans (max_le h0 (hinf 0 (left_mem_Icc.mpr ht)))
  have hsup : |sSup ((fun s ↦ min (x₁ s - b) (sInf ((fun u ↦ x₁ u - a) '' Icc s t))) '' Icc 0 t) -
      sSup ((fun s ↦ min (x₂ s - b) (sInf ((fun u ↦ x₂ u - a) '' Icc s t))) '' Icc 0 t)| ≤ δ :=
    abs_sSup_Icc_sub_le ht (bddAbove_klrs_inner a b hb₁.bddAbove)
      (bddAbove_klrs_inner a b hb₂.bddAbove) fun s hs ↦
        (abs_min_sub_min_le _ _ _ _).trans (max_le (by
          rw [show (x₁ s - b) - (x₂ s - b) = x₁ s - x₂ s by ring]; exact hx s hs) (hinf s hs))
  rw [twoSidedSkorokhodShift_apply, twoSidedSkorokhodShift_apply]
  exact (abs_max_sub_max_le' _ _ _ _).trans (max_le hfirst hsup)

/-- Sharp `2`-Lipschitz sup-norm stability of `twoSidedSkorokhodReflect` on `[0, t]`. -/
theorem abs_twoSidedSkorokhodReflect_sub_le (a b : ℝ) {x₁ x₂ : ℝ → ℝ} {t δ : ℝ} (ht : 0 ≤ t)
    (hb₁ : Bornology.IsBounded (x₁ '' Icc 0 t)) (hb₂ : Bornology.IsBounded (x₂ '' Icc 0 t))
    (hx : ∀ s ∈ Icc 0 t, |x₁ s - x₂ s| ≤ δ) :
    |twoSidedSkorokhodReflect a b x₁ t - twoSidedSkorokhodReflect a b x₂ t| ≤ 2 * δ := by
  have hshift := abs_twoSidedSkorokhodShift_sub_le a b ht hb₁ hb₂ hx
  have ht_le := hx t (right_mem_Icc.mpr ht)
  rw [twoSidedSkorokhodReflect_apply, twoSidedSkorokhodReflect_apply,
    show (x₁ t - twoSidedSkorokhodShift a b x₁ t) - (x₂ t - twoSidedSkorokhodShift a b x₂ t) =
      (x₁ t - x₂ t) - (twoSidedSkorokhodShift a b x₁ t - twoSidedSkorokhodShift a b x₂ t) by ring]
  exact (abs_sub _ _).trans (by linarith)

private lemma sInf_sub_const_add_shift {x : ℝ → ℝ} {a t₀ r v : ℝ}
    (hr : r ∈ Icc 0 t₀) (ht₀v : t₀ ≤ t₀ + v)
    (hbdd : BddBelow (x '' Icc 0 (t₀ + v))) :
    sInf ((fun u ↦ x u - a) '' Icc r (t₀ + v)) =
      min (sInf ((fun u ↦ x u - a) '' Icc r t₀))
        (sInf ((fun w ↦ x (t₀ + w) - a) '' Icc 0 v)) := by
  have hsub : BddBelow ((fun u ↦ x u - a) '' Icc r (t₀ + v)) :=
    bddBelow_sub_const_Icc a hbdd hr.1
  have himg : (fun u ↦ x u - a) '' Icc t₀ (t₀ + v) =
      (fun w ↦ x (t₀ + w) - a) '' Icc 0 v := by
    ext z; constructor
    · rintro ⟨u, hu, rfl⟩
      exact ⟨u - t₀, ⟨by linarith [hu.1], by linarith [hu.2]⟩, by simp⟩
    · rintro ⟨w, hw, rfl⟩
      exact ⟨t₀ + w, ⟨by linarith [hw.1], by linarith [hw.2]⟩, rfl⟩
  rw [← himg, show Icc r (t₀ + v) = Icc r t₀ ∪ Icc t₀ (t₀ + v) from
    (Icc_union_Icc_eq_Icc hr.2 ht₀v).symm, Set.image_union]
  exact csInf_union (hsub.mono (image_mono (Icc_subset_Icc_right ht₀v)))
    ((Set.nonempty_Icc.mpr hr.2).image _) (hsub.mono (image_mono (Icc_subset_Icc_left hr.2)))
    ((Set.nonempty_Icc.mpr ht₀v).image _)

private lemma sInf_shift_eq (x : ℝ → ℝ) (a t₀ w v : ℝ) :
    sInf ((fun u ↦ x u - a) '' Icc (t₀ + w) (t₀ + v)) =
      sInf ((fun u ↦ x (t₀ + u) - a) '' Icc w v) := by
  have himg : (fun u ↦ x u - a) '' Icc (t₀ + w) (t₀ + v) =
      (fun u ↦ x (t₀ + u) - a) '' Icc w v := by
    ext z; constructor
    · rintro ⟨u, hu, rfl⟩
      exact ⟨u - t₀, ⟨by linarith [hu.1], by linarith [hu.2]⟩, by simp⟩
    · rintro ⟨u, hu, rfl⟩
      exact ⟨t₀ + u, ⟨by linarith [hu.1], by linarith [hu.2]⟩, rfl⟩
  rw [himg]

private lemma min_sSup_eq_sSup_min {ι : Type*} {s : Set ι} (hne : s.Nonempty)
    (f : ι → ℝ) (hbdd : BddAbove (f '' s)) (c : ℝ) :
    min (sSup (f '' s)) c = sSup ((fun x ↦ min (f x) c) '' s) := by
  have hbdd_min : BddAbove ((fun x ↦ min (f x) c) '' s) :=
    ⟨c, fun _ ⟨_, _, h⟩ ↦ h ▸ min_le_right _ _⟩
  refine le_antisymm ?_ (csSup_le (hne.image _) fun _ ⟨x, hx, h⟩ ↦
    h ▸ le_min ((min_le_left _ _).trans (le_csSup hbdd ⟨x, hx, rfl⟩)) (min_le_right _ _))
  rcases le_total (sSup (f '' s)) c with h | h
  · rw [min_eq_left h]
    refine csSup_le (hne.image _) fun _ ⟨x, hx, hh⟩ ↦ hh ▸ ?_
    have hfx : f x ≤ c := (le_csSup hbdd ⟨x, hx, rfl⟩).trans h
    rw [← min_eq_left hfx]
    exact le_csSup hbdd_min ⟨x, hx, rfl⟩
  · rw [min_eq_right h]
    by_contra! hlt
    have hle : ∀ x ∈ s, f x ≤ sSup ((fun y ↦ min (f y) c) '' s) := fun x hx ↦ by
      have hm := le_csSup hbdd_min ⟨x, hx, rfl⟩
      dsimp only at hm
      rcases le_total (f x) c with hfx | hcf
      · rwa [min_eq_left hfx] at hm
      · rw [min_eq_right hcf] at hm; exact absurd (hm.trans_lt hlt) (lt_irrefl _)
    exact absurd (csSup_le (hne.image _) fun _ ⟨x, hx, hh⟩ ↦ hh ▸ hle x hx)
      (not_le_of_gt (hlt.trans_le h))

private lemma sInf_image_sub_const {ι : Type*} {s : Set ι} (hne : s.Nonempty)
    (f : ι → ℝ) (hbdd : BddBelow (f '' s)) (c : ℝ) :
    sInf ((fun x ↦ f x - c) '' s) = sInf (f '' s) - c := by
  obtain ⟨m, hm⟩ := hbdd
  have hbdd' : BddBelow ((fun x ↦ f x - c) '' s) :=
    ⟨m - c, fun _ ⟨x, hx, h⟩ ↦ h ▸ sub_le_sub_right (hm ⟨x, hx, rfl⟩) c⟩
  have hb0 : BddBelow (f '' s) := ⟨m, hm⟩
  refine le_antisymm ?_ ?_
  · refine le_sub_iff_add_le.mpr (le_csInf (hne.image _) fun _ ⟨x, hx, h⟩ ↦ h ▸ ?_)
    linarith [csInf_le hbdd' ⟨x, hx, rfl⟩]
  · refine le_csInf (hne.image _) fun _ ⟨x, hx, h⟩ ↦ h ▸ ?_
    linarith [csInf_le hb0 ⟨x, hx, rfl⟩]

private lemma sSup_image_sub_const {ι : Type*} {s : Set ι} (hne : s.Nonempty)
    (f : ι → ℝ) (hbdd : BddAbove (f '' s)) (c : ℝ) :
    sSup ((fun x ↦ f x - c) '' s) = sSup (f '' s) - c := by
  obtain ⟨M, hM⟩ := hbdd
  have hbdd' : BddAbove ((fun x ↦ f x - c) '' s) :=
    ⟨M - c, fun _ ⟨x, hx, h⟩ ↦ h ▸ sub_le_sub_right (hM ⟨x, hx, rfl⟩) c⟩
  have hb0 : BddAbove (f '' s) := ⟨M, hM⟩
  refine le_antisymm ?_ ?_
  · refine csSup_le (hne.image _) fun _ ⟨x, hx, h⟩ ↦ h ▸ ?_
    linarith [le_csSup hb0 ⟨x, hx, rfl⟩]
  · rw [sub_le_iff_le_add]
    refine csSup_le (hne.image _) fun _ ⟨x, hx, h⟩ ↦ h ▸ ?_
    linarith [le_csSup hbdd' ⟨x, hx, rfl⟩]

/-- Semigroup restart law for `twoSidedSkorokhodShift` at `t₀ + s` (`0 ≤ t₀`, `0 ≤ s`). -/
theorem twoSidedSkorokhodShift_add {a b : ℝ} (hab : a ≤ b) {x : ℝ → ℝ} {t₀ s : ℝ}
    (ht₀ : 0 ≤ t₀) (hs : 0 ≤ s) (hbdd : Bornology.IsBounded (x '' Icc 0 (t₀ + s))) :
    twoSidedSkorokhodShift a b x (t₀ + s) =
      twoSidedSkorokhodShift a b x t₀ +
        twoSidedSkorokhodShift a b
          (fun u ↦ twoSidedSkorokhodReflect a b x t₀ + x (t₀ + u) - x t₀) s := by
  let Ξ₀ := twoSidedSkorokhodShift a b x t₀
  let z₀ := twoSidedSkorokhodReflect a b x t₀
  let x' : ℝ → ℝ := fun u ↦ z₀ + x (t₀ + u) - x t₀
  have hle : t₀ ≤ t₀ + s := le_add_of_nonneg_right hs
  have hbdd0 : Bornology.IsBounded (x '' Icc 0 t₀) :=
    hbdd.subset (image_mono (Icc_subset_Icc_right hle))
  have hz₀_mem : z₀ ∈ Icc a b := twoSidedSkorokhodReflect_mem_Icc hab ht₀ hbdd0
  have hx'0 : x' 0 = z₀ := by simp [x']
  have hshift_x'_zero : max (x' 0 - b) 0 = 0 := max_eq_right (by linarith [hx'0, hz₀_mem.2])
  let C : ℝ := sInf ((fun w ↦ x (t₀ + w) - a) '' Icc 0 s)
  obtain ⟨m, hm⟩ := hbdd.bddBelow
  obtain ⟨M, hM⟩ := hbdd.bddAbove
  have hC_bdd : BddBelow ((fun w ↦ x (t₀ + w) - a) '' Icc 0 s) :=
    ⟨m - a, fun _ ⟨w, hw, h⟩ ↦ h ▸ sub_le_sub_right
      (hm ⟨t₀ + w, ⟨by linarith [hw.1], by linarith [hw.2]⟩, rfl⟩) a⟩
  have hx'_sub_a : (fun u ↦ x' u - a) = fun u ↦ (x (t₀ + u) - a) - Ξ₀ := by
    ext u; simp only [x', z₀, twoSidedSkorokhodReflect_apply, Ξ₀]; ring
  have hC_shift : sInf ((fun u ↦ x' u - a) '' Icc 0 s) = C - Ξ₀ := by
    rw [hx'_sub_a]
    exact sInf_image_sub_const (Set.nonempty_Icc.mpr hs) (fun w ↦ x (t₀ + w) - a) hC_bdd Ξ₀
  have hsup_eq : sSup ((fun w ↦ min (x' w - b) (sInf ((fun u ↦ x' u - a) '' Icc w s))) '' Icc 0 s) =
      sSup ((fun w ↦ min (x (t₀ + w) - b)
        (sInf ((fun u ↦ x (t₀ + u) - a) '' Icc w s))) '' Icc 0 s) - Ξ₀ := by
    have h_fn : EqOn (fun w ↦ min (x' w - b) (sInf ((fun u ↦ x' u - a) '' Icc w s)))
        (fun w ↦ min (x (t₀ + w) - b) (sInf ((fun u ↦ x (t₀ + u) - a) '' Icc w s)) - Ξ₀)
        (Icc 0 s) := by
      intro w hw
      have hw_eq : (fun u ↦ x' u - a) = fun u ↦ (x (t₀ + u) - a) - Ξ₀ := hx'_sub_a
      have hsub1 : x' w - b = (x (t₀ + w) - b) - Ξ₀ := by
        simp only [x', z₀, twoSidedSkorokhodReflect_apply, Ξ₀]; ring
      have hbd1 : BddBelow ((fun u ↦ x (t₀ + u) - a) '' Icc w s) :=
        ⟨m - a, fun _ ⟨u, hu, h⟩ ↦ h ▸ sub_le_sub_right
          (hm ⟨t₀ + u, ⟨by linarith [hw.1, hu.1], by linarith [hu.2]⟩, rfl⟩) a⟩
      dsimp only
      rw [hw_eq, hsub1, sInf_image_sub_const (Set.nonempty_Icc.mpr hw.2)
        (fun u ↦ x (t₀ + u) - a) hbd1 Ξ₀, min_sub_sub_right]
    have hbd1 : BddAbove ((fun w ↦ min (x (t₀ + w) - b)
        (sInf ((fun u ↦ x (t₀ + u) - a) '' Icc w s))) '' Icc 0 s) :=
      ⟨M - b, fun _ ⟨w, hw, h⟩ ↦ h ▸ (min_le_left _ _).trans
        (sub_le_sub_right (hM ⟨t₀ + w, ⟨by linarith [hw.1], by linarith [hw.2]⟩, rfl⟩) b)⟩
    rw [h_fn.image_eq, sSup_image_sub_const (Set.nonempty_Icc.mpr hs) _ hbd1 Ξ₀]
  have hRHS : Ξ₀ + twoSidedSkorokhodShift a b x' s = max (min Ξ₀ C)
      (sSup ((fun w ↦ min (x (t₀ + w) - b)
        (sInf ((fun u ↦ x (t₀ + u) - a) '' Icc w s))) '' Icc 0 s)) := by
    rw [twoSidedSkorokhodShift_apply a b x' s, hshift_x'_zero, hC_shift, hsup_eq,
      show min (0 : ℝ) (C - Ξ₀) = min Ξ₀ C - Ξ₀ by
        rw [← sub_self Ξ₀, ← min_sub_sub_right]]
    rcases le_total (min Ξ₀ C)
        (sSup ((fun w ↦ min (x (t₀ + w) - b)
          (sInf ((fun u ↦ x (t₀ + u) - a) '' Icc w s))) '' Icc 0 s)) with h | h
    · rw [max_eq_right h, max_eq_right (by linarith)]; ring
    · rw [max_eq_left h, max_eq_left (by linarith)]; ring
  rw [hRHS]
  have hb_sub0 : BddAbove ((fun r ↦ min (x r - b)
      (sInf ((fun u ↦ x u - a) '' Icc r t₀))) '' Icc 0 t₀) :=
    bddAbove_klrs_inner a b hbdd0.bddAbove
  have hb_sub_total : BddAbove ((fun r ↦ min (x r - b)
      (sInf ((fun u ↦ x u - a) '' Icc r (t₀ + s)))) '' Icc 0 (t₀ + s)) :=
    bddAbove_klrs_inner a b hbdd.bddAbove
  have hb_sub1 : BddAbove ((fun r ↦ min (x r - b)
      (sInf ((fun u ↦ x u - a) '' Icc r (t₀ + s)))) '' Icc 0 t₀) :=
    hb_sub_total.mono (image_mono (Icc_subset_Icc_right hle))
  have hb_sub2 : BddAbove ((fun r ↦ min (x r - b)
      (sInf ((fun u ↦ x u - a) '' Icc r (t₀ + s)))) '' Icc t₀ (t₀ + s)) :=
    hb_sub_total.mono (image_mono (Icc_subset_Icc_left ht₀))
  have hsup_split :
      sSup ((fun r ↦ min (x r - b) (sInf ((fun u ↦ x u - a) '' Icc r (t₀ + s)))) ''
          Icc 0 (t₀ + s)) =
        max (min (sSup ((fun r ↦ min (x r - b)
            (sInf ((fun u ↦ x u - a) '' Icc r t₀))) '' Icc 0 t₀)) C)
          (sSup ((fun w ↦ min (x (t₀ + w) - b)
            (sInf ((fun u ↦ x (t₀ + u) - a) '' Icc w s))) '' Icc 0 s)) := by
    rw [show Icc 0 (t₀ + s) = Icc 0 t₀ ∪ Icc t₀ (t₀ + s) from
      (Icc_union_Icc_eq_Icc ht₀ hle).symm, Set.image_union,
      csSup_union hb_sub1 ((Set.nonempty_Icc.mpr ht₀).image _)
        hb_sub2 ((Set.nonempty_Icc.mpr hle).image _)]
    have hleft : sSup ((fun r ↦ min (x r - b)
        (sInf ((fun u ↦ x u - a) '' Icc r (t₀ + s)))) '' Icc 0 t₀) =
        min (sSup ((fun r ↦ min (x r - b)
          (sInf ((fun u ↦ x u - a) '' Icc r t₀))) '' Icc 0 t₀)) C := by
      rw [min_sSup_eq_sSup_min (Set.nonempty_Icc.mpr ht₀) _ hb_sub0 C]
      congr 1; ext z; constructor
      · rintro ⟨r, hr, rfl⟩
        refine ⟨r, hr, ?_⟩
        dsimp only
        rw [sInf_sub_const_add_shift hr hle hbdd.bddBelow, min_assoc]
      · rintro ⟨r, hr, rfl⟩
        refine ⟨r, hr, ?_⟩
        dsimp only
        rw [sInf_sub_const_add_shift hr hle hbdd.bddBelow, min_assoc]
    have hright : sSup ((fun r ↦ min (x r - b)
        (sInf ((fun u ↦ x u - a) '' Icc r (t₀ + s)))) '' Icc t₀ (t₀ + s)) =
        sSup ((fun w ↦ min (x (t₀ + w) - b)
          (sInf ((fun u ↦ x (t₀ + u) - a) '' Icc w s))) '' Icc 0 s) := by
      congr 1; ext z; constructor
      · rintro ⟨r, hr, rfl⟩
        refine ⟨r - t₀, ⟨by linarith [hr.1], by linarith [hr.2]⟩, ?_⟩
        dsimp only
        rw [← sInf_shift_eq x a t₀ (r - t₀) s, add_sub_cancel]
      · rintro ⟨w, hw, rfl⟩
        refine ⟨t₀ + w, ⟨by linarith [hw.1], by linarith [hw.2]⟩, ?_⟩
        dsimp only
        rw [sInf_shift_eq x a t₀ w s]
    rw [hleft, hright]
  rw [twoSidedSkorokhodShift_apply a b x (t₀ + s),
    sInf_sub_const_add_shift (left_mem_Icc.mpr ht₀) hle hbdd.bddBelow, hsup_split]
  dsimp only [Ξ₀]
  rw [twoSidedSkorokhodShift_apply a b x t₀, ← min_assoc, ← max_assoc, ← min_max_distrib_right]

/-- Semigroup restart law for `twoSidedSkorokhodReflect` at `t₀ + s` (`0 ≤ t₀`, `0 ≤ s`). -/
theorem twoSidedSkorokhodReflect_add {a b : ℝ} (hab : a ≤ b) {x : ℝ → ℝ} {t₀ s : ℝ}
    (ht₀ : 0 ≤ t₀) (hs : 0 ≤ s) (hbdd : Bornology.IsBounded (x '' Icc 0 (t₀ + s))) :
    twoSidedSkorokhodReflect a b x (t₀ + s) =
      twoSidedSkorokhodReflect a b
        (fun u ↦ twoSidedSkorokhodReflect a b x t₀ + x (t₀ + u) - x t₀) s := by
  rw [twoSidedSkorokhodReflect_apply, twoSidedSkorokhodReflect_apply,
    twoSidedSkorokhodShift_add hab ht₀ hs hbdd]
  simp only [twoSidedSkorokhodReflect_apply]; ring

/-- Oscillation bound on `twoSidedSkorokhodShift`: for `0 ≤ t₁ ≤ t₂`, if `x` is bounded on
`[0, t₂]` and `|x u - x v| ≤ δ` for all `u, v ∈ [t₁, t₂]`, then `|Ξ(t₂) - Ξ(t₁)| ≤ δ`. -/
theorem abs_twoSidedSkorokhodShift_sub_le_of_osc {a b : ℝ} (hab : a ≤ b) {x : ℝ → ℝ}
    {t₁ t₂ δ : ℝ} (ht₁ : 0 ≤ t₁) (ht₁₂ : t₁ ≤ t₂) (hbdd : Bornology.IsBounded (x '' Icc 0 t₂))
    (hosc : ∀ u ∈ Icc t₁ t₂, ∀ v ∈ Icc t₁ t₂, |x u - x v| ≤ δ) :
    |twoSidedSkorokhodShift a b x t₂ - twoSidedSkorokhodShift a b x t₁| ≤ δ := by
  let x' : ℝ → ℝ := fun u ↦ twoSidedSkorokhodReflect a b x t₁ + x (t₁ + u) - x t₁
  let z' : ℝ → ℝ := fun _ ↦ twoSidedSkorokhodReflect a b x t₁
  have hts : 0 ≤ t₂ - t₁ := sub_nonneg.mpr ht₁₂
  have hadd := twoSidedSkorokhodShift_add hab ht₁ hts (by rwa [add_sub_cancel])
  rw [add_sub_cancel] at hadd
  have hz'_mem : twoSidedSkorokhodReflect a b x t₁ ∈ Icc a b :=
    twoSidedSkorokhodReflect_mem_Icc hab ht₁ (hbdd.subset (image_mono (Icc_subset_Icc_right ht₁₂)))
  have hz'_const : twoSidedSkorokhodShift a b z' (t₂ - t₁) = 0 := by
    have hinf : sInf ((fun u ↦ z' u - a) '' Icc 0 (t₂ - t₁)) = z' 0 - a := by
      simp [z', (Set.nonempty_Icc.mpr hts).image_const]
    have hsup : sSup ((fun s ↦ min (z' s - b) (sInf ((fun u ↦ z' u - a) '' Icc s (t₂ - t₁)))) ''
        Icc 0 (t₂ - t₁)) = z' 0 - b := by
      have hfn : EqOn (fun s ↦ min (z' s - b) (sInf ((fun u ↦ z' u - a) '' Icc s (t₂ - t₁))))
          (fun _ ↦ z' 0 - b) (Icc 0 (t₂ - t₁)) := by
        intro s hs
        have hs_inf : sInf ((fun u ↦ z' u - a) '' Icc s (t₂ - t₁)) = z' 0 - a := by
          simp [z', (Set.nonempty_Icc.mpr hs.2).image_const]
        dsimp only; rw [hs_inf, min_eq_left (by linarith [hab])]
      rw [hfn.image_eq, (Set.nonempty_Icc.mpr hts).image_const, csSup_singleton]
    rw [twoSidedSkorokhodShift_apply, hinf, hsup]
    have hz0 : z' 0 ∈ Icc a b := hz'_mem
    have h01 : max (z' 0 - b) 0 = 0 := max_eq_right (by linarith [hz0.2])
    rw [h01, min_eq_left (by linarith [hz0.1])]
    exact max_eq_left (by linarith [hz0.2])
  have hx'_bdd : Bornology.IsBounded (x' '' Icc 0 (t₂ - t₁)) := by
    obtain ⟨m, hm⟩ := hbdd.bddBelow
    obtain ⟨M, hM⟩ := hbdd.bddAbove
    refine isBounded_iff_forall_norm_le.mpr ⟨|z' 0 - x t₁| + max |m| |M|, fun y hy ↦ ?_⟩
    rcases hy with ⟨u, hu, rfl⟩
    have hu_mem : t₁ + u ∈ Icc 0 t₂ := ⟨by linarith [hu.1], by linarith [hu.2]⟩
    have hxm : m ≤ x (t₁ + u) := hm ⟨t₁ + u, hu_mem, rfl⟩
    have hxM : x (t₁ + u) ≤ M := hM ⟨t₁ + u, hu_mem, rfl⟩
    have hx_abs : |x (t₁ + u)| ≤ max |m| |M| := abs_le.mpr
      ⟨by linarith [neg_abs_le m, le_max_left |m| |M|],
       by linarith [le_abs_self M, le_max_right |m| |M|]⟩
    rw [Real.norm_eq_abs, show x' u = (z' 0 - x t₁) + x (t₁ + u) by dsimp [x', z']; ring]
    exact (abs_add_le _ _).trans (by linarith)
  have hz'_bdd : Bornology.IsBounded (z' '' Icc 0 (t₂ - t₁)) :=
    (Set.nonempty_Icc.mpr hts).image_const _ ▸ Bornology.isBounded_singleton
  have hstab := abs_twoSidedSkorokhodShift_sub_le a b hts hx'_bdd hz'_bdd fun s hs ↦ by
    rw [show x' s - z' s = x (t₁ + s) - x t₁ by dsimp [x', z']; ring]
    exact hosc (t₁ + s) ⟨by linarith [hs.1], by linarith [hs.2]⟩ t₁ (left_mem_Icc.mpr ht₁₂)
  rw [hz'_const, sub_zero] at hstab
  rwa [hadd, add_sub_cancel_left]

/-- Path continuity of `twoSidedSkorokhodShift` on `[0, T]` when `x` is continuous on `[0, T]`. -/
theorem continuousOn_twoSidedSkorokhodShift (a b : ℝ) (hab : a ≤ b) {x : ℝ → ℝ} {T : ℝ}
    (hx : ContinuousOn x (Icc 0 T)) : ContinuousOn (twoSidedSkorokhodShift a b x) (Icc 0 T) := by
  have hbdd : Bornology.IsBounded (x '' Icc 0 T) :=
    (isCompact_Icc.image_of_continuousOn hx).isBounded
  intro t₀ ht₀
  rw [Metric.continuousWithinAt_iff]
  intro ε hε
  obtain ⟨δ, hδ, hcont⟩ := Metric.continuousWithinAt_iff.mp (hx t₀ ht₀) (ε / 3) (by linarith)
  refine ⟨δ, hδ, fun t ht hdist ↦ ?_⟩
  rw [Real.dist_eq] at hdist ⊢
  rcases le_total t₀ t with hle | hle
  · have hlt := abs_twoSidedSkorokhodShift_sub_le_of_osc (δ := 2 * (ε / 3)) hab ht₀.1 hle
      (hbdd.subset (image_mono (Icc_subset_Icc_right ht.2))) fun u hu v hv ↦ by
        have hu' : u ∈ Icc 0 T := ⟨ht₀.1.trans hu.1, hu.2.trans ht.2⟩
        have hv' : v ∈ Icc 0 T := ⟨ht₀.1.trans hv.1, hv.2.trans ht.2⟩
        have hdu := hcont hu' (by
          rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hu.1)]
          rw [abs_of_nonneg (sub_nonneg.mpr hle)] at hdist; linarith [hu.2])
        have hdv := hcont hv' (by
          rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hv.1)]
          rw [abs_of_nonneg (sub_nonneg.mpr hle)] at hdist; linarith [hv.2])
        rw [Real.dist_eq] at hdu hdv
        exact (abs_sub_le (x u) (x t₀) (x v)).trans
          (by rw [abs_sub_comm (x t₀) (x v)]; linarith [abs_lt.mp hdu, abs_lt.mp hdv])
    exact hlt.trans_lt (by linarith)
  · have hlt := abs_twoSidedSkorokhodShift_sub_le_of_osc (δ := 2 * (ε / 3)) hab ht.1 hle
      (hbdd.subset (image_mono (Icc_subset_Icc_right ht₀.2))) fun u hu v hv ↦ by
        have hu' : u ∈ Icc 0 T := ⟨ht.1.trans hu.1, hu.2.trans ht₀.2⟩
        have hv' : v ∈ Icc 0 T := ⟨ht.1.trans hv.1, hv.2.trans ht₀.2⟩
        have hdu := hcont hu' (by
          rw [Real.dist_eq, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hu.2)]
          rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hle)] at hdist; linarith [hu.1])
        have hdv := hcont hv' (by
          rw [Real.dist_eq, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hv.2)]
          rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hle)] at hdist; linarith [hv.1])
        rw [Real.dist_eq] at hdu hdv
        exact (abs_sub_le (x u) (x t₀) (x v)).trans
          (by rw [abs_sub_comm (x t₀) (x v)]; linarith [abs_lt.mp hdu, abs_lt.mp hdv])
    rw [abs_sub_comm] at hlt
    exact hlt.trans_lt (by linarith)

/-- Path continuity of `twoSidedSkorokhodReflect` on `[0, T]` when `x` is continuous on `[0, T]`. -/
theorem continuousOn_twoSidedSkorokhodReflect (a b : ℝ) (hab : a ≤ b) {x : ℝ → ℝ} {T : ℝ}
    (hx : ContinuousOn x (Icc 0 T)) : ContinuousOn (twoSidedSkorokhodReflect a b x) (Icc 0 T) := by
  rw [twoSidedSkorokhodReflect_def]
  exact hx.sub (continuousOn_twoSidedSkorokhodShift a b hab hx)

private lemma twoSidedSkorokhodShift_add_of_le {a b : ℝ} (hab : a ≤ b) {x : ℝ → ℝ} {s t : ℝ}
    (hs : 0 ≤ s) (hst : s ≤ t) (hbdd : Bornology.IsBounded (x '' Icc 0 t)) :
    twoSidedSkorokhodShift a b x t =
      twoSidedSkorokhodShift a b x s +
        twoSidedSkorokhodShift a b
          (fun u ↦ twoSidedSkorokhodReflect a b x s + x (s + u) - x s) (t - s) := by
  have hadd := twoSidedSkorokhodShift_add hab hs (sub_nonneg.mpr hst) (by rwa [add_sub_cancel])
  rwa [add_sub_cancel] at hadd

/-- Local monotonicity of `twoSidedSkorokhodShift` when `a < Γ` on `[s, t]` and `x` is
continuous on `[0, t]`. -/
theorem monotoneOn_twoSidedSkorokhodShift_of_gt {a b : ℝ} (hab : a ≤ b) {x : ℝ → ℝ} {s t : ℝ}
    (hs : 0 ≤ s) (hx : ContinuousOn x (Icc 0 t))
    (hgt : ∀ u ∈ Icc s t, a < twoSidedSkorokhodReflect a b x u) :
    MonotoneOn (twoSidedSkorokhodShift a b x) (Icc s t) := by
  have hbdd : Bornology.IsBounded (x '' Icc 0 t) :=
    (isCompact_Icc.image_of_continuousOn hx).isBounded
  intro t₁ ht₁ t₂ ht₂ h₁₂
  have hbdd2 : Bornology.IsBounded (x '' Icc 0 t₂) :=
    hbdd.subset (image_mono (Icc_subset_Icc_right ht₂.2))
  have hadd := twoSidedSkorokhodShift_add_of_le hab (hs.trans ht₁.1) h₁₂ hbdd2
  rw [hadd]
  suffices hnonneg : 0 ≤ twoSidedSkorokhodShift a b
      (fun u ↦ twoSidedSkorokhodReflect a b x t₁ + x (t₁ + u) - x t₁) (t₂ - t₁) by linarith
  by_contra! hlt
  let z₁ := twoSidedSkorokhodReflect a b x t₁
  let x' : ℝ → ℝ := fun u ↦ z₁ + x (t₁ + u) - x t₁
  rw [twoSidedSkorokhodShift_apply] at hlt
  have hfirst : min (max (x' 0 - b) 0) (sInf ((fun u ↦ x' u - a) '' Icc 0 (t₂ - t₁))) < 0 :=
    (le_max_left _ _).trans_lt hlt
  have hz₁_mem : z₁ ∈ Icc a b :=
    twoSidedSkorokhodReflect_mem_Icc hab (hs.trans ht₁.1)
      (hbdd2.subset (image_mono (Icc_subset_Icc_right h₁₂)))
  have hx'0 : max (x' 0 - b) 0 = 0 :=
    max_eq_right (by dsimp [x']; rw [add_zero]; linarith [hz₁_mem.2])
  have hx'_cont : ContinuousOn x' (Icc 0 (t₂ - t₁)) :=
    (continuousOn_const.add (hx.comp (continuousOn_const.add continuousOn_id)
      fun u hu ↦ ⟨by dsimp; linarith [hs, ht₁.1, hu.1], by dsimp; linarith [hu.2, ht₂.2]⟩)).sub
      continuousOn_const
  rw [hx'0, min_lt_iff] at hfirst
  rcases hfirst with h0 | hinf
  · exact lt_irrefl 0 h0
  · obtain ⟨_, ⟨r₀, hr₀, rfl⟩, hr₀_lt⟩ := exists_lt_of_csInf_lt
      ((Set.nonempty_Icc.mpr (sub_nonneg.mpr h₁₂)).image _) hinf
    obtain ⟨qStar, hqStar_mem, hqStar_min⟩ :=
      (isCompact_Icc (a := 0) (b := r₀)).exists_isMinOn (Set.nonempty_Icc.mpr hr₀.1)
        (hx'_cont.mono (Icc_subset_Icc_right hr₀.2))
    have hqStar_Icc : qStar ∈ Icc 0 (t₂ - t₁) := ⟨hqStar_mem.1, hqStar_mem.2.trans hr₀.2⟩
    have hbdd_q : Bornology.IsBounded (x '' Icc 0 (t₁ + qStar)) :=
      hbdd2.subset (image_mono (Icc_subset_Icc_right (by linarith [hqStar_Icc.2])))
    have hadd_q := twoSidedSkorokhodReflect_add hab (hs.trans ht₁.1) hqStar_Icc.1 hbdd_q
    have hinf_q : sInf ((fun u ↦ x' u - a) '' Icc 0 qStar) = x' qStar - a := by
      refine le_antisymm (csInf_le ?_ ⟨qStar, right_mem_Icc.mpr hqStar_mem.1, rfl⟩)
        (le_csInf ((Set.nonempty_Icc.mpr hqStar_mem.1).image _) ?_)
      · obtain ⟨m, hm⟩ := hbdd_q.bddBelow
        refine ⟨z₁ - x t₁ + m - a, fun _ ⟨u, hu, h⟩ ↦ h ▸ ?_⟩
        dsimp [x']
        linarith [hm ⟨t₁ + u, ⟨by linarith [hs, ht₁.1, hu.1], by linarith [hu.2]⟩, rfl⟩]
      · rintro _ ⟨u, hu, rfl⟩
        exact sub_le_sub_right (hqStar_min ⟨hu.1, hu.2.trans hqStar_mem.2⟩) a
    have hqStar_neg : x' qStar - a < 0 := by
      have hmin : x' qStar ≤ x' r₀ := hqStar_min (right_mem_Icc.mpr hr₀.1)
      dsimp [x'] at hr₀_lt ⊢; linarith
    have hshift_ge : x' qStar - a ≤ twoSidedSkorokhodShift a b x' qStar := by
      rw [twoSidedSkorokhodShift_apply]
      refine le_trans ?_ (le_max_left _ _)
      rw [hx'0, hinf_q, min_eq_right hqStar_neg.le]
    have hΓ_le : twoSidedSkorokhodReflect a b x (t₁ + qStar) ≤ a := by
      rw [hadd_q, twoSidedSkorokhodReflect_apply]
      change x' qStar - twoSidedSkorokhodShift a b x' qStar ≤ a
      linarith
    have hmem_q : t₁ + qStar ∈ Icc s t :=
      ⟨by linarith [ht₁.1, hqStar_Icc.1], by linarith [ht₂.2, hqStar_Icc.2]⟩
    exact absurd (hgt (t₁ + qStar) hmem_q) (not_lt_of_ge hΓ_le)

/-- Local antialgebraic monotonicity (`AntitoneOn`) of `twoSidedSkorokhodShift` when `Γ < b` on
`[s, t]` and `x` is continuous on `[0, t]`. -/
theorem antitoneOn_twoSidedSkorokhodShift_of_lt {a b : ℝ} (hab : a ≤ b) {x : ℝ → ℝ} {s t : ℝ}
    (hs : 0 ≤ s) (hx : ContinuousOn x (Icc 0 t))
    (hlt : ∀ u ∈ Icc s t, twoSidedSkorokhodReflect a b x u < b) :
    AntitoneOn (twoSidedSkorokhodShift a b x) (Icc s t) := by
  have hbdd : Bornology.IsBounded (x '' Icc 0 t) :=
    (isCompact_Icc.image_of_continuousOn hx).isBounded
  intro t₁ ht₁ t₂ ht₂ h₁₂
  have hbdd2 : Bornology.IsBounded (x '' Icc 0 t₂) :=
    hbdd.subset (image_mono (Icc_subset_Icc_right ht₂.2))
  have hadd := twoSidedSkorokhodShift_add_of_le hab (hs.trans ht₁.1) h₁₂ hbdd2
  rw [hadd]
  suffices hnonpos : twoSidedSkorokhodShift a b
      (fun u ↦ twoSidedSkorokhodReflect a b x t₁ + x (t₁ + u) - x t₁) (t₂ - t₁) ≤ 0 by linarith
  by_contra! hpos
  let z₁ := twoSidedSkorokhodReflect a b x t₁
  let x' : ℝ → ℝ := fun u ↦ z₁ + x (t₁ + u) - x t₁
  have hz₁_mem : z₁ ∈ Icc a b :=
    twoSidedSkorokhodReflect_mem_Icc hab (hs.trans ht₁.1)
      (hbdd2.subset (image_mono (Icc_subset_Icc_right h₁₂)))
  have hx'0 : max (x' 0 - b) 0 = 0 :=
    max_eq_right (by dsimp [x']; rw [add_zero]; linarith [hz₁_mem.2])
  have hx'_cont : ContinuousOn x' (Icc 0 (t₂ - t₁)) :=
    (continuousOn_const.add (hx.comp (continuousOn_const.add continuousOn_id)
      fun u hu ↦ ⟨by dsimp; linarith [hs, ht₁.1, hu.1], by dsimp; linarith [hu.2, ht₂.2]⟩)).sub
      continuousOn_const
  rw [twoSidedSkorokhodShift_apply] at hpos
  have hfirst_nonpos : min (max (x' 0 - b) 0) (sInf ((fun u ↦ x' u - a) '' Icc 0 (t₂ - t₁))) ≤ 0 :=
    (min_le_left _ _).trans hx'0.le
  have hsup_pos : 0 < sSup ((fun r ↦ min (x' r - b)
      (sInf ((fun u ↦ x' u - a) '' Icc r (t₂ - t₁)))) '' Icc 0 (t₂ - t₁)) :=
    lt_max_iff.mp hpos |>.resolve_left (not_lt_of_ge hfirst_nonpos)
  obtain ⟨_, ⟨r₀, hr₀, rfl⟩, hr₀_pos⟩ := exists_lt_of_lt_csSup
    ((Set.nonempty_Icc.mpr (sub_nonneg.mpr h₁₂)).image _) hsup_pos
  let c : ℝ := x' r₀ - b
  have hc_pos : 0 < c := lt_of_le_of_lt' (min_le_left _ _) hr₀_pos
  let K : Set ℝ := {q ∈ Icc 0 r₀ | ∀ w ∈ Icc q r₀, c ≤ x' w - a}
  have hr₀_mem : r₀ ∈ K := ⟨right_mem_Icc.mpr hr₀.1, fun w hw ↦ by
    have hweq : w = r₀ := le_antisymm hw.2 hw.1
    rw [hweq]; dsimp [c]; linarith⟩
  let p : ℝ := sInf K
  have hK_bdd : BddBelow K := ⟨0, fun _ hq ↦ hq.1.1⟩
  have hp_mem_Icc : p ∈ Icc 0 r₀ :=
    ⟨le_csInf ⟨r₀, hr₀_mem⟩ fun _ hq ↦ hq.1.1, csInf_le hK_bdd hr₀_mem⟩
  have hp_ge : ∀ w ∈ Icc p r₀, c ≤ x' w - a := by
    intro w hw
    rcases eq_or_lt_of_le hw.1 with rfl | hpw
    · rcases eq_or_lt_of_le hw.2 with hpr | hpr
      · rw [hpr]; dsimp [c]; linarith
      · have hx'_rcont : ContinuousWithinAt (fun u ↦ x' u - a) (Ioc p r₀) p :=
          ((hx'_cont p ⟨hp_mem_Icc.1, hp_mem_Icc.2.trans hr₀.2⟩).sub
            continuousWithinAt_const).mono (Ioc_subset_Icc_self.trans
              (Icc_subset_Icc hp_mem_Icc.1 hr₀.2))
        have hne_Ioc : (𝓝[Ioc p r₀] p).NeBot := by
          rw [← mem_closure_iff_nhdsWithin_neBot, closure_Ioc hpr.ne]
          exact left_mem_Icc.mpr hpr.le
        exact ge_of_tendsto hx'_rcont (eventually_nhdsWithin_of_forall fun y hy ↦ by
          obtain ⟨q, hqK, hqy⟩ := exists_lt_of_csInf_lt ⟨r₀, hr₀_mem⟩ hy.1
          exact hqK.2 y ⟨hqy.le, hy.2⟩)
    · obtain ⟨q, hqK, hqw⟩ := exists_lt_of_csInf_lt ⟨r₀, hr₀_mem⟩ hpw
      exact hqK.2 w ⟨hqw.le, hw.2⟩
  have hp_eq_of_pos : 0 < p → x' p - a = c := by
    intro hp_pos
    refine le_antisymm ?_ (hp_ge p (left_mem_Icc.mpr hp_mem_Icc.2))
    by_contra! hc_lt
    have hx'_lcont : ContinuousWithinAt (fun u ↦ x' u - a) (Icc 0 r₀) p :=
      ((hx'_cont p ⟨hp_mem_Icc.1, hp_mem_Icc.2.trans hr₀.2⟩).sub continuousWithinAt_const).mono
        (Icc_subset_Icc_right hr₀.2)
    obtain ⟨δ, hδ, hclose⟩ := Metric.continuousWithinAt_iff.mp hx'_lcont
      ((x' p - a - c) / 2) (by linarith)
    let p' : ℝ := max 0 (p - δ / 2)
    have hp'_lt : p' < p := max_lt hp_pos (by linarith)
    have hp'_mem : p' ∈ K := by
      refine ⟨⟨le_max_left _ _, hp'_lt.le.trans hp_mem_Icc.2⟩, fun w hw ↦ ?_⟩
      rcases le_total p w with hpw | hwp
      · exact hp_ge w ⟨hpw, hw.2⟩
      · have hdw := hclose ⟨(le_max_left _ _).trans hw.1, hw.2⟩ (by
          rw [Real.dist_eq, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hwp)]
          have : p - δ / 2 ≤ p' := le_max_right _ _
          linarith [hw.1])
        rw [Real.dist_eq] at hdw
        linarith [(abs_lt.mp hdw).1]
    exact not_lt_of_ge (csInf_le hK_bdd hp'_mem) hp'_lt
  obtain ⟨qStar, hqStar_mem, hqStar_max⟩ :=
    (isCompact_Icc (a := p) (b := r₀)).exists_isMaxOn (Set.nonempty_Icc.mpr hp_mem_Icc.2)
      (hx'_cont.mono (Icc_subset_Icc hp_mem_Icc.1 hr₀.2))
  have hqStar_Icc : qStar ∈ Icc 0 (t₂ - t₁) :=
    ⟨hp_mem_Icc.1.trans hqStar_mem.1, hqStar_mem.2.trans hr₀.2⟩
  have hqStar_ge : c ≤ x' qStar - b := by
    have hle : x' r₀ ≤ x' qStar := hqStar_max (right_mem_Icc.mpr hp_mem_Icc.2)
    dsimp [c]; linarith
  have hbdd_q : Bornology.IsBounded (x '' Icc 0 (t₁ + qStar)) :=
    hbdd2.subset (image_mono (Icc_subset_Icc_right (by linarith [hqStar_Icc.2])))
  have hbdd'_q : Bornology.IsBounded (x' '' Icc 0 qStar) := by
    obtain ⟨m, hm⟩ := hbdd_q.bddBelow
    obtain ⟨M, hM⟩ := hbdd_q.bddAbove
    refine isBounded_iff_forall_norm_le.mpr ⟨|z₁ - x t₁| + max |m| |M|, fun y hy ↦ ?_⟩
    rcases hy with ⟨u, hu, rfl⟩
    have hu_mem : t₁ + u ∈ Icc 0 (t₁ + qStar) := ⟨by linarith [hs, ht₁.1, hu.1], by linarith [hu.2]⟩
    have hxm := hm ⟨t₁ + u, hu_mem, rfl⟩
    have hxM := hM ⟨t₁ + u, hu_mem, rfl⟩
    have hx_abs : |x (t₁ + u)| ≤ max |m| |M| := abs_le.mpr
      ⟨by linarith [neg_abs_le m, le_max_left |m| |M|],
       by linarith [le_abs_self M, le_max_right |m| |M|]⟩
    rw [Real.norm_eq_abs, show x' u = (z₁ - x t₁) + x (t₁ + u) by dsimp [x']; ring]
    exact (abs_add_le _ _).trans (by linarith)
  have hshift_qStar : twoSidedSkorokhodShift a b x' qStar ≤ x' qStar - b := by
    rw [twoSidedSkorokhodShift_apply]
    refine max_le ((min_le_left _ _).trans (by rw [hx'0]; linarith)) ?_
    refine csSup_le ((Set.nonempty_Icc.mpr hqStar_Icc.1).image _) ?_
    rintro _ ⟨q, hq, rfl⟩
    by_cases hqp : p ≤ q
    · exact (min_le_left _ _).trans (sub_le_sub_right
        (hqStar_max ⟨hqp, hq.2.trans hqStar_mem.2⟩) b)
    · have hp_pos : 0 < p := hq.1.trans_lt (lt_of_not_ge hqp)
      refine (min_le_right _ _).trans ((csInf_le (bddBelow_sub_const_Icc a hbdd'_q.bddBelow hq.1)
        ⟨p, ⟨(lt_of_not_ge hqp).le, hqStar_mem.1⟩, rfl⟩).trans ?_)
      dsimp only; rw [hp_eq_of_pos hp_pos]; exact hqStar_ge
  have hadd_q := twoSidedSkorokhodReflect_add hab (hs.trans ht₁.1) hqStar_Icc.1 hbdd_q
  have hΓ_ge : b ≤ twoSidedSkorokhodReflect a b x (t₁ + qStar) := by
    rw [hadd_q, twoSidedSkorokhodReflect_apply]
    change b ≤ x' qStar - twoSidedSkorokhodShift a b x' qStar
    linarith
  have hmem_q : t₁ + qStar ∈ Icc s t :=
    ⟨by linarith [ht₁.1, hqStar_Icc.1], by linarith [ht₂.2, hqStar_Icc.2]⟩
  exact absurd (hlt (t₁ + qStar) hmem_q) (not_lt_of_ge hΓ_ge)

/-- Constancy on interior excursions `(s, t)` (here `[s, t]`): if `a < Γ(u) < b` on `[s, t]`,
then `Ξ` is constant on `[s, t]`. -/
theorem twoSidedSkorokhodShift_eq_of_Icc {a b : ℝ} (hab : a ≤ b) {x : ℝ → ℝ} {s t : ℝ}
    (hs : 0 ≤ s) (hst : s ≤ t) (hx : ContinuousOn x (Icc 0 t))
    (hgt : ∀ u ∈ Icc s t, a < twoSidedSkorokhodReflect a b x u)
    (hlt : ∀ u ∈ Icc s t, twoSidedSkorokhodReflect a b x u < b) :
    ∀ u ∈ Icc s t, twoSidedSkorokhodShift a b x u = twoSidedSkorokhodShift a b x s := by
  have hmono := monotoneOn_twoSidedSkorokhodShift_of_gt hab hs hx hgt
  have hanti := antitoneOn_twoSidedSkorokhodShift_of_lt hab hs hx hlt
  intro u hu
  exact le_antisymm (hanti (left_mem_Icc.mpr hst) hu hu.1) (hmono (left_mem_Icc.mpr hst) hu hu.1)

/-- If `x(u) - x(v) ≤ δ < b - a` on `[s, t]` and `Γ(s) = a`, then `Γ(u) < b` on `[s, t]`. -/
theorem twoSidedSkorokhodReflect_lt_of_osc {a b : ℝ} (hab : a ≤ b) {x : ℝ → ℝ} {s t δ : ℝ}
    (hs : 0 ≤ s) (hst : s ≤ t) (hbdd : Bornology.IsBounded (x '' Icc 0 t))
    (hδ : δ < b - a) (hosc : ∀ u ∈ Icc s t, ∀ v ∈ Icc s t, x u - x v ≤ δ)
    (hstart : twoSidedSkorokhodReflect a b x s = a) :
    ∀ u ∈ Icc s t, twoSidedSkorokhodReflect a b x u < b := by
  intro u hu
  let x' : ℝ → ℝ := fun w ↦ a + x (s + w) - x s
  have hbdd_u : Bornology.IsBounded (x '' Icc 0 u) :=
    hbdd.subset (image_mono (Icc_subset_Icc_right hu.2))
  have hadd := twoSidedSkorokhodReflect_add hab hs (sub_nonneg.mpr hu.1) (by rwa [add_sub_cancel])
  rw [add_sub_cancel, hstart] at hadd
  have hbdd' : Bornology.IsBounded (x' '' Icc 0 (u - s)) := by
    obtain ⟨m, hm⟩ := hbdd_u.bddBelow
    obtain ⟨M, hM⟩ := hbdd_u.bddAbove
    refine isBounded_iff_forall_norm_le.mpr ⟨|a - x s| + max |m| |M|, fun y hy ↦ ?_⟩
    rcases hy with ⟨w, hw, rfl⟩
    have hw_mem : s + w ∈ Icc 0 u := ⟨by linarith [hs, hw.1], by linarith [hw.2]⟩
    have hxm := hm ⟨s + w, hw_mem, rfl⟩
    have hxM := hM ⟨s + w, hw_mem, rfl⟩
    have hx_abs : |x (s + w)| ≤ max |m| |M| := abs_le.mpr
      ⟨by linarith [neg_abs_le m, le_max_left |m| |M|],
       by linarith [le_abs_self M, le_max_right |m| |M|]⟩
    rw [Real.norm_eq_abs, show x' w = (a - x s) + x (s + w) by dsimp [x']; ring]
    exact (abs_add_le _ _).trans (by linarith)
  have hshift_ge : min 0 (sInf ((fun w ↦ x' w - a) '' Icc 0 (u - s))) ≤
      twoSidedSkorokhodShift a b x' (u - s) := by
    rw [twoSidedSkorokhodShift_apply]
    have hx'0 : max (x' 0 - b) 0 = 0 := max_eq_right (by dsimp [x']; rw [add_zero]; linarith)
    rw [hx'0]
    exact le_max_left _ _
  have hrefl_le : twoSidedSkorokhodReflect a b x u ≤
      max (x' (u - s)) (x' (u - s) - sInf ((fun w ↦ x' w - a) '' Icc 0 (u - s))) := by
    rw [hadd, twoSidedSkorokhodReflect_apply]
    rcases le_total 0 (sInf ((fun w ↦ x' w - a) '' Icc 0 (u - s))) with h | h
    · rw [min_eq_left h] at hshift_ge
      exact (sub_le_sub_left hshift_ge _).trans (by rw [sub_zero]; exact le_max_left _ _)
    · rw [min_eq_right h] at hshift_ge
      exact (sub_le_sub_left hshift_ge _).trans (le_max_right _ _)
  refine hrefl_le.trans_lt (max_lt ?_ ?_)
  · dsimp [x']
    rw [add_sub_cancel]
    linarith [hosc u hu s (left_mem_Icc.mpr hst)]
  · have h_sub_le : x' (u - s) - sInf ((fun w ↦ x' w - a) '' Icc 0 (u - s)) ≤ a + δ := by
      have : x' (u - s) - (a + δ) ≤ sInf ((fun w ↦ x' w - a) '' Icc 0 (u - s)) := by
        refine le_csInf ((Set.nonempty_Icc.mpr (sub_nonneg.mpr hu.1)).image _) ?_
        rintro _ ⟨w, hw, rfl⟩
        dsimp [x']
        rw [add_sub_cancel]
        have hw_mem : s + w ∈ Icc s t := ⟨by linarith [hw.1], by linarith [hw.2, hu.2]⟩
        linarith [hosc u hu (s + w) hw_mem]
      linarith
    linarith

/-- If `x(u) - x(v) ≤ δ < b - a` on `[s, t]` and `Γ(s) = b`, then `a < Γ(u)` on `[s, t]`. -/
theorem lt_twoSidedSkorokhodReflect_of_osc {a b : ℝ} (hab : a ≤ b) {x : ℝ → ℝ} {s t δ : ℝ}
    (hs : 0 ≤ s) (hst : s ≤ t) (hbdd : Bornology.IsBounded (x '' Icc 0 t))
    (hδ : δ < b - a) (hosc : ∀ u ∈ Icc s t, ∀ v ∈ Icc s t, x u - x v ≤ δ)
    (hstart : twoSidedSkorokhodReflect a b x s = b) :
    ∀ u ∈ Icc s t, a < twoSidedSkorokhodReflect a b x u := by
  intro u hu
  let x' : ℝ → ℝ := fun w ↦ b + x (s + w) - x s
  have hbdd_u : Bornology.IsBounded (x '' Icc 0 u) :=
    hbdd.subset (image_mono (Icc_subset_Icc_right hu.2))
  have hadd := twoSidedSkorokhodReflect_add hab hs (sub_nonneg.mpr hu.1) (by rwa [add_sub_cancel])
  rw [add_sub_cancel, hstart] at hadd
  have hbdd' : Bornology.IsBounded (x' '' Icc 0 (u - s)) := by
    obtain ⟨m, hm⟩ := hbdd_u.bddBelow
    obtain ⟨M, hM⟩ := hbdd_u.bddAbove
    refine isBounded_iff_forall_norm_le.mpr ⟨|b - x s| + max |m| |M|, fun y hy ↦ ?_⟩
    rcases hy with ⟨w, hw, rfl⟩
    have hw_mem : s + w ∈ Icc 0 u := ⟨by linarith [hs, hw.1], by linarith [hw.2]⟩
    have hxm := hm ⟨s + w, hw_mem, rfl⟩
    have hxM := hM ⟨s + w, hw_mem, rfl⟩
    have hx_abs : |x (s + w)| ≤ max |m| |M| := abs_le.mpr
      ⟨by linarith [neg_abs_le m, le_max_left |m| |M|],
       by linarith [le_abs_self M, le_max_right |m| |M|]⟩
    rw [Real.norm_eq_abs, show x' w = (b - x s) + x (s + w) by dsimp [x']; ring]
    exact (abs_add_le _ _).trans (by linarith)
  have hshift_le : twoSidedSkorokhodShift a b x' (u - s) ≤
      max 0 (sSup ((fun w ↦ x' w - b) '' Icc 0 (u - s))) := by
    rw [twoSidedSkorokhodShift_apply]
    have hx'0 : max (x' 0 - b) 0 = 0 := max_eq_right (by dsimp [x']; rw [add_zero]; linarith)
    rw [hx'0]
    refine max_le ((min_le_left _ _).trans (le_max_left _ _)) ?_
    refine csSup_le ((Set.nonempty_Icc.mpr (sub_nonneg.mpr hu.1)).image _) ?_
    rintro _ ⟨w, hw, rfl⟩
    have hbdd_sup : BddAbove ((fun w ↦ x' w - b) '' Icc 0 (u - s)) := by
      obtain ⟨M, hM⟩ := hbdd'.bddAbove
      exact ⟨M - b, fun _ ⟨w', hw', h⟩ ↦ h ▸ sub_le_sub_right (hM ⟨w', hw', rfl⟩) b⟩
    exact (min_le_left _ _).trans ((le_csSup hbdd_sup ⟨w, hw, rfl⟩).trans (le_max_right _ _))
  have hle_refl : min (x' (u - s)) (x' (u - s) - sSup ((fun w ↦ x' w - b) '' Icc 0 (u - s))) ≤
      twoSidedSkorokhodReflect a b x u := by
    rw [hadd, twoSidedSkorokhodReflect_apply]
    rcases le_total (sSup ((fun w ↦ x' w - b) '' Icc 0 (u - s))) 0 with h | h
    · rw [max_eq_left h] at hshift_le
      exact (min_le_left _ _).trans (by linarith)
    · rw [max_eq_right h] at hshift_le
      exact (min_le_right _ _).trans (by linarith)
  refine lt_of_lt_of_le (lt_min ?_ ?_) hle_refl
  · dsimp [x']
    rw [add_sub_cancel]
    linarith [hosc s (left_mem_Icc.mpr hst) u hu]
  · have h_sub_ge : b - δ ≤ x' (u - s) - sSup ((fun w ↦ x' w - b) '' Icc 0 (u - s)) := by
      have : sSup ((fun w ↦ x' w - b) '' Icc 0 (u - s)) ≤ x' (u - s) - (b - δ) := by
        refine csSup_le ((Set.nonempty_Icc.mpr (sub_nonneg.mpr hu.1)).image _) ?_
        rintro _ ⟨w, hw, rfl⟩
        dsimp [x']
        rw [add_sub_cancel]
        have hw_mem : s + w ∈ Icc s t := ⟨by linarith [hw.1], by linarith [hw.2, hu.2]⟩
        linarith [hosc (s + w) hw_mem u hu]
      linarith
    linarith

/-- On any interval `[s, t]` with oscillation `≤ δ < b - a`, `twoSidedSkorokhodShift a b x` is
either monotone or antitone on `[s, t]`. -/
theorem monotoneOn_or_antitoneOn_twoSidedSkorokhodShift_of_osc {a b : ℝ} (hab : a ≤ b)
    {x : ℝ → ℝ} {s t δ : ℝ} (hs : 0 ≤ s) (hx : ContinuousOn x (Icc 0 t))
    (hδ : δ < b - a) (hosc : ∀ u ∈ Icc s t, ∀ v ∈ Icc s t, x u - x v ≤ δ) :
    MonotoneOn (twoSidedSkorokhodShift a b x) (Icc s t) ∨
      AntitoneOn (twoSidedSkorokhodShift a b x) (Icc s t) := by
  have hbdd : Bornology.IsBounded (x '' Icc 0 t) :=
    (isCompact_Icc.image_of_continuousOn hx).isBounded
  by_cases hlt : ∀ u ∈ Icc s t, twoSidedSkorokhodReflect a b x u < b
  · exact Or.inr (antitoneOn_twoSidedSkorokhodShift_of_lt hab hs hx hlt)
  · push Not at hlt
    obtain ⟨u₂, hu₂, hge_b⟩ := hlt
    have hu₂_eq : twoSidedSkorokhodReflect a b x u₂ = b :=
      le_antisymm (twoSidedSkorokhodReflect_mem_Icc hab (hs.trans hu₂.1)
        (hbdd.subset (image_mono (Icc_subset_Icc_right hu₂.2)))).2 hge_b
    refine Or.inl (monotoneOn_twoSidedSkorokhodShift_of_gt hab hs hx fun u hu ↦ ?_)
    rcases le_total u₂ u with h2u | hu2
    · exact lt_twoSidedSkorokhodReflect_of_osc hab (hs.trans hu₂.1) hu₂.2 hbdd hδ
        (fun v₁ hv₁ v₂ hv₂ ↦ hosc v₁ ⟨hu₂.1.trans hv₁.1, hv₁.2⟩ v₂ ⟨hu₂.1.trans hv₂.1, hv₂.2⟩)
        hu₂_eq u ⟨h2u, hu.2⟩
    · by_contra! hle_a
      have hu_eq : twoSidedSkorokhodReflect a b x u = a :=
        le_antisymm hle_a (twoSidedSkorokhodReflect_mem_Icc hab (hs.trans hu.1)
          (hbdd.subset (image_mono (Icc_subset_Icc_right hu.2)))).1
      have hlt_b := twoSidedSkorokhodReflect_lt_of_osc hab (hs.trans hu.1) hu.2 hbdd hδ
        (fun v₁ hv₁ v₂ hv₂ ↦ hosc v₁ ⟨hu.1.trans hv₁.1, hv₁.2⟩ v₂ ⟨hu.1.trans hv₂.1, hv₂.2⟩)
        hu_eq u₂ ⟨hu2, hu₂.2⟩
      linarith

private lemma eVariationOn_Icc_split {f : ℝ → ℝ} {a b c : ℝ} (hab : a ≤ b) (hbc : b ≤ c)
    (h1 : BoundedVariationOn f (Icc a b)) (h2 : BoundedVariationOn f (Icc b c)) :
    BoundedVariationOn f (Icc a c) := by
  have himg : Icc a c = Icc a b ∪ Icc b c := (Icc_union_Icc_eq_Icc hab hbc).symm
  rw [BoundedVariationOn, himg,
    eVariationOn.union f (isGreatest_Icc hab) (isLeast_Icc hbc)]
  exact ENNReal.add_ne_top.mpr ⟨h1, h2⟩

/-- Bounded variation of `twoSidedSkorokhodShift a b x` on `[0, T]` for `a < b` and continuous
`x` on `[0, T]`. -/
theorem boundedVariationOn_twoSidedSkorokhodShift {a b : ℝ} (hab : a < b) {x : ℝ → ℝ} {T : ℝ}
    (hT : 0 ≤ T) (hx : ContinuousOn x (Icc 0 T)) :
    BoundedVariationOn (twoSidedSkorokhodShift a b x) (Icc 0 T) := by
  have huc : UniformContinuousOn x (Icc 0 T) := isCompact_Icc.uniformContinuousOn_of_continuous hx
  rw [Metric.uniformContinuousOn_iff] at huc
  obtain ⟨δ, hδ_pos, hδ⟩ := huc ((b - a) / 2) (by linarith)
  obtain ⟨N, hN⟩ := exists_nat_gt (T / δ)
  have hN_pos : 0 < N := by
    by_contra! hN0
    have : N = 0 := Nat.le_zero.mp hN0
    rw [this, Nat.cast_zero] at hN
    have : 0 ≤ T / δ := div_nonneg hT hδ_pos.le
    linarith
  let t : ℕ → ℝ := fun k ↦ (k : ℝ) * T / N
  have ht_mono : Monotone t := fun k₁ k₂ hk ↦
    div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hk) hT) (by positivity)
  have hstep : ∀ k : ℕ, k < N →
      BoundedVariationOn (twoSidedSkorokhodShift a b x) (Icc (t k) (t (k + 1))) := by
    intro k hk
    have htk0 : 0 ≤ t k := div_nonneg (mul_nonneg (Nat.cast_nonneg k) hT) (by positivity)
    have htkT : t (k + 1) ≤ T := by
      dsimp [t]
      rw [div_le_iff₀ (by positivity)]
      have hks : ((k + 1 : ℕ) : ℝ) ≤ N := by exact_mod_cast Nat.succ_le_of_lt hk
      exact (mul_le_mul_of_nonneg_right (by simpa using hks) hT).trans_eq (mul_comm _ _)
    have hosc : ∀ u ∈ Icc (t k) (t (k + 1)), ∀ v ∈ Icc (t k) (t (k + 1)),
        x u - x v ≤ (b - a) / 2 := fun u hu v hv ↦ by
      have hu' : u ∈ Icc 0 T := ⟨htk0.trans hu.1, hu.2.trans htkT⟩
      have hv' : v ∈ Icc 0 T := ⟨htk0.trans hv.1, hv.2.trans htkT⟩
      have hdist : dist u v < δ := by
        rw [Real.dist_eq]
        have hlen : t (k + 1) - t k = T / N := by dsimp [t]; push_cast; ring
        have hlt_δ : T / N < δ := by
          rw [div_lt_iff₀ (by positivity)]
          exact ((div_lt_iff₀ hδ_pos).mp hN).trans_eq (mul_comm _ _)
        have h1 : |u - v| ≤ t (k + 1) - t k := abs_le.mpr
          ⟨by linarith [hu.1, hv.2], by linarith [hu.2, hv.1]⟩
        linarith
      have hdx := hδ u hu' v hv' hdist
      rw [Real.dist_eq] at hdx
      exact (le_abs_self _).trans hdx.le
    have hcont_k : ContinuousOn (twoSidedSkorokhodShift a b x) (Icc (t k) (t (k + 1))) :=
      (continuousOn_twoSidedSkorokhodShift a b hab.le hx).mono (Icc_subset_Icc htk0 htkT)
    have hbdd_k : Bornology.IsBounded (twoSidedSkorokhodShift a b x '' Icc (t k) (t (k + 1))) :=
      (isCompact_Icc.image_of_continuousOn hcont_k).isBounded
    obtain ⟨M, hM⟩ := hbdd_k.subset_closedBall 0
    have hC : ∀ u ∈ Icc (t k) (t (k + 1)), |twoSidedSkorokhodShift a b x u| ≤ M := fun u hu ↦ by
      simpa [Real.dist_eq] using hM ⟨u, hu, rfl⟩
    rcases monotoneOn_or_antitoneOn_twoSidedSkorokhodShift_of_osc hab.le htk0
        (hx.mono (Icc_subset_Icc_right htkT)) (by linarith) hosc with hmono | hanti
    · exact hmono.boundedVariationOn hC
    · have hneg : BoundedVariationOn (-twoSidedSkorokhodShift a b x) (Icc (t k) (t (k + 1))) :=
        hanti.neg.boundedVariationOn fun u hu ↦ by simpa using hC u hu
      simpa only [BoundedVariationOn, eVariationOn.neg, neg_neg] using hneg
  have hprefix : ∀ k : ℕ, k ≤ N →
      BoundedVariationOn (twoSidedSkorokhodShift a b x) (Icc 0 (t k)) := by
    intro k hk
    induction k with
    | zero =>
      have ht0 : t 0 = 0 := by simp [t]
      rw [ht0, Set.Icc_self]
      simp [BoundedVariationOn, eVariationOn.subsingleton]
    | succ k ih =>
      have hk_lt : k < N := hk
      have ih' := ih (Nat.le_of_succ_le hk)
      have htk0 : 0 ≤ t k := div_nonneg (mul_nonneg (Nat.cast_nonneg k) hT) (by positivity)
      exact eVariationOn_Icc_split htk0 (ht_mono (Nat.le_succ k)) ih' (hstep k hk_lt)
  have htN : t N = T := by
    dsimp [t]; rw [mul_div_cancel_left₀ _ (by positivity)]
  exact htN ▸ hprefix N le_rfl

end StabilityAndSemigroup

end ProbabilityTheory
