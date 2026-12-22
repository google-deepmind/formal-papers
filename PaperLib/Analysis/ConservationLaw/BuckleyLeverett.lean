/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Convex.Function

import Mathlib.Analysis.Convex.Deriv

/-!
# Buckley–Leverett S-Shaped Fractional Flows

This module develops the real-analytic and geometric theory of canonical Buckley–Leverett S-shaped
fractional flows $f : \mathbb{R} \to \mathbb{R}$ on the normalized saturation interval $[0, 1]$
with an interior inflection point $s^* \in (0, 1)$, establishing derivative monotonicity,
convexity/concavity, strict peak slope $f'(s^*) > 1$, unique unit-slope points in $(0, s^*)$ and
$(s^*, 1)$, and the unique interior fixed point bracketed strictly between them, under standard
Lean axioms.

## Main declarations

* `ConservationLaw.IsSShapedFlow`: canonical S-shaped fractional flow predicate on $[0, 1]$ with
  interior inflection point $s^* \in (0, 1)$, uniqueness of $s^*$
  (`ConservationLaw.IsSShapedFlow.inflection_unique`), and smooth constructor
  `ConservationLaw.IsSShapedFlow.of_differentiable`.
* `ConservationLaw.IsSShapedFlow.strictMonoOn_deriv`,
  `ConservationLaw.IsSShapedFlow.strictAntiOn_deriv`,
  `ConservationLaw.IsSShapedFlow.deriv2_inflection_eq_zero`,
  `ConservationLaw.IsSShapedFlow.strictMonoOn`,
  `ConservationLaw.IsSShapedFlow.strictConvexOn`,
  `ConservationLaw.IsSShapedFlow.strictConcaveOn`,
  `ConservationLaw.IsSShapedFlow.one_lt_deriv_inflection`: derivative monotonicity, vanishing of
  $f''(s^*)$, strict peak slope $f'(s^*) > 1$, strict monotonicity on $[0, 1]$, and strict
  convexity/concavity on $[0, s^*]$ and $[s^*, 1]$.
* `ConservationLaw.unitSlopeLeft`, `ConservationLaw.unitSlopeRight`,
  `ConservationLaw.fixedPoint`: unique unit-slope points $s_1^\dagger \in (0, s^*)$ and
  $s_2^\dagger \in (s^*, 1)$ with $f'(s_i^\dagger) = 1$, unique interior fixed point
  $s_c \in (0, 1)$ with $f(s_c) = s_c$, strict bracketing $s_1^\dagger < s_c < s_2^\dagger$,
  super-unit slope $1 < f'(s_c)$, and sign of $f(s) - s$ on $(0, s_c)$ and $(s_c, 1)$.

## References

* A. C. Alvarez, J. Bruining, D. Marchesin, *Nonlinear wave interactions in geochemical
  modeling*, arXiv:2207.05625 (2022) (source licensed under CC BY 4.0).
-/

@[expose] public section

noncomputable section

open Filter Set Topology

namespace ConservationLaw

/-! ### Private root-finding helpers via IVT and strict monotonicity -/

private lemma existsUnique_Ioo_of_strictMonoOn_Ioc {g : ℝ → ℝ} {a b L : ℝ} (hab : a < b)
    (hcont : ContinuousOn g (Ioc a b)) (hmono : StrictMonoOn g (Ioc a b))
    (htend : Tendsto g (𝓝[>] a) (𝓝 L)) (hL : L < 0) (hb : 0 < g b) :
    ∃! x, x ∈ Ioo a b ∧ g x = 0 := by
  have hev : ∀ᶠ x in 𝓝[>] a, x ∈ Ioo a b ∧ g x < 0 :=
    eventually_and.2 ⟨Ioo_mem_nhdsGT hab, htend.eventually (gt_mem_nhds hL)⟩
  obtain ⟨c, hc_mem, hc_neg⟩ := hev.exists
  have hcont_cb : ContinuousOn g (Icc c b) :=
    hcont.mono (fun x hx ↦ ⟨hc_mem.1.trans_le hx.1, hx.2⟩)
  obtain ⟨x, hx_cb, hx0⟩ := intermediate_value_Icc hc_mem.2.le hcont_cb ⟨hc_neg.le, hb.le⟩
  have hcx : c < x := lt_of_le_of_ne hx_cb.1 fun h ↦ by subst h; linarith
  have hxb : x < b := lt_of_le_of_ne hx_cb.2 fun h ↦ by subst h; linarith
  refine ⟨x, ⟨⟨hc_mem.1.trans hcx, hxb⟩, hx0⟩, fun y ⟨hy_mem, hy0⟩ ↦ ?_⟩
  exact hmono.injOn ⟨hy_mem.1, hy_mem.2.le⟩ ⟨hc_mem.1.trans hcx, hxb.le⟩ (hy0.trans hx0.symm)

private lemma existsUnique_Ioo_of_strictAntiOn_Ico {g : ℝ → ℝ} {a b L : ℝ} (hab : a < b)
    (hcont : ContinuousOn g (Ico a b)) (hanti : StrictAntiOn g (Ico a b))
    (ha : 0 < g a) (htend : Tendsto g (𝓝[<] b) (𝓝 L)) (hL : L < 0) :
    ∃! x, x ∈ Ioo a b ∧ g x = 0 := by
  have hev : ∀ᶠ x in 𝓝[<] b, x ∈ Ioo a b ∧ g x < 0 :=
    eventually_and.2 ⟨Ioo_mem_nhdsLT hab, htend.eventually (gt_mem_nhds hL)⟩
  obtain ⟨c, hc_mem, hc_neg⟩ := hev.exists
  have hcont_ac : ContinuousOn g (Icc a c) :=
    hcont.mono (fun x hx ↦ ⟨hx.1, hx.2.trans_lt hc_mem.2⟩)
  obtain ⟨x, hx_ac, hx0⟩ := intermediate_value_Icc' hc_mem.1.le hcont_ac ⟨hc_neg.le, ha.le⟩
  have hax : a < x := lt_of_le_of_ne hx_ac.1 fun h ↦ by subst h; linarith
  have hxc : x < c := lt_of_le_of_ne hx_ac.2 fun h ↦ by subst h; linarith
  refine ⟨x, ⟨⟨hax, hxc.trans hc_mem.2⟩, hx0⟩, fun y ⟨hy_mem, hy0⟩ ↦ ?_⟩
  exact hanti.injOn ⟨hy_mem.1.le, hy_mem.2⟩ ⟨hax.le, hxc.trans hc_mem.2⟩ (hy0.trans hx0.symm)

/-! ### S-shaped fractional flow predicate and foundational calculus -/

section SShapedFlow

/-- Canonical Buckley–Leverett S-shaped fractional flow predicate on $[0, 1]$ with interior
inflection point $s^* \in (0, 1)$: boundary values $f(0) = 0$ and $f(1) = 1$, continuity on
$[0, 1]$, twice differentiability on $(0, 1)$, flat endpoint slope limits
$\lim_{s \to 0^+} f'(s) = 0$ and $\lim_{s \to 1^-} f'(s) = 0$, strict convexity condition
$f''(s) > 0$ on $(0, s^*)$, and strict concavity condition $f''(s) < 0$ on $(s^*, 1)$. -/
def IsSShapedFlow (f : ℝ → ℝ) (sStar : ℝ) : Prop :=
  sStar ∈ Ioo 0 1 ∧ f 0 = 0 ∧ f 1 = 1 ∧ ContinuousOn f (Icc 0 1) ∧
  (∀ s ∈ Ioo 0 1, DifferentiableAt ℝ f s) ∧
  (∀ s ∈ Ioo 0 1, DifferentiableAt ℝ (deriv f) s) ∧
  Tendsto (deriv f) (𝓝[>] 0) (𝓝 0) ∧ Tendsto (deriv f) (𝓝[<] 1) (𝓝 0) ∧
  (∀ s ∈ Ioo 0 sStar, 0 < deriv (deriv f) s) ∧
  (∀ s ∈ Ioo sStar 1, deriv (deriv f) s < 0)

theorem isSShapedFlow_def (f : ℝ → ℝ) (sStar : ℝ) :
    IsSShapedFlow f sStar ↔
      sStar ∈ Ioo 0 1 ∧ f 0 = 0 ∧ f 1 = 1 ∧ ContinuousOn f (Icc 0 1) ∧
      (∀ s ∈ Ioo 0 1, DifferentiableAt ℝ f s) ∧
      (∀ s ∈ Ioo 0 1, DifferentiableAt ℝ (deriv f) s) ∧
      Tendsto (deriv f) (𝓝[>] 0) (𝓝 0) ∧ Tendsto (deriv f) (𝓝[<] 1) (𝓝 0) ∧
      (∀ s ∈ Ioo 0 sStar, 0 < deriv (deriv f) s) ∧
      (∀ s ∈ Ioo sStar 1, deriv (deriv f) s < 0) := Iff.rfl

@[simp, grind =]
theorem isSShapedFlow_iff (f : ℝ → ℝ) (sStar : ℝ) :
    IsSShapedFlow f sStar ↔
      sStar ∈ Ioo 0 1 ∧ f 0 = 0 ∧ f 1 = 1 ∧ ContinuousOn f (Icc 0 1) ∧
      (∀ s ∈ Ioo 0 1, DifferentiableAt ℝ f s) ∧
      (∀ s ∈ Ioo 0 1, DifferentiableAt ℝ (deriv f) s) ∧
      Tendsto (deriv f) (𝓝[>] 0) (𝓝 0) ∧ Tendsto (deriv f) (𝓝[<] 1) (𝓝 0) ∧
      (∀ s ∈ Ioo 0 sStar, 0 < deriv (deriv f) s) ∧
      (∀ s ∈ Ioo sStar 1, deriv (deriv f) s < 0) := Iff.rfl

namespace IsSShapedFlow

variable {f : ℝ → ℝ} {sStar : ℝ}

/-- Membership of the inflection point in the open unit interval $(0, 1)$. -/
theorem mem_Ioo (hf : IsSShapedFlow f sStar) : sStar ∈ Ioo 0 1 := hf.1

/-- Strict positivity $0 < s^*$ of the inflection point. -/
theorem pos (hf : IsSShapedFlow f sStar) : 0 < sStar := hf.1.1

/-- Strict upper bound $s^* < 1$ on the inflection point. -/
theorem lt_one (hf : IsSShapedFlow f sStar) : sStar < 1 := hf.1.2

/-- Left boundary value $f(0) = 0$ of an S-shaped fractional flow. -/
theorem map_zero (hf : IsSShapedFlow f sStar) : f 0 = 0 := hf.2.1

/-- Right boundary value $f(1) = 1$ of an S-shaped fractional flow. -/
theorem map_one (hf : IsSShapedFlow f sStar) : f 1 = 1 := hf.2.2.1

/-- Continuity of an S-shaped fractional flow on $[0, 1]$. -/
theorem continuousOn (hf : IsSShapedFlow f sStar) : ContinuousOn f (Icc 0 1) := hf.2.2.2.1

/-- Interior differentiability of an S-shaped fractional flow at $s \in (0, 1)$. -/
theorem differentiableAt (hf : IsSShapedFlow f sStar) {s : ℝ} (hs : s ∈ Ioo 0 1) :
    DifferentiableAt ℝ f s := hf.2.2.2.2.1 s hs

/-- Interior differentiability of the first derivative $f'$ at $s \in (0, 1)$. -/
theorem differentiableAt_deriv (hf : IsSShapedFlow f sStar) {s : ℝ} (hs : s ∈ Ioo 0 1) :
    DifferentiableAt ℝ (deriv f) s := hf.2.2.2.2.2.1 s hs

/-- Continuity of the first derivative $f'$ on $(0, 1)$. -/
theorem continuousOn_deriv (hf : IsSShapedFlow f sStar) : ContinuousOn (deriv f) (Ioo 0 1) :=
  fun _ hs ↦ (hf.differentiableAt_deriv hs).continuousAt.continuousWithinAt

/-- Flat right-hand slope limit $\lim_{s \to 0^+} f'(s) = 0$. -/
theorem tendsto_deriv_zero (hf : IsSShapedFlow f sStar) : Tendsto (deriv f) (𝓝[>] 0) (𝓝 0) :=
  hf.2.2.2.2.2.2.1

/-- Flat left-hand slope limit $\lim_{s \to 1^-} f'(s) = 0$. -/
theorem tendsto_deriv_one (hf : IsSShapedFlow f sStar) : Tendsto (deriv f) (𝓝[<] 1) (𝓝 0) :=
  hf.2.2.2.2.2.2.2.1

/-- Strict positivity $f''(s) > 0$ of the second derivative on $(0, s^*)$. -/
theorem deriv2_pos (hf : IsSShapedFlow f sStar) {s : ℝ} (hs : s ∈ Ioo 0 sStar) :
    0 < deriv (deriv f) s := hf.2.2.2.2.2.2.2.2.1 s hs

/-- Strict negativity $f''(s) < 0$ of the second derivative on $(s^*, 1)$. -/
theorem deriv2_neg (hf : IsSShapedFlow f sStar) {s : ℝ} (hs : s ∈ Ioo sStar 1) :
    deriv (deriv f) s < 0 := hf.2.2.2.2.2.2.2.2.2 s hs

/-- Uniqueness of the interior inflection point of an S-shaped fractional flow. -/
theorem inflection_unique {s₁ s₂ : ℝ} (h₁ : IsSShapedFlow f s₁) (h₂ : IsSShapedFlow f s₂) :
    s₁ = s₂ := by
  rcases lt_trichotomy s₁ s₂ with hlt | rfl | hgt
  · linarith [h₁.deriv2_neg (s := (s₁ + s₂) / 2) ⟨by linarith, by linarith [h₂.lt_one]⟩,
      h₂.deriv2_pos (s := (s₁ + s₂) / 2) ⟨by linarith [h₁.pos], by linarith⟩]
  · rfl
  · linarith [h₁.deriv2_pos (s := (s₁ + s₂) / 2) ⟨by linarith [h₂.pos], by linarith⟩,
      h₂.deriv2_neg (s := (s₁ + s₂) / 2) ⟨by linarith, by linarith [h₁.lt_one]⟩]

/-- Smooth constructor for `IsSShapedFlow` when $f$ is globally differentiable with continuous
derivative satisfying $f'(0) = f'(1) = 0$ and twice differentiable on $(0, 1)$. -/
theorem of_differentiable (hs : sStar ∈ Ioo 0 1) (hf0 : f 0 = 0) (hf1 : f 1 = 1)
    (hf : Differentiable ℝ f) (hcont' : Continuous (deriv f))
    (hdiff' : ∀ s ∈ Ioo 0 1, DifferentiableAt ℝ (deriv f) s)
    (hd0 : deriv f 0 = 0) (hd1 : deriv f 1 = 0)
    (hpos : ∀ s ∈ Ioo 0 sStar, 0 < deriv (deriv f) s)
    (hneg : ∀ s ∈ Ioo sStar 1, deriv (deriv f) s < 0) :
    IsSShapedFlow f sStar :=
  ⟨hs, hf0, hf1, hf.continuous.continuousOn, fun s _ ↦ hf s, hdiff',
    by simpa [hd0] using (hcont'.tendsto 0).mono_left nhdsWithin_le_nhds,
    by simpa [hd1] using (hcont'.tendsto 1).mono_left nhdsWithin_le_nhds, hpos, hneg⟩

/-- The derivative $f'$ of an S-shaped fractional flow is strictly increasing on $(0, s^*]$. -/
theorem strictMonoOn_deriv (hf : IsSShapedFlow f sStar) :
    StrictMonoOn (deriv f) (Ioc 0 sStar) := by
  refine strictMonoOn_of_deriv_pos (convex_Ioc 0 sStar)
    (hf.continuousOn_deriv.mono (Ioc_subset_Ioo_right hf.lt_one)) fun s hs ↦ ?_
  rw [interior_Ioc] at hs; exact hf.deriv2_pos hs

/-- The derivative $f'$ of an S-shaped fractional flow is strictly decreasing on $[s^*, 1)$. -/
theorem strictAntiOn_deriv (hf : IsSShapedFlow f sStar) :
    StrictAntiOn (deriv f) (Ico sStar 1) := by
  refine strictAntiOn_of_deriv_neg (convex_Ico sStar 1)
    (hf.continuousOn_deriv.mono (Ico_subset_Ioo_left hf.pos)) fun s hs ↦ ?_
  rw [interior_Ico] at hs; exact hf.deriv2_neg hs

/-- The inflection point $s^*$ is the strict global maximum of $f'$ on $(0, 1)$. -/
theorem deriv_lt_deriv_inflection (hf : IsSShapedFlow f sStar) {s : ℝ} (hs : s ∈ Ioo 0 1)
    (hne : s ≠ sStar) : deriv f s < deriv f sStar := by
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · exact hf.strictMonoOn_deriv ⟨hs.1, hlt.le⟩ ⟨hf.pos, le_rfl⟩ hlt
  · exact hf.strictAntiOn_deriv ⟨le_rfl, hf.lt_one⟩ ⟨hgt.le, hs.2⟩ hgt

/-- Global upper bound $f'(s) \le f'(s^*)$ on $(0, 1)$. -/
theorem deriv_le_deriv_inflection (hf : IsSShapedFlow f sStar) {s : ℝ} (hs : s ∈ Ioo 0 1) :
    deriv f s ≤ deriv f sStar :=
  (eq_or_ne s sStar).elim (fun h ↦ h ▸ le_rfl) fun hne ↦ (hf.deriv_lt_deriv_inflection hs hne).le

/-- The second derivative of an S-shaped fractional flow vanishes at the inflection point
$s^*$. -/
theorem deriv2_inflection_eq_zero (hf : IsSShapedFlow f sStar) :
    deriv (deriv f) sStar = 0 := by
  have hmax : IsLocalMax (deriv f) sStar := by
    filter_upwards [Ioo_mem_nhds hf.pos hf.lt_one] with s hs using hf.deriv_le_deriv_inflection hs
  exact hmax.deriv_eq_zero

/-- The first derivative of an S-shaped fractional flow is strictly positive on $(0, 1)$. -/
theorem deriv_pos (hf : IsSShapedFlow f sStar) {s : ℝ} (hs : s ∈ Ioo 0 1) :
    0 < deriv f s := by
  rcases le_or_gt s sStar with hle | hgt
  · set t := s / 2
    have ht : 0 < t := half_pos hs.1
    have hts : t < s := half_lt_self hs.1
    have hnn : 0 ≤ deriv f t := le_of_tendsto hf.tendsto_deriv_zero <| by
      filter_upwards [Ioo_mem_nhdsGT ht] with u hu
      exact (hf.strictMonoOn_deriv ⟨hu.1, (hu.2.trans hts).le.trans hle⟩
        ⟨ht, hts.le.trans hle⟩ hu.2).le
    exact hnn.trans_lt (hf.strictMonoOn_deriv ⟨ht, hts.le.trans hle⟩ ⟨hs.1, hle⟩ hts)
  · set t := (s + 1) / 2
    have hst : s < t := by dsimp [t]; linarith [hs.2]
    have ht1 : t < 1 := by dsimp [t]; linarith [hs.2]
    have hnn : 0 ≤ deriv f t := le_of_tendsto hf.tendsto_deriv_one <| by
      filter_upwards [Ioo_mem_nhdsLT ht1] with u hu
      exact (hf.strictAntiOn_deriv ⟨(hgt.trans hst).le, ht1⟩
        ⟨((hgt.trans hst).trans hu.1).le, hu.2⟩ hu.1).le
    exact hnn.trans_lt (hf.strictAntiOn_deriv ⟨hgt.le, hs.2⟩ ⟨(hgt.trans hst).le, ht1⟩ hst)

/-- An S-shaped fractional flow is strictly increasing on $[0, 1]$. -/
theorem strictMonoOn (hf : IsSShapedFlow f sStar) : StrictMonoOn f (Icc 0 1) := by
  refine strictMonoOn_of_deriv_pos (convex_Icc 0 1) hf.continuousOn fun s hs ↦ ?_
  rw [interior_Icc] at hs; exact hf.deriv_pos hs

/-- An S-shaped fractional flow maps $(0, 1)$ strictly into $(0, 1)$. -/
theorem mapsTo_Ioo (hf : IsSShapedFlow f sStar) {s : ℝ} (hs : s ∈ Ioo 0 1) :
    f s ∈ Ioo 0 1 :=
  ⟨hf.map_zero ▸ hf.strictMonoOn (left_mem_Icc.2 zero_le_one) ⟨hs.1.le, hs.2.le⟩ hs.1,
    hf.map_one ▸ hf.strictMonoOn ⟨hs.1.le, hs.2.le⟩ (right_mem_Icc.2 zero_le_one) hs.2⟩

/-- An S-shaped fractional flow maps $[0, 1]$ into $[0, 1]$. -/
theorem mapsTo_Icc (hf : IsSShapedFlow f sStar) {s : ℝ} (hs : s ∈ Icc 0 1) :
    f s ∈ Icc 0 1 :=
  ⟨hf.map_zero ▸ hf.strictMonoOn.monotoneOn (left_mem_Icc.2 zero_le_one) hs hs.1,
    hf.map_one ▸ hf.strictMonoOn.monotoneOn hs (right_mem_Icc.2 zero_le_one) hs.2⟩

/-- An S-shaped fractional flow is strictly convex on $[0, s^*]$. -/
theorem strictConvexOn (hf : IsSShapedFlow f sStar) : StrictConvexOn ℝ (Icc 0 sStar) f := by
  refine StrictMonoOn.strictConvexOn_of_deriv (convex_Icc 0 sStar)
    (hf.continuousOn.mono (Icc_subset_Icc_right hf.lt_one.le)) ?_
  rw [interior_Icc]; exact hf.strictMonoOn_deriv.mono Ioo_subset_Ioc_self

/-- An S-shaped fractional flow is strictly concave on $[s^*, 1]$. -/
theorem strictConcaveOn (hf : IsSShapedFlow f sStar) : StrictConcaveOn ℝ (Icc sStar 1) f := by
  refine StrictAntiOn.strictConcaveOn_of_deriv (convex_Icc sStar 1)
    (hf.continuousOn.mono (Icc_subset_Icc_left hf.pos.le)) ?_
  rw [interior_Icc]; exact hf.strictAntiOn_deriv.mono Ioo_subset_Ico_self

/-- Strict secant-vs-tangent inequality from $(0, 0)$ on $(0, s^*]$: $f(s) < s f'(s)$. -/
theorem lt_mul_deriv_of_mem_Ioc (hf : IsSShapedFlow f sStar) {s : ℝ} (hs : s ∈ Ioc 0 sStar) :
    f s < s * deriv f s := by
  have hcont := hf.continuousOn.mono (Icc_subset_Icc_right (hs.2.trans hf.lt_one.le))
  have hdiff : DifferentiableOn ℝ f (Ioo 0 s) := fun x hx ↦
    (hf.differentiableAt ⟨hx.1, hx.2.trans (hs.2.trans_lt hf.lt_one)⟩).differentiableWithinAt
  obtain ⟨c, hc, hslope⟩ := exists_deriv_eq_slope f hs.1 hcont hdiff
  have hlt := hf.strictMonoOn_deriv ⟨hc.1, hc.2.le.trans hs.2⟩ hs hc.2
  rw [hslope, hf.map_zero, sub_zero, sub_zero, div_lt_iff₀ hs.1] at hlt; linarith

/-- Strict secant-vs-tangent inequality from $(1, 1)$ on $[s^*, 1)$:
$1 - f(s) < (1 - s) f'(s)$. -/
theorem one_sub_lt_mul_deriv_of_mem_Ico (hf : IsSShapedFlow f sStar) {s : ℝ}
    (hs : s ∈ Ico sStar 1) : 1 - f s < (1 - s) * deriv f s := by
  have hcont := hf.continuousOn.mono (Icc_subset_Icc_left (hf.pos.le.trans hs.1))
  have hdiff : DifferentiableOn ℝ f (Ioo s 1) := fun x hx ↦
    (hf.differentiableAt ⟨(hf.pos.trans_le hs.1).trans hx.1, hx.2⟩).differentiableWithinAt
  obtain ⟨c, hc, hslope⟩ := exists_deriv_eq_slope f hs.2 hcont hdiff
  have hlt := hf.strictAntiOn_deriv hs ⟨hs.1.trans hc.1.le, hc.2⟩ hc.1
  rw [hslope, hf.map_one, div_lt_iff₀ (sub_pos.2 hs.2)] at hlt; linarith

/-- Strict secant-vs-tangent inequality at $s^*$ from $(0, 0)$: $f(s^*) < s^* f'(s^*)$. -/
theorem lt_mul_deriv_inflection (hf : IsSShapedFlow f sStar) :
    f sStar < sStar * deriv f sStar :=
  hf.lt_mul_deriv_of_mem_Ioc ⟨hf.pos, le_rfl⟩

/-- Strict secant-vs-tangent inequality at $s^*$ from $(1, 1)$:
$1 - f(s^*) < (1 - s^*) f'(s^*)$. -/
theorem one_sub_lt_mul_deriv_inflection (hf : IsSShapedFlow f sStar) :
    1 - f sStar < (1 - sStar) * deriv f sStar :=
  hf.one_sub_lt_mul_deriv_of_mem_Ico ⟨le_rfl, hf.lt_one⟩

/-- Peak slope bound at the inflection point: $1 < f'(s^*)$. -/
theorem one_lt_deriv_inflection (hf : IsSShapedFlow f sStar) :
    1 < deriv f sStar := by
  linarith [hf.lt_mul_deriv_inflection, hf.one_sub_lt_mul_deriv_inflection,
    show sStar * deriv f sStar + (1 - sStar) * deriv f sStar = deriv f sStar by ring]

end IsSShapedFlow

end SShapedFlow

/-! ### Unit-slope points and unique interior fixed point -/

section UnitSlopeAndFixedPoint

variable {f : ℝ → ℝ} {sStar : ℝ}

/-- Existence and uniqueness of the left unit-slope state $s_1^\dagger \in (0, s^*)$ with
$f'(s_1^\dagger) = 1$. -/
theorem existsUnique_unitSlope_left (hf : IsSShapedFlow f sStar) :
    ∃! s₁, s₁ ∈ Ioo 0 sStar ∧ deriv f s₁ = 1 := by
  simpa only [Pi.sub_apply, sub_eq_zero] using existsUnique_Ioo_of_strictMonoOn_Ioc hf.pos
    ((hf.continuousOn_deriv.mono (Ioc_subset_Ioo_right hf.lt_one)).sub continuousOn_const)
    (fun _ hx _ hy hxy ↦ sub_lt_sub_right (hf.strictMonoOn_deriv hx hy hxy) 1)
    (hf.tendsto_deriv_zero.sub tendsto_const_nhds) (by norm_num)
    (sub_pos.2 hf.one_lt_deriv_inflection)

/-- Existence and uniqueness of the right unit-slope state $s_2^\dagger \in (s^*, 1)$ with
$f'(s_2^\dagger) = 1$. -/
theorem existsUnique_unitSlope_right (hf : IsSShapedFlow f sStar) :
    ∃! s₂, s₂ ∈ Ioo sStar 1 ∧ deriv f s₂ = 1 := by
  simpa only [Pi.sub_apply, sub_eq_zero] using existsUnique_Ioo_of_strictAntiOn_Ico hf.lt_one
    ((hf.continuousOn_deriv.mono (Ico_subset_Ioo_left hf.pos)).sub continuousOn_const)
    (fun _ hx _ hy hxy ↦ sub_lt_sub_right (hf.strictAntiOn_deriv hx hy hxy) 1)
    (sub_pos.2 hf.one_lt_deriv_inflection) (hf.tendsto_deriv_one.sub tendsto_const_nhds)
    (by norm_num)

/-- Unique left unit-slope state $s_1^\dagger \in (0, s^*)$ satisfying $f'(s_1^\dagger) = 1$. -/
def unitSlopeLeft (hf : IsSShapedFlow f sStar) : ℝ :=
  (existsUnique_unitSlope_left hf).choose

theorem unitSlopeLeft_def (hf : IsSShapedFlow f sStar) :
    unitSlopeLeft hf = (existsUnique_unitSlope_left hf).choose := rfl

/-- Membership of `unitSlopeLeft hf` in $(0, s^*)$. -/
theorem unitSlopeLeft_mem (hf : IsSShapedFlow f sStar) : unitSlopeLeft hf ∈ Ioo 0 sStar :=
  (existsUnique_unitSlope_left hf).choose_spec.1.1

/-- Membership of `unitSlopeLeft hf` in $(0, 1)$. -/
theorem unitSlopeLeft_mem_Ioo (hf : IsSShapedFlow f sStar) : unitSlopeLeft hf ∈ Ioo 0 1 :=
  ⟨(unitSlopeLeft_mem hf).1, (unitSlopeLeft_mem hf).2.trans hf.lt_one⟩

@[simp, grind =]
theorem unitSlopeLeft_deriv (hf : IsSShapedFlow f sStar) : deriv f (unitSlopeLeft hf) = 1 :=
  (existsUnique_unitSlope_left hf).choose_spec.1.2

/-- Uniqueness of `unitSlopeLeft hf` among points $s \in (0, s^*)$ satisfying $f'(s) = 1$. -/
theorem unitSlopeLeft_unique (hf : IsSShapedFlow f sStar) {s : ℝ}
    (hs : s ∈ Ioo 0 sStar) (hderiv : deriv f s = 1) : s = unitSlopeLeft hf :=
  (existsUnique_unitSlope_left hf).choose_spec.2 s ⟨hs, hderiv⟩

/-- Unique right unit-slope state $s_2^\dagger \in (s^*, 1)$ satisfying $f'(s_2^\dagger) = 1$. -/
def unitSlopeRight (hf : IsSShapedFlow f sStar) : ℝ :=
  (existsUnique_unitSlope_right hf).choose

theorem unitSlopeRight_def (hf : IsSShapedFlow f sStar) :
    unitSlopeRight hf = (existsUnique_unitSlope_right hf).choose := rfl

/-- Membership of `unitSlopeRight hf` in $(s^*, 1)$. -/
theorem unitSlopeRight_mem (hf : IsSShapedFlow f sStar) : unitSlopeRight hf ∈ Ioo sStar 1 :=
  (existsUnique_unitSlope_right hf).choose_spec.1.1

/-- Membership of `unitSlopeRight hf` in $(0, 1)$. -/
theorem unitSlopeRight_mem_Ioo (hf : IsSShapedFlow f sStar) : unitSlopeRight hf ∈ Ioo 0 1 :=
  ⟨hf.pos.trans (unitSlopeRight_mem hf).1, (unitSlopeRight_mem hf).2⟩

@[simp, grind =]
theorem unitSlopeRight_deriv (hf : IsSShapedFlow f sStar) : deriv f (unitSlopeRight hf) = 1 :=
  (existsUnique_unitSlope_right hf).choose_spec.1.2

/-- Uniqueness of `unitSlopeRight hf` among points $s \in (s^*, 1)$ satisfying $f'(s) = 1$. -/
theorem unitSlopeRight_unique (hf : IsSShapedFlow f sStar) {s : ℝ}
    (hs : s ∈ Ioo sStar 1) (hderiv : deriv f s = 1) : s = unitSlopeRight hf :=
  (existsUnique_unitSlope_right hf).choose_spec.2 s ⟨hs, hderiv⟩

/-- Strict ordering `unitSlopeLeft hf < unitSlopeRight hf` across the inflection point $s^*$. -/
theorem unitSlopeLeft_lt_unitSlopeRight (hf : IsSShapedFlow f sStar) :
    unitSlopeLeft hf < unitSlopeRight hf :=
  (unitSlopeLeft_mem hf).2.trans (unitSlopeRight_mem hf).1

private lemma hasDerivAt_sub_id (hf : IsSShapedFlow f sStar) {s : ℝ} (hs : s ∈ Ioo 0 1) :
    HasDerivAt (fun x ↦ f x - x) (deriv f s - 1) s :=
  (hf.differentiableAt hs).hasDerivAt.fun_sub (hasDerivAt_id' s)

private lemma strictAntiOn_sub_id_left (hf : IsSShapedFlow f sStar) :
    StrictAntiOn (fun s ↦ f s - s) (Icc 0 (unitSlopeLeft hf)) := by
  have hs₁ := unitSlopeLeft_mem hf
  refine strictAntiOn_of_deriv_neg (convex_Icc 0 (unitSlopeLeft hf))
    ((hf.continuousOn.mono (Icc_subset_Icc_right (hs₁.2.trans hf.lt_one).le)).sub continuousOn_id)
    fun s hs ↦ ?_
  rw [interior_Icc] at hs
  rw [(hasDerivAt_sub_id hf ⟨hs.1, hs.2.trans (hs₁.2.trans hf.lt_one)⟩).deriv]
  have hlt := hf.strictMonoOn_deriv ⟨hs.1, (hs.2.trans hs₁.2).le⟩ ⟨hs₁.1, hs₁.2.le⟩ hs.2
  rw [unitSlopeLeft_deriv] at hlt; linarith

private lemma strictAntiOn_sub_id_right (hf : IsSShapedFlow f sStar) :
    StrictAntiOn (fun s ↦ f s - s) (Icc (unitSlopeRight hf) 1) := by
  have hs₂ := unitSlopeRight_mem hf
  refine strictAntiOn_of_deriv_neg (convex_Icc (unitSlopeRight hf) 1)
    ((hf.continuousOn.mono (Icc_subset_Icc_left (hf.pos.trans hs₂.1).le)).sub continuousOn_id)
    fun s hs ↦ ?_
  rw [interior_Icc] at hs
  rw [(hasDerivAt_sub_id hf ⟨(hf.pos.trans hs₂.1).trans hs.1, hs.2⟩).deriv]
  have hlt := hf.strictAntiOn_deriv ⟨hs₂.1.le, hs₂.2⟩ ⟨(hs₂.1.trans hs.1).le, hs.2⟩ hs.1
  rw [unitSlopeRight_deriv] at hlt; linarith

private lemma one_lt_deriv_of_mem_Ioo_unitSlope (hf : IsSShapedFlow f sStar) {s : ℝ}
    (hs : s ∈ Ioo (unitSlopeLeft hf) (unitSlopeRight hf)) : 1 < deriv f s := by
  have hs₁ := unitSlopeLeft_mem hf; have hs₂ := unitSlopeRight_mem hf
  rcases le_or_gt s sStar with hle | hgt
  · have h := hf.strictMonoOn_deriv ⟨hs₁.1, hs₁.2.le⟩ ⟨hs₁.1.trans hs.1, hle⟩ hs.1
    rwa [unitSlopeLeft_deriv] at h
  · have h := hf.strictAntiOn_deriv ⟨hgt.le, hs.2.trans hs₂.2⟩ ⟨hs₂.1.le, hs₂.2⟩ hs.2
    rwa [unitSlopeRight_deriv] at h

private lemma strictMonoOn_sub_id_mid (hf : IsSShapedFlow f sStar) :
    StrictMonoOn (fun s ↦ f s - s) (Icc (unitSlopeLeft hf) (unitSlopeRight hf)) := by
  have hs₁ := unitSlopeLeft_mem_Ioo hf; have hs₂ := unitSlopeRight_mem_Ioo hf
  refine strictMonoOn_of_deriv_pos (convex_Icc (unitSlopeLeft hf) (unitSlopeRight hf))
    ((hf.continuousOn.mono (Icc_subset_Icc hs₁.1.le hs₂.2.le)).sub continuousOn_id) fun s hs ↦ ?_
  rw [interior_Icc] at hs
  rw [(hasDerivAt_sub_id hf ⟨hs₁.1.trans hs.1, hs.2.trans hs₂.2⟩).deriv]
  exact sub_pos.2 (one_lt_deriv_of_mem_Ioo_unitSlope hf hs)

/-- Existence and uniqueness of the interior fixed point $s_c \in (0, 1)$ satisfying
$f(s_c) = s_c$. -/
theorem existsUnique_fixedPoint (hf : IsSShapedFlow f sStar) :
    ∃! sc, sc ∈ Ioo 0 1 ∧ f sc = sc := by
  set s₁ := unitSlopeLeft hf; set s₂ := unitSlopeRight hf
  have hs₁ := unitSlopeLeft_mem_Ioo hf; have hs₂ := unitSlopeRight_mem_Ioo hf
  have hs₁₂ : s₁ < s₂ := unitSlopeLeft_lt_unitSlopeRight hf
  have hg₁ : f s₁ - s₁ < 0 := by
    have h := strictAntiOn_sub_id_left hf (left_mem_Icc.2 hs₁.1.le)
      (right_mem_Icc.2 hs₁.1.le) hs₁.1
    dsimp only at h; rwa [hf.map_zero, sub_zero] at h
  have hg₂ : 0 < f s₂ - s₂ := by
    have h := strictAntiOn_sub_id_right hf (left_mem_Icc.2 hs₂.2.le)
      (right_mem_Icc.2 hs₂.2.le) hs₂.2
    dsimp only at h; rwa [hf.map_one, sub_self] at h
  have hcont_mid : ContinuousOn (fun s ↦ f s - s) (Icc s₁ s₂) :=
    (hf.continuousOn.mono (Icc_subset_Icc hs₁.1.le hs₂.2.le)).sub continuousOn_id
  obtain ⟨sc, hsc_mid, hsc0⟩ := intermediate_value_Icc hs₁₂.le hcont_mid ⟨hg₁.le, hg₂.le⟩
  refine ⟨sc, ⟨⟨hs₁.1.trans_le hsc_mid.1, hsc_mid.2.trans_lt hs₂.2⟩, sub_eq_zero.1 hsc0⟩,
    fun y ⟨hy_mem, hy_eq⟩ ↦ ?_⟩
  have hy0 : f y - y = 0 := sub_eq_zero.2 hy_eq
  by_cases hy₁ : y < s₁
  · have h := strictAntiOn_sub_id_left hf (left_mem_Icc.2 hs₁.1.le) ⟨hy_mem.1.le, hy₁.le⟩ hy_mem.1
    dsimp only at h; rw [hf.map_zero, sub_zero, hy0] at h; exact False.elim (lt_irrefl 0 h)
  · by_cases hy₂ : s₂ < y
    · have h := strictAntiOn_sub_id_right hf ⟨hy₂.le, hy_mem.2.le⟩
        (right_mem_Icc.2 hs₂.2.le) hy_mem.2
      dsimp only at h; rw [hf.map_one, sub_self, hy0] at h; exact False.elim (lt_irrefl 0 h)
    · exact (strictMonoOn_sub_id_mid hf).injOn ⟨not_lt.1 hy₁, not_lt.1 hy₂⟩ hsc_mid
        (hy0.trans hsc0.symm)

/-- Unique interior fixed point $s_c \in (0, 1)$ of an S-shaped fractional flow satisfying
$f(s_c) = s_c$. -/
def fixedPoint (hf : IsSShapedFlow f sStar) : ℝ :=
  (existsUnique_fixedPoint hf).choose

theorem fixedPoint_def (hf : IsSShapedFlow f sStar) :
    fixedPoint hf = (existsUnique_fixedPoint hf).choose := rfl

/-- Membership of the unique interior fixed point `fixedPoint hf` in $(0, 1)$. -/
theorem fixedPoint_mem (hf : IsSShapedFlow f sStar) : fixedPoint hf ∈ Ioo 0 1 :=
  (existsUnique_fixedPoint hf).choose_spec.1.1

/-- Fixed-point equation `f (fixedPoint hf) = fixedPoint hf`. -/
theorem fixedPoint_spec (hf : IsSShapedFlow f sStar) : f (fixedPoint hf) = fixedPoint hf :=
  (existsUnique_fixedPoint hf).choose_spec.1.2

/-- Uniqueness of `fixedPoint hf` among fixed points $s \in (0, 1)$ of $f$. -/
theorem fixedPoint_unique (hf : IsSShapedFlow f sStar) {s : ℝ}
    (hs : s ∈ Ioo 0 1) (heq : f s = s) : s = fixedPoint hf :=
  (existsUnique_fixedPoint hf).choose_spec.2 s ⟨hs, heq⟩

/-- The interior fixed point lies strictly to the right of the left unit-slope point:
$s_1^\dagger < s_c$. -/
theorem unitSlopeLeft_lt_fixedPoint (hf : IsSShapedFlow f sStar) :
    unitSlopeLeft hf < fixedPoint hf := by
  by_contra hle; push Not at hle
  have hs₁ := unitSlopeLeft_mem_Ioo hf; have hsc := fixedPoint_mem hf
  have h := strictAntiOn_sub_id_left hf (left_mem_Icc.2 hs₁.1.le) ⟨hsc.1.le, hle⟩ hsc.1
  dsimp only at h; rw [hf.map_zero, sub_zero, fixedPoint_spec hf, sub_self] at h
  exact lt_irrefl 0 h

/-- The interior fixed point lies strictly to the left of the right unit-slope point:
$s_c < s_2^\dagger$. -/
theorem fixedPoint_lt_unitSlopeRight (hf : IsSShapedFlow f sStar) :
    fixedPoint hf < unitSlopeRight hf := by
  by_contra hle; push Not at hle
  have hs₂ := unitSlopeRight_mem_Ioo hf; have hsc := fixedPoint_mem hf
  have h := strictAntiOn_sub_id_right hf ⟨hle, hsc.2.le⟩ (right_mem_Icc.2 hs₂.2.le) hsc.2
  dsimp only at h; rw [hf.map_one, sub_self, fixedPoint_spec hf, sub_self] at h
  exact lt_irrefl 0 h

/-- The derivative at the interior fixed point strictly exceeds $1$: $1 < f'(s_c)$. -/
theorem one_lt_deriv_fixedPoint (hf : IsSShapedFlow f sStar) :
    1 < deriv f (fixedPoint hf) :=
  one_lt_deriv_of_mem_Ioo_unitSlope hf ⟨unitSlopeLeft_lt_fixedPoint hf,
    fixedPoint_lt_unitSlopeRight hf⟩

/-- Below the interior fixed point $s_c$, the fractional flow lies strictly below the diagonal:
$f(s) < s$ for all $s \in (0, s_c)$. -/
theorem lt_self_of_lt_fixedPoint (hf : IsSShapedFlow f sStar) {s : ℝ}
    (hs : s ∈ Ioo 0 (fixedPoint hf)) : f s < s := by
  by_cases hs₁ : s ≤ unitSlopeLeft hf
  · have h := strictAntiOn_sub_id_left hf
      (left_mem_Icc.2 (unitSlopeLeft_mem_Ioo hf).1.le) ⟨hs.1.le, hs₁⟩ hs.1
    dsimp only at h; rw [hf.map_zero, sub_zero] at h; exact sub_neg.1 h
  · push Not at hs₁
    have h := strictMonoOn_sub_id_mid hf
      ⟨hs₁.le, (hs.2.trans (fixedPoint_lt_unitSlopeRight hf)).le⟩
      ⟨(unitSlopeLeft_lt_fixedPoint hf).le, (fixedPoint_lt_unitSlopeRight hf).le⟩ hs.2
    dsimp only at h; rw [fixedPoint_spec hf, sub_self] at h; exact sub_neg.1 h

/-- Above the interior fixed point $s_c$, the fractional flow lies strictly above the diagonal:
$s < f(s)$ for all $s \in (s_c, 1)$. -/
theorem self_lt_of_fixedPoint_lt (hf : IsSShapedFlow f sStar) {s : ℝ}
    (hs : s ∈ Ioo (fixedPoint hf) 1) : s < f s := by
  by_cases hs₂ : unitSlopeRight hf ≤ s
  · have h := strictAntiOn_sub_id_right hf ⟨hs₂, hs.2.le⟩
      (right_mem_Icc.2 (unitSlopeRight_mem_Ioo hf).2.le) hs.2
    dsimp only at h; rw [hf.map_one, sub_self] at h; exact sub_pos.1 h
  · push Not at hs₂
    have h := strictMonoOn_sub_id_mid hf
      ⟨(unitSlopeLeft_lt_fixedPoint hf).le, (fixedPoint_lt_unitSlopeRight hf).le⟩
      ⟨((unitSlopeLeft_lt_fixedPoint hf).trans hs.1).le, hs₂.le⟩ hs.1
    dsimp only at h; rw [fixedPoint_spec hf, sub_self] at h; exact sub_pos.1 h

end UnitSlopeAndFixedPoint

end ConservationLaw
