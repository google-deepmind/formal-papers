/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Analysis.Convex.Function
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Topology.Semicontinuity.Defs

import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Topology.MetricSpace.Bounded
import Mathlib.Topology.Semicontinuity.Basic

/-!
# Bounded Sublevel Sets, Radial Linear Growth, and Coercivity of Convex Functions

This module develops consequences of the existence of a nonempty bounded sublevel set for a
lower semicontinuous convex function on a closed convex subset of a proper real normed space.
These include radial linear growth outside a ball, boundedness and compactness of all relative
sublevel sets, and global minimum attainment on the domain. For functions on the full space, it
also proves norm coercivity and divergence along the cocompact filter. The classical
bounded-level-set result is discussed in Rockafellar, *Convex Analysis*, Corollary 8.7.1 and
Ruszczyński, *Nonlinear Optimization*, Exercise 2.12.

The results below are implications from the bounded-sublevel hypothesis, not an equivalence
with minimum attainment. For instance, the constant function $f(x)=0$ on $\mathbb{R}$ attains
its minimum everywhere, but each of its nonempty sublevel sets is the entire unbounded real
line.

1. **Closed-domain bounded sublevel theory**:
   - On any proper real normed space `E` and closed convex set `s : Set E`, if `f : E → ℝ` is
     convex and lower semicontinuous on `s` and `{x ∈ s | f x ≤ α}` is nonempty and bounded, then
     `f` exhibits uniform radial linear growth `f x₀ + c * ‖x - x₀‖ ≤ f x` (`c > 0`) outside a
     ball `Metric.ball x₀ R` (`Convex.radial_linear_growth_on_of_isBounded_sublevel`), every
     relative sublevel set `{x ∈ s | f x ≤ β}` is bounded and compact
     (`Convex.isBounded_sublevel_on_of_isBounded_sublevel`,
     `Convex.isCompact_sublevel_on_of_isBounded_sublevel`), and `f` attains a global minimum on `s`
     (`Convex.exists_isMinOn_of_isBounded_sublevel`).

2. **Global bounded sublevel theory, norm coercivity, and cocompact divergence**:
   - Specializing to `s = Set.univ` yields global radial linear growth
     (`Convex.radial_linear_growth_of_isBounded_sublevel`), boundedness and compactness of all
     sublevel sets `{x : E | f x ≤ β}` (`Convex.isBounded_sublevel_of_isBounded_sublevel`,
     `Convex.isCompact_sublevel_of_isBounded_sublevel`), norm coercivity
     (`Convex.exists_norm_le_le_of_isBounded_sublevel`), divergence along the cocompact filter
     (`Convex.tendsto_cocompact_atTop_of_isBounded_sublevel`), and attainment of a global minimum
     on `Set.univ` (`Convex.exists_isMinOn_univ_of_isBounded_sublevel`), together with ergonomic
     `Continuous f` corollaries (`Convex.radial_linear_growth_of_continuous`,
     `Convex.isBounded_sublevel_of_continuous`, `Convex.isCompact_sublevel_of_continuous`,
     `Convex.tendsto_cocompact_atTop_of_continuous`, `Convex.exists_isMinOn_univ_of_continuous`).

3. **Intended-domain benchmark witness and hypothesis-sharpness counterexamples**:
   - Active two-dimensional witness `x ↦ ‖x‖ ^ 2` on `EuclideanSpace ℝ (Fin 2)`
     (`Convex.boundedSublevel_norm_sq_fin2`).
   - Sharpness counterexamples showing failure when nonemptiness of `{x | f x ≤ α}` is omitted
     (`Real.exp` at `α = 0`, `Convex.not_isBounded_sublevel_exp_of_empty_sublevel`), when convexity
     is omitted (`x ↦ min (x ^ 2) 1` at `α = 0`, `Convex.not_isBounded_sublevel_min_sq_one`), or
     when lower semicontinuity on a closed convex domain is omitted (`Set.Ici 0`,
     `Convex.not_exists_isMinOn_Ici_of_not_lowerSemicontinuousOn`).

## Main declarations

* `Convex.radial_linear_growth_on_of_isBounded_sublevel`,
  `Convex.isBounded_sublevel_on_of_isBounded_sublevel`,
  `Convex.isCompact_sublevel_on_of_isBounded_sublevel`,
  `Convex.exists_isMinOn_of_isBounded_sublevel`
* `Convex.radial_linear_growth_of_isBounded_sublevel`,
  `Convex.isBounded_sublevel_of_isBounded_sublevel`,
  `Convex.isCompact_sublevel_of_isBounded_sublevel`,
  `Convex.exists_norm_le_le_of_isBounded_sublevel`,
  `Convex.tendsto_cocompact_atTop_of_isBounded_sublevel`,
  `Convex.exists_isMinOn_univ_of_isBounded_sublevel`
* `Convex.radial_linear_growth_of_continuous`,
  `Convex.isBounded_sublevel_of_continuous`,
  `Convex.isCompact_sublevel_of_continuous`,
  `Convex.tendsto_cocompact_atTop_of_continuous`,
  `Convex.exists_isMinOn_univ_of_continuous`
* `Convex.boundedSublevel_norm_sq_fin2`,
  `Convex.not_isBounded_sublevel_exp_of_empty_sublevel`,
  `Convex.not_isBounded_sublevel_min_sq_one`,
  `Convex.not_exists_isMinOn_Ici_of_not_lowerSemicontinuousOn`

## References

* Pham Duy Khanh, Hoang-Chau Luong, Boris S. Mordukhovich, Dat Ba Tran, *Fundamental Convergence
  Analysis of Sharpness-Aware Minimization*, Advances in Neural Information Processing Systems
  37 (2024), 13149–13182, DOI: 10.52202/079017-0419. The proof of Theorem 3.2(ii) in
  Appendix C.1 (p. 18 of the published paper PDF) uses Ruszczyński's bounded-level-set result
  for smooth convex functions on $\mathbb{R}^n$. The general proper-space statements,
  relative-domain results and explicit examples in this module are local developments.
  The arXiv:2401.08060 preprint is licensed under CC0 1.0.
-/

public section

open Filter Set
open scoped Topology

namespace Convex

/-! ### Bounded sublevel sets on closed convex domains -/

section ClosedDomain

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Convex interpolation point along the segment from `x₀ ∈ s` to `x ∈ s` at radius `R` when
`0 < R ≤ ‖x - x₀‖`, landing in `s ∩ Metric.sphere x₀ R` and satisfying the secant bound. -/
private lemma ray_sphere_mem_and_le {s : Set E} {f : E → ℝ} (hconv : ConvexOn ℝ s f)
    {x₀ x : E} {R : ℝ} (hx₀s : x₀ ∈ s) (hxs : x ∈ s) (hR : 0 < R) (hx : R ≤ ‖x - x₀‖) :
    let t := R / ‖x - x₀‖
    let u := (1 - t) • x₀ + t • x
    u ∈ s ∩ Metric.sphere x₀ R ∧ f u ≤ (1 - t) * f x₀ + t * f x := by
  have hnorm : 0 < ‖x - x₀‖ := hR.trans_le hx
  dsimp only
  set t : ℝ := R / ‖x - x₀‖
  have ht₀ : 0 < t := div_pos hR hnorm
  have ht₁ : t ≤ 1 := (div_le_one hnorm).mpr hx
  set u : E := (1 - t) • x₀ + t • x
  have hu_s : u ∈ s := hconv.1 hx₀s hxs (sub_nonneg.mpr ht₁) ht₀.le (sub_add_cancel 1 t)
  have hu_sph : u ∈ Metric.sphere x₀ R := by
    rw [Metric.mem_sphere, dist_eq_norm, show u - x₀ = t • (x - x₀) by simp [u]; module,
      norm_smul, Real.norm_of_nonneg ht₀.le]
    exact div_mul_cancel₀ R hnorm.ne'
  have hu_le : f u ≤ (1 - t) * f x₀ + t * f x := by
    simpa [u, smul_eq_mul] using
      hconv.2 hx₀s hxs (sub_nonneg.mpr ht₁) ht₀.le (sub_add_cancel 1 t)
  exact ⟨⟨hu_s, hu_sph⟩, hu_le⟩

variable [ProperSpace E]

/-- If `f : E → ℝ` is convex and lower semicontinuous on a closed convex subset `s` of a proper
real normed space `E`, and if `{x ∈ s | f x ≤ α}` is nonempty and bounded, then there exist
`x₀ ∈ s`, `R > 0`, and `c > 0` with `f x₀ ≤ α` and `f x₀ + c * ‖x - x₀‖ ≤ f x` for every `x ∈ s`
satisfying `R ≤ ‖x - x₀‖`. -/
theorem radial_linear_growth_on_of_isBounded_sublevel {s : Set E} {f : E → ℝ} {α : ℝ}
    (hs : IsClosed s) (hconv : ConvexOn ℝ s f) (hlsc : LowerSemicontinuousOn f s)
    (hne : {x ∈ s | f x ≤ α}.Nonempty) (hbdd : Bornology.IsBounded {x ∈ s | f x ≤ α}) :
    ∃ x₀ ∈ s, ∃ R > 0, ∃ c > 0,
      f x₀ ≤ α ∧ ∀ x ∈ s, R ≤ ‖x - x₀‖ → f x₀ + c * ‖x - x₀‖ ≤ f x := by
  obtain ⟨x₀, hx₀s, hfx₀⟩ := hne
  obtain ⟨R₀, hR₀⟩ := (Metric.isBounded_iff_subset_closedBall x₀).mp hbdd
  set R : ℝ := max R₀ 0 + 1
  have hR : 0 < R := by positivity
  set K : Set E := s ∩ Metric.sphere x₀ R
  rcases K.eq_empty_or_nonempty with hK_empty | hK_ne
  · refine ⟨x₀, hx₀s, R, hR, 1, one_pos, hfx₀, fun x hxs hx ↦ ?_⟩
    have hmem := (ray_sphere_mem_and_le hconv hx₀s hxs hR hx).1
    rw [show s ∩ Metric.sphere x₀ R = K from rfl, hK_empty] at hmem
    exact False.elim hmem
  · have hK_comp : IsCompact K :=
      (isCompact_sphere x₀ R).of_isClosed_subset (hs.inter Metric.isClosed_sphere)
        inter_subset_right
    obtain ⟨zStar, ⟨hz_s, hz_sph⟩, hz_min⟩ :=
      LowerSemicontinuousOn.exists_isMinOn hK_ne hK_comp (hlsc.mono inter_subset_left)
    have hα_lt : α < f zStar := by
      by_contra hle
      push Not at hle
      have hz_ball : zStar ∈ Metric.closedBall x₀ R₀ := hR₀ ⟨hz_s, hle⟩
      rw [Metric.mem_closedBall] at hz_ball
      rw [Metric.mem_sphere] at hz_sph
      linarith [le_max_left R₀ 0]
    set δ : ℝ := f zStar - f x₀
    have hδ : 0 < δ := by dsimp [δ]; linarith
    refine ⟨x₀, hx₀s, R, hR, δ / R, div_pos hδ hR, hfx₀, fun x hxs hx ↦ ?_⟩
    have hnorm : 0 < ‖x - x₀‖ := hR.trans_le hx
    obtain ⟨hu_K, hu_le⟩ := ray_sphere_mem_and_le hconv hx₀s hxs hR hx
    have hz_le_u : f zStar ≤ f ((1 - R / ‖x - x₀‖) • x₀ + (R / ‖x - x₀‖) • x) := hz_min hu_K
    have hsec : δ ≤ R / ‖x - x₀‖ * (f x - f x₀) := by linarith
    have hmul : δ * ‖x - x₀‖ ≤ R * (f x - f x₀) := by
      have h1 := mul_le_mul_of_nonneg_right hsec hnorm.le
      rwa [show R / ‖x - x₀‖ * (f x - f x₀) * ‖x - x₀‖ = R * (f x - f x₀) by
        field_simp [hnorm.ne']] at h1
    have hdiv : δ / R * ‖x - x₀‖ ≤ f x - f x₀ := by
      rw [div_mul_eq_mul_div, div_le_iff₀ hR]
      linarith
    linarith

/-- If `f : E → ℝ` is convex and lower semicontinuous on a closed convex subset `s` of a proper
real normed space `E`, and if `{x ∈ s | f x ≤ α}` is nonempty and bounded, then every relative
sublevel set `{x ∈ s | f x ≤ β}` is bounded. -/
theorem isBounded_sublevel_on_of_isBounded_sublevel {s : Set E} {f : E → ℝ} {α : ℝ}
    (hs : IsClosed s) (hconv : ConvexOn ℝ s f) (hlsc : LowerSemicontinuousOn f s)
    (hne : {x ∈ s | f x ≤ α}.Nonempty) (hbdd : Bornology.IsBounded {x ∈ s | f x ≤ α})
    (β : ℝ) : Bornology.IsBounded {x ∈ s | f x ≤ β} := by
  obtain ⟨x₀, _, R, _, c, hc, _, hgrowth⟩ :=
    radial_linear_growth_on_of_isBounded_sublevel hs hconv hlsc hne hbdd
  rw [Metric.isBounded_iff_subset_closedBall x₀]
  refine ⟨max R ((β - f x₀) / c), fun x ⟨hxs, hfx⟩ ↦ ?_⟩
  rw [Metric.mem_closedBall, dist_eq_norm]
  by_cases hxR : ‖x - x₀‖ ≤ R
  · exact hxR.trans (le_max_left _ _)
  · push Not at hxR
    have hle : f x₀ + c * ‖x - x₀‖ ≤ β := (hgrowth x hxs hxR.le).trans hfx
    exact ((le_div_iff₀ hc).mpr (by linarith)).trans (le_max_right _ _)

/-- If `f : E → ℝ` is convex and lower semicontinuous on a closed convex subset `s` of a proper
real normed space `E`, and if `{x ∈ s | f x ≤ α}` is nonempty and bounded, then every relative
sublevel set `{x ∈ s | f x ≤ β}` is compact. -/
theorem isCompact_sublevel_on_of_isBounded_sublevel {s : Set E} {f : E → ℝ} {α : ℝ}
    (hs : IsClosed s) (hconv : ConvexOn ℝ s f) (hlsc : LowerSemicontinuousOn f s)
    (hne : {x ∈ s | f x ≤ α}.Nonempty) (hbdd : Bornology.IsBounded {x ∈ s | f x ≤ α})
    (β : ℝ) : IsCompact {x ∈ s | f x ≤ β} := by
  obtain ⟨v, hv_closed, hv_eq⟩ := lowerSemicontinuousOn_iff_preimage_Iic.mp hlsc β
  have hclosed : IsClosed {x ∈ s | f x ≤ β} := by
    have heq : {x ∈ s | f x ≤ β} = s ∩ v := hv_eq
    rw [heq]
    exact hs.inter hv_closed
  exact Metric.isCompact_of_isClosed_isBounded hclosed
    (isBounded_sublevel_on_of_isBounded_sublevel hs hconv hlsc hne hbdd β)

/-- If `f : E → ℝ` is convex and lower semicontinuous on a closed convex subset `s` of a proper
real normed space `E`, and if `{x ∈ s | f x ≤ α}` is nonempty and bounded, then `f` attains a
global minimum on `s`. -/
theorem exists_isMinOn_of_isBounded_sublevel {s : Set E} {f : E → ℝ} {α : ℝ}
    (hs : IsClosed s) (hconv : ConvexOn ℝ s f) (hlsc : LowerSemicontinuousOn f s)
    (hne : {x ∈ s | f x ≤ α}.Nonempty) (hbdd : Bornology.IsBounded {x ∈ s | f x ≤ α}) :
    ∃ xStar ∈ s, IsMinOn f s xStar := by
  have hK : IsCompact {x ∈ s | f x ≤ α} :=
    isCompact_sublevel_on_of_isBounded_sublevel hs hconv hlsc hne hbdd α
  obtain ⟨xStar, ⟨hxStar_s, hxStar_le⟩, hxStar_min⟩ :=
    LowerSemicontinuousOn.exists_isMinOn hne hK (hlsc.mono fun _ hx ↦ hx.1)
  refine ⟨xStar, hxStar_s, fun x hxs ↦ ?_⟩
  by_cases hfx : f x ≤ α
  · exact hxStar_min ⟨hxs, hfx⟩
  · push Not at hfx
    exact hxStar_le.trans hfx.le

end ClosedDomain

/-! ### Global bounded sublevel sets, coercivity, and minimum attainment -/

section GlobalSublevels

private lemma sep_univ_sublevel_eq {α : Type*} (f : α → ℝ) (γ : ℝ) :
    {x ∈ (Set.univ : Set α) | f x ≤ γ} = {x : α | f x ≤ γ} := by
  ext x
  simp

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [ProperSpace E]

/-- If `f : E → ℝ` is globally convex and lower semicontinuous on a proper real normed space `E`,
and if `{x : E | f x ≤ α}` is nonempty and bounded, then there exist `x₀ : E`, `R > 0`, and `c > 0`
satisfying `f x₀ ≤ α` and `f x₀ + c * ‖x - x₀‖ ≤ f x` whenever `R ≤ ‖x - x₀‖`. -/
theorem radial_linear_growth_of_isBounded_sublevel {f : E → ℝ} {α : ℝ}
    (hconv : ConvexOn ℝ Set.univ f) (hlsc : LowerSemicontinuous f)
    (hne : {x : E | f x ≤ α}.Nonempty) (hbdd : Bornology.IsBounded {x : E | f x ≤ α}) :
    ∃ x₀ : E, ∃ R > 0, ∃ c > 0, f x₀ ≤ α ∧ ∀ x : E, R ≤ ‖x - x₀‖ → f x₀ + c * ‖x - x₀‖ ≤ f x := by
  rw [← sep_univ_sublevel_eq] at hne hbdd
  obtain ⟨x₀, _, R, hR, c, hc, hfx₀, hgrowth⟩ :=
    radial_linear_growth_on_of_isBounded_sublevel isClosed_univ hconv
      (hlsc.lowerSemicontinuousOn Set.univ) hne hbdd
  exact ⟨x₀, R, hR, c, hc, hfx₀, fun x hx ↦ hgrowth x (mem_univ x) hx⟩

/-- If `f : E → ℝ` is globally convex and lower semicontinuous on a proper real normed space `E`,
and if a single nonempty sublevel set `{x : E | f x ≤ α}` is bounded, then every sublevel set
`{x : E | f x ≤ β}` is bounded. -/
theorem isBounded_sublevel_of_isBounded_sublevel {f : E → ℝ} {α : ℝ}
    (hconv : ConvexOn ℝ Set.univ f) (hlsc : LowerSemicontinuous f)
    (hne : {x : E | f x ≤ α}.Nonempty) (hbdd : Bornology.IsBounded {x : E | f x ≤ α})
    (β : ℝ) : Bornology.IsBounded {x : E | f x ≤ β} := by
  rw [← sep_univ_sublevel_eq] at hne hbdd ⊢
  exact isBounded_sublevel_on_of_isBounded_sublevel isClosed_univ hconv
    (hlsc.lowerSemicontinuousOn Set.univ) hne hbdd β

/-- If `f : E → ℝ` is globally convex and lower semicontinuous on a proper real normed space `E`,
and if a single nonempty sublevel set `{x : E | f x ≤ α}` is bounded, then every sublevel set
`{x : E | f x ≤ β}` is compact. -/
theorem isCompact_sublevel_of_isBounded_sublevel {f : E → ℝ} {α : ℝ}
    (hconv : ConvexOn ℝ Set.univ f) (hlsc : LowerSemicontinuous f)
    (hne : {x : E | f x ≤ α}.Nonempty) (hbdd : Bornology.IsBounded {x : E | f x ≤ α})
    (β : ℝ) : IsCompact {x : E | f x ≤ β} :=
  Metric.isCompact_of_isClosed_isBounded (hlsc.isClosed_preimage β)
    (isBounded_sublevel_of_isBounded_sublevel hconv hlsc hne hbdd β)

/-- Norm coercivity: if `f : E → ℝ` is globally convex and lower semicontinuous on a proper real
normed space `E`, and if `{x : E | f x ≤ α}` is nonempty and bounded, then for every threshold
`β : ℝ` there exists `R > 0` such that `β ≤ f x` whenever `R ≤ ‖x‖`. -/
theorem exists_norm_le_le_of_isBounded_sublevel {f : E → ℝ} {α : ℝ}
    (hconv : ConvexOn ℝ Set.univ f) (hlsc : LowerSemicontinuous f)
    (hne : {x : E | f x ≤ α}.Nonempty) (hbdd : Bornology.IsBounded {x : E | f x ≤ α})
    (β : ℝ) : ∃ R > 0, ∀ x : E, R ≤ ‖x‖ → β ≤ f x := by
  obtain ⟨R₀, hR₀⟩ := (Metric.isBounded_iff_subset_closedBall (0 : E)).mp
    (isBounded_sublevel_of_isBounded_sublevel hconv hlsc hne hbdd β)
  refine ⟨max R₀ 0 + 1, by positivity, fun x hx ↦ ?_⟩
  by_contra hlt
  push Not at hlt
  have hmem : x ∈ Metric.closedBall (0 : E) R₀ := hR₀ hlt.le
  rw [Metric.mem_closedBall, dist_zero_right] at hmem
  linarith [le_max_left R₀ 0]

/-- Cocompact coercivity: if `f : E → ℝ` is globally convex and lower semicontinuous on a proper
real normed space `E`, and if `{x : E | f x ≤ α}` is nonempty and bounded, then `f` tends to `+∞`
along `Filter.cocompact E`. -/
theorem tendsto_cocompact_atTop_of_isBounded_sublevel {f : E → ℝ} {α : ℝ}
    (hconv : ConvexOn ℝ Set.univ f) (hlsc : LowerSemicontinuous f)
    (hne : {x : E | f x ≤ α}.Nonempty) (hbdd : Bornology.IsBounded {x : E | f x ≤ α}) :
    Filter.Tendsto f (Filter.cocompact E) Filter.atTop := by
  rw [Filter.tendsto_atTop]
  exact fun β ↦ Filter.mem_of_superset
    (isCompact_sublevel_of_isBounded_sublevel hconv hlsc hne hbdd β).compl_mem_cocompact
    fun _ hx ↦ (lt_of_not_ge hx).le

/-- Global minimum attainment: if `f : E → ℝ` is globally convex and lower semicontinuous on a
proper real normed space `E`, and if `{x : E | f x ≤ α}` is nonempty and bounded, then `f` attains
a global minimum on `Set.univ`. -/
theorem exists_isMinOn_univ_of_isBounded_sublevel {f : E → ℝ} {α : ℝ}
    (hconv : ConvexOn ℝ Set.univ f) (hlsc : LowerSemicontinuous f)
    (hne : {x : E | f x ≤ α}.Nonempty) (hbdd : Bornology.IsBounded {x : E | f x ≤ α}) :
    ∃ xStar : E, IsMinOn f Set.univ xStar := by
  rw [← sep_univ_sublevel_eq] at hne hbdd
  obtain ⟨xStar, _, hmin⟩ := exists_isMinOn_of_isBounded_sublevel isClosed_univ hconv
    (hlsc.lowerSemicontinuousOn Set.univ) hne hbdd
  exact ⟨xStar, hmin⟩

/-! ### Continuous convex specializations -/

/-- Radial linear growth outside a ball for a continuous globally convex function `f : E → ℝ` on a
proper real normed space with a nonempty bounded sublevel set. -/
theorem radial_linear_growth_of_continuous {f : E → ℝ} {α : ℝ}
    (hconv : ConvexOn ℝ Set.univ f) (hcont : Continuous f)
    (hne : {x : E | f x ≤ α}.Nonempty) (hbdd : Bornology.IsBounded {x : E | f x ≤ α}) :
    ∃ x₀ : E, ∃ R > 0, ∃ c > 0, f x₀ ≤ α ∧ ∀ x : E, R ≤ ‖x - x₀‖ → f x₀ + c * ‖x - x₀‖ ≤ f x :=
  radial_linear_growth_of_isBounded_sublevel hconv hcont.lowerSemicontinuous hne hbdd

/-- Boundedness of all sublevel sets `{x : E | f x ≤ β}` for a continuous globally convex function
`f : E → ℝ` on a proper real normed space with a nonempty bounded sublevel set. -/
theorem isBounded_sublevel_of_continuous {f : E → ℝ} {α : ℝ}
    (hconv : ConvexOn ℝ Set.univ f) (hcont : Continuous f)
    (hne : {x : E | f x ≤ α}.Nonempty) (hbdd : Bornology.IsBounded {x : E | f x ≤ α})
    (β : ℝ) : Bornology.IsBounded {x : E | f x ≤ β} :=
  isBounded_sublevel_of_isBounded_sublevel hconv hcont.lowerSemicontinuous hne hbdd β

/-- Compactness of all sublevel sets `{x : E | f x ≤ β}` for a continuous globally convex function
`f : E → ℝ` on a proper real normed space with a nonempty bounded sublevel set. -/
theorem isCompact_sublevel_of_continuous {f : E → ℝ} {α : ℝ}
    (hconv : ConvexOn ℝ Set.univ f) (hcont : Continuous f)
    (hne : {x : E | f x ≤ α}.Nonempty) (hbdd : Bornology.IsBounded {x : E | f x ≤ α})
    (β : ℝ) : IsCompact {x : E | f x ≤ β} :=
  isCompact_sublevel_of_isBounded_sublevel hconv hcont.lowerSemicontinuous hne hbdd β

/-- Divergence along `Filter.cocompact E` for a continuous globally convex function `f : E → ℝ` on
a proper real normed space with a nonempty bounded sublevel set. -/
theorem tendsto_cocompact_atTop_of_continuous {f : E → ℝ} {α : ℝ}
    (hconv : ConvexOn ℝ Set.univ f) (hcont : Continuous f)
    (hne : {x : E | f x ≤ α}.Nonempty) (hbdd : Bornology.IsBounded {x : E | f x ≤ α}) :
    Filter.Tendsto f (Filter.cocompact E) Filter.atTop :=
  tendsto_cocompact_atTop_of_isBounded_sublevel hconv hcont.lowerSemicontinuous hne hbdd

/-- Global minimum attainment on `Set.univ` for a continuous globally convex function `f : E → ℝ`
on a proper real normed space with a nonempty bounded sublevel set. -/
theorem exists_isMinOn_univ_of_continuous {f : E → ℝ} {α : ℝ}
    (hconv : ConvexOn ℝ Set.univ f) (hcont : Continuous f)
    (hne : {x : E | f x ≤ α}.Nonempty) (hbdd : Bornology.IsBounded {x : E | f x ≤ α}) :
    ∃ xStar : E, IsMinOn f Set.univ xStar :=
  exists_isMinOn_univ_of_isBounded_sublevel hconv hcont.lowerSemicontinuous hne hbdd

end GlobalSublevels

/-! ### Intended-domain benchmark witness and hypothesis-sharpness counterexamples -/

section WitnessesAndSharpness

/-- Intended-domain benchmark witness on `EuclideanSpace ℝ (Fin 2)`: the squared norm
`x ↦ ‖x‖ ^ 2` is non-constant, globally convex, and continuous with nonempty bounded `1`-sublevel
set, compact `β`-sublevel sets for every `β : ℝ`, cocompact coercivity, and a global minimizer. -/
theorem boundedSublevel_norm_sq_fin2 :
    (∃ x y : EuclideanSpace ℝ (Fin 2), ‖x‖ ^ 2 ≠ ‖y‖ ^ 2) ∧
      ConvexOn ℝ Set.univ (fun x : EuclideanSpace ℝ (Fin 2) ↦ ‖x‖ ^ 2) ∧
      Continuous (fun x : EuclideanSpace ℝ (Fin 2) ↦ ‖x‖ ^ 2) ∧
      ({x : EuclideanSpace ℝ (Fin 2) | ‖x‖ ^ 2 ≤ 1}.Nonempty ∧
        Bornology.IsBounded {x : EuclideanSpace ℝ (Fin 2) | ‖x‖ ^ 2 ≤ 1}) ∧
      (∀ β : ℝ, IsCompact {x : EuclideanSpace ℝ (Fin 2) | ‖x‖ ^ 2 ≤ β}) ∧
      Filter.Tendsto (fun x : EuclideanSpace ℝ (Fin 2) ↦ ‖x‖ ^ 2)
        (Filter.cocompact (EuclideanSpace ℝ (Fin 2))) Filter.atTop ∧
      ∃ xStar : EuclideanSpace ℝ (Fin 2),
        IsMinOn (fun x : EuclideanSpace ℝ (Fin 2) ↦ ‖x‖ ^ 2) Set.univ xStar := by
  have hnonconst : ∃ x y : EuclideanSpace ℝ (Fin 2), ‖x‖ ^ 2 ≠ ‖y‖ ^ 2 := by
    let e₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
    have he₀ : 1 ≤ ‖e₀‖ := by simpa [e₀] using PiLp.norm_apply_le e₀ 0
    exact ⟨0, e₀, by simp; nlinarith⟩
  have hconv : ConvexOn ℝ Set.univ (fun x : EuclideanSpace ℝ (Fin 2) ↦ ‖x‖ ^ 2) := by
    refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
    simp only [smul_eq_mul]
    calc ‖a • x + b • y‖ ^ 2
        ≤ (a * ‖x‖ + b * ‖y‖) ^ 2 := by
          have htri : ‖a • x + b • y‖ ≤ a * ‖x‖ + b * ‖y‖ :=
            (norm_add_le _ _).trans (by
              rw [norm_smul, norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb])
          exact sq_le_sq' (by linarith [norm_nonneg (a • x + b • y)]) htri
      _ = a * (a + b) * ‖x‖ ^ 2 + b * (a + b) * ‖y‖ ^ 2 - a * b * (‖x‖ - ‖y‖) ^ 2 := by ring
      _ ≤ a * ‖x‖ ^ 2 + b * ‖y‖ ^ 2 := by
          rw [hab, mul_one, mul_one]
          linarith [mul_nonneg (mul_nonneg ha hb) (sq_nonneg (‖x‖ - ‖y‖))]
  have hcont : Continuous (fun x : EuclideanSpace ℝ (Fin 2) ↦ ‖x‖ ^ 2) :=
    continuous_norm.pow 2
  have hne : {x : EuclideanSpace ℝ (Fin 2) | ‖x‖ ^ 2 ≤ 1}.Nonempty :=
    ⟨0, by simp⟩
  have hbdd : Bornology.IsBounded {x : EuclideanSpace ℝ (Fin 2) | ‖x‖ ^ 2 ≤ 1} := by
    rw [Metric.isBounded_iff_subset_closedBall 0]
    refine ⟨1, fun x hx ↦ ?_⟩
    rw [Metric.mem_closedBall, dist_zero_right]
    nlinarith [norm_nonneg x, show ‖x‖ ^ 2 ≤ 1 from hx]
  exact ⟨hnonconst, hconv, hcont, ⟨hne, hbdd⟩,
    isCompact_sublevel_of_continuous hconv hcont hne hbdd,
    tendsto_cocompact_atTop_of_continuous hconv hcont hne hbdd,
    exists_isMinOn_univ_of_continuous hconv hcont hne hbdd⟩

/-- Sharpness of nonemptiness of `{x | f x ≤ α}`: on `ℝ`, `Real.exp` is continuous and globally
convex and its `0`-sublevel set is empty (hence bounded), yet `{x : ℝ | Real.exp x ≤ 1}` is
unbounded and `Real.exp` attains no global minimum on `Set.univ`. -/
theorem not_isBounded_sublevel_exp_of_empty_sublevel :
    ConvexOn ℝ Set.univ Real.exp ∧
      Continuous Real.exp ∧
      {x : ℝ | Real.exp x ≤ 0} = ∅ ∧
      Bornology.IsBounded {x : ℝ | Real.exp x ≤ 0} ∧
      ¬ Bornology.IsBounded {x : ℝ | Real.exp x ≤ 1} ∧
      ¬ ∃ xStar : ℝ, IsMinOn Real.exp Set.univ xStar := by
  have hempty : {x : ℝ | Real.exp x ≤ 0} = ∅ := by
    ext x
    simp [(Real.exp_pos x).not_ge]
  refine ⟨convexOn_exp, Real.continuous_exp, hempty, ?_, ?_, ?_⟩
  · rw [hempty]
    exact Bornology.isBounded_empty
  · intro hbdd
    obtain ⟨R, hR⟩ := (Metric.isBounded_iff_subset_closedBall (0 : ℝ)).mp hbdd
    let x : ℝ := -(max R 0 + 1)
    have hx_mem : x ∈ {y : ℝ | Real.exp y ≤ 1} :=
      Real.exp_le_one_iff.mpr (by dsimp [x]; linarith [le_max_right R 0])
    have hx_ball : x ∈ Metric.closedBall (0 : ℝ) R := hR hx_mem
    rw [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs,
      show |x| = max R 0 + 1 by dsimp [x]; rw [abs_neg, abs_of_pos (by positivity)]] at hx_ball
    linarith [le_max_left R 0]
  · rintro ⟨xStar, hmin⟩
    have hle : Real.exp xStar ≤ Real.exp (xStar - 1) := hmin (mem_univ (xStar - 1))
    linarith [Real.exp_strictMono (show xStar - 1 < xStar by linarith)]

/-- Sharpness of convexity: on `ℝ`, the continuous non-convex function `x ↦ min (x ^ 2) 1` has
nonempty bounded `0`-sublevel set `{0}`, yet its `1`-sublevel set is all of `ℝ` and hence
unbounded. -/
theorem not_isBounded_sublevel_min_sq_one :
    Continuous (fun x : ℝ ↦ min (x ^ 2) 1) ∧
      {x : ℝ | min (x ^ 2) 1 ≤ 0}.Nonempty ∧
      Bornology.IsBounded {x : ℝ | min (x ^ 2) 1 ≤ 0} ∧
      ¬ ConvexOn ℝ Set.univ (fun x : ℝ ↦ min (x ^ 2) 1) ∧
      ¬ Bornology.IsBounded {x : ℝ | min (x ^ 2) 1 ≤ 1} := by
  refine ⟨(continuous_pow 2).min continuous_const, ⟨0, by norm_num⟩, ?_, ?_, ?_⟩
  · rw [Metric.isBounded_iff_subset_closedBall (0 : ℝ)]
    refine ⟨0, fun x hx ↦ ?_⟩
    have hsq : x ^ 2 ≤ 0 := by
      have hx' : min (x ^ 2) 1 ≤ 0 := hx
      rcases min_cases (x ^ 2) 1 with ⟨hmin, _⟩ | ⟨hmin, _⟩ <;> linarith
    have hx0 : x = 0 := by nlinarith [sq_nonneg x]
    simp [hx0]
  · intro hconv
    have hmid := hconv.2 (mem_univ (0 : ℝ)) (mem_univ (2 : ℝ))
      (show (0 : ℝ) ≤ 1 / 2 by norm_num) (show (0 : ℝ) ≤ 1 / 2 by norm_num) (by norm_num)
    norm_num at hmid
  · intro hbdd
    obtain ⟨R, hR⟩ := (Metric.isBounded_iff_subset_closedBall (0 : ℝ)).mp hbdd
    let x : ℝ := max R 0 + 1
    have hx_mem : x ∈ {y : ℝ | min (y ^ 2) 1 ≤ 1} := Set.mem_ofPred.mpr (min_le_right _ _)
    have hx_ball : x ∈ Metric.closedBall (0 : ℝ) R := hR hx_mem
    rw [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs,
      abs_of_pos (by dsimp [x]; positivity)] at hx_ball
    dsimp [x] at hx_ball
    linarith [le_max_left R 0]

/-- Sharpness of lower semicontinuity on closed convex domains: on the closed ray `Set.Ici 0 ⊆ ℝ`,
the function `x ↦ if x ≤ 0 then 1 else x` is convex with nonempty bounded `(1 / 2)`-sublevel set
`Set.Ioc 0 (1 / 2)`, yet fails lower semicontinuity at `0`, has noncompact `(1 / 2)`-sublevel set,
and attains no minimum on `Set.Ici 0`. -/
theorem not_exists_isMinOn_Ici_of_not_lowerSemicontinuousOn :
    let h : ℝ → ℝ := fun x ↦ if x ≤ 0 then 1 else x
    IsClosed (Set.Ici (0 : ℝ)) ∧
      ConvexOn ℝ (Set.Ici (0 : ℝ)) h ∧
      {x ∈ Set.Ici (0 : ℝ) | h x ≤ 1 / 2}.Nonempty ∧
      Bornology.IsBounded {x ∈ Set.Ici (0 : ℝ) | h x ≤ 1 / 2} ∧
      ¬ LowerSemicontinuousOn h (Set.Ici (0 : ℝ)) ∧
      ¬ IsCompact {x ∈ Set.Ici (0 : ℝ) | h x ≤ 1 / 2} ∧
      ¬ ∃ xStar ∈ Set.Ici (0 : ℝ), IsMinOn h (Set.Ici (0 : ℝ)) xStar := by
  dsimp only
  let h : ℝ → ℝ := fun x ↦ if x ≤ 0 then 1 else x
  have heq_pos : ∀ z : ℝ, 0 < z → h z = z := fun z hz ↦ by
    dsimp [h]; split_ifs with hz0 <;> linarith
  have heq_nonpos : ∀ z : ℝ, z ≤ 0 → h z = 1 := fun z hz ↦ by
    dsimp [h]; split_ifs; rfl
  have hle_self : ∀ z : ℝ, 0 ≤ z → z ≤ h z := fun z hz ↦ by
    dsimp [h]; split_ifs with hz0 <;> linarith
  have hconv : ConvexOn ℝ (Set.Ici (0 : ℝ)) h := by
    refine ⟨convex_Ici 0, fun x hx y hy a b ha hb hab ↦ ?_⟩
    simp only [smul_eq_mul]
    have hx0 : 0 ≤ x := hx
    have hy0 : 0 ≤ y := hy
    by_cases hcomb : a * x + b * y ≤ 0
    · have hax_eq : a * h x = a := by
        rcases eq_or_lt_of_le ha with rfl | hap
        · simp
        · rw [heq_nonpos x (by nlinarith [mul_nonneg hb hy0]), mul_one]
      have hby_eq : b * h y = b := by
        rcases eq_or_lt_of_le hb with rfl | hbp
        · simp
        · rw [heq_nonpos y (by nlinarith [mul_nonneg ha hx0]), mul_one]
      rw [heq_nonpos _ hcomb, hax_eq, hby_eq, hab]
    · push Not at hcomb
      rw [heq_pos _ hcomb]
      exact add_le_add (mul_le_mul_of_nonneg_left (hle_self x hx0) ha)
        (mul_le_mul_of_nonneg_left (hle_self y hy0) hb)
  have hne : {x ∈ Set.Ici (0 : ℝ) | h x ≤ 1 / 2}.Nonempty := ⟨1 / 4, by norm_num [h]⟩
  have hbdd : Bornology.IsBounded {x ∈ Set.Ici (0 : ℝ) | h x ≤ 1 / 2} := by
    rw [Metric.isBounded_iff_subset_closedBall (0 : ℝ)]
    refine ⟨1 / 2, fun x ⟨hx0, hxh⟩ ↦ ?_⟩
    rw [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs, abs_of_nonneg hx0]
    exact (hle_self x hx0).trans hxh
  have hnot_compact : ¬ IsCompact {x ∈ Set.Ici (0 : ℝ) | h x ≤ 1 / 2} := by
    intro hK
    have h0_cl : (0 : ℝ) ∈ closure {x ∈ Set.Ici (0 : ℝ) | h x ≤ 1 / 2} := by
      rw [Metric.mem_closure_iff]
      intro ε hε
      let δ : ℝ := min (ε / 2) (1 / 2)
      have hδ_pos : 0 < δ := by dsimp [δ]; positivity
      refine ⟨δ, ⟨Set.mem_Ici.mpr hδ_pos.le, ?_⟩, ?_⟩
      · rw [heq_pos δ hδ_pos]; exact min_le_right _ _
      · rw [Real.dist_eq, zero_sub, abs_neg, abs_of_pos hδ_pos]
        exact (min_le_left _ _).trans_lt (half_lt_self hε)
    have h0_mem : (0 : ℝ) ∈ {x ∈ Set.Ici (0 : ℝ) | h x ≤ 1 / 2} :=
      hK.isClosed.closure_eq ▸ h0_cl
    norm_num [h] at h0_mem
  have hnot_lsc : ¬ LowerSemicontinuousOn h (Set.Ici (0 : ℝ)) := fun hlsc ↦
    hnot_compact (isCompact_sublevel_on_of_isBounded_sublevel isClosed_Ici hconv hlsc hne hbdd
      (1 / 2))
  have hnot_min : ¬ ∃ xStar ∈ Set.Ici (0 : ℝ), IsMinOn h (Set.Ici (0 : ℝ)) xStar := by
    rintro ⟨xStar, _, hmin⟩
    have hv_pos : 0 < h xStar := by dsimp [h]; split_ifs with hx0 <;> linarith
    let y : ℝ := min (h xStar / 2) (1 / 2)
    have hy_pos : 0 < y := by dsimp [y]; positivity
    have hle : h xStar ≤ h y := hmin (Set.mem_Ici.mpr hy_pos.le)
    rw [heq_pos y hy_pos] at hle
    linarith [min_le_left (h xStar / 2) (1 / 2)]
  exact ⟨isClosed_Ici, hconv, hne, hbdd, hnot_lsc, hnot_compact, hnot_min⟩

end WitnessesAndSharpness

end Convex
