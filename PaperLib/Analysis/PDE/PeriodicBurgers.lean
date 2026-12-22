module

public import PaperLib.Analysis.PDE.CharacteristicTransport
public import Mathlib.Algebra.Ring.Periodic

import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic

/-!
# Periodic Conservation-Law Mass, Pre-Breaking Burgers Flows, and Box Rarefaction–Shock Waves

This module extends `PaperLib.Analysis.PDE.ConservationLaw` and
`PaperLib.Analysis.PDE.CharacteristicTransport` with:

1. **Periodic mass conservation** (`periodicMass`) for classical solutions of scalar conservation
   laws $\partial_t u + \partial_x (f(u)) = 0$ on convex time intervals.
2. **Pre-breaking classical implicit solutions** (`burgersFoot`, `burgersClassicalSol`) of
   inviscid Burgers' equation $\partial_t u + u \partial_x u = 0$, including the implicit identity,
   periodicity preservation, partial derivatives, classical PDE verification on $[0, 1 / M)$,
   slope blow-up $-M / (1 - t M) \to -\infty$ as $t \to (1 / M)^-$, and characteristic crossing
   past breaking time.
3. **Exact Burgers box rarefaction–shock entropy wave** (`burgersBoxSol`) for
   $A \mathbf{1}_{[-a, a]}$ with interaction time $t_* = 4 a / A$, $C^1$ Rankine–Hugoniot / strict
   Lax shock trajectory (`burgersBoxShockPos`), classical PDE satisfaction on all four smooth
   regions, and exact constant total mass $2 a A$ for all $t \ge 0$.
4. **Canonical sine-wave witnesses** for $u_0(\theta) = \sin \theta + c$ with breaking time
   $T_b = 1$, constant $2\pi$-periodic mass $2\pi c$ on $[0, 1)$, slope blow-up at $\theta = \pi$,
   and non-injective characteristics for every $t > 1$.

## Main declarations

* `TauCeti.PDE.periodicMass`, `TauCeti.PDE.periodicMass_eq_of_periodic`,
  `TauCeti.PDE.hasDerivAt_periodicMass_eq_zero`,
  `TauCeti.PDE.hasDerivAt_periodicMass_eq_zero_of_continuousOn`,
  `TauCeti.PDE.periodicMass_const_of_isClassicalConservationSolution`.
* `TauCeti.PDE.burgersFoot`, `TauCeti.PDE.burgersClassicalSol`,
  `TauCeti.PDE.burgersFoot_charMap`, `TauCeti.PDE.charMap_burgersFoot`,
  `TauCeti.PDE.burgersClassicalSol_implicit`, `TauCeti.PDE.burgersClassicalSol_periodic`,
  `TauCeti.PDE.hasDerivAt_burgersFoot_space`, `TauCeti.PDE.hasDerivAt_burgersFoot_time`,
  `TauCeti.PDE.hasDerivAt_burgersClassicalSol_space`,
  `TauCeti.PDE.hasDerivAt_burgersClassicalSol_time`,
  `TauCeti.PDE.isQuasilinearTransportSolution_burgersClassicalSol`,
  `TauCeti.PDE.isClassicalConservationSolution_burgersClassicalSol`,
  `TauCeti.PDE.periodicMass_burgersClassicalSol_eq`,
  `TauCeti.PDE.deriv_burgersClassicalSol_at_charMap`,
  `TauCeti.PDE.tendsto_deriv_burgersClassicalSol_atBot`,
  `TauCeti.PDE.not_injective_charMap_of_deriv_lt_neg_inv`,
  `TauCeti.PDE.not_injective_charMap_of_periodic`.
* `TauCeti.PDE.burgersBoxInteractionTime`, `TauCeti.PDE.burgersBoxShockPos`,
  `TauCeti.PDE.burgersBoxShockLeftState`, `TauCeti.PDE.burgersBoxSol`,
  `TauCeti.PDE.hasDerivAt_burgersBoxShockPos`, `TauCeti.PDE.isStrictLaxShock_burgersBoxShock`,
  `TauCeti.PDE.isClassicalConservationSolution_burgersBoxSol_{left,fan,plateau,right}`,
  `TauCeti.PDE.integral_burgersBoxSol_eq`, `TauCeti.PDE.burgersBoxShockPos_pi_div_four_le`,
  `TauCeti.PDE.periodicMass_burgersBoxSol_pi_div_four`.
* `TauCeti.PDE.bijective_charMap_sin_add_const`,
  `TauCeti.PDE.burgersClassicalSol_sin_add_const_periodic`,
  `TauCeti.PDE.isClassicalConservationSolution_burgersClassicalSol_sin_add_const`,
  `TauCeti.PDE.periodicMass_burgersClassicalSol_sin_add_const`,
  `TauCeti.PDE.deriv_burgersClassicalSol_sin_add_const_pi`,
  `TauCeti.PDE.tendsto_deriv_burgersClassicalSol_sin_add_const_pi_atBot`,
  `TauCeti.PDE.not_injective_charMap_sin_add_const`.

## References

* Chun Kit Hung, Shingyu Leung, *A Simple Embedding Method for Scalar Hyperbolic Conservation
  Laws on Implicit Surfaces*, arXiv:2307.07151 (2023) (source licensed under CC BY 4.0).
-/

@[expose] public section

noncomputable section

namespace TauCeti.PDE

open Set Filter Topology MeasureTheory
open scoped Real

/-! ### Periodic mass conservation for scalar conservation laws -/

section PeriodicMass

/-- Total mass of a scalar profile `g : ℝ → ℝ` over one period `[a, a + L]`,
defined as $\int_a^{a + L} g(x) \, dx$. -/
def periodicMass (a L : ℝ) (g : ℝ → ℝ) : ℝ :=
  ∫ x in a..(a + L), g x

theorem periodicMass_def (a L : ℝ) (g : ℝ → ℝ) :
    periodicMass a L g = ∫ x in a..(a + L), g x := rfl

@[simp, grind =]
theorem periodicMass_zero (a : ℝ) (g : ℝ → ℝ) : periodicMass a 0 g = 0 := by
  rw [periodicMass_def, add_zero, intervalIntegral.integral_same]

@[simp]
theorem periodicMass_const (a L c : ℝ) : periodicMass a L (fun _ ↦ c) = L * c := by
  rw [periodicMass_def, intervalIntegral.integral_const, smul_eq_mul]; ring

/-- Shift invariance of `periodicMass` for `L`-periodic profiles `g : ℝ → ℝ`. -/
theorem periodicMass_eq_of_periodic {L : ℝ} {g : ℝ → ℝ} (hg : Function.Periodic g L) (a b : ℝ) :
    periodicMass a L g = periodicMass b L g := by
  rw [periodicMass_def, periodicMass_def]; exact hg.intervalIntegral_add_eq a b

/-- Zero time derivative of periodic mass under dominated Leibniz differentiation for a classical
conservation-law solution with equal period endpoints `u (t₀, a + L) = u (t₀, a)`. -/
theorem hasDerivAt_periodicMass_eq_zero {f : ℝ → ℝ} {I s : Set ℝ} {u : ℝ × ℝ → ℝ}
    {bound : ℝ → ℝ} {a L t₀ : ℝ} (hs : s ∈ 𝓝 t₀) (hsI : s ⊆ I)
    (hu_meas : ∀ᶠ t in 𝓝 t₀,
      AEStronglyMeasurable (fun x ↦ u (t, x)) (volume.restrict (uIoc a (a + L))))
    (hu_int : IntervalIntegrable (fun x ↦ u (t₀, x)) volume a (a + L))
    (hut_meas : AEStronglyMeasurable (fun x ↦ deriv (fun τ ↦ u (τ, x)) t₀)
      (volume.restrict (uIoc a (a + L))))
    (hbound : ∀ᵐ x ∂volume, x ∈ uIoc a (a + L) →
      ∀ t ∈ s, ‖deriv (fun τ ↦ u (τ, x)) t‖ ≤ bound x)
    (hbound_int : IntervalIntegrable bound volume a (a + L))
    (hsol : IsClassicalConservationSolution f I (uIcc a (a + L)) u)
    (hper : u (t₀, a + L) = u (t₀, a)) :
    HasDerivAt (fun t ↦ periodicMass a L (fun x ↦ u (t, x))) 0 t₀ := by
  have hsol' := isClassicalConservationSolution_iff.mp hsol
  obtain ⟨hut_int, hleib⟩ := intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
    hs hu_meas hu_int hut_meas hbound hbound_int
    (Eventually.of_forall fun x hx t ht ↦ (hsol' t (hsI ht) x (uIoc_subset_uIcc hx)).1.hasDerivAt)
  have hflux_deriv : ∀ x ∈ uIcc a (a + L),
      HasDerivAt (fun y ↦ -(f (u (t₀, y)))) (deriv (fun τ ↦ u (τ, x)) t₀) x := fun x hx ↦ by
    obtain ⟨_, hfx, hpde⟩ := hsol' t₀ (hsI (mem_of_mem_nhds hs)) x hx
    exact hfx.hasDerivAt.neg.congr_deriv (by linarith)
  have hint_zero : (∫ x in a..(a + L), deriv (fun τ ↦ u (τ, x)) t₀) = 0 := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hflux_deriv hut_int, hper]; ring
  rw [hint_zero] at hleib
  exact hleib.congr_of_eventuallyEq (Eventually.of_forall fun t ↦ (periodicMass_def a L _).symm)

/-- Zero time derivative of periodic mass under joint continuity of `u` and `∂ₜ u` on
`s × uIcc a (a + L)` for a neighborhood `s ∈ 𝓝 t₀` contained in `I`. -/
theorem hasDerivAt_periodicMass_eq_zero_of_continuousOn {f : ℝ → ℝ} {I s : Set ℝ}
    {u : ℝ × ℝ → ℝ} {a L t₀ : ℝ} (hs : s ∈ 𝓝 t₀) (hsI : s ⊆ I)
    (hu_cont : ContinuousOn u (s ×ˢ uIcc a (a + L)))
    (hut_cont : ContinuousOn (fun q : ℝ × ℝ ↦ deriv (fun τ ↦ u (τ, q.2)) q.1)
      (s ×ˢ uIcc a (a + L)))
    (hsol : IsClassicalConservationSolution f I (uIcc a (a + L)) u)
    (hper : u (t₀, a + L) = u (t₀, a)) :
    HasDerivAt (fun t ↦ periodicMass a L (fun x ↦ u (t, x))) 0 t₀ := by
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp hs
  set K : Set ℝ := Metric.closedBall t₀ (ε / 2)
  have hKs : K ⊆ s := (Metric.closedBall_subset_ball (by linarith)).trans hball
  obtain ⟨C, hC⟩ :=
    ((isCompact_closedBall t₀ (ε / 2)).prod isCompact_uIcc).exists_bound_of_continuousOn
      (hut_cont.mono (prod_mono_left hKs))
  have hslice : ∀ t ∈ s, ContinuousOn (fun x ↦ u (t, x)) (uIcc a (a + L)) := fun t ht ↦
    hu_cont.comp (continuousOn_const.prodMk continuousOn_id) (fun x hx ↦ ⟨ht, hx⟩)
  exact hasDerivAt_periodicMass_eq_zero (Metric.closedBall_mem_nhds t₀ (by linarith))
    (hKs.trans hsI)
    (Filter.eventually_of_mem hs fun t ht ↦
      ((hslice t ht).mono uIoc_subset_uIcc).aestronglyMeasurable measurableSet_uIoc)
    (hslice t₀ (mem_of_mem_nhds hs)).intervalIntegrable
    (((hut_cont.comp (continuousOn_const.prodMk continuousOn_id)
      (fun x hx ↦ ⟨mem_of_mem_nhds hs, hx⟩)).mono uIoc_subset_uIcc).aestronglyMeasurable
      measurableSet_uIoc)
    (Eventually.of_forall fun x hx t ht ↦ hC (t, x) ⟨ht, uIoc_subset_uIcc hx⟩)
    intervalIntegrable_const hsol hper

private lemma continuousOn_periodicMass_Icc {u : ℝ × ℝ → ℝ} {a L t₁ t₂ : ℝ}
    (hu_cont : ContinuousOn u (Icc t₁ t₂ ×ˢ uIcc a (a + L))) :
    ContinuousOn (fun t ↦ periodicMass a L (fun x ↦ u (t, x))) (Icc t₁ t₂) := by
  obtain ⟨C, hC⟩ := (isCompact_Icc.prod isCompact_uIcc).exists_bound_of_continuousOn hu_cont
  have hfin : volume (uIoc a (a + L)) < ⊤ :=
    (measure_mono uIoc_subset_uIcc).trans_lt isCompact_uIcc.measure_lt_top
  have : Fact (volume (uIoc a (a + L)) < ⊤) := ⟨hfin⟩
  have hbochner : ContinuousOn (fun t ↦ ∫ x in uIoc a (a + L), u (t, x)) (Icc t₁ t₂) :=
    continuousOn_of_dominated
      (fun t ht ↦ ((hu_cont.comp (continuousOn_const.prodMk continuousOn_id)
        (fun x hx ↦ ⟨ht, hx⟩)).mono uIoc_subset_uIcc).aestronglyMeasurable measurableSet_uIoc)
      (fun t ht ↦ (ae_restrict_iff' measurableSet_uIoc).mpr <|
        Eventually.of_forall fun x hx ↦ hC (t, x) ⟨ht, uIoc_subset_uIcc hx⟩)
      (integrable_const C)
      ((ae_restrict_iff' measurableSet_uIoc).mpr <| Eventually.of_forall fun x hx ↦
        hu_cont.comp (continuousOn_id.prodMk continuousOn_const)
          (fun t ht ↦ ⟨ht, uIoc_subset_uIcc hx⟩))
  have hrewrite : (fun t ↦ periodicMass a L (fun x ↦ u (t, x))) =
      fun t ↦ (if a ≤ a + L then (1 : ℝ) else -1) • ∫ x in uIoc a (a + L), u (t, x) :=
    funext fun t ↦ by rw [periodicMass_def, intervalIntegral.intervalIntegral_eq_integral_uIoc]
  rw [hrewrite]
  exact hbochner.const_smul (if a ≤ a + L then (1 : ℝ) else -1)

/-- Periodic mass conservation on convex time intervals: if `u` is a classical conservation
solution on `I × uIcc a (a + L)` with `I` convex, `u` and `∂ₜ u` jointly continuous on
`I × uIcc a (a + L)`, and `u (t, a + L) = u (t, a)` for all `t ∈ I`, then
`t ↦ periodicMass a L (fun x ↦ u (t, x))` is constant on `I`. -/
theorem periodicMass_const_of_isClassicalConservationSolution {f : ℝ → ℝ} {I : Set ℝ}
    {u : ℝ × ℝ → ℝ} {a L t₁ t₂ : ℝ} (hI : Convex ℝ I)
    (hu_cont : ContinuousOn u (I ×ˢ uIcc a (a + L)))
    (hut_cont : ContinuousOn (fun q : ℝ × ℝ ↦ deriv (fun τ ↦ u (τ, q.2)) q.1)
      (I ×ˢ uIcc a (a + L)))
    (hsol : IsClassicalConservationSolution f I (uIcc a (a + L)) u)
    (hper : ∀ t ∈ I, u (t, a + L) = u (t, a)) (ht₁ : t₁ ∈ I) (ht₂ : t₂ ∈ I) :
    periodicMass a L (fun x ↦ u (t₁, x)) = periodicMass a L (fun x ↦ u (t₂, x)) := by
  suffices hle : ∀ s₁ s₂, s₁ ∈ I → s₂ ∈ I → s₁ ≤ s₂ →
      periodicMass a L (fun x ↦ u (s₁, x)) = periodicMass a L (fun x ↦ u (s₂, x)) by
    rcases le_total t₁ t₂ with h | h
    · exact hle t₁ t₂ ht₁ ht₂ h
    · exact (hle t₂ t₁ ht₂ ht₁ h).symm
  intro s₁ s₂ hs₁ hs₂ hle
  rcases hle.eq_or_lt with rfl | hlt
  · rfl
  have hIcc : Icc s₁ s₂ ⊆ I := hI.ordConnected.out hs₁ hs₂
  have hsub : Ioo s₁ s₂ ⊆ I := Ioo_subset_Icc_self.trans hIcc
  obtain ⟨_, _, hslope⟩ := exists_hasDerivAt_eq_slope
    (fun t ↦ periodicMass a L (fun x ↦ u (t, x))) (fun _ ↦ 0) hlt
    (continuousOn_periodicMass_Icc (hu_cont.mono (prod_mono_left hIcc)))
    (fun t ht ↦ hasDerivAt_periodicMass_eq_zero_of_continuousOn (isOpen_Ioo.mem_nhds ht) hsub
      (hu_cont.mono (prod_mono_left hsub)) (hut_cont.mono (prod_mono_left hsub))
      hsol (hper t (hsub ht)))
  have hzero : (periodicMass a L (fun x ↦ u (s₂, x)) -
      periodicMass a L (fun x ↦ u (s₁, x))) / (s₂ - s₁) = 0 := hslope.symm
  rw [div_eq_zero_iff] at hzero
  linarith [hzero.resolve_right (sub_ne_zero.mpr hlt.ne')]

end PeriodicMass

/-! ### Pre-breaking classical implicit solution of inviscid Burgers' equation -/

section PreBreakingBurgers

/-- Characteristic foot $\xi(t, x)$ obtained by inverting `charMap u₀ t` via `Function.invFun`. -/
def burgersFoot (u₀ : ℝ → ℝ) (t x : ℝ) : ℝ :=
  Function.invFun (charMap u₀ t) x

theorem burgersFoot_def (u₀ : ℝ → ℝ) (t x : ℝ) :
    burgersFoot u₀ t x = Function.invFun (charMap u₀ t) x := rfl

/-- Pre-breaking classical implicit solution $u(t, x) = u_0(\xi(t, x))$ of inviscid Burgers'
equation $\partial_t u + u \partial_x u = 0$ with initial profile `u₀`. -/
def burgersClassicalSol (u₀ : ℝ → ℝ) (t x : ℝ) : ℝ :=
  u₀ (burgersFoot u₀ t x)

theorem burgersClassicalSol_def (u₀ : ℝ → ℝ) (t x : ℝ) :
    burgersClassicalSol u₀ t x = u₀ (burgersFoot u₀ t x) := rfl

@[simp, grind =]
theorem burgersFoot_zero (u₀ : ℝ → ℝ) (x : ℝ) : burgersFoot u₀ 0 x = x := by
  have hchar : charMap u₀ 0 = id := funext fun y ↦ charMap_zero u₀ y
  rw [burgersFoot_def, hchar]
  exact Function.leftInverse_invFun Function.injective_id x

@[simp, grind =]
theorem burgersClassicalSol_zero (u₀ : ℝ → ℝ) (x : ℝ) : burgersClassicalSol u₀ 0 x = u₀ x := by
  rw [burgersClassicalSol_def, burgersFoot_zero]

/-- Left inverse identity: when `charMap u₀ t` is injective,
`burgersFoot u₀ t (x₀ + t * u₀ x₀) = x₀`. -/
theorem burgersFoot_charMap {u₀ : ℝ → ℝ} {t : ℝ}
    (hinj : Function.Injective (charMap u₀ t)) (x₀ : ℝ) :
    burgersFoot u₀ t (x₀ + t * u₀ x₀) = x₀ := by
  rw [burgersFoot_def, ← charMap_apply]; exact Function.leftInverse_invFun hinj x₀

/-- Right inverse identity: when `charMap u₀ t` is surjective,
`burgersFoot u₀ t x + t * u₀ (burgersFoot u₀ t x) = x`. -/
theorem charMap_burgersFoot {u₀ : ℝ → ℝ} {t : ℝ}
    (hsurj : Function.Surjective (charMap u₀ t)) (x : ℝ) :
    burgersFoot u₀ t x + t * u₀ (burgersFoot u₀ t x) = x := by
  rw [← charMap_apply, burgersFoot_def]; exact Function.rightInverse_invFun hsurj x

/-- Constancy of `burgersClassicalSol` along straight characteristics. -/
theorem burgersClassicalSol_charMap {u₀ : ℝ → ℝ} {t : ℝ}
    (hinj : Function.Injective (charMap u₀ t)) (x₀ : ℝ) :
    burgersClassicalSol u₀ t (x₀ + t * u₀ x₀) = u₀ x₀ := by
  rw [burgersClassicalSol_def, burgersFoot_charMap hinj x₀]

/-- Implicit characteristic equation for inviscid Burgers' equation:
`burgersClassicalSol u₀ t x = u₀ (x - t * burgersClassicalSol u₀ t x)`. -/
theorem burgersClassicalSol_implicit {u₀ : ℝ → ℝ} {t : ℝ}
    (hsurj : Function.Surjective (charMap u₀ t)) (x : ℝ) :
    burgersClassicalSol u₀ t x = u₀ (x - t * burgersClassicalSol u₀ t x) := by
  have hfoot : burgersFoot u₀ t x = x - t * burgersClassicalSol u₀ t x := by
    rw [burgersClassicalSol_def]; linarith [charMap_burgersFoot hsurj x]
  conv_lhs => rw [burgersClassicalSol_def, hfoot]

/-- Equivariance of `burgersFoot` under period shifts of an `L`-periodic initial profile `u₀`. -/
theorem burgersFoot_add_period {u₀ : ℝ → ℝ} {L t : ℝ}
    (hper : Function.Periodic u₀ L) (hbij : Function.Bijective (charMap u₀ t)) (x : ℝ) :
    burgersFoot u₀ t (x + L) = burgersFoot u₀ t x + L := by
  have hchar : burgersFoot u₀ t x + L + t * u₀ (burgersFoot u₀ t x + L) = x + L := by
    rw [hper (burgersFoot u₀ t x)]; linarith [charMap_burgersFoot hbij.2 x]
  rw [← hchar, burgersFoot_charMap hbij.1]

/-- Spatial periodicity preservation: if `u₀` is `L`-periodic and `charMap u₀ t` is bijective,
then `burgersClassicalSol u₀ t` is `L`-periodic. -/
theorem burgersClassicalSol_periodic {u₀ : ℝ → ℝ} {L t : ℝ}
    (hper : Function.Periodic u₀ L) (hbij : Function.Bijective (charMap u₀ t)) :
    Function.Periodic (burgersClassicalSol u₀ t) L := fun x ↦ by
  rw [burgersClassicalSol_def, burgersClassicalSol_def, burgersFoot_add_period hper hbij x, hper]

private lemma mul_sub_le_charMap_sub_of_pos_slope {u₀ u₀' : ℝ → ℝ} {t δ ξ₁ ξ₂ : ℝ}
    (hu₀ : ∀ ξ, HasDerivAt u₀ (u₀' ξ) ξ) (hδ : ∀ ξ, δ ≤ 1 + t * u₀' ξ) (hξ : ξ₁ ≤ ξ₂) :
    δ * (ξ₂ - ξ₁) ≤ charMap u₀ t ξ₂ - charMap u₀ t ξ₁ := by
  let g : ℝ → ℝ := fun ξ ↦ charMap u₀ t ξ - δ * ξ
  have hg : ∀ ξ, HasDerivAt g (1 + t * u₀' ξ - δ) ξ := fun ξ ↦
    ((hasDerivAt_charMap_space (t := t) (hu₀ ξ)).sub
      ((hasDerivAt_id ξ).const_mul δ)).congr_deriv (by ring)
  have hle : g ξ₁ ≤ g ξ₂ := monotone_of_deriv_nonneg (fun ξ ↦ (hg ξ).differentiableAt)
    (fun ξ ↦ by rw [(hg ξ).deriv]; linarith [hδ ξ]) hξ
  dsimp [g] at hle; linarith

private lemma bijective_charMap_of_pos_slope {u₀ u₀' : ℝ → ℝ} {t δ : ℝ}
    (hu₀ : ∀ ξ, HasDerivAt u₀ (u₀' ξ) ξ) (hδ_pos : 0 < δ) (hδ : ∀ ξ, δ ≤ 1 + t * u₀' ξ) :
    Function.Bijective (charMap u₀ t) := by
  have hmono : StrictMono (charMap u₀ t) := fun ξ₁ ξ₂ hlt ↦ by
    linarith [mul_sub_le_charMap_sub_of_pos_slope hu₀ hδ hlt.le, mul_pos hδ_pos (sub_pos.mpr hlt)]
  refine ⟨hmono.injective, fun y ↦ ?_⟩
  have hcont : Continuous (charMap u₀ t) :=
    continuous_iff_continuousAt.mpr fun ξ ↦ (hasDerivAt_charMap_space (hu₀ ξ)).continuousAt
  set R : ℝ := |y - charMap u₀ t 0| / δ + 1
  have hR : 0 ≤ R := by positivity
  have hδR : δ * R = |y - charMap u₀ t 0| + δ := by dsimp [R]; field_simp [hδ_pos.ne']
  have hup : y ≤ charMap u₀ t R := by
    linarith [mul_sub_le_charMap_sub_of_pos_slope hu₀ hδ hR, le_abs_self (y - charMap u₀ t 0)]
  have hlo : charMap u₀ t (-R) ≤ y := by
    linarith [mul_sub_le_charMap_sub_of_pos_slope hu₀ hδ (neg_nonpos.mpr hR),
      neg_le_abs (y - charMap u₀ t 0)]
  obtain ⟨ξ, _, hξ⟩ := intermediate_value_Icc (by linarith : -R ≤ R) hcont.continuousOn ⟨hlo, hup⟩
  exact ⟨ξ, hξ⟩

private lemma mul_abs_sub_le_abs_charMap_sub {u₀ u₀' : ℝ → ℝ} {t δ : ℝ}
    (hu₀ : ∀ ξ, HasDerivAt u₀ (u₀' ξ) ξ) (hδ_pos : 0 < δ) (hδ : ∀ ξ, δ ≤ 1 + t * u₀' ξ)
    (ξ₁ ξ₂ : ℝ) :
    δ * |ξ₂ - ξ₁| ≤ |charMap u₀ t ξ₂ - charMap u₀ t ξ₁| := by
  rcases le_total ξ₁ ξ₂ with h | h
  · have h1 := mul_sub_le_charMap_sub_of_pos_slope hu₀ hδ h
    rw [abs_of_nonneg (sub_nonneg.mpr h),
      abs_of_nonneg ((mul_nonneg hδ_pos.le (sub_nonneg.mpr h)).trans h1)]
    exact h1
  · have h1 := mul_sub_le_charMap_sub_of_pos_slope hu₀ hδ h
    rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr h), abs_sub_comm,
      abs_of_nonneg ((mul_nonneg hδ_pos.le (sub_nonneg.mpr h)).trans h1)]
    exact h1

private lemma abs_burgersFoot_sub_le {u₀ u₀' : ℝ → ℝ} {t s δ : ℝ}
    (hu₀ : ∀ ξ, HasDerivAt u₀ (u₀' ξ) ξ) (hδ_pos : 0 < δ)
    (hδt : ∀ ξ, δ ≤ 1 + t * u₀' ξ) (hδs : ∀ ξ, δ ≤ 1 + s * u₀' ξ) (x y : ℝ) :
    |burgersFoot u₀ s y - burgersFoot u₀ t x| ≤
      δ⁻¹ * (|y - x| + |s - t| * |u₀ (burgersFoot u₀ t x)|) := by
  have hbt := bijective_charMap_of_pos_slope hu₀ hδ_pos hδt
  have hbs := bijective_charMap_of_pos_slope hu₀ hδ_pos hδs
  have hdisp := mul_abs_sub_le_abs_charMap_sub hu₀ hδ_pos hδs
    (burgersFoot u₀ t x) (burgersFoot u₀ s y)
  have hdiff : charMap u₀ s (burgersFoot u₀ s y) - charMap u₀ s (burgersFoot u₀ t x) =
      (y - x) + -(s - t) * u₀ (burgersFoot u₀ t x) := by
    rw [charMap_apply, charMap_apply, charMap_burgersFoot hbs.2 y]
    linarith [charMap_burgersFoot hbt.2 x]
  rw [hdiff] at hdisp
  have htri : |(y - x) + -(s - t) * u₀ (burgersFoot u₀ t x)| ≤
      |y - x| + |s - t| * |u₀ (burgersFoot u₀ t x)| :=
    (abs_add_le _ _).trans_eq (by rw [abs_mul, abs_neg])
  simpa [div_eq_inv_mul] using (le_div_iff₀' hδ_pos).mpr (hdisp.trans htri)

private lemma hasDerivAt_burgersFoot_space_of_pos_slope {u₀ u₀' : ℝ → ℝ} {t δ : ℝ}
    (hu₀ : ∀ ξ, HasDerivAt u₀ (u₀' ξ) ξ) (hδ_pos : 0 < δ) (hδ : ∀ ξ, δ ≤ 1 + t * u₀' ξ)
    (x : ℝ) :
    HasDerivAt (burgersFoot u₀ t) (1 / (1 + t * u₀' (burgersFoot u₀ t x))) x := by
  have hbij := bijective_charMap_of_pos_slope hu₀ hδ_pos hδ
  have hcont : ContinuousAt (burgersFoot u₀ t) x :=
    (Metric.continuous_iff.mpr fun z ε hε ↦ ⟨δ * ε, mul_pos hδ_pos hε, fun y hy ↦ by
      have h := abs_burgersFoot_sub_le hu₀ hδ_pos hδ hδ z y
      simp only [sub_self, abs_zero, zero_mul, add_zero] at h
      rw [Real.dist_eq] at hy ⊢
      have hmul : δ * |burgersFoot u₀ t y - burgersFoot u₀ t z| ≤ |y - z| := by
        simpa [div_eq_inv_mul] using (le_div_iff₀' hδ_pos).mp (by simpa [div_eq_inv_mul] using h)
      nlinarith⟩).continuousAt
  have hne : 1 + t * u₀' (burgersFoot u₀ t x) ≠ 0 := (hδ_pos.trans_le (hδ _)).ne'
  have hinv : ∀ᶠ y in 𝓝 x, charMap u₀ t (burgersFoot u₀ t y) = y :=
    Eventually.of_forall fun y ↦ by rw [charMap_apply]; exact charMap_burgersFoot hbij.2 y
  simpa [one_div] using
    (hasDerivAt_charMap_space (hu₀ (burgersFoot u₀ t x))).of_local_left_inverse hcont hne hinv

private lemma hasDerivAt_burgersFoot_time_of_nhds_pos_slope {u₀ u₀' : ℝ → ℝ} {J : Set ℝ}
    {t δ : ℝ} (hu₀ : ∀ ξ, HasDerivAt u₀ (u₀' ξ) ξ) (hδ_pos : 0 < δ) (hJ : J ∈ 𝓝 t)
    (hδ : ∀ s ∈ J, ∀ ξ, δ ≤ 1 + s * u₀' ξ) (x : ℝ) :
    HasDerivAt (fun s ↦ burgersFoot u₀ s x)
      (-u₀ (burgersFoot u₀ t x) / (1 + t * u₀' (burgersFoot u₀ t x))) t := by
  set ξ₀ : ℝ := burgersFoot u₀ t x
  set d : ℝ := 1 + t * u₀' ξ₀
  have htJ : t ∈ J := mem_of_mem_nhds hJ
  have hd_pos : 0 < d := hδ_pos.trans_le (hδ t htJ ξ₀)
  have hbij : ∀ s ∈ J, Function.Bijective (charMap u₀ s) := fun s hs ↦
    bijective_charMap_of_pos_slope hu₀ hδ_pos (hδ s hs)
  have hfoot_t : ξ₀ + t * u₀ ξ₀ = x := charMap_burgersFoot (hbij t htJ).2 x
  have hbigO : (fun s ↦ burgersFoot u₀ s x - ξ₀) =O[𝓝 t] fun s ↦ s - t := by
    refine Asymptotics.isBigO_iff.mpr ⟨δ⁻¹ * |u₀ ξ₀|, ?_⟩
    filter_upwards [hJ] with s hs
    have h := abs_burgersFoot_sub_le hu₀ hδ_pos (hδ t htJ) (hδ s hs) x x
    simpa [Real.norm_eq_abs, mul_comm, mul_left_comm, mul_assoc] using h
  have hcont_ξ : Tendsto (fun s ↦ burgersFoot u₀ s x) (𝓝 t) (𝓝 ξ₀) := by
    have hst : Tendsto (fun s : ℝ ↦ s - t) (𝓝 t) (𝓝 0) := by
      simpa [sub_self] using (continuous_sub_right t).tendsto t
    simpa using (hbigO.trans_tendsto hst).add_const ξ₀
  have hlo₁ : (fun s ↦ -(s - t) * (u₀ (burgersFoot u₀ s x) - u₀ ξ₀)) =o[𝓝 t] fun s ↦ s - t := by
    rw [Asymptotics.isLittleO_iff]
    intro c hc
    have hu_t : Tendsto (fun s ↦ u₀ (burgersFoot u₀ s x) - u₀ ξ₀) (𝓝 t) (𝓝 0) := by
      simpa [sub_self] using ((hu₀ ξ₀).continuousAt.tendsto.comp hcont_ξ).sub_const (u₀ ξ₀)
    filter_upwards [hu_t.eventually (Metric.ball_mem_nhds 0 hc)] with s hs
    rw [Real.dist_eq, sub_zero] at hs
    simp only [Real.norm_eq_abs, abs_mul, abs_neg]
    exact (mul_le_mul_of_nonneg_left hs.le (abs_nonneg _)).trans_eq (mul_comm _ _)
  have hlo₂ : (fun s ↦ -t * (u₀ (burgersFoot u₀ s x) - u₀ ξ₀ -
      u₀' ξ₀ * (burgersFoot u₀ s x - ξ₀))) =o[𝓝 t] fun s ↦ s - t := by
    have hdu : (fun ξ ↦ u₀ ξ - u₀ ξ₀ - u₀' ξ₀ * (ξ - ξ₀)) =o[𝓝 ξ₀] fun ξ ↦ ξ - ξ₀ := by
      simpa [smul_eq_mul, mul_comm] using (hu₀ ξ₀).isLittleO
    exact ((hdu.comp_tendsto hcont_ξ).trans_isBigO hbigO).const_mul_left (-t)
  rw [hasDerivAt_iff_isLittleO]
  refine (((hlo₁.add hlo₂).const_mul_left d⁻¹).congr' ?_ (Eventually.of_forall fun _ ↦ rfl))
  filter_upwards [hJ] with s hs
  have halg : d * (burgersFoot u₀ s x - ξ₀) + (s - t) * u₀ ξ₀ =
      -(s - t) * (u₀ (burgersFoot u₀ s x) - u₀ ξ₀) +
        -t * (u₀ (burgersFoot u₀ s x) - u₀ ξ₀ - u₀' ξ₀ * (burgersFoot u₀ s x - ξ₀)) := by
    dsimp [d]; linear_combination charMap_burgersFoot (hbij s hs).2 x - hfoot_t
  have hdne : d ≠ 0 := hd_pos.ne'
  rw [← halg, smul_eq_mul]; field_simp [hdne]; ring

private lemma continuousAt_burgersFoot_prod_of_nhds_pos_slope {u₀ u₀' : ℝ → ℝ} {J : Set ℝ}
    {t δ : ℝ} (hu₀ : ∀ ξ, HasDerivAt u₀ (u₀' ξ) ξ) (hδ_pos : 0 < δ) (hJ : J ∈ 𝓝 t)
    (hδ : ∀ s ∈ J, ∀ ξ, δ ≤ 1 + s * u₀' ξ) (x : ℝ) :
    ContinuousAt (fun q : ℝ × ℝ ↦ burgersFoot u₀ q.1 q.2) (t, x) := by
  have hbound : ∀ᶠ q : ℝ × ℝ in 𝓝 (t, x),
      ‖burgersFoot u₀ q.1 q.2 - burgersFoot u₀ t x‖ ≤
        δ⁻¹ * (|q.2 - x| + |q.1 - t| * |u₀ (burgersFoot u₀ t x)|) := by
    filter_upwards [continuous_fst.continuousAt.preimage_mem_nhds hJ] with q hq
    simpa [Real.norm_eq_abs] using
      abs_burgersFoot_sub_le hu₀ hδ_pos (hδ t (mem_of_mem_nhds hJ)) (hδ q.1 hq) x q.2
  have hc : Continuous (fun q : ℝ × ℝ ↦
      δ⁻¹ * (|q.2 - x| + |q.1 - t| * |u₀ (burgersFoot u₀ t x)|)) := by fun_prop
  simpa [ContinuousAt] using
    (squeeze_zero_norm' hbound (by simpa [sub_self] using hc.tendsto (t, x))).add_const
      (burgersFoot u₀ t x)

private lemma exists_nhds_pos_slope_of_Ico {u₀' : ℝ → ℝ} {M t : ℝ}
    (hM : 0 < M) (hlow : ∀ ξ, -M ≤ u₀' ξ) (hhigh : BddAbove (range u₀'))
    (ht : t ∈ Ico 0 (1 / M)) :
    ∃ δ > 0, ∃ J ∈ 𝓝 t, ∀ s ∈ J, ∀ ξ, δ ≤ 1 + s * u₀' ξ := by
  obtain ⟨C, hC⟩ := hhigh
  set M₁ : ℝ := max C 1
  have hM₁ : 0 < M₁ := lt_of_lt_of_le zero_lt_one (le_max_right C 1)
  have hup : ∀ ξ, u₀' ξ ≤ M₁ := fun ξ ↦ (hC (mem_range_self ξ)).trans (le_max_left C 1)
  have ha_neg : -1 / (2 * M₁) < 0 := div_neg_of_neg_of_pos (by norm_num) (by linarith)
  have hb_lt : (t + 1 / M) / 2 < 1 / M := by linarith [ht.2]
  have hδ₁ : 0 < 1 - ((t + 1 / M) / 2) * M := by
    have := mul_lt_mul_of_pos_right hb_lt hM
    rw [one_div_mul_cancel hM.ne'] at this; linarith
  have hδ₂ : 0 < 1 + (-1 / (2 * M₁)) * M₁ := by
    have : (-1 / (2 * M₁)) * M₁ = -(1 / 2) := by field_simp [hM₁.ne']
    linarith
  refine ⟨min (1 - ((t + 1 / M) / 2) * M) (1 + (-1 / (2 * M₁)) * M₁), lt_min hδ₁ hδ₂,
    Ioo (-1 / (2 * M₁)) ((t + 1 / M) / 2),
    isOpen_Ioo.mem_nhds ⟨ha_neg.trans_le ht.1, by linarith [ht.2]⟩, fun s hs ξ ↦ ?_⟩
  rcases le_or_gt 0 s with hsnn | hsneg
  · exact (min_le_left _ _).trans (by
      linarith [mul_le_mul_of_nonneg_left (hlow ξ) hsnn, mul_le_mul_of_nonneg_right hs.2.le hM.le])
  · exact (min_le_right _ _).trans (by
      linarith [mul_le_mul_of_nonpos_left (hup ξ) hsneg.le,
        mul_le_mul_of_nonneg_right hs.1.le hM₁.le])

/-- Spatial derivative of `burgersFoot u₀ t` for `0 ≤ t < 1 / M`:
`∂ₓ (burgersFoot u₀ t) x = 1 / (1 + t * u₀' (burgersFoot u₀ t x))`. -/
theorem hasDerivAt_burgersFoot_space {u₀ u₀' : ℝ → ℝ} {M t : ℝ}
    (hu₀ : ∀ ξ, HasDerivAt u₀ (u₀' ξ) ξ) (hM : 0 < M) (hlow : ∀ ξ, -M ≤ u₀' ξ)
    (ht0 : 0 ≤ t) (ht : t < 1 / M) (x : ℝ) :
    HasDerivAt (burgersFoot u₀ t) (1 / (1 + t * u₀' (burgersFoot u₀ t x))) x := by
  have hδ_pos : 0 < 1 - t * M := by
    have := mul_lt_mul_of_pos_right ht hM; rw [one_div_mul_cancel hM.ne'] at this; linarith
  exact hasDerivAt_burgersFoot_space_of_pos_slope hu₀ hδ_pos
    (fun ξ ↦ by linarith [mul_le_mul_of_nonneg_left (hlow ξ) ht0]) x

/-- Temporal derivative of `s ↦ burgersFoot u₀ s x` on `Ico 0 (1 / M)`:
`∂ₜ (burgersFoot u₀ · x) t = -u₀ (ξ) / (1 + t * u₀' (ξ))`. -/
theorem hasDerivAt_burgersFoot_time {u₀ u₀' : ℝ → ℝ} {M t : ℝ}
    (hu₀ : ∀ ξ, HasDerivAt u₀ (u₀' ξ) ξ) (hM : 0 < M) (hlow : ∀ ξ, -M ≤ u₀' ξ)
    (hhigh : BddAbove (range u₀')) (ht : t ∈ Ico 0 (1 / M)) (x : ℝ) :
    HasDerivAt (fun s ↦ burgersFoot u₀ s x)
      (-u₀ (burgersFoot u₀ t x) / (1 + t * u₀' (burgersFoot u₀ t x))) t := by
  obtain ⟨δ, hδ_pos, J, hJ, hδ⟩ := exists_nhds_pos_slope_of_Ico hM hlow hhigh ht
  exact hasDerivAt_burgersFoot_time_of_nhds_pos_slope hu₀ hδ_pos hJ hδ x

/-- Spatial derivative of `burgersClassicalSol u₀ t`:
`∂ₓ u (t, x) = u₀' (ξ) / (1 + t * u₀' (ξ))`. -/
theorem hasDerivAt_burgersClassicalSol_space {u₀ u₀' : ℝ → ℝ} {M t : ℝ}
    (hu₀ : ∀ ξ, HasDerivAt u₀ (u₀' ξ) ξ) (hM : 0 < M) (hlow : ∀ ξ, -M ≤ u₀' ξ)
    (ht0 : 0 ≤ t) (ht : t < 1 / M) (x : ℝ) :
    HasDerivAt (burgersClassicalSol u₀ t)
      (u₀' (burgersFoot u₀ t x) / (1 + t * u₀' (burgersFoot u₀ t x))) x :=
  (((hu₀ (burgersFoot u₀ t x)).comp x
    (hasDerivAt_burgersFoot_space hu₀ hM hlow ht0 ht x)).congr_of_eventuallyEq
      (Eventually.of_forall fun y ↦ (burgersClassicalSol_def u₀ t y).symm)).congr_deriv (by ring)

/-- Temporal derivative of `s ↦ burgersClassicalSol u₀ s x` on `Ico 0 (1 / M)`:
`∂ₜ u (t, x) = -(u₀ (ξ) * u₀' (ξ)) / (1 + t * u₀' (ξ))`. -/
theorem hasDerivAt_burgersClassicalSol_time {u₀ u₀' : ℝ → ℝ} {M t : ℝ}
    (hu₀ : ∀ ξ, HasDerivAt u₀ (u₀' ξ) ξ) (hM : 0 < M) (hlow : ∀ ξ, -M ≤ u₀' ξ)
    (hhigh : BddAbove (range u₀')) (ht : t ∈ Ico 0 (1 / M)) (x : ℝ) :
    HasDerivAt (fun s ↦ burgersClassicalSol u₀ s x)
      (-(u₀ (burgersFoot u₀ t x) * u₀' (burgersFoot u₀ t x)) /
        (1 + t * u₀' (burgersFoot u₀ t x))) t :=
  (((hu₀ (burgersFoot u₀ t x)).comp t
    (hasDerivAt_burgersFoot_time hu₀ hM hlow hhigh ht x)).congr_of_eventuallyEq
      (Eventually.of_forall fun s ↦ (burgersClassicalSol_def u₀ s x).symm)).congr_deriv (by ring)

/-- Main quasilinear transport theorem: `burgersClassicalSol u₀` satisfies
`∂ₜ u + u ∂ₓ u = 0` on `Ico 0 (1 / M) × univ`. -/
theorem isQuasilinearTransportSolution_burgersClassicalSol {u₀ u₀' : ℝ → ℝ} {M : ℝ}
    (hu₀ : ∀ ξ, HasDerivAt u₀ (u₀' ξ) ξ) (hM : 0 < M) (hlow : ∀ ξ, -M ≤ u₀' ξ)
    (hhigh : BddAbove (range u₀')) :
    IsQuasilinearTransportSolution burgersFlux (Ico 0 (1 / M)) univ
      (fun q ↦ burgersClassicalSol u₀ q.1 q.2) := by
  rw [isQuasilinearTransportSolution_iff]
  intro t ht x _
  have hdt := hasDerivAt_burgersClassicalSol_time hu₀ hM hlow hhigh ht x
  have hdx := hasDerivAt_burgersClassicalSol_space hu₀ hM hlow ht.1 ht.2 x
  refine ⟨hdt.differentiableAt, hdx.differentiableAt, differentiable_burgersFlux _, ?_⟩
  rw [hdt.deriv, hdx.deriv, deriv_burgersFlux, burgersClassicalSol_def]; ring

/-- Main classical conservation-law theorem: `burgersClassicalSol u₀` satisfies
`∂ₜ u + ∂ₓ (u² / 2) = 0` on `Ico 0 (1 / M) × univ`. -/
theorem isClassicalConservationSolution_burgersClassicalSol {u₀ u₀' : ℝ → ℝ} {M : ℝ}
    (hu₀ : ∀ ξ, HasDerivAt u₀ (u₀' ξ) ξ) (hM : 0 < M) (hlow : ∀ ξ, -M ≤ u₀' ξ)
    (hhigh : BddAbove (range u₀')) :
    IsClassicalConservationSolution burgersFlux (Ico 0 (1 / M)) univ
      (fun q ↦ burgersClassicalSol u₀ q.1 q.2) :=
  (isQuasilinearTransportSolution_burgersClassicalSol
    hu₀ hM hlow hhigh).isClassicalConservationSolution

private lemma bddAbove_range_of_continuous_periodic {g : ℝ → ℝ} {L : ℝ}
    (hg : Continuous g) (hper : Function.Periodic g L) (hL : L ≠ 0) :
    BddAbove (range g) := by
  obtain ⟨C, hC⟩ := isCompact_uIcc.exists_bound_of_continuousOn
    (hg.continuousOn (s := uIcc 0 L))
  refine ⟨C, forall_mem_range.2 fun x ↦ ?_⟩
  rcases hL.lt_or_gt with hLneg | hLpos
  · obtain ⟨y, hy, hgy⟩ := hper.neg.exists_mem_Ico₀ (neg_pos.mpr hLneg) x
    have hy' : y - (-L) ∈ uIcc 0 L := by
      rw [uIcc_of_ge hLneg.le]; exact ⟨by linarith [hy.1], by linarith [hy.2]⟩
    have hshift : g (y - (-L)) = g y := by simpa [sub_add_cancel] using (hper.neg (y - (-L))).symm
    rw [hgy, ← hshift]
    exact (le_abs_self _).trans (by simpa [Real.norm_eq_abs] using hC (y - (-L)) hy')
  · obtain ⟨y, hy, hgy⟩ := hper.exists_mem_Ico₀ hLpos x
    have hy' : y ∈ uIcc 0 L := by rw [uIcc_of_le hLpos.le]; exact ⟨hy.1, hy.2.le⟩
    rw [hgy]
    exact (le_abs_self _).trans (by simpa [Real.norm_eq_abs] using hC y hy')

/-- Pre-breaking periodic mass conservation for `burgersClassicalSol`: for any `C¹` `L`-periodic
initial profile `u₀` (`L ≠ 0`) with `u₀' ≥ -M` (`M > 0`), the periodic mass over `[a, a + L]`
equals `periodicMass a L u₀` for every `t ∈ Ico 0 (1 / M)`. -/
theorem periodicMass_burgersClassicalSol_eq {u₀ u₀' : ℝ → ℝ} {L M : ℝ}
    (hu₀ : ∀ ξ, HasDerivAt u₀ (u₀' ξ) ξ) (hu₀'_cont : Continuous u₀')
    (hper : Function.Periodic u₀ L) (hL : L ≠ 0) (hM : 0 < M) (hlow : ∀ ξ, -M ≤ u₀' ξ)
    (a : ℝ) {t : ℝ} (ht : t ∈ Ico 0 (1 / M)) :
    periodicMass a L (burgersClassicalSol u₀ t) = periodicMass a L u₀ := by
  have hper' : Function.Periodic u₀' L := fun x ↦ by
    have hcomp : HasDerivAt (fun y ↦ u₀ (y + L)) (u₀' (x + L)) x := by
      have h := (hu₀ (x + L)).comp x ((hasDerivAt_id x).add_const L)
      simpa [Function.comp_def] using h
    exact hcomp.unique ((hu₀ x).congr_of_eventuallyEq (Eventually.of_forall fun y ↦ hper y))
  have hhigh : BddAbove (range u₀') :=
    bddAbove_range_of_continuous_periodic hu₀'_cont hper' hL
  have hfoot_cont : ContinuousOn (fun q : ℝ × ℝ ↦ burgersFoot u₀ q.1 q.2)
      (Ico 0 (1 / M) ×ˢ uIcc a (a + L)) := fun q hq ↦ by
    obtain ⟨δ, hδ_pos, J, hJ, hδ⟩ := exists_nhds_pos_slope_of_Ico hM hlow hhigh hq.1
    exact (continuousAt_burgersFoot_prod_of_nhds_pos_slope hu₀ hδ_pos hJ hδ q.2).continuousWithinAt
  have hu₀_cont : Continuous u₀ :=
    continuous_iff_continuousAt.mpr fun ξ ↦ (hu₀ ξ).continuousAt
  have hu_cont : ContinuousOn (fun q : ℝ × ℝ ↦ burgersClassicalSol u₀ q.1 q.2)
      (Ico 0 (1 / M) ×ˢ uIcc a (a + L)) :=
    (hu₀_cont.comp_continuousOn hfoot_cont).congr fun q _ ↦ burgersClassicalSol_def u₀ q.1 q.2
  have hut_cont : ContinuousOn
      (fun q : ℝ × ℝ ↦ deriv (fun τ ↦ burgersClassicalSol u₀ τ q.2) q.1)
      (Ico 0 (1 / M) ×ˢ uIcc a (a + L)) := by
    refine ContinuousOn.congr (f := fun q : ℝ × ℝ ↦
      -(u₀ (burgersFoot u₀ q.1 q.2) * u₀' (burgersFoot u₀ q.1 q.2)) /
        (1 + q.1 * u₀' (burgersFoot u₀ q.1 q.2))) ?_
      (fun q hq ↦ (hasDerivAt_burgersClassicalSol_time hu₀ hM hlow hhigh hq.1 q.2).deriv)
    refine (((hu₀_cont.comp_continuousOn hfoot_cont).mul
      (hu₀'_cont.comp_continuousOn hfoot_cont)).neg).div
      (continuousOn_const.add (continuousOn_fst.mul (hu₀'_cont.comp_continuousOn hfoot_cont))) ?_
    intro q hq
    have h2 := mul_lt_mul_of_pos_right hq.1.2 hM
    rw [one_div_mul_cancel hM.ne'] at h2
    linarith [mul_le_mul_of_nonneg_left (hlow (burgersFoot u₀ q.1 q.2)) hq.1.1]
  have hper_sol : ∀ τ ∈ Ico 0 (1 / M),
      burgersClassicalSol u₀ τ (a + L) = burgersClassicalSol u₀ τ a := fun τ hτ ↦
    burgersClassicalSol_periodic hper
      (bijective_charMap_of_lt_inv_neg_inf hu₀ hlow (neg_lt_zero.mpr hM) hτ.1
        (by simpa [div_neg, neg_div] using hτ.2)) a
  have hconst := periodicMass_const_of_isClassicalConservationSolution (convex_Ico 0 (1 / M))
    hu_cont hut_cont
    ((isClassicalConservationSolution_burgersClassicalSol hu₀ hM hlow hhigh).mono
      Subset.rfl (subset_univ _))
    hper_sol ht ⟨le_rfl, one_div_pos.mpr hM⟩
  simpa [burgersClassicalSol_zero] using hconst

/-- Exact slope along a steepest negative characteristic (`u₀' x₀ = -M < 0`):
`deriv (burgersClassicalSol u₀ t) (charMap u₀ t x₀) = -M / (1 - t * M)` for `0 ≤ t < 1 / M`. -/
theorem deriv_burgersClassicalSol_at_charMap {u₀ u₀' : ℝ → ℝ} {M t x₀ : ℝ}
    (hu₀ : ∀ ξ, HasDerivAt u₀ (u₀' ξ) ξ) (hM : 0 < M) (hlow : ∀ ξ, -M ≤ u₀' ξ)
    (hx₀ : u₀' x₀ = -M) (ht0 : 0 ≤ t) (ht : t < 1 / M) :
    deriv (burgersClassicalSol u₀ t) (charMap u₀ t x₀) = -M / (1 - t * M) := by
  have hbij := bijective_charMap_of_lt_inv_neg_inf hu₀ hlow (neg_lt_zero.mpr hM) ht0
    (by simpa [div_neg, neg_div] using ht)
  have hfoot : burgersFoot u₀ t (charMap u₀ t x₀) = x₀ := by
    rw [charMap_apply]; exact burgersFoot_charMap hbij.1 x₀
  rw [(hasDerivAt_burgersClassicalSol_space hu₀ hM hlow ht0 ht (charMap u₀ t x₀)).deriv,
    hfoot, hx₀]
  ring

/-- Gradient blow-up at the breaking time `1 / M`: along a steepest characteristic with
`u₀' x₀ = -M`, `∂ₓ u (t, charMap u₀ t x₀) → -∞` as `t → (1 / M)⁻`. -/
theorem tendsto_deriv_burgersClassicalSol_atBot {u₀ u₀' : ℝ → ℝ} {M x₀ : ℝ}
    (hu₀ : ∀ ξ, HasDerivAt u₀ (u₀' ξ) ξ) (hM : 0 < M) (hlow : ∀ ξ, -M ≤ u₀' ξ)
    (hx₀ : u₀' x₀ = -M) :
    Tendsto (fun t ↦ deriv (burgersClassicalSol u₀ t) (charMap u₀ t x₀))
      (𝓝[<] (1 / M)) atBot := by
  have hev : (fun t ↦ deriv (burgersClassicalSol u₀ t) (charMap u₀ t x₀)) =ᶠ[𝓝[<] (1 / M)]
      fun t ↦ -M / (1 - t * M) :=
    Filter.eventually_of_mem (Ioo_mem_nhdsLT (one_div_pos.mpr hM)) fun t ht ↦
      deriv_burgersClassicalSol_at_charMap hu₀ hM hlow hx₀ ht.1.le ht.2
  rw [tendsto_congr' hev]
  have hden : Tendsto (fun t : ℝ ↦ 1 - t * M) (𝓝[<] (1 / M)) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
    · have hc : Continuous (fun t : ℝ ↦ 1 - t * M) := by fun_prop
      have hval : 1 - (1 / M) * M = 0 := by rw [one_div_mul_cancel hM.ne', sub_self]
      rw [← hval]
      exact (hc.tendsto (1 / M)).mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with t (ht : t < 1 / M)
      have := mul_lt_mul_of_pos_right ht hM
      rw [one_div_mul_cancel hM.ne'] at this; exact sub_pos.mpr this
  simpa [div_eq_mul_inv] using
    Filter.Tendsto.const_mul_atTop_of_neg (neg_lt_zero.mpr hM) (tendsto_inv_nhdsGT_zero.comp hden)

/-- Loss of characteristic injectivity past breaking time: if `u₀` is continuous, `u₀` has
derivative `d < -1 / t` at `x₀` (`t > 0`), and `charMap u₀ t` is not strictly antitone, then
`charMap u₀ t` is not injective. -/
theorem not_injective_charMap_of_deriv_lt_neg_inv {u₀ : ℝ → ℝ} {t x₀ d : ℝ}
    (hu₀_cont : Continuous u₀) (hd : HasDerivAt u₀ d x₀) (ht : 0 < t) (hlt : d < -1 / t)
    (hnonanti : ∃ a b, a < b ∧ charMap u₀ t a ≤ charMap u₀ t b) :
    ¬ Function.Injective (charMap u₀ t) := by
  intro hinj
  have hcont : Continuous (charMap u₀ t) := by
    have : charMap u₀ t = fun x ↦ x + t * u₀ x := funext fun x ↦ charMap_apply u₀ t x
    rw [this]; fun_prop
  have hslope_neg : 1 + t * d < 0 := by
    have h1 := mul_lt_mul_of_pos_left hlt ht
    have h2 : t * (-1 / t) = -1 := by field_simp [ht.ne']
    linarith
  have hev : ∀ᶠ h in 𝓝[>] (0 : ℝ), h⁻¹ • (charMap u₀ t (x₀ + h) - charMap u₀ t x₀) < 0 :=
    (hasDerivAt_charMap_space hd).tendsto_slope_zero_right.eventually (gt_mem_nhds hslope_neg)
  obtain ⟨h, hh_neg, hh_pos⟩ := (hev.and self_mem_nhdsWithin).exists
  have hdec : charMap u₀ t (x₀ + h) < charMap u₀ t x₀ := by
    rw [smul_eq_mul] at hh_neg
    have hmul : 0 > h * (h⁻¹ * (charMap u₀ t (x₀ + h) - charMap u₀ t x₀)) :=
      mul_neg_of_pos_of_neg hh_pos hh_neg
    rw [← mul_assoc, mul_inv_cancel₀ hh_pos.ne', one_mul] at hmul
    linarith
  rcases hcont.strictMono_of_inj hinj with hmono | hanti
  · exact (hmono (by linarith : x₀ < x₀ + h)).not_gt hdec
  · obtain ⟨a, b, hab, hle⟩ := hnonanti; exact (hanti hab).not_ge hle

/-- Loss of characteristic injectivity for `L`-periodic initial profiles (`L ≠ 0`) whenever
`HasDerivAt u₀ d x₀` with `d < -1 / t` (`t > 0`). -/
theorem not_injective_charMap_of_periodic {u₀ : ℝ → ℝ} {L t x₀ d : ℝ}
    (hu₀_cont : Continuous u₀) (hper : Function.Periodic u₀ L) (hL : L ≠ 0)
    (hd : HasDerivAt u₀ d x₀) (ht : 0 < t) (hlt : d < -1 / t) :
    ¬ Function.Injective (charMap u₀ t) := by
  refine not_injective_charMap_of_deriv_lt_neg_inv hu₀_cont hd ht hlt ?_
  rcases hL.lt_or_gt with hLneg | hLpos
  · exact ⟨x₀ + L, x₀, by linarith, by rw [charMap_apply, charMap_apply, hper x₀]; linarith⟩
  · exact ⟨x₀, x₀ + L, by linarith, by rw [charMap_apply, charMap_apply, hper x₀]; linarith⟩

end PreBreakingBurgers

/-! ### Exact Burgers box rarefaction–shock entropy profile -/

section BurgersBoxWave

/-- Shock–rarefaction interaction time $t_* = 4 a / A$ for the Burgers box of height `A` on
`[-a, a]`. -/
def burgersBoxInteractionTime (a A : ℝ) : ℝ := 4 * a / A

theorem burgersBoxInteractionTime_def (a A : ℝ) :
    burgersBoxInteractionTime a A = 4 * a / A := rfl

/-- Positivity of the shock–rarefaction interaction time `4 * a / A` for `a > 0`, `A > 0`. -/
theorem burgersBoxInteractionTime_pos {a A : ℝ} (ha : 0 < a) (hA : 0 < A) :
    0 < burgersBoxInteractionTime a A := by
  rw [burgersBoxInteractionTime_def]; positivity

/-- Exact shock trajectory $x_s(t)$ of the Burgers box rarefaction–shock wave:
`a + (A / 2) * t` for `t ≤ 4 * a / A` and `-a + 2 * √(a * A * t)` for `t > 4 * a / A`. -/
def burgersBoxShockPos (a A t : ℝ) : ℝ :=
  if t ≤ 4 * a / A then a + (A / 2) * t else -a + 2 * Real.sqrt (a * A * t)

theorem burgersBoxShockPos_def (a A t : ℝ) :
    burgersBoxShockPos a A t =
      if t ≤ 4 * a / A then a + (A / 2) * t else -a + 2 * Real.sqrt (a * A * t) := rfl

@[simp, grind =]
theorem burgersBoxShockPos_of_le {a A t : ℝ} (ht : t ≤ 4 * a / A) :
    burgersBoxShockPos a A t = a + (A / 2) * t := by
  rw [burgersBoxShockPos_def, ite_eq_left_iff.mpr fun h ↦ absurd ht h]

@[simp, grind =]
theorem burgersBoxShockPos_of_gt {a A t : ℝ} (ht : 4 * a / A < t) :
    burgersBoxShockPos a A t = -a + 2 * Real.sqrt (a * A * t) := by
  rw [burgersBoxShockPos_def, ite_eq_right_iff.mpr fun h ↦ absurd h (not_le.mpr ht)]

/-- Initial shock position at `t = 0` equals `a` for `a > 0`, `A > 0`. -/
theorem burgersBoxShockPos_zero {a A : ℝ} (ha : 0 < a) (hA : 0 < A) :
    burgersBoxShockPos a A 0 = a := by
  rw [burgersBoxShockPos_of_le (by positivity : (0 : ℝ) ≤ 4 * a / A)]; ring

/-- Left-hand state $u_-(t)$ immediately behind the shock of `burgersBoxSol`. -/
def burgersBoxShockLeftState (a A t : ℝ) : ℝ :=
  if t ≤ 4 * a / A then A else 2 * Real.sqrt (a * A * t) / t

theorem burgersBoxShockLeftState_def (a A t : ℝ) :
    burgersBoxShockLeftState a A t =
      if t ≤ 4 * a / A then A else 2 * Real.sqrt (a * A * t) / t := rfl

@[simp, grind =]
theorem burgersBoxShockLeftState_of_le {a A t : ℝ} (ht : t ≤ 4 * a / A) :
    burgersBoxShockLeftState a A t = A := by
  rw [burgersBoxShockLeftState_def, ite_eq_left_iff.mpr fun h ↦ absurd ht h]

@[simp, grind =]
theorem burgersBoxShockLeftState_of_gt {a A t : ℝ} (ht : 4 * a / A < t) :
    burgersBoxShockLeftState a A t = 2 * Real.sqrt (a * A * t) / t := by
  rw [burgersBoxShockLeftState_def, ite_eq_right_iff.mpr fun h ↦ absurd h (not_le.mpr ht)]

/-- Positivity of the shock left state `burgersBoxShockLeftState a A t` for `a, A, t > 0`. -/
theorem burgersBoxShockLeftState_pos {a A t : ℝ} (ha : 0 < a) (hA : 0 < A) (ht : 0 < t) :
    0 < burgersBoxShockLeftState a A t := by
  rw [burgersBoxShockLeftState_def]; split_ifs <;> positivity

/-- Exact inviscid Burgers box rarefaction–shock entropy solution for initial data
$A \mathbf{1}_{[-a, a]}$ (`a > 0`, `A > 0`) at time `t ≥ 0` and position `x`. -/
def burgersBoxSol (a A t x : ℝ) : ℝ :=
  if t = 0 then
    if -a ≤ x ∧ x ≤ a then A else 0
  else if t ≤ 4 * a / A then
    if x < -a then 0
    else if x < -a + A * t then (x + a) / t
    else if x < a + (A / 2) * t then A
    else 0
  else
    if x < -a then 0
    else if x < -a + 2 * Real.sqrt (a * A * t) then (x + a) / t
    else 0

theorem burgersBoxSol_def (a A t x : ℝ) :
    burgersBoxSol a A t x =
      if t = 0 then if -a ≤ x ∧ x ≤ a then A else 0
      else if t ≤ 4 * a / A then
        if x < -a then 0 else if x < -a + A * t then (x + a) / t
        else if x < a + (A / 2) * t then A else 0
      else if x < -a then 0
        else if x < -a + 2 * Real.sqrt (a * A * t) then (x + a) / t else 0 := rfl

@[simp, grind =]
theorem burgersBoxSol_zero_mem {a A x : ℝ} (hx : -a ≤ x ∧ x ≤ a) :
    burgersBoxSol a A 0 x = A := by
  simp [burgersBoxSol_def, hx]

@[simp, grind =]
theorem burgersBoxSol_zero_notMem {a A x : ℝ} (hx : ¬ (-a ≤ x ∧ x ≤ a)) :
    burgersBoxSol a A 0 x = 0 := by
  simp [burgersBoxSol_def, hx]

@[simp, grind =]
theorem burgersBoxSol_left_of_pos {a A t x : ℝ} (ht : 0 < t) (hx : x < -a) :
    burgersBoxSol a A t x = 0 := by
  rw [burgersBoxSol_def, ite_eq_right_iff.mpr fun h ↦ absurd h ht.ne']
  split_ifs <;> rfl

@[simp, grind =]
theorem burgersBoxSol_fan_of_le {a A t x : ℝ} (ht0 : 0 < t) (ht : t ≤ 4 * a / A)
    (hx1 : -a ≤ x) (hx2 : x < -a + A * t) : burgersBoxSol a A t x = (x + a) / t := by
  simp [burgersBoxSol_def, ht0.ne', ht, not_lt.mpr hx1, hx2]

@[simp, grind =]
theorem burgersBoxSol_plateau {a A t x : ℝ} (ht0 : 0 < t) (ht : t ≤ 4 * a / A)
    (hx1 : -a + A * t ≤ x) (hx2 : x < a + (A / 2) * t) (hA : 0 < A) :
    burgersBoxSol a A t x = A := by
  have hxa : -a ≤ x := by linarith [mul_pos hA ht0]
  simp [burgersBoxSol_def, ht0.ne', ht, not_lt.mpr hxa, not_lt.mpr hx1, hx2]

@[simp, grind =]
theorem burgersBoxSol_right_of_le {a A t x : ℝ} (ha : 0 < a) (hA : 0 < A)
    (ht0 : 0 < t) (ht : t ≤ 4 * a / A) (hx : a + (A / 2) * t ≤ x) :
    burgersBoxSol a A t x = 0 := by
  have hAt : A * t ≤ 4 * a := by
    have := mul_le_mul_of_nonneg_left ht hA.le; rwa [mul_div_cancel₀ _ hA.ne'] at this
  have hfan : -a + A * t ≤ x := by linarith
  have hxa : -a ≤ x := by linarith [mul_pos hA ht0]
  simp [burgersBoxSol_def, ht0.ne', ht, not_lt.mpr hxa, not_lt.mpr hfan, not_lt.mpr hx]

@[simp, grind =]
theorem burgersBoxSol_fan_of_gt {a A t x : ℝ} (ht0 : 0 < t) (ht : 4 * a / A < t)
    (hx1 : -a ≤ x) (hx2 : x < -a + 2 * Real.sqrt (a * A * t)) :
    burgersBoxSol a A t x = (x + a) / t := by
  simp [burgersBoxSol_def, ht0.ne', not_le.mpr ht, not_lt.mpr hx1, hx2]

@[simp, grind =]
theorem burgersBoxSol_right_of_gt {a A t x : ℝ} (ht0 : 0 < t) (ht : 4 * a / A < t)
    (hx : -a + 2 * Real.sqrt (a * A * t) ≤ x) : burgersBoxSol a A t x = 0 := by
  have hxa : -a ≤ x := by linarith [Real.sqrt_nonneg (a * A * t)]
  simp [burgersBoxSol_def, ht0.ne', not_le.mpr ht, not_lt.mpr hxa, not_lt.mpr hx]

private lemma hasDerivAt_parabolicShock {a A t : ℝ} (ha : 0 < a) (hA : 0 < A) (ht : 0 < t) :
    HasDerivAt (fun s : ℝ ↦ -a + 2 * Real.sqrt (a * A * s))
      (Real.sqrt (a * A * t) / t) t := by
  have hlin : HasDerivAt (fun s : ℝ ↦ a * A * s) (a * A) t :=
    ((hasDerivAt_id t).const_mul (a * A)).congr_deriv (by ring)
  have hfull := (hasDerivAt_const t (-a)).add
    (((Real.hasDerivAt_sqrt (by positivity : a * A * t ≠ 0)).comp t hlin).const_mul 2)
  refine hfull.congr_deriv ?_
  have hsq : Real.sqrt (a * A * t) * Real.sqrt (a * A * t) = a * A * t :=
    Real.mul_self_sqrt (by positivity)
  have hsqne : Real.sqrt (a * A * t) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
  have htne : t ≠ 0 := ht.ne'
  field_simp [hsqne, htne]; linarith [hsq]

/-- Exact Rankine–Hugoniot ODE for `burgersBoxShockPos`: for all `a > 0`, `A > 0`, and `t > 0`
(including `t = 4 * a / A`),
`x_s'(t) = rankineHugoniotSpeed burgersFlux (burgersBoxShockLeftState a A t) 0`. -/
theorem hasDerivAt_burgersBoxShockPos {a A t : ℝ} (ha : 0 < a) (hA : 0 < A) (ht : 0 < t) :
    HasDerivAt (burgersBoxShockPos a A)
      (rankineHugoniotSpeed burgersFlux (burgersBoxShockLeftState a A t) 0) t := by
  set tStar : ℝ := 4 * a / A
  have htStar_pos : 0 < tStar := by dsimp [tStar]; positivity
  rcases lt_trichotomy t tStar with hlt | rfl | hgt
  · rw [burgersBoxShockLeftState_of_le hlt.le, rankineHugoniotSpeed_burgersFlux hA.ne', add_zero]
    have hlin : HasDerivAt (fun s : ℝ ↦ a + (A / 2) * s) (A / 2) t :=
      ((hasDerivAt_const t a).add ((hasDerivAt_id t).const_mul (A / 2))).congr_deriv (by ring)
    exact hlin.congr_of_eventuallyEq <|
      Filter.eventually_of_mem (Iio_mem_nhds hlt) fun s hs ↦ burgersBoxShockPos_of_le (le_of_lt hs)
  · rw [burgersBoxShockLeftState_of_le le_rfl, rankineHugoniotSpeed_burgersFlux hA.ne', add_zero]
    have hlin : HasDerivWithinAt (fun s : ℝ ↦ a + (A / 2) * s) (A / 2) (Iic tStar) tStar :=
      (((hasDerivAt_const tStar a).add
        ((hasDerivAt_id tStar).const_mul (A / 2))).congr_deriv (by ring)).hasDerivWithinAt
    have hL : HasDerivWithinAt (burgersBoxShockPos a A) (A / 2) (Iic tStar) tStar :=
      hlin.congr (fun s hs ↦ burgersBoxShockPos_of_le hs) (burgersBoxShockPos_of_le le_rfl)
    have harg : a * A * tStar = (2 * a) ^ 2 := by dsimp [tStar]; field_simp [hA.ne']; ring
    have hmatch : -a + 2 * Real.sqrt (a * A * tStar) = a + (A / 2) * tStar := by
      rw [harg, Real.sqrt_sq (by linarith)]; dsimp [tStar]; field_simp [hA.ne']; ring
    have hdmatch : Real.sqrt (a * A * tStar) / tStar = A / 2 := by
      rw [harg, Real.sqrt_sq (by linarith)]; dsimp [tStar]; field_simp [hA.ne', ha.ne']; ring
    have hR : HasDerivWithinAt (burgersBoxShockPos a A) (A / 2) (Ici tStar) tStar :=
      (hdmatch ▸ (hasDerivAt_parabolicShock ha hA htStar_pos).hasDerivWithinAt).congr
        (fun s hs ↦ by
          rcases eq_or_lt_of_le hs with rfl | hgt
          · rw [burgersBoxShockPos_of_le le_rfl, hmatch]
          · exact burgersBoxShockPos_of_gt hgt)
        (by rw [burgersBoxShockPos_of_le le_rfl, hmatch])
    have hunion := hL.union hR
    rwa [Iic_union_Ici, hasDerivWithinAt_univ] at hunion
  · have hpos_left : 0 < 2 * Real.sqrt (a * A * t) / t := by positivity
    rw [burgersBoxShockLeftState_of_gt hgt, rankineHugoniotSpeed_burgersFlux hpos_left.ne',
      add_zero]
    exact ((hasDerivAt_parabolicShock ha hA ht).congr_deriv (by ring)).congr_of_eventuallyEq <|
      Filter.eventually_of_mem (Ioi_mem_nhds hgt) fun s hs ↦ burgersBoxShockPos_of_gt hs

/-- Strict Lax entropy shock admissibility of the Burgers box shock for every `t > 0`. -/
theorem isStrictLaxShock_burgersBoxShock {a A t : ℝ} (ha : 0 < a) (hA : 0 < A) (ht : 0 < t) :
    IsStrictLaxShock burgersFlux (burgersBoxShockLeftState a A t) 0 := by
  rw [isStrictLaxShock_burgersFlux_iff]; exact burgersBoxShockLeftState_pos ha hA ht

private lemma isClassicalConservationSolution_burgers_of_eventually_const {c : ℝ} {I Ω : Set ℝ}
    {u : ℝ × ℝ → ℝ}
    (ht_eq : ∀ t ∈ I, ∀ x ∈ Ω, (fun s ↦ u (s, x)) =ᶠ[𝓝 t] fun _ ↦ c)
    (hx_eq : ∀ t ∈ I, ∀ x ∈ Ω, (fun y ↦ u (t, y)) =ᶠ[𝓝 x] fun _ ↦ c) :
    IsClassicalConservationSolution burgersFlux I Ω u := by
  rw [isClassicalConservationSolution_iff]
  intro t ht x hx
  have hdt := (hasDerivAt_const t c).congr_of_eventuallyEq (ht_eq t ht x hx)
  have hdx := (hasDerivAt_const x (burgersFlux c)).congr_of_eventuallyEq
    ((hx_eq t ht x hx).mono fun _ hy ↦ congrArg burgersFlux hy)
  exact ⟨hdt.differentiableAt, hdx.differentiableAt, by rw [hdt.deriv, hdx.deriv, add_zero]⟩

/-- Classical Burgers PDE satisfaction for `burgersBoxSol` on the left zero region
`{t > 0, x < -a}`. -/
theorem isClassicalConservationSolution_burgersBoxSol_left {a A : ℝ} {I Ω : Set ℝ}
    (hI : ∀ t ∈ I, 0 < t) (hΩ : ∀ x ∈ Ω, x < -a) :
    IsClassicalConservationSolution burgersFlux I Ω (fun q ↦ burgersBoxSol a A q.1 q.2) :=
  isClassicalConservationSolution_burgers_of_eventually_const
    (fun t ht x hx ↦ Filter.eventually_of_mem (Ioi_mem_nhds (hI t ht)) fun _ hs ↦
      burgersBoxSol_left_of_pos hs (hΩ x hx))
    (fun t ht x hx ↦ Filter.eventually_of_mem (Iio_mem_nhds (hΩ x hx)) fun _ hy ↦
      burgersBoxSol_left_of_pos (hI t ht) hy)

/-- Classical Burgers PDE satisfaction for `burgersBoxSol` inside the rarefaction fan
`{t > 0, -a < x < min (-a + A * t) (burgersBoxShockPos a A t)}`. -/
theorem isClassicalConservationSolution_burgersBoxSol_fan {a A : ℝ} {I Ω : Set ℝ}
    (ha : 0 < a) (hA : 0 < A) (hI : ∀ t ∈ I, 0 < t)
    (hreg : ∀ t ∈ I, ∀ x ∈ Ω, -a < x ∧ x < min (-a + A * t) (burgersBoxShockPos a A t)) :
    IsClassicalConservationSolution burgersFlux I Ω (fun q ↦ burgersBoxSol a A q.1 q.2) := by
  have hfan : ∀ s y, 0 < s → -a < y → y < min (-a + A * s) (burgersBoxShockPos a A s) →
      burgersBoxSol a A s y = (y + a) / s := fun s y hs hy1 hy2 ↦ by
    rcases le_or_gt s (4 * a / A) with hle | hgt
    · exact burgersBoxSol_fan_of_le hs hle hy1.le (lt_min_iff.mp hy2).1
    · have hlt := (lt_min_iff.mp hy2).2; rw [burgersBoxShockPos_of_gt hgt] at hlt
      exact burgersBoxSol_fan_of_gt hs hgt hy1.le hlt
  refine IsQuasilinearTransportSolution.isClassicalConservationSolution ?_
  rw [isQuasilinearTransportSolution_iff]
  intro t ht x hx
  have ht0 : 0 < t := hI t ht
  obtain ⟨hx1, hx2⟩ := hreg t ht x hx
  have hmin_cont : ContinuousAt (fun s ↦ min (-a + A * s) (burgersBoxShockPos a A s)) t :=
    (by fun_prop : ContinuousAt (fun s ↦ -a + A * s) t).min
      (hasDerivAt_burgersBoxShockPos ha hA ht0).continuousAt
  have ht_ev : (fun s ↦ burgersBoxSol a A s x) =ᶠ[𝓝 t] fun s ↦ (x + a) / s := by
    filter_upwards [Ioi_mem_nhds ht0, hmin_cont.eventually (lt_mem_nhds hx2)] with s hs1 hs2
    exact hfan s x hs1 hx1 hs2
  have hx_ev : (fun y ↦ burgersBoxSol a A t y) =ᶠ[𝓝 x] fun y ↦ (y + a) / t := by
    filter_upwards [Ioi_mem_nhds hx1, Iio_mem_nhds hx2] with y hy1 hy2
    exact hfan t y ht0 hy1 hy2
  have hdt : HasDerivAt (fun s ↦ burgersBoxSol a A s x) (-(x + a) / t ^ 2) t :=
    ((((hasDerivAt_inv ht0.ne').const_mul (x + a)).congr_of_eventuallyEq
      (Eventually.of_forall fun s ↦ by rw [div_eq_mul_inv])).congr_deriv
        (by ring)).congr_of_eventuallyEq ht_ev
  have hdx : HasDerivAt (fun y ↦ burgersBoxSol a A t y) (1 / t) x :=
    (((hasDerivAt_id x).add_const a).div_const t).congr_of_eventuallyEq hx_ev
  refine ⟨hdt.differentiableAt, hdx.differentiableAt, differentiable_burgersFlux _, ?_⟩
  rw [hdt.deriv, hdx.deriv, deriv_burgersFlux, hfan t x ht0 hx1 hx2]
  have htne : t ≠ 0 := ht0.ne'
  field_simp [htne]; ring

/-- Classical Burgers PDE satisfaction for `burgersBoxSol` on the pre-interaction plateau
`{0 < t < 4 * a / A, -a + A * t < x < a + (A / 2) * t}`. -/
theorem isClassicalConservationSolution_burgersBoxSol_plateau {a A : ℝ} {I Ω : Set ℝ}
    (hA : 0 < A) (hI : ∀ t ∈ I, t ∈ Ioo 0 (4 * a / A))
    (hreg : ∀ t ∈ I, ∀ x ∈ Ω, -a + A * t < x ∧ x < a + (A / 2) * t) :
    IsClassicalConservationSolution burgersFlux I Ω (fun q ↦ burgersBoxSol a A q.1 q.2) := by
  refine isClassicalConservationSolution_burgers_of_eventually_const (c := A) ?_ ?_
  · intro t ht x hx
    obtain ⟨h1, h2⟩ := hreg t ht x hx
    filter_upwards [isOpen_Ioo.mem_nhds (hI t ht),
      (isOpen_lt (continuous_const.add (continuous_const.mul continuous_id))
        continuous_const).mem_nhds h1,
      (isOpen_lt continuous_const
        (continuous_const.add (continuous_const.mul continuous_id))).mem_nhds h2] with
      s hs hs1 hs2
    exact burgersBoxSol_plateau hs.1 hs.2.le hs1.le hs2 hA
  · intro t ht x hx
    obtain ⟨h1, h2⟩ := hreg t ht x hx
    filter_upwards [Ioi_mem_nhds h1, Iio_mem_nhds h2] with y hy1 hy2
    exact burgersBoxSol_plateau (hI t ht).1 (hI t ht).2.le hy1.le hy2 hA

/-- Classical Burgers PDE satisfaction for `burgersBoxSol` strictly ahead of the shock
`{t > 0, burgersBoxShockPos a A t < x}`. -/
theorem isClassicalConservationSolution_burgersBoxSol_right {a A : ℝ} {I Ω : Set ℝ}
    (ha : 0 < a) (hA : 0 < A) (hI : ∀ t ∈ I, 0 < t)
    (hreg : ∀ t ∈ I, ∀ x ∈ Ω, burgersBoxShockPos a A t < x) :
    IsClassicalConservationSolution burgersFlux I Ω (fun q ↦ burgersBoxSol a A q.1 q.2) := by
  have hval : ∀ s y, 0 < s → burgersBoxShockPos a A s < y → burgersBoxSol a A s y = 0 :=
    fun s y hs hy ↦ by
      rcases le_or_gt s (4 * a / A) with hle | hgt
      · rw [burgersBoxShockPos_of_le hle] at hy; exact burgersBoxSol_right_of_le ha hA hs hle hy.le
      · rw [burgersBoxShockPos_of_gt hgt] at hy; exact burgersBoxSol_right_of_gt hs hgt hy.le
  refine isClassicalConservationSolution_burgers_of_eventually_const (c := 0) ?_ ?_
  · intro t ht x hx
    filter_upwards [Ioi_mem_nhds (hI t ht),
      (hasDerivAt_burgersBoxShockPos ha hA (hI t ht)).continuousAt.eventually
        (gt_mem_nhds (hreg t ht x hx))] with s hs1 hs2
    exact hval s x hs1 hs2
  · intro t ht x hx
    filter_upwards [Ioi_mem_nhds (hreg t ht x hx)] with y hy
    exact hval t y (hI t ht) hy

private lemma intervalIntegral_rarefaction_fan (a t w : ℝ) :
    (∫ x in (-a)..(-a + w), (x + a) / t) = w ^ 2 / (2 * t) := by
  have hrew : (fun x : ℝ ↦ (x + a) / t) = fun x ↦ (1 / t) * x + (a / t) := funext fun x ↦ by ring
  rw [hrew, intervalIntegral_affine_eq_trapezoid]; ring

private lemma intervalIntegrable_of_eqOn_Ioo {g h : ℝ → ℝ} {p q : ℝ} (hpq : p ≤ q)
    (hh : Continuous h) (heq : ∀ x ∈ Ioo p q, g x = h x) :
    IntervalIntegrable g volume p q :=
  (hh.intervalIntegrable p q).congr_uIoo fun x hx ↦ (heq x (uIoo_of_le hpq ▸ hx)).symm

private lemma intervalIntegral_eq_of_zero_outside {g : ℝ → ℝ} {L c₁ c₂ R : ℝ}
    (hL : L ≤ c₁) (hR : c₂ ≤ R)
    (hi : IntervalIntegrable g volume c₁ c₂)
    (h1 : ∀ x ∈ Ioo L c₁, g x = 0) (h3 : ∀ x ∈ Ioo c₂ R, g x = 0) :
    (∫ x in L..R, g x) = ∫ x in c₁..c₂, g x := by
  have hi1 := intervalIntegrable_of_eqOn_Ioo hL continuous_const h1
  have hi3 := intervalIntegrable_of_eqOn_Ioo hR continuous_const h3
  rw [← intervalIntegral.integral_add_adjacent_intervals (hi1.trans hi) hi3,
    ← intervalIntegral.integral_add_adjacent_intervals hi1 hi,
    intervalIntegral.integral_congr_Ioo_of_le hL h1,
    intervalIntegral.integral_congr_Ioo_of_le hR h3,
    intervalIntegral.integral_zero, intervalIntegral.integral_zero, zero_add, add_zero]

/-- Exact constant total mass of the Burgers box rarefaction–shock solution: for all `a > 0`,
`A > 0`, `t ≥ 0`, and any interval `[L, R]` containing `[-a, burgersBoxShockPos a A t]`,
`∫ x in L..R, burgersBoxSol a A t x = 2 * a * A`. -/
theorem integral_burgersBoxSol_eq {a A t L R : ℝ} (ha : 0 < a) (hA : 0 < A) (ht0 : 0 ≤ t)
    (hL : L ≤ -a) (hR : burgersBoxShockPos a A t ≤ R) :
    (∫ x in L..R, burgersBoxSol a A t x) = 2 * a * A := by
  rcases eq_or_lt_of_le ht0 with rfl | htpos
  · rw [burgersBoxShockPos_zero ha hA] at hR
    have haa : -a ≤ a := by linarith
    have hEq2 : ∀ x ∈ Ioo (-a) a, burgersBoxSol a A 0 x = A := fun x hx ↦
      burgersBoxSol_zero_mem ⟨hx.1.le, hx.2.le⟩
    rw [intervalIntegral_eq_of_zero_outside hL hR
        (intervalIntegrable_of_eqOn_Ioo haa continuous_const hEq2)
        (fun x hx ↦ burgersBoxSol_zero_notMem fun h ↦ by linarith [hx.2, h.1])
        (fun x hx ↦ burgersBoxSol_zero_notMem fun h ↦ by linarith [hx.1, h.2]),
      intervalIntegral.integral_congr_Ioo_of_le haa hEq2,
      intervalIntegral.integral_const, smul_eq_mul]
    ring
  · rcases le_or_gt t (4 * a / A) with hle | hgt
    · rw [burgersBoxShockPos_of_le hle] at hR
      set x₁ : ℝ := -a + A * t
      set x₂ : ℝ := a + (A / 2) * t
      have hAt : A * t ≤ 4 * a := by
        have := mul_le_mul_of_nonneg_left hle hA.le; rwa [mul_div_cancel₀ _ hA.ne'] at this
      have h12 : -a ≤ x₁ := by dsimp [x₁]; linarith [mul_pos hA htpos]
      have h23 : x₁ ≤ x₂ := by dsimp [x₁, x₂]; linarith
      have hEq2 : ∀ x ∈ Ioo (-a) x₁, burgersBoxSol a A t x = (x + a) / t := fun x hx ↦
        burgersBoxSol_fan_of_le htpos hle hx.1.le hx.2
      have hEq3 : ∀ x ∈ Ioo x₁ x₂, burgersBoxSol a A t x = A := fun x hx ↦
        burgersBoxSol_plateau htpos hle hx.1.le hx.2 hA
      have hi2 := intervalIntegrable_of_eqOn_Ioo h12 (by fun_prop) hEq2
      have hi3 := intervalIntegrable_of_eqOn_Ioo h23 continuous_const hEq3
      rw [intervalIntegral_eq_of_zero_outside hL hR (hi2.trans hi3)
          (fun x hx ↦ burgersBoxSol_left_of_pos htpos hx.2)
          (fun x hx ↦ burgersBoxSol_right_of_le ha hA htpos hle hx.1.le),
        ← intervalIntegral.integral_add_adjacent_intervals hi2 hi3,
        intervalIntegral.integral_congr_Ioo_of_le h12 hEq2,
        intervalIntegral.integral_congr_Ioo_of_le h23 hEq3,
        intervalIntegral_rarefaction_fan a t (A * t),
        intervalIntegral.integral_const, smul_eq_mul]
      have htne : t ≠ 0 := htpos.ne'
      dsimp [x₁, x₂]; field_simp [htne]; ring
    · rw [burgersBoxShockPos_of_gt hgt] at hR
      set w : ℝ := 2 * Real.sqrt (a * A * t)
      have h12 : -a ≤ -a + w := by dsimp [w]; linarith [Real.sqrt_nonneg (a * A * t)]
      have hEq2 : ∀ x ∈ Ioo (-a) (-a + w), burgersBoxSol a A t x = (x + a) / t := fun x hx ↦
        burgersBoxSol_fan_of_gt htpos hgt hx.1.le hx.2
      rw [intervalIntegral_eq_of_zero_outside hL hR
          (intervalIntegrable_of_eqOn_Ioo h12 (by fun_prop) hEq2)
          (fun x hx ↦ burgersBoxSol_left_of_pos htpos hx.2)
          (fun x hx ↦ burgersBoxSol_right_of_gt htpos hgt hx.1.le),
        intervalIntegral.integral_congr_Ioo_of_le h12 hEq2,
        intervalIntegral_rarefaction_fan a t w]
      have hsq : w ^ 2 = 4 * a * A * t := by
        dsimp [w]; rw [mul_pow, Real.sq_sqrt (by positivity)]; ring
      have htne : t ≠ 0 := htpos.ne'
      rw [hsq]; field_simp [htne]; ring

/-- Support containment for the normalized box `a = π / 4`, `A = 1`: for every `0 ≤ t ≤ 4 * π`,
`burgersBoxShockPos (π / 4) 1 t ≤ 7 * π / 4`. -/
theorem burgersBoxShockPos_pi_div_four_le {t : ℝ} (ht0 : 0 ≤ t) (ht : t ≤ 4 * Real.pi) :
    burgersBoxShockPos (Real.pi / 4) 1 t ≤ 7 * Real.pi / 4 := by
  have hpi : 0 < Real.pi := Real.pi_pos
  have hstar : 4 * (Real.pi / 4) / 1 = Real.pi := by ring
  rcases le_or_gt t Real.pi with hle | hgt
  · rw [burgersBoxShockPos_of_le (by rwa [hstar])]; linarith
  · rw [burgersBoxShockPos_of_gt (by rwa [hstar])]
    have hsqrt : Real.sqrt (Real.pi / 4 * 1 * t) ≤ Real.pi :=
      (Real.sqrt_le_sqrt (by nlinarith : Real.pi / 4 * 1 * t ≤ Real.pi ^ 2)).trans_eq
        (Real.sqrt_sq hpi.le)
    linarith

/-- Exact `2 * π`-periodic mass of the normalized Burgers box wave (`a = π / 4`, `A = 1`) for
every `0 ≤ t ≤ 4 * π`. -/
theorem periodicMass_burgersBoxSol_pi_div_four {t : ℝ} (ht0 : 0 ≤ t) (ht : t ≤ 4 * Real.pi) :
    periodicMass (-Real.pi / 4) (2 * Real.pi) (burgersBoxSol (Real.pi / 4) 1 t) =
      Real.pi / 2 := by
  rw [periodicMass_def]
  have hR : burgersBoxShockPos (Real.pi / 4) 1 t ≤ -Real.pi / 4 + 2 * Real.pi := by
    linarith [burgersBoxShockPos_pi_div_four_le ht0 ht]
  have h := integral_burgersBoxSol_eq (a := Real.pi / 4) (A := 1) (L := -Real.pi / 4)
    (R := -Real.pi / 4 + 2 * Real.pi) (by positivity) one_pos ht0 (by linarith) hR
  linarith

end BurgersBoxWave

/-! ### Active and negative witnesses for `u₀(θ) = sin θ + c` -/

section SineWitnesses

private lemma sin_add_const_props (c : ℝ) :
    (∀ θ, HasDerivAt (fun x ↦ Real.sin x + c) (Real.cos θ) θ) ∧
      (∀ θ, -(1 : ℝ) ≤ Real.cos θ) ∧
      BddAbove (range Real.cos) ∧
      Function.Periodic (fun x ↦ Real.sin x + c) (2 * Real.pi) :=
  ⟨fun θ ↦ (Real.hasDerivAt_sin θ).add_const c,
    fun θ ↦ Real.neg_one_le_cos θ,
    ⟨1, forall_mem_range.2 fun θ ↦ Real.cos_le_one θ⟩,
    fun θ ↦ by simp [Real.sin_add_two_pi]⟩

/-- For `u₀(θ) = sin θ + c`, `charMap u₀ t` is bijective for every `0 ≤ t < 1`. -/
theorem bijective_charMap_sin_add_const (c : ℝ) {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t < 1) :
    Function.Bijective (charMap (fun θ ↦ Real.sin θ + c) t) := by
  obtain ⟨hd, hlow, _, _⟩ := sin_add_const_props c
  exact bijective_charMap_of_lt_inv_neg_inf hd hlow (by norm_num) ht0 (by norm_num; exact ht1)

/-- For `u₀(θ) = sin θ + c`, `burgersClassicalSol` is `2π`-periodic for every `0 ≤ t < 1`. -/
theorem burgersClassicalSol_sin_add_const_periodic (c : ℝ) {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t < 1) :
    Function.Periodic (burgersClassicalSol (fun θ ↦ Real.sin θ + c) t) (2 * Real.pi) :=
  burgersClassicalSol_periodic (sin_add_const_props c).2.2.2
    (bijective_charMap_sin_add_const c ht0 ht1)

/-- Active witness: for `u₀(θ) = sin θ + c`, `burgersClassicalSol` is a classical solution of
inviscid Burgers' equation on `Ico 0 1 × univ`. -/
theorem isClassicalConservationSolution_burgersClassicalSol_sin_add_const (c : ℝ) :
    IsClassicalConservationSolution burgersFlux (Ico 0 1) univ
      (fun q ↦ burgersClassicalSol (fun θ ↦ Real.sin θ + c) q.1 q.2) := by
  obtain ⟨hd, hlow, hhigh, _⟩ := sin_add_const_props c
  simpa using isClassicalConservationSolution_burgersClassicalSol hd one_pos hlow hhigh

/-- Exact constant `2π`-periodic mass `2π c` for `u₀(θ) = sin θ + c` on `Ico 0 1`. -/
theorem periodicMass_burgersClassicalSol_sin_add_const (c a : ℝ) {t : ℝ} (ht : t ∈ Ico 0 1) :
    periodicMass a (2 * Real.pi) (burgersClassicalSol (fun θ ↦ Real.sin θ + c) t) =
      2 * Real.pi * c := by
  obtain ⟨hd, hlow, _, hper⟩ := sin_add_const_props c
  have hconst := periodicMass_burgersClassicalSol_eq (M := 1) hd Real.continuous_cos hper
    (by positivity) one_pos hlow a (by simpa using ht)
  rw [hconst, periodicMass_eq_of_periodic hper a 0, periodicMass_def, zero_add,
    intervalIntegral.integral_add (Real.continuous_sin.intervalIntegrable _ _)
      intervalIntegrable_const,
    integral_sin, Real.cos_zero, Real.cos_two_pi, sub_self, zero_add,
    intervalIntegral.integral_const, smul_eq_mul, sub_zero]

/-- Exact slope along the steepest characteristic from `θ₀ = π` for `u₀(θ) = sin θ + c`:
`∂ₓ u (t, π + t * c) = -1 / (1 - t)` for `0 ≤ t < 1`. -/
theorem deriv_burgersClassicalSol_sin_add_const_pi (c : ℝ) {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t < 1) :
    deriv (burgersClassicalSol (fun θ ↦ Real.sin θ + c) t) (Real.pi + t * c) = -1 / (1 - t) := by
  obtain ⟨hd, hlow, _, _⟩ := sin_add_const_props c
  have hchar : charMap (fun θ ↦ Real.sin θ + c) t Real.pi = Real.pi + t * c := by
    rw [charMap_apply, Real.sin_pi, zero_add]
  rw [← hchar]
  simpa using deriv_burgersClassicalSol_at_charMap (M := 1) hd one_pos hlow Real.cos_pi ht0
    (by simpa using ht1)

/-- Gradient blow-up to `-∞` at `T_b = 1` for `u₀(θ) = sin θ + c`. -/
theorem tendsto_deriv_burgersClassicalSol_sin_add_const_pi_atBot (c : ℝ) :
    Tendsto (fun t ↦ deriv (burgersClassicalSol (fun θ ↦ Real.sin θ + c) t) (Real.pi + t * c))
      (𝓝[<] 1) atBot := by
  obtain ⟨hd, hlow, _, _⟩ := sin_add_const_props c
  simpa [charMap_apply, Real.sin_pi] using
    tendsto_deriv_burgersClassicalSol_atBot (M := 1) hd one_pos hlow Real.cos_pi

/-- Negative sharpness witness: for `u₀(θ) = sin θ + c` and every `t > 1`, `charMap u₀ t` is
not injective. -/
theorem not_injective_charMap_sin_add_const (c : ℝ) {t : ℝ} (ht : 1 < t) :
    ¬ Function.Injective (charMap (fun θ ↦ Real.sin θ + c) t) := by
  obtain ⟨hd, _, _, hper⟩ := sin_add_const_props c
  have hd_pi : HasDerivAt (fun θ ↦ Real.sin θ + c) (-1) Real.pi := by
    simpa [Real.cos_pi] using hd Real.pi
  have hlt : (-1 : ℝ) < -1 / t := by
    rw [lt_div_iff₀ (zero_lt_one.trans ht)]; linarith
  exact not_injective_charMap_of_periodic (by fun_prop) hper (by positivity) hd_pi
    (zero_lt_one.trans ht) hlt

end SineWitnesses

end TauCeti.PDE
