/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Geometry.Metric.HadamardProximal.AsymptoticCenter
public import PaperLib.Geometry.Metric.HadamardProximal.Resolvent

/-!
# $\Delta$-Demiclosedness of Nonexpansive Maps and Moreau–Yosida Resolvents on Hadamard Spaces

This module bridges `AsymptoticCenter` and `Resolvent` by formalizing $\Delta$-demiclosedness at
the origin (`Metric.IsDeltaDemiclosedOn`) for self-mappings on subsets of pseudometric spaces,
proving that every nonexpansive self-map on a closed geodesically convex subset of a Hadamard space
is $\Delta$-demiclosed at the origin (`Metric.isDeltaDemiclosedOn_of_dist_le`), and specializing
the result to constrained Moreau–Yosida resolvents
(`Metric.isDeltaDemiclosedOn_hadamardResolventOn`,
`Metric.mem_minimizersOn_of_deltaConverges_of_tendsto_hadamardResolventOn`).

All results in this module are proved unconditionally under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`).

## Main definitions

- `Metric.IsDeltaDemiclosedOn`: $\Delta$-demiclosedness at the origin (`I - T` demiclosed at `0`
  with respect to `Metric.DeltaConverges`).

## Main results

- `Metric.isDeltaDemiclosedOn_def`, `Metric.isDeltaDemiclosedOn_iff`: definitional equality and
  unfolding equivalence for `Metric.IsDeltaDemiclosedOn`.
- `Metric.isDeltaDemiclosedOn_of_dist_le`: Kirk–Panyanak $\Delta$-demiclosedness principle—every
  nonexpansive self-mapping of a closed geodesically convex subset of a Hadamard space is
  $\Delta$-demiclosed at the origin.
- `Metric.isDeltaDemiclosedOn_hadamardResolventOn`,
  `Metric.mem_minimizersOn_of_deltaConverges_of_tendsto_hadamardResolventOn`: constrained
  Moreau–Yosida resolvents on Hadamard spaces are $\Delta$-demiclosed at the origin and certify
  constrained minimizers from $\Delta$-limits with vanishing proximal displacement.

## References

- Miroslav Bačák, *The proximal point algorithm in metric spaces*, Israel Journal of Mathematics
  (2013), doi:10.1007/s11856-012-0091-3.
- Miroslav Bačák, *Convex Analysis and Optimization in Hadamard Spaces*, De Gruyter (2014),
  doi:10.1515/9783110361629.
- Jürgen Jost, *Nonpositive Curvature: Geometric and Analytic Aspects*, Birkhäuser (1997),
  doi:10.1007/978-3-0348-8918-6.
- William A. Kirk and Banchong Panyanak, *A concept of convergence in geodesic spaces*, Nonlinear
  Analysis: Theory, Methods & Applications (2008), doi:10.1016/j.na.2007.04.011.
* Muhammad Aqeel Ahmad Khan, Hafiza Arham Maqbool, *A multi-step approximant for fixed point
  problem and convex optimization problem in Hadamard spaces*, arXiv:1802.09717 (2018) (source
  licensed under CC BY 4.0).

## Tags

Hadamard space, CAT(0) space, Delta-convergence, demiclosedness, nonexpansive map,
Moreau-Yosida resolvent
-/

public section

open Filter Set
open scoped Topology

namespace Metric

section PseudoMetricSpace

variable {X : Type*} [PseudoMetricSpace X]

/-- A mapping `T : X → X` is *$\Delta$-demiclosed at the origin* on `C ⊆ X` if for every sequence
`x : ℕ → X` in `C` and point `p : X` such that `DeltaConverges x p` and
`dist (x n) (T (x n)) → 0` as `n → ∞`, `p` is a fixed point of `T` (`T p = p`). -/
@[expose] def IsDeltaDemiclosedOn (C : Set X) (T : X → X) : Prop :=
  ∀ ⦃x : ℕ → X⦄ ⦃p : X⦄, (∀ n, x n ∈ C) → DeltaConverges x p →
    Tendsto (fun n ↦ dist (x n) (T (x n))) atTop (𝓝 0) → Function.IsFixedPt T p

/-- Definitional equality for `Metric.IsDeltaDemiclosedOn`. -/
theorem isDeltaDemiclosedOn_def (C : Set X) (T : X → X) :
    IsDeltaDemiclosedOn C T =
      (∀ ⦃x : ℕ → X⦄ ⦃p : X⦄, (∀ n, x n ∈ C) → DeltaConverges x p →
        Tendsto (fun n ↦ dist (x n) (T (x n))) atTop (𝓝 0) → Function.IsFixedPt T p) :=
  rfl

/-- Unfolding equivalence for `Metric.IsDeltaDemiclosedOn`. -/
@[simp, grind =]
theorem isDeltaDemiclosedOn_iff {C : Set X} {T : X → X} :
    IsDeltaDemiclosedOn C T ↔
      ∀ ⦃x : ℕ → X⦄ ⦃p : X⦄, (∀ n, x n ∈ C) → DeltaConverges x p →
        Tendsto (fun n ↦ dist (x n) (T (x n))) atTop (𝓝 0) → Function.IsFixedPt T p :=
  Iff.rfl

end PseudoMetricSpace

section Hadamard

variable {X : Type*} [MetricSpace X] [CompleteSpace X] [TauCeti.IsCATZeroSpace X]

/-- Every nonexpansive self-mapping `T` of a closed geodesically convex subset `C` of a Hadamard
space is $\Delta$-demiclosed at the origin on `C`. -/
theorem isDeltaDemiclosedOn_of_dist_le {C : Set X} (hCcl : IsClosed C)
    (hCconv : IsGeodesicallyConvex C) {T : X → X} (hMaps : MapsTo T C C)
    (hT : ∀ ⦃u⦄, u ∈ C → ∀ ⦃v⦄, v ∈ C → dist (T u) (T v) ≤ dist u v) :
    IsDeltaDemiclosedOn C T := by
  intro x p hxC hΔ hdisp
  have hpC : p ∈ C := hΔ.mem_of_forall_mem hCcl hCconv hxC
  have hTpC : T p ∈ C := hMaps hpC
  have hCne : C.Nonempty := ⟨x 0, hxC 0⟩
  have hcenter : asymptoticCenterSet C x = {p} := by
    simpa only [Function.comp_id] using
      ((deltaConverges_iff_forall_subseq_asymptoticCenterSet_eq hCne hCcl hCconv hxC).1 hΔ).2
        id strictMono_id
  have hp_mem : p ∈ asymptoticCenterSet C x := by
    rw [hcenter]
    exact mem_singleton p
  have hrad_le : asymptoticRadius x (T p) ≤ asymptoticRadius x p := by
    refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    have hε2 : 0 < ε / 2 := half_pos hε
    have hR0 : 0 ≤ asymptoticRadius x p + ε :=
      add_nonneg (asymptoticRadius_nonneg hΔ.isBounded_range p) hε.le
    refine asymptoticRadius_le_of_eventually hR0 ?_
    filter_upwards [eventually_dist_le_asymptoticRadius_add hΔ.isBounded_range p hε2,
      hdisp.eventually (gt_mem_nhds hε2)] with n hn1 hn2
    calc dist (T p) (x n)
        ≤ dist (T p) (T (x n)) + dist (T (x n)) (x n) := dist_triangle _ _ _
      _ ≤ dist p (x n) + dist (x n) (T (x n)) := by
          rw [dist_comm (T (x n)) (x n)]
          exact add_le_add (hT hpC (hxC n)) le_rfl
      _ ≤ asymptoticRadius x p + ε := by linarith
  have hTp_mem : T p ∈ asymptoticCenterSet C x :=
    ⟨hTpC, fun y hy ↦ hrad_le.trans (hp_mem.2 y hy)⟩
  rw [hcenter, mem_singleton_iff] at hTp_mem
  exact hTp_mem

section HadamardResolventDemiclosed

variable {C : Set X} {φ : X → EReal}

/-- For `k > 0`, the constrained Moreau–Yosida resolvent `hadamardResolventOn C φ k` on a closed
geodesically convex subset `C` of a Hadamard space is $\Delta$-demiclosed at the origin on `C`. -/
theorem isDeltaDemiclosedOn_hadamardResolventOn (hCcl : IsClosed C)
    (hCconv : IsGeodesicallyConvex C) (hφ : TauCeti.IsProper φ) (hdom : ∃ y ∈ C, φ y ≠ ⊤)
    (hconv : TauCeti.GeodesicallyConvex 0 φ) (hlsc : LowerSemicontinuous φ) {k : ℝ} (hk : 0 < k) :
    IsDeltaDemiclosedOn C (hadamardResolventOn C φ k) :=
  isDeltaDemiclosedOn_of_dist_le hCcl hCconv
    (fun x _ ↦ hadamardResolventOn_mem hCcl hCconv hφ hdom hconv hlsc hk x)
    (fun u _ v _ ↦ dist_hadamardResolventOn_le hCcl hCconv hφ hdom hconv hlsc k u v)

/-- If `x : ℕ → X` in `C` $\Delta$-converges to `p` and
`dist (x n) (hadamardResolventOn C φ k (x n)) → 0` for some `k > 0`, then `p ∈ minimizersOn C φ`. -/
theorem mem_minimizersOn_of_deltaConverges_of_tendsto_hadamardResolventOn (hCcl : IsClosed C)
    (hCconv : IsGeodesicallyConvex C) (hφ : TauCeti.IsProper φ) (hdom : ∃ y ∈ C, φ y ≠ ⊤)
    (hconv : TauCeti.GeodesicallyConvex 0 φ) (hlsc : LowerSemicontinuous φ) {k : ℝ} (hk : 0 < k)
    {x : ℕ → X} {p : X} (hxC : ∀ n, x n ∈ C) (hΔ : DeltaConverges x p)
    (hdisp : Tendsto (fun n ↦ dist (x n) (hadamardResolventOn C φ k (x n))) atTop (𝓝 0)) :
    p ∈ minimizersOn C φ :=
  (isFixedPt_hadamardResolventOn_iff hCcl hCconv hφ hdom hconv hlsc hk).1
    (isDeltaDemiclosedOn_hadamardResolventOn hCcl hCconv hφ hdom hconv hlsc hk hxC hΔ hdisp)

end HadamardResolventDemiclosed

end Hadamard

end Metric
