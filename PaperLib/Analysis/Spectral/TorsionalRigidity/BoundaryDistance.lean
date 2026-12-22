/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.Spectral.TorsionalRigidity.Basic
public import TauCeti.Analysis.Sobolev.W1p.VanishingBoundary

import PaperLib.Analysis.Convex.OrientedDistance
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import TauCeti.Analysis.Calculus.FDeriv.InfDist
import TauCeti.Analysis.PDE.EnergyForm.Restriction
import TauCeti.Analysis.Sobolev.W1p.MeasurePreserving
import TauCeti.Analysis.Sobolev.WeakDeriv.Lipschitz
import TauCeti.MeasureTheory.Constructions.HaarToSphere
import TauCeti.MeasureTheory.Function.Coarea.Integral
import TauCeti.MeasureTheory.Group.Integral
import TauCeti.MeasureTheory.Measure.Haar.InnerProductSpace

/-!
# Boundary-Distance Moments, Profile Test Functions, and Comparison Bounds for Torsional Rigidity

Boundary-distance geometry (`δ_Ω`, inradius `ρ(Ω)`, second boundary-distance moment `I_2(Ω)`),
Lipschitz boundary-distance profile test functions `φ ∘ δ_Ω ∈ W^{1,2}_0(Ω)`, the universal
dimension-free lower bound `I_2(Ω) ≤ T(Ω)`, the pointwise parabolic barrier and
Bañuelos–van den Berg–Carroll lower bound `(2 / d) I_2(Ω) ≤ T(Ω)`, and exact Euclidean ball
formulas `T(B(x₀, R)) = (2 (d + 1) / d) I_2(B(x₀, R))` for open sets `Ω ⊆ ℝ^d`.

## Main declarations

* `TauCeti.PDE.boundaryDist`, `TauCeti.PDE.inradius`, `TauCeti.PDE.boundaryDistMoment`:
  distance to the complement `δ_Ω(x) = dist(x, Ωᶜ)`, domain inradius `ρ(Ω) = sup_{x ∈ Ω} δ_Ω(x)`,
  and second boundary-distance moment `I_2(Ω) = ∫_Ω δ_Ω(x)² dx`.
* `TauCeti.PDE.boundaryDist_eq_infDist_frontier_of_mem`,
  `TauCeti.PDE.boundaryDistMoment_eq_integral_infDist_frontier_sq`: frontier-distance bridge on
  bounded open domains in dimension `d ≥ 1`.
* `TauCeti.PDE.boundaryDistMoment_nonneg`, `TauCeti.PDE.boundaryDistMoment_bot`,
  `TauCeti.PDE.boundaryDistMoment_pos`, `TauCeti.PDE.boundaryDistMoment_mono`,
  `TauCeti.PDE.boundaryDistMoment_translate`, `TauCeti.PDE.boundaryDistMoment_dilate`: basic
  positivity, domain monotonicity, translation invariance, and scaling of `I_2(Ω)`.
* `TauCeti.PDE.boundaryDistProfileW1p0`, `TauCeti.PDE.value_boundaryDistProfileW1p0_ae`,
  `TauCeti.PDE.norm_gradient_boundaryDistProfileW1p0_ae`,
  `TauCeti.PDE.norm_gradient_boundaryDistProfileW1p0_le_ae`,
  `TauCeti.PDE.integrableOn_two_mul_profile_sub_deriv_sq`,
  `TauCeti.PDE.four_mul_integral_profile_le_torsionalRigidity`: Lipschitz boundary-distance profile
  embedding `φ ∘ δ_Ω ∈ W^{1,2}_0(Ω)`, weak gradient norm identity `‖∇(φ ∘ δ_Ω)‖ = |φ'(δ_Ω)|` a.e.,
  and variational lower bound.
* `TauCeti.PDE.boundaryDistMoment_le_torsionalRigidity`,
  `TauCeti.PDE.boundaryDist_sq_div_two_mul_le_torsionStressFunction_ae`,
  `TauCeti.PDE.two_div_dim_mul_boundaryDistMoment_le_torsionalRigidity`: universal dimension-free
  lower bound `I_2(Ω) ≤ T(Ω)`, pointwise parabolic barrier `δ_Ω(x)² / (2d) ≤ u_Ω(x)` a.e., and
  Bañuelos–van den Berg–Carroll lower bound `(2 / d) I_2(Ω) ≤ T(Ω)`.
* `TauCeti.PDE.boundaryDist_ballOpen_of_mem`, `TauCeti.PDE.inradius_ballOpen`,
  `TauCeti.PDE.boundaryDistMoment_ball`,
  `TauCeti.PDE.torsionalRigidity_ball_eq_mul_boundaryDistMoment`,
  `TauCeti.PDE.two_div_dim_mul_boundaryDistMoment_lt_torsionalRigidity_unitBall`: exact Euclidean
  ball formulas and strict suboptimality witness for the `2 / d` constant on balls.

## References

* M. A. Perelmuter, *A sharp lower bound for torsional rigidity of convex domains*,
  arXiv:2610.39666 (2026) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

namespace TauCeti

namespace PDE

open Filter InnerProductSpace _root_.MeasureTheory Metric Set TopologicalSpace
open scoped ENNReal Gradient InnerProductSpace NNReal Topology

/-! ### Boundary Distance, Inradius, and Second Boundary-Distance Moment -/

section BoundaryDistBasic

variable {d : ℕ}

/-- The distance `δ_Ω(x) = infDist x Ωᶜ` from `x ∈ ℝ^d` to the complement of an open set
`Ω ⊆ ℝ^d` (inheriting `Metric.infDist`'s convention `infDist x ∅ = 0` when `Ω = ⊤`). -/
def boundaryDist (Omega : Opens (EuclideanSpace ℝ (Fin d)))
    (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  Metric.infDist x (Omega : Set (EuclideanSpace ℝ (Fin d)))ᶜ

/-- The inradius `ρ(Ω) = sup_{x ∈ Ω} δ_Ω(x)` of an open set `Ω ⊆ ℝ^d` (equal to `0` on `⊥`, and
finite whenever `Ω` is bounded). -/
def inradius (Omega : Opens (EuclideanSpace ℝ (Fin d))) : ℝ :=
  sSup (boundaryDist Omega '' (Omega : Set (EuclideanSpace ℝ (Fin d))))

/-- The second boundary-distance moment `I_2(Ω) = ∫_Ω δ_Ω(x)² dx` of an open set `Ω ⊆ ℝ^d`. When
`Ω` is bounded, `x ↦ δ_Ω(x)²` is continuous and bounded on `Ω`, so the Bochner integral computes
the genuine finite Lebesgue integral. -/
def boundaryDistMoment (Omega : Opens (EuclideanSpace ℝ (Fin d))) : ℝ :=
  ∫ x in (Omega : Set (EuclideanSpace ℝ (Fin d))), boundaryDist Omega x ^ 2

theorem boundaryDist_def (Omega : Opens (EuclideanSpace ℝ (Fin d)))
    (x : EuclideanSpace ℝ (Fin d)) :
    boundaryDist Omega x = Metric.infDist x (Omega : Set (EuclideanSpace ℝ (Fin d)))ᶜ := by rfl

@[simp, grind =]
theorem boundaryDist_apply (Omega : Opens (EuclideanSpace ℝ (Fin d)))
    (x : EuclideanSpace ℝ (Fin d)) :
    boundaryDist Omega x = Metric.infDist x (Omega : Set (EuclideanSpace ℝ (Fin d)))ᶜ := by rfl

theorem inradius_def (Omega : Opens (EuclideanSpace ℝ (Fin d))) :
    inradius Omega = sSup (boundaryDist Omega '' (Omega : Set (EuclideanSpace ℝ (Fin d)))) := by
  rfl

theorem boundaryDistMoment_def (Omega : Opens (EuclideanSpace ℝ (Fin d))) :
    boundaryDistMoment Omega =
      ∫ x in (Omega : Set (EuclideanSpace ℝ (Fin d))), boundaryDist Omega x ^ 2 := by rfl

/-- `boundaryDist Ω` is everywhere nonnegative. -/
theorem boundaryDist_nonneg (Omega : Opens (EuclideanSpace ℝ (Fin d)))
    (x : EuclideanSpace ℝ (Fin d)) :
    0 ≤ boundaryDist Omega x :=
  Metric.infDist_nonneg

theorem boundaryDist_bot (x : EuclideanSpace ℝ (Fin d)) :
    boundaryDist (⊥ : Opens (EuclideanSpace ℝ (Fin d))) x = 0 :=
  Metric.infDist_zero_of_mem (show x ∈ ((⊥ : Opens (EuclideanSpace ℝ (Fin d))) : Set _)ᶜ by simp)

theorem boundaryDist_top (x : EuclideanSpace ℝ (Fin d)) :
    boundaryDist (⊤ : Opens (EuclideanSpace ℝ (Fin d))) x = 0 := by
  simp

/-- Outside `Ω`, `boundaryDist Ω` vanishes identically. -/
theorem boundaryDist_eq_zero_of_notMem {Omega : Opens (EuclideanSpace ℝ (Fin d))}
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ∉ (Omega : Set (EuclideanSpace ℝ (Fin d)))) :
    boundaryDist Omega x = 0 :=
  Metric.infDist_zero_of_mem hx

/-- On `frontier Ω ⊆ Ωᶜ`, `boundaryDist Ω` vanishes identically. -/
theorem boundaryDist_eq_zero_of_mem_frontier {Omega : Opens (EuclideanSpace ℝ (Fin d))}
    {x : EuclideanSpace ℝ (Fin d)}
    (hx : x ∈ frontier (Omega : Set (EuclideanSpace ℝ (Fin d)))) :
    boundaryDist Omega x = 0 := by
  apply boundaryDist_eq_zero_of_notMem
  rw [Omega.isOpen.frontier_eq] at hx
  exact hx.2

/-- `boundaryDist Ω` is `1`-Lipschitz on `ℝ^d`. -/
theorem lipschitzWith_one_boundaryDist (Omega : Opens (EuclideanSpace ℝ (Fin d))) :
    LipschitzWith 1 (boundaryDist Omega) :=
  Metric.lipschitz_infDist_pt _

/-- `boundaryDist Ω` is continuous on `ℝ^d`. -/
theorem continuous_boundaryDist (Omega : Opens (EuclideanSpace ℝ (Fin d))) :
    Continuous (boundaryDist Omega) :=
  (lipschitzWith_one_boundaryDist Omega).continuous

/-- Whenever `Ωᶜ` is nonempty and `x ∈ Ω`, `0 < boundaryDist Ω x`. -/
theorem boundaryDist_pos_of_mem {Omega : Opens (EuclideanSpace ℝ (Fin d))}
    (hcompl : (Omega : Set (EuclideanSpace ℝ (Fin d)))ᶜ.Nonempty)
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ Omega) :
    0 < boundaryDist Omega x :=
  (Omega.isOpen.isClosed_compl.notMem_iff_infDist_pos hcompl).1 (not_not.2 hx)

/-- For every open set `Ω ⊆ ℝ^d` and `x ∈ ℝ^d`, the open ball `B(x, δ_Ω(x))` is contained in `Ω`
(note that for `x ∉ Ω` or `Ω = ⊤`, `δ_Ω(x) = 0` so `B(x, 0) = ∅ ⊆ Ω`). -/
theorem ball_boundaryDist_subset (Omega : Opens (EuclideanSpace ℝ (Fin d)))
    (x : EuclideanSpace ℝ (Fin d)) :
    Metric.ball x (boundaryDist Omega x) ⊆ (Omega : Set (EuclideanSpace ℝ (Fin d))) := by
  intro y hy
  by_contra hy_not
  have hle : boundaryDist Omega x ≤ dist x y := Metric.infDist_le_dist_of_mem hy_not
  rw [Metric.mem_ball, dist_comm] at hy
  exact not_lt_of_ge hle hy

/-- Whenever `Ωᶜ` is nonempty and `x ∈ Ω`, `B(x, δ_Ω(x))` is a nonempty open ball contained in
`Ω`. -/
theorem ball_boundaryDist_subset_of_compl_nonempty {Omega : Opens (EuclideanSpace ℝ (Fin d))}
    (hcompl : (Omega : Set (EuclideanSpace ℝ (Fin d)))ᶜ.Nonempty)
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ Omega) :
    (Metric.ball x (boundaryDist Omega x)).Nonempty ∧
      Metric.ball x (boundaryDist Omega x) ⊆ (Omega : Set (EuclideanSpace ℝ (Fin d))) :=
  ⟨Metric.nonempty_ball.2 (boundaryDist_pos_of_mem hcompl hx),
    ball_boundaryDist_subset Omega x⟩

/-- Domain monotonicity of `boundaryDist`: if `Ω₁ ≤ Ω₂` and `Ω₂ᶜ` is nonempty, then
`δ_{Ω₁}(x) ≤ δ_{Ω₂}(x)` for all `x ∈ ℝ^d`. -/
theorem boundaryDist_mono {Omega₁ Omega₂ : Opens (EuclideanSpace ℝ (Fin d))}
    (hsub : Omega₁ ≤ Omega₂)
    (hcompl₂ : (Omega₂ : Set (EuclideanSpace ℝ (Fin d)))ᶜ.Nonempty)
    (x : EuclideanSpace ℝ (Fin d)) :
    boundaryDist Omega₁ x ≤ boundaryDist Omega₂ x :=
  Metric.infDist_le_infDist_of_subset (compl_subset_compl.2 (SetLike.coe_subset_coe.2 hsub))
    hcompl₂

@[simp]
theorem inradius_bot : inradius (⊥ : Opens (EuclideanSpace ℝ (Fin d))) = 0 := by
  simp [inradius_def]

/-- `inradius Ω` is nonnegative for every open set `Ω ⊆ ℝ^d`. -/
theorem inradius_nonneg (Omega : Opens (EuclideanSpace ℝ (Fin d))) :
    0 ≤ inradius Omega := by
  rw [inradius_def]
  exact Real.sSup_nonneg fun _ ⟨x, _, hx⟩ ↦ hx ▸ boundaryDist_nonneg Omega x

/-- On any bounded open set `Ω ⊆ ℝ^d`, `boundaryDist Ω '' Ω` is bounded above. -/
theorem bddAbove_image_boundaryDist {Omega : Opens (EuclideanSpace ℝ (Fin d))}
    (hOmega : Bornology.IsBounded (Omega : Set (EuclideanSpace ℝ (Fin d)))) :
    BddAbove (boundaryDist Omega '' (Omega : Set (EuclideanSpace ℝ (Fin d)))) := by
  rcases (Omega : Set (EuclideanSpace ℝ (Fin d)))ᶜ.eq_empty_or_nonempty with hempty | ⟨z, hz⟩
  · refine ⟨0, ?_⟩
    rintro _ ⟨x, _, rfl⟩
    simp [hempty]
  · obtain ⟨R, hR⟩ := hOmega.subset_ball z
    refine ⟨R, ?_⟩
    rintro _ ⟨x, hx, rfl⟩
    exact (Metric.infDist_le_dist_of_mem hz).trans (le_of_lt (hR hx))

/-- For every `x ∈ Ω` in a bounded open set `Ω ⊆ ℝ^d`, `δ_Ω(x) ≤ ρ(Ω)`. -/
theorem boundaryDist_le_inradius {Omega : Opens (EuclideanSpace ℝ (Fin d))}
    (hOmega : Bornology.IsBounded (Omega : Set (EuclideanSpace ℝ (Fin d))))
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ Omega) :
    boundaryDist Omega x ≤ inradius Omega :=
  le_csSup (bddAbove_image_boundaryDist hOmega) ⟨x, hx, rfl⟩

/-- `I_2(Ω) ≥ 0` for every open set `Ω ⊆ ℝ^d`. -/
theorem boundaryDistMoment_nonneg (Omega : Opens (EuclideanSpace ℝ (Fin d))) :
    0 ≤ boundaryDistMoment Omega :=
  integral_nonneg fun _ ↦ sq_nonneg _

@[simp]
theorem boundaryDistMoment_bot :
    boundaryDistMoment (⊥ : Opens (EuclideanSpace ℝ (Fin d))) = 0 := by
  simp [boundaryDistMoment_def]

/-- On any bounded open set `Ω ⊆ ℝ^d`, `x ↦ δ_Ω(x)²` is integrable on `Ω`. -/
theorem integrableOn_boundaryDist_sq {Omega : Opens (EuclideanSpace ℝ (Fin d))}
    (hOmega : Bornology.IsBounded (Omega : Set (EuclideanSpace ℝ (Fin d)))) :
    IntegrableOn (fun x ↦ boundaryDist Omega x ^ 2)
      (Omega : Set (EuclideanSpace ℝ (Fin d))) volume :=
  (((continuous_boundaryDist Omega).pow 2).continuousOn.integrableOn_compact
    hOmega.isCompact_closure).mono_set subset_closure

end BoundaryDistBasic

/-! ### Frontier Bridge and Geometric Properties of `I_2(Ω)` -/

section BoundaryDistGeometry

variable {d : ℕ}

private theorem compl_nonempty_of_isBounded [NeZero d]
    {s : Set (EuclideanSpace ℝ (Fin d))} (hs : Bornology.IsBounded s) : sᶜ.Nonempty := by
  obtain ⟨R, hR⟩ := hs.subset_ball (0 : EuclideanSpace ℝ (Fin d))
  have hnt : Nontrivial (EuclideanSpace ℝ (Fin d)) :=
    Module.nontrivial_of_finrank_pos (R := ℝ) (by
      rw [finrank_euclideanSpace_fin]; exact Nat.pos_of_ne_zero (NeZero.ne d))
  obtain ⟨v, hv⟩ := exists_ne (0 : EuclideanSpace ℝ (Fin d))
  set y : EuclideanSpace ℝ (Fin d) := ((max R 0 + 1) / ‖v‖) • v
  refine ⟨y, fun hy ↦ ?_⟩
  have hlt : ‖y‖ < R := by simpa [Metric.mem_ball, dist_zero_right] using hR hy
  have hnorm : ‖y‖ = max R 0 + 1 := by
    rw [norm_smul, Real.norm_of_nonneg (div_nonneg (by positivity) (norm_nonneg v)),
      div_mul_cancel₀ _ (norm_ne_zero_iff.2 hv)]
  linarith [le_max_left R 0]

/-- On a proper open set `Ω ⊆ ℝ^d` (`Ωᶜ` nonempty), `boundaryDist Ω x = infDist x (frontier Ω)`
for every `x ∈ Ω`. -/
theorem boundaryDist_eq_infDist_frontier_of_mem_of_compl_nonempty
    {Omega : Opens (EuclideanSpace ℝ (Fin d))}
    (hcompl : (Omega : Set (EuclideanSpace ℝ (Fin d)))ᶜ.Nonempty)
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ Omega) :
    boundaryDist Omega x =
      Metric.infDist x (frontier (Omega : Set (EuclideanSpace ℝ (Fin d)))) := by
  have h := Metric.inwardSignedDist_eq_infDist_frontier_of_mem_closure
    (s := (Omega : Set (EuclideanSpace ℝ (Fin d)))) ⟨x, hx⟩ hcompl (subset_closure hx)
  rw [Metric.inwardSignedDist_apply, Metric.infDist_zero_of_mem hx, sub_zero] at h
  exact h

/-- On a bounded open set `Ω ⊆ ℝ^d` (`d ≥ 1`), `boundaryDist Ω x = infDist x (frontier Ω)` for
every `x ∈ Ω`. -/
theorem boundaryDist_eq_infDist_frontier_of_mem [NeZero d]
    {Omega : Opens (EuclideanSpace ℝ (Fin d))}
    (hOmega : Bornology.IsBounded (Omega : Set (EuclideanSpace ℝ (Fin d))))
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ Omega) :
    boundaryDist Omega x =
      Metric.infDist x (frontier (Omega : Set (EuclideanSpace ℝ (Fin d)))) :=
  boundaryDist_eq_infDist_frontier_of_mem_of_compl_nonempty
    (compl_nonempty_of_isBounded hOmega) hx

/-- On a bounded open set `Ω ⊆ ℝ^d` (`d ≥ 1`), `inradius Ω` coincides with
`sSup ((fun x ↦ infDist x (frontier Ω)) '' Ω)`. -/
theorem inradius_eq_sSup_infDist_frontier [NeZero d]
    {Omega : Opens (EuclideanSpace ℝ (Fin d))}
    (hOmega : Bornology.IsBounded (Omega : Set (EuclideanSpace ℝ (Fin d)))) :
    inradius Omega =
      sSup ((fun x ↦ Metric.infDist x (frontier (Omega : Set (EuclideanSpace ℝ (Fin d))))) ''
        (Omega : Set (EuclideanSpace ℝ (Fin d)))) := by
  rw [inradius_def]
  congr 1
  ext r
  simp only [mem_image]
  exact exists_congr fun x ↦ and_congr_right fun hx ↦
    by rw [boundaryDist_eq_infDist_frontier_of_mem hOmega hx]

/-- **Frontier-distance moment bridge**: on a bounded open set `Ω ⊆ ℝ^d` (`d ≥ 1`),
`I_2(Ω) = ∫_Ω dist(x, ∂Ω)² dx`. -/
theorem boundaryDistMoment_eq_integral_infDist_frontier_sq [NeZero d]
    {Omega : Opens (EuclideanSpace ℝ (Fin d))}
    (hOmega : Bornology.IsBounded (Omega : Set (EuclideanSpace ℝ (Fin d)))) :
    boundaryDistMoment Omega =
      ∫ x in (Omega : Set (EuclideanSpace ℝ (Fin d))),
        Metric.infDist x (frontier (Omega : Set (EuclideanSpace ℝ (Fin d)))) ^ 2 := by
  rw [boundaryDistMoment_def]
  exact setIntegral_congr_fun Omega.isOpen.measurableSet fun x hx ↦ by
    rw [boundaryDist_eq_infDist_frontier_of_mem hOmega hx]

/-- **Strict positivity of `I_2(Ω)`**: on a nonempty bounded open set `Ω ⊆ ℝ^d` (`d ≥ 1`),
`0 < I_2(Ω)`. -/
theorem boundaryDistMoment_pos [NeZero d]
    {Omega : Opens (EuclideanSpace ℝ (Fin d))}
    (hOmega : Bornology.IsBounded (Omega : Set (EuclideanSpace ℝ (Fin d))))
    (hne : (Omega : Set (EuclideanSpace ℝ (Fin d))).Nonempty) :
    0 < boundaryDistMoment Omega := by
  obtain ⟨x₀, hx₀⟩ := hne
  have hcompl := compl_nonempty_of_isBounded hOmega
  set r : ℝ := boundaryDist Omega x₀
  have hr : 0 < r := boundaryDist_pos_of_mem hcompl hx₀
  have hball_sub : Metric.ball x₀ (r / 2) ⊆ (Omega : Set (EuclideanSpace ℝ (Fin d))) :=
    (Metric.ball_subset_ball (by linarith)).trans (ball_boundaryDist_subset Omega x₀)
  have hlower : ∀ x ∈ Metric.ball x₀ (r / 2), (r / 2) ^ 2 ≤ boundaryDist Omega x ^ 2 := by
    intro x hx
    have hlip := (lipschitzWith_one_boundaryDist Omega).dist_le_mul x₀ x
    rw [NNReal.coe_one, one_mul, Real.dist_eq, dist_comm] at hlip
    have hdx : r / 2 ≤ boundaryDist Omega x := by
      have h1 : boundaryDist Omega x₀ - boundaryDist Omega x ≤ dist x x₀ :=
        (le_abs_self _).trans hlip
      have h2 : dist x x₀ < r / 2 := Metric.mem_ball.1 hx
      linarith
    exact sq_le_sq' (by linarith [boundaryDist_nonneg Omega x]) hdx
  have hmono : ∫ x in Metric.ball x₀ (r / 2), boundaryDist Omega x ^ 2 ≤
      boundaryDistMoment Omega := by
    rw [boundaryDistMoment_def]
    exact setIntegral_mono_set (integrableOn_boundaryDist_sq hOmega)
      (Eventually.of_forall fun _ ↦ sq_nonneg _) hball_sub.eventuallySubset
  have hconst_le : ∫ _ in Metric.ball x₀ (r / 2), (r / 2) ^ 2 ≤
      ∫ x in Metric.ball x₀ (r / 2), boundaryDist Omega x ^ 2 :=
    setIntegral_mono_on (integrableOn_const (hs := measure_ball_lt_top.ne))
      ((integrableOn_boundaryDist_sq hOmega).mono_set hball_sub)
      measurableSet_ball hlower
  rw [setIntegral_const, smul_eq_mul] at hconst_le
  have hvol : 0 < volume.real (Metric.ball x₀ (r / 2)) :=
    ENNReal.toReal_pos (measure_ball_pos volume x₀ (by positivity)).ne' measure_ball_lt_top.ne
  have hpos : 0 < volume.real (Metric.ball x₀ (r / 2)) * (r / 2) ^ 2 := by positivity
  linarith

/-- **Domain monotonicity of `I_2(Ω)`**: if `Ω₁ ≤ Ω₂` and `Ω₂ ⊆ ℝ^d` (`d ≥ 1`) is bounded, then
`I_2(Ω₁) ≤ I_2(Ω₂)`. -/
theorem boundaryDistMoment_mono [NeZero d]
    {Omega₁ Omega₂ : Opens (EuclideanSpace ℝ (Fin d))} (hsub : Omega₁ ≤ Omega₂)
    (hOmega₂ : Bornology.IsBounded (Omega₂ : Set (EuclideanSpace ℝ (Fin d)))) :
    boundaryDistMoment Omega₁ ≤ boundaryDistMoment Omega₂ := by
  have hcompl₂ := compl_nonempty_of_isBounded hOmega₂
  have hOmega₁ : Bornology.IsBounded (Omega₁ : Set (EuclideanSpace ℝ (Fin d))) :=
    hOmega₂.subset (SetLike.coe_subset_coe.2 hsub)
  rw [boundaryDistMoment_def, boundaryDistMoment_def]
  calc ∫ x in (Omega₁ : Set (EuclideanSpace ℝ (Fin d))), boundaryDist Omega₁ x ^ 2
      ≤ ∫ x in (Omega₁ : Set (EuclideanSpace ℝ (Fin d))), boundaryDist Omega₂ x ^ 2 := by
        refine setIntegral_mono_on (integrableOn_boundaryDist_sq hOmega₁)
          ((integrableOn_boundaryDist_sq hOmega₂).mono_set (SetLike.coe_subset_coe.2 hsub))
          Omega₁.isOpen.measurableSet fun x _ ↦ ?_
        exact sq_le_sq' (by linarith [boundaryDist_nonneg Omega₁ x, boundaryDist_nonneg Omega₂ x])
          (boundaryDist_mono hsub hcompl₂ x)
    _ ≤ ∫ x in (Omega₂ : Set (EuclideanSpace ℝ (Fin d))), boundaryDist Omega₂ x ^ 2 :=
        setIntegral_mono_set (integrableOn_boundaryDist_sq hOmega₂)
          (Eventually.of_forall fun _ ↦ sq_nonneg _)
          (Eventually.of_forall (SetLike.coe_subset_coe.2 hsub))

/-- Translation equivariance of `boundaryDist`. -/
theorem boundaryDist_translate (Omega : Opens (EuclideanSpace ℝ (Fin d)))
    (h x : EuclideanSpace ℝ (Fin d)) :
    boundaryDist (Opens.comap ⟨fun y ↦ y - h, continuous_id.sub continuous_const⟩ Omega) x =
      boundaryDist Omega (x - h) := by
  let g : EuclideanSpace ℝ (Fin d) ≃ᵢ EuclideanSpace ℝ (Fin d) := IsometryEquiv.addRight (-h)
  have hpre : ((Opens.comap ⟨fun y ↦ y - h, continuous_id.sub continuous_const⟩ Omega :
      Opens (EuclideanSpace ℝ (Fin d))) : Set (EuclideanSpace ℝ (Fin d)))ᶜ =
      g ⁻¹' (Omega : Set (EuclideanSpace ℝ (Fin d)))ᶜ := by
    ext y; simp [g, sub_eq_add_neg]
  rw [boundaryDist_def, boundaryDist_def, hpre,
    show x - h = g x by simp [g, sub_eq_add_neg]]
  exact (Metric.infDist_image g.isometry).symm.trans
    (by rw [g.surjective.image_preimage])

/-- **Translation invariance of `I_2(Ω)`**: translating `Ω ⊆ ℝ^d` by `h ∈ ℝ^d` leaves `I_2(Ω)`
invariant. -/
theorem boundaryDistMoment_translate (Omega : Opens (EuclideanSpace ℝ (Fin d)))
    (h : EuclideanSpace ℝ (Fin d)) :
    boundaryDistMoment
      (Opens.comap ⟨fun y ↦ y - h, continuous_id.sub continuous_const⟩ Omega) =
      boundaryDistMoment Omega := by
  let U := Opens.comap ⟨fun y ↦ y - h, continuous_id.sub continuous_const⟩ Omega
  let g : EuclideanSpace ℝ (Fin d) ≃ᵃⁱ[ℝ] EuclideanSpace ℝ (Fin d) :=
    AffineIsometryEquiv.vaddConst ℝ (-h)
  have hg_apply : ∀ y : EuclideanSpace ℝ (Fin d), g y = y - h := fun y ↦ by
    simp [g, vadd_eq_add, sub_eq_add_neg]
  have hpre : (U : Set (EuclideanSpace ℝ (Fin d))) =
      g ⁻¹' (Omega : Set (EuclideanSpace ℝ (Fin d))) := by
    ext y; simp [U, hg_apply]
  have hmp : MeasurePreserving g (volume : Measure (EuclideanSpace ℝ (Fin d))) volume :=
    g.measurePreserving
  rw [boundaryDistMoment_def, boundaryDistMoment_def]
  have hcongr : ∫ y in (U : Set (EuclideanSpace ℝ (Fin d))), boundaryDist U y ^ 2 =
      ∫ y in g ⁻¹' (Omega : Set (EuclideanSpace ℝ (Fin d))),
        (fun z ↦ boundaryDist Omega z ^ 2) (g y) := by
    rw [← hpre]
    refine setIntegral_congr_fun U.isOpen.measurableSet fun y _ ↦ ?_
    dsimp only
    rw [hg_apply y, boundaryDist_translate]
  rw [hcongr, hmp.setIntegral_preimage_emb g.toHomeomorph.measurableEmbedding
    (fun z ↦ boundaryDist Omega z ^ 2) Omega]

/-- Scaling equivariance of `boundaryDist`: for `r > 0`, `δ_{r Ω}(y) = r * δ_Ω(r⁻¹ • y)`. -/
theorem boundaryDist_dilate (Omega : Opens (EuclideanSpace ℝ (Fin d)))
    {r : ℝ} (hr : 0 < r) (y : EuclideanSpace ℝ (Fin d)) :
    boundaryDist (Opens.comap ⟨fun z ↦ r⁻¹ • z, continuous_const_smul r⁻¹⟩ Omega) y =
      r * boundaryDist Omega (r⁻¹ • y) := by
  let U := Opens.comap ⟨fun z ↦ r⁻¹ • z, continuous_const_smul r⁻¹⟩ Omega
  rcases (Omega : Set (EuclideanSpace ℝ (Fin d)))ᶜ.eq_empty_or_nonempty with hce | hne
  · have hUc : (U : Set (EuclideanSpace ℝ (Fin d)))ᶜ = ∅ := by
      ext z
      simp only [U, mem_compl_iff, mem_empty_iff_false, iff_false, not_not]
      by_contra hnot
      have : r⁻¹ • z ∈ (Omega : Set (EuclideanSpace ℝ (Fin d)))ᶜ := hnot
      rw [hce] at this
      exact this
    rw [boundaryDist_def, boundaryDist_def, hUc, hce, Metric.infDist_empty, Metric.infDist_empty,
      mul_zero]
  · have hUne : (U : Set (EuclideanSpace ℝ (Fin d)))ᶜ.Nonempty := by
      obtain ⟨w, hw⟩ := hne
      refine ⟨r • w, ?_⟩
      change ¬ (r⁻¹ • (r • w) ∈ (Omega : Set (EuclideanSpace ℝ (Fin d))))
      rwa [smul_smul, inv_mul_cancel₀ hr.ne', one_smul]
    refine le_antisymm ?_ ?_
    · rw [← div_le_iff₀' hr]
      refine (Metric.le_infDist hne).2 fun w hw ↦ ?_
      have hmem : r • w ∈ (U : Set (EuclideanSpace ℝ (Fin d)))ᶜ := by
        change ¬ (r⁻¹ • (r • w) ∈ (Omega : Set (EuclideanSpace ℝ (Fin d))))
        rwa [smul_smul, inv_mul_cancel₀ hr.ne', one_smul]
      have hdist : dist y (r • w) = r * dist (r⁻¹ • y) w := by
        rw [dist_eq_norm, dist_eq_norm,
          show y - r • w = r • (r⁻¹ • y - w) by
            rw [smul_sub, smul_smul, mul_inv_cancel₀ hr.ne', one_smul],
          norm_smul, Real.norm_of_nonneg hr.le]
      rw [div_le_iff₀' hr, ← hdist]
      exact Metric.infDist_le_dist_of_mem hmem
    · refine (Metric.le_infDist hUne).2 fun z hz ↦ ?_
      have hmem : r⁻¹ • z ∈ (Omega : Set (EuclideanSpace ℝ (Fin d)))ᶜ := hz
      have hdist : dist y z = r * dist (r⁻¹ • y) (r⁻¹ • z) := by
        rw [dist_eq_norm, dist_eq_norm, ← smul_sub, norm_smul,
          Real.norm_of_nonneg (inv_nonneg.2 hr.le),
          ← mul_assoc, mul_inv_cancel₀ hr.ne', one_mul]
      rw [hdist]
      exact mul_le_mul_of_nonneg_left (Metric.infDist_le_dist_of_mem hmem) hr.le

/-- **Scaling law of `I_2(Ω)`**: for `r > 0`, dilating `Ω ⊆ ℝ^d` to `r Ω = {y | r⁻¹ • y ∈ Ω}`
scales `I_2(Ω)` by `r ^ (d + 2)`. -/
theorem boundaryDistMoment_dilate (Omega : Opens (EuclideanSpace ℝ (Fin d)))
    {r : ℝ} (hr : 0 < r) :
    boundaryDistMoment
      (Opens.comap ⟨fun y ↦ r⁻¹ • y, continuous_const_smul r⁻¹⟩ Omega) =
      r ^ (d + 2) * boundaryDistMoment Omega := by
  let U := Opens.comap ⟨fun y ↦ r⁻¹ • y, continuous_const_smul r⁻¹⟩ Omega
  have hUV : (U : Set (EuclideanSpace ℝ (Fin d))) =
      (fun y : EuclideanSpace ℝ (Fin d) ↦ r⁻¹ • y) ⁻¹'
        (Omega : Set (EuclideanSpace ℝ (Fin d))) := rfl
  have hemb : MeasurableEmbedding (fun y : EuclideanSpace ℝ (Fin d) ↦ r⁻¹ • y) :=
    measurableEmbedding_const_smul₀ (inv_ne_zero hr.ne')
  have hmap_vol : Measure.map (fun y : EuclideanSpace ℝ (Fin d) ↦ r⁻¹ • y)
      (volume : Measure (EuclideanSpace ℝ (Fin d))) = ENNReal.ofReal (r ^ d) • volume := by
    rw [Measure.map_addHaar_smul volume (inv_ne_zero hr.ne'), finrank_euclideanSpace_fin,
      inv_pow, inv_inv, abs_of_pos (pow_pos hr d)]
  rw [boundaryDistMoment_def, boundaryDistMoment_def]
  have hcongr : ∫ y in (U : Set (EuclideanSpace ℝ (Fin d))), boundaryDist U y ^ 2 =
      ∫ y in (fun y : EuclideanSpace ℝ (Fin d) ↦ r⁻¹ • y) ⁻¹'
        (Omega : Set (EuclideanSpace ℝ (Fin d))),
        (fun z ↦ r ^ 2 * boundaryDist Omega z ^ 2) (r⁻¹ • y) := by
    rw [← hUV]
    refine setIntegral_congr_fun U.isOpen.measurableSet fun y _ ↦ ?_
    dsimp only
    rw [boundaryDist_dilate Omega hr y, mul_pow]
  rw [hcongr, ← hemb.setIntegral_map (fun z ↦ r ^ 2 * boundaryDist Omega z ^ 2)
      (Omega : Set (EuclideanSpace ℝ (Fin d))),
    hmap_vol, Measure.restrict_smul, integral_smul_measure,
    ENNReal.toReal_ofReal (pow_nonneg hr.le d), smul_eq_mul, integral_const_mul,
    ← mul_assoc, ← pow_add]

end BoundaryDistGeometry

/-! ### Lipschitz Boundary-Distance Profile Test Functions -/

section BoundaryDistProfile

variable {d : ℕ} [NeZero d] {Omega : Opens (EuclideanSpace ℝ (Fin d))}

/-- For any bounded open set `Ω ⊆ ℝ^d` (`d ≥ 1`) and globally `K`-Lipschitz `φ : ℝ → ℝ` with
`φ 0 = 0`, `φ ∘ δ_Ω` is a.e. differentiable on `Ω` with `‖D(φ ∘ δ_Ω)(x)‖ = |φ'(δ_Ω(x))|`. -/
private theorem ae_norm_fderiv_comp_boundaryDist
    (hOmega : Bornology.IsBounded (Omega : Set (EuclideanSpace ℝ (Fin d))))
    {K : ℝ≥0} {φ : ℝ → ℝ} (hφ_lip : LipschitzWith K φ) :
    ∀ᵐ x ∂volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin d))),
      ‖fderiv ℝ (fun y ↦ φ (boundaryDist Omega y)) x‖ = |deriv φ (boundaryDist Omega x)| := by
  have hcompl := compl_nonempty_of_isBounded hOmega
  set δ : EuclideanSpace ℝ (Fin d) → ℝ := boundaryDist Omega
  have hδ_eq : δ = fun y ↦ Metric.infDist y (Omega : Set (EuclideanSpace ℝ (Fin d)))ᶜ :=
    funext fun y ↦ boundaryDist_def Omega y
  set N : Set ℝ := toMeasurable volume {t : ℝ | ¬ DifferentiableAt ℝ φ t}
  have hN_meas : MeasurableSet N := measurableSet_toMeasurable volume _
  have hN_zero : volume N = 0 := by
    rw [measure_toMeasurable]
    exact ae_iff.1 (hφ_lip.ae_differentiableAt (μ := volume))
  have hpre_zero : volume (δ ⁻¹' N ∩ {x | fderiv ℝ δ x ≠ 0}) = 0 := by
    rw [MeasureTheory.volume_preimage_inter_setOf_fderiv_ne_zero hN_meas,
      Measure.restrict_eq_zero.2 hN_zero, lintegral_zero_measure]
  have hnot_mem_pre : ∀ᵐ x ∂volume, x ∉ δ ⁻¹' N ∩ {x | fderiv ℝ δ x ≠ 0} :=
    measure_eq_zero_iff_ae_notMem.1 hpre_zero
  have hrad := (lipschitzWith_one_boundaryDist Omega).ae_differentiableAt (μ := volume)
  have heik := TauCeti.norm_fderiv_infDist_ae_eq_indicator (μ := volume) hcompl
  have hcl : (closure (Omega : Set (EuclideanSpace ℝ (Fin d)))ᶜ)ᶜ =
      (Omega : Set (EuclideanSpace ℝ (Fin d))) := by
    rw [Omega.isOpen.isClosed_compl.closure_eq, compl_compl]
  rw [ae_restrict_iff' Omega.isOpen.measurableSet]
  filter_upwards [hrad, heik, hnot_mem_pre] with x hdiff_δ hnorm_δ hreg hxΩ
  have hnorm1 : ‖fderiv ℝ δ x‖ = 1 := by
    rw [hδ_eq]
    simpa only [hcl, indicator_of_mem hxΩ, Pi.one_apply] using hnorm_δ
  have hne0 : fderiv ℝ δ x ≠ 0 := fun h0 ↦ by simp [h0] at hnorm1
  have hdiff_φ : DifferentiableAt ℝ φ (δ x) := by
    by_contra hnd
    have hmemN : δ x ∈ N := subset_toMeasurable volume _ hnd
    exact hreg ⟨hmemN, hne0⟩
  have hcomp : HasFDerivAt (fun y ↦ φ (δ y)) (deriv φ (δ x) • fderiv ℝ δ x) x :=
    (hdiff_φ.hasDerivAt.comp_hasFDerivAt x hdiff_δ.hasFDerivAt)
  rw [hcomp.fderiv, norm_smul, Real.norm_eq_abs, hnorm1, mul_one]

/-- Existence of a `W^{1,2}_0(Ω)` representative of `φ ∘ δ_Ω` with a.e. weak gradient norm
`|φ'(δ_Ω)|` for any bounded open set `Ω ⊆ ℝ^d` (`d ≥ 1`) and globally `K`-Lipschitz `φ : ℝ → ℝ`
vanishing at `0`. -/
private theorem exists_boundaryDistProfileW1p0
    (hOmega : Bornology.IsBounded (Omega : Set (EuclideanSpace ℝ (Fin d))))
    {K : ℝ≥0} {φ : ℝ → ℝ} (hφ_lip : LipschitzWith K φ) (hφ0 : φ 0 = 0) :
    ∃ u : W1p0 volume Omega 2,
      W1p.value (u : W1p volume Omega 2)
        =ᵐ[volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin d)))]
        (fun x ↦ φ (boundaryDist Omega x)) ∧
      ∀ᵐ x ∂volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin d))),
        ‖W1p.gradient (u : W1p volume Omega 2) x‖ = |deriv φ (boundaryDist Omega x)| := by
  let ψ : EuclideanSpace ℝ (Fin d) → ℝ := φ ∘ boundaryDist Omega
  have hψ_lip : LipschitzWith K ψ := by
    have h1 := hφ_lip.comp (lipschitzWith_one_boundaryDist Omega)
    rwa [mul_one] at h1
  have hψ_loc : LocallyLipschitzOn (Omega : Set (EuclideanSpace ℝ (Fin d))) ψ :=
    hψ_lip.locallyLipschitz.locallyLipschitzOn (s := (Omega : Set (EuclideanSpace ℝ (Fin d))))
  have hweak : HasWeakFDerivOn volume Omega ψ (fderiv ℝ ψ) :=
    hψ_loc.hasWeakFDerivOn_fderiv
  have hfin : IsFiniteMeasure (volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin d)))) :=
    isFiniteMeasure_restrict.2 hOmega.measure_lt_top.ne
  have hψ_memLp : MemLp ψ 2 (volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin d)))) := by
    have hcont : ContinuousOn ψ (closure (Omega : Set (EuclideanSpace ℝ (Fin d)))) :=
      hψ_lip.continuous.continuousOn
    obtain ⟨C, hC⟩ := hOmega.isCompact_closure.exists_bound_of_continuousOn hcont
    exact MemLp.of_bound hψ_lip.continuous.aestronglyMeasurable C
      ((ae_restrict_mem Omega.isOpen.measurableSet).mono fun x hx ↦ hC x (subset_closure hx))
  have hfderiv_memLp :
      MemLp (fderiv ℝ ψ) 2 (volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin d)))) :=
    MemLp.of_bound (measurable_fderiv ℝ ψ).aestronglyMeasurable (K : ℝ)
      (Eventually.of_forall fun x ↦ norm_fderiv_le_of_lipschitz ℝ hψ_lip)
  obtain ⟨v, hv_val, hv_grad⟩ :=
    W1p.exists_value_gradient_ae_eq_of_hasWeakFDerivOn hψ_memLp hfderiv_memLp hweak
  have hv_mem : v ∈ w1p0Submodule volume Omega 2 :=
    W1p.mem_w1p0Submodule_of_continuousOn_closure (by norm_num) hOmega
      hψ_lip.continuous.continuousOn
      (fun x hx ↦ by
        dsimp only [ψ, Function.comp_apply]
        rw [boundaryDist_eq_zero_of_mem_frontier hx, hφ0]) hv_val
  refine ⟨⟨v, hv_mem⟩, hv_val, ?_⟩
  filter_upwards [hv_grad, ae_norm_fderiv_comp_boundaryDist hOmega hφ_lip] with x hgx hnx
  rw [hgx, LinearIsometryEquiv.norm_map]
  exact hnx

/-- The canonical `W^{1,2}_0(Ω)` test function `ψ(x) = φ(δ_Ω(x))` associated to a globally
`K`-Lipschitz profile `φ : ℝ → ℝ` with `φ 0 = 0` on a bounded open set `Ω ⊆ ℝ^d` (`d ≥ 1`). -/
def boundaryDistProfileW1p0
    (hOmega : Bornology.IsBounded (Omega : Set (EuclideanSpace ℝ (Fin d))))
    {K : ℝ≥0} {φ : ℝ → ℝ} (hφ_lip : LipschitzWith K φ) (hφ0 : φ 0 = 0) :
    W1p0 volume Omega 2 :=
  (exists_boundaryDistProfileW1p0 hOmega hφ_lip hφ0).choose

/-- Almost-everywhere value representative of `boundaryDistProfileW1p0`:
`ψ(x) = φ(δ_Ω(x))` for a.e. `x ∈ Ω`. -/
theorem value_boundaryDistProfileW1p0_ae
    (hOmega : Bornology.IsBounded (Omega : Set (EuclideanSpace ℝ (Fin d))))
    {K : ℝ≥0} {φ : ℝ → ℝ} (hφ_lip : LipschitzWith K φ) (hφ0 : φ 0 = 0) :
    W1p.value (boundaryDistProfileW1p0 hOmega hφ_lip hφ0 : W1p volume Omega 2)
      =ᵐ[volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin d)))]
      fun x ↦ φ (boundaryDist Omega x) :=
  (exists_boundaryDistProfileW1p0 hOmega hφ_lip hφ0).choose_spec.1

/-- Almost-everywhere weak gradient norm identity for `boundaryDistProfileW1p0`:
`‖∇(φ ∘ δ_Ω)(x)‖ = |φ'(δ_Ω(x))|` for a.e. `x ∈ Ω`. -/
theorem norm_gradient_boundaryDistProfileW1p0_ae
    (hOmega : Bornology.IsBounded (Omega : Set (EuclideanSpace ℝ (Fin d))))
    {K : ℝ≥0} {φ : ℝ → ℝ} (hφ_lip : LipschitzWith K φ) (hφ0 : φ 0 = 0) :
    ∀ᵐ x ∂volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin d))),
      ‖W1p.gradient (boundaryDistProfileW1p0 hOmega hφ_lip hφ0 : W1p volume Omega 2) x‖ =
        |deriv φ (boundaryDist Omega x)| :=
  (exists_boundaryDistProfileW1p0 hOmega hφ_lip hφ0).choose_spec.2

/-- Almost-everywhere weak gradient norm bound `‖∇(φ ∘ δ_Ω)(x)‖ ≤ |φ'(δ_Ω(x))|` on `Ω`. -/
theorem norm_gradient_boundaryDistProfileW1p0_le_ae
    (hOmega : Bornology.IsBounded (Omega : Set (EuclideanSpace ℝ (Fin d))))
    {K : ℝ≥0} {φ : ℝ → ℝ} (hφ_lip : LipschitzWith K φ) (hφ0 : φ 0 = 0) :
    ∀ᵐ x ∂volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin d))),
      ‖W1p.gradient (boundaryDistProfileW1p0 hOmega hφ_lip hφ0 : W1p volume Omega 2) x‖ ≤
        |deriv φ (boundaryDist Omega x)| :=
  (norm_gradient_boundaryDistProfileW1p0_ae hOmega hφ_lip hφ0).mono fun _ h ↦ h.le

omit [NeZero d] in
private theorem integrableOn_deriv_comp_boundaryDist_sq
    (hOmega : Bornology.IsBounded (Omega : Set (EuclideanSpace ℝ (Fin d))))
    {K : ℝ≥0} {φ : ℝ → ℝ} (hφ_lip : LipschitzWith K φ) :
    IntegrableOn (fun x ↦ deriv φ (boundaryDist Omega x) ^ 2)
      (Omega : Set (EuclideanSpace ℝ (Fin d))) volume := by
  have hfin : IsFiniteMeasure (volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin d)))) :=
    isFiniteMeasure_restrict.2 hOmega.measure_lt_top.ne
  have hmeas : Measurable (fun x ↦ deriv φ (boundaryDist Omega x) ^ 2) :=
    ((measurable_deriv φ).comp (continuous_boundaryDist Omega).measurable).pow_const 2
  refine Integrable.of_bound hmeas.aestronglyMeasurable ((K : ℝ) ^ 2)
    (Eventually.of_forall fun x ↦ ?_)
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  have hbd : |deriv φ (boundaryDist Omega x)| ≤ K := by
    simpa only [Real.norm_eq_abs] using
      norm_deriv_le_of_lipschitz (x₀ := boundaryDist Omega x) hφ_lip
  rw [← sq_abs]
  exact sq_le_sq' (by linarith [abs_nonneg (deriv φ (boundaryDist Omega x))]) hbd

omit [NeZero d] in
/-- Integrability of `x ↦ 2 * φ(δ_Ω(x)) - φ'(δ_Ω(x))²` on a bounded open set `Ω ⊆ ℝ^d`
for any globally `K`-Lipschitz `φ : ℝ → ℝ`. -/
theorem integrableOn_two_mul_profile_sub_deriv_sq
    (hOmega : Bornology.IsBounded (Omega : Set (EuclideanSpace ℝ (Fin d))))
    {K : ℝ≥0} {φ : ℝ → ℝ} (hφ_lip : LipschitzWith K φ) :
    IntegrableOn (fun x ↦ 2 * φ (boundaryDist Omega x) - deriv φ (boundaryDist Omega x) ^ 2)
      (Omega : Set (EuclideanSpace ℝ (Fin d))) volume := by
  have h1 : IntegrableOn (fun x ↦ 2 * φ (boundaryDist Omega x))
      (Omega : Set (EuclideanSpace ℝ (Fin d))) volume :=
    ((continuous_const.mul (hφ_lip.continuous.comp (continuous_boundaryDist Omega))).continuousOn
      |>.integrableOn_compact hOmega.isCompact_closure).mono_set subset_closure
  exact h1.sub (integrableOn_deriv_comp_boundaryDist_sq hOmega hφ_lip)

/-- **Lipschitz boundary-distance profile variational lower bound**: on a bounded open set
`Ω ⊆ ℝ^d` (`d ≥ 1`), for every globally `K`-Lipschitz `φ : ℝ → ℝ` with `φ 0 = 0`,
`4 ∫_Ω (2 φ(δ_Ω(x)) - φ'(δ_Ω(x))²) dx ≤ T(Ω)`. -/
theorem four_mul_integral_profile_le_torsionalRigidity
    (hOmega : Bornology.IsBounded (Omega : Set (EuclideanSpace ℝ (Fin d))))
    {K : ℝ≥0} {φ : ℝ → ℝ} (hφ_lip : LipschitzWith K φ) (hφ0 : φ 0 = 0) :
    4 * ∫ x in (Omega : Set (EuclideanSpace ℝ (Fin d))),
        (2 * φ (boundaryDist Omega x) - deriv φ (boundaryDist Omega x) ^ 2) ≤
      torsionalRigidity Omega := by
  let ψ := boundaryDistProfileW1p0 hOmega hφ_lip hφ0
  have hpair : torsionPairing ψ =
      ∫ x in (Omega : Set (EuclideanSpace ℝ (Fin d))), φ (boundaryDist Omega x) := by
    rw [torsionPairing_def]
    exact integral_congr_ae (value_boundaryDistProfileW1p0_ae hOmega hφ_lip hφ0)
  have henergy : dirichletEnergy ψ =
      ∫ x in (Omega : Set (EuclideanSpace ℝ (Fin d))), deriv φ (boundaryDist Omega x) ^ 2 := by
    rw [dirichletEnergy_eq_setIntegral]
    refine integral_congr_ae ?_
    filter_upwards [norm_gradient_boundaryDistProfileW1p0_ae hOmega hφ_lip hφ0] with x hx
    rw [hx, sq_abs]
  have h1 : IntegrableOn (fun x ↦ 2 * φ (boundaryDist Omega x))
      (Omega : Set (EuclideanSpace ℝ (Fin d))) volume :=
    ((continuous_const.mul (hφ_lip.continuous.comp (continuous_boundaryDist Omega))).continuousOn
      |>.integrableOn_compact hOmega.isCompact_closure).mono_set subset_closure
  have h2 := integrableOn_deriv_comp_boundaryDist_sq hOmega hφ_lip
  have hJ : torsionFunctional ψ =
      ∫ x in (Omega : Set (EuclideanSpace ℝ (Fin d))),
        (2 * φ (boundaryDist Omega x) - deriv φ (boundaryDist Omega x) ^ 2) := by
    rw [torsionFunctional_def, hpair, henergy, ← integral_const_mul, integral_sub h1 h2]
  rw [← hJ]
  exact four_mul_torsionFunctional_le_torsionalRigidity hOmega ψ

end BoundaryDistProfile

/-! ### Universal Dimension-Free and Bañuelos–van den Berg–Carroll Lower Bounds -/

section ComparisonLowerBounds

variable {d : ℕ} [NeZero d] {Omega : Opens (EuclideanSpace ℝ (Fin d))}

/-- The `C¹` truncated quadratic profile `φ_R(t) = ∫_0^t min(max(u, 0), R) / 2 du`, which equals
`t² / 4` for all `t ∈ [0, R]`. -/
private def truncQuadProfile (R t : ℝ) : ℝ :=
  ∫ u in (0 : ℝ)..t, min (max u 0) R / 2

private theorem hasDerivAt_truncQuadProfile (R t : ℝ) :
    HasDerivAt (truncQuadProfile R) (min (max t 0) R / 2) t := by
  have hg_cont : Continuous (fun u : ℝ ↦ min (max u 0) R / 2) :=
    ((continuous_id.max continuous_const).min continuous_const).div_const 2
  exact intervalIntegral.integral_hasDerivAt_right
    (hg_cont.intervalIntegrable 0 t)
    (hg_cont.stronglyMeasurableAtFilter volume (𝓝 t))
    hg_cont.continuousAt

private theorem truncQuadProfile_of_mem_Icc {R t : ℝ} (ht0 : 0 ≤ t) (htR : t ≤ R) :
    truncQuadProfile R t = t ^ 2 / 4 := by
  have hcongr : ∫ u in (0 : ℝ)..t, min (max u 0) R / 2 = ∫ u in (0 : ℝ)..t, u / 2 := by
    refine intervalIntegral.integral_congr fun u hu ↦ ?_
    rw [Set.uIcc_of_le ht0] at hu
    rw [max_eq_left hu.1, min_eq_left (hu.2.trans htR)]
  rw [truncQuadProfile, hcongr, intervalIntegral.integral_div, integral_id]
  ring

/-- **Universal dimension-free lower bound**: for every bounded open set `Ω ⊆ ℝ^d` (`d ≥ 1`),
`I_2(Ω) ≤ T(Ω)`. -/
theorem boundaryDistMoment_le_torsionalRigidity
    (hOmega : Bornology.IsBounded (Omega : Set (EuclideanSpace ℝ (Fin d)))) :
    boundaryDistMoment Omega ≤ torsionalRigidity Omega := by
  let R : ℝ := inradius Omega + 1
  have hR_pos : 0 < R := by linarith [inradius_nonneg Omega]
  let K : ℝ≥0 := ⟨R / 2, by positivity⟩
  have hK_coe : (K : ℝ) = R / 2 := rfl
  have hlip : LipschitzWith K (truncQuadProfile R) := by
    refine lipschitzWith_of_nnNorm_deriv_le
      (fun t ↦ (hasDerivAt_truncQuadProfile R t).differentiableAt) fun t ↦ ?_
    rw [(hasDerivAt_truncQuadProfile R t).deriv, ← NNReal.coe_le_coe, coe_nnNorm,
      Real.norm_eq_abs, hK_coe]
    have hnn : 0 ≤ min (max t 0) R / 2 := by
      have : 0 ≤ min (max t 0) R := le_min (le_max_right t 0) hR_pos.le
      positivity
    rw [abs_of_nonneg hnn]
    exact div_le_div_of_nonneg_right (min_le_right _ _) (by positivity)
  have h0 : truncQuadProfile R 0 = 0 := by simp [truncQuadProfile]
  have hbound := four_mul_integral_profile_le_torsionalRigidity hOmega hlip h0
  have hcompl := compl_nonempty_of_isBounded hOmega
  have hint : 4 * ∫ x in (Omega : Set (EuclideanSpace ℝ (Fin d))),
        (2 * truncQuadProfile R (boundaryDist Omega x) -
          deriv (truncQuadProfile R) (boundaryDist Omega x) ^ 2) =
      boundaryDistMoment Omega := by
    rw [boundaryDistMoment_def, ← integral_const_mul]
    refine setIntegral_congr_fun Omega.isOpen.measurableSet fun x hx ↦ ?_
    have hpos : 0 < boundaryDist Omega x := boundaryDist_pos_of_mem hcompl hx
    have hle : boundaryDist Omega x ≤ R := by
      have := boundaryDist_le_inradius hOmega hx
      dsimp only [R]
      linarith
    have hval := truncQuadProfile_of_mem_Icc hpos.le hle
    have hder : deriv (truncQuadProfile R) (boundaryDist Omega x) = boundaryDist Omega x / 2 := by
      rw [(hasDerivAt_truncQuadProfile R (boundaryDist Omega x)).deriv,
        max_eq_left hpos.le, min_eq_left hle]
    rw [hval, hder]
    ring
  rwa [hint] at hbound

omit [NeZero d] in
/-- For an inscribed open ball `B(q, r) ⊆ Ω` (`r > 0`), the positive part of `w = u_{B(q, r)} -
u_Ω|_{B(q, r)}` belongs to `W^{1,2}_0(B(q, r))`. -/
private theorem posPart_mem_w1p0Submodule_ball_of_ae_le
    {q : EuclideanSpace ℝ (Fin d)} {r : ℝ} (hr : 0 < r)
    {w : W1p volume (ballOpen q r) 2}
    (hw : ∀ᵐ x ∂volume.restrict (ballOpen q r : Set (EuclideanSpace ℝ (Fin d))),
      W1p.value w x ≤ (r ^ 2 - ‖x - q‖ ^ 2) / (2 * (d : ℝ))) :
    W1p.posPart (by norm_num) w ∈ w1p0Submodule volume (ballOpen q r) 2 := by
  let B := ballOpen q r
  have hfin : IsFiniteMeasure (volume.restrict (B : Set (EuclideanSpace ℝ (Fin d)))) :=
    isFiniteMeasure_restrict.2 (isBounded_ballOpen q r).measure_lt_top.ne
  let g : EuclideanSpace ℝ (Fin d) → ℝ := fun x ↦ (r ^ 2 - ‖x - q‖ ^ 2) / (2 * (d : ℝ))
  have hg_cont : Continuous g :=
    (continuous_const.sub ((continuous_id.sub continuous_const).norm.pow 2)).div_const _
  have hg_front : ∀ x ∈ frontier (B : Set (EuclideanSpace ℝ (Fin d))), g x = 0 := by
    intro x hx
    rw [show (B : Set _) = Metric.ball q r from coe_ballOpen q r,
      frontier_ball q hr.ne', mem_sphere_iff_norm] at hx
    simp [g, hx]
  have htrunc_mem : ∀ {k : ℝ} (hk : 0 < k),
      W1p.posPartAbove (by norm_num) hk.le w ∈ w1p0Submodule volume B 2 := by
    intro k hk
    obtain ⟨K, hK, hBK, hKB⟩ := exists_isCompact_inter_preimage_Ici_subset_subset
      (isBounded_ballOpen q r) hg_cont.continuousOn hg_front hk
    refine W1p.mem_w1p0Submodule_of_isCompact (by norm_num) hK hKB ?_
    filter_upwards [W1p.value_posPartAbove_ae (by norm_num) hk.le w, hw,
      ae_restrict_mem B.isOpen.measurableSet] with x hx1 hwx hxmem hxK
    have hlt : g x < k := not_le.1 fun h ↦ hxK (hBK ⟨hxmem, h⟩)
    rw [hx1]
    exact max_eq_right (by dsimp only [g] at hlt; linarith)
  let one : W1p volume B 2 := W1p.const 1
  let cOne : Lp ℝ 2 ((volume : Measure (EuclideanSpace ℝ (Fin d))).restrict
      (B : Set (EuclideanSpace ℝ (Fin d)))) :=
    Lp.const 2 ((volume : Measure (EuclideanSpace ℝ (Fin d))).restrict
      (B : Set (EuclideanSpace ℝ (Fin d)))) (1 : ℝ)
  have hshift : ∀ {k : ℝ} (hk : 0 ≤ k),
      W1p.posPart (by norm_num) (w - k • one) = W1p.posPartAbove (by norm_num) hk w := by
    intro k hk
    refine W1p.ext_value (Lp.ext ?_)
    rw [W1p.value_posPart]
    have hval : W1p.value (w - k • one) = W1p.value w - k • cOne := by
      rw [map_sub, map_smul, W1p.value_const]
    filter_upwards [Lp.coeFn_posPart (W1p.value (w - k • one)),
      W1p.value_posPartAbove_ae (by norm_num) hk w,
      Lp.coeFn_sub (W1p.value w) (k • cOne),
      Lp.coeFn_smul k cOne,
      Lp.coeFn_const 2 ((volume : Measure (EuclideanSpace ℝ (Fin d))).restrict
        (B : Set (EuclideanSpace ℝ (Fin d)))) (1 : ℝ)]
      with x h1 h2 h3 h4 h5
    have h5' : (cOne : EuclideanSpace ℝ (Fin d) → ℝ) x = 1 := h5
    rw [h1, h2, hval, h3, Pi.sub_apply, h4, Pi.smul_apply, h5', smul_eq_mul, mul_one]
  have hc : Continuous fun k : ℝ ↦ W1p.posPart (by norm_num) (w - k • one) :=
    (W1p.continuous_posPart (by norm_num)).comp
      (continuous_const.sub (continuous_id.smul continuous_const))
  have hlim : Tendsto (fun k : ℝ ↦ W1p.posPart (by norm_num) (w - k • one))
      (𝓝[>] 0) (𝓝 (W1p.posPart (by norm_num) w)) := by
    simpa using (hc.tendsto 0).mono_left nhdsWithin_le_nhds
  refine (w1p0Submodule volume B 2).isClosed.mem_of_tendsto hlim ?_
  filter_upwards [self_mem_nhdsWithin] with k (hk : 0 < k)
  rw [hshift hk.le]
  exact htrunc_mem hk

/-- Parabolic comparison on an inscribed ball `B(q, r) ⊆ Ω`:
`max (r² - ‖x - q‖²) 0 / (2 d) ≤ u_Ω(x)` for a.e. `x ∈ Ω`. -/
private theorem ball_parabola_le_torsionStressFunction_ae
    (hOmega : Bornology.IsBounded (Omega : Set (EuclideanSpace ℝ (Fin d))))
    {q : EuclideanSpace ℝ (Fin d)} {r : ℝ} (hr : 0 < r)
    (hsub : ballOpen q r ≤ Omega) :
    ∀ᵐ x ∂volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin d))),
      max (r ^ 2 - ‖x - q‖ ^ 2) 0 / (2 * (d : ℝ)) ≤
        W1p.value (torsionStressFunction hOmega : W1p volume Omega 2) x := by
  let B := ballOpen q r
  let uB0 : W1p0 volume B 2 := torsionStressFunction (isBounded_ballOpen q r)
  let uB : W1p volume B 2 := (uB0 : W1p volume B 2)
  let uOm0 : W1p0 volume Omega 2 := torsionStressFunction hOmega
  let uRes : W1p volume B 2 := W1p.restrictL hsub (uOm0 : W1p volume Omega 2)
  have huB_ae : W1p.value uB =ᵐ[volume.restrict (B : Set _)]
      fun x ↦ (r ^ 2 - ‖x - q‖ ^ 2) / (2 * (d : ℝ)) := by
    have hres : (volume : Measure (EuclideanSpace ℝ (Fin d))).restrict (B : Set _) =
        volume.restrict (Metric.ball q r) := by
      dsimp only [B]; rw [coe_ballOpen]
    have hae := value_torsionStressFunction_ball_ae q hr
    rwa [← hres] at hae
  have hsub_val : W1p.value (uB - uRes) = W1p.value uB - W1p.value uRes := by
    rw [map_sub]
  have hw_bound : ∀ᵐ x ∂volume.restrict (B : Set _),
      W1p.value (uB - uRes) x ≤ (r ^ 2 - ‖x - q‖ ^ 2) / (2 * (d : ℝ)) := by
    have huRes_nn : ∀ᵐ x ∂volume.restrict (B : Set _), 0 ≤ W1p.value uRes x := by
      filter_upwards [W1p.value_restrictL_ae hsub (uOm0 : W1p volume Omega 2),
        ae_restrict_of_ae_restrict_of_subset (SetLike.coe_subset_coe.2 hsub)
          (value_torsionStressFunction_ae_nonneg hOmega)] with x hx1 hx2
      rwa [hx1]
    filter_upwards [Lp.coeFn_sub (W1p.value uB) (W1p.value uRes), huB_ae, huRes_nn]
      with x hsubx hxB hxR
    rw [hsub_val, hsubx, Pi.sub_apply, hxB]
    linarith
  let w : W1p0 volume B 2 :=
    ⟨W1p.posPart (by norm_num) (uB - uRes), posPart_mem_w1p0Submodule_ball_of_ae_le hr hw_bound⟩
  have heq_form : ∀ v : W1p0 volume B 2,
      energyFormH1 (fun _ ↦ (1 : Matrix (Fin d) (Fin d) ℝ)) 0 0 uRes (v : W1p volume B 2) =
        torsionPairing v := by
    intro v
    rw [energyFormH1_restrictL _ _ _ hsub (uOm0 : W1p volume Omega 2) v,
      ← dirichletBilin_eq_energyFormH1 uOm0 (W1p0.extendByZeroL hsub v),
      (isTorsionStressFunction_iff Omega uOm0).1
        (isTorsionStressFunction_torsionStressFunction hOmega) (W1p0.extendByZeroL hsub v),
      torsionPairing_extendByZeroL hOmega hsub v]
  have hdiff_zero :
      energyFormH1 (fun _ ↦ (1 : Matrix (Fin d) (Fin d) ℝ)) 0 0 (uB - uRes) (w : W1p volume B 2) =
        0 := by
    have h1 := uniformlyEllipticOn_const_one_one (n := Fin d)
      (B : Set (EuclideanSpace ℝ (Fin d)))
    have hcoeff := memLp_energyIntegrand_of_bounds (mu := volume) (Omega := B)
      (b := 0) (c := 0) (beta := 0) (gamma := 0) h1.upper_nonneg
      aestronglyMeasurable_const aestronglyMeasurable_const aestronglyMeasurable_const
      (fun _ hx eta xi ↦ h1.upper_bound hx eta xi) (fun _ _ ↦ by simp) (fun _ _ ↦ by simp)
    rw [energyFormH1_sub_left hcoeff, ← dirichletBilin_eq_energyFormH1 uB0 w,
      (isTorsionStressFunction_iff B uB0).1
        (isTorsionStressFunction_torsionStressFunction (isBounded_ballOpen q r)) w,
      heq_form w, sub_self]
  have henergy_w : dirichletEnergy w = 0 := by
    rw [dirichletEnergy_eq_energyFormH1]
    dsimp only [w]
    rw [← energyFormH1_posPart_right (uB - uRes)]
    exact hdiff_zero
  have hw0 : w = 0 := (dirichletEnergy_eq_zero_iff (isBounded_ballOpen q r)).1 henergy_w
  have hle_B : ∀ᵐ x ∂volume.restrict (B : Set (EuclideanSpace ℝ (Fin d))),
      (r ^ 2 - ‖x - q‖ ^ 2) / (2 * (d : ℝ)) ≤
        W1p.value (uOm0 : W1p volume Omega 2) x := by
    have hw_ae : ∀ᵐ x ∂volume.restrict (B : Set _), W1p.value (w : W1p volume B 2) x = 0 := by
      rw [hw0, Submodule.coe_zero, map_zero]
      exact Lp.coeFn_zero ℝ 2 _
    filter_upwards [hw_ae, Lp.coeFn_posPart (W1p.value (uB - uRes)),
      Lp.coeFn_sub (W1p.value uB) (W1p.value uRes), huB_ae,
      W1p.value_restrictL_ae hsub (uOm0 : W1p volume Omega 2)] with x hwx hpos hsubv hB hres
    have hval_w : W1p.value (w : W1p volume B 2) x = max (W1p.value (uB - uRes) x) 0 := by
      dsimp only [w]; rw [W1p.value_posPart]; exact hpos
    rw [hwx] at hval_w
    have hle0 : W1p.value (uB - uRes) x ≤ 0 := (le_max_left _ _).trans hval_w.symm.le
    rw [hsub_val, hsubv, Pi.sub_apply, hB, hres] at hle0
    linarith
  have hle_B' : ∀ᵐ x ∂volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin d))),
      x ∈ (B : Set (EuclideanSpace ℝ (Fin d))) →
        (r ^ 2 - ‖x - q‖ ^ 2) / (2 * (d : ℝ)) ≤
          W1p.value (uOm0 : W1p volume Omega 2) x := by
    rw [ae_restrict_iff' B.isOpen.measurableSet] at hle_B
    exact ae_restrict_of_ae hle_B
  filter_upwards [hle_B', value_torsionStressFunction_ae_nonneg hOmega] with x hxB hx0
  by_cases hmem : x ∈ (B : Set (EuclideanSpace ℝ (Fin d)))
  · have hlt : ‖x - q‖ < r := by simpa [B, mem_ball, dist_eq_norm] using hmem
    have hnn : 0 ≤ r ^ 2 - ‖x - q‖ ^ 2 := by nlinarith [norm_nonneg (x - q)]
    rw [max_eq_left hnn]
    exact hxB hmem
  · have hge : r ≤ ‖x - q‖ := by simpa [B, mem_ball, dist_eq_norm, not_lt] using hmem
    have hnp : r ^ 2 - ‖x - q‖ ^ 2 ≤ 0 := by nlinarith [norm_nonneg (x - q)]
    rw [max_eq_right hnp, zero_div]
    exact hx0

/-- **Pointwise parabolic barrier for the weak torsion stress function**: on any bounded open set
`Ω ⊆ ℝ^d` (`d ≥ 1`), `δ_Ω(x)² / (2d) ≤ u_Ω(x)` for almost every `x ∈ Ω`. -/
theorem boundaryDist_sq_div_two_mul_le_torsionStressFunction_ae
    (hOmega : Bornology.IsBounded (Omega : Set (EuclideanSpace ℝ (Fin d)))) :
    ∀ᵐ x ∂volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin d))),
      boundaryDist Omega x ^ 2 / (2 * (d : ℝ)) ≤
        W1p.value (torsionStressFunction hOmega : W1p volume Omega 2) x := by
  have hcompl := compl_nonempty_of_isBounded hOmega
  obtain ⟨D, hD_count, hD_sub, hD_dense⟩ :=
    exists_countable_dense_subset (Omega : Set (EuclideanSpace ℝ (Fin d)))
  have hall : ∀ᵐ x ∂volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin d))),
      ∀ q ∈ D,
        max (boundaryDist Omega q ^ 2 - ‖x - q‖ ^ 2) 0 / (2 * (d : ℝ)) ≤
          W1p.value (torsionStressFunction hOmega : W1p volume Omega 2) x := by
    rw [ae_ball_iff hD_count]
    intro q hq
    have hqΩ : q ∈ Omega := hD_sub hq
    have hsub : ballOpen q (boundaryDist Omega q) ≤ Omega := by
      rw [← SetLike.coe_subset_coe, coe_ballOpen]
      exact ball_boundaryDist_subset Omega q
    exact ball_parabola_le_torsionStressFunction_ae hOmega
      (boundaryDist_pos_of_mem hcompl hqΩ) hsub
  filter_upwards [hall, ae_restrict_mem Omega.isOpen.measurableSet] with x hx hxΩ
  have hxcl : x ∈ closure D := hD_dense hxΩ
  obtain ⟨seq, hseq_mem, hseq_lim⟩ := mem_closure_iff_seq_limit.1 hxcl
  have hlim : Tendsto (fun n ↦ max (boundaryDist Omega (seq n) ^ 2 - ‖x - seq n‖ ^ 2) 0 /
      (2 * (d : ℝ))) atTop (𝓝 (boundaryDist Omega x ^ 2 / (2 * (d : ℝ)))) := by
    have hδ : Tendsto (fun n ↦ boundaryDist Omega (seq n)) atTop (𝓝 (boundaryDist Omega x)) :=
      (continuous_boundaryDist Omega).continuousAt.tendsto.comp hseq_lim
    have hdist : Tendsto (fun n ↦ ‖x - seq n‖) atTop (𝓝 (0 : ℝ)) := by
      have hf : Continuous (fun y : EuclideanSpace ℝ (Fin d) ↦ ‖x - y‖) :=
        (continuous_const.sub continuous_id).norm
      simpa only [Function.comp_def, sub_self, norm_zero] using (hf.tendsto x).comp hseq_lim
    have hmax : Tendsto (fun n ↦ max (boundaryDist Omega (seq n) ^ 2 - ‖x - seq n‖ ^ 2) 0)
        atTop (𝓝 (max (boundaryDist Omega x ^ 2 - 0 ^ 2) 0)) :=
      ((hδ.pow 2).sub (hdist.pow 2)).max tendsto_const_nhds
    rw [zero_pow two_ne_zero, sub_zero, max_eq_left (sq_nonneg _)] at hmax
    exact hmax.div_const (2 * (d : ℝ))
  exact le_of_tendsto hlim (Eventually.of_forall fun n ↦ hx (seq n) (hseq_mem n))

/-- **Bañuelos–van den Berg–Carroll lower bound**: on every bounded open set `Ω ⊆ ℝ^d` (`d ≥ 1`),
`(2 / d) I_2(Ω) ≤ T(Ω)`. -/
theorem two_div_dim_mul_boundaryDistMoment_le_torsionalRigidity
    (hOmega : Bornology.IsBounded (Omega : Set (EuclideanSpace ℝ (Fin d)))) :
    2 / (d : ℝ) * boundaryDistMoment Omega ≤ torsionalRigidity Omega := by
  have hd : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne d)
  rw [torsionalRigidity_eq_four_mul_integral_torsionStressFunction hOmega, boundaryDistMoment_def]
  have hint_lhs : IntegrableOn (fun x ↦ boundaryDist Omega x ^ 2 / (2 * (d : ℝ)))
      (Omega : Set (EuclideanSpace ℝ (Fin d))) volume :=
    (integrableOn_boundaryDist_sq hOmega).div_const (2 * (d : ℝ))
  have hint_rhs : IntegrableOn
      (W1p.value (torsionStressFunction hOmega : W1p volume Omega 2))
      (Omega : Set (EuclideanSpace ℝ (Fin d))) volume :=
    integrableOn_value_of_isBounded hOmega (torsionStressFunction hOmega)
  have hmono := integral_mono_ae hint_lhs hint_rhs
    (boundaryDist_sq_div_two_mul_le_torsionStressFunction_ae hOmega)
  rw [integral_div] at hmono
  have hmul := mul_le_mul_of_nonneg_left hmono (by norm_num : (0 : ℝ) ≤ 4)
  have hrew : 4 * ((∫ x in (Omega : Set (EuclideanSpace ℝ (Fin d))), boundaryDist Omega x ^ 2) /
      (2 * (d : ℝ))) =
      2 / (d : ℝ) * ∫ x in (Omega : Set (EuclideanSpace ℝ (Fin d))), boundaryDist Omega x ^ 2 := by
    field_simp [hd]
    ring
  rwa [hrew] at hmul

end ComparisonLowerBounds

/-! ### Exact Boundary-Distance Formulas for Euclidean Balls -/

section BallBoundaryDistance

variable {d : ℕ} [NeZero d]

/-- On an open Euclidean ball `B(x₀, R) ⊆ ℝ^d` (`d ≥ 1`, `R > 0`), the distance to the complement
is `δ_{B(x₀, R)}(x) = R - ‖x - x₀‖` for every `x ∈ B(x₀, R)`. -/
theorem boundaryDist_ballOpen_of_mem (x₀ : EuclideanSpace ℝ (Fin d)) {R : ℝ} (hR : 0 < R)
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ Metric.ball x₀ R) :
    boundaryDist (ballOpen x₀ R) x = R - ‖x - x₀‖ := by
  have hcompl : (ballOpen x₀ R : Set (EuclideanSpace ℝ (Fin d)))ᶜ.Nonempty :=
    compl_nonempty_of_isBounded (isBounded_ballOpen x₀ R)
  refine le_antisymm ?_ ?_
  · by_cases hxx₀ : x = x₀
    · subst hxx₀
      have hnt : Nontrivial (EuclideanSpace ℝ (Fin d)) :=
        Module.nontrivial_of_finrank_pos (R := ℝ) (by
          rw [finrank_euclideanSpace_fin]; exact Nat.pos_of_ne_zero (NeZero.ne d))
      obtain ⟨v, hv⟩ := exists_ne (0 : EuclideanSpace ℝ (Fin d))
      let y : EuclideanSpace ℝ (Fin d) := x + (R / ‖v‖) • v
      have hy_dist : dist x y = R := by
        rw [dist_eq_norm, show x - y = -((R / ‖v‖) • v) by simp [y], norm_neg, norm_smul,
          Real.norm_of_nonneg (div_nonneg hR.le (norm_nonneg v)),
          div_mul_cancel₀ _ (norm_ne_zero_iff.2 hv)]
      have hy_not : y ∈ (ballOpen x R : Set (EuclideanSpace ℝ (Fin d)))ᶜ := by
        rw [mem_compl_iff, coe_ballOpen, mem_ball, dist_comm, hy_dist]
        exact lt_irrefl R
      rw [sub_self, norm_zero, sub_zero]
      exact (Metric.infDist_le_dist_of_mem hy_not).trans_eq hy_dist
    · have hnorm_pos : 0 < ‖x - x₀‖ := norm_pos_iff.2 (sub_ne_zero.2 hxx₀)
      have hnorm_lt : ‖x - x₀‖ < R := by simpa [mem_ball, dist_eq_norm] using hx
      let y : EuclideanSpace ℝ (Fin d) := x₀ + (R / ‖x - x₀‖) • (x - x₀)
      have hy_norm : ‖y - x₀‖ = R := by
        rw [show y - x₀ = (R / ‖x - x₀‖) • (x - x₀) by simp [y], norm_smul,
          Real.norm_of_nonneg (div_nonneg hR.le hnorm_pos.le),
          div_mul_cancel₀ _ hnorm_pos.ne']
      have hy_not : y ∈ (ballOpen x₀ R : Set (EuclideanSpace ℝ (Fin d)))ᶜ := by
        rw [mem_compl_iff, coe_ballOpen, mem_ball, dist_eq_norm, hy_norm]
        exact lt_irrefl R
      have hxy : dist x y = R - ‖x - x₀‖ := by
        rw [dist_eq_norm,
          show x - y = (1 - R / ‖x - x₀‖) • (x - x₀) by
            simp only [y, sub_smul, one_smul]; abel,
          norm_smul, Real.norm_eq_abs, abs_of_nonpos (by
            rw [sub_nonpos, le_div_iff₀ hnorm_pos, one_mul]; exact hnorm_lt.le)]
        field_simp [hnorm_pos.ne']
        ring
      exact (Metric.infDist_le_dist_of_mem hy_not).trans_eq hxy
  · refine (Metric.le_infDist hcompl).2 fun y hy ↦ ?_
    have hy_ge : R ≤ ‖y - x₀‖ := by
      simpa [coe_ballOpen, mem_ball, dist_eq_norm, not_lt] using hy
    have htri : ‖y - x₀‖ ≤ ‖x - x₀‖ + dist x y := by
      have h1 := norm_sub_le_norm_sub_add_norm_sub y x x₀
      rw [norm_sub_rev y x, ← dist_eq_norm x y, add_comm] at h1
      exact h1
    linarith

/-- The inradius of an open Euclidean ball `B(x₀, R) ⊆ ℝ^d` (`d ≥ 1`, `R > 0`) equals `R`. -/
theorem inradius_ballOpen (x₀ : EuclideanSpace ℝ (Fin d)) {R : ℝ} (hR : 0 < R) :
    inradius (ballOpen x₀ R) = R := by
  have hx₀_mem : x₀ ∈ ballOpen x₀ R := by
    rw [mem_ballOpen]
    exact Metric.mem_ball_self hR
  refine le_antisymm ?_ ?_
  · rw [inradius_def]
    refine csSup_le ⟨boundaryDist (ballOpen x₀ R) x₀, x₀, hx₀_mem, rfl⟩ ?_
    rintro _ ⟨x, hx, rfl⟩
    rw [SetLike.mem_coe, mem_ballOpen] at hx
    rw [boundaryDist_ballOpen_of_mem x₀ hR hx]
    linarith [norm_nonneg (x - x₀)]
  · have hle := boundaryDist_le_inradius (isBounded_ballOpen x₀ R) hx₀_mem
    rwa [boundaryDist_ballOpen_of_mem x₀ hR (Metric.mem_ball_self hR), sub_self, norm_zero,
      sub_zero] at hle

/-- **Exact second boundary-distance moment of a Euclidean ball**: for `d ≥ 1`, `x₀ ∈ ℝ^d`, and
`R > 0`, `I_2(B(x₀, R)) = 2 |B(0, 1)| R ^ (d + 2) / ((d + 1) * (d + 2))`. -/
theorem boundaryDistMoment_ball (x₀ : EuclideanSpace ℝ (Fin d)) {R : ℝ} (hR : 0 < R) :
    boundaryDistMoment (ballOpen x₀ R) =
      2 * volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1) * R ^ (d + 2) /
        (((d : ℝ) + 1) * ((d : ℝ) + 2)) := by
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.2 (Nat.pos_of_ne_zero (NeZero.ne d))
  have hd1 : 1 ≤ d := Nat.one_le_iff_ne_zero.2 (NeZero.ne d)
  rw [boundaryDistMoment_def, coe_ballOpen]
  have hcongr : ∫ x in Metric.ball x₀ R, boundaryDist (ballOpen x₀ R) x ^ 2 =
      ∫ x in Metric.ball x₀ R, (R - ‖x - x₀‖) ^ 2 :=
    setIntegral_congr_fun measurableSet_ball fun x hx ↦ by
      rw [boundaryDist_ballOpen_of_mem x₀ hR hx]
  rw [hcongr, setIntegral_ball_eq_setIntegral_ball_zero_add _ x₀ R]
  simp only [add_sub_cancel_right]
  have hf_int : IntegrableOn (fun y : EuclideanSpace ℝ (Fin d) ↦ (R - ‖y‖) ^ 2)
      (Metric.ball 0 R) volume :=
    (((continuous_const.sub continuous_norm).pow 2).continuousOn.integrableOn_compact
      (isCompact_closedBall 0 R)).mono_set ball_subset_closedBall
  rw [setIntegral_ball_zero_eq_integral_Ioo hf_int, finrank_euclideanSpace_fin]
  let S : ℝ := (volume : Measure (EuclideanSpace ℝ (Fin d))).toSphere.real univ
  have hsphere : S = (d : ℝ) * volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1) := by
    have h1 := integral_Ioo_pow_mul_toSphere_real_univ
      (E := EuclideanSpace ℝ (Fin d)) (μ := volume) (R := 1)
    rw [finrank_euclideanSpace_fin, ← integral_Ioc_eq_integral_Ioo,
      ← intervalIntegral.integral_of_le zero_le_one, integral_pow,
      Nat.sub_add_cancel hd1, Nat.cast_pred hd1, sub_add_cancel, one_pow,
      zero_pow (NeZero.ne d), sub_zero, one_div_mul_eq_div] at h1
    dsimp only [S]
    exact ((div_eq_iff hd_pos.ne').1 h1).trans (mul_comm _ _)
  have hpolar : (∫ s in Ioo 0 R, s ^ (d - 1) •
      ∫ θ : sphere (0 : EuclideanSpace ℝ (Fin d)) 1,
        (R - ‖s • (θ : EuclideanSpace ℝ (Fin d))‖) ^ 2 ∂volume.toSphere) =
      ∫ s in Ioo 0 R, S * (R ^ 2 * s ^ (d - 1) - 2 * R * s ^ d + s ^ (d + 1)) := by
    refine setIntegral_congr_fun measurableSet_Ioo fun s hs ↦ ?_
    have hnorm : ∀ θ : sphere (0 : EuclideanSpace ℝ (Fin d)) 1,
        ‖s • (θ : EuclideanSpace ℝ (Fin d))‖ = s := fun θ ↦ by
      rw [norm_smul, norm_eq_of_mem_sphere θ, mul_one, Real.norm_of_nonneg hs.1.le]
    simp_rw [hnorm, integral_const, smul_eq_mul]
    have hpow1 : s ^ (d - 1) * s = s ^ d := by
      rw [← pow_succ, Nat.sub_add_cancel hd1]
    have hpow2 : s ^ (d - 1) * s ^ 2 = s ^ (d + 1) := by
      rw [← pow_add, show d - 1 + 2 = d + 1 by omega]
    dsimp only [S]
    linear_combination S * (-2 * R * hpow1 + hpow2)
  rw [hpolar, ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hR.le,
    intervalIntegral.integral_const_mul]
  have hint1 : IntervalIntegrable (fun s : ℝ ↦ R ^ 2 * s ^ (d - 1)) volume 0 R :=
    (continuous_const.mul (continuous_pow (d - 1))).intervalIntegrable 0 R
  have hint2 : IntervalIntegrable (fun s : ℝ ↦ 2 * R * s ^ d) volume 0 R :=
    (continuous_const.mul (continuous_pow d)).intervalIntegrable 0 R
  have hint3 : IntervalIntegrable (fun s : ℝ ↦ s ^ (d + 1)) volume 0 R :=
    (continuous_pow (d + 1)).intervalIntegrable 0 R
  rw [intervalIntegral.integral_add (hint1.sub hint2) hint3,
    intervalIntegral.integral_sub hint1 hint2,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    integral_pow, integral_pow, integral_pow,
    Nat.sub_add_cancel hd1, Nat.cast_pred hd1, sub_add_cancel,
    zero_pow (NeZero.ne d), zero_pow (by positivity : d + 1 ≠ 0),
    zero_pow (by positivity : d + 1 + 1 ≠ 0), sub_zero, sub_zero, sub_zero, hsphere]
  push_cast
  have hd1' : (d : ℝ) + 1 ≠ 0 := by positivity
  have hd2' : (d : ℝ) + 2 ≠ 0 := by positivity
  have hR1 : R ^ 2 * R ^ d = R ^ (d + 2) := by rw [pow_add]; ring
  have hR2 : R * R ^ (d + 1) = R ^ (d + 2) := by rw [pow_add, pow_add]; ring
  field_simp [hd_pos.ne', hd1', hd2']
  linear_combination volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1) *
    (((d : ℝ) + 1) * ((d : ℝ) + 2) * hR1 - 2 * (d : ℝ) * ((d : ℝ) + 2) * hR2)

/-- **Exact ball ratio**: on every open Euclidean ball `B(x₀, R) ⊆ ℝ^d` (`d ≥ 1`, `R > 0`),
`T(B(x₀, R)) = (2 (d + 1) / d) I_2(B(x₀, R))`. -/
theorem torsionalRigidity_ball_eq_mul_boundaryDistMoment
    (x₀ : EuclideanSpace ℝ (Fin d)) {R : ℝ} (hR : 0 < R) :
    torsionalRigidity (ballOpen x₀ R) =
      2 * ((d : ℝ) + 1) / (d : ℝ) * boundaryDistMoment (ballOpen x₀ R) := by
  have hd : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne d)
  have hd1 : (d : ℝ) + 1 ≠ 0 := by positivity
  have hd2 : (d : ℝ) + 2 ≠ 0 := by positivity
  rw [torsionalRigidity_ball x₀ hR, boundaryDistMoment_ball x₀ hR]
  field_simp [hd, hd1, hd2]
  ring

/-- **Strict suboptimality witness for the Bañuelos–van den Berg–Carroll constant `2 / d`**: on
the unit ball `B(0, 1) ⊆ ℝ^d` (`d ≥ 1`), `(2 / d) I_2(B(0, 1)) < T(B(0, 1))`. -/
theorem two_div_dim_mul_boundaryDistMoment_lt_torsionalRigidity_unitBall :
    2 / (d : ℝ) * boundaryDistMoment (ballOpen (0 : EuclideanSpace ℝ (Fin d)) 1) <
      torsionalRigidity (ballOpen (0 : EuclideanSpace ℝ (Fin d)) 1) := by
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.2 (Nat.pos_of_ne_zero (NeZero.ne d))
  have hne : (ballOpen (0 : EuclideanSpace ℝ (Fin d)) 1 :
      Set (EuclideanSpace ℝ (Fin d))).Nonempty := by
    rw [coe_ballOpen]
    exact Metric.nonempty_ball.2 zero_lt_one
  have hI2_pos : 0 < boundaryDistMoment (ballOpen (0 : EuclideanSpace ℝ (Fin d)) 1) :=
    boundaryDistMoment_pos (isBounded_ballOpen 0 1) hne
  rw [torsionalRigidity_ball_eq_mul_boundaryDistMoment 0 zero_lt_one]
  have hcoeff : 2 / (d : ℝ) < 2 * ((d : ℝ) + 1) / (d : ℝ) := by
    rw [div_lt_div_iff_of_pos_right hd_pos]
    linarith
  exact mul_lt_mul_of_pos_right hcoeff hI2_pos

end BallBoundaryDistance

end PDE

end TauCeti
