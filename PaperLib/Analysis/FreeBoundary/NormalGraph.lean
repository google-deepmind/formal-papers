/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.FreeBoundary.BoundaryHolder

import PaperLib.Analysis.FreeBoundary.NormalChart
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import TauCeti.Analysis.Calculus.IteratedFDeriv.Basic
import TauCeti.Analysis.Calculus.SecondDerivative
import TauCeti.Topology.MetricSpace.Holder

/-!
# Admissible `C^{2,α}` Normal-Graph Domains

Constructs normal-graph perturbations `TauCeti.PDE.normalGraphDomain` over any smooth connected
bounded domain `Ω₀ ⊆ ℝⁿ` (`n ≥ 2`) below the intrinsic `C¹` threshold
`TauCeti.PDE.normalGraphThreshold`, builds the ambient homeomorphism `homeomorph_normalGraph`
mapping `(Ω₀, frontier Ω₀)` onto `(normalGraphDomain, normalGraphSurface)`, proves openness,
boundedness, nonemptiness, connectedness, frontier identification, `C^{2,α}` boundary regularity
(`IsC2AlphaDomain`), and outward-normal transversality, and supplies positive and negative
unit-ball witnesses.

## Main declarations

* `TauCeti.PDE.normalGraphThreshold`, `TauCeti.PDE.normalGraphThreshold_pos`: positive `C¹`
  admissibility threshold `σ(Ω₀) > 0` for normal-graph perturbations.
* `TauCeti.PDE.normalGraphDomain`, `TauCeti.PDE.normalGraphDomain_def`,
  `TauCeti.PDE.normalGraphDomain_zero`, `TauCeti.PDE.mem_normalGraphDomain_tubularCollar_iff`:
  perturbed domain `Ω(ρ)` defined via smooth tubular collar coordinates.
* `TauCeti.PDE.homeomorph_normalGraph`: global ambient homeomorphism `ℝⁿ ≃ₜ ℝⁿ` sending `Ω₀` to
  `normalGraphDomain` and `frontier Ω₀` to `normalGraphSurface`.
* `TauCeti.PDE.isOpen_normalGraphDomain`, `TauCeti.PDE.isBounded_normalGraphDomain`,
  `TauCeti.PDE.nonempty_normalGraphDomain`, `TauCeti.PDE.isConnected_normalGraphDomain`,
  `TauCeti.PDE.frontier_normalGraphDomain`,
  `TauCeti.PDE.mem_closure_normalGraphDomain_tubularCollar_iff`: topological and boundary
  properties of admissible normal-graph domains.
* `TauCeti.PDE.isC2AlphaDomain_normalGraphDomain`: `C^{2,α}` boundary regularity of
  `normalGraphDomain` for `α ≤ 1`.
* `TauCeti.PDE.inner_c1OutwardNormal_normalGraphDomain_pos`: strict positivity of
  `⟪ν₀(z), n_ρ(z + ρ(z) ν₀(z))⟫` along `frontier Ω₀`.
* `TauCeti.PDE.normalGraphDomain_unitBall_zero`,
  `TauCeti.PDE.isC2AlphaDomain_normalGraphDomain_unitBall`,
  `TauCeti.PDE.frontier_normalGraphDomain_unitBall_neg_one_ne`: positive and negative unit-ball
  witnesses.

## References

* Albert Chau, Ben Weinkove, *Instantaneous convexity breaking for the quasi-static droplet
  model*, arXiv:2210.12281 (2022) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

namespace TauCeti.PDE

open Filter Metric Set Topology
open PaperLib.PDE (DomainCkHolderSpace)
open scoped ContDiff ENNReal Gradient InnerProductSpace NNReal RealInnerProductSpace

/-! ### Private Cutoff, Fiber, and Hölder Helpers -/

section Helpers

private def normalCutoff {n : ℕ} (hn : 2 ≤ n)
    {Ω₀ : Set (EuclideanSpace ℝ (Fin n))} (hΩ₀ : IsSmoothConnectedDomain Ω₀) (s : ℝ) : ℝ :=
  let δ₀ := tubularCollarRadius hn hΩ₀
  Real.smoothTransition (((δ₀ / 2) ^ 2 - s ^ 2) / ((δ₀ / 2) ^ 2 - (δ₀ / 4) ^ 2))

private def normalCutoffBound {n : ℕ} (hn : 2 ≤ n)
    {Ω₀ : Set (EuclideanSpace ℝ (Fin n))} (hΩ₀ : IsSmoothConnectedDomain Ω₀) : ℝ :=
  sSup (Set.range (fun s ↦ |deriv (normalCutoff hn hΩ₀) s|))

private lemma normalCutoff_denom_pos {n : ℕ} (hn : 2 ≤ n)
    {Ω₀ : Set (EuclideanSpace ℝ (Fin n))} (hΩ₀ : IsSmoothConnectedDomain Ω₀) :
    0 < (tubularCollarRadius hn hΩ₀ / 2) ^ 2 - (tubularCollarRadius hn hΩ₀ / 4) ^ 2 := by
  have hδ := tubularCollarRadius_pos hn hΩ₀; nlinarith

private lemma normalCutoff_contDiff {n : ℕ} (hn : 2 ≤ n)
    {Ω₀ : Set (EuclideanSpace ℝ (Fin n))} (hΩ₀ : IsSmoothConnectedDomain Ω₀) :
    ContDiff ℝ ∞ (normalCutoff hn hΩ₀) :=
  Real.smoothTransition.contDiff.comp ((contDiff_const.sub (contDiff_id.pow 2)).div_const _)

private lemma normalCutoff_eq_one {n : ℕ} (hn : 2 ≤ n)
    {Ω₀ : Set (EuclideanSpace ℝ (Fin n))} (hΩ₀ : IsSmoothConnectedDomain Ω₀)
    {s : ℝ} (hs : |s| ≤ tubularCollarRadius hn hΩ₀ / 4) :
    normalCutoff hn hΩ₀ s = 1 := by
  have hden := normalCutoff_denom_pos hn hΩ₀
  have hsq : s ^ 2 ≤ (tubularCollarRadius hn hΩ₀ / 4) ^ 2 := by
    rw [← sq_abs s]; exact pow_le_pow_left₀ (abs_nonneg s) hs 2
  exact Real.smoothTransition.one_of_one_le ((one_le_div hden).mpr (by linarith))

private lemma normalCutoff_eq_zero {n : ℕ} (hn : 2 ≤ n)
    {Ω₀ : Set (EuclideanSpace ℝ (Fin n))} (hΩ₀ : IsSmoothConnectedDomain Ω₀)
    {s : ℝ} (hs : tubularCollarRadius hn hΩ₀ / 2 ≤ |s|) :
    normalCutoff hn hΩ₀ s = 0 := by
  have hδ := tubularCollarRadius_pos hn hΩ₀
  have hden := normalCutoff_denom_pos hn hΩ₀
  have hsq : (tubularCollarRadius hn hΩ₀ / 2) ^ 2 ≤ s ^ 2 := by
    rw [← sq_abs s]; exact pow_le_pow_left₀ (by positivity) hs 2
  exact Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (by linarith) hden.le)

private lemma deriv_normalCutoff_eq_zero {n : ℕ} (hn : 2 ≤ n)
    {Ω₀ : Set (EuclideanSpace ℝ (Fin n))} (hΩ₀ : IsSmoothConnectedDomain Ω₀)
    {s : ℝ} (hs : tubularCollarRadius hn hΩ₀ / 2 < |s|) :
    deriv (normalCutoff hn hΩ₀) s = 0 := by
  have hev : normalCutoff hn hΩ₀ =ᶠ[𝓝 s] fun _ ↦ 0 :=
    Filter.eventually_of_mem ((isOpen_lt continuous_const continuous_abs).mem_nhds hs) fun t ht ↦
      normalCutoff_eq_zero hn hΩ₀ (le_of_lt ht)
  rw [hev.deriv_eq, deriv_const]

private lemma bddAbove_abs_deriv_normalCutoff {n : ℕ} (hn : 2 ≤ n)
    {Ω₀ : Set (EuclideanSpace ℝ (Fin n))} (hΩ₀ : IsSmoothConnectedDomain Ω₀) :
    BddAbove (Set.range (fun s ↦ |deriv (normalCutoff hn hΩ₀) s|)) := by
  let δ₀ := tubularCollarRadius hn hΩ₀
  have hcont : Continuous (fun s ↦ |deriv (normalCutoff hn hΩ₀) s|) :=
    ((normalCutoff_contDiff hn hΩ₀).continuous_deriv (by simp)).abs
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (hcont.continuousOn (s := Icc (-(δ₀ / 2)) (δ₀ / 2)))
  refine ⟨max M 0, ?_⟩
  rintro _ ⟨s, rfl⟩
  by_cases hs : s ∈ Icc (-(δ₀ / 2)) (δ₀ / 2)
  · exact (by simpa using hM s hs : |deriv (normalCutoff hn hΩ₀) s| ≤ M).trans (le_max_left M 0)
  · have hgt : δ₀ / 2 < |s| := by
      rw [mem_Icc, not_and_or, not_le, not_le] at hs
      rcases hs with h | h <;> simp only [lt_abs]
      · right; linarith
      · left; exact h
    dsimp only
    rw [deriv_normalCutoff_eq_zero hn hΩ₀ hgt, abs_zero]
    exact le_max_right M 0

private lemma normalCutoffBound_nonneg {n : ℕ} (hn : 2 ≤ n)
    {Ω₀ : Set (EuclideanSpace ℝ (Fin n))} (hΩ₀ : IsSmoothConnectedDomain Ω₀) :
    0 ≤ normalCutoffBound hn hΩ₀ :=
  (abs_nonneg _).trans (le_csSup (bddAbove_abs_deriv_normalCutoff hn hΩ₀) ⟨0, rfl⟩)

private lemma abs_deriv_normalCutoff_le {n : ℕ} (hn : 2 ≤ n)
    {Ω₀ : Set (EuclideanSpace ℝ (Fin n))} (hΩ₀ : IsSmoothConnectedDomain Ω₀) (s : ℝ) :
    |deriv (normalCutoff hn hΩ₀) s| ≤ normalCutoffBound hn hΩ₀ :=
  le_csSup (bddAbove_abs_deriv_normalCutoff hn hΩ₀) ⟨s, rfl⟩

end Helpers

/-! ### Threshold and Perturbed Normal-Graph Domain -/

section Definitions

/-- Positive `C¹` admissibility threshold `σ(Ω₀) > 0` for normal-graph perturbations over a
smooth connected bounded domain `Ω₀ ⊆ ℝⁿ` (`n ≥ 2`). -/
def normalGraphThreshold {n : ℕ} (hn : 2 ≤ n)
    {Ω₀ : Set (EuclideanSpace ℝ (Fin n))} (hΩ₀ : IsSmoothConnectedDomain Ω₀) : ℝ :=
  let δ₀ := tubularCollarRadius hn hΩ₀
  let η : ℝ → ℝ := fun s ↦
    Real.smoothTransition (((δ₀ / 2) ^ 2 - s ^ 2) / ((δ₀ / 2) ^ 2 - (δ₀ / 4) ^ 2))
  let Mη := sSup (Set.range (fun s ↦ |deriv η s|))
  min (δ₀ / 8) (1 / (2 * (Mη + 1)))

/-- Unfolding equality for `TauCeti.PDE.normalGraphThreshold`. -/
theorem normalGraphThreshold_def {n : ℕ} (hn : 2 ≤ n)
    {Ω₀ : Set (EuclideanSpace ℝ (Fin n))} (hΩ₀ : IsSmoothConnectedDomain Ω₀) :
    normalGraphThreshold hn hΩ₀ =
      let δ₀ := tubularCollarRadius hn hΩ₀
      let η : ℝ → ℝ := fun s ↦
        Real.smoothTransition (((δ₀ / 2) ^ 2 - s ^ 2) / ((δ₀ / 2) ^ 2 - (δ₀ / 4) ^ 2))
      let Mη := sSup (Set.range (fun s ↦ |deriv η s|))
      min (δ₀ / 8) (1 / (2 * (Mη + 1))) := by
  unfold normalGraphThreshold; rfl

/-- The normal-graph admissibility threshold `normalGraphThreshold hn hΩ₀` is strictly positive. -/
theorem normalGraphThreshold_pos {n : ℕ} (hn : 2 ≤ n)
    {Ω₀ : Set (EuclideanSpace ℝ (Fin n))} (hΩ₀ : IsSmoothConnectedDomain Ω₀) :
    0 < normalGraphThreshold hn hΩ₀ := by
  have hδ := tubularCollarRadius_pos hn hΩ₀
  have hM := normalCutoffBound_nonneg hn hΩ₀
  change 0 < min (tubularCollarRadius hn hΩ₀ / 8) (1 / (2 * (normalCutoffBound hn hΩ₀ + 1)))
  exact lt_min (by positivity) (by positivity)

private lemma abs_boundaryEval_le_threshold {n : ℕ} (hn : 2 ≤ n)
    {Ω₀ : Set (EuclideanSpace ℝ (Fin n))} (hΩ₀ : IsSmoothConnectedDomain Ω₀)
    {α : ℝ≥0} {ρ : BoundaryCkAlphaSpace 2 α Ω₀}
    (hρ : boundaryC1Norm Ω₀ ρ ≤ normalGraphThreshold hn hΩ₀)
    (z : EuclideanSpace ℝ (Fin n)) :
    |boundaryEval hΩ₀.isBounded ρ z| ≤ tubularCollarRadius hn hΩ₀ / 8 ∧
      |boundaryEval hΩ₀.isBounded ρ z| ≤ 1 / (2 * (normalCutoffBound hn hΩ₀ + 1)) := by
  have hle := (abs_boundaryEval_le_boundaryC1Norm hΩ₀.isBounded ρ z).trans hρ
  rw [normalGraphThreshold_def] at hle
  exact ⟨hle.trans (min_le_left _ _), hle.trans (min_le_right _ _)⟩

/-- The perturbed normal-graph domain `Ω(ρ)` over `Ω₀` associated with `ρ ∈ C^{2,α}(frontier Ω₀)`:
points of `Ω₀` outside the half-radius closed collar `{x ∈ N | |d x| ≤ δ₀ / 2}` union collar
points satisfying `d x < ρ (P x)`. -/
def normalGraphDomain {n : ℕ} (hn : 2 ≤ n)
    {Ω₀ : Set (EuclideanSpace ℝ (Fin n))} (hΩ₀ : IsSmoothConnectedDomain Ω₀)
    {α : ℝ≥0} (ρ : BoundaryCkAlphaSpace 2 α Ω₀) : Set (EuclideanSpace ℝ (Fin n)) :=
  (Ω₀ \ {x ∈ tubularCollar hn hΩ₀ |
      |tubularSignedDist hn hΩ₀ x| ≤ tubularCollarRadius hn hΩ₀ / 2}) ∪
    {x ∈ tubularCollar hn hΩ₀ |
      tubularSignedDist hn hΩ₀ x < boundaryEval hΩ₀.isBounded ρ (tubularProj hn hΩ₀ x)}

/-- Unfolding equality for `TauCeti.PDE.normalGraphDomain`. -/
theorem normalGraphDomain_def {n : ℕ} (hn : 2 ≤ n)
    {Ω₀ : Set (EuclideanSpace ℝ (Fin n))} (hΩ₀ : IsSmoothConnectedDomain Ω₀)
    {α : ℝ≥0} (ρ : BoundaryCkAlphaSpace 2 α Ω₀) :
    normalGraphDomain hn hΩ₀ ρ =
      (Ω₀ \ {x ∈ tubularCollar hn hΩ₀ |
          |tubularSignedDist hn hΩ₀ x| ≤ tubularCollarRadius hn hΩ₀ / 2}) ∪
        {x ∈ tubularCollar hn hΩ₀ |
          tubularSignedDist hn hΩ₀ x < boundaryEval hΩ₀.isBounded ρ (tubularProj hn hΩ₀ x)} := by
  unfold normalGraphDomain; rfl

/-- At zero normal displacement `ρ = 0`, `normalGraphDomain` recovers `Ω₀`. -/
@[simp]
theorem normalGraphDomain_zero {n : ℕ} (hn : 2 ≤ n)
    {Ω₀ : Set (EuclideanSpace ℝ (Fin n))} (hΩ₀ : IsSmoothConnectedDomain Ω₀) {α : ℝ≥0} :
    normalGraphDomain hn hΩ₀ (0 : BoundaryCkAlphaSpace 2 α Ω₀) = Ω₀ := by
  rw [normalGraphDomain_def]
  ext x
  simp only [mem_union, Set.mem_sdiff, mem_ofPred_eq, boundaryEval_zero]
  refine ⟨?_, fun hxΩ ↦ ?_⟩
  · rintro (⟨hxΩ, _⟩ | ⟨hxN, hxd⟩)
    exacts [hxΩ, (mem_domain_iff_tubularSignedDist_neg hn hΩ₀ hxN).mpr hxd]
  · by_cases hmem : x ∈ tubularCollar hn hΩ₀ ∧
        |tubularSignedDist hn hΩ₀ x| ≤ tubularCollarRadius hn hΩ₀ / 2
    · exact Or.inr ⟨hmem.1, (mem_domain_iff_tubularSignedDist_neg hn hΩ₀ hmem.1).mp hxΩ⟩
    · exact Or.inl ⟨hxΩ, hmem⟩

/-- Within the tubular collar, membership in `normalGraphDomain hn hΩ₀ ρ` for admissible `ρ` is
characterized by `d x < ρ (P x)`. -/
@[simp]
theorem mem_normalGraphDomain_tubularCollar_iff {n : ℕ} (hn : 2 ≤ n)
    {Ω₀ : Set (EuclideanSpace ℝ (Fin n))} (hΩ₀ : IsSmoothConnectedDomain Ω₀)
    {α : ℝ≥0} {ρ : BoundaryCkAlphaSpace 2 α Ω₀}
    (hρ : boundaryC1Norm Ω₀ ρ ≤ normalGraphThreshold hn hΩ₀)
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ tubularCollar hn hΩ₀) :
    x ∈ normalGraphDomain hn hΩ₀ ρ ↔
      tubularSignedDist hn hΩ₀ x < boundaryEval hΩ₀.isBounded ρ (tubularProj hn hΩ₀ x) := by
  rw [normalGraphDomain_def]
  simp only [mem_union, Set.mem_sdiff, mem_ofPred_eq]
  refine ⟨?_, fun hlt ↦ Or.inr ⟨hx, hlt⟩⟩
  rintro (⟨hxΩ, hnot⟩ | ⟨_, hlt⟩)
  · have hd_neg := (mem_domain_iff_tubularSignedDist_neg hn hΩ₀ hx).mp hxΩ
    have hgt : tubularCollarRadius hn hΩ₀ / 2 < |tubularSignedDist hn hΩ₀ x| :=
      lt_of_not_ge fun h ↦ hnot ⟨hx, h⟩
    rw [abs_of_neg hd_neg] at hgt
    linarith [tubularCollarRadius_pos hn hΩ₀,
      abs_le.mp (abs_boundaryEval_le_threshold hn hΩ₀ hρ (tubularProj hn hΩ₀ x)).1]
  · exact hlt

end Definitions

/-! ### Ambient Homeomorphism and Topological Properties -/

section Homeomorphism

private lemma fiberShift_strictMono {n : ℕ} (hn : 2 ≤ n)
    {Ω₀ : Set (EuclideanSpace ℝ (Fin n))} (hΩ₀ : IsSmoothConnectedDomain Ω₀)
    {r : ℝ} (hr : |r| ≤ 1 / (2 * (normalCutoffBound hn hΩ₀ + 1))) :
    StrictMono (fun s : ℝ ↦ s + normalCutoff hn hΩ₀ s * r) := by
  refine strictMono_of_hasDerivAt_pos (fun s ↦ (hasDerivAt_id s).add
    ((((normalCutoff_contDiff hn hΩ₀).differentiable (by simp) s).hasDerivAt).mul_const r))
    fun s ↦ ?_
  have hM := normalCutoffBound_nonneg hn hΩ₀
  have hbd : |deriv (normalCutoff hn hΩ₀) s * r| ≤ 1 / 2 := by
    rw [abs_mul]
    calc |deriv (normalCutoff hn hΩ₀) s| * |r|
        ≤ normalCutoffBound hn hΩ₀ * (1 / (2 * (normalCutoffBound hn hΩ₀ + 1))) :=
          mul_le_mul (abs_deriv_normalCutoff_le hn hΩ₀ s) hr (abs_nonneg r) hM
      _ = (normalCutoffBound hn hΩ₀ / (normalCutoffBound hn hΩ₀ + 1)) * (1 / 2) := by
          field_simp
      _ ≤ 1 * (1 / 2) := by gcongr; rw [div_le_one (by linarith)]; linarith
      _ = 1 / 2 := one_mul _
  linarith [abs_le.mp hbd]

private lemma fiberShift_eq_self {n : ℕ} (hn : 2 ≤ n)
    {Ω₀ : Set (EuclideanSpace ℝ (Fin n))} (hΩ₀ : IsSmoothConnectedDomain Ω₀)
    (r : ℝ) {s : ℝ} (hs : tubularCollarRadius hn hΩ₀ / 2 ≤ |s|) :
    s + normalCutoff hn hΩ₀ s * r = s := by
  rw [normalCutoff_eq_zero hn hΩ₀ hs, zero_mul, add_zero]

private lemma fiberShift_mem_Ioo {n : ℕ} (hn : 2 ≤ n)
    {Ω₀ : Set (EuclideanSpace ℝ (Fin n))} (hΩ₀ : IsSmoothConnectedDomain Ω₀)
    {r : ℝ} (hr : |r| ≤ 1 / (2 * (normalCutoffBound hn hΩ₀ + 1)))
    {s : ℝ} (hs : s ∈ Ioo (-(tubularCollarRadius hn hΩ₀)) (tubularCollarRadius hn hΩ₀)) :
    s + normalCutoff hn hΩ₀ s * r ∈
      Ioo (-(tubularCollarRadius hn hΩ₀)) (tubularCollarRadius hn hΩ₀) := by
  have hδ := tubularCollarRadius_pos hn hΩ₀
  have hmono := fiberShift_strictMono hn hΩ₀ hr
  have hlo := fiberShift_eq_self hn hΩ₀ r (s := -(tubularCollarRadius hn hΩ₀))
    (by rw [abs_neg, abs_of_pos hδ]; linarith)
  have hhi := fiberShift_eq_self hn hΩ₀ r (s := tubularCollarRadius hn hΩ₀)
    (by rw [abs_of_pos hδ]; linarith)
  exact ⟨hlo ▸ hmono hs.1, hhi ▸ hmono hs.2⟩

private lemma fiberShift_surj_Ioo {n : ℕ} (hn : 2 ≤ n)
    {Ω₀ : Set (EuclideanSpace ℝ (Fin n))} (hΩ₀ : IsSmoothConnectedDomain Ω₀) (r : ℝ)
    {t : ℝ} (ht : t ∈ Ioo (-(tubularCollarRadius hn hΩ₀)) (tubularCollarRadius hn hΩ₀)) :
    ∃ s ∈ Ioo (-(tubularCollarRadius hn hΩ₀)) (tubularCollarRadius hn hΩ₀),
      s + normalCutoff hn hΩ₀ s * r = t := by
  have hδ := tubularCollarRadius_pos hn hΩ₀
  let φ : ℝ → ℝ := fun s ↦ s + normalCutoff hn hΩ₀ s * r
  have hcont : Continuous φ :=
    continuous_id.add (((normalCutoff_contDiff hn hΩ₀).continuous).mul continuous_const)
  have hlo : φ (-(tubularCollarRadius hn hΩ₀)) = -(tubularCollarRadius hn hΩ₀) :=
    fiberShift_eq_self hn hΩ₀ r (by rw [abs_neg, abs_of_pos hδ]; linarith)
  have hhi : φ (tubularCollarRadius hn hΩ₀) = tubularCollarRadius hn hΩ₀ :=
    fiberShift_eq_self hn hΩ₀ r (by rw [abs_of_pos hδ]; linarith)
  obtain ⟨s, hsIcc, hst⟩ := intermediate_value_Icc
    (by linarith : -(tubularCollarRadius hn hΩ₀) ≤ tubularCollarRadius hn hΩ₀)
    hcont.continuousOn ⟨(hlo.trans_lt ht.1).le, (ht.2.trans_eq hhi.symm).le⟩
  refine ⟨s, ⟨lt_of_le_of_ne hsIcc.1 fun heq ↦ ?_, lt_of_le_of_ne hsIcc.2 fun heq ↦ ?_⟩, hst⟩
  · subst heq; linarith [ht.1, hlo]
  · subst heq; linarith [ht.2, hhi]

private lemma fiberShift_abs_le_iff {n : ℕ} (hn : 2 ≤ n)
    {Ω₀ : Set (EuclideanSpace ℝ (Fin n))} (hΩ₀ : IsSmoothConnectedDomain Ω₀)
    {r : ℝ} (hr : |r| ≤ 1 / (2 * (normalCutoffBound hn hΩ₀ + 1))) (s : ℝ) :
    |s + normalCutoff hn hΩ₀ s * r| ≤ tubularCollarRadius hn hΩ₀ / 2 ↔
      |s| ≤ tubularCollarRadius hn hΩ₀ / 2 := by
  have hδ := tubularCollarRadius_pos hn hΩ₀
  have hmono := fiberShift_strictMono hn hΩ₀ hr
  have hlo := fiberShift_eq_self hn hΩ₀ r (s := -(tubularCollarRadius hn hΩ₀ / 2))
    (by rw [abs_neg, abs_of_pos (by positivity)])
  have hhi := fiberShift_eq_self hn hΩ₀ r (s := tubularCollarRadius hn hΩ₀ / 2)
    (by rw [abs_of_pos (by positivity)])
  simp only [abs_le]
  exact ⟨fun ⟨h1, h2⟩ ↦ ⟨hmono.le_iff_le.mp (hlo.symm ▸ h1), hmono.le_iff_le.mp (hhi.symm ▸ h2)⟩,
    fun ⟨h1, h2⟩ ↦ ⟨hlo ▸ hmono.monotone h1, hhi ▸ hmono.monotone h2⟩⟩

private lemma isCompact_halfCollar {n : ℕ} (hn : 2 ≤ n)
    {Ω₀ : Set (EuclideanSpace ℝ (Fin n))} (hΩ₀ : IsSmoothConnectedDomain Ω₀) :
    IsCompact {x ∈ tubularCollar hn hΩ₀ |
      |tubularSignedDist hn hΩ₀ x| ≤ tubularCollarRadius hn hΩ₀ / 2} := by
  let δ₀ := tubularCollarRadius hn hΩ₀
  have hδ := tubularCollarRadius_pos hn hΩ₀
  let Θ : EuclideanSpace ℝ (Fin n) × ℝ → EuclideanSpace ℝ (Fin n) := fun p ↦
    p.1 + p.2 • c1OutwardNormal (by omega) Ω₀ p.1
  have hΘ_cont : ContinuousOn Θ (frontier Ω₀ ×ˢ Icc (-(δ₀ / 2)) (δ₀ / 2)) :=
    continuous_fst.continuousOn.add (continuous_snd.continuousOn.smul
      ((continuousOn_c1OutwardNormal (hΩ₀.isC1Domain hn)).comp
        continuous_fst.continuousOn (fun _ hp ↦ hp.1)))
  have heq : {x ∈ tubularCollar hn hΩ₀ | |tubularSignedDist hn hΩ₀ x| ≤ δ₀ / 2} =
      Θ '' (frontier Ω₀ ×ˢ Icc (-(δ₀ / 2)) (δ₀ / 2)) := by
    ext x
    refine ⟨fun ⟨hxN, hxd⟩ ↦ ⟨(tubularProj hn hΩ₀ x, tubularSignedDist hn hΩ₀ x),
        ⟨tubularProj_mem_frontier hn hΩ₀ hxN, abs_le.mp hxd⟩,
        (eq_tubularProj_add_smul hn hΩ₀ hxN).symm⟩, ?_⟩
    rintro ⟨⟨z, s⟩, ⟨hz, hs⟩, rfl⟩
    have hsIoo : s ∈ Ioo (-δ₀) δ₀ := ⟨by linarith [hs.1], by linarith [hs.2]⟩
    refine ⟨(mem_tubularCollar_iff hn hΩ₀).mpr ⟨z, hz, s, hsIoo, rfl⟩, ?_⟩
    rw [tubularSignedDist_add_smul hn hΩ₀ hz hsIoo]
    exact abs_le.mpr hs
  rw [heq]
  exact ((hΩ₀.isC1Domain hn).isCompact_frontier.prod isCompact_Icc).image_of_continuousOn hΘ_cont

private def normalGraphMap {n : ℕ} (hn : 2 ≤ n)
    {Ω₀ : Set (EuclideanSpace ℝ (Fin n))} (hΩ₀ : IsSmoothConnectedDomain Ω₀)
    {α : ℝ≥0} (ρ : BoundaryCkAlphaSpace 2 α Ω₀)
    (x : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin n) := by
  classical
  exact if x ∈ tubularCollar hn hΩ₀ then
    tubularProj hn hΩ₀ x + (tubularSignedDist hn hΩ₀ x +
      normalCutoff hn hΩ₀ (tubularSignedDist hn hΩ₀ x) *
        boundaryEval hΩ₀.isBounded ρ (tubularProj hn hΩ₀ x)) •
      c1OutwardNormal (by omega) Ω₀ (tubularProj hn hΩ₀ x)
  else x

private lemma normalGraphMap_of_mem_tubularCollar {n : ℕ} (hn : 2 ≤ n)
    {Ω₀ : Set (EuclideanSpace ℝ (Fin n))} (hΩ₀ : IsSmoothConnectedDomain Ω₀)
    {α : ℝ≥0} (ρ : BoundaryCkAlphaSpace 2 α Ω₀)
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ tubularCollar hn hΩ₀) :
    normalGraphMap hn hΩ₀ ρ x =
      tubularProj hn hΩ₀ x + (tubularSignedDist hn hΩ₀ x +
        normalCutoff hn hΩ₀ (tubularSignedDist hn hΩ₀ x) *
          boundaryEval hΩ₀.isBounded ρ (tubularProj hn hΩ₀ x)) •
        c1OutwardNormal (by omega) Ω₀ (tubularProj hn hΩ₀ x) := by
  classical
  simp [normalGraphMap, hx]

private lemma normalGraphMap_of_mem_frontier {n : ℕ} (hn : 2 ≤ n)
    {Ω₀ : Set (EuclideanSpace ℝ (Fin n))} (hΩ₀ : IsSmoothConnectedDomain Ω₀)
    {α : ℝ≥0} (ρ : BoundaryCkAlphaSpace 2 α Ω₀)
    {z : EuclideanSpace ℝ (Fin n)} (hz : z ∈ frontier Ω₀) :
    normalGraphMap hn hΩ₀ ρ z =
      z + boundaryEval hΩ₀.isBounded ρ z • c1OutwardNormal (by omega) Ω₀ z := by
  have hδ := tubularCollarRadius_pos hn hΩ₀
  rw [normalGraphMap_of_mem_tubularCollar hn hΩ₀ ρ (frontier_subset_tubularCollar hn hΩ₀ hz),
    tubularProj_of_mem_frontier hn hΩ₀ hz, tubularSignedDist_of_mem_frontier hn hΩ₀ hz,
    normalCutoff_eq_one hn hΩ₀ (by simp only [abs_zero]; positivity), zero_add, one_mul]

private lemma normalGraphMap_of_notMem_halfCollar {n : ℕ} (hn : 2 ≤ n)
    {Ω₀ : Set (EuclideanSpace ℝ (Fin n))} (hΩ₀ : IsSmoothConnectedDomain Ω₀)
    {α : ℝ≥0} (ρ : BoundaryCkAlphaSpace 2 α Ω₀) {x : EuclideanSpace ℝ (Fin n)}
    (hx : x ∉ {y ∈ tubularCollar hn hΩ₀ |
      |tubularSignedDist hn hΩ₀ y| ≤ tubularCollarRadius hn hΩ₀ / 2}) :
    normalGraphMap hn hΩ₀ ρ x = x := by
  classical
  by_cases hxN : x ∈ tubularCollar hn hΩ₀
  · rw [normalGraphMap_of_mem_tubularCollar hn hΩ₀ ρ hxN,
      fiberShift_eq_self hn hΩ₀ _ (lt_of_not_ge fun h ↦ hx ⟨hxN, h⟩).le,
      ← eq_tubularProj_add_smul hn hΩ₀ hxN]
  · simp [normalGraphMap, hxN]

private lemma continuous_normalGraphMap {n : ℕ} (hn : 2 ≤ n)
    {Ω₀ : Set (EuclideanSpace ℝ (Fin n))} (hΩ₀ : IsSmoothConnectedDomain Ω₀)
    {α : ℝ≥0} (ρ : BoundaryCkAlphaSpace 2 α Ω₀) :
    Continuous (normalGraphMap hn hΩ₀ ρ) := by
  let N := tubularCollar hn hΩ₀
  let Khalf := {x ∈ N | |tubularSignedDist hn hΩ₀ x| ≤ tubularCollarRadius hn hΩ₀ / 2}
  have hN_cont : ContinuousOn (normalGraphMap hn hΩ₀ ρ) N := by
    refine ContinuousOn.congr ?_ (fun x hx ↦ normalGraphMap_of_mem_tubularCollar hn hΩ₀ ρ hx)
    have hP := (contDiffOn_tubularProj hn hΩ₀).continuousOn
    have hd := (contDiffOn_tubularSignedDist hn hΩ₀).continuousOn
    exact hP.add ((hd.add (((normalCutoff_contDiff hn hΩ₀).continuous.comp_continuousOn hd).mul
      ((continuousOn_boundaryEval hΩ₀.isBounded ρ).comp hP
        fun x hx ↦ tubularProj_mem_frontier hn hΩ₀ hx))).smul
      ((continuousOn_c1OutwardNormal (hΩ₀.isC1Domain hn)).comp hP
        fun x hx ↦ tubularProj_mem_frontier hn hΩ₀ hx))
  have hKc_cont : ContinuousOn (normalGraphMap hn hΩ₀ ρ) Khalfᶜ :=
    continuousOn_id.congr fun x hx ↦ normalGraphMap_of_notMem_halfCollar hn hΩ₀ ρ hx
  refine continuous_iff_continuousAt.mpr fun x ↦ ?_
  by_cases hxN : x ∈ N
  · exact hN_cont.continuousAt ((isOpen_tubularCollar hn hΩ₀).mem_nhds hxN)
  · exact hKc_cont.continuousAt
      ((isCompact_halfCollar hn hΩ₀).isClosed.isOpen_compl.mem_nhds fun h ↦ hxN h.1)

private lemma normalGraphMap_tubular_coords {n : ℕ} (hn : 2 ≤ n)
    {Ω₀ : Set (EuclideanSpace ℝ (Fin n))} (hΩ₀ : IsSmoothConnectedDomain Ω₀)
    {α : ℝ≥0} {ρ : BoundaryCkAlphaSpace 2 α Ω₀}
    (hρ : boundaryC1Norm Ω₀ ρ ≤ normalGraphThreshold hn hΩ₀)
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ tubularCollar hn hΩ₀) :
    normalGraphMap hn hΩ₀ ρ x ∈ tubularCollar hn hΩ₀ ∧
      tubularProj hn hΩ₀ (normalGraphMap hn hΩ₀ ρ x) = tubularProj hn hΩ₀ x ∧
      tubularSignedDist hn hΩ₀ (normalGraphMap hn hΩ₀ ρ x) =
        tubularSignedDist hn hΩ₀ x +
          normalCutoff hn hΩ₀ (tubularSignedDist hn hΩ₀ x) *
            boundaryEval hΩ₀.isBounded ρ (tubularProj hn hΩ₀ x) := by
  have hz := tubularProj_mem_frontier hn hΩ₀ hx
  have hs' := fiberShift_mem_Ioo hn hΩ₀
    (abs_boundaryEval_le_threshold hn hΩ₀ hρ (tubularProj hn hΩ₀ x)).2
    (tubularSignedDist_mem_Ioo hn hΩ₀ hx)
  rw [normalGraphMap_of_mem_tubularCollar hn hΩ₀ ρ hx]
  exact ⟨(mem_tubularCollar_iff hn hΩ₀).mpr ⟨_, hz, _, hs', rfl⟩,
    tubularProj_add_smul hn hΩ₀ hz hs', tubularSignedDist_add_smul hn hΩ₀ hz hs'⟩

private lemma normalGraphMap_bijective {n : ℕ} (hn : 2 ≤ n)
    {Ω₀ : Set (EuclideanSpace ℝ (Fin n))} (hΩ₀ : IsSmoothConnectedDomain Ω₀)
    {α : ℝ≥0} {ρ : BoundaryCkAlphaSpace 2 α Ω₀}
    (hρ : boundaryC1Norm Ω₀ ρ ≤ normalGraphThreshold hn hΩ₀) :
    Function.Bijective (normalGraphMap hn hΩ₀ ρ) := by
  refine ⟨fun x₁ x₂ heq ↦ ?_, fun y ↦ ?_⟩
  · by_cases h1 : x₁ ∈ tubularCollar hn hΩ₀ <;> by_cases h2 : x₂ ∈ tubularCollar hn hΩ₀
    · have hc1 := normalGraphMap_tubular_coords hn hΩ₀ hρ h1
      have hc2 := normalGraphMap_tubular_coords hn hΩ₀ hρ h2
      have hP : tubularProj hn hΩ₀ x₁ = tubularProj hn hΩ₀ x₂ := by rw [← hc1.2.1, ← hc2.2.1, heq]
      have hd : tubularSignedDist hn hΩ₀ x₁ +
            normalCutoff hn hΩ₀ (tubularSignedDist hn hΩ₀ x₁) *
              boundaryEval hΩ₀.isBounded ρ (tubularProj hn hΩ₀ x₁) =
          tubularSignedDist hn hΩ₀ x₂ +
            normalCutoff hn hΩ₀ (tubularSignedDist hn hΩ₀ x₂) *
              boundaryEval hΩ₀.isBounded ρ (tubularProj hn hΩ₀ x₁) := by
        rw [← hc1.2.2, hP, ← hc2.2.2, heq]
      have hdeq := (fiberShift_strictMono hn hΩ₀
        (abs_boundaryEval_le_threshold hn hΩ₀ hρ (tubularProj hn hΩ₀ x₁)).2).injective hd
      rw [eq_tubularProj_add_smul hn hΩ₀ h1, eq_tubularProj_add_smul hn hΩ₀ h2, hP, hdeq]
    · have hmem : normalGraphMap hn hΩ₀ ρ x₂ ∈ tubularCollar hn hΩ₀ :=
        heq ▸ (normalGraphMap_tubular_coords hn hΩ₀ hρ h1).1
      exact absurd (normalGraphMap_of_notMem_halfCollar hn hΩ₀ ρ (fun h ↦ h2 h.1) ▸ hmem) h2
    · have hmem : normalGraphMap hn hΩ₀ ρ x₁ ∈ tubularCollar hn hΩ₀ :=
        heq.symm ▸ (normalGraphMap_tubular_coords hn hΩ₀ hρ h2).1
      exact absurd (normalGraphMap_of_notMem_halfCollar hn hΩ₀ ρ (fun h ↦ h1 h.1) ▸ hmem) h1
    · rw [← normalGraphMap_of_notMem_halfCollar hn hΩ₀ ρ fun h ↦ h1 h.1,
        ← normalGraphMap_of_notMem_halfCollar hn hΩ₀ ρ fun h ↦ h2 h.1, heq]
  · by_cases hy : y ∈ tubularCollar hn hΩ₀
    · obtain ⟨s, hs, hst⟩ := fiberShift_surj_Ioo hn hΩ₀
        (boundaryEval hΩ₀.isBounded ρ (tubularProj hn hΩ₀ y))
        (tubularSignedDist_mem_Ioo hn hΩ₀ hy)
      let z := tubularProj hn hΩ₀ y
      have hz := tubularProj_mem_frontier hn hΩ₀ hy
      refine ⟨z + s • c1OutwardNormal (by omega) Ω₀ z, ?_⟩
      rw [normalGraphMap_of_mem_tubularCollar hn hΩ₀ ρ
          ((mem_tubularCollar_iff hn hΩ₀).mpr ⟨z, hz, s, hs, rfl⟩),
        tubularProj_add_smul hn hΩ₀ hz hs, tubularSignedDist_add_smul hn hΩ₀ hz hs, hst]
      exact (eq_tubularProj_add_smul hn hΩ₀ hy).symm
    · exact ⟨y, normalGraphMap_of_notMem_halfCollar hn hΩ₀ ρ fun h ↦ hy h.1⟩

private def normalGraphHomeomorph {n : ℕ} (hn : 2 ≤ n)
    {Ω₀ : Set (EuclideanSpace ℝ (Fin n))} (hΩ₀ : IsSmoothConnectedDomain Ω₀)
    {α : ℝ≥0} {ρ : BoundaryCkAlphaSpace 2 α Ω₀}
    (hρ : boundaryC1Norm Ω₀ ρ ≤ normalGraphThreshold hn hΩ₀) :
    EuclideanSpace ℝ (Fin n) ≃ₜ EuclideanSpace ℝ (Fin n) :=
  let e := Equiv.ofBijective (normalGraphMap hn hΩ₀ ρ) (normalGraphMap_bijective hn hΩ₀ hρ)
  let Khalf : Set (EuclideanSpace ℝ (Fin n)) :=
    {x ∈ tubularCollar hn hΩ₀ |
      |tubularSignedDist hn hΩ₀ x| ≤ tubularCollarRadius hn hΩ₀ / 2}
  have hK_cmp : IsCompact Khalf := isCompact_halfCollar hn hΩ₀
  let R : ℝ := max ((hK_cmp.isBounded.subset_ball 0).choose) 1
  have hK_ball : Khalf ⊆ ball 0 R :=
    (hK_cmp.isBounded.subset_ball 0).choose_spec.trans (ball_subset_ball (le_max_left _ _))
  have hmap_K : ∀ x, e x ∈ Khalf ↔ x ∈ Khalf := fun x ↦ by
    by_cases hxK : x ∈ Khalf
    · have hc := normalGraphMap_tubular_coords hn hΩ₀ hρ hxK.1
      refine ⟨fun _ ↦ hxK, fun _ ↦ ⟨hc.1, ?_⟩⟩
      change |tubularSignedDist hn hΩ₀ (normalGraphMap hn hΩ₀ ρ x)| ≤ _
      rw [hc.2.2]
      exact (fiberShift_abs_le_iff hn hΩ₀
        (abs_boundaryEval_le_threshold hn hΩ₀ hρ (tubularProj hn hΩ₀ x)).2 _).mpr hxK.2
    · rw [show e x = x from normalGraphMap_of_notMem_halfCollar hn hΩ₀ ρ hxK]
  have hmap_ball : ∀ x, e x ∈ closedBall (0 : EuclideanSpace ℝ (Fin n)) R ↔
      x ∈ closedBall (0 : EuclideanSpace ℝ (Fin n)) R := fun x ↦ by
    by_cases hxK : x ∈ Khalf
    · exact ⟨fun _ ↦ ball_subset_closedBall (hK_ball hxK),
        fun _ ↦ ball_subset_closedBall (hK_ball ((hmap_K x).mpr hxK))⟩
    · rw [show e x = x from normalGraphMap_of_notMem_halfCollar hn hΩ₀ ρ hxK]
  let eB : closedBall (0 : EuclideanSpace ℝ (Fin n)) R ≃
      closedBall (0 : EuclideanSpace ℝ (Fin n)) R :=
    { toFun := fun x ↦ ⟨e x.val, (hmap_ball x.val).mpr x.property⟩
      invFun := fun y ↦ ⟨e.symm y.val, (hmap_ball (e.symm y.val)).mp (by simp)⟩
      left_inv := fun x ↦ Subtype.ext (e.left_inv x.val)
      right_inv := fun y ↦ Subtype.ext (e.right_inv y.val) }
  let _ : CompactSpace (closedBall (0 : EuclideanSpace ℝ (Fin n)) R) :=
    isCompact_iff_compactSpace.mp (isCompact_closedBall 0 R)
  have heB_cont : Continuous (⇑eB) :=
    ((continuous_normalGraphMap hn hΩ₀ ρ).comp continuous_subtypeVal).subtype_mk _
  have hsymm_ball : ContinuousOn e.symm (closedBall 0 R) := by
    rw [continuousOn_iff_continuous_domRestrict]
    exact continuous_subtypeVal.comp heB_cont.continuous_symm_of_equiv_compact_to_t2
  { toEquiv := e
    continuous_toFun := continuous_normalGraphMap hn hΩ₀ ρ
    continuous_invFun := continuous_iff_continuousAt.mpr fun y ↦ by
      by_cases hyK : y ∈ Khalf
      · exact hsymm_ball.continuousAt (closedBall_mem_nhds_of_mem (hK_ball hyK))
      · exact (continuousOn_id.congr fun w hw ↦
          e.symm_apply_eq.mpr
            (normalGraphMap_of_notMem_halfCollar hn hΩ₀ ρ hw).symm).continuousAt
          (hK_cmp.isClosed.isOpen_compl.mem_nhds hyK) }

private lemma normalGraphHomeomorph_apply {n : ℕ} (hn : 2 ≤ n)
    {Ω₀ : Set (EuclideanSpace ℝ (Fin n))} (hΩ₀ : IsSmoothConnectedDomain Ω₀)
    {α : ℝ≥0} {ρ : BoundaryCkAlphaSpace 2 α Ω₀}
    (hρ : boundaryC1Norm Ω₀ ρ ≤ normalGraphThreshold hn hΩ₀)
    (x : EuclideanSpace ℝ (Fin n)) :
    normalGraphHomeomorph hn hΩ₀ hρ x = normalGraphMap hn hΩ₀ ρ x := by
  rfl

private lemma normalGraphHomeomorph_symm_tubular {n : ℕ} (hn : 2 ≤ n)
    {Ω₀ : Set (EuclideanSpace ℝ (Fin n))} (hΩ₀ : IsSmoothConnectedDomain Ω₀)
    {α : ℝ≥0} {ρ : BoundaryCkAlphaSpace 2 α Ω₀}
    (hρ : boundaryC1Norm Ω₀ ρ ≤ normalGraphThreshold hn hΩ₀)
    {y : EuclideanSpace ℝ (Fin n)} (hy : y ∈ tubularCollar hn hΩ₀) :
    let u := (normalGraphHomeomorph hn hΩ₀ hρ).symm y
    u ∈ tubularCollar hn hΩ₀ ∧ tubularProj hn hΩ₀ y = tubularProj hn hΩ₀ u ∧
      (tubularSignedDist hn hΩ₀ u < 0 ↔
        tubularSignedDist hn hΩ₀ y < boundaryEval hΩ₀.isBounded ρ (tubularProj hn hΩ₀ y)) ∧
      (tubularSignedDist hn hΩ₀ u ≤ 0 ↔
        tubularSignedDist hn hΩ₀ y ≤ boundaryEval hΩ₀.isBounded ρ (tubularProj hn hΩ₀ y)) := by
  let Ψ := normalGraphHomeomorph hn hΩ₀ hρ
  have hδ := tubularCollarRadius_pos hn hΩ₀
  let u := Ψ.symm y
  have hy_eq : Ψ u = y := Ψ.apply_symm_apply y
  have hu : u ∈ tubularCollar hn hΩ₀ := by
    by_contra huN
    have hfix : Ψ u = u := normalGraphMap_of_notMem_halfCollar hn hΩ₀ ρ fun h ↦ huN h.1
    have hyu : y = u := hy_eq.symm.trans hfix
    exact huN (hyu ▸ hy)
  have hc := normalGraphMap_tubular_coords hn hΩ₀ hρ hu
  have hPy : tubularProj hn hΩ₀ y = tubularProj hn hΩ₀ u := by
    rw [← hy_eq, normalGraphHomeomorph_apply]; exact hc.2.1
  have hdy : tubularSignedDist hn hΩ₀ y = tubularSignedDist hn hΩ₀ u +
      normalCutoff hn hΩ₀ (tubularSignedDist hn hΩ₀ u) *
        boundaryEval hΩ₀.isBounded ρ (tubularProj hn hΩ₀ u) := by
    rw [← hy_eq, normalGraphHomeomorph_apply]; exact hc.2.2
  have hmono := fiberShift_strictMono hn hΩ₀
    (abs_boundaryEval_le_threshold hn hΩ₀ hρ (tubularProj hn hΩ₀ u)).2
  have h0 : (0 : ℝ) + normalCutoff hn hΩ₀ 0 *
      boundaryEval hΩ₀.isBounded ρ (tubularProj hn hΩ₀ u) =
      boundaryEval hΩ₀.isBounded ρ (tubularProj hn hΩ₀ u) := by
    rw [normalCutoff_eq_one hn hΩ₀ (by simp only [abs_zero]; positivity), zero_add, one_mul]
  have hlt := hmono.lt_iff_lt (a := tubularSignedDist hn hΩ₀ u) (b := 0)
  have hle := hmono.le_iff_le (a := tubularSignedDist hn hΩ₀ u) (b := 0)
  rw [h0] at hlt hle
  refine ⟨hu, hPy, ?_, ?_⟩
  · rw [hPy, hdy]; exact hlt.symm
  · rw [hPy, hdy]; exact hle.symm

private lemma normalGraphHomeomorph_image_domain {n : ℕ} (hn : 2 ≤ n)
    {Ω₀ : Set (EuclideanSpace ℝ (Fin n))} (hΩ₀ : IsSmoothConnectedDomain Ω₀)
    {α : ℝ≥0} {ρ : BoundaryCkAlphaSpace 2 α Ω₀}
    (hρ : boundaryC1Norm Ω₀ ρ ≤ normalGraphThreshold hn hΩ₀) :
    normalGraphHomeomorph hn hΩ₀ hρ '' Ω₀ = normalGraphDomain hn hΩ₀ ρ := by
  let Ψ := normalGraphHomeomorph hn hΩ₀ hρ
  ext y
  rw [Ψ.image_eq_preimage_symm]
  change Ψ.symm y ∈ Ω₀ ↔ y ∈ normalGraphDomain hn hΩ₀ ρ
  by_cases hy : y ∈ tubularCollar hn hΩ₀
  · obtain ⟨hu, _, hlt, _⟩ := normalGraphHomeomorph_symm_tubular hn hΩ₀ hρ hy
    rw [mem_normalGraphDomain_tubularCollar_iff hn hΩ₀ hρ hy,
      mem_domain_iff_tubularSignedDist_neg hn hΩ₀ hu, hlt]
  · have hyK : y ∉ {x ∈ tubularCollar hn hΩ₀ |
        |tubularSignedDist hn hΩ₀ x| ≤ tubularCollarRadius hn hΩ₀ / 2} := fun h ↦ hy h.1
    have hsymm : Ψ.symm y = y :=
      Ψ.symm_apply_eq.mpr (normalGraphMap_of_notMem_halfCollar hn hΩ₀ ρ hyK).symm
    rw [hsymm, normalGraphDomain_def]
    simp [hy, hyK]

private lemma normalGraphHomeomorph_image_frontier {n : ℕ} (hn : 2 ≤ n)
    {Ω₀ : Set (EuclideanSpace ℝ (Fin n))} (hΩ₀ : IsSmoothConnectedDomain Ω₀)
    {α : ℝ≥0} {ρ : BoundaryCkAlphaSpace 2 α Ω₀}
    (hρ : boundaryC1Norm Ω₀ ρ ≤ normalGraphThreshold hn hΩ₀) :
    normalGraphHomeomorph hn hΩ₀ hρ '' frontier Ω₀ =
      normalGraphSurface (by omega) hΩ₀.isBounded ρ := by
  ext y
  rw [mem_normalGraphSurface_iff]
  constructor
  · rintro ⟨z, hz, rfl⟩
    exact ⟨z, hz, (normalGraphHomeomorph_apply hn hΩ₀ hρ z).trans
      (normalGraphMap_of_mem_frontier hn hΩ₀ ρ hz)⟩
  · rintro ⟨z, hz, rfl⟩
    exact ⟨z, hz, (normalGraphHomeomorph_apply hn hΩ₀ hρ z).trans
      (normalGraphMap_of_mem_frontier hn hΩ₀ ρ hz)⟩

/-- Existence of a global ambient homeomorphism `Ψ : ℝⁿ ≃ₜ ℝⁿ` fixing points outside the
half-radius collar `K_{δ₀/2}` and mapping `(Ω₀, frontier Ω₀)` onto
`(normalGraphDomain hn hΩ₀ ρ, normalGraphSurface (by omega) hΩ₀.isBounded ρ)`. -/
theorem homeomorph_normalGraph {n : ℕ} (hn : 2 ≤ n)
    {Ω₀ : Set (EuclideanSpace ℝ (Fin n))} (hΩ₀ : IsSmoothConnectedDomain Ω₀)
    {α : ℝ≥0} (ρ : BoundaryCkAlphaSpace 2 α Ω₀)
    (hρ : boundaryC1Norm Ω₀ ρ ≤ normalGraphThreshold hn hΩ₀) :
    ∃ Ψ : EuclideanSpace ℝ (Fin n) ≃ₜ EuclideanSpace ℝ (Fin n),
      Ψ '' Ω₀ = normalGraphDomain hn hΩ₀ ρ ∧
      Ψ '' frontier Ω₀ = normalGraphSurface (by omega) hΩ₀.isBounded ρ ∧
      (∀ x ∉ {y ∈ tubularCollar hn hΩ₀ |
        |tubularSignedDist hn hΩ₀ y| ≤ tubularCollarRadius hn hΩ₀ / 2}, Ψ x = x) ∧
      (∀ z ∈ frontier Ω₀,
        Ψ z = z + boundaryEval hΩ₀.isBounded ρ z • c1OutwardNormal (by omega) Ω₀ z) :=
  ⟨normalGraphHomeomorph hn hΩ₀ hρ, normalGraphHomeomorph_image_domain hn hΩ₀ hρ,
    normalGraphHomeomorph_image_frontier hn hΩ₀ hρ,
    fun _ hx ↦ normalGraphMap_of_notMem_halfCollar hn hΩ₀ ρ hx,
    fun _ hz ↦ normalGraphMap_of_mem_frontier hn hΩ₀ ρ hz⟩

/-- Every admissible normal-graph domain `normalGraphDomain hn hΩ₀ ρ` is open. -/
theorem isOpen_normalGraphDomain {n : ℕ} (hn : 2 ≤ n)
    {Ω₀ : Set (EuclideanSpace ℝ (Fin n))} (hΩ₀ : IsSmoothConnectedDomain Ω₀)
    {α : ℝ≥0} (ρ : BoundaryCkAlphaSpace 2 α Ω₀)
    (hρ : boundaryC1Norm Ω₀ ρ ≤ normalGraphThreshold hn hΩ₀) :
    IsOpen (normalGraphDomain hn hΩ₀ ρ) := by
  rw [← normalGraphHomeomorph_image_domain hn hΩ₀ hρ]
  exact (normalGraphHomeomorph hn hΩ₀ hρ).isOpenMap _ hΩ₀.isOpen

/-- Every admissible normal-graph domain `normalGraphDomain hn hΩ₀ ρ` is bounded. -/
theorem isBounded_normalGraphDomain {n : ℕ} (hn : 2 ≤ n)
    {Ω₀ : Set (EuclideanSpace ℝ (Fin n))} (hΩ₀ : IsSmoothConnectedDomain Ω₀)
    {α : ℝ≥0} (ρ : BoundaryCkAlphaSpace 2 α Ω₀)
    (hρ : boundaryC1Norm Ω₀ ρ ≤ normalGraphThreshold hn hΩ₀) :
    Bornology.IsBounded (normalGraphDomain hn hΩ₀ ρ) := by
  have hsub : normalGraphDomain hn hΩ₀ ρ ⊆
      Ω₀ ∪ {x ∈ tubularCollar hn hΩ₀ |
        |tubularSignedDist hn hΩ₀ x| ≤ tubularCollarRadius hn hΩ₀ / 2} := by
    rw [normalGraphDomain_def]
    rintro x (hx | hx)
    · exact Or.inl hx.1
    · by_cases hxK : |tubularSignedDist hn hΩ₀ x| ≤ tubularCollarRadius hn hΩ₀ / 2
      · exact Or.inr ⟨hx.1, hxK⟩
      · have hgt := lt_of_not_ge hxK
        have hbd := (abs_boundaryEval_le_threshold hn hΩ₀ hρ (tubularProj hn hΩ₀ x)).1
        have hd_lt : tubularSignedDist hn hΩ₀ x < tubularCollarRadius hn hΩ₀ / 8 :=
          lt_of_lt_of_le hx.2 (abs_le.mp hbd).2
        have hd_neg : tubularSignedDist hn hΩ₀ x < 0 := by
          rcases le_or_gt 0 (tubularSignedDist hn hΩ₀ x) with hnn | hneg
          · rw [abs_of_nonneg hnn] at hgt; linarith [tubularCollarRadius_pos hn hΩ₀]
          · exact hneg
        exact Or.inl ((mem_domain_iff_tubularSignedDist_neg hn hΩ₀ hx.1).mpr hd_neg)
  exact (hΩ₀.isBounded.union (isCompact_halfCollar hn hΩ₀).isBounded).subset hsub

/-- Every admissible normal-graph domain `normalGraphDomain hn hΩ₀ ρ` is nonempty. -/
theorem nonempty_normalGraphDomain {n : ℕ} (hn : 2 ≤ n)
    {Ω₀ : Set (EuclideanSpace ℝ (Fin n))} (hΩ₀ : IsSmoothConnectedDomain Ω₀)
    {α : ℝ≥0} (ρ : BoundaryCkAlphaSpace 2 α Ω₀)
    (hρ : boundaryC1Norm Ω₀ ρ ≤ normalGraphThreshold hn hΩ₀) :
    (normalGraphDomain hn hΩ₀ ρ).Nonempty := by
  rw [← normalGraphHomeomorph_image_domain hn hΩ₀ hρ]; exact hΩ₀.nonempty.image _

/-- Every admissible normal-graph domain `normalGraphDomain hn hΩ₀ ρ` is connected. -/
theorem isConnected_normalGraphDomain {n : ℕ} (hn : 2 ≤ n)
    {Ω₀ : Set (EuclideanSpace ℝ (Fin n))} (hΩ₀ : IsSmoothConnectedDomain Ω₀)
    {α : ℝ≥0} (ρ : BoundaryCkAlphaSpace 2 α Ω₀)
    (hρ : boundaryC1Norm Ω₀ ρ ≤ normalGraphThreshold hn hΩ₀) :
    IsConnected (normalGraphDomain hn hΩ₀ ρ) := by
  rw [← normalGraphHomeomorph_image_domain hn hΩ₀ hρ]
  exact hΩ₀.isConnected.image _ (normalGraphHomeomorph hn hΩ₀ hρ).continuous.continuousOn

/-- The topological frontier of an admissible normal-graph domain equals `normalGraphSurface`. -/
theorem frontier_normalGraphDomain {n : ℕ} (hn : 2 ≤ n)
    {Ω₀ : Set (EuclideanSpace ℝ (Fin n))} (hΩ₀ : IsSmoothConnectedDomain Ω₀)
    {α : ℝ≥0} (ρ : BoundaryCkAlphaSpace 2 α Ω₀)
    (hρ : boundaryC1Norm Ω₀ ρ ≤ normalGraphThreshold hn hΩ₀) :
    frontier (normalGraphDomain hn hΩ₀ ρ) =
      normalGraphSurface (by omega) hΩ₀.isBounded ρ := by
  rw [← normalGraphHomeomorph_image_domain hn hΩ₀ hρ,
    ← (normalGraphHomeomorph hn hΩ₀ hρ).image_frontier Ω₀]
  exact normalGraphHomeomorph_image_frontier hn hΩ₀ hρ

/-- Within the tubular collar, membership in `closure (normalGraphDomain hn hΩ₀ ρ)` is
characterized by `d x ≤ ρ (P x)`. -/
theorem mem_closure_normalGraphDomain_tubularCollar_iff {n : ℕ} (hn : 2 ≤ n)
    {Ω₀ : Set (EuclideanSpace ℝ (Fin n))} (hΩ₀ : IsSmoothConnectedDomain Ω₀)
    {α : ℝ≥0} {ρ : BoundaryCkAlphaSpace 2 α Ω₀}
    (hρ : boundaryC1Norm Ω₀ ρ ≤ normalGraphThreshold hn hΩ₀)
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ tubularCollar hn hΩ₀) :
    x ∈ closure (normalGraphDomain hn hΩ₀ ρ) ↔
      tubularSignedDist hn hΩ₀ x ≤ boundaryEval hΩ₀.isBounded ρ (tubularProj hn hΩ₀ x) := by
  let Ψ := normalGraphHomeomorph hn hΩ₀ hρ
  rw [← normalGraphHomeomorph_image_domain hn hΩ₀ hρ, ← Ψ.image_closure Ω₀,
    Ψ.image_eq_preimage_symm]
  obtain ⟨hu, _, _, hle⟩ := normalGraphHomeomorph_symm_tubular hn hΩ₀ hρ hx
  have hu_cl : Ψ.symm x ∈ closure Ω₀ ↔ tubularSignedDist hn hΩ₀ (Ψ.symm x) ≤ 0 := by
    simpa [not_lt] using not_congr (mem_compl_closure_iff_tubularSignedDist_pos hn hΩ₀ hu)
  exact hu_cl.trans hle

end Homeomorphism

/-! ### `C^{2,α}` Regularity and Outward Normal Transversality -/

section C2AlphaAndNormal

private lemma exists_defining_ball_normalGraph {n : ℕ} (hn : 2 ≤ n)
    {Ω₀ : Set (EuclideanSpace ℝ (Fin n))} (hΩ₀ : IsSmoothConnectedDomain Ω₀)
    {α : ℝ≥0} {ρ : BoundaryCkAlphaSpace 2 α Ω₀}
    (hρ : boundaryC1Norm Ω₀ ρ ≤ normalGraphThreshold hn hΩ₀)
    {z₀ : EuclideanSpace ℝ (Fin n)} (hz₀ : z₀ ∈ frontier Ω₀) :
    let y₀ := z₀ + boundaryEval hΩ₀.isBounded ρ z₀ • c1OutwardNormal (by omega) Ω₀ z₀
    ∃ (f : DomainCkHolderSpace 2 α (domainBoundingOpen Ω₀) ℝ) (r₀ : ℝ),
      boundaryQuotientMk f = ρ ∧ 0 < r₀ ∧ closedBall y₀ r₀ ⊆ tubularCollar hn hΩ₀ ∧
      ContDiffOn ℝ 2 (fun x ↦ f.toAmbientFun (tubularProj hn hΩ₀ x) - tubularSignedDist hn hΩ₀ x)
        (tubularCollar hn hΩ₀) ∧
      (∀ x ∈ ball y₀ r₀, x ∈ normalGraphDomain hn hΩ₀ ρ ↔
        0 < f.toAmbientFun (tubularProj hn hΩ₀ x) - tubularSignedDist hn hΩ₀ x) ∧
      fderiv ℝ (fun x ↦ f.toAmbientFun (tubularProj hn hΩ₀ x) - tubularSignedDist hn hΩ₀ x) y₀
        (-(c1OutwardNormal (by omega) Ω₀ z₀)) = 1 := by
  let y₀ := z₀ + boundaryEval hΩ₀.isBounded ρ z₀ • c1OutwardNormal (by omega) Ω₀ z₀
  obtain ⟨f, rfl⟩ := exists_boundaryQuotientMk_rep ρ
  have hs₀_bd := (abs_boundaryEval_le_threshold hn hΩ₀ hρ z₀).1
  have hδ := tubularCollarRadius_pos hn hΩ₀
  have hs₀_Ioo : boundaryEval hΩ₀.isBounded (boundaryQuotientMk f) z₀ ∈
      Ioo (-(tubularCollarRadius hn hΩ₀)) (tubularCollarRadius hn hΩ₀) := by
    rcases abs_le.mp hs₀_bd with ⟨h1, h2⟩; exact ⟨by linarith, by linarith⟩
  have hy₀N : y₀ ∈ tubularCollar hn hΩ₀ :=
    (mem_tubularCollar_iff hn hΩ₀).mpr
      ⟨z₀, hz₀, boundaryEval hΩ₀.isBounded (boundaryQuotientMk f) z₀, hs₀_Ioo, rfl⟩
  obtain ⟨r₁, hr₁, hr₁_sub⟩ := Metric.isOpen_iff.mp (isOpen_tubularCollar hn hΩ₀) y₀ hy₀N
  let r₀ : ℝ := r₁ / 2
  have hcl_sub : closedBall y₀ r₀ ⊆ tubularCollar hn hΩ₀ :=
    (closedBall_subset_ball (half_lt_self hr₁)).trans hr₁_sub
  let h : EuclideanSpace ℝ (Fin n) → ℝ := fun x ↦
    f.toAmbientFun (tubularProj hn hΩ₀ x) - tubularSignedDist hn hΩ₀ x
  have hP_maps : MapsTo (tubularProj hn hΩ₀) (tubularCollar hn hΩ₀)
      (domainBoundingOpen Ω₀ : Set (EuclideanSpace ℝ (Fin n))) := fun x hx ↦
    frontier_subset_domainBoundingOpen hΩ₀.isBounded (tubularProj_mem_frontier hn hΩ₀ hx)
  have hh_cd : ContDiffOn ℝ 2 h (tubularCollar hn hΩ₀) :=
    (f.contDiffOn.comp ((contDiffOn_tubularProj hn hΩ₀).of_le (by simp)) hP_maps).sub
      ((contDiffOn_tubularSignedDist hn hΩ₀).of_le (by simp))
  have hh_mem : ∀ x ∈ ball y₀ r₀, x ∈ normalGraphDomain hn hΩ₀ (boundaryQuotientMk f) ↔
      0 < h x := fun x hx ↦ by
    have hxN : x ∈ tubularCollar hn hΩ₀ := hcl_sub (ball_subset_closedBall hx)
    dsimp only [h]
    rw [mem_normalGraphDomain_tubularCollar_iff hn hΩ₀ hρ hxN,
      ← boundaryEval_mk_eq_toAmbientFun hΩ₀.isBounded f (tubularProj_mem_frontier hn hΩ₀ hxN)]
    exact sub_pos.symm
  have hderiv : fderiv ℝ h y₀ (-(c1OutwardNormal (by omega) Ω₀ z₀)) = 1 := by
    let s₀ := boundaryEval hΩ₀.isBounded (boundaryQuotientMk f) z₀
    let ν₀ := c1OutwardNormal (by omega) Ω₀ z₀
    let γ : ℝ → EuclideanSpace ℝ (Fin n) := fun t ↦ z₀ + (s₀ + t) • ν₀
    have hγ_deriv : HasDerivAt γ ν₀ 0 := by
      have h1 : HasDerivAt (fun t : ℝ ↦ s₀ + t) 1 0 := by
        simpa using (hasDerivAt_id (0 : ℝ)).const_add s₀
      simpa [γ] using (h1.smul_const ν₀).const_add z₀
    have hev_t : ∀ᶠ t : ℝ in 𝓝 0, s₀ + t ∈ Ioo (-(tubularCollarRadius hn hΩ₀))
        (tubularCollarRadius hn hΩ₀) := by
      filter_upwards [Metric.ball_mem_nhds (0 : ℝ)
        (by positivity : 0 < tubularCollarRadius hn hΩ₀ / 2)] with t ht
      rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_lt] at ht
      rcases abs_le.mp hs₀_bd with ⟨h1, h2⟩; exact ⟨by linarith, by linarith⟩
    have hev_h : (fun t : ℝ ↦ h (γ t)) =ᶠ[𝓝 0] fun t ↦ f.toAmbientFun z₀ - (s₀ + t) := by
      filter_upwards [hev_t] with t ht
      dsimp only [h, γ]
      rw [tubularProj_add_smul hn hΩ₀ hz₀ ht, tubularSignedDist_add_smul hn hΩ₀ hz₀ ht]
    have hh_diff : DifferentiableAt ℝ h y₀ :=
      (hh_cd.contDiffAt ((isOpen_tubularCollar hn hΩ₀).mem_nhds hy₀N)).differentiableAt
        (by norm_num)
    have hcomp : HasDerivAt (fun t : ℝ ↦ h (γ t)) (fderiv ℝ h y₀ ν₀) 0 :=
      (show HasFDerivAt h (fderiv ℝ h y₀) (γ 0) from by
        simpa [γ, y₀, s₀, ν₀] using hh_diff.hasFDerivAt).comp_hasDerivAt 0 hγ_deriv
    have hlin : HasDerivAt (fun t : ℝ ↦ f.toAmbientFun z₀ - (s₀ + t)) (-1) 0 :=
      (((hasDerivAt_id (0 : ℝ)).const_add s₀).const_sub (f.toAmbientFun z₀)).congr_deriv (by ring)
    have hfν : fderiv ℝ h y₀ ν₀ = -1 := (hcomp.congr_of_eventuallyEq hev_h.symm).unique hlin
    rw [map_neg, hfν, neg_neg]
  exact ⟨f, r₀, rfl, half_pos hr₁, hcl_sub, hh_cd, hh_mem, hderiv⟩

private lemma holderOnWith_iteratedFDeriv_two_comp_proj {n : ℕ} (hn : 2 ≤ n)
    {Ω₀ : Set (EuclideanSpace ℝ (Fin n))} (hΩ₀ : IsSmoothConnectedDomain Ω₀)
    {α : ℝ≥0} (hα1 : α ≤ 1)
    (f : DomainCkHolderSpace 2 α (domainBoundingOpen Ω₀) ℝ)
    {y₀ : EuclideanSpace ℝ (Fin n)} {r₀ : ℝ}
    (hcl : closedBall y₀ r₀ ⊆ tubularCollar hn hΩ₀) :
    ∃ K : ℝ≥0, HolderOnWith K α
      (fderiv ℝ (fderiv ℝ (fun x ↦ f.toAmbientFun (tubularProj hn hΩ₀ x)))) (ball y₀ r₀) := by
  let E := EuclideanSpace ℝ (Fin n)
  let P := tubularProj hn hΩ₀
  let g := f.toAmbientFun
  let U₀ : Set E := domainBoundingOpen Ω₀
  have hP_cd : ContDiffOn ℝ ∞ P (tubularCollar hn hΩ₀) := contDiffOn_tubularProj hn hΩ₀
  have hP_maps : MapsTo P (ball y₀ r₀) U₀ := fun x hx ↦
    frontier_subset_domainBoundingOpen hΩ₀.isBounded
      (tubularProj_mem_frontier hn hΩ₀ (hcl (ball_subset_closedBall hx)))
  have hDP_cd2 : ContDiffOn ℝ 2 (fderiv ℝ P) (tubularCollar hn hΩ₀) :=
    hP_cd.fderiv_of_isOpen (isOpen_tubularCollar hn hΩ₀) (by simp)
  obtain ⟨_, LP, -, hP_lip⟩ := PaperLib.exists_bound_and_lipschitzOnWith_ball
    (isOpen_tubularCollar hn hΩ₀) (hP_cd.of_le (by simp)) hcl
  obtain ⟨MB, _, hDP_bd, hDP_lip⟩ := PaperLib.exists_bound_and_lipschitzOnWith_ball
    (isOpen_tubularCollar hn hΩ₀) (hDP_cd2.of_le (by norm_num)) hcl
  obtain ⟨MQ, _, hD2P_bd, hD2P_lip⟩ := PaperLib.exists_bound_and_lipschitzOnWith_ball
    (isOpen_tubularCollar hn hΩ₀)
    (hDP_cd2.fderiv_of_isOpen (isOpen_tubularCollar hn hΩ₀) (by norm_num)) hcl
  obtain ⟨KB, hDP_hol⟩ := PaperLib.holderOnWith_ball_of_lipschitzOnWith hDP_lip hα1
  obtain ⟨KQ, hD2P_hol⟩ := PaperLib.holderOnWith_ball_of_lipschitzOnWith hD2P_lip hα1
  have hg_cd : ContDiffOn ℝ 2 g U₀ := f.contDiffOn
  have hg_cd1 := hg_cd.fderiv_of_isOpen (domainBoundingOpen Ω₀).isOpen (m := 1) (by norm_num)
  have hDg_bd : ∀ z ∈ U₀, ‖fderiv ℝ g z‖ ≤ ‖f‖ := fun z hz ↦ by
    rw [← norm_iteratedFDeriv_one (𝕜 := ℝ)]
    exact f.norm_iteratedFDeriv_apply_le (i := 1) (by omega) hz
  have hD2g_bd : ∀ z ∈ U₀, ‖fderiv ℝ (fderiv ℝ g) z‖ ≤ ‖f‖ := fun z hz ↦ by
    rw [← norm_iteratedFDeriv_one (𝕜 := ℝ), norm_iteratedFDeriv_fderiv]
    exact f.norm_iteratedFDeriv_apply_le (i := 2) (by omega) hz
  have hDg_lip : LipschitzOnWith ‖f‖₊ (fderiv ℝ g) U₀ :=
    Convex.lipschitzOnWith_of_nnNorm_fderiv_le
      (fun z hz ↦ (hg_cd1.contDiffAt ((domainBoundingOpen Ω₀).isOpen.mem_nhds hz)).differentiableAt
        one_ne_zero)
      (fun z hz ↦ by rw [← NNReal.coe_le_coe, coe_nnNorm]; exact hD2g_bd z hz)
      (domainBoundingOpen_convex Ω₀)
  obtain ⟨KM, hDg_comp_hol⟩ :=
    PaperLib.holderOnWith_ball_of_lipschitzOnWith (hDg_lip.comp hP_lip hP_maps) hα1
  have hD2g_comp_hol : HolderOnWith (‖f‖₊ * LP ^ (α : ℝ)) α
      (fun x ↦ fderiv ℝ (fderiv ℝ g) (P x)) (ball y₀ r₀) :=
    PaperLib.holderOnWith_comp_of_lipschitzOnWith
      ((TauCeti.holderOnWith_fderiv_fderiv_iff_iteratedFDeriv_two g).mpr
        f.holderOnWith_iteratedFDeriv) hP_lip hP_maps
  refine PaperLib.holderOnWith_bilin_sum
    (L := fun _ ↦ ContinuousLinearMap.id ℝ ℝ)
    (A := fun x ↦ fderiv ℝ (fderiv ℝ g) (P x)) (B := fun x ↦ fderiv ℝ P x)
    (M := fun x ↦ fderiv ℝ g (P x)) (Q := fun x ↦ fderiv ℝ (fderiv ℝ P) x)
    (KL := 0) (ML := 1) (KA := ‖f‖₊ * LP ^ (α : ℝ)) (MA := ‖f‖₊)
    (KB := KB) (MB := MB) (KM := KM) (MM := ‖f‖₊) (KQ := KQ) (MQ := MQ)
    (fun _ _ _ _ ↦ by simp) (fun _ _ ↦ ContinuousLinearMap.norm_id_le)
    hD2g_comp_hol (fun x hx ↦ hD2g_bd (P x) (hP_maps hx)) hDP_hol hDP_bd
    hDg_comp_hol (fun x hx ↦ hDg_bd (P x) (hP_maps hx)) hD2P_hol hD2P_bd fun x hx v w ↦ ?_
  have hg_at : ContDiffAt ℝ 2 g (P x) :=
    hg_cd.contDiffAt ((domainBoundingOpen Ω₀).isOpen.mem_nhds (hP_maps hx))
  have hP_at : ContDiffAt ℝ 2 P x :=
    (hP_cd.of_le (by norm_num)).contDiffAt
      ((isOpen_tubularCollar hn hΩ₀).mem_nhds (hcl (ball_subset_closedBall hx)))
  simpa [g, P, Function.comp_def] using TauCeti.fderiv_fderiv_comp_apply hg_at hP_at v w

/-- For `α ≤ 1` and `boundaryC1Norm Ω₀ ρ ≤ normalGraphThreshold hn hΩ₀`, the perturbed
normal-graph domain `normalGraphDomain hn hΩ₀ ρ` is a bounded `C^{2,α}` domain. -/
theorem isC2AlphaDomain_normalGraphDomain {n : ℕ} (hn : 2 ≤ n)
    {Ω₀ : Set (EuclideanSpace ℝ (Fin n))} (hΩ₀ : IsSmoothConnectedDomain Ω₀)
    {α : ℝ≥0} (hα1 : α ≤ 1) (ρ : BoundaryCkAlphaSpace 2 α Ω₀)
    (hρ : boundaryC1Norm Ω₀ ρ ≤ normalGraphThreshold hn hΩ₀) :
    IsC2AlphaDomain (by omega) (normalGraphDomain hn hΩ₀ ρ) α := by
  let E := EuclideanSpace ℝ (Fin n)
  refine (isC2AlphaDomain_iff (by omega) (normalGraphDomain hn hΩ₀ ρ) α).mpr
    ⟨isOpen_normalGraphDomain hn hΩ₀ ρ hρ, isBounded_normalGraphDomain hn hΩ₀ ρ hρ,
      nonempty_normalGraphDomain hn hΩ₀ ρ hρ, fun y₀ hy₀ ↦ ?_⟩
  rw [frontier_normalGraphDomain hn hΩ₀ ρ hρ, mem_normalGraphSurface_iff] at hy₀
  obtain ⟨z₀, hz₀, rfl⟩ := hy₀
  let y₀ := z₀ + boundaryEval hΩ₀.isBounded ρ z₀ • c1OutwardNormal (by omega) Ω₀ z₀
  obtain ⟨f, r₀, -, hr₀, hcl, hh_cd, hh_mem, hh_deriv⟩ :=
    exists_defining_ball_normalGraph hn hΩ₀ hρ hz₀
  let h : E → ℝ := fun x ↦ f.toAmbientFun (tubularProj hn hΩ₀ x) - tubularSignedDist hn hΩ₀ x
  obtain ⟨U, V, W, Φ, Ψ, r₁, hU, hW, hy₀U, hU_ball, _, hV_eq, hcl_W, hΦUV, hΨW, hΨVU, hL, hR,
      hΦ_cd, hΨ_cd, hchart, -, u₀, hD2_Φ⟩ :=
    PaperLib.exists_c2_chart_of_defining hn hr₀
      (by rw [norm_neg]; exact norm_c1OutwardNormal (hΩ₀.isC1Domain hn) hz₀)
      (hh_cd.mono (ball_subset_closedBall.trans hcl)) hh_mem hh_deriv
  subst hV_eq
  obtain ⟨K_fP, hfP_hol⟩ := holderOnWith_iteratedFDeriv_two_comp_proj hn hΩ₀ hα1 f hcl
  have hd_cd3 : ContDiffOn ℝ 3 (tubularSignedDist hn hΩ₀) (tubularCollar hn hΩ₀) :=
    (contDiffOn_tubularSignedDist hn hΩ₀).of_le (by norm_num)
  have hD2d_cd1 :=
    (hd_cd3.fderiv_of_isOpen (isOpen_tubularCollar hn hΩ₀) (m := 2) (by norm_num)).fderiv_of_isOpen
      (isOpen_tubularCollar hn hΩ₀) (m := 1) (by norm_num)
  obtain ⟨_, _, -, hD2d_lip⟩ :=
    PaperLib.exists_bound_and_lipschitzOnWith_ball (isOpen_tubularCollar hn hΩ₀) hD2d_cd1 hcl
  obtain ⟨Kd, hd_hol⟩ := PaperLib.holderOnWith_ball_of_lipschitzOnWith hD2d_lip hα1
  let fP : E → ℝ := fun x ↦ f.toAmbientFun (tubularProj hn hΩ₀ x)
  have hfP_cd : ContDiffOn ℝ 2 fP (tubularCollar hn hΩ₀) :=
    f.contDiffOn.comp ((contDiffOn_tubularProj hn hΩ₀).of_le (by simp)) fun y hy ↦
      frontier_subset_domainBoundingOpen hΩ₀.isBounded (tubularProj_mem_frontier hn hΩ₀ hy)
  have hD2h_hol : HolderOnWith (K_fP + Kd) α (fderiv ℝ (fderiv ℝ h)) (ball y₀ r₀) := by
    have hD2h_eq : EqOn (fderiv ℝ (fderiv ℝ h))
        (fderiv ℝ (fderiv ℝ fP) - fderiv ℝ (fderiv ℝ (tubularSignedDist hn hΩ₀)))
        (ball y₀ r₀) := fun x hx ↦ by
      have hxN := hcl (ball_subset_closedBall hx)
      have hfP_at : ContDiffAt ℝ 2 fP x :=
        hfP_cd.contDiffAt ((isOpen_tubularCollar hn hΩ₀).mem_nhds hxN)
      have hd_at : ContDiffAt ℝ 2 (tubularSignedDist hn hΩ₀) x :=
        ((contDiffOn_tubularSignedDist hn hΩ₀).contDiffAt
          ((isOpen_tubularCollar hn hΩ₀).mem_nhds hxN)).of_le (by simp)
      have hev : fderiv ℝ h =ᶠ[𝓝 x] fderiv ℝ fP - fderiv ℝ (tubularSignedDist hn hΩ₀) := by
        filter_upwards [(isOpen_tubularCollar hn hΩ₀).mem_nhds hxN] with y hyN
        exact fderiv_sub
          ((hfP_cd.differentiableOn (by norm_num) y hyN).differentiableAt
            ((isOpen_tubularCollar hn hΩ₀).mem_nhds hyN))
          ((hd_cd3.differentiableOn (by norm_num) y hyN).differentiableAt
            ((isOpen_tubularCollar hn hΩ₀).mem_nhds hyN))
      rw [hev.fderiv_eq, fderiv_sub
        ((hfP_at.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero)
        ((hd_at.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero), Pi.sub_apply]
    have hsub := hfP_hol.sub hd_hol
    intro x hx y hy; rw [hD2h_eq hx, hD2h_eq hy]; exact hsub x hx y hy
  let S_lin : (E →L[ℝ] ℝ) →L[ℝ] (E →L[ℝ] E) :=
    (ContinuousLinearMap.smulRightL ℝ ℝ ℝ E E).flip u₀
  have hD2Φ_hol : HolderOnWith (‖S_lin‖₊ * (K_fP + Kd)) α (fderiv ℝ (fderiv ℝ Φ)) (ball y₀ r₀) := by
    refine HolderOnWith.of_dist_le fun x hx y hy ↦ ?_
    rw [dist_eq_norm, hD2_Φ x hx, hD2_Φ y hy, show S_lin.comp (fderiv ℝ (fderiv ℝ h) x) -
      S_lin.comp (fderiv ℝ (fderiv ℝ h) y) =
      S_lin.comp (fderiv ℝ (fderiv ℝ h) x - fderiv ℝ (fderiv ℝ h) y) by ext; simp]
    have hhol := hD2h_hol.dist_le hx hy
    rw [dist_eq_norm] at hhol
    refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
    exact (mul_le_mul_of_nonneg_left hhol (norm_nonneg S_lin)).trans_eq (by push_cast; ring)
  obtain ⟨K_Ψ, hD2Ψ_hol⟩ := PaperLib.holderOnWith_fderiv2_inverse_ball hα1 hW hU hcl_W hΨW hΨVU
    hL hR hΦ_cd hΨ_cd hD2Φ_hol
  refine ⟨U, ball (Φ y₀) r₁, Φ, Ψ, max (‖S_lin‖₊ * (K_fP + Kd)) K_Ψ, hU, isOpen_ball, hy₀U,
    hΦUV, hΨVU, hL, hR.mono (ball_subset_closedBall.trans hcl_W),
    hΦ_cd.mono hU_ball, hΨ_cd.mono (ball_subset_closedBall.trans hcl_W),
    ((TauCeti.holderOnWith_fderiv_fderiv_iff_iteratedFDeriv_two Φ).mp
      (hD2Φ_hol.mono hU_ball)).mono_const (le_max_left _ _),
    ((TauCeti.holderOnWith_fderiv_fderiv_iff_iteratedFDeriv_two Ψ).mp hD2Ψ_hol).mono_const
      (le_max_right _ _), hchart⟩

/-- At every boundary point `z ∈ frontier Ω₀`, the canonical outward unit normal to `Ω₀` at `z`
and the canonical outward unit normal to `normalGraphDomain hn hΩ₀ ρ` at `z + ρ(z) ν₀(z)` have
strictly positive inner product. -/
theorem inner_c1OutwardNormal_normalGraphDomain_pos {n : ℕ} (hn : 2 ≤ n)
    {Ω₀ : Set (EuclideanSpace ℝ (Fin n))} (hΩ₀ : IsSmoothConnectedDomain Ω₀)
    {α : ℝ≥0} (ρ : BoundaryCkAlphaSpace 2 α Ω₀)
    (hρ : boundaryC1Norm Ω₀ ρ ≤ normalGraphThreshold hn hΩ₀)
    {z : EuclideanSpace ℝ (Fin n)} (hz : z ∈ frontier Ω₀) :
    0 < ⟪c1OutwardNormal (by omega) Ω₀ z,
      c1OutwardNormal (by omega) (normalGraphDomain hn hΩ₀ ρ)
        (z + boundaryEval hΩ₀.isBounded ρ z •
          c1OutwardNormal (by omega) Ω₀ z)⟫_ℝ := by
  let E := EuclideanSpace ℝ (Fin n)
  let y₀ : E := z + boundaryEval hΩ₀.isBounded ρ z • c1OutwardNormal (by omega) Ω₀ z
  have hy₀_fr : y₀ ∈ frontier (normalGraphDomain hn hΩ₀ ρ) := by
    rw [frontier_normalGraphDomain hn hΩ₀ ρ hρ, mem_normalGraphSurface_iff]
    exact ⟨z, hz, rfl⟩
  obtain ⟨f, r₀, -, hr₀, hcl, hh_cd, hh_mem, hh_deriv⟩ :=
    exists_defining_ball_normalGraph hn hΩ₀ hρ hz
  let h : E → ℝ := fun x ↦ f.toAmbientFun (tubularProj hn hΩ₀ x) - tubularSignedDist hn hΩ₀ x
  obtain ⟨U, V, W, Φ, Ψ, r₁, hU, _, hy₀U, hU_ball, _, hV_eq, hcl_W, hΦUV, _, hΨVU, hL, hR,
      hΦ_cd, hΨ_cd, hchart, hΦ0, _⟩ :=
    PaperLib.exists_c2_chart_of_defining hn hr₀
      (by rw [norm_neg]; exact norm_c1OutwardNormal (hΩ₀.isC1Domain hn) hz)
      (hh_cd.mono (ball_subset_closedBall.trans hcl)) hh_mem hh_deriv
  subst hV_eq
  have hν_eq : c1OutwardNormal (by omega) (normalGraphDomain hn hΩ₀ ρ) y₀ =
      -(‖∇ (fun w ↦ Φ w ⟨0, by omega⟩) y₀‖⁻¹ • ∇ (fun w ↦ Φ w ⟨0, by omega⟩) y₀) :=
    c1OutwardNormal_eq_of_chart (isOpen_normalGraphDomain hn hΩ₀ ρ hρ) hU isOpen_ball
      hΦUV hΨVU hL (hR.mono (ball_subset_closedBall.trans hcl_W))
      ((hΦ_cd.mono hU_ball).of_le (by norm_num))
      ((hΨ_cd.mono (ball_subset_closedBall.trans hcl_W)).of_le (by norm_num))
      hchart hy₀U hy₀_fr
  have hcoord : (fun w ↦ Φ w ⟨0, by omega⟩) = h := funext hΦ0
  rw [hν_eq, hcoord, inner_neg_right, real_inner_smul_right, ← mul_neg, real_inner_comm,
    ← inner_neg_right]
  have hinner : ⟪∇ h y₀, -(c1OutwardNormal (by omega) Ω₀ z)⟫_ℝ = 1 := by
    rw [inner_gradient_left]; exact hh_deriv
  have hgrad_ne : ∇ h y₀ ≠ 0 := fun h0 ↦ by
    rw [h0, inner_zero_left] at hinner; exact zero_ne_one hinner
  rw [hinner, mul_one]
  exact inv_pos.mpr (norm_pos_iff.mpr hgrad_ne)

end C2AlphaAndNormal

/-! ### Positive and Negative Unit-Ball Witnesses -/

section Witnesses

/-- Positive witness: at zero displacement, the normal-graph domain over the open unit ball
`ball 0 1 ⊆ ℝⁿ` (`n ≥ 2`) equals `ball 0 1`. -/
theorem normalGraphDomain_unitBall_zero {n : ℕ} (hn : 2 ≤ n) {α : ℝ≥0} :
    normalGraphDomain hn (isSmoothConnectedDomain_unitBall (n := n))
      (0 : BoundaryCkAlphaSpace 2 α (ball (0 : EuclideanSpace ℝ (Fin n)) 1)) =
      ball (0 : EuclideanSpace ℝ (Fin n)) 1 :=
  normalGraphDomain_zero hn isSmoothConnectedDomain_unitBall

/-- Positive witness: every `C¹`-admissible normal-graph perturbation of the open unit ball
`ball 0 1 ⊆ ℝⁿ` (`n ≥ 2`, `α ≤ 1`) is a bounded `C^{2,α}` domain. -/
theorem isC2AlphaDomain_normalGraphDomain_unitBall {n : ℕ} (hn : 2 ≤ n)
    {α : ℝ≥0} (hα1 : α ≤ 1)
    (ρ : BoundaryCkAlphaSpace 2 α (ball (0 : EuclideanSpace ℝ (Fin n)) 1))
    (hρ : boundaryC1Norm (ball (0 : EuclideanSpace ℝ (Fin n)) 1) ρ ≤
      normalGraphThreshold hn isSmoothConnectedDomain_unitBall) :
    IsC2AlphaDomain (by omega)
      (normalGraphDomain hn isSmoothConnectedDomain_unitBall ρ) α :=
  isC2AlphaDomain_normalGraphDomain hn isSmoothConnectedDomain_unitBall hα1 ρ hρ

/-- Negative witness: without the `C¹`-threshold assumption, `frontier (normalGraphDomain ...)`
can fail to equal `normalGraphSurface`. On `ball 0 1 ⊆ ℝⁿ` (`n ≥ 2`), the constant
displacement `ρ ≡ -1` collapses `normalGraphSurface` to `{0}`, while `normalGraphDomain` retains
a nonempty interior ball around `0` whose frontier has positive radius. -/
theorem frontier_normalGraphDomain_unitBall_neg_one_ne {n : ℕ} (hn : 2 ≤ n)
    {α : ℝ≥0} (hα0 : 0 < α) :
    ∃ ρ : BoundaryCkAlphaSpace 2 α (ball (0 : EuclideanSpace ℝ (Fin n)) 1),
      frontier (normalGraphDomain hn isSmoothConnectedDomain_unitBall ρ) ≠
        normalGraphSurface (by omega) isSmoothConnectedDomain_unitBall.isBounded ρ := by
  let Ω₀ := ball (0 : EuclideanSpace ℝ (Fin n)) 1
  let hΩ₀ := isSmoothConnectedDomain_unitBall (n := n)
  let U := domainBoundingOpen Ω₀
  let f : DomainCkHolderSpace 2 α U ℝ :=
    DomainCkHolderSpace.ofContDiffOn (domainBoundingOpen_convex Ω₀) (fun _ ↦ (-1 : ℝ))
      contDiff_const.contDiffOn
      (fun i _ ↦ ⟨1, fun x _ ↦ by
        rcases eq_or_ne i 0 with rfl | hi
        · simp [norm_iteratedFDeriv_zero]
        · simp [iteratedFDeriv_const_of_ne hi]⟩)
      hα0
      (show HolderOnWith (0 : ℝ≥0) α
          (iteratedFDeriv ℝ 2 (fun _ : EuclideanSpace ℝ (Fin n) ↦ (-1 : ℝ))) U from
        HolderOnWith.of_dist_le fun x _ y _ ↦ by
          have h2 : iteratedFDeriv ℝ 2 (fun _ : EuclideanSpace ℝ (Fin n) ↦ (-1 : ℝ)) = 0 := by
            ext z m; simp [iteratedFDeriv_const_of_ne (by decide : (2 : ℕ) ≠ 0)]
          simp [h2])
  let ρ := boundaryQuotientMk f
  have hρ_eval : ∀ z ∈ frontier Ω₀, boundaryEval hΩ₀.isBounded ρ z = -1 := fun z hz ↦ by
    rw [boundaryEval_mk_eq_toAmbientFun hΩ₀.isBounded f hz,
      f.toAmbientFun_of_mem (subset_closure (frontier_subset_domainBoundingOpen hΩ₀.isBounded hz))]
    exact DomainCkHolderSpace.ofContDiffOn_apply_closure (domainBoundingOpen_convex Ω₀)
      (fun _ ↦ (-1 : ℝ)) continuous_const.continuousOn contDiff_const.contDiffOn _ hα0 _
      ⟨z, subset_closure (frontier_subset_domainBoundingOpen hΩ₀.isBounded hz)⟩
  have hsurf : normalGraphSurface (by omega) hΩ₀.isBounded ρ = {0} := by
    ext y
    rw [mem_normalGraphSurface_iff, mem_singleton_iff]
    refine ⟨fun ⟨z, hz, hy⟩ ↦ ?_, fun hy ↦ ?_⟩
    · rw [hy, hρ_eval z hz, c1OutwardNormal_ball (by omega) 0 zero_lt_one hz]; simp
    · let e₀ : EuclideanSpace ℝ (Fin n) := EuclideanSpace.single ⟨0, by omega⟩ 1
      have he₀ : e₀ ∈ frontier Ω₀ := by
        rw [frontier_ball (0 : EuclideanSpace ℝ (Fin n)) one_ne_zero, mem_sphere, dist_zero_right]
        simp [e₀]
      refine ⟨e₀, he₀, ?_⟩
      rw [hy, hρ_eval e₀ he₀, c1OutwardNormal_ball (by omega) 0 zero_lt_one he₀]; simp
  have hδ_le : tubularCollarRadius hn hΩ₀ ≤ 1 := by
    by_contra hgt; push Not at hgt
    have hm1 : (-1 : ℝ) ∈ Ioo (-(tubularCollarRadius hn hΩ₀)) (tubularCollarRadius hn hΩ₀) :=
      ⟨by linarith, by linarith⟩
    let e₀ : EuclideanSpace ℝ (Fin n) := EuclideanSpace.single ⟨0, by omega⟩ 1
    have he₀ : e₀ ∈ frontier Ω₀ := by
      rw [frontier_ball 0 one_ne_zero, mem_sphere, dist_zero_right]; simp [e₀]
    have hme₀ : -e₀ ∈ frontier Ω₀ := by
      rw [frontier_ball 0 one_ne_zero, mem_sphere, dist_zero_right, norm_neg]; simp [e₀]
    have heq : e₀ + (-1 : ℝ) • c1OutwardNormal (by omega) Ω₀ e₀ =
        -e₀ + (-1 : ℝ) • c1OutwardNormal (by omega) Ω₀ (-e₀) := by
      rw [c1OutwardNormal_ball (by omega) 0 zero_lt_one he₀,
        c1OutwardNormal_ball (by omega) 0 zero_lt_one hme₀]; simp
    have hc := congrArg (fun v : EuclideanSpace ℝ (Fin n) ↦ v ⟨0, by omega⟩)
      (tubularCollar_inj hn hΩ₀ he₀ hme₀ hm1 hm1 heq).1
    simp [e₀] at hc; linarith
  let r : ℝ := 1 - tubularCollarRadius hn hΩ₀ / 2
  have hr_pos : 0 < r := by
    have hδ := tubularCollarRadius_pos hn hΩ₀; dsimp only [r]; linarith [hδ_le]
  have hsub_ball : ball (0 : EuclideanSpace ℝ (Fin n)) r ⊆ normalGraphDomain hn hΩ₀ ρ := by
    intro x hx
    rw [mem_ball, dist_zero_right] at hx
    dsimp only [r] at hx
    rw [normalGraphDomain_def]
    left
    refine ⟨?_, ?_⟩
    · rw [mem_ball, dist_zero_right]; linarith [tubularCollarRadius_pos hn hΩ₀]
    · rintro ⟨hxN, hxd⟩
      have hx_eq := eq_tubularProj_add_smul hn hΩ₀ hxN
      have hz_norm : ‖tubularProj hn hΩ₀ x‖ = 1 := by
        have hz := tubularProj_mem_frontier hn hΩ₀ hxN
        rwa [frontier_ball 0 one_ne_zero, mem_sphere, dist_zero_right] at hz
      have hν_eq : c1OutwardNormal (by omega) Ω₀ (tubularProj hn hΩ₀ x) = tubularProj hn hΩ₀ x := by
        rw [c1OutwardNormal_ball (by omega) 0 zero_lt_one (tubularProj_mem_frontier hn hΩ₀ hxN)]
        simp
      have hx_norm : ‖x‖ = |1 + tubularSignedDist hn hΩ₀ x| := by
        conv_lhs => rw [hx_eq, hν_eq]
        rw [show tubularProj hn hΩ₀ x + tubularSignedDist hn hΩ₀ x • tubularProj hn hΩ₀ x =
          (1 + tubularSignedDist hn hΩ₀ x) • tubularProj hn hΩ₀ x by rw [add_smul, one_smul],
          norm_smul, Real.norm_eq_abs, hz_norm, mul_one]
      rw [abs_of_pos (by linarith [(tubularSignedDist_mem_Ioo hn hΩ₀ hxN).1])] at hx_norm
      rcases abs_le.mp hxd with ⟨h1, _⟩; linarith
  refine ⟨ρ, fun heq ↦ ?_⟩
  have hzero_fr : (0 : EuclideanSpace ℝ (Fin n)) ∈ frontier (normalGraphDomain hn hΩ₀ ρ) := by
    rw [heq, hsurf]; exact mem_singleton 0
  exact hzero_fr.2 (interior_maximal hsub_ball isOpen_ball (by simpa [mem_ball] using hr_pos))

end Witnesses

end TauCeti.PDE

end
