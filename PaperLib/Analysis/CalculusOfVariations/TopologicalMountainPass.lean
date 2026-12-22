/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.CalculusOfVariations.MountainPass
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.InnerProductSpace.Calculus

import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.InnerProductSpace.EuclideanDist
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Topology.Connected.LocallyPathConnected

/-!
# Katriel's Topological Mountain Pass Theorem

This module develops asymptotic growth at infinity on topological spaces, differential invexity
and incavity on real normed spaces (Hanson--Mond / Craven--Glover), Katriel's topological
Mountain Pass theorem on proper Banach spaces and open subsets of finite-dimensional spaces, and
classical non-vacuity and sharpness witnesses.

## Main declarations

- `VariationalAnalysis.IncreasingAtInfinity`, `VariationalAnalysis.DecreasingAtInfinity`,
  `VariationalAnalysis.IncreasingAtInfinityOn`, `VariationalAnalysis.DecreasingAtInfinityOn`:
  asymptotic growth at infinity and global/constrained attainment.
- `VariationalAnalysis.IsDiffInvex`, `VariationalAnalysis.IsDiffIncave`,
  `VariationalAnalysis.IsDiffInvexOn`, `VariationalAnalysis.IsDiffIncaveOn`: differential
  invexity and incavity with critical-point, shared-kernel cone, and convexity APIs.
- `VariationalAnalysis.exists_critical_point_minimaxValue_of_increasingAtInfinity`,
  `VariationalAnalysis.katriel_mountain_pass`, `VariationalAnalysis.katriel_mountain_pass_on_open`:
  Katriel's topological Mountain Pass theorems on proper Banach spaces and connected open domains.
- `VariationalAnalysis.boundedInvexWitness`, `VariationalAnalysis.doubleWellWitness`,
  `VariationalAnalysis.expQuadNoCriticalWitness`: bounded non-coercive invex witness, 1D
  double-well Katriel Mountain Pass witness, and planar sharpness witness without growth at
  infinity.

## References

* Vinzenz Thoma, Zebang Shen, Niao He, *On the Connectedness of Sublevel Sets in Invex
  Optimization*, arXiv:2604.12045 (2026) (source licensed under CC BY 4.0).
-/

@[expose] public section

noncomputable section

open Filter Set Topology
open scoped Gradient

namespace VariationalAnalysis

/-! ### Asymptotic growth at infinity -/

section GrowthAtInfinity

section Topological

variable {E : Type*} [TopologicalSpace E]

/-- A function `f : E → ℝ` is *increasing at infinity* if every sublevel is trapped inside a
compact set, i.e., for each `x : E` there exists compact `K` with `f x < f z` outside `K`. -/
def IncreasingAtInfinity (f : E → ℝ) : Prop :=
  ∀ x : E, ∃ K : Set E, IsCompact K ∧ ∀ z ∉ K, f x < f z

/-- Definitional equality for `VariationalAnalysis.IncreasingAtInfinity`. -/
theorem increasingAtInfinity_def (f : E → ℝ) :
    IncreasingAtInfinity f = ∀ x : E, ∃ K : Set E, IsCompact K ∧ ∀ z ∉ K, f x < f z :=
  rfl

/-- Simp characterization of `VariationalAnalysis.IncreasingAtInfinity`. -/
@[simp, grind =]
theorem increasingAtInfinity_iff {f : E → ℝ} :
    IncreasingAtInfinity f ↔ ∀ x : E, ∃ K : Set E, IsCompact K ∧ ∀ z ∉ K, f x < f z :=
  Iff.rfl

/-- A function `f : E → ℝ` is *decreasing at infinity* if `-f` is increasing at infinity. -/
def DecreasingAtInfinity (f : E → ℝ) : Prop :=
  IncreasingAtInfinity (-f)

/-- Definitional equality for `VariationalAnalysis.DecreasingAtInfinity`. -/
theorem decreasingAtInfinity_def (f : E → ℝ) :
    DecreasingAtInfinity f = IncreasingAtInfinity (-f) :=
  rfl

/-- Characterization of `VariationalAnalysis.DecreasingAtInfinity` via `IncreasingAtInfinity (-f)`.
-/
theorem decreasingAtInfinity_iff_increasingAtInfinity_neg {f : E → ℝ} :
    DecreasingAtInfinity f ↔ IncreasingAtInfinity (-f) :=
  Iff.rfl

/-- Simp characterization of `VariationalAnalysis.DecreasingAtInfinity`. -/
@[simp, grind =]
theorem decreasingAtInfinity_iff {f : E → ℝ} :
    DecreasingAtInfinity f ↔ ∀ x : E, ∃ K : Set E, IsCompact K ∧ ∀ z ∉ K, f z < f x := by
  simp only [DecreasingAtInfinity, increasingAtInfinity_iff, Pi.neg_apply, neg_lt_neg_iff]

/-- Negation duality between `VariationalAnalysis.IncreasingAtInfinity` and
`VariationalAnalysis.DecreasingAtInfinity`. -/
theorem increasingAtInfinity_neg_iff {f : E → ℝ} :
    IncreasingAtInfinity (-f) ↔ DecreasingAtInfinity f :=
  Iff.rfl

/-- Negating a function decreasing at infinity yields one increasing at infinity. -/
theorem decreasingAtInfinity_neg_iff {f : E → ℝ} :
    DecreasingAtInfinity (-f) ↔ IncreasingAtInfinity f := by
  rw [decreasingAtInfinity_iff_increasingAtInfinity_neg, neg_neg]

/-- A function `f : E → ℝ` is *increasing at infinity on `S`* if for every `x ∈ S` there exists a
compact subset `K ⊆ S` such that `f x < f z` for all `z ∈ S \ K`. -/
def IncreasingAtInfinityOn (S : Set E) (f : E → ℝ) : Prop :=
  ∀ x ∈ S, ∃ K ⊆ S, IsCompact K ∧ ∀ z ∈ S \ K, f x < f z

/-- Definitional equality for `VariationalAnalysis.IncreasingAtInfinityOn`. -/
theorem increasingAtInfinityOn_def (S : Set E) (f : E → ℝ) :
    IncreasingAtInfinityOn S f =
      ∀ x ∈ S, ∃ K ⊆ S, IsCompact K ∧ ∀ z ∈ S \ K, f x < f z :=
  rfl

/-- Simp characterization of `VariationalAnalysis.IncreasingAtInfinityOn`. -/
@[simp, grind =]
theorem increasingAtInfinityOn_iff {S : Set E} {f : E → ℝ} :
    IncreasingAtInfinityOn S f ↔ ∀ x ∈ S, ∃ K ⊆ S, IsCompact K ∧ ∀ z ∈ S \ K, f x < f z :=
  Iff.rfl

/-- A function `f : E → ℝ` is *decreasing at infinity on `S`* if `-f` is increasing at infinity
on `S`. -/
def DecreasingAtInfinityOn (S : Set E) (f : E → ℝ) : Prop :=
  IncreasingAtInfinityOn S (-f)

/-- Definitional equality for `VariationalAnalysis.DecreasingAtInfinityOn`. -/
theorem decreasingAtInfinityOn_def (S : Set E) (f : E → ℝ) :
    DecreasingAtInfinityOn S f = IncreasingAtInfinityOn S (-f) :=
  rfl

/-- Simp characterization of `VariationalAnalysis.DecreasingAtInfinityOn`. -/
@[simp, grind =]
theorem decreasingAtInfinityOn_iff {S : Set E} {f : E → ℝ} :
    DecreasingAtInfinityOn S f ↔ ∀ x ∈ S, ∃ K ⊆ S, IsCompact K ∧ ∀ z ∈ S \ K, f z < f x := by
  simp only [DecreasingAtInfinityOn, increasingAtInfinityOn_iff, Pi.neg_apply, neg_lt_neg_iff]

/-- On `Set.univ`, `VariationalAnalysis.IncreasingAtInfinityOn` coincides with
`VariationalAnalysis.IncreasingAtInfinity`. -/
theorem increasingAtInfinityOn_univ {f : E → ℝ} :
    IncreasingAtInfinityOn univ f ↔ IncreasingAtInfinity f := by
  simp [increasingAtInfinityOn_iff, increasingAtInfinity_iff]

/-- On `Set.univ`, `VariationalAnalysis.DecreasingAtInfinityOn` coincides with
`VariationalAnalysis.DecreasingAtInfinity`. -/
theorem decreasingAtInfinityOn_univ {f : E → ℝ} :
    DecreasingAtInfinityOn univ f ↔ DecreasingAtInfinity f := by
  simp [DecreasingAtInfinityOn, DecreasingAtInfinity]

/-- Every lower semicontinuous function increasing at infinity on a nonempty topological space
attains its global minimum. -/
theorem exists_isMinOn_of_lowerSemicontinuous_increasingAtInfinity [Nonempty E] {F : E → ℝ}
    (hF : LowerSemicontinuous F) (hinf : IncreasingAtInfinity F) :
    ∃ x₀ : E, IsMinOn F univ x₀ := by
  obtain ⟨x₁⟩ := ‹Nonempty E›
  obtain ⟨K, hK, hlt⟩ := hinf x₁
  obtain ⟨x₀, -, hmin⟩ :=
    (hF.lowerSemicontinuousOn (K ∪ {x₁})).exists_isMinOn ⟨x₁, Or.inr rfl⟩
      (hK.union isCompact_singleton)
  refine ⟨x₀, fun z _ ↦ ?_⟩
  by_cases hz : z ∈ K ∪ {x₁}
  · exact hmin hz
  · exact (hmin (Or.inr rfl)).trans (hlt z fun hzK ↦ hz (Or.inl hzK)).le

/-- Every continuous function increasing at infinity on a nonempty topological space attains its
global minimum. -/
theorem exists_isMinOn_of_increasingAtInfinity [Nonempty E] {f : E → ℝ}
    (hf : Continuous f) (hinf : IncreasingAtInfinity f) :
    ∃ x₀ : E, IsMinOn f univ x₀ :=
  exists_isMinOn_of_lowerSemicontinuous_increasingAtInfinity hf.lowerSemicontinuous hinf

/-- Every lower semicontinuous function increasing at infinity has bounded-below range. -/
theorem bddBelow_range_of_lowerSemicontinuous_increasingAtInfinity {F : E → ℝ}
    (hF : LowerSemicontinuous F) (hinf : IncreasingAtInfinity F) :
    BddBelow (range F) := by
  by_cases hne : Nonempty E
  · obtain ⟨x₀, hmin⟩ := exists_isMinOn_of_lowerSemicontinuous_increasingAtInfinity hF hinf
    exact ⟨F x₀, forall_mem_range.mpr fun z ↦ hmin (mem_univ z)⟩
  · rw [not_nonempty_iff] at hne; simp

/-- Every continuous function increasing at infinity has bounded-below range. -/
theorem bddBelow_range_of_increasingAtInfinity {f : E → ℝ}
    (hf : Continuous f) (hinf : IncreasingAtInfinity f) :
    BddBelow (range f) :=
  bddBelow_range_of_lowerSemicontinuous_increasingAtInfinity hf.lowerSemicontinuous hinf

/-- Every continuous function decreasing at infinity on a nonempty topological space attains its
global maximum. -/
theorem exists_isMaxOn_of_decreasingAtInfinity [Nonempty E] {f : E → ℝ}
    (hf : Continuous f) (hdec : DecreasingAtInfinity f) :
    ∃ x₀ : E, IsMaxOn f univ x₀ := by
  obtain ⟨x₀, hmin⟩ := exists_isMinOn_of_increasingAtInfinity hf.neg hdec
  exact ⟨x₀, fun z hz ↦ neg_le_neg_iff.mp (hmin hz)⟩

/-- Every continuous function decreasing at infinity has bounded-above range. -/
theorem bddAbove_range_of_decreasingAtInfinity {f : E → ℝ}
    (hf : Continuous f) (hdec : DecreasingAtInfinity f) :
    BddAbove (range f) := by
  obtain ⟨m, hm⟩ := bddBelow_range_of_increasingAtInfinity hf.neg hdec
  exact ⟨-m, forall_mem_range.mpr fun z ↦ le_neg.mp (hm (mem_range_self z))⟩

/-- Every continuous function increasing at infinity on a nonempty subset `S` attains its minimum on
`S`. -/
theorem exists_isMinOn_of_increasingAtInfinityOn {S : Set E} {f : E → ℝ}
    (hne : S.Nonempty) (hf : ContinuousOn f S) (hinf : IncreasingAtInfinityOn S f) :
    ∃ x₀ ∈ S, IsMinOn f S x₀ := by
  obtain ⟨x₁, hx₁⟩ := hne
  obtain ⟨K, hKS, hK, hlt⟩ := hinf x₁ hx₁
  have hK'S : K ∪ {x₁} ⊆ S := union_subset hKS (singleton_subset_iff.mpr hx₁)
  obtain ⟨x₀, hx₀, hmin⟩ :=
    (hK.union isCompact_singleton).exists_isMinOn ⟨x₁, Or.inr rfl⟩ (hf.mono hK'S)
  refine ⟨x₀, hK'S hx₀, fun z hz ↦ ?_⟩
  by_cases hz' : z ∈ K ∪ {x₁}
  · exact hmin hz'
  · exact (hmin (Or.inr rfl)).trans (hlt z ⟨hz, fun hzK ↦ hz' (Or.inl hzK)⟩).le

/-- Every continuous function increasing at infinity on `S` has bounded-below image `f '' S`. -/
theorem bddBelow_image_of_increasingAtInfinityOn {S : Set E} {f : E → ℝ}
    (hf : ContinuousOn f S) (hinf : IncreasingAtInfinityOn S f) :
    BddBelow (f '' S) := by
  rcases eq_empty_or_nonempty S with rfl | hne
  · simp
  · obtain ⟨x₀, _, hmin⟩ := exists_isMinOn_of_increasingAtInfinityOn hne hf hinf
    exact ⟨f x₀, by rintro _ ⟨z, hz, rfl⟩; exact hmin hz⟩

/-- Every continuous function decreasing at infinity on a nonempty subset `S` attains its maximum on
`S`. -/
theorem exists_isMaxOn_of_decreasingAtInfinityOn {S : Set E} {f : E → ℝ}
    (hne : S.Nonempty) (hf : ContinuousOn f S) (hdec : DecreasingAtInfinityOn S f) :
    ∃ x₀ ∈ S, IsMaxOn f S x₀ := by
  obtain ⟨x₀, hx₀, hmin⟩ := exists_isMinOn_of_increasingAtInfinityOn hne hf.neg hdec
  exact ⟨x₀, hx₀, fun z hz ↦ neg_le_neg_iff.mp (hmin hz)⟩

end Topological

/-- On a proper normed additive group, `VariationalAnalysis.IncreasingAtInfinity f` is equivalent to
every
sublevel `{z | f z ≤ f x}` being norm-bounded. -/
theorem increasingAtInfinity_iff_forall_exists_norm_lt
    {E : Type*} [NormedAddCommGroup E] [ProperSpace E] {f : E → ℝ} :
    IncreasingAtInfinity f ↔ ∀ x : E, ∃ R : ℝ, ∀ z : E, R < ‖z‖ → f x < f z := by
  refine ⟨fun h x ↦ ?_, fun h x ↦ ?_⟩
  · obtain ⟨K, hK, hlt⟩ := h x
    obtain ⟨R, hKR⟩ := hK.isBounded.subset_closedBall (0 : E)
    refine ⟨R, fun z hz ↦ hlt z fun hzK ↦ ?_⟩
    have hle : ‖z‖ ≤ R := by simpa only [Metric.mem_closedBall, dist_zero_right] using hKR hzK
    exact hz.not_ge hle
  · obtain ⟨R, hR⟩ := h x
    refine ⟨Metric.closedBall (0 : E) R, isCompact_closedBall 0 R, fun z hz ↦ hR z ?_⟩
    simpa only [Metric.mem_closedBall, dist_zero_right, not_le] using hz

end GrowthAtInfinity

/-! ### Differential invexity and incavity -/

section DiffInvex

section Normed

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A differentiable functional `f : E → ℝ` is *differentiably invex* (`IsDiffInvex f`) if there
exists a kernel `η : E → E → E` such that `f x + fderiv ℝ f x (η x y) ≤ f y` for all `x, y`. -/
def IsDiffInvex (f : E → ℝ) : Prop :=
  Differentiable ℝ f ∧ ∃ η : E → E → E, ∀ x y, f x + fderiv ℝ f x (η x y) ≤ f y

/-- Definitional equality for `VariationalAnalysis.IsDiffInvex`. -/
theorem isDiffInvex_def (f : E → ℝ) :
    IsDiffInvex f =
      (Differentiable ℝ f ∧ ∃ η : E → E → E, ∀ x y, f x + fderiv ℝ f x (η x y) ≤ f y) :=
  rfl

/-- Simp characterization of `VariationalAnalysis.IsDiffInvex`. -/
@[simp, grind =]
theorem isDiffInvex_iff {f : E → ℝ} :
    IsDiffInvex f ↔
      Differentiable ℝ f ∧ ∃ η : E → E → E, ∀ x y, f x + fderiv ℝ f x (η x y) ≤ f y :=
  Iff.rfl

/-- A differentiably invex functional is everywhere Fréchet differentiable. -/
theorem IsDiffInvex.differentiable {f : E → ℝ} (hf : IsDiffInvex f) : Differentiable ℝ f :=
  hf.1

/-- Every critical point of a differentiably invex functional is a global minimizer. -/
theorem IsDiffInvex.isMinOn_of_fderiv_eq_zero {f : E → ℝ} (hf : IsDiffInvex f) {x : E}
    (hx : fderiv ℝ f x = 0) : IsMinOn f univ x := by
  obtain ⟨_, η, hη⟩ := hf
  intro y _
  simpa [hx] using hη x y

/-- **Hanson--Mond / Craven--Glover characterization of differential invexity.** A Fréchet
differentiable functional `f : E → ℝ` is differentiably invex iff every critical point of `f` is a
global minimizer. -/
theorem isDiffInvex_iff_forall_fderiv_eq_zero_isMinOn {f : E → ℝ} (hf : Differentiable ℝ f) :
    IsDiffInvex f ↔ ∀ x : E, fderiv ℝ f x = 0 → IsMinOn f univ x := by
  refine ⟨fun h _ hx ↦ h.isMinOn_of_fderiv_eq_zero hx, fun hcrit ↦ ⟨hf, ?_⟩⟩
  classical
  have hex (x y : E) : ∃ v : E, f x + fderiv ℝ f x v ≤ f y := by
    by_cases hx : fderiv ℝ f x = 0
    · exact ⟨0, by simpa [hx] using hcrit x hx (mem_univ y)⟩
    · obtain ⟨w, hw⟩ : ∃ w : E, fderiv ℝ f x w ≠ 0 := by
        by_contra! hall
        exact hx (ContinuousLinearMap.ext hall)
      refine ⟨((f y - f x) / fderiv ℝ f x w) • w, ?_⟩
      rw [map_smul, smul_eq_mul, div_mul_cancel₀ _ hw]
      linarith
  choose η hη using hex
  exact ⟨η, hη⟩

/-- A functional `f : E → ℝ` is *differentiably incave* (`IsDiffIncave f`) if `-f` is
differentiably invex. -/
def IsDiffIncave (f : E → ℝ) : Prop :=
  IsDiffInvex (-f)

/-- Definitional equality for `VariationalAnalysis.IsDiffIncave`. -/
theorem isDiffIncave_def (f : E → ℝ) : IsDiffIncave f = IsDiffInvex (-f) := rfl

/-- Characterization of `VariationalAnalysis.IsDiffIncave f` as `IsDiffInvex (-f)`. -/
theorem isDiffIncave_iff_isDiffInvex_neg {f : E → ℝ} : IsDiffIncave f ↔ IsDiffInvex (-f) :=
  Iff.rfl

/-- Negation duality: `IsDiffInvex (-f) ↔ IsDiffIncave f`. -/
theorem isDiffInvex_neg_iff {f : E → ℝ} : IsDiffInvex (-f) ↔ IsDiffIncave f := Iff.rfl

/-- Negation duality: `IsDiffIncave (-f) ↔ IsDiffInvex f`. -/
theorem isDiffIncave_neg_iff {f : E → ℝ} : IsDiffIncave (-f) ↔ IsDiffInvex f := by
  rw [isDiffIncave_iff_isDiffInvex_neg, neg_neg]

/-- Simp characterization of `VariationalAnalysis.IsDiffIncave` via an explicit kernel `η`. -/
@[simp, grind =]
theorem isDiffIncave_iff_exists_bifun {f : E → ℝ} :
    IsDiffIncave f ↔
      Differentiable ℝ f ∧ ∃ η : E → E → E, ∀ x y, f y ≤ f x + fderiv ℝ f x (η x y) := by
  rw [isDiffIncave_iff_isDiffInvex_neg, isDiffInvex_iff, differentiable_neg_iff]
  refine and_congr_right fun _ ↦ exists_congr fun η ↦ forall₂_congr fun x y ↦ ?_
  dsimp only [Pi.neg_apply]
  rw [fderiv_neg]
  change -f x + -((fderiv ℝ f x) (η x y)) ≤ -f y ↔ f y ≤ f x + (fderiv ℝ f x) (η x y)
  constructor <;> intro h <;> linarith

/-- A differentiably incave functional is everywhere Fréchet differentiable. -/
theorem IsDiffIncave.differentiable {f : E → ℝ} (hf : IsDiffIncave f) : Differentiable ℝ f :=
  differentiable_neg_iff.mp hf.1

/-- Every critical point of a differentiably incave functional is a global maximizer. -/
theorem IsDiffIncave.isMaxOn_of_fderiv_eq_zero {f : E → ℝ} (hf : IsDiffIncave f) {x : E}
    (hx : fderiv ℝ f x = 0) : IsMaxOn f univ x := by
  have hmin := hf.isMinOn_of_fderiv_eq_zero (by rw [fderiv_neg, hx, neg_zero])
  exact fun y hy ↦ neg_le_neg_iff.mp (hmin hy)

/-- Characterization of differential incavity: every critical point is a global maximizer. -/
theorem isDiffIncave_iff_forall_fderiv_eq_zero_isMaxOn {f : E → ℝ} (hf : Differentiable ℝ f) :
    IsDiffIncave f ↔ ∀ x : E, fderiv ℝ f x = 0 → IsMaxOn f univ x := by
  rw [isDiffIncave_iff_isDiffInvex_neg, isDiffInvex_iff_forall_fderiv_eq_zero_isMinOn hf.neg]
  refine forall_congr' fun x ↦ ?_
  rw [fderiv_neg, neg_eq_zero]
  exact imp_congr_right fun _ ↦
    ⟨fun h y hy ↦ neg_le_neg_iff.mp (h hy), fun h y hy ↦ neg_le_neg_iff.mpr (h hy)⟩

/-- A functional `f : E → ℝ` is *differentiably invex on `S`* if it is differentiable on `S` and
every critical point of `f` in `S` minimizes `f` on `S`. -/
def IsDiffInvexOn (S : Set E) (f : E → ℝ) : Prop :=
  DifferentiableOn ℝ f S ∧ ∀ x ∈ S, fderiv ℝ f x = 0 → IsMinOn f S x

/-- Definitional equality for `VariationalAnalysis.IsDiffInvexOn`. -/
theorem isDiffInvexOn_def (S : Set E) (f : E → ℝ) :
    IsDiffInvexOn S f = (DifferentiableOn ℝ f S ∧ ∀ x ∈ S, fderiv ℝ f x = 0 → IsMinOn f S x) :=
  rfl

/-- Simp characterization of `VariationalAnalysis.IsDiffInvexOn`. -/
@[simp, grind =]
theorem isDiffInvexOn_iff {S : Set E} {f : E → ℝ} :
    IsDiffInvexOn S f ↔ DifferentiableOn ℝ f S ∧ ∀ x ∈ S, fderiv ℝ f x = 0 → IsMinOn f S x :=
  Iff.rfl

/-- On `Set.univ`, `VariationalAnalysis.IsDiffInvexOn` coincides with
`VariationalAnalysis.IsDiffInvex` for differentiable
functionals. -/
theorem isDiffInvexOn_univ {f : E → ℝ} (hf : Differentiable ℝ f) :
    IsDiffInvexOn univ f ↔ IsDiffInvex f := by
  rw [isDiffInvexOn_iff, isDiffInvex_iff_forall_fderiv_eq_zero_isMinOn hf, differentiableOn_univ]
  simp [hf]

/-- A functional `f : E → ℝ` is *differentiably incave on `S`* if `-f` is differentiably invex
on `S`. -/
def IsDiffIncaveOn (S : Set E) (f : E → ℝ) : Prop :=
  IsDiffInvexOn S (-f)

/-- Definitional equality for `VariationalAnalysis.IsDiffIncaveOn`. -/
theorem isDiffIncaveOn_def (S : Set E) (f : E → ℝ) :
    IsDiffIncaveOn S f = IsDiffInvexOn S (-f) :=
  rfl

/-- Simp characterization of `VariationalAnalysis.IsDiffIncaveOn`. -/
@[simp, grind =]
theorem isDiffIncaveOn_iff {S : Set E} {f : E → ℝ} :
    IsDiffIncaveOn S f ↔ DifferentiableOn ℝ f S ∧ ∀ x ∈ S, fderiv ℝ f x = 0 → IsMaxOn f S x := by
  rw [IsDiffIncaveOn, isDiffInvexOn_iff, differentiableOn_neg_iff]
  refine and_congr_right fun _ ↦ forall₂_congr fun x _ ↦ ?_
  rw [fderiv_neg, neg_eq_zero]
  exact imp_congr_right fun _ ↦
    ⟨fun h y hy ↦ neg_le_neg_iff.mp (h hy), fun h y hy ↦ neg_le_neg_iff.mpr (h hy)⟩

/-- Every critical point in `S` of a differentiably incave functional on `S` maximizes `f`
on `S`. -/
theorem IsDiffIncaveOn.isMaxOn_of_fderiv_eq_zero {S : Set E} {f : E → ℝ}
    (hf : IsDiffIncaveOn S f) {x : E} (hx : x ∈ S) (hcrit : fderiv ℝ f x = 0) :
    IsMaxOn f S x :=
  (isDiffIncaveOn_iff.mp hf).2 x hx hcrit

/-- Sum of two differentiably invex functionals sharing a common kernel `η`. -/
theorem IsDiffInvex.add {f g : E → ℝ} (hf : IsDiffInvex f) (hg : IsDiffInvex g)
    {η : E → E → E}
    (hηf : ∀ x y, f x + fderiv ℝ f x (η x y) ≤ f y)
    (hηg : ∀ x y, g x + fderiv ℝ g x (η x y) ≤ g y) :
    IsDiffInvex (f + g) := by
  refine ⟨hf.1.add hg.1, η, fun x y ↦ ?_⟩
  simp only [Pi.add_apply, fderiv_add (hf.1 x) (hg.1 x), add_apply]
  linarith [hηf x y, hηg x y]

/-- Nonnegative scalar multiple of a differentiably invex functional. -/
theorem IsDiffInvex.smul {f : E → ℝ} (hf : IsDiffInvex f) {c : ℝ} (hc : 0 ≤ c) :
    IsDiffInvex (c • f) := by
  obtain ⟨hdiff, η, hη⟩ := hf
  refine ⟨hdiff.const_smul c, η, fun x y ↦ ?_⟩
  simp only [Pi.smul_apply, smul_eq_mul, fderiv_const_smul (hdiff x), smul_apply]
  nlinarith [hη x y]

/-- Sum of two differentiably incave functionals sharing a common kernel `η`. -/
theorem IsDiffIncave.add {f g : E → ℝ} (hf : IsDiffIncave f) (hg : IsDiffIncave g)
    {η : E → E → E}
    (hηf : ∀ x y, f y ≤ f x + fderiv ℝ f x (η x y))
    (hηg : ∀ x y, g y ≤ g x + fderiv ℝ g x (η x y)) :
    IsDiffIncave (f + g) := by
  rw [isDiffIncave_iff_isDiffInvex_neg, neg_add]
  refine IsDiffInvex.add hf hg (η := η) (fun x y ↦ ?_) (fun x y ↦ ?_)
  · simp only [Pi.neg_apply, fderiv_neg, neg_apply]; linarith [hηf x y]
  · simp only [Pi.neg_apply, fderiv_neg, neg_apply]; linarith [hηg x y]

/-- Nonnegative scalar multiple of a differentiably incave functional. -/
theorem IsDiffIncave.smul {f : E → ℝ} (hf : IsDiffIncave f) {c : ℝ} (hc : 0 ≤ c) :
    IsDiffIncave (c • f) := by
  simpa only [IsDiffIncave, smul_neg] using IsDiffInvex.smul hf hc

/-- Every globally convex Fréchet differentiable functional is differentiably invex with kernel
`η x y = y - x`. -/
theorem convexOn_isDiffInvex {f : E → ℝ} (hconv : ConvexOn ℝ univ f) (hdiff : Differentiable ℝ f) :
    IsDiffInvex f := by
  refine ⟨hdiff, fun x y ↦ y - x, fun x y ↦ ?_⟩
  have hline : HasDerivAt (fun t : ℝ ↦ f (x + t • (y - x))) (fderiv ℝ f x (y - x)) 0 := by
    have hγ : HasDerivAt (fun t : ℝ ↦ x + t • (y - x)) (y - x) 0 := by
      simpa only [one_smul] using ((hasDerivAt_id' (0 : ℝ)).smul_const (y - x)).const_add x
    have hf₀ : HasFDerivAt f (fderiv ℝ f x) (x + (0 : ℝ) • (y - x)) := by
      simpa only [zero_smul, add_zero] using (hdiff x).hasFDerivAt
    exact hf₀.comp_hasDerivAt 0 hγ
  have htend : Tendsto (fun t : ℝ ↦ t⁻¹ * (f (x + t • (y - x)) - f x))
      (𝓝[>] 0) (𝓝 (fderiv ℝ f x (y - x))) := by
    simpa only [zero_add, zero_smul, add_zero, smul_eq_mul] using hline.tendsto_slope_zero_right
  have hle : ∀ᶠ t : ℝ in 𝓝[>] 0, t⁻¹ * (f (x + t • (y - x)) - f x) ≤ f y - f x := by
    filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with t ht
    have hpt : x + t • (y - x) = (1 - t) • x + t • y := by module
    have hcv := hconv.2 (mem_univ x) (mem_univ y) (sub_nonneg.mpr ht.2.le) ht.1.le
      (sub_add_cancel 1 t)
    rw [← hpt, smul_eq_mul, smul_eq_mul] at hcv
    rw [inv_mul_le_iff₀ ht.1]
    linarith
  linarith [le_of_tendsto htend hle]

/-- Every globally concave Fréchet differentiable functional is differentiably incave. -/
theorem concaveOn_isDiffIncave {f : E → ℝ} (hconc : ConcaveOn ℝ univ f)
    (hdiff : Differentiable ℝ f) : IsDiffIncave f :=
  convexOn_isDiffInvex hconc.neg hdiff.neg

end Normed

/-- Gradient characterization of differential invexity on real Hilbert spaces. -/
theorem isDiffInvex_iff_forall_gradient_eq_zero_isMinOn
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {f : E → ℝ} (hf : Differentiable ℝ f) :
    IsDiffInvex f ↔ ∀ x : E, ∇ f x = 0 → IsMinOn f univ x := by
  rw [isDiffInvex_iff_forall_fderiv_eq_zero_isMinOn hf]
  refine forall_congr' fun x ↦ ?_
  have hiff : fderiv ℝ f x = 0 ↔ ∇ f x = 0 := by
    rw [← toDual_gradient, map_eq_zero_iff _ (LinearIsometryEquiv.injective _)]
  rw [hiff]

end DiffInvex

/-! ### Katriel's topological Mountain Pass theorem -/

section KatrielMountainPass

private lemma exists_mem_inter_of_path_separated
    {E : Type*} [TopologicalSpace E] {U S : Set E} {x₀ x₁ : E}
    (hsep : connectedComponentIn (U \ S) x₀ ≠ connectedComponentIn (U \ S) x₁)
    {γ : C(Icc (0 : ℝ) 1, E)} (hγU : ∀ t, γ t ∈ U)
    (hγ0 : γ ⟨0, left_mem_Icc.mpr zero_le_one⟩ = x₀)
    (hγ1 : γ ⟨1, right_mem_Icc.mpr zero_le_one⟩ = x₁) :
    ∃ t : Icc (0 : ℝ) 1, γ t ∈ U ∩ S := by
  by_contra! hall
  have himg_sub : range γ ⊆ U \ S := by
    rintro _ ⟨t, rfl⟩
    exact ⟨hγU t, fun htS ↦ hall t ⟨hγU t, htS⟩⟩
  have himg_conn : IsPreconnected (range γ) := by
    simpa only [image_univ] using isPreconnected_univ.image γ γ.continuous.continuousOn
  have hsub_comp : range γ ⊆ connectedComponentIn (U \ S) x₀ :=
    himg_conn.subset_connectedComponentIn ⟨⟨0, left_mem_Icc.mpr zero_le_one⟩, hγ0⟩ himg_sub
  exact hsep (connectedComponentIn_eq (hsub_comp ⟨⟨1, right_mem_Icc.mpr zero_le_one⟩, hγ1⟩))

/-- **Katriel minimax critical-point attainment under asymptotic growth.** On a proper real
Banach space `E`, if `f : E → ℝ` is $C^1$ and increasing at infinity, and `g₀ : C([0, 1], E)`
satisfies the strict boundary gap `f (g₀ t) < TauCeti.minimaxValue f {0, 1} g₀` at `t ∈ {0, 1}`,
then `f` attains a critical point at the minimax level `TauCeti.minimaxValue f {0, 1} g₀`. -/
theorem exists_critical_point_minimaxValue_of_increasingAtInfinity
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [ProperSpace E]
    {f : E → ℝ} (hf : ContDiff ℝ 1 f) (hinf : IncreasingAtInfinity f)
    {g₀ : C(Icc (0 : ℝ) 1, E)}
    (hbdd : BddBelow (TauCeti.pathSupremum f ''
      TauCeti.minimaxPathSpace TauCeti.mountainPassBoundary g₀))
    (hboundary : ∀ t ∈ TauCeti.mountainPassBoundary,
      f (g₀ t) < TauCeti.minimaxValue f TauCeti.mountainPassBoundary g₀) :
    ∃ x₂ : E, fderiv ℝ f x₂ = 0 ∧
      f x₂ = TauCeti.minimaxValue f TauCeti.mountainPassBoundary g₀ := by
  let c : ℝ := TauCeti.minimaxValue f TauCeti.mountainPassBoundary g₀
  by_cases hgt : ∃ y : E, c < f y
  · obtain ⟨y, hy⟩ := hgt
    obtain ⟨K, hK, hlt⟩ := hinf y
    obtain ⟨u, hu⟩ := TauCeti.exists_isPalaisSmaleSeqAt_minimaxValue
      TauCeti.isClosed_mountainPassBoundary hf hbdd hboundary
    have hev : ∀ᶠ n in atTop, u n ∈ K := by
      filter_upwards [hu.tendsto_apply.eventually (Iio_mem_nhds hy)] with n hn
      by_contra hnK
      exact (hn.trans (hlt (u n) hnK)).false
    obtain ⟨x₂, -, σ, hσ, hlim⟩ := hK.tendsto_subseq' hev.frequently
    have hsub := hu.comp_strictMono hσ
    have hfx₂ : f x₂ = c :=
      tendsto_nhds_unique ((hf.continuous.tendsto x₂).comp hlim) hsub.tendsto_apply
    have hdf : ‖fderiv ℝ f x₂‖ = 0 := tendsto_nhds_unique
      (((hf.continuous_fderiv one_ne_zero).norm.tendsto x₂).comp hlim)
      hsub.tendsto_norm_fderiv
    exact ⟨x₂, norm_eq_zero.mp hdf, hfx₂⟩
  · push Not at hgt
    have hc_le : c ≤ TauCeti.pathSupremum f g₀ :=
      TauCeti.minimaxValue_le_pathSupremum hbdd
        (TauCeti.self_mem_minimaxPathSpace TauCeti.mountainPassBoundary g₀)
    have : Nonempty (Icc (0 : ℝ) 1) := ⟨⟨0, left_mem_Icc.mpr zero_le_one⟩⟩
    obtain ⟨t₀, ht₀⟩ := TauCeti.exists_eq_pathSupremum hf.continuous g₀
    have hfx₂ : f (g₀ t₀) = c := le_antisymm (hgt (g₀ t₀)) (hc_le.trans_eq ht₀.symm)
    have hmax : IsMaxOn f univ (g₀ t₀) := fun z _ ↦ (hgt z).trans_eq hfx₂.symm
    exact ⟨g₀ t₀, (hmax.isLocalMax univ_mem).fderiv_eq_zero, hfx₂⟩

private lemma minimax_setup_of_separated
    {E : Type*} [TopologicalSpace E] {f : E → ℝ} (hf : Continuous f)
    {S : Set E} (hbddS : BddBelow (f '' S)) {x₀ x₁ : E}
    (hsep : connectedComponentIn (univ \ S) x₀ ≠ connectedComponentIn (univ \ S) x₁)
    (hval : max (f x₀) (f x₁) < sInf (f '' S))
    {g₀ : C(Icc (0 : ℝ) 1, E)}
    (hg₀_0 : g₀ ⟨0, left_mem_Icc.mpr zero_le_one⟩ = x₀)
    (hg₀_1 : g₀ ⟨1, right_mem_Icc.mpr zero_le_one⟩ = x₁) :
    BddBelow (TauCeti.pathSupremum f ''
        TauCeti.minimaxPathSpace TauCeti.mountainPassBoundary g₀) ∧
      (∀ t ∈ TauCeti.mountainPassBoundary,
        f (g₀ t) < TauCeti.minimaxValue f TauCeti.mountainPassBoundary g₀) ∧
      max (f x₀) (f x₁) < TauCeti.minimaxValue f TauCeti.mountainPassBoundary g₀ := by
  have hsInf_le : ∀ γ ∈ TauCeti.minimaxPathSpace TauCeti.mountainPassBoundary g₀,
      sInf (f '' S) ≤ TauCeti.pathSupremum f γ := by
    intro γ hγ
    have h0 : γ ⟨0, left_mem_Icc.mpr zero_le_one⟩ = x₀ :=
      (TauCeti.mem_minimaxPathSpace_iff.mp hγ
        ⟨0, left_mem_Icc.mpr zero_le_one⟩ (Or.inl rfl)).trans hg₀_0
    have h1 : γ ⟨1, right_mem_Icc.mpr zero_le_one⟩ = x₁ :=
      (TauCeti.mem_minimaxPathSpace_iff.mp hγ
        ⟨1, right_mem_Icc.mpr zero_le_one⟩ (Or.inr rfl)).trans hg₀_1
    obtain ⟨t, ht⟩ := exists_mem_inter_of_path_separated hsep (fun _ ↦ trivial) h0 h1
    exact (csInf_le hbddS (mem_image_of_mem f ht.2)).trans (TauCeti.le_pathSupremum hf γ t)
  have hbdd_paths : BddBelow (TauCeti.pathSupremum f ''
      TauCeti.minimaxPathSpace TauCeti.mountainPassBoundary g₀) :=
    ⟨sInf (f '' S), by rintro _ ⟨γ, hγ, rfl⟩; exact hsInf_le γ hγ⟩
  have hlt_c : max (f x₀) (f x₁) < TauCeti.minimaxValue f TauCeti.mountainPassBoundary g₀ :=
    hval.trans_le (TauCeti.le_minimaxValue hsInf_le)
  have hboundary : ∀ t ∈ TauCeti.mountainPassBoundary,
      f (g₀ t) < TauCeti.minimaxValue f TauCeti.mountainPassBoundary g₀ := by
    intro t ht
    rcases TauCeti.mem_mountainPassBoundary_iff.mp ht with ht0 | ht1
    · have hteq : t = ⟨0, left_mem_Icc.mpr zero_le_one⟩ := Subtype.ext ht0
      rw [hteq, hg₀_0]; exact (le_max_left _ _).trans_lt hlt_c
    · have hteq : t = ⟨1, right_mem_Icc.mpr zero_le_one⟩ := Subtype.ext ht1
      rw [hteq, hg₀_1]; exact (le_max_right _ _).trans_lt hlt_c
  exact ⟨hbdd_paths, hboundary, hlt_c⟩

/-- **Katriel's topological Mountain Pass theorem.** Let `E` be a proper real Banach space, let
`f : E → ℝ` be $C^1$ and increasing at infinity, and let `S ⊆ E` separate `x₀, x₁ ∈ Sᶜ` in the
sense that `x₀` and `x₁` lie in distinct connected components of `Sᶜ`. If
`max (f x₀) (f x₁) < sInf (f '' S)`, then `f` admits a critical point `x₂` with
`max (f x₀) (f x₁) < f x₂`. -/
theorem katriel_mountain_pass
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [ProperSpace E]
    {f : E → ℝ} (hf : ContDiff ℝ 1 f) (hinf : IncreasingAtInfinity f)
    {S : Set E} {x₀ x₁ : E} (hx₀ : x₀ ∈ Sᶜ) (hx₁ : x₁ ∈ Sᶜ)
    (hsep : connectedComponentIn Sᶜ x₀ ≠ connectedComponentIn Sᶜ x₁)
    (hval : max (f x₀) (f x₁) < sInf (f '' S)) :
    ∃ x₂ : E, fderiv ℝ f x₂ = 0 ∧ max (f x₀) (f x₁) < f x₂ := by
  have hx₀_comp : x₀ ∈ connectedComponentIn Sᶜ x₀ := mem_connectedComponentIn hx₀
  have hx₁_comp : x₁ ∈ connectedComponentIn Sᶜ x₁ := mem_connectedComponentIn hx₁
  have hsep' : connectedComponentIn (univ \ S) x₀ ≠ connectedComponentIn (univ \ S) x₁ := by
    simpa only [compl_eq_univ_sdiff] using hsep
  have hbddS : BddBelow (f '' S) :=
    (bddBelow_range_of_increasingAtInfinity hf.continuous hinf).mono (image_subset_range f S)
  let g₀ : C(Icc (0 : ℝ) 1, E) :=
    ⟨fun t ↦ x₀ + (t : ℝ) • (x₁ - x₀),
      continuous_const.add (continuous_subtypeVal.smul continuous_const)⟩
  have hg₀_0 : g₀ ⟨0, left_mem_Icc.mpr zero_le_one⟩ = x₀ := by simp [g₀]
  have hg₀_1 : g₀ ⟨1, right_mem_Icc.mpr zero_le_one⟩ = x₁ := by simp [g₀]
  obtain ⟨hbdd_paths, hboundary, hlt_c⟩ :=
    minimax_setup_of_separated hf.continuous hbddS hsep' hval hg₀_0 hg₀_1
  obtain ⟨x₂, hcrit, hfx₂⟩ := exists_critical_point_minimaxValue_of_increasingAtInfinity
    hf hinf hbdd_paths hboundary
  exact ⟨x₂, hcrit, hlt_c.trans_eq hfx₂.symm⟩

private lemma exists_smooth_urysohn
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {K₀ U : Set E} (hK₀ : IsCompact K₀) (hU : IsOpen U) (hK₀U : K₀ ⊆ U) :
    ∃ χ : E → ℝ, ContDiff ℝ 1 χ ∧ (∀ x, χ x ∈ Icc (0 : ℝ) 1) ∧
      (∀ x ∈ K₀, χ x = 1) ∧ ∃ K₁ : Set E, IsCompact K₁ ∧ K₁ ⊆ U ∧ ∀ x ∉ K₁, χ x = 0 := by
  classical
  have hloc : ∀ x : E, ∃ φ : E → ℝ, tsupport φ ⊆ U ∧ HasCompactSupport φ ∧ ContDiff ℝ 1 φ ∧
      range φ ⊆ Icc 0 1 ∧ (x ∈ K₀ → φ x = 1) := by
    intro x
    by_cases hx : x ∈ K₀
    · obtain ⟨φ, hts, hcs, hcd, hrng, hone⟩ :=
        exists_contDiff_tsupport_subset (n := 1) (hU.mem_nhds (hK₀U hx))
      exact ⟨φ, hts, hcs, hcd, hrng, fun _ ↦ hone⟩
    · refine ⟨0, by simp, HasCompactSupport.zero, contDiff_const, ?_, fun h ↦ (hx h).elim⟩
      rintro _ ⟨w, rfl⟩; simp
  choose φ hφ_ts hφ_cs hφ_cd hφ_rng hφ_one using hloc
  obtain ⟨s, hK₀_sub⟩ := hK₀.elim_finite_subcover
    (fun x : E ↦ {y : E | (1 / 2 : ℝ) < φ x y})
    (fun x ↦ isOpen_lt (continuous_const : Continuous (fun _ : E ↦ (1 / 2 : ℝ)))
      (hφ_cd x).continuous)
    fun x hx ↦ mem_iUnion.mpr ⟨x, by simp only [mem_ofPred_eq, hφ_one x hx]; norm_num⟩
  let Sφ : E → ℝ := fun y ↦ ∑ x ∈ s, φ x y
  have hS_cd : ContDiff ℝ 1 Sφ := ContDiff.sum fun x _ ↦ hφ_cd x
  let K₁ : Set E := ⋃ x ∈ s, tsupport (φ x)
  have hK₁_comp : IsCompact K₁ := s.isCompact_biUnion fun x _ ↦ hφ_cs x
  have hK₁_sub : K₁ ⊆ U := iUnion₂_subset fun x _ ↦ hφ_ts x
  let b : ContDiffBump (0 : ℝ) := ⟨1 / 4, 1 / 2, by norm_num, by norm_num⟩
  refine ⟨fun y ↦ 1 - b (Sφ y),
    contDiff_const.sub ((b.contDiff.of_le (mod_cast le_top)).comp hS_cd),
    fun y ↦ ⟨sub_nonneg.mpr b.le_one, sub_le_self 1 b.nonneg⟩, fun y hy ↦ ?_,
    K₁, hK₁_comp, hK₁_sub, fun y hy ↦ ?_⟩
  · obtain ⟨x₀, hx₀s, hx₀V⟩ := mem_iUnion₂.mp (hK₀_sub hy)
    have hle : φ x₀ y ≤ Sφ y :=
      Finset.single_le_sum (fun x _ ↦ (hφ_rng x (mem_range_self y)).1) hx₀s
    have hV : (1 / 2 : ℝ) < φ x₀ y := hx₀V
    have hdist : b.rOut ≤ dist (Sφ y) 0 := by
      rw [Real.dist_eq, sub_zero, abs_of_pos (by linarith)]
      change (1 / 2 : ℝ) ≤ Sφ y
      linarith
    dsimp only
    rw [b.zero_of_le_dist hdist, sub_zero]
  · have hS0 : Sφ y = 0 := Finset.sum_eq_zero fun x hx ↦ Function.notMem_support.mp
      fun hsupp ↦ hy (mem_iUnion₂.mpr ⟨x, hx, subset_tsupport (φ x) hsupp⟩)
    have hmem : Sφ y ∈ Metric.closedBall (0 : ℝ) b.rIn := by
      rw [hS0]
      exact Metric.mem_closedBall_self b.rIn_pos.le
    dsimp only
    rw [b.one_of_mem_closedBall hmem, sub_self]

/-- **Katriel's topological Mountain Pass theorem on open domains.** Let `U` be a connected open
subset of a finite-dimensional real normed space `E`, let `f : E → ℝ` be $C^1$ on `U` and
increasing at infinity on `U`, and let `S ⊆ U` separate `x₀, x₁ ∈ U \ S` in `U \ S`. If
`max (f x₀) (f x₁) < sInf (f '' S)`, then `f` admits a critical point `x₂ ∈ U` with
`max (f x₀) (f x₁) < f x₂`. -/
theorem katriel_mountain_pass_on_open
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {U : Set E} (hU : IsOpen U) (hU_conn : IsPreconnected U)
    {f : E → ℝ} (hf : ContDiffOn ℝ 1 f U) (hinf : IncreasingAtInfinityOn U f)
    {S : Set E} (hSU : S ⊆ U) {x₀ x₁ : E} (hx₀ : x₀ ∈ U \ S) (hx₁ : x₁ ∈ U \ S)
    (hsep : connectedComponentIn (U \ S) x₀ ≠ connectedComponentIn (U \ S) x₁)
    (hval : max (f x₀) (f x₁) < sInf (f '' S)) :
    ∃ x₂ ∈ U, fderiv ℝ f x₂ = 0 ∧ max (f x₀) (f x₁) < f x₂ := by
  have _ : ProperSpace E := FiniteDimensional.proper_real E
  obtain ⟨γ₀, hγ₀U⟩ :=
    (hU.isConnected_iff_isPathConnected.mp ⟨⟨x₀, hx₀.1⟩, hU_conn⟩).joinedIn x₀ hx₀.1 x₁ hx₁.1
  let g₀ : C(Icc (0 : ℝ) 1, E) := γ₀.toContinuousMap
  have hg₀_0 : g₀ ⟨0, left_mem_Icc.mpr zero_le_one⟩ = x₀ := γ₀.source
  have hg₀_1 : g₀ ⟨1, right_mem_Icc.mpr zero_le_one⟩ = x₁ := γ₀.target
  obtain ⟨t₀, -, ht₀_max⟩ := isCompact_univ.exists_isMaxOn
    ⟨⟨0, left_mem_Icc.mpr zero_le_one⟩, mem_univ _⟩
    (hf.continuousOn.comp_continuous g₀.continuous hγ₀U).continuousOn
  let m₀ : ℝ := f (g₀ t₀)
  have hbddS : BddBelow (f '' S) :=
    (bddBelow_image_of_increasingAtInfinityOn hf.continuousOn hinf).mono (image_mono hSU)
  obtain ⟨tS, htS⟩ := exists_mem_inter_of_path_separated hsep hγ₀U hg₀_0 hg₀_1
  have hm₀_gt : max (f x₀) (f x₁) < m₀ :=
    hval.trans_le ((csInf_le hbddS (mem_image_of_mem f htS.2)).trans (ht₀_max (mem_univ tS)))
  by_cases hgt : ∃ y ∈ U, m₀ < f y
  · obtain ⟨y₀, hy₀U, hy₀_gt⟩ := hgt
    let M : ℝ := f y₀
    obtain ⟨K_base, hK_baseU, hK_base, hlt_base⟩ := hinf y₀ hy₀U
    let K₀ : Set E := K_base ∪ range g₀
    have hK₀U : K₀ ⊆ U := union_subset hK_baseU (range_subset_iff.mpr hγ₀U)
    have hK₀_comp : IsCompact K₀ := hK_base.union (isCompact_range g₀.continuous)
    obtain ⟨χ, hχ_cd, hχ_Icc, hχ_one, K₁, hK₁_comp, hK₁U, hχ_zero⟩ :=
      exists_smooth_urysohn hK₀_comp hU hK₀U
    let q : E → ℝ := fun x ↦ M + ‖_root_.toEuclidean x‖ ^ 2
    have hq_cd : ContDiff ℝ 1 q :=
      contDiff_const.add ((contDiff_norm_sq ℝ).comp _root_.toEuclidean.contDiff)
    let ftilde : E → ℝ := fun x ↦ χ x * f x + (1 - χ x) * q x
    have hχf_cd : ContDiff ℝ 1 (fun x ↦ χ x * f x) := by
      rw [contDiff_iff_contDiffAt]
      intro x
      by_cases hxU : x ∈ U
      · exact (hχ_cd.contDiffOn.mul hf).contDiffAt (hU.mem_nhds hxU)
      · have hzero : (fun y ↦ χ y * f y) =ᶠ[𝓝 x] 0 := by
          filter_upwards [hK₁_comp.isClosed.isOpen_compl.mem_nhds fun hxK₁ ↦ hxU (hK₁U hxK₁)]
            with y hy
          simp [hχ_zero y hy]
        exact (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq hzero
    have hftilde_cd : ContDiff ℝ 1 ftilde := hχf_cd.add ((contDiff_const.sub hχ_cd).mul hq_cd)
    have hftilde_inf : IncreasingAtInfinity ftilde := by
      intro w
      obtain ⟨R₁, hR₁⟩ :=
        (hK₁_comp.image _root_.toEuclidean.continuous).isBounded.subset_closedBall 0
      let R : ℝ := max R₁ (|ftilde w - M| + 1)
      refine ⟨_root_.toEuclidean ⁻¹' Metric.closedBall 0 R,
        _root_.toEuclidean.toHomeomorph.isCompact_preimage.mpr (isCompact_closedBall 0 R),
        fun z hz ↦ ?_⟩
      simp only [mem_preimage, Metric.mem_closedBall, dist_zero_right, not_le] at hz
      have hzK₁ : z ∉ K₁ := fun hzK₁ ↦ by
        have hle : ‖_root_.toEuclidean z‖ ≤ R₁ := by
          simpa [Metric.mem_closedBall, dist_zero_right] using hR₁ (mem_image_of_mem _ hzK₁)
        exact hz.not_ge (hle.trans (le_max_left _ _))
      have hft_z : ftilde z = M + ‖_root_.toEuclidean z‖ ^ 2 := by
        simp [ftilde, q, hχ_zero z hzK₁]
      have hr1 : 1 < ‖_root_.toEuclidean z‖ := by
        have := (le_max_right R₁ (|ftilde w - M| + 1)).trans_lt hz
        linarith [abs_nonneg (ftilde w - M)]
      have hsq : ‖_root_.toEuclidean z‖ ≤ ‖_root_.toEuclidean z‖ ^ 2 := by
        nlinarith
      have habs : ftilde w - M < ‖_root_.toEuclidean z‖ := by
        have := (le_max_right R₁ (|ftilde w - M| + 1)).trans_lt hz
        linarith [le_abs_self (ftilde w - M)]
      linarith
    have hftilde_out : ∀ z ∉ K₀, M ≤ ftilde z := by
      intro z hzK₀
      by_cases hzU : z ∈ U
      · have hfz : M < f z := hlt_base z ⟨hzU, fun hzB ↦ hzK₀ (Or.inl hzB)⟩
        have hqz : M ≤ q z := le_add_of_nonneg_right (sq_nonneg _)
        have h0 : 0 ≤ χ z := (hχ_Icc z).1
        have h1 : 0 ≤ 1 - χ z := sub_nonneg.mpr (hχ_Icc z).2
        dsimp only [ftilde]
        nlinarith
      · have hzK₁ : z ∉ K₁ := fun hzK₁ ↦ hzU (hK₁U hzK₁)
        simp only [ftilde, q, hχ_zero z hzK₁, zero_mul, sub_zero, one_mul, zero_add]
        exact le_add_of_nonneg_right (sq_nonneg _)
    have hftilde_in : ∀ z ∈ K₀, ftilde z = f z := fun z hz ↦ by
      simp [ftilde, hχ_one z hz]
    let Stilde : Set E := S ∪ Uᶜ
    have hStilde_compl : univ \ Stilde = U \ S := by ext z; simp [Stilde, and_comm]
    have hsep_st : connectedComponentIn (univ \ Stilde) x₀ ≠
        connectedComponentIn (univ \ Stilde) x₁ := by
      simpa only [hStilde_compl] using hsep
    have hbdd_st : BddBelow (ftilde '' Stilde) :=
      (bddBelow_range_of_increasingAtInfinity hftilde_cd.continuous hftilde_inf).mono
        (image_subset_range ftilde Stilde)
    have hsInf_st : sInf (f '' S) ≤ sInf (ftilde '' Stilde) := by
      refine le_csInf ⟨ftilde (g₀ tS), mem_image_of_mem ftilde (Or.inl htS.2)⟩ ?_
      rintro _ ⟨z, hzS | hzUc, rfl⟩
      · by_cases hzK₀ : z ∈ K₀
        · rw [hftilde_in z hzK₀]; exact csInf_le hbddS (mem_image_of_mem f hzS)
        · exact (csInf_le hbddS (mem_image_of_mem f htS.2)).trans
            ((ht₀_max (mem_univ tS)).trans (hy₀_gt.le.trans (hftilde_out z hzK₀)))
      · have hzK₀ : z ∉ K₀ := fun hzK₀ ↦ hzUc (hK₀U hzK₀)
        exact (csInf_le hbddS (mem_image_of_mem f htS.2)).trans
          ((ht₀_max (mem_univ tS)).trans (hy₀_gt.le.trans (hftilde_out z hzK₀)))
    have hx₀_eq : ftilde x₀ = f x₀ :=
      hftilde_in x₀ (Or.inr ⟨⟨0, left_mem_Icc.mpr zero_le_one⟩, hg₀_0⟩)
    have hx₁_eq : ftilde x₁ = f x₁ :=
      hftilde_in x₁ (Or.inr ⟨⟨1, right_mem_Icc.mpr zero_le_one⟩, hg₀_1⟩)
    have hval_st : max (ftilde x₀) (ftilde x₁) < sInf (ftilde '' Stilde) := by
      rw [hx₀_eq, hx₁_eq]; exact hval.trans_le hsInf_st
    obtain ⟨hbdd_paths, hboundary, hlt_c⟩ :=
      minimax_setup_of_separated hftilde_cd.continuous hbdd_st hsep_st hval_st hg₀_0 hg₀_1
    obtain ⟨x₂, hcrit_ft, hft_eq⟩ := exists_critical_point_minimaxValue_of_increasingAtInfinity
      hftilde_cd hftilde_inf hbdd_paths hboundary
    have hpath_le : TauCeti.minimaxValue ftilde TauCeti.mountainPassBoundary g₀ ≤ m₀ := by
      refine (TauCeti.minimaxValue_le_pathSupremum hbdd_paths
        (TauCeti.self_mem_minimaxPathSpace TauCeti.mountainPassBoundary g₀)).trans ?_
      have : Nonempty (Icc (0 : ℝ) 1) := ⟨⟨0, left_mem_Icc.mpr zero_le_one⟩⟩
      rw [TauCeti.pathSupremum_le_iff hftilde_cd.continuous]
      intro t
      rw [hftilde_in (g₀ t) (Or.inr (mem_range_self t))]
      exact ht₀_max (mem_univ t)
    have hx₂K₀ : x₂ ∈ K₀ := by
      by_contra hx₂_not
      linarith [hftilde_out x₂ hx₂_not]
    have hx₂U : x₂ ∈ U := hK₀U hx₂K₀
    have hχ_max : IsLocalMax χ x₂ :=
      Filter.Eventually.of_forall fun z ↦ (hχ_Icc z).2.trans_eq (hχ_one x₂ hx₂K₀).symm
    have hdf_χ : HasFDerivAt χ (0 : E →L[ℝ] ℝ) x₂ := by
      rw [← hχ_max.fderiv_eq_zero]
      exact (hχ_cd.differentiable one_ne_zero x₂).hasFDerivAt
    have hdf_f : HasFDerivAt f (fderiv ℝ f x₂) x₂ :=
      ((hf.differentiableOn one_ne_zero).differentiableAt (hU.mem_nhds hx₂U)).hasFDerivAt
    have hdf_q : HasFDerivAt q (fderiv ℝ q x₂) x₂ :=
      (hq_cd.differentiable one_ne_zero x₂).hasFDerivAt
    have hdf_ft : HasFDerivAt ftilde (fderiv ℝ f x₂) x₂ := by
      have hmul1 : HasFDerivAt (fun x ↦ χ x * f x)
          (χ x₂ • fderiv ℝ f x₂ + f x₂ • (0 : E →L[ℝ] ℝ)) x₂ := hdf_χ.mul hdf_f
      have hsub1 : HasFDerivAt (fun x ↦ 1 - χ x) ((0 : E →L[ℝ] ℝ) - 0) x₂ :=
        (hasFDerivAt_const (1 : ℝ) x₂).sub hdf_χ
      rw [sub_zero] at hsub1
      have hmul2 : HasFDerivAt (fun x ↦ (1 - χ x) * q x)
          ((1 - χ x₂) • fderiv ℝ q x₂ + q x₂ • (0 : E →L[ℝ] ℝ)) x₂ :=
        hsub1.mul hdf_q
      have hsum := hmul1.add hmul2
      simp only [hχ_one x₂ hx₂K₀, one_smul, smul_zero, add_zero, sub_self, zero_smul] at hsum
      exact hsum
    have hcrit_f : fderiv ℝ f x₂ = 0 := by
      rw [← hdf_ft.fderiv, hcrit_ft]
    refine ⟨x₂, hx₂U, hcrit_f, ?_⟩
    rw [← hftilde_in x₂ hx₂K₀, ← hx₀_eq, ← hx₁_eq]
    exact hlt_c.trans_eq hft_eq.symm
  · push Not at hgt
    have hmax : IsMaxOn f U (g₀ t₀) := fun z hz ↦ hgt z hz
    exact ⟨g₀ t₀, hγ₀U t₀, (hmax.isLocalMax (hU.mem_nhds (hγ₀U t₀))).fderiv_eq_zero, hm₀_gt⟩

end KatrielMountainPass

/-! ### Non-vacuity and sharpness witnesses -/

section Witnesses

/-- Bounded non-coercive 1D smooth invex witness `x ↦ 1 - Real.exp (-(x ^ 2))`. -/
def boundedInvexWitness (x : ℝ) : ℝ :=
  1 - Real.exp (-(x ^ 2))

/-- Definitional equality for `VariationalAnalysis.boundedInvexWitness`. -/
theorem boundedInvexWitness_def (x : ℝ) :
    boundedInvexWitness x = 1 - Real.exp (-(x ^ 2)) :=
  rfl

/-- Evaluation lemma for `VariationalAnalysis.boundedInvexWitness`. -/
@[simp, grind =]
theorem boundedInvexWitness_apply (x : ℝ) :
    boundedInvexWitness x = 1 - Real.exp (-(x ^ 2)) :=
  rfl

/-- `VariationalAnalysis.boundedInvexWitness` is $C^1$ (in fact $C^\infty$) on `ℝ`. -/
theorem contDiff_boundedInvexWitness : ContDiff ℝ 1 boundedInvexWitness :=
  contDiff_const.sub (Real.contDiff_exp.comp (contDiff_id.pow 2).neg)

private lemma hasDerivAt_boundedInvexWitness (x : ℝ) :
    HasDerivAt boundedInvexWitness (2 * x * Real.exp (-(x ^ 2))) x := by
  have hsq : HasDerivAt (fun t : ℝ ↦ -(t ^ 2)) (-(2 * x)) x := by
    simpa using (hasDerivAt_pow 2 x).fun_neg
  exact ((hasDerivAt_const x (1 : ℝ)).sub hsq.exp).congr_deriv (by ring)

/-- `VariationalAnalysis.boundedInvexWitness` is differentiably invex on `ℝ`. -/
theorem isDiffInvex_boundedInvexWitness : IsDiffInvex boundedInvexWitness := by
  have hdiff : Differentiable ℝ boundedInvexWitness :=
    contDiff_boundedInvexWitness.differentiable one_ne_zero
  rw [isDiffInvex_iff_forall_fderiv_eq_zero_isMinOn hdiff]
  intro x hx
  have hd : 2 * x * Real.exp (-(x ^ 2)) = 0 := by
    have h0 := ContinuousLinearMap.ext_iff.mp hx 1
    rw [(hasDerivAt_boundedInvexWitness x).hasFDerivAt.fderiv] at h0
    simpa only [ContinuousLinearMap.toSpanSingleton_apply, one_smul, zero_apply] using h0
  have hx0 : x = 0 := by
    rcases mul_eq_zero.mp hd with h2x | hexp
    · linarith
    · exact (Real.exp_ne_zero _ hexp).elim
  rw [hx0]
  intro y _
  simp only [boundedInvexWitness_apply, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
    neg_zero, Real.exp_zero, sub_self, sub_nonneg]
  exact Real.exp_le_one_iff.mpr (neg_nonpos.mpr (sq_nonneg y))

/-- `VariationalAnalysis.boundedInvexWitness` is increasing at infinity on `ℝ`. -/
theorem increasingAtInfinity_boundedInvexWitness : IncreasingAtInfinity boundedInvexWitness := by
  intro x
  refine ⟨Metric.closedBall (0 : ℝ) (|x| + 1), isCompact_closedBall 0 (|x| + 1), fun z hz ↦ ?_⟩
  simp only [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs, not_le] at hz
  have habs : |x| < |z| := by linarith [abs_nonneg x]
  have hsq : x ^ 2 < z ^ 2 := sq_lt_sq.mpr habs
  have hexp : Real.exp (-(z ^ 2)) < Real.exp (-(x ^ 2)) := Real.exp_lt_exp.mpr (neg_lt_neg hsq)
  simp only [boundedInvexWitness_apply]
  linarith

/-- `VariationalAnalysis.boundedInvexWitness` takes all values in `[0, 1)`. -/
theorem boundedInvexWitness_mem_Ico (x : ℝ) : boundedInvexWitness x ∈ Ico (0 : ℝ) 1 := by
  refine ⟨?_, ?_⟩
  · simp only [boundedInvexWitness_apply, sub_nonneg]
    exact Real.exp_le_one_iff.mpr (neg_nonpos.mpr (sq_nonneg x))
  · simp only [boundedInvexWitness_apply, sub_lt_self_iff]
    exact Real.exp_pos _

/-- `VariationalAnalysis.boundedInvexWitness` is not coercive (`¬ Tendsto ... atTop atTop`),
witnessing that `VariationalAnalysis.IncreasingAtInfinity` is strictly weaker than coercivity. -/
theorem not_tendsto_atTop_boundedInvexWitness :
    ¬ Tendsto boundedInvexWitness atTop atTop := by
  intro h
  obtain ⟨x, hx⟩ := (h.eventually (Ici_mem_atTop (1 : ℝ))).exists
  exact (boundedInvexWitness_mem_Ico x).2.not_ge hx

/-- `VariationalAnalysis.boundedInvexWitness` attains its global minimum at `0`. -/
theorem isMinOn_boundedInvexWitness_zero : IsMinOn boundedInvexWitness univ 0 := by
  intro y _
  exact (by simp [boundedInvexWitness_apply] : boundedInvexWitness 0 = 0).trans_le
    (boundedInvexWitness_mem_Ico y).1

/-- Classical 1D double-well witness `x ↦ (x ^ 2 - 1) ^ 2` for Katriel's topological Mountain Pass
theorem separating `-1` and `1` across `{0}`. -/
def doubleWellWitness (x : ℝ) : ℝ :=
  (x ^ 2 - 1) ^ 2

/-- Definitional equality for `VariationalAnalysis.doubleWellWitness`. -/
theorem doubleWellWitness_def (x : ℝ) :
    doubleWellWitness x = (x ^ 2 - 1) ^ 2 :=
  rfl

/-- Evaluation lemma for `VariationalAnalysis.doubleWellWitness`. -/
@[simp, grind =]
theorem doubleWellWitness_apply (x : ℝ) :
    doubleWellWitness x = (x ^ 2 - 1) ^ 2 :=
  rfl

/-- `VariationalAnalysis.doubleWellWitness` is $C^1$ on `ℝ`. -/
theorem contDiff_doubleWellWitness : ContDiff ℝ 1 doubleWellWitness :=
  ((contDiff_id.pow 2).sub contDiff_const).pow 2

/-- `VariationalAnalysis.doubleWellWitness` is increasing at infinity on `ℝ`. -/
theorem increasingAtInfinity_doubleWellWitness : IncreasingAtInfinity doubleWellWitness := by
  intro x
  refine ⟨Metric.closedBall (0 : ℝ) (max |x| 2),
    isCompact_closedBall 0 (max |x| 2), fun z hz ↦ ?_⟩
  simp only [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs, not_le] at hz
  have hx_lt_z : |x| < |z| := (le_max_left |x| 2).trans_lt hz
  have h2_lt_z : 2 < |z| := (le_max_right |x| 2).trans_lt hz
  have hsq_x : x ^ 2 < z ^ 2 := sq_lt_sq.mpr hx_lt_z
  have hsq_4 : 4 < z ^ 2 := by
    nlinarith [sq_abs z]
  have habs_lt : |x ^ 2 - 1| < |z ^ 2 - 1| := by
    rw [abs_of_pos (by linarith : 0 < z ^ 2 - 1), abs_sub_lt_iff]
    constructor <;> linarith [sq_nonneg x]
  simpa only [doubleWellWitness_apply] using sq_lt_sq.mpr habs_lt

/-- Applying `VariationalAnalysis.katriel_mountain_pass` to `VariationalAnalysis.doubleWellWitness`
with barrier `{0}` separating `-1` and `1` produces a critical point `x₂` with
`0 < doubleWellWitness x₂`. -/
theorem exists_critical_point_doubleWellWitness :
    ∃ x₂ : ℝ, fderiv ℝ doubleWellWitness x₂ = 0 ∧ 0 < doubleWellWitness x₂ := by
  have hx₀ : (-1 : ℝ) ∈ ({(0 : ℝ)}ᶜ : Set ℝ) := by simp
  have hx₁ : (1 : ℝ) ∈ ({(0 : ℝ)}ᶜ : Set ℝ) := by simp
  have hsep : connectedComponentIn ({(0 : ℝ)}ᶜ : Set ℝ) (-1) ≠
      connectedComponentIn ({(0 : ℝ)}ᶜ : Set ℝ) 1 := by
    intro heq
    have hsub := connectedComponentIn_subset ({(0 : ℝ)}ᶜ : Set ℝ) (-1)
    have hcov : connectedComponentIn ({(0 : ℝ)}ᶜ : Set ℝ) (-1) ⊆ Iio (0 : ℝ) ∪ Ioi (0 : ℝ) :=
      fun z hz ↦ lt_or_gt_of_ne (by simpa using hsub hz)
    obtain ⟨w, -, hw1, hw2⟩ := isPreconnected_connectedComponentIn (Iio (0 : ℝ)) (Ioi (0 : ℝ))
      isOpen_Iio isOpen_Ioi hcov
      ⟨-1, mem_connectedComponentIn hx₀, by norm_num⟩
      ⟨1, heq ▸ mem_connectedComponentIn hx₁, by norm_num⟩
    exact (hw1.trans hw2).false
  have hval : max (doubleWellWitness (-1)) (doubleWellWitness 1) <
      sInf (doubleWellWitness '' {(0 : ℝ)}) := by
    have h_m1 : doubleWellWitness (-1) = 0 := by norm_num [doubleWellWitness]
    have h_1 : doubleWellWitness 1 = 0 := by norm_num [doubleWellWitness]
    have himg : doubleWellWitness '' {(0 : ℝ)} = {(1 : ℝ)} := by
      ext y; simp [doubleWellWitness]
    rw [h_m1, h_1, himg, csInf_singleton]
    norm_num
  obtain ⟨x₂, hcrit, hgt⟩ := katriel_mountain_pass contDiff_doubleWellWitness
    increasingAtInfinity_doubleWellWitness hx₀ hx₁ hsep hval
  have hmax0 : max (doubleWellWitness (-1)) (doubleWellWitness 1) = 0 := by
    norm_num [doubleWellWitness]
  exact ⟨x₂, hcrit, hmax0 ▸ hgt⟩

/-- Planar smooth sharpness witness `p ↦ Real.exp (p 1) - p 0 ^ 2` having no critical points yet
satisfying the barrier geometry of Katriel's Mountain Pass theorem across `{p | p 0 = 0}`. -/
def expQuadNoCriticalWitness (p : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  Real.exp (p 1) - p 0 ^ 2

/-- Definitional equality for `VariationalAnalysis.expQuadNoCriticalWitness`. -/
theorem expQuadNoCriticalWitness_def (p : EuclideanSpace ℝ (Fin 2)) :
    expQuadNoCriticalWitness p = Real.exp (p 1) - p 0 ^ 2 :=
  rfl

/-- Evaluation lemma for `VariationalAnalysis.expQuadNoCriticalWitness`. -/
@[simp, grind =]
theorem expQuadNoCriticalWitness_apply (p : EuclideanSpace ℝ (Fin 2)) :
    expQuadNoCriticalWitness p = Real.exp (p 1) - p 0 ^ 2 :=
  rfl

/-- `VariationalAnalysis.expQuadNoCriticalWitness` is $C^1$ on `EuclideanSpace ℝ (Fin 2)`. -/
theorem contDiff_expQuadNoCriticalWitness : ContDiff ℝ 1 expQuadNoCriticalWitness := by
  have hp0 : ContDiff ℝ 1 (fun p : EuclideanSpace ℝ (Fin 2) ↦ p 0) :=
    (EuclideanSpace.proj 0 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).contDiff
  have hp1 : ContDiff ℝ 1 (fun p : EuclideanSpace ℝ (Fin 2) ↦ p 1) :=
    (EuclideanSpace.proj 1 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).contDiff
  exact (Real.contDiff_exp.comp hp1).sub (hp0.pow 2)

/-- `VariationalAnalysis.expQuadNoCriticalWitness` is not increasing at infinity. -/
theorem not_increasingAtInfinity_expQuadNoCriticalWitness :
    ¬ IncreasingAtInfinity expQuadNoCriticalWitness := by
  rw [increasingAtInfinity_iff_forall_exists_norm_lt]
  push Not
  refine ⟨0, fun R ↦ ⟨WithLp.toLp 2 ![max R 0 + 2, 0], ?_, ?_⟩⟩
  · have hnorm : ‖(WithLp.toLp 2 ![max R 0 + 2, (0 : ℝ)] : EuclideanSpace ℝ (Fin 2))‖ =
        max R 0 + 2 := by
      rw [EuclideanSpace.norm_eq]
      simp [Fin.sum_univ_two, Real.sqrt_sq (by positivity : 0 ≤ max R 0 + 2)]
    rw [hnorm]
    linarith [le_max_left R 0]
  · simp only [expQuadNoCriticalWitness_apply, PiLp.zero_apply, Real.exp_zero, ne_eq,
      OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, sub_zero, Matrix.cons_val_one,
      Matrix.cons_val_zero]
    nlinarith [le_max_right R 0]

/-- `VariationalAnalysis.expQuadNoCriticalWitness` satisfies the topological barrier separation
and value gap hypotheses of `VariationalAnalysis.katriel_mountain_pass` across `{p | p 0 = 0}`
between `(-2, 0)` and `(2, 0)`, yet admits no critical points, showing that
`VariationalAnalysis.IncreasingAtInfinity` cannot be dropped. -/
theorem not_katriel_of_not_increasingAtInfinity :
    let S : Set (EuclideanSpace ℝ (Fin 2)) := {p | p 0 = 0}
    let x₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![-2, 0]
    let x₁ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![2, 0]
    x₀ ∈ Sᶜ ∧ x₁ ∈ Sᶜ ∧
      connectedComponentIn Sᶜ x₀ ≠ connectedComponentIn Sᶜ x₁ ∧
      max (expQuadNoCriticalWitness x₀) (expQuadNoCriticalWitness x₁) <
        sInf (expQuadNoCriticalWitness '' S) ∧
      ∀ x₂ : EuclideanSpace ℝ (Fin 2), fderiv ℝ expQuadNoCriticalWitness x₂ ≠ 0 := by
  intro S x₀ x₁
  have hx₀ : x₀ ∈ Sᶜ := by simp [S, x₀]
  have hx₁ : x₁ ∈ Sᶜ := by simp [S, x₁]
  have hsep : connectedComponentIn Sᶜ x₀ ≠ connectedComponentIn Sᶜ x₁ := by
    intro heq
    let U₀ : Set (EuclideanSpace ℝ (Fin 2)) := {p | p 0 < 0}
    let U₁ : Set (EuclideanSpace ℝ (Fin 2)) := {p | 0 < p 0}
    have hp0_cont : Continuous (fun p : EuclideanSpace ℝ (Fin 2) ↦ p 0) :=
      (EuclideanSpace.proj 0 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).continuous
    have hcov : connectedComponentIn Sᶜ x₀ ⊆ U₀ ∪ U₁ := fun z hz ↦ by
      simpa [U₀, U₁] using lt_or_gt_of_ne (by simpa [S] using connectedComponentIn_subset Sᶜ x₀ hz)
    obtain ⟨w, -, hw₀, hw₁⟩ := isPreconnected_connectedComponentIn U₀ U₁
      (isOpen_lt hp0_cont continuous_const) (isOpen_lt continuous_const hp0_cont) hcov
      ⟨x₀, mem_connectedComponentIn hx₀, by simp [U₀, x₀]⟩
      ⟨x₁, heq ▸ mem_connectedComponentIn hx₁, by simp [U₁, x₁]⟩
    exact (show (w 0 : ℝ) < 0 from hw₀).trans (show 0 < w 0 from hw₁) |>.false
  have hval : max (expQuadNoCriticalWitness x₀) (expQuadNoCriticalWitness x₁) <
      sInf (expQuadNoCriticalWitness '' S) := by
    have hx₀_val : expQuadNoCriticalWitness x₀ = -3 := by
      simp [expQuadNoCriticalWitness_apply, x₀]; norm_num
    have hx₁_val : expQuadNoCriticalWitness x₁ = -3 := by
      simp [expQuadNoCriticalWitness_apply, x₁]; norm_num
    have hsInf_nn : 0 ≤ sInf (expQuadNoCriticalWitness '' S) := by
      refine le_csInf ⟨expQuadNoCriticalWitness 0, 0, rfl, rfl⟩ ?_
      rintro _ ⟨p, hp, rfl⟩
      have hp0 : p 0 = 0 := hp
      simp [expQuadNoCriticalWitness_apply, hp0, (Real.exp_pos (p 1)).le]
    rw [hx₀_val, hx₁_val, max_self]
    linarith
  refine ⟨hx₀, hx₁, hsep, hval, fun p hcrit ↦ ?_⟩
  let e₁ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![0, 1]
  have hdiff : Differentiable ℝ expQuadNoCriticalWitness :=
    contDiff_expQuadNoCriticalWitness.differentiable one_ne_zero
  have hray :
      HasDerivAt (fun t : ℝ ↦ expQuadNoCriticalWitness (p + t • e₁)) (Real.exp (p 1)) 0 := by
    have hcomp : (fun t : ℝ ↦ expQuadNoCriticalWitness (p + t • e₁)) =
        fun t : ℝ ↦ Real.exp (p 1 + t) - p 0 ^ 2 := by
      ext t
      simp [expQuadNoCriticalWitness_apply, e₁]
    rw [hcomp]
    have harg : HasDerivAt (fun t : ℝ ↦ p 1 + t) 1 0 := (hasDerivAt_id' (0 : ℝ)).const_add (p 1)
    simpa only [add_zero, mul_one] using harg.exp.sub_const (p 0 ^ 2)
  have hfderiv : HasDerivAt (fun t : ℝ ↦ expQuadNoCriticalWitness (p + t • e₁))
      (fderiv ℝ expQuadNoCriticalWitness p e₁) 0 := by
    have hline : HasDerivAt (fun t : ℝ ↦ p + t • e₁) e₁ 0 := by
      simpa only [one_smul] using ((hasDerivAt_id' (0 : ℝ)).smul_const e₁).const_add p
    have hf₀ : HasFDerivAt expQuadNoCriticalWitness
        (fderiv ℝ expQuadNoCriticalWitness p) (p + (0 : ℝ) • e₁) := by
      simpa only [zero_smul, add_zero] using (hdiff p).hasFDerivAt
    exact hf₀.comp_hasDerivAt 0 hline
  have heq : fderiv ℝ expQuadNoCriticalWitness p e₁ = Real.exp (p 1) := hfderiv.unique hray
  have h0 : fderiv ℝ expQuadNoCriticalWitness p e₁ = 0 := by rw [hcrit]; rfl
  exact Real.exp_ne_zero (p 1) (heq ▸ h0)

end Witnesses

end VariationalAnalysis
