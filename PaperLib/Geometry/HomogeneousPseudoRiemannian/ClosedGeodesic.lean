/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Geometry.Lorentzian.Basic
public import PaperLib.Geometry.PseudoRiemannian.CurveBitension
public import PaperLib.Geometry.PseudoRiemannian.Geodesic
public import TauCeti.Geometry.Manifold.Instances.AddCircle

import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Analysis.InnerProductSpace.ProdL2
import Mathlib.Analysis.Normed.Lp.ProdLp
import Mathlib.Geometry.Manifold.VectorField.Pullback
import Mathlib.Topology.Order.IntermediateValue
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.AlongCurve.Pullback
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.LeviCivita.Basic
import TauCeti.Geometry.Manifold.VectorBundle.SectionAlongCurve.Tangent
import TauCeti.Geometry.Manifold.VectorBundle.Tangent.Prod.Basic
import TauCeti.Geometry.Manifold.VectorBundle.Trivialization

/-!
# Closed, Periodic, and Weakly Closed Geodesics on Pseudo-Riemannian Manifolds

Intrinsic theory of closed, periodic, and weakly closed geodesics on smooth pseudo-Riemannian
manifolds `(M, g)` (`TauCeti.Manifold.ContMDiffNondegenerateMetric`), local-isometry and covering
pushforwards, and concrete base-case sharpness models.

## Main declarations

* `IsClosedPseudoGeodesicOn`, `IsPeriodicPseudoGeodesic`, `IsClosedPseudoGeodesic`,
  `HasClosedPseudoGeodesic`, `HasSpacelikeClosedPseudoGeodesic`, `HasTimelikeClosedPseudoGeodesic`,
  `HasNullClosedPseudoGeodesic`, `IsWeaklyClosedPseudoGeodesicOn`, `HasWeaklyClosedPseudoGeodesic`
  (in `TauCeti.Manifold.ContMDiffNondegenerateMetric`).
* `exists_isPeriodicPseudoGeodesic_of_isClosedPseudoGeodesicOn`,
  `hasClosedPseudoGeodesic_iff_exists_isClosedPseudoGeodesicOn`, `pos_of_velocity_eq_smul`,
  `IsWeaklyClosedPseudoGeodesicOn.isNullAt`, `pseudoGeodesicInterval_ne_univ_of_velocity_eq_smul`,
  `HasWeaklyClosedPseudoGeodesic.not_isLightlikeGeodesicComplete`,
  `HasWeaklyClosedPseudoGeodesic.not_isPseudoGeodesicComplete`.
* `IsPseudoLocalIsometry` and its geodesic, causal, signature, and deck-pushforward theorems.
* `TauCeti.Manifold.minkowskiPlaneMetric`, `TauCeti.Manifold.flatLorentzTorus2Metric`,
  `TauCeti.Manifold.circleRiemannianNondegenerateMetric`, and their witness theorems.

## References

* Souheib Allout, Abderrahmane Belkacem, Abdelghani Zeghib, *On closed geodesics in Lorentz
  manifolds*, arXiv:2307.16810 (2023) (source licensed under CC BY 4.0).
-/

@[expose] public section

open CovariantDerivative FiberBundle Filter Function Manifold Set Topology
open scoped ContDiff Manifold Topology

noncomputable section

namespace TauCeti.Manifold.ContMDiffNondegenerateMetric

/-! ### 1. Closed, Periodic, and Weakly Closed Geodesics -/

section Defs

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  (g : ContMDiffNondegenerateMetric (I := I) (M := M))

/-- A curve `γ : ℝ → M` is a *closed pseudo-Riemannian geodesic on `s`* if `γ` is a geodesic on
`s` with matching base point and nonzero velocity at two distinct parameters `t₁, t₂ ∈ s`. -/
def IsClosedPseudoGeodesicOn (γ : ℝ → M) (s : Set ℝ) : Prop :=
  g.leviCivitaConnection.IsGeodesicOn γ s ∧ ∃ t₁ ∈ s, ∃ t₂ ∈ s,
    t₁ ≠ t₂ ∧ γ t₁ = γ t₂ ∧ curveVelocityWithin I γ s t₂ ≠ 0 ∧
      curveVelocityWithin I γ s t₁ = curveVelocityWithin I γ s t₂

theorem isClosedPseudoGeodesicOn_def (γ : ℝ → M) (s : Set ℝ) :
    g.IsClosedPseudoGeodesicOn γ s = (g.leviCivitaConnection.IsGeodesicOn γ s ∧ ∃ t₁ ∈ s, ∃ t₂ ∈ s,
      t₁ ≠ t₂ ∧ γ t₁ = γ t₂ ∧ curveVelocityWithin I γ s t₂ ≠ 0 ∧
        curveVelocityWithin I γ s t₁ = curveVelocityWithin I γ s t₂) := rfl

@[simp, grind =] theorem isClosedPseudoGeodesicOn_iff {γ : ℝ → M} {s : Set ℝ} :
    g.IsClosedPseudoGeodesicOn γ s ↔ g.leviCivitaConnection.IsGeodesicOn γ s ∧ ∃ t₁ ∈ s, ∃ t₂ ∈ s,
      t₁ ≠ t₂ ∧ γ t₁ = γ t₂ ∧ curveVelocityWithin I γ s t₂ ≠ 0 ∧
        curveVelocityWithin I γ s t₁ = curveVelocityWithin I γ s t₂ := Iff.rfl

/-- An all-time curve `γ : ℝ → M` is a *periodic pseudo-Riemannian geodesic of period `T`* if
`0 < T`, `γ` is an all-time geodesic, `γ` is `T`-periodic, and `γ` has nonzero velocity at `0`. -/
def IsPeriodicPseudoGeodesic (γ : ℝ → M) (T : ℝ) : Prop :=
  0 < T ∧ g.leviCivitaConnection.IsGeodesicOn γ univ ∧ Periodic γ T ∧ curveVelocity I γ 0 ≠ 0

theorem isPeriodicPseudoGeodesic_def (γ : ℝ → M) (T : ℝ) :
    g.IsPeriodicPseudoGeodesic γ T =
      (0 < T ∧ g.leviCivitaConnection.IsGeodesicOn γ univ ∧
        Periodic γ T ∧ curveVelocity I γ 0 ≠ 0) := rfl

@[simp, grind =] theorem isPeriodicPseudoGeodesic_iff {γ : ℝ → M} {T : ℝ} :
    g.IsPeriodicPseudoGeodesic γ T ↔
      0 < T ∧ g.leviCivitaConnection.IsGeodesicOn γ univ ∧
        Periodic γ T ∧ curveVelocity I γ 0 ≠ 0 := Iff.rfl

/-- An all-time curve `γ : ℝ → M` is a *closed pseudo-Riemannian geodesic* if it is a periodic
pseudo-Riemannian geodesic of some positive period `T > 0`. -/
def IsClosedPseudoGeodesic (γ : ℝ → M) : Prop := ∃ T : ℝ, g.IsPeriodicPseudoGeodesic γ T

theorem isClosedPseudoGeodesic_def (γ : ℝ → M) :
    g.IsClosedPseudoGeodesic γ = ∃ T : ℝ, g.IsPeriodicPseudoGeodesic γ T := rfl

@[simp, grind =] theorem isClosedPseudoGeodesic_iff {γ : ℝ → M} :
    g.IsClosedPseudoGeodesic γ ↔ ∃ T : ℝ, g.IsPeriodicPseudoGeodesic γ T := Iff.rfl

/-- `(M, g)` admits a closed pseudo-Riemannian geodesic. -/
def HasClosedPseudoGeodesic : Prop := ∃ γ : ℝ → M, g.IsClosedPseudoGeodesic γ

theorem hasClosedPseudoGeodesic_def :
    g.HasClosedPseudoGeodesic = ∃ γ : ℝ → M, g.IsClosedPseudoGeodesic γ := rfl

@[simp, grind =] theorem hasClosedPseudoGeodesic_iff :
    g.HasClosedPseudoGeodesic ↔ ∃ γ : ℝ → M, g.IsClosedPseudoGeodesic γ := Iff.rfl

/-- `(M, g)` admits a spacelike closed pseudo-Riemannian geodesic. -/
def HasSpacelikeClosedPseudoGeodesic : Prop :=
  ∃ γ : ℝ → M, g.IsClosedPseudoGeodesic γ ∧ g.IsSpacelikeAt (γ 0) (curveVelocity I γ 0)

theorem hasSpacelikeClosedPseudoGeodesic_def :
    g.HasSpacelikeClosedPseudoGeodesic =
      ∃ γ : ℝ → M, g.IsClosedPseudoGeodesic γ ∧ g.IsSpacelikeAt (γ 0) (curveVelocity I γ 0) := rfl

@[simp, grind =] theorem hasSpacelikeClosedPseudoGeodesic_iff :
    g.HasSpacelikeClosedPseudoGeodesic ↔
      ∃ γ : ℝ → M, g.IsClosedPseudoGeodesic γ ∧ g.IsSpacelikeAt (γ 0) (curveVelocity I γ 0) :=
  Iff.rfl

/-- `(M, g)` admits a timelike closed pseudo-Riemannian geodesic. -/
def HasTimelikeClosedPseudoGeodesic : Prop :=
  ∃ γ : ℝ → M, g.IsClosedPseudoGeodesic γ ∧ g.IsTimelikeAt (γ 0) (curveVelocity I γ 0)

theorem hasTimelikeClosedPseudoGeodesic_def :
    g.HasTimelikeClosedPseudoGeodesic =
      ∃ γ : ℝ → M, g.IsClosedPseudoGeodesic γ ∧ g.IsTimelikeAt (γ 0) (curveVelocity I γ 0) := rfl

@[simp, grind =] theorem hasTimelikeClosedPseudoGeodesic_iff :
    g.HasTimelikeClosedPseudoGeodesic ↔
      ∃ γ : ℝ → M, g.IsClosedPseudoGeodesic γ ∧ g.IsTimelikeAt (γ 0) (curveVelocity I γ 0) :=
  Iff.rfl

/-- `(M, g)` admits a null (lightlike) closed pseudo-Riemannian geodesic. -/
def HasNullClosedPseudoGeodesic : Prop :=
  ∃ γ : ℝ → M, g.IsClosedPseudoGeodesic γ ∧ g.IsNullAt (γ 0) (curveVelocity I γ 0)

theorem hasNullClosedPseudoGeodesic_def :
    g.HasNullClosedPseudoGeodesic =
      ∃ γ : ℝ → M, g.IsClosedPseudoGeodesic γ ∧ g.IsNullAt (γ 0) (curveVelocity I γ 0) := rfl

@[simp, grind =] theorem hasNullClosedPseudoGeodesic_iff :
    g.HasNullClosedPseudoGeodesic ↔
      ∃ γ : ℝ → M, g.IsClosedPseudoGeodesic γ ∧ g.IsNullAt (γ 0) (curveVelocity I γ 0) := Iff.rfl

/-- Every spacelike closed geodesic witnesses `HasClosedPseudoGeodesic`. -/
theorem HasSpacelikeClosedPseudoGeodesic.hasClosedPseudoGeodesic
    {g : ContMDiffNondegenerateMetric (I := I) (M := M)}
    (h : g.HasSpacelikeClosedPseudoGeodesic) : g.HasClosedPseudoGeodesic :=
  let ⟨γ, hγ, _⟩ := h; ⟨γ, hγ⟩

/-- Every timelike closed geodesic witnesses `HasClosedPseudoGeodesic`. -/
theorem HasTimelikeClosedPseudoGeodesic.hasClosedPseudoGeodesic
    {g : ContMDiffNondegenerateMetric (I := I) (M := M)}
    (h : g.HasTimelikeClosedPseudoGeodesic) : g.HasClosedPseudoGeodesic :=
  let ⟨γ, hγ, _⟩ := h; ⟨γ, hγ⟩

/-- Every null closed geodesic witnesses `HasClosedPseudoGeodesic`. -/
theorem HasNullClosedPseudoGeodesic.hasClosedPseudoGeodesic
    {g : ContMDiffNondegenerateMetric (I := I) (M := M)}
    (h : g.HasNullClosedPseudoGeodesic) : g.HasClosedPseudoGeodesic :=
  let ⟨γ, hγ, _⟩ := h; ⟨γ, hγ⟩

/-- Causal trichotomy: `(M, g)` admits a closed geodesic iff it admits a spacelike, timelike, or
null closed geodesic. -/
theorem hasClosedPseudoGeodesic_iff_spacelike_or_timelike_or_null :
    g.HasClosedPseudoGeodesic ↔ g.HasSpacelikeClosedPseudoGeodesic ∨
      g.HasTimelikeClosedPseudoGeodesic ∨ g.HasNullClosedPseudoGeodesic := by
  refine ⟨fun ⟨γ, hγ⟩ ↦ ?_, fun h ↦ ?_⟩
  · rcases g.isSpacelikeAt_or_isTimelikeAt_or_isNullAt (γ 0) (curveVelocity I γ 0) with h | h | h
    · exact Or.inl ⟨γ, hγ, h⟩
    · exact Or.inr (Or.inl ⟨γ, hγ, h⟩)
    · exact Or.inr (Or.inr ⟨γ, hγ, h⟩)
  · rcases h with h | h | h <;> exact h.hasClosedPseudoGeodesic

/-- A curve `γ : ℝ → M` is a *weakly closed pseudo-Riemannian geodesic on `s`* if `γ` is a
geodesic on `s` and there exist `t₁, t₂ ∈ s` (`t₁ ≠ t₂`) and `μ ≠ 1` with `γ t₁ = γ t₂`,
`γ' t₂ ≠ 0`, and `γ' t₁ = μ • γ' t₂`. -/
def IsWeaklyClosedPseudoGeodesicOn (γ : ℝ → M) (s : Set ℝ) : Prop :=
  g.leviCivitaConnection.IsGeodesicOn γ s ∧ ∃ t₁ ∈ s, ∃ t₂ ∈ s, ∃ μ : ℝ,
    t₁ ≠ t₂ ∧ μ ≠ 1 ∧ γ t₁ = γ t₂ ∧ curveVelocityWithin I γ s t₂ ≠ 0 ∧
      curveVelocityWithin I γ s t₁ = μ • curveVelocityWithin I γ s t₂

theorem isWeaklyClosedPseudoGeodesicOn_def (γ : ℝ → M) (s : Set ℝ) :
    g.IsWeaklyClosedPseudoGeodesicOn γ s =
      (g.leviCivitaConnection.IsGeodesicOn γ s ∧ ∃ t₁ ∈ s, ∃ t₂ ∈ s, ∃ μ : ℝ,
        t₁ ≠ t₂ ∧ μ ≠ 1 ∧ γ t₁ = γ t₂ ∧ curveVelocityWithin I γ s t₂ ≠ 0 ∧
          curveVelocityWithin I γ s t₁ = μ • curveVelocityWithin I γ s t₂) := rfl

@[simp, grind =] theorem isWeaklyClosedPseudoGeodesicOn_iff {γ : ℝ → M} {s : Set ℝ} :
    g.IsWeaklyClosedPseudoGeodesicOn γ s ↔
      g.leviCivitaConnection.IsGeodesicOn γ s ∧ ∃ t₁ ∈ s, ∃ t₂ ∈ s, ∃ μ : ℝ,
        t₁ ≠ t₂ ∧ μ ≠ 1 ∧ γ t₁ = γ t₂ ∧ curveVelocityWithin I γ s t₂ ≠ 0 ∧
          curveVelocityWithin I γ s t₁ = μ • curveVelocityWithin I γ s t₂ := Iff.rfl

/-- `(M, g)` admits a weakly closed pseudo-Riemannian geodesic on some nonempty `Ioo a b`. -/
def HasWeaklyClosedPseudoGeodesic : Prop :=
  ∃ a b : ℝ, a < b ∧ ∃ γ : ℝ → M, g.IsWeaklyClosedPseudoGeodesicOn γ (Ioo a b)

theorem hasWeaklyClosedPseudoGeodesic_def :
    g.HasWeaklyClosedPseudoGeodesic =
      ∃ a b : ℝ, a < b ∧ ∃ γ : ℝ → M, g.IsWeaklyClosedPseudoGeodesicOn γ (Ioo a b) := rfl

@[simp, grind =] theorem hasWeaklyClosedPseudoGeodesic_iff :
    g.HasWeaklyClosedPseudoGeodesic ↔
      ∃ a b : ℝ, a < b ∧ ∃ γ : ℝ → M, g.IsWeaklyClosedPseudoGeodesicOn γ (Ioo a b) := Iff.rfl

end Defs

/-! ### 2. Open-Interval to All-Time Periodic Extension -/

private theorem exists_Ioo_collar {s : Set ℝ} (hs : IsOpen s) (hord : s.OrdConnected)
    {t₁ t₂ : ℝ} (ht₁ : t₁ ∈ s) (ht₂ : t₂ ∈ s) :
    ∃ δ : ℝ, 0 < δ ∧ Ioo (min t₁ t₂ - δ) (max t₁ t₂ + δ) ⊆ s := by
  have hu₁ : min t₁ t₂ ∈ s := by rcases min_choice t₁ t₂ with h | h <;> rwa [h]
  have hu₂ : max t₁ t₂ ∈ s := by rcases max_choice t₁ t₂ with h | h <;> rwa [h]
  obtain ⟨r₁, hr₁_pos, hr₁⟩ := Metric.isOpen_iff.mp hs (min t₁ t₂) hu₁
  obtain ⟨r₂, hr₂_pos, hr₂⟩ := Metric.isOpen_iff.mp hs (max t₁ t₂) hu₂
  let δ := min r₁ r₂ / 2; have hδ : 0 < δ := half_pos (lt_min hr₁_pos hr₂_pos)
  refine ⟨δ, hδ, Ioo_subset_Icc_self.trans (hord.out (hr₁ ?_) (hr₂ ?_))⟩
  · rw [Metric.mem_ball, Real.dist_eq, sub_sub_cancel_left, abs_neg, abs_of_pos hδ]
    exact (half_lt_self (lt_min hr₁_pos hr₂_pos)).trans_le (min_le_left _ _)
  · rw [Metric.mem_ball, Real.dist_eq, add_sub_cancel_left, abs_of_pos hδ]
    exact (half_lt_self (lt_min hr₁_pos hr₂_pos)).trans_le (min_le_right _ _)

private theorem curveVelocity_eq_of_eventuallyEq {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] {γ₁ γ₂ : ℝ → M} {t : ℝ}
    (h : γ₁ =ᶠ[𝓝 t] γ₂) : (curveVelocity I γ₁ t : E) = (curveVelocity I γ₂ t : E) := by
  have hlift : curveVelocityLiftWithin I γ₁ univ t = curveVelocityLiftWithin I γ₂ univ t :=
    Filter.EventuallyEq.curveVelocityLiftWithin_eq (by simpa using h) h.self_of_nhds
  rw [curveVelocityLiftWithin_apply, curveVelocityLiftWithin_apply, curveVelocityWithin_univ,
    curveVelocityWithin_univ] at hlift
  exact eq_of_heq (Bundle.TotalSpace.ext_iff.mp hlift).2

private theorem curveVelocity_comp_affine {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] {γ : ℝ → M} (a b t : ℝ)
    (hγ : MDifferentiableAt 𝓘(ℝ, ℝ) I γ (a * t + b)) :
    (curveVelocity I (γ ∘ fun r ↦ a * r + b) t : E) = a • (curveVelocity I γ (a * t + b) : E) :=
  curveVelocity_comp (I := I) (γ := γ)
    (by simpa using ((hasDerivAt_id' t).const_mul a).add_const b) hγ

private theorem curveVelocity_eq_zero_of_eqOn_comp_affine {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] {γ : ℝ → M} {J : Set ℝ} (hJ : IsOpen J)
    {a₁ b₁ a₂ b₂ r₀ : ℝ} (hr₀ : r₀ ∈ J) (hne : a₁ ≠ a₂)
    (heq : EqOn (γ ∘ fun r ↦ a₁ * r + b₁) (γ ∘ fun r ↦ a₂ * r + b₂) J)
    (harg : a₁ * r₀ + b₁ = a₂ * r₀ + b₂) (hmd : MDifferentiableAt 𝓘(ℝ, ℝ) I γ (a₂ * r₀ + b₂)) :
    curveVelocity I γ (a₂ * r₀ + b₂) = 0 := by
  have hd₁ := curveVelocity_comp_affine I a₁ b₁ r₀ (by rwa [harg])
  have hd₂ := curveVelocity_comp_affine I a₂ b₂ r₀ hmd
  have hvm := curveVelocity_eq_of_eventuallyEq I (eventuallyEq_of_mem (hJ.mem_nhds hr₀) heq)
  have harg_v := congrArg (fun r ↦ (curveVelocity I γ r : E)) harg
  have hsmul : a₁ • (curveVelocity I γ (a₂ * r₀ + b₂) : E) =
      a₂ • (curveVelocity I γ (a₂ * r₀ + b₂) : E) :=
    (congrArg (a₁ • ·) harg_v.symm).trans (hd₁.symm.trans (hvm.trans hd₂))
  have hzero : (a₁ - a₂) • (curveVelocity I γ (a₂ * r₀ + b₂) : E) = 0 := by
    rw [sub_smul, hsmul, sub_self]
  exact (smul_eq_zero.mp hzero).resolve_left (sub_ne_zero.mpr hne)

private theorem apply_eq_of_eq {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    {x₁ x₂ : M} {u₁ v₁ : TangentSpace I x₁} {u₂ v₂ : TangentSpace I x₂}
    (hx : x₁ = x₂) (hu : (u₁ : E) = (u₂ : E)) (hv : (v₁ : E) = (v₂ : E)) :
    g x₁ u₁ v₁ = g x₂ u₂ v₂ := by
  subst hx; have hu' : u₁ = u₂ := hu; have hv' : v₁ = v₂ := hv; rw [hu', hv']

section PeriodicityHelpers

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {g : ContMDiffNondegenerateMetric (I := I) (M := M)}

private theorem isPseudoGeodesicCurveOnFrom_of_curveFrom {γ : ℝ → M} {p : M}
    {v : TangentSpace I p} {J : Set ℝ} (hγ : g.IsPseudoGeodesicCurveFrom γ p v)
    (hJ : IsOpen J) (h0 : (0 : ℝ) ∈ J) : g.IsPseudoGeodesicCurveOnFrom γ J p v := by
  have hv_eq : curveVelocityWithin I γ J 0 = curveVelocityWithin I γ univ 0 := by
    rw [curveVelocityWithin_of_mem_nhds (hJ.mem_nhds h0), curveVelocityWithin_univ]
  exact ⟨hγ.isGeodesicOn.mono hJ.uniqueDiffOn (subset_univ _), h0,
    (congrArg (Bundle.TotalSpace.mk' E (γ 0)) hv_eq).trans hγ.initial_eq⟩

/-- A periodic pseudo-Riemannian geodesic has `T`-periodic `curveVelocity`. -/
theorem IsPeriodicPseudoGeodesic.curveVelocity_add_period {γ : ℝ → M} {T : ℝ}
    (h : g.IsPeriodicPseudoGeodesic γ T) (t : ℝ) :
    (curveVelocity I γ (t + T) : E) = (curveVelocity I γ t : E) := by
  have hev : (γ ∘ fun r : ℝ ↦ 1 * r + T) =ᶠ[𝓝 t] γ :=
    Filter.EventuallyEq.of_eq (funext fun r ↦ by simpa using h.2.2.1 r)
  have hmd : MDifferentiableAt 𝓘(ℝ, ℝ) I γ (1 * t + T) := by
    rw [one_mul, ← mdifferentiableWithinAt_univ]; exact h.2.1.mdifferentiableOn (t + T) (mem_univ _)
  have hcomp := curveVelocity_comp_affine I 1 T t hmd; rw [one_smul] at hcomp
  exact (congrArg (fun r ↦ (curveVelocity I γ r : E)) (by ring : 1 * t + T = t + T)).symm.trans
    (hcomp.symm.trans (curveVelocity_eq_of_eventuallyEq I hev))

/-- Every periodic pseudo-Riemannian geodesic is a closed geodesic on `univ`. -/
theorem IsPeriodicPseudoGeodesic.isClosedPseudoGeodesicOn_univ {γ : ℝ → M} {T : ℝ}
    (h : g.IsPeriodicPseudoGeodesic γ T) : g.IsClosedPseudoGeodesicOn γ univ := by
  have hvel := h.curveVelocity_add_period 0; rw [zero_add] at hvel
  refine ⟨h.2.1, 0, trivial, T, trivial, h.1.ne, (by simpa using (h.2.2.1 0).symm), ?_, ?_⟩
  · rw [curveVelocityWithin_univ]; exact fun h0 ↦ h.2.2.2 (hvel.symm.trans h0)
  · exact (show (curveVelocityWithin I γ univ 0 : E) = _ by rw [curveVelocityWithin_univ]).trans
      (hvel.symm.trans (by rw [curveVelocityWithin_univ]))

/-- `HasWeaklyClosedPseudoGeodesic` is equivalent to admitting a weakly closed geodesic on some
open order-connected subset `s ⊆ ℝ`. -/
theorem hasWeaklyClosedPseudoGeodesic_iff_exists_isOpen_ordConnected
    (g : ContMDiffNondegenerateMetric (I := I) (M := M)) :
    g.HasWeaklyClosedPseudoGeodesic ↔
      ∃ s : Set ℝ, IsOpen s ∧ s.OrdConnected ∧
        ∃ γ : ℝ → M, g.IsWeaklyClosedPseudoGeodesicOn γ s := by
  refine ⟨fun ⟨a, b, _, γ, hγ⟩ ↦ ⟨Ioo a b, isOpen_Ioo, ordConnected_Ioo, γ, hγ⟩, ?_⟩
  rintro ⟨s, hs, hord, γ, hgeo, t₁, ht₁, t₂, ht₂, μ, hne, hμ, hpt, hv₂, hmul⟩
  obtain ⟨δ, _, hsub⟩ := exists_Ioo_collar hs hord ht₁ ht₂
  set a := min t₁ t₂ - δ; set b := max t₁ t₂ + δ
  have ht₁' : t₁ ∈ Ioo a b := ⟨by linarith [min_le_left t₁ t₂], by linarith [le_max_left t₁ t₂]⟩
  have ht₂' : t₂ ∈ Ioo a b := ⟨by linarith [min_le_right t₁ t₂], by linarith [le_max_right t₁ t₂]⟩
  have hv_eq {t} (ht : t ∈ s) (ht' : t ∈ Ioo a b) :
      curveVelocityWithin I γ (Ioo a b) t = curveVelocityWithin I γ s t := by
    rw [curveVelocityWithin_of_mem_nhds (isOpen_Ioo.mem_nhds ht'),
      curveVelocityWithin_of_mem_nhds (hs.mem_nhds ht)]
  exact ⟨a, b, by linarith [min_le_max (a := t₁) (b := t₂)],
    γ, hgeo.mono (uniqueDiffOn_Ioo a b) hsub, t₁, ht₁', t₂, ht₂', μ, hne, hμ, hpt,
    by rwa [hv_eq ht₂ ht₂'], by rw [hv_eq ht₁ ht₁', hv_eq ht₂ ht₂']; exact hmul⟩

end PeriodicityHelpers

section PeriodicityAndWeaklyClosed

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  {g : ContMDiffNondegenerateMetric (I := I) (M := M)}

private theorem eqOn_Ioo_of_curveVelocity_eq {a b t₀ : ℝ} {γ₁ γ₂ : ℝ → M} (ht₀ : t₀ ∈ Ioo a b)
    (h₁ : g.leviCivitaConnection.IsGeodesicOn γ₁ (Ioo a b))
    (h₂ : g.leviCivitaConnection.IsGeodesicOn γ₂ (Ioo a b))
    (hpt : γ₁ t₀ = γ₂ t₀) (hvel : (curveVelocity I γ₁ t₀ : E) = (curveVelocity I γ₂ t₀ : E)) :
    EqOn γ₁ γ₂ (Ioo a b) := fun τ hτ ↦ by
  have hf₁ := isPseudoGeodesicCurveOnFrom_comp_add_const h₁ ht₀
  have hf₂' := isPseudoGeodesicCurveOnFrom_comp_add_const h₂ ht₀
  simpa [Function.comp_apply, sub_add_cancel] using hf₁.eqOn_of_inter
    ⟨hf₂'.isGeodesicOn, hf₂'.zero_mem,
      hf₂'.initial_eq.trans (Bundle.TotalSpace.ext hpt.symm (heq_of_eq hvel.symm))⟩
    (show τ - t₀ ∈ Ioo (max (a - t₀) (a - t₀)) (min (b - t₀) (b - t₀)) by
      simp only [max_self, min_self]; exact ⟨by linarith [hτ.1], by linarith [hτ.2]⟩)

private theorem exists_periodic_of_Ioo {a t₁ t₂ b : ℝ} {γ : ℝ → M}
    (ha : a < t₁) (ht : t₁ < t₂) (hb : t₂ < b)
    (hγ : g.leviCivitaConnection.IsGeodesicOn γ (Ioo a b))
    (hpt : γ t₁ = γ t₂) (hv₂ : curveVelocity I γ t₂ ≠ 0)
    (hvel : (curveVelocity I γ t₁ : E) = (curveVelocity I γ t₂ : E)) :
    ∃ γ_per : ℝ → M, g.IsPeriodicPseudoGeodesic γ_per (t₂ - t₁) ∧
      γ_per 0 = γ t₁ ∧ (curveVelocity I γ_per 0 : E) = (curveVelocity I γ t₁ : E) := by
  let T : ℝ := t₂ - t₁; have hT : 0 < T := sub_pos.mpr ht
  have ht₁_mem : t₁ ∈ Ioo a b := ⟨ha, ht.trans hb⟩
  have hfrom₁ := isPseudoGeodesicCurveOnFrom_comp_add_const hγ ht₁_mem
  have hfrom₂' := isPseudoGeodesicCurveOnFrom_comp_add_const hγ ⟨ha.trans ht, hb⟩
  have hoverlap := hfrom₁.eqOn_of_inter ⟨hfrom₂'.isGeodesicOn, hfrom₂'.zero_mem,
    hfrom₂'.initial_eq.trans (Bundle.TotalSpace.ext hpt.symm (heq_of_eq hvel.symm))⟩
  let δ : ℝ := min (t₁ - a) T; have hδ : 0 < δ := lt_min (sub_pos.mpr ha) hT
  let γ_per : ℝ → M := fun t ↦ γ (t₁ + Int.fract (t / T) * T)
  have hper : Periodic γ_per T := fun t ↦ by
    dsimp only [γ_per]
    rw [show (t + T) / T = t / T + 1 by rw [add_div, div_self hT.ne'], Int.fract_add_one]
  have heq_base : EqOn γ_per (γ ∘ fun u ↦ 1 * u + t₁) (Ioo (-δ) T) := fun u hu ↦ by
    dsimp only [γ_per, Function.comp_apply]; rw [one_mul, add_comm u t₁]
    rcases le_or_gt 0 u with hu0 | hu0
    · have hfl : ⌊u / T⌋ = 0 := Int.floor_eq_iff.mpr
        ⟨by simpa using div_nonneg hu0 hT.le, by simpa using (div_lt_one hT).mpr hu.2⟩
      rw [Int.fract, hfl, Int.cast_zero, sub_zero, div_mul_cancel₀ _ hT.ne']
    · have hu_T : -T < u := lt_of_le_of_lt (neg_le_neg (min_le_right _ _)) hu.1
      have hfl : ⌊u / T⌋ = -1 := Int.floor_eq_iff.mpr
        ⟨by simpa using (le_div_iff₀ hT).mpr (by linarith : (-1 : ℝ) * T ≤ u),
          by simpa using div_neg_of_neg_of_pos hu0 hT⟩
      have heq : γ (u + t₁) = γ (u + t₂) := hoverlap
        ⟨max_lt (by linarith [hu.1, min_le_left (t₁ - a) T])
            (by linarith [hu.1, min_le_left (t₁ - a) T]), lt_min (by linarith) (by linarith)⟩
      rw [Int.fract, hfl, Int.cast_neg, Int.cast_one, sub_neg_eq_add, add_mul,
        div_mul_cancel₀ _ hT.ne', one_mul, show t₁ + (u + T) = u + t₂ by dsimp [T]; ring,
        add_comm t₁ u, heq]
  have hlocal : ∀ r : ℝ, ∃ cr : ℝ, ∃ Jr : Set ℝ, IsOpen Jr ∧ r ∈ Jr ∧
      MapsTo (fun t ↦ 1 * t + cr) Jr (Ioo a b) ∧
      EqOn γ_per (γ ∘ fun t ↦ 1 * t + cr) Jr := fun r ↦ by
    let k : ℤ := ⌊r / T⌋
    have hk_le : (k : ℝ) * T ≤ r := (le_div_iff₀ hT).mp (Int.floor_le (r / T))
    have hr_lt : r < ((k : ℝ) + 1) * T := (div_lt_iff₀ hT).mp (Int.lt_floor_add_one (r / T))
    refine ⟨t₁ - (k : ℝ) * T, Ioo ((k : ℝ) * T - δ) (((k : ℝ) + 1) * T), isOpen_Ioo,
      ⟨by linarith, hr_lt⟩, fun t ht' ↦ ⟨by linarith [ht'.1, min_le_left (t₁ - a) T],
        by dsimp [T] at ht'; linarith [ht'.2]⟩, fun t ht' ↦ ?_⟩
    have hsh : γ_per t = γ_per (t - (k : ℝ) * T) :=
      (congrArg γ_per (sub_add_cancel t ((k : ℝ) * T)).symm).trans
        (hper.int_mul k (t - (k : ℝ) * T))
    rw [hsh, heq_base ⟨by linarith [ht'.1], by linarith [ht'.2]⟩]
    dsimp only [Function.comp_apply]; congr 1; ring
  have hsm_all : ContMDiff 𝓘(ℝ, ℝ) I 2 γ_per := fun r ↦ by
    obtain ⟨cr, Jr, hJr_open, hrJr, hmapsr, heqJr⟩ := hlocal r
    exact ((hγ.comp_affine 1 cr hJr_open.uniqueDiffOn hmapsr).contMDiffOn.contMDiffAt
      (hJr_open.mem_nhds hrJr)).congr_of_eventuallyEq
        (eventuallyEq_of_mem (hJr_open.mem_nhds hrJr) heqJr)
  have hgeo_per : g.leviCivitaConnection.IsGeodesicOn γ_per univ := by
    rw [CovariantDerivative.isGeodesicOn_iff_chart uniqueDiffOn_univ]
    refine ⟨hsm_all.contMDiffOn, fun r _ ↦ ?_⟩
    obtain ⟨cr, Jr, hJr_open, hrJr, hmapsr, heqJr⟩ := hlocal r
    have hperJr : g.leviCivitaConnection.IsGeodesicOn γ_per Jr :=
      (hγ.comp_affine 1 cr hJr_open.uniqueDiffOn hmapsr).congr heqJr
    have hcr :=
      ((CovariantDerivative.isGeodesicOn_iff_chart hJr_open.uniqueDiffOn).mp hperJr).2 r hrJr
    have hd1 : derivWithin (extChartAt I (γ_per r) ∘ γ_per) Jr =ᶠ[𝓝 r]
        derivWithin (extChartAt I (γ_per r) ∘ γ_per) univ := by
      filter_upwards [hJr_open.mem_nhds hrJr] with u hu
      rw [derivWithin_of_mem_nhds (hJr_open.mem_nhds hu), derivWithin_univ]
    rw [derivWithin_of_mem_nhds (hJr_open.mem_nhds hrJr), hd1.deriv_eq, hd1.self_of_nhds] at hcr
    simpa only [derivWithin_univ] using hcr
  have h0_mem : (0 : ℝ) ∈ Ioo (-δ) T := ⟨by linarith, hT⟩
  have h1 := curveVelocity_eq_of_eventuallyEq I
    (eventuallyEq_of_mem (isOpen_Ioo.mem_nhds h0_mem) heq_base)
  have hmd : MDifferentiableAt 𝓘(ℝ, ℝ) I γ (1 * 0 + t₁) := by
    rw [one_mul, zero_add]
    exact (hγ.contMDiffOn.contMDiffAt (isOpen_Ioo.mem_nhds ht₁_mem)).mdifferentiableAt (by simp)
  have hcomp := curveVelocity_comp_affine I 1 t₁ 0 hmd; rw [one_smul] at hcomp
  have hvel0 : (curveVelocity I γ_per 0 : E) = (curveVelocity I γ t₁ : E) :=
    h1.trans (hcomp.trans (congrArg (fun r ↦ (curveVelocity I γ r : E)) (by ring)))
  exact ⟨γ_per, ⟨hT, hgeo_per, hper, fun h0 ↦ hv₂ (hvel.symm.trans (hvel0.symm.trans h0))⟩,
    by simp [γ_per, zero_div, Int.fract_zero], hvel0⟩

/-- **Periodicity of closed geodesics**: any closed pseudo-Riemannian geodesic `γ` on an open
preconnected set `s ⊆ ℝ` extends to an all-time periodic geodesic `γ_per` of positive period `T > 0`
preserving `g(γ', γ')` (and hence causal character) along `s`. -/
theorem exists_isPeriodicPseudoGeodesic_of_isClosedPseudoGeodesicOn
    {γ : ℝ → M} {s : Set ℝ} (hs : IsOpen s) (hconn : IsPreconnected s)
    (h : g.IsClosedPseudoGeodesicOn γ s) :
    ∃ (γ_per : ℝ → M) (T : ℝ), g.IsPeriodicPseudoGeodesic γ_per T ∧
      ∀ t ∈ s, g (γ_per 0) (curveVelocity I γ_per 0) (curveVelocity I γ_per 0) =
        g (γ t) (curveVelocityWithin I γ s t) (curveVelocityWithin I γ s t) := by
  obtain ⟨hgeo, t₁, ht₁, t₂, ht₂, hne, hpt, hv₂, hmul⟩ := h
  obtain ⟨δ, _, hsub⟩ := exists_Ioo_collar hs hconn.ordConnected ht₁ ht₂
  set a := min t₁ t₂ - δ; set b := max t₁ t₂ + δ
  have hgeo_ab : g.leviCivitaConnection.IsGeodesicOn γ (Ioo a b) :=
    hgeo.mono (uniqueDiffOn_Ioo a b) hsub
  have hv₁_eq := curveVelocityWithin_of_mem_nhds (I := I) (γ := γ) (hs.mem_nhds ht₁)
  have hv₂_eq := curveVelocityWithin_of_mem_nhds (I := I) (γ := γ) (hs.mem_nhds ht₂)
  have hv₂' : curveVelocity I γ t₂ ≠ 0 := by rwa [← hv₂_eq]
  have hmul' : (curveVelocity I γ t₁ : E) = (curveVelocity I γ t₂ : E) := by
    rw [← hv₁_eq, ← hv₂_eq]; exact hmul
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · obtain ⟨γ_per, hper, h0_pt, h0_vel⟩ := exists_periodic_of_Ioo
      (by linarith [min_le_left t₁ t₂]) hlt (by linarith [le_max_right t₁ t₂])
      hgeo_ab hpt hv₂' hmul'
    refine ⟨γ_per, t₂ - t₁, hper, fun t ht ↦ ?_⟩
    rw [apply_eq_of_eq g h0_pt h0_vel h0_vel, ← hv₁_eq]
    exact hgeo.apply_curveVelocityWithin_self_eq
      g.isLeviCivitaConnection_leviCivitaConnection.isMetricCompatible hconn ht₁ ht
  · obtain ⟨γ_per, hper, h0_pt, h0_vel⟩ := exists_periodic_of_Ioo
      (by linarith [min_le_right t₁ t₂]) hgt (by linarith [le_max_left t₁ t₂])
      hgeo_ab hpt.symm (fun h0 ↦ hv₂' (hmul'.symm.trans h0)) hmul'.symm
    refine ⟨γ_per, t₁ - t₂, hper, fun t ht ↦ ?_⟩
    rw [apply_eq_of_eq g h0_pt h0_vel h0_vel, ← hv₂_eq]
    exact hgeo.apply_curveVelocityWithin_self_eq
      g.isLeviCivitaConnection_leviCivitaConnection.isMetricCompatible hconn ht₂ ht

/-- `(M, g)` admits a closed geodesic iff it admits `IsClosedPseudoGeodesicOn` on some open
preconnected subset `s ⊆ ℝ`. -/
theorem hasClosedPseudoGeodesic_iff_exists_isClosedPseudoGeodesicOn
    (g : ContMDiffNondegenerateMetric (I := I) (M := M)) :
    g.HasClosedPseudoGeodesic ↔
      ∃ s : Set ℝ, IsOpen s ∧ IsPreconnected s ∧ ∃ γ : ℝ → M, g.IsClosedPseudoGeodesicOn γ s := by
  refine ⟨fun ⟨γ, T, hper⟩ ↦
    ⟨univ, isOpen_univ, isPreconnected_univ, γ, hper.isClosedPseudoGeodesicOn_univ⟩, ?_⟩
  rintro ⟨s, hs, hconn, γ, hclosed⟩
  obtain ⟨γ_per, T, hper, _⟩ :=
    exists_isPeriodicPseudoGeodesic_of_isClosedPseudoGeodesicOn hs hconn hclosed
  exact ⟨γ_per, T, hper⟩

/-! ### 3. Weakly Closed Geodesics: Multiplier Positivity, Nullity, and Incompleteness -/

/-- ODE uniqueness at zero velocity: a geodesic on an open order-connected set `s ⊆ ℝ` whose
velocity vanishes at some `t₀ ∈ s` is constant on `s` and has zero velocity everywhere on `s`. -/
theorem eq_const_of_curveVelocityWithin_eq_zero
    {γ : ℝ → M} {s : Set ℝ} (hs : IsOpen s) (hord : s.OrdConnected)
    (hγ : g.leviCivitaConnection.IsGeodesicOn γ s) {t₀ : ℝ} (ht₀ : t₀ ∈ s)
    (hv₀ : curveVelocityWithin I γ s t₀ = 0) :
    (∀ t ∈ s, γ t = γ t₀) ∧ ∀ t ∈ s, curveVelocityWithin I γ s t = 0 := by
  have hconst : ∀ t ∈ s, γ t = γ t₀ := fun t ht ↦ by
    obtain ⟨δ, _, hsub⟩ := exists_Ioo_collar hs hord ht₀ ht
    set a := min t₀ t - δ; set b := max t₀ t + δ
    have hv₀' : curveVelocity I γ t₀ = 0 := by
      rwa [← curveVelocityWithin_of_mem_nhds (hs.mem_nhds ht₀)]
    have hc0 : (curveVelocity I (fun _ : ℝ ↦ γ t₀) t₀ : E) = 0 := by
      rw [← curveVelocityWithin_univ, curveVelocityWithin_const]
    exact eqOn_Ioo_of_curveVelocity_eq
      ⟨by linarith [min_le_left t₀ t], by linarith [le_max_left t₀ t]⟩
      (hγ.mono (uniqueDiffOn_Ioo a b) hsub)
      (CovariantDerivative.isGeodesicOn_const g.leviCivitaConnection
        (uniqueDiffOn_Ioo a b) (γ t₀))
      rfl (hv₀'.trans hc0.symm)
      ⟨by linarith [min_le_right t₀ t], by linarith [le_max_right t₀ t]⟩
  refine ⟨hconst, fun t ht ↦ ?_⟩
  rw [curveVelocityWithin_of_mem_nhds (hs.mem_nhds ht)]
  have h1 := curveVelocity_eq_of_eventuallyEq I (eventuallyEq_of_mem (hs.mem_nhds ht) hconst)
  have h2 : curveVelocity I (fun _ : ℝ ↦ γ t₀) t = 0 := by
    rw [← curveVelocityWithin_univ, curveVelocityWithin_const]
  exact h1.trans h2

private theorem not_neg_ge_neg_one_of_velocity_eq_smul
    {γ : ℝ → M} {s : Set ℝ} (hs : IsOpen s) (hord : s.OrdConnected)
    (hγ : g.leviCivitaConnection.IsGeodesicOn γ s) {t₁ t₂ μ : ℝ}
    (ht₁ : t₁ ∈ s) (ht₂ : t₂ ∈ s) (hpt : γ t₁ = γ t₂)
    (hv₂ : curveVelocityWithin I γ s t₂ ≠ 0)
    (hmul : curveVelocityWithin I γ s t₁ = μ • curveVelocityWithin I γ s t₂)
    (hμ_lo : -1 ≤ μ) (hμ_neg : μ < 0) : False := by
  obtain ⟨δ, hδ, hsub⟩ := exists_Ioo_collar hs hord ht₁ ht₂
  set a := min t₁ t₂ - δ; set b := max t₁ t₂ + δ; let J := Ioo a b
  have ht₁J : t₁ ∈ J := ⟨by linarith [min_le_left t₁ t₂], by linarith [le_max_left t₁ t₂]⟩
  have ht₂J : t₂ ∈ J := ⟨by linarith [min_le_right t₁ t₂], by linarith [le_max_right t₁ t₂]⟩
  let c := t₂ - μ * t₁
  have hmaps : MapsTo (fun τ ↦ μ * τ + c) J J := fun τ hτ ↦ by
    have hsum := min_add_max t₁ t₂
    refine ⟨?_, ?_⟩
    · dsimp only [c, a]
      nlinarith [mul_nonneg (show 0 ≤ 1 + μ by linarith)
        (show 0 ≤ max t₁ t₂ - t₁ + δ by linarith [le_max_left t₁ t₂]),
        mul_pos_of_neg_of_neg hμ_neg (show τ - (max t₁ t₂ + δ) < 0 by linarith [hτ.2])]
    · dsimp only [c, b]
      nlinarith [mul_nonneg (show 0 ≤ 1 + μ by linarith)
        (show 0 ≤ t₁ - min t₁ t₂ + δ by linarith [min_le_left t₁ t₂]),
        mul_pos (show 0 < -μ by linarith) (show 0 < τ - (min t₁ t₂ - δ) by linarith [hτ.1])]
  have hγJ : g.leviCivitaConnection.IsGeodesicOn γ J := hγ.mono (uniqueDiffOn_Ioo a b) hsub
  have hψ_t₁ : μ * t₁ + c = t₂ := by dsimp [c]; ring
  have hv₁_eq := curveVelocityWithin_of_mem_nhds (I := I) (γ := γ) (hs.mem_nhds ht₁)
  have hv₂_eq := curveVelocityWithin_of_mem_nhds (I := I) (γ := γ) (hs.mem_nhds ht₂)
  have hσ_vel_t₁ : (curveVelocity I (γ ∘ fun τ ↦ μ * τ + c) t₁ : E) =
      (curveVelocity I γ t₁ : E) := by
    have hmd : MDifferentiableAt 𝓘(ℝ, ℝ) I γ (μ * t₁ + c) := by
      rw [hψ_t₁]; exact (hγ.contMDiffOn.contMDiffAt (hs.mem_nhds ht₂)).mdifferentiableAt (by simp)
    have hmul' : (curveVelocity I γ t₁ : E) = μ • (curveVelocity I γ t₂ : E) := by
      rw [← hv₁_eq, ← hv₂_eq]; exact hmul
    exact (curveVelocity_comp_affine I μ c t₁ hmd).trans
      ((congrArg (μ • ·) (congrArg (fun r ↦ (curveVelocity I γ r : E)) hψ_t₁)).trans hmul'.symm)
  have heqJ := eqOn_Ioo_of_curveVelocity_eq ht₁J
    (hγJ.comp_affine μ c (uniqueDiffOn_Ioo a b) hmaps) hγJ (by simp [hψ_t₁, hpt]) hσ_vel_t₁
  let τs : ℝ := c / (1 - μ); have h1μ : 0 < 1 - μ := by linarith
  have hτsJ : τs ∈ J := ⟨(lt_div_iff₀ h1μ).mpr (by dsimp [c]; nlinarith [ht₁J.1, ht₂J.1]),
    (div_lt_iff₀ h1μ).mpr (by dsimp [c]; nlinarith [ht₁J.2, ht₂J.2])⟩
  have hv0 := curveVelocity_eq_zero_of_eqOn_comp_affine I isOpen_Ioo hτsJ (by linarith)
    (fun r hr ↦ by simpa using heqJ hr)
    (by dsimp [τs]; field_simp [h1μ.ne']; ring : μ * τs + c = 1 * τs + 0)
    (by rw [one_mul, add_zero]
        exact (hγ.contMDiffOn.contMDiffAt (hs.mem_nhds (hsub hτsJ))).mdifferentiableAt (by simp))
  have hv_τs : curveVelocityWithin I γ s τs = 0 := by
    rw [curveVelocityWithin_of_mem_nhds (hs.mem_nhds (hsub hτsJ))]
    exact (congrArg (fun r ↦ (curveVelocity I γ r : E)) (by ring : τs = 1 * τs + 0)).trans hv0
  exact hv₂ ((eq_const_of_curveVelocityWithin_eq_zero hs hord hγ (hsub hτsJ) hv_τs).2 t₂ ht₂)

/-- **Strict positivity of the velocity multiplier (`0 < μ`)**: if a geodesic `γ` on an open
order-connected set `s ⊆ ℝ` satisfies `γ t₁ = γ t₂` and `γ' t₁ = μ • γ' t₂` with `γ' t₂ ≠ 0`,
then `0 < μ`. -/
theorem pos_of_velocity_eq_smul {γ : ℝ → M} {s : Set ℝ} (hs : IsOpen s) (hord : s.OrdConnected)
    (hγ : g.leviCivitaConnection.IsGeodesicOn γ s) {t₁ t₂ μ : ℝ} (ht₁ : t₁ ∈ s) (ht₂ : t₂ ∈ s)
    (hpt : γ t₁ = γ t₂) (hv₂ : curveVelocityWithin I γ s t₂ ≠ 0)
    (hmul : curveVelocityWithin I γ s t₁ = μ • curveVelocityWithin I γ s t₂) : 0 < μ := by
  by_contra hnot_pos
  rcases eq_or_lt_of_le (not_lt.mp hnot_pos) with rfl | hneg
  · rw [zero_smul] at hmul
    exact hv₂ ((eq_const_of_curveVelocityWithin_eq_zero hs hord hγ ht₁ hmul).2 t₂ ht₂)
  · rcases le_or_gt (-1) μ with hlo | hlt
    · exact not_neg_ge_neg_one_of_velocity_eq_smul hs hord hγ ht₁ ht₂ hpt hv₂ hmul hlo hneg
    · have hμ_ne : μ ≠ 0 := hneg.ne
      let v₁ : E := curveVelocityWithin I γ s t₁; let v₂ : E := curveVelocityWithin I γ s t₂
      have hm : v₁ = μ • v₂ := hmul
      have hv₁ : curveVelocityWithin I γ s t₁ ≠ 0 := by
        change v₁ ≠ 0; rw [hm]; exact smul_ne_zero hμ_ne hv₂
      have hmul_inv : curveVelocityWithin I γ s t₂ = μ⁻¹ • curveVelocityWithin I γ s t₁ := by
        have hinv : v₂ = μ⁻¹ • v₁ := by rw [hm, inv_smul_smul₀ hμ_ne]
        exact hinv
      have h2 : (-μ)⁻¹ < 1 := inv_lt_one_of_one_lt₀ (by linarith); rw [inv_neg] at h2
      exact not_neg_ge_neg_one_of_velocity_eq_smul hs hord hγ ht₂ ht₁ hpt.symm hv₁ hmul_inv
        (by linarith) (inv_lt_zero.mpr hneg)

/-- Multiplier positivity specialized to `IsWeaklyClosedPseudoGeodesicOn`. -/
theorem IsWeaklyClosedPseudoGeodesicOn.exists_pos_multiplier
    {γ : ℝ → M} {s : Set ℝ} (hs : IsOpen s) (hord : s.OrdConnected)
    (h : g.IsWeaklyClosedPseudoGeodesicOn γ s) :
    ∃ t₁ ∈ s, ∃ t₂ ∈ s, ∃ μ : ℝ, 0 < μ ∧ μ ≠ 1 ∧ t₁ ≠ t₂ ∧ γ t₁ = γ t₂ ∧
      curveVelocityWithin I γ s t₂ ≠ 0 ∧
      curveVelocityWithin I γ s t₁ = μ • curveVelocityWithin I γ s t₂ := by
  obtain ⟨hgeo, t₁, ht₁, t₂, ht₂, μ, hne, hμ1, hpt, hv₂, hmul⟩ := h
  exact ⟨t₁, ht₁, t₂, ht₂, μ, pos_of_velocity_eq_smul hs hord hgeo ht₁ ht₂ hpt hv₂ hmul,
    hμ1, hne, hpt, hv₂, hmul⟩

/-- **Nullity of weakly closed geodesics**: every weakly closed pseudo-Riemannian geodesic on an
open order-connected set `s ⊆ ℝ` is null (`g(γ', γ') = 0`) at every parameter `t ∈ s`. -/
theorem IsWeaklyClosedPseudoGeodesicOn.isNullAt {γ : ℝ → M} {s : Set ℝ} (hs : IsOpen s)
    (hord : s.OrdConnected) (h : g.IsWeaklyClosedPseudoGeodesicOn γ s) {t : ℝ} (ht : t ∈ s) :
    g.IsNullAt (γ t) (curveVelocityWithin I γ s t) := by
  obtain ⟨t₁, ht₁, t₂, ht₂, μ, hμ_pos, hμ1, _, hpt, hv₂, hmul⟩ := h.exists_pos_multiplier hs hord
  have hmc := g.isLeviCivitaConnection_leviCivitaConnection.isMetricCompatible
  rw [isNullAt_iff, ← h.1.apply_curveVelocityWithin_self_eq hmc hord.isPreconnected ht₂ ht]
  refine ⟨?_, fun ht0 ↦ hv₂ ((eq_const_of_curveVelocityWithin_eq_zero hs hord h.1 ht ht0).2 t₂ ht₂)⟩
  let c := g (γ t₂) (curveVelocityWithin I γ s t₂) (curveVelocityWithin I γ s t₂)
  have hc_eq : g (γ t₁) (curveVelocityWithin I γ s t₁) (curveVelocityWithin I γ s t₁) = c :=
    h.1.apply_curveVelocityWithin_self_eq hmc hord.isPreconnected ht₁ ht₂
  have hc_mul : g (γ t₁) (curveVelocityWithin I γ s t₁) (curveVelocityWithin I γ s t₁) =
      μ * (μ * c) := by
    rw [apply_eq_of_eq g hpt hmul hmul]; simp only [map_smul, smul_apply, smul_eq_mul]; rfl
  have hsq_ne : μ * μ ≠ 1 := fun hsq ↦ by
    rcases mul_self_eq_one_iff.mp hsq with rfl | rfl
    · exact hμ1 rfl
    · linarith
  exact (mul_eq_zero.mp (show (μ * μ - 1) * c = 0 by linarith)).resolve_left
    (sub_ne_zero.mpr hsq_ne)

/-- **Incompleteness of weakly closed geodesics**: if a geodesic `γ` on an open order-connected
set `s ⊆ ℝ` satisfies `γ t₁ = γ t₂`, `γ' t₂ ≠ 0`, and `γ' t₁ = μ • γ' t₂` (`μ ≠ 1`),
then `g.pseudoGeodesicInterval (γ t₂) (γ' t₂) ≠ univ`. -/
theorem pseudoGeodesicInterval_ne_univ_of_velocity_eq_smul
    {γ : ℝ → M} {s : Set ℝ} (hs : IsOpen s) (hord : s.OrdConnected)
    (hγ : g.leviCivitaConnection.IsGeodesicOn γ s) {t₁ t₂ μ : ℝ}
    (ht₁ : t₁ ∈ s) (ht₂ : t₂ ∈ s) (hμ1 : μ ≠ 1) (hpt : γ t₁ = γ t₂)
    (hv₂ : curveVelocityWithin I γ s t₂ ≠ 0)
    (hmul : curveVelocityWithin I γ s t₁ = μ • curveVelocityWithin I γ s t₂) :
    g.pseudoGeodesicInterval (γ t₂) (curveVelocityWithin I γ s t₂) ≠ univ := by
  intro huniv
  obtain ⟨γ_max, hmax⟩ := g.pseudoGeodesicInterval_eq_univ_iff.mp huniv
  obtain ⟨δ, _, hsub⟩ := exists_Ioo_collar hs hord ht₁ ht₂
  set a := min t₁ t₂ - δ; set b := max t₁ t₂ + δ
  have ht₂_ab : t₂ ∈ Ioo a b :=
    ⟨by linarith [min_le_right t₁ t₂], by linarith [le_max_right t₁ t₂]⟩
  let Δ := t₁ - t₂
  have hΔ_mem : Δ ∈ Ioo (a - t₂) (b - t₂) :=
    ⟨by dsimp [Δ, a]; linarith [min_le_left t₁ t₂], by dsimp [Δ, b]; linarith [le_max_left t₁ t₂]⟩
  have hv₂_eq := curveVelocityWithin_of_mem_nhds (I := I) (γ := γ) (hs.mem_nhds ht₂)
  have hv₁_eq := curveVelocityWithin_of_mem_nhds (I := I) (γ := γ) (hs.mem_nhds ht₁)
  have hγ_shift := isPseudoGeodesicCurveOnFrom_comp_add_const
    (hγ.mono (uniqueDiffOn_Ioo a b) hsub) ht₂_ab
  have h0_mem : (0 : ℝ) ∈ Ioo (a - t₂) (b - t₂) :=
    ⟨by linarith [ht₂_ab.1], by linarith [ht₂_ab.2]⟩
  have hmax_restr := isPseudoGeodesicCurveOnFrom_of_curveFrom hmax isOpen_Ioo h0_mem
  have hev_Δ : γ_max =ᶠ[𝓝 Δ] (γ ∘ fun r ↦ 1 * r + t₂) :=
    eventuallyEq_of_mem (isOpen_Ioo.mem_nhds hΔ_mem) fun r hr ↦ by
      simpa only [Function.comp_apply, one_mul] using hmax_restr.eqOn_of_inter
        ⟨hγ_shift.isGeodesicOn, hγ_shift.zero_mem,
          hγ_shift.initial_eq.trans (by rw [hv₂_eq])⟩
        (by simp only [max_self, min_self]; exact hr)
  have hmax0_pt : γ_max 0 = γ t₂ := (Bundle.TotalSpace.ext_iff.mp hmax.initial_eq).1
  have hmax0_vel : (curveVelocity I γ_max 0 : E) = (curveVelocityWithin I γ s t₂ : E) := by
    simpa [curveVelocityWithin_univ] using
      eq_of_heq (Bundle.TotalSpace.ext_iff.mp hmax.initial_eq).2
  have hmaxΔ_pt : γ_max Δ = γ_max 0 := by
    have h1 := hev_Δ.self_of_nhds
    simp only [Function.comp_apply, one_mul, Δ, sub_add_cancel] at h1; rw [h1, hpt, hmax0_pt]
  have hmaxΔ_vel : (curveVelocity I γ_max Δ : E) = μ • (curveVelocity I γ_max 0 : E) := by
    have hadd : 1 * Δ + t₂ = t₁ := by dsimp [Δ]; ring
    have hmd : MDifferentiableAt 𝓘(ℝ, ℝ) I γ (1 * Δ + t₂) := by
      rw [hadd]; exact (hγ.contMDiffOn.contMDiffAt (hs.mem_nhds ht₁)).mdifferentiableAt (by simp)
    have hcomp := curveVelocity_comp_affine I 1 t₂ Δ hmd; rw [one_smul] at hcomp
    have hm : (curveVelocity I γ t₁ : E) = μ • (curveVelocity I γ_max 0 : E) := by
      rw [← hv₁_eq, hmax0_vel]; exact hmul
    exact (curveVelocity_eq_of_eventuallyEq I hev_Δ).trans
      (hcomp.trans ((congrArg (fun r ↦ (curveVelocity I γ r : E)) hadd).trans hm))
  let r_star : ℝ := Δ / (μ - 1); let R : ℝ := |r_star| + 1; have hR : 0 < R := by positivity
  have hrR : r_star ∈ Ioo (-R) R :=
    ⟨by dsimp [R]; linarith [neg_abs_le r_star], by dsimp [R]; linarith [le_abs_self r_star]⟩
  have hmd_max : ∀ r : ℝ, MDifferentiableAt 𝓘(ℝ, ℝ) I γ_max r := fun r ↦ by
    rw [← mdifferentiableWithinAt_univ]
    exact hmax.isGeodesicOn.mdifferentiableOn r (mem_univ r)
  have hσ₁_vel0 : (curveVelocity I (γ_max ∘ fun r ↦ 1 * r + Δ) 0 : E) =
      μ • (curveVelocity I γ_max 0 : E) := by
    have hc := curveVelocity_comp_affine I 1 Δ 0 (hmd_max (1 * 0 + Δ)); rw [one_smul] at hc
    exact hc.trans ((congrArg (fun r ↦ (curveVelocity I γ_max r : E)) (by ring)).trans hmaxΔ_vel)
  have hσ₂_vel0 : (curveVelocity I (γ_max ∘ fun r ↦ μ * r + 0) 0 : E) =
      μ • (curveVelocity I γ_max 0 : E) :=
    (curveVelocity_comp_affine I μ 0 0 (hmd_max (μ * 0 + 0))).trans
      (congrArg (μ • ·) (congrArg (fun r ↦ (curveVelocity I γ_max r : E)) (by ring)))
  have heq_σ := eqOn_Ioo_of_curveVelocity_eq (⟨by linarith, by linarith⟩ : (0 : ℝ) ∈ Ioo (-R) R)
    (hmax.isGeodesicOn.comp_affine 1 Δ (uniqueDiffOn_Ioo _ _) (mapsTo_univ _ _))
    (hmax.isGeodesicOn.comp_affine μ 0 (uniqueDiffOn_Ioo _ _) (mapsTo_univ _ _))
    (by simp [hmaxΔ_pt]) (hσ₁_vel0.trans hσ₂_vel0.symm)
  have hv0 := curveVelocity_eq_zero_of_eqOn_comp_affine I isOpen_Ioo hrR hμ1.symm heq_σ
    (by dsimp [r_star]; field_simp [sub_ne_zero.mpr hμ1]; ring) (hmd_max _)
  have hv_zero : curveVelocityWithin I γ_max univ (μ * r_star + 0) = 0 := by
    rwa [curveVelocityWithin_univ]
  have hconst_max := (eq_const_of_curveVelocityWithin_eq_zero isOpen_univ ordConnected_univ
    hmax.isGeodesicOn (mem_univ _) hv_zero).2 0 (mem_univ 0)
  rw [curveVelocityWithin_univ] at hconst_max
  exact hv₂ (hmax0_vel.symm.trans hconst_max)

/-- **Lightlike geodesic incompleteness**: any smooth pseudo-Riemannian manifold admitting a weakly
closed geodesic is lightlike geodesically incomplete. -/
theorem HasWeaklyClosedPseudoGeodesic.not_isLightlikeGeodesicComplete
    (hw : g.HasWeaklyClosedPseudoGeodesic) : ¬ g.IsLightlikeGeodesicComplete := by
  intro hcomplete; obtain ⟨a, b, _, γ, hγ⟩ := hw
  have hnull_all : ∀ t ∈ Ioo a b, g.IsNullAt (γ t) (curveVelocityWithin I γ (Ioo a b) t) :=
    fun t ht ↦ hγ.isNullAt isOpen_Ioo ordConnected_Ioo ht
  obtain ⟨hgeo, t₁, ht₁, t₂, ht₂, μ, _, hμ1, hpt, hv₂, hmul⟩ := hγ
  exact pseudoGeodesicInterval_ne_univ_of_velocity_eq_smul isOpen_Ioo ordConnected_Ioo hgeo
    ht₁ ht₂ hμ1 hpt hv₂ hmul
    (hcomplete (γ t₂) _ ((isNullAt_iff _ _ _).mp (hnull_all t₂ ht₂)).1)

/-- **Geodesic incompleteness**: any smooth pseudo-Riemannian manifold admitting a weakly closed
geodesic is geodesically incomplete. -/
theorem HasWeaklyClosedPseudoGeodesic.not_isPseudoGeodesicComplete
    (hw : g.HasWeaklyClosedPseudoGeodesic) : ¬ g.IsPseudoGeodesicComplete :=
  fun h ↦ hw.not_isLightlikeGeodesicComplete h.isLightlikeGeodesicComplete

end PeriodicityAndWeaklyClosed

/-! ### 4. Local Isometries and Covering Pushforwards -/

section LocalIsometry

variable {E₁ : Type*} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁]
  {H₁ : Type*} [TopologicalSpace H₁] {I₁ : ModelWithCorners ℝ E₁ H₁}
  {M₁ : Type*} [TopologicalSpace M₁] [ChartedSpace H₁ M₁] [IsManifold I₁ ∞ M₁]
  {E₂ : Type*} [NormedAddCommGroup E₂] [NormedSpace ℝ E₂]
  {H₂ : Type*} [TopologicalSpace H₂] {I₂ : ModelWithCorners ℝ E₂ H₂}
  {M₂ : Type*} [TopologicalSpace M₂] [ChartedSpace H₂ M₂] [IsManifold I₂ ∞ M₂]

/-- A map `π : M₁ → M₂` is a *pseudo-Riemannian local isometry* from `g₁` to `g₂` if `π` is a
smooth local diffeomorphism whose differential preserves the metric pairing everywhere. -/
def IsPseudoLocalIsometry (g₁ : ContMDiffNondegenerateMetric (I := I₁) (M := M₁))
    (g₂ : ContMDiffNondegenerateMetric (I := I₂) (M := M₂)) (π : M₁ → M₂) : Prop :=
  IsLocalDiffeomorph I₁ I₂ ∞ π ∧ ∀ (x : M₁) (u v : TangentSpace I₁ x),
    g₂ (π x) (mfderiv I₁ I₂ π x u) (mfderiv I₁ I₂ π x v) = g₁ x u v

theorem isPseudoLocalIsometry_def (g₁ : ContMDiffNondegenerateMetric (I := I₁) (M := M₁))
    (g₂ : ContMDiffNondegenerateMetric (I := I₂) (M := M₂)) (π : M₁ → M₂) :
    g₁.IsPseudoLocalIsometry g₂ π = (IsLocalDiffeomorph I₁ I₂ ∞ π ∧
      ∀ (x : M₁) (u v : TangentSpace I₁ x),
        g₂ (π x) (mfderiv I₁ I₂ π x u) (mfderiv I₁ I₂ π x v) = g₁ x u v) := rfl

@[simp, grind =] theorem isPseudoLocalIsometry_iff
    {g₁ : ContMDiffNondegenerateMetric (I := I₁) (M := M₁)}
    {g₂ : ContMDiffNondegenerateMetric (I := I₂) (M := M₂)} {π : M₁ → M₂} :
    g₁.IsPseudoLocalIsometry g₂ π ↔ IsLocalDiffeomorph I₁ I₂ ∞ π ∧
      ∀ (x : M₁) (u v : TangentSpace I₁ x),
        g₂ (π x) (mfderiv I₁ I₂ π x u) (mfderiv I₁ I₂ π x v) = g₁ x u v := Iff.rfl

namespace IsPseudoLocalIsometry

variable {g₁ : ContMDiffNondegenerateMetric (I := I₁) (M := M₁)}
  {g₂ : ContMDiffNondegenerateMetric (I := I₂) (M := M₂)} {π : M₁ → M₂}

/-- The differential of a pseudo-Riemannian local isometry is injective everywhere. -/
theorem injective_mfderiv (hπ : g₁.IsPseudoLocalIsometry g₂ π) (x : M₁) :
    Injective (mfderiv I₁ I₂ π x) := ((hπ.1 x).isInvertible_mfderiv (by simp)).injective

/-- A pseudo-Riemannian local isometry preserves spacelike tangent vectors. -/
theorem isSpacelikeAt_mfderiv_iff (hπ : g₁.IsPseudoLocalIsometry g₂ π) (x : M₁)
    (v : TangentSpace I₁ x) : g₂.IsSpacelikeAt (π x) (mfderiv I₁ I₂ π x v) ↔ g₁.IsSpacelikeAt x v :=
  by rw [isSpacelikeAt_iff, isSpacelikeAt_iff, hπ.2, map_eq_zero_iff _ (hπ.injective_mfderiv x)]

/-- A pseudo-Riemannian local isometry preserves timelike tangent vectors. -/
theorem isTimelikeAt_mfderiv_iff (hπ : g₁.IsPseudoLocalIsometry g₂ π) (x : M₁)
    (v : TangentSpace I₁ x) : g₂.IsTimelikeAt (π x) (mfderiv I₁ I₂ π x v) ↔ g₁.IsTimelikeAt x v :=
  by rw [isTimelikeAt_iff, isTimelikeAt_iff, hπ.2]

/-- A pseudo-Riemannian local isometry preserves null tangent vectors. -/
theorem isNullAt_mfderiv_iff (hπ : g₁.IsPseudoLocalIsometry g₂ π) (x : M₁)
    (v : TangentSpace I₁ x) : g₂.IsNullAt (π x) (mfderiv I₁ I₂ π x v) ↔ g₁.IsNullAt x v :=
  by rw [isNullAt_iff, isNullAt_iff, hπ.2, map_ne_zero_iff _ (hπ.injective_mfderiv x)]

/-- A pseudo-Riemannian local isometry preserves the pointwise inertia signature `(p, q)`. -/
theorem signature_eq (hπ : g₁.IsPseudoLocalIsometry g₂ π) (x : M₁) :
    g₂.signature (π x) = g₁.signature x := by
  let e := (hπ.1 x).mfderivToContinuousLinearEquiv (by simp)
  have hequiv : QuadraticMap.Equivalent
      (g₁ x).toBilinForm.toQuadraticMap (g₂ (π x)).toBilinForm.toQuadraticMap :=
    ⟨{ toLinearEquiv := e.toLinearEquiv, map_app' := fun v ↦ hπ.2 x v v }⟩
  exact Prod.ext (by rw [signature_fst, signature_fst]; exact hequiv.sigPos_eq.symm)
    (by rw [signature_snd, signature_snd]; exact hequiv.sigNeg_eq.symm)

private theorem eq_of_apply_eq (y : M₂) {u v : TangentSpace I₂ y}
    (h : ∀ w, g₂ y u w = g₂ y v w) : u = v :=
  sub_eq_zero.mp ((g₂.nondegenerate y).1 _ fun w ↦ by
    simpa only [ContinuousLinearMap.toBilinForm_apply, map_sub, LinearMap.sub_apply] using
      sub_eq_zero.mpr (h w))

private theorem exists_mdiffAt_vf (y : M₂) (w : TangentSpace I₂ y) :
    ∃ Z : (z : M₂) → TangentSpace I₂ z,
      MDifferentiableAt I₂ I₂.tangent (fun z ↦ Bundle.TotalSpace.mk' E₂ z (Z z)) y ∧ Z y = w := by
  let e := trivializationAt E₂ (TangentSpace I₂) y
  have hy : y ∈ e.baseSet := mem_baseSet_trivializationAt E₂ (TangentSpace I₂) y
  refine ⟨fun z ↦ e.symmL ℝ z (e ⟨y, w⟩).2,
    ((e.contMDiffOn_section_symmL (n := 1) Subset.rfl contMDiffOn_const).contMDiffAt
      (e.open_baseSet.mem_nhds hy)).mdifferentiableAt (by simp), ?_⟩
  dsimp only; rw [e.symmL_apply hy]; exact e.symm_apply_apply_mk hy w

private theorem mfderiv_apply_mpullback (hπ : g₁.IsPseudoLocalIsometry g₂ π)
    (Y : (y : M₂) → TangentSpace I₂ y) (x : M₁) :
    mfderiv I₁ I₂ π x (VectorField.mpullback I₁ I₂ π Y x) = Y (π x) := by
  obtain ⟨A, hA⟩ := (hπ.1 x).isInvertible_mfderiv (by simp)
  rw [VectorField.mpullback_apply, ← hA, ContinuousLinearMap.inverse_equiv]
  exact A.apply_symm_apply _

private theorem mfderiv_comp_deck (hπ : g₁.IsPseudoLocalIsometry g₂ π)
    {δ : M₁ → M₁} (hδ_deck : π ∘ δ = π) {x : M₁} (hδ_diff : MDifferentiableAt I₁ I₁ δ x)
    (v : TangentSpace I₁ x) :
    (mfderiv I₁ I₂ π (δ x) (mfderiv I₁ I₁ δ x v) : E₂) = (mfderiv I₁ I₂ π x v : E₂) := by
  have hchain := DFunLike.congr_fun
    (mfderiv_comp x (hπ.1.contMDiff.mdifferentiableAt (by simp)) hδ_diff) v
  simp only [ContinuousLinearMap.comp_apply] at hchain
  exact hchain.symm.trans (congrArg (fun f : M₁ → M₂ ↦ (mfderiv I₁ I₂ f x v : E₂)) hδ_deck)

end IsPseudoLocalIsometry
end LocalIsometry

section LocalIsometryGeodesic

variable {E₁ : Type*} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] [FiniteDimensional ℝ E₁]
  {H₁ : Type*} [TopologicalSpace H₁] {I₁ : ModelWithCorners ℝ E₁ H₁}
  {M₁ : Type*} [TopologicalSpace M₁] [ChartedSpace H₁ M₁] [IsManifold I₁ ∞ M₁]
  {E₂ : Type*} [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] [FiniteDimensional ℝ E₂]
  {H₂ : Type*} [TopologicalSpace H₂] {I₂ : ModelWithCorners ℝ E₂ H₂}
  {M₂ : Type*} [TopologicalSpace M₂] [ChartedSpace H₂ M₂] [IsManifold I₂ ∞ M₂]

namespace IsPseudoLocalIsometry

variable {g₁ : ContMDiffNondegenerateMetric (I := I₁) (M := M₁)}
  {g₂ : ContMDiffNondegenerateMetric (I := I₂) (M := M₂)} {π : M₁ → M₂}

private theorem mfderiv_leviCivita_mpullback (hπ : g₁.IsPseudoLocalIsometry g₂ π)
    {Y : (y : M₂) → TangentSpace I₂ y} {x : M₁}
    (hY : MDifferentiableAt I₂ I₂.tangent (fun y ↦ Bundle.TotalSpace.mk' E₂ y (Y y)) (π x))
    (v : TangentSpace I₁ x) :
    mfderiv I₁ I₂ π x (g₁.leviCivitaConnection (VectorField.mpullback I₁ I₂ π Y) x v) =
      g₂.leviCivitaConnection Y (π x) (mfderiv I₁ I₂ π x v) := by
  have hinv := fun y ↦ (hπ.1 y).isInvertible_mfderiv (by simp)
  obtain ⟨X, hX, hXv⟩ := exists_mdiffAt_vf (π x) (mfderiv I₁ I₂ π x v)
  have hXpull : VectorField.mpullback I₁ I₂ π X x = v :=
    hπ.injective_mfderiv x ((hπ.mfderiv_apply_mpullback X x).trans hXv)
  refine eq_of_apply_eq (g₂ := g₂) (π x) fun w ↦ ?_
  obtain ⟨Z, hZ, hZw⟩ := exists_mdiffAt_vf (π x) w
  have h1 := g₁.two_apply_leviCivitaConnection_eq_koszul
    (hX.mpullback_vectorField hπ.1.contMDiff.contMDiffAt (hinv x) (by simp))
    (hY.mpullback_vectorField hπ.1.contMDiff.contMDiffAt (hinv x) (by simp))
    (hZ.mpullback_vectorField hπ.1.contMDiff.contMDiffAt (hinv x) (by simp))
  have h2 := g₂.two_apply_leviCivitaConnection_eq_koszul hX hY hZ
  have hk := koszulBilinear_mpullback (hπ.1.contMDiff.of_le (by simp)).contMDiffAt hinv
    (fun y u₁ u₂ ↦ (hπ.2 y u₁ u₂).symm)
    (fun _ _ hV hW ↦ g₂.mdifferentiableAt_apply (by simp) hV hW) hX hY hZ
  rw [koszul_apply, ← koszulBilinear_apply] at h1 h2
  rw [hXv, hZw] at h2
  rw [hXpull, ← hπ.2 x, hπ.mfderiv_apply_mpullback Z x, hZw] at h1
  linarith [h1, h2, hk]

private theorem accelerationWithin_comp_eq_zero_iff (hπ : g₁.IsPseudoLocalIsometry g₂ π)
    {γ : ℝ → M₁} {s : Set ℝ} {t : ℝ} (hs : UniqueDiffOn ℝ s)
    (hγ : ContMDiffOn 𝓘(ℝ, ℝ) I₁ 2 γ s) (ht : t ∈ s) :
    g₂.leviCivitaConnection.accelerationWithin (π ∘ γ) s t = 0 ↔
      g₁.leviCivitaConnection.accelerationWithin γ s t = 0 := by
  have hπd : MDifferentiableAt I₁ I₂ π (γ t) := hπ.1.contMDiff.mdifferentiableAt (by simp)
  have hγt : MDifferentiableWithinAt 𝓘(ℝ, ℝ) I₁ γ s t := (hγ t ht).mdifferentiableWithinAt (by simp)
  have hπγ := hπd.comp_mdifferentiableWithinAt t hγt
  have hmap : ∀ r ∈ s, curveVelocityWithin I₂ (π ∘ γ) s r =
      mfderiv I₁ I₂ π (γ r) (curveVelocityWithin I₁ γ s r) := fun r hr ↦
    curveVelocityWithin_map (hπ.1.contMDiff.mdifferentiableAt (by simp)) (hs r hr)
      ((hγ r hr).mdifferentiableWithinAt (by simp))
  let V := curveVelocityWithin I₁ γ s
  have hV : DifferentiableWithinAt ℝ (sectionCoord (F := E₁) ℝ γ V (γ t)) s t :=
    differentiableWithinAt_sectionCoord_curveVelocityWithin γ hs hγ ht
      (mem_baseSet_trivializationAt _ _ _)
  have hV' := hπ.1.contMDiff.contMDiffAt.differentiableWithinAt_sectionCoord_mfderiv
    (by simp) hγt hV
  have hacc : g₂.leviCivitaConnection.accelerationWithin (π ∘ γ) s t =
      mfderiv I₁ I₂ π (γ t) (g₁.leviCivitaConnection.accelerationWithin γ s t) := by
    rw [CovariantDerivative.accelerationWithin_def, CovariantDerivative.accelerationWithin_def,
      CovariantDerivative.alongCurveWithin_congr _ _ _
        (eventually_of_mem self_mem_nhdsWithin hmap) (hmap t ht)]
    refine eq_of_apply_eq (g₂ := g₂) (π (γ t)) fun w ↦ ?_
    obtain ⟨Z, hZ, hZw⟩ := exists_mdiffAt_vf (π (γ t)) w
    have hZp := hZ.mpullback_vectorField hπ.1.contMDiff.contMDiffAt
      ((hπ.1 _).isInvertible_mfderiv (by simp)) (by simp)
    have hd := congrArg (fun f ↦ derivWithin f s t) (funext fun r ↦
      show g₂ ((π ∘ γ) r) (mfderiv I₁ I₂ π (γ r) (V r)) (Z ((π ∘ γ) r)) =
          g₁ (γ r) (V r) (VectorField.mpullback I₁ I₂ π Z (γ r)) by
        rw [comp_apply, ← hπ.mfderiv_apply_mpullback Z (γ r), hπ.2])
    have hmc₁ := g₁.isLeviCivitaConnection_leviCivitaConnection.isMetricCompatible
    have hmc₂ := g₂.isLeviCivitaConnection_leviCivitaConnection.isMetricCompatible
    rw [hmc₂.derivWithin_apply_alongCurveWithin hπγ hV' (differentiableWithinAt_sectionCoord (π ∘ γ)
        _ (hZ.comp_mdifferentiableWithinAt t hπγ) (mem_baseSet_trivializationAt _ _ _)),
      hmc₁.derivWithin_apply_alongCurveWithin hγt hV (differentiableWithinAt_sectionCoord γ _
        (hZp.comp_mdifferentiableWithinAt t hγt) (mem_baseSet_trivializationAt _ _ _))] at hd
    dsimp only [comp_apply] at hd
    have hZac : mfderiv I₁ I₂ π (γ t) (g₁.leviCivitaConnection.alongCurveWithin γ
          (fun r ↦ VectorField.mpullback I₁ I₂ π Z (γ r)) s t) =
        g₂.leviCivitaConnection.alongCurveWithin (π ∘ γ) (fun r ↦ Z (π (γ r))) s t := by
      rw [CovariantDerivative.alongCurveWithin_pullback_curveVelocityWithin _ γ _ (hs t ht) hγt hZp,
        hπ.mfderiv_leviCivita_mpullback hZ, ← curveVelocityWithin_map hπd (hs t ht) hγt]
      exact (CovariantDerivative.alongCurveWithin_pullback_curveVelocityWithin _ (π ∘ γ) Z
        (hs t ht) hπγ hZ).symm
    rw [hZw, ← hπ.2 (γ t) (g₁.leviCivitaConnection.alongCurveWithin γ V s t),
      hπ.mfderiv_apply_mpullback Z (γ t), hZw, ← hπ.2 (γ t) (V t), hZac] at hd
    linarith
  rw [hacc, map_eq_zero_iff _ (hπ.injective_mfderiv (γ t))]

/-- A pseudo-Riemannian local isometry carries geodesics on `s` to geodesics on `s`. -/
theorem isPseudoGeodesicCurveOn_comp (hπ : g₁.IsPseudoLocalIsometry g₂ π)
    {γ : ℝ → M₁} {s : Set ℝ} (hγ : g₁.leviCivitaConnection.IsGeodesicOn γ s) :
    g₂.leviCivitaConnection.IsGeodesicOn (π ∘ γ) s :=
  ⟨hγ.uniqueDiffOn, (hπ.1.contMDiff.of_le (by simp)).comp_contMDiffOn hγ.contMDiffOn, fun r hr ↦
    (hπ.accelerationWithin_comp_eq_zero_iff hγ.uniqueDiffOn hγ.contMDiffOn hr).mpr
      (hγ.accelerationWithin_eq_zero r hr)⟩

/-- For any `C²` curve `γ` on `s`, `π ∘ γ` is a `g₂`-geodesic on `s` iff `γ` is a `g₁`-geodesic on
`s`. -/
theorem isPseudoGeodesicCurveOn_comp_iff (hπ : g₁.IsPseudoLocalIsometry g₂ π)
    {γ : ℝ → M₁} {s : Set ℝ} (hγ : ContMDiffOn 𝓘(ℝ, ℝ) I₁ 2 γ s) :
    g₂.leviCivitaConnection.IsGeodesicOn (π ∘ γ) s ↔ g₁.leviCivitaConnection.IsGeodesicOn γ s :=
  ⟨fun h ↦ ⟨h.uniqueDiffOn, hγ, fun r hr ↦
    (hπ.accelerationWithin_comp_eq_zero_iff h.uniqueDiffOn hγ hr).mp
      (h.accelerationWithin_eq_zero r hr)⟩,
    hπ.isPseudoGeodesicCurveOn_comp⟩

/-- All-time specialization of `isPseudoGeodesicCurveOn_comp`. -/
theorem isPseudoGeodesicCurve_comp (hπ : g₁.IsPseudoLocalIsometry g₂ π)
    {γ : ℝ → M₁} (hγ : g₁.leviCivitaConnection.IsGeodesicOn γ univ) :
    g₂.leviCivitaConnection.IsGeodesicOn (π ∘ γ) univ :=
  hπ.isPseudoGeodesicCurveOn_comp hγ

/-- All-time specialization of `isPseudoGeodesicCurveOn_comp_iff`. -/
theorem isPseudoGeodesicCurve_comp_iff (hπ : g₁.IsPseudoLocalIsometry g₂ π)
    {γ : ℝ → M₁} (hγ : ContMDiff 𝓘(ℝ, ℝ) I₁ 2 γ) :
    g₂.leviCivitaConnection.IsGeodesicOn (π ∘ γ) univ ↔
      g₁.leviCivitaConnection.IsGeodesicOn γ univ :=
  hπ.isPseudoGeodesicCurveOn_comp_iff hγ.contMDiffOn

/-- A pseudo-Riemannian local isometry carries initial-value geodesics on `s` from `(p, v)` to
initial-value geodesics from `(π p, dπ_p v)`. -/
theorem isPseudoGeodesicCurveOnFrom_comp (hπ : g₁.IsPseudoLocalIsometry g₂ π)
    {γ : ℝ → M₁} {s : Set ℝ} {p : M₁} {v : TangentSpace I₁ p}
    (hγ : g₁.IsPseudoGeodesicCurveOnFrom γ s p v) :
    g₂.IsPseudoGeodesicCurveOnFrom (π ∘ γ) s (π p) (mfderiv I₁ I₂ π p v) := by
  refine ⟨hπ.isPseudoGeodesicCurveOn_comp hγ.isGeodesicOn, hγ.zero_mem, ?_⟩
  have hpt : γ 0 = p := (Bundle.TotalSpace.ext_iff.mp hγ.initial_eq).1
  have hvel : (curveVelocityWithin I₁ γ s 0 : E₁) = (v : E₁) :=
    eq_of_heq (Bundle.TotalSpace.ext_iff.mp hγ.initial_eq).2
  have hmap := curveVelocityWithin_map (hπ.1.contMDiff.mdifferentiableAt (by simp))
    (hγ.isGeodesicOn.uniqueDiffOn 0 hγ.zero_mem)
    (hγ.isGeodesicOn.mdifferentiableOn 0 hγ.zero_mem)
  refine Bundle.TotalSpace.ext (by simp [hpt]) (heq_of_eq ?_)
  rw [hmap]; subst hpt; have hv_eq : curveVelocityWithin I₁ γ s 0 = v := hvel; rw [hv_eq]

/-- Pushing forward an all-time geodesic `γ` with `0 < T`, `γ' 0 ≠ 0`, and `Periodic (π ∘ γ) T`
yields a `T`-periodic geodesic downstairs. -/
theorem isPeriodicPseudoGeodesic_comp_of_periodic (hπ : g₁.IsPseudoLocalIsometry g₂ π)
    {γ : ℝ → M₁} {T : ℝ} (hT : 0 < T) (hγ : g₁.leviCivitaConnection.IsGeodesicOn γ univ)
    (hper : Periodic (π ∘ γ) T) (hv₀ : curveVelocity I₁ γ 0 ≠ 0) :
    g₂.IsPeriodicPseudoGeodesic (π ∘ γ) T := by
  refine ⟨hT, hπ.isPseudoGeodesicCurve_comp hγ, hper, ?_⟩
  rw [← curveVelocityWithin_univ, curveVelocityWithin_map
    (hπ.1.contMDiff.mdifferentiableAt (by simp)) uniqueDiffWithinAt_univ
    (hγ.mdifferentiableOn 0 (mem_univ 0)), curveVelocityWithin_univ]
  exact (map_ne_zero_iff _ (hπ.injective_mfderiv (γ 0))).mpr hv₀

/-- A pseudo-Riemannian local isometry pushes forward periodic geodesics. -/
theorem isPeriodicPseudoGeodesic_comp (hπ : g₁.IsPseudoLocalIsometry g₂ π)
    {γ : ℝ → M₁} {T : ℝ} (hγ : g₁.IsPeriodicPseudoGeodesic γ T) :
    g₂.IsPeriodicPseudoGeodesic (π ∘ γ) T :=
  hπ.isPeriodicPseudoGeodesic_comp_of_periodic hγ.1 hγ.2.1 (hγ.2.2.1.comp π) hγ.2.2.2

/-- A pseudo-Riemannian local isometry pushes forward closed geodesics. -/
theorem isClosedPseudoGeodesic_comp (hπ : g₁.IsPseudoLocalIsometry g₂ π)
    {γ : ℝ → M₁} (hγ : g₁.IsClosedPseudoGeodesic γ) : g₂.IsClosedPseudoGeodesic (π ∘ γ) :=
  let ⟨T, hT⟩ := hγ; ⟨T, hπ.isPeriodicPseudoGeodesic_comp hT⟩

/-- Covering pushforward of a closed geodesic on `s` when `π (γ t₁) = π (γ t₂)` and
`dπ (γ' t₁) = dπ (γ' t₂)`. -/
theorem isClosedPseudoGeodesicOn_comp_of_mfderiv_eq (hπ : g₁.IsPseudoLocalIsometry g₂ π)
    {γ : ℝ → M₁} {s : Set ℝ} (hγ : g₁.leviCivitaConnection.IsGeodesicOn γ s)
    {t₁ t₂ : ℝ} (ht₁ : t₁ ∈ s) (ht₂ : t₂ ∈ s) (hne : t₁ ≠ t₂)
    (hpt : π (γ t₁) = π (γ t₂)) (hv₂ : curveVelocityWithin I₁ γ s t₂ ≠ 0)
    (hmf : (mfderiv I₁ I₂ π (γ t₁) (curveVelocityWithin I₁ γ s t₁) : E₂) =
      (mfderiv I₁ I₂ π (γ t₂) (curveVelocityWithin I₁ γ s t₂) : E₂)) :
    g₂.IsClosedPseudoGeodesicOn (π ∘ γ) s := by
  have hm (r) (hr : r ∈ s) := curveVelocityWithin_map
    (hπ.1.contMDiff.mdifferentiableAt (by simp)) (hγ.uniqueDiffOn r hr) (hγ.mdifferentiableOn r hr)
  exact ⟨hπ.isPseudoGeodesicCurveOn_comp hγ, t₁, ht₁, t₂, ht₂, hne, hpt,
    by rw [hm t₂ ht₂]; exact (map_ne_zero_iff _ (hπ.injective_mfderiv (γ t₂))).mpr hv₂,
    (hm t₁ ht₁).trans (hmf.trans (hm t₂ ht₂).symm)⟩

/-- Covering pushforward of a weakly closed geodesic on `s` when `π (γ t₁) = π (γ t₂)` and
`dπ (γ' t₁) = μ • dπ (γ' t₂)` (`μ ≠ 1`). -/
theorem isWeaklyClosedPseudoGeodesicOn_comp_of_mfderiv_eq (hπ : g₁.IsPseudoLocalIsometry g₂ π)
    {γ : ℝ → M₁} {s : Set ℝ} (hγ : g₁.leviCivitaConnection.IsGeodesicOn γ s)
    {t₁ t₂ μ : ℝ} (ht₁ : t₁ ∈ s) (ht₂ : t₂ ∈ s) (hne : t₁ ≠ t₂) (hμ1 : μ ≠ 1)
    (hpt : π (γ t₁) = π (γ t₂)) (hv₂ : curveVelocityWithin I₁ γ s t₂ ≠ 0)
    (hmf : (mfderiv I₁ I₂ π (γ t₁) (curveVelocityWithin I₁ γ s t₁) : E₂) =
      μ • (mfderiv I₁ I₂ π (γ t₂) (curveVelocityWithin I₁ γ s t₂) : E₂)) :
    g₂.IsWeaklyClosedPseudoGeodesicOn (π ∘ γ) s := by
  have hm (r) (hr : r ∈ s) := curveVelocityWithin_map
    (hπ.1.contMDiff.mdifferentiableAt (by simp)) (hγ.uniqueDiffOn r hr) (hγ.mdifferentiableOn r hr)
  exact ⟨hπ.isPseudoGeodesicCurveOn_comp hγ, t₁, ht₁, t₂, ht₂, μ, hne, hμ1, hpt,
    by rw [hm t₂ ht₂]; exact (map_ne_zero_iff _ (hπ.injective_mfderiv (γ t₂))).mpr hv₂,
    (hm t₁ ht₁).trans (hmf.trans (congrArg (μ • ·) (hm t₂ ht₂).symm))⟩

/-- Deck-transformation pushforward for closed geodesics (`π ∘ δ = π`, `γ t₁ = δ (γ t₂)`,
`γ' t₁ = dδ (γ' t₂)`). -/
theorem isClosedPseudoGeodesicOn_comp_of_deck (hπ : g₁.IsPseudoLocalIsometry g₂ π)
    {γ : ℝ → M₁} {s : Set ℝ} (hγ : g₁.leviCivitaConnection.IsGeodesicOn γ s)
    {δ : M₁ → M₁} (hδ_deck : π ∘ δ = π) {t₁ t₂ : ℝ} (hδ_diff : MDifferentiableAt I₁ I₁ δ (γ t₂))
    (ht₁ : t₁ ∈ s) (ht₂ : t₂ ∈ s) (hne : t₁ ≠ t₂) (hpt : γ t₁ = δ (γ t₂))
    (hv₂ : curveVelocityWithin I₁ γ s t₂ ≠ 0)
    (hvel : (curveVelocityWithin I₁ γ s t₁ : E₁) =
      (mfderiv I₁ I₁ δ (γ t₂) (curveVelocityWithin I₁ γ s t₂) : E₁)) :
    g₂.IsClosedPseudoGeodesicOn (π ∘ γ) s :=
  hπ.isClosedPseudoGeodesicOn_comp_of_mfderiv_eq hγ ht₁ ht₂ hne
    (by rw [hpt]; exact congrFun hδ_deck (γ t₂)) hv₂
    ((congrArg₂ (fun (x : M₁) (v : E₁) ↦ (mfderiv I₁ I₂ π x v : E₂)) hpt hvel).trans
      (hπ.mfderiv_comp_deck hδ_deck hδ_diff _))

/-- Deck-transformation pushforward for weakly closed geodesics (`π ∘ δ = π`, `γ t₁ = δ (γ t₂)`,
`γ' t₁ = μ • dδ (γ' t₂)`, `μ ≠ 1`). -/
theorem isWeaklyClosedPseudoGeodesicOn_comp_of_deck (hπ : g₁.IsPseudoLocalIsometry g₂ π)
    {γ : ℝ → M₁} {s : Set ℝ} (hγ : g₁.leviCivitaConnection.IsGeodesicOn γ s)
    {δ : M₁ → M₁} (hδ_deck : π ∘ δ = π) {t₁ t₂ μ : ℝ} (hδ_diff : MDifferentiableAt I₁ I₁ δ (γ t₂))
    (ht₁ : t₁ ∈ s) (ht₂ : t₂ ∈ s) (hne : t₁ ≠ t₂) (hμ1 : μ ≠ 1) (hpt : γ t₁ = δ (γ t₂))
    (hv₂ : curveVelocityWithin I₁ γ s t₂ ≠ 0)
    (hvel : (curveVelocityWithin I₁ γ s t₁ : E₁) =
      μ • (mfderiv I₁ I₁ δ (γ t₂) (curveVelocityWithin I₁ γ s t₂) : E₁)) :
    g₂.IsWeaklyClosedPseudoGeodesicOn (π ∘ γ) s :=
  hπ.isWeaklyClosedPseudoGeodesicOn_comp_of_mfderiv_eq hγ ht₁ ht₂ hne hμ1
    (by rw [hpt]; exact congrFun hδ_deck (γ t₂)) hv₂ <|
    (congrArg₂ (fun (x : M₁) (v : E₁) ↦ (mfderiv I₁ I₂ π x v : E₂)) hpt hvel).trans
      (((mfderiv I₁ I₂ π (δ (γ t₂))).map_smul μ _).trans
        (congrArg (μ • ·) (hπ.mfderiv_comp_deck hδ_deck hδ_diff _)))

end IsPseudoLocalIsometry
end LocalIsometryGeodesic
end TauCeti.Manifold.ContMDiffNondegenerateMetric
end
end

/-! ### 5. Base-Case Models and Hypothesis-Sharpness Witnesses -/

public section

open Bundle CovariantDerivative FiberBundle Filter Function Manifold Set Topology
open scoped ContDiff Manifold Topology

noncomputable section

namespace TauCeti.Manifold

open ContMDiffNondegenerateMetric

private def mkConstTangentMetric {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
    (M : Type*) [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    (B : E →L[ℝ] E →L[ℝ] ℝ) (hsymm : B.toBilinForm.IsSymm) (hnd : B.toBilinForm.Nondegenerate)
    (htriv : ∀ (a x : M), x ∈ (trivializationAt E (TangentSpace I) a).baseSet →
      ∀ u : E, (trivializationAt E (TangentSpace I) a).symm x u = u) :
    ContMDiffNondegenerateMetric (I := I) (M := M) where
  toContMDiffSection :=
    { toFun := fun x : M ↦ (B : TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ)
      contMDiff_toFun := fun a ↦ (contMDiffAt_section_iff a).2 <|
        (contMDiffAt_const (c := B)).congr_of_eventuallyEq <| by
          filter_upwards [(trivializationAt E (TangentSpace I : M → Type _) a).open_baseSet.mem_nhds
            (mem_baseSet_trivializationAt E (TangentSpace I) a)] with x hx
          refine ContinuousLinearMap.ext fun v ↦ ContinuousLinearMap.ext fun w ↦ ?_
          let b : TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ := B
          change ((trivializationAt (E →L[ℝ] E →L[ℝ] ℝ)
            (fun y ↦ TangentSpace I y →L[ℝ] TangentSpace I y →L[ℝ] ℝ) a) ⟨x, b⟩).2 v w = B v w
          simp only [hom_trivializationAt_apply]; rw [inCoordinates_apply_eq₂ hx hx (by simp)]
          simp only [Trivial.fiberBundle_trivializationAt', Trivial.linearMapAt_trivialization,
            LinearMap.id_apply, htriv a x hx]
          rfl }
  symm _ := hsymm
  nondegenerate _ := hnd

private theorem addCircle_symmL_trivializationAt {p : ℝ} [Fact (0 < p)]
    (a : AddCircle p) {x : AddCircle p}
    (hx : x ∈ (trivializationAt ℝ (TangentSpace 𝓘(ℝ)) a).baseSet) :
    (trivializationAt ℝ (TangentSpace 𝓘(ℝ)) a).symmL ℝ x = ContinuousLinearMap.id ℝ ℝ := by
  have hx_src : x ∈ (chartAt ℝ a).source := by
    simpa [TangentBundle.trivializationAt_baseSet] using hx
  have h1 := AddCircle.mfderiv_extChartAt_symm a
    ((extChartAt 𝓘(ℝ) a).map_source (by simpa using hx_src))
  refine ContinuousLinearMap.ext fun v ↦ ?_
  rw [TangentBundle.symmL_trivializationAt hx_src]
  change (mfderivWithin 𝓘(ℝ) 𝓘(ℝ) (extChartAt 𝓘(ℝ) a).symm (range 𝓘(ℝ))
    (extChartAt 𝓘(ℝ) a x) v : ℝ) = v
  rw [modelWithCornersSelf_coe, range_id, mfderivWithin_univ, h1]; rfl

private theorem connectedSpace_addCircle (p : ℝ) : ConnectedSpace (AddCircle p) :=
  QuotientAddGroup.mk_surjective.connectedSpace continuous_quotient_mk'

private theorem sigPos_sigNeg_sq :
    sigPos (QuadraticMap.sq (R := ℝ)) = 1 ∧ sigNeg (QuadraticMap.sq (R := ℝ)) = 0 := by
  let Qsq : QuadraticForm ℝ ℝ := QuadraticMap.sq (R := ℝ)
  have hpd : Qsq.PosDef := fun r hr ↦ mul_self_pos.mpr hr
  have hneg : sigNeg Qsq = 0 :=
    ((QuadraticForm.posDef_iff_sigNeg_eq_zero_and_radical_eq_bot Qsq).mp hpd).1
  have hnd : Qsq.Nondegenerate := QuadraticMap.nondegenerate_iff_radical_eq_bot.mpr
    ((QuadraticForm.posDef_iff_sigNeg_eq_zero_and_radical_eq_bot Qsq).mp hpd).2
  have hsum := QuadraticForm.sigPos_add_sigNeg_of_nondegenerate Qsq hnd
  rw [hneg, Module.finrank_self] at hsum; exact ⟨by omega, hneg⟩

private def minkowskiPlaneBilin : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) →L[ℝ] ℝ :=
  (ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight (ContinuousLinearMap.fst ℝ ℝ ℝ) -
    (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight (ContinuousLinearMap.snd ℝ ℝ ℝ)

private theorem minkowskiPlaneBilin_apply (u v : ℝ × ℝ) :
    minkowskiPlaneBilin u v = u.1 * v.1 - u.2 * v.2 := by simp [minkowskiPlaneBilin]

private theorem isSymm_minkowskiPlaneBilin : minkowskiPlaneBilin.toBilinForm.IsSymm :=
  ⟨fun u v ↦ by simp only [ContinuousLinearMap.toBilinForm_apply, minkowskiPlaneBilin_apply]; ring⟩

private theorem nondegenerate_minkowskiPlaneBilin :
    minkowskiPlaneBilin.toBilinForm.Nondegenerate := by
  have hleft : ∀ u : ℝ × ℝ, (∀ v, minkowskiPlaneBilin u v = 0) → u = 0 := fun u hu ↦ by
    have h1 := hu (1, 0); have h2 := hu (0, 1)
    simp only [minkowskiPlaneBilin_apply, mul_one, mul_zero, sub_zero, zero_sub, neg_eq_zero]
      at h1 h2
    exact Prod.ext h1 h2
  exact ⟨hleft, fun u hu ↦ hleft u fun v ↦ (isSymm_minkowskiPlaneBilin.eq u v).trans (hu v)⟩

private def minkowskiPlaneBilinL2 : WithLp 2 (ℝ × ℝ) →L[ℝ] WithLp 2 (ℝ × ℝ) →L[ℝ] ℝ :=
  let p := (WithLp.prodContinuousLinearEquiv 2 ℝ ℝ ℝ).toContinuousLinearMap
  (ContinuousLinearMap.precomp ℝ p).comp (minkowskiPlaneBilin.comp p)

private theorem isSymm_minkowskiPlaneBilinL2 : minkowskiPlaneBilinL2.toBilinForm.IsSymm :=
  ⟨fun u v ↦ isSymm_minkowskiPlaneBilin.eq u.ofLp v.ofLp⟩

private theorem nondegenerate_minkowskiPlaneBilinL2 :
    minkowskiPlaneBilinL2.toBilinForm.Nondegenerate :=
  ⟨fun u hu ↦ WithLp.ofLp_injective 2 <|
    nondegenerate_minkowskiPlaneBilin.1 u.ofLp fun v ↦ hu (WithLp.toLp 2 v),
   fun u hu ↦ WithLp.ofLp_injective 2 <|
    nondegenerate_minkowskiPlaneBilin.2 u.ofLp fun v ↦ hu (WithLp.toLp 2 v)⟩

/-- The flat Minkowski metric `dx² - dy²` on `ℝ × ℝ`. -/
def minkowskiPlaneMetric : ContMDiffNondegenerateMetric (I := 𝓘(ℝ, ℝ × ℝ)) (M := ℝ × ℝ) :=
  mkConstTangentMetric 𝓘(ℝ, ℝ × ℝ) (ℝ × ℝ) minkowskiPlaneBilin isSymm_minkowskiPlaneBilin
    nondegenerate_minkowskiPlaneBilin fun a x hx u ↦ by
      have h := (trivializationAt (ℝ × ℝ) (TangentSpace 𝓘(ℝ, ℝ × ℝ)) a).symm_apply_apply_mk hx
        (u : TangentSpace 𝓘(ℝ, ℝ × ℝ) x)
      rwa [trivializationAt_model_space_apply] at h

theorem minkowskiPlaneMetric_def (x : ℝ × ℝ) (u v : TangentSpace 𝓘(ℝ, ℝ × ℝ) x) :
    minkowskiPlaneMetric x u v = (u : ℝ × ℝ).1 * (v : ℝ × ℝ).1 - (u : ℝ × ℝ).2 * (v : ℝ × ℝ).2 :=
  minkowskiPlaneBilin_apply u v

@[simp, grind =] theorem minkowskiPlaneMetric_apply (x : ℝ × ℝ) (u v : TangentSpace 𝓘(ℝ, ℝ × ℝ) x) :
    minkowskiPlaneMetric x u v = (u : ℝ × ℝ).1 * (v : ℝ × ℝ).1 - (u : ℝ × ℝ).2 * (v : ℝ × ℝ).2 :=
  minkowskiPlaneBilin_apply u v

private theorem isPseudoLocalIsometry_ofLp_minkowskiPlane :
    IsPseudoLocalIsometry (constNondegenerateMetric minkowskiPlaneBilinL2
      isSymm_minkowskiPlaneBilinL2 nondegenerate_minkowskiPlaneBilinL2)
      minkowskiPlaneMetric (WithLp.prodContinuousLinearEquiv 2 ℝ ℝ ℝ) := by
  let e := WithLp.prodContinuousLinearEquiv 2 ℝ ℝ ℝ
  refine ⟨e.toDiffeomorph.isLocalDiffeomorph, fun x u v ↦ ?_⟩
  have hmf : mfderiv 𝓘(ℝ, WithLp 2 (ℝ × ℝ)) 𝓘(ℝ, ℝ × ℝ) e x = e.toContinuousLinearMap := by
    rw [mfderiv_eq_fderiv]; exact e.fderiv
  exact (ContMDiffNondegenerateMetric.apply_eq_of_eq minkowskiPlaneMetric rfl
    (DFunLike.congr_fun hmf u) (DFunLike.congr_fun hmf v)).trans
    ((minkowskiPlaneMetric_apply (e x) u.ofLp v.ofLp).trans
      ((minkowskiPlaneBilin_apply u.ofLp v.ofLp).symm.trans
        (constNondegenerateMetric_apply minkowskiPlaneBilinL2 isSymm_minkowskiPlaneBilinL2
          nondegenerate_minkowskiPlaneBilinL2 x u v).symm))

/-- Every affine line `t ↦ p + t • v` in `ℝ × ℝ` is an all-time geodesic of
`minkowskiPlaneMetric` starting at `(p, v)`. -/
theorem minkowskiPlaneMetric_isPseudoGeodesicCurveFrom_affine (p v : ℝ × ℝ) :
    minkowskiPlaneMetric.IsPseudoGeodesicCurveFrom (fun t : ℝ ↦ p + t • v) p v := by
  let e := WithLp.prodContinuousLinearEquiv 2 ℝ ℝ ℝ
  have hL2 := constNondegenerateMetric_isPseudoGeodesicCurveFrom_affine minkowskiPlaneBilinL2
    isSymm_minkowskiPlaneBilinL2 nondegenerate_minkowskiPlaneBilinL2 (e.symm p) (e.symm v)
  have hpush := isPseudoLocalIsometry_ofLp_minkowskiPlane.isPseudoGeodesicCurveOnFrom_comp hL2
  have hfun : (WithLp.prodContinuousLinearEquiv 2 ℝ ℝ ℝ ∘ fun t : ℝ ↦ e.symm p + t • e.symm v) =
      fun t : ℝ ↦ p + t • v := by ext t <;> simp [e, map_add, map_smul]
  have hf : mfderiv 𝓘(ℝ, WithLp 2 (ℝ × ℝ)) 𝓘(ℝ, ℝ × ℝ) e (e.symm p) = e.toContinuousLinearMap := by
    rw [mfderiv_eq_fderiv]; exact e.fderiv
  have hmf : (mfderiv 𝓘(ℝ, WithLp 2 (ℝ × ℝ)) 𝓘(ℝ, ℝ × ℝ) e (e.symm p) (e.symm v) : ℝ × ℝ) = v :=
    (DFunLike.congr_fun hf (e.symm v)).trans (e.apply_symm_apply v)
  have hgeo := hpush.isGeodesicOn; rw [hfun] at hgeo
  have hinit := hpush.initial_eq; rw [hfun] at hinit
  exact ⟨hgeo, mem_univ 0,
    hinit.trans (Bundle.TotalSpace.ext (e.apply_symm_apply p) (heq_of_eq hmf))⟩

/-- `(ℝ × ℝ, minkowskiPlaneMetric)` is geodesically complete. -/
theorem isPseudoGeodesicComplete_minkowskiPlaneMetric :
    minkowskiPlaneMetric.IsPseudoGeodesicComplete :=
  isPseudoGeodesicComplete_iff_exists_curveFrom.mpr fun p v ↦
    let v' : ℝ × ℝ := v
    ⟨fun t ↦ p + t • v', minkowskiPlaneMetric_isPseudoGeodesicCurveFrom_affine p v'⟩

/-- `minkowskiPlaneMetric` is a Lorentzian metric of signature `(1, 1)`. -/
theorem isLorentzianMetric_minkowskiPlaneMetric : IsLorentzianMetric 1 minkowskiPlaneMetric := by
  rw [isLorentzianMetric_iff]; intro x
  obtain ⟨hpos1, hneg1⟩ := sigPos_sigNeg_sq
  let e : (minkowskiPlaneMetric x).toBilinForm.toQuadraticMap.IsometryEquiv
      ((QuadraticMap.sq (R := ℝ)).prod (-(QuadraticMap.sq (R := ℝ)))) :=
    { toLinearEquiv := LinearEquiv.refl ℝ (ℝ × ℝ)
      map_app' := fun v ↦ by
        let v' : ℝ × ℝ := v
        change v'.1 * v'.1 + -(v'.2 * v'.2) = minkowskiPlaneMetric x v v
        rw [minkowskiPlaneMetric_apply]; ring }
  exact Prod.ext
    (by rw [signature_fst, QuadraticMap.Equivalent.sigPos_eq ⟨e⟩, QuadraticForm.sigPos_prod,
          sigPos_neg, hpos1, hneg1])
    (by rw [signature_snd, QuadraticMap.Equivalent.sigNeg_eq ⟨e⟩, QuadraticForm.sigNeg_prod,
          sigNeg_neg, hpos1, hneg1])

/-- The flat Minkowski plane `(ℝ × ℝ, minkowskiPlaneMetric)` admits no closed geodesics. -/
theorem not_hasClosedPseudoGeodesic_minkowskiPlaneMetric :
    ¬ minkowskiPlaneMetric.HasClosedPseudoGeodesic := by
  rintro ⟨γ, T, hT, hgeo, hper, hv0⟩
  let v : ℝ × ℝ := curveVelocity 𝓘(ℝ, ℝ × ℝ) γ 0
  have hline := minkowskiPlaneMetric_isPseudoGeodesicCurveFrom_affine (γ 0) v
  have h0_vel : (curveVelocity 𝓘(ℝ, ℝ × ℝ) (fun t ↦ γ 0 + t • v) 0 : ℝ × ℝ) = v := by
    simpa [curveVelocityWithin_univ] using
      eq_of_heq (Bundle.TotalSpace.ext_iff.mp hline.initial_eq).2
  have hγT : γ T = γ 0 + T • v := ContMDiffNondegenerateMetric.eqOn_Ioo_of_curveVelocity_eq
    (⟨by linarith, by linarith⟩ : (0 : ℝ) ∈ Ioo (-1) (T + 1))
    (hgeo.mono (uniqueDiffOn_Ioo _ _) (subset_univ _))
    (hline.isGeodesicOn.mono (uniqueDiffOn_Ioo _ _) (subset_univ _))
    (by simp) h0_vel.symm ⟨by linarith, by linarith⟩
  have hper0 : γ T = γ 0 := by simpa using hper 0
  rw [hper0, eq_comm, add_eq_left] at hγT
  exact hv0 ((smul_eq_zero.mp hγT).resolve_left hT.ne')

/-- The flat Minkowski plane `(ℝ × ℝ, minkowskiPlaneMetric)` admits no weakly closed geodesics. -/
theorem not_hasWeaklyClosedPseudoGeodesic_minkowskiPlaneMetric :
    ¬ minkowskiPlaneMetric.HasWeaklyClosedPseudoGeodesic :=
  fun hw ↦ hw.not_isPseudoGeodesicComplete isPseudoGeodesicComplete_minkowskiPlaneMetric

/-- **Base-case witness 1**: the non-compact flat Minkowski plane `(ℝ × ℝ, minkowskiPlaneMetric)`
is Lorentzian of signature `(1, 1)` and admits neither closed nor weakly closed geodesics. -/
theorem minkowskiPlaneMetric_witness :
    IsLorentzianMetric 1 minkowskiPlaneMetric ∧ ¬ CompactSpace (ℝ × ℝ) ∧
      ¬ minkowskiPlaneMetric.HasClosedPseudoGeodesic ∧
      ¬ minkowskiPlaneMetric.HasWeaklyClosedPseudoGeodesic := by
  refine ⟨isLorentzianMetric_minkowskiPlaneMetric, fun hcomp ↦ ?_,
    not_hasClosedPseudoGeodesic_minkowskiPlaneMetric,
    not_hasWeaklyClosedPseudoGeodesic_minkowskiPlaneMetric⟩
  obtain ⟨C, hC⟩ := (hcomp.isCompact_univ.image continuous_fst).isBounded.subset_closedBall 0
  have hmem : |C| + 1 ∈ Metric.closedBall (0 : ℝ) C := hC ⟨(|C| + 1, 0), mem_univ _, rfl⟩
  rw [Metric.mem_closedBall, Real.dist_eq, sub_zero,
    abs_of_pos (by positivity : 0 < |C| + 1)] at hmem
  linarith [le_abs_self C]

/-- The flat Lorentzian metric `dx² - dy²` on the `2`-torus `AddCircle 1 × AddCircle 1`. -/
def flatLorentzTorus2Metric :
    ContMDiffNondegenerateMetric
      (I := 𝓘(ℝ).prod 𝓘(ℝ)) (M := AddCircle (1 : ℝ) × AddCircle (1 : ℝ)) :=
  mkConstTangentMetric (𝓘(ℝ).prod 𝓘(ℝ)) (AddCircle (1 : ℝ) × AddCircle (1 : ℝ))
    minkowskiPlaneBilin isSymm_minkowskiPlaneBilin nondegenerate_minkowskiPlaneBilin
    fun a z hz u ↦ by
      have hz_src : z ∈ (chartAt (ModelProd ℝ ℝ) a).source := by
        simpa [TangentBundle.trivializationAt_baseSet] using hz
      have hz₁ : z.1 ∈ (trivializationAt ℝ (TangentSpace 𝓘(ℝ)) a.1).baseSet := by
        simpa [TangentBundle.trivializationAt_baseSet] using hz_src.1
      have hz₂ : z.2 ∈ (trivializationAt ℝ (TangentSpace 𝓘(ℝ)) a.2).baseSet := by
        simpa [TangentBundle.trivializationAt_baseSet] using hz_src.2
      rw [← (trivializationAt (ℝ × ℝ) (TangentSpace (𝓘(ℝ).prod 𝓘(ℝ))) a).symmL_apply (R := ℝ) hz]
      have hp := tangentSpaceProdEquiv_symmL_trivializationAt (I := 𝓘(ℝ)) (J := 𝓘(ℝ)) hz_src u
      rw [addCircle_symmL_trivializationAt a.1 hz₁,
        addCircle_symmL_trivializationAt a.2 hz₂, tangentSpaceProdEquiv_apply] at hp
      exact Prod.ext (congrArg Prod.fst hp) (congrArg Prod.snd hp)

theorem flatLorentzTorus2Metric_def (z : AddCircle (1 : ℝ) × AddCircle (1 : ℝ))
    (u v : TangentSpace (𝓘(ℝ).prod 𝓘(ℝ)) z) : flatLorentzTorus2Metric z u v =
      (u : ℝ × ℝ).1 * (v : ℝ × ℝ).1 - (u : ℝ × ℝ).2 * (v : ℝ × ℝ).2 :=
  minkowskiPlaneBilin_apply u v

@[simp, grind =] theorem flatLorentzTorus2Metric_apply (z : AddCircle (1 : ℝ) × AddCircle (1 : ℝ))
    (u v : TangentSpace (𝓘(ℝ).prod 𝓘(ℝ)) z) : flatLorentzTorus2Metric z u v =
      (u : ℝ × ℝ).1 * (v : ℝ × ℝ).1 - (u : ℝ × ℝ).2 * (v : ℝ × ℝ).2 :=
  minkowskiPlaneBilin_apply u v

/-- The covering projection `ℝ × ℝ → AddCircle 1 × AddCircle 1` is a pseudo-Riemannian local
isometry from `minkowskiPlaneMetric` to `flatLorentzTorus2Metric`. -/
theorem isPseudoLocalIsometry_prodMap_coe_flatLorentzTorus2Metric :
    IsPseudoLocalIsometry minkowskiPlaneMetric flatLorentzTorus2Metric
      (Prod.map ((↑) : ℝ → AddCircle (1 : ℝ)) ((↑) : ℝ → AddCircle (1 : ℝ))) :=
  ⟨AddCircle.isLocalDiffeomorph_prodMap_coe 1 1 ∞, fun x u v ↦ by
    have h := DFunLike.congr_fun (AddCircle.mfderiv_prodMap_coe 1 1 x)
    rw [flatLorentzTorus2Metric_apply, minkowskiPlaneMetric_apply, h u, h v]; rfl⟩

/-- `flatLorentzTorus2Metric` is a Lorentzian metric of signature `(1, 1)`. -/
theorem isLorentzianMetric_flatLorentzTorus2Metric :
    IsLorentzianMetric 1 flatLorentzTorus2Metric := by
  rw [isLorentzianMetric_iff]; intro z
  obtain ⟨p, rfl⟩ := AddCircle.prodMap_coe_surjective (p := 1) (q := 1) z
  rw [isPseudoLocalIsometry_prodMap_coe_flatLorentzTorus2Metric.signature_eq p]
  exact (isLorentzianMetric_iff _ _).mp isLorentzianMetric_minkowskiPlaneMetric p

/-- `(AddCircle 1 × AddCircle 1, flatLorentzTorus2Metric)` is geodesically complete. -/
theorem isPseudoGeodesicComplete_flatLorentzTorus2Metric :
    flatLorentzTorus2Metric.IsPseudoGeodesicComplete := by
  rw [isPseudoGeodesicComplete_iff_exists_curveFrom]; intro z v
  obtain ⟨p, rfl⟩ := AddCircle.prodMap_coe_surjective (p := 1) (q := 1) z
  have hdown :=
    isPseudoLocalIsometry_prodMap_coe_flatLorentzTorus2Metric.isPseudoGeodesicCurveOnFrom_comp
      (minkowskiPlaneMetric_isPseudoGeodesicCurveFrom_affine p (v : ℝ × ℝ))
  rw [AddCircle.mfderiv_prodMap_coe 1 1 p] at hdown; exact ⟨_, hdown⟩

private theorem isPeriodicPseudoGeodesic_torusLine {a b : ℤ} (hab : (a, b) ≠ (0, 0)) :
    let π₂ := Prod.map ((↑) : ℝ → AddCircle (1 : ℝ)) ((↑) : ℝ → AddCircle (1 : ℝ))
    let v : ℝ × ℝ := ((a : ℝ), (b : ℝ))
    let γ : ℝ → AddCircle (1 : ℝ) × AddCircle (1 : ℝ) := π₂ ∘ fun t ↦ (0 : ℝ × ℝ) + t • v
    flatLorentzTorus2Metric.IsPeriodicPseudoGeodesic γ 1 ∧
      (curveVelocity (𝓘(ℝ).prod 𝓘(ℝ)) γ 0 : ℝ × ℝ) = v := by
  intro π₂ v γ
  have hv_ne : v ≠ 0 := fun h0 ↦ hab <| Prod.ext
    (Int.cast_eq_zero.mp (congrArg Prod.fst h0)) (Int.cast_eq_zero.mp (congrArg Prod.snd h0))
  have hup := minkowskiPlaneMetric_isPseudoGeodesicCurveFrom_affine (0 : ℝ × ℝ) v
  have hup_vel : curveVelocity 𝓘(ℝ, ℝ × ℝ) (fun t : ℝ ↦ (0 : ℝ × ℝ) + t • v) 0 = v := by
    simpa [curveVelocityWithin_univ] using eq_of_heq (Bundle.TotalSpace.ext_iff.mp hup.initial_eq).2
  have hper : Periodic γ 1 := fun t ↦ by
    have hcoord (m : ℤ) : (((t + 1) * (m : ℝ) : ℝ) : AddCircle (1 : ℝ)) =
        ((t * (m : ℝ) : ℝ) : AddCircle (1 : ℝ)) := by
      rw [show ((t + 1) * (m : ℝ) : ℝ) = t * (m : ℝ) + m • (1 : ℝ) by rw [zsmul_eq_mul]; ring,
        QuotientAddGroup.mk_add, QuotientAddGroup.mk_zsmul, AddCircle.coe_period,
        smul_zero, add_zero]
    exact Prod.ext (by simpa [γ, π₂, v] using hcoord a) (by simpa [γ, π₂, v] using hcoord b)
  have hLI := isPseudoLocalIsometry_prodMap_coe_flatLorentzTorus2Metric
  have hvel0 : (curveVelocity (𝓘(ℝ).prod 𝓘(ℝ)) γ 0 : ℝ × ℝ) = v := by
    rw [← curveVelocityWithin_univ, curveVelocityWithin_map
      (hLI.1.contMDiff.mdifferentiableAt (by simp)) uniqueDiffWithinAt_univ
      (hup.isGeodesicOn.mdifferentiableOn 0 (mem_univ 0)),
      curveVelocityWithin_univ, hup_vel]
    exact DFunLike.congr_fun (AddCircle.mfderiv_prodMap_coe 1 1 _) v
  exact ⟨hLI.isPeriodicPseudoGeodesic_comp_of_periodic zero_lt_one hup.isGeodesicOn
    hper (by rw [hup_vel]; exact hv_ne), hvel0⟩

/-- The flat Lorentzian `2`-torus admits a spacelike closed geodesic (slope `(1, 0)`). -/
theorem hasSpacelikeClosedPseudoGeodesic_flatLorentzTorus2Metric :
    flatLorentzTorus2Metric.HasSpacelikeClosedPseudoGeodesic := by
  obtain ⟨hper, hvel⟩ := isPeriodicPseudoGeodesic_torusLine (a := 1) (b := 0) (by decide)
  refine ⟨_, ⟨1, hper⟩, ?_⟩; rw [isSpacelikeAt_iff, flatLorentzTorus2Metric_apply, hvel]; norm_num

/-- The flat Lorentzian `2`-torus admits a timelike closed geodesic (slope `(0, 1)`). -/
theorem hasTimelikeClosedPseudoGeodesic_flatLorentzTorus2Metric :
    flatLorentzTorus2Metric.HasTimelikeClosedPseudoGeodesic := by
  obtain ⟨hper, hvel⟩ := isPeriodicPseudoGeodesic_torusLine (a := 0) (b := 1) (by decide)
  refine ⟨_, ⟨1, hper⟩, ?_⟩; rw [isTimelikeAt_iff, flatLorentzTorus2Metric_apply, hvel]; norm_num

/-- The flat Lorentzian `2`-torus admits a null closed geodesic (slope `(1, 1)`). -/
theorem hasNullClosedPseudoGeodesic_flatLorentzTorus2Metric :
    flatLorentzTorus2Metric.HasNullClosedPseudoGeodesic := by
  obtain ⟨hper, hvel⟩ := isPeriodicPseudoGeodesic_torusLine (a := 1) (b := 1) (by decide)
  refine ⟨_, ⟨1, hper⟩, (isNullAt_iff _ _ _).mpr ⟨?_, hper.2.2.2⟩⟩
  rw [flatLorentzTorus2Metric_apply, hvel]; norm_num

/-- The flat Lorentzian `2`-torus admits no weakly closed geodesics (by completeness). -/
theorem not_hasWeaklyClosedPseudoGeodesic_flatLorentzTorus2Metric :
    ¬ flatLorentzTorus2Metric.HasWeaklyClosedPseudoGeodesic :=
  fun hw ↦ hw.not_isPseudoGeodesicComplete isPseudoGeodesicComplete_flatLorentzTorus2Metric

/-- **Base-case witness 2**: the compact connected flat Lorentzian `2`-torus admits closed
geodesics of all three causal characters and no weakly closed geodesic. -/
theorem flatLorentzTorus2Metric_witness :
    IsLorentzianMetric 1 flatLorentzTorus2Metric ∧
      CompactSpace (AddCircle (1 : ℝ) × AddCircle (1 : ℝ)) ∧
      ConnectedSpace (AddCircle (1 : ℝ) × AddCircle (1 : ℝ)) ∧
      flatLorentzTorus2Metric.HasSpacelikeClosedPseudoGeodesic ∧
      flatLorentzTorus2Metric.HasTimelikeClosedPseudoGeodesic ∧
      flatLorentzTorus2Metric.HasNullClosedPseudoGeodesic ∧
      ¬ flatLorentzTorus2Metric.HasWeaklyClosedPseudoGeodesic := by
  have _ : ConnectedSpace (AddCircle (1 : ℝ)) := connectedSpace_addCircle 1
  exact ⟨isLorentzianMetric_flatLorentzTorus2Metric, inferInstance, inferInstance,
    hasSpacelikeClosedPseudoGeodesic_flatLorentzTorus2Metric,
    hasTimelikeClosedPseudoGeodesic_flatLorentzTorus2Metric,
    hasNullClosedPseudoGeodesic_flatLorentzTorus2Metric,
    not_hasWeaklyClosedPseudoGeodesic_flatLorentzTorus2Metric⟩

private def realMulBilin : ℝ →L[ℝ] ℝ →L[ℝ] ℝ :=
  (ContinuousLinearMap.id ℝ ℝ).smulRight (ContinuousLinearMap.id ℝ ℝ)

private theorem realMulBilin_apply (u v : ℝ) : realMulBilin u v = u * v := rfl

private theorem isSymm_realMulBilin : realMulBilin.toBilinForm.IsSymm := ⟨fun u v ↦ mul_comm u v⟩

private theorem nondegenerate_realMulBilin : realMulBilin.toBilinForm.Nondegenerate :=
  ⟨fun u hu ↦ by simpa [realMulBilin] using hu 1, fun u hu ↦ by simpa [realMulBilin] using hu 1⟩

/-- The standard Riemannian metric `dθ²` on `AddCircle 1`, packaged as a smooth nondegenerate
metric. -/
def circleRiemannianNondegenerateMetric :
    ContMDiffNondegenerateMetric (I := 𝓘(ℝ)) (M := AddCircle (1 : ℝ)) :=
  mkConstTangentMetric 𝓘(ℝ) (AddCircle (1 : ℝ)) realMulBilin isSymm_realMulBilin
    nondegenerate_realMulBilin fun a x hx u ↦ by
      rw [← (trivializationAt ℝ (TangentSpace 𝓘(ℝ)) a).symmL_apply (R := ℝ) hx,
        addCircle_symmL_trivializationAt a hx]
      rfl

theorem circleRiemannianNondegenerateMetric_def (x : AddCircle (1 : ℝ))
    (u v : TangentSpace 𝓘(ℝ) x) :
    circleRiemannianNondegenerateMetric x u v = @HMul.hMul ℝ ℝ ℝ inferInstance u v :=
  realMulBilin_apply u v

@[simp, grind =] theorem circleRiemannianNondegenerateMetric_apply (x : AddCircle (1 : ℝ))
    (u v : TangentSpace 𝓘(ℝ) x) :
    circleRiemannianNondegenerateMetric x u v = @HMul.hMul ℝ ℝ ℝ inferInstance u v :=
  realMulBilin_apply u v

private theorem isPseudoLocalIsometry_coe_circle :
    IsPseudoLocalIsometry (constNondegenerateMetric realMulBilin isSymm_realMulBilin
      nondegenerate_realMulBilin) circleRiemannianNondegenerateMetric
      ((↑) : ℝ → AddCircle (1 : ℝ)) :=
  ⟨AddCircle.isLocalDiffeomorph_coe 1 ∞, fun x u v ↦
    (ContMDiffNondegenerateMetric.apply_eq_of_eq circleRiemannianNondegenerateMetric rfl
      (DFunLike.congr_fun (AddCircle.mfderiv_coe 1 x) u)
      (DFunLike.congr_fun (AddCircle.mfderiv_coe 1 x) v)).trans
      ((circleRiemannianNondegenerateMetric_apply (x : AddCircle (1 : ℝ)) u v).trans
        (constNondegenerateMetric_apply realMulBilin isSymm_realMulBilin
          nondegenerate_realMulBilin x u v).symm)⟩

/-- `circleRiemannianNondegenerateMetric` has positive-definite signature `(1, 0)` everywhere. -/
theorem signature_circleRiemannianNondegenerateMetric (x : AddCircle (1 : ℝ)) :
    circleRiemannianNondegenerateMetric.signature x = (1, 0) := by
  obtain ⟨hpos1, hneg1⟩ := sigPos_sigNeg_sq
  let e : (circleRiemannianNondegenerateMetric x).toBilinForm.toQuadraticMap.IsometryEquiv
      (QuadraticMap.sq (R := ℝ)) :=
    { toLinearEquiv := LinearEquiv.refl ℝ ℝ
      map_app' := fun r ↦ by
        let r' : ℝ := r
        change r' * r' = circleRiemannianNondegenerateMetric x r r
        rw [circleRiemannianNondegenerateMetric_apply] }
  exact Prod.ext
    (by rw [signature_fst, QuadraticMap.Equivalent.sigPos_eq ⟨e⟩, hpos1])
    (by rw [signature_snd, QuadraticMap.Equivalent.sigNeg_eq ⟨e⟩, hneg1])

/-- `(AddCircle 1, circleRiemannianNondegenerateMetric)` admits a spacelike closed geodesic. -/
theorem hasSpacelikeClosedPseudoGeodesic_circleRiemannianNondegenerateMetric :
    circleRiemannianNondegenerateMetric.HasSpacelikeClosedPseudoGeodesic := by
  have hup := constNondegenerateMetric_isPseudoGeodesicCurveFrom_affine realMulBilin
    isSymm_realMulBilin nondegenerate_realMulBilin (0 : ℝ) (1 : ℝ)
  have hup_vel : curveVelocity 𝓘(ℝ, ℝ) (fun t : ℝ ↦ (0 : ℝ) + t • (1 : ℝ)) 0 = (1 : ℝ) := by
    simpa [curveVelocityWithin_univ] using
      eq_of_heq (Bundle.TotalSpace.ext_iff.mp hup.initial_eq).2
  let γ : ℝ → AddCircle (1 : ℝ) :=
    ((↑) : ℝ → AddCircle (1 : ℝ)) ∘ fun t ↦ (0 : ℝ) + t • (1 : ℝ)
  have hper_geo := isPseudoLocalIsometry_coe_circle.isPeriodicPseudoGeodesic_comp_of_periodic
    zero_lt_one hup.isGeodesicOn (fun t ↦ by dsimp [γ]; simp)
    (by rw [hup_vel]; exact (one_ne_zero : (1 : ℝ) ≠ 0))
  have hvel0 : (curveVelocity 𝓘(ℝ) γ 0 : ℝ) = (1 : ℝ) := by
    rw [← curveVelocityWithin_univ, curveVelocityWithin_map
      (isPseudoLocalIsometry_coe_circle.1.contMDiff.mdifferentiableAt (by simp))
      uniqueDiffWithinAt_univ (hup.isGeodesicOn.mdifferentiableOn 0 (mem_univ 0)),
      curveVelocityWithin_univ, hup_vel]
    exact DFunLike.congr_fun (AddCircle.mfderiv_coe 1 _) (1 : ℝ)
  refine ⟨γ, ⟨(1 : ℝ), hper_geo⟩, ?_⟩
  rw [isSpacelikeAt_iff, circleRiemannianNondegenerateMetric_apply, hvel0]; norm_num

/-- `(AddCircle 1, circleRiemannianNondegenerateMetric)` admits no timelike closed geodesic. -/
theorem not_hasTimelikeClosedPseudoGeodesic_circleRiemannianNondegenerateMetric :
    ¬ circleRiemannianNondegenerateMetric.HasTimelikeClosedPseudoGeodesic := by
  rintro ⟨γ, _, hti⟩
  rw [isTimelikeAt_iff, circleRiemannianNondegenerateMetric_apply] at hti
  exact not_lt_of_ge (mul_self_nonneg _) hti

/-- `(AddCircle 1, circleRiemannianNondegenerateMetric)` admits no null closed geodesic. -/
theorem not_hasNullClosedPseudoGeodesic_circleRiemannianNondegenerateMetric :
    ¬ circleRiemannianNondegenerateMetric.HasNullClosedPseudoGeodesic := by
  rintro ⟨γ, ⟨_, _, _, _, hv0⟩, hnu⟩
  rw [isNullAt_iff, circleRiemannianNondegenerateMetric_apply] at hnu
  exact hv0 (mul_self_eq_zero.mp hnu.1)

/-- **Base-case witness 3**: the compact connected Riemannian circle `(AddCircle 1, dθ²)` has
signature `(1, 0)`, admits a spacelike closed geodesic, and admits neither timelike nor null
closed geodesics. -/
theorem circleRiemannianNondegenerateMetric_witness :
    (∀ x, circleRiemannianNondegenerateMetric.signature x = (1, 0)) ∧
      CompactSpace (AddCircle (1 : ℝ)) ∧ ConnectedSpace (AddCircle (1 : ℝ)) ∧
      circleRiemannianNondegenerateMetric.HasSpacelikeClosedPseudoGeodesic ∧
      ¬ circleRiemannianNondegenerateMetric.HasTimelikeClosedPseudoGeodesic ∧
      ¬ circleRiemannianNondegenerateMetric.HasNullClosedPseudoGeodesic :=
  ⟨signature_circleRiemannianNondegenerateMetric, inferInstance, connectedSpace_addCircle 1,
    hasSpacelikeClosedPseudoGeodesic_circleRiemannianNondegenerateMetric,
    not_hasTimelikeClosedPseudoGeodesic_circleRiemannianNondegenerateMetric,
    not_hasNullClosedPseudoGeodesic_circleRiemannianNondegenerateMetric⟩

end TauCeti.Manifold

end
end
