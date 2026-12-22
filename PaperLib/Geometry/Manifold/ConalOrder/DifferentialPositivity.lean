/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Geometry.Manifold.ConalOrder.Basic
public import Mathlib.Dynamics.Flow
public import Mathlib.Geometry.Manifold.IntegralCurve.Basic

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Convex.Segment
import Mathlib.Analysis.Convex.Topology
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Geometry.Manifold.IntegralCurve.ExistUnique
import TauCeti.Analysis.Convex.Caratheodory
import TauCeti.Dynamics.Flow.Basic
import TauCeti.Geometry.Manifold.IntegralCurve.Regularity
import TauCeti.Geometry.Manifold.VectorBundle.Tangent.Basic

/-!
# Differential Positivity, Strong Monotonicity, and Monotone Approximation

This module develops the differential-positivity theory of maps and flows on conal manifolds:
cone-preserving and strictly cone-preserving maps, differentially positive and strongly
differentially positive flows and semiflows, strong monotonicity of the conal order, openness of
the strict flow order, and monotone approximation along nowhere-vanishing cone sections and along
section-free local interior rays.

## Main declarations

* Cone-preserving maps and differentially positive flows:
  `Manifold.IsConePreservingMapOn`, `Manifold.IsConePreservingMap`,
  `Manifold.IsStrictlyConePreservingMapOn`, `Manifold.IsStrictlyConePreservingMap`,
  `Manifold.IsDiffPositive`, `Manifold.IsStronglyDiffPositive`,
  `Manifold.IsStrictlyConePreservingMapOn.of_semiflow_Icc`.
* Monotonicity and openness of the strict flow relation:
  `Manifold.exists_local_open_cone_at`, `Manifold.IsConePreservingMap.conalLe_map`,
  `Manifold.IsDiffPositive.conalLe_map`, `Manifold.IsStrictlyConePreservingMap.eq_or_conalSLe_map`,
  `Manifold.IsStrictlyConePreservingMap.conalSLe_map`,
  `Manifold.IsStronglyDiffPositive.conalSLe_map`,
  `Manifold.IsStronglyDiffPositive.exists_nhds_conalSLe`,
  `Manifold.IsStronglyDiffPositive.exists_nhds_forall_ge_conalSLe`.
* Monotone and strict-order approximation:
  `Manifold.exists_monotone_approx_of_nowhereVanishingSection`,
  `Manifold.IsStronglyDiffPositive.exists_monotone_approx_conalSLe`,
  `Manifold.exists_conalSLe_seq_tendsto`.

## References

* Lin Niu, Yi Wang, *Generic behavior of differentially positive systems on a globally orderable
  Riemannian manifold*, arXiv:2405.11434 (2024) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Bundle ContinuousLinearMap Filter Function Metric Set Topology
open scoped ContDiff Manifold Topology

namespace Manifold

/-! ### Part 1: Cone-preserving maps, differential positivity, and semiflow propagation -/

section DefsAndCalculus

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

/-- A map `f : M → M` is *cone preserving on `s`* with respect to `C : ConeField I M` if at every
`x ∈ s`, `f` is differentiable and `mfderiv I I f x` maps `C.cone x` into `C.cone (f x)`. -/
def IsConePreservingMapOn (C : ConeField I M) (f : M → M) (s : Set M) : Prop :=
  ∀ x ∈ s, MDifferentiableAt I I f x ∧ mfderiv I I f x '' C.cone x ⊆ C.cone (f x)

/-- Definitional unfolding of `IsConePreservingMapOn`. -/
theorem isConePreservingMapOn_def (C : ConeField I M) (f : M → M) (s : Set M) :
    IsConePreservingMapOn C f s =
      (∀ x ∈ s, MDifferentiableAt I I f x ∧ mfderiv I I f x '' C.cone x ⊆ C.cone (f x)) := rfl

@[simp, grind =]
theorem isConePreservingMapOn_iff {C : ConeField I M} {f : M → M} {s : Set M} :
    IsConePreservingMapOn C f s ↔
      ∀ x ∈ s, MDifferentiableAt I I f x ∧ mfderiv I I f x '' C.cone x ⊆ C.cone (f x) := Iff.rfl

/-- A map `f : M → M` is *cone preserving* with respect to `C : ConeField I M` if at every `x : M`,
`f` is differentiable and `mfderiv I I f x` maps `C.cone x` into `C.cone (f x)`. -/
def IsConePreservingMap (C : ConeField I M) (f : M → M) : Prop :=
  ∀ x : M, MDifferentiableAt I I f x ∧ mfderiv I I f x '' C.cone x ⊆ C.cone (f x)

/-- Definitional unfolding of `IsConePreservingMap`. -/
theorem isConePreservingMap_def (C : ConeField I M) (f : M → M) :
    IsConePreservingMap C f =
      (∀ x : M, MDifferentiableAt I I f x ∧ mfderiv I I f x '' C.cone x ⊆ C.cone (f x)) := rfl

@[simp, grind =]
theorem isConePreservingMap_iff {C : ConeField I M} {f : M → M} :
    IsConePreservingMap C f ↔
      ∀ x : M, MDifferentiableAt I I f x ∧ mfderiv I I f x '' C.cone x ⊆ C.cone (f x) := Iff.rfl

/-- A map `f : M → M` is *strictly cone preserving on `s`* with respect to `C : ConeField I M` if
at every `x ∈ s`, `f` is differentiable and `mfderiv I I f x` maps `C.cone x \ {0}` into
`interior (C.cone (f x))`. -/
def IsStrictlyConePreservingMapOn (C : ConeField I M) (f : M → M) (s : Set M) : Prop :=
  ∀ x ∈ s, MDifferentiableAt I I f x ∧
    mfderiv I I f x '' (C.cone x \ {0}) ⊆ interior (C.cone (f x))

/-- Definitional unfolding of `IsStrictlyConePreservingMapOn`. -/
theorem isStrictlyConePreservingMapOn_def (C : ConeField I M) (f : M → M) (s : Set M) :
    IsStrictlyConePreservingMapOn C f s =
      (∀ x ∈ s, MDifferentiableAt I I f x ∧
        mfderiv I I f x '' (C.cone x \ {0}) ⊆ interior (C.cone (f x))) := rfl

@[simp, grind =]
theorem isStrictlyConePreservingMapOn_iff {C : ConeField I M} {f : M → M} {s : Set M} :
    IsStrictlyConePreservingMapOn C f s ↔
      ∀ x ∈ s, MDifferentiableAt I I f x ∧
        mfderiv I I f x '' (C.cone x \ {0}) ⊆ interior (C.cone (f x)) := Iff.rfl

/-- A map `f : M → M` is *strictly cone preserving* with respect to `C : ConeField I M` if at every
`x : M`, `f` is differentiable and `mfderiv I I f x` maps `C.cone x \ {0}` into
`interior (C.cone (f x))`. -/
def IsStrictlyConePreservingMap (C : ConeField I M) (f : M → M) : Prop :=
  ∀ x : M, MDifferentiableAt I I f x ∧
    mfderiv I I f x '' (C.cone x \ {0}) ⊆ interior (C.cone (f x))

/-- Definitional unfolding of `IsStrictlyConePreservingMap`. -/
theorem isStrictlyConePreservingMap_def (C : ConeField I M) (f : M → M) :
    IsStrictlyConePreservingMap C f =
      (∀ x : M, MDifferentiableAt I I f x ∧
        mfderiv I I f x '' (C.cone x \ {0}) ⊆ interior (C.cone (f x))) := rfl

@[simp, grind =]
theorem isStrictlyConePreservingMap_iff {C : ConeField I M} {f : M → M} :
    IsStrictlyConePreservingMap C f ↔
      ∀ x : M, MDifferentiableAt I I f x ∧
        mfderiv I I f x '' (C.cone x \ {0}) ⊆ interior (C.cone (f x)) := Iff.rfl

/-- A family of maps `φ : ℝ → M → M` is *differentially positive* with respect to `C` if `φ t` is
cone preserving for every `t ≥ 0`. -/
def IsDiffPositive (C : ConeField I M) (φ : ℝ → M → M) : Prop :=
  ∀ t : ℝ, 0 ≤ t → IsConePreservingMap C (φ t)

/-- Definitional unfolding of `IsDiffPositive`. -/
theorem isDiffPositive_def (C : ConeField I M) (φ : ℝ → M → M) :
    IsDiffPositive C φ = (∀ t : ℝ, 0 ≤ t → IsConePreservingMap C (φ t)) := rfl

@[simp, grind =]
theorem isDiffPositive_iff {C : ConeField I M} {φ : ℝ → M → M} :
    IsDiffPositive C φ ↔ ∀ t : ℝ, 0 ≤ t → IsConePreservingMap C (φ t) := Iff.rfl

/-- A family of maps `φ : ℝ → M → M` is *strongly differentially positive* with respect to `C` if
it is differentially positive and `φ t` is strictly cone preserving for every `t > 0`. -/
def IsStronglyDiffPositive (C : ConeField I M) (φ : ℝ → M → M) : Prop :=
  IsDiffPositive C φ ∧ ∀ t : ℝ, 0 < t → IsStrictlyConePreservingMap C (φ t)

/-- Definitional unfolding of `IsStronglyDiffPositive`. -/
theorem isStronglyDiffPositive_def (C : ConeField I M) (φ : ℝ → M → M) :
    IsStronglyDiffPositive C φ =
      (IsDiffPositive C φ ∧ ∀ t : ℝ, 0 < t → IsStrictlyConePreservingMap C (φ t)) := rfl

@[simp, grind =]
theorem isStronglyDiffPositive_iff {C : ConeField I M} {φ : ℝ → M → M} :
    IsStronglyDiffPositive C φ ↔
      IsDiffPositive C φ ∧ ∀ t : ℝ, 0 < t → IsStrictlyConePreservingMap C (φ t) := Iff.rfl

theorem isConePreservingMapOn_univ_iff {C : ConeField I M} {f : M → M} :
    IsConePreservingMapOn C f univ ↔ IsConePreservingMap C f := by
  simp [isConePreservingMapOn_iff, isConePreservingMap_iff]

theorem isStrictlyConePreservingMapOn_univ_iff {C : ConeField I M} {f : M → M} :
    IsStrictlyConePreservingMapOn C f univ ↔ IsStrictlyConePreservingMap C f := by
  simp [isStrictlyConePreservingMapOn_iff, isStrictlyConePreservingMap_iff]

namespace IsConePreservingMap

theorem isConePreservingMapOn {C : ConeField I M} {f : M → M} (hf : IsConePreservingMap C f)
    (s : Set M) : IsConePreservingMapOn C f s := fun x _ ↦ hf x

theorem mdifferentiableAt {C : ConeField I M} {f : M → M} (hf : IsConePreservingMap C f) (x : M) :
    MDifferentiableAt I I f x := (hf x).1

theorem mdifferentiable {C : ConeField I M} {f : M → M} (hf : IsConePreservingMap C f) :
    MDifferentiable I I f := fun x ↦ (hf x).1

theorem image_cone_subset {C : ConeField I M} {f : M → M} (hf : IsConePreservingMap C f) (x : M) :
    mfderiv I I f x '' C.cone x ⊆ C.cone (f x) := (hf x).2

theorem mfderiv_mem {C : ConeField I M} {f : M → M} (hf : IsConePreservingMap C f) {x : M}
    {v : TangentSpace I x} (hv : v ∈ C.cone x) : mfderiv I I f x v ∈ C.cone (f x) :=
  (hf x).2 ⟨v, hv, rfl⟩

/-- The identity map is cone preserving on any charted space. -/
theorem id (C : ConeField I M) : IsConePreservingMap C _root_.id := fun x ↦
  ⟨mdifferentiableAt_id, by rintro _ ⟨v, hv, rfl⟩; simpa [mfderiv_id] using hv⟩

/-- Composition preserves `IsConePreservingMap`. -/
theorem comp {C : ConeField I M} {f g : M → M} (hg : IsConePreservingMap C g)
    (hf : IsConePreservingMap C f) : IsConePreservingMap C (g ∘ f) := fun x ↦ by
  refine ⟨(hg.mdifferentiableAt (f x)).comp x (hf.mdifferentiableAt x), ?_⟩
  rintro _ ⟨v, hv, rfl⟩
  rw [mfderiv_comp x (hg.mdifferentiableAt (f x)) (hf.mdifferentiableAt x),
    ContinuousLinearMap.comp_apply]
  exact hg.mfderiv_mem (hf.mfderiv_mem hv)

/-- A `C^1` cone-preserving map preserves the conal order `ConalLe`. -/
theorem conalLe_map {C : ConeField I M} {f : M → M} (hf : IsConePreservingMap C f)
    (hcont : ContMDiff I I 1 f) {x y : M} (hxy : ConalLe C x y) : ConalLe C (f x) (f y) :=
  hxy.map hcont fun _ _ hv ↦ hf.mfderiv_mem hv

end IsConePreservingMap

namespace IsStrictlyConePreservingMap

theorem isStrictlyConePreservingMapOn {C : ConeField I M} {f : M → M}
    (hf : IsStrictlyConePreservingMap C f) (s : Set M) :
    IsStrictlyConePreservingMapOn C f s := fun x _ ↦ hf x

theorem mdifferentiableAt {C : ConeField I M} {f : M → M} (hf : IsStrictlyConePreservingMap C f)
    (x : M) : MDifferentiableAt I I f x := (hf x).1

theorem mdifferentiable {C : ConeField I M} {f : M → M} (hf : IsStrictlyConePreservingMap C f) :
    MDifferentiable I I f := fun x ↦ (hf x).1

theorem image_cone_sdiff_subset {C : ConeField I M} {f : M → M}
    (hf : IsStrictlyConePreservingMap C f) (x : M) :
    mfderiv I I f x '' (C.cone x \ {0}) ⊆ interior (C.cone (f x)) := (hf x).2

theorem mfderiv_mem_interior {C : ConeField I M} {f : M → M}
    (hf : IsStrictlyConePreservingMap C f) {x : M} {v : TangentSpace I x} (hv : v ∈ C.cone x)
    (hv0 : v ≠ 0) : mfderiv I I f x v ∈ interior (C.cone (f x)) :=
  (hf x).2 ⟨v, ⟨hv, hv0⟩, rfl⟩

/-- Every strictly cone-preserving map with respect to a pointed solid cone field is cone
preserving. -/
theorem isConePreservingMap {C : ConeField I M} (hC : C.IsPointedSolid) {f : M → M}
    (hf : IsStrictlyConePreservingMap C f) : IsConePreservingMap C f := fun x ↦ by
  refine ⟨hf.mdifferentiableAt x, ?_⟩
  rintro _ ⟨v, hv, rfl⟩
  rcases eq_or_ne v 0 with rfl | hv0
  · simpa using (hC (f x)).1.zero_mem
  · exact interior_subset (hf.mfderiv_mem_interior hv hv0)

/-- On a nontrivial model space, a strictly cone-preserving map sends `interior (C.cone x)` into
`interior (C.cone (f x))`. -/
theorem mfderiv_interior_mem_interior [Nontrivial E] {C : ConeField I M} (hC : C.IsPointedSolid)
    {f : M → M} (hf : IsStrictlyConePreservingMap C f) {x : M} {v : TangentSpace I x}
    (hv : v ∈ interior (C.cone x)) : mfderiv I I f x v ∈ interior (C.cone (f x)) := by
  have : Nontrivial (TangentSpace I x) := (tangentSpaceCastModel I x).symm.injective.nontrivial
  exact hf.mfderiv_mem_interior (interior_subset hv) fun h0 ↦
    (hC x).1.zero_notMem_interior (h0 ▸ hv)

/-- On a nontrivial model space, composition preserves `IsStrictlyConePreservingMap`. -/
theorem comp [Nontrivial E] {C : ConeField I M} (hC : C.IsPointedSolid) {f g : M → M}
    (hg : IsStrictlyConePreservingMap C g) (hf : IsStrictlyConePreservingMap C f) :
    IsStrictlyConePreservingMap C (g ∘ f) := fun x ↦ by
  refine ⟨(hg.mdifferentiableAt (f x)).comp x (hf.mdifferentiableAt x), ?_⟩
  rintro _ ⟨v, ⟨hv, hv0⟩, rfl⟩
  rw [mfderiv_comp x (hg.mdifferentiableAt (f x)) (hf.mdifferentiableAt x),
    ContinuousLinearMap.comp_apply]
  exact hg.mfderiv_interior_mem_interior hC (hf.mfderiv_mem_interior hv hv0)

/-- Precomposing a strictly cone-preserving map with a cone-preserving map having fibrewise
injective differentials yields a strictly cone-preserving map. -/
theorem comp_isConePreservingMap_of_injective {C : ConeField I M} {f g : M → M}
    (hg : IsStrictlyConePreservingMap C g) (hf : IsConePreservingMap C f)
    (hinj : ∀ x : M, Injective (mfderiv I I f x)) :
    IsStrictlyConePreservingMap C (g ∘ f) := fun x ↦ by
  refine ⟨(hg.mdifferentiableAt (f x)).comp x (hf.mdifferentiableAt x), ?_⟩
  rintro _ ⟨v, ⟨hv, hv0⟩, rfl⟩
  rw [mfderiv_comp x (hg.mdifferentiableAt (f x)) (hf.mdifferentiableAt x),
    ContinuousLinearMap.comp_apply]
  exact hg.mfderiv_mem_interior (hf.mfderiv_mem hv) fun h0 ↦
    hv0 (hinj x (h0.trans (map_zero _).symm))

/-- On a nontrivial model space, a `C^1` strictly cone-preserving map preserves `ConalSLe`. -/
theorem conalSLe_of_conalSLe [Nontrivial E] {C : ConeField I M} (hC : C.IsPointedSolid) {f : M → M}
    (hf : IsStrictlyConePreservingMap C f) (hcont : ContMDiff I I 1 f) {x y : M}
    (hxy : ConalSLe C x y) : ConalSLe C (f x) (f y) :=
  hxy.map hcont fun _ _ hv ↦ hf.mfderiv_interior_mem_interior hC hv

end IsStrictlyConePreservingMap

/-- **Semiflow propagation of strict cone preservation**: if a differentiable semiflow `ψ` leaves
`K ⊆ M` positively invariant and is strictly cone preserving on `K` for all `t ∈ [t₀, 2 t₀]`
(`t₀ > 0`), then `ψ t` is strictly cone preserving on `K` for all `t ≥ t₀`. -/
theorem IsStrictlyConePreservingMapOn.of_semiflow_Icc [Nontrivial E] {C : ConeField I M}
    (hC : C.IsPointedSolid) {ψ : ℝ → M → M} {K : Set M} {t₀ : ℝ} (ht₀ : 0 < t₀)
    (hdiff : ∀ t : ℝ, 0 ≤ t → MDifferentiable I I (ψ t))
    (hadd : ∀ s t : ℝ, 0 ≤ s → 0 ≤ t → ∀ z : M, ψ (s + t) z = ψ s (ψ t z))
    (hinv : ∀ t : ℝ, 0 ≤ t → MapsTo (ψ t) K K)
    (hIcc : ∀ t ∈ Icc t₀ (2 * t₀), IsStrictlyConePreservingMapOn C (ψ t) K)
    {t : ℝ} (ht : t₀ ≤ t) :
    IsStrictlyConePreservingMapOn C (ψ t) K := by
  have hstep : ∀ (k : ℕ) {r : ℝ}, r ∈ Icc t₀ (2 * t₀) →
      IsStrictlyConePreservingMapOn C (ψ (r + k * t₀)) K := by
    intro k
    induction k with
    | zero =>
      intro r hr
      simpa using hIcc r hr
    | succ k ih =>
      intro r hr x hx
      have hr_pos : 0 < r := lt_of_lt_of_le ht₀ hr.1
      have hrk_nonneg : 0 ≤ r + k * t₀ := by positivity
      have heq : ψ (r + (k + 1 : ℕ) * t₀) = ψ (r + k * t₀) ∘ ψ t₀ := by
        funext z
        push_cast
        rw [show r + (k + 1 : ℝ) * t₀ = (r + k * t₀) + t₀ by ring]
        exact hadd _ _ hrk_nonneg ht₀.le z
      refine ⟨hdiff _ (by positivity) x, ?_⟩
      rintro _ ⟨v, ⟨hv, hv0⟩, rfl⟩
      rw [heq, mfderiv_comp x (hdiff _ hrk_nonneg (ψ t₀ x)) (hdiff t₀ ht₀.le x),
        ContinuousLinearMap.comp_apply]
      have ht₀_mem : t₀ ∈ Icc t₀ (2 * t₀) := ⟨le_rfl, by linarith⟩
      have hu : mfderiv I I (ψ t₀) x v ∈ interior (C.cone (ψ t₀ x)) :=
        (hIcc t₀ ht₀_mem x hx).2 ⟨v, ⟨hv, hv0⟩, rfl⟩
      have : Nontrivial (TangentSpace I (ψ t₀ x)) :=
        (tangentSpaceCastModel I (ψ t₀ x)).symm.injective.nontrivial
      have hu0 : mfderiv I I (ψ t₀) x v ≠ 0 := fun h0 ↦
        (hC (ψ t₀ x)).1.zero_notMem_interior (h0 ▸ hu)
      simpa only [Function.comp_apply] using
        (ih hr (ψ t₀ x) (hinv t₀ ht₀.le hx)).2 ⟨_, ⟨interior_subset hu, hu0⟩, rfl⟩
  let k : ℕ := ⌊(t - t₀) / t₀⌋₊
  let r : ℝ := t - k * t₀
  have hsub_nonneg : 0 ≤ (t - t₀) / t₀ := div_nonneg (sub_nonneg.mpr ht) ht₀.le
  have hk_le : (k : ℝ) * t₀ ≤ t - t₀ := (le_div_iff₀ ht₀).mp (Nat.floor_le hsub_nonneg)
  have hk_lt : t - t₀ < ((k : ℝ) + 1) * t₀ := (div_lt_iff₀ ht₀).mp (Nat.lt_floor_add_one _)
  have hr_mem : r ∈ Icc t₀ (2 * t₀) := ⟨by dsimp [r]; linarith, by dsimp [r]; linarith⟩
  have htr : r + k * t₀ = t := by dsimp [r]; ring
  simpa only [htr] using hstep k hr_mem

namespace IsDiffPositive

theorem isConePreservingMap {C : ConeField I M} {φ : ℝ → M → M} (hφ : IsDiffPositive C φ) {t : ℝ}
    (ht : 0 ≤ t) : IsConePreservingMap C (φ t) := hφ t ht

/-- A differentially positive family of `C^1` maps preserves `ConalLe` for all `t ≥ 0`. -/
theorem conalLe_map {C : ConeField I M} {φ : ℝ → M → M} (hφ : IsDiffPositive C φ) {t : ℝ}
    (ht : 0 ≤ t) (hcont : ContMDiff I I 1 (φ t)) {x y : M} (hxy : ConalLe C x y) :
    ConalLe C (φ t x) (φ t y) :=
  (hφ t ht).conalLe_map hcont hxy

end IsDiffPositive

namespace IsStronglyDiffPositive

theorem isDiffPositive {C : ConeField I M} {φ : ℝ → M → M} (hφ : IsStronglyDiffPositive C φ) :
    IsDiffPositive C φ := hφ.1

theorem isStrictlyConePreservingMap {C : ConeField I M} {φ : ℝ → M → M}
    (hφ : IsStronglyDiffPositive C φ) {t : ℝ} (ht : 0 < t) :
    IsStrictlyConePreservingMap C (φ t) := hφ.2 t ht

/-- Criterion for `IsStronglyDiffPositive` when `φ 0 = id` and `φ t` is strictly cone preserving for
all `t > 0`. -/
theorem of_forall_pos {C : ConeField I M} (hC : C.IsPointedSolid)
    {φ : ℝ → M → M} (h0 : ∀ x : M, φ 0 x = x)
    (hpos : ∀ t : ℝ, 0 < t → IsStrictlyConePreservingMap C (φ t)) :
    IsStronglyDiffPositive C φ := by
  refine ⟨fun t ht ↦ ?_, hpos⟩
  rcases eq_or_lt_of_le ht with rfl | ht'
  · rw [show φ 0 = _root_.id from funext h0]
    exact IsConePreservingMap.id C
  · exact (hpos t ht').isConePreservingMap hC

end IsStronglyDiffPositive

end DefsAndCalculus

/-! ### Part 2: Strong monotonicity and openness of the strict flow relation -/

section StrongMonotonicity

section NormedConeIncrement

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

private lemma add_mem_of_isOpen_convex_cone {W : Set E} (hopen : IsOpen W) (hconv : Convex ℝ W)
    (hpos : ∀ c : ℝ, 0 < c → ∀ w ∈ W, c • w ∈ W) {w₁ w₂ : E} (hw₁ : w₁ ∈ W)
    (hw₂ : w₂ ∈ closure W) : w₁ + w₂ ∈ W := by
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp hopen w₁ hw₁
  obtain ⟨z, hzW, hzdist⟩ := Metric.mem_closure_iff.mp hw₂ δ hδ
  have hshift : w₁ + (w₂ - z) ∈ W := hball (by simpa [mem_ball, dist_eq_norm] using hzdist)
  have hmid : (2 : ℝ)⁻¹ • (w₁ + (w₂ - z)) + (2 : ℝ)⁻¹ • z ∈ W :=
    hconv hshift hzW (by norm_num) (by norm_num) (by norm_num)
  have hscale := hpos 2 two_pos _ hmid
  rwa [smul_add, smul_smul, smul_smul, mul_inv_cancel₀ two_ne_zero, one_smul, one_smul,
    add_assoc, sub_add_cancel] at hscale

private lemma zero_mem_closure_of_pos_smul {W : Set E} (hne : W.Nonempty)
    (hpos : ∀ c : ℝ, 0 < c → ∀ w ∈ W, c • w ∈ W) : (0 : E) ∈ closure W := by
  obtain ⟨w, hw⟩ := hne
  rw [Metric.mem_closure_iff]
  intro ε hε
  let c : ℝ := ε / (2 * (‖w‖ + 1))
  have hc : 0 < c := by positivity
  refine ⟨c • w, hpos c hc w hw, ?_⟩
  rw [dist_zero_left, norm_smul, Real.norm_eq_abs, abs_of_pos hc, div_mul_eq_mul_div,
    div_lt_iff₀ (by positivity : 0 < 2 * (‖w‖ + 1))]
  nlinarith [norm_nonneg w]

private lemma smul_mem_closure_of_pos_smul {W : Set E} (hne : W.Nonempty)
    (hpos : ∀ c : ℝ, 0 < c → ∀ w ∈ W, c • w ∈ W) {c : ℝ} (hc : 0 ≤ c) {z : E}
    (hz : z ∈ closure W) : c • z ∈ closure W := by
  rcases eq_or_lt_of_le hc with rfl | hc'
  · simpa using zero_mem_closure_of_pos_smul hne hpos
  · refine closure_minimal ?_ isClosed_closure
      (image_closure_subset_closure_image (continuous_const.smul continuous_id)
        (mem_image_of_mem _ hz))
    rintro _ ⟨w, hw, rfl⟩
    exact subset_closure (hpos c hc' w hw)

private lemma sub_mem_closure_of_deriv_mem {W : Set E} (hconv : Convex ℝ W) (hne : W.Nonempty)
    (hpos : ∀ c : ℝ, 0 < c → ∀ w ∈ W, c • w ∈ W) {g : ℝ → E} {u v : ℝ} (huv : u ≤ v)
    (hcont : ContinuousOn g (Icc u v)) (hdiff : DifferentiableOn ℝ g (Ioo u v))
    (hvel : ∀ s ∈ Ioo u v, deriv g s ∈ ({0} : Set E) ∪ W) :
    g v - g u ∈ closure W := by
  rcases eq_or_lt_of_le huv with rfl | huv'
  · simpa using zero_mem_closure_of_pos_smul hne hpos
  by_contra hnot
  obtain ⟨φ, α, hφα, hα_gt⟩ :=
    geometric_hahn_banach_point_closed hconv.closure isClosed_closure hnot
  have hα_neg : α < 0 := by simpa using hα_gt 0 (zero_mem_closure_of_pos_smul hne hpos)
  have hφ_nonneg : ∀ z ∈ closure W, 0 ≤ φ z := fun z hz ↦ by
    by_contra hz_neg
    push Not at hz_neg
    let c : ℝ := (|α| + 1) / (-φ z)
    have hc : 0 < c := div_pos (by positivity) (neg_pos.mpr hz_neg)
    have hcz := hα_gt (c • z) (smul_mem_closure_of_pos_smul hne hpos hc.le hz)
    rw [map_smul, smul_eq_mul] at hcz
    have hmul : c * (-φ z) = |α| + 1 := div_mul_cancel₀ _ (neg_ne_zero.mpr hz_neg.ne)
    linarith [le_abs_self (-α), abs_neg α]
  have hmono : MonotoneOn (φ ∘ g) (Icc u v) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc u v) (φ.continuous.comp_continuousOn hcont) ?_ ?_
    · rw [interior_Icc]
      exact φ.differentiable.comp_differentiableOn hdiff
    · rw [interior_Icc]
      intro s hs
      have hds : HasDerivAt (φ ∘ g) (φ (deriv g s)) s :=
        φ.hasFDerivAt.comp_hasDerivAt s
          ((hdiff s hs).differentiableAt (Ioo_mem_nhds hs.1 hs.2)).hasDerivAt
      rw [hds.deriv]
      rcases hvel s hs with h0 | hw
      · simp [mem_singleton_iff.mp h0]
      · exact hφ_nonneg _ (subset_closure hw)
  have hle : φ (g u) ≤ φ (g v) := hmono (left_mem_Icc.mpr huv) (right_mem_Icc.mpr huv) huv
  have hsub_nonneg : 0 ≤ φ (g v - g u) := by rw [map_sub]; linarith
  linarith

private lemma sub_mem_open_cone_of_contDiffOn {W : Set E} (hopen : IsOpen W) (hconv : Convex ℝ W)
    (hpos : ∀ c : ℝ, 0 < c → ∀ w ∈ W, c • w ∈ W) {g : ℝ → E} {a b : ℝ} (hab : a < b)
    (hg : ContDiffOn ℝ 1 g (Icc a b)) (hne_end : g a ≠ g b)
    (hvel : ∀ s ∈ Icc a b, derivWithin g (Icc a b) s ∈ ({0} : Set E) ∪ W) :
    g b - g a ∈ W := by
  have hdiff_Ioo : DifferentiableOn ℝ g (Ioo a b) := fun s hs ↦
    ((hg.differentiableOn one_ne_zero s (Ioo_subset_Icc_self hs)).differentiableAt
      (Icc_mem_nhds hs.1 hs.2)).differentiableWithinAt
  have hderiv_eq : ∀ s ∈ Ioo a b, deriv g s = derivWithin g (Icc a b) s := fun s hs ↦
    (derivWithin_of_mem_nhds (Icc_mem_nhds hs.1 hs.2)).symm
  have hcont_deriv : ContinuousOn (derivWithin g (Icc a b)) (Icc a b) :=
    hg.continuousOn_derivWithin (uniqueDiffOn_Icc hab) le_rfl
  have hex_ne : ∃ s₀ ∈ Ioo a b, deriv g s₀ ≠ 0 := by
    by_contra hall
    push Not at hall
    have hall_Icc : ∀ s ∈ Icc a b, derivWithin g (Icc a b) s = 0 := by
      have hcl : Icc a b ⊆ closure (Ioo a b) := by rw [closure_Ioo hab.ne]
      let Z : Set ℝ := Icc a b ∩ derivWithin g (Icc a b) ⁻¹' {0}
      have hclosed : IsClosed Z :=
        hcont_deriv.preimage_isClosed_of_isClosed isClosed_Icc isClosed_singleton
      have hsub : Ioo a b ⊆ Z := fun t ht ↦
        ⟨Ioo_subset_Icc_self ht, (hderiv_eq t ht).symm.trans (hall t ht)⟩
      exact fun s hs ↦ (closure_minimal hsub hclosed (hcl hs)).2
    have hnorm0 : ‖g b - g a‖ ≤ 0 * ‖b - a‖ :=
      Convex.norm_image_sub_le_of_norm_derivWithin_le (hg.differentiableOn one_ne_zero)
        (fun s hs ↦ by simp [hall_Icc s hs]) (convex_Icc a b)
        (left_mem_Icc.mpr hab.le) (right_mem_Icc.mpr hab.le)
    rw [zero_mul, norm_le_zero_iff, sub_eq_zero] at hnorm0
    exact hne_end hnorm0.symm
  obtain ⟨s₀, hs₀, hds₀_ne⟩ := hex_ne
  have hw₀ : deriv g s₀ ∈ W :=
    (hderiv_eq s₀ hs₀ ▸ hvel s₀ (Ioo_subset_Icc_self hs₀)).resolve_left hds₀_ne
  obtain ⟨r, hr, hball_w₀⟩ := Metric.isOpen_iff.mp hopen (deriv g s₀) hw₀
  have hclosed_w₀ : closedBall (deriv g s₀) (r / 2) ⊆ W :=
    (closedBall_subset_ball (half_lt_self hr)).trans hball_w₀
  have hcont_at : ContinuousAt (derivWithin g (Icc a b)) s₀ :=
    (hcont_deriv s₀ (Ioo_subset_Icc_self hs₀)).continuousAt (Icc_mem_nhds hs₀.1 hs₀.2)
  have hnhds : Ioo a b ∩ derivWithin g (Icc a b) ⁻¹' ball (deriv g s₀) (r / 2) ∈ 𝓝 s₀ :=
    Filter.inter_mem (Ioo_mem_nhds hs₀.1 hs₀.2)
      (hcont_at.preimage_mem_nhds (by rw [← hderiv_eq s₀ hs₀]; exact ball_mem_nhds _ (half_pos hr)))
  obtain ⟨δ, hδ, hδ_sub⟩ := Metric.mem_nhds_iff.mp hnhds
  let u : ℝ := s₀ - δ / 2
  let v : ℝ := s₀ + δ / 2
  have huv : u < v := by dsimp [u, v]; linarith
  have hau : a ≤ u := (hδ_sub (show u ∈ ball s₀ δ by
    rw [mem_ball, Real.dist_eq, abs_lt]
    exact ⟨by dsimp [u]; linarith, by dsimp [u]; linarith⟩)).1.1.le
  have hvb : v ≤ b := (hδ_sub (show v ∈ ball s₀ δ by
    rw [mem_ball, Real.dist_eq, abs_lt]
    exact ⟨by dsimp [v]; linarith, by dsimp [v]; linarith⟩)).1.2.le
  let G : ℝ → E := fun s ↦ g s - (s - u) • deriv g s₀
  have hG_norm : ‖G v - G u‖ ≤ (r / 2) * ‖v - u‖ := by
    refine Convex.norm_image_sub_le_of_norm_derivWithin_le (s := Icc u v)
      (fun s hs ↦ ?_) (fun s hs ↦ ?_) (convex_Icc u v)
      (left_mem_Icc.mpr huv.le) (right_mem_Icc.mpr huv.le)
    · refine ((hg.differentiableOn one_ne_zero s (Icc_subset_Icc hau hvb hs)).mono
        (Icc_subset_Icc hau hvb)).sub ?_
      exact ((differentiableAt_id.sub (differentiableAt_const u)).smul_const
        (deriv g s₀)).differentiableWithinAt
    · have hs_ball : s ∈ ball s₀ δ := by
        rw [mem_ball, Real.dist_eq, abs_lt]
        exact ⟨by dsimp [u] at hs; linarith [hs.1], by dsimp [v] at hs; linarith [hs.2]⟩
      have hG_deriv : HasDerivWithinAt G
          (derivWithin g (Icc a b) s - deriv g s₀) (Icc u v) s := by
        have hg_d : HasDerivWithinAt g (derivWithin g (Icc a b) s) (Icc u v) s :=
          ((hg.differentiableOn one_ne_zero s
            (Icc_subset_Icc hau hvb hs)).hasDerivWithinAt).mono (Icc_subset_Icc hau hvb)
        have hlin_d : HasDerivWithinAt (fun t : ℝ ↦ (t - u) • deriv g s₀)
            ((1 : ℝ) • deriv g s₀) (Icc u v) s :=
          (((hasDerivAt_id s).sub_const u).smul_const (deriv g s₀)).hasDerivWithinAt
        rw [one_smul] at hlin_d
        exact hg_d.sub hlin_d
      rw [hG_deriv.derivWithin (uniqueDiffOn_Icc huv s hs)]
      exact (mem_ball_iff_norm.mp (hδ_sub hs_ball).2).le
  have hvu_pos : 0 < v - u := sub_pos.mpr huv
  have hslope_mem : (v - u)⁻¹ • (g v - g u) ∈ W := by
    refine hclosed_w₀ ?_
    rw [mem_closedBall, dist_eq_norm]
    have hGu : G v - G u = (g v - g u) - (v - u) • deriv g s₀ := by
      dsimp [G]; rw [sub_self, zero_smul, sub_zero]; abel
    have hrew : (v - u)⁻¹ • (g v - g u) - deriv g s₀ = (v - u)⁻¹ • (G v - G u) :=
      calc (v - u)⁻¹ • (g v - g u) - deriv g s₀
          = (v - u)⁻¹ • (g v - g u) - (v - u)⁻¹ • ((v - u) • deriv g s₀) := by
            rw [inv_smul_smul₀ hvu_pos.ne']
        _ = (v - u)⁻¹ • (G v - G u) := by rw [← smul_sub, hGu]
    rw [hrew, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hvu_pos)]
    rw [Real.norm_eq_abs, abs_of_pos hvu_pos] at hG_norm
    calc (v - u)⁻¹ * ‖G v - G u‖ ≤ (v - u)⁻¹ * (r / 2 * (v - u)) :=
          mul_le_mul_of_nonneg_left hG_norm (inv_nonneg.mpr hvu_pos.le)
      _ = r / 2 := by field_simp
  have hgvu_mem : g v - g u ∈ W := by
    simpa [smul_inv_smul₀ hvu_pos.ne'] using hpos (v - u) hvu_pos _ hslope_mem
  have hne_W : W.Nonempty := ⟨deriv g s₀, hw₀⟩
  have hub : u ≤ b := huv.le.trans hvb
  have hav : a ≤ v := hau.trans huv.le
  have hgau_mem : g u - g a ∈ closure W :=
    sub_mem_closure_of_deriv_mem hconv hne_W hpos hau
      (hg.continuousOn.mono (Icc_subset_Icc le_rfl hub))
      (hdiff_Ioo.mono (Ioo_subset_Ioo le_rfl hub))
      fun s hs ↦ hderiv_eq s (Ioo_subset_Ioo le_rfl hub hs) ▸
        hvel s (Ioo_subset_Icc_self (Ioo_subset_Ioo le_rfl hub hs))
  have hgbv_mem : g b - g v ∈ closure W :=
    sub_mem_closure_of_deriv_mem hconv hne_W hpos hvb
      (hg.continuousOn.mono (Icc_subset_Icc hav le_rfl))
      (hdiff_Ioo.mono (Ioo_subset_Ioo hav le_rfl))
      fun s hs ↦ hderiv_eq s (Ioo_subset_Ioo hav le_rfl hs) ▸
        hvel s (Ioo_subset_Icc_self (Ioo_subset_Ioo hav le_rfl hs))
  have hsum₁ : (g v - g u) + (g u - g a) ∈ W :=
    add_mem_of_isOpen_convex_cone hopen hconv hpos hgvu_mem hgau_mem
  have hsum₂ : ((g v - g u) + (g u - g a)) + (g b - g v) ∈ W :=
    add_mem_of_isOpen_convex_cone hopen hconv hpos hsum₁ hgbv_mem
  simpa [sub_add_sub_cancel, add_comm, add_left_comm, add_assoc] using hsum₂

end NormedConeIncrement

section ManifoldStrongMonotonicity

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

open TauCeti.Manifold

private lemma exists_ball_extChartAt_symm_mem [I.Boundaryless] {x : M} {W : Set M} (hW : W ∈ 𝓝 x) :
    ∃ ρ > 0, ball (extChartAt I x x) ρ ⊆ (extChartAt I x).target ∧
      ∀ z ∈ ball (extChartAt I x x) ρ, (extChartAt I x).symm z ∈ W := by
  let e := extChartAt I x
  have htgt := (isOpen_extChartAt_target (I := I) x).mem_nhds (mem_extChartAt_target (I := I) x)
  have hW_pre : e.symm ⁻¹' W ∈ 𝓝 (e x) :=
    ((continuousOn_extChartAt_symm (I := I) x).continuousAt htgt).preimage_mem_nhds
      (by simpa [e] using hW)
  obtain ⟨ρ, hρ, hBρ⟩ := Metric.mem_nhds_iff.mp (Filter.inter_mem htgt hW_pre)
  exact ⟨ρ, hρ, fun z hz ↦ (hBρ hz).1, fun z hz ↦ (hBρ hz).2⟩

private lemma conalSLe_extChartAt_symm_of_segment [IsManifold I 1 M] [I.Boundaryless]
    {C : ConeField I M} (hsolid : C.IsPointedSolid) {x₀ : M} {B V : Set E}
    (hB_sub : B ⊆ (extChartAt I x₀).target)
    (hBV : ∀ z ∈ B, ∀ w ∈ V,
      (trivializationAt E (TangentSpace I) x₀).symmL ℝ ((extChartAt I x₀).symm z) w ∈
        interior (C.cone ((extChartAt I x₀).symm z)))
    {p q : E} (hseg : segment ℝ p q ⊆ B) {c : ℝ} (hc : 0 < c) (hq : c⁻¹ • (q - p) ∈ V) :
    ConalSLe C ((extChartAt I x₀).symm p) ((extChartAt I x₀).symm q) := by
  let e := extChartAt I x₀
  let tr := trivializationAt E (TangentSpace I) x₀
  let L : ℝ → E := fun s ↦ p + s • (q - p)
  have hL_maps : MapsTo L (Icc 0 1) e.target := fun s hs ↦
    hB_sub (hseg (segment_eq_image' ℝ p q ▸ ⟨s, hs, rfl⟩))
  have he_symm_cont : ContMDiffOn 𝓘(ℝ, E) I 1 e.symm e.target :=
    contMDiffOn_extChartAt_symm (x := x₀)
  rw [conalSLe_def]
  refine ⟨e.symm ∘ L, IsStrictlyConalCurveOn.of_contMDiffOn zero_lt_one
    (he_symm_cont.comp (contDiff_const.add (contDiff_id.smul contDiff_const)).contMDiff.contMDiffOn
      hL_maps) fun s hs ↦ ?_, by dsimp only [L]; simp [e], by dsimp only [L]; simp [e]⟩
  have hzB : L s ∈ B := hseg (segment_eq_image' ℝ p q ▸ ⟨s, hs, rfl⟩)
  have hz_tgt : L s ∈ e.target := hB_sub hzB
  have hL_deriv : HasDerivWithinAt L (q - p) (Icc 0 1) s := by
    simpa [L] using (((hasDerivAt_id s).smul_const (q - p)).const_add p).hasDerivWithinAt
  have he_diff : MDifferentiableAt 𝓘(ℝ, E) I e.symm (L s) :=
    ((he_symm_cont (L s) hz_tgt).mdifferentiableWithinAt one_ne_zero).mdifferentiableAt
      ((isOpen_extChartAt_target x₀).mem_nhds hz_tgt)
  have hvel : curveVelocityWithin I (e.symm ∘ L) (Icc 0 1) s =
      tr.symmL ℝ (e.symm (L s)) (q - p) := by
    have htr : tr.symmL ℝ (e.symm (L s)) = mfderiv 𝓘(ℝ, E) I e.symm (L s) := by
      rw [TangentBundle.symmL_trivializationAt (by simpa [e] using e.map_target hz_tgt),
        e.right_inv hz_tgt, ModelWithCorners.range_eq_univ, mfderivWithin_univ]
    rw [htr]
    refine curveVelocityWithin_eq_of_hasMFDerivWithinAt ?_ (uniqueDiffOn_Icc zero_lt_one s hs)
    refine (he_diff.hasMFDerivAt.comp_hasMFDerivWithinAt s
      hL_deriv.hasFDerivWithinAt.hasMFDerivWithinAt).congr_mfderiv (ContinuousLinearMap.ext fun z ↦
        map_smul (mfderiv 𝓘(ℝ, E) I e.symm (L s)) (show ℝ from z) (q - p))
  rw [hvel, ← smul_inv_smul₀ hc.ne' (q - p), map_smul]
  exact (hsolid (e.symm (L s))).smul_mem_interior hc (hBV (L s) hzB _ hq)

private lemma subsingleton_eq_of_continuousOn (I : ModelWithCorners ℝ E H) [Subsingleton E]
    {γ : ℝ → M} {a b : ℝ} (hab : a ≤ b) (hγ : ContinuousOn γ (Icc a b)) : γ a = γ b := by
  have hloc : ∀ t : Icc a b, ∃ U ∈ 𝓝 t, ∀ s ∈ U, γ s.val = γ t.val := fun t ↦ by
    let e := extChartAt I (γ t.val)
    have hpre : (γ ∘ Subtype.val) ⁻¹' e.source ∈ 𝓝 t :=
      (hγ.comp_continuous continuous_subtypeVal fun s ↦ s.property).continuousAt.preimage_mem_nhds
        ((isOpen_extChartAt_source (γ t.val)).mem_nhds (mem_extChartAt_source (γ t.val)))
    exact ⟨_, hpre, fun s hs ↦ e.injOn hs (mem_extChartAt_source (γ t.val)) (Subsingleton.elim _ _)⟩
  let S : Set (Icc a b) := {t | γ t.val = γ a}
  have hopen : IsOpen S := isOpen_iff_mem_nhds.mpr fun t ht ↦ by
    obtain ⟨U, hU, hconst⟩ := hloc t
    filter_upwards [hU] with s hs using (hconst s hs).trans ht
  have hopen_compl : IsOpen Sᶜ := isOpen_iff_mem_nhds.mpr fun t ht ↦ by
    obtain ⟨U, hU, hconst⟩ := hloc t
    filter_upwards [hU] with s hs hmem using ht ((hconst s hs).symm.trans hmem)
  have : PreconnectedSpace (Icc a b) := isPreconnected_iff_preconnectedSpace.mp isPreconnected_Icc
  have hall : S = univ := IsClopen.eq_univ ⟨isOpen_compl_iff.mp hopen_compl, hopen⟩
    ⟨⟨a, left_mem_Icc.mpr hab⟩, rfl⟩
  have hmem : (⟨b, right_mem_Icc.mpr hab⟩ : Icc a b) ∈ S := hall.symm ▸ mem_univ _
  exact hmem.symm

/-- Given a `C^1` map `f : M → M` strictly cone preserving at `z₀`, constructs an open neighborhood
`U₀` of `z₀`, a target chart ball `ball (extChartAt I (f z₀) (f z₀)) ρ₂`, and an open convex cone
`W₀ ⊆ E` separating `inTangentCoordinates I I id f (mfderiv I I f) z₀ z` on `C.cone z \ {0}` from
`interior (C.cone w)`. -/
theorem exists_local_open_cone_at [FiniteDimensional ℝ E] [Nontrivial E] [IsManifold I 1 M]
    [I.Boundaryless] {C : ConeField I M} (hsolid : C.IsPointedSolid) (hC : C.IsContinuous)
    {f : M → M} (hcont : ContMDiff I I 1 f) {z₀ : M}
    (hfz₀ : mfderiv I I f z₀ '' (C.cone z₀ \ {0}) ⊆ interior (C.cone (f z₀))) :
    ∃ (U₀ : Set M) (ρ₂ δ_op : ℝ) (W₀ : Set E),
      IsOpen U₀ ∧ z₀ ∈ U₀ ∧ 0 < ρ₂ ∧ 0 < δ_op ∧
      IsOpen W₀ ∧ Convex ℝ W₀ ∧ (∀ c : ℝ, 0 < c → ∀ w ∈ W₀, c • w ∈ W₀) ∧
      U₀ ⊆ (chartAt H z₀).source ∧
      ball (extChartAt I (f z₀) (f z₀)) ρ₂ ⊆ (extChartAt I (f z₀)).target ∧
      (∀ z ∈ U₀, f z ∈ (extChartAt I (f z₀)).source ∧
        extChartAt I (f z₀) (f z) ∈ ball (extChartAt I (f z₀) (f z₀)) ρ₂) ∧
      (∀ z ∈ U₀, ∀ L : E →L[ℝ] E,
        ‖L - inTangentCoordinates I I id f (mfderiv I I f) z₀ z‖ < δ_op →
        ∀ v : E, (trivializationAt E (TangentSpace I) z₀).symmL ℝ z v ∈ C.cone z →
          v ≠ 0 → L v ∈ W₀) ∧
      (∀ q ∈ ball (extChartAt I (f z₀) (f z₀)) ρ₂, ∀ w ∈ W₀,
        (trivializationAt E (TangentSpace I) (f z₀)).symmL ℝ
          ((extChartAt I (f z₀)).symm q) w ∈
          interior (C.cone ((extChartAt I (f z₀)).symm q))) := by
  let w₀ := f z₀
  let tr₁ := trivializationAt E (TangentSpace I) z₀
  let e₂ := extChartAt I w₀
  let tr₂ := trivializationAt E (TangentSpace I) w₀
  let L_map : M → E →L[ℝ] E := inTangentCoordinates I I id f (mfderiv I I f) z₀
  let L₀ : E →L[ℝ] E := L_map z₀
  have hbase₁ : z₀ ∈ tr₁.baseSet := by simp [tr₁]
  have hbase₂ : w₀ ∈ tr₂.baseSet := by simp [tr₂]
  let K₁ : Set E := tr₁.symmL ℝ z₀ ⁻¹' C.cone z₀
  let U₂ : Set E := tr₂.symmL ℝ w₀ ⁻¹' interior (C.cone w₀)
  have hK₁_closed : IsClosed K₁ := (hsolid z₀).1.isClosed.preimage (tr₁.symmL ℝ z₀).continuous
  have hU₂_open : IsOpen U₂ := isOpen_interior.preimage (tr₂.symmL ℝ w₀).continuous
  have hU₂_conv : Convex ℝ U₂ := (hsolid w₀).1.convex.interior.linear_preimage
    (tr₂.symmL ℝ w₀).toLinearMap
  let S₁ : Set E := K₁ ∩ sphere (0 : E) 1
  have hS₁_compact : IsCompact S₁ := (isCompact_sphere (0 : E) 1).inter_left hK₁_closed
  have hS₁_nonempty : S₁.Nonempty := by
    obtain ⟨u₀, hu₀⟩ := (hsolid z₀).nonempty_interior
    have : Nontrivial (TangentSpace I z₀) :=
      (tangentSpaceCastModel I z₀).symm.injective.nontrivial
    have hu₀_ne : u₀ ≠ 0 := fun h0 ↦ (hsolid z₀).1.zero_notMem_interior (h0 ▸ hu₀)
    let wE : E := tr₁.continuousLinearMapAt ℝ z₀ u₀
    have hwE_symm : tr₁.symmL ℝ z₀ wE = u₀ := tr₁.symmL_continuousLinearMapAt hbase₁ u₀
    have hwE_ne : wE ≠ 0 := fun h0 ↦ hu₀_ne (by simpa [h0] using hwE_symm.symm)
    have hwE_pos : 0 < ‖wE‖ := norm_pos_iff.mpr hwE_ne
    refine ⟨‖wE‖⁻¹ • wE, ?_, ?_⟩
    · change tr₁.symmL ℝ z₀ (‖wE‖⁻¹ • wE) ∈ C.cone z₀
      rw [map_smul, hwE_symm]
      exact (hsolid z₀).1.smul_mem (inv_nonneg.mpr hwE_pos.le) (interior_subset hu₀)
    · rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hwE_pos),
        inv_mul_cancel₀ hwE_pos.ne']
  have hL₀_sub : L₀ '' S₁ ⊆ U₂ := by
    rintro _ ⟨v, ⟨hvK₁, hvsph⟩, rfl⟩
    have hv_ne : v ≠ 0 := by
      rintro rfl; simp at hvsph
    have htrv_ne : tr₁.symmL ℝ z₀ v ≠ 0 := fun h0 ↦
      hv_ne (by simpa [h0] using (tr₁.continuousLinearMapAt_symmL (R := ℝ) hbase₁ v).symm)
    change tr₂.symmL ℝ w₀ (tr₂.continuousLinearMapAt ℝ w₀ (mfderiv I I f z₀ (tr₁.symmL ℝ z₀ v))) ∈
      interior (C.cone w₀)
    rw [tr₂.symmL_continuousLinearMapAt hbase₂]
    exact hfz₀ ⟨tr₁.symmL ℝ z₀ v, ⟨hvK₁, htrv_ne⟩, rfl⟩
  have hrad : ∀ y : E, ∃ r > 0, y ∈ L₀ '' S₁ → closedBall y r ⊆ U₂ := fun y ↦ by
    by_cases hy : y ∈ L₀ '' S₁
    · obtain ⟨r, hr, hsub⟩ :=
        Metric.nhds_basis_closedBall.mem_iff.mp (hU₂_open.mem_nhds (hL₀_sub hy))
      exact ⟨r, hr, fun _ ↦ hsub⟩
    · exact ⟨1, zero_lt_one, fun h ↦ absurd h hy⟩
  choose rad hrad_pos hrad_sub using hrad
  obtain ⟨t_fin, ht_mem, ht_cover⟩ := (hS₁_compact.image L₀.continuous).elim_nhds_subcover
    (fun y : E ↦ ball y (rad y / 4)) fun y _ ↦
      ball_mem_nhds y (div_pos (hrad_pos y) (by norm_num))
  have ht_ne : t_fin.Nonempty := by
    obtain ⟨y₀, hy₀⟩ := hS₁_nonempty.image L₀
    obtain ⟨y, hy_mem, _⟩ := mem_iUnion₂.mp (ht_cover hy₀)
    exact ⟨y, hy_mem⟩
  let δ_op : ℝ := (t_fin.inf' ht_ne rad) / 4
  have hδ_op_pos : 0 < δ_op := div_pos ((Finset.lt_inf'_iff ht_ne).mpr fun y _ ↦ hrad_pos y)
    (by norm_num)
  let U_mid : Set E := ⋃ y ∈ t_fin, ball y (rad y / 4)
  let U_balls : Set E := ⋃ y ∈ t_fin, ball y (rad y / 2)
  let C_balls : Set E := ⋃ y ∈ t_fin, closedBall y (rad y / 2)
  let B₀ : Set E := convexHull ℝ U_balls
  let K₀ : Set E := convexHull ℝ C_balls
  have hU_mid_open : IsOpen U_mid := isOpen_biUnion fun y _ ↦ isOpen_ball
  have hL₀_mid : L₀ '' S₁ ⊆ U_mid := ht_cover
  have hB₀_open : IsOpen B₀ := (isOpen_biUnion fun y _ ↦ isOpen_ball).convexHull
  have hB₀_conv : Convex ℝ B₀ := convex_convexHull ℝ U_balls
  have hB₀_K₀ : B₀ ⊆ K₀ := convexHull_mono (iUnion₂_mono fun y _ ↦ ball_subset_closedBall)
  have hK₀_compact : IsCompact K₀ :=
    (t_fin.finite_toSet.isCompact_biUnion fun y _ ↦ isCompact_closedBall y (rad y / 2)).convexHull
  have hK₀_U₂ : K₀ ⊆ U₂ := convexHull_min
    (iUnion₂_subset fun y hy ↦ (closedBall_subset_closedBall (half_le_self (hrad_pos y).le)).trans
      (hrad_sub y (ht_mem y hy))) hU₂_conv
  have hK₀_nonempty : K₀.Nonempty := (hS₁_nonempty.image L₀).mono <|
    ht_cover.trans <| (iUnion₂_mono fun y _ ↦ ball_subset_ball (by linarith [hrad_pos y])).trans <|
      (subset_convexHull ℝ U_balls).trans hB₀_K₀
  have hmid_thick : ∀ u ∈ U_mid, ∀ w : E, ‖w - u‖ < δ_op → w ∈ B₀ := by
    rintro u hu w hwu
    obtain ⟨y, hy_t, hu_ball⟩ := mem_iUnion₂.mp hu
    refine subset_convexHull ℝ U_balls (mem_iUnion₂.mpr ⟨y, hy_t, ?_⟩)
    rw [mem_ball, dist_eq_norm] at hu_ball ⊢
    have h4 : 4 * δ_op ≤ rad y := by dsimp [δ_op]; linarith [Finset.inf'_le rad hy_t]
    calc ‖w - y‖ = ‖(w - u) + (u - y)‖ := by abel_nf
      _ ≤ ‖w - u‖ + ‖u - y‖ := norm_add_le _ _
      _ < δ_op + rad y / 4 := add_lt_add hwu hu_ball
      _ ≤ rad y / 2 := by linarith
  let W₀ : Set E := {w : E | ∃ c : ℝ, 0 < c ∧ c⁻¹ • w ∈ B₀}
  have hW₀_open : IsOpen W₀ := by
    rw [show W₀ = ⋃ (c : ℝ) (_ : 0 < c), (fun w : E ↦ c⁻¹ • w) ⁻¹' B₀ by ext; simp [W₀]]
    exact isOpen_iUnion fun c ↦ isOpen_iUnion fun _ ↦
      hB₀_open.preimage (continuous_const.smul continuous_id)
  have hW₀_pos : ∀ c : ℝ, 0 < c → ∀ w ∈ W₀, c • w ∈ W₀ := by
    rintro c hc w ⟨d, hd, hdw⟩
    refine ⟨c * d, mul_pos hc hd, ?_⟩
    rwa [mul_inv, mul_comm c⁻¹, mul_smul, inv_smul_smul₀ hc.ne']
  have hW₀_conv : Convex ℝ W₀ := by
    rintro w₁ ⟨c₁, hc₁, hw₁⟩ w₂ ⟨c₂, hc₂, hw₂⟩ a b ha hb hab
    rcases eq_or_lt_of_le ha with rfl | ha'
    · rw [zero_add] at hab; subst hab; simpa using ⟨c₂, hc₂, hw₂⟩
    rcases eq_or_lt_of_le hb with rfl | hb'
    · rw [add_zero] at hab; subst hab; simpa using ⟨c₁, hc₁, hw₁⟩
    let c : ℝ := a * c₁ + b * c₂
    have hc : 0 < c := by positivity
    refine ⟨c, hc, ?_⟩
    have hrew : c⁻¹ • (a • w₁ + b • w₂) =
        (c⁻¹ * (a * c₁)) • (c₁⁻¹ • w₁) + (c⁻¹ * (b * c₂)) • (c₂⁻¹ • w₂) := by
      rw [smul_add, smul_smul, smul_smul, smul_smul, smul_smul]
      congr 2 <;> field_simp [hc₁.ne', hc₂.ne']
    rw [hrew]
    exact hB₀_conv hw₁ hw₂ (by positivity) (by positivity) (by
      rw [← mul_add, show a * c₁ + b * c₂ = c from rfl, inv_mul_cancel₀ hc.ne'])
  have hB₀_W₀ : B₀ ⊆ W₀ := fun b hb ↦ ⟨1, zero_lt_one, by simpa using hb⟩
  -- Lower semicontinuity + compactness of `K₀` yields uniform `ρ₂ > 0` around `e₂ w₀`.
  have hlsc_each : ∀ b : E, ∃ ρ > 0, ∃ r > 0, b ∈ K₀ → ball (e₂ w₀) ρ ⊆ e₂.target ∧
      ∀ q ∈ ball (e₂ w₀) ρ, ∀ u ∈ ball b r,
        tr₂.symmL ℝ (e₂.symm q) u ∈ interior (C.cone (e₂.symm q)) := fun b ↦ by
    by_cases hb : b ∈ K₀
    · obtain ⟨U, V, hUopen, hVopen, hw₀U, hbV, -, hsub⟩ :=
        hC.isLowerSemicontinuous.exists_isOpen_prod_subset (hK₀_U₂ hb)
      obtain ⟨ρ, hρ, hB_tgt, hBU⟩ := exists_ball_extChartAt_symm_mem (I := I) (hUopen.mem_nhds hw₀U)
      obtain ⟨r, hr, hBr⟩ := Metric.mem_nhds_iff.mp (hVopen.mem_nhds hbV)
      exact ⟨ρ, hρ, r, hr, fun _ ↦ ⟨hB_tgt, fun q hq u hu ↦ hsub (e₂.symm q) (hBU q hq) u (hBr hu)⟩⟩
    · exact ⟨1, zero_lt_one, 1, zero_lt_one, fun h ↦ absurd h hb⟩
  choose ρ_K hρ_K r_K hr_K hBK using hlsc_each
  obtain ⟨t_K, htK_mem, htK_cover⟩ := hK₀_compact.elim_nhds_subcover
    (fun b : E ↦ ball b (r_K b)) fun b _ ↦ ball_mem_nhds b (hr_K b)
  have htK_ne : t_K.Nonempty := by
    obtain ⟨b₀, hb₀⟩ := hK₀_nonempty
    obtain ⟨b, hb_mem, _⟩ := mem_iUnion₂.mp (htK_cover hb₀)
    exact ⟨b, hb_mem⟩
  let ρ₂ : ℝ := t_K.inf' htK_ne ρ_K
  have hρ₂_pos : 0 < ρ₂ := (Finset.lt_inf'_iff htK_ne).mpr fun b _ ↦ hρ_K b
  obtain ⟨b_any, hb_any⟩ := htK_ne
  have hρ₂_tgt : ball (e₂ w₀) ρ₂ ⊆ e₂.target :=
    (ball_subset_ball (Finset.inf'_le ρ_K hb_any)).trans (hBK b_any (htK_mem b_any hb_any)).1
  have hρ₂_W₀ : ∀ q ∈ ball (e₂ w₀) ρ₂, ∀ w ∈ W₀,
      tr₂.symmL ℝ (e₂.symm q) w ∈ interior (C.cone (e₂.symm q)) := by
    rintro q hq _ ⟨c, hc, hcw⟩
    obtain ⟨b, hb_t, hb_ball⟩ := mem_iUnion₂.mp (htK_cover (hB₀_K₀ hcw))
    have hq_b : q ∈ ball (e₂ w₀) (ρ_K b) := ball_subset_ball (Finset.inf'_le ρ_K hb_t) hq
    have hmem_b := (hBK b (htK_mem b hb_t)).2 q hq_b _ hb_ball
    simpa [map_smul, smul_inv_smul₀ hc.ne'] using
      (hsolid (e₂.symm q)).smul_mem_interior hc hmem_b
  -- Upper semicontinuity + continuity of `L_map` at `z₀` yields an open neighborhood `U₀ ∋ z₀`.
  have hL_contAt : ContinuousAt L_map z₀ :=
    ((hcont.contMDiffAt (x := z₀)).mfderiv_const (m := 0) le_rfl).continuousAt
  let e₁ := extChartAt I z₀
  have hf_nhds : (chartAt H z₀).source ∩ f ⁻¹' (e₂.source ∩ e₂ ⁻¹' ball (e₂ w₀) ρ₂) ∈ 𝓝 z₀ := by
    refine Filter.inter_mem ((chartAt H z₀).open_source.mem_nhds (mem_chart_source H z₀)) ?_
    have he₂_open : IsOpen (e₂.source ∩ e₂ ⁻¹' ball (e₂ w₀) ρ₂) :=
      (continuousOn_extChartAt w₀).isOpen_inter_preimage (isOpen_extChartAt_source w₀) isOpen_ball
    exact hcont.continuous.continuousAt.preimage_mem_nhds
      (he₂_open.mem_nhds ⟨mem_extChartAt_source w₀, mem_ball_self hρ₂_pos⟩)
  have he₁_nhds : e₁.symm ⁻¹' ((chartAt H z₀).source ∩
      f ⁻¹' (e₂.source ∩ e₂ ⁻¹' ball (e₂ w₀) ρ₂)) ∈ 𝓝 (e₁ z₀) :=
    ((continuousOn_extChartAt_symm z₀).continuousAt
      ((isOpen_extChartAt_target z₀).mem_nhds (mem_extChartAt_target z₀))).preimage_mem_nhds
      (by simpa [e₁] using hf_nhds)
  obtain ⟨ρ₀, hρ₀_pos, hρ₀_sub⟩ := Metric.mem_nhds_iff.mp
    (Filter.inter_mem ((isOpen_extChartAt_target z₀).mem_nhds (mem_extChartAt_target z₀)) he₁_nhds)
  have hex_rad : ∃ ρ₁ > 0, ρ₁ ≤ ρ₀ ∧ ∀ p ∈ ball (e₁ z₀) ρ₁, ∀ v ∈ sphere (0 : E) 1,
      tr₁.symmL ℝ (e₁.symm p) v ∈ C.cone (e₁.symm p) →
        L_map (e₁.symm p) v ∈ U_mid := by
    by_contra hno
    push Not at hno
    have hseq : ∀ n : ℕ, ∃ p ∈ ball (e₁ z₀) (min ρ₀ (1 / (n + 1 : ℝ))),
        ∃ v ∈ sphere (0 : E) 1,
          tr₁.symmL ℝ (e₁.symm p) v ∈ C.cone (e₁.symm p) ∧
            L_map (e₁.symm p) v ∉ U_mid := fun n ↦
      hno (min ρ₀ (1 / (n + 1 : ℝ))) (lt_min hρ₀_pos (by positivity)) (min_le_left _ _)
    choose p_seq hp_seq v_seq hv_sph hv_cone hv_not using hseq
    obtain ⟨v₀, hv₀_sph, φ, hφ_mono, hv_tend⟩ :=
      (isCompact_sphere (0 : E) 1).isSeqCompact hv_sph
    have hp_tend : Tendsto (p_seq ∘ φ) atTop (𝓝 (e₁ z₀)) := by
      rw [Metric.tendsto_atTop]
      intro ε hε
      obtain ⟨N, hN⟩ := exists_nat_gt (1 / ε)
      refine ⟨N, fun n hn ↦ ?_⟩
      have hfn : N ≤ φ n := hn.trans (hφ_mono.id_le n)
      refine (mem_ball.mp (hp_seq (φ n))).trans_le ((min_le_right _ _).trans ?_)
      rw [div_le_iff₀ (by positivity : (0 : ℝ) < (φ n : ℝ) + 1)]
      have hNε : 1 < (N : ℝ) * ε := (div_lt_iff₀ hε).mp hN
      have hfn' : (N : ℝ) ≤ (φ n : ℝ) + 1 := by exact_mod_cast le_trans hfn (Nat.le_succ _)
      nlinarith
    have hz_tend : Tendsto (fun k ↦ e₁.symm (p_seq (φ k))) atTop (𝓝 z₀) := by
      have hcont_symm : ContinuousAt e₁.symm (e₁ z₀) :=
        (continuousOn_extChartAt_symm z₀).continuousAt
          ((isOpen_extChartAt_target z₀).mem_nhds (mem_extChartAt_target z₀))
      have hcomp := hcont_symm.tendsto.comp hp_tend
      rwa [e₁.left_inv (mem_extChartAt_source z₀)] at hcomp
    have hv₀_cone : tr₁.symmL ℝ z₀ v₀ ∈ C.cone z₀ :=
      hC.isUpperSemicontinuous.tendsto_mem hz_tend hv_tend
        (Eventually.of_forall fun k ↦ hv_cone (φ k))
    have hv₀_S₁ : v₀ ∈ S₁ := ⟨hv₀_cone, hv₀_sph⟩
    have hL_tend : Tendsto (fun k ↦ L_map (e₁.symm (p_seq (φ k))) (v_seq (φ k)))
        atTop (𝓝 (L₀ v₀)) :=
      (_root_.isBoundedBilinearMap_apply.continuous.tendsto (L₀, v₀)).comp
        ((hL_contAt.tendsto.comp hz_tend).prodMk_nhds hv_tend)
    obtain ⟨k, hk⟩ := (hL_tend.eventually (hU_mid_open.mem_nhds (hL₀_mid ⟨v₀, hv₀_S₁, rfl⟩))).exists
    exact hv_not (φ k) hk
  obtain ⟨ρ₁, hρ₁_pos, hρ₁_le, hρ₁_sph⟩ := hex_rad
  let U₀ : Set M := e₁.source ∩ e₁ ⁻¹' ball (e₁ z₀) ρ₁
  have hU₀_open : IsOpen U₀ :=
    (continuousOn_extChartAt z₀).isOpen_inter_preimage (isOpen_extChartAt_source z₀) isOpen_ball
  have hz₀_U₀ : z₀ ∈ U₀ := ⟨mem_extChartAt_source z₀, mem_ball_self hρ₁_pos⟩
  refine ⟨U₀, ρ₂, δ_op, W₀, hU₀_open, hz₀_U₀, hρ₂_pos, hδ_op_pos, hW₀_open, hW₀_conv, hW₀_pos,
    fun z hz ↦ (extChartAt_source I z₀) ▸ hz.1, hρ₂_tgt,
    fun z hz ↦ ?_, fun z hz L hL_dist v hv hv0 ↦ ?_, hρ₂_W₀⟩
  · have hp_ρ₀ := ball_subset_ball hρ₁_le hz.2
    have hmem := (hρ₀_sub hp_ρ₀).2.2
    rw [mem_preimage, e₁.left_inv hz.1] at hmem
    exact ⟨hmem.1, hmem.2⟩
  · have hn_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv0
    have hv_unit_sph : ‖v‖⁻¹ • v ∈ sphere (0 : E) 1 := by
      rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hn_pos),
        inv_mul_cancel₀ hn_pos.ne']
    have hv_unit_cone : tr₁.symmL ℝ (e₁.symm (e₁ z)) (‖v‖⁻¹ • v) ∈ C.cone (e₁.symm (e₁ z)) := by
      rw [e₁.left_inv hz.1, map_smul]
      exact (hsolid z).1.smul_mem (inv_nonneg.mpr hn_pos.le) hv
    have hmid := hρ₁_sph (e₁ z) hz.2 _ hv_unit_sph hv_unit_cone
    rw [e₁.left_inv hz.1] at hmid
    have hdiff_norm : ‖L (‖v‖⁻¹ • v) - L_map z (‖v‖⁻¹ • v)‖ < δ_op := by
      have hle : ‖(L - L_map z) (‖v‖⁻¹ • v)‖ ≤ ‖L - L_map z‖ * ‖‖v‖⁻¹ • v‖ :=
        ContinuousLinearMap.le_opNorm (L - L_map z) (‖v‖⁻¹ • v)
      rw [mem_sphere_zero_iff_norm.mp hv_unit_sph, mul_one] at hle
      exact hle.trans_lt hL_dist
    have hmem_B₀ : L (‖v‖⁻¹ • v) ∈ B₀ := hmid_thick _ hmid _ hdiff_norm
    simpa [map_smul, smul_inv_smul₀ hn_pos.ne'] using hW₀_pos ‖v‖ hn_pos _ (hB₀_W₀ hmem_B₀)

/-- **Strong monotonicity dichotomy for strictly cone-preserving maps**: on a boundaryless
finite-dimensional `C^1` manifold equipped with a continuous pointed solid cone field `C`, if
`f : M → M` is `C^1` and strictly cone preserving, then `ConalLe C x y` implies either
`f x = f y` or `ConalSLe C (f x) (f y)`. -/
theorem IsStrictlyConePreservingMap.eq_or_conalSLe_map [FiniteDimensional ℝ E] [IsManifold I 1 M]
    [I.Boundaryless] {C : ConeField I M} (hsolid : C.IsPointedSolid) (hC : C.IsContinuous)
    {f : M → M} (hf : IsStrictlyConePreservingMap C f) (hcont : ContMDiff I I 1 f)
    {x y : M} (hxy : ConalLe C x y) :
    f x = f y ∨ ConalSLe C (f x) (f y) := by
  rw [conalLe_def] at hxy
  obtain ⟨γ, hγ, rfl, rfl⟩ := hxy
  rcases subsingleton_or_nontrivial E with hsub | hnt
  · exact Or.inl (congrArg f (subsingleton_eq_of_continuousOn I zero_le_one hγ.continuousOn))
  refine hγ.induction_on (P := fun u v ↦ f (γ u) = f (γ v) ∨ ConalSLe C (f (γ u)) (f (γ v)))
    (fun a b hab hpiece hvel ↦ ?_) (fun u m v _ _ hum hmv ↦ ?_)
  · -- Single `C^1` piece `[a, b]` subdivided via Lebesgue number.
    have hlocal := fun z₀ : M ↦
      exists_local_open_cone_at hsolid hC hcont (hf.image_cone_sdiff_subset z₀)
    choose U_z ρ₂ δ_op W₀ hUz_open hz_mem_Uz hρ₂ hδ_op hW₀_open hW₀_conv hW₀_pos
      hUz_src hρ₂_tgt hmaps hdf_W₀ hW₀_int using hlocal
    have hrad_s : ∀ s : Icc a b, ∃ r > 0,
        MapsTo γ (Icc a b ∩ ball s.val r) (U_z (γ s.val)) := fun s ↦ by
      have hnhds := (hpiece.continuousOn s.val s.property) ((hUz_open (γ s.val)).mem_nhds
          (hz_mem_Uz (γ s.val)))
      obtain ⟨r, hr, hsub⟩ := Metric.mem_nhdsWithin_iff.mp hnhds
      exact ⟨r, hr, fun t ⟨ht_Icc, ht_ball⟩ ↦ hsub ⟨ht_ball, ht_Icc⟩⟩
    choose r_s hr_s hmaps_s using hrad_s
    obtain ⟨δ, hδ_pos, hleb⟩ := lebesgue_number_lemma_of_metric isCompact_Icc
      (c := fun s : Icc a b ↦ ball s.val (r_s s)) (fun _ ↦ isOpen_ball)
      fun t ht ↦ mem_iUnion.mpr ⟨⟨t, ht⟩, mem_ball_self (hr_s ⟨t, ht⟩)⟩
    obtain ⟨N₀, hN₀⟩ := exists_nat_gt ((b - a) / δ)
    let N : ℕ := N₀ + 1
    have hN_pos : (0 : ℝ) < N := by positivity
    have hstep_pos : 0 < (b - a) / N := div_pos (sub_pos.mpr hab) hN_pos
    have hstep_lt : (b - a) / N < δ := by
      rw [div_lt_iff₀ hN_pos, mul_comm]
      exact (div_lt_iff₀ hδ_pos).mp (hN₀.trans (by dsimp [N]; push_cast; linarith))
    let t_pt : ℕ → ℝ := fun k ↦ a + k * ((b - a) / N)
    suffices hrec : ∀ k ≤ N,
        f (γ a) = f (γ (t_pt k)) ∨ ConalSLe C (f (γ a)) (f (γ (t_pt k))) by
      have hlast : t_pt N = b := by dsimp [t_pt]; field_simp [hN_pos.ne']; ring
      simpa only [hlast] using hrec N le_rfl
    intro k hk
    induction k with
    | zero =>
      left; simp [t_pt]
    | succ k ih =>
      let u := t_pt k
      let v := t_pt (k + 1)
      have huv : u < v := by dsimp [u, v, t_pt]; push_cast; linarith
      have hau : a ≤ u := le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg k) hstep_pos.le)
      have hsub_Icc : Icc u v ⊆ Icc a b := Icc_subset_Icc hau (by
        dsimp [v, t_pt]
        have hk1 : ((k + 1 : ℕ) : ℝ) ≤ N := by exact_mod_cast hk
        calc a + ((k + 1 : ℕ) : ℝ) * ((b - a) / N)
            ≤ a + (N : ℝ) * ((b - a) / N) :=
              add_le_add_right (mul_le_mul_of_nonneg_right hk1 hstep_pos.le) a
          _ = b := by field_simp [hN_pos.ne']; ring)
      have hdiam : ∀ x₁ ∈ Icc u v, ∀ x₂ ∈ Icc u v, dist x₁ x₂ < δ := fun x₁ hx₁ x₂ hx₂ ↦ by
        rw [Real.dist_eq, abs_lt]
        have hvu_eq : v - u = (b - a) / N := by dsimp [u, v, t_pt]; push_cast; ring
        exact ⟨by linarith [hx₁.1, hx₂.2, hvu_eq, hstep_lt],
          by linarith [hx₁.2, hx₂.1, hvu_eq, hstep_lt]⟩
      obtain ⟨s_idx, hs_sub⟩ := hleb u (hsub_Icc (left_mem_Icc.mpr huv.le))
      let z₀ := γ s_idx.val
      have hγ_Uz : ∀ s ∈ Icc u v, γ s ∈ U_z z₀ := fun s hs ↦
        hmaps_s s_idx ⟨hsub_Icc hs, hs_sub (hdiam s hs u (left_mem_Icc.mpr huv.le))⟩
      let tr₁ := trivializationAt E (TangentSpace I) z₀
      let e₂ := extChartAt I (f z₀)
      let tr₂ := trivializationAt E (TangentSpace I) (f z₀)
      let g : ℝ → E := e₂ ∘ (f ∘ γ)
      have hg_step : f (γ u) = f (γ v) ∨ ConalSLe C (f (γ u)) (f (γ v)) := by
        by_cases hfeq : f (γ u) = f (γ v)
        · exact Or.inl hfeq
        right
        have hγ_sub : ContMDiffOn 𝓘(ℝ, ℝ) I 1 γ (Icc u v) := hpiece.mono hsub_Icc
        have hfγ_cont : ContMDiffOn 𝓘(ℝ, ℝ) I 1 (f ∘ γ) (Icc u v) :=
          hcont.comp_contMDiffOn hγ_sub
        have hg_contDiff : ContDiffOn ℝ 1 g (Icc u v) := by
          rw [← contMDiffOn_iff_contDiffOn]
          refine (contMDiffOn_extChartAt (x := f z₀)).comp hfγ_cont fun s hs ↦ ?_
          have h := (hmaps z₀ (γ s) (hγ_Uz s hs)).1
          rwa [extChartAt_source] at h
        have hfu_src : f (γ u) ∈ e₂.source :=
          (hmaps z₀ (γ u) (hγ_Uz u (left_mem_Icc.mpr huv.le))).1
        have hfv_src : f (γ v) ∈ e₂.source :=
          (hmaps z₀ (γ v) (hγ_Uz v (right_mem_Icc.mpr huv.le))).1
        have hge_ne : g u ≠ g v := fun hgeq ↦ hfeq (e₂.injOn hfu_src hfv_src hgeq)
        have hg_vel : ∀ s ∈ Icc u v,
            derivWithin g (Icc u v) s ∈ ({0} : Set E) ∪ W₀ z₀ := fun s hs ↦ by
          let w_vel : TangentSpace I (γ s) := curveVelocityWithin I γ (Icc a b) s
          have hw_eq : w_vel = curveVelocityWithin I γ (Icc u v) s :=
            (curveVelocityWithin_subset hsub_Icc (uniqueDiffOn_Icc huv s hs)
              (hpiece.mdifferentiableOn one_ne_zero s (hsub_Icc hs))).symm
          have hγ_mf : HasMFDerivWithinAt 𝓘(ℝ, ℝ) I γ (Icc u v) s
              ((1 : ℝ →L[ℝ] ℝ).smulRight w_vel) := by
            rw [hw_eq]
            exact hasMFDerivWithinAt_curveVelocityWithin
              (hγ_sub.mdifferentiableOn one_ne_zero s hs)
          have hfγ_mf : HasMFDerivWithinAt 𝓘(ℝ, ℝ) I (f ∘ γ) (Icc u v) s
              ((1 : ℝ →L[ℝ] ℝ).smulRight (mfderiv I I f (γ s) w_vel)) :=
            ((hcont.mdifferentiable one_ne_zero (γ s)).hasMFDerivAt.comp_hasMFDerivWithinAt s
              hγ_mf).congr_mfderiv (ContinuousLinearMap.ext fun r ↦
                map_smul (mfderiv I I f (γ s)) (show ℝ from r) w_vel)
          have hfs_src : f (γ s) ∈ e₂.source := (hmaps z₀ (γ s) (hγ_Uz s hs)).1
          have hg_d := hfγ_mf.hasDerivWithinAt_extChartAt_comp hfs_src
          rw [hg_d.derivWithin (uniqueDiffOn_Icc huv s hs)]
          have hzs_chart : γ s ∈ (chartAt H z₀).source := hUz_src z₀ (hγ_Uz s hs)
          have hfs_chart : f (γ s) ∈ (chartAt H (f z₀)).source := by
            rwa [← extChartAt_source I]
          let vE : E := tr₁.continuousLinearMapAt ℝ (γ s) w_vel
          have hvE_symm : tr₁.symmL ℝ (γ s) vE = w_vel :=
            tr₁.symmL_continuousLinearMapAt (by simpa [tr₁] using hzs_chart) w_vel
          have hcoord_eq : tangentCoordChange I ((f ∘ γ) s) (f z₀) ((f ∘ γ) s)
              (mfderiv I I f (γ s) w_vel) =
              inTangentCoordinates I I id f (mfderiv I I f) z₀ (γ s) vE := by
            change (tangentBundleCore I M).coordChange (achart H (f (γ s))) (achart H (f z₀))
              (f (γ s)) (mfderiv I I f (γ s) w_vel) =
              tr₂.continuousLinearMapAt ℝ (f (γ s)) (mfderiv I I f (γ s) (tr₁.symmL ℝ (γ s) vE))
            rw [hvE_symm, TangentBundle.continuousLinearMapAt_trivializationAt_eq_core hfs_chart]
            rfl
          rw [hcoord_eq]
          rcases eq_or_ne vE 0 with hvE0 | hvE0
          · left; simp [hvE0]
          · right
            refine hdf_W₀ z₀ (γ s) (hγ_Uz s hs) _ (by simp [hδ_op z₀]) vE ?_ hvE0
            rw [hvE_symm]
            exact hvel s (hsub_Icc hs)
        have hdiff_W₀ : g v - g u ∈ W₀ z₀ :=
          sub_mem_open_cone_of_contDiffOn (hW₀_open z₀) (hW₀_conv z₀) (hW₀_pos z₀) huv
            hg_contDiff hge_ne hg_vel
        have hgu_ball : g u ∈ ball (e₂ (f z₀)) (ρ₂ z₀) :=
          (hmaps z₀ (γ u) (hγ_Uz u (left_mem_Icc.mpr huv.le))).2
        have hgv_ball : g v ∈ ball (e₂ (f z₀)) (ρ₂ z₀) :=
          (hmaps z₀ (γ v) (hγ_Uz v (right_mem_Icc.mpr huv.le))).2
        have hsle := conalSLe_extChartAt_symm_of_segment hsolid (hρ₂_tgt z₀) (hW₀_int z₀)
          ((convex_ball (e₂ (f z₀)) (ρ₂ z₀)).segment_subset hgu_ball hgv_ball) zero_lt_one
          (by simpa using hdiff_W₀)
        dsimp only [g, e₂, Function.comp_apply] at hsle
        rwa [(extChartAt I (f z₀)).left_inv hfu_src, (extChartAt I (f z₀)).left_inv hfv_src] at hsle
      rcases ih (Nat.le_of_succ_le hk) with h_eq₁ | h_sle₁
      · rcases hg_step with h_eq₂ | h_sle₂
        · exact Or.inl (h_eq₁.trans h_eq₂)
        · exact Or.inr (h_eq₁.symm ▸ h_sle₂)
      · rcases hg_step with h_eq₂ | h_sle₂
        · exact Or.inr (h_eq₂ ▸ h_sle₁)
        · exact Or.inr (h_sle₁.trans hsolid h_sle₂)
  · rcases hum with h₁ | h₁
    · rcases hmv with h₂ | h₂
      · exact Or.inl (h₁.trans h₂)
      · exact Or.inr (h₁.symm ▸ h₂)
    · rcases hmv with h₂ | h₂
      · exact Or.inr (h₂ ▸ h₁)
      · exact Or.inr (h₁.trans hsolid h₂)

/-- **Strong monotonicity of strictly cone-preserving maps**: if `C` is a continuous pointed solid
cone field on a boundaryless finite-dimensional `C^1` manifold `M`, `f : M → M` is `C^1` and
strictly cone preserving, `ConalLe C x y`, and `f x ≠ f y`, then `ConalSLe C (f x) (f y)`. -/
theorem IsStrictlyConePreservingMap.conalSLe_map [FiniteDimensional ℝ E] [IsManifold I 1 M]
    [I.Boundaryless] {C : ConeField I M} (hsolid : C.IsPointedSolid) (hC : C.IsContinuous)
    {f : M → M} (hf : IsStrictlyConePreservingMap C f) (hcont : ContMDiff I I 1 f)
    {x y : M} (hxy : ConalLe C x y) (hne : f x ≠ f y) :
    ConalSLe C (f x) (f y) :=
  (hf.eq_or_conalSLe_map hsolid hC hcont hxy).resolve_left hne

/-- An injective `C^1` strictly cone-preserving map sends `ConalLt` to `ConalSLe`. -/
theorem IsStrictlyConePreservingMap.conalSLe_map_of_injective [FiniteDimensional ℝ E]
    [IsManifold I 1 M] [I.Boundaryless] {C : ConeField I M} (hsolid : C.IsPointedSolid)
    (hC : C.IsContinuous) {f : M → M} (hf : IsStrictlyConePreservingMap C f)
    (hcont : ContMDiff I I 1 f) (hinj : Injective f) {x y : M} (hxy : ConalLt C x y) :
    ConalSLe C (f x) (f y) :=
  hf.conalSLe_map hsolid hC hcont hxy.conalLe (hinj.ne hxy.ne)

/-- Under a strongly differentially positive family `φ` with injective `C^1` time-`t` map (`t > 0`),
`ConalLt C x y` implies `ConalSLe C (φ t x) (φ t y)`. -/
theorem IsStronglyDiffPositive.conalSLe_map_of_injective [FiniteDimensional ℝ E] [IsManifold I 1 M]
    [I.Boundaryless] {C : ConeField I M} (hsolid : C.IsPointedSolid) (hC : C.IsContinuous)
    {φ : ℝ → M → M} (hφ : IsStronglyDiffPositive C φ) {t : ℝ} (ht : 0 < t)
    (hcont : ContMDiff I I 1 (φ t)) (hinj : Injective (φ t)) {x y : M} (hxy : ConalLt C x y) :
    ConalSLe C (φ t x) (φ t y) :=
  (hφ.isStrictlyConePreservingMap ht).conalSLe_map_of_injective hsolid hC hcont hinj hxy

/-- **Strong monotonicity of strongly differentially positive flows**: if `φ : ℝ → M → M` is a
strongly differentially positive `C^1` flow (`∀ t x, φ (-t) (φ t x) = x`), then `ConalLt C x y`
implies `ConalSLe C (φ t x) (φ t y)` for all `t > 0`. -/
theorem IsStronglyDiffPositive.conalSLe_map [FiniteDimensional ℝ E] [IsManifold I 1 M]
    [I.Boundaryless] {C : ConeField I M} (hsolid : C.IsPointedSolid) (hC : C.IsContinuous)
    {φ : ℝ → M → M} (hφ : IsStronglyDiffPositive C φ)
    (hcont : ∀ t : ℝ, 0 < t → ContMDiff I I 1 (φ t))
    (hinv : ∀ (t : ℝ) (z : M), φ (-t) (φ t z) = z)
    {x y : M} (hxy : ConalLt C x y) {t : ℝ} (ht : 0 < t) :
    ConalSLe C (φ t x) (φ t y) :=
  hφ.conalSLe_map_of_injective hsolid hC ht (hcont t ht) (LeftInverse.injective (hinv t)) hxy

/-- `Flow` specialization of `IsStronglyDiffPositive.conalSLe_map`. -/
theorem IsStronglyDiffPositive.conalSLe_flow [FiniteDimensional ℝ E] [IsManifold I 1 M]
    [I.Boundaryless] {C : ConeField I M} (hsolid : C.IsPointedSolid) (hC : C.IsContinuous)
    {φ : Flow ℝ M} (hφ : IsStronglyDiffPositive C φ)
    (hcont : ∀ t : ℝ, 0 < t → ContMDiff I I 1 (φ t))
    {x y : M} (hxy : ConalLt C x y) {t : ℝ} (ht : 0 < t) :
    ConalSLe C (φ t x) (φ t y) :=
  hφ.conalSLe_map hsolid hC hcont φ.map_neg_apply_map hxy ht

/-- **Openness of the strict flow relation**: if `φ` is a strongly differentially positive `C^1`
flow, `C` is a continuous pointed solid cone field, `ConalLt C x y`, and `t > 0`, then there exist
open neighborhoods `U` of `x` and `V` of `y` such that `ConalSLe C (φ t x') (φ t y')` for all
`x' ∈ U` and `y' ∈ V`. -/
theorem IsStronglyDiffPositive.exists_nhds_conalSLe [FiniteDimensional ℝ E] [IsManifold I 1 M]
    [I.Boundaryless] {C : ConeField I M} (hsolid : C.IsPointedSolid) (hC : C.IsContinuous)
    {φ : ℝ → M → M} (hφ : IsStronglyDiffPositive C φ)
    (hcont : ∀ s : ℝ, 0 < s → ContMDiff I I 1 (φ s))
    (hinv : ∀ (s : ℝ) (z : M), φ (-s) (φ s z) = z)
    {x y : M} (hxy : ConalLt C x y) {t : ℝ} (ht : 0 < t) :
    ∃ U V : Set M, IsOpen U ∧ IsOpen V ∧ x ∈ U ∧ y ∈ V ∧
      ∀ x' ∈ U, ∀ y' ∈ V, ConalSLe C (φ t x') (φ t y') := by
  have hsle := hφ.conalSLe_map hsolid hC hcont hinv hxy ht
  obtain ⟨U', V', hU', hV', hxU', hyV', hsub⟩ := exists_nhds_conalSLe_of_conalSLe hsolid hC hsle
  have hφt_cont : Continuous (φ t) := (hcont t ht).continuous
  exact ⟨φ t ⁻¹' U', φ t ⁻¹' V', hU'.preimage hφt_cont, hV'.preimage hφt_cont, hxU', hyV',
    fun x' hx' y' hy' ↦ hsub (φ t x') hx' (φ t y') hy'⟩

/-- **Uniform openness of the strict flow relation for `t ≥ t₀`**: if `φ` additionally satisfies
the semiflow law `φ (s + t) z = φ s (φ t z)` for `s, t ≥ 0`, then the open neighborhoods `U` and `V`
satisfy `ConalSLe C (φ t x') (φ t y')` for all `t ≥ t₀`, `x' ∈ U`, and `y' ∈ V`. -/
theorem IsStronglyDiffPositive.exists_nhds_forall_ge_conalSLe [FiniteDimensional ℝ E]
    [IsManifold I 1 M] [I.Boundaryless] {C : ConeField I M} (hsolid : C.IsPointedSolid)
    (hC : C.IsContinuous) {φ : ℝ → M → M} (hφ : IsStronglyDiffPositive C φ)
    (hcont : ∀ s : ℝ, 0 < s → ContMDiff I I 1 (φ s))
    (hinv : ∀ (s : ℝ) (z : M), φ (-s) (φ s z) = z)
    (hadd : ∀ s t : ℝ, 0 ≤ s → 0 ≤ t → ∀ z : M, φ (s + t) z = φ s (φ t z))
    {x y : M} (hxy : ConalLt C x y) {t₀ : ℝ} (ht₀ : 0 < t₀) :
    ∃ U V : Set M, IsOpen U ∧ IsOpen V ∧ x ∈ U ∧ y ∈ V ∧
      ∀ t : ℝ, t₀ ≤ t → ∀ x' ∈ U, ∀ y' ∈ V, ConalSLe C (φ t x') (φ t y') := by
  have : Nontrivial E := by
    rcases subsingleton_or_nontrivial E with hsub | hnt
    · have hle := hxy.conalLe
      rw [conalLe_def] at hle
      obtain ⟨γ, hγ, h0, h1⟩ := hle
      exact False.elim (hxy.ne (h0 ▸ h1 ▸
        subsingleton_eq_of_continuousOn I zero_le_one hγ.continuousOn))
    · exact hnt
  obtain ⟨U, V, hU, hV, hxU, hyV, hbase⟩ :=
    hφ.exists_nhds_conalSLe hsolid hC hcont hinv hxy ht₀
  refine ⟨U, V, hU, hV, hxU, hyV, fun t ht x' hx' y' hy' ↦ ?_⟩
  rcases eq_or_lt_of_le ht with rfl | ht'
  · exact hbase x' hx' y' hy'
  · have hs : 0 < t - t₀ := sub_pos.mpr ht'
    have hsle₀ := hbase x' hx' y' hy'
    have hsle_t := (hφ.isStrictlyConePreservingMap hs).conalSLe_of_conalSLe hsolid
      (hcont _ hs) hsle₀
    rwa [← hadd (t - t₀) t₀ hs.le ht₀.le x', ← hadd (t - t₀) t₀ hs.le ht₀.le y',
      sub_add_cancel] at hsle_t

/-! ### Part 3: Monotone approximation via nowhere-vanishing sections and local interior rays -/

/-- Along an integral curve `γ` of a `C^1` cone section `X` on `J`, `s < t` with `[s, t] ⊆ J`
implies `ConalLe C (γ s) (γ t)`. -/
theorem ConalLe.of_isMIntegralCurveOn [IsManifold I 2 M] [I.Boundaryless] {C : ConeField I M}
    (hsolid : C.IsPointedSolid) {X : ∀ x : M, TangentSpace I x}
    (hX_reg : ContMDiff I I.tangent 1 (fun x ↦ (⟨x, X x⟩ : TangentBundle I M)))
    (hX_cone : ∀ x : M, X x ∈ C.cone x) {γ : ℝ → M} {J : Set ℝ}
    (hγ : IsMIntegralCurveOn γ X J) {s t : ℝ} (hsub : Icc s t ⊆ J) (hst : s < t) :
    ConalLe C (γ s) (γ t) := by
  have hγ_c2 : ContMDiffOn 𝓘(ℝ, ℝ) I 2 γ (Icc s t) :=
    contMDiffOn_two_of_isMIntegralCurveOn (hγ.mono hsub)
      fun _ _ ↦ hX_reg.contMDiffAt
  refine (conalLe_iff_exists_isConalCurveOn hsolid).mpr
    ⟨s, t, γ, hst, IsConalCurveOn.of_contMDiffOn hst (hγ_c2.of_le one_le_two) fun r hr ↦ ?_,
      rfl, rfl⟩
  rw [curveVelocityWithin_eq_of_hasMFDerivWithinAt ((hγ.mono hsub) r hr)
    (uniqueDiffOn_Icc hst r hr)]
  exact hX_cone (γ r)

/-- On a globally orderable manifold, an integral curve `γ` of a nowhere-vanishing `C^1` cone
section `X` is strictly increasing with respect to `ConalLt`. -/
theorem ConalLt.of_isMIntegralCurveOn [IsManifold I 2 M] [I.Boundaryless] {C : ConeField I M}
    (hsolid : C.IsPointedSolid) (hord : C.IsGloballyOrderable) {X : ∀ x : M, TangentSpace I x}
    (hX_reg : ContMDiff I I.tangent 1 (fun x ↦ (⟨x, X x⟩ : TangentBundle I M)))
    (hX_cone : ∀ x : M, X x ∈ C.cone x) (hX_nz : ∀ x : M, X x ≠ 0) {γ : ℝ → M} {J : Set ℝ}
    (hγ : IsMIntegralCurveOn γ X J) {s t : ℝ} (hsub : Icc s t ⊆ J) (hst : s < t) :
    ConalLt C (γ s) (γ t) := by
  refine ⟨ConalLe.of_isMIntegralCurveOn hsolid hX_reg hX_cone hγ hsub hst, fun heq ↦ ?_⟩
  have hconst : EqOn γ (fun _ ↦ γ s) (Icc s t) := fun r hr ↦ by
    rcases eq_or_lt_of_le hr.1 with rfl | hsr
    · rfl
    rcases eq_or_lt_of_le hr.2 with rfl | hrt
    · exact heq.symm
    have h1 := ConalLe.of_isMIntegralCurveOn hsolid hX_reg hX_cone hγ
      ((Icc_subset_Icc le_rfl hr.2).trans hsub) hsr
    have h2 := ConalLe.of_isMIntegralCurveOn hsolid hX_reg hX_cone hγ
      ((Icc_subset_Icc hr.1 le_rfl).trans hsub) hrt
    exact hord (heq ▸ h2) h1
  have hs_mem : s ∈ Icc s t := left_mem_Icc.mpr hst.le
  have hmf0 : HasMFDerivWithinAt 𝓘(ℝ, ℝ) I γ (Icc s t) s ((1 : ℝ →L[ℝ] ℝ).smulRight 0) :=
    ((hasMFDerivAt_const (I := 𝓘(ℝ, ℝ)) (I' := I)
      (γ s) s).hasMFDerivWithinAt.congr_of_eventuallyEq
      (eventuallyEq_nhdsWithin_of_eqOn hconst) rfl).congr_mfderiv
      (ContinuousLinearMap.ext fun r ↦ by
        rw [ContinuousLinearMap.comp_apply, zero_apply, map_zero]
        exact (smul_zero ((1 : ℝ →L[ℝ] ℝ) r)).symm)
  have hvelX := curveVelocityWithin_eq_of_hasMFDerivWithinAt ((hγ.mono hsub) s hs_mem)
    (uniqueDiffOn_Icc hst s hs_mem)
  have hvel0 := curveVelocityWithin_eq_of_hasMFDerivWithinAt hmf0 (uniqueDiffOn_Icc hst s hs_mem)
  exact hX_nz (γ s) (hvelX.symm.trans hvel0)

/-- Every smooth cone section `X` on a boundaryless manifold with complete model space admits a
local integral curve on `(-δ, δ)` through any `x : M`. -/
theorem ConeField.IsSmoothSection.exists_isMIntegralCurveOn_Ioo [CompleteSpace E]
    [IsManifold I 2 M] [I.Boundaryless] {C : ConeField I M} {X : ∀ x : M, TangentSpace I x}
    (hX : C.IsSmoothSection X) (x : M) :
    ∃ (δ : ℝ) (γ : ℝ → M), 0 < δ ∧ γ 0 = x ∧ IsMIntegralCurveOn γ X (Ioo (-δ) δ) := by
  have hX1 : ContMDiff I I.tangent 1 (fun z ↦ (⟨z, X z⟩ : TangentBundle I M)) :=
    hX.1.of_le (by simp)
  obtain ⟨γ, hγ0, hγAt⟩ := exists_isMIntegralCurveAt_of_contMDiffAt_boundaryless
    (t₀ := (0 : ℝ)) hX1.contMDiffAt
  obtain ⟨δ, hδ, hγOn⟩ := isMIntegralCurveAt_iff'.mp hγAt
  rw [Real.ball_zero_eq_Ioo] at hγOn
  exact ⟨δ, γ, hδ, hγ0, hγOn⟩

/-- **Monotone approximation via a nowhere-vanishing smooth cone section**: on a globally orderable
boundaryless `C^2` manifold with complete model space, every `x : M` is the limit of a strictly
`ConalLt`-increasing sequence from below and a strictly `ConalLt`-decreasing sequence from above
sampled along a local integral curve of `X`. -/
theorem exists_monotone_approx_of_nowhereVanishingSection [CompleteSpace E] [IsManifold I 2 M]
    [I.Boundaryless] {C : ConeField I M} (hsolid : C.IsPointedSolid) (hord : C.IsGloballyOrderable)
    {X : ∀ z : M, TangentSpace I z} (hX : C.IsNowhereVanishingSection X) (x : M) :
    ∃ x_seq y_seq : ℕ → M, Tendsto x_seq atTop (𝓝 x) ∧ Tendsto y_seq atTop (𝓝 x) ∧
      (∀ n : ℕ, ConalLt C (x_seq n) (x_seq (n + 1))) ∧ (∀ n : ℕ, ConalLt C (x_seq n) x) ∧
      (∀ n : ℕ, ConalLt C x (y_seq n)) ∧ (∀ n : ℕ, ConalLt C (y_seq (n + 1)) (y_seq n)) := by
  obtain ⟨δ, γ, hδ, hγ0, hγOn⟩ := hX.isSmoothSection.exists_isMIntegralCurveOn_Ioo x
  have hX1 : ContMDiff I I.tangent 1 (fun z ↦ (⟨z, X z⟩ : TangentBundle I M)) :=
    hX.1.1.of_le (by simp)
  let r : ℕ → ℝ := fun n ↦ δ / (2 * ((n : ℝ) + 1))
  have hr_pos : ∀ n : ℕ, 0 < r n := fun n ↦ by dsimp [r]; positivity
  have hr_lt_δ : ∀ n : ℕ, r n < δ := fun n ↦ by
    dsimp [r]
    rw [div_lt_iff₀ (by positivity : (0 : ℝ) < 2 * ((n : ℝ) + 1))]
    nlinarith [show (0 : ℝ) ≤ n from Nat.cast_nonneg n]
  have hr_anti : ∀ n : ℕ, r (n + 1) < r n := fun n ↦ by
    dsimp [r]
    exact div_lt_div_of_pos_left hδ (by positivity) (by push_cast; linarith)
  have hr_tend : Tendsto r atTop (𝓝 0) := by
    have hinv : Tendsto (fun n : ℕ ↦ (δ / 2) * ((n : ℝ) + 1)⁻¹) atTop (𝓝 ((δ / 2) * 0)) :=
      (tendsto_const_nhds (x := δ / 2)).mul
        (tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds))
    simpa [r, div_eq_mul_inv, mul_inv, mul_assoc, mul_comm, mul_left_comm] using hinv
  have hγ_contAt : ContinuousAt γ 0 :=
    (hγOn.continuousWithinAt (by simp [hδ])).continuousAt (Ioo_mem_nhds (by linarith) hδ)
  have hlt_Ioo : ∀ {s t : ℝ}, -δ < s → s < t → t < δ → ConalLt C (γ s) (γ t) :=
    fun hs hst ht ↦ ConalLt.of_isMIntegralCurveOn hsolid hord hX1 hX.1.2 hX.2 hγOn
      (fun u hu ↦ ⟨lt_of_lt_of_le hs hu.1, lt_of_le_of_lt hu.2 ht⟩) hst
  refine ⟨fun n ↦ γ (-r n), fun n ↦ γ (r n),
    by rw [← hγ0]; exact hγ_contAt.tendsto.comp (by simpa using hr_tend.neg),
    by rw [← hγ0]; exact hγ_contAt.tendsto.comp hr_tend,
    fun n ↦ hlt_Ioo (by linarith [hr_lt_δ n]) (by linarith [hr_anti n])
      (by linarith [hr_pos (n + 1)]),
    fun n ↦ hγ0 ▸ hlt_Ioo (by linarith [hr_lt_δ n]) (by linarith [hr_pos n]) hδ,
    fun n ↦ hγ0 ▸ hlt_Ioo (by linarith) (hr_pos n) (hr_lt_δ n),
    fun n ↦ hlt_Ioo (by linarith [hr_pos (n + 1)]) (hr_anti n) (hr_lt_δ n)⟩

/-- Under a strongly differentially positive `C^1` flow `φ`, the approximating sequences from
`exists_monotone_approx_of_nowhereVanishingSection` satisfy strict `ConalSLe` ordering under `φ t`
for every `t > 0`. -/
theorem IsStronglyDiffPositive.exists_monotone_approx_conalSLe [FiniteDimensional ℝ E]
    [IsManifold I 2 M] [I.Boundaryless] {C : ConeField I M} (hsolid : C.IsPointedSolid)
    (hC : C.IsContinuous) (hord : C.IsGloballyOrderable) {X : ∀ z : M, TangentSpace I z}
    (hX : C.IsNowhereVanishingSection X) {φ : ℝ → M → M} (hφ : IsStronglyDiffPositive C φ)
    (hcont : ∀ s : ℝ, 0 < s → ContMDiff I I 1 (φ s))
    (hinv : ∀ (s : ℝ) (z : M), φ (-s) (φ s z) = z) (x : M) :
    ∃ x_seq y_seq : ℕ → M, Tendsto x_seq atTop (𝓝 x) ∧ Tendsto y_seq atTop (𝓝 x) ∧
      (∀ n : ℕ, ConalLt C (x_seq n) (x_seq (n + 1)) ∧ ConalLt C (x_seq n) x ∧
        ConalLt C x (y_seq n) ∧ ConalLt C (y_seq (n + 1)) (y_seq n)) ∧
      (∀ t : ℝ, 0 < t → ∀ n : ℕ,
        ConalSLe C (φ t (x_seq n)) (φ t (x_seq (n + 1))) ∧
        ConalSLe C (φ t (x_seq n)) (φ t x) ∧
        ConalSLe C (φ t x) (φ t (y_seq n)) ∧
        ConalSLe C (φ t (y_seq (n + 1))) (φ t (y_seq n))) := by
  obtain ⟨xs, ys, hxt, hyt, hxx, hx0, h0y, hyy⟩ :=
    exists_monotone_approx_of_nowhereVanishingSection hsolid hord hX x
  exact ⟨xs, ys, hxt, hyt, fun n ↦ ⟨hxx n, hx0 n, h0y n, hyy n⟩, fun t ht n ↦
    ⟨hφ.conalSLe_map hsolid hC hcont hinv (hxx n) ht,
      hφ.conalSLe_map hsolid hC hcont hinv (hx0 n) ht,
      hφ.conalSLe_map hsolid hC hcont hinv (h0y n) ht,
      hφ.conalSLe_map hsolid hC hcont hinv (hyy n) ht⟩⟩

/-- **Section-free local strict-order approximation**: for any pointed solid lower semicontinuous
cone field `C` on a boundaryless `C^1` manifold `M` and any `x : M`, there exist sequences
`x_n → x` and `y_n → x` with `x_n ≪_M x_{n+1} ≪_M x ≪_M y_{n+1} ≪_M y_n`. -/
theorem exists_conalSLe_seq_tendsto_of_isLowerSemicontinuous [IsManifold I 1 M] [I.Boundaryless]
    {C : ConeField I M} (hsolid : C.IsPointedSolid) (hC : C.IsLowerSemicontinuous) (x : M) :
    ∃ x_seq y_seq : ℕ → M, Tendsto x_seq atTop (𝓝 x) ∧ Tendsto y_seq atTop (𝓝 x) ∧
      (∀ n : ℕ, ConalSLe C (x_seq n) (x_seq (n + 1))) ∧ (∀ n : ℕ, ConalSLe C (x_seq n) x) ∧
      (∀ n : ℕ, ConalSLe C x (y_seq n)) ∧ (∀ n : ℕ, ConalSLe C (y_seq (n + 1)) (y_seq n)) := by
  obtain ⟨v₀, hv₀⟩ := (hsolid x).nonempty_interior
  let e := extChartAt I x
  let tr := trivializationAt E (TangentSpace I) x
  let vE : E := tr.continuousLinearMapAt ℝ x v₀
  have hvE_int : tr.symmL ℝ x vE ∈ interior (C.cone x) := by
    rwa [tr.symmL_continuousLinearMapAt (by simp [tr])]
  obtain ⟨U, V, hUopen, hVopen, hxU, hvEV, -, hsub⟩ := hC.exists_isOpen_prod_subset hvE_int
  obtain ⟨ρ, hρ, hB_tgt, hBU⟩ := exists_ball_extChartAt_symm_mem (I := I) (hUopen.mem_nhds hxU)
  obtain ⟨r, hr, hBr⟩ := Metric.mem_nhds_iff.mp (hVopen.mem_nhds hvEV)
  have hBV : ∀ z ∈ ball (e x) ρ, ∀ w ∈ ball vE r,
      tr.symmL ℝ (e.symm z) w ∈ interior (C.cone (e.symm z)) :=
    fun z hz w hw ↦ hsub (e.symm z) (hBU z hz) w (hBr hw)
  let c₀ : ℝ := ρ / (2 * (‖vE‖ + 1))
  have hc₀ : 0 < c₀ := by positivity
  let s : ℕ → ℝ := fun n ↦ c₀ / ((n : ℝ) + 1)
  have hs_pos : ∀ n : ℕ, 0 < s n := fun n ↦ by dsimp [s]; positivity
  have hs_le : ∀ n : ℕ, s n ≤ c₀ := fun n ↦
    div_le_self hc₀.le (by linarith [show (0 : ℝ) ≤ n from Nat.cast_nonneg n])
  have hs_anti : ∀ n : ℕ, s (n + 1) < s n := fun n ↦
    div_lt_div_of_pos_left hc₀ (by positivity) (by push_cast; linarith)
  have hnorm_lt : ∀ n : ℕ, ‖s n • vE‖ < ρ := fun n ↦ by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (hs_pos n)]
    have hc₀_lt : c₀ * ‖vE‖ < ρ := by
      dsimp [c₀]
      rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity : (0 : ℝ) < 2 * (‖vE‖ + 1))]
      nlinarith [norm_nonneg vE]
    exact (mul_le_mul_of_nonneg_right (hs_le n) (norm_nonneg vE)).trans_lt hc₀_lt
  have hs_tend : Tendsto s atTop (𝓝 0) := by
    have hinv : Tendsto (fun n : ℕ ↦ c₀ * ((n : ℝ) + 1)⁻¹) atTop (𝓝 (c₀ * 0)) :=
      (tendsto_const_nhds (x := c₀)).mul
        (tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds))
    simpa [s, div_eq_mul_inv] using hinv
  have he_cont : ContinuousAt e.symm (e x) :=
    (continuousOn_extChartAt_symm x).continuousAt
      ((isOpen_extChartAt_target x).mem_nhds (mem_extChartAt_target x))
  have hsmul_tend : Tendsto (fun n ↦ s n • vE) atTop (𝓝 0) := by
    simpa using hs_tend.smul_const vE
  have hp_ball : ∀ n : ℕ, e x - s n • vE ∈ ball (e x) ρ := fun n ↦ by
    simpa [mem_ball, dist_eq_norm] using hnorm_lt n
  have hq_ball : ∀ n : ℕ, e x + s n • vE ∈ ball (e x) ρ := fun n ↦ by
    simpa [mem_ball, dist_eq_norm] using hnorm_lt n
  have hray : ∀ {p q : E} {d : ℝ}, p ∈ ball (e x) ρ → q ∈ ball (e x) ρ → 0 < d →
      q - p = d • vE → ConalSLe C (e.symm p) (e.symm q) := fun hp hq hd hqp ↦
    conalSLe_extChartAt_symm_of_segment hsolid hB_tgt hBV
      ((convex_ball (e x) ρ).segment_subset hp hq) hd
      (by rw [hqp, inv_smul_smul₀ hd.ne']; exact mem_ball_self hr)
  have hx_symm : e.symm (e x) = x := e.left_inv (mem_extChartAt_source x)
  refine ⟨fun n ↦ e.symm (e x - s n • vE), fun n ↦ e.symm (e x + s n • vE),
    by
      have ht :=
        he_cont.tendsto.comp (by simpa using (tendsto_const_nhds (x := e x)).sub hsmul_tend)
      rwa [hx_symm] at ht,
    by
      have ht :=
        he_cont.tendsto.comp (by simpa using (tendsto_const_nhds (x := e x)).add hsmul_tend)
      rwa [hx_symm] at ht,
    fun n ↦ hray (hp_ball n) (hp_ball (n + 1)) (sub_pos.mpr (hs_anti n))
      (by rw [sub_smul]; abel),
    fun n ↦ by
      have h := hray (hp_ball n) (mem_ball_self hρ) (hs_pos n) (by abel)
      rwa [hx_symm] at h,
    fun n ↦ by
      have h := hray (mem_ball_self hρ) (hq_ball n) (hs_pos n) (by abel)
      rwa [hx_symm] at h,
    fun n ↦ hray (hq_ball (n + 1)) (hq_ball n) (sub_pos.mpr (hs_anti n))
      (by rw [sub_smul]; abel)⟩

/-- Continuous-cone-field specialization of `exists_conalSLe_seq_tendsto_of_isLowerSemicontinuous`.
-/
theorem exists_conalSLe_seq_tendsto [IsManifold I 1 M] [I.Boundaryless] {C : ConeField I M}
    (hsolid : C.IsPointedSolid) (hC : C.IsContinuous) (x : M) :
    ∃ x_seq y_seq : ℕ → M, Tendsto x_seq atTop (𝓝 x) ∧ Tendsto y_seq atTop (𝓝 x) ∧
      (∀ n : ℕ, ConalSLe C (x_seq n) (x_seq (n + 1))) ∧ (∀ n : ℕ, ConalSLe C (x_seq n) x) ∧
      (∀ n : ℕ, ConalSLe C x (y_seq n)) ∧ (∀ n : ℕ, ConalSLe C (y_seq (n + 1)) (y_seq n)) :=
  exists_conalSLe_seq_tendsto_of_isLowerSemicontinuous hsolid hC.isLowerSemicontinuous x

end ManifoldStrongMonotonicity

end StrongMonotonicity

end Manifold

end
