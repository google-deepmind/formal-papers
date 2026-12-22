/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
public import Mathlib.Analysis.InnerProductSpace.Defs
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.Topology.Homotopy.Path
public import Mathlib.Topology.IsLocalHomeomorph
public import Mathlib.Topology.MetricSpace.Isometry

import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Topology.LocallyConstant.Basic
import Mathlib.Topology.UniformSpace.Compact
import PaperLib.LinearAlgebra.Submodule.FiniteUnion

/-!
# Uniform Local Homeomorphisms, Path Lifting, and Simple Connectedness

This module develops a self-contained metric-topological covering theory for uniform local
homeomorphisms and path-based simple connectedness, together with bridges to Mathlib's
`IsLocalHomeomorph` / `SimplyConnectedSpace` and simple-connectedness proofs for real normed spaces
and unit spheres of dimension at least two (real inner product spaces of dimension at least three):

1. **Uniform local homeomorphisms (`IsLocalHomeomorphAt`, `IsUniformLocalHomeomorph`)**:
   explicit uniform ball-chart local homeomorphisms (with `ContinuousOn f U`), equivalence with
   Mathlib's `IsLocalHomeomorphOn` / `IsLocalHomeomorph`, and compactness upgrades on compact
   spaces and equivariant maps with compact fundamental sets.
2. **Path lifting and global bijectivity (`lift_eq_of_eq_at`, `exists_path_lift`,
   `lift_endpoint_eq_of_homotopy`, `bijective_of_isUniformLocalHomeomorph`)**: uniqueness of
   connected lifts into Hausdorff spaces, existence of path lifts, homotopy invariance of lifted
   endpoints via local constancy, equivalence between `IsSimplyConnectedPath` and Mathlib's
   `Path.Homotopic` / `SimplyConnectedSpace`, and global bijectivity onto path-simply-connected
   targets.
3. **Simple connectedness of normed spaces and spheres**: explicit affine null-homotopy in any
   real normed space and piecewise great-circle approximation plus stereographic projection on
   unit spheres in finite-dimensional real inner product spaces of rank at least three.

All results are proved under standard Lean axioms.

## Main definitions

- `PaperLib.Geometry.Convex.Parallelohedron.IsLocalHomeomorphAt`
- `PaperLib.Geometry.Convex.Parallelohedron.IsUniformLocalHomeomorph`
- `PaperLib.Geometry.Convex.Parallelohedron.IsSimplyConnectedPath`

## Main results

- `PaperLib.Geometry.Convex.Parallelohedron.IsLocalHomeomorphAt.continuousAt`
- `PaperLib.Geometry.Convex.Parallelohedron.IsLocalHomeomorphAt.mono`
- `PaperLib.Geometry.Convex.Parallelohedron.IsLocalHomeomorphAt.isLocalHomeomorphOn`
- `PaperLib.Geometry.Convex.Parallelohedron.exists_isLocalHomeomorphAt_iff_isLocalHomeomorphOn`
- `PaperLib.Geometry.Convex.Parallelohedron.isLocalHomeomorph_iff_forall_isLocalHomeomorphAt`
- `PaperLib.Geometry.Convex.Parallelohedron.isUniformLocalHomeomorph_iff_forall`
- `PaperLib.Geometry.Convex.Parallelohedron.IsUniformLocalHomeomorph.isLocalHomeomorph`
- `PaperLib.Geometry.Convex.Parallelohedron.isUniformLocalHomeomorph_of_compact`
- `PaperLib.Geometry.Convex.Parallelohedron.isUniformLocalHomeomorph_of_compact_equivariant`
- `PaperLib.Geometry.Convex.Parallelohedron.IsSimplyConnectedPath.pathConnectedSpace`
- `PaperLib.Geometry.Convex.Parallelohedron.IsSimplyConnectedPath.loop_homotopic_refl`
- `PaperLib.Geometry.Convex.Parallelohedron.isSimplyConnectedPath_iff_forall_loop_homotopic`
- `PaperLib.Geometry.Convex.Parallelohedron.isSimplyConnectedPath_iff_simplyConnectedSpace`
- `PaperLib.Geometry.Convex.Parallelohedron.IsSimplyConnectedPath.simplyConnectedSpace`
- `PaperLib.Geometry.Convex.Parallelohedron.isSimplyConnectedPath_of_simplyConnectedSpace`
- `PaperLib.Geometry.Convex.Parallelohedron.not_isSimplyConnectedPath_empty`
- `PaperLib.Geometry.Convex.Parallelohedron.not_isSimplyConnectedPath_bool`
- `PaperLib.Geometry.Convex.Parallelohedron.lift_eq_of_eq_at`
- `PaperLib.Geometry.Convex.Parallelohedron.exists_path_lift`
- `PaperLib.Geometry.Convex.Parallelohedron.lift_endpoint_eq_of_homotopy`
- `PaperLib.Geometry.Convex.Parallelohedron.bijective_of_isUniformLocalHomeomorph`
- `PaperLib.Geometry.Convex.Parallelohedron.bijective_of_isUniformLocalHomeomorph_simplyConnected`
- `PaperLib.Geometry.Convex.Parallelohedron.isSimplyConnectedPath_of_normedSpace`
- `PaperLib.Geometry.Convex.Parallelohedron.isSimplyConnectedPath_sphere_of_three_le_finrank`

## References

- J. R. Munkres, *Topology*, 2nd ed., Prentice Hall, 2000, Chapter 9 (Covering Spaces).
- A. Hatcher, *Algebraic Topology*, Cambridge University Press, 2002, Section 1.3.
* Nir Lev, Máté Matolcsi, *The Fuglede conjecture for convex domains is true in all dimensions*,
  arXiv:1904.12262 (2022) (source licensed under CC BY 4.0).

## Tags

uniform local homeomorphism, path lifting, homotopy lifting, simply connected, unit sphere,
stereographic projection
-/

public section

noncomputable section

open Filter Function Metric Set Topology
open scoped RealInnerProductSpace unitInterval

namespace PaperLib.Geometry.Convex.Parallelohedron

/-! ### 1. Uniform Local Homeomorphisms and Compactness Upgrades -/

/-- A map `f : X → M` is a local homeomorphism at `p : X` at metric scale `ε > 0` if there
exists an open neighborhood `U` of `p` on which `f` is continuous, together with a continuous
inverse `g` on `Metric.ball (f p) ε` mapping back and forth between `U` and
`Metric.ball (f p) ε`. -/
@[expose] def IsLocalHomeomorphAt {X M : Type*} [TopologicalSpace X] [MetricSpace M]
    (f : X → M) (p : X) (ε : ℝ) : Prop :=
  0 < ε ∧ ∃ (U : Set X) (g : M → X),
    IsOpen U ∧ p ∈ U ∧ ContinuousOn f U ∧ ContinuousOn g (Metric.ball (f p) ε) ∧
    (∀ x ∈ U, f x ∈ Metric.ball (f p) ε ∧ g (f x) = x) ∧
    (∀ y ∈ Metric.ball (f p) ε, g y ∈ U ∧ f (g y) = y)

/-- A map `f : X → M` is a uniform local homeomorphism at scale `ε > 0` if `f` is continuous and
satisfies `IsLocalHomeomorphAt f p ε` at every `p : X`. -/
@[expose] def IsUniformLocalHomeomorph {X M : Type*} [TopologicalSpace X] [MetricSpace M]
    (f : X → M) (ε : ℝ) : Prop :=
  0 < ε ∧ Continuous f ∧ ∀ p : X, IsLocalHomeomorphAt f p ε

/-- A local homeomorphism scale is strictly positive. -/
theorem IsLocalHomeomorphAt.pos {X M : Type*} [TopologicalSpace X] [MetricSpace M]
    {f : X → M} {p : X} {ε : ℝ} (hp : IsLocalHomeomorphAt f p ε) : 0 < ε :=
  hp.1

/-- A local homeomorphism at `p` is continuous at `p`. -/
theorem IsLocalHomeomorphAt.continuousAt {X M : Type*} [TopologicalSpace X] [MetricSpace M]
    {f : X → M} {p : X} {ε : ℝ} (hp : IsLocalHomeomorphAt f p ε) : ContinuousAt f p :=
  let ⟨_, _, _, hU, hpU, hfU, _⟩ := hp
  hfU.continuousAt (hU.mem_nhds hpU)

/-- Monotonicity of local homeomorphism scale. -/
theorem IsLocalHomeomorphAt.mono {X M : Type*} [TopologicalSpace X] [MetricSpace M]
    {f : X → M} {p : X} {ε ε' : ℝ}
    (hp : IsLocalHomeomorphAt f p ε) (hε' : 0 < ε') (hle : ε' ≤ ε) :
    IsLocalHomeomorphAt f p ε' := by
  obtain ⟨_, U, g, hU, hpU, hfU, hg, hfg, hgf⟩ := hp
  have hsub : Metric.ball (f p) ε' ⊆ Metric.ball (f p) ε := Metric.ball_subset_ball hle
  refine ⟨hε', U ∩ f ⁻¹' Metric.ball (f p) ε', g,
    hfU.isOpen_inter_preimage hU Metric.isOpen_ball,
    ⟨hpU, Metric.mem_ball_self hε'⟩, hfU.mono Set.inter_subset_left, hg.mono hsub, ?_, ?_⟩
  · intro x hx
    exact ⟨hx.2, (hfg x hx.1).2⟩
  · intro y hy
    obtain ⟨hgyU, hfgy⟩ := hgf y (hsub hy)
    exact ⟨⟨hgyU, by simpa [hfgy] using hy⟩, hfgy⟩

/-- Every metric local homeomorphism at `p` satisfies Mathlib's `IsLocalHomeomorphOn f {p}`. -/
theorem IsLocalHomeomorphAt.isLocalHomeomorphOn {X M : Type*} [TopologicalSpace X] [MetricSpace M]
    {f : X → M} {p : X} {ε : ℝ} (hp : IsLocalHomeomorphAt f p ε) :
    IsLocalHomeomorphOn f {p} := by
  obtain ⟨_, U, g, hU, hpU, hfU, hg, hfg, hgf⟩ := hp
  let e : OpenPartialHomeomorph X M :=
    { toFun := f
      invFun := g
      source := U
      target := Metric.ball (f p) ε
      map_source' := fun x hx ↦ (hfg x hx).1
      map_target' := fun y hy ↦ (hgf y hy).1
      left_inv' := fun x hx ↦ (hfg x hx).2
      right_inv' := fun y hy ↦ (hgf y hy).2
      open_source := hU
      open_target := Metric.isOpen_ball
      continuousOn_toFun := hfU
      continuousOn_invFun := hg }
  intro x hx
  rw [Set.mem_singleton_iff.mp hx]
  exact ⟨e, hpU, rfl⟩

/-- `f` admits a metric local homeomorphism scale at `p` iff `IsLocalHomeomorphOn f {p}`. -/
theorem exists_isLocalHomeomorphAt_iff_isLocalHomeomorphOn {X M : Type*} [TopologicalSpace X]
    [MetricSpace M] {f : X → M} {p : X} :
    (∃ ε : ℝ, IsLocalHomeomorphAt f p ε) ↔ IsLocalHomeomorphOn f {p} := by
  refine ⟨fun ⟨_, hp⟩ ↦ hp.isLocalHomeomorphOn, fun hloc ↦ ?_⟩
  obtain ⟨e, hp_src, hEq⟩ := hloc p rfl
  subst hEq
  have hfp_tgt : e p ∈ e.target := e.map_source hp_src
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp e.open_target (e p) hfp_tgt
  refine ⟨ε, hε, e.source ∩ e ⁻¹' Metric.ball (e p) ε, e.symm,
    e.continuousOn.isOpen_inter_preimage e.open_source Metric.isOpen_ball,
    ⟨hp_src, Metric.mem_ball_self hε⟩, e.continuousOn.mono Set.inter_subset_left,
    e.symm.continuousOn.mono hball, ?_, ?_⟩
  · intro x hx
    exact ⟨hx.2, e.left_inv hx.1⟩
  · intro y hy
    have hy_tgt : y ∈ e.target := hball hy
    have hgy_src : e.symm y ∈ e.source := e.map_target hy_tgt
    have hfgy : e (e.symm y) = y := e.right_inv hy_tgt
    exact ⟨⟨hgy_src, by simpa [hfgy] using hy⟩, hfgy⟩

/-- A map `f : X → M` into a metric space satisfies Mathlib's `IsLocalHomeomorph f` iff it is
locally a homeomorphism at some positive metric scale at every point. -/
theorem isLocalHomeomorph_iff_forall_isLocalHomeomorphAt {X M : Type*} [TopologicalSpace X]
    [MetricSpace M] {f : X → M} :
    IsLocalHomeomorph f ↔ ∀ p : X, ∃ ε : ℝ, IsLocalHomeomorphAt f p ε := by
  rw [isLocalHomeomorph_iff_isLocalHomeomorphOn_univ]
  refine ⟨fun h p ↦ exists_isLocalHomeomorphAt_iff_isLocalHomeomorphOn.mpr
      (fun x hx ↦ h x (Set.mem_univ x)),
    fun h p _ ↦ exists_isLocalHomeomorphAt_iff_isLocalHomeomorphOn.mp (h p) p rfl⟩

/-- The identity map on a metric space is a local homeomorphism at `p` at scale `ε` iff `0 < ε`. -/
@[simp] theorem isLocalHomeomorphAt_id_iff {M : Type*} [MetricSpace M] (p : M) {ε : ℝ} :
    IsLocalHomeomorphAt (id : M → M) p ε ↔ 0 < ε := by
  refine ⟨fun h ↦ h.1, fun hε ↦ ⟨hε, Metric.ball p ε, id, Metric.isOpen_ball,
    Metric.mem_ball_self hε, continuousOn_id, continuousOn_id,
    fun x hx ↦ ⟨hx, rfl⟩, fun y hy ↦ ⟨hy, rfl⟩⟩⟩

/-- A uniform local homeomorphism scale is strictly positive. -/
theorem IsUniformLocalHomeomorph.pos {X M : Type*} [TopologicalSpace X] [MetricSpace M]
    {f : X → M} {ε : ℝ} (hf : IsUniformLocalHomeomorph f ε) : 0 < ε :=
  hf.1

/-- A uniform local homeomorphism is continuous. -/
@[fun_prop] theorem IsUniformLocalHomeomorph.continuous {X M : Type*} [TopologicalSpace X]
    [MetricSpace M] {f : X → M} {ε : ℝ} (hf : IsUniformLocalHomeomorph f ε) : Continuous f :=
  hf.2.1

/-- A uniform local homeomorphism at scale `ε` restricts to a local homeomorphism at every
point. -/
theorem IsUniformLocalHomeomorph.isLocalHomeomorphAt {X M : Type*} [TopologicalSpace X]
    [MetricSpace M] {f : X → M} {ε : ℝ} (hf : IsUniformLocalHomeomorph f ε) (p : X) :
    IsLocalHomeomorphAt f p ε :=
  hf.2.2 p

/-- Shrinking the scale of a uniform local homeomorphism preserves the property. -/
theorem IsUniformLocalHomeomorph.mono {X M : Type*} [TopologicalSpace X] [MetricSpace M]
    {f : X → M} {ε ε' : ℝ} (hf : IsUniformLocalHomeomorph f ε) (hε' : 0 < ε') (hle : ε' ≤ ε) :
    IsUniformLocalHomeomorph f ε' :=
  ⟨hε', hf.2.1, fun p ↦ (hf.2.2 p).mono hε' hle⟩

/-- A map is a uniform local homeomorphism at scale `ε` iff `0 < ε` and it is locally a
homeomorphism at scale `ε` at every point. -/
theorem isUniformLocalHomeomorph_iff_forall {X M : Type*} [TopologicalSpace X] [MetricSpace M]
    {f : X → M} {ε : ℝ} :
    IsUniformLocalHomeomorph f ε ↔ 0 < ε ∧ ∀ p : X, IsLocalHomeomorphAt f p ε :=
  ⟨fun hf ↦ ⟨hf.1, hf.2.2⟩,
    fun ⟨hε, h⟩ ↦ ⟨hε, continuous_iff_continuousAt.mpr fun p ↦ (h p).continuousAt, h⟩⟩

/-- Every uniform local homeomorphism satisfies Mathlib's `IsLocalHomeomorph`. -/
theorem IsUniformLocalHomeomorph.isLocalHomeomorph {X M : Type*} [TopologicalSpace X]
    [MetricSpace M] {f : X → M} {ε : ℝ} (hf : IsUniformLocalHomeomorph f ε) :
    IsLocalHomeomorph f :=
  isLocalHomeomorph_iff_forall_isLocalHomeomorphAt.mpr fun p ↦ ⟨ε, hf.isLocalHomeomorphAt p⟩

/-- The identity map on a metric space is a uniform local homeomorphism at scale `ε` iff
`0 < ε`. -/
@[simp] theorem isUniformLocalHomeomorph_id_iff {M : Type*} [MetricSpace M] {ε : ℝ} :
    IsUniformLocalHomeomorph (id : M → M) ε ↔ 0 < ε := by
  refine ⟨fun h ↦ h.1, fun hε ↦ ⟨hε, continuous_id, fun p ↦ ?_⟩⟩
  rw [isLocalHomeomorphAt_id_iff]
  exact hε

private lemma isLocalHomeomorphAt_of_mem_halfBall {X M : Type*} [TopologicalSpace X]
    [MetricSpace M] {f : X → M} {p q : X} {εp ε : ℝ}
    (hε : 0 < ε) (hε_le : ε ≤ εp / 2)
    {U : Set X} {g : M → X} (hU : IsOpen U)
    (hfU : ContinuousOn f U) (hg : ContinuousOn g (Metric.ball (f p) εp))
    (hfg : ∀ x ∈ U, f x ∈ Metric.ball (f p) εp ∧ g (f x) = x)
    (hgf : ∀ y ∈ Metric.ball (f p) εp, g y ∈ U ∧ f (g y) = y)
    (hqU : q ∈ U) (hqB : f q ∈ Metric.ball (f p) (εp / 2)) :
    IsLocalHomeomorphAt f q ε := by
  have hsub : Metric.ball (f q) ε ⊆ Metric.ball (f p) εp := by
    intro y hy
    rw [Metric.mem_ball] at hy hqB ⊢
    calc
      dist y (f p) ≤ dist y (f q) + dist (f q) (f p) := dist_triangle y (f q) (f p)
      _ < ε + εp / 2 := add_lt_add hy hqB
      _ ≤ εp / 2 + εp / 2 := add_le_add_left hε_le _
      _ = εp := add_halves εp
  refine ⟨hε, U ∩ f ⁻¹' Metric.ball (f q) ε, g,
    hfU.isOpen_inter_preimage hU Metric.isOpen_ball,
    ⟨hqU, Metric.mem_ball_self hε⟩, hfU.mono Set.inter_subset_left, hg.mono hsub, ?_, ?_⟩
  · intro x hx
    exact ⟨hx.2, (hfg x hx.1).2⟩
  · intro y hy
    obtain ⟨hgyU, hfgy⟩ := hgf y (hsub hy)
    exact ⟨⟨hgyU, by simpa [hfgy] using hy⟩, hfgy⟩

/-- Every continuous local homeomorphism on a compact topological space is a uniform local
homeomorphism. -/
theorem isUniformLocalHomeomorph_of_compact {X M : Type*} [TopologicalSpace X] [CompactSpace X]
    [MetricSpace M] {f : X → M} (hf : Continuous f)
    (hloc : ∀ p : X, ∃ ε : ℝ, IsLocalHomeomorphAt f p ε) :
    ∃ ε : ℝ, IsUniformLocalHomeomorph f ε := by
  classical
  by_cases hne : Nonempty X
  · choose ε0 hε0 using hloc
    let U0 : X → Set X := fun p ↦ (hε0 p).2.choose
    let g0 : X → M → X := fun p ↦ (hε0 p).2.choose_spec.choose
    have hspec : ∀ p, IsOpen (U0 p) ∧ p ∈ U0 p ∧ ContinuousOn f (U0 p) ∧
        ContinuousOn (g0 p) (Metric.ball (f p) (ε0 p)) ∧
        (∀ x ∈ U0 p, f x ∈ Metric.ball (f p) (ε0 p) ∧ g0 p (f x) = x) ∧
        (∀ y ∈ Metric.ball (f p) (ε0 p), g0 p y ∈ U0 p ∧ f (g0 p y) = y) :=
      fun p ↦ (hε0 p).2.choose_spec.choose_spec
    let V : X → Set X := fun p ↦ U0 p ∩ f ⁻¹' Metric.ball (f p) (ε0 p / 2)
    have hV_open : ∀ p, IsOpen (V p) :=
      fun p ↦ (hspec p).1.inter (Metric.isOpen_ball.preimage hf)
    have hV_mem : ∀ p, p ∈ V p :=
      fun p ↦ ⟨(hspec p).2.1, Metric.mem_ball_self (half_pos (hε0 p).1)⟩
    obtain ⟨t, ht_cov⟩ := isCompact_univ.elim_finite_subcover V hV_open
      fun p _ ↦ Set.mem_iUnion.mpr ⟨p, hV_mem p⟩
    have ht_ne : t.Nonempty := by
      obtain ⟨x₀⟩ := hne
      have hx₀ : x₀ ∈ ⋃ p ∈ t, V p := ht_cov (Set.mem_univ x₀)
      rcases Set.mem_iUnion₂.mp hx₀ with ⟨p, hp, _⟩
      exact ⟨p, hp⟩
    let ε : ℝ := t.inf' ht_ne (fun p ↦ ε0 p / 2)
    have hε_pos : 0 < ε :=
      (Finset.lt_inf'_iff ht_ne).mpr fun p _ ↦ half_pos (hε0 p).1
    refine ⟨ε, hε_pos, hf, fun q ↦ ?_⟩
    have hq_cov : q ∈ ⋃ p ∈ t, V p := ht_cov (Set.mem_univ q)
    rcases Set.mem_iUnion₂.mp hq_cov with ⟨p, hp_mem, hqV⟩
    exact isLocalHomeomorphAt_of_mem_halfBall hε_pos
      (Finset.inf'_le (fun p ↦ ε0 p / 2) hp_mem)
      (hspec p).1 (hspec p).2.2.1 (hspec p).2.2.2.1 (hspec p).2.2.2.2.1
      (hspec p).2.2.2.2.2 hqV.1 hqV.2
  · exact ⟨1, one_pos, hf, fun p ↦ (hne ⟨p⟩).elim⟩

/-- Equivariant compactness upgrade: if `f` is locally a homeomorphism at every point of a compact
subset `K ⊆ X` and every point of `X` can be moved into `K` by a homeomorphism intertwining `f`
with an isometry of `M`, then `f` is a uniform local homeomorphism on all of `X`. -/
theorem isUniformLocalHomeomorph_of_compact_equivariant {X M : Type*} [TopologicalSpace X]
    [MetricSpace M] {f : X → M} (hf : Continuous f) {K : Set X} (hK : IsCompact K)
    (hloc : ∀ p ∈ K, ∃ ε : ℝ, IsLocalHomeomorphAt f p ε)
    (heq : ∀ q : X, ∃ (φ : X ≃ₜ X) (ψ : M ≃ᵢ M), φ q ∈ K ∧ ∀ x : X, f (φ x) = ψ (f x)) :
    ∃ ε : ℝ, IsUniformLocalHomeomorph f ε := by
  classical
  by_cases hKne : K.Nonempty
  · have hlocK : ∀ p : K, ∃ ε : ℝ, IsLocalHomeomorphAt f p ε := fun p ↦ hloc p p.property
    choose ε0 hε0 using hlocK
    let U0 : K → Set X := fun p ↦ (hε0 p).2.choose
    let g0 : K → M → X := fun p ↦ (hε0 p).2.choose_spec.choose
    have hspec : ∀ p : K, IsOpen (U0 p) ∧ (p : X) ∈ U0 p ∧ ContinuousOn f (U0 p) ∧
        ContinuousOn (g0 p) (Metric.ball (f p) (ε0 p)) ∧
        (∀ x ∈ U0 p, f x ∈ Metric.ball (f p) (ε0 p) ∧ g0 p (f x) = x) ∧
        (∀ y ∈ Metric.ball (f p) (ε0 p), g0 p y ∈ U0 p ∧ f (g0 p y) = y) :=
      fun p ↦ (hε0 p).2.choose_spec.choose_spec
    let V : K → Set X := fun p ↦ U0 p ∩ f ⁻¹' Metric.ball (f p) (ε0 p / 2)
    have hV_open : ∀ p : K, IsOpen (V p) :=
      fun p ↦ (hspec p).1.inter (Metric.isOpen_ball.preimage hf)
    obtain ⟨t, ht_cov⟩ := hK.elim_finite_subcover V hV_open fun x hx ↦
      Set.mem_iUnion.mpr ⟨⟨x, hx⟩, (hspec ⟨x, hx⟩).2.1,
        Metric.mem_ball_self (half_pos (hε0 ⟨x, hx⟩).1)⟩
    have ht_ne : t.Nonempty := by
      obtain ⟨x₀, hx₀⟩ := hKne
      rcases Set.mem_iUnion₂.mp (ht_cov hx₀) with ⟨p, hp, _⟩
      exact ⟨p, hp⟩
    let ε : ℝ := t.inf' ht_ne (fun p ↦ ε0 p / 2)
    have hε_pos : 0 < ε :=
      (Finset.lt_inf'_iff ht_ne).mpr fun p _ ↦ half_pos (hε0 p).1
    have hK_unif : ∀ p' ∈ K, IsLocalHomeomorphAt f p' ε := by
      intro p' hp'
      rcases Set.mem_iUnion₂.mp (ht_cov hp') with ⟨p, hp_mem, hp'V⟩
      exact isLocalHomeomorphAt_of_mem_halfBall hε_pos
        (Finset.inf'_le (fun p ↦ ε0 p / 2) hp_mem)
        (hspec p).1 (hspec p).2.2.1 (hspec p).2.2.2.1 (hspec p).2.2.2.2.1
        (hspec p).2.2.2.2.2 hp'V.1 hp'V.2
    refine ⟨ε, hε_pos, hf, fun q ↦ ?_⟩
    obtain ⟨φ, ψ, hφq, hconj⟩ := heq q
    obtain ⟨_, U', g', hU', hφqU', _, hg', hfg', hgf'⟩ := hK_unif (φ q) hφq
    refine ⟨hε_pos, φ ⁻¹' U', φ.symm ∘ g' ∘ ψ, hU'.preimage φ.continuous, hφqU',
      hf.continuousOn, ?_, ?_, ?_⟩
    · refine φ.symm.continuous.comp_continuousOn ?_
      refine hg'.comp ψ.continuous.continuousOn ?_
      intro y hy
      rw [Metric.mem_ball] at hy ⊢
      rw [hconj q, ψ.dist_eq]
      exact hy
    · intro x hx
      obtain ⟨hfx', hgfx'⟩ := hfg' (φ x) hx
      refine ⟨?_, ?_⟩
      · rw [Metric.mem_ball, ← ψ.dist_eq, ← hconj q, ← hconj x]
        exact hfx'
      · simp only [Function.comp_apply, ← hconj x, hgfx', φ.symm_apply_apply]
    · intro y hy
      have hψy : ψ y ∈ Metric.ball (f (φ q)) ε := by
        rw [Metric.mem_ball, hconj q, ψ.dist_eq]
        exact Metric.mem_ball.mp hy
      obtain ⟨hgψU', hfgψ⟩ := hgf' (ψ y) hψy
      refine ⟨?_, ?_⟩
      · simp only [Set.mem_preimage, Function.comp_apply, φ.apply_symm_apply]
        exact hgψU'
      · apply ψ.injective
        rw [← hconj]
        simp only [Function.comp_apply, φ.apply_symm_apply, hfgψ]
  · have hEmpty : IsEmpty X := ⟨fun q ↦ by
      obtain ⟨φ, _, hφq, _⟩ := heq q
      exact hKne ⟨φ q, hφq⟩⟩
    exact ⟨1, one_pos, hf, fun q ↦ hEmpty.elim q⟩

/-! ### 2. Path-Based Simple Connectedness, Lifting, and Bijectivity -/

/-- A topological space `M` is path-simply connected if it is path-connected and every loop
`γ : Path m m` is homotopic relative to its endpoints to the constant loop at `m`. -/
@[expose] def IsSimplyConnectedPath (M : Type*) [TopologicalSpace M] : Prop :=
  PathConnectedSpace M ∧
    ∀ (m : M) (γ : Path m m),
      ∃ H : C(unitInterval × unitInterval, M),
        (∀ t, H (0, t) = γ t) ∧ (∀ t, H (1, t) = m) ∧
        (∀ s, H (s, 0) = m) ∧ (∀ s, H (s, 1) = m)

/-- A path-simply connected space is path-connected. -/
theorem IsSimplyConnectedPath.pathConnectedSpace {M : Type*} [TopologicalSpace M]
    (hM : IsSimplyConnectedPath M) : PathConnectedSpace M :=
  hM.1

/-- Every loop in a path-simply connected space is path-homotopic (`Path.Homotopic`) to the
constant loop at its basepoint. -/
theorem IsSimplyConnectedPath.loop_homotopic_refl {M : Type*} [TopologicalSpace M]
    (hM : IsSimplyConnectedPath M) {m : M} (γ : Path m m) :
    γ.Homotopic (Path.refl m) := by
  obtain ⟨H, h0, h1, hs0, hs1⟩ := hM.2 m γ
  exact ⟨{
    toFun := H
    continuous_toFun := H.continuous
    map_zero_left := h0
    map_one_left := h1
    prop' := fun s t ht ↦ by
      rcases ht with rfl | rfl
      · exact (hs0 s).trans γ.source.symm
      · exact (hs1 s).trans γ.target.symm }⟩

/-- Path-based simple connectedness is equivalent to path-connectedness together with loop
null-homotopy in terms of `Path.Homotopic`. -/
theorem isSimplyConnectedPath_iff_forall_loop_homotopic {M : Type*} [TopologicalSpace M] :
    IsSimplyConnectedPath M ↔
      PathConnectedSpace M ∧ ∀ (m : M) (γ : Path m m), γ.Homotopic (Path.refl m) := by
  refine ⟨fun hM ↦ ⟨hM.1, fun _ γ ↦ hM.loop_homotopic_refl γ⟩,
    fun ⟨hpc, hloops⟩ ↦ ⟨hpc, fun m γ ↦ ?_⟩⟩
  obtain ⟨H⟩ := hloops m γ
  exact ⟨H.toContinuousMap, H.map_zero_left, H.map_one_left,
    fun s ↦ (H.prop' s 0 (by simp)).trans γ.source,
    fun s ↦ (H.prop' s 1 (by simp)).trans γ.target⟩

/-- Path-based simple connectedness is equivalent to Mathlib's `SimplyConnectedSpace`. -/
theorem isSimplyConnectedPath_iff_simplyConnectedSpace {M : Type*} [TopologicalSpace M] :
    IsSimplyConnectedPath M ↔ SimplyConnectedSpace M :=
  isSimplyConnectedPath_iff_forall_loop_homotopic.trans
    simply_connected_iff_loops_nullhomotopic.symm

/-- A path-simply connected space is simply connected (`SimplyConnectedSpace`). -/
theorem IsSimplyConnectedPath.simplyConnectedSpace {M : Type*} [TopologicalSpace M]
    (hM : IsSimplyConnectedPath M) : SimplyConnectedSpace M :=
  isSimplyConnectedPath_iff_simplyConnectedSpace.mp hM

/-- Every `SimplyConnectedSpace` is path-simply connected. -/
theorem isSimplyConnectedPath_of_simplyConnectedSpace (M : Type*) [TopologicalSpace M]
    [SimplyConnectedSpace M] : IsSimplyConnectedPath M :=
  isSimplyConnectedPath_iff_simplyConnectedSpace.mpr ‹SimplyConnectedSpace M›

/-- Every nonempty subsingleton topological space is path-simply connected. -/
@[simp] theorem isSimplyConnectedPath_subsingleton (M : Type*) [TopologicalSpace M]
    [Nonempty M] [Subsingleton M] : IsSimplyConnectedPath M :=
  ⟨⟨‹Nonempty M›, fun x y ↦ (Subsingleton.elim x y) ▸ Joined.refl x⟩,
    fun m _ ↦ ⟨⟨fun _ ↦ m, continuous_const⟩, fun _ ↦ Subsingleton.elim _ _,
      fun _ ↦ rfl, fun _ ↦ rfl, fun _ ↦ rfl⟩⟩

/-- The empty space is not path-simply connected. -/
theorem not_isSimplyConnectedPath_empty : ¬ IsSimplyConnectedPath Empty :=
  fun h ↦ h.1.nonempty.elim Empty.elim

/-- The discrete two-point space `Bool` is not path-simply connected. -/
theorem not_isSimplyConnectedPath_bool : ¬ IsSimplyConnectedPath Bool := by
  intro h
  have hpc : PathConnectedSpace Bool := h.1
  have hconn : ConnectedSpace Bool := PathConnectedSpace.connectedSpace
  have huniv : ({false} : Set Bool) = Set.univ :=
    IsClopen.eq_univ ⟨isClosed_discrete _, isOpen_discrete _⟩ ⟨false, rfl⟩
  have hmem : true ∈ ({false} : Set Bool) := huniv ▸ Set.mem_univ true
  exact Bool.false_ne_true hmem.symm

/-- Path-based simple connectedness is invariant under homeomorphisms. -/
theorem IsSimplyConnectedPath.homeomorph {M N : Type*} [TopologicalSpace M]
    [TopologicalSpace N] (hM : IsSimplyConnectedPath M) (e : M ≃ₜ N) :
    IsSimplyConnectedPath N := by
  have : PathConnectedSpace M := hM.1
  refine ⟨e.pathConnectedSpace, fun n γ ↦ ?_⟩
  let m : M := e.symm n
  let γM : Path m m :=
    ⟨⟨fun t ↦ e.symm (γ t), e.symm.continuous.comp γ.continuous⟩, by simp [m], by simp [m]⟩
  obtain ⟨HM, h0, h1, hs0, hs1⟩ := hM.2 m γM
  refine ⟨⟨fun p ↦ e (HM p), e.continuous.comp HM.continuous⟩, ?_, ?_, ?_, ?_⟩
  · intro t; simp [h0 t, γM]
  · intro t; simp [h1 t, m]
  · intro s; simp [hs0 s, m]
  · intro s; simp [hs1 s, m]

/-- Uniqueness of continuous lifts from a connected space into a Hausdorff space under a
uniform local homeomorphism. -/
theorem lift_eq_of_eq_at {C X M : Type*} [TopologicalSpace C] [ConnectedSpace C]
    [TopologicalSpace X] [T2Space X] [MetricSpace M] {f : X → M} {ε : ℝ}
    (hf : IsUniformLocalHomeomorph f ε) {γ₁ γ₂ : C → X}
    (hγ₁ : Continuous γ₁) (hγ₂ : Continuous γ₂)
    (hcomp : ∀ c : C, f (γ₁ c) = f (γ₂ c)) {c₀ : C} (hc₀ : γ₁ c₀ = γ₂ c₀) :
    γ₁ = γ₂ := by
  let S : Set C := {c : C | γ₁ c = γ₂ c}
  have hS_closed : IsClosed S := isClosed_eq hγ₁ hγ₂
  have hS_open : IsOpen S := by
    rw [isOpen_iff_forall_mem_open]
    intro c hc
    obtain ⟨_, U, g, hU, hcU, _, _, hfg, _⟩ := hf.2.2 (γ₁ c)
    refine ⟨γ₁ ⁻¹' U ∩ γ₂ ⁻¹' U, ?_,
      (hU.preimage hγ₁).inter (hU.preimage hγ₂), hcU,
      show γ₂ c ∈ U from (hc : γ₁ c = γ₂ c) ▸ hcU⟩
    intro c' hc'
    change γ₁ c' = γ₂ c'
    calc
      γ₁ c' = g (f (γ₁ c')) := (hfg (γ₁ c') hc'.1).2.symm
      _ = g (f (γ₂ c')) := by rw [hcomp c']
      _ = γ₂ c' := (hfg (γ₂ c') hc'.2).2
  have hS_univ : S = Set.univ := IsClopen.eq_univ ⟨hS_closed, hS_open⟩ ⟨c₀, hc₀⟩
  exact funext fun c ↦ by
    change c ∈ S
    rw [hS_univ]
    trivial

private lemma continuous_if_le_of_continuousOn {α β : Type*} [TopologicalSpace α]
    [TopologicalSpace β] {f g : α → β} {a b : α → ℝ}
    (ha : Continuous a) (hb : Continuous b)
    (hf : ContinuousOn f {x | a x ≤ b x}) (hg : ContinuousOn g {x | b x ≤ a x})
    (hfg : ∀ x, a x = b x → f x = g x) :
    Continuous (fun x ↦ if a x ≤ b x then f x else g x) := by
  rw [continuous_iff_isClosed]
  intro s hs
  let φ : α → β := fun x ↦ if a x ≤ b x then f x else g x
  have hpre : φ ⁻¹' s = ({x | a x ≤ b x} ∩ f ⁻¹' s) ∪ ({x | b x ≤ a x} ∩ g ⁻¹' s) := by
    ext x
    simp only [Set.mem_preimage, Set.mem_union, Set.mem_inter_iff, Set.mem_ofPred_eq, φ]
    by_cases h : a x ≤ b x
    · simp only [h, ↓reduceIte, true_and]
      constructor
      · intro hx; exact Or.inl hx
      · rintro (hx | ⟨hba, hxg⟩)
        · exact hx
        · rwa [hfg x (le_antisymm h hba)]
    · have hba : b x ≤ a x := le_of_not_ge h
      simp only [h, ↓reduceIte, false_and, false_or, hba, true_and]
  rw [hpre]
  exact (hf.preimage_isClosed_of_isClosed (isClosed_le ha hb) hs).union
    (hg.preimage_isClosed_of_isClosed (isClosed_le hb ha) hs)

private def clampUnit (r : ℝ) (hr0 : 0 ≤ r) (t : I) : I :=
  ⟨min (t : ℝ) r, le_min t.property.1 hr0, min_le_of_left_le t.property.2⟩

private lemma continuous_clampUnit {r : ℝ} (hr0 : 0 ≤ r) :
    Continuous (clampUnit r hr0) :=
  Continuous.subtype_mk (continuous_subtypeVal.min continuous_const) _

/-- Path lifting for uniform local homeomorphisms: every continuous path `γ : unitInterval → M`
with initial point `f p₀ = γ 0` admits a continuous lift `gammaLift : unitInterval → X` starting
at `p₀`. -/
theorem exists_path_lift {X M : Type*} [TopologicalSpace X] [MetricSpace M]
    {f : X → M} {ε : ℝ} (hf : IsUniformLocalHomeomorph f ε)
    {γ : unitInterval → M} (hγ : Continuous γ) {p₀ : X} (hp₀ : f p₀ = γ 0) :
    ∃ gammaLift : unitInterval → X,
      Continuous gammaLift ∧ gammaLift 0 = p₀ ∧ ∀ t : unitInterval, f (gammaLift t) = γ t := by
  have huc : UniformContinuous γ := CompactSpace.uniformContinuous_of_continuous hγ
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.uniformContinuous_iff.mp huc ε hf.1
  obtain ⟨N₀, hN₀⟩ := exists_nat_one_div_lt hδ_pos
  let N : ℕ := N₀ + 1
  have hN_pos : (0 : ℝ) < N := by positivity
  have hN_inv : (1 : ℝ) / N < δ := by simpa [N] using hN₀
  have hstep : ∀ k : ℕ, k ≤ N →
      ∃ η : I → X, Continuous η ∧ η 0 = p₀ ∧
        ∀ t : I, f (η t) = γ (clampUnit ((k : ℝ) / N) (by positivity) t) := by
    intro k hk
    induction k with
    | zero =>
      refine ⟨fun _ ↦ p₀, continuous_const, rfl, fun t ↦ ?_⟩
      have h0 : clampUnit ((0 : ℕ) / (N : ℝ)) (by positivity) t = 0 := by
        apply Subtype.ext
        simp [clampUnit, t.property.1]
      rw [h0, hp₀]
    | succ k ih =>
      have hk_le : k ≤ N := Nat.le_of_succ_le hk
      obtain ⟨η, hη_cont, hη0, hη_lift⟩ := ih hk_le
      have hk0 : (0 : ℝ) ≤ (k : ℝ) / N := by positivity
      have hk1 : (k : ℝ) / N ≤ 1 := (div_le_one hN_pos).mpr (by exact_mod_cast hk_le)
      have hk10 : (0 : ℝ) ≤ ((k + 1 : ℕ) : ℝ) / N := by positivity
      let tk : I := ⟨(k : ℝ) / N, hk0, hk1⟩
      let pk : X := η tk
      have hfpk : f pk = γ tk := by
        have h := hη_lift tk
        have htk : clampUnit ((k : ℝ) / N) hk0 tk = tk := by
          apply Subtype.ext
          simp [clampUnit, tk]
        rwa [htk] at h
      obtain ⟨_, U, g, _, hpkU, _, hg_cont, hfg, hgf⟩ := hf.2.2 pk
      let φ : I → I := clampUnit (((k + 1 : ℕ) : ℝ) / N) hk10
      have hφ_cont : Continuous φ := continuous_clampUnit hk10
      have hball : ∀ t : I, (k : ℝ) / N ≤ (t : ℝ) → γ (φ t) ∈ Metric.ball (f pk) ε := by
        intro t ht
        rw [Metric.mem_ball, hfpk]
        apply hδ
        rw [Subtype.dist_eq, Real.dist_eq, abs_lt]
        have hφ_ge : (k : ℝ) / N ≤ (φ t : ℝ) :=
          le_min ht (div_le_div_of_nonneg_right (by norm_cast; omega) hN_pos.le)
        have hφ_le : (φ t : ℝ) ≤ ((k + 1 : ℕ) : ℝ) / N := min_le_right _ _
        have hsub : (φ t : ℝ) - (tk : ℝ) ≤ 1 / (N : ℝ) := by
          have : ((k + 1 : ℕ) : ℝ) / N - (k : ℝ) / N = 1 / N := by push_cast; ring
          linarith [show (tk : ℝ) = (k : ℝ) / N from rfl]
        constructor <;> linarith [show (tk : ℝ) = (k : ℝ) / N from rfl, hN_inv]
      let η' : I → X := fun t ↦ if (t : ℝ) ≤ (k : ℝ) / N then η t else g (γ (φ t))
      have hη'_cont : Continuous η' := by
        refine continuous_if_le_of_continuousOn continuous_subtypeVal continuous_const
          hη_cont.continuousOn ?_ ?_
        · exact hg_cont.comp (hγ.comp hφ_cont).continuousOn fun t ht ↦ hball t ht
        · intro t ht
          have hle : (t : ℝ) ≤ ((k + 1 : ℕ) : ℝ) / N := by
            have hk_lt : (k : ℝ) / N ≤ ((k + 1 : ℕ) : ℝ) / N :=
              div_le_div_of_nonneg_right (by norm_cast; omega) hN_pos.le
            linarith
          have htk : φ t = tk := by
            apply Subtype.ext
            change min (t : ℝ) (((k + 1 : ℕ) : ℝ) / N) = (k : ℝ) / N
            rw [min_eq_left hle, ht]
          have htk2 : t = tk := Subtype.ext ht
          rw [htk, ← hfpk, htk2]
          exact (hfg pk hpkU).2.symm
      refine ⟨η', hη'_cont, ?_, ?_⟩
      · have h0 : (0 : ℝ) ≤ (k : ℝ) / N := hk0
        simp [η', h0, hη0]
      · intro t
        dsimp [η']
        split_ifs with ht
        · rw [hη_lift t]
          congr 1
          apply Subtype.ext
          have hle : (t : ℝ) ≤ ((k + 1 : ℕ) : ℝ) / N := by
            have hk_lt : (k : ℝ) / N ≤ ((k + 1 : ℕ) : ℝ) / N :=
              div_le_div_of_nonneg_right (by norm_cast; omega) hN_pos.le
            linarith
          change min (t : ℝ) ((k : ℝ) / N) = min (t : ℝ) (((k + 1 : ℕ) : ℝ) / N)
          rw [min_eq_left ht, min_eq_left hle]
        · exact (hgf (γ (φ t)) (hball t (le_of_not_ge ht))).2
  obtain ⟨gammaLift, hgammaLift_cont, hgammaLift0, hgammaLift_lift⟩ := hstep N le_rfl
  refine ⟨gammaLift, hgammaLift_cont, hgammaLift0, fun t ↦ ?_⟩
  have hN1 : clampUnit ((N : ℝ) / N) (by positivity) t = t := by
    apply Subtype.ext
    change min (t : ℝ) ((N : ℝ) / N) = (t : ℝ)
    rw [div_self hN_pos.ne', min_eq_left t.property.2]
  have h := hgammaLift_lift t
  rwa [hN1] at h

/-- Homotopy invariance of lifted endpoints under a uniform local homeomorphism into a Hausdorff
space: if `γ₀` and `γ₁` lift `H (0, ·)` and `H (1, ·)` starting at the same point `p₀`, where
`H` is a homotopy with fixed endpoints `m₀` and `m₁`, then `γ₀ 1 = γ₁ 1`. -/
theorem lift_endpoint_eq_of_homotopy {X M : Type*} [TopologicalSpace X] [T2Space X]
    [MetricSpace M] {f : X → M} {ε : ℝ} (hf : IsUniformLocalHomeomorph f ε)
    {m₀ m₁ : M} {p₀ : X} (hp₀ : f p₀ = m₀)
    (H : C(unitInterval × unitInterval, M))
    (hH0 : ∀ s : unitInterval, H (s, 0) = m₀)
    (hH1 : ∀ s : unitInterval, H (s, 1) = m₁)
    {γ₀ γ₁ : unitInterval → X} (hγ₀ : Continuous γ₀) (hγ₁ : Continuous γ₁)
    (hγ₀0 : γ₀ 0 = p₀) (hγ₁0 : γ₁ 0 = p₀)
    (hγ₀_lift : ∀ t : unitInterval, f (γ₀ t) = H (0, t))
    (hγ₁_lift : ∀ t : unitInterval, f (γ₁ t) = H (1, t)) :
    γ₀ 1 = γ₁ 1 := by
  classical
  have hH_s : ∀ s : I,
      ∃ η : I → X, Continuous η ∧ η 0 = p₀ ∧ ∀ t : I, f (η t) = H (s, t) :=
    fun s ↦ exists_path_lift hf (H.continuous.comp (continuous_const.prodMk continuous_id))
      (hp₀.trans (hH0 s).symm)
  let lift : I → I → X := fun s ↦ (hH_s s).choose
  have hlift_cont : ∀ s : I, Continuous (lift s) := fun s ↦ (hH_s s).choose_spec.1
  have hlift0 : ∀ s : I, lift s 0 = p₀ := fun s ↦ (hH_s s).choose_spec.2.1
  have hlift_eq : ∀ s t : I, f (lift s t) = H (s, t) := fun s ↦ (hH_s s).choose_spec.2.2
  let Φ : I → X := fun s ↦ lift s 1
  have hγ₀_eq : γ₀ = lift 0 :=
    lift_eq_of_eq_at hf hγ₀ (hlift_cont 0) (fun t ↦ (hγ₀_lift t).trans (hlift_eq 0 t).symm)
      (hγ₀0.trans (hlift0 0).symm)
  have hγ₁_eq : γ₁ = lift 1 :=
    lift_eq_of_eq_at hf hγ₁ (hlift_cont 1) (fun t ↦ (hγ₁_lift t).trans (hlift_eq 1 t).symm)
      (hγ₁0.trans (hlift0 1).symm)
  have hΦ_loc : ∀ s₀ : I, ∃ δ : ℝ, 0 < δ ∧ ∀ s : I, dist s s₀ < δ → Φ s = Φ s₀ := by
    intro s₀
    let η : I → X := lift s₀
    have huc : UniformContinuous H := CompactSpace.uniformContinuous_of_continuous H.continuous
    obtain ⟨δ, hδ_pos, hδ⟩ := Metric.uniformContinuous_iff.mp huc ε hf.1
    obtain ⟨N₀, hN₀⟩ := exists_nat_one_div_lt hδ_pos
    let N : ℕ := N₀ + 1
    have hN_pos : (0 : ℝ) < N := by positivity
    have hN_inv : (1 : ℝ) / N < δ := by simpa [N] using hN₀
    let tk : ∀ k : ℕ, k ≤ N → I := fun k hk ↦
      ⟨(k : ℝ) / N, by positivity, (div_le_one hN_pos).mpr (by exact_mod_cast hk)⟩
    have hchart : ∀ (k : ℕ) (hk : k ≤ N),
        ∃ U : Set X, ∃ g : M → X, IsOpen U ∧ η (tk k hk) ∈ U ∧
          ContinuousOn g (Metric.ball (f (η (tk k hk))) ε) ∧
          (∀ x ∈ U, f x ∈ Metric.ball (f (η (tk k hk))) ε ∧ g (f x) = x) ∧
          (∀ y ∈ Metric.ball (f (η (tk k hk))) ε, g y ∈ U ∧ f (g y) = y) := by
      intro k hk
      obtain ⟨_, U, g, hU, hmem, _, hg, hfg, hgf⟩ := hf.2.2 (η (tk k hk))
      exact ⟨U, g, hU, hmem, hg, hfg, hgf⟩
    let U : ∀ k : ℕ, k ≤ N → Set X := fun k hk ↦ (hchart k hk).choose
    let g : ∀ k : ℕ, k ≤ N → M → X := fun k hk ↦ (hchart k hk).choose_spec.choose
    have hspec : ∀ k (hk : k ≤ N), IsOpen (U k hk) ∧ η (tk k hk) ∈ U k hk ∧
        ContinuousOn (g k hk) (Metric.ball (f (η (tk k hk))) ε) ∧
        (∀ x ∈ U k hk, f x ∈ Metric.ball (f (η (tk k hk))) ε ∧ g k hk (f x) = x) ∧
        (∀ y ∈ Metric.ball (f (η (tk k hk))) ε, g k hk y ∈ U k hk ∧ f (g k hk y) = y) :=
      fun k hk ↦ (hchart k hk).choose_spec.choose_spec
    have hseg : ∀ k (hk : k + 1 ≤ N) (s : I), dist s s₀ < (1 : ℝ) / N →
        ∀ (γ : I → X), Continuous γ → (∀ t, f (γ t) = H (s, t)) →
        γ (tk k (Nat.le_of_succ_le hk)) ∈ U k (Nat.le_of_succ_le hk) →
        γ (tk (k + 1) hk) = g k (Nat.le_of_succ_le hk) (H (s, tk (k + 1) hk)) := by
      intro k hk s hs γ hγ_cont hγ_lift hγ_mem
      let hk_le : k ≤ N := Nat.le_of_succ_le hk
      let τ : I → I := fun u ↦
        ⟨((k : ℝ) + (u : ℝ)) / N,
          div_nonneg (add_nonneg (Nat.cast_nonneg k) u.property.1) hN_pos.le, by
          rw [div_le_one hN_pos]
          have : (k : ℝ) + 1 ≤ N := by exact_mod_cast hk
          linarith [u.property.2]⟩
      have hτ_cont : Continuous τ :=
        Continuous.subtype_mk
          ((continuous_const.add continuous_subtypeVal).div_const (N : ℝ)) _
      have hball : ∀ u : I, H (s, τ u) ∈ Metric.ball (f (η (tk k hk_le))) ε := by
        intro u
        rw [Metric.mem_ball, hlift_eq s₀ (tk k hk_le)]
        apply hδ
        rw [Prod.dist_eq, max_lt_iff]
        refine ⟨hs.trans hN_inv, ?_⟩
        rw [Subtype.dist_eq, Real.dist_eq]
        have hdiff : (τ u : ℝ) - (tk k hk_le : ℝ) = (u : ℝ) / N := by
          change ((k : ℝ) + (u : ℝ)) / N - (k : ℝ) / N = (u : ℝ) / N
          ring
        rw [hdiff, abs_of_nonneg (div_nonneg u.property.1 hN_pos.le)]
        calc
          (u : ℝ) / N ≤ 1 / N := div_le_div_of_nonneg_right u.property.2 hN_pos.le
          _ < δ := hN_inv
      let ψ : I → X := fun u ↦ g k hk_le (H (s, τ u))
      have hψ_cont : Continuous ψ :=
        continuousOn_univ.mp ((hspec k hk_le).2.2.1.comp
          (H.continuous.comp (continuous_const.prodMk hτ_cont)).continuousOn
          fun u _ ↦ hball u)
      have hτ0 : τ 0 = tk k hk_le := by
        apply Subtype.ext
        change ((k : ℝ) + (0 : ℝ)) / N = (k : ℝ) / N
        ring
      have hτ1 : τ 1 = tk (k + 1) hk := by
        apply Subtype.ext
        change ((k : ℝ) + (1 : ℝ)) / N = ((k + 1 : ℕ) : ℝ) / N
        push_cast; ring
      have heq_comp : ∀ u : I, f (γ (τ u)) = f (ψ u) := by
        intro u
        rw [hγ_lift (τ u)]
        exact ((hspec k hk_le).2.2.2.2 (H (s, τ u)) (hball u)).2.symm
      have heq0 : γ (τ 0) = ψ 0 := by
        rw [hτ0]
        dsimp [ψ]
        rw [hτ0, ← hγ_lift (tk k hk_le)]
        exact ((hspec k hk_le).2.2.2.1 (γ (tk k hk_le)) hγ_mem).2.symm
      have hfun := lift_eq_of_eq_at hf (hγ_cont.comp hτ_cont) hψ_cont heq_comp heq0
      simpa [ψ, hτ1] using congrFun hfun 1
    have hη_seg : ∀ k (hk : k + 1 ≤ N),
        g k (Nat.le_of_succ_le hk) (H (s₀, tk (k + 1) hk)) = η (tk (k + 1) hk) := by
      intro k hk
      exact (hseg k hk s₀ (by simpa using div_pos one_pos hN_pos) η (hlift_cont s₀)
        (hlift_eq s₀) (hspec k (Nat.le_of_succ_le hk)).2.1).symm
    have hnhds : ∀ k (hk : k + 1 ≤ N),
        {s : I | g k (Nat.le_of_succ_le hk) (H (s, tk (k + 1) hk)) ∈ U (k + 1) hk} ∈ 𝓝 s₀ := by
      intro k hk
      let hk_le : k ≤ N := Nat.le_of_succ_le hk
      have hH_mem : H (s₀, tk (k + 1) hk) ∈ Metric.ball (f (η (tk k hk_le))) ε := by
        rw [Metric.mem_ball, hlift_eq s₀ (tk k hk_le)]
        apply hδ
        rw [Prod.dist_eq, max_lt_iff]
        refine ⟨by simpa using hδ_pos, ?_⟩
        rw [Subtype.dist_eq, Real.dist_eq]
        have hdiff : (tk (k + 1) hk : ℝ) - (tk k hk_le : ℝ) = 1 / N := by
          change ((k + 1 : ℕ) : ℝ) / N - (k : ℝ) / N = 1 / N
          push_cast; ring
        rw [hdiff, abs_of_nonneg (by positivity)]
        exact hN_inv
      have hg_at : ContinuousAt (g k hk_le) (H (s₀, tk (k + 1) hk)) :=
        (hspec k hk_le).2.2.1.continuousAt (Metric.isOpen_ball.mem_nhds hH_mem)
      have hH_at : ContinuousAt (fun s : I ↦ H (s, tk (k + 1) hk)) s₀ :=
        H.continuous.continuousAt.comp (continuousAt_id.prodMk continuousAt_const)
      have hcomp_at : ContinuousAt (fun s : I ↦ g k hk_le (H (s, tk (k + 1) hk))) s₀ :=
        ContinuousAt.comp (f := fun s : I ↦ H (s, tk (k + 1) hk)) hg_at hH_at
      have hopen_mem : U (k + 1) hk ∈ 𝓝 (g k hk_le (H (s₀, tk (k + 1) hk))) := by
        rw [hη_seg k hk]
        exact (hspec (k + 1) hk).1.mem_nhds (hspec (k + 1) hk).2.1
      exact hcomp_at.preimage_mem_nhds hopen_mem
    have hall : {s : I | dist s s₀ < (1 : ℝ) / N ∧
        ∀ k (hk : k + 1 ≤ N),
          g k (Nat.le_of_succ_le hk) (H (s, tk (k + 1) hk)) ∈ U (k + 1) hk} ∈ 𝓝 s₀ := by
      have hfin : (∀ᶠ s in 𝓝 s₀, ∀ k ∈ Finset.range N,
          ∀ hk : k + 1 ≤ N,
            g k (Nat.le_of_succ_le hk) (H (s, tk (k + 1) hk)) ∈ U (k + 1) hk) := by
        rw [Filter.eventually_all_finset]
        intro k _
        by_cases hk : k + 1 ≤ N
        · filter_upwards [hnhds k hk] with s hs _ using hs
        · exact Filter.Eventually.of_forall fun _ hk' ↦ (hk hk').elim
      filter_upwards [Metric.ball_mem_nhds s₀ (div_pos one_pos hN_pos), hfin] with s hs1 hs2
      exact ⟨Metric.mem_ball.mp hs1, fun k hk ↦
        hs2 k (Finset.mem_range.mpr (Nat.lt_of_succ_le hk)) hk⟩
    obtain ⟨δs, hδs_pos, hδs⟩ := Metric.mem_nhds_iff.mp hall
    refine ⟨δs, hδs_pos, fun s hs ↦ ?_⟩
    obtain ⟨hs_dist, hs_mem⟩ := hδs (Metric.mem_ball.mpr hs)
    have hind : ∀ k (hk : k ≤ N), lift s (tk k hk) ∈ U k hk := by
      intro k
      induction k with
      | zero =>
        intro hk
        have h0 : tk 0 hk = 0 := Subtype.ext (by simp [tk])
        have hη0 : η (tk 0 hk) = p₀ := by
          rw [h0]
          exact hlift0 s₀
        rw [h0, hlift0 s, ← hη0]
        exact (hspec 0 hk).2.1
      | succ k ih =>
        intro hk
        have h_eq := hseg k hk s hs_dist (lift s) (hlift_cont s) (hlift_eq s)
          (ih (Nat.le_of_succ_le hk))
        rw [h_eq]
        exact hs_mem k hk
    have hN_mem : lift s (tk N le_rfl) ∈ U N le_rfl := hind N le_rfl
    have htkN : tk N le_rfl = 1 := by
      apply Subtype.ext
      change (N : ℝ) / N = 1
      exact div_self hN_pos.ne'
    have hf_eq : f (lift s 1) = f (η 1) := by
      rw [hlift_eq s 1, hlift_eq s₀ 1, hH1 s, hH1 s₀]
    rw [htkN] at hN_mem
    have hη_mem : η 1 ∈ U N le_rfl := by simpa [htkN] using (hspec N le_rfl).2.1
    have hg_s : g N le_rfl (f (lift s 1)) = lift s 1 := ((hspec N le_rfl).2.2.2.1 _ hN_mem).2
    have hg_η : g N le_rfl (f (η 1)) = η 1 := ((hspec N le_rfl).2.2.2.1 _ hη_mem).2
    calc
      Φ s = lift s 1 := rfl
      _ = g N le_rfl (f (lift s 1)) := hg_s.symm
      _ = g N le_rfl (f (η 1)) := by rw [hf_eq]
      _ = η 1 := hg_η
      _ = Φ s₀ := rfl
  let S : Set I := {s : I | Φ s = Φ 0}
  have hS_open : IsOpen S := by
    rw [isOpen_iff_forall_mem_open]
    intro s₀ hs₀
    obtain ⟨δ, hδ_pos, hδ⟩ := hΦ_loc s₀
    refine ⟨Metric.ball s₀ δ, fun s hs ↦ ?_, Metric.isOpen_ball, Metric.mem_ball_self hδ_pos⟩
    exact (hδ s (Metric.mem_ball.mp hs)).trans hs₀
  have hS_closed : IsClosed S := by
    rw [← isOpen_compl_iff, isOpen_iff_forall_mem_open]
    intro s₀ hs₀
    obtain ⟨δ, hδ_pos, hδ⟩ := hΦ_loc s₀
    refine ⟨Metric.ball s₀ δ, fun s hs hΦs ↦ ?_, Metric.isOpen_ball, Metric.mem_ball_self hδ_pos⟩
    exact hs₀ ((hδ s (Metric.mem_ball.mp hs)).symm.trans hΦs)
  have hS_univ : S = Set.univ := IsClopen.eq_univ ⟨hS_closed, hS_open⟩ ⟨0, rfl⟩
  have h01 : Φ 0 = Φ 1 := by
    have h1 : (1 : I) ∈ S := by rw [hS_univ]; trivial
    exact h1.symm
  calc
    γ₀ 1 = lift 0 1 := by rw [hγ₀_eq]
    _ = Φ 0 := rfl
    _ = Φ 1 := h01
    _ = lift 1 1 := rfl
    _ = γ₁ 1 := by rw [hγ₁_eq]

/-- Global bijectivity criterion: a uniform local homeomorphism from a path-connected
Hausdorff space into a path-simply-connected metric space is a bijection. -/
theorem bijective_of_isUniformLocalHomeomorph {X M : Type*} [TopologicalSpace X] [T2Space X]
    [PathConnectedSpace X] [MetricSpace M]
    {f : X → M} {ε : ℝ} (hf : IsUniformLocalHomeomorph f ε)
    (hsc : IsSimplyConnectedPath M) : Function.Bijective f := by
  have : PathConnectedSpace M := hsc.1
  refine ⟨fun p₁ p₂ hp ↦ ?_, fun m ↦ ?_⟩
  · let α : Path p₁ p₂ := PathConnectedSpace.somePath p₁ p₂
    let γ : Path (f p₁) (f p₁) :=
      ⟨⟨fun t ↦ f (α t), hf.2.1.comp α.continuous⟩, by simp, by simp [hp]⟩
    obtain ⟨H, hH_top, hH_bot, hH_left, hH_right⟩ := hsc.2 (f p₁) γ
    have h_end := lift_endpoint_eq_of_homotopy hf rfl H hH_left hH_right
      α.continuous continuous_const α.source rfl
      (fun t ↦ (hH_top t).symm) (fun t ↦ (hH_bot t).symm)
    rw [α.target] at h_end
    exact h_end.symm
  · obtain ⟨p₀⟩ := ‹PathConnectedSpace X›.nonempty
    let γ : Path (f p₀) m := PathConnectedSpace.somePath (f p₀) m
    obtain ⟨gammaLift, _, _, hgammaLift⟩ := exists_path_lift hf γ.continuous γ.source.symm
    exact ⟨gammaLift 1, by simpa [γ.target] using hgammaLift 1⟩

/-- Global bijectivity criterion for a uniform local homeomorphism into a simply connected
metric space (`SimplyConnectedSpace`). -/
theorem bijective_of_isUniformLocalHomeomorph_simplyConnected {X M : Type*}
    [TopologicalSpace X] [T2Space X] [PathConnectedSpace X] [MetricSpace M]
    [SimplyConnectedSpace M] {f : X → M} {ε : ℝ} (hf : IsUniformLocalHomeomorph f ε) :
    Function.Bijective f :=
  bijective_of_isUniformLocalHomeomorph hf (isSimplyConnectedPath_of_simplyConnectedSpace M)

/-! ### 3. Simple Connectedness of Real Normed Spaces and Spheres -/

/-- Every real normed space is path-simply connected via the straight-line homotopy. -/
theorem isSimplyConnectedPath_of_normedSpace (E : Type*) [NormedAddCommGroup E]
    [NormedSpace ℝ E] : IsSimplyConnectedPath E := by
  have hpc : PathConnectedSpace E :=
    ⟨⟨0⟩, fun x y ↦ ⟨⟨⟨fun t ↦ (1 - (t : ℝ)) • x + (t : ℝ) • y,
      ((continuous_const.sub continuous_subtypeVal).smul continuous_const).add
        (continuous_subtypeVal.smul continuous_const)⟩,
      by simp, by simp⟩⟩⟩
  refine ⟨hpc, fun m γ ↦ ?_⟩
  refine ⟨⟨fun p ↦ (1 - (p.1 : ℝ)) • γ p.2 + (p.1 : ℝ) • m, ?_⟩, ?_, ?_, ?_, ?_⟩
  · exact ((continuous_const.sub (continuous_subtypeVal.comp continuous_fst)).smul
      (γ.continuous.comp continuous_snd)).add
      ((continuous_subtypeVal.comp continuous_fst).smul continuous_const)
  · intro t
    simp
  · intro t
    simp
  · intro s
    simp [γ.source, ← add_smul]
  · intro s
    simp [γ.target, ← add_smul]

private lemma exists_piecewiseLinear_approx {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    (γ : I → W) (hγ : Continuous γ) {ε : ℝ} (hε : 0 < ε) :
    ∃ (N : ℕ) (hN : 0 < N) (L : I → W),
      Continuous L ∧ L 0 = γ 0 ∧ L 1 = γ 1 ∧
      (∀ t : I, ∃ j : Fin N,
        L t ∈ Submodule.span ℝ
          ({γ ⟨(j : ℝ) / N, by positivity,
              (div_le_one (Nat.cast_pos.mpr hN)).mpr (Nat.cast_le.mpr j.isLt.le)⟩,
            γ ⟨((j + 1 : ℕ) : ℝ) / N, by positivity,
              (div_le_one (Nat.cast_pos.mpr hN)).mpr (Nat.cast_le.mpr j.isLt)⟩} : Set W)) ∧
      (∀ t : I, ‖L t - γ t‖ < ε) := by
  have huc : UniformContinuous γ := CompactSpace.uniformContinuous_of_continuous hγ
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.uniformContinuous_iff.mp huc ε hε
  obtain ⟨N₀, hN₀⟩ := exists_nat_one_div_lt hδ_pos
  let N : ℕ := N₀ + 1
  have hN : 0 < N := Nat.succ_pos N₀
  have hN_pos : (0 : ℝ) < N := by positivity
  have hN_inv : (1 : ℝ) / N < δ := by simpa [N] using hN₀
  let pt : ∀ k : ℕ, k ≤ N → I := fun k hk ↦
    ⟨(k : ℝ) / N, by positivity, (div_le_one hN_pos).mpr (by exact_mod_cast hk)⟩
  have hstep : ∀ k : ℕ, (hk : k ≤ N) →
      ∃ L : I → W, Continuous L ∧ L 0 = γ 0 ∧
        (∀ t : I, (k : ℝ) / N ≤ (t : ℝ) → L t = γ (pt k hk)) ∧
        (∀ t : I, (t : ℝ) ≤ (k : ℝ) / N →
          (k = 0 → L t = γ 0) ∧
          (0 < k → ∃ j : Fin N, (j : ℕ) < k ∧
            (j : ℝ) / N ≤ (t : ℝ) ∧ (t : ℝ) ≤ ((j + 1 : ℕ) : ℝ) / N ∧
            L t = (1 - ((t : ℝ) * N - j)) • γ (pt j j.isLt.le) +
                  ((t : ℝ) * N - j) • γ (pt (j + 1) j.isLt))) := by
    intro k hk
    induction k with
    | zero =>
      refine ⟨fun _ ↦ γ 0, continuous_const, rfl, fun t _ ↦ ?_, fun t _ ↦ ?_⟩
      · have h0 : pt 0 hk = 0 := Subtype.ext (by simp [pt])
        rw [h0]
      · exact ⟨fun _ ↦ rfl, fun h ↦ (Nat.not_lt_zero 0 h).elim⟩
    | succ k ih =>
      have hk_le : k ≤ N := Nat.le_of_succ_le hk
      obtain ⟨L, hL_cont, hL0, hL_ge, hL_le⟩ := ih hk_le
      let seg : I → W := fun t ↦
        (1 - min 1 ((t : ℝ) * N - k)) • γ (pt k hk_le) +
          min 1 ((t : ℝ) * N - k) • γ (pt (k + 1) hk)
      have hseg_cont : Continuous seg :=
        ((continuous_const.sub (continuous_const.min
          ((continuous_subtypeVal.mul continuous_const).sub continuous_const))).smul
            continuous_const).add
          ((continuous_const.min
            ((continuous_subtypeVal.mul continuous_const).sub continuous_const)).smul
            continuous_const)
      let L' : I → W := fun t ↦ if (t : ℝ) ≤ (k : ℝ) / N then L t else seg t
      have hL'_cont : Continuous L' := by
        refine continuous_if_le_of_continuousOn continuous_subtypeVal continuous_const
          hL_cont.continuousOn hseg_cont.continuousOn ?_
        intro t ht
        rw [hL_ge t ht.symm.le]
        have harg : (t : ℝ) * N - k = 0 := by
          rw [ht]
          field_simp [hN_pos.ne']
          ring
        simp [seg, harg]
      refine ⟨L', hL'_cont, ?_, ?_, ?_⟩
      · have h0 : (0 : ℝ) ≤ (k : ℝ) / N := by positivity
        simp [L', h0, hL0]
      · intro t ht
        have hk_lt : (k : ℝ) / N < ((k + 1 : ℕ) : ℝ) / N :=
          div_lt_div_of_pos_right (by norm_cast; omega) hN_pos
        have hnot : ¬ (t : ℝ) ≤ (k : ℝ) / N := not_le.mpr (lt_of_lt_of_le hk_lt ht)
        have hge1 : 1 ≤ (t : ℝ) * N - k := by
          have : ((k + 1 : ℕ) : ℝ) / N ≤ (t : ℝ) := ht
          have hmul : ((k + 1 : ℕ) : ℝ) ≤ (t : ℝ) * N := (div_le_iff₀ hN_pos).mp this
          push_cast at hmul
          linarith
        simp [L', hnot, seg, min_eq_left hge1]
      · intro t ht
        refine ⟨fun h ↦ (Nat.succ_ne_zero k h).elim, fun _ ↦ ?_⟩
        by_cases hle : (t : ℝ) ≤ (k : ℝ) / N
        · simp only [L', hle, ↓reduceIte]
          rcases Nat.eq_zero_or_pos k with rfl | hk_pos
          · have ht0 : (t : ℝ) = 0 := le_antisymm (by simpa using hle) t.property.1
            refine ⟨⟨0, hk⟩, Nat.zero_lt_succ 0, by simp [ht0], ?_, ?_⟩
            · simp [ht0, hN_pos.le]
            · have h0 : pt 0 (Nat.le_of_lt hk) = 0 := Subtype.ext (by simp [pt])
              rw [(hL_le t hle).1 rfl, ht0, h0]
              simp
          · obtain ⟨j, hj_lt, hj1, hj2, hj3⟩ := (hL_le t hle).2 hk_pos
            exact ⟨j, Nat.lt_succ_of_lt hj_lt, hj1, hj2, hj3⟩
        · have hk_lt : (k : ℝ) / N < (t : ℝ) := lt_of_not_ge hle
          have hle1 : (t : ℝ) * N - k ≤ 1 := by
            have hmul : (t : ℝ) * N ≤ ((k + 1 : ℕ) : ℝ) := (le_div_iff₀ hN_pos).mp ht
            push_cast at hmul
            linarith
          refine ⟨⟨k, hk⟩, Nat.lt_succ_self k, hk_lt.le, ht, ?_⟩
          simp [L', hle, seg, min_eq_right hle1]
  obtain ⟨L, hL_cont, hL0, hL_ge, hL_le⟩ := hstep N le_rfl
  have hL1 : L 1 = γ 1 := by
    have hN1 : (N : ℝ) / N ≤ (1 : I) := by simp
    have hptN : pt N le_rfl = 1 :=
      Subtype.ext (by change (N : ℝ) / N = 1; exact div_self hN_pos.ne')
    rw [hL_ge 1 hN1, hptN]
  refine ⟨N, hN, L, hL_cont, hL0, hL1, ?_, ?_⟩
  · intro t
    obtain ⟨j, _, _, _, hj_eq⟩ := (hL_le t (by simpa [div_self hN_pos.ne'] using t.property.2)).2 hN
    refine ⟨j, ?_⟩
    rw [hj_eq]
    exact Submodule.add_mem _
      (Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_insert _ _)))
      (Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_insert_of_mem _ rfl)))
  · intro t
    obtain ⟨j, _, hj1, hj2, hj_eq⟩ :=
        (hL_le t (by simpa [div_self hN_pos.ne'] using t.property.2)).2 hN
    let u : ℝ := (t : ℝ) * N - j
    have hu0 : 0 ≤ u := by
      have hmul : (j : ℝ) ≤ (t : ℝ) * N := (div_le_iff₀ hN_pos).mp hj1
      linarith
    have hu1 : u ≤ 1 := by
      have hmul : (t : ℝ) * N ≤ ((j + 1 : ℕ) : ℝ) := (le_div_iff₀ hN_pos).mp hj2
      push_cast at hmul
      linarith
    have hd1 : dist (pt j j.isLt.le) t < δ := by
      rw [Subtype.dist_eq, Real.dist_eq]
      have hdiff : |(pt j j.isLt.le : ℝ) - (t : ℝ)| ≤ 1 / N := by
        rw [abs_le]
        have hstep1 : ((j + 1 : ℕ) : ℝ) / N - (j : ℝ) / N = 1 / N := by push_cast; ring
        change -(1 / N) ≤ (j : ℝ) / N - (t : ℝ) ∧ (j : ℝ) / N - (t : ℝ) ≤ 1 / N
        constructor <;> linarith
      exact lt_of_le_of_lt hdiff hN_inv
    have hd2 : dist (pt (j + 1) j.isLt) t < δ := by
      rw [Subtype.dist_eq, Real.dist_eq]
      have hdiff : |(pt (j + 1) j.isLt : ℝ) - (t : ℝ)| ≤ 1 / N := by
        rw [abs_le]
        have hstep1 : ((j + 1 : ℕ) : ℝ) / N - (j : ℝ) / N = 1 / N := by push_cast; ring
        change -(1 / N) ≤ ((j + 1 : ℕ) : ℝ) / N - (t : ℝ) ∧
          ((j + 1 : ℕ) : ℝ) / N - (t : ℝ) ≤ 1 / N
        constructor <;> linarith
      exact lt_of_le_of_lt hdiff hN_inv
    have hnorm1 : ‖γ (pt j j.isLt.le) - γ t‖ < ε := by
      simpa [dist_eq_norm] using hδ hd1
    have hnorm2 : ‖γ (pt (j + 1) j.isLt) - γ t‖ < ε := by
      simpa [dist_eq_norm] using hδ hd2
    have hdecomp : L t - γ t =
        (1 - u) • (γ (pt j j.isLt.le) - γ t) + u • (γ (pt (j + 1) j.isLt) - γ t) := by
      rw [hj_eq]
      dsimp only [u]
      module
    rw [hdecomp]
    calc
      ‖(1 - u) • (γ (pt j j.isLt.le) - γ t) + u • (γ (pt (j + 1) j.isLt) - γ t)‖
          ≤ ‖(1 - u) • (γ (pt j j.isLt.le) - γ t)‖ +
            ‖u • (γ (pt (j + 1) j.isLt) - γ t)‖ := norm_add_le _ _
      _ = (1 - u) * ‖γ (pt j j.isLt.le) - γ t‖ + u * ‖γ (pt (j + 1) j.isLt) - γ t‖ := by
        rw [norm_smul, norm_smul, Real.norm_of_nonneg (by linarith), Real.norm_of_nonneg hu0]
      _ < (1 - u) * ε + u * ε := by
        by_cases hu_eq : u = 0
        · simp [hu_eq, hnorm1]
        · have hu_pos : 0 < u := lt_of_le_of_ne hu0 (Ne.symm hu_eq)
          have h1 : (1 - u) * ‖γ (pt j j.isLt.le) - γ t‖ ≤ (1 - u) * ε :=
            mul_le_mul_of_nonneg_left hnorm1.le (by linarith)
          have h2 : u * ‖γ (pt (j + 1) j.isLt) - γ t‖ < u * ε :=
            mul_lt_mul_of_pos_left hnorm2 hu_pos
          linarith
      _ = ε := by ring

private def stereoProj {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    (q x : W) : W :=
  (1 - ⟪x, q⟫)⁻¹ • (x - ⟪x, q⟫ • q)

private def stereoInv {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    (q v : W) : W :=
  (‖v‖ ^ 2 + 1)⁻¹ • ((2 : ℝ) • v + (‖v‖ ^ 2 - 1) • q)

private lemma inner_lt_one_of_norm_eq_one_of_ne {W : Type*} [NormedAddCommGroup W]
    [InnerProductSpace ℝ W] {q x : W} (hq : ‖q‖ = 1) (hx : ‖x‖ = 1) (hxq : x ≠ q) :
    ⟪x, q⟫ < 1 := by
  have hpos : 0 < ‖x - q‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hxq))
  rw [norm_sub_sq_real, hx, hq] at hpos
  linarith

private lemma inner_stereoProj_eq_zero {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    {q : W} (hq : ‖q‖ = 1) (x : W) : ⟪stereoProj q x, q⟫ = 0 := by
  simp only [stereoProj, inner_smul_left, inner_sub_left, real_inner_self_eq_norm_sq, hq,
    one_pow, mul_one, sub_self, mul_zero, starRingEnd_apply, star_trivial]

private lemma norm_stereoInv_eq_one {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    {q v : W} (hq : ‖q‖ = 1) (hvq : ⟪v, q⟫ = 0) : ‖stereoInv q v‖ = 1 := by
  have hden : 0 < ‖v‖ ^ 2 + 1 := by positivity
  have hsq : ‖(2 : ℝ) • v + (‖v‖ ^ 2 - 1) • q‖ ^ 2 = (‖v‖ ^ 2 + 1) ^ 2 := by
    simp only [norm_add_sq_real, norm_smul, Real.norm_eq_abs, inner_smul_left, inner_smul_right,
      hvq, hq, mul_pow, sq_abs, starRingEnd_apply, star_trivial]
    ring
  have hnorm : ‖(2 : ℝ) • v + (‖v‖ ^ 2 - 1) • q‖ = ‖v‖ ^ 2 + 1 := by
    nlinarith [norm_nonneg ((2 : ℝ) • v + (‖v‖ ^ 2 - 1) • q)]
  simp only [stereoInv, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hden.le), hnorm]
  exact inv_mul_cancel₀ hden.ne'

private lemma stereoInv_stereoProj {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    {q x : W} (hq : ‖q‖ = 1) (hx : ‖x‖ = 1) (hxq : x ≠ q) :
    stereoInv q (stereoProj q x) = x := by
  set c : ℝ := ⟪x, q⟫
  have hc : 1 - c ≠ 0 := sub_ne_zero.mpr (inner_lt_one_of_norm_eq_one_of_ne hq hx hxq).ne'
  have hcq : ⟪x, q⟫ = c := rfl
  have hsub_sq : ‖x - c • q‖ ^ 2 = 1 - c ^ 2 := by
    rw [norm_sub_sq_real, norm_smul, Real.norm_eq_abs, inner_smul_right, hx, hq, hcq, mul_pow,
      sq_abs]
    ring
  have hproj_sq : ‖(1 - c)⁻¹ • (x - c • q)‖ ^ 2 = (1 + c) / (1 - c) := by
    rw [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, inv_pow, hsub_sq]
    field_simp [hc]
    ring
  simp only [stereoInv, stereoProj, hcq]
  rw [hproj_sq]
  have hden : (1 + c) / (1 - c) + 1 = 2 / (1 - c) := by field_simp [hc]; ring
  have hnum : (1 + c) / (1 - c) - 1 = 2 * c / (1 - c) := by field_simp [hc]; ring
  rw [hden, hnum]
  have h1 : (2 / (1 - c))⁻¹ * 2 * (1 - c)⁻¹ = 1 := by field_simp [hc]
  have h3 : (2 / (1 - c))⁻¹ * (2 * c / (1 - c)) = c := by field_simp [hc]
  simp only [smul_add, smul_sub, smul_smul, ← mul_assoc, h1, h3, one_smul, one_mul]
  abel

/-- Every unit sphere in a real inner product space of rank at least three
is path-simply connected. -/
theorem isSimplyConnectedPath_sphere_of_three_le_finrank (W : Type*) [NormedAddCommGroup W]
    [InnerProductSpace ℝ W] (hW : 3 ≤ Module.finrank ℝ W) :
    IsSimplyConnectedPath (Metric.sphere (0 : W) 1) := by
  have : FiniteDimensional ℝ W := Module.finite_of_finrank_pos (by omega)
  have hrank : (1 : Cardinal) < Module.rank ℝ W := by
    rw [← Module.finrank_eq_rank ℝ W]
    exact_mod_cast (by omega : 1 < Module.finrank ℝ W)
  have hpc : PathConnectedSpace (Metric.sphere (0 : W) 1) :=
    isPathConnected_iff_pathConnectedSpace.mp (isPathConnected_sphere hrank 0 zero_le_one)
  refine ⟨hpc, fun m γ ↦ ?_⟩
  let γW : I → W := fun t ↦ (γ t : W)
  have hγW_cont : Continuous γW := continuous_subtypeVal.comp γ.continuous
  obtain ⟨N, hN, L, hL_cont, hL0, hL1, hL_span, hL_dist⟩ :=
    exists_piecewiseLinear_approx γW hγW_cont (by norm_num : (0 : ℝ) < 1 / 2)
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hmix_ne : ∀ (s t : I), (1 - (s : ℝ)) • γW t + (s : ℝ) • L t ≠ 0 := by
    intro s t
    have hnorm : ‖γW t‖ = 1 := mem_sphere_zero_iff_norm.mp (γ t).property
    have hdiff : ‖((1 - (s : ℝ)) • γW t + (s : ℝ) • L t) - γW t‖ < 1 / 2 := by
      have heq : ((1 - (s : ℝ)) • γW t + (s : ℝ) • L t) - γW t = (s : ℝ) • (L t - γW t) := by
        module
      rw [heq, norm_smul, Real.norm_of_nonneg s.property.1]
      calc
        (s : ℝ) * ‖L t - γW t‖ ≤ 1 * ‖L t - γW t‖ :=
          mul_le_mul_of_nonneg_right s.property.2 (norm_nonneg _)
        _ < 1 / 2 := by simpa using hL_dist t
    intro h0
    rw [h0, zero_sub, norm_neg, hnorm] at hdiff
    linarith
  let normSphere : ∀ v : W, v ≠ 0 → Metric.sphere (0 : W) 1 := fun v hv ↦
    ⟨‖v‖⁻¹ • v, mem_sphere_zero_iff_norm.mpr (by
      rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hv)])⟩
  let H₁ : C(I × I, Metric.sphere (0 : W) 1) :=
    ⟨fun p ↦ normSphere ((1 - (p.1 : ℝ)) • γW p.2 + (p.1 : ℝ) • L p.2) (hmix_ne p.1 p.2), by
      refine Continuous.subtype_mk ?_ _
      have hmix_cont : Continuous (fun p : I × I ↦
          (1 - (p.1 : ℝ)) • γW p.2 + (p.1 : ℝ) • L p.2) :=
        ((continuous_const.sub (continuous_subtypeVal.comp continuous_fst)).smul
          (hγW_cont.comp continuous_snd)).add
          ((continuous_subtypeVal.comp continuous_fst).smul (hL_cont.comp continuous_snd))
      exact (hmix_cont.norm.inv₀ fun p ↦ norm_ne_zero_iff.mpr (hmix_ne p.1 p.2)).smul hmix_cont⟩
  let β : I → Metric.sphere (0 : W) 1 := fun t ↦ H₁ (1, t)
  have hβ_cont : Continuous β := H₁.continuous.comp (continuous_const.prodMk continuous_id)
  have hβ0 : β 0 = m := by
    apply Subtype.ext
    have hm_norm : ‖(m : W)‖ = 1 := mem_sphere_zero_iff_norm.mp m.property
    have hL0m : L 0 = (m : W) := by simpa [γW, γ.source] using hL0
    simp [β, H₁, normSphere, hL0m, hm_norm]
  have hβ1 : β 1 = m := by
    apply Subtype.ext
    have hm_norm : ‖(m : W)‖ = 1 := mem_sphere_zero_iff_norm.mp m.property
    have hL1m : L 1 = (m : W) := by simpa [γW, γ.target] using hL1
    simp [β, H₁, normSphere, hL1m, hm_norm]
  let U : Fin N → Submodule ℝ W := fun j ↦
    Submodule.span ℝ
      ({γW ⟨(j : ℝ) / N, by positivity,
          (div_le_one hN_pos).mpr (Nat.cast_le.mpr j.isLt.le)⟩,
        γW ⟨((j + 1 : ℕ) : ℝ) / N, by positivity,
          (div_le_one hN_pos).mpr (Nat.cast_le.mpr j.isLt)⟩} : Set W)
  have hU_ne_top : ∀ j : Fin N, U j ≠ ⊤ := by
    intro j htop
    classical
    let S : Finset W :=
      {γW ⟨(j : ℝ) / N, by positivity,
          (div_le_one hN_pos).mpr (Nat.cast_le.mpr j.isLt.le)⟩,
        γW ⟨((j + 1 : ℕ) : ℝ) / N, by positivity,
          (div_le_one hN_pos).mpr (Nat.cast_le.mpr j.isLt)⟩}
    have hfin : Module.finrank ℝ (U j) ≤ 2 := by
      have hU_eq : U j = Submodule.span ℝ (S : Set W) := by
        simp [U, S]
      rw [hU_eq]
      refine (finrank_span_le_card (S : Set W)).trans ?_
      have hS : (S : Set W).toFinset = S := by simp
      rw [hS]
      exact Finset.card_le_two
    rw [htop, finrank_top] at hfin
    omega
  obtain ⟨x₀, hx₀⟩ := Submodule.exists_notMem_of_ne_top hU_ne_top
  have hx₀_ne : x₀ ≠ 0 := by
    intro h0
    apply hx₀ ⟨0, hN⟩
    rw [h0]
    exact Submodule.zero_mem _
  let q : Metric.sphere (0 : W) 1 := normSphere x₀ hx₀_ne
  have hq_norm : ‖(q : W)‖ = 1 := mem_sphere_zero_iff_norm.mp q.property
  have hβ_ne_q : ∀ t : I, β t ≠ q := by
    intro t ht
    obtain ⟨j, hj⟩ := hL_span t
    have hL_ne : L t ≠ 0 := by simpa using hmix_ne 1 t
    have hvec : ‖L t‖⁻¹ • L t = ‖x₀‖⁻¹ • x₀ := by
      have := congrArg Subtype.val ht
      simpa [β, H₁, normSphere, q] using this
    have hx₀_mem : x₀ ∈ U j := by
      have hx₀_eq : x₀ = (‖x₀‖ * ‖L t‖⁻¹) • L t := by
        calc
          x₀ = ‖x₀‖ • (‖x₀‖⁻¹ • x₀) := by
            rw [smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.mpr hx₀_ne), one_smul]
          _ = ‖x₀‖ • (‖L t‖⁻¹ • L t) := by rw [← hvec]
          _ = (‖x₀‖ * ‖L t‖⁻¹) • L t := by rw [smul_smul]
      rw [hx₀_eq]
      exact Submodule.smul_mem _ _ hj
    exact hx₀ j hx₀_mem
  have hm_ne_q : m ≠ q := hβ0 ▸ hβ_ne_q 0
  have hinner_eq : ∀ x : W, ⟪x, (q : W)⟫ = (‖x + (q : W)‖ ^ 2 - ‖x‖ ^ 2 - ‖(q : W)‖ ^ 2) / 2 :=
    fun x ↦ by rw [norm_add_sq_real]; ring
  have hinner_cont : Continuous (fun t : I ↦ ⟪(β t : W), (q : W)⟫) := by
    simp_rw [hinner_eq]
    exact ((((continuous_subtypeVal.comp hβ_cont).add continuous_const).norm.pow 2).sub
      ((continuous_subtypeVal.comp hβ_cont).norm.pow 2) |>.sub continuous_const).div_const 2
  have hσβ_cont : Continuous (fun t : I ↦ stereoProj (q : W) (β t : W)) := by
    refine Continuous.smul ?_ ?_
    · refine Continuous.inv₀ (continuous_const.sub hinner_cont) fun t ↦ ?_
      exact sub_ne_zero.mpr (inner_lt_one_of_norm_eq_one_of_ne hq_norm
        (mem_sphere_zero_iff_norm.mp (β t).property) (fun h ↦ hβ_ne_q t (Subtype.ext h))).ne'
    · exact (continuous_subtypeVal.comp hβ_cont).sub (hinner_cont.smul continuous_const)
  have hσ_orth : ∀ (s t : I),
      ⟪(1 - (s : ℝ)) • stereoProj (q : W) (β t : W) +
        (s : ℝ) • stereoProj (q : W) (m : W), (q : W)⟫ = 0 := by
    intro s t
    rw [inner_add_left, inner_smul_left, inner_smul_left,
      inner_stereoProj_eq_zero hq_norm, inner_stereoProj_eq_zero hq_norm]
    simp
  let H₂ : C(I × I, Metric.sphere (0 : W) 1) :=
    ⟨fun p ↦ ⟨stereoInv (q : W)
        ((1 - (p.1 : ℝ)) • stereoProj (q : W) (β p.2 : W) +
          (p.1 : ℝ) • stereoProj (q : W) (m : W)),
      mem_sphere_zero_iff_norm.mpr (norm_stereoInv_eq_one hq_norm (hσ_orth p.1 p.2))⟩, by
      refine Continuous.subtype_mk ?_ _
      have hv_cont : Continuous (fun p : I × I ↦
          (1 - (p.1 : ℝ)) • stereoProj (q : W) (β p.2 : W) +
            (p.1 : ℝ) • stereoProj (q : W) (m : W)) :=
        ((continuous_const.sub (continuous_subtypeVal.comp continuous_fst)).smul
          (hσβ_cont.comp continuous_snd)).add
          ((continuous_subtypeVal.comp continuous_fst).smul continuous_const)
      refine Continuous.smul ?_ ?_
      · refine Continuous.inv₀ ((hv_cont.norm.pow 2).add continuous_const) fun p ↦ ?_
        positivity
      · exact (continuous_const.smul hv_cont).add
          (((hv_cont.norm.pow 2).sub continuous_const).smul continuous_const)⟩
  let τ₁ : I → I := fun s ↦
    ⟨min (2 * (s : ℝ)) 1, le_min (by linarith [s.property.1]) zero_le_one, min_le_right _ _⟩
  let τ₂ : I → I := fun s ↦
    ⟨max (2 * (s : ℝ) - 1) 0, le_max_right _ _, max_le (by linarith [s.property.2]) zero_le_one⟩
  have hτ₁_cont : Continuous τ₁ :=
    Continuous.subtype_mk ((continuous_const.mul continuous_subtypeVal).min continuous_const) _
  have hτ₂_cont : Continuous τ₂ :=
    Continuous.subtype_mk
      (((continuous_const.mul continuous_subtypeVal).sub continuous_const).max continuous_const) _
  have hH₂_zero : ∀ t : I, H₂ (0, t) = β t := by
    intro t
    apply Subtype.ext
    change stereoInv (q : W) ((1 - (0 : ℝ)) • stereoProj (q : W) (β t : W) +
      (0 : ℝ) • stereoProj (q : W) (m : W)) = (β t : W)
    simp only [sub_zero, one_smul, zero_smul, add_zero]
    exact stereoInv_stereoProj hq_norm (mem_sphere_zero_iff_norm.mp (β t).property)
      (fun h ↦ hβ_ne_q t (Subtype.ext h))
  have hH₂_one : ∀ t : I, H₂ (1, t) = m := by
    intro t
    apply Subtype.ext
    change stereoInv (q : W) ((1 - (1 : ℝ)) • stereoProj (q : W) (β t : W) +
      (1 : ℝ) • stereoProj (q : W) (m : W)) = (m : W)
    simp only [sub_self, zero_smul, one_smul, zero_add]
    exact stereoInv_stereoProj hq_norm (mem_sphere_zero_iff_norm.mp m.property)
      (fun h ↦ hm_ne_q (Subtype.ext h))
  have hH₁_cont : Continuous (fun p : I × I ↦ H₁ (τ₁ p.1, p.2)) :=
    H₁.continuous.comp ((hτ₁_cont.comp continuous_fst).prodMk continuous_snd)
  have hH₂_cont : Continuous (fun p : I × I ↦ H₂ (τ₂ p.1, p.2)) :=
    H₂.continuous.comp ((hτ₂_cont.comp continuous_fst).prodMk continuous_snd)
  let H : C(I × I, Metric.sphere (0 : W) 1) :=
    ⟨fun p ↦ if (p.1 : ℝ) ≤ 1 / 2 then H₁ (τ₁ p.1, p.2) else H₂ (τ₂ p.1, p.2), by
      refine continuous_if_le_of_continuousOn
        (continuous_subtypeVal.comp continuous_fst) continuous_const
        hH₁_cont.continuousOn hH₂_cont.continuousOn ?_
      intro p hp
      have h1 : τ₁ p.1 = 1 := by apply Subtype.ext; change min (2 * (p.1 : ℝ)) 1 = 1; norm_num [hp]
      have h2 : τ₂ p.1 = 0 := by
        apply Subtype.ext; change max (2 * (p.1 : ℝ) - 1) 0 = 0; norm_num [hp]
      rw [h1, h2, hH₂_zero p.2]⟩
  refine ⟨H, ?_, ?_, ?_, ?_⟩
  · intro t
    have hτ : τ₁ 0 = 0 := by apply Subtype.ext; change min (2 * (0 : ℝ)) 1 = 0; norm_num
    dsimp [H]
    split_ifs with h
    · rw [hτ]
      apply Subtype.ext
      have hm_norm : ‖(γ t : W)‖ = 1 := mem_sphere_zero_iff_norm.mp (γ t).property
      simp [H₁, normSphere, γW, hm_norm]
    · exfalso; norm_num at h
  · intro t
    have hτ : τ₂ 1 = 1 := by apply Subtype.ext; change max (2 * (1 : ℝ) - 1) 0 = 1; norm_num
    dsimp [H]
    split_ifs with h
    · exfalso; norm_num at h
    · rw [hτ]
      exact hH₂_one t
  · intro s
    dsimp [H]
    split_ifs
    · apply Subtype.ext
      have hm_norm : ‖(m : W)‖ = 1 := mem_sphere_zero_iff_norm.mp m.property
      have hL0m : L 0 = (m : W) := by simpa [γW, γ.source] using hL0
      have hcomb : (1 - (τ₁ s : ℝ)) • (m : W) + (τ₁ s : ℝ) • (m : W) = (m : W) := by
        rw [← add_smul, sub_add_cancel, one_smul]
      simp [H₁, normSphere, γW, γ.source, hL0m, hcomb, hm_norm]
    · apply Subtype.ext
      change stereoInv (q : W) ((1 - (τ₂ s : ℝ)) • stereoProj (q : W) (β 0 : W) +
        (τ₂ s : ℝ) • stereoProj (q : W) (m : W)) = (m : W)
      rw [hβ0, ← add_smul, sub_add_cancel, one_smul]
      exact stereoInv_stereoProj hq_norm (mem_sphere_zero_iff_norm.mp m.property)
        (fun h ↦ hm_ne_q (Subtype.ext h))
  · intro s
    dsimp [H]
    split_ifs
    · apply Subtype.ext
      have hm_norm : ‖(m : W)‖ = 1 := mem_sphere_zero_iff_norm.mp m.property
      have hL1m : L 1 = (m : W) := by simpa [γW, γ.target] using hL1
      have hcomb : (1 - (τ₁ s : ℝ)) • (m : W) + (τ₁ s : ℝ) • (m : W) = (m : W) := by
        rw [← add_smul, sub_add_cancel, one_smul]
      simp [H₁, normSphere, γW, γ.target, hL1m, hcomb, hm_norm]
    · apply Subtype.ext
      change stereoInv (q : W) ((1 - (τ₂ s : ℝ)) • stereoProj (q : W) (β 1 : W) +
        (τ₂ s : ℝ) • stereoProj (q : W) (m : W)) = (m : W)
      rw [hβ1, ← add_smul, sub_add_cancel, one_smul]
      exact stereoInv_stereoProj hq_norm (mem_sphere_zero_iff_norm.mp m.property)
        (fun h ↦ hm_ne_q (Subtype.ext h))

/-! ### 4. Sanity and Sharpness Witnesses -/

example : ¬ IsSimplyConnectedPath Empty := not_isSimplyConnectedPath_empty

example : ¬ IsSimplyConnectedPath Bool := not_isSimplyConnectedPath_bool

example : SimplyConnectedSpace ℝ :=
  (isSimplyConnectedPath_of_normedSpace ℝ).simplyConnectedSpace

example :
    ¬ @IsLocalHomeomorphAt (Set.Ioo (-1 : ℝ) 1) ℝ ⊤ inferInstance
        Subtype.val ⟨0, by norm_num, by norm_num⟩ 1 := by
  intro hp
  have hcont := @IsLocalHomeomorphAt.continuousAt (Set.Ioo (-1 : ℝ) 1) ℝ ⊤ inferInstance
    Subtype.val ⟨0, by norm_num, by norm_num⟩ 1 hp
  have hpre := hcont (Metric.isOpen_ball.mem_nhds
    (Metric.mem_ball_self (by norm_num : (0 : ℝ) < 1 / 2)))
  change (Subtype.val : Set.Ioo (-1 : ℝ) 1 → ℝ) ⁻¹' Metric.ball 0 (1 / 2) ∈
    @nhds (Set.Ioo (-1 : ℝ) 1) ⊤ ⟨0, by norm_num, by norm_num⟩ at hpre
  rw [@nhds_top (Set.Ioo (-1 : ℝ) 1) ⟨0, by norm_num, by norm_num⟩, Filter.mem_top] at hpre
  have hmem : (⟨3 / 4, by norm_num, by norm_num⟩ : Set.Ioo (-1 : ℝ) 1) ∈
      (Subtype.val : Set.Ioo (-1 : ℝ) 1 → ℝ) ⁻¹' Metric.ball 0 (1 / 2) :=
    hpre.symm ▸ Set.mem_univ _
  simp only [Set.mem_preimage, Metric.mem_ball, Real.dist_eq, sub_zero] at hmem
  norm_num at hmem

end PaperLib.Geometry.Convex.Parallelohedron
