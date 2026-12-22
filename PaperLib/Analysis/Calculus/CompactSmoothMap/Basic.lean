module

public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Analysis.LocallyConvex.WithSeminorms
public import Mathlib.Topology.MetricSpace.HausdorffDistance

import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.TangentCone.Real
import Mathlib.Analysis.Convex.PathConnected
import Mathlib.Analysis.Convex.Topology
import Mathlib.Analysis.Normed.Module.Connected

/-!
# Spaces of $C^m$ and Smooth Maps on Compact Convex Sets

This module develops the foundational geometry of compact convex sets with nonempty interior in
real normed spaces together with the locally convex spaces `CompactContDiffMap m Ω F` of
`C^m` maps (and `CompactSmoothMap Ω F := CompactContDiffMap (⊤ : ℕ∞) Ω F` of `C^∞` maps) from a
subset `Ω` of a real normed space `E` into a real normed space `F`.

Values are stored strictly on the subtype `Ω` (with no external junk values affecting equality),
while differentiability and iterated Fréchet derivatives within `Ω` are expressed through the
canonical zero-extension `LocallyConvex.CompactContDiffMap.extend : E → F`. When `Ω` is compact
and satisfies
`UniqueDiffOn ℝ Ω` (in particular, when `Ω` is a compact convex body with nonempty interior), the
supremum derivative seminorms `‖D^k f‖_{∞, op}` and the `C^k` seminorms
`max_{0 ≤ j ≤ k} ‖D^j f‖_{∞, op}` generate the same locally convex Hausdorff vector topology,
and for `1 ≤ m` the first-derivative seminorm coincides with the sharp Lipschitz constant on `Ω`.

## Main declarations

* Compact convex body geometry:
  * `Set.closure_interior_eq_of_isCompact_convex`: a compact convex set with nonempty interior is
    the closure of its interior.
  * `Set.isConnected_interior_of_convex`: the interior of a convex set with nonempty interior is
    connected.
  * `Set.frontier_nonempty_of_isCompact_interior_nonempty`: a compact subset of a nontrivial real
    normed space with nonempty interior has nonempty topological frontier.
  * `Set.ball_infDist_frontier_subset_interior`: for `x₀ ∈ interior Ω` in a compact subset `Ω` of
    a nontrivial real normed space, the distance `r = Metric.infDist x₀ (frontier Ω)` is positive,
    attained at some `y₀ ∈ frontier Ω`, and satisfies `Metric.ball x₀ r ⊆ interior Ω`.
* Function spaces and algebraic structure:
  * `LocallyConvex.CompactContDiffMap`, `LocallyConvex.CompactSmoothMap`: bundled `C^m` and `C^∞`
    maps `Ω → F`.
  * `LocallyConvex.CompactContDiffMap.extend`, `LocallyConvex.CompactContDiffMap.ofContDiffOn`,
    `LocallyConvex.CompactContDiffMap.ofContDiff`,
    `LocallyConvex.CompactContDiffMap.ofOpenExtension`,
    `LocallyConvex.CompactContDiffMap.const`, `LocallyConvex.CompactContDiffMap.ofLe`:
    zero-extension, canonical constructors,
    open-extension derivative agreement, constants, and regularity weakening.
  * Algebraic instances: `AddCommGroup` and `Module 𝕜` (for compatible normed fields `𝕜`,
    including `ℝ`).
* Derivative seminorms, `C^k` seminorms, Lipschitz equivalence, and locally convex topology:
  * `LocallyConvex.CompactContDiffMap.derivNorm`, `LocallyConvex.CompactContDiffMap.ckNorm`,
    `LocallyConvex.CompactContDiffMap.derivSeminorm`, `LocallyConvex.CompactContDiffMap.ckSeminorm`,
    `LocallyConvex.CompactContDiffMap.derivSeminormFamily`,
    `LocallyConvex.CompactContDiffMap.ckSeminormFamily`.
  * `LocallyConvex.CompactContDiffMap.lipschitzOnWith_of_derivNorm_one`,
    `LocallyConvex.CompactContDiffMap.derivNorm_one_le_of_lipschitzOnWith`,
    `LocallyConvex.CompactContDiffMap.derivNorm_one_lt_one_iff_exists_lipschitzOnWith`:
    equivalence between the
    first-derivative operator supremum norm and the sharp Lipschitz constant on compact convex
    sets with nonempty interior.
  * `LocallyConvex.CompactContDiffMap.topology`,
    `LocallyConvex.CompactContDiffMap.withSeminorms_derivSeminormFamily`,
    `LocallyConvex.CompactContDiffMap.withSeminorms_ckSeminormFamily`,
    `LocallyConvex.CompactContDiffMap.isTopologicalAddGroup`,
    `LocallyConvex.CompactContDiffMap.continuousSMul`,
    `LocallyConvex.CompactContDiffMap.locallyConvexSpace`,
    `LocallyConvex.CompactContDiffMap.t2Space`,
    `LocallyConvex.CompactContDiffMap.continuous_eval`,
    `LocallyConvex.CompactContDiffMap.continuous_derivNorm`,
    `LocallyConvex.CompactContDiffMap.continuous_ckNorm`,
    `LocallyConvex.CompactContDiffMap.isOpen_derivNorm_one_lt_one`,
    `LocallyConvex.CompactContDiffMap.exists_compact_iteratedFDerivWithin_bound`.
* Boundary-vanishing closed subspace and non-vacuity:
  * `LocallyConvex.CompactContDiffMap.boundaryVanishingSubmodule`,
    `LocallyConvex.CompactContDiffMap.isClosed_boundaryVanishingSubmodule`.
  * `LocallyConvex.CompactContDiffMap.exists_nontrivial_boundaryVanishing_unitInterval`: concrete
    smooth
    witness `x ↦ (1 / 2) * x * (1 - x)` on `[0, 1]` vanishing on `frontier [0, 1]`, nonzero, with
    `derivNorm 1 f = 1 / 2 < 1`.

## References

* Elena Celledoni, Helge Glöckner, Jørgen Riseth, Alexander Schmeding, *Deep neural networks on
  diffeomorphism groups for optimal shape reparameterization*, arXiv:2207.11141 (2022) (source
  licensed under CC BY 4.0).
-/

@[expose] public noncomputable section

open Set Function Filter WithSeminorms
open scoped ContDiff NNReal Topology

/-! ### Geometry of compact convex bodies with nonempty interior -/

namespace Set

section ConvexBodyGeometry

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A compact convex subset of a real normed space with nonempty interior equals the closure of
its interior. -/
theorem closure_interior_eq_of_isCompact_convex {Ω : Set E} (hΩc : IsCompact Ω)
    (hΩv : Convex ℝ Ω) (hΩi : (interior Ω).Nonempty) :
    closure (interior Ω) = Ω := by
  rw [hΩv.closure_interior_eq_closure_of_nonempty_interior hΩi, hΩc.isClosed.closure_eq]

/-- The interior of a convex subset of a real normed space with nonempty interior is connected. -/
theorem isConnected_interior_of_convex {Ω : Set E} (hΩv : Convex ℝ Ω)
    (hΩi : (interior Ω).Nonempty) :
    IsConnected (interior Ω) :=
  hΩv.interior.isConnected hΩi

/-- A compact subset with nonempty interior in a nontrivial real normed space has nonempty
topological frontier. -/
theorem frontier_nonempty_of_isCompact_interior_nonempty [Nontrivial E] {Ω : Set E}
    (hΩc : IsCompact Ω) (hΩi : (interior Ω).Nonempty) :
    (frontier Ω).Nonempty := by
  rw [nonempty_frontier_iff]
  refine ⟨hΩi.mono interior_subset, ?_⟩
  rintro rfl
  exact NormedSpace.unbounded_univ ℝ E hΩc.isBounded

/-- For an interior point `x₀ ∈ interior Ω` of a compact subset `Ω` of a nontrivial real normed
space, letting `r = Metric.infDist x₀ (frontier Ω)`, one has `0 < r`, the distance is attained at
some boundary point `y₀ ∈ frontier Ω` with `‖x₀ - y₀‖ = r`, and `Metric.ball x₀ r ⊆ interior Ω`. -/
theorem ball_infDist_frontier_subset_interior [Nontrivial E] {Ω : Set E} (hΩc : IsCompact Ω)
    {x₀ : E} (hx₀ : x₀ ∈ interior Ω) :
    0 < Metric.infDist x₀ (frontier Ω) ∧
      (∃ y₀ ∈ frontier Ω, ‖x₀ - y₀‖ = Metric.infDist x₀ (frontier Ω)) ∧
      Metric.ball x₀ (Metric.infDist x₀ (frontier Ω)) ⊆ interior Ω := by
  set r : ℝ := Metric.infDist x₀ (frontier Ω)
  have hfr_ne : (frontier Ω).Nonempty :=
    frontier_nonempty_of_isCompact_interior_nonempty hΩc ⟨x₀, hx₀⟩
  have hfr_compact : IsCompact (frontier Ω) :=
    hΩc.of_isClosed_subset isClosed_frontier
      (by rw [frontier, hΩc.isClosed.closure_eq]; exact sdiff_subset)
  have hx₀_notMem : x₀ ∉ frontier Ω := fun h ↦ h.2 hx₀
  have hr_pos : 0 < r := (isClosed_frontier.notMem_iff_infDist_pos hfr_ne).mp hx₀_notMem
  obtain ⟨y₀, hy₀, hdist⟩ := hfr_compact.exists_infDist_eq_dist hfr_ne x₀
  have hnorm : ‖x₀ - y₀‖ = r := by
    rw [← dist_eq_norm, ← hdist]
  have hball_sub : Metric.ball x₀ r ⊆ interior Ω := by
    have hdisj_fr : Disjoint (Metric.ball x₀ r) (frontier Ω) := Metric.disjoint_ball_infDist
    have hsub_union : Metric.ball x₀ r ⊆ interior Ω ∪ Ωᶜ := by
      intro z hz
      by_cases hzi : z ∈ interior Ω
      · exact Or.inl hzi
      · right
        intro hzΩ
        have hz_fr : z ∈ frontier Ω := ⟨subset_closure hzΩ, hzi⟩
        exact Set.disjoint_left.mp hdisj_fr hz hz_fr
    have hconn : IsPreconnected (Metric.ball x₀ r) :=
      (convex_ball x₀ r).isPreconnected
    have hne : (Metric.ball x₀ r ∩ interior Ω).Nonempty := ⟨x₀, Metric.mem_ball_self hr_pos, hx₀⟩
    have hdisj_io : Disjoint (interior Ω) Ωᶜ :=
      disjoint_compl_right.mono_left interior_subset
    exact hconn.subset_left_of_subset_union isOpen_interior hΩc.isClosed.isOpen_compl
      hdisj_io hsub_union hne
  exact ⟨hr_pos, ⟨y₀, hy₀, hnorm⟩, hball_sub⟩

end ConvexBodyGeometry

end Set

namespace LocallyConvex

/-! ### Space of `C^m` and `C^∞` maps on a subset of a real normed space -/

section Definition

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable (m : ℕ∞) (Ω : Set E) (F : Type*) [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- The space of `C^m` maps from a subset `Ω` of a real normed space `E` into a real normed space
`F`, with regularity order `m : ℕ∞`. Elements are determined strictly by their values on `Ω`,
with `C^m` regularity witnessed by the canonical zero-extension to `E`. -/
structure CompactContDiffMap where
  /-- The underlying function on the domain `Ω`. Use coercion instead. -/
  protected toFun : Ω → F
  /-- `C^m` regularity of the canonical zero-extension of `toFun` on `Ω`. -/
  protected contDiffOn' :
    ContDiffOn ℝ (m : ℕ∞ω) (Function.extend Subtype.val toFun (0 : E → F)) Ω

end Definition

/-- The space of infinitely differentiable (`C^∞`) maps from `Ω` into `F`. -/
abbrev CompactSmoothMap {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (Ω : Set E) (F : Type*) [NormedAddCommGroup F] [NormedSpace ℝ F] :=
  CompactContDiffMap (⊤ : ℕ∞) Ω F

namespace CompactContDiffMap

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

section Basic

variable {m : ℕ∞} {Ω : Set E} {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- `FunLike` instance viewing a `CompactContDiffMap m Ω F` as a function `Ω → F`. -/
instance instFunLike : FunLike (CompactContDiffMap m Ω F) Ω F where
  coe f := f.toFun
  coe_injective f g h := by cases f; cases g; congr

@[ext]
theorem ext {f g : CompactContDiffMap m Ω F} (h : ∀ x : Ω, f x = g x) : f = g :=
  DFunLike.ext f g h

/-- The canonical zero-extension of `f : CompactContDiffMap m Ω F` to the ambient normed space
`E`, taking value `f ⟨x, hx⟩` for `x ∈ Ω` and `0` outside `Ω`. -/
def extend (f : CompactContDiffMap m Ω F) : E → F :=
  Function.extend Subtype.val f.toFun (0 : E → F)

theorem extend_def (f : CompactContDiffMap m Ω F) :
    f.extend = Function.extend Subtype.val f.toFun (0 : E → F) :=
  rfl

@[simp, grind =]
theorem extend_apply_of_mem (f : CompactContDiffMap m Ω F) {x : E} (hx : x ∈ Ω) :
    f.extend x = f ⟨x, hx⟩ :=
  Subtype.val_injective.extend_apply f.toFun (0 : E → F) ⟨x, hx⟩

theorem extend_coe (f : CompactContDiffMap m Ω F) (x : Ω) : f.extend x.val = f x :=
  f.extend_apply_of_mem x.property

@[simp, grind =]
theorem extend_apply_of_notMem (f : CompactContDiffMap m Ω F) {x : E} (hx : x ∉ Ω) :
    f.extend x = 0 := by
  refine Function.extend_apply' f.toFun (0 : E → F) x ?_
  rintro ⟨y, rfl⟩
  exact hx y.property

/-- If `u : Ω → F` agrees on `Ω` with a `C^m` ambient function `g : E → F`, then the zero-extension
of `u` is `C^m` on `Ω`. -/
theorem contDiffOn_extend_of_eqOn {u : Ω → F} {g : E → F} (hg : ContDiffOn ℝ (m : ℕ∞ω) g Ω)
    (h : ∀ x : Ω, u x = g x.val) :
    ContDiffOn ℝ (m : ℕ∞ω) (Function.extend Subtype.val u (0 : E → F)) Ω :=
  hg.congr fun x hx ↦ by rw [Subtype.val_injective.extend_apply u (0 : E → F) ⟨x, hx⟩, h ⟨x, hx⟩]

/-- The zero-extension `f.extend` is `C^m` on `Ω`. -/
theorem contDiffOn_extend (f : CompactContDiffMap m Ω F) :
    ContDiffOn ℝ (m : ℕ∞ω) f.extend Ω :=
  f.contDiffOn'

/-- Every map `f : CompactContDiffMap m Ω F` is continuous on `Ω`. -/
@[continuity, fun_prop]
protected theorem continuous (f : CompactContDiffMap m Ω F) : Continuous f := by
  have hcont : Continuous (fun x : Ω ↦ f.extend x.val) :=
    f.contDiffOn_extend.continuousOn.comp_continuous continuous_subtypeVal (fun x ↦ x.property)
  exact hcont.congr fun x ↦ f.extend_coe x

/-- `ContinuousMapClass` instance for `CompactContDiffMap m Ω F`. -/
instance instContinuousMapClass : ContinuousMapClass (CompactContDiffMap m Ω F) Ω F where
  map_continuous := CompactContDiffMap.continuous

/-- If an ambient map `g : E → F` agrees with `f : CompactContDiffMap m Ω F` on `Ω`, then their
iterated Fréchet derivatives within `Ω` agree at every point of `Ω`. -/
theorem iteratedFDerivWithin_extend_eq_of_eqOn (f : CompactContDiffMap m Ω F) {g : E → F}
    (hg : ∀ x : Ω, g x.val = f x) (k : ℕ) {x : E} (hx : x ∈ Ω) :
    iteratedFDerivWithin ℝ k f.extend Ω x = iteratedFDerivWithin ℝ k g Ω x :=
  iteratedFDerivWithin_congr (fun y hy ↦ by rw [f.extend_apply_of_mem hy, hg ⟨y, hy⟩]) hx k

/-- If an ambient map `g : E → F` agrees with `f : CompactContDiffMap m Ω F` on `Ω`, then their
Fréchet derivatives within `Ω` agree at every point of `Ω`. -/
theorem fderivWithin_extend_eq_of_eqOn (f : CompactContDiffMap m Ω F) {g : E → F}
    (hg : ∀ x : Ω, g x.val = f x) {x : E} (hx : x ∈ Ω) :
    fderivWithin ℝ f.extend Ω x = fderivWithin ℝ g Ω x :=
  fderivWithin_congr (fun y hy ↦ by rw [f.extend_apply_of_mem hy, hg ⟨y, hy⟩])
    (by rw [f.extend_apply_of_mem hx, hg ⟨x, hx⟩])

/-! ### Constructors -/

/-- Construct a `CompactContDiffMap m Ω F` from an ambient function `g : E → F` that is `C^m` on
`Ω`. -/
def ofContDiffOn (g : E → F) (hg : ContDiffOn ℝ (m : ℕ∞ω) g Ω) : CompactContDiffMap m Ω F where
  toFun x := g x.val
  contDiffOn' := contDiffOn_extend_of_eqOn hg fun _ ↦ rfl

@[simp, grind =]
theorem ofContDiffOn_apply (g : E → F) (hg : ContDiffOn ℝ (m : ℕ∞ω) g Ω) (x : Ω) :
    ofContDiffOn g hg x = g x.val :=
  rfl

/-- The zero-extension of `ofContDiffOn g hg` agrees with `g` on `Ω`. -/
theorem extend_ofContDiffOn_eqOn (g : E → F) (hg : ContDiffOn ℝ (m : ℕ∞ω) g Ω) :
    EqOn (ofContDiffOn g hg).extend g Ω := fun x hx ↦ by
  rw [extend_apply_of_mem _ hx, ofContDiffOn_apply]

/-- Construct a `CompactContDiffMap m Ω F` by restricting a globally `C^m` map `g : E → F` to
`Ω`. -/
def ofContDiff (g : E → F) (hg : ContDiff ℝ (m : ℕ∞ω) g) : CompactContDiffMap m Ω F :=
  ofContDiffOn g hg.contDiffOn

@[simp, grind =]
theorem ofContDiff_apply (g : E → F) (hg : ContDiff ℝ (m : ℕ∞ω) g) (x : Ω) :
    ofContDiff g hg x = g x.val :=
  rfl

/-- Construct a `CompactContDiffMap m Ω F` from a `C^m` extension `g : E → F` defined on an open
neighborhood `U ⊇ Ω`. -/
def ofOpenExtension {U : Set E} (hΩU : Ω ⊆ U) (g : E → F) (hg : ContDiffOn ℝ (m : ℕ∞ω) g U) :
    CompactContDiffMap m Ω F :=
  ofContDiffOn g (hg.mono hΩU)

@[simp, grind =]
theorem ofOpenExtension_apply {U : Set E} (hΩU : Ω ⊆ U) (g : E → F)
    (hg : ContDiffOn ℝ (m : ℕ∞ω) g U) (x : Ω) :
    ofOpenExtension hΩU g hg x = g x.val :=
  rfl

/-- On a set `Ω` with `UniqueDiffOn ℝ Ω`, the iterated Fréchet derivatives within `Ω` of
`ofOpenExtension hΩU g hg` agree with the ambient iterated Fréchet derivatives of `g` for every
order `k ≤ m`. -/
theorem iteratedFDerivWithin_ofOpenExtension {U : Set E} (hU : IsOpen U) (hΩU : Ω ⊆ U)
    (hΩu : UniqueDiffOn ℝ Ω) (g : E → F) (hg : ContDiffOn ℝ (m : ℕ∞ω) g U)
    {k : ℕ} (hkm : (k : ℕ∞) ≤ m) {x : E} (hx : x ∈ Ω) :
    iteratedFDerivWithin ℝ k (ofOpenExtension hΩU g hg).extend Ω x = iteratedFDeriv ℝ k g x := by
  have hkm' : (k : ℕ∞ω) ≤ (m : ℕ∞ω) := mod_cast hkm
  calc
    iteratedFDerivWithin ℝ k (ofOpenExtension hΩU g hg).extend Ω x
        = iteratedFDerivWithin ℝ k g Ω x :=
          iteratedFDerivWithin_extend_eq_of_eqOn (ofOpenExtension hΩU g hg) (fun _ ↦ rfl) k hx
    _ = iteratedFDerivWithin ℝ k g U x :=
          iteratedFDerivWithin_subset hΩU hΩu hU.uniqueDiffOn (hg.of_le hkm') hx
    _ = iteratedFDeriv ℝ k g x :=
          iteratedFDerivWithin_of_isOpen k hU (hΩU hx)

/-- The constant `C^m` map on `Ω` with value `c : F`. -/
def const (c : F) : CompactContDiffMap m Ω F :=
  ofContDiff (fun _ ↦ c) contDiff_const

@[simp, grind =]
theorem const_apply (c : F) (x : Ω) : (const c : CompactContDiffMap m Ω F) x = c :=
  rfl

/-- Forget regularity along `n ≤ m`, viewing a `C^m` map on `Ω` as a `C^n` map on `Ω`. -/
def ofLe {n : ℕ∞} (hnm : n ≤ m) (f : CompactContDiffMap m Ω F) : CompactContDiffMap n Ω F where
  toFun := f.toFun
  contDiffOn' := f.contDiffOn'.of_le (mod_cast hnm)

@[simp, grind =]
theorem ofLe_apply {n : ℕ∞} (hnm : n ≤ m) (f : CompactContDiffMap m Ω F) (x : Ω) :
    f.ofLe hnm x = f x :=
  rfl

theorem extend_ofLe {n : ℕ∞} (hnm : n ≤ m) (f : CompactContDiffMap m Ω F) :
    (f.ofLe hnm).extend = f.extend :=
  rfl

/-! ### Algebraic structure -/

section AddCommGroup

/-- The identically zero `C^m` map on `Ω`. -/
instance instZero : Zero (CompactContDiffMap m Ω F) where
  zero := const 0

/-- `CompactContDiffMap m Ω F` is inhabited by `0`. -/
instance instInhabited : Inhabited (CompactContDiffMap m Ω F) :=
  ⟨0⟩

/-- Pointwise evaluation of `0 : CompactContDiffMap m Ω F`. -/
instance instIsZeroApply : IsZeroApply (CompactContDiffMap m Ω F) where

/-- Pointwise addition of `C^m` maps on `Ω`. -/
instance instAdd : Add (CompactContDiffMap m Ω F) where
  add f g := ⟨f + g, contDiffOn_extend_of_eqOn
    (f.contDiffOn_extend.add g.contDiffOn_extend) fun _ ↦ by simp⟩

/-- Pointwise evaluation of `f + g`. -/
instance instIsAddApply : IsAddApply (CompactContDiffMap m Ω F) where

/-- Pointwise negation of a `C^m` map on `Ω`. -/
instance instNeg : Neg (CompactContDiffMap m Ω F) where
  neg f := ⟨-f, contDiffOn_extend_of_eqOn f.contDiffOn_extend.neg fun _ ↦ by simp⟩

/-- Pointwise evaluation of `-f`. -/
instance instIsNegApply : IsNegApply (CompactContDiffMap m Ω F) where

/-- Pointwise subtraction of `C^m` maps on `Ω`. -/
instance instSub : Sub (CompactContDiffMap m Ω F) where
  sub f g := ⟨f - g, contDiffOn_extend_of_eqOn
    (f.contDiffOn_extend.sub g.contDiffOn_extend) fun _ ↦ by simp⟩

/-- Pointwise evaluation of `f - g`. -/
instance instIsSubApply : IsSubApply (CompactContDiffMap m Ω F) where

/-- Pointwise `ℕ`-scalar multiplication on `CompactContDiffMap m Ω F`. -/
instance instNSMul : SMul ℕ (CompactContDiffMap m Ω F) where
  smul n f := ⟨n • (f : Ω → F), contDiffOn_extend_of_eqOn
    (f.contDiffOn_extend.const_smul n) fun _ ↦ by simp⟩

/-- Pointwise evaluation of `n • f` for `n : ℕ`. -/
instance instIsNSMulApply : IsSMulApply ℕ (CompactContDiffMap m Ω F) where

/-- Pointwise `ℤ`-scalar multiplication on `CompactContDiffMap m Ω F`. -/
instance instZSMul : SMul ℤ (CompactContDiffMap m Ω F) where
  smul n f := ⟨n • (f : Ω → F), contDiffOn_extend_of_eqOn
    (f.contDiffOn_extend.const_smul n) fun _ ↦ by simp⟩

/-- Pointwise evaluation of `n • f` for `n : ℤ`. -/
instance instIsZSMulApply : IsSMulApply ℤ (CompactContDiffMap m Ω F) where

/-- Additive commutative group structure on `CompactContDiffMap m Ω F`. -/
instance instAddCommGroup : AddCommGroup (CompactContDiffMap m Ω F) :=
  fast_instance% FunLike.addCommGroup

theorem extend_zero : (0 : CompactContDiffMap m Ω F).extend = 0 := by
  ext x; by_cases hx : x ∈ Ω <;> simp [hx]

theorem extend_add (f g : CompactContDiffMap m Ω F) : (f + g).extend = f.extend + g.extend := by
  ext x; by_cases hx : x ∈ Ω <;> simp [hx]

theorem extend_neg (f : CompactContDiffMap m Ω F) : (-f).extend = -f.extend := by
  ext x; by_cases hx : x ∈ Ω <;> simp [hx]

theorem extend_sub (f g : CompactContDiffMap m Ω F) : (f - g).extend = f.extend - g.extend := by
  ext x; by_cases hx : x ∈ Ω <;> simp [hx]

end AddCommGroup

section Module

variable {𝕜 𝕜' : Type*} [NormedField 𝕜] [NormedSpace 𝕜 F] [SMulCommClass ℝ 𝕜 F]

/-- Pointwise scalar multiplication on `CompactContDiffMap m Ω F` by a compatible normed field
`𝕜`. -/
instance instSMul : SMul 𝕜 (CompactContDiffMap m Ω F) where
  smul c f := ⟨c • (f : Ω → F), contDiffOn_extend_of_eqOn
    (f.contDiffOn_extend.const_smul c) fun _ ↦ by simp⟩

/-- Pointwise evaluation of `c • f`. -/
instance instIsSMulApply : IsSMulApply 𝕜 (CompactContDiffMap m Ω F) where

/-- `𝕜`-module structure on `CompactContDiffMap m Ω F`. -/
instance instModule : Module 𝕜 (CompactContDiffMap m Ω F) :=
  fast_instance% FunLike.module

/-- Compatibility of scalar towers on `CompactContDiffMap m Ω F`. -/
instance instIsScalarTower [NormedField 𝕜'] [NormedSpace 𝕜' F] [SMulCommClass ℝ 𝕜' F]
    [SMul 𝕜 𝕜'] [IsScalarTower 𝕜 𝕜' F] : IsScalarTower 𝕜 𝕜' (CompactContDiffMap m Ω F) :=
  FunLike.isScalarTower

/-- Commutativity of compatible scalar actions on `CompactContDiffMap m Ω F`. -/
instance instSMulCommClass [NormedField 𝕜'] [NormedSpace 𝕜' F] [SMulCommClass ℝ 𝕜' F]
    [SMulCommClass 𝕜 𝕜' F] : SMulCommClass 𝕜 𝕜' (CompactContDiffMap m Ω F) :=
  FunLike.smulCommClass

theorem extend_smul (c : 𝕜) (f : CompactContDiffMap m Ω F) : (c • f).extend = c • f.extend := by
  ext x; by_cases hx : x ∈ Ω <;> simp [hx]

end Module

end Basic

/-! ### Derivative seminorms and `C^k` seminorms -/

section DerivNorm

variable {m : ℕ∞} {Ω : Set E} {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- The order-`k` derivative supremum norm `‖D^k f‖_{∞, op} = sup_{x ∈ Ω} ‖D^k_Ω f(x)‖` of a
`CompactContDiffMap m Ω F`. -/
def derivNorm (k : ℕ) (f : CompactContDiffMap m Ω F) : ℝ :=
  sSup ((fun x ↦ ‖iteratedFDerivWithin ℝ k f.extend Ω x‖) '' Ω)

theorem derivNorm_def (k : ℕ) (f : CompactContDiffMap m Ω F) :
    derivNorm k f = sSup ((fun x ↦ ‖iteratedFDerivWithin ℝ k f.extend Ω x‖) '' Ω) :=
  rfl

/-- The `C^k` norm `‖f‖_{C^k} = max_{0 ≤ j ≤ k} ‖D^j f‖_{∞, op}` of a
`CompactContDiffMap m Ω F`. -/
def ckNorm (k : ℕ) (f : CompactContDiffMap m Ω F) : ℝ :=
  Finset.sup' (Finset.range (k + 1)) Finset.nonempty_range_add_one (fun j ↦ derivNorm j f)

theorem ckNorm_def (k : ℕ) (f : CompactContDiffMap m Ω F) :
    ckNorm k f =
      Finset.sup' (Finset.range (k + 1)) Finset.nonempty_range_add_one (fun j ↦ derivNorm j f) :=
  rfl

private theorem bddAbove_norm_iteratedFDerivWithin (hΩ : IsCompact Ω) (hΩu : UniqueDiffOn ℝ Ω)
    {k : ℕ} (hkm : (k : ℕ∞) ≤ m) (f : CompactContDiffMap m Ω F) :
    BddAbove ((fun x ↦ ‖iteratedFDerivWithin ℝ k f.extend Ω x‖) '' Ω) := by
  have hcont : ContinuousOn (fun x ↦ ‖iteratedFDerivWithin ℝ k f.extend Ω x‖) Ω :=
    (f.contDiffOn_extend.continuousOn_iteratedFDerivWithin (mod_cast hkm) hΩu).norm
  exact (hΩ.image_of_continuousOn hcont).bddAbove

/-- `derivNorm k f` is always nonnegative. -/
theorem derivNorm_nonneg (k : ℕ) (f : CompactContDiffMap m Ω F) : 0 ≤ derivNorm k f :=
  Real.sSup_nonneg fun _ ⟨_, _, hx⟩ ↦ hx ▸ norm_nonneg _

/-- For compact `Ω` with `UniqueDiffOn ℝ Ω` and `k ≤ m`, the `k`-th iterated derivative norm at
every `x ∈ Ω` is bounded above by `derivNorm k f`. -/
theorem norm_iteratedFDerivWithin_le_derivNorm (hΩ : IsCompact Ω) (hΩu : UniqueDiffOn ℝ Ω)
    {k : ℕ} (hkm : (k : ℕ∞) ≤ m) (f : CompactContDiffMap m Ω F) {x : E} (hx : x ∈ Ω) :
    ‖iteratedFDerivWithin ℝ k f.extend Ω x‖ ≤ derivNorm k f :=
  le_csSup (bddAbove_norm_iteratedFDerivWithin hΩ hΩu hkm f) ⟨x, hx, rfl⟩

/-- If `C ≥ 0` bounds `‖D^k_Ω f(x)‖` on `Ω`, then `derivNorm k f ≤ C`. -/
theorem derivNorm_le_of_forall_le {k : ℕ} (f : CompactContDiffMap m Ω F) {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ x ∈ Ω, ‖iteratedFDerivWithin ℝ k f.extend Ω x‖ ≤ C) :
    derivNorm k f ≤ C := by
  by_cases hne : Ω.Nonempty
  · exact csSup_le (hne.image _) fun _ ⟨x, hx, hEq⟩ ↦ hEq ▸ h x hx
  · rw [Set.not_nonempty_iff_eq_empty] at hne
    simpa [derivNorm, hne] using hC

/-- Characterization of upper bounds on `derivNorm k f` when `Ω` is nonempty, compact, and
satisfies `UniqueDiffOn ℝ Ω`. -/
theorem derivNorm_le_iff (hΩ : IsCompact Ω) (hΩu : UniqueDiffOn ℝ Ω) (hΩne : Ω.Nonempty)
    {k : ℕ} (hkm : (k : ℕ∞) ≤ m) (f : CompactContDiffMap m Ω F) {C : ℝ} :
    derivNorm k f ≤ C ↔ ∀ x ∈ Ω, ‖iteratedFDerivWithin ℝ k f.extend Ω x‖ ≤ C := by
  rw [derivNorm, csSup_le_iff (bddAbove_norm_iteratedFDerivWithin hΩ hΩu hkm f) (hΩne.image _)]
  simp only [mem_image, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂]

/-- The order-zero derivative norm is the supremum of `‖f.extend x‖` over `x ∈ Ω`. -/
theorem derivNorm_zero_eq_sSup_norm (f : CompactContDiffMap m Ω F) :
    derivNorm 0 f = sSup ((fun x ↦ ‖f.extend x‖) '' Ω) := by
  simp only [derivNorm, norm_iteratedFDerivWithin_zero]

/-- For compact `Ω` with `UniqueDiffOn ℝ Ω`, the pointwise norm `‖f x‖` is bounded by
`derivNorm 0 f`. -/
theorem norm_apply_le_derivNorm_zero (hΩ : IsCompact Ω) (hΩu : UniqueDiffOn ℝ Ω)
    (f : CompactContDiffMap m Ω F) (x : Ω) :
    ‖f x‖ ≤ derivNorm 0 f := by
  have h := norm_iteratedFDerivWithin_le_derivNorm hΩ hΩu (by simp : ((0 : ℕ) : ℕ∞) ≤
    m) f x.property
  rwa [norm_iteratedFDerivWithin_zero, f.extend_coe] at h

/-- On a set `Ω` with `UniqueDiffOn ℝ Ω`, the order-one derivative norm is the supremum of
operator norms `‖fderivWithin ℝ f.extend Ω x‖` over `x ∈ Ω`. -/
theorem derivNorm_one_eq_sSup_fderivWithin (hΩu : UniqueDiffOn ℝ Ω)
    (f : CompactContDiffMap m Ω F) :
    derivNorm 1 f = sSup ((fun x ↦ ‖fderivWithin ℝ f.extend Ω x‖) '' Ω) := by
  refine congrArg sSup (Set.image_congr fun x hx ↦ ?_)
  exact norm_iteratedFDerivWithin_one f.extend (hΩu x hx)

/-- On a compact set `Ω` with `UniqueDiffOn ℝ Ω` and `1 ≤ m`, the operator norm of the Fréchet
derivative within `Ω` at every `x ∈ Ω` is bounded by `derivNorm 1 f`. -/
theorem norm_fderivWithin_le_derivNorm_one (hΩ : IsCompact Ω) (hΩu : UniqueDiffOn ℝ Ω)
    (h1m : (1 : ℕ∞) ≤ m) (f : CompactContDiffMap m Ω F) {x : E} (hx : x ∈ Ω) :
    ‖fderivWithin ℝ f.extend Ω x‖ ≤ derivNorm 1 f := by
  rw [← norm_iteratedFDerivWithin_one f.extend (hΩu x hx)]
  exact norm_iteratedFDerivWithin_le_derivNorm hΩ hΩu (by simpa using h1m) f hx

/-- `derivNorm k 0 = 0` for every `k : ℕ`. -/
@[simp, grind =]
theorem derivNorm_zero_map (k : ℕ) : derivNorm k (0 : CompactContDiffMap m Ω F) = 0 := by
  refine le_antisymm (derivNorm_le_of_forall_le 0 le_rfl fun x _ ↦ ?_) (derivNorm_nonneg k 0)
  rw [extend_zero]
  change ‖iteratedFDerivWithin ℝ k (fun _ : E ↦ (0 : F)) Ω x‖ ≤ 0
  cases k with
  | zero => simp
  | succ k => simp

/-- Subadditivity of `derivNorm k`. -/
theorem derivNorm_add_le (hΩ : IsCompact Ω) (hΩu : UniqueDiffOn ℝ Ω)
    {k : ℕ} (hkm : (k : ℕ∞) ≤ m) (f g : CompactContDiffMap m Ω F) :
    derivNorm k (f + g) ≤ derivNorm k f + derivNorm k g := by
  refine derivNorm_le_of_forall_le (f + g)
    (add_nonneg (derivNorm_nonneg k f) (derivNorm_nonneg k g)) fun x hx ↦ ?_
  have hkm' : (k : ℕ∞ω) ≤ (m : ℕ∞ω) := mod_cast hkm
  have hf : ContDiffWithinAt ℝ k f.extend Ω x :=
    (f.contDiffOn_extend.of_le hkm').contDiffWithinAt hx
  have hg : ContDiffWithinAt ℝ k g.extend Ω x :=
    (g.contDiffOn_extend.of_le hkm').contDiffWithinAt hx
  rw [extend_add, iteratedFDerivWithin_add_apply hf hg hΩu hx]
  exact (norm_add_le _ _).trans (add_le_add
    (norm_iteratedFDerivWithin_le_derivNorm hΩ hΩu hkm f hx)
    (norm_iteratedFDerivWithin_le_derivNorm hΩ hΩu hkm g hx))

/-- Scalar-multiplication bound for `derivNorm k` over any compatible normed field `𝕜`. -/
theorem derivNorm_smul_le {𝕜 : Type*} [NormedField 𝕜] [NormedSpace 𝕜 F] [SMulCommClass ℝ 𝕜 F]
    (hΩ : IsCompact Ω) (hΩu : UniqueDiffOn ℝ Ω) {k : ℕ} (hkm : (k : ℕ∞) ≤ m)
    (c : 𝕜) (f : CompactContDiffMap m Ω F) :
    derivNorm k (c • f) ≤ ‖c‖ * derivNorm k f := by
  refine derivNorm_le_of_forall_le (c • f)
    (mul_nonneg (norm_nonneg c) (derivNorm_nonneg k f)) fun x hx ↦ ?_
  have hkm' : (k : ℕ∞ω) ≤ (m : ℕ∞ω) := mod_cast hkm
  have hf : ContDiffWithinAt ℝ k f.extend Ω x :=
    (f.contDiffOn_extend.of_le hkm').contDiffWithinAt hx
  rw [extend_smul, iteratedFDerivWithin_const_smul_apply hf hΩu hx, norm_smul]
  exact mul_le_mul_of_nonneg_left (norm_iteratedFDerivWithin_le_derivNorm hΩ hΩu hkm f hx)
    (norm_nonneg c)

@[simp, grind =]
theorem ckNorm_zero (f : CompactContDiffMap m Ω F) : ckNorm 0 f = derivNorm 0 f := by
  simp [ckNorm]

/-- `ckNorm k f` is always nonnegative. -/
theorem ckNorm_nonneg (k : ℕ) (f : CompactContDiffMap m Ω F) : 0 ≤ ckNorm k f :=
  (derivNorm_nonneg 0 f).trans
    (Finset.le_sup' (fun j ↦ derivNorm j f) (Finset.mem_range.mpr (Nat.zero_lt_succ k)))

/-- For `j ≤ k`, `derivNorm j f ≤ ckNorm k f`. -/
theorem derivNorm_le_ckNorm {j k : ℕ} (hjk : j ≤ k) (f : CompactContDiffMap m Ω F) :
    derivNorm j f ≤ ckNorm k f :=
  Finset.le_sup' (fun i ↦ derivNorm i f) (Finset.mem_range.mpr (Nat.lt_succ_of_le hjk))

/-- Monotonicity of `ckNorm k f` in the derivative order `k`. -/
theorem ckNorm_mono {j k : ℕ} (hjk : j ≤ k) (f : CompactContDiffMap m Ω F) :
    ckNorm j f ≤ ckNorm k f :=
  Finset.sup'_le _ _ fun _ hi ↦
    derivNorm_le_ckNorm ((Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)).trans hjk) f

/-- Characterization of upper bounds on `ckNorm k f`. -/
theorem ckNorm_le_iff (k : ℕ) (f : CompactContDiffMap m Ω F) {C : ℝ} :
    ckNorm k f ≤ C ↔ ∀ j ≤ k, derivNorm j f ≤ C := by
  simp [ckNorm, Finset.sup'_le_iff]

@[simp, grind =]
theorem ckNorm_zero_map (k : ℕ) : ckNorm k (0 : CompactContDiffMap m Ω F) = 0 := by
  refine le_antisymm ((ckNorm_le_iff k 0).mpr fun j _ ↦ ?_) (ckNorm_nonneg k 0)
  simp

/-- Subadditivity of `ckNorm k`. -/
theorem ckNorm_add_le (hΩ : IsCompact Ω) (hΩu : UniqueDiffOn ℝ Ω)
    {k : ℕ} (hkm : (k : ℕ∞) ≤ m) (f g : CompactContDiffMap m Ω F) :
    ckNorm k (f + g) ≤ ckNorm k f + ckNorm k g := by
  rw [ckNorm_le_iff]
  intro j hjk
  have hjm : (j : ℕ∞) ≤ m := le_trans (by exact_mod_cast hjk) hkm
  exact (derivNorm_add_le hΩ hΩu hjm f g).trans
    (add_le_add (derivNorm_le_ckNorm hjk f) (derivNorm_le_ckNorm hjk g))

/-- Scalar-multiplication bound for `ckNorm k` over any compatible normed field `𝕜`. -/
theorem ckNorm_smul_le {𝕜 : Type*} [NormedField 𝕜] [NormedSpace 𝕜 F] [SMulCommClass ℝ 𝕜 F]
    (hΩ : IsCompact Ω) (hΩu : UniqueDiffOn ℝ Ω) {k : ℕ} (hkm : (k : ℕ∞) ≤ m)
    (c : 𝕜) (f : CompactContDiffMap m Ω F) :
    ckNorm k (c • f) ≤ ‖c‖ * ckNorm k f := by
  rw [ckNorm_le_iff]
  intro j hjk
  have hjm : (j : ℕ∞) ≤ m := le_trans (by exact_mod_cast hjk) hkm
  exact (derivNorm_smul_le hΩ hΩu hjm c f).trans
    (mul_le_mul_of_nonneg_left (derivNorm_le_ckNorm hjk f) (norm_nonneg c))

/-- The order-`k` derivative seminorm `f ↦ derivNorm k f` on `CompactContDiffMap m Ω F`. -/
@[no_expose]
def derivSeminorm (k : ℕ) (hΩ : IsCompact Ω) (hΩu : UniqueDiffOn ℝ Ω) (hkm : (k : ℕ∞) ≤ m) :
    Seminorm ℝ (CompactContDiffMap m Ω F) :=
  Seminorm.ofSMulLE (derivNorm k) (derivNorm_zero_map k) (derivNorm_add_le hΩ hΩu hkm)
    (derivNorm_smul_le hΩ hΩu hkm)

@[simp, grind =]
theorem derivSeminorm_apply (k : ℕ) (hΩ : IsCompact Ω) (hΩu : UniqueDiffOn ℝ Ω)
    (hkm : (k : ℕ∞) ≤ m) (f : CompactContDiffMap m Ω F) :
    derivSeminorm k hΩ hΩu hkm f = derivNorm k f := by
  rfl

/-- The `C^k` seminorm `f ↦ ckNorm k f` on `CompactContDiffMap m Ω F`. -/
@[no_expose]
def ckSeminorm (k : ℕ) (hΩ : IsCompact Ω) (hΩu : UniqueDiffOn ℝ Ω) (hkm : (k : ℕ∞) ≤ m) :
    Seminorm ℝ (CompactContDiffMap m Ω F) :=
  Seminorm.ofSMulLE (ckNorm k) (ckNorm_zero_map k) (ckNorm_add_le hΩ hΩu hkm)
    (ckNorm_smul_le hΩ hΩu hkm)

@[simp, grind =]
theorem ckSeminorm_apply (k : ℕ) (hΩ : IsCompact Ω) (hΩu : UniqueDiffOn ℝ Ω)
    (hkm : (k : ℕ∞) ≤ m) (f : CompactContDiffMap m Ω F) :
    ckSeminorm k hΩ hΩu hkm f = ckNorm k f := by
  rfl

/-- The order-`k` derivative seminorm over any compatible normed field `𝕜`. -/
@[no_expose]
def derivSeminormK (𝕜 : Type*) [NormedField 𝕜] [NormedSpace 𝕜 F] [SMulCommClass ℝ 𝕜 F]
    (k : ℕ) (hΩ : IsCompact Ω) (hΩu : UniqueDiffOn ℝ Ω) (hkm : (k : ℕ∞) ≤ m) :
    Seminorm 𝕜 (CompactContDiffMap m Ω F) :=
  Seminorm.ofSMulLE (derivNorm k) (derivNorm_zero_map k) (derivNorm_add_le hΩ hΩu hkm)
    (derivNorm_smul_le hΩ hΩu hkm)

@[simp, grind =]
theorem derivSeminormK_apply (𝕜 : Type*) [NormedField 𝕜] [NormedSpace 𝕜 F] [SMulCommClass ℝ 𝕜 F]
    (k : ℕ) (hΩ : IsCompact Ω) (hΩu : UniqueDiffOn ℝ Ω) (hkm : (k : ℕ∞) ≤ m)
    (f : CompactContDiffMap m Ω F) :
    derivSeminormK 𝕜 k hΩ hΩu hkm f = derivNorm k f := by
  rfl

/-- The family of order-`k` derivative seminorms indexed by `{k : ℕ // (k : ℕ∞) ≤ m}`. -/
def derivSeminormFamily (hΩ : IsCompact Ω) (hΩu : UniqueDiffOn ℝ Ω) :
    SeminormFamily ℝ (CompactContDiffMap m Ω F) {k : ℕ // (k : ℕ∞) ≤ m} :=
  fun k ↦ derivSeminorm k.val hΩ hΩu k.property

@[simp, grind =]
theorem derivSeminormFamily_apply (hΩ : IsCompact Ω) (hΩu : UniqueDiffOn ℝ Ω)
    (k : {k : ℕ // (k : ℕ∞) ≤ m}) :
    derivSeminormFamily (m := m) (F := F) hΩ hΩu k = derivSeminorm k.val hΩ hΩu k.property :=
  rfl

/-- The family of `C^k` seminorms indexed by `{k : ℕ // (k : ℕ∞) ≤ m}`. -/
def ckSeminormFamily (hΩ : IsCompact Ω) (hΩu : UniqueDiffOn ℝ Ω) :
    SeminormFamily ℝ (CompactContDiffMap m Ω F) {k : ℕ // (k : ℕ∞) ≤ m} :=
  fun k ↦ ckSeminorm k.val hΩ hΩu k.property

@[simp, grind =]
theorem ckSeminormFamily_apply (hΩ : IsCompact Ω) (hΩu : UniqueDiffOn ℝ Ω)
    (k : {k : ℕ // (k : ℕ∞) ≤ m}) :
    ckSeminormFamily (m := m) (F := F) hΩ hΩu k = ckSeminorm k.val hΩ hΩu k.property :=
  rfl

/-- The family of order-`k` derivative seminorms over any compatible normed field `𝕜`. -/
def derivSeminormFamilyK (𝕜 : Type*) [NormedField 𝕜] [NormedSpace 𝕜 F] [SMulCommClass ℝ 𝕜 F]
    (hΩ : IsCompact Ω) (hΩu : UniqueDiffOn ℝ Ω) :
    SeminormFamily 𝕜 (CompactContDiffMap m Ω F) {k : ℕ // (k : ℕ∞) ≤ m} :=
  fun k ↦ derivSeminormK 𝕜 k.val hΩ hΩu k.property

end DerivNorm

/-! ### Lipschitz equivalence on compact convex bodies -/

section LipschitzEquiv

variable {m : ℕ∞} {Ω : Set E} {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- On a compact convex set `Ω` with nonempty interior, every `f : CompactContDiffMap m Ω F` with
`1 ≤ m` is Lipschitz on `Ω` with constant `Real.toNNReal (derivNorm 1 f)`. -/
theorem lipschitzOnWith_of_derivNorm_one (hΩc : IsCompact Ω) (hΩv : Convex ℝ Ω)
    (hΩi : (interior Ω).Nonempty) (h1m : (1 : ℕ∞) ≤ m) (f : CompactContDiffMap m Ω F) :
    LipschitzOnWith (Real.toNNReal (derivNorm 1 f)) f.extend Ω := by
  have hΩu : UniqueDiffOn ℝ Ω := uniqueDiffOn_convex hΩv hΩi
  have hdiff : DifferentiableOn ℝ f.extend Ω :=
    f.contDiffOn_extend.differentiableOn (by
      have h1 : (1 : ℕ∞ω) ≤ (m : ℕ∞ω) := mod_cast h1m
      exact ne_of_gt (lt_of_lt_of_le (by simp) h1))
  refine hΩv.lipschitzOnWith_of_nnNorm_fderivWithin_le hdiff fun x hx ↦ ?_
  rw [← NNReal.coe_le_coe, coe_nnNorm, Real.coe_toNNReal _ (derivNorm_nonneg 1 f)]
  exact norm_fderivWithin_le_derivNorm_one hΩc hΩu h1m f hx

/-- Conversely, if `f.extend` is `K`-Lipschitz on a compact convex set `Ω` with nonempty interior
and `1 ≤ m`, then `derivNorm 1 f ≤ K`. -/
theorem derivNorm_one_le_of_lipschitzOnWith (hΩc : IsCompact Ω) (hΩv : Convex ℝ Ω)
    (hΩi : (interior Ω).Nonempty) (h1m : (1 : ℕ∞) ≤ m) {f : CompactContDiffMap m Ω F} {K : ℝ≥0}
    (hlip : LipschitzOnWith K f.extend Ω) :
    derivNorm 1 f ≤ K := by
  have hΩu : UniqueDiffOn ℝ Ω := uniqueDiffOn_convex hΩv hΩi
  have hΩne : Ω.Nonempty := hΩi.mono interior_subset
  rw [derivNorm_le_iff hΩc hΩu hΩne (by simpa using h1m) f]
  have hint : ∀ y ∈ interior Ω, ‖iteratedFDerivWithin ℝ 1 f.extend Ω y‖ ≤ (K : ℝ) := fun y hy ↦ by
    rw [norm_iteratedFDerivWithin_one f.extend (hΩu y (interior_subset hy)),
      fderivWithin_of_mem_nhds (mem_interior_iff_mem_nhds.mp hy)]
    exact norm_fderiv_le_of_lipschitzOn ℝ (mem_interior_iff_mem_nhds.mp hy) hlip
  have hcont : ContinuousOn (fun y ↦ ‖iteratedFDerivWithin ℝ 1 f.extend Ω y‖) Ω :=
    (f.contDiffOn_extend.continuousOn_iteratedFDerivWithin (mod_cast h1m) hΩu).norm
  have hcl : Ω = closure (interior Ω) :=
    (Set.closure_interior_eq_of_isCompact_convex hΩc hΩv hΩi).symm
  intro x hx
  have hx_cl : x ∈ closure (interior Ω) := hcl ▸ hx
  have hmem : ∀ᶠ y in 𝓝[interior Ω] x, ‖iteratedFDerivWithin ℝ 1 f.extend Ω y‖ ≤ (K : ℝ) :=
    eventually_nhdsWithin_of_forall fun y hy ↦ hint y hy
  have htend : Tendsto (fun y ↦ ‖iteratedFDerivWithin ℝ 1 f.extend Ω y‖) (𝓝[interior Ω] x)
      (𝓝 ‖iteratedFDerivWithin ℝ 1 f.extend Ω x‖) :=
    (hcont x hx).mono_left (nhdsWithin_mono x interior_subset)
  have hneBot : (𝓝[interior Ω] x).NeBot := mem_closure_iff_nhdsWithin_neBot.mp hx_cl
  exact le_of_tendsto htend hmem

/-- On a compact convex set `Ω` with nonempty interior and `1 ≤ m`, `derivNorm 1 f < 1` if and
only if `f.extend` is `K`-Lipschitz on `Ω` for some `K < 1`. -/
theorem derivNorm_one_lt_one_iff_exists_lipschitzOnWith (hΩc : IsCompact Ω) (hΩv : Convex ℝ Ω)
    (hΩi : (interior Ω).Nonempty) (h1m : (1 : ℕ∞) ≤ m) (f : CompactContDiffMap m Ω F) :
    derivNorm 1 f < 1 ↔ ∃ K : ℝ≥0, K < 1 ∧ LipschitzOnWith K f.extend Ω := by
  constructor
  · intro hlt
    refine ⟨Real.toNNReal (derivNorm 1 f), ?_,
      lipschitzOnWith_of_derivNorm_one hΩc hΩv hΩi h1m f⟩
    rw [← NNReal.coe_lt_coe, Real.coe_toNNReal _ (derivNorm_nonneg 1 f), NNReal.coe_one]
    exact hlt
  · rintro ⟨K, hK, hlip⟩
    exact (derivNorm_one_le_of_lipschitzOnWith hΩc hΩv hΩi h1m hlip).trans_lt
      (by exact_mod_cast hK)

end LipschitzEquiv

/-! ### Locally convex topology -/

section Topology

variable {m : ℕ∞} {Ω : Set E} {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- The locally convex `C^m` topology on `CompactContDiffMap m Ω F`, generated by the family of
derivative supremum seminorms `derivSeminormFamily hΩ hΩu`. -/
@[instance_reducible]
def topology (hΩ : IsCompact Ω) (hΩu : UniqueDiffOn ℝ Ω) :
    TopologicalSpace (CompactContDiffMap m Ω F) :=
  (derivSeminormFamily (m := m) (F := F) hΩ hΩu).moduleFilterBasis.topology'

/-- The topology `topology hΩ hΩu` is induced by `derivSeminormFamily hΩ hΩu`. -/
theorem withSeminorms_derivSeminormFamily (hΩ : IsCompact Ω) (hΩu : UniqueDiffOn ℝ Ω) :
    WithSeminorms (topology := topology (m := m) (F := F) hΩ hΩu)
      (derivSeminormFamily (m := m) (F := F) hΩ hΩu) :=
  @WithSeminorms.mk ℝ (CompactContDiffMap m Ω F) {k : ℕ // (k : ℕ∞) ≤ m} _ _ _
    (derivSeminormFamily (m := m) (F := F) hΩ hΩu) (topology hΩ hΩu) rfl

/-- `CompactContDiffMap m Ω F` with `topology hΩ hΩu` is a topological additive group. -/
theorem isTopologicalAddGroup (hΩ : IsCompact Ω) (hΩu : UniqueDiffOn ℝ Ω) :
    @IsTopologicalAddGroup (CompactContDiffMap m Ω F) (topology hΩ hΩu) _ :=
  let _ : TopologicalSpace (CompactContDiffMap m Ω F) := topology hΩ hΩu
  (withSeminorms_derivSeminormFamily (m := m) (F := F) hΩ hΩu).isTopologicalAddGroup

/-- `CompactContDiffMap m Ω F` with `topology hΩ hΩu` has continuous scalar multiplication for
every compatible normed field `𝕜`. -/
theorem continuousSMul {𝕜 : Type*} [NormedField 𝕜] [NormedSpace 𝕜 F] [SMulCommClass ℝ 𝕜 F]
    (hΩ : IsCompact Ω) (hΩu : UniqueDiffOn ℝ Ω) :
    @ContinuousSMul 𝕜 (CompactContDiffMap m Ω F) _ _ (topology hΩ hΩu) := by
  let _ : TopologicalSpace (CompactContDiffMap m Ω F) := topology hΩ hΩu
  have _ : IsTopologicalAddGroup (CompactContDiffMap m Ω F) := isTopologicalAddGroup hΩ hΩu
  have hK : WithSeminorms (derivSeminormFamilyK (m := m) (F := F) 𝕜 hΩ hΩu) := by
    have hR := withSeminorms_derivSeminormFamily (m := m) (F := F) hΩ hΩu
    rw [SeminormFamily.withSeminorms_iff_nhds_eq_iInf] at hR ⊢
    rw [hR]
    rfl
  exact hK.continuousSMul

/-- `CompactContDiffMap m Ω F` with `topology hΩ hΩu` is a locally convex real vector space. -/
theorem locallyConvexSpace (hΩ : IsCompact Ω) (hΩu : UniqueDiffOn ℝ Ω) :
    @LocallyConvexSpace ℝ (CompactContDiffMap m Ω F) _ _ _ _ (topology hΩ hΩu) :=
  let _ : TopologicalSpace (CompactContDiffMap m Ω F) := topology hΩ hΩu
  (withSeminorms_derivSeminormFamily (m := m) (F := F) hΩ hΩu).toLocallyConvexSpace

/-- The `C^k` seminorm family `ckSeminormFamily hΩ hΩu` induces the exact same locally convex
topology `topology hΩ hΩu` as `derivSeminormFamily hΩ hΩu`. -/
theorem withSeminorms_ckSeminormFamily (hΩ : IsCompact Ω) (hΩu : UniqueDiffOn ℝ Ω) :
    WithSeminorms (topology := topology (m := m) (F := F) hΩ hΩu)
      (ckSeminormFamily (m := m) (F := F) hΩ hΩu) := by
  let _ : TopologicalSpace (CompactContDiffMap m Ω F) := topology hΩ hΩu
  have _ : IsTopologicalAddGroup (CompactContDiffMap m Ω F) := isTopologicalAddGroup hΩ hΩu
  have hderiv := withSeminorms_derivSeminormFamily (m := m) (F := F) hΩ hΩu
  rw [SeminormFamily.withSeminorms_iff_nhds_eq_iInf] at hderiv ⊢
  rw [hderiv]
  refine le_antisymm ?_ ?_
  · refine le_iInf fun k ↦ ?_
    have hcont : Continuous (ckSeminorm (m := m) (F := F) k.val hΩ hΩu k.property) := by
      let s : Finset {j : ℕ // (j : ℕ∞) ≤ m} :=
        (Finset.range (k.val + 1)).attach.image fun j ↦
          ⟨j.val,
            le_trans (by exact_mod_cast (Nat.lt_succ_iff.mp
            (Finset.mem_range.mp j.property))) k.property⟩
      have hEq : ckSeminorm (m := m) (F := F) k.val hΩ hΩu k.property =
          s.sup (derivSeminormFamily (m := m) (F := F) hΩ hΩu) := by
        ext f
        refine le_antisymm ?_ ?_
        · rw [ckSeminorm_apply, ckNorm_le_iff]
          intro j hjk
          have hj_mem : ⟨j, le_trans (by exact_mod_cast hjk) k.property⟩ ∈ s := by
            refine Finset.mem_image.mpr ?_
            exact ⟨⟨j, Finset.mem_range.mpr (Nat.lt_succ_of_le hjk)⟩, Finset.mem_attach _ _, rfl⟩
          exact Seminorm.le_finset_sup_apply
            (p := derivSeminormFamily (m := m) (F := F) hΩ hΩu) (x := f) hj_mem
        · rw [ckSeminorm_apply]
          refine Seminorm.finset_sup_apply_le (ckNorm_nonneg k.val f) fun i hi ↦ ?_
          obtain ⟨⟨j, hj⟩, -, rfl⟩ := Finset.mem_image.mp hi
          exact derivNorm_le_ckNorm (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)) f
      rw [hEq]
      exact WithSeminorms.continuous_finsetSup_seminorm
        (withSeminorms_derivSeminormFamily (m := m) (F := F) hΩ hΩu) s
    have htend : Tendsto (ckSeminorm (m := m) (F := F) k.val hΩ hΩu k.property) (𝓝 0) (𝓝 0) := by
      simpa [map_zero] using hcont.tendsto 0
    rw [hderiv] at htend
    exact tendsto_iff_comap.mp htend
  · refine le_iInf fun k ↦ ?_
    refine iInf_le_of_le k ?_
    intro U hU
    rw [Filter.mem_comap] at hU ⊢
    obtain ⟨V, hV, hVU⟩ := hU
    obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp hV
    refine ⟨Metric.ball (0 : ℝ) ε, Metric.ball_mem_nhds 0 hε, fun f hf ↦ hVU (hball ?_)⟩
    have hle : derivNorm k.val f ≤ ckNorm k.val f := derivNorm_le_ckNorm le_rfl f
    have hck_abs : |ckNorm k.val f| = ckNorm k.val f := abs_of_nonneg (ckNorm_nonneg k.val f)
    have hf' : ckNorm k.val f < ε := by
      simpa [ckSeminorm_apply, Metric.mem_ball, Real.dist_eq, sub_zero, hck_abs] using hf
    simpa [derivSeminorm_apply, Metric.mem_ball, Real.dist_eq, sub_zero,
      abs_of_nonneg (derivNorm_nonneg k.val f)] using hle.trans_lt hf'

/-- `CompactContDiffMap m Ω F` with `topology hΩ hΩu` is Hausdorff (`T₂`). -/
theorem t2Space (hΩ : IsCompact Ω) (hΩu : UniqueDiffOn ℝ Ω) :
    @T2Space (CompactContDiffMap m Ω F) (topology hΩ hΩu) := by
  let _ : TopologicalSpace (CompactContDiffMap m Ω F) := topology hΩ hΩu
  have _ : IsTopologicalAddGroup (CompactContDiffMap m Ω F) := isTopologicalAddGroup hΩ hΩu
  have _ : T1Space (CompactContDiffMap m Ω F) := by
    refine (withSeminorms_derivSeminormFamily (m := m) (F := F) hΩ hΩu).T1_of_separating
      fun f hf ↦ ?_
    have hex : ∃ x : Ω, f x ≠ 0 := by
      by_contra h
      push Not at h
      exact hf (CompactContDiffMap.ext h)
    obtain ⟨x, hx⟩ := hex
    refine ⟨⟨0, by simp⟩, ne_of_gt ?_⟩
    exact lt_of_lt_of_le (norm_pos_iff.mpr hx) (norm_apply_le_derivNorm_zero hΩ hΩu f x)
  infer_instance

/-- Point evaluation `f ↦ f x` is continuous with respect to `topology hΩ hΩu`. -/
theorem continuous_eval (hΩ : IsCompact Ω) (hΩu : UniqueDiffOn ℝ Ω) (x : Ω) :
    @Continuous (CompactContDiffMap m Ω F) F (topology hΩ hΩu) _ (fun f ↦ f x) := by
  let _ : TopologicalSpace (CompactContDiffMap m Ω F) := topology hΩ hΩu
  let L : CompactContDiffMap m Ω F →ₗ[ℝ] F :=
    { toFun := fun f ↦ f x
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  refine WithSeminorms.continuous_of_isBounded
    (withSeminorms_derivSeminormFamily (m := m) (F := F) hΩ hΩu) (norm_withSeminorms ℝ F) L
    fun _ ↦ ⟨{⟨0, by simp⟩}, 1, fun f ↦ ?_⟩
  simpa [L] using norm_apply_le_derivNorm_zero hΩ hΩu f x

/-- The derivative norm `f ↦ derivNorm k f` is continuous on `CompactContDiffMap m Ω F` for every
`k ≤ m`. -/
theorem continuous_derivNorm (hΩ : IsCompact Ω) (hΩu : UniqueDiffOn ℝ Ω)
    {k : ℕ} (hkm : (k : ℕ∞) ≤ m) :
    @Continuous (CompactContDiffMap m Ω F) ℝ (topology hΩ hΩu) _ (derivNorm k) :=
  let _ : TopologicalSpace (CompactContDiffMap m Ω F) := topology hΩ hΩu
  (withSeminorms_derivSeminormFamily (m := m) (F := F) hΩ hΩu).continuous_seminorm ⟨k, hkm⟩

/-- The `C^k` norm `f ↦ ckNorm k f` is continuous on `CompactContDiffMap m Ω F` for every
`k ≤ m`. -/
theorem continuous_ckNorm (hΩ : IsCompact Ω) (hΩu : UniqueDiffOn ℝ Ω)
    {k : ℕ} (hkm : (k : ℕ∞) ≤ m) :
    @Continuous (CompactContDiffMap m Ω F) ℝ (topology hΩ hΩu) _ (ckNorm k) :=
  let _ : TopologicalSpace (CompactContDiffMap m Ω F) := topology hΩ hΩu
  (withSeminorms_ckSeminormFamily (m := m) (F := F) hΩ hΩu).continuous_seminorm ⟨k, hkm⟩

/-- For `1 ≤ m`, the set `{f | derivNorm 1 f < 1}` is an open neighborhood of `0` in
`topology hΩ hΩu`. -/
theorem isOpen_derivNorm_one_lt_one (hΩ : IsCompact Ω) (hΩu : UniqueDiffOn ℝ Ω)
    (h1m : (1 : ℕ∞) ≤ m) :
    @IsOpen (CompactContDiffMap m Ω F) (topology hΩ hΩu) {f | derivNorm 1 f < 1} ∧
      (0 : CompactContDiffMap m Ω F) ∈ {f | derivNorm 1 f < 1} := by
  let _ : TopologicalSpace (CompactContDiffMap m Ω F) := topology hΩ hΩu
  refine ⟨isOpen_Iio.preimage (continuous_derivNorm hΩ hΩu (by simpa using h1m)), ?_⟩
  simp

/-- Compact-open `C^k` seminorm bound: for any compact subset `K ⊆ Ω × (Fin k → E)`, there exists
`r > 0` such that `‖D^k_Ω f(z.1) z.2‖ ≤ r ^ k * derivNorm k f` for every
`f : CompactContDiffMap m Ω F` and every `z ∈ K`. -/
theorem exists_compact_iteratedFDerivWithin_bound (hΩ : IsCompact Ω) (hΩu : UniqueDiffOn ℝ Ω)
    {k : ℕ} (hkm : (k : ℕ∞) ≤ m) {K : Set (E × (Fin k → E))} (hKc : IsCompact K)
    (hKΩ : ∀ z ∈ K, z.1 ∈ Ω) :
    ∃ r : ℝ, 0 < r ∧ ∀ (f : CompactContDiffMap m Ω F), ∀ z ∈ K,
      ‖iteratedFDerivWithin ℝ k f.extend Ω z.1 z.2‖ ≤ r ^ k * derivNorm k f := by
  have hS_bdd : Bornology.IsBounded (Prod.snd '' K) :=
    (hKc.image continuous_snd).isBounded
  obtain ⟨R, hR⟩ := hS_bdd.subset_closedBall (0 : Fin k → E)
  refine ⟨max R 1, lt_of_lt_of_le zero_lt_one (le_max_right R 1), fun f z hz ↦ ?_⟩
  have hz_norm : ‖z.2‖ ≤ max R 1 := by
    have hmem : z.2 ∈ Metric.closedBall (0 : Fin k → E) R := hR ⟨z, hz, rfl⟩
    rw [Metric.mem_closedBall, dist_zero_right] at hmem
    exact hmem.trans (le_max_left R 1)
  calc
    ‖iteratedFDerivWithin ℝ k f.extend Ω z.1 z.2‖
        ≤ ‖iteratedFDerivWithin ℝ k f.extend Ω z.1‖ * (max R 1) ^ k :=
          (iteratedFDerivWithin ℝ k f.extend Ω z.1).le_opNorm_mul_pow_of_le hz_norm
    _ = (max R 1) ^ k * ‖iteratedFDerivWithin ℝ k f.extend Ω z.1‖ := mul_comm _ _
    _ ≤ (max R 1) ^ k * derivNorm k f :=
          mul_le_mul_of_nonneg_left
            (norm_iteratedFDerivWithin_le_derivNorm hΩ hΩu hkm f (hKΩ z hz))
            (by positivity)

end Topology

/-! ### Boundary-vanishing closed subspace -/

section BoundaryVanishing

/-- The real vector subspace of `C^m` maps on `Ω` that vanish pointwise on the topological
frontier `frontier Ω`. -/
def boundaryVanishingSubmodule (m : ℕ∞) (Ω : Set E) (F : Type*)
    [NormedAddCommGroup F] [NormedSpace ℝ F] :
    Submodule ℝ (CompactContDiffMap m Ω F) where
  carrier := {f | ∀ x : Ω, x.val ∈ frontier Ω → f x = 0}
  add_mem' hf hg x hx := by simp [hf x hx, hg x hx]
  zero_mem' _ _ := rfl
  smul_mem' c f hf x hx := by simp [hf x hx]

variable {m : ℕ∞} {Ω : Set E} {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

@[simp, grind =]
theorem mem_boundaryVanishingSubmodule_iff {f : CompactContDiffMap m Ω F} :
    f ∈ boundaryVanishingSubmodule m Ω F ↔ ∀ x : Ω, x.val ∈ frontier Ω → f x = 0 :=
  Iff.rfl

/-- The boundary-vanishing subspace `boundaryVanishingSubmodule m Ω F` is closed in
`topology hΩ hΩu`. -/
theorem isClosed_boundaryVanishingSubmodule (hΩ : IsCompact Ω) (hΩu : UniqueDiffOn ℝ Ω) :
    @IsClosed (CompactContDiffMap m Ω F) (topology hΩ hΩu)
      (boundaryVanishingSubmodule m Ω F : Set (CompactContDiffMap m Ω F)) := by
  let _ : TopologicalSpace (CompactContDiffMap m Ω F) := topology hΩ hΩu
  have hEq : (boundaryVanishingSubmodule m Ω F : Set (CompactContDiffMap m Ω F)) =
      ⋂ x : {x : Ω // (x : E) ∈ frontier Ω}, {f | f x.val = 0} := by
    ext f
    simp only [SetLike.mem_coe, mem_boundaryVanishingSubmodule_iff, mem_iInter, mem_ofPred_eq,
      Subtype.forall]
  rw [hEq]
  exact isClosed_iInter fun x ↦ isClosed_eq (continuous_eval hΩ hΩu x.val) continuous_const

end BoundaryVanishing

/-! ### Non-vacuity witness -/

section NonVacuity

/-- Concrete non-vacuity witness on the unit interval `[0, 1]`: the smooth function
`f(x) = (1 / 2) * x * (1 - x)` lies in `boundaryVanishingSubmodule (⊤ : ℕ∞) (Icc 0 1) ℝ`, is
nonzero, and satisfies `derivNorm 1 f = 1 / 2 < 1`. -/
theorem exists_nontrivial_boundaryVanishing_unitInterval :
    ∃ f : CompactSmoothMap (Icc (0 : ℝ) 1) ℝ,
      f ∈ boundaryVanishingSubmodule (⊤ : ℕ∞) (Icc (0 : ℝ) 1) ℝ ∧
      f ≠ 0 ∧
      derivNorm 1 f = 1 / 2 ∧
      derivNorm 1 f < 1 := by
  let g : ℝ → ℝ := fun x ↦ (1 / 2 : ℝ) * x * (1 - x)
  have hg : ContDiff ℝ (((⊤ : ℕ∞) : ℕ∞ω)) g := by
    fun_prop
  let f : CompactSmoothMap (Icc (0 : ℝ) 1) ℝ := ofContDiff g hg
  have hΩc : IsCompact (Icc (0 : ℝ) 1) := isCompact_Icc
  have hΩu : UniqueDiffOn ℝ (Icc (0 : ℝ) 1) := uniqueDiffOn_Icc zero_lt_one
  have hfr : frontier (Icc (0 : ℝ) 1) = {0, 1} := frontier_Icc (le_of_lt zero_lt_one)
  have hf_mem : f ∈ boundaryVanishingSubmodule (⊤ : ℕ∞) (Icc (0 : ℝ) 1) ℝ := by
    intro x hx
    rw [hfr] at hx
    rcases hx with hx0 | hx1
    · simp [f, g, hx0]
    · simp only [mem_singleton_iff] at hx1
      simp [f, g, hx1]
  have hf_ne : f ≠ 0 := by
    intro h0
    have hval := congrArg (fun u : CompactSmoothMap (Icc (0 : ℝ) 1) ℝ ↦
      u ⟨(1 / 2 : ℝ), by norm_num⟩) h0
    norm_num [f, g] at hval
  have hderiv_val : ∀ x ∈ Icc (0 : ℝ) 1,
      ‖fderivWithin ℝ f.extend (Icc (0 : ℝ) 1) x‖ = |1 / 2 - x| := fun x hx ↦ by
    have hcongr : fderivWithin ℝ f.extend (Icc (0 : ℝ) 1) x =
        fderivWithin ℝ g (Icc (0 : ℝ) 1) x :=
      fderivWithin_extend_eq_of_eqOn f (fun _ ↦ rfl) hx
    have hhas : HasDerivAt g (1 / 2 - x) x := by
      have h1 : HasDerivAt (fun t : ℝ ↦ (1 / 2 : ℝ) * t) ((1 / 2 : ℝ) * 1) x :=
        (hasDerivAt_id x).const_mul (1 / 2 : ℝ)
      have h2 : HasDerivAt (fun t : ℝ ↦ 1 - t) (0 - 1) x :=
        (hasDerivAt_const x (1 : ℝ)).sub (hasDerivAt_id x)
      convert h1.mul h2 using 1
      ring
    rw [hcongr, ← norm_derivWithin_eq_norm_fderivWithin,
      (hhas.hasDerivWithinAt).derivWithin (hΩu x hx), Real.norm_eq_abs]
  have hdn : derivNorm 1 f = 1 / 2 := by
    refine le_antisymm ?_ ?_
    · refine derivNorm_le_of_forall_le f (by norm_num) fun x hx ↦ ?_
      rw [norm_iteratedFDerivWithin_one f.extend (hΩu x hx), hderiv_val x hx, abs_le]
      constructor <;> linarith [hx.1, hx.2]
    · have h0_mem : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := by norm_num
      have hle := norm_fderivWithin_le_derivNorm_one hΩc hΩu (le_top) f h0_mem
      rw [hderiv_val 0 h0_mem] at hle
      norm_num at hle
      exact hle
  exact ⟨f, hf_mem, hf_ne, hdn, by linarith⟩

end NonVacuity

end CompactContDiffMap

end LocallyConvex
