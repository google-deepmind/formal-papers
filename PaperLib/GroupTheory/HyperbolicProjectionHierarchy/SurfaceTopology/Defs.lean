module

public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.Combinatorics.SimpleGraph.Cayley
public import Mathlib.GroupTheory.GroupAction.FixingSubgroup
public import Mathlib.Topology.OpenPartialHomeomorph.Defs
public import TauCeti.Topology.Homotopy.Isotopy.Basic

import PaperLib.GroupTheory.HyperbolicProjectionHierarchy.TightGeodesic.Basic
import PaperLib.GroupTheory.HyperbolicProjectionHierarchy.TightGeodesic.FineGraph
import PaperLib.GroupTheory.HyperbolicProjectionHierarchy.TightGeodesic.RipsHyperbolic
import TauCeti.AlgebraicTopology.Singular.InvarianceOfDomain
import TauCeti.GroupTheory.GroupAction.FixingSubgroup
import TauCeti.Topology.Homotopy.AmbientIsotopyConj

/-!
# Topological Surfaces with Boundary, Relative Mapping Class Groups, and Threshold Graphs

This module develops the general topological and combinatorial foundations for subsurface
projection hierarchies of mapping class groups:

1. **Topological $2$-manifolds with boundary and surface complexity**:
   - `TopologicalSpace.IsSurfaceWithBoundary` and `TopologicalSpace.manifoldBoundary2`: Hausdorff,
     second-countable spaces locally modeled on $\mathbb{R} \times [0, \infty)$ and their intrinsic
     manifold boundary (`TopologicalSpace.notMem_manifoldBoundary2_of_exists_planeChart`).
   - `TopologicalSpace.surfaceComplexity`: $\xi(g, b, n) = 3g - 3 + b + n \in \mathbb{Z}$.
2. **Relative isotopy and relative mapping class groups**:
   - `Homeomorph.IsRelIsotopic`, bridged to continuous slice families on compact Hausdorff spaces
     (`Homeomorph.isRelIsotopic_iff_exists_continuous`) and to `TauCeti.AmbientIsotopy`
     (`Homeomorph.isRelIsotopic_one_left_iff_exists_ambientIsotopy`).
   - `Homeomorph.relIsotopyIdentitySubgroup` and `Homeomorph.RelMappingClassGroup`: the normal
     subgroup $\mathrm{Homeo}_0(X, A) \trianglelefteq \mathrm{Homeo}(X, A)$ and quotient group
     $\mathrm{Mod}(X, A) = \mathrm{Homeo}(X, A) / \mathrm{Homeo}_0(X, A)$.
3. **Threshold intersection graphs**: `SimpleGraph.thresholdGraph` and its integer tree realization.

## Main declarations

- `TopologicalSpace.IsSurfaceWithBoundary`, `TopologicalSpace.manifoldBoundary2`,
  `TopologicalSpace.notMem_manifoldBoundary2_of_exists_planeChart`,
  `TopologicalSpace.not_isSurfaceWithBoundary_fin_two`, `TopologicalSpace.surfaceComplexity`
- `Homeomorph.IsRelIsotopic`, `Homeomorph.isRelIsotopic_iff_exists_continuous`,
  `Homeomorph.isRelIsotopic_one_left_iff_exists_ambientIsotopy`,
  `Homeomorph.relIsotopyIdentitySubgroup`, `Homeomorph.RelMappingClassGroup`,
  `Homeomorph.RelMappingClassGroup.mk`, `Homeomorph.subsingleton_relMappingClassGroup_univ`
- `SimpleGraph.thresholdGraph`, `SimpleGraph.thresholdGraph_adj_iff_of_symm`,
  `SimpleGraph.thresholdGraph_int_natAbs_one`, `SimpleGraph.thresholdGraphIntNatAbsIso`,
  `SimpleGraph.isTree_thresholdGraph_int_natAbs_one`
-/

@[expose] public section

open scoped unitInterval

/-! ### 1. Topological $2$-Manifolds with Boundary and Surface Complexity -/

namespace TopologicalSpace

/-- A topological space `X` is a *topological $2$-manifold with boundary* if `X` is Hausdorff,
second-countable, and every point `x : X` belongs to the source of an open partial homeomorphism
from `X` to the closed upper half-plane `ℝ × Set.Ici (0 : ℝ)`. -/
def IsSurfaceWithBoundary (X : Type*) [TopologicalSpace X] : Prop :=
  T2Space X ∧ SecondCountableTopology X ∧
    ∀ x : X, ∃ φ : OpenPartialHomeomorph X (ℝ × Set.Ici (0 : ℝ)), x ∈ φ.source

/-- Definitional unfolding of `TopologicalSpace.IsSurfaceWithBoundary`. -/
theorem isSurfaceWithBoundary_def (X : Type*) [TopologicalSpace X] :
    IsSurfaceWithBoundary X =
      (T2Space X ∧ SecondCountableTopology X ∧
        ∀ x : X, ∃ φ : OpenPartialHomeomorph X (ℝ × Set.Ici (0 : ℝ)), x ∈ φ.source) := rfl

/-- Characterization of `TopologicalSpace.IsSurfaceWithBoundary` in terms of `T2Space`,
`SecondCountableTopology`, and open half-plane charts. -/
@[simp, grind =]
theorem isSurfaceWithBoundary_iff (X : Type*) [TopologicalSpace X] :
    IsSurfaceWithBoundary X ↔
      T2Space X ∧ SecondCountableTopology X ∧
        ∀ x : X, ∃ φ : OpenPartialHomeomorph X (ℝ × Set.Ici (0 : ℝ)), x ∈ φ.source := Iff.rfl

/-- Every topological $2$-manifold with boundary is Hausdorff. -/
theorem IsSurfaceWithBoundary.t2Space {X : Type*} [TopologicalSpace X]
    (hX : IsSurfaceWithBoundary X) : T2Space X := hX.1

/-- Every topological $2$-manifold with boundary is second-countable. -/
theorem IsSurfaceWithBoundary.secondCountableTopology {X : Type*} [TopologicalSpace X]
    (hX : IsSurfaceWithBoundary X) : SecondCountableTopology X := hX.2.1

/-- Every point of a topological $2$-manifold with boundary admits an open chart into
`ℝ × Set.Ici (0 : ℝ)`. -/
theorem IsSurfaceWithBoundary.exists_chart {X : Type*} [TopologicalSpace X]
    (hX : IsSurfaceWithBoundary X) (x : X) :
    ∃ φ : OpenPartialHomeomorph X (ℝ × Set.Ici (0 : ℝ)), x ∈ φ.source := hX.2.2 x

/-- Being a topological $2$-manifold with boundary is invariant under homeomorphisms. -/
theorem _root_.Homeomorph.isSurfaceWithBoundary_iff {X Y : Type*}
    [TopologicalSpace X] [TopologicalSpace Y] (e : X ≃ₜ Y) :
    IsSurfaceWithBoundary X ↔ IsSurfaceWithBoundary Y := by
  refine ⟨fun ⟨hT2, hSC, hChart⟩ ↦ ?_, fun ⟨hT2, hSC, hChart⟩ ↦ ?_⟩
  · have : T2Space X := hT2
    have : SecondCountableTopology X := hSC
    refine ⟨e.symm.isEmbedding.t2Space, e.symm.secondCountableTopology, fun y ↦ ?_⟩
    obtain ⟨φ, hx⟩ := hChart (e.symm y)
    exact ⟨e.symm.toOpenPartialHomeomorph.trans φ, trivial, hx⟩
  · have : T2Space Y := hT2
    have : SecondCountableTopology Y := hSC
    refine ⟨e.isEmbedding.t2Space, e.secondCountableTopology, fun x ↦ ?_⟩
    obtain ⟨φ, hy⟩ := hChart (e x)
    exact ⟨e.toOpenPartialHomeomorph.trans φ, trivial, hy⟩

/-- The closed upper half-plane `ℝ × Set.Ici (0 : ℝ)` is a topological $2$-manifold with
boundary. -/
theorem isSurfaceWithBoundary_upperHalfPlane :
    IsSurfaceWithBoundary (ℝ × Set.Ici (0 : ℝ)) :=
  ⟨inferInstance, inferInstance, fun p ↦ ⟨OpenPartialHomeomorph.refl _, Set.mem_univ p⟩⟩

/-- Negative `[Nontrivial]` witness: the discrete two-point space `Fin 2` is not a topological
$2$-manifold with boundary. -/
theorem not_isSurfaceWithBoundary_fin_two : ¬ IsSurfaceWithBoundary (Fin 2) := by
  rintro ⟨-, -, hex⟩
  obtain ⟨φ, h0⟩ := hex 0
  have hopen_zero : IsOpen (φ.target ∩ φ.symm ⁻¹' ({0} : Set (Fin 2))) :=
    φ.continuousOn_invFun.isOpen_inter_preimage φ.open_target (isOpen_discrete _)
  have hmem_p : φ 0 ∈ φ.target ∩ φ.symm ⁻¹' ({0} : Set (Fin 2)) :=
    ⟨φ.map_source h0, by simp [φ.left_inv h0]⟩
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hopen_zero (φ 0) hmem_p
  let q : ℝ × Set.Ici (0 : ℝ) := ((φ 0).1 + ε / 2, (φ 0).2)
  have hdist : dist q (φ 0) < ε := by
    rw [Prod.dist_eq, Subtype.dist_eq, dist_self, Real.dist_eq]
    have habs : |(φ 0).1 + ε / 2 - (φ 0).1| = ε / 2 := by
      rw [add_sub_cancel_left, abs_of_pos (half_pos hε)]
    rw [habs, max_eq_left (half_pos hε).le]
    exact half_lt_self hε
  obtain ⟨hq_tgt, hq_pre⟩ := hball (Metric.mem_ball.mpr hdist)
  have hq_eq : q = φ 0 :=
    (φ.right_inv hq_tgt).symm.trans (congrArg φ (Set.mem_singleton_iff.mp hq_pre))
  have h1 : (φ 0).1 + ε / 2 = (φ 0).1 := congrArg Prod.fst hq_eq
  linarith

/-- The *manifold boundary* $\partial X \subseteq X$ of a topological space `X` modeled on the
closed upper half-plane, consisting of points `x` admitting an open partial homeomorphism `φ` into
`ℝ × Set.Ici (0 : ℝ)` with `x ∈ φ.source` and `(φ x).2.1 = 0`. -/
def manifoldBoundary2 (X : Type*) [TopologicalSpace X] : Set X :=
  {x : X | ∃ φ : OpenPartialHomeomorph X (ℝ × Set.Ici (0 : ℝ)),
    x ∈ φ.source ∧ (φ x).2.val = 0}

/-- Definitional unfolding of `TopologicalSpace.manifoldBoundary2`. -/
theorem manifoldBoundary2_def (X : Type*) [TopologicalSpace X] :
    manifoldBoundary2 X =
      {x : X | ∃ φ : OpenPartialHomeomorph X (ℝ × Set.Ici (0 : ℝ)),
        x ∈ φ.source ∧ (φ x).2.val = 0} := rfl

/-- A point `x : X` belongs to `manifoldBoundary2 X` if and only if it lies in the source of an
open half-plane chart sending `x` to the boundary line `y = 0`. -/
@[simp, grind =]
theorem mem_manifoldBoundary2_iff {X : Type*} [TopologicalSpace X] (x : X) :
    x ∈ manifoldBoundary2 X ↔
      ∃ φ : OpenPartialHomeomorph X (ℝ × Set.Ici (0 : ℝ)),
        x ∈ φ.source ∧ (φ x).2.val = 0 := Iff.rfl

/-- Homeomorphisms preserve membership in `manifoldBoundary2`. -/
theorem _root_.Homeomorph.mem_manifoldBoundary2_iff {X Y : Type*}
    [TopologicalSpace X] [TopologicalSpace Y] (e : X ≃ₜ Y) (x : X) :
    e x ∈ manifoldBoundary2 Y ↔ x ∈ manifoldBoundary2 X := by
  refine ⟨fun ⟨φ, hy, hy0⟩ ↦ ⟨e.toOpenPartialHomeomorph.trans φ, ⟨trivial, hy⟩, hy0⟩, ?_⟩
  rintro ⟨φ, hx, hx0⟩
  exact ⟨e.symm.toOpenPartialHomeomorph.trans φ, ⟨trivial, by simpa using hx⟩, by simpa using hx0⟩

/-- A homeomorphism maps `manifoldBoundary2 X` onto `manifoldBoundary2 Y`. -/
@[simp]
theorem _root_.Homeomorph.image_manifoldBoundary2 {X Y : Type*}
    [TopologicalSpace X] [TopologicalSpace Y] (e : X ≃ₜ Y) :
    e '' manifoldBoundary2 X = manifoldBoundary2 Y := by
  ext y
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact (e.mem_manifoldBoundary2_iff x).mpr hx
  · intro hy
    exact ⟨e.symm y, (e.mem_manifoldBoundary2_iff (e.symm y)).mp (by simpa using hy),
      e.apply_symm_apply y⟩

/-- Topological invariance of the $2$-manifold boundary: no point admitting an open partial
homeomorphism into `ℝ × ℝ` belongs to `manifoldBoundary2 X`. -/
theorem notMem_manifoldBoundary2_of_exists_planeChart {X : Type*} [TopologicalSpace X] {x : X}
    (ψ : OpenPartialHomeomorph X (ℝ × ℝ)) (hx : x ∈ ψ.source) :
    x ∉ manifoldBoundary2 X := by
  rintro ⟨φ, hxφ, hφ0⟩
  let W : Set (ℝ × ℝ) := ψ.target ∩ ψ.symm ⁻¹' φ.source
  have hW : IsOpen W :=
    ψ.continuousOn_invFun.isOpen_inter_preimage ψ.open_target φ.open_source
  have hp₀ : ψ x ∈ W := ⟨ψ.map_source hx, by simp [ψ.left_inv hx, hxφ]⟩
  let g : ℝ × ℝ → ℝ × ℝ := fun q ↦ ((φ (ψ.symm q)).1, (φ (ψ.symm q)).2.val)
  have hg_cont : ContinuousOn g W := by
    have hsub : Continuous (fun p : ℝ × Set.Ici (0 : ℝ) ↦ (p.1, p.2.val)) :=
      continuous_fst.prodMk (continuous_subtypeVal.comp continuous_snd)
    exact hsub.comp_continuousOn
      (φ.continuousOn.comp (ψ.continuousOn_invFun.mono Set.inter_subset_left) fun _ hq ↦ hq.2)
  have hg_inj : Set.InjOn g W := by
    intro q₁ hq₁ q₂ hq₂ heq
    have h1 : (g q₁).1 = (g q₂).1 := congrArg Prod.fst heq
    have h2 : (g q₁).2 = (g q₂).2 := congrArg Prod.snd heq
    have hφ_eq : φ (ψ.symm q₁) = φ (ψ.symm q₂) := Prod.ext h1 (Subtype.ext h2)
    exact ψ.symm.injOn (ψ.symm_source ▸ hq₁.1) (ψ.symm_source ▸ hq₂.1)
      (φ.injOn hq₁.2 hq₂.2 hφ_eq)
  have hOpen : IsOpen (g '' W) :=
    hW.image_of_continuousOn_of_injOn (E := ℝ × ℝ) (F := ℝ × ℝ) hg_cont hg_inj rfl
  have hg₀ : g (ψ x) = ((φ x).1, 0) := by
    dsimp only [g]
    rw [ψ.left_inv hx, hφ0]
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hOpen ((φ x).1, 0) ⟨ψ x, hp₀, hg₀⟩
  let z : ℝ × ℝ := ((φ x).1, -ε / 2)
  have hz_mem : z ∈ g '' W := by
    apply hball
    rw [Metric.mem_ball, Prod.dist_eq, dist_self, Real.dist_eq]
    have habs : |-ε / 2 - 0| = ε / 2 := by
      rw [sub_zero, abs_div, abs_neg, abs_of_pos hε, abs_two]
    rw [habs, max_eq_right (half_pos hε).le]
    exact half_lt_self hε
  obtain ⟨q, -, hzq⟩ := hz_mem
  have hnonneg : (0 : ℝ) ≤ (φ (ψ.symm q)).2.val := (φ (ψ.symm q)).2.property
  have hneg : (φ (ψ.symm q)).2.val = -ε / 2 := congrArg Prod.snd hzq
  linarith

/-- The manifold boundary of the model closed upper half-plane `ℝ × Set.Ici (0 : ℝ)` is the
boundary line `{p | p.2.1 = 0}`. -/
@[simp]
theorem manifoldBoundary2_upperHalfPlane :
    manifoldBoundary2 (ℝ × Set.Ici (0 : ℝ)) = {p | p.2.val = 0} := by
  ext p
  rw [Set.mem_ofPred_eq]
  refine ⟨fun hp ↦ ?_, fun hp ↦ ⟨OpenPartialHomeomorph.refl _, Set.mem_univ p, hp⟩⟩
  by_contra hne
  have hpos : 0 < p.2.val := lt_of_le_of_ne p.2.property (Ne.symm hne)
  let ψ : OpenPartialHomeomorph (ℝ × Set.Ici (0 : ℝ)) (ℝ × ℝ) :=
    { toFun := fun q ↦ (q.1, q.2.val)
      invFun := fun r ↦ (r.1, ⟨max 0 r.2, le_max_left 0 r.2⟩)
      source := {q | 0 < q.2.val}
      target := {r | 0 < r.2}
      map_source' := fun _ hq ↦ hq
      map_target' := fun _ hr ↦ show 0 < max 0 _ from lt_max_of_lt_right hr
      left_inv' := fun _ hq ↦ Prod.ext rfl (Subtype.ext (max_eq_right (le_of_lt hq)))
      right_inv' := fun _ hr ↦ Prod.ext rfl (max_eq_right (le_of_lt hr))
      open_source := isOpen_lt continuous_const (continuous_subtypeVal.comp continuous_snd)
      open_target := isOpen_lt continuous_const continuous_snd
      continuousOn_toFun :=
        (continuous_fst.prodMk (continuous_subtypeVal.comp continuous_snd)).continuousOn
      continuousOn_invFun :=
        (continuous_fst.prodMk
          (Continuous.subtype_mk (continuous_const.max continuous_snd) _)).continuousOn }
  exact notMem_manifoldBoundary2_of_exists_planeChart ψ (show 0 < p.2.val from hpos) hp

/-- The *complexity* $\xi(g, b, n) = 3g - 3 + b + n \in \mathbb{Z}$ of a connected orientable
surface of genus `g` with `b` boundary components and `n` punctures. -/
def surfaceComplexity (g b n : ℕ) : ℤ :=
  3 * (g : ℤ) - 3 + (b : ℤ) + (n : ℤ)

/-- Definitional unfolding of `TopologicalSpace.surfaceComplexity`. -/
theorem surfaceComplexity_def (g b n : ℕ) :
    surfaceComplexity g b n = 3 * (g : ℤ) - 3 + (b : ℤ) + (n : ℤ) := rfl

/-- The complexity of the closed $2$-sphere `(g, b, n) = (0, 0, 0)` is `-3`. -/
@[simp, grind =]
theorem surfaceComplexity_zero : surfaceComplexity 0 0 0 = -3 := rfl

/-- Characterization of the higher-complexity regime $\xi(g, b, n) \ge 2$. -/
theorem two_le_surfaceComplexity_iff (g b n : ℕ) :
    2 ≤ surfaceComplexity g b n ↔ 5 ≤ 3 * g + b + n := by
  rw [surfaceComplexity_def]
  omega

/-- `surfaceComplexity` is monotone in genus, boundary count, and puncture count. -/
theorem surfaceComplexity_mono {g₁ g₂ b₁ b₂ n₁ n₂ : ℕ}
    (hg : g₁ ≤ g₂) (hb : b₁ ≤ b₂) (hn : n₁ ≤ n₂) :
    surfaceComplexity g₁ b₁ n₁ ≤ surfaceComplexity g₂ b₂ n₂ := by
  rw [surfaceComplexity_def, surfaceComplexity_def]
  omega

end TopologicalSpace

/-! ### 2. Relative Isotopy and Relative Mapping Class Groups -/

namespace Homeomorph

section RelIsotopy

variable {X : Type*} [TopologicalSpace X]

/-- Two self-homeomorphisms `f, g : X ≃ₜ X` are *isotopic relative to `A`* (`IsRelIsotopic A f g`)
if there exists a level-preserving self-homeomorphism `Φ` of `unitInterval × X` whose slices fix
`A` pointwise and connect `f` at `0` to `g` at `1`. -/
def IsRelIsotopic (A : Set X) (f g : X ≃ₜ X) : Prop :=
  ∃ Φ : (I × X) ≃ₜ (I × X),
    (∀ t x, (Φ (t, x)).1 = t) ∧
    (∀ t, ∀ a ∈ A, (Φ (t, a)).2 = a) ∧
    (∀ x, (Φ (0, x)).2 = f x) ∧
    (∀ x, (Φ (1, x)).2 = g x)

/-- Definitional unfolding of `Homeomorph.IsRelIsotopic`. -/
theorem isRelIsotopic_def (A : Set X) (f g : X ≃ₜ X) :
    IsRelIsotopic A f g =
      (∃ Φ : (I × X) ≃ₜ (I × X),
        (∀ t x, (Φ (t, x)).1 = t) ∧ (∀ t, ∀ a ∈ A, (Φ (t, a)).2 = a) ∧
        (∀ x, (Φ (0, x)).2 = f x) ∧ (∀ x, (Φ (1, x)).2 = g x)) := rfl

/-- Characterization of `Homeomorph.IsRelIsotopic` by existence of a level-preserving
self-homeomorphism of `unitInterval × X` fixing `A` pointwise and interpolating from `f` to `g`. -/
theorem isRelIsotopic_iff {A : Set X} {f g : X ≃ₜ X} :
    IsRelIsotopic A f g ↔
      ∃ Φ : (I × X) ≃ₜ (I × X),
        (∀ t x, (Φ (t, x)).1 = t) ∧ (∀ t, ∀ a ∈ A, (Φ (t, a)).2 = a) ∧
        (∀ x, (Φ (0, x)).2 = f x) ∧ (∀ x, (Φ (1, x)).2 = g x) := Iff.rfl

private lemma symm_fst_of_level {Φ : (I × X) ≃ₜ (I × X)}
    (hΦ : ∀ t x, (Φ (t, x)).1 = t) (t : I) (y : X) : (Φ.symm (t, y)).1 = t := by
  have h := congrArg Prod.fst (Φ.apply_symm_apply (t, y))
  rwa [← Prod.eta (Φ.symm (t, y)), hΦ] at h

private def sliceHomeomorph (Φ : (I × X) ≃ₜ (I × X))
    (hΦ : ∀ t x, (Φ (t, x)).1 = t) (t : I) : X ≃ₜ X where
  toFun x := (Φ (t, x)).2
  invFun y := (Φ.symm (t, y)).2
  left_inv x := by
    dsimp only
    have h1 : (t, (Φ (t, x)).2) = Φ (t, x) := Prod.ext (hΦ t x).symm rfl
    rw [h1, Φ.symm_apply_apply]
  right_inv y := by
    dsimp only
    have h1 : (t, (Φ.symm (t, y)).2) = Φ.symm (t, y) :=
      Prod.ext (symm_fst_of_level hΦ t y).symm rfl
    rw [h1, Φ.apply_symm_apply]
  continuous_toFun :=
    continuous_snd.comp (Φ.continuous.comp (continuous_const.prodMk continuous_id))
  continuous_invFun :=
    continuous_snd.comp (Φ.symm.continuous.comp (continuous_const.prodMk continuous_id))

/-- Left endpoint membership: if `IsRelIsotopic A f g`, then `f` fixes `A` pointwise. -/
theorem IsRelIsotopic.left_mem_fixingSubgroup {A : Set X} {f g : X ≃ₜ X}
    (h : IsRelIsotopic A f g) : f ∈ fixingSubgroup (X ≃ₜ X) A := by
  obtain ⟨Φ, -, hfix, h0, -⟩ := h
  exact (mem_fixingSubgroup_iff (X ≃ₜ X)).mpr fun a ha ↦ (h0 a).symm.trans (hfix 0 a ha)

/-- Right endpoint membership: if `IsRelIsotopic A f g`, then `g` fixes `A` pointwise. -/
theorem IsRelIsotopic.right_mem_fixingSubgroup {A : Set X} {f g : X ≃ₜ X}
    (h : IsRelIsotopic A f g) : g ∈ fixingSubgroup (X ≃ₜ X) A := by
  obtain ⟨Φ, -, hfix, -, h1⟩ := h
  exact (mem_fixingSubgroup_iff (X ≃ₜ X)).mpr fun a ha ↦ (h1 a).symm.trans (hfix 1 a ha)

/-- Every homeomorphism fixing `A` pointwise is isotopic to itself relative to `A`. -/
theorem IsRelIsotopic.refl_of_mem {A : Set X} {f : X ≃ₜ X}
    (hf : f ∈ fixingSubgroup (X ≃ₜ X) A) : IsRelIsotopic A f f :=
  ⟨(Homeomorph.refl I).prodCongr f, fun _ _ ↦ rfl,
    fun _ a ha ↦ (mem_fixingSubgroup_iff (X ≃ₜ X)).mp hf a ha, fun _ ↦ rfl, fun _ ↦ rfl⟩

/-- The identity homeomorphism `1 : X ≃ₜ X` is isotopic to itself relative to any `A`. -/
@[simp]
theorem isRelIsotopic_one_refl (A : Set X) : IsRelIsotopic A (1 : X ≃ₜ X) 1 :=
  IsRelIsotopic.refl_of_mem (one_mem _)

/-- Relative isotopy is symmetric via time reversal on `unitInterval`. -/
@[symm]
theorem IsRelIsotopic.symm {A : Set X} {f g : X ≃ₜ X}
    (h : IsRelIsotopic A f g) : IsRelIsotopic A g f := by
  obtain ⟨Φ, hfst, hfix, h0, h1⟩ := h
  let R : (I × X) ≃ₜ (I × X) := unitInterval.symmHomeomorph.prodCongr (Homeomorph.refl X)
  refine ⟨(R.trans Φ).trans R, fun t x ↦ ?_, fun t a ha ↦ ?_, fun x ↦ ?_, fun x ↦ ?_⟩
  · simp [R, hfst]
  · simpa [R] using hfix (unitInterval.symm t) a ha
  · simpa [R] using h1 x
  · simpa [R] using h0 x

/-- Pointwise composition of level-preserving homeomorphisms shows that relative isotopy respects
group multiplication in `X ≃ₜ X`. -/
theorem IsRelIsotopic.mul {A : Set X} {f₁ f₂ g₁ g₂ : X ≃ₜ X}
    (hf : IsRelIsotopic A f₁ f₂) (hg : IsRelIsotopic A g₁ g₂) :
    IsRelIsotopic A (f₁ * g₁) (f₂ * g₂) := by
  obtain ⟨Φ, hΦ_fst, hΦ_fix, hΦ0, hΦ1⟩ := hf
  obtain ⟨Ψ, hΨ_fst, hΨ_fix, hΨ0, hΨ1⟩ := hg
  refine ⟨Ψ.trans Φ, fun t x ↦ ?_, fun t a ha ↦ ?_, fun x ↦ ?_, fun x ↦ ?_⟩
  · simp only [trans_apply]
    rw [← Prod.eta (Ψ (t, x)), hΨ_fst, hΦ_fst]
  · simp only [trans_apply]
    rw [← Prod.eta (Ψ (t, a)), hΨ_fst, hΨ_fix t a ha, hΦ_fix t a ha]
  · simp only [trans_apply, mul_apply]
    rw [← Prod.eta (Ψ (0, x)), hΨ_fst, hΨ0, hΦ0]
  · simp only [trans_apply, mul_apply]
    rw [← Prod.eta (Ψ (1, x)), hΨ_fst, hΨ1, hΦ1]

/-- Inverting the level-preserving homeomorphism shows that relative isotopy respects group
inversion in `X ≃ₜ X`. -/
theorem IsRelIsotopic.inv {A : Set X} {f g : X ≃ₜ X}
    (h : IsRelIsotopic A f g) : IsRelIsotopic A f⁻¹ g⁻¹ := by
  obtain ⟨Φ, hfst, hfix, h0, h1⟩ := h
  refine ⟨Φ.symm, symm_fst_of_level hfst, fun t a ha ↦ ?_, fun x ↦ ?_, fun x ↦ ?_⟩
  · have hta : Φ (t, a) = (t, a) := Prod.ext (hfst t a) (hfix t a ha)
    exact congrArg Prod.snd (Φ.symm_apply_eq.mpr hta.symm)
  · have h0x : Φ (0, f.symm x) = (0, x) :=
      Prod.ext (hfst 0 _) ((h0 (f.symm x)).trans (f.apply_symm_apply x))
    exact congrArg Prod.snd (Φ.symm_apply_eq.mpr h0x.symm)
  · have h1x : Φ (1, g.symm x) = (1, x) :=
      Prod.ext (hfst 1 _) ((h1 (g.symm x)).trans (g.apply_symm_apply x))
    exact congrArg Prod.snd (Φ.symm_apply_eq.mpr h1x.symm)

/-- Relative isotopy is transitive. -/
@[trans]
theorem IsRelIsotopic.trans {A : Set X} {f g h : X ≃ₜ X}
    (hfg : IsRelIsotopic A f g) (hgh : IsRelIsotopic A g h) :
    IsRelIsotopic A f h := by
  have hg_inv : IsRelIsotopic A g⁻¹ g⁻¹ :=
    IsRelIsotopic.refl_of_mem (inv_mem hfg.right_mem_fixingSubgroup)
  simpa [mul_assoc] using (hfg.mul hg_inv).mul hgh

/-- Bridge to `TauCeti.AmbientIsotopy`: `f : X ≃ₜ X` is isotopic to `1` relative to `A` if and only
if `f` is the time-$1$ homeomorphism of a `TauCeti.AmbientIsotopy X` fixing `A` pointwise at all
times. -/
theorem isRelIsotopic_one_left_iff_exists_ambientIsotopy (A : Set X) (f : X ≃ₜ X) :
    IsRelIsotopic A 1 f ↔
      ∃ Φ : TauCeti.AmbientIsotopy X,
        Φ.finalHomeomorph = f ∧ ∀ t, ∀ a ∈ A, Φ.toContinuousMap (t, a) = a := by
  constructor
  · rintro ⟨Φ, hfst, hfix, h0, h1⟩
    let Ψ : TauCeti.AmbientIsotopy X :=
      { toContinuousMap := ⟨fun p ↦ (Φ p).2, continuous_snd.comp Φ.continuous⟩
        isHomeomorph_total' := by
          have heq : (fun p : I × X ↦ (p.1, (Φ p).2)) = Φ := by
            funext ⟨t, x⟩
            exact Prod.ext (hfst t x).symm rfl
          rw [heq]
          exact Φ.isHomeomorph
        map_zero_left' := h0 }
    refine ⟨Ψ, Homeomorph.ext fun x ↦ ?_, hfix⟩
    rw [TauCeti.AmbientIsotopy.finalHomeomorph_apply, TauCeti.AmbientIsotopy.final_apply]
    exact h1 x
  · rintro ⟨Φ, rfl, hfix⟩
    refine ⟨Φ.totalHomeomorph, ?_, ?_, ?_, ?_⟩
    · intro t x
      rw [TauCeti.AmbientIsotopy.totalHomeomorph_apply]
    · intro t a ha
      rw [TauCeti.AmbientIsotopy.totalHomeomorph_apply]
      exact hfix t a ha
    · intro x
      rw [TauCeti.AmbientIsotopy.totalHomeomorph_apply]
      exact Φ.map_zero_left x
    · intro x
      rw [TauCeti.AmbientIsotopy.totalHomeomorph_apply,
        TauCeti.AmbientIsotopy.finalHomeomorph_apply, TauCeti.AmbientIsotopy.final_apply]

/-- On a compact Hausdorff space `X`, two self-homeomorphisms `f` and `g` are isotopic relative to
`A` if and only if there exists a continuous map `H : C(unitInterval × X, X)` from `f` to `g` whose
time slices belong to `fixingSubgroup (X ≃ₜ X) A`; any such `H` automatically induces a
level-preserving self-homeomorphism of `unitInterval × X`. -/
theorem isRelIsotopic_iff_exists_continuous [CompactSpace X] [T2Space X]
    (A : Set X) (f g : X ≃ₜ X) :
    IsRelIsotopic A f g ↔
      ∃ H : C(I × X, X),
        (∀ t : I, ∃ ht : fixingSubgroup (X ≃ₜ X) A, ∀ x, H (t, x) = (ht : X ≃ₜ X) x) ∧
        (∀ x, H (0, x) = f x) ∧ (∀ x, H (1, x) = g x) := by
  constructor
  · rintro ⟨Φ, hfst, hfix, h0, h1⟩
    refine ⟨⟨fun p ↦ (Φ p).2, continuous_snd.comp Φ.continuous⟩, fun t ↦ ?_, h0, h1⟩
    exact ⟨⟨sliceHomeomorph Φ hfst t, fun ⟨a, ha⟩ ↦ hfix t a ha⟩, fun _ ↦ rfl⟩
  · rintro ⟨H, hslice, h0, h1⟩
    let F : I × X → I × X := fun p ↦ (p.1, H p)
    have hcont : Continuous F := continuous_fst.prodMk H.continuous
    have hbij : Function.Bijective F := by
      refine ⟨fun ⟨t₁, x₁⟩ ⟨t₂, x₂⟩ heq ↦ ?_, fun ⟨t, y⟩ ↦ ?_⟩
      · obtain ⟨rfl, hH⟩ := Prod.mk.inj heq
        obtain ⟨ht, hht⟩ := hslice t₁
        rw [hht x₁, hht x₂] at hH
        exact Prod.ext rfl (ht.val.injective hH)
      · obtain ⟨ht, hht⟩ := hslice t
        exact ⟨(t, ht.val.symm y), Prod.ext rfl ((hht _).trans (ht.val.apply_symm_apply y))⟩
    let Φ : (I × X) ≃ₜ (I × X) :=
      (isHomeomorph_iff_continuous_bijective.mpr ⟨hcont, hbij⟩).homeomorph
    refine ⟨Φ, fun _ _ ↦ rfl, fun t a ha ↦ ?_, h0, h1⟩
    obtain ⟨ht, hht⟩ := hslice t
    exact (hht a).trans ((mem_fixingSubgroup_iff (X ≃ₜ X)).mp ht.property a ha)

end RelIsotopy

section RelMappingClassGroup

/-- The subgroup $\mathrm{Homeo}_0(X, A) \le \mathrm{Homeo}(X, A)$ of homeomorphisms fixing `A`
pointwise that are isotopic to the identity relative to `A`. -/
def relIsotopyIdentitySubgroup (X : Type*) [TopologicalSpace X] (A : _root_.Set X) :
    Subgroup (fixingSubgroup (X ≃ₜ X) A) where
  carrier := {f : fixingSubgroup (X ≃ₜ X) A | IsRelIsotopic A 1 (f : X ≃ₜ X)}
  one_mem' := isRelIsotopic_one_refl A
  mul_mem' {f g} hf hg := by simpa using hf.mul hg
  inv_mem' {f} hf := by simpa using hf.inv

/-- Definitional unfolding of the carrier of `Homeomorph.relIsotopyIdentitySubgroup`. -/
theorem relIsotopyIdentitySubgroup_def (X : Type*) [TopologicalSpace X] (A : _root_.Set X) :
    (relIsotopyIdentitySubgroup X A : _root_.Set (fixingSubgroup (X ≃ₜ X) A)) =
      {f : fixingSubgroup (X ≃ₜ X) A | IsRelIsotopic A 1 (f : X ≃ₜ X)} := rfl

/-- Membership in `Homeomorph.relIsotopyIdentitySubgroup X A` holds if and only if the
homeomorphism is isotopic to the identity relative to `A`. -/
@[simp, grind =]
theorem mem_relIsotopyIdentitySubgroup_iff {X : Type*} [TopologicalSpace X] {A : _root_.Set X}
    {f : fixingSubgroup (X ≃ₜ X) A} :
    f ∈ relIsotopyIdentitySubgroup X A ↔ IsRelIsotopic A 1 (f : X ≃ₜ X) := Iff.rfl

/-- $\mathrm{Homeo}_0(X, A)$ is a normal subgroup of $\mathrm{Homeo}(X, A)$ via conjugation of
ambient isotopies (`TauCeti.AmbientIsotopy.conj`). -/
instance instNormalRelIsotopyIdentitySubgroup (X : Type*) [TopologicalSpace X]
    (A : _root_.Set X) : (relIsotopyIdentitySubgroup X A).Normal where
  conj_mem f hf k := by
    rw [mem_relIsotopyIdentitySubgroup_iff, isRelIsotopic_one_left_iff_exists_ambientIsotopy]
      at hf ⊢
    obtain ⟨Φ, hfinal, hfix⟩ := hf
    refine ⟨Φ.conj k.val, ?_, fun t a ha ↦ ?_⟩
    · rw [TauCeti.AmbientIsotopy.finalHomeomorph_conj, hfinal]
      rfl
    · rw [TauCeti.AmbientIsotopy.conj_apply]
      have hka : k.val a = a := (mem_fixingSubgroup_iff (X ≃ₜ X)).mp k.property a ha
      rw [k.val.symm_apply_eq.mpr hka.symm, hfix t a ha, hka]

/-- The *relative mapping class group* $\mathrm{Mod}(X, A) = \mathrm{Homeo}(X, A) /
\mathrm{Homeo}_0(X, A)$ of a topological space `X` relative to `A`. -/
abbrev RelMappingClassGroup (X : Type*) [TopologicalSpace X] (A : _root_.Set X) : Type _ :=
  fixingSubgroup (X ≃ₜ X) A ⧸ relIsotopyIdentitySubgroup X A

namespace RelMappingClassGroup

/-- Canonical quotient homomorphism from `fixingSubgroup (X ≃ₜ X) A` onto
`RelMappingClassGroup X A`. -/
def mk {X : Type*} [TopologicalSpace X] {A : _root_.Set X} :
    fixingSubgroup (X ≃ₜ X) A →* RelMappingClassGroup X A :=
  QuotientGroup.mk' (relIsotopyIdentitySubgroup X A)

/-- Definitional unfolding of `Homeomorph.RelMappingClassGroup.mk`. -/
theorem mk_def {X : Type*} [TopologicalSpace X] (A : _root_.Set X) :
    (mk (X := X) (A := A)) = QuotientGroup.mk' (relIsotopyIdentitySubgroup X A) := rfl

/-- Surjectivity of `RelMappingClassGroup.mk`. -/
theorem mk_surjective {X : Type*} [TopologicalSpace X] (A : _root_.Set X) :
    Function.Surjective (mk (X := X) (A := A)) :=
  QuotientGroup.mk'_surjective (relIsotopyIdentitySubgroup X A)

/-- A relative homeomorphism represents the trivial mapping class if and only if it is isotopic
to the identity relative to `A`. -/
@[simp, grind =]
theorem mk_eq_one_iff {X : Type*} [TopologicalSpace X] {A : _root_.Set X}
    {f : fixingSubgroup (X ≃ₜ X) A} :
    mk f = 1 ↔ IsRelIsotopic A 1 (f : X ≃ₜ X) := by
  rw [mk_def, QuotientGroup.mk'_apply, QuotientGroup.eq_one_iff,
    mem_relIsotopyIdentitySubgroup_iff]

/-- Two relative homeomorphisms represent the same mapping class if and only if they are isotopic
relative to `A`. -/
theorem mk_eq_mk_iff {X : Type*} [TopologicalSpace X] {A : _root_.Set X}
    {f g : fixingSubgroup (X ≃ₜ X) A} :
    mk f = mk g ↔ IsRelIsotopic A (f : X ≃ₜ X) (g : X ≃ₜ X) := by
  rw [← mul_inv_eq_one, ← map_inv, ← map_mul, mk_eq_one_iff]
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · have hg : IsRelIsotopic A (g : X ≃ₜ X) (g : X ≃ₜ X) := IsRelIsotopic.refl_of_mem g.property
    exact (by simpa [mul_assoc] using h.mul hg : IsRelIsotopic A (g : X ≃ₜ X) (f : X ≃ₜ X)).symm
  · have hg : IsRelIsotopic A (g : X ≃ₜ X)⁻¹ (g : X ≃ₜ X)⁻¹ :=
      IsRelIsotopic.refl_of_mem (inv_mem g.property)
    simpa using h.symm.mul hg

end RelMappingClassGroup

/-- $\mathrm{Mod}(X, X)$ is trivial for every topological space `X`. -/
theorem subsingleton_relMappingClassGroup_univ (X : Type*) [TopologicalSpace X] :
    Subsingleton (RelMappingClassGroup X _root_.Set.univ) := by
  have hbot : fixingSubgroup (X ≃ₜ X) _root_.Set.univ = ⊥ :=
    TauCeti.fixingSubgroup_univ (G := X ≃ₜ X) (α := X)
  refine ⟨fun x y ↦ ?_⟩
  obtain ⟨f, rfl⟩ := QuotientGroup.mk_surjective x
  obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective y
  have hf1 : f = 1 := Subtype.ext (Subgroup.mem_bot.mp (hbot ▸ f.property))
  have hg1 : g = 1 := Subtype.ext (Subgroup.mem_bot.mp (hbot ▸ g.property))
  rw [hf1, hg1]

/-- Subsingleton instance on `RelMappingClassGroup X Set.univ`. -/
instance instSubsingletonRelMappingClassGroupUniv (X : Type*) [TopologicalSpace X] :
    Subsingleton (RelMappingClassGroup X _root_.Set.univ) :=
  subsingleton_relMappingClassGroup_univ X

end RelMappingClassGroup

end Homeomorph

/-! ### 3. Threshold Intersection Graphs -/

namespace SimpleGraph

/-- The *threshold intersection graph* on `V` associated to an intersection function
`i : V → V → ℕ` and threshold `k : ℕ`: distinct vertices `u ≠ v` are adjacent when `i u v ≤ k`
and `i v u ≤ k`. -/
def thresholdGraph {V : Type*} (i : V → V → ℕ) (k : ℕ) : SimpleGraph V where
  Adj u v := u ≠ v ∧ i u v ≤ k ∧ i v u ≤ k
  symm := ⟨fun _ _ h ↦ ⟨h.1.symm, h.2.2, h.2.1⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

/-- Definitional unfolding of `SimpleGraph.thresholdGraph`. -/
theorem thresholdGraph_def {V : Type*} (i : V → V → ℕ) (k : ℕ) :
    thresholdGraph i k =
      { Adj := fun u v ↦ u ≠ v ∧ i u v ≤ k ∧ i v u ≤ k
        symm := ⟨fun _ _ h ↦ ⟨h.1.symm, h.2.2, h.2.1⟩⟩
        loopless := ⟨fun _ h ↦ h.1 rfl⟩ } := rfl

/-- Adjacency characterization in `SimpleGraph.thresholdGraph i k`. -/
@[simp, grind =]
theorem thresholdGraph_adj_iff {V : Type*} (i : V → V → ℕ) (k : ℕ) (u v : V) :
    (thresholdGraph i k).Adj u v ↔ u ≠ v ∧ i u v ≤ k ∧ i v u ≤ k := Iff.rfl

/-- For a symmetric intersection function `i` (`∀ u v, i u v = i v u`), distinct vertices `u ≠ v`
span an edge of `thresholdGraph i k` if and only if `i u v ≤ k`. -/
theorem thresholdGraph_adj_iff_of_symm {V : Type*} {i : V → V → ℕ} (hi : ∀ u v, i u v = i v u)
    (k : ℕ) (u v : V) :
    (thresholdGraph i k).Adj u v ↔ u ≠ v ∧ i u v ≤ k := by
  rw [thresholdGraph_adj_iff, hi v u, and_self]

/-- `thresholdGraph i k` is monotone in the threshold `k`. -/
theorem thresholdGraph_mono {V : Type*} (i : V → V → ℕ) {k₁ k₂ : ℕ} (hk : k₁ ≤ k₂) :
    thresholdGraph i k₁ ≤ thresholdGraph i k₂ :=
  fun _ _ ⟨hne, h1, h2⟩ ↦ ⟨hne, h1.trans hk, h2.trans hk⟩

/-- The threshold-`1` intersection graph on `ℤ` with `i a b = (a - b).natAbs` coincides with the
integer line Cayley graph `SimpleGraph.addCayley {(1 : ℤ)}`. -/
@[simp]
theorem thresholdGraph_int_natAbs_one :
    thresholdGraph (fun a b : ℤ ↦ (a - b).natAbs) 1 = addCayley {(1 : ℤ)} := by
  ext a b
  rw [thresholdGraph_adj_iff, addCayley_adj]
  simp only [Set.mem_singleton_iff]
  omega

/-- Graph isomorphism from `thresholdGraph (fun a b : ℤ ↦ (a - b).natAbs) 1` onto
`SimpleGraph.addCayley {(1 : ℤ)}` given by the identity on `ℤ`. -/
def thresholdGraphIntNatAbsIso :
    thresholdGraph (fun a b : ℤ ↦ (a - b).natAbs) 1 ≃g addCayley {(1 : ℤ)} where
  toEquiv := Equiv.refl ℤ
  map_rel_iff' := by simp

/-- Forward evaluation of `SimpleGraph.thresholdGraphIntNatAbsIso` (the identity on `ℤ`). -/
@[simp, grind =]
theorem thresholdGraphIntNatAbsIso_apply (a : ℤ) : thresholdGraphIntNatAbsIso a = a := rfl

/-- Inverse evaluation of `SimpleGraph.thresholdGraphIntNatAbsIso` (the identity on `ℤ`). -/
@[simp, grind =]
theorem thresholdGraphIntNatAbsIso_symm_apply (a : ℤ) :
    thresholdGraphIntNatAbsIso.symm a = a := rfl

/-- `thresholdGraph (fun a b : ℤ ↦ (a - b).natAbs) 1` is a combinatorial tree. -/
theorem isTree_thresholdGraph_int_natAbs_one :
    (thresholdGraph (fun a b : ℤ ↦ (a - b).natAbs) 1).IsTree :=
  thresholdGraphIntNatAbsIso.isTree_iff.mpr isTree_addCayley_int_singleton_one

end SimpleGraph
