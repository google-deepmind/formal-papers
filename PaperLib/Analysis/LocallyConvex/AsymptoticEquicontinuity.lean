module

public import Mathlib.Analysis.Normed.Operator.NormedSpace
public import Mathlib.Topology.Algebra.Module.Spaces.WeakDual
public import Mathlib.Topology.UniformSpace.Equicontinuity

import Mathlib.Analysis.Normed.Lp.lpSpace
import Mathlib.Analysis.Normed.Operator.BanachSteinhaus
import Mathlib.Topology.Algebra.Equicontinuity

/-!
# Asymptotic Equicontinuity of Operators on Topological Vector Spaces

This module develops Mashreghi and Ransford's topological vector space notion of *asymptotic
equicontinuity* for families of maps and continuous linear operators along an arbitrary filter
`l : Filter ι` (covering both sequences `l = atTop` on `ℕ` and directed nets `l = atTop` on any
nonempty directed preorder), together with its equicontinuity and Banach–Steinhaus theory:

1. **Equicontinuity at zero (`LocallyConvex.IsEquicontinuousAtZero`)**: for every neighborhood
   `V` of `0` in `Y`, the common preimage `⋂ i, T i ⁻¹' V` is a neighborhood of `0` in `X`. On
   uniform additive groups, this coincides with Mathlib's `EquicontinuousAt ... 0`,
   `Equicontinuous`, and `UniformEquicontinuous` for additive homomorphisms.
2. **Asymptotic equicontinuity (`LocallyConvex.IsAsymptoticallyEquicontinuous`)**: for every
   neighborhood `V` of `0` in `Y`, `Filter.liminf (fun i ↦ T i ⁻¹' V) l` is a neighborhood of
   `0` in `X`, equivalently `∃ U ∈ 𝓝 (0 : X), ∀ x ∈ U, ∀ᶠ i in l, T i x ∈ V`.
   Unlike the uniform-space sequential notion where a single tail index works uniformly on a
   neighborhood, here the eventual threshold may depend on `x ∈ U`.
3. **Closure properties**: stability under filter coarsening, reindexing along convergent maps,
   addition, negation, subtraction, scalar multiplication, and composition with maps continuous at
   `0` sending `0` to `0`, plus equicontinuity, constant continuous maps, and pointwise
   `0`-convergence imply asymptotic equicontinuity.
4. **Main convergence-on-dense-subset theorem**: for additive homomorphisms `T : ι → X →+ Y`
   (and continuous linear maps `T : ι → X →L[𝕜] Y`, including weak-$*$ operators between
   `WeakDual` spaces) between topological additive groups / topological vector spaces, pointwise
   convergence along `l` to a `0`-continuous homomorphism `g` on all of `X` holds if and only if
   `T` converges pointwise to `g` on a dense subset `D ⊆ X` and `T` is asymptotically
   equicontinuous along `l`.
5. **Banach-space equivalence and counterexample**: for sequences of continuous linear operators
   from a Banach space into a normed space, asymptotic equicontinuity along `atTop` implies
   pointwise norm boundedness and hence (by Banach–Steinhaus) uniform norm boundedness,
   equicontinuity, and `IsEquicontinuousAtZero`. On the incomplete normed space of finitely
   supported sequences in `ℓ^∞`, asymptotic equicontinuity is strictly weaker than equicontinuity
   at zero.

## Main declarations

* `LocallyConvex.IsEquicontinuousAtZero`, `LocallyConvex.isEquicontinuousAtZero_iff`,
  `LocallyConvex.isEquicontinuousAtZero_iff_equicontinuous`
* `LocallyConvex.IsAsymptoticallyEquicontinuous`,
  `LocallyConvex.isAsymptoticallyEquicontinuous_iff_exists_mem_nhds`,
  `LocallyConvex.isAsymptoticallyEquicontinuous_atTop_nat_iff`,
  `LocallyConvex.isAsymptoticallyEquicontinuous_atTop_directed_iff`
* `LocallyConvex.IsEquicontinuousAtZero.isAsymptoticallyEquicontinuous`,
  `LocallyConvex.IsAsymptoticallyEquicontinuous.add`,
  `LocallyConvex.IsAsymptoticallyEquicontinuous.sub`
* `LocallyConvex.tendsto_iff_tendsto_dense_and_isAsymptoticallyEquicontinuous_addMonoidHom`,
  `LocallyConvex.tendsto_iff_tendsto_dense_and_isAsymptoticallyEquicontinuous`,
  `LocallyConvex.tendsto_of_dense_of_isEquicontinuousAtZero`,
  `LocallyConvex.tendsto_weakDual_iff_dense_and_isAsymptoticallyEquicontinuous`
* `LocallyConvex.isAsymptoticallyEquicontinuous_atTop_iff_bddAbove_norm`,
  `LocallyConvex.isAsymptoticallyEquicontinuous_atTop_iff_equicontinuous`,
  `LocallyConvex.isAsymptoticallyEquicontinuous_atTop_iff_isEquicontinuousAtZero`
* `LocallyConvex.exists_isAsymptoticallyEquicontinuous_not_isEquicontinuousAtZero`

## References

* Javad Mashreghi, Thomas Ransford, *Asymptotically equicontinuous sequences of operators and a
  Banach-Steinhaus type theorem*, arXiv:2302.06722 (2023) (source licensed under CC BY 4.0).
-/

public section

open Filter Set Topology
open scoped Pointwise Uniformity

namespace LocallyConvex

/-! ### 1. Equicontinuity at zero for topological additive groups -/

section EquicontinuityAtZero

variable {ι X Y : Type*}

/-- A family `T : ι → X → Y` of zero-preserving maps between topological spaces with zero is
*equicontinuous at zero* if for every neighborhood `V` of `0` in `Y`, there exists a neighborhood
`U` of `0` in `X` such that `T i x ∈ V` for all `x ∈ U` and all `i : ι`. -/
@[expose]
def IsEquicontinuousAtZero [TopologicalSpace X] [Zero X] [TopologicalSpace Y] [Zero Y]
    (T : ι → X → Y) : Prop :=
  ∀ V ∈ 𝓝 (0 : Y), ∃ U ∈ 𝓝 (0 : X), ∀ x ∈ U, ∀ i, T i x ∈ V

/-- Definitional unfolding of `LocallyConvex.IsEquicontinuousAtZero`. -/
theorem isEquicontinuousAtZero_def [TopologicalSpace X] [Zero X] [TopologicalSpace Y] [Zero Y]
    (T : ι → X → Y) :
    IsEquicontinuousAtZero T ↔ ∀ V ∈ 𝓝 (0 : Y), ∃ U ∈ 𝓝 (0 : X), ∀ x ∈ U, ∀ i, T i x ∈ V :=
  Iff.rfl

/-- A family `T` is equicontinuous at zero if and only if `⋂ i, T i ⁻¹' V` is a neighborhood of
`0` in `X` for every neighborhood `V` of `0` in `Y`. -/
theorem isEquicontinuousAtZero_iff [TopologicalSpace X] [Zero X] [TopologicalSpace Y] [Zero Y]
    {T : ι → X → Y} :
    IsEquicontinuousAtZero T ↔ ∀ V ∈ 𝓝 (0 : Y), (⋂ i, T i ⁻¹' V) ∈ 𝓝 (0 : X) := by
  refine forall₂_congr fun V _ ↦ ⟨fun ⟨U, hU, hTU⟩ ↦ ?_, fun h ↦ ?_⟩
  · exact mem_of_superset hU fun x hx ↦ mem_iInter.mpr fun i ↦ hTU x hx i
  · exact ⟨⋂ i, T i ⁻¹' V, h, fun x hx i ↦ mem_iInter.mp hx i⟩

/-- Any empty family of maps is equicontinuous at zero. -/
@[simp]
theorem isEquicontinuousAtZero_empty [IsEmpty ι] [TopologicalSpace X] [Zero X]
    [TopologicalSpace Y] [Zero Y] (T : ι → X → Y) : IsEquicontinuousAtZero T :=
  fun _ _ ↦ ⟨univ, univ_mem, fun _ _ i ↦ IsEmpty.elim ‹IsEmpty ι› i⟩

/-- A constant family `(fun _ ↦ f)` is equicontinuous at zero whenever `f` is continuous at `0`
and satisfies `f 0 = 0`. -/
theorem isEquicontinuousAtZero_const [TopologicalSpace X] [Zero X] [TopologicalSpace Y] [Zero Y]
    {f : X → Y} (hf : ContinuousAt f 0) (hf0 : f 0 = 0) :
    IsEquicontinuousAtZero (fun _ : ι ↦ f) := by
  intro V hV
  refine ⟨f ⁻¹' V, hf.preimage_mem_nhds (by simpa only [hf0] using hV), fun x hx _ ↦ hx⟩

/-- On a uniform additive group, `IsEquicontinuousAtZero` agrees with Mathlib's
`EquicontinuousAt ... 0` for any family of zero-preserving maps. -/
theorem isEquicontinuousAtZero_iff_equicontinuousAt_zero [TopologicalSpace X] [Zero X]
    [UniformSpace Y] [AddCommGroup Y] [IsUniformAddGroup Y] {T : ι → X → Y}
    (hT0 : ∀ i, T i 0 = 0) :
    IsEquicontinuousAtZero T ↔ EquicontinuousAt (fun i x ↦ T i x) 0 := by
  constructor
  · intro h W hW
    rw [uniformity_eq_comap_nhds_zero Y] at hW
    obtain ⟨V, hV, hVW⟩ := mem_comap.mp hW
    obtain ⟨U, hU, hTU⟩ := h V hV
    exact mem_of_superset hU fun x hx i ↦ hVW <| by
      change T i x - T i 0 ∈ V
      rw [hT0 i, sub_zero]
      exact hTU x hx i
  · intro h V hV
    have hW : {p : Y × Y | p.2 - p.1 ∈ V} ∈ 𝓤 Y := by
      rw [uniformity_eq_comap_nhds_zero Y]
      exact mem_comap.mpr ⟨V, hV, fun p hp ↦ hp⟩
    refine ⟨_, h _ hW, fun x hx i ↦ ?_⟩
    have hxi : T i x - T i 0 ∈ V := hx i
    rwa [hT0 i, sub_zero] at hxi

/-- For additive homomorphisms from a topological additive group into a uniform additive group,
`IsEquicontinuousAtZero` is equivalent to `Equicontinuous`. -/
theorem isEquicontinuousAtZero_iff_equicontinuous [TopologicalSpace X] [AddCommGroup X]
    [IsTopologicalAddGroup X] [UniformSpace Y] [AddCommGroup Y] [IsUniformAddGroup Y]
    (T : ι → X →+ Y) :
    IsEquicontinuousAtZero (fun i x ↦ T i x) ↔ Equicontinuous (fun i x ↦ T i x) := by
  rw [isEquicontinuousAtZero_iff_equicontinuousAt_zero (fun i ↦ map_zero (T i))]
  exact ⟨fun h ↦ equicontinuous_of_equicontinuousAt_zero T h, fun h ↦ h 0⟩

/-- For additive homomorphisms between uniform additive groups, `IsEquicontinuousAtZero` is
equivalent to `UniformEquicontinuous`. -/
theorem isEquicontinuousAtZero_iff_uniformEquicontinuous [UniformSpace X] [AddCommGroup X]
    [IsUniformAddGroup X] [UniformSpace Y] [AddCommGroup Y] [IsUniformAddGroup Y]
    (T : ι → X →+ Y) :
    IsEquicontinuousAtZero (fun i x ↦ T i x) ↔ UniformEquicontinuous (fun i x ↦ T i x) := by
  rw [isEquicontinuousAtZero_iff_equicontinuousAt_zero (fun i ↦ map_zero (T i))]
  exact ⟨fun h ↦ uniformEquicontinuous_of_equicontinuousAt_zero T h, fun h ↦ h.equicontinuous 0⟩

end EquicontinuityAtZero

/-! ### 2. Asymptotic equicontinuity along a filter -/

section AsymptoticEquicontinuity

variable {ι X Y : Type*}

/-- A family of maps `T : ι → X → Y` is *asymptotically equicontinuous* along a filter `l` on `ι`
if for every neighborhood `V` of `0` in `Y`, the set `Filter.liminf (fun i ↦ T i ⁻¹' V) l` is a
neighborhood of `0` in `X`. -/
@[expose]
def IsAsymptoticallyEquicontinuous [TopologicalSpace X] [Zero X] [TopologicalSpace Y] [Zero Y]
    (T : ι → X → Y) (l : Filter ι) : Prop :=
  ∀ V ∈ 𝓝 (0 : Y), Filter.liminf (fun i ↦ T i ⁻¹' V) l ∈ 𝓝 (0 : X)

/-- Definitional unfolding of `LocallyConvex.IsAsymptoticallyEquicontinuous`. -/
theorem isAsymptoticallyEquicontinuous_def [TopologicalSpace X] [Zero X] [TopologicalSpace Y]
    [Zero Y] (T : ι → X → Y) (l : Filter ι) :
    IsAsymptoticallyEquicontinuous T l ↔
      ∀ V ∈ 𝓝 (0 : Y), Filter.liminf (fun i ↦ T i ⁻¹' V) l ∈ 𝓝 (0 : X) :=
  Iff.rfl

/-- Explicit neighborhood characterization of asymptotic equicontinuity: `T` is asymptotically
equicontinuous along `l` if and only if for every neighborhood `V` of `0` in `Y`, there is a
neighborhood `U` of `0` in `X` such that every `x ∈ U` eventually satisfies `T i x ∈ V` along
`l`. -/
theorem isAsymptoticallyEquicontinuous_iff_exists_mem_nhds [TopologicalSpace X] [Zero X]
    [TopologicalSpace Y] [Zero Y] {T : ι → X → Y} {l : Filter ι} :
    IsAsymptoticallyEquicontinuous T l ↔
      ∀ V ∈ 𝓝 (0 : Y), ∃ U ∈ 𝓝 (0 : X), ∀ x ∈ U, ∀ᶠ i in l, T i x ∈ V := by
  refine forall₂_congr fun V _ ↦ ⟨fun h ↦ ⟨_, h, fun x hx ↦ ?_⟩, fun ⟨U, hU, hTU⟩ ↦ ?_⟩
  · exact (Filter.mem_liminf_iff_eventually_mem.mp hx)
  · exact mem_of_superset hU fun x hx ↦ Filter.mem_liminf_iff_eventually_mem.mpr (hTU x hx)

/-- Sequential characterization of asymptotic equicontinuity along `atTop : Filter ℕ`. -/
theorem isAsymptoticallyEquicontinuous_atTop_nat_iff [TopologicalSpace X] [Zero X]
    [TopologicalSpace Y] [Zero Y] {T : ℕ → X → Y} :
    IsAsymptoticallyEquicontinuous T atTop ↔
      ∀ V ∈ 𝓝 (0 : Y), ∃ U ∈ 𝓝 (0 : X), ∀ x ∈ U, ∃ N : ℕ, ∀ n ≥ N, T n x ∈ V := by
  simp only [isAsymptoticallyEquicontinuous_iff_exists_mem_nhds, eventually_atTop, ge_iff_le]

/-- Directed-net characterization of asymptotic equicontinuity along `atTop : Filter ι` on any
nonempty directed preorder. -/
theorem isAsymptoticallyEquicontinuous_atTop_directed_iff [Preorder ι] [IsDirected ι (· ≤ ·)]
    [Nonempty ι] [TopologicalSpace X] [Zero X] [TopologicalSpace Y] [Zero Y] {T : ι → X → Y} :
    IsAsymptoticallyEquicontinuous T atTop ↔
      ∀ V ∈ 𝓝 (0 : Y), ∃ U ∈ 𝓝 (0 : X), ∀ x ∈ U, ∃ i₀ : ι, ∀ i ≥ i₀, T i x ∈ V := by
  simp only [isAsymptoticallyEquicontinuous_iff_exists_mem_nhds, eventually_atTop, ge_iff_le]

/-- Every family is asymptotically equicontinuous along the bottom filter `⊥`. -/
@[simp]
theorem isAsymptoticallyEquicontinuous_bot [TopologicalSpace X] [Zero X] [TopologicalSpace Y]
    [Zero Y] (T : ι → X → Y) : IsAsymptoticallyEquicontinuous T ⊥ :=
  isAsymptoticallyEquicontinuous_iff_exists_mem_nhds.mpr fun _V _hV ↦
    ⟨univ, univ_mem, fun _ _ ↦ by simp⟩

/-- Every empty family is asymptotically equicontinuous along any filter. -/
@[simp]
theorem isAsymptoticallyEquicontinuous_empty [IsEmpty ι] [TopologicalSpace X] [Zero X]
    [TopologicalSpace Y] [Zero Y] (T : ι → X → Y) (l : Filter ι) :
    IsAsymptoticallyEquicontinuous T l :=
  isAsymptoticallyEquicontinuous_iff_exists_mem_nhds.mpr fun _V _hV ↦
    ⟨univ, univ_mem, fun _ _ ↦ Eventually.of_forall fun i ↦ IsEmpty.elim ‹IsEmpty ι› i⟩

/-- Every family equicontinuous at zero is asymptotically equicontinuous along any filter. -/
theorem IsEquicontinuousAtZero.isAsymptoticallyEquicontinuous [TopologicalSpace X] [Zero X]
    [TopologicalSpace Y] [Zero Y] {T : ι → X → Y} (h : IsEquicontinuousAtZero T)
    (l : Filter ι) : IsAsymptoticallyEquicontinuous T l :=
  isAsymptoticallyEquicontinuous_iff_exists_mem_nhds.mpr fun V hV ↦
    let ⟨U, hU, hTU⟩ := h V hV
    ⟨U, hU, fun x hx ↦ Eventually.of_forall fun i ↦ hTU x hx i⟩

/-- Any family of zero-preserving maps into a uniform additive group that is equicontinuous at
`0` is asymptotically equicontinuous along any filter. -/
theorem isAsymptoticallyEquicontinuous_of_equicontinuousAt_zero [TopologicalSpace X] [Zero X]
    [UniformSpace Y] [AddCommGroup Y] [IsUniformAddGroup Y] {T : ι → X → Y}
    (hT0 : ∀ i, T i 0 = 0) (h : EquicontinuousAt (fun i x ↦ T i x) 0) (l : Filter ι) :
    IsAsymptoticallyEquicontinuous T l :=
  ((isEquicontinuousAtZero_iff_equicontinuousAt_zero hT0).mpr h).isAsymptoticallyEquicontinuous l

/-- Any equicontinuous family of zero-preserving maps into a uniform additive group is
asymptotically equicontinuous along any filter. -/
theorem isAsymptoticallyEquicontinuous_of_equicontinuous [TopologicalSpace X] [Zero X]
    [UniformSpace Y] [AddCommGroup Y] [IsUniformAddGroup Y] {T : ι → X → Y}
    (hT0 : ∀ i, T i 0 = 0) (h : Equicontinuous (fun i x ↦ T i x)) (l : Filter ι) :
    IsAsymptoticallyEquicontinuous T l :=
  isAsymptoticallyEquicontinuous_of_equicontinuousAt_zero hT0 (h 0) l

/-- A constant family `(fun _ ↦ f)` with `f` continuous at `0` and `f 0 = 0` is asymptotically
equicontinuous along any filter. -/
theorem isAsymptoticallyEquicontinuous_const [TopologicalSpace X] [Zero X] [TopologicalSpace Y]
    [Zero Y] {f : X → Y} (hf : ContinuousAt f 0) (hf0 : f 0 = 0) (l : Filter ι) :
    IsAsymptoticallyEquicontinuous (fun _ : ι ↦ f) l :=
  (isEquicontinuousAtZero_const hf hf0).isAsymptoticallyEquicontinuous l

/-- A constant family of continuous linear maps is asymptotically equicontinuous along any
filter. -/
theorem isAsymptoticallyEquicontinuous_const_clm {𝕜 : Type*} [Semiring 𝕜]
    [TopologicalSpace X] [AddCommMonoid X] [Module 𝕜 X]
    [TopologicalSpace Y] [AddCommMonoid Y] [Module 𝕜 Y]
    (f : X →L[𝕜] Y) (l : Filter ι) :
    IsAsymptoticallyEquicontinuous (fun _ : ι ↦ (f : X → Y)) l :=
  isAsymptoticallyEquicontinuous_const f.continuous.continuousAt (map_zero f) l

/-- The zero family is asymptotically equicontinuous along any filter. -/
@[simp]
theorem isAsymptoticallyEquicontinuous_zero [TopologicalSpace X] [Zero X] [TopologicalSpace Y]
    [Zero Y] (l : Filter ι) :
    IsAsymptoticallyEquicontinuous (fun (_ : ι) (_ : X) ↦ (0 : Y)) l :=
  isAsymptoticallyEquicontinuous_const continuousAt_const rfl l

/-- A family converging pointwise to `0` along `l` at every point `x : X` is asymptotically
equicontinuous along `l`. -/
theorem isAsymptoticallyEquicontinuous_of_forall_tendsto_zero [TopologicalSpace X] [Zero X]
    [TopologicalSpace Y] [Zero Y] {T : ι → X → Y} {l : Filter ι}
    (h : ∀ x, Tendsto (fun i ↦ T i x) l (𝓝 0)) : IsAsymptoticallyEquicontinuous T l :=
  isAsymptoticallyEquicontinuous_iff_exists_mem_nhds.mpr fun _V hV ↦
    ⟨univ, univ_mem, fun x _ ↦ (h x).eventually hV⟩

/-- Asymptotic equicontinuity is monotone with respect to filter refinement (`l₁ ≤ l₂`). -/
theorem IsAsymptoticallyEquicontinuous.mono_filter [TopologicalSpace X] [Zero X]
    [TopologicalSpace Y] [Zero Y] {T : ι → X → Y} {l₁ l₂ : Filter ι} (hle : l₁ ≤ l₂)
    (h : IsAsymptoticallyEquicontinuous T l₂) : IsAsymptoticallyEquicontinuous T l₁ :=
  isAsymptoticallyEquicontinuous_iff_exists_mem_nhds.mpr fun V hV ↦
    let ⟨U, hU, hTU⟩ := isAsymptoticallyEquicontinuous_iff_exists_mem_nhds.mp h V hV
    ⟨U, hU, fun x hx ↦ (hTU x hx).filter_mono hle⟩

/-- Asymptotic equicontinuity pulls back along any map `φ` tending to `l₂` along `l₁` (in
particular, along any subsequence). -/
theorem IsAsymptoticallyEquicontinuous.comp_tendsto {ι' : Type*} [TopologicalSpace X] [Zero X]
    [TopologicalSpace Y] [Zero Y] {T : ι → X → Y} {φ : ι' → ι} {l₁ : Filter ι'} {l₂ : Filter ι}
    (hφ : Tendsto φ l₁ l₂) (h : IsAsymptoticallyEquicontinuous T l₂) :
    IsAsymptoticallyEquicontinuous (fun i ↦ T (φ i)) l₁ :=
  isAsymptoticallyEquicontinuous_iff_exists_mem_nhds.mpr fun V hV ↦
    let ⟨U, hU, hTU⟩ := isAsymptoticallyEquicontinuous_iff_exists_mem_nhds.mp h V hV
    ⟨U, hU, fun x hx ↦ hφ.eventually (hTU x hx)⟩

/-- Pointwise sum of two asymptotically equicontinuous families is asymptotically
equicontinuous. -/
theorem IsAsymptoticallyEquicontinuous.add [TopologicalSpace X] [Zero X] [AddZeroClass Y]
    [TopologicalSpace Y] [ContinuousAdd Y] {S T : ι → X → Y} {l : Filter ι}
    (hS : IsAsymptoticallyEquicontinuous S l) (hT : IsAsymptoticallyEquicontinuous T l) :
    IsAsymptoticallyEquicontinuous (fun i x ↦ S i x + T i x) l := by
  rw [isAsymptoticallyEquicontinuous_iff_exists_mem_nhds] at hS hT ⊢
  intro V hV
  have hadd : Tendsto (fun p : Y × Y ↦ p.1 + p.2) (𝓝 0 ×ˢ 𝓝 0) (𝓝 0) := by
    have hcont : Tendsto (fun p : Y × Y ↦ p.1 + p.2) (𝓝 (0, 0)) (𝓝 0) := by
      simpa only [add_zero] using continuous_add.tendsto ((0 : Y), (0 : Y))
    rwa [nhds_prod_eq] at hcont
  obtain ⟨W₁, hW₁, W₂, hW₂, hsub⟩ := mem_prod_iff.mp (hadd hV)
  obtain ⟨U₁, hU₁, hSU₁⟩ := hS W₁ hW₁
  obtain ⟨U₂, hU₂, hTU₂⟩ := hT W₂ hW₂
  refine ⟨U₁ ∩ U₂, inter_mem hU₁ hU₂, fun x ⟨hx₁, hx₂⟩ ↦ ?_⟩
  filter_upwards [hSU₁ x hx₁, hTU₂ x hx₂] with i hi₁ hi₂
  exact hsub (mk_mem_prod hi₁ hi₂)

/-- Pointwise sum of two asymptotically equicontinuous families of linear maps is asymptotically
equicontinuous. -/
theorem IsAsymptoticallyEquicontinuous.add_linearMap {𝕜 : Type*} [Semiring 𝕜]
    [TopologicalSpace X] [AddCommMonoid X] [Module 𝕜 X]
    [AddCommMonoid Y] [Module 𝕜 Y] [TopologicalSpace Y] [ContinuousAdd Y]
    {S T : ι → X →ₗ[𝕜] Y} {l : Filter ι}
    (hS : IsAsymptoticallyEquicontinuous (fun i x ↦ S i x) l)
    (hT : IsAsymptoticallyEquicontinuous (fun i x ↦ T i x) l) :
    IsAsymptoticallyEquicontinuous (fun i x ↦ (S i + T i) x) l := by
  simpa only [LinearMap.add_apply] using hS.add hT

/-- Pointwise negation of an asymptotically equicontinuous family is asymptotically
equicontinuous. -/
theorem IsAsymptoticallyEquicontinuous.neg [TopologicalSpace X] [Zero X] [AddGroup Y]
    [TopologicalSpace Y] [ContinuousNeg Y] {T : ι → X → Y} {l : Filter ι}
    (hT : IsAsymptoticallyEquicontinuous T l) :
    IsAsymptoticallyEquicontinuous (fun i x ↦ -T i x) l := by
  rw [isAsymptoticallyEquicontinuous_iff_exists_mem_nhds] at hT ⊢
  intro V hV
  have hneg : (-0 : Y) = 0 := neg_zero
  obtain ⟨U, hU, hTU⟩ := hT ((-·) ⁻¹' V) (continuous_neg.continuousAt.preimage_mem_nhds (by
    simpa only [hneg] using hV))
  exact ⟨U, hU, fun x hx ↦ (hTU x hx)⟩

/-- Pointwise difference of two asymptotically equicontinuous families is asymptotically
equicontinuous. -/
theorem IsAsymptoticallyEquicontinuous.sub [TopologicalSpace X] [Zero X] [AddGroup Y]
    [TopologicalSpace Y] [IsTopologicalAddGroup Y] {S T : ι → X → Y} {l : Filter ι}
    (hS : IsAsymptoticallyEquicontinuous S l) (hT : IsAsymptoticallyEquicontinuous T l) :
    IsAsymptoticallyEquicontinuous (fun i x ↦ S i x - T i x) l := by
  simpa only [sub_eq_add_neg] using hS.add hT.neg

/-- Scaling the codomain by a fixed scalar preserves asymptotic equicontinuity. -/
theorem IsAsymptoticallyEquicontinuous.smul_const {R : Type*} [TopologicalSpace X] [Zero X]
    [Zero Y] [SMulZeroClass R Y] [TopologicalSpace Y] [ContinuousConstSMul R Y]
    (c : R) {T : ι → X → Y} {l : Filter ι} (hT : IsAsymptoticallyEquicontinuous T l) :
    IsAsymptoticallyEquicontinuous (fun i x ↦ c • T i x) l := by
  rw [isAsymptoticallyEquicontinuous_iff_exists_mem_nhds] at hT ⊢
  intro V hV
  have hsmul : c • (0 : Y) = 0 := smul_zero c
  obtain ⟨U, hU, hTU⟩ := hT ((c • ·) ⁻¹' V)
    ((continuous_const_smul c).continuousAt.preimage_mem_nhds (by simpa only [hsmul] using hV))
  exact ⟨U, hU, fun x hx ↦ hTU x hx⟩

/-- Postcomposition with a map continuous at `0` fixing `0` preserves asymptotic
equicontinuity. -/
theorem IsAsymptoticallyEquicontinuous.comp_continuousAt {Z : Type*} [TopologicalSpace X] [Zero X]
    [TopologicalSpace Y] [Zero Y] [TopologicalSpace Z] [Zero Z] {g : Y → Z}
    (hg : ContinuousAt g 0) (hg0 : g 0 = 0) {T : ι → X → Y} {l : Filter ι}
    (hT : IsAsymptoticallyEquicontinuous T l) :
    IsAsymptoticallyEquicontinuous (fun i x ↦ g (T i x)) l := by
  rw [isAsymptoticallyEquicontinuous_iff_exists_mem_nhds] at hT ⊢
  intro V hV
  obtain ⟨U, hU, hTU⟩ := hT (g ⁻¹' V) (hg.preimage_mem_nhds (by simpa only [hg0] using hV))
  exact ⟨U, hU, fun x hx ↦ hTU x hx⟩

/-- Precomposition with a map continuous at `0` fixing `0` preserves asymptotic
equicontinuity. -/
theorem IsAsymptoticallyEquicontinuous.precomp_continuousAt {W : Type*} [TopologicalSpace W]
    [Zero W] [TopologicalSpace X] [Zero X] [TopologicalSpace Y] [Zero Y] {h : W → X}
    (hh : ContinuousAt h 0) (hh0 : h 0 = 0) {T : ι → X → Y} {l : Filter ι}
    (hT : IsAsymptoticallyEquicontinuous T l) :
    IsAsymptoticallyEquicontinuous (fun i w ↦ T i (h w)) l := by
  rw [isAsymptoticallyEquicontinuous_iff_exists_mem_nhds] at hT ⊢
  intro V hV
  obtain ⟨U, hU, hTU⟩ := hT V hV
  exact ⟨h ⁻¹' U, hh.preimage_mem_nhds (by simpa only [hh0] using hU), fun w hw ↦ hTU (h w) hw⟩

end AsymptoticEquicontinuity

/-! ### 3. Main Banach–Steinhaus type convergence theorem for topological vector spaces -/

section MainTheorem

variable {ι X Y : Type*}

/-- **General Banach–Steinhaus type convergence theorem for topological additive groups**:
let `T : ι → X →+ Y` be additive homomorphisms, let `g : X →+ Y` be continuous at `0`, and let
`D ⊆ X` be dense. Then `T i x → g x` along `l` for every `x ∈ X` if and only if `T i x → g x`
along `l` for every `x ∈ D` and `T` is asymptotically equicontinuous along `l`. -/
theorem tendsto_iff_tendsto_dense_and_isAsymptoticallyEquicontinuous_addMonoidHom
    [TopologicalSpace X] [AddCommGroup X] [IsTopologicalAddGroup X]
    [TopologicalSpace Y] [AddCommGroup Y] [IsTopologicalAddGroup Y]
    {l : Filter ι} {D : Set X} (hD : Dense D) (T : ι → X →+ Y) (g : X →+ Y)
    (hg : ContinuousAt g 0) :
    (∀ x, Tendsto (fun i ↦ T i x) l (𝓝 (g x))) ↔
      (∀ x ∈ D, Tendsto (fun i ↦ T i x) l (𝓝 (g x))) ∧
        IsAsymptoticallyEquicontinuous (fun i x ↦ T i x) l := by
  have hg_asymp : IsAsymptoticallyEquicontinuous (fun _ x ↦ g x) l :=
    isAsymptoticallyEquicontinuous_const hg (map_zero g) l
  constructor
  · intro h
    refine ⟨fun x _ ↦ h x, ?_⟩
    have hdiff : IsAsymptoticallyEquicontinuous (fun i x ↦ T i x - g x) l := by
      refine isAsymptoticallyEquicontinuous_of_forall_tendsto_zero fun x ↦ ?_
      simpa only [sub_self] using (h x).sub_const (g x)
    simpa only [sub_add_cancel] using hdiff.add hg_asymp
  · rintro ⟨hconv, hasymp⟩ x
    have hdiff_asymp : IsAsymptoticallyEquicontinuous (fun i x ↦ T i x - g x) l :=
      hasymp.sub hg_asymp
    suffices h0 : Tendsto (fun i ↦ T i x - g x) l (𝓝 0) by
      simpa only [sub_add_cancel, zero_add] using h0.add_const (g x)
    rw [tendsto_def]
    intro V hVnhds
    have hsub : Tendsto (fun p : Y × Y ↦ p.1 - p.2) (𝓝 0 ×ˢ 𝓝 0) (𝓝 0) := by
      have hcont : Tendsto (fun p : Y × Y ↦ p.1 - p.2) (𝓝 (0, 0)) (𝓝 0) := by
        simpa only [sub_zero] using continuous_sub.tendsto ((0 : Y), (0 : Y))
      rwa [nhds_prod_eq] at hcont
    obtain ⟨W₁, hW₁, W₂, hW₂, hWsub⟩ := mem_prod_iff.mp (hsub hVnhds)
    obtain ⟨U, hU, hRU⟩ := isAsymptoticallyEquicontinuous_iff_exists_mem_nhds.mp hdiff_asymp
      W₂ hW₂
    have hUx : (fun y : X ↦ y - x) ⁻¹' U ∈ 𝓝 x := by
      have hcont : ContinuousAt (fun y : X ↦ y - x) x :=
        (continuous_id.sub continuous_const).continuousAt
      exact hcont.preimage_mem_nhds (by simpa only [sub_self] using hU)
    obtain ⟨x', hx'D, hx'U⟩ := hD.inter_nhds_nonempty hUx
    have hRx' : Tendsto (fun i ↦ T i x' - g x') l (𝓝 0) := by
      simpa only [sub_self] using (hconv x' hx'D).sub_const (g x')
    change ∀ᶠ i in l, T i x - g x ∈ V
    filter_upwards [hRx'.eventually hW₁, hRU (x' - x) hx'U] with i hi₁ hi₂
    have h_eq : T i x - g x = (T i x' - g x') - (T i (x' - x) - g (x' - x)) := by
      simp only [map_sub]
      abel
    rw [h_eq]
    exact hWsub (mk_mem_prod hi₁ hi₂)

/-- **Banach–Steinhaus type convergence theorem for continuous linear maps between topological
vector spaces**: for continuous linear maps `T : ι → X →L[𝕜] Y` and `g : X →L[𝕜] Y` and a dense
subset `D ⊆ X`, `T i x → g x` along `l` for all `x ∈ X` if and only if `T i x → g x` along `l`
for all `x ∈ D` and `T` is asymptotically equicontinuous along `l`. -/
theorem tendsto_iff_tendsto_dense_and_isAsymptoticallyEquicontinuous {𝕜 : Type*} [Semiring 𝕜]
    [TopologicalSpace X] [AddCommGroup X] [Module 𝕜 X] [IsTopologicalAddGroup X]
    [TopologicalSpace Y] [AddCommGroup Y] [Module 𝕜 Y] [IsTopologicalAddGroup Y]
    {l : Filter ι} {D : Set X} (hD : Dense D) (T : ι → X →L[𝕜] Y) (g : X →L[𝕜] Y) :
    (∀ x, Tendsto (fun i ↦ T i x) l (𝓝 (g x))) ↔
      (∀ x ∈ D, Tendsto (fun i ↦ T i x) l (𝓝 (g x))) ∧
        IsAsymptoticallyEquicontinuous (fun i x ↦ T i x) l :=
  tendsto_iff_tendsto_dense_and_isAsymptoticallyEquicontinuous_addMonoidHom hD
    (fun i ↦ (T i).toAddMonoidHom) g.toAddMonoidHom g.continuous.continuousAt

/-- If a family of continuous linear maps is equicontinuous at zero and converges pointwise on a
dense subset `D` to a continuous linear map `g`, then it converges pointwise everywhere to `g`. -/
theorem tendsto_of_dense_of_isEquicontinuousAtZero {𝕜 : Type*} [Semiring 𝕜]
    [TopologicalSpace X] [AddCommGroup X] [Module 𝕜 X] [IsTopologicalAddGroup X]
    [TopologicalSpace Y] [AddCommGroup Y] [Module 𝕜 Y] [IsTopologicalAddGroup Y]
    {l : Filter ι} {D : Set X} (hD : Dense D) {T : ι → X →L[𝕜] Y} {g : X →L[𝕜] Y}
    (heq : IsEquicontinuousAtZero (fun i x ↦ T i x))
    (hconv : ∀ x ∈ D, Tendsto (fun i ↦ T i x) l (𝓝 (g x))) :
    ∀ x, Tendsto (fun i ↦ T i x) l (𝓝 (g x)) :=
  (tendsto_iff_tendsto_dense_and_isAsymptoticallyEquicontinuous hD T g).mpr
    ⟨hconv, heq.isAsymptoticallyEquicontinuous l⟩

/-- Weak-$*$ specialization of `tendsto_iff_tendsto_dense_and_isAsymptoticallyEquicontinuous` for
weak-$*$ continuous linear operators between `WeakDual` spaces. -/
theorem tendsto_weakDual_iff_dense_and_isAsymptoticallyEquicontinuous {𝕜 E F : Type*} [CommRing 𝕜]
    [TopologicalSpace 𝕜] [IsTopologicalAddGroup 𝕜] [ContinuousConstSMul 𝕜 𝕜]
    [AddCommGroup E] [Module 𝕜 E] [TopologicalSpace E]
    [AddCommGroup F] [Module 𝕜 F] [TopologicalSpace F]
    {l : Filter ι} {D : Set (WeakDual 𝕜 E)} (hD : Dense D)
    (T : ι → WeakDual 𝕜 E →L[𝕜] WeakDual 𝕜 F) (g : WeakDual 𝕜 E →L[𝕜] WeakDual 𝕜 F) :
    (∀ φ, Tendsto (fun i ↦ T i φ) l (𝓝 (g φ))) ↔
      (∀ φ ∈ D, Tendsto (fun i ↦ T i φ) l (𝓝 (g φ))) ∧
        IsAsymptoticallyEquicontinuous (fun i φ ↦ T i φ) l :=
  tendsto_iff_tendsto_dense_and_isAsymptoticallyEquicontinuous hD T g

end MainTheorem

/-! ### 4. Equivalence with equicontinuity and uniform boundedness on Banach spaces -/

section BanachEquivalence

variable {𝕜 X Y : Type*} [NontriviallyNormedField 𝕜]
  [SeminormedAddCommGroup X] [NormedSpace 𝕜 X]
  [SeminormedAddCommGroup Y] [NormedSpace 𝕜 Y]

/-- For a sequence of continuous linear maps between normed spaces, asymptotic equicontinuity
along `atTop : Filter ℕ` implies pointwise norm boundedness. -/
theorem IsAsymptoticallyEquicontinuous.pointwise_bddAbove_norm_of_atTop {T : ℕ → X →L[𝕜] Y}
    (h : IsAsymptoticallyEquicontinuous (fun n x ↦ T n x) atTop) (x : X) :
    BddAbove (Set.range fun n ↦ ‖T n x‖) := by
  obtain ⟨U, hU, hTU⟩ := isAsymptoticallyEquicontinuous_atTop_nat_iff.mp h
    (Metric.ball (0 : Y) 1) (Metric.ball_mem_nhds 0 one_pos)
  obtain ⟨r, hr_pos, hrU⟩ := Metric.mem_nhds_iff.mp hU
  obtain ⟨c, hc⟩ := NormedField.exists_one_lt_norm 𝕜
  have hsc : Tendsto (fun k : ℕ ↦ ‖(c⁻¹ ^ k) • x‖) atTop (𝓝 0) := by
    have hnorm : ‖c⁻¹‖ < 1 := by
      rw [norm_inv]
      exact inv_lt_one_of_one_lt₀ hc
    have hpow : Tendsto (fun k : ℕ ↦ ‖c⁻¹‖ ^ k) atTop (𝓝 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg _) hnorm
    simpa only [norm_smul, norm_pow, mul_zero, zero_mul] using hpow.mul_const ‖x‖
  obtain ⟨k, hk⟩ := ((Metric.tendsto_nhds.mp hsc) r hr_pos).exists
  have hx_mem : ((c⁻¹ ^ k) • x) ∈ U := by
    refine hrU (Metric.mem_ball.mpr ?_)
    simpa only [dist_zero_right, Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)] using hk
  obtain ⟨N, hN⟩ := hTU ((c⁻¹ ^ k) • x) hx_mem
  have hck_ne : c⁻¹ ^ k ≠ 0 := pow_ne_zero k (inv_ne_zero (norm_pos_iff.mp (one_pos.trans hc)))
  have hck_pos : 0 < ‖c⁻¹ ^ k‖ := norm_pos_iff.mpr hck_ne
  let M : ℝ := max (‖c⁻¹ ^ k‖⁻¹) ((Finset.range (N + 1)).sup' (by simp) fun n ↦ ‖T n x‖)
  refine ⟨M, ?_⟩
  rintro _ ⟨n, rfl⟩
  by_cases hn : n ≥ N
  · have hlt : ‖T n ((c⁻¹ ^ k) • x)‖ < 1 := by
      simpa only [Metric.mem_ball, dist_zero_right] using hN n hn
    rw [map_smul, norm_smul] at hlt
    have hle : ‖T n x‖ ≤ ‖c⁻¹ ^ k‖⁻¹ := by
      calc ‖T n x‖ = ‖c⁻¹ ^ k‖⁻¹ * (‖c⁻¹ ^ k‖ * ‖T n x‖) := by
            rw [← mul_assoc, inv_mul_cancel₀ hck_pos.ne', one_mul]
        _ ≤ ‖c⁻¹ ^ k‖⁻¹ * 1 := mul_le_mul_of_nonneg_left hlt.le (inv_nonneg.mpr hck_pos.le)
        _ = ‖c⁻¹ ^ k‖⁻¹ := mul_one _
    exact hle.trans (le_max_left _ _)
  · have hlt : n < N + 1 := Nat.lt_succ_of_le (le_of_not_ge hn)
    exact (Finset.le_sup' (fun m ↦ ‖T m x‖) (Finset.mem_range.mpr hlt)).trans (le_max_right _ _)

/-- A uniformly norm-bounded family of continuous linear maps between normed spaces is
equicontinuous at zero. -/
theorem isEquicontinuousAtZero_of_bddAbove_norm {ι : Type*} {T : ι → X →L[𝕜] Y}
    (hbdd : BddAbove (Set.range fun i ↦ ‖T i‖)) :
    IsEquicontinuousAtZero (fun i x ↦ T i x) := by
  rw [isEquicontinuousAtZero_iff_equicontinuousAt_zero (fun i ↦ map_zero (T i))]
  exact ((NormedSpace.equicontinuous_tfae (𝕜 := 𝕜) (E := X) (F := Y) T).out 1 8).mpr hbdd

/-- On a Banach domain `X`, a sequence `T : ℕ → X →L[𝕜] Y` that is asymptotically equicontinuous
along `atTop` has uniformly bounded operator norms. -/
theorem IsAsymptoticallyEquicontinuous.bddAbove_norm_of_atTop [CompleteSpace X]
    {T : ℕ → X →L[𝕜] Y} (h : IsAsymptoticallyEquicontinuous (fun n x ↦ T n x) atTop) :
    BddAbove (Set.range fun n ↦ ‖T n‖) := by
  obtain ⟨C, hC⟩ := banach_steinhaus (g := T) fun x ↦ by
    obtain ⟨M, hM⟩ := h.pointwise_bddAbove_norm_of_atTop x
    exact ⟨M, fun n ↦ hM ⟨n, rfl⟩⟩
  exact ⟨C, by rintro _ ⟨n, rfl⟩; exact hC n⟩

/-- On a Banach domain `X`, asymptotic equicontinuity of a sequence `T : ℕ → X →L[𝕜] Y` along
`atTop` is equivalent to uniform boundedness of the operator norms `‖T n‖`. -/
theorem isAsymptoticallyEquicontinuous_atTop_iff_bddAbove_norm [CompleteSpace X]
    (T : ℕ → X →L[𝕜] Y) :
    IsAsymptoticallyEquicontinuous (fun n x ↦ T n x) atTop ↔ BddAbove (Set.range fun n ↦ ‖T n‖) :=
  ⟨fun h ↦ h.bddAbove_norm_of_atTop,
    fun h ↦ (isEquicontinuousAtZero_of_bddAbove_norm h).isAsymptoticallyEquicontinuous atTop⟩

/-- On a Banach domain `X`, asymptotic equicontinuity of a sequence `T : ℕ → X →L[𝕜] Y` along
`atTop` is equivalent to equicontinuity. -/
theorem isAsymptoticallyEquicontinuous_atTop_iff_equicontinuous [CompleteSpace X]
    (T : ℕ → X →L[𝕜] Y) :
    IsAsymptoticallyEquicontinuous (fun n x ↦ T n x) atTop ↔
      Equicontinuous (fun n (x : X) ↦ T n x) := by
  constructor
  · intro h
    change Equicontinuous (fun n x ↦ (T n).toAddMonoidHom x)
    rw [← isEquicontinuousAtZero_iff_equicontinuous]
    exact isEquicontinuousAtZero_of_bddAbove_norm h.bddAbove_norm_of_atTop
  · intro h
    exact isAsymptoticallyEquicontinuous_of_equicontinuous (fun n ↦ map_zero (T n)) h atTop

/-- On a Banach domain `X`, asymptotic equicontinuity of a sequence `T : ℕ → X →L[𝕜] Y` along
`atTop` is equivalent to uniform equicontinuity. -/
theorem isAsymptoticallyEquicontinuous_atTop_iff_uniformEquicontinuous [CompleteSpace X]
    (T : ℕ → X →L[𝕜] Y) :
    IsAsymptoticallyEquicontinuous (fun n x ↦ T n x) atTop ↔
      UniformEquicontinuous (fun n (x : X) ↦ T n x) := by
  rw [isAsymptoticallyEquicontinuous_atTop_iff_equicontinuous]
  change Equicontinuous (fun n x ↦ (T n).toAddMonoidHom x) ↔
    UniformEquicontinuous (fun n x ↦ (T n).toAddMonoidHom x)
  rw [← isEquicontinuousAtZero_iff_equicontinuous,
    isEquicontinuousAtZero_iff_uniformEquicontinuous]

/-- On a Banach domain `X`, asymptotic equicontinuity of a sequence `T : ℕ → X →L[𝕜] Y` along
`atTop` is equivalent to `IsEquicontinuousAtZero`. -/
theorem isAsymptoticallyEquicontinuous_atTop_iff_isEquicontinuousAtZero [CompleteSpace X]
    (T : ℕ → X →L[𝕜] Y) :
    IsAsymptoticallyEquicontinuous (fun n x ↦ T n x) atTop ↔
      IsEquicontinuousAtZero (fun n x ↦ T n x) :=
  ⟨fun h ↦ isEquicontinuousAtZero_of_bddAbove_norm h.bddAbove_norm_of_atTop,
    fun h ↦ h.isAsymptoticallyEquicontinuous atTop⟩

end BanachEquivalence

/-! ### 5. Examples and counterexamples -/

section Examples

open scoped ENNReal

/-- The rescaled identity maps `x ↦ (n + 1)⁻¹ • x` on `ℝ` are distinct, equicontinuous at zero,
and asymptotically equicontinuous along `atTop`. -/
theorem exists_isEquicontinuousAtZero_real :
    ∃ (T : ℕ → ℝ →L[ℝ] ℝ) (_ : T 0 1 ≠ T 1 1),
      IsEquicontinuousAtZero (fun n x ↦ T n x) ∧
        IsAsymptoticallyEquicontinuous (fun n x ↦ T n x) atTop := by
  let T : ℕ → ℝ →L[ℝ] ℝ := fun n ↦ (1 / ((n : ℝ) + 1)) • ContinuousLinearMap.id ℝ ℝ
  have hbdd : BddAbove (Set.range fun n ↦ ‖T n‖) := by
    refine ⟨1, ?_⟩
    rintro _ ⟨n, rfl⟩
    simp only [T, norm_smul, Real.norm_eq_abs, one_div, abs_inv,
      ContinuousLinearMap.norm_id, mul_one]
    have hn : (1 : ℝ) ≤ |(n : ℝ) + 1| := by
      have : (1 : ℝ) ≤ (n : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) n]
      rwa [abs_of_pos (by positivity)]
    exact inv_le_one_of_one_le₀ hn
  have heq : IsEquicontinuousAtZero (fun n x ↦ T n x) :=
    isEquicontinuousAtZero_of_bddAbove_norm hbdd
  refine ⟨T, by norm_num [T], heq, heq.isAsymptoticallyEquicontinuous atTop⟩

/-- The scaled identity maps `x ↦ n • x` on `ℝ` fail asymptotic equicontinuity along `atTop`. -/
theorem exists_not_isAsymptoticallyEquicontinuous_real :
    ∃ (T : ℕ → ℝ →L[ℝ] ℝ), ¬ IsAsymptoticallyEquicontinuous (fun n x ↦ T n x) atTop := by
  refine ⟨fun n ↦ (n : ℝ) • ContinuousLinearMap.id ℝ ℝ, fun h ↦ ?_⟩
  obtain ⟨C, hC⟩ := (isAsymptoticallyEquicontinuous_atTop_iff_bddAbove_norm _).mp h
  obtain ⟨N, hN⟩ := exists_nat_gt C
  have hle : ‖(N : ℝ) • ContinuousLinearMap.id ℝ ℝ‖ ≤ C := hC ⟨N, rfl⟩
  simp only [norm_smul, Real.norm_eq_abs, Nat.abs_cast,
    ContinuousLinearMap.norm_id, mul_one] at hle
  linarith

/-- On the incomplete normed space `c₀₀` of finitely supported real sequences with the sup-norm,
the operators `T n x = n * xₙ` are asymptotically equicontinuous along `atTop` yet fail
`IsEquicontinuousAtZero` (and fail `Equicontinuous`). -/
theorem exists_isAsymptoticallyEquicontinuous_not_isEquicontinuousAtZero :
    ∃ (X : Type) (_ : NormedAddCommGroup X) (_ : NormedSpace ℝ X) (T : ℕ → X →L[ℝ] ℝ),
      IsAsymptoticallyEquicontinuous (fun n x ↦ T n x) atTop ∧
        ¬ IsEquicontinuousAtZero (fun n x ↦ T n x) := by
  let c00 : Submodule ℝ (lp (fun _ : ℕ ↦ ℝ) ∞) :=
    { carrier := {x | (Function.support (x : ℕ → ℝ)).Finite}
      add_mem' := fun {x y} hx hy ↦ (hx.union hy).subset
        (Function.support_add (x : ℕ → ℝ) (y : ℕ → ℝ))
      zero_mem' := by
        change (Function.support ((0 : lp (fun _ : ℕ ↦ ℝ) ∞) : ℕ → ℝ)).Finite
        rw [FunLike.coe_zero, Function.support_zero]
        exact Set.finite_empty
      smul_mem' := fun c {x} hx ↦ hx.subset
        (Function.support_const_smul_subset c (x : ℕ → ℝ)) }
  let X := ↥c00
  let π (n : ℕ) : X →L[ℝ] ℝ :=
    LinearMap.mkContinuous
      { toFun x := x.val n
        map_add' _ _ := rfl
        map_smul' _ _ := rfl }
      1
      fun x ↦ by
        rw [one_mul]
        exact lp.norm_apply_le_norm ENNReal.top_ne_zero x.val n
  let T (n : ℕ) : X →L[ℝ] ℝ := (n : ℝ) • π n
  have hconv : ∀ x : X, Tendsto (fun n ↦ T n x) atTop (𝓝 0) := by
    intro x
    refine tendsto_const_nhds.congr' ?_
    have hfin : (Function.support (x.val : ℕ → ℝ)).Finite := x.property
    obtain ⟨N, hN⟩ : ∃ N : ℕ, ∀ n ≥ N, (x.val : ℕ → ℝ) n = 0 := by
      by_cases hne : (Function.support (x.val : ℕ → ℝ)).Nonempty
      · refine ⟨hfin.toFinset.sup id + 1, fun n hn ↦ ?_⟩
        by_contra hx0
        have hmem : n ∈ hfin.toFinset := hfin.mem_toFinset.mpr hx0
        have hle : n ≤ hfin.toFinset.sup id := Finset.le_sup (f := id) hmem
        omega
      · refine ⟨0, fun n _ ↦ ?_⟩
        rw [Set.not_nonempty_iff_eq_empty, Function.support_eq_empty_iff] at hne
        exact congrFun hne n
    filter_upwards [eventually_ge_atTop N] with n hn
    have hπ : π n x = (x.val : ℕ → ℝ) n := rfl
    simp [T, hπ, hN n hn]
  have hasymp : IsAsymptoticallyEquicontinuous (fun n x ↦ T n x) atTop :=
    isAsymptoticallyEquicontinuous_of_forall_tendsto_zero hconv
  refine ⟨X, inferInstance, inferInstance, T, hasymp, fun heq ↦ ?_⟩
  obtain ⟨U, hU, hTU⟩ := heq (Metric.ball (0 : ℝ) 1) (Metric.ball_mem_nhds 0 one_pos)
  obtain ⟨r, hr_pos, hrU⟩ := Metric.mem_nhds_iff.mp hU
  obtain ⟨N, hN⟩ := exists_nat_gt (2 / r)
  let e : X := ⟨lp.single ∞ N (r / 2), by
    change (Function.support (lp.single (E := fun _ : ℕ ↦ ℝ) ∞ N (r / 2) : ℕ → ℝ)).Finite
    exact (Set.finite_singleton N).subset fun k hk ↦ by
      by_contra hkn
      simp only [Function.mem_support, ne_eq, lp.single_apply_ne _ _ _ hkn,
        not_true_eq_false] at hk⟩
  have he_norm : ‖e‖ = r / 2 := by
    change ‖lp.single (E := fun _ : ℕ ↦ ℝ) ∞ N (r / 2)‖ = r / 2
    rw [lp.norm_single ENNReal.zero_lt_top, Real.norm_of_nonneg (by positivity)]
  have he_mem : e ∈ U := hrU (by simp only [Metric.mem_ball, dist_zero_right, he_norm]; linarith)
  have hlt : |T N e| < 1 := by
    simpa only [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs] using hTU e he_mem N
  have he_val : T N e = (N : ℝ) * (r / 2) := by
    have hπ : π N e = (e.val : ℕ → ℝ) N := rfl
    simp [T, hπ, e]
  rw [he_val, abs_of_nonneg (mul_nonneg (Nat.cast_nonneg _) (by positivity))] at hlt
  have hNgt : 2 < (N : ℝ) * r := (div_lt_iff₀ hr_pos).mp hN
  linarith

end Examples

end LocallyConvex
