module

public import Mathlib.Topology.Algebra.IsUniformGroup.Defs
public import Mathlib.Topology.ContinuousMap.Compact
public import Mathlib.Topology.Instances.Nat
public import Mathlib.Topology.MetricSpace.Completion
public import Mathlib.Topology.MetricSpace.UniformConvergence
public import TauCeti.Topology.MetricSpace.Isometry.Group

import Mathlib.Topology.ContinuousMap.Bounded.ArzelaAscoli

/-!
# Uniform Isometry Groups, Lipschitz Closure Extensions, and Compactness

This module develops dense-subset invariance of suprema of continuous real-valued functions,
unique Lipschitz extensions to topological closures, bijectivity and hypothesis-sharpness
counterexamples for the Freudenthal–Hurewicz theorem, and the uniform metric and
uniform/topological group theory of isometric equivalences (`Metric.UniformIsometryEquiv X Y`),
including comparison with the compact-open topology on `X ≃ᵢ Y`, isometric functorial lifting to
metric completions, compactness on compact metric spaces via Arzelà–Ascoli, and the explicit
unit-interval reflection witness.

## Main declarations

* `Dense.csSup_range_eq_csSup_image`, `Dense.csSup_image_eq_csSup_range`,
  `Dense.csSup_univ_eq_csSup_image`, `Dense.csSup_range_eq_csSup_image_of_compactSpace`,
  `Dense.csSup_univ_eq_csSup_image_of_compactSpace`, `Dense.ciSup_eq_ciSup_subtype`: invariance of
  suprema of bounded-above continuous real-valued functions on dense subsets.
* `LipschitzWith.closureExtend`, `LipschitzWith.lipschitzWith_closureExtend`,
  `LipschitzWith.continuous_closureExtend`, `LipschitzWith.closureExtend_restrict`,
  `LipschitzWith.tendsto_closureExtend`, `LipschitzWith.closureExtend_unique`,
  `Metric.existsUnique_lipschitzWith_extension_closure`,
  `Metric.existsUnique_nonexpansive_extension_closure_real`: unique `K`-Lipschitz extension from a
  subset `S ⊆ M` to `closure S` into a complete metric space `Y`.
* `Isometry.bijective_of_compactSpace`, `Isometry.isometry_nat_succ`,
  `Isometry.not_surjective_nat_succ`, `Metric.indiscretePseudoMetricSpace`,
  `Isometry.exists_compactSpace_pseudoMetricSpace_not_surjective`: Freudenthal–Hurewicz bijectivity
  (extending `Isometry.surjective_of_compactSpace` and `Isometry.isometryEquivOfCompactSpace`) and
  sharpness counterexamples for compactness and point separation.
* `IsometryEquiv.toContinuousMap`, `IsometryEquiv.completionMap`,
  `IsometryEquiv.completionMonoidHom`, `IsometryEquiv.unitIntervalFlip`: continuous-map bundling,
  metric completion lift, and `[0, 1]` reflection on `X ≃ᵢ Y`.
* `Metric.UniformIsometryEquiv`: isometric equivalences equipped with the uniform extended
  pseudometric `edist e₁ e₂ = ⨆ x : X, edist (e₁ x) (e₂ x)` (and finite uniform metric when
  `[BoundedSpace Y]`), `Group`, `IsUniformGroup`, `IsTopologicalGroup`, compact-open comparison
  (`Metric.UniformIsometryEquiv.continuous_toIsometryEquiv`,
  `Metric.UniformIsometryEquiv.homeomorphIsometryEquiv`), isometric completion lift
  (`Metric.UniformIsometryEquiv.completionMap`, `Metric.UniformIsometryEquiv.completionMonoidHom`,
  `Metric.UniformIsometryEquiv.isometry_completionMap`), compactness via Arzelà–Ascoli
  (`Metric.UniformIsometryEquiv.isometry_toContinuousMap`,
  `Metric.UniformIsometryEquiv.range_toContinuousMap_eq`,
  `Metric.UniformIsometryEquiv.isClosed_range_toContinuousMap`,
  `Metric.UniformIsometryEquiv.isCompact_range_toContinuousMap`,
  `Metric.UniformIsometryEquiv.instCompactSpace`), and the `[0, 1]` reflection witness
  (`Metric.UniformIsometryEquiv.unitIntervalFlip`,
  `Metric.UniformIsometryEquiv.dist_unitIntervalFlip_one`,
  `Metric.UniformIsometryEquiv.instNontrivialUnitInterval`).

## References

* Faraz Ahmad, *Compactification of Perception Pairs and Spaces of Group Equivariant
  non-Expansive Operators*, arXiv:2210.04043 (2022) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Filter Function Set Topology
open scoped BoundedContinuousFunction ENNReal NNReal UniformConvergence

/-! ### Dense-Subset Invariance of Continuous Real Suprema -/

namespace Dense

section TopologicalSpace

variable {X : Type*} [TopologicalSpace X] {A : Set X}

/-- The supremum of a bounded-above continuous real-valued function `f : X → ℝ` over its full range
equals its supremum on any dense subset `A ⊆ X`. -/
theorem csSup_range_eq_csSup_image (hA : Dense A) {f : X → ℝ} (hf : Continuous f)
    (hbdd : BddAbove (range f)) :
    sSup (range f) = sSup (f '' A) := by
  rcases isEmpty_or_nonempty X with hX | hX
  · rw [range_eq_empty f, eq_empty_of_isEmpty A, image_empty]
  · have hAne : A.Nonempty := hA.nonempty
    have hbddA : BddAbove (f '' A) := hbdd.mono (image_subset_range f A)
    refine le_antisymm ?_ (csSup_le_csSup hbdd (hAne.image f) (image_subset_range f A))
    refine csSup_le (range_nonempty f) ?_
    rintro _ ⟨x, rfl⟩
    have hclosed : IsClosed {z : X | f z ≤ sSup (f '' A)} := isClosed_le hf continuous_const
    have hsub : A ⊆ {z : X | f z ≤ sSup (f '' A)} := fun a ha ↦
      le_csSup hbddA (mem_image_of_mem f ha)
    exact hclosed.closure_subset_iff.mpr hsub (hA x)

/-- Symmetric orientation of `Dense.csSup_range_eq_csSup_image`: the supremum of `f '' A` equals
`sSup (Set.range f)` for any dense `A ⊆ X` and bounded-above continuous `f : X → ℝ`. -/
theorem csSup_image_eq_csSup_range (hA : Dense A) {f : X → ℝ} (hf : Continuous f)
    (hbdd : BddAbove (range f)) :
    sSup (f '' A) = sSup (range f) :=
  (hA.csSup_range_eq_csSup_image hf hbdd).symm

/-- The supremum of `f '' Set.univ` equals `sSup (f '' A)` for any dense subset `A ⊆ X` and
bounded-above continuous function `f : X → ℝ`. -/
theorem csSup_univ_eq_csSup_image (hA : Dense A) {f : X → ℝ} (hf : Continuous f)
    (hbdd : BddAbove (range f)) :
    sSup (f '' univ) = sSup (f '' A) := by
  rw [image_univ, hA.csSup_range_eq_csSup_image hf hbdd]

end TopologicalSpace

section CompactSpace

variable {K : Type*} [TopologicalSpace K] [CompactSpace K] {A : Set K}

/-- On a compact space `K`, the supremum of `Set.range f` equals `sSup (f '' A)` for every dense
subset `A ⊆ K` and continuous function `f : K → ℝ`. -/
theorem csSup_range_eq_csSup_image_of_compactSpace (hA : Dense A) {f : K → ℝ} (hf : Continuous f) :
    sSup (range f) = sSup (f '' A) :=
  hA.csSup_range_eq_csSup_image hf (isCompact_range hf).bddAbove

/-- On a compact space `K`, `sSup (f '' Set.univ) = sSup (f '' A)` for every dense subset `A ⊆ K`
and continuous function `f : K → ℝ`. -/
theorem csSup_univ_eq_csSup_image_of_compactSpace (hA : Dense A) {f : K → ℝ} (hf : Continuous f) :
    sSup (f '' univ) = sSup (f '' A) := by
  rw [image_univ, hA.csSup_range_eq_csSup_image_of_compactSpace hf]

/-- On a compact space `K` with dense subset `A ⊆ K` and continuous `f : K → ℝ`, the indexed
supremum `⨆ x : K, f x` equals `⨆ a : A, f a`. -/
theorem ciSup_eq_ciSup_subtype (hA : Dense A) {f : K → ℝ} (hf : Continuous f) :
    (⨆ x : K, f x) = ⨆ a : A, f a := by
  rw [iSup, iSup, ← image_eq_range f A]
  exact hA.csSup_range_eq_csSup_image_of_compactSpace hf

end CompactSpace

end Dense

/-! ### Unique Lipschitz Extension to the Topological Closure -/

namespace Set

/-- The canonical inclusion `Set.inclusion subset_closure` from a subset `S` of a pseudometric
space `M` into `closure S` is distance-preserving. -/
theorem isometry_inclusion_subset_closure {M : Type*} [PseudoMetricSpace M] (S : Set M) :
    Isometry (Set.inclusion (subset_closure (s := S))) :=
  fun _ _ ↦ rfl

/-- The canonical inclusion `Set.inclusion subset_closure` from a subset `S` of a topological
space `M` into `closure S` has dense range. -/
theorem denseRange_inclusion_subset_closure {M : Type*} [TopologicalSpace M] (S : Set M) :
    DenseRange (Set.inclusion (subset_closure (s := S))) := by
  intro ⟨x, hx⟩
  rw [mem_closure_iff]
  rintro U hU hxU
  rcases isOpen_induced_iff.mp hU with ⟨V, hV, rfl⟩
  obtain ⟨y, hyV, hyS⟩ := mem_closure_iff.mp hx V hV hxU
  exact ⟨⟨y, subset_closure hyS⟩, hyV, ⟨⟨y, hyS⟩, rfl⟩⟩

end Set

namespace LipschitzWith

section ClosureExtend

variable {M Y : Type*} [PseudoMetricSpace M] [MetricSpace Y] {K : ℝ≥0} {S : Set M} {f : S → Y}

/-- Canonical `K`-Lipschitz extension `closure S → Y` of a `K`-Lipschitz map `f : S → Y` from a
subset `S` of a pseudometric space `M`. -/
noncomputable def closureExtend (_hf : LipschitzWith K f) : closure S → Y :=
  ((Set.isometry_inclusion_subset_closure S).isUniformInducing.isDenseInducing
    (Set.denseRange_inclusion_subset_closure S)).extend f

/-- Unfolding characterization of `LipschitzWith.closureExtend` via dense inducing extension along
`Set.inclusion subset_closure`. -/
theorem closureExtend_def (hf : LipschitzWith K f) :
    hf.closureExtend =
      ((Set.isometry_inclusion_subset_closure S).isUniformInducing.isDenseInducing
        (Set.denseRange_inclusion_subset_closure S)).extend f :=
  rfl

/-- `LipschitzWith.closureExtend hf` agrees with `f` on every point `x ∈ S`. -/
@[simp, grind =]
theorem closureExtend_restrict (hf : LipschitzWith K f) (x : M) (hx : x ∈ S) :
    hf.closureExtend ⟨x, subset_closure hx⟩ = f ⟨x, hx⟩ := by
  rw [closureExtend_def]
  exact uniformly_extend_of_ind (Set.isometry_inclusion_subset_closure S).isUniformInducing
    (Set.denseRange_inclusion_subset_closure S) hf.uniformContinuous ⟨x, hx⟩

/-- Uniqueness of continuous extensions to `closure S`: any continuous `g : closure S → Y` agreeing
with `f` on `S` equals `hf.closureExtend`. -/
theorem closureExtend_unique (hf : LipschitzWith K f) {g : closure S → Y} (hg : Continuous g)
    (hfg : ∀ x (hx : x ∈ S), g ⟨x, subset_closure hx⟩ = f ⟨x, hx⟩) :
    g = hf.closureExtend := by
  rw [closureExtend_def]
  exact (uniformly_extend_unique (Set.isometry_inclusion_subset_closure S).isUniformInducing
    (Set.denseRange_inclusion_subset_closure S) (fun u ↦ hfg u.val u.property) hg).symm

section CompleteTarget

variable [CompleteSpace Y]

/-- `LipschitzWith.closureExtend hf` is continuous on `closure S`. -/
theorem continuous_closureExtend (hf : LipschitzWith K f) : Continuous hf.closureExtend := by
  rw [closureExtend_def]
  exact (uniformContinuous_uniformly_extend
    (Set.isometry_inclusion_subset_closure S).isUniformInducing
    (Set.denseRange_inclusion_subset_closure S) hf.uniformContinuous).continuous

/-- `LipschitzWith.closureExtend hf` preserves the Lipschitz constant `K` on `closure S`. -/
theorem lipschitzWith_closureExtend (hf : LipschitzWith K f) :
    LipschitzWith K hf.closureExtend := by
  refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
  let incl := Set.inclusion (subset_closure (s := S))
  have hd : DenseRange (Prod.map incl incl) :=
    (Set.denseRange_inclusion_subset_closure S).prodMap (Set.denseRange_inclusion_subset_closure S)
  have hclosed : IsClosed {p : closure S × closure S |
      dist (hf.closureExtend p.1) (hf.closureExtend p.2) ≤ (K : ℝ) * dist p.1 p.2} :=
    isClosed_le ((hf.continuous_closureExtend.comp continuous_fst).dist
      (hf.continuous_closureExtend.comp continuous_snd))
      (continuous_const.mul (continuous_fst.dist continuous_snd))
  have hsub : range (Prod.map incl incl) ⊆ {p : closure S × closure S |
      dist (hf.closureExtend p.1) (hf.closureExtend p.2) ≤ (K : ℝ) * dist p.1 p.2} := by
    rintro _ ⟨⟨u, v⟩, rfl⟩
    change dist (hf.closureExtend ⟨u.val, subset_closure u.property⟩)
      (hf.closureExtend ⟨v.val, subset_closure v.property⟩) ≤ (K : ℝ) * dist u v
    rw [hf.closureExtend_restrict u.val u.property, hf.closureExtend_restrict v.val v.property]
    exact hf.dist_le_mul u v
  exact hclosed.closure_subset_iff.mpr hsub (hd (x, y))

/-- Sequential characterization of `LipschitzWith.closureExtend`: for any sequence `u : ℕ → S`
converging in `M` to `x : closure S`, `f (u n)` converges in `Y` to `hf.closureExtend x`. -/
theorem tendsto_closureExtend (hf : LipschitzWith K f) {u : ℕ → S} {x : closure S}
    (hu : Tendsto (fun n ↦ (u n : M)) atTop (𝓝 (x : M))) :
    Tendsto (fun n ↦ f (u n)) atTop (𝓝 (hf.closureExtend x)) := by
  have hu' : Tendsto (fun n ↦ (⟨(u n).val,
    subset_closure (u n).property⟩ : closure S)) atTop (𝓝 x) :=
    tendsto_subtype_rng.mpr hu
  have hcomp := (hf.continuous_closureExtend.tendsto x).comp hu'
  exact hcomp.congr fun n ↦ hf.closureExtend_restrict (u n).val (u n).property

end CompleteTarget

end ClosureExtend

end LipschitzWith

namespace Metric

/-- Every `K`-Lipschitz map `f : S → Y` from a subset `S` of a pseudometric space `M` into a
complete metric space `Y` admits a unique `K`-Lipschitz extension `closure S → Y`. -/
theorem existsUnique_lipschitzWith_extension_closure {M Y : Type*} [PseudoMetricSpace M]
    [MetricSpace Y] [CompleteSpace Y] {K : ℝ≥0} {S : Set M} {f : S → Y} (hf : LipschitzWith K f) :
    ∃! g : closure S → Y,
      LipschitzWith K g ∧ ∀ x (hx : x ∈ S), g ⟨x, subset_closure hx⟩ = f ⟨x, hx⟩ :=
  ⟨hf.closureExtend, ⟨hf.lipschitzWith_closureExtend, hf.closureExtend_restrict⟩,
    fun _ ⟨hgK, hgf⟩ ↦ hf.closureExtend_unique hgK.continuous hgf⟩

/-- Every non-expansive (`1`-Lipschitz) real-valued map `f : S → ℝ` on a subset `S` of a metric
space `M` admits a unique non-expansive extension `closure S → ℝ`. -/
theorem existsUnique_nonexpansive_extension_closure_real {M : Type*} [MetricSpace M]
    {S : Set M} {f : S → ℝ} (hf : LipschitzWith 1 f) :
    ∃! g : closure S → ℝ,
      LipschitzWith 1 g ∧ ∀ x (hx : x ∈ S), g ⟨x, subset_closure hx⟩ = f ⟨x, hx⟩ :=
  existsUnique_lipschitzWith_extension_closure hf

/-- The indiscrete pseudometric `dist = 0` on an arbitrary type `α`, induced by the constant map to
`Unit`. -/
@[instance_reducible]
def indiscretePseudoMetricSpace (α : Type*) : PseudoMetricSpace α :=
  PseudoMetricSpace.induced (Function.const α ()) inferInstance

/-- Under `Metric.indiscretePseudoMetricSpace`, every pair of points has distance `0`. -/
theorem indiscretePseudoMetricSpace_dist_eq_zero {α : Type*} (x y : α) :
    @dist α (indiscretePseudoMetricSpace α).toDist x y = 0 :=
  dist_self ()

end Metric

/-! ### Freudenthal–Hurewicz Bijectivity and Hypothesis-Sharpness Counterexamples -/

namespace Isometry

/-- **Freudenthal–Hurewicz bijectivity**: every distance-preserving self-map of a compact extended
metric space (in particular of any compact metric space) is bijective. -/
theorem bijective_of_compactSpace {X : Type*} [EMetricSpace X] [CompactSpace X] {f : X → X}
    (hf : Isometry f) : Function.Bijective f :=
  ⟨hf.injective, hf.surjective_of_compactSpace⟩

/-- On `ℕ` with its standard Euclidean metric, `Nat.succ` is distance-preserving. -/
theorem isometry_nat_succ : Isometry Nat.succ := by
  refine Isometry.of_dist_eq fun m n ↦ ?_
  change dist ((m + 1 : ℕ) : ℝ) ((n + 1 : ℕ) : ℝ) = dist (m : ℝ) (n : ℝ)
  push_cast
  simp [Real.dist_eq]

/-- **Sharpness of compactness in Freudenthal–Hurewicz**: on the non-compact metric space `ℕ`,
`Nat.succ` is an isometry that is not surjective. -/
theorem not_surjective_nat_succ : Isometry Nat.succ ∧ ¬ Function.Surjective Nat.succ :=
  ⟨isometry_nat_succ, fun h ↦ by obtain ⟨n, hn⟩ := h 0; exact Nat.succ_ne_zero n hn⟩

/-- **Sharpness of point separation in Freudenthal–Hurewicz**: on the two-point type `Fin 2`
equipped with the indiscrete pseudometric `dist = 0`, the space is compact and the constant map
`Function.const (Fin 2) 0` is distance-preserving, yet it is not surjective. -/
theorem exists_compactSpace_pseudoMetricSpace_not_surjective :
    ∃ ps : PseudoMetricSpace (Fin 2),
      (∀ x y : Fin 2, @dist (Fin 2) ps.toDist x y = 0) ∧
      @CompactSpace (Fin 2) ps.toUniformSpace.toTopologicalSpace ∧
      @Isometry (Fin 2) (Fin 2) ps.toPseudoEMetricSpace ps.toPseudoEMetricSpace
        (Function.const (Fin 2) 0) ∧
      ¬ Function.Surjective (Function.const (Fin 2) (0 : Fin 2)) := by
  let ps := Metric.indiscretePseudoMetricSpace (Fin 2)
  refine ⟨ps, Metric.indiscretePseudoMetricSpace_dist_eq_zero,
    @Finite.compactSpace (Fin 2) ps.toUniformSpace.toTopologicalSpace _, ?_, fun h ↦ ?_⟩
  · refine @Isometry.of_dist_eq (Fin 2) (Fin 2) ps ps (Function.const (Fin 2) 0) fun _ _ ↦ ?_
    rw [Metric.indiscretePseudoMetricSpace_dist_eq_zero,
      Metric.indiscretePseudoMetricSpace_dist_eq_zero]
  · obtain ⟨_, hx⟩ := h 1
    exact Fin.zero_ne_one hx

end Isometry

/-! ### Continuous-Map Bundling, Completion Lift, and `[0, 1]` Reflection on `X ≃ᵢ Y` -/

namespace IsometryEquiv

section ContinuousMap

variable {X Y : Type*} [PseudoEMetricSpace X] [PseudoEMetricSpace Y]

/-- Bundle an isometric equivalence `e : X ≃ᵢ Y` as a continuous map `C(X, Y)`. -/
def toContinuousMap (e : X ≃ᵢ Y) : C(X, Y) :=
  ⟨e, e.continuous⟩

/-- Explicit constructor equation for `IsometryEquiv.toContinuousMap`. -/
theorem toContinuousMap_def (e : X ≃ᵢ Y) : e.toContinuousMap = ⟨e, e.continuous⟩ :=
  rfl

@[simp, grind =]
theorem toContinuousMap_apply (e : X ≃ᵢ Y) (x : X) : e.toContinuousMap x = e x :=
  rfl

end ContinuousMap

section Completion

variable {X Y Z : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Y] [PseudoMetricSpace Z]

/-- Lift an isometric equivalence `e : X ≃ᵢ Y` between pseudometric spaces to an isometric
equivalence `UniformSpace.Completion X ≃ᵢ UniformSpace.Completion Y` between their metric
completions. -/
noncomputable def completionMap (e : X ≃ᵢ Y) :
    UniformSpace.Completion X ≃ᵢ UniformSpace.Completion Y where
  toFun := UniformSpace.Completion.map e
  invFun := UniformSpace.Completion.map e.symm
  left_inv x := by
    have hcomp := congrFun (UniformSpace.Completion.map_comp
      e.symm.isometry.uniformContinuous e.isometry.uniformContinuous) x
    simpa only [Function.comp_apply, e.symm_comp_self, UniformSpace.Completion.map_id,
      id_eq] using hcomp
  right_inv y := by
    have hcomp := congrFun (UniformSpace.Completion.map_comp
      e.isometry.uniformContinuous e.symm.isometry.uniformContinuous) y
    simpa only [Function.comp_apply, e.self_comp_symm, UniformSpace.Completion.map_id,
      id_eq] using hcomp
  isometry_toFun := e.isometry.completion_map

/-- Evaluation of `IsometryEquiv.completionMap` via `UniformSpace.Completion.map`. -/
theorem completionMap_def (e : X ≃ᵢ Y) (x : UniformSpace.Completion X) :
    e.completionMap x = UniformSpace.Completion.map e x :=
  rfl

@[simp, grind =]
theorem completionMap_coe (e : X ≃ᵢ Y) (x : X) :
    e.completionMap x = (e x : UniformSpace.Completion Y) :=
  UniformSpace.Completion.map_coe e.isometry.uniformContinuous x

@[simp, grind =]
theorem completionMap_refl :
    (IsometryEquiv.refl X).completionMap = IsometryEquiv.refl (UniformSpace.Completion X) := by
  ext x; exact congrFun (UniformSpace.Completion.map_id (α := X)) x

@[simp, grind =]
theorem completionMap_symm (e : X ≃ᵢ Y) :
    e.symm.completionMap = e.completionMap.symm :=
  rfl

@[simp, grind =]
theorem completionMap_trans (e₁ : X ≃ᵢ Y) (e₂ : Y ≃ᵢ Z) :
    (e₁.trans e₂).completionMap = e₁.completionMap.trans e₂.completionMap := by
  ext x
  exact (congrFun (UniformSpace.Completion.map_comp
    e₂.isometry.uniformContinuous e₁.isometry.uniformContinuous) x).symm

@[simp, grind =]
theorem completionMap_one : (1 : X ≃ᵢ X).completionMap = 1 :=
  completionMap_refl

@[simp, grind =]
theorem completionMap_mul (e₁ e₂ : X ≃ᵢ X) :
    (e₁ * e₂).completionMap = e₁.completionMap * e₂.completionMap :=
  completionMap_trans e₂ e₁

variable (X) in
/-- Functorial group homomorphism lifting self-isometries of a pseudometric space `X` to its metric
completion. -/
noncomputable def completionMonoidHom :
    (X ≃ᵢ X) →* (UniformSpace.Completion X ≃ᵢ UniformSpace.Completion X) where
  toFun := completionMap
  map_one' := completionMap_one
  map_mul' := completionMap_mul

variable (X) in
/-- Explicit definition of `IsometryEquiv.completionMonoidHom`. -/
theorem completionMonoidHom_def :
    completionMonoidHom X =
      { toFun := completionMap, map_one' := completionMap_one, map_mul' := completionMap_mul } :=
  rfl

@[simp, grind =]
theorem completionMonoidHom_apply (e : X ≃ᵢ X) : completionMonoidHom X e = e.completionMap :=
  rfl

end Completion

section UnitInterval

/-- Order-reversing reflection `x ↦ 1 - x` on the unit interval `Set.Icc (0 : ℝ) 1` as a
self-isometry. -/
def unitIntervalFlip : Icc (0 : ℝ) 1 ≃ᵢ Icc (0 : ℝ) 1 where
  toFun x := ⟨1 - x.val, ⟨sub_nonneg.mpr x.property.2, sub_le_self 1 x.property.1⟩⟩
  invFun x := ⟨1 - x.val, ⟨sub_nonneg.mpr x.property.2, sub_le_self 1 x.property.1⟩⟩
  left_inv x := Subtype.ext (sub_sub_cancel 1 x.val)
  right_inv x := Subtype.ext (sub_sub_cancel 1 x.val)
  isometry_toFun := Isometry.of_dist_eq fun x y ↦ by
    change dist (1 - x.val) (1 - y.val) = dist x.val y.val
    rw [Real.dist_eq, Real.dist_eq, sub_sub_sub_cancel_left, abs_sub_comm]

/-- Pointwise definition of `IsometryEquiv.unitIntervalFlip`. -/
theorem unitIntervalFlip_def (x : Icc (0 : ℝ) 1) :
    unitIntervalFlip x = ⟨1 - x.val, ⟨sub_nonneg.mpr x.property.2, sub_le_self 1 x.property.1⟩⟩ :=
  rfl

@[simp, grind =]
theorem coe_unitIntervalFlip_apply (x : Icc (0 : ℝ) 1) :
    (unitIntervalFlip x : ℝ) = 1 - (x : ℝ) :=
  rfl

@[simp]
theorem unitIntervalFlip_symm : unitIntervalFlip.symm = unitIntervalFlip := rfl

@[simp]
theorem unitIntervalFlip_mul_self : unitIntervalFlip * unitIntervalFlip = 1 := by
  ext x; exact sub_sub_cancel 1 x.val

/-- `Set.Icc (0 : ℝ) 1 ≃ᵢ Set.Icc (0 : ℝ) 1` is non-trivial, witnessed by `unitIntervalFlip ≠ 1`. -/
theorem nontrivial_unitInterval : Nontrivial (Icc (0 : ℝ) 1 ≃ᵢ Icc (0 : ℝ) 1) :=
  ⟨⟨unitIntervalFlip, 1, fun h ↦ by
    have h0 : (unitIntervalFlip ⟨0, left_mem_Icc.mpr zero_le_one⟩ : ℝ) =
        ((1 : Icc (0 : ℝ) 1 ≃ᵢ Icc (0 : ℝ) 1) ⟨0, left_mem_Icc.mpr zero_le_one⟩ : ℝ) :=
      congrArg Subtype.val (congr($h ⟨0, left_mem_Icc.mpr zero_le_one⟩))
    simp at h0⟩⟩

end UnitInterval

end IsometryEquiv

/-! ### Uniform Metric Space and Topological Group of Isometric Equivalences -/

namespace Metric

/-- The space of isometric equivalences `X ≃ᵢ Y` equipped with the uniform extended pseudometric
`edist e₁ e₂ = ⨆ x : X, edist (e₁ x) (e₂ x)` (and the compatible finite uniform metric when `Y` is
bounded), as opposed to the compact-open (= pointwise) topology on bare `X ≃ᵢ Y`. -/
structure UniformIsometryEquiv (X Y : Type*) [PseudoEMetricSpace X] [PseudoEMetricSpace Y] where
  /-- Equip an isometric equivalence `e : X ≃ᵢ Y` with the uniform metric structure. -/
  ofIsometryEquiv ::
  /-- Underlying isometric equivalence `X ≃ᵢ Y`. -/
  toIsometryEquiv : X ≃ᵢ Y

namespace UniformIsometryEquiv

section Basic

variable {X Y Z : Type*} [PseudoEMetricSpace X] [PseudoEMetricSpace Y] [PseudoEMetricSpace Z]

@[simp]
theorem toIsometryEquiv_ofIsometryEquiv (e : X ≃ᵢ Y) :
    (ofIsometryEquiv e).toIsometryEquiv = e :=
  rfl

@[simp, grind =]
theorem ofIsometryEquiv_toIsometryEquiv (e : UniformIsometryEquiv X Y) :
    ofIsometryEquiv e.toIsometryEquiv = e :=
  rfl

variable (X Y) in
/-- Canonical bijection between `UniformIsometryEquiv X Y` and `X ≃ᵢ Y`. -/
def equivIsometryEquiv : UniformIsometryEquiv X Y ≃ (X ≃ᵢ Y) where
  toFun := toIsometryEquiv
  invFun := ofIsometryEquiv
  left_inv _ := rfl
  right_inv _ := rfl

@[simp, grind =]
theorem equivIsometryEquiv_apply (e : UniformIsometryEquiv X Y) :
    equivIsometryEquiv X Y e = e.toIsometryEquiv :=
  rfl

@[simp, grind =]
theorem equivIsometryEquiv_symm_apply (e : X ≃ᵢ Y) :
    (equivIsometryEquiv X Y).symm e = ofIsometryEquiv e :=
  rfl

/-- `EquivLike` instance on `UniformIsometryEquiv X Y`. -/
@[macro_inline]
instance instEquivLike : EquivLike (UniformIsometryEquiv X Y) X Y where
  coe e := e.toIsometryEquiv
  inv e := e.toIsometryEquiv.symm
  left_inv e := e.toIsometryEquiv.left_inv
  right_inv e := e.toIsometryEquiv.right_inv
  coe_injective'
    | ⟨_⟩, ⟨_⟩, h, _ => congrArg ofIsometryEquiv (DFunLike.coe_injective h)

/-- `IsometryClass` instance on `UniformIsometryEquiv X Y`. -/
instance instIsometryClass : IsometryClass (UniformIsometryEquiv X Y) X Y where
  isometry e := e.toIsometryEquiv.isometry

@[ext]
theorem ext {e₁ e₂ : UniformIsometryEquiv X Y} (h : ∀ x, e₁ x = e₂ x) : e₁ = e₂ :=
  DFunLike.ext e₁ e₂ h

@[simp, grind =]
theorem ofIsometryEquiv_apply (e : X ≃ᵢ Y) (x : X) : ofIsometryEquiv e x = e x := rfl

@[simp, grind =]
theorem toIsometryEquiv_apply (e : UniformIsometryEquiv X Y) (x : X) :
    e.toIsometryEquiv x = e x := rfl

/-- Every `e : UniformIsometryEquiv X Y` is distance-preserving. -/
protected theorem isometry (e : UniformIsometryEquiv X Y) : Isometry e :=
  e.toIsometryEquiv.isometry

/-- Every `e : UniformIsometryEquiv X Y` is continuous. -/
protected theorem continuous (e : UniformIsometryEquiv X Y) : Continuous e :=
  e.toIsometryEquiv.continuous

/-- Pointwise extended distance preservation for `e : UniformIsometryEquiv X Y`. -/
protected theorem edist_eq (e : UniformIsometryEquiv X Y) (x₁ x₂ : X) :
    edist (e x₁) (e x₂) = edist x₁ x₂ :=
  e.toIsometryEquiv.edist_eq x₁ x₂

variable (X) in
/-- Identity uniform isometric equivalence on `X`. -/
protected def refl : UniformIsometryEquiv X X :=
  ofIsometryEquiv (IsometryEquiv.refl X)

/-- Inverse of a uniform isometric equivalence. -/
protected def symm (e : UniformIsometryEquiv X Y) : UniformIsometryEquiv Y X :=
  ofIsometryEquiv e.toIsometryEquiv.symm

/-- Composition of uniform isometric equivalences. -/
protected def trans (e₁ : UniformIsometryEquiv X Y) (e₂ : UniformIsometryEquiv Y Z) :
    UniformIsometryEquiv X Z :=
  ofIsometryEquiv (e₁.toIsometryEquiv.trans e₂.toIsometryEquiv)

@[simp, grind =]
theorem refl_apply (x : X) : UniformIsometryEquiv.refl X x = x := rfl

@[simp, grind =]
theorem trans_apply (e₁ : UniformIsometryEquiv X Y) (e₂ : UniformIsometryEquiv Y Z) (x : X) :
    e₁.trans e₂ x = e₂ (e₁ x) := rfl

@[simp, grind =]
theorem symm_symm (e : UniformIsometryEquiv X Y) : e.symm.symm = e := rfl

@[simp, grind =]
theorem apply_symm_apply (e : UniformIsometryEquiv X Y) (y : Y) : e (e.symm y) = y :=
  e.toIsometryEquiv.apply_symm_apply y

@[simp, grind =]
theorem symm_apply_apply (e : UniformIsometryEquiv X Y) (x : X) : e.symm (e x) = x :=
  e.toIsometryEquiv.symm_apply_apply x

@[simp, grind =]
theorem toIsometryEquiv_refl :
    (UniformIsometryEquiv.refl X).toIsometryEquiv = IsometryEquiv.refl X := rfl

@[simp, grind =]
theorem toIsometryEquiv_symm (e : UniformIsometryEquiv X Y) :
    e.symm.toIsometryEquiv = e.toIsometryEquiv.symm := rfl

@[simp, grind =]
theorem toIsometryEquiv_trans (e₁ : UniformIsometryEquiv X Y) (e₂ : UniformIsometryEquiv Y Z) :
    (e₁.trans e₂).toIsometryEquiv = e₁.toIsometryEquiv.trans e₂.toIsometryEquiv := rfl

/-- Group structure on `UniformIsometryEquiv X X` with multiplication given by composition
`(e₁ * e₂) x = e₁ (e₂ x)`. -/
instance instGroup : Group (UniformIsometryEquiv X X) where
  one := UniformIsometryEquiv.refl X
  mul e₁ e₂ := e₂.trans e₁
  inv := UniformIsometryEquiv.symm
  mul_assoc _ _ _ := rfl
  one_mul _ := ext fun _ ↦ rfl
  mul_one _ := ext fun _ ↦ rfl
  inv_mul_cancel e := ext e.symm_apply_apply

@[simp] theorem coe_one : ⇑(1 : UniformIsometryEquiv X X) = id := rfl

@[simp] theorem coe_mul (e₁ e₂ : UniformIsometryEquiv X X) : ⇑(e₁ * e₂) = e₁ ∘ e₂ := rfl

/-- Pointwise evaluation of `1 : UniformIsometryEquiv X X`. -/
theorem one_apply (x : X) : (1 : UniformIsometryEquiv X X) x = x := rfl

/-- Pointwise evaluation of multiplication in `UniformIsometryEquiv X X`. -/
theorem mul_apply (e₁ e₂ : UniformIsometryEquiv X X) (x : X) : (e₁ * e₂) x = e₁ (e₂ x) := rfl

/-- Group inversion on `UniformIsometryEquiv X X` agrees with `symm`. -/
theorem inv_def (e : UniformIsometryEquiv X X) : e⁻¹ = e.symm := rfl

@[simp, grind =]
theorem inv_apply_self (e : UniformIsometryEquiv X X) (x : X) : e⁻¹ (e x) = x :=
  e.symm_apply_apply x

@[simp, grind =]
theorem apply_inv_self (e : UniformIsometryEquiv X X) (x : X) : e (e⁻¹ x) = x :=
  e.apply_symm_apply x

variable (X) in
/-- Multiplicative group isomorphism between `UniformIsometryEquiv X X` and `X ≃ᵢ X`. -/
def mulEquiv : UniformIsometryEquiv X X ≃* (X ≃ᵢ X) where
  toFun := toIsometryEquiv
  invFun := ofIsometryEquiv
  left_inv _ := rfl
  right_inv _ := rfl
  map_mul' _ _ := rfl

variable (X) in
/-- Explicit definition of `UniformIsometryEquiv.mulEquiv`. -/
theorem mulEquiv_def :
    mulEquiv X =
      { toFun := toIsometryEquiv, invFun := ofIsometryEquiv,
        left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl, map_mul' := fun _ _ ↦ rfl } :=
  rfl

@[simp, grind =]
theorem mulEquiv_apply (e : UniformIsometryEquiv X X) : mulEquiv X e = e.toIsometryEquiv := rfl

@[simp, grind =]
theorem mulEquiv_symm_apply (e : X ≃ᵢ X) : (mulEquiv X).symm e = ofIsometryEquiv e := rfl

end Basic

section UniformMetric

variable {X Y : Type*} [PseudoEMetricSpace X]

/-- Uniform extended pseudometric `edist e₁ e₂ = ⨆ x : X, edist (e₁ x) (e₂ x)` on
`UniformIsometryEquiv X Y`, induced from `X →ᵤ Y` (`UniformFun`). -/
noncomputable instance instPseudoEMetricSpace [PseudoEMetricSpace Y] :
    PseudoEMetricSpace (UniformIsometryEquiv X Y) :=
  PseudoEMetricSpace.induced (fun e : UniformIsometryEquiv X Y ↦ UniformFun.ofFun ⇑e) inferInstance

/-- Explicit supremum formula for the uniform extended pseudodistance on
`UniformIsometryEquiv X Y`. -/
theorem edist_def [PseudoEMetricSpace Y] (e₁ e₂ : UniformIsometryEquiv X Y) :
    edist e₁ e₂ = ⨆ x : X, edist (e₁ x) (e₂ x) :=
  rfl

/-- Upper-bound characterization of `edist e₁ e₂ ≤ C` on `UniformIsometryEquiv X Y`. -/
theorem edist_le [PseudoEMetricSpace Y] {e₁ e₂ : UniformIsometryEquiv X Y} {C : ℝ≥0∞} :
    edist e₁ e₂ ≤ C ↔ ∀ x : X, edist (e₁ x) (e₂ x) ≤ C :=
  iSup_le_iff

/-- Pointwise distances are bounded above by the uniform extended distance. -/
theorem edist_apply_le [PseudoEMetricSpace Y] (e₁ e₂ : UniformIsometryEquiv X Y) (x : X) :
    edist (e₁ x) (e₂ x) ≤ edist e₁ e₂ :=
  le_iSup (fun x ↦ edist (e₁ x) (e₂ x)) x

/-- Point evaluation `e ↦ e x` is `1`-Lipschitz on `UniformIsometryEquiv X Y`. -/
theorem lipschitzWith_eval [PseudoEMetricSpace Y] (x : X) :
    LipschitzWith 1 (fun e : UniformIsometryEquiv X Y ↦ e x) := fun e₁ e₂ ↦ by
  simpa only [ENNReal.coe_one, one_mul] using edist_apply_le e₁ e₂ x

/-- Uniform extended metric space instance on `UniformIsometryEquiv X Y` when `Y` is an extended
metric space. -/
noncomputable instance instEMetricSpace [EMetricSpace Y] :
    EMetricSpace (UniformIsometryEquiv X Y) :=
  { instPseudoEMetricSpace with
    eq_of_edist_eq_zero := fun {e₁ e₂} h ↦ ext fun x ↦
      eq_of_edist_eq_zero (le_antisymm ((edist_apply_le e₁ e₂ x).trans h.le) zero_le) }

/-- Finite uniform pseudometric `dist e₁ e₂ = ⨆ x : X, dist (e₁ x) (e₂ x)` on
`UniformIsometryEquiv X Y` when `Y` is a bounded pseudometric space, constructed via
`PseudoEMetricSpace.toPseudoMetricSpaceOfDist` so `edist` and `toUniformSpace` are definitionally
equal to `instPseudoEMetricSpace`. -/
noncomputable instance instPseudoMetricSpace [PseudoMetricSpace Y] [BoundedSpace Y] :
    PseudoMetricSpace (UniformIsometryEquiv X Y) :=
  PseudoEMetricSpace.toPseudoMetricSpaceOfDist
    (fun e₁ e₂ ↦ ⨆ x : X, dist (e₁ x) (e₂ x))
    (fun _ _ ↦ Real.iSup_nonneg fun _ ↦ dist_nonneg)
    (fun e₁ e₂ ↦ edist_dist (UniformFun.ofFun ⇑e₁) (UniformFun.ofFun ⇑e₂))

/-- Explicit supremum formula for the finite uniform distance on `UniformIsometryEquiv X Y` when
`[BoundedSpace Y]`. -/
theorem dist_def [PseudoMetricSpace Y] [BoundedSpace Y] (e₁ e₂ : UniformIsometryEquiv X Y) :
    dist e₁ e₂ = ⨆ x : X, dist (e₁ x) (e₂ x) :=
  rfl

/-- Upper-bound characterization of `dist e₁ e₂ ≤ C` (`0 ≤ C`) on `UniformIsometryEquiv X Y` when
`[BoundedSpace Y]`. -/
theorem dist_le [PseudoMetricSpace Y] [BoundedSpace Y] {e₁ e₂ : UniformIsometryEquiv X Y}
    {C : ℝ} (hC : 0 ≤ C) :
    dist e₁ e₂ ≤ C ↔ ∀ x : X, dist (e₁ x) (e₂ x) ≤ C :=
  UniformFun.dist_le (f := UniformFun.ofFun ⇑e₁) (g := UniformFun.ofFun ⇑e₂) hC

/-- Pointwise real distances are bounded above by `dist e₁ e₂` on `UniformIsometryEquiv X Y` when
`[BoundedSpace Y]`. -/
theorem dist_apply_le [PseudoMetricSpace Y] [BoundedSpace Y] (e₁ e₂ : UniformIsometryEquiv X Y)
    (x : X) :
    dist (e₁ x) (e₂ x) ≤ dist e₁ e₂ :=
  (dist_le dist_nonneg).mp le_rfl x

/-- When `Y` is bounded, `UniformIsometryEquiv X Y` is also a bounded pseudometric space. -/
noncomputable instance instBoundedSpace [PseudoMetricSpace Y] [BoundedSpace Y] :
    BoundedSpace (UniformIsometryEquiv X Y) where
  bounded_univ := by
    rw [Metric.isBounded_iff_ediam_ne_top, ← lt_top_iff_ne_top]
    refine lt_of_le_of_lt ?_ (BoundedSpace.bounded_univ (α := Y)).ediam_ne_top.lt_top
    simp only [Metric.ediam_le_iff, mem_univ, edist_le, forall_const]
    exact fun _ _ _ ↦ Metric.edist_le_ediam_of_mem (mem_univ _) (mem_univ _)

/-- Finite uniform metric space instance on `UniformIsometryEquiv X Y` when `Y` is a bounded metric
space. -/
noncomputable instance instMetricSpace [MetricSpace Y] [BoundedSpace Y] :
    MetricSpace (UniformIsometryEquiv X Y) :=
  .ofT0PseudoMetricSpace _

end UniformMetric

section TopologicalGroup

variable {X Y : Type*} [PseudoEMetricSpace X] [PseudoEMetricSpace Y]

/-- Subadditivity of the uniform extended pseudometric under composition in
`UniformIsometryEquiv X X`. -/
theorem edist_mul_mul_le (e₁ e₂ f₁ f₂ : UniformIsometryEquiv X X) :
    edist (e₁ * f₁) (e₂ * f₂) ≤ edist e₁ e₂ + edist f₁ f₂ := by
  refine edist_le.mpr fun x ↦ ?_
  calc
    edist ((e₁ * f₁) x) ((e₂ * f₂) x)
        = edist (e₁ (f₁ x)) (e₂ (f₂ x)) := rfl
    _ ≤ edist (e₁ (f₁ x)) (e₂ (f₁ x)) + edist (e₂ (f₁ x)) (e₂ (f₂ x)) := edist_triangle _ _ _
    _ = edist (e₁ (f₁ x)) (e₂ (f₁ x)) + edist (f₁ x) (f₂ x) := by rw [e₂.edist_eq]
    _ ≤ edist e₁ e₂ + edist f₁ f₂ := add_le_add (edist_apply_le e₁ e₂ (f₁ x))
        (edist_apply_le f₁ f₂ x)

private lemma edist_symm_le (e₁ e₂ : UniformIsometryEquiv X Y) :
    edist e₁.symm e₂.symm ≤ edist e₁ e₂ := by
  refine edist_le.mpr fun y ↦ ?_
  calc
    edist (e₁.symm y) (e₂.symm y)
        = edist (e₁ (e₁.symm y)) (e₁ (e₂.symm y)) := (e₁.edist_eq _ _).symm
    _ = edist y (e₁ (e₂.symm y)) := by rw [e₁.apply_symm_apply]
    _ = edist (e₂ (e₂.symm y)) (e₁ (e₂.symm y)) := by rw [e₂.apply_symm_apply]
    _ = edist (e₁ (e₂.symm y)) (e₂ (e₂.symm y)) := edist_comm _ _
    _ ≤ edist e₁ e₂ := edist_apply_le e₁ e₂ (e₂.symm y)

/-- Taking inverses (`symm`) preserves the uniform extended pseudodistance. -/
theorem edist_symm_symm (e₁ e₂ : UniformIsometryEquiv X Y) :
    edist e₁.symm e₂.symm = edist e₁ e₂ :=
  le_antisymm (edist_symm_le e₁ e₂) (edist_symm_le e₁.symm e₂.symm)

/-- Inversion `symm : UniformIsometryEquiv X Y → UniformIsometryEquiv Y X` is an isometry. -/
theorem isometry_symm :
    Isometry (UniformIsometryEquiv.symm : UniformIsometryEquiv X Y → UniformIsometryEquiv Y X) :=
  edist_symm_symm

/-- Group inversion on `UniformIsometryEquiv X X` preserves the uniform extended pseudodistance. -/
theorem edist_inv_inv (e₁ e₂ : UniformIsometryEquiv X X) :
    edist e₁⁻¹ e₂⁻¹ = edist e₁ e₂ :=
  edist_symm_symm e₁ e₂

/-- Group inversion `(·)⁻¹` on `UniformIsometryEquiv X X` is an isometry. -/
theorem isometry_inv :
    Isometry (Inv.inv : UniformIsometryEquiv X X → UniformIsometryEquiv X X) :=
  edist_inv_inv

/-- `UniformIsometryEquiv X X` is a uniform group under the uniform extended pseudometric. -/
instance instIsUniformGroup : IsUniformGroup (UniformIsometryEquiv X X) where
  uniformContinuous_div := by
    refine (LipschitzWith.uniformContinuous (K := 2) fun p q ↦ ?_)
    calc
      edist (p.1 / p.2) (q.1 / q.2)
          = edist (p.1 * p.2⁻¹) (q.1 * q.2⁻¹) := by rw [div_eq_mul_inv, div_eq_mul_inv]
      _ ≤ edist p.1 q.1 + edist p.2⁻¹ q.2⁻¹ := edist_mul_mul_le p.1 q.1 p.2⁻¹ q.2⁻¹
      _ = edist p.1 q.1 + edist p.2 q.2 := by rw [edist_inv_inv]
      _ ≤ edist p q + edist p q := add_le_add (le_max_left _ _) (le_max_right _ _)
      _ = (2 : ℝ≥0) * edist p q := by rw [ENNReal.coe_ofNat, two_mul]

/-- `UniformIsometryEquiv X X` is a topological group under the uniform extended pseudometric. -/
instance instIsTopologicalGroup : IsTopologicalGroup (UniformIsometryEquiv X X) :=
  IsUniformGroup.isTopologicalGroup

end TopologicalGroup

section CompactOpenComparison

variable {X Y : Type*} [PseudoEMetricSpace X] [PseudoEMetricSpace Y]

/-- Forgetting from the uniform topology on `UniformIsometryEquiv X Y` to the compact-open
(= pointwise) topology on `X ≃ᵢ Y` is always continuous. -/
theorem continuous_toIsometryEquiv :
    Continuous (toIsometryEquiv : UniformIsometryEquiv X Y → (X ≃ᵢ Y)) :=
  IsometryEquiv.continuous_iff.mpr fun x ↦ (lipschitzWith_eval x).continuous

/-- When `X` is compact, equipping `X ≃ᵢ Y` with the uniform metric is continuous from the
compact-open (= pointwise) topology. -/
theorem continuous_ofIsometryEquiv [CompactSpace X] :
    Continuous (ofIsometryEquiv : (X ≃ᵢ Y) → UniformIsometryEquiv X Y) := by
  refine continuous_iff_continuousAt.mpr fun e₀ ↦ ?_
  rw [ContinuousAt, EMetric.tendsto_nhds]
  intro ε hε
  let δ : ℝ≥0∞ := min (ε / 4) 1
  have hδ : 0 < δ := lt_min (ENNReal.div_pos hε.ne' (by norm_num)) zero_lt_one
  have h3δ : δ + δ + δ < ε := by
    rcases eq_or_ne ε ⊤ with rfl | hε_top
    · exact ENNReal.add_lt_top.mpr
        ⟨ENNReal.add_lt_top.mpr ⟨min_lt_of_right_lt ENNReal.one_lt_top,
          min_lt_of_right_lt ENNReal.one_lt_top⟩, min_lt_of_right_lt ENNReal.one_lt_top⟩
    · have hle : δ ≤ ε / 4 := min_le_left _ _
      have hdiv_lt : (3 : ℝ≥0∞) * (ε / 4) < 4 * (ε / 4) :=
        ENNReal.mul_lt_mul_left (ENNReal.div_pos hε.ne' (by norm_num)).ne'
          (ENNReal.div_ne_top hε_top (by norm_num)) (by norm_num)
      calc
        δ + δ + δ ≤ ε / 4 + ε / 4 + ε / 4 := add_le_add (add_le_add hle hle) hle
        _ = 3 * (ε / 4) := by ring
        _ < 4 * (ε / 4) := hdiv_lt
        _ = ε := ENNReal.mul_div_cancel (by norm_num) (by norm_num)
  obtain ⟨s, hs⟩ := isCompact_univ.elim_finite_subcover (fun z : X ↦ Metric.eball z δ)
    (fun _ ↦ Metric.isOpen_eball) (fun z _ ↦ mem_iUnion.mpr ⟨z, Metric.mem_eball_self hδ⟩)
  have hev : ∀ᶠ e : X ≃ᵢ Y in 𝓝 e₀, ∀ z ∈ s, edist (e z) (e₀ z) < δ :=
    s.eventually_all.mpr fun z _ ↦
      EMetric.tendsto_nhds.mp ((IsometryEquiv.continuous_iff.mp continuous_id z).tendsto e₀) δ hδ
  filter_upwards [hev] with e he
  refine lt_of_le_of_lt (edist_le.mpr fun x ↦ ?_) h3δ
  obtain ⟨z, hzs, hxz⟩ := mem_iUnion₂.mp (hs (mem_univ x))
  have hxz' : edist x z < δ := Metric.mem_eball.mp hxz
  calc
    edist (e x) (e₀ x)
        ≤ edist (e x) (e z) + edist (e z) (e₀ z) + edist (e₀ z) (e₀ x) := edist_triangle4 _ _ _ _
    _ = edist x z + edist (e z) (e₀ z) + edist x z := by
        rw [e.edist_eq, e₀.edist_eq, edist_comm z x]
    _ ≤ δ + δ + δ := add_le_add (add_le_add hxz'.le (he z hzs).le) hxz'.le

variable (X Y) in
/-- When `X` is compact, `UniformIsometryEquiv X Y` (uniform convergence) and `X ≃ᵢ Y`
(compact-open / pointwise convergence) are canonically homeomorphic. -/
def homeomorphIsometryEquiv [CompactSpace X] : UniformIsometryEquiv X Y ≃ₜ (X ≃ᵢ Y) where
  toEquiv := equivIsometryEquiv X Y
  continuous_toFun := continuous_toIsometryEquiv
  continuous_invFun := continuous_ofIsometryEquiv

@[simp, grind =]
theorem homeomorphIsometryEquiv_apply [CompactSpace X] (e : UniformIsometryEquiv X Y) :
    homeomorphIsometryEquiv X Y e = e.toIsometryEquiv :=
  rfl

@[simp, grind =]
theorem homeomorphIsometryEquiv_symm_apply [CompactSpace X] (e : X ≃ᵢ Y) :
    (homeomorphIsometryEquiv X Y).symm e = ofIsometryEquiv e :=
  rfl

end CompactOpenComparison

section Completion

variable {X Y Z : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Y] [PseudoMetricSpace Z]

/-- Lift `e : UniformIsometryEquiv X Y` to an element of
`UniformIsometryEquiv (UniformSpace.Completion X) (UniformSpace.Completion Y)`. -/
noncomputable def completionMap (e : UniformIsometryEquiv X Y) :
    UniformIsometryEquiv (UniformSpace.Completion X) (UniformSpace.Completion Y) :=
  ofIsometryEquiv e.toIsometryEquiv.completionMap

/-- Explicit definition of `UniformIsometryEquiv.completionMap`. -/
theorem completionMap_def (e : UniformIsometryEquiv X Y) :
    e.completionMap = ofIsometryEquiv e.toIsometryEquiv.completionMap := rfl

@[simp, grind =]
theorem toIsometryEquiv_completionMap (e : UniformIsometryEquiv X Y) :
    e.completionMap.toIsometryEquiv = e.toIsometryEquiv.completionMap := rfl

@[simp, grind =]
theorem completionMap_ofIsometryEquiv (e : X ≃ᵢ Y) :
    (ofIsometryEquiv e).completionMap = ofIsometryEquiv e.completionMap := rfl

@[simp, grind =]
theorem completionMap_coe (e : UniformIsometryEquiv X Y) (x : X) :
    e.completionMap x = (e x : UniformSpace.Completion Y) :=
  e.toIsometryEquiv.completionMap_coe x

@[simp, grind =]
theorem completionMap_refl :
    (UniformIsometryEquiv.refl X).completionMap =
      UniformIsometryEquiv.refl (UniformSpace.Completion X) := by
  ext x; exact DFunLike.congr_fun IsometryEquiv.completionMap_refl x

@[simp, grind =]
theorem completionMap_symm (e : UniformIsometryEquiv X Y) :
    e.symm.completionMap = e.completionMap.symm := rfl

@[simp, grind =]
theorem completionMap_trans (e₁ : UniformIsometryEquiv X Y) (e₂ : UniformIsometryEquiv Y Z) :
    (e₁.trans e₂).completionMap = e₁.completionMap.trans e₂.completionMap := by
  ext x; exact DFunLike.congr_fun (e₁.toIsometryEquiv.completionMap_trans e₂.toIsometryEquiv) x

@[simp, grind =]
theorem completionMap_one : (1 : UniformIsometryEquiv X X).completionMap = 1 :=
  completionMap_refl

@[simp, grind =]
theorem completionMap_mul (e₁ e₂ : UniformIsometryEquiv X X) :
    (e₁ * e₂).completionMap = e₁.completionMap * e₂.completionMap :=
  completionMap_trans e₂ e₁

variable (X) in
/-- Group homomorphism lifting uniform self-isometries of `X` to its metric completion. -/
noncomputable def completionMonoidHom :
    UniformIsometryEquiv X X →*
      UniformIsometryEquiv (UniformSpace.Completion X) (UniformSpace.Completion X) where
  toFun := completionMap
  map_one' := completionMap_one
  map_mul' := completionMap_mul

variable (X) in
/-- Explicit definition of `UniformIsometryEquiv.completionMonoidHom`. -/
theorem completionMonoidHom_def :
    completionMonoidHom X =
      { toFun := completionMap, map_one' := completionMap_one, map_mul' := completionMap_mul } :=
  rfl

@[simp, grind =]
theorem completionMonoidHom_apply (e : UniformIsometryEquiv X X) :
    completionMonoidHom X e = e.completionMap := rfl

/-- Lifting isometric bijections `UniformIsometryEquiv X Y` to metric completions preserves the
uniform extended pseudodistance identically. -/
theorem isometry_completionMap :
    Isometry (completionMap :
      UniformIsometryEquiv X Y →
        UniformIsometryEquiv (UniformSpace.Completion X) (UniformSpace.Completion Y)) := by
  intro e₁ e₂
  refine le_antisymm (edist_le.mpr fun z ↦ ?_) (edist_le.mpr fun x ↦ ?_)
  · have hcont : Continuous (fun w : UniformSpace.Completion X ↦
        edist (e₁.completionMap w) (e₂.completionMap w)) := by
      have hdist : Continuous (fun w : UniformSpace.Completion X ↦
          dist (e₁.completionMap w) (e₂.completionMap w)) :=
        e₁.completionMap.continuous.dist e₂.completionMap.continuous
      exact (ENNReal.continuous_ofReal.comp hdist).congr fun w ↦ (edist_dist _ _).symm
    have hclosed : IsClosed {w : UniformSpace.Completion X |
        edist (e₁.completionMap w) (e₂.completionMap w) ≤ edist e₁ e₂} :=
      isClosed_le hcont continuous_const
    have hsub : range ((↑) : X → UniformSpace.Completion X) ⊆
        {w : UniformSpace.Completion X |
          edist (e₁.completionMap w) (e₂.completionMap w) ≤ edist e₁ e₂} := by
      rintro _ ⟨x, rfl⟩
      change edist (e₁.completionMap x) (e₂.completionMap x) ≤ edist e₁ e₂
      rw [completionMap_coe, completionMap_coe, UniformSpace.Completion.edist_eq]
      exact edist_apply_le e₁ e₂ x
    exact hclosed.closure_subset_iff.mpr hsub (UniformSpace.Completion.denseRange_coe z)
  · calc
      edist (e₁ x) (e₂ x)
          = edist (e₁ x : UniformSpace.Completion Y) (e₂ x : UniformSpace.Completion Y) :=
            (UniformSpace.Completion.edist_eq _ _).symm
      _ = edist (e₁.completionMap x) (e₂.completionMap x) := by
            rw [completionMap_coe, completionMap_coe]
      _ ≤ edist e₁.completionMap e₂.completionMap :=
            edist_apply_le e₁.completionMap e₂.completionMap x

end Completion

section Compactness

/-- Bundle `e : UniformIsometryEquiv X Y` as a continuous map `C(X, Y)`. -/
def toContinuousMap {X Y : Type*} [PseudoEMetricSpace X] [PseudoEMetricSpace Y]
    (e : UniformIsometryEquiv X Y) : C(X, Y) :=
  e.toIsometryEquiv.toContinuousMap

/-- Explicit definition of `UniformIsometryEquiv.toContinuousMap`. -/
theorem toContinuousMap_def {X Y : Type*} [PseudoEMetricSpace X] [PseudoEMetricSpace Y]
    (e : UniformIsometryEquiv X Y) :
    e.toContinuousMap = e.toIsometryEquiv.toContinuousMap := rfl

@[simp, grind =]
theorem toContinuousMap_apply {X Y : Type*} [PseudoEMetricSpace X] [PseudoEMetricSpace Y]
    (e : UniformIsometryEquiv X Y) (x : X) :
    e.toContinuousMap x = e x := rfl

/-- When `X` is compact and `Y` is a pseudometric space, `toContinuousMap` is an isometry from
`UniformIsometryEquiv X Y` into `C(X, Y)`. -/
theorem isometry_toContinuousMap {X Y : Type*} [PseudoEMetricSpace X] [CompactSpace X]
    [PseudoMetricSpace Y] :
    Isometry (toContinuousMap : UniformIsometryEquiv X Y → C(X, Y)) := fun e₁ e₂ ↦ by
  rw [ContinuousMap.edist_eq_iSup]
  rfl

/-- On a compact extended metric space `X`, the range of `toContinuousMap` in `C(X, X)` is the set
of all distance-preserving continuous self-maps of `X`. -/
theorem range_toContinuousMap_eq {X : Type*} [EMetricSpace X] [CompactSpace X] :
    range (toContinuousMap : UniformIsometryEquiv X X → C(X, X)) =
      {f : C(X, X) | Isometry f} := by
  refine Subset.antisymm (range_subset_iff.mpr fun e ↦ e.isometry) fun f hf ↦ ?_
  refine ⟨ofIsometryEquiv hf.isometryEquivOfCompactSpace, ?_⟩
  ext x; exact congrFun hf.coe_isometryEquivOfCompactSpace x

/-- On a compact metric space `X`, the range of `toContinuousMap` is closed in `C(X, X)`. -/
theorem isClosed_range_toContinuousMap {X : Type*} [MetricSpace X] [CompactSpace X] :
    IsClosed (range (toContinuousMap : UniformIsometryEquiv X X → C(X, X))) := by
  rw [range_toContinuousMap_eq]
  have heq : {f : C(X, X) | Isometry f} =
      ⋂ x : X, ⋂ y : X, {f : C(X, X) | dist (f x) (f y) = dist x y} := by
    ext f; simp [isometry_iff_dist_eq]
  rw [heq]
  exact isClosed_iInter fun x ↦ isClosed_iInter fun y ↦
    isClosed_eq ((continuous_eval_const x).dist (continuous_eval_const y)) continuous_const

/-- On a compact metric space `X`, the range of `toContinuousMap` is a compact subset of `C(X, X)`
by Arzelà–Ascoli (`BoundedContinuousFunction.arzela_ascoli₁`). -/
theorem isCompact_range_toContinuousMap {X : Type*} [MetricSpace X] [CompactSpace X] :
    IsCompact (range (toContinuousMap : UniformIsometryEquiv X X → C(X, X))) := by
  let Φ : C(X, X) ≃ᵢ (X →ᵇ X) := ContinuousMap.isometryEquivBoundedOfCompact X X
  let S : Set C(X, X) := range (toContinuousMap : UniformIsometryEquiv X X → C(X, X))
  have hclosedB : IsClosed (Φ '' S) :=
    Φ.toHomeomorph.isClosed_image.mpr isClosed_range_toContinuousMap
  have hequi : Equicontinuous ((↑) : Φ '' S → X → X) := by
    refine (LipschitzWith.uniformEquicontinuous (fun (g : Φ '' S) x ↦ g.val x) 1 ?_).equicontinuous
    rintro ⟨g, f, hfS, rfl⟩
    have hf_iso : Isometry f := by
      change f ∈ range toContinuousMap at hfS
      rw [range_toContinuousMap_eq] at hfS
      exact hfS
    exact hf_iso.lipschitzWith
  have hcompB : IsCompact (Φ '' S) :=
    BoundedContinuousFunction.arzela_ascoli₁ (Φ '' S) hclosedB hequi
  simpa only [S, image_image, Φ.symm_apply_apply, image_id'] using hcompB.image Φ.symm.continuous

/-- **Compactness of the uniform isometry group**: for every compact metric space `X`,
`UniformIsometryEquiv X X` is compact via Arzelà–Ascoli and closedness in `C(X, X)`. -/
instance instCompactSpace {X : Type*} [MetricSpace X] [CompactSpace X] :
    CompactSpace (UniformIsometryEquiv X X) :=
  ⟨isometry_toContinuousMap.isEmbedding.isCompact_iff.mpr
    (by rw [image_univ]; exact isCompact_range_toContinuousMap)⟩

/-- For every compact extended metric space `X`, `UniformIsometryEquiv X X` is compact. -/
theorem compactSpace_of_emetricSpace (X : Type*) [EMetricSpace X] [CompactSpace X] :
    CompactSpace (UniformIsometryEquiv X X) :=
  (homeomorphIsometryEquiv X X).symm.compactSpace

end Compactness

section UnitInterval

/-- Order-reversing reflection `x ↦ 1 - x` on `Set.Icc (0 : ℝ) 1` as an element of
`UniformIsometryEquiv (Set.Icc (0 : ℝ) 1) (Set.Icc (0 : ℝ) 1)`. -/
def unitIntervalFlip : UniformIsometryEquiv (Icc (0 : ℝ) 1) (Icc (0 : ℝ) 1) :=
  ofIsometryEquiv IsometryEquiv.unitIntervalFlip

/-- Explicit definition of `UniformIsometryEquiv.unitIntervalFlip`. -/
theorem unitIntervalFlip_def :
    unitIntervalFlip = ofIsometryEquiv IsometryEquiv.unitIntervalFlip := rfl

@[simp, grind =]
theorem coe_unitIntervalFlip_apply (x : Icc (0 : ℝ) 1) :
    (unitIntervalFlip x : ℝ) = 1 - (x : ℝ) := rfl

@[simp]
theorem unitIntervalFlip_symm : unitIntervalFlip.symm = unitIntervalFlip := rfl

@[simp]
theorem unitIntervalFlip_mul_self : unitIntervalFlip * unitIntervalFlip = 1 := by
  ext x; exact sub_sub_cancel 1 x.val

/-- The uniform distance between `unitIntervalFlip` (`x ↦ 1 - x`) and `1` (`id`) on `[0, 1]` is
exactly `1`. -/
theorem dist_unitIntervalFlip_one : dist unitIntervalFlip 1 = 1 := by
  refine le_antisymm ((dist_le zero_le_one).mpr fun x ↦ ?_) ?_
  · rw [Subtype.dist_eq, coe_unitIntervalFlip_apply, one_apply, Real.dist_eq, abs_le]
    exact ⟨by linarith [x.property.2], by linarith [x.property.1]⟩
  · have h0 := dist_apply_le unitIntervalFlip 1 ⟨0, left_mem_Icc.mpr zero_le_one⟩
    simpa [Subtype.dist_eq, one_apply] using h0

/-- The uniform isometry group of `[0, 1]` is non-trivial, witnessed by `unitIntervalFlip ≠ 1`. -/
instance instNontrivialUnitInterval :
    Nontrivial (UniformIsometryEquiv (Icc (0 : ℝ) 1) (Icc (0 : ℝ) 1)) :=
  ⟨⟨unitIntervalFlip, 1, fun h ↦ by
    have hd := dist_unitIntervalFlip_one
    rw [h, dist_self] at hd
    norm_num at hd⟩⟩

end UnitInterval

end UniformIsometryEquiv

end Metric
