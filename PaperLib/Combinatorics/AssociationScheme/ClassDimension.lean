module

public import PaperLib.Combinatorics.AssociationScheme.Defs
public import PaperLib.Combinatorics.SimpleGraph.MetricDimension
public import Mathlib.Combinatorics.SimpleGraph.CompleteMultipartite

/-!
# Class Dimension of Association Schemes, Graph Metric Dimension, and Fiber Partitions

This module develops class-resolving sets and class dimension for relation partitions and matrix
association schemes, bridges them to graph metric dimension via shortest-path distance schemes,
determines the exact metric dimension of all finite complete multipartite graphs, and resolves the
class dimension of 2-relation fiber-partition schemes:

1. **Class-resolving sets and class dimension (`AssociationScheme`)**:
   `AssociationScheme.IsClassResolving`, `AssociationScheme.relIndex`,
   `AssociationScheme.classDim`, upward monotonicity, universal resolving sets for diagonal
   partitions, existence of optimal finite resolving sets on `[Finite X]`, cardinality bounds,
   index reindexing and vertex-bijection invariance, and the matrix bridge via
   `AssociationScheme.IsMatrixClassResolving` and `AssociationScheme.matrixClassDim`.
2. **Distance-scheme correspondence (`SimpleGraph`)**:
   `SimpleGraph.edistClassRel` (unconditional for every simple graph) and
   `SimpleGraph.distClassRel` (on connected graphs), identifying class-resolving sets and
   class dimension with `SimpleGraph.IsMetricGenerator` and `SimpleGraph.metricDim`.
3. **Complete multipartite graphs (`SimpleGraph`)**:
   the universal characterization `SimpleGraph.isMetricGenerator_completeMultipartiteGraph_iff`
   and exact formula `SimpleGraph.metricDim_completeMultipartiteGraph`
   `(∑ i, (card (V i) - 1)) + (#{i | card (V i) = 1} - 1)` across all finite part families
   (including singleton parts), together with the specialization when at most one part is a
   singleton and `SimpleGraph.metricDim_completeEquipartiteGraph`.
4. **Fibered partition schemes and non-vacuity witnesses (`AssociationScheme`)**:
   `AssociationScheme.fiberPartitionRel` on `f : X → ι`, uniting single-fiber (`card ι = 1`) and
   multi-fiber (`2 ≤ card ι`) regimes via `completeMultipartiteGraph`, verifying
   `IsSymmRelAssociationScheme` for equipartite fibers, computing
   `AssociationScheme.matrixClassDim (completeSchemeAdj X)`, and providing finite positive,
   negative, `K_{2,3}`, `K_{1,1,1}`, and fiber-scheme witnesses under standard Lean axioms.

## Main declarations

* `AssociationScheme.IsClassResolving`, `AssociationScheme.relIndex`,
  `AssociationScheme.classDim`.
* `AssociationScheme.IsMatrixClassResolving`, `AssociationScheme.matrixClassDim`.
* `SimpleGraph.edistClassRel`, `SimpleGraph.distClassRel`,
  `SimpleGraph.isClassResolving_distClassRel_iff_isMetricGenerator`,
  `SimpleGraph.classDim_distClassRel_eq_metricDim`.
* `SimpleGraph.isMetricGenerator_completeMultipartiteGraph_iff`,
  `SimpleGraph.metricDim_completeMultipartiteGraph`,
  `SimpleGraph.metricDim_completeEquipartiteGraph`.
* `AssociationScheme.fiberPartitionRel`, `AssociationScheme.classDim_fiberPartitionRel`,
  `AssociationScheme.isSymmRelAssociationScheme_fiberPartitionRel`,
  `AssociationScheme.matrixClassDim_completeSchemeAdj`.

## References

* Maximiliano Vazquez, *Default-Distance Entropy and Metric Dimension in Finite Geometries*,
  arXiv:2608.27788 (2026) (source licensed under CC BY 4.0).
-/

public section

/-! ### Relation-index and class-resolving sets -/

namespace AssociationScheme

section ClassResolving

variable {X Y I J : Type*}

/-- A subset `S : Set X` is *class-resolving* for a relation family `R : I → Set (X × X)` if
every pair of distinct vertices `x ≠ y` is separated in at least one relation `R i` by some
reference vertex `s ∈ S`. -/
def IsClassResolving (R : I → Set (X × X)) (S : Set X) : Prop :=
  ∀ ⦃x y : X⦄, x ≠ y → ∃ s ∈ S, ¬ ∀ i : I, ((s, x) ∈ R i ↔ (s, y) ∈ R i)

/-- Definitional unfolding of `AssociationScheme.IsClassResolving`. -/
theorem isClassResolving_def (R : I → Set (X × X)) (S : Set X) :
    IsClassResolving R S =
      (∀ ⦃x y : X⦄, x ≠ y → ∃ s ∈ S, ¬ ∀ i : I, ((s, x) ∈ R i ↔ (s, y) ∈ R i)) := by rfl

/-- Contrapositive characterization of `AssociationScheme.IsClassResolving`: vertices agreeing on
every relation from every `s ∈ S` must coincide. -/
@[grind =] theorem isClassResolving_iff (R : I → Set (X × X)) (S : Set X) :
    IsClassResolving R S ↔
      ∀ ⦃x y : X⦄, (∀ s ∈ S, ∀ i : I, ((s, x) ∈ R i ↔ (s, y) ∈ R i)) → x = y := by
  rw [isClassResolving_def]
  refine ⟨fun h x y hxy ↦ by_contra fun hne ↦ let ⟨s, hs, hd⟩ := h hne; hd (hxy s hs),
    fun h x y hne ↦ by_contra fun hn ↦ by push Not at hn; exact hne (h hn)⟩

/-- The unique relation index `i : I` containing `(x, y)` for a partition `R` of `X × X`. -/
noncomputable def relIndex (R : I → Set (X × X)) (hpart : ∀ x y : X, ∃! i : I, (x, y) ∈ R i)
    (x y : X) : I :=
  (hpart x y).choose

/-- Definitional expansion of `AssociationScheme.relIndex`. -/
theorem relIndex_def (R : I → Set (X × X)) (hpart : ∀ x y : X, ∃! i : I, (x, y) ∈ R i)
    (x y : X) : relIndex R hpart x y = (hpart x y).choose := by rfl

/-- Every pair `(x, y)` belongs to `R (relIndex R hpart x y)`. -/
@[simp] theorem mem_relIndex (R : I → Set (X × X)) (hpart : ∀ x y : X, ∃! i : I, (x, y) ∈ R i)
    (x y : X) : (x, y) ∈ R (relIndex R hpart x y) := by
  rw [relIndex_def]; exact (hpart x y).choose_spec.1

/-- Uniqueness specification of `AssociationScheme.relIndex`. -/
theorem relIndex_spec (R : I → Set (X × X)) (hpart : ∀ x y : X, ∃! i : I, (x, y) ∈ R i)
    (x y : X) :
    (x, y) ∈ R (relIndex R hpart x y) ∧ ∀ i : I, (x, y) ∈ R i → i = relIndex R hpart x y := by
  rw [relIndex_def]; exact (hpart x y).choose_spec

/-- If `(x, y) ∈ R i`, then `relIndex R hpart x y = i`. -/
theorem relIndex_unique {R : I → Set (X × X)} (hpart : ∀ x y : X, ∃! i : I, (x, y) ∈ R i)
    {x y : X} {i : I} (hmem : (x, y) ∈ R i) : relIndex R hpart x y = i :=
  ((relIndex_spec R hpart x y).2 i hmem).symm

/-- Equivalence characterizing `relIndex R hpart x y = i` by `(x, y) ∈ R i`. -/
@[simp] theorem relIndex_eq_iff {R : I → Set (X × X)}
    {hpart : ∀ x y : X, ∃! i : I, (x, y) ∈ R i} {x y : X} {i : I} :
    relIndex R hpart x y = i ↔ (x, y) ∈ R i :=
  ⟨fun h ↦ h ▸ mem_relIndex R hpart x y, relIndex_unique hpart⟩

/-- On a diagonal-indexed partition, `relIndex R hpart x y = i₀` if and only if `x = y`. -/
theorem relIndex_eq_i₀_iff {R : I → Set (X × X)} (hpart : ∀ x y : X, ∃! i : I, (x, y) ∈ R i)
    {i₀ : I} (hi₀ : R i₀ = {p : X × X | p.1 = p.2}) {x y : X} :
    relIndex R hpart x y = i₀ ↔ x = y := by
  rw [relIndex_eq_iff, hi₀]; rfl

/-- On a diagonal-indexed partition, `relIndex R hpart x x = i₀`. -/
theorem relIndex_self {R : I → Set (X × X)} (hpart : ∀ x y : X, ∃! i : I, (x, y) ∈ R i)
    {i₀ : I} (hi₀ : R i₀ = {p : X × X | p.1 = p.2}) (x : X) :
    relIndex R hpart x x = i₀ :=
  (relIndex_eq_i₀_iff hpart hi₀).mpr rfl

/-- Characterization of `IsClassResolving` via `relIndex` for any partition `R` of `X × X`. -/
theorem isClassResolving_iff_relIndex {R : I → Set (X × X)}
    (hpart : ∀ x y : X, ∃! i : I, (x, y) ∈ R i) (S : Set X) :
    IsClassResolving R S ↔
      ∀ ⦃x y : X⦄, x ≠ y → ∃ s ∈ S, relIndex R hpart s x ≠ relIndex R hpart s y := by
  rw [isClassResolving_def]
  refine forall₃_congr fun x y _ ↦ exists_congr fun s ↦ and_congr_right fun _ ↦ ?_
  rw [not_iff_not]
  refine ⟨fun h ↦ ?_, fun h i ↦ by rw [← relIndex_eq_iff (hpart := hpart),
    ← relIndex_eq_iff (hpart := hpart), h]⟩
  have hx : (s, x) ∈ R (relIndex R hpart s x) := mem_relIndex R hpart s x
  have hy : (s, y) ∈ R (relIndex R hpart s x) := (h (relIndex R hpart s x)).mp hx
  exact (relIndex_unique hpart hy).symm

/-- The *class dimension* `classDim R` of a relation family `R : I → Set (X × X)`, defined as the
minimum cardinality of a finite class-resolving set for `R` (taking `0` when none exists). -/
noncomputable def classDim (R : I → Set (X × X)) : ℕ :=
  sInf {k : ℕ | ∃ S : Finset X, S.card = k ∧ IsClassResolving R (S : Set X)}

/-- Definitional unfolding of `AssociationScheme.classDim`. -/
theorem classDim_def (R : I → Set (X × X)) :
    classDim R =
      sInf {k : ℕ | ∃ S : Finset X, S.card = k ∧ IsClassResolving R (S : Set X)} := by rfl

/-- Upward monotonicity of `AssociationScheme.IsClassResolving` under subset inclusion. -/
theorem IsClassResolving.mono {R : I → Set (X × X)} {S T : Set X} (hST : S ⊆ T)
    (hS : IsClassResolving R S) : IsClassResolving R T := fun _ _ hxy ↦
  let ⟨s, hs, hd⟩ := hS hxy; ⟨s, hST hs, hd⟩

/-- If some relation `R i₀` equals the diagonal `{p : X × X | p.1 = p.2}`, then `Set.univ` is
class-resolving for `R`. -/
theorem isClassResolving_univ {R : I → Set (X × X)} {i₀ : I}
    (hi₀ : R i₀ = {p : X × X | p.1 = p.2}) : IsClassResolving R (Set.univ : Set X) := by
  intro x y hxy
  refine ⟨x, Set.mem_univ x, fun h ↦ hxy ?_⟩
  have hxy' : (x, y) ∈ R i₀ := (h i₀).mp (by rw [hi₀]; rfl)
  rwa [hi₀] at hxy'

/-- Every relational association scheme has `Set.univ` as a class-resolving set. -/
theorem isRelAssociationScheme_isClassResolving_univ [Finite X] {i₀ : I}
    {R : I → Set (X × X)} (hR : IsRelAssociationScheme i₀ R) :
    IsClassResolving R (Set.univ : Set X) :=
  AssociationScheme.isClassResolving_univ hR.2.2.1

/-- On a finite vertex type, if `Set.univ` is class-resolving for `R`, then some finite subset
attains `classDim R`. -/
theorem exists_finset_card_eq_classDim_of_univ [Finite X] {R : I → Set (X × X)}
    (huniv : IsClassResolving R (Set.univ : Set X)) :
    ∃ S : Finset X, S.card = classDim R ∧ IsClassResolving R (S : Set X) := by
  classical
  have : Fintype X := Fintype.ofFinite X
  exact Nat.sInf_mem (s := {k : ℕ | ∃ S : Finset X, S.card = k ∧ IsClassResolving R (S : Set X)})
    ⟨Fintype.card X, Finset.univ, Finset.card_univ, by simpa using huniv⟩

/-- On a finite vertex type, any relation family whose `i₀`-th relation is the diagonal admits a
finite class-resolving set of cardinality `classDim R`. -/
theorem exists_finset_card_eq_classDim [Finite X] {R : I → Set (X × X)} {i₀ : I}
    (hi₀ : R i₀ = {p : X × X | p.1 = p.2}) :
    ∃ S : Finset X, S.card = classDim R ∧ IsClassResolving R (S : Set X) :=
  exists_finset_card_eq_classDim_of_univ (isClassResolving_univ hi₀)

/-- Every relational association scheme admits a finite class-resolving set of cardinality
`classDim R`. -/
theorem isRelAssociationScheme_exists_finset_card_eq_classDim [Finite X] {i₀ : I}
    {R : I → Set (X × X)} (hR : IsRelAssociationScheme i₀ R) :
    ∃ S : Finset X, S.card = classDim R ∧ IsClassResolving R (S : Set X) :=
  exists_finset_card_eq_classDim_of_univ (isRelAssociationScheme_isClassResolving_univ hR)

/-- Any finite class-resolving set `S` satisfies `classDim R ≤ S.card`. -/
theorem classDim_le_of_isClassResolving {R : I → Set (X × X)} {S : Finset X}
    (hS : IsClassResolving R (S : Set X)) : classDim R ≤ S.card :=
  Nat.sInf_le ⟨S, rfl, hS⟩

/-- On any finite type `X`, `classDim R ≤ Fintype.card X` unconditionally. -/
theorem classDim_le_card [Fintype X] (R : I → Set (X × X)) : classDim R ≤ Fintype.card X := by
  by_cases huniv : IsClassResolving R (Set.univ : Set X)
  · exact (classDim_le_of_isClassResolving (S := Finset.univ) (by simpa using huniv)).trans_eq
      Finset.card_univ
  · have hemp : {k : ℕ | ∃ S : Finset X, S.card = k ∧ IsClassResolving R (S : Set X)} = ∅ := by
      ext k; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
      rintro ⟨S, _, hS⟩; exact huniv (hS.mono (Set.subset_univ _))
    rw [classDim_def, hemp, Nat.sInf_empty]; exact Nat.zero_le _

/-- If `X` is finite and nontrivial and `Set.univ` is class-resolving, then `1 ≤ classDim R`. -/
theorem one_le_classDim_of_nontrivial [Finite X] [Nontrivial X] {R : I → Set (X × X)}
    (huniv : IsClassResolving R (Set.univ : Set X)) : 1 ≤ classDim R := by
  obtain ⟨S, hcard, hS⟩ := exists_finset_card_eq_classDim_of_univ huniv
  obtain ⟨x, y, hxy⟩ := exists_pair_ne X
  obtain ⟨s, hs, -⟩ := hS hxy
  exact hcard ▸ Finset.card_pos.mpr ⟨s, hs⟩

/-- Invariance of `IsClassResolving` under surjective index reindexing `f : J → I`. -/
theorem isClassResolving_comp_iff {R : I → Set (X × X)} {f : J → I}
    (hf : Function.Surjective f) (S : Set X) :
    IsClassResolving (R ∘ f) S ↔ IsClassResolving R S := by
  simp only [isClassResolving_def, Function.comp_apply]
  refine forall₃_congr fun x y _ ↦ exists_congr fun s ↦ and_congr_right fun _ ↦ ?_
  rw [not_iff_not]
  exact ⟨fun h i ↦ let ⟨j, hj⟩ := hf i; hj ▸ h j, fun h j ↦ h (f j)⟩

/-- Invariance of `IsClassResolving` under index bijections `e : J ≃ I`. -/
theorem isClassResolving_reindex_iff (R : I → Set (X × X)) (e : J ≃ I) (S : Set X) :
    IsClassResolving (R ∘ e) S ↔ IsClassResolving R S :=
  isClassResolving_comp_iff e.surjective S

/-- Invariance of `classDim` under index bijections `e : J ≃ I`. -/
theorem classDim_reindex (R : I → Set (X × X)) (e : J ≃ I) :
    classDim (R ∘ e) = classDim R := by
  simp only [classDim_def, isClassResolving_reindex_iff]

/-- Invariance of `IsClassResolving` under a vertex bijection `e : X ≃ Y` intertwining
`R` and `R'`. -/
theorem isClassResolving_image_iff {R : I → Set (X × X)} {R' : I → Set (Y × Y)}
    (e : X ≃ Y) (he : ∀ i x y, (e x, e y) ∈ R' i ↔ (x, y) ∈ R i) (S : Set X) :
    IsClassResolving R' (e '' S) ↔ IsClassResolving R S := by
  simp only [isClassResolving_def]
  refine ⟨fun h x y hxy ↦ ?_, fun h x y hxy ↦ ?_⟩
  · obtain ⟨_, ⟨s, hs, rfl⟩, hdiff⟩ := h (e.injective.ne hxy)
    exact ⟨s, hs, fun h' ↦ hdiff fun i ↦ by simpa only [he] using h' i⟩
  · obtain ⟨s, hs, hdiff⟩ := h (e.symm.injective.ne hxy)
    refine ⟨e s, Set.mem_image_of_mem e hs, fun h' ↦ hdiff fun i ↦ ?_⟩
    simpa only [← he i s (e.symm x), ← he i s (e.symm y), Equiv.apply_symm_apply] using h' i

/-- Invariance of `classDim` under a vertex bijection `e : X ≃ Y` intertwining `R` and `R'`. -/
theorem classDim_eq_of_equiv {R : I → Set (X × X)} {R' : I → Set (Y × Y)}
    (e : X ≃ Y) (he : ∀ i x y, (e x, e y) ∈ R' i ↔ (x, y) ∈ R i) :
    classDim R = classDim R' := by
  classical
  simp only [classDim_def]
  refine congrArg sInf (Set.ext fun k ↦ ⟨?_, ?_⟩)
  · rintro ⟨S, rfl, hS⟩
    exact ⟨S.image e, Finset.card_image_of_injective S e.injective,
      by rw [Finset.coe_image]; exact (isClassResolving_image_iff e he S).mpr hS⟩
  · rintro ⟨T, rfl, hT⟩
    refine ⟨T.image e.symm, Finset.card_image_of_injective T e.symm.injective, ?_⟩
    rw [Finset.coe_image, ← isClassResolving_image_iff e he]
    simpa [Set.image_image] using hT

end ClassResolving

section MatrixClassResolving

variable {X I J R : Type*}

/-- A vertex subset `S : Set X` is *matrix class-resolving* for a matrix family
`A : I → Matrix X X R` if it is class-resolving for the family of `1`-entry relations
`fun i ↦ matrixRel (A i)`. -/
def IsMatrixClassResolving [One R] (A : I → Matrix X X R) (S : Set X) : Prop :=
  IsClassResolving (fun i ↦ matrixRel (A i)) S

/-- Definitional unfolding of `AssociationScheme.IsMatrixClassResolving`. -/
theorem isMatrixClassResolving_def [One R] (A : I → Matrix X X R) (S : Set X) :
    IsMatrixClassResolving A S = IsClassResolving (fun i ↦ matrixRel (A i)) S := by rfl

/-- Reduction of `AssociationScheme.IsMatrixClassResolving` to `IsClassResolving` via
`matrixRel`. -/
@[simp, grind =] theorem isMatrixClassResolving_iff [One R] (A : I → Matrix X X R) (S : Set X) :
    IsMatrixClassResolving A S ↔ IsClassResolving (fun i ↦ matrixRel (A i)) S := by rfl

/-- For a family of $\{0, 1\}$-matrices over `R` (`1 ≠ 0`), `S` is matrix class-resolving if and
only if every pair `x ≠ y` satisfies `A i s x ≠ A i s y` for some `s ∈ S` and `i : I`. -/
theorem isMatrixClassResolving_iff_apply_ne [Zero R] [One R] [NeZero (1 : R)]
    {A : I → Matrix X X R} (hzo : ∀ i, IsZeroOneMatrix (A i)) (S : Set X) :
    IsMatrixClassResolving A S ↔
      ∀ ⦃x y : X⦄, x ≠ y → ∃ s ∈ S, ∃ i : I, A i s x ≠ A i s y := by
  rw [isMatrixClassResolving_iff, isClassResolving_def]
  refine forall₃_congr fun x y _ ↦ exists_congr fun s ↦ and_congr_right fun _ ↦ ?_
  simp only [mem_matrixRel_iff, not_forall]
  refine exists_congr fun i ↦ ⟨fun h heq ↦ h (by rw [heq]), fun h heq ↦ h ?_⟩
  rcases hzo i s x with hx0 | hx1 <;> rcases hzo i s y with hy0 | hy1
  · exact hx0.trans hy0.symm
  · exact False.elim ((NeZero.ne (1 : R)).symm (hx0.symm.trans (heq.mpr hy1)))
  · exact False.elim ((NeZero.ne (1 : R)).symm (hy0.symm.trans (heq.mp hx1)))
  · exact hx1.trans hy1.symm

/-- `IsMatrixClassResolving` on relation adjacency matrices `relAdjMatrix R ∘ Rel` reduces
directly to `IsClassResolving Rel`. -/
theorem isMatrixClassResolving_relAdjMatrix_iff [Zero R] [One R] [NeZero (1 : R)]
    (Rel : I → Set (X × X)) (S : Set X) :
    IsMatrixClassResolving (fun i ↦ relAdjMatrix R (Rel i)) S ↔ IsClassResolving Rel S := by
  simp only [isMatrixClassResolving_iff, matrixRel_relAdjMatrix]

/-- The *matrix class dimension* `matrixClassDim A` of a matrix family `A : I → Matrix X X R`. -/
noncomputable def matrixClassDim [One R] (A : I → Matrix X X R) : ℕ :=
  sInf {k : ℕ | ∃ S : Finset X, S.card = k ∧ IsMatrixClassResolving A (S : Set X)}

/-- Definitional unfolding of `AssociationScheme.matrixClassDim`. -/
theorem matrixClassDim_def [One R] (A : I → Matrix X X R) :
    matrixClassDim A =
      sInf {k : ℕ | ∃ S : Finset X, S.card = k ∧ IsMatrixClassResolving A (S : Set X)} := by rfl

/-- Equality of `matrixClassDim A` and `classDim (fun i ↦ matrixRel (A i))`. -/
@[simp, grind =] theorem matrixClassDim_eq_classDim [One R] (A : I → Matrix X X R) :
    matrixClassDim A = classDim (fun i ↦ matrixRel (A i)) := by
  rw [matrixClassDim_def, classDim_def]; simp only [isMatrixClassResolving_iff]

/-- `matrixClassDim` of relation adjacency matrices equals `classDim`. -/
theorem matrixClassDim_relAdjMatrix [Zero R] [One R] [NeZero (1 : R)]
    (Rel : I → Set (X × X)) :
    matrixClassDim (fun i ↦ relAdjMatrix R (Rel i)) = classDim Rel := by
  simp only [matrixClassDim_def, isMatrixClassResolving_relAdjMatrix_iff, classDim_def]

/-- Invariance of `matrixClassDim` under index bijections `e : J ≃ I`. -/
theorem matrixClassDim_reindex [One R] (A : I → Matrix X X R) (e : J ≃ I) :
    matrixClassDim (A ∘ e) = matrixClassDim A := by
  simp only [matrixClassDim_eq_classDim]; exact classDim_reindex (fun i ↦ matrixRel (A i)) e

/-- Upper bound `matrixClassDim A ≤ Fintype.card X` for any matrix family. -/
theorem matrixClassDim_le_card [Fintype X] (A : I → Matrix X X R) [One R] :
    matrixClassDim A ≤ Fintype.card X := by
  rw [matrixClassDim_eq_classDim]; exact classDim_le_card (fun i ↦ matrixRel (A i))

section AssocScheme

variable [Fintype X] [DecidableEq X] [Fintype I] {i₀ : I} {A : I → Matrix X X ℂ}

/-- Characterization of `IsMatrixClassResolving` for a matrix association scheme by entry
distinguishability `A i s x ≠ A i s y`. -/
theorem isAssociationScheme_isMatrixClassResolving_iff_exists_ne
    (hA : IsAssociationScheme i₀ A) (S : Set X) :
    IsMatrixClassResolving A S ↔
      ∀ ⦃x y : X⦄, x ≠ y → ∃ s ∈ S, ∃ i : I, A i s x ≠ A i s y :=
  isMatrixClassResolving_iff_apply_ne hA.isZeroOneMatrix S

/-- In any matrix association scheme, `Set.univ` is matrix class-resolving. -/
theorem isAssociationScheme_isMatrixClassResolving_univ
    (hA : IsAssociationScheme i₀ A) : IsMatrixClassResolving A (Set.univ : Set X) :=
  isRelAssociationScheme_isClassResolving_univ hA.isRelAssociationScheme_matrixRel

/-- Every matrix association scheme admits a finite resolving set attaining `matrixClassDim A`. -/
theorem isAssociationScheme_exists_finset_card_eq_matrixClassDim
    (hA : IsAssociationScheme i₀ A) :
    ∃ S : Finset X, S.card = matrixClassDim A ∧ IsMatrixClassResolving A (S : Set X) :=
  isRelAssociationScheme_exists_finset_card_eq_classDim hA.isRelAssociationScheme_matrixRel

/-- On a nontrivial vertex set, every matrix association scheme has `1 ≤ matrixClassDim A`. -/
theorem isAssociationScheme_one_le_matrixClassDim_of_nontrivial [Nontrivial X]
    (hA : IsAssociationScheme i₀ A) : 1 ≤ matrixClassDim A :=
  one_le_classDim_of_nontrivial (isAssociationScheme_isMatrixClassResolving_univ hA)

end AssocScheme

end MatrixClassResolving

end AssociationScheme

/-! ### Distance-scheme correspondence and complete multipartite graphs -/

namespace SimpleGraph

section DistanceSchemes

variable {V : Type*} (G : SimpleGraph V)

/-- The `i`-th extended distance relation `{(x, y) | G.edist x y = i}` on `ℕ∞`. -/
def edistClassRel (i : ℕ∞) : Set (V × V) := {p : V × V | G.edist p.1 p.2 = i}

/-- Definitional unfolding of `SimpleGraph.edistClassRel`. -/
theorem edistClassRel_def (i : ℕ∞) :
    G.edistClassRel i = {p : V × V | G.edist p.1 p.2 = i} := by rfl

/-- Membership characterization of `SimpleGraph.edistClassRel`. -/
@[simp, grind =] theorem mem_edistClassRel {G : SimpleGraph V} {i : ℕ∞} {p : V × V} :
    p ∈ G.edistClassRel i ↔ G.edist p.1 p.2 = i := by rw [edistClassRel_def]; rfl

/-- The `0`-th extended distance relation is the diagonal `{p : V × V | p.1 = p.2}`. -/
theorem edistClassRel_zero : G.edistClassRel 0 = {p : V × V | p.1 = p.2} := by
  ext ⟨x, y⟩; simp

/-- Every vertex pair belongs to a unique `edistClassRel` class. -/
theorem existsUnique_mem_edistClassRel (x y : V) : ∃! i : ℕ∞, (x, y) ∈ G.edistClassRel i :=
  ⟨G.edist x y, mem_edistClassRel.mpr rfl, fun _ h ↦ (mem_edistClassRel.mp h).symm⟩

/-- The relation index of `(x, y)` in `G.edistClassRel` equals `G.edist x y`. -/
@[simp, grind =] theorem relIndex_edistClassRel (x y : V) :
    AssociationScheme.relIndex G.edistClassRel G.existsUnique_mem_edistClassRel x y =
      G.edist x y :=
  AssociationScheme.relIndex_unique G.existsUnique_mem_edistClassRel (mem_edistClassRel.mpr rfl)

/-- Unconditional equivalence between class-resolving sets of `G.edistClassRel` and metric
generators of `G`. -/
theorem isClassResolving_edistClassRel_iff_isMetricGenerator (S : Set V) :
    AssociationScheme.IsClassResolving G.edistClassRel S ↔ G.IsMetricGenerator S := by
  rw [AssociationScheme.isClassResolving_iff_relIndex G.existsUnique_mem_edistClassRel,
    isMetricGenerator_def]
  simp only [relIndex_edistClassRel]

/-- Unconditional equality between the class dimension of `G.edistClassRel` and `G.metricDim`. -/
theorem classDim_edistClassRel_eq_metricDim :
    AssociationScheme.classDim G.edistClassRel = G.metricDim := by
  simp only [AssociationScheme.classDim_def, metricDim_def,
    isClassResolving_edistClassRel_iff_isMetricGenerator]

/-- The `i`-th natural-number distance relation `{(x, y) | G.dist x y = i}` on `ℕ`. -/
def distClassRel (i : ℕ) : Set (V × V) := {p : V × V | G.dist p.1 p.2 = i}

/-- Definitional unfolding of `SimpleGraph.distClassRel`. -/
theorem distClassRel_def (i : ℕ) :
    G.distClassRel i = {p : V × V | G.dist p.1 p.2 = i} := by rfl

/-- Membership characterization of `SimpleGraph.distClassRel`. -/
@[simp, grind =] theorem mem_distClassRel {G : SimpleGraph V} {i : ℕ} {p : V × V} :
    p ∈ G.distClassRel i ↔ G.dist p.1 p.2 = i := by rw [distClassRel_def]; rfl

/-- Every vertex pair belongs to a unique `distClassRel` class. -/
theorem existsUnique_mem_distClassRel (x y : V) : ∃! i : ℕ, (x, y) ∈ G.distClassRel i :=
  ⟨G.dist x y, mem_distClassRel.mpr rfl, fun _ h ↦ (mem_distClassRel.mp h).symm⟩

/-- The relation index of `(x, y)` in `G.distClassRel` equals `G.dist x y`. -/
@[simp, grind =] theorem relIndex_distClassRel (x y : V) :
    AssociationScheme.relIndex G.distClassRel G.existsUnique_mem_distClassRel x y = G.dist x y :=
  AssociationScheme.relIndex_unique G.existsUnique_mem_distClassRel (mem_distClassRel.mpr rfl)

/-- On a connected graph, `G.distClassRel 0` equals the diagonal `{p : V × V | p.1 = p.2}`. -/
theorem distClassRel_zero_of_connected {G : SimpleGraph V} (hconn : G.Connected) :
    G.distClassRel 0 = {p : V × V | p.1 = p.2} := by
  ext ⟨x, y⟩; simp [hconn.dist_eq_zero_iff]

/-- On any connected graph, class-resolving sets of `G.distClassRel` coincide with metric
generators of `G`. -/
theorem isClassResolving_distClassRel_iff_isMetricGenerator {G : SimpleGraph V}
    (hconn : G.Connected) (S : Set V) :
    AssociationScheme.IsClassResolving G.distClassRel S ↔ G.IsMetricGenerator S := by
  rw [AssociationScheme.isClassResolving_iff_relIndex G.existsUnique_mem_distClassRel,
    hconn.isMetricGenerator_iff_dist]
  simp only [relIndex_distClassRel]

/-- On any connected graph, `classDim G.distClassRel = G.metricDim`. -/
theorem classDim_distClassRel_eq_metricDim {G : SimpleGraph V} (hconn : G.Connected) :
    AssociationScheme.classDim G.distClassRel = G.metricDim := by
  simp only [AssociationScheme.classDim_def, metricDim_def,
    isClassResolving_distClassRel_iff_isMetricGenerator hconn]

end DistanceSchemes

section CompleteMultipartite

/-- Adjacency characterization of `completeMultipartiteGraph V`. -/
@[grind =] theorem completeMultipartiteGraph_adj {ι : Type*} (V : ι → Type*)
    (u v : Σ i, V i) : (completeMultipartiteGraph V).Adj u v ↔ u.1 ≠ v.1 := Iff.rfl

/-- A complete multipartite graph with at least two nonempty parts is connected. -/
theorem connected_completeMultipartiteGraph {ι : Type*} [Nontrivial ι] (V : ι → Type*)
    (hne : ∀ i, Nonempty (V i)) : (completeMultipartiteGraph V).Connected := by
  obtain ⟨i₀⟩ := (inferInstance : Nonempty ι)
  obtain ⟨v₀⟩ := hne i₀
  have : Nonempty (Σ i, V i) := ⟨⟨i₀, v₀⟩⟩
  refine ⟨fun u v ↦ ?_⟩
  by_cases huv : u.1 = v.1
  · obtain ⟨k, hku⟩ := exists_ne u.1
    obtain ⟨w⟩ := hne k
    have h1 : (completeMultipartiteGraph V).Adj u ⟨k, w⟩ := hku.symm
    have h2 : (completeMultipartiteGraph V).Adj ⟨k, w⟩ v := fun h ↦ hku (huv.trans h.symm).symm
    exact Walk.reachable (Walk.cons h1 (Walk.cons h2 .nil))
  · exact Walk.reachable (Walk.cons huv .nil)

private def swapInPartFun {ι : Type*} [DecidableEq ι] (V : ι → Type*) (i : ι)
    [DecidableEq (V i)] (a b : V i) : (Σ k, V k) → Σ k, V k
  | ⟨k, v⟩ => if h : k = i then ⟨i, Equiv.swap a b (h ▸ v)⟩ else ⟨k, v⟩

private lemma swapInPartFun_same {ι : Type*} [DecidableEq ι] (V : ι → Type*) (i : ι)
    [DecidableEq (V i)] (a b v : V i) :
    swapInPartFun V i a b ⟨i, v⟩ = ⟨i, Equiv.swap a b v⟩ := by simp [swapInPartFun]

private lemma swapInPartFun_ne {ι : Type*} [DecidableEq ι] (V : ι → Type*) {i k : ι}
    [DecidableEq (V i)] (a b : V i) (v : V k) (h : k ≠ i) :
    swapInPartFun V i a b ⟨k, v⟩ = ⟨k, v⟩ := by simp [swapInPartFun, h]

private lemma swapInPartFun_fst {ι : Type*} [DecidableEq ι] (V : ι → Type*) (i : ι)
    [DecidableEq (V i)] (a b : V i) (x : Σ k, V k) : (swapInPartFun V i a b x).1 = x.1 := by
  rcases x with ⟨k, v⟩
  by_cases h : k = i
  · subst h; rw [swapInPartFun_same]
  · rw [swapInPartFun_ne V a b v h]

private def swapInPart {ι : Type*} [DecidableEq ι] (V : ι → Type*) (i : ι)
    [DecidableEq (V i)] (a b : V i) :
    completeMultipartiteGraph V ≃g completeMultipartiteGraph V where
  toFun := swapInPartFun V i a b
  invFun := swapInPartFun V i a b
  left_inv x := by
    rcases x with ⟨k, v⟩
    by_cases h : k = i
    · subst h; simp [swapInPartFun_same]
    · simp [swapInPartFun_ne V a b v h]
  right_inv x := by
    rcases x with ⟨k, v⟩
    by_cases h : k = i
    · subst h; simp [swapInPartFun_same]
    · simp [swapInPartFun_ne V a b v h]
  map_rel_iff' := by
    simp only [Equiv.coe_fn_mk, completeMultipartiteGraph_adj, swapInPartFun_fst, implies_true]

private lemma edist_completeMultipartiteGraph_same_part_eq {ι : Type*} (V : ι → Type*)
    {i : ι} {a b c : V i} (hca : c ≠ a) (hcb : c ≠ b) :
    (completeMultipartiteGraph V).edist ⟨i, c⟩ ⟨i, a⟩ =
      (completeMultipartiteGraph V).edist ⟨i, c⟩ ⟨i, b⟩ := by
  classical
  let σ := swapInPart V i a b
  have h1 : σ ⟨i, c⟩ = ⟨i, c⟩ := by
    change swapInPartFun V i a b ⟨i, c⟩ = ⟨i, c⟩
    rw [swapInPartFun_same, Equiv.swap_apply_of_ne_of_ne hca hcb]
  have h2 : σ ⟨i, a⟩ = ⟨i, b⟩ := by
    change swapInPartFun V i a b ⟨i, a⟩ = ⟨i, b⟩
    rw [swapInPartFun_same, Equiv.swap_apply_left]
  simpa only [h1, h2] using (σ.edist_eq ⟨i, c⟩ ⟨i, a⟩).symm

/-- Universal characterization of metric generators of `completeMultipartiteGraph V` (for
arbitrary index and part types): `S` is a metric generator if and only if each part `V i` omits
at most one vertex from `S` AND at most one nonempty part is disjoint from `S`. -/
theorem isMetricGenerator_completeMultipartiteGraph_iff {ι : Type*} (V : ι → Type*)
    (S : Set (Σ i, V i)) :
    (completeMultipartiteGraph V).IsMetricGenerator S ↔
      (∀ i : ι, {v : V i | (⟨i, v⟩ : Σ k, V k) ∉ S}.Subsingleton) ∧
        {i : ι | Nonempty (V i) ∧ ∀ v : V i, (⟨i, v⟩ : Σ k, V k) ∉ S}.Subsingleton := by
  rw [isMetricGenerator_def]
  refine ⟨fun hS ↦ ⟨fun i a ha b hb ↦ ?_, fun i hi j hj ↦ ?_⟩, fun ⟨hpart, hdisj⟩ x y hxy ↦ ?_⟩
  · by_contra hab
    obtain ⟨z, hz, hdiff⟩ := @hS ⟨i, a⟩ ⟨i, b⟩ fun h ↦
      hab (eq_of_heq (Sigma.ext_iff.mp h).2)
    rcases z with ⟨k, c⟩
    by_cases hki : k = i
    · subst hki
      have hca : c ≠ a := fun h ↦ ha (h ▸ hz)
      have hcb : c ≠ b := fun h ↦ hb (h ▸ hz)
      exact hdiff (edist_completeMultipartiteGraph_same_part_eq V hca hcb)
    · have h1 : (completeMultipartiteGraph V).edist ⟨k, c⟩ ⟨i, a⟩ = 1 :=
        edist_eq_one_iff_adj.mpr hki
      have h2 : (completeMultipartiteGraph V).edist ⟨k, c⟩ ⟨i, b⟩ = 1 :=
        edist_eq_one_iff_adj.mpr hki
      exact hdiff (h1.trans h2.symm)
  · by_contra hij
    obtain ⟨a⟩ := hi.1
    obtain ⟨b⟩ := hj.1
    obtain ⟨z, hz, hdiff⟩ := @hS ⟨i, a⟩ ⟨j, b⟩ fun h ↦ hij (Sigma.ext_iff.mp h).1
    rcases z with ⟨k, c⟩
    have hki : k ≠ i := fun h ↦ by subst h; exact hi.2 c hz
    have hkj : k ≠ j := fun h ↦ by subst h; exact hj.2 c hz
    have h1 : (completeMultipartiteGraph V).edist ⟨k, c⟩ ⟨i, a⟩ = 1 :=
      edist_eq_one_iff_adj.mpr hki
    have h2 : (completeMultipartiteGraph V).edist ⟨k, c⟩ ⟨j, b⟩ = 1 :=
      edist_eq_one_iff_adj.mpr hkj
    exact hdiff (h1.trans h2.symm)
  · rcases x with ⟨i, a⟩
    rcases y with ⟨j, b⟩
    by_cases hij : i = j
    · subst hij
      have hab : a ≠ b := fun h ↦ hxy (congrArg (Sigma.mk i) h)
      by_cases ha : (⟨i, a⟩ : Σ k, V k) ∈ S
      · refine ⟨⟨i, a⟩, ha, ?_⟩
        rw [edist_self]
        exact (edist_pos_of_ne hxy).ne
      · have hb : (⟨i, b⟩ : Σ k, V k) ∈ S := by
          by_contra hb
          exact hab (hpart i ha hb)
        refine ⟨⟨i, b⟩, hb, ?_⟩
        rw [edist_self]
        exact (edist_pos_of_ne hxy.symm).ne'
    · by_cases hi : ∃ c : V i, (⟨i, c⟩ : Σ k, V k) ∈ S
      · obtain ⟨c, hc⟩ := hi
        refine ⟨⟨i, c⟩, hc, ?_⟩
        have h1 : (completeMultipartiteGraph V).edist ⟨i, c⟩ ⟨i, a⟩ ≠ 1 := by
          rw [ne_eq, edist_eq_one_iff_adj, completeMultipartiteGraph_adj]
          exact fun h ↦ h rfl
        have h2 : (completeMultipartiteGraph V).edist ⟨i, c⟩ ⟨j, b⟩ = 1 :=
          edist_eq_one_iff_adj.mpr hij
        exact h2 ▸ h1
      · push Not at hi
        have hj : ∃ d : V j, (⟨j, d⟩ : Σ k, V k) ∈ S := by
          by_contra hnot
          push Not at hnot
          exact hij (hdisj ⟨⟨a⟩, hi⟩ ⟨⟨b⟩, hnot⟩)
        obtain ⟨d, hd⟩ := hj
        refine ⟨⟨j, d⟩, hd, ?_⟩
        have h1 : (completeMultipartiteGraph V).edist ⟨j, d⟩ ⟨i, a⟩ = 1 :=
          edist_eq_one_iff_adj.mpr (Ne.symm hij)
        have h2 : (completeMultipartiteGraph V).edist ⟨j, d⟩ ⟨j, b⟩ ≠ 1 := by
          rw [ne_eq, edist_eq_one_iff_adj, completeMultipartiteGraph_adj]
          exact fun h ↦ h rfl
        exact fun heq ↦ h2 (heq.symm.trans h1)

/-- When at most one part of `completeMultipartiteGraph V` has size `1`, `S` is a metric
generator if and only if each part omits at most one vertex from `S`. -/
theorem isMetricGenerator_completeMultipartiteGraph_iff_of_card_singleton_le_one
    {ι : Type*} [Fintype ι] (V : ι → Type*) [∀ i, Fintype (V i)]
    (hsing : (Finset.univ.filter fun i : ι ↦ Fintype.card (V i) = 1).card ≤ 1)
    (S : Set (Σ i, V i)) :
    (completeMultipartiteGraph V).IsMetricGenerator S ↔
      ∀ i : ι, {v : V i | (⟨i, v⟩ : Σ k, V k) ∉ S}.Subsingleton := by
  classical
  rw [isMetricGenerator_completeMultipartiteGraph_iff]
  refine ⟨fun h ↦ h.1, fun hpart ↦ ⟨hpart, fun i hi j hj ↦ ?_⟩⟩
  have hcard_i : Fintype.card (V i) = 1 := by
    obtain ⟨v₀⟩ := hi.1
    rw [Fintype.card_eq_one_iff]
    exact ⟨v₀, fun w ↦ hpart i (hi.2 w) (hi.2 v₀)⟩
  have hcard_j : Fintype.card (V j) = 1 := by
    obtain ⟨w₀⟩ := hj.1
    rw [Fintype.card_eq_one_iff]
    exact ⟨w₀, fun w ↦ hpart j (hj.2 w) (hj.2 w₀)⟩
  exact Finset.card_le_one.mp hsing i (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hcard_i⟩)
    j (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hcard_j⟩)

/-- When every part has cardinality at least `2`, `S` is a metric generator of
`completeMultipartiteGraph V` if and only if each part omits at most one vertex from `S`. -/
theorem isMetricGenerator_completeMultipartiteGraph_iff_of_two_le {ι : Type*} (V : ι → Type*)
    [∀ i, Fintype (V i)] (hge : ∀ i : ι, 2 ≤ Fintype.card (V i)) (S : Set (Σ i, V i)) :
    (completeMultipartiteGraph V).IsMetricGenerator S ↔
      ∀ i : ι, {v : V i | (⟨i, v⟩ : Σ k, V k) ∉ S}.Subsingleton := by
  rw [isMetricGenerator_completeMultipartiteGraph_iff]
  refine ⟨fun h ↦ h.1, fun hpart ↦ ⟨hpart, fun i hi ↦ ?_⟩⟩
  exfalso
  have hle : Fintype.card (V i) ≤ 1 := by
    obtain ⟨v₀⟩ := hi.1
    exact Fintype.card_le_one_iff_subsingleton.mpr ⟨fun a b ↦ hpart i (hi.2 a) (hi.2 b)⟩
  have := hge i
  omega

/-- Exact metric dimension formula for every finite complete multipartite graph:
`∑ i, (card (V i) - 1) + (#{i | card (V i) = 1} - 1)`. -/
theorem metricDim_completeMultipartiteGraph {ι : Type*} [Fintype ι] (V : ι → Type*)
    [∀ i, Fintype (V i)] :
    (completeMultipartiteGraph V).metricDim =
      (∑ i : ι, (Fintype.card (V i) - 1)) +
        ((Finset.univ.filter fun i : ι ↦ Fintype.card (V i) = 1).card - 1) := by
  classical
  let P₁ : Finset ι := Finset.univ.filter fun i : ι ↦ Fintype.card (V i) = 1
  refine le_antisymm ?_ ?_
  · let T : ∀ i : ι, Finset (V i) := fun i ↦
      if h2 : 2 ≤ Fintype.card (V i) then
        Finset.univ.erase (Classical.choice (Fintype.card_pos_iff.mp (by omega)))
      else if i ∈ P₁ then
        if hne : P₁.Nonempty then if i = hne.choose then ∅ else Finset.univ else ∅
      else ∅
    have hT_ge2 : ∀ (i : ι) (h2 : 2 ≤ Fintype.card (V i)),
        T i = Finset.univ.erase (Classical.choice (Fintype.card_pos_iff.mp (by omega))) := by
      intro i h2; dsimp only [T]; split_ifs; rfl
    have hT_P1 : ∀ (i : ι), i ∈ P₁ → ∀ (hne : P₁.Nonempty),
        T i = if i = hne.choose then ∅ else Finset.univ := by
      intro i hi hne
      have h2 : ¬ 2 ≤ Fintype.card (V i) := by have := (Finset.mem_filter.mp hi).2; omega
      dsimp only [T]
      split_ifs <;> simp_all
    have hT_zero : ∀ i : ι, Fintype.card (V i) = 0 → T i = ∅ := by
      intro i h0
      have h2 : ¬ 2 ≤ Fintype.card (V i) := by omega
      have h1 : i ∉ P₁ := by simp [P₁, h0]
      dsimp only [T]
      split_ifs; rfl
    let S : Finset (Σ i, V i) := Finset.univ.sigma T
    have hmem_S : ∀ {i : ι} {v : V i}, (⟨i, v⟩ : Σ k, V k) ∈ S ↔ v ∈ T i :=
      fun {i v} ↦ by simp [S]
    have hS_gen : (completeMultipartiteGraph V).IsMetricGenerator (S : Set (Σ i, V i)) := by
      rw [isMetricGenerator_completeMultipartiteGraph_iff]
      refine ⟨fun i a ha b hb ↦ ?_, fun i hi j hj ↦ ?_⟩
      · change (⟨i, a⟩ : Σ k, V k) ∉ (S : Set _) at ha
        change (⟨i, b⟩ : Σ k, V k) ∉ (S : Set _) at hb
        rw [Finset.mem_coe, hmem_S] at ha hb
        by_cases h2 : 2 ≤ Fintype.card (V i)
        · rw [hT_ge2 i h2] at ha hb
          simp only [Finset.mem_erase, Finset.mem_univ, and_true, not_not] at ha hb
          exact ha.trans hb.symm
        · exact (Fintype.card_le_one_iff_subsingleton.mp (by omega)).elim a b
      · have hmem_P1 : ∀ k : ι, Nonempty (V k) →
            (∀ v : V k, (⟨k, v⟩ : Σ m, V m) ∉ (S : Set _)) → k ∈ P₁ := fun k hk hmiss ↦ by
          rw [Finset.mem_filter]
          refine ⟨Finset.mem_univ k, ?_⟩
          by_contra hne1
          obtain ⟨a₀⟩ := hk
          have h2 : 2 ≤ Fintype.card (V k) := by
            have := Fintype.card_pos_iff.mpr ⟨a₀⟩; omega
          have : Nontrivial (V k) := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
          let v₀ : V k := Classical.choice (Fintype.card_pos_iff.mp (by omega))
          obtain ⟨v₁, hv₁⟩ := exists_ne v₀
          have hin : v₁ ∈ T k := by
            rw [hT_ge2 k h2]; exact Finset.mem_erase.mpr ⟨hv₁, Finset.mem_univ _⟩
          exact hmiss v₁ (hmem_S.mpr hin)
        have hi1 := hmem_P1 i hi.1 hi.2
        have hj1 := hmem_P1 j hj.1 hj.2
        have hpne : P₁.Nonempty := ⟨i, hi1⟩
        have hchoose : ∀ k : ι, k ∈ P₁ → Nonempty (V k) →
            (∀ v : V k, (⟨k, v⟩ : Σ m, V m) ∉ (S : Set _)) → k = hpne.choose :=
          fun k hk1 ⟨a₀⟩ hmiss ↦ by
            by_contra hnek
            have hin : a₀ ∈ T k := by
              rw [hT_P1 k hk1 hpne, ite_eq_right_iff.mpr fun h ↦ (hnek h).elim]
              exact Finset.mem_univ a₀
            exact hmiss a₀ (hmem_S.mpr hin)
        exact (hchoose i hi1 hi.1 hi.2).trans (hchoose j hj1 hj.1 hj.2).symm
    have hsum_P1_zero :
        ∑ i ∈ Finset.univ.filter (fun i : ι ↦ i ∈ P₁), (Fintype.card (V i) - 1) = 0 :=
      Finset.sum_eq_zero fun i hi ↦ by
        have hi' : Fintype.card (V i) = 1 := by simpa [P₁] using (Finset.mem_filter.mp hi).2
        omega
    have hcard_S : S.card = (∑ i : ι, (Fintype.card (V i) - 1)) + (P₁.card - 1) := by
      have hcard_sigma : S.card = ∑ i : ι, (T i).card := by simp [S, Finset.card_sigma]
      rw [hcard_sigma, ← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i : ι ↦ i ∈ P₁)]
      have hP1 : ∑ i ∈ Finset.univ.filter (fun i : ι ↦ i ∈ P₁), (T i).card = P₁.card - 1 := by
        have hfilt : Finset.univ.filter (fun i : ι ↦ i ∈ P₁) = P₁ := by ext; simp
        rw [hfilt]
        by_cases hpne : P₁.Nonempty
        · let i₀ := hpne.choose
          have hterm : ∀ i ∈ P₁, (T i).card = if i = i₀ then 0 else 1 := fun i hi ↦ by
            have hc1 : Fintype.card (V i) = 1 := (Finset.mem_filter.mp hi).2
            rw [hT_P1 i hi hpne]; split_ifs <;> simp [hc1]
          rw [Finset.sum_congr rfl hterm, Finset.sum_ite, Finset.sum_const_zero, zero_add,
            Finset.sum_const, smul_eq_mul, mul_one]
          have hsub : Finset.filter (fun x ↦ ¬ x = i₀) P₁ = P₁.erase i₀ := by
            ext x; simp [and_comm]
          rw [hsub, Finset.card_erase_of_mem hpne.choose_spec]
        · rw [Finset.not_nonempty_iff_eq_empty.mp hpne]; simp
      have hnotP1 :
          ∑ i ∈ Finset.univ.filter (fun i : ι ↦ i ∉ P₁), (T i).card =
            ∑ i : ι, (Fintype.card (V i) - 1) := by
        have hterm : ∀ i ∈ Finset.univ.filter (fun i : ι ↦ i ∉ P₁),
            (T i).card = Fintype.card (V i) - 1 := fun i hi ↦ by
          have hne1 : Fintype.card (V i) ≠ 1 := by simpa [P₁] using (Finset.mem_filter.mp hi).2
          by_cases h2 : 2 ≤ Fintype.card (V i)
          · rw [hT_ge2 i h2, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ]
          · have hc0 : Fintype.card (V i) = 0 := by omega
            rw [hT_zero i hc0]; simp [hc0]
        rw [Finset.sum_congr rfl hterm, ← Finset.sum_filter_add_sum_filter_not Finset.univ
          (fun i : ι ↦ i ∈ P₁), hsum_P1_zero, zero_add]
      rw [hP1, hnotP1, add_comm]
    exact (metricDim_le_of_isMetricGenerator hS_gen).trans_eq hcard_S
  · obtain ⟨S, hcard, hS⟩ := (completeMultipartiteGraph V).exists_finset_card_eq_metricDim
    rw [← hcard, isMetricGenerator_completeMultipartiteGraph_iff] at *
    let S_i : ∀ i : ι, Finset (V i) := fun i ↦
      Finset.univ.filter fun v : V i ↦ (⟨i, v⟩ : Σ k, V k) ∈ S
    have hS_sum : S.card = ∑ i : ι, (S_i i).card := by
      have heq : S = Finset.univ.sigma S_i := by ext ⟨i, v⟩; simp [S_i]
      rw [heq, Finset.card_sigma]
    have hsplit_S : S.card =
        (∑ i ∈ Finset.univ.filter (fun i : ι ↦ i ∉ P₁), (S_i i).card) +
          (∑ i ∈ Finset.univ.filter (fun i : ι ↦ i ∈ P₁), (S_i i).card) := by
      rw [hS_sum, add_comm, Finset.sum_filter_add_sum_filter_not]
    have hge_P1 :
        P₁.card - 1 ≤ ∑ i ∈ Finset.univ.filter (fun i : ι ↦ i ∈ P₁), (S_i i).card := by
      have hfilt : Finset.univ.filter (fun i : ι ↦ i ∈ P₁) = P₁ := by ext; simp
      rw [hfilt]
      let Z : Finset ι := P₁.filter fun i : ι ↦ (S_i i).card = 0
      have hZ_sub : Z.card ≤ 1 := by
        rw [Finset.card_le_one]
        intro i hi j hj
        have hi0 : (S_i i).card = 0 := (Finset.mem_filter.mp hi).2
        have hj0 : (S_i j).card = 0 := (Finset.mem_filter.mp hj).2
        have hne : ∀ k ∈ P₁, Nonempty (V k) := fun k hk ↦
          Fintype.card_pos_iff.mp (by have := (Finset.mem_filter.mp hk).2; omega)
        have hmiss : ∀ k : ι, (S_i k).card = 0 → ∀ v : V k, (⟨k, v⟩ : Σ m, V m) ∉ S :=
          fun k hk0 v hv ↦ by
            have : 0 < (S_i k).card :=
              Finset.card_pos.mpr ⟨v, Finset.mem_filter.mpr ⟨Finset.mem_univ v, hv⟩⟩
            omega
        exact hS.2 ⟨hne i (Finset.mem_filter.mp hi).1, hmiss i hi0⟩
          ⟨hne j (Finset.mem_filter.mp hj).1, hmiss j hj0⟩
      have hpos_sum : (P₁.filter (fun i : ι ↦ ¬ (S_i i).card = 0)).card ≤
          ∑ i ∈ P₁.filter (fun i : ι ↦ ¬ (S_i i).card = 0), (S_i i).card := by
        rw [Finset.card_eq_sum_ones]
        exact Finset.sum_le_sum fun i hi ↦ Nat.pos_of_ne_zero (Finset.mem_filter.mp hi).2
      have hcard_split := Finset.card_filter_add_card_filter_not (s := P₁)
        (p := fun i : ι ↦ (S_i i).card = 0)
      have hle_sum : ∑ i ∈ P₁.filter (fun i : ι ↦ ¬ (S_i i).card = 0), (S_i i).card ≤
          ∑ i ∈ P₁, (S_i i).card := Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)
      have : P₁.card - 1 ≤ (P₁.filter (fun i : ι ↦ ¬ (S_i i).card = 0)).card := by
        change Z.card + (P₁.filter (fun i : ι ↦ ¬ (S_i i).card = 0)).card = P₁.card at hcard_split
        omega
      exact this.trans (hpos_sum.trans hle_sum)
    have hge_notP1 :
        ∑ i : ι, (Fintype.card (V i) - 1) ≤
          ∑ i ∈ Finset.univ.filter (fun i : ι ↦ i ∉ P₁), (S_i i).card := by
      have hterm : ∀ i : ι, Fintype.card (V i) - 1 ≤ (S_i i).card := fun i ↦ by
        let M_i := Finset.univ.filter fun v : V i ↦ ¬ ((⟨i, v⟩ : Σ k, V k) ∈ S)
        have hM_le : M_i.card ≤ 1 := Finset.card_le_one.mpr fun a ha b hb ↦
          hS.1 i (Finset.mem_filter.mp ha).2 (Finset.mem_filter.mp hb).2
        have hadd := Finset.card_filter_add_card_filter_not
          (s := (Finset.univ : Finset (V i))) (p := fun v : V i ↦ (⟨i, v⟩ : Σ k, V k) ∈ S)
        change (S_i i).card + M_i.card = Fintype.card (V i) at hadd
        omega
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i : ι ↦ i ∈ P₁),
        Finset.sum_eq_zero fun i hi ↦ by
          have hi' : Fintype.card (V i) = 1 := by simpa [P₁] using (Finset.mem_filter.mp hi).2
          omega,
        zero_add]
      exact Finset.sum_le_sum fun i _ ↦ hterm i
    exact hsplit_S ▸ Nat.add_le_add hge_notP1 hge_P1

/-- Specialization of `metricDim_completeMultipartiteGraph` when at most one part has size `1`. -/
theorem metricDim_completeMultipartiteGraph_of_card_singleton_le_one {ι : Type*} [Fintype ι]
    (V : ι → Type*) [∀ i, Fintype (V i)]
    (hsing : (Finset.univ.filter fun i : ι ↦ Fintype.card (V i) = 1).card ≤ 1) :
    (completeMultipartiteGraph V).metricDim = ∑ i : ι, (Fintype.card (V i) - 1) := by
  rw [metricDim_completeMultipartiteGraph]
  have hz : (Finset.univ.filter fun i : ι ↦ Fintype.card (V i) = 1).card - 1 = 0 := by omega
  rw [hz, add_zero]

/-- Specialization of `metricDim_completeMultipartiteGraph` when every part has size at least
`2`. -/
theorem metricDim_completeMultipartiteGraph_of_two_le {ι : Type*} [Fintype ι]
    (V : ι → Type*) [∀ i, Fintype (V i)] (hge : ∀ i : ι, 2 ≤ Fintype.card (V i)) :
    (completeMultipartiteGraph V).metricDim = ∑ i : ι, (Fintype.card (V i) - 1) :=
  metricDim_completeMultipartiteGraph_of_card_singleton_le_one V (by
    have hemp : Finset.univ.filter (fun i : ι ↦ Fintype.card (V i) = 1) = ∅ := by
      ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty,
        iff_false]; have := hge i; omega
    simp [hemp])

/-- Exact metric dimension of the complete equipartite graph `completeEquipartiteGraph r t`. -/
theorem metricDim_completeEquipartiteGraph (r t : ℕ) :
    (completeEquipartiteGraph r t).metricDim = r * (t - 1) + (if t = 1 then r - 1 else 0) := by
  let V : Fin r → Type := fun _ ↦ Fin t
  let iso : completeEquipartiteGraph r t ≃g completeMultipartiteGraph V :=
    (completeEquipartiteGraph.completeMultipartiteGraph (r := r) (t := t)).trans
      { toFun := fun ⟨i, v⟩ ↦ ⟨i, v⟩
        invFun := fun ⟨i, v⟩ ↦ ⟨i, v⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl
        map_rel_iff' := Iff.rfl }
  rw [iso.metricDim_eq, metricDim_completeMultipartiteGraph]
  by_cases ht : t = 1
  · subst ht; simp [V]
  · simp [V, ht]

end CompleteMultipartite

end SimpleGraph

/-! ### Fibered partition schemes and concrete non-vacuity witnesses -/

namespace AssociationScheme

section FiberPartition

variable {X ι : Type*}

/-- The 2-relation equivalence-partition family associated with a map `f : X → ι`:
`0` is the diagonal, `1` is distinct pairs in the same fiber, and `2` is pairs in distinct
fibers. -/
def fiberPartitionRel (f : X → ι) : Fin 3 → Set (X × X)
  | 0 => {p : X × X | p.1 = p.2}
  | 1 => {p : X × X | p.1 ≠ p.2 ∧ f p.1 = f p.2}
  | 2 => {p : X × X | f p.1 ≠ f p.2}

/-- Definitional unfolding of `AssociationScheme.fiberPartitionRel`. -/
theorem fiberPartitionRel_def (f : X → ι) :
    fiberPartitionRel f = fun i : Fin 3 ↦ match i with
      | 0 => {p : X × X | p.1 = p.2}
      | 1 => {p : X × X | p.1 ≠ p.2 ∧ f p.1 = f p.2}
      | 2 => {p : X × X | f p.1 ≠ f p.2} := by rfl

/-- Membership characterization of class `0` of `AssociationScheme.fiberPartitionRel`. -/
@[simp, grind =] theorem mem_fiberPartitionRel_zero (f : X → ι) (p : X × X) :
    p ∈ fiberPartitionRel f 0 ↔ p.1 = p.2 := by rw [fiberPartitionRel_def]; rfl

/-- Membership characterization of class `1` of `AssociationScheme.fiberPartitionRel`. -/
@[simp, grind =] theorem mem_fiberPartitionRel_one (f : X → ι) (p : X × X) :
    p ∈ fiberPartitionRel f 1 ↔ p.1 ≠ p.2 ∧ f p.1 = f p.2 := by rw [fiberPartitionRel_def]; rfl

/-- Membership characterization of class `2` of `AssociationScheme.fiberPartitionRel`. -/
@[simp, grind =] theorem mem_fiberPartitionRel_two (f : X → ι) (p : X × X) :
    p ∈ fiberPartitionRel f 2 ↔ f p.1 ≠ f p.2 := by rw [fiberPartitionRel_def]; rfl

/-- Every pair `(x, y)` belongs to a unique relation of `fiberPartitionRel f`. -/
theorem existsUnique_mem_fiberPartitionRel (f : X → ι) (x y : X) :
    ∃! i : Fin 3, (x, y) ∈ fiberPartitionRel f i := by
  by_cases hxy : x = y
  · refine ⟨0, (mem_fiberPartitionRel_zero f (x, y)).mpr hxy, fun i hi ↦ ?_⟩
    fin_cases i
    · rfl
    · exact False.elim ((mem_fiberPartitionRel_one f (x, y)).mp hi |>.1 hxy)
    · exact False.elim ((mem_fiberPartitionRel_two f (x, y)).mp hi (congrArg f hxy))
  · by_cases hf : f x = f y
    · refine ⟨1, (mem_fiberPartitionRel_one f (x, y)).mpr ⟨hxy, hf⟩, fun i hi ↦ ?_⟩
      fin_cases i
      · exact False.elim (hxy ((mem_fiberPartitionRel_zero f (x, y)).mp hi))
      · rfl
      · exact False.elim ((mem_fiberPartitionRel_two f (x, y)).mp hi hf)
    · refine ⟨2, (mem_fiberPartitionRel_two f (x, y)).mpr hf, fun i hi ↦ ?_⟩
      fin_cases i
      · exact False.elim (hf (congrArg f ((mem_fiberPartitionRel_zero f (x, y)).mp hi)))
      · exact False.elim (hf ((mem_fiberPartitionRel_one f (x, y)).mp hi).2)
      · rfl

/-- Every relation of `fiberPartitionRel f` is symmetric. -/
theorem symm_fiberPartitionRel (f : X → ι) (i : Fin 3) :
    Prod.swap ⁻¹' (fiberPartitionRel f i) = fiberPartitionRel f i := by
  ext ⟨x, y⟩
  fin_cases i <;> simp [eq_comm]

private lemma not_reachable_fiberGraph {f : X → ι} {s x : X}
    (hsx : s ≠ x) (hall : ∀ z : X, f z = f s) :
    ¬ (SimpleGraph.completeMultipartiteGraph (fun i : ι ↦ {u : X // f u = i})).Reachable
        ((Equiv.sigmaFiberEquiv f).symm s) ((Equiv.sigmaFiberEquiv f).symm x) := by
  have hstep : ∀ {u v : Σ i : ι, {z : X // f z = i}},
      (SimpleGraph.completeMultipartiteGraph (fun i : ι ↦ {z : X // f z = i})).Reachable u v →
      u.1 = f s → u = v := by
    intro u v ⟨p⟩ hu
    cases p with
    | nil => rfl
    | @cons _ w _ hadj _ =>
      exfalso
      change u.1 ≠ w.1 at hadj
      have hw : w.1 = f s := w.2.property.symm.trans (hall w.2.val)
      exact hadj (hu.trans hw.symm)
  intro hr
  exact hsx ((Equiv.sigmaFiberEquiv f).symm.injective (hstep hr rfl))

private lemma edist_fiberGraph_eq {f : X → ι} {s x y : X}
    (hsx : s = x ↔ s = y) (hfx : f s ≠ f x ↔ f s ≠ f y) :
    (SimpleGraph.completeMultipartiteGraph (fun i : ι ↦ {u : X // f u = i})).edist
        ((Equiv.sigmaFiberEquiv f).symm s) ((Equiv.sigmaFiberEquiv f).symm x) =
      (SimpleGraph.completeMultipartiteGraph (fun i : ι ↦ {u : X // f u = i})).edist
        ((Equiv.sigmaFiberEquiv f).symm s) ((Equiv.sigmaFiberEquiv f).symm y) := by
  let G := SimpleGraph.completeMultipartiteGraph (fun i : ι ↦ {u : X // f u = i})
  let e := Equiv.sigmaFiberEquiv f
  change G.edist (e.symm s) (e.symm x) = G.edist (e.symm s) (e.symm y)
  by_cases hsx_eq : s = x
  · have hsy_eq : s = y := hsx.mp hsx_eq
    rw [← hsx_eq, ← hsy_eq]
  · have hsy_ne : s ≠ y := fun h ↦ hsx_eq (hsx.mpr h)
    by_cases hfx_ne : f s ≠ f x
    · have hfy_ne : f s ≠ f y := hfx.mp hfx_ne
      have h1 : G.edist (e.symm s) (e.symm x) = 1 :=
        SimpleGraph.edist_eq_one_iff_adj.mpr hfx_ne
      have h2 : G.edist (e.symm s) (e.symm y) = 1 :=
        SimpleGraph.edist_eq_one_iff_adj.mpr hfy_ne
      exact h1.trans h2.symm
    · have hfx_eq : f s = f x := not_not.mp hfx_ne
      have hfy_eq : f s = f y := not_not.mp fun h ↦ hfx_ne (hfx.mpr h)
      by_cases hex : ∃ z : X, f z ≠ f s
      · obtain ⟨z, hz⟩ := hex
        have hx2 : G.edist (e.symm s) (e.symm x) = 2 := by
          have hadj1 : G.Adj (e.symm s) (e.symm z) := Ne.symm hz
          have hadj2 : G.Adj (e.symm z) (e.symm x) := by
            change f z ≠ f x; exact hfx_eq ▸ hz
          have hle : G.edist (e.symm s) (e.symm x) ≤ 2 :=
            SimpleGraph.edist_le (SimpleGraph.Walk.cons hadj1 (SimpleGraph.Walk.cons hadj2 .nil))
          have hne1 : G.edist (e.symm s) (e.symm x) ≠ 1 := by
            rw [ne_eq, SimpleGraph.edist_eq_one_iff_adj]; exact fun h ↦ h hfx_eq
          exact le_antisymm hle (Order.add_one_le_of_lt (lt_of_le_of_ne
            (Order.one_le_iff_pos.mpr (SimpleGraph.edist_pos_of_ne (e.symm.injective.ne hsx_eq)))
            (Ne.symm hne1)))
        have hy2 : G.edist (e.symm s) (e.symm y) = 2 := by
          have hadj1 : G.Adj (e.symm s) (e.symm z) := Ne.symm hz
          have hadj2 : G.Adj (e.symm z) (e.symm y) := by
            change f z ≠ f y; exact hfy_eq ▸ hz
          have hle : G.edist (e.symm s) (e.symm y) ≤ 2 :=
            SimpleGraph.edist_le (SimpleGraph.Walk.cons hadj1 (SimpleGraph.Walk.cons hadj2 .nil))
          have hne1 : G.edist (e.symm s) (e.symm y) ≠ 1 := by
            rw [ne_eq, SimpleGraph.edist_eq_one_iff_adj]; exact fun h ↦ h hfy_eq
          exact le_antisymm hle (Order.add_one_le_of_lt (lt_of_le_of_ne
            (Order.one_le_iff_pos.mpr (SimpleGraph.edist_pos_of_ne (e.symm.injective.ne hsy_ne)))
            (Ne.symm hne1)))
        exact hx2.trans hy2.symm
      · push Not at hex
        rw [SimpleGraph.edist_eq_top_of_not_reachable (not_reachable_fiberGraph hsx_eq hex),
          SimpleGraph.edist_eq_top_of_not_reachable (not_reachable_fiberGraph hsy_ne hex)]

/-- Class-resolving sets of `fiberPartitionRel f` correspond unconditionally via
`Equiv.sigmaFiberEquiv f` to metric generators of `completeMultipartiteGraph` on the fibers
`{x // f x = i}`. -/
theorem isClassResolving_fiberPartitionRel_iff_completeMultipartiteGraph
    (f : X → ι) (S : Set X) :
    IsClassResolving (fiberPartitionRel f) S ↔
      (SimpleGraph.completeMultipartiteGraph (fun i : ι ↦ {x : X // f x = i})).IsMetricGenerator
        ((Equiv.sigmaFiberEquiv f).symm '' S) := by
  let G := SimpleGraph.completeMultipartiteGraph (fun i : ι ↦ {x : X // f x = i})
  let e := Equiv.sigmaFiberEquiv f
  rw [isClassResolving_def, SimpleGraph.isMetricGenerator_def]
  refine ⟨fun h u v huv ↦ ?_, fun h x y hxy ↦ ?_⟩
  · obtain ⟨s, hs, hdiff⟩ := h (e.injective.ne huv)
    refine ⟨e.symm s, Set.mem_image_of_mem e.symm hs, fun heq ↦ hdiff fun i ↦ ?_⟩
    have h0 : G.edist (e.symm s) u = 0 ↔ G.edist (e.symm s) v = 0 := by rw [heq]
    have h1 : G.edist (e.symm s) u = 1 ↔ G.edist (e.symm s) v = 1 := by rw [heq]
    simp only [SimpleGraph.edist_eq_zero_iff] at h0
    simp only [SimpleGraph.edist_eq_one_iff_adj] at h1
    have h0' : s = e u ↔ s = e v := by
      simpa only [← e.symm.injective.eq_iff, e.symm_apply_apply] using h0
    have h1' : f s ≠ f (e u) ↔ f s ≠ f (e v) := by
      change (e.symm s).1 ≠ u.1 ↔ (e.symm s).1 ≠ v.1 at h1
      have hs' : (e.symm s).1 = f s := rfl
      rw [hs', u.2.property.symm, v.2.property.symm] at h1
      exact h1
    have hi : i = 0 ∨ i = 1 ∨ i = 2 := by fin_cases i <;> simp
    rcases hi with rfl | rfl | rfl
    · simpa only [mem_fiberPartitionRel_zero] using h0'
    · simpa only [mem_fiberPartitionRel_one] using
        and_congr (not_iff_not.mpr h0') (not_iff_not.mp h1')
    · simpa only [mem_fiberPartitionRel_two] using h1'
  · obtain ⟨w, ⟨s, hs, rfl⟩, hdiff⟩ := h (e.symm.injective.ne hxy)
    refine ⟨s, hs, fun h' ↦ hdiff ?_⟩
    have h0 : s = x ↔ s = y := h' 0
    have h2 : f s ≠ f x ↔ f s ≠ f y := h' 2
    exact edist_fiberGraph_eq h0 h2

/-- Fiber characterization of `IsClassResolving (fiberPartitionRel f) S`. -/
theorem isClassResolving_fiberPartitionRel_iff (f : X → ι) (S : Set X) :
    IsClassResolving (fiberPartitionRel f) S ↔
      (∀ i : ι, {x : X | f x = i ∧ x ∉ S}.Subsingleton) ∧
        {i : ι | ∃ x : X, f x = i ∧ ∀ y : X, f y = i → y ∉ S}.Subsingleton := by
  let e := Equiv.sigmaFiberEquiv f
  have hmem : ∀ (i : ι) (v : {x : X // f x = i}),
      (⟨i, v⟩ : Σ k, {x : X // f x = k}) ∈ e.symm '' S ↔ v.val ∈ S := fun i v ↦ by
    refine ⟨fun ⟨z, hz, hze⟩ ↦ ?_, fun hv ↦ ⟨v.val, hv, ?_⟩⟩
    · have : z = v.val := by simpa [e] using congrArg e hze
      exact this ▸ hz
    · ext
      · simp [e, v.property]
      · simp [e]
  rw [isClassResolving_fiberPartitionRel_iff_completeMultipartiteGraph,
    SimpleGraph.isMetricGenerator_completeMultipartiteGraph_iff]
  refine and_congr (forall_congr' fun i ↦ ⟨fun h x hx y hy ↦ ?_, fun h a ha b hb ↦ ?_⟩) ?_
  · have ha : (⟨i, ⟨x, hx.1⟩⟩ : Σ k, {z : X // f z = k}) ∉ e.symm '' S :=
      mt (hmem i ⟨x, hx.1⟩).mp hx.2
    have hb : (⟨i, ⟨y, hy.1⟩⟩ : Σ k, {z : X // f z = k}) ∉ e.symm '' S :=
      mt (hmem i ⟨y, hy.1⟩).mp hy.2
    exact congrArg Subtype.val (h ha hb)
  · have ha' : a.val ∉ S := fun hS ↦ ha ((hmem i a).mpr hS)
    have hb' : b.val ∉ S := fun hS ↦ hb ((hmem i b).mpr hS)
    exact Subtype.ext (h ⟨a.property, ha'⟩ ⟨b.property, hb'⟩)
  · refine ⟨fun h i hi j hj ↦ ?_, fun h i hi j hj ↦ ?_⟩
    · obtain ⟨x, hfx, hx⟩ := hi
      obtain ⟨y, hfy, hy⟩ := hj
      refine h ⟨⟨⟨x, hfx⟩⟩, fun v hv ↦ hx v.val v.property ((hmem i v).mp hv)⟩
        ⟨⟨⟨y, hfy⟩⟩, fun v hv ↦ hy v.val v.property ((hmem j v).mp hv)⟩
    · obtain ⟨a⟩ := hi.1
      obtain ⟨b⟩ := hj.1
      exact h ⟨a.val, a.property, fun y hy hyS ↦ hi.2 ⟨y, hy⟩ ((hmem i ⟨y, hy⟩).mpr hyS)⟩
        ⟨b.val, b.property, fun y hy hyS ↦ hj.2 ⟨y, hy⟩ ((hmem j ⟨y, hy⟩).mpr hyS)⟩

/-- Equality between `classDim (fiberPartitionRel f)` and the metric dimension of the fiber
complete multipartite graph. -/
theorem classDim_fiberPartitionRel_eq_metricDim (f : X → ι) :
    classDim (fiberPartitionRel f) =
      (SimpleGraph.completeMultipartiteGraph (fun i : ι ↦ {x : X // f x = i})).metricDim := by
  classical
  let e := Equiv.sigmaFiberEquiv f
  simp only [classDim_def, SimpleGraph.metricDim_def]
  refine congrArg sInf (Set.ext fun k ↦ ⟨?_, ?_⟩)
  · rintro ⟨S, rfl, hS⟩
    refine ⟨S.image e.symm, Finset.card_image_of_injective S e.symm.injective, ?_⟩
    rw [Finset.coe_image]
    exact (isClassResolving_fiberPartitionRel_iff_completeMultipartiteGraph f S).mp hS
  · rintro ⟨T, rfl, hT⟩
    refine ⟨T.image e, Finset.card_image_of_injective T e.injective, ?_⟩
    rw [isClassResolving_fiberPartitionRel_iff_completeMultipartiteGraph, Finset.coe_image,
      Set.image_image]
    have hid : (fun a ↦ (Equiv.sigmaFiberEquiv f).symm (e a)) = id := funext e.symm_apply_apply
    rwa [hid, Set.image_id]

/-- Exact class dimension formula for `fiberPartitionRel f` on finite types `X` and `ι`. -/
theorem classDim_fiberPartitionRel [Fintype X] [Fintype ι] [DecidableEq ι] (f : X → ι) :
    classDim (fiberPartitionRel f) =
      (∑ i : ι, (Fintype.card {x : X // f x = i} - 1)) +
        ((Finset.univ.filter fun i : ι ↦ Fintype.card {x : X // f x = i} = 1).card - 1) := by
  rw [classDim_fiberPartitionRel_eq_metricDim, SimpleGraph.metricDim_completeMultipartiteGraph]

/-- Single-fiber class dimension formula: when `Fintype.card ι = 1`,
`classDim (fiberPartitionRel f) = Fintype.card X - 1`. -/
theorem classDim_fiberPartitionRel_of_card_eq_one [Fintype X] [Fintype ι]
    (h1 : Fintype.card ι = 1) (f : X → ι) :
    classDim (fiberPartitionRel f) = Fintype.card X - 1 := by
  classical
  rw [classDim_fiberPartitionRel]
  obtain ⟨i₀, hi₀⟩ := Fintype.card_eq_one_iff.mp h1
  have hsing : (Finset.univ.filter fun i : ι ↦ Fintype.card {x : X // f x = i} = 1).card ≤ 1 :=
    (Finset.card_le_univ _).trans_eq h1
  have hz :
      (Finset.univ.filter fun i : ι ↦ Fintype.card {x : X // f x = i} = 1).card - 1 = 0 := by
    omega
  have hsum : ∑ i : ι, (Fintype.card {x : X // f x = i} - 1) =
      Fintype.card {x : X // f x = i₀} - 1 := by
    rw [Finset.sum_eq_single i₀ (fun i _ hi ↦ False.elim (hi (hi₀ i)))
      (fun habs ↦ False.elim (habs (Finset.mem_univ i₀)))]
  have hcard_fiber : Fintype.card {x : X // f x = i₀} = Fintype.card X := by
    refine Fintype.card_congr ⟨Subtype.val, fun x ↦ ⟨x, hi₀ (f x)⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩
  rw [hz, add_zero, hsum, hcard_fiber]

/-- Multi-fiber class dimension formula when every fiber has size at least `2`. -/
theorem classDim_fiberPartitionRel_of_two_le [Fintype X] [Fintype ι] [DecidableEq ι] (f : X → ι)
    (hge : ∀ i : ι, 2 ≤ Fintype.card {x : X // f x = i}) :
    classDim (fiberPartitionRel f) = ∑ i : ι, (Fintype.card {x : X // f x = i} - 1) := by
  rw [classDim_fiberPartitionRel_eq_metricDim,
    SimpleGraph.metricDim_completeMultipartiteGraph_of_two_le _ hge]

/-- A uniform fiber partition with `n ≥ 2` fibers each of size `t ≥ 2` forms a symmetric
2-class relational association scheme with class dimension `n * (t - 1)`. -/
theorem isSymmRelAssociationScheme_fiberPartitionRel [Fintype X] [Fintype ι] [DecidableEq ι]
    (f : X → ι) {t : ℕ} (ht : 2 ≤ t) (hn : 2 ≤ Fintype.card ι)
    (hfiber : ∀ i : ι, Fintype.card {x : X // f x = i} = t) :
    IsSymmRelAssociationScheme (0 : Fin 3) (fiberPartitionRel f) ∧
      classDim (fiberPartitionRel f) = Fintype.card ι * (t - 1) := by
  classical
  have hfiber_filter : ∀ i : ι, (Finset.univ.filter fun z : X ↦ f z = i).card = t := fun i ↦ by
    rw [← hfiber i]; exact (Fintype.card_of_subtype _ fun z ↦ by simp).symm
  have hne_rel : ∀ i : Fin 3, (fiberPartitionRel f i).Nonempty := fun i ↦ by
    fin_cases i
    · obtain ⟨i₀⟩ := Fintype.card_pos_iff.mp (by omega : 0 < Fintype.card ι)
      obtain ⟨x, _⟩ := Finset.card_pos.mp (by rw [hfiber_filter i₀]; omega)
      exact ⟨(x, x), (mem_fiberPartitionRel_zero f (x, x)).mpr rfl⟩
    · obtain ⟨i₀⟩ := Fintype.card_pos_iff.mp (by omega : 0 < Fintype.card ι)
      obtain ⟨x, hx, y, hy, hxy⟩ := Finset.one_lt_card.mp (by rw [hfiber_filter i₀]; omega)
      exact ⟨(x, y), (mem_fiberPartitionRel_one f (x, y)).mpr
        ⟨hxy, (Finset.mem_filter.mp hx).2.trans (Finset.mem_filter.mp hy).2.symm⟩⟩
    · obtain ⟨i₀, i₁, hi⟩ := Fintype.one_lt_card_iff.mp (by omega : 1 < Fintype.card ι)
      obtain ⟨x, hx⟩ := Finset.card_pos.mp (by rw [hfiber_filter i₀]; omega)
      obtain ⟨y, hy⟩ := Finset.card_pos.mp (by rw [hfiber_filter i₁]; omega)
      exact ⟨(x, y), (mem_fiberPartitionRel_two f (x, y)).mpr
        ((Finset.mem_filter.mp hx).2.symm ▸ (Finset.mem_filter.mp hy).2.symm ▸ hi)⟩
  have hcard_pair : ∀ (x y : X) (i j : Fin 3),
      (Set.toFinite {z : X | (x, z) ∈ fiberPartitionRel f i ∧
        (z, y) ∈ fiberPartitionRel f j}).toFinset.card =
        (Finset.univ.filter fun z : X ↦
          (x, z) ∈ fiberPartitionRel f i ∧ (z, y) ∈ fiberPartitionRel f j).card := by
    intro x y i j; rw [Set.Finite.toFinset_eq_toFinset]; congr 1; ext z; simp
  have hcard_other : ∀ m : ι,
      (Finset.univ.filter fun z : X ↦ ¬ f z = m).card = (Fintype.card ι - 1) * t := fun m ↦ by
    have hadd := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset X))
      (p := fun z : X ↦ f z = m)
    have htotal : Fintype.card X = Fintype.card ι * t := by
      calc Fintype.card X = Fintype.card (Σ i : ι, {x : X // f x = i}) :=
            Fintype.card_congr (Equiv.sigmaFiberEquiv f).symm
        _ = ∑ i : ι, Fintype.card {x : X // f x = i} := Fintype.card_sigma
        _ = Fintype.card ι * t := by simp [hfiber]
    have hmul : Fintype.card ι * t = (Fintype.card ι - 1) * t + t := by
      have : Fintype.card ι = (Fintype.card ι - 1) + 1 := by omega
      conv_lhs => rw [this, add_mul, one_mul]
    rw [hfiber_filter m, Finset.card_univ, htotal, hmul] at hadd; omega
  have hcard_two : ∀ m₁ m₂ : ι, m₁ ≠ m₂ →
      (Finset.univ.filter fun z : X ↦ f z ≠ m₁ ∧ f z ≠ m₂).card =
        (Fintype.card ι - 2) * t := fun m₁ m₂ hm ↦ by
    have hsplit := Finset.card_filter_add_card_filter_not
      (s := Finset.univ.filter fun z : X ↦ ¬ f z = m₁) (p := fun z : X ↦ f z = m₂)
    have hfilt1 : (Finset.univ.filter fun z : X ↦ ¬ f z = m₁).filter (fun z : X ↦ f z = m₂) =
        Finset.univ.filter fun z : X ↦ f z = m₂ := by
      ext z; simp only [Finset.mem_filter, Finset.mem_univ, true_and, and_iff_right_iff_imp]
      intro hz; exact hz ▸ hm.symm
    have hfilt2 : (Finset.univ.filter fun z : X ↦ ¬ f z = m₁).filter (fun z : X ↦ ¬ f z = m₂) =
        Finset.univ.filter fun z : X ↦ f z ≠ m₁ ∧ f z ≠ m₂ := by
      ext z; simp only [Finset.mem_filter, Finset.mem_univ, true_and, ne_eq]
    rw [hfilt1, hfilt2, hfiber_filter m₂, hcard_other m₁] at hsplit
    have hmul : (Fintype.card ι - 1) * t = (Fintype.card ι - 2) * t + t := by
      have : Fintype.card ι - 1 = (Fintype.card ι - 2) + 1 := by omega
      rw [this, add_mul, one_mul]
    omega
  have r0 : ∀ {a b : X}, (a, b) ∈ fiberPartitionRel f 0 → a = b :=
    fun h ↦ (mem_fiberPartitionRel_zero f _).mp h
  have r1 : ∀ {a b : X}, (a, b) ∈ fiberPartitionRel f 1 → a ≠ b ∧ f a = f b :=
    fun h ↦ (mem_fiberPartitionRel_one f _).mp h
  have r2 : ∀ {a b : X}, (a, b) ∈ fiberPartitionRel f 2 → f a ≠ f b :=
    fun h ↦ (mem_fiberPartitionRel_two f _).mp h
  have mk0 : ∀ {i j k : Fin 3},
      (∀ x y z : X, (x, y) ∈ fiberPartitionRel f k →
        (x, z) ∈ fiberPartitionRel f i → (z, y) ∈ fiberPartitionRel f j → False) →
      ∃ c : ℕ, ∀ x y, (x, y) ∈ fiberPartitionRel f k →
        (Set.toFinite {z : X | (x, z) ∈ fiberPartitionRel f i ∧
          (z, y) ∈ fiberPartitionRel f j}).toFinset.card = c :=
    fun {i j k} h ↦ ⟨0, fun x y hxy ↦ by
      rw [hcard_pair, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      exact fun z _ ⟨hi, hj⟩ ↦ h x y z hxy hi hj⟩
  have mk1 : ∀ {i j k : Fin 3} (w : X → X → X),
      (∀ x y z : X, (x, y) ∈ fiberPartitionRel f k →
        (((x, z) ∈ fiberPartitionRel f i ∧ (z, y) ∈ fiberPartitionRel f j) ↔ z = w x y)) →
      ∃ c : ℕ, ∀ x y, (x, y) ∈ fiberPartitionRel f k →
        (Set.toFinite {z : X | (x, z) ∈ fiberPartitionRel f i ∧
          (z, y) ∈ fiberPartitionRel f j}).toFinset.card = c :=
    fun {i j k} w hw ↦ ⟨1, fun x y hxy ↦ by
      rw [hcard_pair]
      have heq : (Finset.univ.filter fun z : X ↦
          (x, z) ∈ fiberPartitionRel f i ∧ (z, y) ∈ fiberPartitionRel f j) = {w x y} := by
        ext z; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
        exact hw x y z hxy
      rw [heq, Finset.card_singleton]⟩
  have mk_erase : ∀ {i j k : Fin 3} (w : X → X → X),
      (∀ x y z : X, (x, y) ∈ fiberPartitionRel f k →
        (((x, z) ∈ fiberPartitionRel f i ∧ (z, y) ∈ fiberPartitionRel f j) ↔
          z ≠ w x y ∧ f z = f (w x y))) →
      ∃ c : ℕ, ∀ x y, (x, y) ∈ fiberPartitionRel f k →
        (Set.toFinite {z : X | (x, z) ∈ fiberPartitionRel f i ∧
          (z, y) ∈ fiberPartitionRel f j}).toFinset.card = c :=
    fun {i j k} w hw ↦ ⟨t - 1, fun x y hxy ↦ by
      rw [hcard_pair]
      have heq : (Finset.univ.filter fun z : X ↦
          (x, z) ∈ fiberPartitionRel f i ∧ (z, y) ∈ fiberPartitionRel f j) =
          (Finset.univ.filter fun z : X ↦ f z = f (w x y)).erase (w x y) := by
        ext z; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase]
        exact hw x y z hxy
      have hmem : w x y ∈ Finset.univ.filter fun z : X ↦ f z = f (w x y) :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩
      rw [heq, Finset.card_erase_of_mem hmem, hfiber_filter (f (w x y))]⟩
  have mk_other : ∀ {k : Fin 3}, (∀ x y : X, (x, y) ∈ fiberPartitionRel f k → f x = f y) →
      ∃ c : ℕ, ∀ x y, (x, y) ∈ fiberPartitionRel f k →
        (Set.toFinite {z : X | (x, z) ∈ fiberPartitionRel f 2 ∧
          (z, y) ∈ fiberPartitionRel f 2}).toFinset.card = c :=
    fun {k} hfx ↦ ⟨(Fintype.card ι - 1) * t, fun x y hxy ↦ by
      rw [hcard_pair]
      have heq : (Finset.univ.filter fun z : X ↦
          (x, z) ∈ fiberPartitionRel f 2 ∧ (z, y) ∈ fiberPartitionRel f 2) =
          Finset.univ.filter fun z : X ↦ ¬ f z = f x := by
        ext z
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, mem_fiberPartitionRel_two, ne_eq]
        exact ⟨fun h ↦ Ne.symm h.1, fun h ↦ ⟨Ne.symm h, (hfx x y hxy) ▸ h⟩⟩
      rw [heq, hcard_other (f x)]⟩
  refine ⟨⟨⟨hne_rel, existsUnique_mem_fiberPartitionRel f,
    Set.ext fun p ↦ mem_fiberPartitionRel_zero f p,
    fun i ↦ ⟨i, symm_fiberPartitionRel f i⟩, fun i j k ↦ ?_⟩,
    symm_fiberPartitionRel f⟩, ?_⟩
  · have hcases : ∀ a : Fin 3, a = 0 ∨ a = 1 ∨ a = 2 := fun a ↦ by fin_cases a <;> simp
    rcases hcases i with rfl | rfl | rfl <;>
      rcases hcases j with rfl | rfl | rfl <;>
      rcases hcases k with rfl | rfl | rfl
    · exact mk1 (fun x _ ↦ x) fun x y z hxy ↦ by
        simp only [mem_fiberPartitionRel_zero] at hxy ⊢
        exact ⟨fun h ↦ h.1.symm, fun h ↦ ⟨h.symm, h.symm ▸ hxy⟩⟩
    · exact mk0 fun x y z hxy hi hj ↦ (r1 hxy).1 ((r0 hi).trans (r0 hj))
    · exact mk0 fun x y z hxy hi hj ↦ r2 hxy (congrArg f ((r0 hi).trans (r0 hj)))
    · exact mk0 fun x y z hxy hi hj ↦ (r1 hj).1 ((r0 hi).symm.trans (r0 hxy))
    · exact mk1 (fun x _ ↦ x) fun x y z hxy ↦ by
        simp only [mem_fiberPartitionRel_zero, mem_fiberPartitionRel_one] at hxy ⊢
        exact ⟨fun h ↦ h.1.symm, fun h ↦ ⟨h.symm, h ▸ hxy.1, h ▸ hxy.2⟩⟩
    · exact mk0 fun x y z hxy hi hj ↦ r2 hxy (congrArg f (r0 hi) |>.trans (r1 hj).2)
    · exact mk0 fun x y z hxy hi hj ↦ r2 hj (congrArg f ((r0 hi).symm.trans (r0 hxy)))
    · exact mk0 fun x y z hxy hi hj ↦ r2 hj ((congrArg f (r0 hi)).symm.trans (r1 hxy).2)
    · exact mk1 (fun x _ ↦ x) fun x y z hxy ↦ by
        simp only [mem_fiberPartitionRel_zero, mem_fiberPartitionRel_two] at hxy ⊢
        exact ⟨fun h ↦ h.1.symm, fun h ↦ ⟨h.symm, h ▸ hxy⟩⟩
    · exact mk0 fun x y z hxy hi hj ↦ (r1 hi).1 ((r0 hxy).trans (r0 hj).symm)
    · exact mk1 (fun _ y ↦ y) fun x y z hxy ↦ by
        simp only [mem_fiberPartitionRel_one, mem_fiberPartitionRel_zero] at hxy ⊢
        exact ⟨fun h ↦ h.2, fun h ↦ ⟨⟨h ▸ hxy.1, h ▸ hxy.2⟩, h⟩⟩
    · exact mk0 fun x y z hxy hi hj ↦ r2 hxy ((r1 hi).2.trans (congrArg f (r0 hj)))
    · exact mk_erase (fun x _ ↦ x) fun x y z hxy ↦ by
        simp only [mem_fiberPartitionRel_one]
        rw [mem_fiberPartitionRel_zero] at hxy; dsimp only at hxy
        exact ⟨fun h ↦ ⟨h.1.1.symm, h.1.2.symm⟩,
          fun h ↦ ⟨⟨h.1.symm, h.2.symm⟩, hxy ▸ h.1, hxy ▸ h.2⟩⟩
    · exact ⟨t - 2, fun x y hxy ↦ by
        rw [hcard_pair]; simp only [mem_fiberPartitionRel_one] at hxy ⊢
        have heq : (Finset.univ.filter fun z : X ↦ (x ≠ z ∧ f x = f z) ∧ (z ≠ y ∧ f z = f y)) =
            ((Finset.univ.filter fun z : X ↦ f z = f x).erase x).erase y := by
          ext z; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase]
          exact ⟨fun h ↦ ⟨h.2.1, h.1.1.symm, h.1.2.symm⟩,
            fun h ↦ ⟨⟨h.2.1.symm, h.2.2.symm⟩, h.1, hxy.2 ▸ h.2.2⟩⟩
        have hx_mem : x ∈ Finset.univ.filter fun z : X ↦ f z = f x :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ x, rfl⟩
        have hy_mem : y ∈ (Finset.univ.filter fun z : X ↦ f z = f x).erase x := by
          simp only [Finset.mem_erase, Finset.mem_filter, Finset.mem_univ, true_and]
          exact ⟨hxy.1.symm, hxy.2.symm⟩
        rw [heq, Finset.card_erase_of_mem hy_mem, Finset.card_erase_of_mem hx_mem,
          hfiber_filter (f x)]; omega⟩
    · exact mk0 fun x y z hxy hi hj ↦ r2 hxy ((r1 hi).2.trans (r1 hj).2)
    · exact mk0 fun x y z hxy hi hj ↦ r2 hj ((r1 hi).2.symm.trans (congrArg f (r0 hxy)))
    · exact mk0 fun x y z hxy hi hj ↦ r2 hj ((r1 hi).2.symm.trans (r1 hxy).2)
    · exact mk_erase (fun x _ ↦ x) fun x y z hxy ↦ by
        simp only [mem_fiberPartitionRel_one, mem_fiberPartitionRel_two] at hxy ⊢
        exact ⟨fun h ↦ ⟨h.1.1.symm, h.1.2.symm⟩, fun h ↦ ⟨⟨h.1.symm, h.2.symm⟩, h.2 ▸ hxy⟩⟩
    · exact mk0 fun x y z hxy hi hj ↦ r2 hi (congrArg f ((r0 hxy).trans (r0 hj).symm))
    · exact mk0 fun x y z hxy hi hj ↦ r2 hi ((r1 hxy).2.trans (congrArg f (r0 hj).symm))
    · exact mk1 (fun _ y ↦ y) fun x y z hxy ↦ by
        simp only [mem_fiberPartitionRel_two, mem_fiberPartitionRel_zero] at hxy ⊢
        exact ⟨fun h ↦ h.2, fun h ↦ ⟨h ▸ hxy, h⟩⟩
    · exact mk0 fun x y z hxy hi hj ↦ r2 hi ((congrArg f (r0 hxy)).trans (r1 hj).2.symm)
    · exact mk0 fun x y z hxy hi hj ↦ r2 hi ((r1 hxy).2.trans (r1 hj).2.symm)
    · exact mk_erase (fun _ y ↦ y) fun x y z hxy ↦ by
        simp only [mem_fiberPartitionRel_two, mem_fiberPartitionRel_one] at hxy ⊢
        exact ⟨fun h ↦ ⟨h.2.1, h.2.2⟩, fun h ↦ ⟨h.2 ▸ hxy, h.1, h.2⟩⟩
    · exact mk_other fun x y hxy ↦ congrArg f (r0 hxy)
    · exact mk_other fun x y hxy ↦ (r1 hxy).2
    · exact ⟨(Fintype.card ι - 2) * t, fun x y hxy ↦ by
        rw [hcard_pair]; simp only [mem_fiberPartitionRel_two] at hxy ⊢
        have heq : (Finset.univ.filter fun z : X ↦ f x ≠ f z ∧ f z ≠ f y) =
            Finset.univ.filter fun z : X ↦ f z ≠ f x ∧ f z ≠ f y := by
          ext z; simp only [Finset.mem_filter, Finset.mem_univ, true_and, ne_comm]
        rw [heq, hcard_two (f x) (f y) hxy]⟩
  · rw [classDim_fiberPartitionRel_of_two_le f (fun i ↦ (hfiber i).symm ▸ ht)]; simp [hfiber]

/-- The matrix class dimension of the complete-graph association scheme `completeSchemeAdj X`
equals `Fintype.card X - 1`. -/
theorem matrixClassDim_completeSchemeAdj (X : Type*) [Fintype X] [DecidableEq X] :
    matrixClassDim (completeSchemeAdj X) = Fintype.card X - 1 := by
  let f : X → Fin 1 := fun _ ↦ 0
  have hiff : ∀ S : Set X,
      IsMatrixClassResolving (completeSchemeAdj X) S ↔ IsClassResolving (fiberPartitionRel f) S :=
    fun S ↦ by
      rw [isMatrixClassResolving_iff, isClassResolving_def, isClassResolving_def]
      refine forall₃_congr fun x y _ ↦ exists_congr fun s ↦ and_congr_right fun _ ↦ ?_
      rw [not_iff_not]
      refine ⟨fun h i ↦ ?_, fun h i ↦ ?_⟩
      · have h0 := h 0
        simp only [mem_matrixRel_iff, completeSchemeAdj_zero, Matrix.one_apply] at h0
        have h0' : s = x ↔ s = y := by
          by_cases hsx : s = x <;> by_cases hsy : s = y <;> simp_all
        rcases (by fin_cases i <;> simp : i = 0 ∨ i = 1 ∨ i = 2) with rfl | rfl | rfl
        · simpa only [mem_fiberPartitionRel_zero] using h0'
        · rw [mem_fiberPartitionRel_one, mem_fiberPartitionRel_one]
          exact and_congr (not_iff_not.mpr h0') Iff.rfl
        · simp [f]
      · have h0 := h 0
        simp only [mem_fiberPartitionRel_zero] at h0
        rcases (by fin_cases i <;> simp : i = 0 ∨ i = 1) with rfl | rfl
        · simp only [mem_matrixRel_iff, completeSchemeAdj_zero, Matrix.one_apply]
          by_cases hsx : s = x <;> by_cases hsy : s = y <;> simp_all
        · rw [mem_matrixRel_iff, mem_matrixRel_iff, completeSchemeAdj_one]
          simp only [Matrix.sub_apply, allOnes_apply, Matrix.one_apply]
          by_cases hsx : s = x <;> by_cases hsy : s = y <;> simp_all
  have hdim : matrixClassDim (completeSchemeAdj X) = classDim (fiberPartitionRel f) := by
    simp only [matrixClassDim_def, classDim_def, hiff]
  rw [hdim, classDim_fiberPartitionRel_of_card_eq_one (Fintype.card_fin 1) f]

end FiberPartition

section Witnesses

/-- Positive and negative witnesses for `IsClassResolving` and `IsMatrixClassResolving` on the
complete-graph association scheme on `Fin 3`. -/
theorem exists_isClassResolving_and_not :
    ∃ (X : Type) (_ : Fintype X) (_ : DecidableEq X) (_ : Nontrivial X)
      (S₁ S₂ : Set X),
      IsMatrixClassResolving (completeSchemeAdj X) S₁ ∧
      ¬ IsMatrixClassResolving (completeSchemeAdj X) S₂ ∧
      matrixClassDim (completeSchemeAdj X) = 2 := by
  refine ⟨Fin 3, inferInstance, inferInstance, inferInstance, {0, 1}, {0}, ?_, ?_, ?_⟩
  · rw [isMatrixClassResolving_iff, isClassResolving_def]
    intro x y hxy
    have hsep : ∀ s : Fin 3, (s = x ↔ s ≠ y) →
        ¬ ∀ i : Fin 2, ((s, x) ∈ matrixRel (completeSchemeAdj (Fin 3) i) ↔
          (s, y) ∈ matrixRel (completeSchemeAdj (Fin 3) i)) := by
      intro s hs h
      have h0 := h 0
      simp only [mem_matrixRel_iff, completeSchemeAdj_zero, Matrix.one_apply] at h0
      by_cases hsx : s = x
      · have hsy : s ≠ y := hs.mp hsx
        subst hsx; exact hxy (by simpa using h0)
      · have hsy : s = y := not_not.mp (mt hs.mpr hsx)
        subst hsy; exact hxy (by simpa [eq_comm] using h0)
    by_cases hx0 : x = 0
    · exact ⟨0, by simp, hsep 0 ⟨fun _ ↦ hx0 ▸ hxy, fun _ ↦ hx0.symm⟩⟩
    · by_cases hy0 : y = 0
      · exact ⟨0, by simp, hsep 0 ⟨fun h _ ↦ hx0 h.symm, fun h ↦ (h hy0.symm).elim⟩⟩
      · refine ⟨1, by simp, hsep 1 ?_⟩
        clear hsep; revert x y hx0 hy0 hxy; decide
  · rw [isMatrixClassResolving_iff, isClassResolving_def]
    intro h
    obtain ⟨s, hs, hdiff⟩ := h (by decide : (1 : Fin 3) ≠ 2)
    rw [Set.mem_singleton_iff] at hs
    subst hs
    apply hdiff
    intro i
    fin_cases i <;> simp [completeSchemeAdj_zero, completeSchemeAdj_one]
  · rw [matrixClassDim_completeSchemeAdj]; decide

/-- On the 2-class Hamming scheme `cycleFourSchemeAdj` on `Bool × Bool`,
`{(false, false), (false, true)}` is matrix class-resolving while `{(false, false)}` is not. -/
theorem isMatrixClassResolving_cycleFourSchemeAdj :
    IsMatrixClassResolving cycleFourSchemeAdj
        ({(false, false), (false, true)} : Set (Bool × Bool)) ∧
      ¬ IsMatrixClassResolving cycleFourSchemeAdj ({(false, false)} : Set (Bool × Bool)) := by
  have hiff : ∀ S : Set (Bool × Bool),
      IsMatrixClassResolving cycleFourSchemeAdj S ↔
        IsClassResolving
          (fun i : Fin 3 ↦ {p : (Bool × Bool) × (Bool × Bool) | cycleFourClass p.1 p.2 = i}) S :=
    fun S ↦ by
      rw [funext cycleFourSchemeAdj_def, isMatrixClassResolving_relAdjMatrix_iff]
  rw [hiff, hiff, isClassResolving_def, isClassResolving_def]
  constructor
  · intro x y hxy
    rcases x with ⟨x₁, x₂⟩; rcases y with ⟨y₁, y₂⟩
    cases x₁ <;> cases x₂ <;> cases y₁ <;> cases y₂ <;> first
      | exact (hxy rfl).elim
      | (refine ⟨(false, false), by simp, ?_⟩; decide)
      | (refine ⟨(false, true), by simp, ?_⟩; decide)
  · intro h
    obtain ⟨s, hs, hdiff⟩ := h (by decide : (false, true) ≠ (true, false))
    rw [Set.mem_singleton_iff] at hs
    subst hs
    exact hdiff (by decide)

/-- Single-fiber class dimension witness on `Fin 4`: `classDim = 3`. -/
theorem classDim_fiberPartitionRel_single_fiber_witness :
    classDim (fiberPartitionRel (fun _ : Fin 4 ↦ (0 : Fin 1))) = 3 := by
  rw [classDim_fiberPartitionRel_of_card_eq_one (Fintype.card_fin 1)]; simp

/-- Multi-fiber symmetric association scheme witness on `Fin 6 → Fin 2` with fibers of size `3`:
it is a symmetric relational association scheme and has `classDim = 4`. -/
theorem classDim_fiberPartitionRel_multi_fiber_witness :
    let f : Fin 6 → Fin 2 := fun x ↦ ⟨x.val % 2, Nat.mod_lt x.val (by decide)⟩
    IsSymmRelAssociationScheme (0 : Fin 3) (fiberPartitionRel f) ∧
      classDim (fiberPartitionRel f) = 4 := by
  intro f
  have hfiber : ∀ i : Fin 2, Fintype.card {x : Fin 6 // f x = i} = 3 := by
    intro i; fin_cases i <;> decide
  simpa using
    isSymmRelAssociationScheme_fiberPartitionRel f (t := 3) (by decide) (by decide) hfiber

end Witnesses

end AssociationScheme

namespace SimpleGraph

/-- Exact metric dimension of the complete bipartite graph `K_{2, 3}`: `metricDim = 3`. -/
theorem metricDim_completeMultipartiteGraph_two_three :
    (completeMultipartiteGraph (fun b : Bool ↦ Bool.rec (Fin 2) (Fin 3) b)).metricDim = 3 := by
  let inst : ∀ b : Bool, Fintype (Bool.rec (Fin 2) (Fin 3) b) :=
    fun b ↦ Bool.rec inferInstance inferInstance b
  rw [metricDim_completeMultipartiteGraph]
  have hemp : (Finset.univ.filter fun b : Bool ↦ Fintype.card (Bool.rec (Fin 2) (Fin 3) b) = 1) =
      ∅ := by
    ext b; cases b <;> simp [inst]
  have huniv : (Finset.univ : Finset Bool) = {false, true} := by decide
  rw [hemp, Finset.card_empty, Nat.zero_sub, add_zero, huniv,
    Finset.sum_pair (by decide : false ≠ true)]
  simp [inst]

/-- Exact metric dimension of the complete graph `K_3 = K_{1,1,1}` (`metricDim = 2`),
demonstrating the singleton-part correction term. -/
theorem metricDim_completeMultipartiteGraph_one_one_one :
    (completeMultipartiteGraph (fun _ : Fin 3 ↦ Fin 1)).metricDim = 2 := by
  rw [metricDim_completeMultipartiteGraph]
  decide

end SimpleGraph
