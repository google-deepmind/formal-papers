/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.AlgebraicTopology.SimplicialComplex.Contiguity

/-!
# Lower-Star and Upper-Star Simplicial Filtrations

This module develops vertex stars, lower stars, and upper stars of abstract simplicial precomplexes
with respect to vertex height functions valued in preorders, partial orders, join-semilattices,
and linear orders, together with sublevel/superlevel filtration functors, minimal birth parameters,
and sorted vertex-prefix filtrations.

## Main definitions

* `PreAbstractSimplicialComplex.vertexStar`, `PreAbstractSimplicialComplex.lowerStar`,
  `PreAbstractSimplicialComplex.upperStar`: open vertex stars, lower stars, and upper stars of a
  vertex under a height function `h : V → α`.
* `PreAbstractSimplicialComplex.lowerStarSublevel`,
  `PreAbstractSimplicialComplex.lowerStarFunctor`: lower-star sublevel precomplexes and their
  covariant filtration diagram over a preorder `α`.
* `PreAbstractSimplicialComplex.upperStarSuperlevel`,
  `PreAbstractSimplicialComplex.upperStarFunctor`: upper-star superlevel precomplexes and their
  order-dual filtration diagram over `αᵒᵈ`.
* `PreAbstractSimplicialComplex.lowerStarPrefix`, `PreAbstractSimplicialComplex.upperStarPrefix`:
  sorted vertex-prefix lower-star and upper-star filtrations indexed by `Fin (m + 1)`.

## Main results

* `PreAbstractSimplicialComplex.upperStar_eq_lowerStar_toDual`,
  `PreAbstractSimplicialComplex.upperStarSuperlevel_eq_lowerStarSublevel_toDual`,
  `PreAbstractSimplicialComplex.upperStarPrefix_eq_lowerStarPrefix_toDual`: order duality
  identifying upper stars, superlevel complexes, and upper-star prefixes with their lower-star
  counterparts for `OrderDual.toDual ∘ h`.
* `PreAbstractSimplicialComplex.iUnion_lowerStar_eq_faces`,
  `PreAbstractSimplicialComplex.iUnion_upperStar_eq_faces`,
  `PreAbstractSimplicialComplex.pairwise_disjoint_lowerStar`,
  `PreAbstractSimplicialComplex.pairwise_disjoint_upperStar`,
  `PreAbstractSimplicialComplex.existsUnique_mem_lowerStar`,
  `PreAbstractSimplicialComplex.existsUnique_mem_upperStar`: star covering, pairwise disjointness,
  and unique extremal vertex per face under `Set.InjOn h K.vertices`.
* `PreAbstractSimplicialComplex.mem_lowerStarSublevel_iff_sup'_le`,
  `PreAbstractSimplicialComplex.isLeast_mem_lowerStarSublevel`,
  `PreAbstractSimplicialComplex.isLeast_mem_lowerStarSublevel_of_mem_lowerStar`,
  `PreAbstractSimplicialComplex.faces_lowerStarSublevel_eq_biUnion`,
  `PreAbstractSimplicialComplex.faces_upperStarSuperlevel_eq_biUnion`: minimal birth thresholds
  over join-semilattices and sublevel/superlevel star union decompositions over linear orders.
* `PreAbstractSimplicialComplex.mem_lowerStarPrefix_iff_forall`,
  `PreAbstractSimplicialComplex.mem_upperStarPrefix_iff_forall`,
  `PreAbstractSimplicialComplex.lowerStar_top_finThree`,
  `PreAbstractSimplicialComplex.starPrefix_top_finThree`: vertex-prefix membership
  characterizations, endpoints, monotonicity, and concrete `Fin 3` triangle benchmarks.

## References

* A. J. Zomorodian, *Topology for Computing*, Cambridge Monographs on Applied and Computational
  Mathematics **16**, Cambridge University Press, 2005, Chapter 6,
  `doi:10.1017/cbo9780511546945`.
* H. Edelsbrunner and J. L. Harer, *Computational Topology: An Introduction*, American
  Mathematical Society, 2010, Section VI.3, ISBN 978-0-8218-4925-5.
* Jiaxing He, Bingzhe Hou, Tieru Wu, Yue Xin, *Mix-GENEO: A Flexible Filtration for
  Multiparameter Persistent Homology Detects Digital Images*, arXiv:2401.04332 (2024) (source
  licensed under CC BY 4.0).

## Tags

simplicial complex, persistent homology, lower star, upper star, sublevel filtration
-/

public section

open CategoryTheory PaperLib.CategoryTheory

universe u

namespace PreAbstractSimplicialComplex

/-! ### 1. Vertex star, lower star, and upper star -/

section VertexStar

variable {V : Type u}

/-- Every face `σ` of an abstract simplicial precomplex `K` is nonempty. -/
theorem nonempty_of_mem {K : PreAbstractSimplicialComplex V} {σ : Finset V} (hσ : σ ∈ K) :
    σ.Nonempty := (K.isRelLowerSet_faces hσ).1

/-- The (open) vertex star of `u` in `K`: the set of faces `σ ∈ K.faces` containing `u`. -/
@[expose] def vertexStar (K : PreAbstractSimplicialComplex V) (u : V) : Set (Finset V) :=
  {σ ∈ K.faces | u ∈ σ}

/-- Definitional unfolding of `PreAbstractSimplicialComplex.vertexStar`. -/
lemma vertexStar_def (K : PreAbstractSimplicialComplex V) (u : V) :
    K.vertexStar u = {σ ∈ K.faces | u ∈ σ} := rfl

/-- Membership characterization for `PreAbstractSimplicialComplex.vertexStar`. -/
@[simp, grind =] lemma mem_vertexStar_iff {K : PreAbstractSimplicialComplex V} {u : V}
    {σ : Finset V} : σ ∈ K.vertexStar u ↔ σ ∈ K ∧ u ∈ σ := Iff.rfl

/-- Every vertex star `K.vertexStar u` is contained in `K.faces`. -/
theorem vertexStar_subset_faces (K : PreAbstractSimplicialComplex V) (u : V) :
    K.vertexStar u ⊆ K.faces := fun _ hσ ↦ hσ.1

end VertexStar

section HeightStars

variable {V : Type u} {α : Type*} [Preorder α]

/-- Lower star of `u` in `K` under `h`: faces in `K.vertexStar u` where `u` maximizes `h`. -/
@[expose] def lowerStar (K : PreAbstractSimplicialComplex V) (h : V → α) (u : V) :
    Set (Finset V) :=
  {σ ∈ K.vertexStar u | ∀ v ∈ σ, h v ≤ h u}

/-- Definitional unfolding of `PreAbstractSimplicialComplex.lowerStar`. -/
lemma lowerStar_def (K : PreAbstractSimplicialComplex V) (h : V → α) (u : V) :
    K.lowerStar h u = {σ ∈ K.vertexStar u | ∀ v ∈ σ, h v ≤ h u} := rfl

/-- Membership characterization for `PreAbstractSimplicialComplex.lowerStar`. -/
lemma mem_lowerStar_iff {K : PreAbstractSimplicialComplex V} {h : V → α} {u : V}
    {σ : Finset V} : σ ∈ K.lowerStar h u ↔ σ ∈ K ∧ u ∈ σ ∧ ∀ v ∈ σ, h v ≤ h u := by
  change (σ ∈ K ∧ u ∈ σ) ∧ (∀ v ∈ σ, h v ≤ h u) ↔ _
  exact and_assoc

/-- The lower star `K.lowerStar h u` is contained in `K.vertexStar u`. -/
theorem lowerStar_subset_vertexStar (K : PreAbstractSimplicialComplex V) (h : V → α) (u : V) :
    K.lowerStar h u ⊆ K.vertexStar u := fun _ hσ ↦ hσ.1

/-- The lower star `K.lowerStar h u` is contained in `K.faces`. -/
theorem lowerStar_subset_faces (K : PreAbstractSimplicialComplex V) (h : V → α) (u : V) :
    K.lowerStar h u ⊆ K.faces :=
  (K.lowerStar_subset_vertexStar h u).trans (K.vertexStar_subset_faces u)

/-- Upper star of `u` in `K` under `h`: faces in `K.vertexStar u` where `u` minimizes `h`. -/
@[expose] def upperStar (K : PreAbstractSimplicialComplex V) (h : V → α) (u : V) :
    Set (Finset V) :=
  {σ ∈ K.vertexStar u | ∀ v ∈ σ, h u ≤ h v}

/-- Definitional unfolding of `PreAbstractSimplicialComplex.upperStar`. -/
lemma upperStar_def (K : PreAbstractSimplicialComplex V) (h : V → α) (u : V) :
    K.upperStar h u = {σ ∈ K.vertexStar u | ∀ v ∈ σ, h u ≤ h v} := rfl

/-- Membership characterization for `PreAbstractSimplicialComplex.upperStar`. -/
lemma mem_upperStar_iff {K : PreAbstractSimplicialComplex V} {h : V → α} {u : V}
    {σ : Finset V} : σ ∈ K.upperStar h u ↔ σ ∈ K ∧ u ∈ σ ∧ ∀ v ∈ σ, h u ≤ h v := by
  change (σ ∈ K ∧ u ∈ σ) ∧ (∀ v ∈ σ, h u ≤ h v) ↔ _
  exact and_assoc

/-- The upper star `K.upperStar h u` is contained in `K.vertexStar u`. -/
theorem upperStar_subset_vertexStar (K : PreAbstractSimplicialComplex V) (h : V → α) (u : V) :
    K.upperStar h u ⊆ K.vertexStar u := fun _ hσ ↦ hσ.1

/-- The upper star `K.upperStar h u` is contained in `K.faces`. -/
theorem upperStar_subset_faces (K : PreAbstractSimplicialComplex V) (h : V → α) (u : V) :
    K.upperStar h u ⊆ K.faces :=
  (K.upperStar_subset_vertexStar h u).trans (K.vertexStar_subset_faces u)

/-- Order duality identifying `upperStar K h u` with `lowerStar K (OrderDual.toDual ∘ h) u`. -/
theorem upperStar_eq_lowerStar_toDual (K : PreAbstractSimplicialComplex V) (h : V → α) (u : V) :
    K.upperStar h u = K.lowerStar (OrderDual.toDual ∘ h) u := rfl

end HeightStars

/-! ### 2. Star covering, disjointness, and unique extremal vertices -/

section StarDisjoint

variable {V : Type u} {α : Type*} [PartialOrder α]

/-- Over any partial order `α`, vertices `u, w` with `h u ≠ h w` have disjoint lower stars. -/
theorem disjoint_lowerStar_of_ne_height (K : PreAbstractSimplicialComplex V) {h : V → α} {u w : V}
    (hne : h u ≠ h w) : Disjoint (K.lowerStar h u) (K.lowerStar h w) :=
  Set.disjoint_left.mpr fun _ hσu hσw ↦ hne (le_antisymm
    ((mem_lowerStar_iff.mp hσw).2.2 u (mem_lowerStar_iff.mp hσu).2.1)
    ((mem_lowerStar_iff.mp hσu).2.2 w (mem_lowerStar_iff.mp hσw).2.1))

/-- When `h` is injective on `K.vertices`, the lower stars `K.lowerStar h u` are disjoint. -/
theorem pairwise_disjoint_lowerStar {K : PreAbstractSimplicialComplex V} {h : V → α}
    (hinj : Set.InjOn h K.vertices) :
    Pairwise (fun u w : V ↦ Disjoint (K.lowerStar h u) (K.lowerStar h w)) := fun u w huw ↦
  Set.disjoint_left.mpr fun _ hσu hσw ↦ huw (hinj
    (mem_vertices_of_mem (mem_lowerStar_iff.mp hσu).1 (mem_lowerStar_iff.mp hσu).2.1)
    (mem_vertices_of_mem (mem_lowerStar_iff.mp hσw).1 (mem_lowerStar_iff.mp hσw).2.1)
    (le_antisymm ((mem_lowerStar_iff.mp hσw).2.2 u (mem_lowerStar_iff.mp hσu).2.1)
      ((mem_lowerStar_iff.mp hσu).2.2 w (mem_lowerStar_iff.mp hσw).2.1)))

/-- Over any partial order `α`, vertices `u, w` with `h u ≠ h w` have disjoint upper stars. -/
theorem disjoint_upperStar_of_ne_height (K : PreAbstractSimplicialComplex V) {h : V → α} {u w : V}
    (hne : h u ≠ h w) : Disjoint (K.upperStar h u) (K.upperStar h w) := by
  rw [upperStar_eq_lowerStar_toDual, upperStar_eq_lowerStar_toDual]
  exact K.disjoint_lowerStar_of_ne_height (OrderDual.toDual.injective.ne hne)

/-- When `h` is injective on `K.vertices`, the upper stars `K.upperStar h u` are disjoint. -/
theorem pairwise_disjoint_upperStar {K : PreAbstractSimplicialComplex V} {h : V → α}
    (hinj : Set.InjOn h K.vertices) :
    Pairwise (fun u w : V ↦ Disjoint (K.upperStar h u) (K.upperStar h w)) := by
  simpa only [upperStar_eq_lowerStar_toDual] using
    pairwise_disjoint_lowerStar (OrderDual.toDual.injective.comp_injOn hinj)

end StarDisjoint

section StarPartition

variable {V : Type u} {α : Type*} [LinearOrder α]

/-- Over any linear order `α`, the union of all lower stars `K.lowerStar h u` equals `K.faces`. -/
theorem iUnion_lowerStar_eq_faces (K : PreAbstractSimplicialComplex V) (h : V → α) :
    (⋃ u : V, K.lowerStar h u) = K.faces :=
  Set.Subset.antisymm (Set.iUnion_subset fun u ↦ K.lowerStar_subset_faces h u) fun σ hσ ↦
    let ⟨u, huσ, humax⟩ := Finset.exists_max_image σ h (K.nonempty_of_mem hσ)
    Set.mem_iUnion.mpr ⟨u, mem_lowerStar_iff.mpr ⟨hσ, huσ, humax⟩⟩

/-- Over any linear order `α`, the union of all upper stars `K.upperStar h u` equals `K.faces`. -/
theorem iUnion_upperStar_eq_faces (K : PreAbstractSimplicialComplex V) (h : V → α) :
    (⋃ u : V, K.upperStar h u) = K.faces := by
  simpa only [upperStar_eq_lowerStar_toDual] using
    K.iUnion_lowerStar_eq_faces (OrderDual.toDual ∘ h)

/-- Over a linear order `α`, when `h` is injective on `K.vertices`, every face `σ ∈ K` belongs
to `K.lowerStar h u` for a unique vertex `u : V`. -/
theorem existsUnique_mem_lowerStar {K : PreAbstractSimplicialComplex V} {h : V → α}
    (hinj : Set.InjOn h K.vertices) {σ : Finset V} (hσ : σ ∈ K) :
    ∃! u : V, σ ∈ K.lowerStar h u := by
  have hmem : σ ∈ ⋃ u : V, K.lowerStar h u := by rw [K.iUnion_lowerStar_eq_faces h]; exact hσ
  obtain ⟨u, hu⟩ := Set.mem_iUnion.mp hmem
  exact ⟨u, hu, fun _ hw ↦ by_contra fun hwu ↦
    Set.disjoint_left.mp (pairwise_disjoint_lowerStar hinj hwu) hw hu⟩

/-- Over a linear order `α`, when `h` is injective on `K.vertices`, every face `σ ∈ K` belongs
to `K.upperStar h u` for a unique vertex `u : V`. -/
theorem existsUnique_mem_upperStar {K : PreAbstractSimplicialComplex V} {h : V → α}
    (hinj : Set.InjOn h K.vertices) {σ : Finset V} (hσ : σ ∈ K) :
    ∃! u : V, σ ∈ K.upperStar h u := by
  simpa only [upperStar_eq_lowerStar_toDual] using
    existsUnique_mem_lowerStar (OrderDual.toDual.injective.comp_injOn hinj) hσ

end StarPartition

/-! ### 3. Sublevel and superlevel star filtrations and minimal birth parameters -/

section SublevelPreorder

variable {V : Type u} {α : Type*} [Preorder α]

/-- Lower-star sublevel precomplex `K_{≤ a}^-(h) = {σ ∈ K | ∀ v ∈ σ, h v ≤ a}` over a
preorder. -/
@[expose] def lowerStarSublevel (K : PreAbstractSimplicialComplex V) (h : V → α) (a : α) :
    PreAbstractSimplicialComplex V where
  faces := {σ ∈ K.faces | ∀ v ∈ σ, h v ≤ a}
  isRelLowerSet_faces := fun {_} ⟨hσ, ha⟩ ↦ ⟨K.nonempty_of_mem hσ, fun _ hτσ hτ ↦
    ⟨(K.isRelLowerSet_faces hσ).2 hτσ hτ, fun v hv ↦ ha v (hτσ hv)⟩⟩

/-- Face-set presentation of `PreAbstractSimplicialComplex.lowerStarSublevel`. -/
lemma lowerStarSublevel_def (K : PreAbstractSimplicialComplex V) (h : V → α) (a : α) :
    (K.lowerStarSublevel h a).faces = {σ ∈ K.faces | ∀ v ∈ σ, h v ≤ a} := rfl

/-- Face membership characterization for `PreAbstractSimplicialComplex.lowerStarSublevel`. -/
lemma mem_lowerStarSublevel_iff {K : PreAbstractSimplicialComplex V} {h : V → α}
    {a : α} {σ : Finset V} : σ ∈ K.lowerStarSublevel h a ↔ σ ∈ K ∧ ∀ v ∈ σ, h v ≤ a := Iff.rfl

/-- Every lower-star sublevel precomplex `K.lowerStarSublevel h a` is a subcomplex of `K`. -/
theorem lowerStarSublevel_le_self (K : PreAbstractSimplicialComplex V) (h : V → α) (a : α) :
    K.lowerStarSublevel h a ≤ K := fun _ hσ ↦ hσ.1

/-- Monotonicity of `PreAbstractSimplicialComplex.lowerStarSublevel` in `a : α`. -/
theorem lowerStarSublevel_mono (K : PreAbstractSimplicialComplex V) (h : V → α) {a b : α}
    (hab : a ≤ b) : K.lowerStarSublevel h a ≤ K.lowerStarSublevel h b :=
  fun _ ⟨hσ, ha⟩ ↦ ⟨hσ, fun v hv ↦ (ha v hv).trans hab⟩

/-- Covariant lower-star sublevel filtration diagram `a ↦ K.lowerStarSublevel h a`. -/
@[expose] def lowerStarFunctor (K : PreAbstractSimplicialComplex V) (h : V → α) :
    Preorder.Diagram α (PreAbstractSimplicialComplex V) where
  obj a := K.lowerStarSublevel h a
  map hab := homOfLE (K.lowerStarSublevel_mono h hab.le)

/-- Definitional unfolding of `PreAbstractSimplicialComplex.lowerStarFunctor`. -/
lemma lowerStarFunctor_def (K : PreAbstractSimplicialComplex V) (h : V → α) :
    K.lowerStarFunctor h =
      { obj := fun a ↦ K.lowerStarSublevel h a
        map := fun hab ↦ homOfLE (K.lowerStarSublevel_mono h hab.le) } := rfl

/-- Object evaluation of `PreAbstractSimplicialComplex.lowerStarFunctor` at `a`. -/
@[simp, grind =] lemma lowerStarFunctor_obj (K : PreAbstractSimplicialComplex V) (h : V → α)
    (a : α) : (K.lowerStarFunctor h).obj a = K.lowerStarSublevel h a := rfl

/-- Morphism action of `PreAbstractSimplicialComplex.lowerStarFunctor` on `hab : a ⟶ b`. -/
lemma lowerStarFunctor_map (K : PreAbstractSimplicialComplex V) (h : V → α) {a b : α}
    (hab : a ⟶ b) :
    (K.lowerStarFunctor h).map hab = homOfLE (K.lowerStarSublevel_mono h hab.le) := rfl

/-- Upper-star superlevel precomplex `K_{≥ a}^+(h) = {σ ∈ K | ∀ v ∈ σ, a ≤ h v}`. -/
@[expose] def upperStarSuperlevel (K : PreAbstractSimplicialComplex V) (h : V → α) (a : α) :
    PreAbstractSimplicialComplex V where
  faces := {σ ∈ K.faces | ∀ v ∈ σ, a ≤ h v}
  isRelLowerSet_faces := fun {_} ⟨hσ, ha⟩ ↦ ⟨K.nonempty_of_mem hσ, fun _ hτσ hτ ↦
    ⟨(K.isRelLowerSet_faces hσ).2 hτσ hτ, fun v hv ↦ ha v (hτσ hv)⟩⟩

/-- Face membership characterization for `PreAbstractSimplicialComplex.upperStarSuperlevel`. -/
lemma mem_upperStarSuperlevel_iff {K : PreAbstractSimplicialComplex V}
    {h : V → α} {a : α} {σ : Finset V} :
    σ ∈ K.upperStarSuperlevel h a ↔ σ ∈ K ∧ ∀ v ∈ σ, a ≤ h v := Iff.rfl

/-- Order duality identifying `upperStarSuperlevel K h a` with
`lowerStarSublevel K (OrderDual.toDual ∘ h) (OrderDual.toDual a)`. -/
theorem upperStarSuperlevel_eq_lowerStarSublevel_toDual (K : PreAbstractSimplicialComplex V)
    (h : V → α) (a : α) :
    K.upperStarSuperlevel h a =
      K.lowerStarSublevel (OrderDual.toDual ∘ h) (OrderDual.toDual a) := rfl

/-- Every upper-star superlevel precomplex `K.upperStarSuperlevel h a` is a subcomplex of `K`. -/
theorem upperStarSuperlevel_le_self (K : PreAbstractSimplicialComplex V) (h : V → α) (a : α) :
    K.upperStarSuperlevel h a ≤ K := fun _ hσ ↦ hσ.1

/-- Antitonicity of `PreAbstractSimplicialComplex.upperStarSuperlevel` in `a : α`. -/
theorem upperStarSuperlevel_anti (K : PreAbstractSimplicialComplex V) (h : V → α) {a b : α}
    (hab : a ≤ b) : K.upperStarSuperlevel h b ≤ K.upperStarSuperlevel h a :=
  fun _ ⟨hσ, hb⟩ ↦ ⟨hσ, fun v hv ↦ hab.trans (hb v hv)⟩

/-- Upper-star superlevel filtration diagram indexed over the order dual `αᵒᵈ`. -/
@[expose] def upperStarFunctor (K : PreAbstractSimplicialComplex V) (h : V → α) :
    Preorder.Diagram αᵒᵈ (PreAbstractSimplicialComplex V) where
  obj a := K.upperStarSuperlevel h (OrderDual.ofDual a)
  map hab := homOfLE (K.upperStarSuperlevel_anti h hab.le.ofDual)

/-- Object evaluation of `PreAbstractSimplicialComplex.upperStarFunctor` at `a : αᵒᵈ`. -/
@[simp, grind =] lemma upperStarFunctor_obj (K : PreAbstractSimplicialComplex V) (h : V → α)
    (a : αᵒᵈ) :
    (K.upperStarFunctor h).obj a = K.upperStarSuperlevel h (OrderDual.ofDual a) := rfl

end SublevelPreorder

section SublevelSemilattice

variable {V : Type u} {α : Type*} [SemilatticeSup α]

/-- Over a join-semilattice `α`, `σ ∈ K` belongs to `K.lowerStarSublevel h a` iff
`σ.sup' (K.nonempty_of_mem hσ) h ≤ a`. -/
theorem mem_lowerStarSublevel_iff_sup'_le {K : PreAbstractSimplicialComplex V} {h : V → α}
    {σ : Finset V} (hσ : σ ∈ K) {a : α} :
    σ ∈ K.lowerStarSublevel h a ↔ σ.sup' (K.nonempty_of_mem hσ) h ≤ a := by
  rw [mem_lowerStarSublevel_iff, Finset.sup'_le_iff]
  exact and_iff_right hσ

/-- Over any join-semilattice `α` (including `ℝ` and `Fin n → ℝ`),
`σ.sup' (K.nonempty_of_mem hσ) h` is the unique least birth parameter of `σ ∈ K`. -/
theorem isLeast_mem_lowerStarSublevel {K : PreAbstractSimplicialComplex V} {h : V → α}
    {σ : Finset V} (hσ : σ ∈ K) :
    IsLeast {a : α | σ ∈ K.lowerStarSublevel h a} (σ.sup' (K.nonempty_of_mem hσ) h) :=
  ⟨(mem_lowerStarSublevel_iff_sup'_le hσ).mpr le_rfl,
    fun _ ha ↦ (mem_lowerStarSublevel_iff_sup'_le hσ).mp ha⟩

/-- Over a join-semilattice `α`, if `σ ∈ K.lowerStar h u`, then `h u` is the unique least birth
parameter of `σ` in `K.lowerStarSublevel h`. -/
theorem isLeast_mem_lowerStarSublevel_of_mem_lowerStar {K : PreAbstractSimplicialComplex V}
    {h : V → α} {u : V} {σ : Finset V} (hσu : σ ∈ K.lowerStar h u) :
    IsLeast {a : α | σ ∈ K.lowerStarSublevel h a} (h u) := by
  rcases mem_lowerStar_iff.mp hσu with ⟨hσ, huσ, hle⟩
  have hsup : σ.sup' (K.nonempty_of_mem hσ) h = h u :=
    le_antisymm (Finset.sup'_le _ _ hle) (Finset.le_sup' h huσ)
  exact hsup ▸ isLeast_mem_lowerStarSublevel hσ

end SublevelSemilattice

section SublevelLinearOrder

variable {V : Type u} {α : Type*} [LinearOrder α]

/-- Over a linear order `α`, `(K.lowerStarSublevel h a).faces = ⋃_{h u ≤ a} K.lowerStar h u`. -/
theorem faces_lowerStarSublevel_eq_biUnion (K : PreAbstractSimplicialComplex V) (h : V → α)
    (a : α) :
    (K.lowerStarSublevel h a).faces = ⋃ (u : V) (_ : h u ≤ a), K.lowerStar h u := by
  ext σ
  simp only [Set.mem_iUnion, exists_prop]
  change (σ ∈ K.lowerStarSublevel h a) ↔ ∃ u : V, h u ≤ a ∧ σ ∈ K.lowerStar h u
  rw [mem_lowerStarSublevel_iff]
  refine ⟨fun ⟨hσ, ha⟩ ↦ ?_, fun ⟨u, hua, hσu⟩ ↦
    ⟨(mem_lowerStar_iff.mp hσu).1, fun v hv ↦ ((mem_lowerStar_iff.mp hσu).2.2 v hv).trans hua⟩⟩
  have hmem : σ ∈ ⋃ u : V, K.lowerStar h u := by rw [K.iUnion_lowerStar_eq_faces h]; exact hσ
  obtain ⟨u, hσu⟩ := Set.mem_iUnion.mp hmem
  exact ⟨u, ha u (mem_lowerStar_iff.mp hσu).2.1, hσu⟩

/-- Over a linear order `α`, `(K.upperStarSuperlevel h a).faces = ⋃_{a ≤ h u} K.upperStar h u`. -/
theorem faces_upperStarSuperlevel_eq_biUnion (K : PreAbstractSimplicialComplex V) (h : V → α)
    (a : α) :
    (K.upperStarSuperlevel h a).faces = ⋃ (u : V) (_ : a ≤ h u), K.upperStar h u := by
  rw [upperStarSuperlevel_eq_lowerStarSublevel_toDual,
    K.faces_lowerStarSublevel_eq_biUnion (OrderDual.toDual ∘ h) (OrderDual.toDual a)]
  simp_rw [← upperStar_eq_lowerStar_toDual]
  rfl

end SublevelLinearOrder

/-! ### 4. Sorted vertex-prefix lower-star and upper-star filtrations -/

section SortedPrefixFiltrations

variable {V : Type u} {α : Type*} [LinearOrder α] {m : ℕ}

/-- Sorted vertex-prefix lower-star precomplex `K_i^- = ⋃_{j < i} K.lowerStar h (u j)`. -/
@[expose] def lowerStarPrefix (K : PreAbstractSimplicialComplex V) (h : V → α) (u : Fin m → V)
    (hu : StrictMono (h ∘ u)) (hrange : K.vertices ⊆ Set.range u) (i : Fin (m + 1)) :
    PreAbstractSimplicialComplex V where
  faces := ⋃ (j : Fin m) (_ : j.val < i.val), K.lowerStar h (u j)
  isRelLowerSet_faces := by
    intro σ hσ
    obtain ⟨j, hj, hσj⟩ := Set.mem_iUnion₂.mp hσ
    rcases mem_lowerStar_iff.mp hσj with ⟨hσK, _, hmax⟩
    refine ⟨K.nonempty_of_mem hσK, fun τ hτσ hτne ↦ ?_⟩
    have hτK : τ ∈ K := (K.isRelLowerSet_faces hσK).2 hτσ hτne
    obtain ⟨w, hwτ, hwmax⟩ := Finset.exists_max_image τ h hτne
    obtain ⟨j', rfl⟩ := hrange (mem_vertices_of_mem hτK hwτ)
    exact Set.mem_iUnion₂.mpr ⟨j', lt_of_le_of_lt (hu.le_iff_le.mp (hmax (u j') (hτσ hwτ))) hj,
      mem_lowerStar_iff.mpr ⟨hτK, hwτ, hwmax⟩⟩

/-- Face-set presentation of `PreAbstractSimplicialComplex.lowerStarPrefix`. -/
lemma lowerStarPrefix_def (K : PreAbstractSimplicialComplex V) (h : V → α) (u : Fin m → V)
    (hu : StrictMono (h ∘ u)) (hrange : K.vertices ⊆ Set.range u) (i : Fin (m + 1)) :
    (K.lowerStarPrefix h u hu hrange i).faces =
      ⋃ (j : Fin m) (_ : j.val < i.val), K.lowerStar h (u j) := rfl

/-- Membership characterization for `PreAbstractSimplicialComplex.lowerStarPrefix`. -/
lemma mem_lowerStarPrefix_iff {K : PreAbstractSimplicialComplex V} {h : V → α}
    {u : Fin m → V} {hu : StrictMono (h ∘ u)} {hrange : K.vertices ⊆ Set.range u}
    {i : Fin (m + 1)} {σ : Finset V} :
    σ ∈ K.lowerStarPrefix h u hu hrange i ↔
      ∃ j : Fin m, j.val < i.val ∧ σ ∈ K.lowerStar h (u j) := by
  change σ ∈ (⋃ (j : Fin m) (_ : j.val < i.val), K.lowerStar h (u j)) ↔ _
  simp only [Set.mem_iUnion, exists_prop]

/-- Vertex-prefix characterization of `PreAbstractSimplicialComplex.lowerStarPrefix`. -/
theorem mem_lowerStarPrefix_iff_forall {K : PreAbstractSimplicialComplex V} {h : V → α}
    {u : Fin m → V} {hu : StrictMono (h ∘ u)} {hrange : K.vertices ⊆ Set.range u}
    {i : Fin (m + 1)} {σ : Finset V} :
    σ ∈ K.lowerStarPrefix h u hu hrange i ↔
      σ ∈ K.faces ∧ ∀ v ∈ σ, ∃ j : Fin m, j.val < i.val ∧ u j = v := by
  rw [mem_lowerStarPrefix_iff]
  refine ⟨fun ⟨j, hj, hσj⟩ ↦ ?_, fun ⟨hσ, hv_lt⟩ ↦ ?_⟩
  · rcases mem_lowerStar_iff.mp hσj with ⟨hσ, _, hmax⟩
    refine ⟨hσ, fun v hv ↦ ?_⟩
    obtain ⟨j', rfl⟩ := hrange (mem_vertices_of_mem hσ hv)
    exact ⟨j', lt_of_le_of_lt (hu.le_iff_le.mp (hmax (u j') hv)) hj, rfl⟩
  · obtain ⟨w, hwσ, hwmax⟩ := Finset.exists_max_image σ h (K.nonempty_of_mem hσ)
    obtain ⟨j, hj, rfl⟩ := hv_lt w hwσ
    exact ⟨j, hj, mem_lowerStar_iff.mpr ⟨hσ, hwσ, hwmax⟩⟩

/-- At index `0`, `lowerStarPrefix` is the void precomplex `⊥`. -/
@[simp] theorem lowerStarPrefix_zero (K : PreAbstractSimplicialComplex V) (h : V → α)
    (u : Fin m → V) (hu : StrictMono (h ∘ u)) (hrange : K.vertices ⊆ Set.range u) :
    K.lowerStarPrefix h u hu hrange 0 = ⊥ :=
  le_bot_iff.mp fun _ hσ ↦ (Nat.not_lt_zero _ (mem_lowerStarPrefix_iff.mp hσ).choose_spec.1).elim

/-- At `Fin.last m`, `lowerStarPrefix` recovers `K`. -/
@[simp] theorem lowerStarPrefix_last (K : PreAbstractSimplicialComplex V) (h : V → α)
    (u : Fin m → V) (hu : StrictMono (h ∘ u)) (hrange : K.vertices ⊆ Set.range u) :
    K.lowerStarPrefix h u hu hrange (Fin.last m) = K :=
  SetLike.ext fun _ ↦ mem_lowerStarPrefix_iff_forall.trans
    ⟨fun hσ ↦ hσ.1, fun hσ ↦ ⟨hσ, fun _ hv ↦
      let ⟨j, hj⟩ := hrange (mem_vertices_of_mem hσ hv); ⟨j, j.isLt, hj⟩⟩⟩

/-- Monotonicity of `PreAbstractSimplicialComplex.lowerStarPrefix` in `i : Fin (m + 1)`. -/
theorem lowerStarPrefix_mono (K : PreAbstractSimplicialComplex V) (h : V → α) (u : Fin m → V)
    (hu : StrictMono (h ∘ u)) (hrange : K.vertices ⊆ Set.range u) {i₁ i₂ : Fin (m + 1)}
    (hi : i₁ ≤ i₂) : K.lowerStarPrefix h u hu hrange i₁ ≤ K.lowerStarPrefix h u hu hrange i₂ :=
  fun _ hσ ↦ let ⟨j, hj, hσj⟩ := mem_lowerStarPrefix_iff.mp hσ
    mem_lowerStarPrefix_iff.mpr ⟨j, lt_of_lt_of_le hj hi, hσj⟩

/-- Sorted vertex-prefix upper-star precomplex `K_i^+ = ⋃_{j < i} K.upperStar h (u j)`. -/
@[expose] def upperStarPrefix (K : PreAbstractSimplicialComplex V) (h : V → α) (u : Fin m → V)
    (hu : StrictAnti (h ∘ u)) (hrange : K.vertices ⊆ Set.range u) (i : Fin (m + 1)) :
    PreAbstractSimplicialComplex V where
  faces := ⋃ (j : Fin m) (_ : j.val < i.val), K.upperStar h (u j)
  isRelLowerSet_faces :=
    (K.lowerStarPrefix (OrderDual.toDual ∘ h) u hu hrange i).isRelLowerSet_faces

/-- Order duality identifying `upperStarPrefix K h u hu hrange i` with
`lowerStarPrefix K (OrderDual.toDual ∘ h) u hu hrange i`. -/
theorem upperStarPrefix_eq_lowerStarPrefix_toDual (K : PreAbstractSimplicialComplex V)
    (h : V → α) (u : Fin m → V) (hu : StrictAnti (h ∘ u)) (hrange : K.vertices ⊆ Set.range u)
    (i : Fin (m + 1)) :
    K.upperStarPrefix h u hu hrange i =
      K.lowerStarPrefix (OrderDual.toDual ∘ h) u hu hrange i := rfl

/-- Membership characterization for `PreAbstractSimplicialComplex.upperStarPrefix`. -/
lemma mem_upperStarPrefix_iff {K : PreAbstractSimplicialComplex V} {h : V → α}
    {u : Fin m → V} {hu : StrictAnti (h ∘ u)} {hrange : K.vertices ⊆ Set.range u}
    {i : Fin (m + 1)} {σ : Finset V} :
    σ ∈ K.upperStarPrefix h u hu hrange i ↔
      ∃ j : Fin m, j.val < i.val ∧ σ ∈ K.upperStar h (u j) := by
  change σ ∈ (⋃ (j : Fin m) (_ : j.val < i.val), K.upperStar h (u j)) ↔ _
  simp only [Set.mem_iUnion, exists_prop]

/-- Vertex-prefix characterization of `PreAbstractSimplicialComplex.upperStarPrefix`. -/
theorem mem_upperStarPrefix_iff_forall {K : PreAbstractSimplicialComplex V} {h : V → α}
    {u : Fin m → V} {hu : StrictAnti (h ∘ u)} {hrange : K.vertices ⊆ Set.range u}
    {i : Fin (m + 1)} {σ : Finset V} :
    σ ∈ K.upperStarPrefix h u hu hrange i ↔
      σ ∈ K.faces ∧ ∀ v ∈ σ, ∃ j : Fin m, j.val < i.val ∧ u j = v := by
  rw [upperStarPrefix_eq_lowerStarPrefix_toDual]
  exact mem_lowerStarPrefix_iff_forall

/-- At index `0`, `upperStarPrefix` is the void precomplex `⊥`. -/
@[simp] theorem upperStarPrefix_zero (K : PreAbstractSimplicialComplex V) (h : V → α)
    (u : Fin m → V) (hu : StrictAnti (h ∘ u)) (hrange : K.vertices ⊆ Set.range u) :
    K.upperStarPrefix h u hu hrange 0 = ⊥ :=
  K.lowerStarPrefix_zero (OrderDual.toDual ∘ h) u hu hrange

/-- At `Fin.last m`, `upperStarPrefix` recovers `K`. -/
@[simp] theorem upperStarPrefix_last (K : PreAbstractSimplicialComplex V) (h : V → α)
    (u : Fin m → V) (hu : StrictAnti (h ∘ u)) (hrange : K.vertices ⊆ Set.range u) :
    K.upperStarPrefix h u hu hrange (Fin.last m) = K :=
  K.lowerStarPrefix_last (OrderDual.toDual ∘ h) u hu hrange

/-- Monotonicity of `PreAbstractSimplicialComplex.upperStarPrefix` in `i : Fin (m + 1)`. -/
theorem upperStarPrefix_mono (K : PreAbstractSimplicialComplex V) (h : V → α) (u : Fin m → V)
    (hu : StrictAnti (h ∘ u)) (hrange : K.vertices ⊆ Set.range u) {i₁ i₂ : Fin (m + 1)}
    (hi : i₁ ≤ i₂) : K.upperStarPrefix h u hu hrange i₁ ≤ K.upperStarPrefix h u hu hrange i₂ :=
  K.lowerStarPrefix_mono (OrderDual.toDual ∘ h) u hu hrange hi

end SortedPrefixFiltrations

/-! ### 5. Concrete three-vertex triangle benchmark on `Fin 3` -/

section TriangleBenchmark

private lemma mem_top_iff_nonempty {V : Type*} {σ : Finset V} :
    σ ∈ (⊤ : PreAbstractSimplicialComplex V) ↔ σ.Nonempty := Iff.rfl

private lemma lowerStar_top_finThree_eq (u : Fin 3) :
    (⊤ : PreAbstractSimplicialComplex (Fin 3)).lowerStar (fun v : Fin 3 ↦ (v.val : ℝ)) u =
      ↑((Finset.univ : Finset (Finset (Fin 3))).filter
        (fun τ ↦ τ.Nonempty ∧ u ∈ τ ∧ ∀ v ∈ τ, v ≤ u)) := by
  ext σ
  simp [mem_lowerStar_iff, mem_top_iff_nonempty]

private lemma simplex_singleton_eq_ofVertex {V : Type*} (v : V) :
    simplex ({v} : Finset V) = ofVertex v :=
  PreAbstractSimplicialComplex.ext (by rw [faces_simplex_singleton, ofVertex_faces])

private lemma prefix_top_eq_simplex {α : Type*} [LinearOrder α] (h : Fin 3 → α)
    (u : Fin 3 → Fin 3) (hu : StrictMono (h ∘ u))
    (hrange : (⊤ : PreAbstractSimplicialComplex (Fin 3)).vertices ⊆ Set.range u) (i : Fin 4) :
    (⊤ : PreAbstractSimplicialComplex (Fin 3)).lowerStarPrefix h u hu hrange i =
      simplex (((Finset.univ : Finset (Fin 3)).filter (fun j ↦ j.val < i.val)).image u) := by
  refine SetLike.ext fun σ ↦ ?_
  rw [mem_lowerStarPrefix_iff_forall, mem_simplex]
  exact and_congr_right'
    ⟨fun hv v hvσ ↦ by
        obtain ⟨j, hj, rfl⟩ := hv v hvσ
        exact Finset.mem_image.mpr ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj⟩, rfl⟩,
      fun hsub v hvσ ↦ by
        obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp (hsub hvσ)
        exact ⟨j, (Finset.mem_filter.mp hj).2, rfl⟩⟩

/-- On `⊤ : PreAbstractSimplicialComplex (Fin 3)` with heights `0 < 1 < 2`, the lower stars of
`0, 1, 2` are `{{0}}`, `{{1}, {0, 1}}`, and `{{2}, {0, 2}, {1, 2}, {0, 1, 2}}`. -/
theorem lowerStar_top_finThree :
    let K := (⊤ : PreAbstractSimplicialComplex (Fin 3))
    let h := fun v : Fin 3 ↦ (v.val : ℝ)
    K.lowerStar h 0 = {({0} : Finset (Fin 3))} ∧
      K.lowerStar h 1 = {({1} : Finset (Fin 3)), {0, 1}} ∧
      K.lowerStar h 2 = {({2} : Finset (Fin 3)), {0, 2}, {1, 2}, {0, 1, 2}} := by
  refine ⟨?_, ?_, ?_⟩
  · rw [lowerStar_top_finThree_eq 0, ← Finset.coe_singleton]
    exact congrArg (fun S : Finset (Finset (Fin 3)) ↦ (S : Set (Finset (Fin 3)))) (by decide)
  · rw [lowerStar_top_finThree_eq 1]
    exact (congrArg (fun S : Finset (Finset (Fin 3)) ↦ (S : Set (Finset (Fin 3))))
      (by decide : _ = ({({1} : Finset (Fin 3)), {0, 1}} : Finset (Finset (Fin 3))))).trans
      (by ext x; simp)
  · rw [lowerStar_top_finThree_eq 2]
    exact (congrArg (fun S : Finset (Finset (Fin 3)) ↦ (S : Set (Finset (Fin 3))))
      (by decide : _ = ({({2} : Finset (Fin 3)), {0, 2}, {1, 2}, {0, 1, 2}} :
        Finset (Finset (Fin 3))))).trans (by ext x; simp)

/-- Concrete non-vacuity check on `⊤ : PreAbstractSimplicialComplex (Fin 3)` with heights
`0 < 1 < 2`: `lowerStarPrefix` gives `⊥ < ofVertex 0 < simplex {0, 1} < ⊤` and `upperStarPrefix`
under `Fin.rev` gives `⊥`, `ofVertex 2`, `simplex {1, 2}`, and `⊤`. -/
theorem starPrefix_top_finThree :
    ∃ (hu : StrictMono ((fun v : Fin 3 ↦ (v.val : ℝ)) ∘ id))
      (hrange : (⊤ : PreAbstractSimplicialComplex (Fin 3)).vertices ⊆ Set.range id)
      (hu' : StrictAnti ((fun v : Fin 3 ↦ (v.val : ℝ)) ∘ Fin.rev))
      (hrange' : (⊤ : PreAbstractSimplicialComplex (Fin 3)).vertices ⊆ Set.range Fin.rev),
      let K := (⊤ : PreAbstractSimplicialComplex (Fin 3))
      let h := fun v : Fin 3 ↦ (v.val : ℝ)
      K.lowerStarPrefix h id hu hrange 0 = ⊥ ∧
        K.lowerStarPrefix h id hu hrange 1 = ofVertex 0 ∧
        K.lowerStarPrefix h id hu hrange 2 = simplex {0, 1} ∧
        K.lowerStarPrefix h id hu hrange (Fin.last 3) = ⊤ ∧
        K.lowerStarPrefix h id hu hrange 0 < K.lowerStarPrefix h id hu hrange 1 ∧
        K.lowerStarPrefix h id hu hrange 1 < K.lowerStarPrefix h id hu hrange 2 ∧
        K.lowerStarPrefix h id hu hrange 2 < K.lowerStarPrefix h id hu hrange (Fin.last 3) ∧
        K.upperStarPrefix h Fin.rev hu' hrange' 0 = ⊥ ∧
        K.upperStarPrefix h Fin.rev hu' hrange' 1 = ofVertex 2 ∧
        K.upperStarPrefix h Fin.rev hu' hrange' 2 = simplex {1, 2} ∧
        K.upperStarPrefix h Fin.rev hu' hrange' (Fin.last 3) = ⊤ := by
  -- Step 1: Verify strict monotonicity/antitonicity and vertex coverage for `id` and `Fin.rev`.
  have hu : StrictMono ((fun v : Fin 3 ↦ (v.val : ℝ)) ∘ id) := fun _ _ hlt ↦ Nat.cast_lt.mpr hlt
  have hrange : (⊤ : PreAbstractSimplicialComplex (Fin 3)).vertices ⊆ Set.range id :=
    fun v _ ↦ ⟨v, rfl⟩
  have hu' : StrictAnti ((fun v : Fin 3 ↦ (v.val : ℝ)) ∘ Fin.rev) :=
    fun _ _ hlt ↦ Nat.cast_lt.mpr (Fin.rev_lt_rev.mpr hlt)
  have hrange' : (⊤ : PreAbstractSimplicialComplex (Fin 3)).vertices ⊆ Set.range Fin.rev :=
    fun v _ ↦ ⟨v.rev, Fin.rev_rev v⟩
  refine ⟨hu, hrange, hu', hrange', ?_⟩
  let K := (⊤ : PreAbstractSimplicialComplex (Fin 3))
  let h := fun v : Fin 3 ↦ (v.val : ℝ)
  -- Step 2: Identify the four lower-star prefix stages and their strict inclusions.
  have h0 := K.lowerStarPrefix_zero h id hu hrange
  have h1 : K.lowerStarPrefix h id hu hrange 1 = ofVertex 0 := by
    rw [prefix_top_eq_simplex h id hu hrange 1,
      (by decide : ((Finset.univ : Finset (Fin 3)).filter
        (fun j ↦ j.val < (1 : Fin 4).val)).image id = {0}), simplex_singleton_eq_ofVertex]
  have h2 : K.lowerStarPrefix h id hu hrange 2 = simplex {0, 1} :=
    (prefix_top_eq_simplex h id hu hrange 2).trans (congrArg simplex (by decide))
  have h3 := K.lowerStarPrefix_last h id hu hrange
  -- Step 3: Assemble the lower-star strict chain and evaluate the dual upper-star prefix stages.
  refine ⟨h0, h1, h2, h3, ?_, ?_, ?_, K.upperStarPrefix_zero h Fin.rev hu' hrange', ?_, ?_,
    K.upperStarPrefix_last h Fin.rev hu' hrange'⟩
  · exact lt_of_le_of_ne (K.lowerStarPrefix_mono h id hu hrange (by decide)) fun habs ↦
      ((habs.symm.trans h0) ▸ (h1 ▸ mem_ofVertex_iff.mpr rfl) : ({0} : Finset (Fin 3)) ∈ ⊥)
  · refine lt_of_le_of_ne (K.lowerStarPrefix_mono h id hu hrange (by decide)) fun habs ↦ ?_
    have hmem : ({0, 1} : Finset (Fin 3)) ∈ ofVertex 0 :=
      (h1.symm.trans habs).trans h2 ▸ mem_simplex.mpr ⟨⟨0, by simp⟩, Finset.Subset.rfl⟩
    exact (by decide : ({0, 1} : Finset (Fin 3)) ≠ {0}) (mem_ofVertex_iff.mp hmem)
  · refine lt_of_le_of_ne (K.lowerStarPrefix_mono h id hu hrange (by decide)) fun habs ↦ ?_
    have htop : ({0, 1, 2} : Finset (Fin 3)) ∈ K := mem_top_iff_nonempty.mpr ⟨0, by simp⟩
    have hmem : ({0, 1, 2} : Finset (Fin 3)) ∈ simplex {0, 1} :=
      (h2.symm.trans habs).trans h3 ▸ htop
    exact (by decide : ¬ ({0, 1, 2} : Finset (Fin 3)) ⊆ {0, 1}) (mem_simplex.mp hmem).2
  · rw [upperStarPrefix_eq_lowerStarPrefix_toDual,
      prefix_top_eq_simplex (OrderDual.toDual ∘ h) Fin.rev hu' hrange' 1,
      (by decide : ((Finset.univ : Finset (Fin 3)).filter
        (fun j ↦ j.val < (1 : Fin 4).val)).image Fin.rev = {2}), simplex_singleton_eq_ofVertex]
  · rw [upperStarPrefix_eq_lowerStarPrefix_toDual,
      prefix_top_eq_simplex (OrderDual.toDual ∘ h) Fin.rev hu' hrange' 2]
    exact congrArg simplex (by decide)

end TriangleBenchmark

end PreAbstractSimplicialComplex

end
