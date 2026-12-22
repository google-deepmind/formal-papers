module

public import PaperLib.Combinatorics.SimpleGraph.Degeneracy
public import PaperLib.Combinatorics.StructuralDecomposition.Treedepth

import PaperLib.Combinatorics.LabeledTree.RootedForest
import Mathlib.Data.Fintype.BigOperators

/-!
# Tree Orders, Tree Embeddings, and Treedepth–Degeneracy Bridges

This module develops tree orders (`SimpleGraph.TreeOrder`) and tree embeddings
(`SimpleGraph.IsTreeEmbedding`) on simple graphs, establishes their equivalence on finite vertex
types with the canonical rooted-forest treedepth predicate `SimpleGraph.HasTreedepthLe` and
`SimpleGraph.treedepth` of `PaperLib.Combinatorics.StructuralDecomposition.Treedepth`, derives
functoriality and active-vertex extension lemmas, and proves that treedepth bounds graph
degeneracy (`HasTreedepthLe.isSubgraphDegenerate_sub_one`, `degeneracy_le_treedepth`).

## Main declarations

- `SimpleGraph.TreeOrder`, `SimpleGraph.TreeOrder.IsRoot`, `SimpleGraph.TreeOrder.IsLeaf`,
  `SimpleGraph.TreeOrder.strictAncestors`, `SimpleGraph.TreeOrder.closedAncestors`,
  `SimpleGraph.TreeOrder.ancestors`, `SimpleGraph.TreeOrder.level`, `SimpleGraph.TreeOrder.depth`,
  `SimpleGraph.TreeOrder.maxLevel`, `SimpleGraph.TreeOrder.comap`,
  `SimpleGraph.TreeOrder.extendByDiscrete`, `SimpleGraph.TreeOrder.discrete`,
  `SimpleGraph.TreeOrder.ofLinearOrder`, `SimpleGraph.TreeOrder.ofEquivFin`
- `SimpleGraph.IsTreeEmbedding`, `SimpleGraph.IsTreeEmbedding.have_common_ancestor_of_walk`,
  `SimpleGraph.IsTreeEmbedding.eq_of_walk_of_level_eq`
- `SimpleGraph.hasTreedepthLe_iff_exists_treeOrder`,
  `SimpleGraph.hasTreedepthLe_iff_exists_treeOrder_depth_le`,
  `SimpleGraph.HasTreedepthLe.of_hom_injective`, `SimpleGraph.HasTreedepthLe.comap`,
  `SimpleGraph.HasTreedepthLe.induce`, `SimpleGraph.HasTreedepthLe.of_induce_of_adj_mem`,
  `SimpleGraph.treedepth_comap_le`, `SimpleGraph.treedepth_le_max_one_of_induce_of_adj_mem`,
  `SimpleGraph.treedepth_le_of_induce_of_adj_mem`
- `SimpleGraph.IsTreeEmbedding.isSubgraphDegenerate_sub_one`,
  `SimpleGraph.HasTreedepthLe.isSubgraphDegenerate_sub_one`,
  `SimpleGraph.HasTreedepthLe.isSubgraphDegenerate`,
  `SimpleGraph.HasTreedepthLe.isDegenerate`,
  `SimpleGraph.HasTreedepthLe.card_edgeFinset_le_sub_one_mul`,
  `SimpleGraph.HasTreedepthLe.card_edgeFinset_le`, `SimpleGraph.degeneracy_le_treedepth`

## References

* Samuel Humeau, Mamadou Moustapha Kanté, Daniel Mock, Timothé Picavet, Alexandre Vigny,
  *Testing H-freeness on sparse graphs, the case of bounded expansion*, arXiv:2511.10230 (2025)
  (source licensed under CC BY 4.0).
-/

public section

open scoped Finset

namespace SimpleGraph

/-! ### Tree Orders -/

section TreeOrder

variable {V W : Type*}

/-- A *tree order* on `V` is a partial order such that for every element `v : V`, the principal
down-set `{u : V | u ≤_T v}` is totally ordered. -/
structure TreeOrder (V : Type*) extends PartialOrder V where
  /-- Any two elements below a common element `v` are comparable. -/
  le_total_of_le : ∀ ⦃u w v : V⦄, le u v → le w v → le u w ∨ le w u

namespace TreeOrder

/-- Two tree orders on `V` are equal if and only if their order relations `le` agree. -/
@[ext]
theorem ext {T₁ T₂ : TreeOrder V} (h : ∀ u v : V, T₁.le u v ↔ T₂.le u v) : T₁ = T₂ := by
  cases T₁; cases T₂; congr
  exact PartialOrder.ext h

/-- Characterization of the strict relation `T.lt` in terms of `T.le`. -/
theorem lt_iff_le_not_le (T : TreeOrder V) {u v : V} :
    T.lt u v ↔ T.le u v ∧ ¬T.le v u :=
  T.toPartialOrder.lt_iff_le_not_ge u v

/-- A vertex `v` is a *root* of a tree order `T` if it is `≤_T`-minimal. -/
def IsRoot (T : TreeOrder V) (v : V) : Prop :=
  ∀ ⦃u : V⦄, T.le u v → u = v

/-- Definitional expansion of `TreeOrder.IsRoot`. -/
theorem isRoot_def (T : TreeOrder V) (v : V) :
    T.IsRoot v = ∀ ⦃u : V⦄, T.le u v → u = v := by rfl

/-- Logical characterization of `TreeOrder.IsRoot`. -/
@[simp, grind =]
theorem isRoot_iff {T : TreeOrder V} {v : V} :
    T.IsRoot v ↔ ∀ ⦃u : V⦄, T.le u v → u = v := Iff.rfl

/-- A vertex `v` is a *leaf* of a tree order `T` if it is `≤_T`-maximal. -/
def IsLeaf (T : TreeOrder V) (v : V) : Prop :=
  ∀ ⦃u : V⦄, T.le v u → u = v

/-- Definitional expansion of `TreeOrder.IsLeaf`. -/
theorem isLeaf_def (T : TreeOrder V) (v : V) :
    T.IsLeaf v = ∀ ⦃u : V⦄, T.le v u → u = v := by rfl

/-- Logical characterization of `TreeOrder.IsLeaf`. -/
@[simp, grind =]
theorem isLeaf_iff {T : TreeOrder V} {v : V} :
    T.IsLeaf v ↔ ∀ ⦃u : V⦄, T.le v u → u = v := Iff.rfl

/-- The set of strict ancestors `{u : V | T.le u v ∧ u ≠ v}` of `v` in `T`. -/
def strictAncestors (T : TreeOrder V) (v : V) : Set V :=
  {u : V | T.le u v ∧ u ≠ v}

/-- Definitional expansion of `TreeOrder.strictAncestors`. -/
theorem strictAncestors_def (T : TreeOrder V) (v : V) :
    T.strictAncestors v = {u : V | T.le u v ∧ u ≠ v} := by rfl

/-- Membership characterization of `TreeOrder.strictAncestors`. -/
@[simp, grind =]
theorem mem_strictAncestors {T : TreeOrder V} {u v : V} :
    u ∈ T.strictAncestors v ↔ T.le u v ∧ u ≠ v := Iff.rfl

/-- The principal down-set `{u : V | T.le u v}` of `v` in `T`. -/
def closedAncestors (T : TreeOrder V) (v : V) : Set V :=
  {u : V | T.le u v}

/-- Definitional expansion of `TreeOrder.closedAncestors`. -/
theorem closedAncestors_def (T : TreeOrder V) (v : V) :
    T.closedAncestors v = {u : V | T.le u v} := by rfl

/-- Membership characterization of `TreeOrder.closedAncestors`. -/
@[simp, grind =]
theorem mem_closedAncestors {T : TreeOrder V} {u v : V} :
    u ∈ T.closedAncestors v ↔ T.le u v := Iff.rfl

/-- Every vertex belongs to its own `closedAncestors` set. -/
theorem mem_closedAncestors_self (T : TreeOrder V) (v : V) : v ∈ T.closedAncestors v :=
  T.le_refl v

/-- `closedAncestors v` equals `insert v (T.strictAncestors v)`. -/
theorem closedAncestors_eq_insert_strictAncestors (T : TreeOrder V) (v : V) :
    T.closedAncestors v = insert v (T.strictAncestors v) := by
  ext u
  simp only [mem_closedAncestors, Set.mem_insert_iff, mem_strictAncestors]
  exact ⟨fun huv ↦ (eq_or_ne u v).imp_right fun hne ↦ ⟨huv, hne⟩,
    fun h ↦ h.elim (fun h ↦ h ▸ T.le_refl v) And.left⟩

/-- No vertex belongs to its own `strictAncestors` set. -/
theorem not_mem_strictAncestors_self (T : TreeOrder V) (v : V) :
    v ∉ T.strictAncestors v := by
  simp

/-- If `u ≤_T v`, then every strict ancestor of `u` is a strict ancestor of `v`. -/
theorem strictAncestors_subset_of_le (T : TreeOrder V) {u v : V} (huv : T.le u v) :
    T.strictAncestors u ⊆ T.strictAncestors v := by
  intro w hw
  rw [mem_strictAncestors] at hw ⊢
  refine ⟨T.le_trans w u v hw.1 huv, ?_⟩
  rintro rfl
  exact hw.2 (T.le_antisymm w u hw.1 huv)

/-- If `u ≤_T v`, then `T.closedAncestors u ⊆ T.closedAncestors v`. -/
theorem closedAncestors_subset_of_le (T : TreeOrder V) {u v : V} (huv : T.le u v) :
    T.closedAncestors u ⊆ T.closedAncestors v :=
  fun _ hw ↦ T.le_trans _ u v hw huv

/-- If `u <_T v`, then `T.strictAncestors u ⊂ T.strictAncestors v`. -/
theorem strictAncestors_ssubset_of_lt (T : TreeOrder V) {u v : V} (huv : T.le u v) (hne : u ≠ v) :
    T.strictAncestors u ⊂ T.strictAncestors v := by
  refine ⟨T.strictAncestors_subset_of_le huv, fun hsub ↦ ?_⟩
  exact T.not_mem_strictAncestors_self u (hsub ⟨huv, hne⟩)

/-- The finset of strict ancestors of `v` in a finite tree order `T`. -/
noncomputable def ancestors [Fintype V] (T : TreeOrder V) (v : V) : Finset V := by
  classical
  exact Finset.univ.filter fun u ↦ T.le u v ∧ u ≠ v

/-- Characterization of `TreeOrder.ancestors` as a `Finset.filter`. -/
theorem ancestors_eq_filter [Fintype V] (T : TreeOrder V) (v : V)
    [DecidablePred fun u ↦ T.le u v ∧ u ≠ v] :
    T.ancestors v = Finset.univ.filter fun u ↦ T.le u v ∧ u ≠ v := by
  ext u
  classical
  simp [ancestors]

/-- Membership characterization of `TreeOrder.ancestors`. -/
@[simp, grind =]
theorem mem_ancestors [Fintype V] {T : TreeOrder V} {u v : V} :
    u ∈ T.ancestors v ↔ T.le u v ∧ u ≠ v := by
  classical
  simp [ancestors]

/-- Coercion of `T.ancestors v` to `Set V` equals `T.strictAncestors v`. -/
theorem coe_ancestors [Fintype V] (T : TreeOrder V) (v : V) :
    (T.ancestors v : Set V) = T.strictAncestors v := by
  ext u
  simp

/-- No vertex is a strict ancestor of itself. -/
theorem not_mem_ancestors_self [Fintype V] (T : TreeOrder V) (v : V) :
    v ∉ T.ancestors v := by
  simp

/-- If `u ≤_T v`, then every strict ancestor of `u` is a strict ancestor of `v`. -/
theorem ancestors_subset_of_le [Fintype V] (T : TreeOrder V) {u v : V} (huv : T.le u v) :
    T.ancestors u ⊆ T.ancestors v := by
  intro w hw
  rw [mem_ancestors] at hw ⊢
  exact ⟨T.le_trans w u v hw.1 huv, fun h ↦ hw.2 (T.le_antisymm w u hw.1 (h ▸ huv))⟩

/-- If `u <_T v`, then `T.ancestors u ⊂ T.ancestors v`. -/
theorem ancestors_ssubset_of_lt [Fintype V] (T : TreeOrder V) {u v : V} (huv : T.le u v)
    (hne : u ≠ v) : T.ancestors u ⊂ T.ancestors v := by
  rw [Finset.ssubset_iff_of_subset (T.ancestors_subset_of_le huv)]
  exact ⟨u, mem_ancestors.mpr ⟨huv, hne⟩, T.not_mem_ancestors_self u⟩

/-- The *level* of a vertex `v` in a finite tree order `T`: the number of strict ancestors of `v`
(roots have level `0`). -/
noncomputable def level [Fintype V] (T : TreeOrder V) (v : V) : ℕ :=
  (T.ancestors v).card

/-- Definitional expansion of `TreeOrder.level`. -/
theorem level_def [Fintype V] (T : TreeOrder V) (v : V) :
    T.level v = (T.ancestors v).card := by rfl

/-- On finite vertex types, `T.level v + 1 = (T.closedAncestors v).ncard`. -/
theorem level_add_one_eq_ncard_closedAncestors [Fintype V] (T : TreeOrder V) (v : V) :
    T.level v + 1 = (T.closedAncestors v).ncard := by
  rw [closedAncestors_eq_insert_strictAncestors, ← coe_ancestors,
    Set.ncard_insert_of_notMem (by simp), Set.ncard_coe_finset, level_def]

/-- Roots are precisely the vertices of level zero. -/
@[simp]
theorem level_eq_zero_iff_isRoot [Fintype V] (T : TreeOrder V) (v : V) :
    T.level v = 0 ↔ T.IsRoot v := by
  simp only [level, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem, mem_ancestors,
    not_and, not_ne_iff, isRoot_iff]

/-- If `u ≤_T v`, then `T.level u ≤ T.level v`. -/
theorem level_le_of_le [Fintype V] (T : TreeOrder V) {u v : V} (huv : T.le u v) :
    T.level u ≤ T.level v :=
  Finset.card_le_card (T.ancestors_subset_of_le huv)

/-- If `u <_T v`, then `T.level u < T.level v`. -/
theorem level_lt_of_lt [Fintype V] (T : TreeOrder V) {u v : V} (huv : T.le u v) (hne : u ≠ v) :
    T.level u < T.level v :=
  Finset.card_lt_card (T.ancestors_ssubset_of_lt huv hne)

/-- The level of any vertex is strictly less than `Fintype.card V`. -/
theorem level_lt_card [Fintype V] (T : TreeOrder V) (v : V) :
    T.level v < Fintype.card V := by
  rw [level, ← Finset.card_univ]
  refine Finset.card_lt_card ?_
  rw [Finset.ssubset_iff_of_subset (Finset.subset_univ _)]
  exact ⟨v, Finset.mem_univ v, T.not_mem_ancestors_self v⟩

/-- If `u₁ ≤_T v`, `u₂ ≤_T v`, and `T.level u₁ ≤ T.level u₂`, then `u₁ ≤_T u₂`. -/
theorem le_of_le_of_le_of_level_le [Fintype V] (T : TreeOrder V) {u₁ u₂ v : V}
    (hu₁ : T.le u₁ v) (hu₂ : T.le u₂ v) (hlev : T.level u₁ ≤ T.level u₂) : T.le u₁ u₂ := by
  rcases T.le_total_of_le hu₁ hu₂ with h12 | h21
  · exact h12
  · by_cases heq : u₂ = u₁
    · exact heq ▸ T.le_refl u₁
    · exact absurd (T.level_lt_of_lt h21 heq) (not_lt_of_ge hlev)

/-- A vertex `v` in a tree order has at most one `≤_T`-ancestor at any given level. -/
theorem eq_of_le_of_le_of_level_eq [Fintype V] (T : TreeOrder V) {u₁ u₂ v : V}
    (hu₁ : T.le u₁ v) (hu₂ : T.le u₂ v) (hlev : T.level u₁ = T.level u₂) : u₁ = u₂ :=
  T.le_antisymm u₁ u₂
    (T.le_of_le_of_le_of_level_le hu₁ hu₂ hlev.le)
    (T.le_of_le_of_le_of_level_le hu₂ hu₁ hlev.ge)

/-- If `u₁ ≤_T v`, `u₂ ≤_T v`, and `T.level u₁ < T.level u₂`, then `u₁ <_T u₂`. -/
theorem lt_of_le_of_le_of_level_lt [Fintype V] (T : TreeOrder V) {u₁ u₂ v : V}
    (hu₁ : T.le u₁ v) (hu₂ : T.le u₂ v) (hlev : T.level u₁ < T.level u₂) :
    T.le u₁ u₂ ∧ u₁ ≠ u₂ :=
  ⟨T.le_of_le_of_le_of_level_le hu₁ hu₂ hlev.le, fun h ↦ hlev.ne (by rw [h])⟩

/-- The *depth* of a finite tree order `T`: the maximum number of elements in a principal
down-set `max_{v ∈ V} (level(v) + 1)` (so `⊥` on a nonempty set has depth `1`). -/
noncomputable def depth [Fintype V] (T : TreeOrder V) : ℕ :=
  Finset.univ.sup fun v ↦ T.level v + 1

/-- Definitional expansion of `TreeOrder.depth`. -/
theorem depth_def [Fintype V] (T : TreeOrder V) :
    T.depth = Finset.univ.sup fun v ↦ T.level v + 1 := by rfl

/-- The maximum `0`-indexed level of a vertex in `T`. -/
noncomputable def maxLevel [Fintype V] (T : TreeOrder V) : ℕ :=
  Finset.univ.sup fun v ↦ T.level v

/-- Definitional expansion of `TreeOrder.maxLevel`. -/
theorem maxLevel_def [Fintype V] (T : TreeOrder V) :
    T.maxLevel = Finset.univ.sup fun v ↦ T.level v := by rfl

/-- Every vertex satisfies `T.level v < T.depth`. -/
theorem level_lt_depth [Fintype V] (T : TreeOrder V) (v : V) : T.level v < T.depth :=
  Nat.lt_of_add_one_le (Finset.le_sup (f := fun u ↦ T.level u + 1) (Finset.mem_univ v))

/-- Every vertex satisfies `T.level v ≤ T.maxLevel`. -/
theorem level_le_maxLevel [Fintype V] (T : TreeOrder V) (v : V) : T.level v ≤ T.maxLevel :=
  Finset.le_sup (f := fun u ↦ T.level u) (Finset.mem_univ v)

/-- `T.maxLevel ≤ T.depth`. -/
theorem maxLevel_le_depth [Fintype V] (T : TreeOrder V) : T.maxLevel ≤ T.depth :=
  Finset.sup_mono_fun fun _ _ ↦ Nat.le_succ _

/-- The depth of any tree order on `V` is at most `Fintype.card V`. -/
theorem depth_le_card [Fintype V] (T : TreeOrder V) : T.depth ≤ Fintype.card V :=
  Finset.sup_le fun v _ ↦ T.level_lt_card v

/-- `T.depth = 0` if and only if `V` is empty. -/
@[simp]
theorem depth_eq_zero_iff_isEmpty [Fintype V] (T : TreeOrder V) :
    T.depth = 0 ↔ IsEmpty V := by
  simp [depth, isEmpty_iff]

/-- On a nonempty vertex type `V`, `0 < T.depth`. -/
theorem depth_pos [Fintype V] [Nonempty V] (T : TreeOrder V) : 0 < T.depth :=
  Nat.pos_of_ne_zero (by simp)

/-- Pullback (restriction) of a tree order `T` on `V` along an embedding `f : W ↪ V`. -/
def comap (T : TreeOrder V) (f : W ↪ V) : TreeOrder W where
  le w₁ w₂ := T.le (f w₁) (f w₂)
  lt w₁ w₂ := T.lt (f w₁) (f w₂)
  le_refl w := T.le_refl (f w)
  le_trans _ _ _ h₁₂ h₂₃ := T.le_trans _ _ _ h₁₂ h₂₃
  lt_iff_le_not_ge _ _ := T.lt_iff_le_not_le
  le_antisymm _ _ h₁₂ h₂₁ := f.injective (T.le_antisymm _ _ h₁₂ h₂₁)
  le_total_of_le _ _ _ hu hw := T.le_total_of_le hu hw

/-- Characterization of `(T.comap f).le`. -/
@[simp]
theorem comap_le (T : TreeOrder V) (f : W ↪ V) {w₁ w₂ : W} :
    (T.comap f).le w₁ w₂ ↔ T.le (f w₁) (f w₂) := Iff.rfl

/-- Pulling back a tree order along `f : W ↪ V` embeds `closedAncestors` into those of `T`. -/
theorem image_closedAncestors_comap_subset (T : TreeOrder V) (f : W ↪ V) (w : W) :
    f '' (T.comap f).closedAncestors w ⊆ T.closedAncestors (f w) := by
  rintro _ ⟨u, hu, rfl⟩
  exact hu

/-- Pulling back a tree order along `f : W ↪ V` preserves finiteness and bounds `closedAncestors`
cardinality. -/
theorem closedAncestors_comap_finite_and_ncard_le (T : TreeOrder V) (f : W ↪ V) (w : W)
    (hfin : (T.closedAncestors (f w)).Finite) :
    ((T.comap f).closedAncestors w).Finite ∧
      ((T.comap f).closedAncestors w).ncard ≤ (T.closedAncestors (f w)).ncard := by
  have himgFin : (f '' (T.comap f).closedAncestors w).Finite :=
    hfin.subset (T.image_closedAncestors_comap_subset f w)
  have hfinW : ((T.comap f).closedAncestors w).Finite :=
    Set.Finite.of_finite_image himgFin f.injective.injOn
  refine ⟨hfinW, ?_⟩
  rw [← Set.ncard_image_of_injective ((T.comap f).closedAncestors w) f.injective]
  exact Set.ncard_le_ncard (T.image_closedAncestors_comap_subset f w) hfin

/-- Pulling back a tree order along `f : W ↪ V` does not increase the level of any vertex. -/
theorem level_comap_le [Fintype V] [Fintype W] (T : TreeOrder V) (f : W ↪ V) (w : W) :
    (T.comap f).level w ≤ T.level (f w) := by
  refine Finset.card_le_card_of_injOn f (fun u hu ↦ ?_) (fun _ _ _ _ h ↦ f.injective h)
  rw [Finset.mem_coe, mem_ancestors] at hu ⊢
  exact ⟨(T.comap_le f).mp hu.1, fun h ↦ hu.2 (f.injective h)⟩

/-- Pulling back a tree order along `f : W ↪ V` does not increase its depth. -/
theorem depth_comap_le [Fintype V] [Fintype W] (T : TreeOrder V) (f : W ↪ V) :
    (T.comap f).depth ≤ T.depth :=
  Finset.sup_le fun w _ ↦
    (Nat.add_le_add_right (T.level_comap_le f w) 1).trans (T.level_lt_depth (f w))

/-- Extend a tree order `T` on a subset `U : Set V` to `V` by making vertices outside `U`
incomparable to all other vertices (discrete roots of level `0`). -/
def extendByDiscrete (U : Set V) (T : TreeOrder U) : TreeOrder V where
  le u v := u = v ∨ ∃ (hu : u ∈ U) (hv : v ∈ U), T.le ⟨u, hu⟩ ⟨v, hv⟩
  lt u v := (u = v ∨ ∃ (hu : u ∈ U) (hv : v ∈ U), T.le ⟨u, hu⟩ ⟨v, hv⟩) ∧
    ¬(v = u ∨ ∃ (hv : v ∈ U) (hu : u ∈ U), T.le ⟨v, hv⟩ ⟨u, hu⟩)
  le_refl _ := Or.inl rfl
  le_trans u v w huv hvw := by
    rcases huv with rfl | ⟨hu, hv, huv'⟩
    · exact hvw
    · rcases hvw with rfl | ⟨_, hw, hvw'⟩
      · exact Or.inr ⟨hu, hv, huv'⟩
      · exact Or.inr ⟨hu, hw, T.le_trans ⟨u, hu⟩ ⟨v, hv⟩ ⟨w, hw⟩ huv' hvw'⟩
  lt_iff_le_not_ge _ _ := Iff.rfl
  le_antisymm u v huv hvu := by
    rcases huv with rfl | ⟨hu, hv, huv'⟩
    · rfl
    · rcases hvu with rfl | ⟨_, _, hvu'⟩
      · rfl
      · exact congrArg Subtype.val (T.le_antisymm ⟨u, hu⟩ ⟨v, hv⟩ huv' hvu')
  le_total_of_le u w v huv hwv := by
    rcases huv with rfl | ⟨hu, hv, huv'⟩
    · exact Or.inr hwv
    · rcases hwv with rfl | ⟨hw, _, hwv'⟩
      · exact Or.inl (Or.inr ⟨hu, hv, huv'⟩)
      · rcases T.le_total_of_le huv' hwv' with huw | hwu
        · exact Or.inl (Or.inr ⟨hu, hw, huw⟩)
        · exact Or.inr (Or.inr ⟨hw, hu, hwu⟩)

/-- Characterization of `(T.extendByDiscrete U).le`. -/
@[simp]
theorem extendByDiscrete_le (U : Set V) (T : TreeOrder U) {u v : V} :
    (T.extendByDiscrete U).le u v ↔
      u = v ∨ ∃ (hu : u ∈ U) (hv : v ∈ U), T.le ⟨u, hu⟩ ⟨v, hv⟩ := Iff.rfl

/-- Closed ancestors in `T.extendByDiscrete U` for `v ∉ U` form `{v}`. -/
theorem closedAncestors_extendByDiscrete_of_not_mem (U : Set V) (T : TreeOrder U) {v : V}
    (hv : v ∉ U) : (T.extendByDiscrete U).closedAncestors v = {v} := by
  ext u
  rw [mem_closedAncestors, extendByDiscrete_le, Set.mem_singleton_iff]
  exact ⟨fun h ↦ h.elim id fun ⟨_, hvU, _⟩ ↦ False.elim (hv hvU), fun h ↦ Or.inl h⟩

/-- Closed ancestors in `T.extendByDiscrete U` for `v ∈ U` map into `Subtype.val '' ...`. -/
theorem closedAncestors_extendByDiscrete_subset_of_mem (U : Set V) (T : TreeOrder U) {v : V}
    (hv : v ∈ U) :
    (T.extendByDiscrete U).closedAncestors v ⊆
      Subtype.val '' T.closedAncestors ⟨v, hv⟩ := by
  intro u hu
  rw [mem_closedAncestors, extendByDiscrete_le] at hu
  rcases hu with rfl | ⟨huU, hvU, hle⟩
  · exact ⟨⟨u, hv⟩, T.le_refl _, rfl⟩
  · exact ⟨⟨u, huU⟩, hle, rfl⟩

/-- Any vertex `v ∉ U` has no strict ancestors in `T.extendByDiscrete U`. -/
theorem ancestors_extendByDiscrete_of_not_mem [Fintype V] (U : Set V) (T : TreeOrder U)
    {v : V} (hv : v ∉ U) : (T.extendByDiscrete U).ancestors v = ∅ := by
  rw [Finset.eq_empty_iff_forall_notMem]
  intro u hu
  rw [mem_ancestors, extendByDiscrete_le] at hu
  rcases hu with ⟨rfl | ⟨_, hvU, _⟩, hne⟩
  · exact hne rfl
  · exact hv hvU

/-- Any vertex `v ∉ U` has level `0` in `T.extendByDiscrete U`. -/
theorem level_extendByDiscrete_eq_zero_of_not_mem [Fintype V] (U : Set V) (T : TreeOrder U)
    {v : V} (hv : v ∉ U) : (T.extendByDiscrete U).level v = 0 := by
  rw [level_def, ancestors_extendByDiscrete_of_not_mem U T hv, Finset.card_empty]

/-- For `v ∈ U`, the level of `v` in `T.extendByDiscrete U` is at most its level in `T`. -/
theorem level_extendByDiscrete_le_of_mem [Fintype V] (U : Set V) [Fintype U] (T : TreeOrder U)
    {v : V} (hv : v ∈ U) : (T.extendByDiscrete U).level v ≤ T.level ⟨v, hv⟩ := by
  classical
  have hsub : (T.extendByDiscrete U).ancestors v ⊆
      (T.ancestors ⟨v, hv⟩).image (Subtype.val : U → V) := by
    intro u hu
    rw [mem_ancestors, extendByDiscrete_le] at hu
    rcases hu with ⟨rfl | ⟨huU, _, hle⟩, hne⟩
    · exact False.elim (hne rfl)
    · rw [Finset.mem_image]
      refine ⟨⟨u, huU⟩, ?_, rfl⟩
      rw [mem_ancestors]
      exact ⟨hle, fun h ↦ hne (congrArg Subtype.val h)⟩
  calc (T.extendByDiscrete U).level v
      ≤ ((T.ancestors ⟨v, hv⟩).image (Subtype.val : U → V)).card := Finset.card_le_card hsub
    _ ≤ (T.ancestors ⟨v, hv⟩).card := Finset.card_image_le
    _ = T.level ⟨v, hv⟩ := rfl

/-- The depth of `T.extendByDiscrete U` is at most `max T.depth 1`. -/
theorem depth_extendByDiscrete_le [Fintype V] (U : Set V) [Fintype U] (T : TreeOrder U) :
    (T.extendByDiscrete U).depth ≤ max T.depth 1 := by
  refine Finset.sup_le fun v _ ↦ ?_
  by_cases hv : v ∈ U
  · have h1 : (T.extendByDiscrete U).level v + 1 ≤ T.level ⟨v, hv⟩ + 1 :=
      Nat.add_le_add_right (T.level_extendByDiscrete_le_of_mem U hv) 1
    exact (h1.trans (T.level_lt_depth ⟨v, hv⟩)).trans (le_max_left _ _)
  · rw [T.level_extendByDiscrete_eq_zero_of_not_mem U hv, zero_add]
    exact le_max_right _ _

/-- The discrete tree order on `V` (`u ≤ v ↔ u = v`), in which every vertex is a root and leaf of
level `0`. -/
def discrete (V : Type*) : TreeOrder V where
  le u v := u = v
  lt _ _ := False
  le_refl _ := rfl
  le_trans _ _ _ := Eq.trans
  lt_iff_le_not_ge _ _ := ⟨False.elim, fun ⟨h₁, h₂⟩ ↦ h₂ h₁.symm⟩
  le_antisymm _ _ h _ := h
  le_total_of_le _ _ _ hu hw := Or.inl (hu.trans hw.symm)

/-- Characterization of `(discrete V).le`. -/
@[simp]
theorem discrete_le {u v : V} : (discrete V).le u v ↔ u = v := Iff.rfl

/-- In `TreeOrder.discrete V`, the closed ancestors set of `v` is `{v}`. -/
@[simp]
theorem closedAncestors_discrete (v : V) : (discrete V).closedAncestors v = {v} := by
  ext u
  simp [eq_comm]

/-- In `TreeOrder.discrete V`, every vertex has no strict ancestors. -/
@[simp]
theorem ancestors_discrete [Fintype V] (v : V) : (discrete V).ancestors v = ∅ := by
  ext u
  simp only [mem_ancestors, Finset.notMem_empty, iff_false]
  exact fun ⟨h₁, h₂⟩ ↦ h₂ h₁

/-- In `TreeOrder.discrete V`, every vertex has level `0`. -/
@[simp]
theorem level_discrete [Fintype V] (v : V) : (discrete V).level v = 0 := by
  simp [level]

/-- The depth of `TreeOrder.discrete V` is at most `1`. -/
theorem depth_discrete_le_one [Fintype V] : (discrete V).depth ≤ 1 := by
  refine Finset.sup_le fun v _ ↦ ?_
  simp

/-- Any linear order on `V` defines a tree order on `V`. -/
def ofLinearOrder [LinearOrder V] : TreeOrder V where
  toPartialOrder := inferInstance
  le_total_of_le _ _ _ _ _ := le_total _ _

/-- Characterization of `(ofLinearOrder).le`. -/
@[simp]
theorem ofLinearOrder_le [LinearOrder V] {u v : V} :
    (ofLinearOrder (V := V)).le u v ↔ u ≤ v := Iff.rfl

/-- A tree order on `V` induced by an equivalence `e : V ≃ Fin n`. -/
def ofEquivFin {n : ℕ} (e : V ≃ Fin n) : TreeOrder V :=
  (ofLinearOrder (V := Fin n)).comap e.toEmbedding

/-- Characterization of `(ofEquivFin e).le`. -/
@[simp]
theorem ofEquivFin_le {n : ℕ} (e : V ≃ Fin n) {u v : V} :
    (ofEquivFin e).le u v ↔ e u ≤ e v := Iff.rfl

end TreeOrder

end TreeOrder

/-! ### Tree Embeddings and Walk Common-Ancestor Lemma -/

section TreeEmbedding

variable {V W : Type*}

/-- A tree order `T` on `V` is a *tree embedding* (or *treedepth embedding*) of a simple graph `G`
if every pair of adjacent vertices is `≤_T`-comparable. -/
def IsTreeEmbedding (G : SimpleGraph V) (T : TreeOrder V) : Prop :=
  ∀ ⦃u v : V⦄, G.Adj u v → T.le u v ∨ T.le v u

/-- Definitional expansion of `SimpleGraph.IsTreeEmbedding`. -/
theorem isTreeEmbedding_def (G : SimpleGraph V) (T : TreeOrder V) :
    IsTreeEmbedding G T = ∀ ⦃u v : V⦄, G.Adj u v → T.le u v ∨ T.le v u := by rfl

/-- Logical characterization of `SimpleGraph.IsTreeEmbedding`. -/
@[simp, grind =]
theorem isTreeEmbedding_iff {G : SimpleGraph V} {T : TreeOrder V} :
    IsTreeEmbedding G T ↔ ∀ ⦃u v : V⦄, G.Adj u v → T.le u v ∨ T.le v u := Iff.rfl

/-- Passing to a spanning subgraph preserves `SimpleGraph.IsTreeEmbedding`. -/
theorem IsTreeEmbedding.mono {G' G : SimpleGraph V} {T : TreeOrder V}
    (hle : G' ≤ G) (hT : IsTreeEmbedding G T) : IsTreeEmbedding G' T :=
  fun _ _ hadj ↦ hT (hle hadj)

/-- Pulling back along any injective graph homomorphism `f : H →g G` preserves tree embeddings. -/
theorem IsTreeEmbedding.of_hom_injective {G : SimpleGraph V} {H : SimpleGraph W} {T : TreeOrder V}
    (f : H →g G) (hf : Function.Injective f) (hT : IsTreeEmbedding G T) :
    IsTreeEmbedding H (T.comap ⟨f, hf⟩) :=
  fun _ _ hadj ↦ hT (f.map_adj hadj)

/-- Pulling back along an embedding `f : W ↪ V` preserves `SimpleGraph.IsTreeEmbedding`. -/
theorem IsTreeEmbedding.comap {G : SimpleGraph V} {T : TreeOrder V}
    (f : W ↪ V) (hT : IsTreeEmbedding G T) : IsTreeEmbedding (G.comap f) (T.comap f) :=
  fun _ _ hadj ↦ hT hadj

/-- Passing to an induced subgraph preserves `SimpleGraph.IsTreeEmbedding`. -/
theorem IsTreeEmbedding.induce {G : SimpleGraph V} {T : TreeOrder V}
    (s : Set V) (hT : IsTreeEmbedding G T) :
    IsTreeEmbedding (G.induce s) (T.comap (Function.Embedding.subtype _)) :=
  hT.comap (Function.Embedding.subtype _)

/-- Extending a tree embedding of `G.induce U` by discrete roots outside `U` yields a tree
embedding of `G` when every edge of `G` has both endpoints in `U`. -/
theorem IsTreeEmbedding.extendByDiscrete {G : SimpleGraph V} {U : Set V} {T : TreeOrder U}
    (hadj : ∀ ⦃u w : V⦄, G.Adj u w → u ∈ U ∧ w ∈ U) (hT : IsTreeEmbedding (G.induce U) T) :
    IsTreeEmbedding G (T.extendByDiscrete U) := by
  intro u w huw
  obtain ⟨hu, hw⟩ := hadj huw
  rcases hT (show (G.induce U).Adj ⟨u, hu⟩ ⟨w, hw⟩ from huw) with hle | hle
  · exact Or.inl (Or.inr ⟨hu, hw, hle⟩)
  · exact Or.inr (Or.inr ⟨hw, hu, hle⟩)

/-- Every tree order is a tree embedding of the edgeless graph `⊥`. -/
theorem isTreeEmbedding_bot (T : TreeOrder V) : IsTreeEmbedding (⊥ : SimpleGraph V) T :=
  fun _ _ hadj ↦ False.elim hadj

/-- Every linear order on `V` is a tree embedding of any graph `G` on `V`. -/
theorem isTreeEmbedding_ofLinearOrder [LinearOrder V] (G : SimpleGraph V) :
    IsTreeEmbedding G TreeOrder.ofLinearOrder :=
  fun u v _ ↦ le_total u v

/-- The linear tree order induced by `e : V ≃ Fin n` is a tree embedding of any graph `G` on `V`. -/
theorem isTreeEmbedding_ofEquivFin {n : ℕ} (G : SimpleGraph V) (e : V ≃ Fin n) :
    IsTreeEmbedding G (TreeOrder.ofEquivFin e) :=
  fun u v _ ↦ le_total (e u) (e v)

/-- In a finite tree embedding `T` of `G`, if `u` and `v` are adjacent and `T.level u ≤ T.level v`,
then `u ≤_T v`. -/
theorem IsTreeEmbedding.le_of_adj_of_level_le [Fintype V] {G : SimpleGraph V} {T : TreeOrder V}
    (hT : IsTreeEmbedding G T) {u v : V} (hadj : G.Adj u v) (hlev : T.level u ≤ T.level v) :
    T.le u v := by
  rcases hT hadj with huv | hvu
  · exact huv
  · exact absurd (T.level_lt_of_lt hvu hadj.ne.symm) (not_lt_of_ge hlev)

/-- In a finite tree embedding `T` of `G`, adjacent vertices have distinct levels; if
`T.level u ≤ T.level v`, then `T.level u < T.level v`. -/
theorem IsTreeEmbedding.level_lt_of_adj_of_level_le [Fintype V] {G : SimpleGraph V}
    {T : TreeOrder V} (hT : IsTreeEmbedding G T) {u v : V} (hadj : G.Adj u v)
    (hlev : T.level u ≤ T.level v) : T.level u < T.level v :=
  T.level_lt_of_lt (hT.le_of_adj_of_level_le hadj hlev) hadj.ne

/-- **Walk Minimum-Level Common-Ancestor Lemma**: in a finite tree embedding `T` of `G`, if every
vertex on a walk `w : G.Walk x y` has level at least `ℓ`, and `z ≤_T x` has level at most `ℓ`,
then `z ≤_T u` for every vertex `u` on `w`. -/
theorem IsTreeEmbedding.have_common_ancestor_of_walk [Fintype V] {G : SimpleGraph V}
    {T : TreeOrder V} (hT : IsTreeEmbedding G T) {x y z : V} {ℓ : ℕ}
    (w : G.Walk x y) (hsupp : ∀ u ∈ w.support, ℓ ≤ T.level u)
    (hzx : T.le z x) (hzlev : T.level z ≤ ℓ) : ∀ u ∈ w.support, T.le z u := by
  induction w with
  | nil =>
    intro u hu
    simp only [Walk.support_nil, List.mem_singleton] at hu
    exact hu ▸ hzx
  | @cons x x' y hadj w' ih =>
    have hx' : ℓ ≤ T.level x' :=
      hsupp x' (Walk.support_cons hadj w' ▸ List.mem_cons_of_mem x w'.start_mem_support)
    have hzx' : T.le z x' := by
      rcases hT hadj with hxx' | hx'x
      · exact T.le_trans z x x' hzx hxx'
      · exact T.le_of_le_of_le_of_level_le hzx hx'x (hzlev.trans hx')
    intro u hu
    rw [Walk.support_cons, List.mem_cons] at hu
    rcases hu with rfl | hu'
    · exact hzx
    · exact ih (fun v hv ↦ hsupp v (Walk.support_cons hadj w' ▸ List.mem_cons_of_mem x hv))
        hzx' u hu'

/-- If every vertex on a walk `w : G.Walk x y` has level at least `T.level x` and
`T.level y = T.level x`, then `x = y`. -/
theorem IsTreeEmbedding.eq_of_walk_of_level_eq [Fintype V] {G : SimpleGraph V}
    {T : TreeOrder V} (hT : IsTreeEmbedding G T) {x y : V} (w : G.Walk x y)
    (hsupp : ∀ u ∈ w.support, T.level x ≤ T.level u) (hlev : T.level y = T.level x) : x = y := by
  have hxy : T.le x y :=
    hT.have_common_ancestor_of_walk w hsupp (T.le_refl x) le_rfl y w.end_mem_support
  by_contra hne
  exact (T.level_lt_of_lt hxy hne).ne hlev.symm

end TreeEmbedding

/-! ### Equivalence with Canonical Rooted-Forest `HasTreedepthLe` -/

section TreedepthEquiv

variable {V W : Type*}

private noncomputable def treeOrderParent [Fintype V] (T : TreeOrder V) (v : V) : V := by
  classical
  exact if hne : (T.ancestors v).Nonempty then
    ((T.ancestors v).exists_max_image T.level hne).choose
  else v

private lemma treeOrderParent_of_isRoot [Fintype V] (T : TreeOrder V) {v : V}
    (hv : T.IsRoot v) : treeOrderParent T v = v := by
  classical
  have hne : ¬ (T.ancestors v).Nonempty := by
    rw [Finset.not_nonempty_iff_eq_empty, ← Finset.card_eq_zero, ← TreeOrder.level_def,
      T.level_eq_zero_iff_isRoot]
    exact hv
  simp [treeOrderParent, hne]

private lemma treeOrderParent_spec [Fintype V] (T : TreeOrder V) {v : V} (hv : ¬ T.IsRoot v) :
    treeOrderParent T v ∈ T.ancestors v ∧
      ∀ u ∈ T.ancestors v, T.level u ≤ T.level (treeOrderParent T v) := by
  classical
  have hne : (T.ancestors v).Nonempty := by
    rw [← Finset.ne_empty_iff_nonempty]
    intro h0
    apply hv
    rw [← T.level_eq_zero_iff_isRoot, TreeOrder.level_def, h0, Finset.card_empty]
  simpa [treeOrderParent, hne] using
    ((T.ancestors v).exists_max_image T.level hne).choose_spec

private lemma treeOrderParent_le [Fintype V] (T : TreeOrder V) (v : V) :
    T.le (treeOrderParent T v) v := by
  by_cases hv : T.IsRoot v
  · rw [treeOrderParent_of_isRoot T hv]
    exact T.le_refl v
  · exact (TreeOrder.mem_ancestors.mp (treeOrderParent_spec T hv).1).1

private lemma treeOrderParent_eq_self_iff [Fintype V] (T : TreeOrder V) (v : V) :
    treeOrderParent T v = v ↔ T.IsRoot v := by
  refine ⟨fun h ↦ ?_, treeOrderParent_of_isRoot T⟩
  by_contra hv
  exact (TreeOrder.mem_ancestors.mp (treeOrderParent_spec T hv).1).2 h

private lemma level_treeOrderParent_add_one [Fintype V] (T : TreeOrder V) {v : V}
    (hv : ¬ T.IsRoot v) : T.level (treeOrderParent T v) + 1 ≤ T.level v := by
  obtain ⟨hp, _⟩ := treeOrderParent_spec T hv
  rw [TreeOrder.mem_ancestors] at hp
  exact T.level_lt_of_lt hp.1 hp.2

private lemma le_treeOrderParent_of_mem_ancestors [Fintype V] (T : TreeOrder V) {u v : V}
    (hu : u ∈ T.ancestors v) : T.le u (treeOrderParent T v) := by
  have hv : ¬ T.IsRoot v := fun hr ↦ (TreeOrder.mem_ancestors.mp hu).2
    (hr (TreeOrder.mem_ancestors.mp hu).1)
  obtain ⟨hp, hmax⟩ := treeOrderParent_spec T hv
  have hle_u := (TreeOrder.mem_ancestors.mp hu).1
  have hle_p := (TreeOrder.mem_ancestors.mp hp).1
  exact T.le_of_le_of_le_of_level_le hle_u hle_p (hmax u hu)

private lemma treeOrder_le_iff_exists_iterate_parent [Fintype V] (T : TreeOrder V) (u v : V) :
    T.le u v ↔ ∃ k : ℕ, (treeOrderParent T)^[k] v = u := by
  constructor
  · intro huv
    have haux : ∀ n : ℕ, ∀ v : V, T.level v ≤ n → T.le u v →
        ∃ k : ℕ, (treeOrderParent T)^[k] v = u := by
      intro n
      induction n with
      | zero =>
        intro v hlev huv'
        have hroot : T.IsRoot v := (T.level_eq_zero_iff_isRoot v).mp (Nat.eq_zero_of_le_zero hlev)
        exact ⟨0, (hroot huv').symm⟩
      | succ n ih =>
        intro v hlev huv'
        by_cases heq : u = v
        · exact ⟨0, heq.symm⟩
        · have hv : ¬ T.IsRoot v := fun hr ↦ heq (hr huv')
          have hu_anc : u ∈ T.ancestors v := TreeOrder.mem_ancestors.mpr ⟨huv', heq⟩
          have hstep : T.level (treeOrderParent T v) ≤ n := by
            have := level_treeOrderParent_add_one T hv
            omega
          obtain ⟨k, hk⟩ :=
            ih (treeOrderParent T v) hstep (le_treeOrderParent_of_mem_ancestors T hu_anc)
          exact ⟨k + 1, by rw [Function.iterate_succ_apply, hk]⟩
    exact haux (T.level v) v le_rfl huv
  · rintro ⟨k, rfl⟩
    induction k with
    | zero => exact T.le_refl v
    | succ k ih =>
      rw [Function.iterate_succ_apply']
      exact T.le_trans _ _ _ (treeOrderParent_le T _) ih

private lemma eq_of_reachable_of_dist_eq_zero {G : SimpleGraph V} {u v : V}
    (hr : G.Reachable u v) (hd : G.dist u v = 0) : u = v :=
  Walk.eq_of_length_eq_zero (hr.exists_walk_length_eq_dist.choose_spec.trans hd)

private lemma exists_rootedForest_of_treeOrder [Fintype V] (T : TreeOrder V) :
    ∃ (F : SimpleGraph V) (roots : Set V) (hF : F.IsRootedForest roots),
      (∀ u v : V, T.le u v → hF.IsForestAncestor u v) ∧
      ∀ v : V, F.dist v (hF.rootOf v) ≤ T.level v := by
  classical
  let pOpt : Option V → Option V
    | none => none
    | some v => if T.IsRoot v then none else some (treeOrderParent T v)
  have hpOpt_reach : ∀ x : Option V, ∃ k : ℕ, pOpt^[k] x = none := by
    rintro (_ | v)
    · exact ⟨0, rfl⟩
    · have haux : ∀ n : ℕ, ∀ u : V, T.level u ≤ n → ∃ k : ℕ, pOpt^[k] (some u) = none := by
        intro n
        induction n with
        | zero =>
          intro u hlu
          have hr : T.IsRoot u := (T.level_eq_zero_iff_isRoot u).mp (Nat.eq_zero_of_le_zero hlu)
          exact ⟨1, by rw [Function.iterate_one]; simp only [pOpt, hr, ↓reduceIte]⟩
        | succ n ih =>
          intro u hlu
          by_cases hr : T.IsRoot u
          · exact ⟨1, by rw [Function.iterate_one]; simp only [pOpt, hr, ↓reduceIte]⟩
          · have hstep : T.level (treeOrderParent T u) ≤ n := by
              have := level_treeOrderParent_add_one T hr
              omega
            obtain ⟨k, hk⟩ := ih (treeOrderParent T u) hstep
            refine ⟨k + 1, ?_⟩
            rw [Function.iterate_succ_apply]
            simp only [pOpt, hr, ↓reduceIte]
            exact hk
      exact haux (T.level v) v le_rfl
  have hcomap : (graphOfParentMap pOpt).comap Option.some =
      graphOfParentMap (treeOrderParent T) := by
    ext u v
    simp only [comap_adj, graphOfParentMap_adj, Option.some.injEq, ne_eq, pOpt]
    by_cases hu : T.IsRoot u <;> by_cases hv : T.IsRoot v
    · simp only [hu, hv, ↓reduceIte]
      exact ⟨fun ⟨_, h⟩ ↦ h.elim (fun h1 ↦ by cases h1) (fun h1 ↦ by cases h1),
        fun ⟨hne, h⟩ ↦ False.elim (h.elim
          (fun hpu ↦ hne ((treeOrderParent_of_isRoot T hu).symm.trans hpu))
          (fun hpv ↦ hne (hpv.symm.trans (treeOrderParent_of_isRoot T hv))))⟩
    · simp only [hu, hv, ↓reduceIte, Option.some.injEq]
      refine and_congr_right fun hne ↦ ⟨fun h ↦ Or.inr (h.elim (fun h1 ↦ by cases h1) id),
        fun h ↦ Or.inr (h.elim
          (fun hpu ↦ False.elim (hne ((treeOrderParent_of_isRoot T hu).symm.trans hpu))) id)⟩
    · simp only [hu, hv, ↓reduceIte, Option.some.injEq]
      refine and_congr_right fun hne ↦ ⟨fun h ↦ Or.inl (h.elim id (fun h1 ↦ by cases h1)),
        fun h ↦ Or.inl (h.elim id
          (fun hpv ↦ False.elim (hne (hpv.symm.trans (treeOrderParent_of_isRoot T hv)))))⟩
    · simp only [hu, hv, ↓reduceIte, Option.some.injEq]
  have hFp : (graphOfParentMap (treeOrderParent T)).IsRootedForest {r : V | T.IsRoot r} := by
    have h0 := isRootedForest_of_optionTree (isTree_graphOfParentMap rfl hpOpt_reach)
    have hroots : {r : V | (graphOfParentMap pOpt).Adj none (some r)} = {r : V | T.IsRoot r} := by
      ext r
      change (none ≠ some r ∧ (pOpt none = some r ∨ pOpt (some r) = none)) ↔ T.IsRoot r
      by_cases hr : T.IsRoot r
      · have hnone : pOpt (some r) = none := ite_eq_left_iff.mpr fun h ↦ absurd hr h
        exact iff_of_true ⟨by simp, Or.inr hnone⟩ hr
      · have hsome : pOpt (some r) = some (treeOrderParent T r) :=
          ite_eq_right_iff.mpr fun h ↦ absurd h hr
        refine iff_of_false (fun ⟨_, h⟩ ↦ ?_) hr
        rcases h with h1 | h2
        · cases h1
        · rw [hsome] at h2; cases h2
    rwa [hcomap, hroots] at h0
  have hroot_par : ∀ v : V, hFp.forestParent v = treeOrderParent T v ∧
      (graphOfParentMap (treeOrderParent T)).dist v (hFp.rootOf v) ≤ T.level v := by
    have hind : ∀ d : ℕ, ∀ v : V,
        (graphOfParentMap (treeOrderParent T)).dist v (hFp.rootOf v) = d →
        hFp.forestParent v = treeOrderParent T v ∧ d ≤ T.level v := by
      intro d
      induction d with
      | zero =>
        intro v hd
        have hr : T.IsRoot v :=
          (eq_of_reachable_of_dist_eq_zero (hFp.reachable_rootOf v) hd) ▸ hFp.rootOf_mem_roots v
        exact ⟨(hFp.forestParent_of_mem_roots hr).trans (treeOrderParent_of_isRoot T hr).symm,
          Nat.zero_le _⟩
      | succ d ih =>
        intro v hd
        have hv_not : v ∉ {r : V | T.IsRoot r} := fun hm ↦ by
          rw [hFp.rootOf_eq_of_mem_roots hm, dist_self] at hd
          omega
        have hadj := hFp.adj_forestParent_of_notMem_roots hv_not
        have hroot_w : hFp.rootOf (hFp.forestParent v) = hFp.rootOf v :=
          (hFp.rootOf_eq_of_adj hadj).symm
        have hdw : (graphOfParentMap (treeOrderParent T)).dist (hFp.forestParent v)
            (hFp.rootOf (hFp.forestParent v)) = d := by
          have hstep := hFp.dist_forestParent_add_one hv_not
          rw [hd, ← hroot_w] at hstep
          omega
        obtain ⟨hpar_w, hle_w⟩ := ih (hFp.forestParent v) hdw
        rw [graphOfParentMap_adj] at hadj
        obtain ⟨hne_vw, hp_eq | hp_rev⟩ := hadj
        · have hlt := level_treeOrderParent_add_one T hv_not
          rw [hp_eq] at hlt
          exact ⟨hp_eq.symm, by omega⟩
        · exfalso
          have hw_not : hFp.forestParent v ∉ {r : V | T.IsRoot r} := fun hm ↦
            hne_vw (hp_rev.symm.trans (treeOrderParent_of_isRoot T hm))
          have hstep_w := hFp.dist_forestParent_add_one hw_not
          rw [hpar_w, hp_rev, hdw, hroot_w, hd] at hstep_w
          omega
    exact fun v ↦ hind _ v rfl
  refine ⟨graphOfParentMap (treeOrderParent T), {r : V | T.IsRoot r}, hFp, fun u v huv ↦ ?_,
    fun v ↦ (hroot_par v).2⟩
  obtain ⟨k, hk⟩ := (treeOrder_le_iff_exists_iterate_parent T u v).mp huv
  refine isForestAncestor_iff.mpr ⟨k, ?_⟩
  have hfun : hFp.forestParent = treeOrderParent T := funext fun x ↦ (hroot_par x).1
  rw [hfun]
  exact hk

private lemma rootedForestClosure_subset_treeOrder [Finite V] {F : SimpleGraph V} {roots : Set V}
    (hF : F.IsRootedForest roots) :
    ∃ T : TreeOrder V, (∀ u v : V, hF.IsForestAncestor u v → T.le u v) ∧
      ∀ v : V, (T.closedAncestors v).Finite ∧
        (T.closedAncestors v).ncard ≤ F.dist v (hF.rootOf v) + 1 := by
  classical
  let T : TreeOrder V :=
    { le := hF.IsForestAncestor
      lt := fun u v ↦ hF.IsForestAncestor u v ∧ ¬ hF.IsForestAncestor v u
      le_refl := isForestAncestor_self hF
      le_trans := fun _ _ _ ↦ IsForestAncestor.trans
      lt_iff_le_not_ge := fun _ _ ↦ Iff.rfl
      le_antisymm := fun _ _ ↦ IsForestAncestor.antisymm
      le_total_of_le := fun _ _ _ hu hw ↦ hu.total hw }
  refine ⟨T, fun _ _ h ↦ h, fun v ↦ ⟨Set.toFinite _, ?_⟩⟩
  obtain ⟨q, hqp, hqlen⟩ := (hF.reachable_rootOf v).exists_path_of_dist
  let p := q.reverse
  have hp_path : p.IsPath := hqp.reverse
  have hsub : T.closedAncestors v ⊆ (p.support.toFinset : Set V) := by
    intro u hu
    rw [Finset.mem_coe, List.mem_toFinset]
    exact (hF.isForestAncestor_iff_mem_path hp_path).mp hu
  calc (T.closedAncestors v).ncard
      ≤ (p.support.toFinset : Set V).ncard := Set.ncard_le_ncard hsub (Set.toFinite _)
    _ = p.support.toFinset.card := Set.ncard_coe_finset _
    _ ≤ p.support.length := List.toFinset_card_le _
    _ = F.dist v (hF.rootOf v) + 1 := by
        rw [Walk.support_reverse, List.length_reverse, Walk.length_support, hqlen]

/-- On a finite vertex type, canonical `HasTreedepthLe G d` is equivalent to admitting a tree
embedding `T : TreeOrder V` whose principal down-sets all have cardinality at most `d`. -/
theorem hasTreedepthLe_iff_exists_treeOrder [Finite V] {G : SimpleGraph V} {d : ℕ} :
    HasTreedepthLe G d ↔
      ∃ T : TreeOrder V, IsTreeEmbedding G T ∧
        ∀ v : V, (T.closedAncestors v).Finite ∧ (T.closedAncestors v).ncard ≤ d := by
  have _ : Fintype V := Fintype.ofFinite V
  constructor
  · intro h
    rw [hasTreedepthLe_iff] at h
    rcases h with ⟨F, roots, hF, hGF, hdepth⟩
    obtain ⟨T, hanc, hcard⟩ := rootedForestClosure_subset_treeOrder hF
    refine ⟨T, fun u v huv ↦ ((rootedForestClosure_adj hF).mp (hGF huv)).2.imp (hanc u v)
      (hanc v u), fun v ↦ ?_⟩
    exact ⟨(hcard v).1, (hcard v).2.trans ((dist_rootOf_add_one_le_rootedForestDepth hF v).trans
      hdepth)⟩
  · rintro ⟨T, hT, hanc⟩
    obtain ⟨F, roots, hF, hancF, hdist⟩ := exists_rootedForest_of_treeOrder T
    refine hasTreedepthLe_iff.mpr ⟨F, roots, hF, fun u v huv ↦
      (rootedForestClosure_adj hF).mpr ⟨huv.ne, (hT huv).imp (hancF u v) (hancF v u)⟩, ?_⟩
    rcases isEmpty_or_nonempty V with _ | _
    · simp
    · rw [rootedForestDepth_def]
      refine ciSup_le fun v ↦ ?_
      have hv_anc : T.level v + 1 ≤ d := by
        rw [T.level_add_one_eq_ncard_closedAncestors]
        exact (hanc v).2
      exact (Nat.add_le_add_right (hdist v) 1).trans hv_anc

/-- On a `[Fintype V]` vertex type, canonical `HasTreedepthLe G d` is equivalent to admitting a
tree embedding `T : TreeOrder V` of depth `T.depth ≤ d`. -/
theorem hasTreedepthLe_iff_exists_treeOrder_depth_le [Fintype V] {G : SimpleGraph V} {d : ℕ} :
    HasTreedepthLe G d ↔ ∃ T : TreeOrder V, IsTreeEmbedding G T ∧ T.depth ≤ d := by
  rw [hasTreedepthLe_iff_exists_treeOrder]
  constructor
  · rintro ⟨T, hT, hanc⟩
    refine ⟨T, hT, Finset.sup_le fun v _ ↦ ?_⟩
    rw [T.level_add_one_eq_ncard_closedAncestors]
    exact (hanc v).2
  · rintro ⟨T, hT, hdepth⟩
    refine ⟨T, hT, fun v ↦ ⟨Set.toFinite _, ?_⟩⟩
    rw [← T.level_add_one_eq_ncard_closedAncestors]
    exact (T.level_lt_depth v).trans_le hdepth

/-- Pulling back along any injective graph homomorphism `f : H →g G` preserves `HasTreedepthLe`. -/
theorem HasTreedepthLe.of_hom_injective [Finite V] [Finite W] {G : SimpleGraph V}
    {H : SimpleGraph W} {d : ℕ} (f : H →g G) (hf : Function.Injective f)
    (h : HasTreedepthLe G d) : HasTreedepthLe H d := by
  rw [hasTreedepthLe_iff_exists_treeOrder] at h ⊢
  rcases h with ⟨T, hT, hanc⟩
  refine ⟨T.comap ⟨f, hf⟩, hT.of_hom_injective f hf, fun w ↦ ?_⟩
  have hsub := T.closedAncestors_comap_finite_and_ncard_le ⟨f, hf⟩ w (hanc (f w)).1
  exact ⟨hsub.1, hsub.2.trans (hanc (f w)).2⟩

/-- Pulling back a graph along an embedding `f : W ↪ V` preserves `HasTreedepthLe`. -/
theorem HasTreedepthLe.comap [Finite V] [Finite W] {G : SimpleGraph V} {d : ℕ}
    (f : W ↪ V) (h : HasTreedepthLe G d) : HasTreedepthLe (G.comap f) d :=
  h.of_hom_injective ⟨f, fun hadj ↦ hadj⟩ f.injective

/-- Passing to an induced subgraph preserves `HasTreedepthLe`. -/
theorem HasTreedepthLe.induce [Finite V] {G : SimpleGraph V} {d : ℕ}
    (s : Set V) (h : HasTreedepthLe G d) : HasTreedepthLe (G.induce s) d :=
  h.comap (Function.Embedding.subtype _)

/-- Pulling back a finite graph `G` along an embedding `f : W ↪ V` does not increase treedepth. -/
theorem treedepth_comap_le [Finite V] [Finite W] (G : SimpleGraph V) (f : W ↪ V) :
    treedepth (G.comap f) ≤ treedepth G :=
  treedepth_le_iff.mpr (G.hasTreedepthLe_treedepth.comap f)

/-- If all edges of `G` have both endpoints in `U : Set V` and `G.induce U` has treedepth at most
`d`, then `G` has treedepth at most `max d 1`. -/
theorem HasTreedepthLe.of_induce_of_adj_mem [Finite V] {G : SimpleGraph V} {U : Set V} {d : ℕ}
    (hadj : ∀ ⦃u w : V⦄, G.Adj u w → u ∈ U ∧ w ∈ U) (h : HasTreedepthLe (G.induce U) d) :
    HasTreedepthLe G (max d 1) := by
  rw [hasTreedepthLe_iff_exists_treeOrder] at h ⊢
  rcases h with ⟨T, hT, hanc⟩
  refine ⟨T.extendByDiscrete U, hT.extendByDiscrete hadj, fun v ↦ ?_⟩
  by_cases hv : v ∈ U
  · have himgFin : (Subtype.val '' T.closedAncestors ⟨v, hv⟩).Finite :=
      (hanc ⟨v, hv⟩).1.image Subtype.val
    have hsub := T.closedAncestors_extendByDiscrete_subset_of_mem U hv
    refine ⟨himgFin.subset hsub, ?_⟩
    calc ((T.extendByDiscrete U).closedAncestors v).ncard
        ≤ (Subtype.val '' T.closedAncestors ⟨v, hv⟩).ncard := Set.ncard_le_ncard hsub himgFin
      _ = (T.closedAncestors ⟨v, hv⟩).ncard :=
          Set.ncard_image_of_injective _ Subtype.val_injective
      _ ≤ d := (hanc ⟨v, hv⟩).2
      _ ≤ max d 1 := le_max_left d 1
  · rw [T.closedAncestors_extendByDiscrete_of_not_mem U hv]
    exact ⟨Set.finite_singleton v, (Set.ncard_singleton v).trans_le (le_max_right d 1)⟩

/-- If all edges of `G` have both endpoints in `U : Set V`, `0 < d`, and `G.induce U` has treedepth
at most `d`, then `G` has treedepth at most `d`. -/
theorem HasTreedepthLe.of_induce_of_adj_mem_of_pos [Finite V] {G : SimpleGraph V} {U : Set V}
    {d : ℕ} (hadj : ∀ ⦃u w : V⦄, G.Adj u w → u ∈ U ∧ w ∈ U) (hd : 0 < d)
    (h : HasTreedepthLe (G.induce U) d) : HasTreedepthLe G d :=
  max_eq_left (Nat.succ_le_of_lt hd) ▸ h.of_induce_of_adj_mem hadj

/-- On a finite vertex type, if all edges of `G` have both endpoints in `U : Set V`, then
`treedepth G ≤ max (treedepth (G.induce U)) 1`. -/
theorem treedepth_le_max_one_of_induce_of_adj_mem [Finite V] {G : SimpleGraph V} {U : Set V}
    (hadj : ∀ ⦃u w : V⦄, G.Adj u w → u ∈ U ∧ w ∈ U) :
    treedepth G ≤ max (treedepth (G.induce U)) 1 :=
  treedepth_le_iff.mpr ((G.induce U).hasTreedepthLe_treedepth.of_induce_of_adj_mem hadj)

/-- On a finite vertex type, if all edges of `G` have both endpoints in `U : Set V`, `0 < d`, and
`treedepth (G.induce U) ≤ d`, then `treedepth G ≤ d`. -/
theorem treedepth_le_of_induce_of_adj_mem [Finite V] {G : SimpleGraph V} {U : Set V} {d : ℕ}
    (hadj : ∀ ⦃u w : V⦄, G.Adj u w → u ∈ U ∧ w ∈ U) (hd : 0 < d)
    (h : treedepth (G.induce U) ≤ d) : treedepth G ≤ d :=
  treedepth_le_iff.mpr ((treedepth_le_iff.mp h).of_induce_of_adj_mem_of_pos hadj hd)

end TreedepthEquiv

/-! ### Treedepth Bounds Degeneracy -/

section TreedepthDegeneracy

variable {V : Type*}

/-- Every graph (on an arbitrary vertex type) admitting a tree embedding whose principal down-sets
have cardinality at most `d` is `(d - 1)`-subgraph-degenerate. -/
theorem IsTreeEmbedding.isSubgraphDegenerate_sub_one {G : SimpleGraph V} {T : TreeOrder V} {d : ℕ}
    (hT : IsTreeEmbedding G T)
    (hanc : ∀ v : V, (T.closedAncestors v).Finite ∧ (T.closedAncestors v).ncard ≤ d) :
    G.IsSubgraphDegenerate (d - 1) := by
  intro S hSfin hSne
  classical
  let F : Finset V := hSfin.toFinset
  have hFne : F.Nonempty := hSfin.toFinset_nonempty.mpr hSne
  let L : Finset ℕ := F.image fun u ↦ (T.closedAncestors u).ncard
  have hLne : L.Nonempty := hFne.image _
  obtain ⟨v, hvF, hmax⟩ := Finset.mem_image.mp (Finset.max'_mem L hLne)
  have hvS : v ∈ S := hSfin.mem_toFinset.mp hvF
  refine ⟨v, hvS, ?_⟩
  have hsub : {w ∈ S | G.Adj v w} ⊆ T.strictAncestors v := by
    rintro w ⟨hwS, hadj⟩
    have hwF : w ∈ F := hSfin.mem_toFinset.mpr hwS
    have hcard_le : (T.closedAncestors w).ncard ≤ (T.closedAncestors v).ncard := by
      rw [hmax]
      exact Finset.le_max' L _ (Finset.mem_image_of_mem _ hwF)
    have hvw : T.le w v := by
      rcases hT hadj with hvw' | hwv'
      · by_contra _
        have hlt : (T.closedAncestors v).ncard < (T.closedAncestors w).ncard := by
          refine Set.ncard_lt_ncard ?_ (hanc w).1
          rw [Set.ssubset_iff_of_subset (T.closedAncestors_subset_of_le hvw')]
          exact ⟨w, T.mem_closedAncestors_self w, fun hwv ↦
            hadj.ne (T.le_antisymm v w hvw' hwv)⟩
        omega
      · exact hwv'
    exact ⟨hvw, hadj.ne.symm⟩
  calc {w ∈ S | G.Adj v w}.ncard
      ≤ (T.strictAncestors v).ncard :=
        Set.ncard_le_ncard hsub ((hanc v).1.subset fun _ hw ↦ hw.1)
    _ ≤ d - 1 := by
        have hcard_eq : (T.strictAncestors v).ncard + 1 = (T.closedAncestors v).ncard := by
          rw [T.closedAncestors_eq_insert_strictAncestors v,
            Set.ncard_insert_of_notMem (T.not_mem_strictAncestors_self v)
              ((hanc v).1.subset fun _ hx ↦ hx.1)]
        have hle := (hanc v).2
        omega

/-- Every finite graph of treedepth at most `d` is `(d - 1)`-subgraph-degenerate. -/
theorem HasTreedepthLe.isSubgraphDegenerate_sub_one [Finite V] {G : SimpleGraph V} {d : ℕ}
    (h : HasTreedepthLe G d) : G.IsSubgraphDegenerate (d - 1) :=
  let ⟨_, hT, hanc⟩ := hasTreedepthLe_iff_exists_treeOrder.mp h
  hT.isSubgraphDegenerate_sub_one hanc

/-- Every finite graph of treedepth at most `d` is `d`-subgraph-degenerate. -/
theorem HasTreedepthLe.isSubgraphDegenerate [Finite V] {G : SimpleGraph V} {d : ℕ}
    (h : HasTreedepthLe G d) : G.IsSubgraphDegenerate d :=
  h.isSubgraphDegenerate_sub_one.mono (Nat.sub_le d 1)

/-- Every finite graph of treedepth at most `d` is `d`-degenerate. -/
theorem HasTreedepthLe.isDegenerate [Finite V] {G : SimpleGraph V} {d : ℕ}
    (h : HasTreedepthLe G d) : G.IsDegenerate d :=
  h.isSubgraphDegenerate.isDegenerate

/-- Edge bound for finite graphs of treedepth at most `d`:
`#G.edgeFinset ≤ (d - 1) * Fintype.card V`. -/
theorem HasTreedepthLe.card_edgeFinset_le_sub_one_mul [Fintype V] {G : SimpleGraph V}
    [Fintype G.edgeSet] {d : ℕ} (h : HasTreedepthLe G d) :
    #G.edgeFinset ≤ (d - 1) * Fintype.card V :=
  h.isSubgraphDegenerate_sub_one.isDegenerate.card_edgeFinset_le

/-- Edge bound for finite graphs of treedepth at most `d`: `#G.edgeFinset ≤ d * Fintype.card V`. -/
theorem HasTreedepthLe.card_edgeFinset_le [Fintype V] {G : SimpleGraph V}
    [Fintype G.edgeSet] {d : ℕ} (h : HasTreedepthLe G d) :
    #G.edgeFinset ≤ d * Fintype.card V :=
  h.isDegenerate.card_edgeFinset_le

/-- The degeneracy of a finite graph is at most its treedepth. -/
theorem degeneracy_le_treedepth [Finite V] (G : SimpleGraph V) : G.degeneracy ≤ treedepth G :=
  (hasTreedepthLe_treedepth G).isSubgraphDegenerate.degeneracy_le

end TreedepthDegeneracy

end SimpleGraph
