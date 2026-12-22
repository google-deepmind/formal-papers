module

public import PaperLib.Combinatorics.RecursiveTree.BinaryTubingGrafting
public import PaperLib.Combinatorics.RecursiveTree.Port

import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card

/-!
# Leaf Tubings, Increasing Labelings, and Bijection with Plane Oriented Recursive Trees

Extends `PaperLib.Combinatorics.RecursiveTree.BinaryTubingGrafting` and
`PaperLib.Combinatorics.RecursiveTree.Port` with:

1. **Leaf tubings and increasing labelings (`OrderedTree.IsLeafTubing`, `OrderedTree.LeafTubing`,
   `OrderedTree.IsIncreasingLabeling`, `OrderedTree.IncreasingLabeling`)**: proves the nested
   root-chain structure of leaf tubings and constructs the canonical bijection
   `OrderedTree.increasingLabelingEquivLeafTubing`.
2. **Bijection with plane oriented recursive trees and double-factorial enumeration**: constructs
   `OrderedTree.sigmaLeafTubingEquivPORT`, proves that total leaf tubings across
   `OrderedTree.planeTreesOfSize (n + 1)` equal `(2 * n - 1)‼`, and exhibits explicit positive and
   negative witnesses separating leaf tubings from general binary tubings and verifying
   increasing-labeling predicates.

## Main declarations

- `OrderedTree.IsLeafTubing`, `OrderedTree.LeafTubing`, `OrderedTree.IsIncreasingLabeling`,
  `OrderedTree.IncreasingLabeling`,
  `OrderedTree.isIncreasingLabeling_iff_isPlaneOrientedRecursiveTree`,
  `OrderedTree.increasingLabelingEquivLeafTubing`.
- `OrderedTree.sigmaLeafTubingEquivPORT`, `OrderedTree.sum_card_leafTubing_planeTreesOfSize`,
  `OrderedTree.sum_card_leafTubing_planeTreesOfSize_eq_doubleFactorial`,
  `OrderedTree.exists_isLeafTubing`, `OrderedTree.exists_isBinaryTubing_not_isLeafTubing`,
  `OrderedTree.exists_isIncreasingLabeling`, `OrderedTree.exists_not_isIncreasingLabeling`.

## References

* Michael Borinsky, Gerald V. Dunne, Karen Yeats, *Tree-tubings and the combinatorics of
  resurgent Dyson-Schwinger equations*, arXiv:2408.15883 (2024) (source licensed under CC BY
  4.0).
-/

open scoped Nat

public section

namespace OrderedTree

/-! ### Leaf Tubings, Increasing Labelings, and Fixed-Tree Bijection -/

section LeafTubingsAndIncreasingLabelings

variable {α : Type*} [DecidableEq α]

/-- Predicate asserting that `τ` is a **leaf tubing** of `t`: `τ` is a binary tubing of `t`
and for every non-singleton tube `A ∈ nonSingletonTubes τ`, the lower part `t.lowerPart τ A` has
cardinality `1`. -/
def IsLeafTubing (t : OrderedTree α) (τ : Finset (Finset α)) : Prop :=
  t.IsBinaryTubing τ ∧ ∀ A ∈ nonSingletonTubes τ, (t.lowerPart τ A).card = 1

/-- Definitional characterization of `OrderedTree.IsLeafTubing`. -/
theorem isLeafTubing_def (t : OrderedTree α) (τ : Finset (Finset α)) :
    t.IsLeafTubing τ ↔
      t.IsBinaryTubing τ ∧ ∀ A ∈ nonSingletonTubes τ, (t.lowerPart τ A).card = 1 :=
  Iff.rfl

/-- Every leaf tubing is a binary tubing. -/
theorem IsLeafTubing.isBinaryTubing {t : OrderedTree α} {τ : Finset (Finset α)}
    (h : t.IsLeafTubing τ) : t.IsBinaryTubing τ :=
  h.1

/-- In a leaf tubing, every non-singleton tube has singleton lower part. -/
theorem IsLeafTubing.lowerPart_card_eq_one {t : OrderedTree α} {τ : Finset (Finset α)}
    (h : t.IsLeafTubing τ) {A : Finset α} (hA : A ∈ nonSingletonTubes τ) :
    (t.lowerPart τ A).card = 1 :=
  h.2 A hA

/-- Equivalence with the `lowerTubes` formulation: on a distinct-label tree `t`, `τ` is a leaf
tubing iff `τ` is a binary tubing whose proper lower tubes `L ∈ t.lowerTubes τ \ {t.vertexFinset}`
all have cardinality `1`. -/
theorem isLeafTubing_iff_lowerTubes {t : OrderedTree α} (ht : t.IsDistinctLabels)
    (τ : Finset (Finset α)) :
    t.IsLeafTubing τ ↔
      t.IsBinaryTubing τ ∧ ∀ L ∈ t.lowerTubes τ, L ≠ t.vertexFinset → L.card = 1 := by
  refine ⟨fun ⟨hbin, hlow⟩ ↦ ⟨hbin, fun L hL hne ↦ ?_⟩, fun ⟨hbin, hlow⟩ ↦ ⟨hbin, fun A hA ↦ ?_⟩⟩
  · rw [lowerTubes_def, Finset.mem_insert, Finset.mem_image] at hL
    rcases hL with rfl | ⟨A, hA, rfl⟩
    · exact absurd rfl hne
    · exact hlow A hA
  · have hlow_mem : t.lowerPart τ A ∈ t.lowerTubes τ :=
      lowerTubes_def t τ ▸ Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ hA)
    have hlow_ss : t.lowerPart τ A ⊂ t.vertexFinset :=
      lt_of_lt_of_le (upperPart_and_lowerPart_spec ht hbin hA).2.2.2.1
        (hbin.isTube (mem_nonSingletonTubes_iff.mp hA).1).subset_vertexFinset
    exact hlow (t.lowerPart τ A) hlow_mem hlow_ss.ne

/-- For any non-singleton tube `A` in a leaf tubing `τ` of a distinct-label tree `t`, the unique
vertex `u_A` of `t.lowerPart τ A` belongs to `A` and is a leaf of `t|_A` (no vertex of `A` has
parent `u_A`). -/
theorem IsLeafTubing.lowerPart_isLeaf_in_tube {t : OrderedTree α} (ht : t.IsDistinctLabels)
    {τ : Finset (Finset α)} (hτ : t.IsLeafTubing τ) {A : Finset α}
    (hA : A ∈ nonSingletonTubes τ) :
    ∃ u : α, t.lowerPart τ A = {u} ∧ u ∈ A ∧ ∀ x ∈ A, (x, u) ∉ t.edgeFinset := by
  obtain ⟨u, hu⟩ := Finset.card_eq_one.mp (hτ.lowerPart_card_eq_one hA)
  obtain ⟨hupτ, _, hup_ss, hlow_ss, _, _⟩ :=
    upperPart_and_lowerPart_spec ht hτ.isBinaryTubing hA
  have huA : u ∈ A := hlow_ss.subset (hu ▸ Finset.mem_singleton_self u)
  refine ⟨u, hu, huA, fun x hxA hxu ↦ ?_⟩
  have hAt := hτ.isBinaryTubing.isTube (mem_nonSingletonTubes_iff.mp hA).1
  have hupt := hτ.isBinaryTubing.isTube hupτ
  have hx_ne_u : x ≠ u := ne_of_mem_edgeFinset ht hxu
  have hx_up : x ∈ t.upperPart τ A := by
    rcases Finset.mem_union.mp ((t.upperPart_union_lowerPart τ A).symm ▸ hxA) with h | h
    · exact h
    · rw [hu, Finset.mem_singleton] at h
      exact absurd h hx_ne_u
  have hx_ne_rt : x ≠ t.tubeRoot (t.upperPart τ A) := by
    rw [tubeRoot_upperPart ht hτ.isBinaryTubing hA]
    intro hEq
    exact tubeRoot_notMem_parent ht hAt u huA (hEq ▸ hxu)
  have hu_up : u ∈ t.upperPart τ A :=
    parent_mem_of_isTube_of_ne_tubeRoot ht hupt hx_up hx_ne_rt hxu
  exact Finset.disjoint_left.mp (t.disjoint_upperPart_lowerPart τ A) hu_up
    (hu ▸ Finset.mem_singleton_self u)

/-- Bundled **leaf tubing** of an ordered tree `t`. -/
@[ext]
structure LeafTubing (t : OrderedTree α) where
  /-- Underlying finite family of tubes. -/
  tubes : Finset (Finset α)
  /-- Proof that `tubes` is a leaf tubing of `t`. -/
  isLeafTubing : t.IsLeafTubing tubes

/-- Decidable equality on `OrderedTree.LeafTubing`. -/
instance instDecidableEqLeafTubing (t : OrderedTree α) : DecidableEq t.LeafTubing :=
  fun τ₁ τ₂ ↦ decidable_of_iff (τ₁.tubes = τ₂.tubes) LeafTubing.ext_iff.symm

/-- Membership of a vertex subset `U` in a bundled `LeafTubing`. -/
instance instMembershipLeafTubing (t : OrderedTree α) : Membership (Finset α) t.LeafTubing :=
  ⟨fun τ U ↦ U ∈ τ.tubes⟩

@[simp, grind =]
theorem mem_leafTubing_iff {t : OrderedTree α} {τ : t.LeafTubing} {U : Finset α} :
    U ∈ τ ↔ U ∈ τ.tubes :=
  Iff.rfl

/-- Forgetful coercion from `LeafTubing t` to `BinaryTubing t`. -/
def LeafTubing.toBinaryTubing {t : OrderedTree α} (τ : t.LeafTubing) : t.BinaryTubing :=
  ⟨τ.tubes, τ.isLeafTubing.isBinaryTubing⟩

@[simp, grind =]
theorem LeafTubing.tubes_toBinaryTubing {t : OrderedTree α} (τ : t.LeafTubing) :
    τ.toBinaryTubing.tubes = τ.tubes := by
  rfl

/-- `LeafTubing.toBinaryTubing` is injective. -/
theorem LeafTubing.toBinaryTubing_injective (t : OrderedTree α) :
    Function.Injective (LeafTubing.toBinaryTubing (t := t)) :=
  fun _ _ h ↦ LeafTubing.ext (congrArg BinaryTubing.tubes h)

/-- Finite enumeration of `LeafTubing t` via injection into `t.BinaryTubing`. -/
noncomputable instance instFintypeLeafTubing (t : OrderedTree α) : Fintype t.LeafTubing := by
  classical
  exact Fintype.ofEquiv
    {τ : t.BinaryTubing //
      ∀ A ∈ nonSingletonTubes τ.tubes, (t.lowerPart τ.tubes A).card = 1}
    { toFun := fun τ ↦
        ⟨τ.val.tubes, (isLeafTubing_def t τ.val.tubes).mpr ⟨τ.val.isBinaryTubing, τ.property⟩⟩
      invFun := fun τ ↦ ⟨τ.toBinaryTubing, fun _ hA ↦ by
        rw [LeafTubing.tubes_toBinaryTubing] at hA ⊢
        exact τ.isLeafTubing.lowerPart_card_eq_one hA⟩
      left_inv := fun _ ↦ Subtype.ext (BinaryTubing.ext (LeafTubing.tubes_toBinaryTubing _))
      right_inv := fun _ ↦ LeafTubing.ext (LeafTubing.tubes_toBinaryTubing _) }

/-- Predicate asserting that `ℓ : α → ℕ` is an **increasing labeling** of `t`: `ℓ` restricts to
a bijection `t.vertexFinset ≃ Finset.Icc 1 t.nodeCount` and satisfies `ℓ v < ℓ u` along every
directed child-to-parent edge `(u, v) ∈ t.edgeFinset`. -/
def IsIncreasingLabeling (t : OrderedTree α) (ℓ : α → ℕ) : Prop :=
  Set.BijOn ℓ (t.vertexFinset : Set α) (Finset.Icc 1 t.nodeCount : Set ℕ) ∧
    ∀ u v : α, (u, v) ∈ t.edgeFinset → ℓ v < ℓ u

/-- Definitional characterization of `OrderedTree.IsIncreasingLabeling`. -/
theorem isIncreasingLabeling_def (t : OrderedTree α) (ℓ : α → ℕ) :
    t.IsIncreasingLabeling ℓ ↔
      Set.BijOn ℓ (t.vertexFinset : Set α) (Finset.Icc 1 t.nodeCount : Set ℕ) ∧
      ∀ u v : α, (u, v) ∈ t.edgeFinset → ℓ v < ℓ u :=
  Iff.rfl

/-- Characterization of `(t.map ℓ).IsHeapOrdered` in terms of directed edges of `t`. -/
theorem isHeapOrdered_map_iff (t : OrderedTree α) (ℓ : α → ℕ) :
    (t.map ℓ).IsHeapOrdered ↔ ∀ u v : α, (u, v) ∈ t.edgeFinset → ℓ v < ℓ u := by
  induction t with
  | node r cs ih =>
    rw [map_node, isHeapOrdered_node_iff, edgeFinset_node]
    simp only [Finset.mem_biUnion, List.mem_toFinset, Finset.mem_insert, Prod.mk.injEq]
    constructor
    · rintro h u v ⟨c, hc, heq | hce⟩
      · rcases heq with ⟨rfl, rfl⟩
        simpa only [label_map] using (h (c.map ℓ) (List.mem_map_of_mem hc)).1
      · exact (ih c hc).mp (h (c.map ℓ) (List.mem_map_of_mem hc)).2 u v hce
    · intro h c' hc'
      obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hc'
      refine ⟨?_, (ih c hc).mpr fun u v hce ↦ h u v ⟨c, hc, Or.inr hce⟩⟩
      simpa only [label_map] using h c.label r ⟨c, hc, Or.inl ⟨rfl, rfl⟩⟩

/-- **Increasing labeling / PORT equivalence**: on a distinct-label tree `t`,
`t.IsIncreasingLabeling ℓ` holds iff `t.map ℓ` is a plane oriented recursive tree on
`t.nodeCount` vertices. -/
theorem isIncreasingLabeling_iff_isPlaneOrientedRecursiveTree {t : OrderedTree α}
    (ht : t.IsDistinctLabels) (ℓ : α → ℕ) :
    t.IsIncreasingLabeling ℓ ↔ (t.map ℓ).IsPlaneOrientedRecursiveTree t.nodeCount := by
  rw [isIncreasingLabeling_def, isPlaneOrientedRecursiveTree_iff, isHeapOrdered_map_iff]
  rw [and_comm (a := Set.BijOn ℓ (t.vertexFinset : Set α) (Finset.Icc 1 t.nodeCount : Set ℕ)),
    and_congr_right_iff]
  intro _
  have hv_card : t.vertexFinset.card = t.nodeCount := card_vertexFinset_of_isDistinctLabels ht
  have hicc_card : (Finset.Icc 1 t.nodeCount).card = t.nodeCount := by
    rw [Nat.card_Icc]; omega
  constructor
  · intro hbij
    have hnd : (t.map ℓ).preOrderLabels.Nodup := by
      rw [preOrderLabels_map]
      exact (List.nodup_map_iff_inj_on ((isDistinctLabels_def t).mp ht)).mpr fun x hx y hy hxy ↦
        hbij.injOn (mem_vertexFinset_iff.mpr hx) (mem_vertexFinset_iff.mpr hy) hxy
    refine (List.perm_iff_count.mpr fun k ↦ ?_)
    have hmem : k ∈ (t.map ℓ).preOrderLabels ↔ k ∈ List.range' 1 t.nodeCount := by
      rw [preOrderLabels_map, List.mem_map, List.mem_range'_1]
      constructor
      · rintro ⟨v, hv, rfl⟩
        have hk := hbij.mapsTo (mem_vertexFinset_iff.mpr hv)
        rw [Finset.mem_coe, Finset.mem_Icc] at hk
        omega
      · intro hk
        have hk_icc : k ∈ (Finset.Icc 1 t.nodeCount : Set ℕ) := by
          rw [Finset.mem_coe, Finset.mem_Icc]; omega
        obtain ⟨v, hv, rfl⟩ := hbij.surjOn hk_icc
        exact ⟨v, mem_vertexFinset_iff.mp hv, rfl⟩
    by_cases hk : k ∈ (t.map ℓ).preOrderLabels
    · have hk2 := hmem.mp hk
      have hnd_range : (List.range' 1 t.nodeCount).Nodup := List.nodup_range'
      rw [List.count_eq_one_of_mem hnd hk, List.count_eq_one_of_mem hnd_range hk2]
    · have hk2 : k ∉ List.range' 1 t.nodeCount := fun h ↦ hk (hmem.mpr h)
      rw [List.count_eq_zero.mpr hk, List.count_eq_zero.mpr hk2]
  · intro hperm
    have hnd : (t.preOrderLabels.map ℓ).Nodup := by
      rw [← preOrderLabels_map]
      exact hperm.nodup_iff.mpr List.nodup_range'
    have hinj : Set.InjOn ℓ (t.vertexFinset : Set α) := by
      intro x hx y hy hxy
      exact (List.nodup_map_iff_inj_on ((isDistinctLabels_def t).mp ht)).mp hnd x
        (mem_vertexFinset_iff.mp hx) y (mem_vertexFinset_iff.mp hy) hxy
    have hmaps : Set.MapsTo ℓ (t.vertexFinset : Set α) (Finset.Icc 1 t.nodeCount : Set ℕ) := by
      intro x hx
      have hmem : ℓ x ∈ List.range' 1 t.nodeCount := by
        rw [← hperm.mem_iff, preOrderLabels_map]
        exact List.mem_map_of_mem (mem_vertexFinset_iff.mp hx)
      rw [List.mem_range'_1] at hmem
      rw [Finset.mem_coe, Finset.mem_Icc]
      omega
    have himg : t.vertexFinset.image ℓ = Finset.Icc 1 t.nodeCount := by
      refine Finset.eq_of_subset_of_card_le ?_ ?_
      · intro k hk
        obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hk
        exact hmaps hx
      · rw [Finset.card_image_of_injOn hinj, hv_card, hicc_card]
    refine ⟨hmaps, hinj, fun k hk ↦ ?_⟩
    rw [Finset.mem_coe, ← himg, Finset.mem_image] at hk
    obtain ⟨x, hx, rfl⟩ := hk
    exact ⟨x, hx, rfl⟩

/-- Any increasing labeling of `t` sends the root `t.label` to `1`. -/
theorem IsIncreasingLabeling.label_eq_one {t : OrderedTree α} {ℓ : α → ℕ}
    (h : t.IsIncreasingLabeling ℓ) : ℓ t.label = 1 := by
  have h1 : (1 : ℕ) ∈ (Finset.Icc 1 t.nodeCount : Set ℕ) := by
    rw [Finset.mem_coe, Finset.mem_Icc]
    exact ⟨le_rfl, t.one_le_nodeCount⟩
  obtain ⟨r, hr, hr1⟩ := h.1.surjOn h1
  by_cases hrt : r = t.label
  · exact hrt ▸ hr1
  · obtain ⟨p, hp⟩ := exists_parent_of_mem_vertexFinset_ne hr hrt
    have hlt := h.2 r p hp
    have hp_ge : 1 ≤ ℓ p := by
      have hp_mem := h.1.mapsTo (snd_mem_vertexFinset_of_mem_edgeFinset hp)
      rw [Finset.mem_coe, Finset.mem_Icc] at hp_mem
      exact hp_mem.1
    omega

/-- Bundled **increasing labeling** of an ordered tree `t`, normalized to `0` outside
`t.vertexFinset`. -/
structure IncreasingLabeling (t : OrderedTree α) where
  /-- Underlying vertex-to-natural-number labeling function. -/
  toFun : α → ℕ
  /-- Proof that `toFun` is an increasing labeling of `t`. -/
  isIncreasingLabeling : t.IsIncreasingLabeling toFun
  /-- Normalization outside `t.vertexFinset`. -/
  eq_zero_of_notMem : ∀ v ∉ t.vertexFinset, toFun v = 0

/-- Function coercion for `OrderedTree.IncreasingLabeling`. -/
instance instCoeFunIncreasingLabeling (t : OrderedTree α) :
    CoeFun (IncreasingLabeling t) (fun _ ↦ α → ℕ) :=
  ⟨IncreasingLabeling.toFun⟩

/-- Extensionality for `OrderedTree.IncreasingLabeling`: agreement on `t.vertexFinset` implies
equality. -/
@[ext]
theorem IncreasingLabeling.ext {t : OrderedTree α} {ℓ₁ ℓ₂ : IncreasingLabeling t}
    (h : ∀ v ∈ t.vertexFinset, ℓ₁ v = ℓ₂ v) : ℓ₁ = ℓ₂ := by
  rcases ℓ₁ with ⟨f₁, h₁, hz₁⟩
  rcases ℓ₂ with ⟨f₂, h₂, hz₂⟩
  have hfun : f₁ = f₂ := by
    funext v
    by_cases hv : v ∈ t.vertexFinset
    · exact h v hv
    · rw [hz₁ v hv, hz₂ v hv]
  subst hfun
  rfl

/-- Construct an `IncreasingLabeling t` from any function satisfying `t.IsIncreasingLabeling` by
truncating outside `t.vertexFinset`. -/
def IncreasingLabeling.mkOfIsIncreasing (t : OrderedTree α) (f : α → ℕ)
    (hf : t.IsIncreasingLabeling f) : IncreasingLabeling t where
  toFun v := if v ∈ t.vertexFinset then f v else 0
  isIncreasingLabeling := by
    have hf' := (isIncreasingLabeling_def t f).mp hf
    refine (isIncreasingLabeling_def t _).mpr
      ⟨⟨fun v hv ↦ ?_, fun x hx y hy hxy ↦ ?_, fun k hk ↦ ?_⟩, fun u v huv ↦ ?_⟩
    · simpa [Finset.mem_coe.mp hv] using hf'.1.mapsTo hv
    · simp only [Finset.mem_coe.mp hx, ↓reduceIte, Finset.mem_coe.mp hy] at hxy
      exact hf'.1.injOn hx hy hxy
    · obtain ⟨v, hv, rfl⟩ := hf'.1.surjOn hk
      exact ⟨v, hv, by simp [Finset.mem_coe.mp hv]⟩
    · simp only [fst_mem_vertexFinset_of_mem_edgeFinset huv, ↓reduceIte,
        snd_mem_vertexFinset_of_mem_edgeFinset huv]
      exact hf'.2 u v huv
  eq_zero_of_notMem v hv := by simp [hv]

@[simp, grind =]
theorem IncreasingLabeling.mkOfIsIncreasing_apply_of_mem (t : OrderedTree α) (f : α → ℕ)
    (hf : t.IsIncreasingLabeling f) {v : α} (hv : v ∈ t.vertexFinset) :
    IncreasingLabeling.mkOfIsIncreasing t f hf v = f v := by
  simp [IncreasingLabeling.mkOfIsIncreasing, mem_vertexFinset_iff.mp hv]

/-- Computable decidable equality on `IncreasingLabeling t`. -/
instance instDecidableEqIncreasingLabeling (t : OrderedTree α) :
    DecidableEq (IncreasingLabeling t) :=
  fun ℓ₁ ℓ₂ ↦ decidable_of_iff (∀ v ∈ t.vertexFinset, ℓ₁ v = ℓ₂ v)
    ⟨IncreasingLabeling.ext, fun h ↦ by subst h; intro _ _; rfl⟩

/-- Finite enumeration of `IncreasingLabeling t` via restriction to
`t.vertexFinset → Finset.Icc 1 t.nodeCount`. -/
noncomputable instance instFintypeIncreasingLabeling (t : OrderedTree α) :
    Fintype (IncreasingLabeling t) :=
  Fintype.ofInjective
    (fun (ℓ : IncreasingLabeling t) (v : t.vertexFinset) ↦
      (⟨ℓ v.val, Finset.mem_coe.mp
        (((isIncreasingLabeling_def t ℓ.toFun).mp ℓ.isIncreasingLabeling).1.mapsTo v.property)⟩ :
        Finset.Icc 1 t.nodeCount))
    fun _ _ h ↦ IncreasingLabeling.ext fun v hv ↦ congrArg Subtype.val (congrFun h ⟨v, hv⟩)

/-- **Nested root-chain structure**: for every non-root vertex `v ∈ t.vertexFinset`,
`t.rootFiber τ v = {{v}}` and `t.rootMultiplicity τ v = 1`. -/
theorem IsLeafTubing.rootMultiplicity_ne_label_eq_one {t : OrderedTree α} (ht : t.IsDistinctLabels)
    {τ : Finset (Finset α)} (hτ : t.IsLeafTubing τ) {v : α} (hv : v ∈ t.vertexFinset)
    (hne : v ≠ t.label) :
    t.rootFiber τ v = {{v}} ∧ t.rootMultiplicity τ v = 1 := by
  obtain ⟨hL_low, hL_rf, _⟩ := lowerTube_mem_rootFiber ht hτ.isBinaryTubing hv
  have hL_ne : t.lowerTubeAt τ v ≠ t.vertexFinset := by
    intro hEq
    have hrt := (mem_rootFiber_iff.mp hL_rf).2
    rw [hEq, tubeRoot_vertexFinset ht] at hrt
    exact hne hrt.symm
  have hL_card : (t.lowerTubeAt τ v).card = 1 :=
    (isLeafTubing_iff_lowerTubes ht τ).mp hτ |>.2 (t.lowerTubeAt τ v) hL_low hL_ne
  obtain ⟨hsv_mem, hsv_sub⟩ := singleton_mem_rootFiber ht hτ.isBinaryTubing hv
  have hL_eq : t.lowerTubeAt τ v = {v} :=
    (Finset.eq_of_subset_of_card_le (hsv_sub _ hL_rf)
      (by rw [hL_card, Finset.card_singleton])).symm
  have hrf : t.rootFiber τ v = {{v}} := by
    ext C
    rw [Finset.mem_singleton]
    refine ⟨fun hC ↦ ?_, fun hEq ↦ hEq ▸ hsv_mem⟩
    have hCsub := subset_of_mem_rootFiber ht hτ.isBinaryTubing hv hC
    rw [hL_eq] at hCsub
    have hCpos : 1 ≤ C.card :=
      (hτ.isBinaryTubing.isTube (mem_rootFiber_iff.mp hC).1).nonempty.card_pos
    exact Finset.eq_of_subset_of_card_le hCsub (by rw [Finset.card_singleton]; exact hCpos)
  exact ⟨hrf, by rw [rootMultiplicity_def, hrf, Finset.card_singleton]⟩

/-- **Nested root-chain structure**: the root fiber at `t.label` has cardinality
`t.rootMultiplicity τ t.label = t.nodeCount`. -/
theorem IsLeafTubing.rootMultiplicity_label_eq {t : OrderedTree α} (ht : t.IsDistinctLabels)
    {τ : Finset (Finset α)} (hτ : t.IsLeafTubing τ) :
    t.rootMultiplicity τ t.label = t.nodeCount := by
  have hsum := sum_rootMultiplicity ht hτ.isBinaryTubing
  rw [← Finset.add_sum_erase _ _ t.label_mem_vertexFinset] at hsum
  have herase :
      ∑ v ∈ t.vertexFinset.erase t.label, t.rootMultiplicity τ v = t.nodeCount - 1 := by
    calc ∑ v ∈ t.vertexFinset.erase t.label, t.rootMultiplicity τ v
        = ∑ _v ∈ t.vertexFinset.erase t.label, 1 := by
          refine Finset.sum_congr rfl fun v hv ↦ ?_
          rw [Finset.mem_erase] at hv
          exact (hτ.rootMultiplicity_ne_label_eq_one ht hv.2 hv.1).2
      _ = (t.vertexFinset.erase t.label).card := by simp
      _ = t.nodeCount - 1 := by
          rw [Finset.card_erase_of_mem t.label_mem_vertexFinset,
            card_vertexFinset_of_isDistinctLabels ht]
  have hpos := t.one_le_nodeCount
  omega

/-- **Nested root-chain structure**: for every `k ∈ Finset.Icc 1 t.nodeCount`,
`t.rootFiber τ t.label` contains a unique tube of exact cardinality `k`. -/
theorem IsLeafTubing.exists_unique_mem_rootFiber_card {t : OrderedTree α} (ht : t.IsDistinctLabels)
    {τ : Finset (Finset α)} (hτ : t.IsLeafTubing τ) {k : ℕ} (hk : k ∈ Finset.Icc 1 t.nodeCount) :
    ∃! U : Finset α, U ∈ t.rootFiber τ t.label ∧ U.card = k := by
  have hinj : Set.InjOn Finset.card (t.rootFiber τ t.label : Set (Finset α)) := by
    intro C₁ hC₁ C₂ hC₂ hcard
    by_contra hne
    rcases rootFiber_pairwise_ssubset_or ht hτ.isBinaryTubing hC₁ hC₂ hne with h12 | h21
    · have := Finset.card_lt_card h12; omega
    · have := Finset.card_lt_card h21; omega
  have hsub : (t.rootFiber τ t.label).image Finset.card ⊆ Finset.Icc 1 t.nodeCount := by
    intro c hc
    obtain ⟨C, hC, rfl⟩ := Finset.mem_image.mp hc
    have hCt := hτ.isBinaryTubing.isTube (mem_rootFiber_iff.mp hC).1
    rw [Finset.mem_Icc]
    refine ⟨hCt.nonempty.card_pos, ?_⟩
    rw [← card_vertexFinset_of_isDistinctLabels ht]
    exact Finset.card_le_card hCt.subset_vertexFinset
  have heq_img : (t.rootFiber τ t.label).image Finset.card = Finset.Icc 1 t.nodeCount := by
    refine Finset.eq_of_subset_of_card_le hsub ?_
    rw [Finset.card_image_of_injOn hinj, ← rootMultiplicity_def,
      hτ.rootMultiplicity_label_eq ht, Nat.card_Icc]
    omega
  have hk_img : k ∈ (t.rootFiber τ t.label).image Finset.card := heq_img.symm ▸ hk
  obtain ⟨U, hU, hUc⟩ := Finset.mem_image.mp hk_img
  exact ⟨U, ⟨hU, hUc⟩, fun U' ⟨hU', hU'c⟩ ↦ hinj hU' hU (hU'c.trans hUc.symm)⟩

/-- In the root fiber `t.rootFiber τ t.label` of a leaf tubing, inclusion coincides with
cardinality comparison. -/
theorem IsLeafTubing.rootFiber_subset_iff_card_le {t : OrderedTree α} (ht : t.IsDistinctLabels)
    {τ : Finset (Finset α)} (hτ : t.IsLeafTubing τ) {U₁ U₂ : Finset α}
    (h₁ : U₁ ∈ t.rootFiber τ t.label) (h₂ : U₂ ∈ t.rootFiber τ t.label) :
    U₁ ⊆ U₂ ↔ U₁.card ≤ U₂.card := by
  refine ⟨Finset.card_le_card, fun hle ↦ ?_⟩
  by_cases hEq : U₁ = U₂
  · rw [hEq]
  · rcases rootFiber_pairwise_ssubset_or ht hτ.isBinaryTubing h₁ h₂ hEq with h12 | h21
    · exact h12.subset
    · have := Finset.card_lt_card h21
      omega

/-- **Nested root-chain decomposition**: every leaf tubing decomposes as
`t.rootFiber τ t.label ∪ t.vertexFinset.image singleton`. -/
theorem IsLeafTubing.eq_rootFiber_union_singletons {t : OrderedTree α} (ht : t.IsDistinctLabels)
    {τ : Finset (Finset α)} (hτ : t.IsLeafTubing τ) :
    τ = t.rootFiber τ t.label ∪ t.vertexFinset.image (singleton : α → Finset α) := by
  ext C
  simp only [Finset.mem_union, mem_rootFiber_iff, Finset.mem_image]
  constructor
  · intro hCτ
    have hCt := hτ.isBinaryTubing.isTube hCτ
    have hrt_mem := hCt.subset_vertexFinset (tubeRoot_mem ht hCt)
    by_cases hrt_eq : t.tubeRoot C = t.label
    · exact Or.inl ⟨hCτ, hrt_eq⟩
    · have hC_rf : C ∈ t.rootFiber τ (t.tubeRoot C) := mem_rootFiber_iff.mpr ⟨hCτ, rfl⟩
      rw [(hτ.rootMultiplicity_ne_label_eq_one ht hrt_mem hrt_eq).1, Finset.mem_singleton] at hC_rf
      exact Or.inr ⟨t.tubeRoot C, hrt_mem, hC_rf.symm⟩
  · rintro (⟨hCτ, _⟩ | ⟨v, hv, rfl⟩)
    · exact hCτ
    · exact singleton_mem_of_isBinaryTubing hτ.isBinaryTubing hv

/-- Sublevel vertex finset `{v ∈ t.vertexFinset | ℓ v ≤ k}` associated with a vertex labeling. -/
def sublevelTube (t : OrderedTree α) (ℓ : α → ℕ) (k : ℕ) : Finset α :=
  t.vertexFinset.filter fun v ↦ ℓ v ≤ k

/-- Definitional characterization of `OrderedTree.sublevelTube`. -/
theorem sublevelTube_def (t : OrderedTree α) (ℓ : α → ℕ) (k : ℕ) :
    t.sublevelTube ℓ k = t.vertexFinset.filter fun v ↦ ℓ v ≤ k := by
  rfl

@[simp, grind =]
theorem mem_sublevelTube_iff {t : OrderedTree α} {ℓ : α → ℕ} {k : ℕ} {v : α} :
    v ∈ t.sublevelTube ℓ k ↔ v ∈ t.vertexFinset ∧ ℓ v ≤ k :=
  Finset.mem_filter

/-- Leaf tubing `τ_ℓ` associated with an increasing labeling `ℓ`. -/
def tubingOfIncreasingLabeling (t : OrderedTree α) (ℓ : α → ℕ) : Finset (Finset α) :=
  (Finset.Icc 1 t.nodeCount).image (t.sublevelTube ℓ) ∪ t.vertexFinset.image singleton

/-- Definitional characterization of `OrderedTree.tubingOfIncreasingLabeling`. -/
theorem tubingOfIncreasingLabeling_def (t : OrderedTree α) (ℓ : α → ℕ) :
    t.tubingOfIncreasingLabeling ℓ =
      (Finset.Icc 1 t.nodeCount).image (t.sublevelTube ℓ) ∪ t.vertexFinset.image singleton := by
  rfl

private theorem card_sublevelTube {t : OrderedTree α} {ℓ : α → ℕ}
    (hℓ : t.IsIncreasingLabeling ℓ) {k : ℕ} (hk : k ≤ t.nodeCount) :
    (t.sublevelTube ℓ k).card = k := by
  have himg : (t.sublevelTube ℓ k).image ℓ = Finset.Icc 1 k := by
    ext j
    simp only [Finset.mem_image, mem_sublevelTube_iff, Finset.mem_Icc]
    constructor
    · rintro ⟨v, ⟨hv, hvk⟩, rfl⟩
      have hj := hℓ.1.mapsTo hv
      rw [Finset.mem_coe, Finset.mem_Icc] at hj
      exact ⟨hj.1, hvk⟩
    · rintro ⟨hj1, hjk⟩
      obtain ⟨v, hv, rfl⟩ :=
        hℓ.1.surjOn (Finset.mem_coe.mpr (Finset.mem_Icc.mpr ⟨hj1, hjk.trans hk⟩))
      exact ⟨v, ⟨hv, hjk⟩, rfl⟩
  have hsub : (t.sublevelTube ℓ k : Set α) ⊆ t.vertexFinset :=
    fun _ hv ↦ (mem_sublevelTube_iff.mp hv).1
  rw [← Finset.card_image_of_injOn (hℓ.1.injOn.mono hsub), himg, Nat.card_Icc]
  omega

private theorem isTube_sublevelTube {t : OrderedTree α} (ht : t.IsDistinctLabels) {ℓ : α → ℕ}
    (hℓ : t.IsIncreasingLabeling ℓ) {k : ℕ} (hk1 : 1 ≤ k) :
    t.IsTube (t.sublevelTube ℓ k) := by
  have hrt : t.label ∈ t.sublevelTube ℓ k := by
    rw [mem_sublevelTube_iff]
    exact ⟨t.label_mem_vertexFinset, by rw [hℓ.label_eq_one]; exact hk1⟩
  have hroots :
      ((t.sublevelTube ℓ k).filter fun u ↦ ∀ p ∈ t.sublevelTube ℓ k, (u, p) ∉ t.edgeFinset) =
        {t.label} := by
    ext u
    rw [Finset.mem_filter, Finset.mem_singleton]
    refine ⟨fun ⟨hu, hno⟩ ↦ ?_, fun hEq ↦ hEq ▸ ⟨hrt, fun p _ hp ↦ ?_⟩⟩
    · by_contra hne
      obtain ⟨p, hp⟩ := exists_parent_of_mem_vertexFinset_ne (mem_sublevelTube_iff.mp hu).1 hne
      have hp_sub : p ∈ t.sublevelTube ℓ k := by
        rw [mem_sublevelTube_iff]
        refine ⟨snd_mem_vertexFinset_of_mem_edgeFinset hp, ?_⟩
        exact le_trans (hℓ.2 u p hp).le (mem_sublevelTube_iff.mp hu).2
      exact hno p hp_sub hp
    · exact fst_not_label_of_mem_edgeFinset ht hp
  have hsum := card_inducedEdgeFinset_add_card_roots ht (t.sublevelTube ℓ k)
  rw [hroots, Finset.card_singleton] at hsum
  have hne : (t.sublevelTube ℓ k).Nonempty := ⟨t.label, hrt⟩
  have hpos := hne.card_pos
  exact (isTube_def _ _).mpr ⟨hne, fun _ hv ↦ (mem_sublevelTube_iff.mp hv).1, by omega⟩

/-- For any increasing labeling `ℓ` of a distinct-label tree `t`, `t.tubingOfIncreasingLabeling ℓ`
is a leaf tubing of `t`. -/
theorem isLeafTubing_tubingOfIncreasingLabeling {t : OrderedTree α} (ht : t.IsDistinctLabels)
    {ℓ : α → ℕ} (hℓ : t.IsIncreasingLabeling ℓ) :
    t.IsLeafTubing (t.tubingOfIncreasingLabeling ℓ) := by
  have hL : IsLaminar (t.tubingOfIncreasingLabeling ℓ) := by
    rw [isLaminar_def]
    intro A hA B hB hne
    rw [tubingOfIncreasingLabeling_def, Finset.mem_union, Finset.mem_image,
      Finset.mem_image] at hA hB
    rcases hA with ⟨i, _, rfl⟩ | ⟨v, _, rfl⟩ <;> rcases hB with ⟨j, _, rfl⟩ | ⟨w, _, rfl⟩
    · rcases le_total i j with hij | hji
      · exact Or.inl fun v hv ↦
          mem_sublevelTube_iff.mpr ⟨(mem_sublevelTube_iff.mp hv).1,
            le_trans (mem_sublevelTube_iff.mp hv).2 hij⟩
      · exact Or.inr fun v hv ↦
          mem_sublevelTube_iff.mpr ⟨(mem_sublevelTube_iff.mp hv).1,
            le_trans (mem_sublevelTube_iff.mp hv).2 hji⟩
    · obtain ⟨x, hx⟩ := hne
      rw [Finset.mem_inter, Finset.mem_singleton] at hx
      exact Or.inr (Finset.singleton_subset_iff.mpr (hx.2 ▸ hx.1))
    · obtain ⟨x, hx⟩ := hne
      rw [Finset.mem_inter, Finset.mem_singleton] at hx
      exact Or.inl (Finset.singleton_subset_iff.mpr (hx.1 ▸ hx.2))
    · obtain ⟨x, hx⟩ := hne
      rw [Finset.mem_inter, Finset.mem_singleton, Finset.mem_singleton] at hx
      rw [← hx.1, ← hx.2]
      exact Or.inl (Finset.Subset.refl _)
  have hT : ∀ U ∈ t.tubingOfIncreasingLabeling ℓ, t.IsTube U := by
    intro U hU
    rw [tubingOfIncreasingLabeling_def, Finset.mem_union, Finset.mem_image, Finset.mem_image] at hU
    rcases hU with ⟨k, hk, rfl⟩ | ⟨v, hv, rfl⟩
    · exact isTube_sublevelTube ht hℓ (Finset.mem_Icc.mp hk).1
    · exact isTube_singleton ht hv
  have hV : t.vertexFinset ∈ t.tubingOfIncreasingLabeling ℓ := by
    rw [tubingOfIncreasingLabeling_def, Finset.mem_union, Finset.mem_image]
    refine Or.inl ⟨t.nodeCount, Finset.mem_Icc.mpr ⟨t.one_le_nodeCount, le_rfl⟩, ?_⟩
    ext v
    rw [mem_sublevelTube_iff, and_iff_left_iff_imp]
    intro hv
    exact (Finset.mem_Icc.mp (Finset.mem_coe.mp (hℓ.1.mapsTo hv))).2
  have hbipart : ∀ A ∈ t.tubingOfIncreasingLabeling ℓ, 2 ≤ A.card →
      ∃ B₁ ∈ t.tubingOfIncreasingLabeling ℓ, ∃ B₂ ∈ t.tubingOfIncreasingLabeling ℓ,
        Disjoint B₁ B₂ ∧ B₁ ∪ B₂ = A := by
    intro A hA hA2
    rw [tubingOfIncreasingLabeling_def, Finset.mem_union, Finset.mem_image, Finset.mem_image] at hA
    rcases hA with ⟨k, hk, rfl⟩ | ⟨v, _, rfl⟩
    · rw [Finset.mem_Icc] at hk
      rw [card_sublevelTube hℓ hk.2] at hA2
      obtain ⟨x, hx, hxk⟩ := hℓ.1.surjOn (by rw [Finset.mem_coe, Finset.mem_Icc]; exact hk)
      refine ⟨t.sublevelTube ℓ (k - 1), ?_, {x}, ?_, ?_, ?_⟩
      · rw [tubingOfIncreasingLabeling_def, Finset.mem_union, Finset.mem_image]
        exact Or.inl ⟨k - 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, rfl⟩
      · rw [tubingOfIncreasingLabeling_def, Finset.mem_union]
        exact Or.inr (Finset.mem_image_of_mem _ hx)
      · rw [Finset.disjoint_singleton_right, mem_sublevelTube_iff, hxk]
        omega
      · ext v
        simp only [Finset.mem_union, mem_sublevelTube_iff, Finset.mem_singleton]
        constructor
        · rintro (⟨hv, hle⟩ | rfl)
          · exact ⟨hv, by omega⟩
          · exact ⟨hx, hxk.le⟩
        · rintro ⟨hv, hle⟩
          by_cases hvx : ℓ v = k
          · exact Or.inr (hℓ.1.injOn hv hx (hvx.trans hxk.symm))
          · exact Or.inl ⟨hv, by omega⟩
    · simp at hA2
  have hbin : t.IsBinaryTubing (t.tubingOfIncreasingLabeling ℓ) :=
    (isBinaryTubing_def _ _).mpr ⟨hL, hT, hV, hbipart⟩
  refine (isLeafTubing_def _ _).mpr ⟨hbin, fun A hA ↦ ?_⟩
  obtain ⟨hA_mem, hA2⟩ := mem_nonSingletonTubes_iff.mp hA
  rw [tubingOfIncreasingLabeling_def, Finset.mem_union, Finset.mem_image,
    Finset.mem_image] at hA_mem
  rcases hA_mem with ⟨k, hk, rfl⟩ | ⟨v, _, rfl⟩
  · rw [Finset.mem_Icc] at hk
    rw [card_sublevelTube hℓ hk.2] at hA2
    obtain ⟨x, hx, hxk⟩ := hℓ.1.surjOn (by rw [Finset.mem_coe, Finset.mem_Icc]; exact hk)
    have hB₁ : t.sublevelTube ℓ (k - 1) ∈ t.tubingOfIncreasingLabeling ℓ := by
      rw [tubingOfIncreasingLabeling_def, Finset.mem_union, Finset.mem_image]
      exact Or.inl ⟨k - 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, rfl⟩
    have hB₂ : ({x} : Finset α) ∈ t.tubingOfIncreasingLabeling ℓ := by
      rw [tubingOfIncreasingLabeling_def, Finset.mem_union]
      exact Or.inr (Finset.mem_image_of_mem _ hx)
    have hBdisj : Disjoint (t.sublevelTube ℓ (k - 1)) {x} := by
      rw [Finset.disjoint_singleton_right, mem_sublevelTube_iff, hxk]
      omega
    have hBun : t.sublevelTube ℓ (k - 1) ∪ {x} = t.sublevelTube ℓ k := by
      ext v
      simp only [Finset.mem_union, mem_sublevelTube_iff, Finset.mem_singleton]
      constructor
      · rintro (⟨hv, hle⟩ | rfl)
        · exact ⟨hv, by omega⟩
        · exact ⟨hx, hxk.le⟩
      · rintro ⟨hv, hle⟩
        by_cases hvx : ℓ v = k
        · exact Or.inr (hℓ.1.injOn hv hx (hvx.trans hxk.symm))
        · exact Or.inl ⟨hv, by omega⟩
    have hrt : t.tubeRoot (t.sublevelTube ℓ k) ∈ t.sublevelTube ℓ (k - 1) := by
      rw [tubeRoot_eq_label_of_label_mem ht (isTube_sublevelTube ht hℓ hk.1)
        (mem_sublevelTube_iff.mpr ⟨t.label_mem_vertexFinset, by rw [hℓ.label_eq_one]; exact hk.1⟩)]
      rw [mem_sublevelTube_iff, hℓ.label_eq_one]
      exact ⟨t.label_mem_vertexFinset, by omega⟩
    have hparts := upperPart_and_lowerPart_eq_of_bipartition hbin hB₁ hB₂ hBdisj hBun hrt
    rw [hparts.2, Finset.card_singleton]
  · simp at hA2

/-- Increasing vertex labeling `ℓ_τ` extracted from a leaf tubing `τ`:
`v ↦ t.nodeCount + 1 - ((t.rootFiber τ t.label).filter (v ∈ ·)).card` on `t.vertexFinset`
(and `0` outside `t.vertexFinset`). -/
noncomputable def labelingOfLeafTubing (t : OrderedTree α) (τ : Finset (Finset α)) (v : α) : ℕ :=
  if v ∈ t.vertexFinset then t.nodeCount + 1 - ((t.rootFiber τ t.label).filter (v ∈ ·)).card
  else 0

/-- Definitional characterization of `OrderedTree.labelingOfLeafTubing`. -/
theorem labelingOfLeafTubing_def (t : OrderedTree α) (τ : Finset (Finset α)) (v : α) :
    t.labelingOfLeafTubing τ v =
      if v ∈ t.vertexFinset then t.nodeCount + 1 - ((t.rootFiber τ t.label).filter (v ∈ ·)).card
      else 0 := by
  rfl

/-- Alternative count formula on `t.vertexFinset`: `t.labelingOfLeafTubing τ v` equals the number of
root-fiber tubes not containing `v`, plus `1`. -/
theorem labelingOfLeafTubing_eq_notMem_card_add_one {t : OrderedTree α} (ht : t.IsDistinctLabels)
    {τ : Finset (Finset α)} (hτ : t.IsLeafTubing τ) {v : α} (hv : v ∈ t.vertexFinset) :
    t.labelingOfLeafTubing τ v = ((t.rootFiber τ t.label).filter (v ∉ ·)).card + 1 := by
  have hpart := Finset.card_filter_add_card_filter_not (s := t.rootFiber τ t.label) (p := (v ∈ ·))
  rw [← rootMultiplicity_def, hτ.rootMultiplicity_label_eq ht] at hpart
  have hV_mem : t.vertexFinset ∈ (t.rootFiber τ t.label).filter (v ∈ ·) :=
    Finset.mem_filter.mpr
      ⟨mem_rootFiber_iff.mpr ⟨hτ.isBinaryTubing.vertexFinset_mem, tubeRoot_vertexFinset ht⟩, hv⟩
  have hpos : 1 ≤ ((t.rootFiber τ t.label).filter (v ∈ ·)).card :=
    Finset.card_pos.mpr ⟨t.vertexFinset, hV_mem⟩
  rw [labelingOfLeafTubing_def, ite_eq_left_iff.mpr fun h ↦ absurd hv h]
  omega

private theorem le_labelingOfLeafTubing_iff {t : OrderedTree α} (ht : t.IsDistinctLabels)
    {τ : Finset (Finset α)} (hτ : t.IsLeafTubing τ) {v : α} (hv : v ∈ t.vertexFinset)
    {U : Finset α} (hU : U ∈ t.rootFiber τ t.label) :
    t.labelingOfLeafTubing τ v ≤ U.card ↔ v ∈ U := by
  have hU_card : 1 ≤ U.card ∧ U.card ≤ t.nodeCount := by
    have hUt := hτ.isBinaryTubing.isTube (mem_rootFiber_iff.mp hU).1
    refine ⟨hUt.nonempty.card_pos, ?_⟩
    rw [← card_vertexFinset_of_isDistinctLabels ht]
    exact Finset.card_le_card hUt.subset_vertexFinset
  have hV_mem : t.vertexFinset ∈ (t.rootFiber τ t.label).filter (v ∈ ·) :=
    Finset.mem_filter.mpr
      ⟨mem_rootFiber_iff.mpr ⟨hτ.isBinaryTubing.vertexFinset_mem, tubeRoot_vertexFinset ht⟩, hv⟩
  have hpos_mem : 1 ≤ ((t.rootFiber τ t.label).filter (v ∈ ·)).card :=
    Finset.card_pos.mpr ⟨t.vertexFinset, hV_mem⟩
  have hle_total : ((t.rootFiber τ t.label).filter (v ∈ ·)).card ≤ t.nodeCount := by
    rw [← hτ.rootMultiplicity_label_eq ht, rootMultiplicity_def]
    exact Finset.card_filter_le _ _
  have hnot_eq : t.labelingOfLeafTubing τ v = ((t.rootFiber τ t.label).filter (v ∉ ·)).card + 1 :=
    labelingOfLeafTubing_eq_notMem_card_add_one ht hτ hv
  constructor
  · intro hle
    by_contra hvU
    have hsub : (t.rootFiber τ t.label).filter (·.card ≤ U.card) ⊆
        (t.rootFiber τ t.label).filter (v ∉ ·) := by
      intro W hW
      rw [Finset.mem_filter] at hW ⊢
      refine ⟨hW.1, fun hvW ↦ ?_⟩
      have hWU : W ⊆ U := (hτ.rootFiber_subset_iff_card_le ht hW.1 hU).mpr hW.2
      exact hvU (hWU hvW)
    have hsub_le := Finset.card_le_card hsub
    have himg : ((t.rootFiber τ t.label).filter (·.card ≤ U.card)).image Finset.card =
        Finset.Icc 1 U.card := by
      ext j
      simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_Icc]
      constructor
      · rintro ⟨W, ⟨hW, hWle⟩, rfl⟩
        exact ⟨(hτ.isBinaryTubing.isTube (mem_rootFiber_iff.mp hW).1).nonempty.card_pos, hWle⟩
      · rintro ⟨hj1, hjU⟩
        obtain ⟨W, ⟨hW, hWc⟩, _⟩ :=
          hτ.exists_unique_mem_rootFiber_card ht (Finset.mem_Icc.mpr ⟨hj1, hjU.trans hU_card.2⟩)
        exact ⟨W, ⟨hW, hWc ▸ hjU⟩, hWc⟩
    have hinj : Set.InjOn Finset.card
        (((t.rootFiber τ t.label).filter (·.card ≤ U.card)) : Set (Finset α)) := by
      intro W₁ hW₁ W₂ hW₂ hcard
      by_contra hne
      rcases rootFiber_pairwise_ssubset_or ht hτ.isBinaryTubing
          (Finset.mem_filter.mp hW₁).1 (Finset.mem_filter.mp hW₂).1 hne with h12 | h21
      · have := Finset.card_lt_card h12; omega
      · have := Finset.card_lt_card h21; omega
    have hcard_Icc : ((t.rootFiber τ t.label).filter (·.card ≤ U.card)).card = U.card := by
      rw [← Finset.card_image_of_injOn hinj, himg, Nat.card_Icc]
      omega
    rw [hnot_eq] at hle
    omega
  · intro hvU
    have hsub : (t.rootFiber τ t.label).filter (U.card ≤ ·.card) ⊆
        (t.rootFiber τ t.label).filter (v ∈ ·) := by
      intro W hW
      rw [Finset.mem_filter] at hW ⊢
      exact ⟨hW.1, (hτ.rootFiber_subset_iff_card_le ht hU hW.1).mpr hW.2 hvU⟩
    have himg : ((t.rootFiber τ t.label).filter (U.card ≤ ·.card)).image Finset.card =
        Finset.Icc U.card t.nodeCount := by
      ext j
      simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_Icc]
      constructor
      · rintro ⟨W, ⟨hW, hUle⟩, rfl⟩
        have hWt := hτ.isBinaryTubing.isTube (mem_rootFiber_iff.mp hW).1
        refine ⟨hUle, ?_⟩
        rw [← card_vertexFinset_of_isDistinctLabels ht]
        exact Finset.card_le_card hWt.subset_vertexFinset
      · rintro ⟨hUj, hjn⟩
        obtain ⟨W, ⟨hW, hWc⟩, _⟩ :=
          hτ.exists_unique_mem_rootFiber_card ht (Finset.mem_Icc.mpr ⟨hU_card.1.trans hUj, hjn⟩)
        exact ⟨W, ⟨hW, hWc ▸ hUj⟩, hWc⟩
    have hinj : Set.InjOn Finset.card
        (((t.rootFiber τ t.label).filter (U.card ≤ ·.card)) : Set (Finset α)) := by
      intro W₁ hW₁ W₂ hW₂ hcard
      by_contra hne
      rcases rootFiber_pairwise_ssubset_or ht hτ.isBinaryTubing
          (Finset.mem_filter.mp hW₁).1 (Finset.mem_filter.mp hW₂).1 hne with h12 | h21
      · have := Finset.card_lt_card h12; omega
      · have := Finset.card_lt_card h21; omega
    have hcard_Icc :
        ((t.rootFiber τ t.label).filter (U.card ≤ ·.card)).card = t.nodeCount + 1 - U.card := by
      rw [← Finset.card_image_of_injOn hinj, himg, Nat.card_Icc]
    have hle_mem := Finset.card_le_card hsub
    rw [hcard_Icc] at hle_mem
    rw [labelingOfLeafTubing_def, ite_eq_left_iff.mpr fun h ↦ absurd hv h]
    omega

/-- Infimum characterization: on `t.vertexFinset`, `t.labelingOfLeafTubing τ v` equals
`sInf {k : ℕ | 1 ≤ k ∧ k ≤ t.nodeCount ∧ ∃ U ∈ t.rootFiber τ t.label, U.card = k ∧ v ∈ U}`. -/
theorem labelingOfLeafTubing_eq_sInf {t : OrderedTree α} (ht : t.IsDistinctLabels)
    {τ : Finset (Finset α)} (hτ : t.IsLeafTubing τ) {v : α} (hv : v ∈ t.vertexFinset) :
    t.labelingOfLeafTubing τ v =
      sInf {k : ℕ | 1 ≤ k ∧ k ≤ t.nodeCount ∧ ∃ U ∈ t.rootFiber τ t.label, U.card = k ∧ v ∈ U} := by
  let S : Set ℕ :=
    {k : ℕ | 1 ≤ k ∧ k ≤ t.nodeCount ∧ ∃ U ∈ t.rootFiber τ t.label, U.card = k ∧ v ∈ U}
  have hV_mem : t.nodeCount ∈ S :=
    ⟨t.one_le_nodeCount, le_rfl, t.vertexFinset,
      mem_rootFiber_iff.mpr ⟨hτ.isBinaryTubing.vertexFinset_mem, tubeRoot_vertexFinset ht⟩,
      card_vertexFinset_of_isDistinctLabels ht, hv⟩
  have hbound : t.labelingOfLeafTubing τ v ≤ sInf S := by
    obtain ⟨_, _, U, hU, hUc, hvU⟩ := Nat.sInf_mem ⟨t.nodeCount, hV_mem⟩
    rw [← hUc]
    exact (le_labelingOfLeafTubing_iff ht hτ hv hU).mpr hvU
  have hmem : t.labelingOfLeafTubing τ v ∈ S := by
    have hk_range : 1 ≤ t.labelingOfLeafTubing τ v ∧ t.labelingOfLeafTubing τ v ≤ t.nodeCount := by
      have hpos_mem : 1 ≤ ((t.rootFiber τ t.label).filter (v ∈ ·)).card :=
        Finset.card_pos.mpr ⟨t.vertexFinset, Finset.mem_filter.mpr
          ⟨mem_rootFiber_iff.mpr
            ⟨hτ.isBinaryTubing.vertexFinset_mem, tubeRoot_vertexFinset ht⟩, hv⟩⟩
      have hle_total : ((t.rootFiber τ t.label).filter (v ∈ ·)).card ≤ t.nodeCount := by
        rw [← hτ.rootMultiplicity_label_eq ht, rootMultiplicity_def]
        exact Finset.card_filter_le _ _
      rw [labelingOfLeafTubing_def, ite_eq_left_iff.mpr fun h ↦ absurd hv h]
      omega
    obtain ⟨U, ⟨hU, hUc⟩, _⟩ :=
      hτ.exists_unique_mem_rootFiber_card ht (Finset.mem_Icc.mpr hk_range)
    have hvU : v ∈ U := (le_labelingOfLeafTubing_iff ht hτ hv hU).mp (by rw [hUc])
    exact ⟨hk_range.1, hk_range.2, U, hU, hUc, hvU⟩
  exact le_antisymm hbound (Nat.sInf_le hmem)

/-- For any leaf tubing `τ` of a distinct-label tree `t`, `t.labelingOfLeafTubing τ` is an
increasing labeling of `t`. -/
theorem isIncreasingLabeling_labelingOfLeafTubing {t : OrderedTree α} (ht : t.IsDistinctLabels)
    {τ : Finset (Finset α)} (hτ : t.IsLeafTubing τ) :
    t.IsIncreasingLabeling (t.labelingOfLeafTubing τ) := by
  have hmaps : Set.MapsTo (t.labelingOfLeafTubing τ) (t.vertexFinset : Set α)
      (Finset.Icc 1 t.nodeCount : Set ℕ) := by
    intro v hv
    rw [Finset.mem_coe, Finset.mem_Icc]
    have hpos_mem : 1 ≤ ((t.rootFiber τ t.label).filter (v ∈ ·)).card :=
      Finset.card_pos.mpr ⟨t.vertexFinset, Finset.mem_filter.mpr
        ⟨mem_rootFiber_iff.mpr ⟨hτ.isBinaryTubing.vertexFinset_mem, tubeRoot_vertexFinset ht⟩, hv⟩⟩
    have hle_total : ((t.rootFiber τ t.label).filter (v ∈ ·)).card ≤ t.nodeCount := by
      rw [← hτ.rootMultiplicity_label_eq ht, rootMultiplicity_def]
      exact Finset.card_filter_le _ _
    rw [labelingOfLeafTubing_def, ite_eq_left_iff.mpr fun h ↦ absurd (Finset.mem_coe.mp hv) h]
    omega
  have hsublevel : ∀ {k : ℕ} (hk : k ∈ Finset.Icc 1 t.nodeCount),
      ∃ U ∈ t.rootFiber τ t.label, U.card = k ∧
        ∀ v ∈ t.vertexFinset, t.labelingOfLeafTubing τ v ≤ k ↔ v ∈ U := by
    intro k hk
    obtain ⟨U, ⟨hU, hUc⟩, _⟩ := hτ.exists_unique_mem_rootFiber_card ht hk
    exact ⟨U, hU, hUc, fun v hv ↦ by
      simpa [hUc] using le_labelingOfLeafTubing_iff ht hτ hv hU⟩
  have hsurj : Set.SurjOn (t.labelingOfLeafTubing τ) (t.vertexFinset : Set α)
      (Finset.Icc 1 t.nodeCount : Set ℕ) := by
    intro k hk
    rw [Finset.mem_coe, Finset.mem_Icc] at hk
    obtain ⟨U, hU, hUc, hiff⟩ := hsublevel (Finset.mem_Icc.mpr hk)
    by_cases hk1 : k = 1
    · subst hk1
      have hU_eq : U = {t.label} := by
        have hsing := singleton_mem_rootFiber ht hτ.isBinaryTubing t.label_mem_vertexFinset
        exact (Finset.eq_of_subset_of_card_le (hsing.2 U hU)
          (by rw [hUc, Finset.card_singleton])).symm
      have hlt1 : t.labelingOfLeafTubing τ t.label ≤ 1 :=
        (hiff t.label t.label_mem_vertexFinset).mpr (hU_eq ▸ Finset.mem_singleton_self _)
      have hge1 : 1 ≤ t.labelingOfLeafTubing τ t.label :=
        (Finset.mem_Icc.mp (Finset.mem_coe.mp (hmaps t.label_mem_vertexFinset))).1
      exact ⟨t.label, t.label_mem_vertexFinset, by omega⟩
    · have hk2 : 2 ≤ k := by omega
      obtain ⟨U', hU', hU'c, hiff'⟩ :=
        hsublevel (Finset.mem_Icc.mpr ⟨by omega, hk.2.trans' (Nat.sub_le k 1)⟩)
      have hU'sub : U' ⊂ U := by
        rw [Finset.ssubset_iff_subset_ne]
        refine ⟨(hτ.rootFiber_subset_iff_card_le ht hU' hU).mpr (by omega), fun hEq ↦ ?_⟩
        rw [hEq, hUc] at hU'c
        omega
      obtain ⟨v, hvU, hvU'⟩ := Finset.exists_of_ssubset hU'sub
      have hv_V : v ∈ t.vertexFinset :=
        (hτ.isBinaryTubing.isTube (mem_rootFiber_iff.mp hU).1).subset_vertexFinset hvU
      have hle : t.labelingOfLeafTubing τ v ≤ k := (hiff v hv_V).mpr hvU
      have hgt : ¬ t.labelingOfLeafTubing τ v ≤ k - 1 := fun h ↦ hvU' ((hiff' v hv_V).mp h)
      exact ⟨v, hv_V, by omega⟩
  have hinj : Set.InjOn (t.labelingOfLeafTubing τ) (t.vertexFinset : Set α) := by
    have hcard : t.vertexFinset.card = (Finset.Icc 1 t.nodeCount).card := by
      rw [card_vertexFinset_of_isDistinctLabels ht, Nat.card_Icc]; omega
    exact Finset.injOn_of_surjOn_of_card_le (t.labelingOfLeafTubing τ) hmaps hsurj hcard.le
  refine (isIncreasingLabeling_def _ _).mpr ⟨⟨hmaps, hinj, hsurj⟩, fun u v huv ↦ ?_⟩
  have huV : u ∈ t.vertexFinset := fst_mem_vertexFinset_of_mem_edgeFinset huv
  have hvV : v ∈ t.vertexFinset := snd_mem_vertexFinset_of_mem_edgeFinset huv
  have huk := Finset.mem_Icc.mp (Finset.mem_coe.mp (hmaps huV))
  obtain ⟨U, hU, _, hiff⟩ := hsublevel (Finset.mem_Icc.mpr huk)
  have huU : u ∈ U := (hiff u huV).mp le_rfl
  have hune : u ≠ t.tubeRoot U := by
    rw [(mem_rootFiber_iff.mp hU).2]
    intro hEq
    exact fst_not_label_of_mem_edgeFinset ht (hEq ▸ huv)
  have hvU : v ∈ U := parent_mem_of_isTube_of_ne_tubeRoot ht
    (hτ.isBinaryTubing.isTube (mem_rootFiber_iff.mp hU).1) huU hune huv
  have hle : t.labelingOfLeafTubing τ v ≤ t.labelingOfLeafTubing τ u := (hiff v hvV).mpr hvU
  have hne_val : t.labelingOfLeafTubing τ v ≠ t.labelingOfLeafTubing τ u := fun hEq ↦
    ne_of_mem_edgeFinset ht huv (hinj hvV huV hEq).symm
  omega

/-- **Fixed-tree bijection**: for any distinct-label tree `t`,
`IncreasingLabeling t ≃ LeafTubing t`. -/
noncomputable def increasingLabelingEquivLeafTubing {t : OrderedTree α} (ht : t.IsDistinctLabels) :
    IncreasingLabeling t ≃ LeafTubing t where
  toFun ℓ :=
    ⟨t.tubingOfIncreasingLabeling ℓ,
      isLeafTubing_tubingOfIncreasingLabeling ht ℓ.isIncreasingLabeling⟩
  invFun τ := IncreasingLabeling.mkOfIsIncreasing t (t.labelingOfLeafTubing τ.tubes)
    (isIncreasingLabeling_labelingOfLeafTubing ht τ.isLeafTubing)
  left_inv ℓ := by
    apply IncreasingLabeling.ext
    intro v hv
    rw [IncreasingLabeling.mkOfIsIncreasing_apply_of_mem _ _ _ hv]
    have hτ := isLeafTubing_tubingOfIncreasingLabeling ht ℓ.isIncreasingLabeling
    have hℓ_inc := (isIncreasingLabeling_def _ _).mp ℓ.isIncreasingLabeling
    have hV_mem := Finset.mem_Icc.mp (Finset.mem_coe.mp (hℓ_inc.1.mapsTo hv))
    apply le_antisymm
    · have hsub_mem :
          t.sublevelTube ℓ (ℓ v) ∈ t.rootFiber (t.tubingOfIncreasingLabeling ℓ) t.label := by
        rw [mem_rootFiber_iff]
        refine ⟨?_, ?_⟩
        · rw [tubingOfIncreasingLabeling_def, Finset.mem_union, Finset.mem_image]
          exact Or.inl ⟨ℓ v, Finset.mem_Icc.mpr hV_mem, rfl⟩
        · exact tubeRoot_eq_label_of_label_mem ht
            (isTube_sublevelTube ht ℓ.isIncreasingLabeling hV_mem.1)
            (mem_sublevelTube_iff.mpr ⟨t.label_mem_vertexFinset,
              by rw [ℓ.isIncreasingLabeling.label_eq_one]; exact hV_mem.1⟩)
      have hcard := card_sublevelTube ℓ.isIncreasingLabeling hV_mem.2
      have hle := (le_labelingOfLeafTubing_iff ht hτ hv hsub_mem).mpr
        (mem_sublevelTube_iff.mpr ⟨hv, le_rfl⟩)
      rwa [hcard] at hle
    · have hlt := Finset.mem_Icc.mp (Finset.mem_coe.mp
        (((isIncreasingLabeling_def _ _).mp
          (isIncreasingLabeling_labelingOfLeafTubing ht hτ)).1.mapsTo hv))
      set k := t.labelingOfLeafTubing (t.tubingOfIncreasingLabeling ℓ) v
      obtain ⟨U, ⟨hU, hUc⟩, _⟩ := hτ.exists_unique_mem_rootFiber_card ht (Finset.mem_Icc.mpr hlt)
      have hvU : v ∈ U := (le_labelingOfLeafTubing_iff ht hτ hv hU).mp hUc.symm.le
      have hk_sub : t.sublevelTube ℓ k ∈ t.rootFiber (t.tubingOfIncreasingLabeling ℓ) t.label := by
        rw [mem_rootFiber_iff]
        refine ⟨?_, ?_⟩
        · rw [tubingOfIncreasingLabeling_def, Finset.mem_union, Finset.mem_image]
          exact Or.inl ⟨k, Finset.mem_Icc.mpr hlt, rfl⟩
        · exact tubeRoot_eq_label_of_label_mem ht
            (isTube_sublevelTube ht ℓ.isIncreasingLabeling hlt.1)
            (mem_sublevelTube_iff.mpr ⟨t.label_mem_vertexFinset,
              by rw [ℓ.isIncreasingLabeling.label_eq_one]; exact hlt.1⟩)
      have hk_card := card_sublevelTube ℓ.isIncreasingLabeling hlt.2
      obtain ⟨_, _, huniq⟩ := hτ.exists_unique_mem_rootFiber_card ht (Finset.mem_Icc.mpr hlt)
      have hU_eq : U = t.sublevelTube ℓ k :=
        (huniq U ⟨hU, hUc⟩).trans (huniq _ ⟨hk_sub, hk_card⟩).symm
      rw [hU_eq, mem_sublevelTube_iff] at hvU
      exact hvU.2
  right_inv τ := by
    apply LeafTubing.ext
    dsimp only
    set ℓ := IncreasingLabeling.mkOfIsIncreasing t (t.labelingOfLeafTubing τ.tubes)
      (isIncreasingLabeling_labelingOfLeafTubing ht τ.isLeafTubing)
    have hτ := τ.isLeafTubing
    rw [hτ.eq_rootFiber_union_singletons ht, tubingOfIncreasingLabeling_def]
    congr 1
    ext U
    simp only [Finset.mem_image, Finset.mem_Icc]
    constructor
    · rintro ⟨k, hk, rfl⟩
      obtain ⟨W, ⟨hW, hWc⟩, _⟩ := hτ.exists_unique_mem_rootFiber_card ht (Finset.mem_Icc.mpr hk)
      have hW_eq : t.sublevelTube ℓ k = W := by
        ext v
        rw [mem_sublevelTube_iff]
        constructor
        · rintro ⟨hv, hle⟩
          rw [IncreasingLabeling.mkOfIsIncreasing_apply_of_mem _ _ _ hv] at hle
          rw [← hWc] at hle
          exact (le_labelingOfLeafTubing_iff ht hτ hv hW).mp hle
        · intro hvW
          have hv : v ∈ t.vertexFinset :=
            (hτ.isBinaryTubing.isTube (mem_rootFiber_iff.mp hW).1).subset_vertexFinset hvW
          refine ⟨hv, ?_⟩
          rw [IncreasingLabeling.mkOfIsIncreasing_apply_of_mem _ _ _ hv, ← hWc]
          exact (le_labelingOfLeafTubing_iff ht hτ hv hW).mpr hvW
      rwa [hW_eq]
    · intro hU
      have hUt := hτ.isBinaryTubing.isTube (mem_rootFiber_iff.mp hU).1
      have hUc : U.card ∈ Finset.Icc 1 t.nodeCount := by
        rw [Finset.mem_Icc]
        refine ⟨hUt.nonempty.card_pos, ?_⟩
        rw [← card_vertexFinset_of_isDistinctLabels ht]
        exact Finset.card_le_card hUt.subset_vertexFinset
      refine ⟨U.card, Finset.mem_Icc.mp hUc, ?_⟩
      ext v
      rw [mem_sublevelTube_iff]
      constructor
      · rintro ⟨hv, hle⟩
        rw [IncreasingLabeling.mkOfIsIncreasing_apply_of_mem _ _ _ hv] at hle
        exact (le_labelingOfLeafTubing_iff ht hτ hv hU).mp hle
      · intro hvU
        have hv : v ∈ t.vertexFinset := hUt.subset_vertexFinset hvU
        refine ⟨hv, ?_⟩
        rw [IncreasingLabeling.mkOfIsIncreasing_apply_of_mem _ _ _ hv]
        exact (le_labelingOfLeafTubing_iff ht hτ hv hU).mpr hvU

@[simp, grind =]
theorem increasingLabelingEquivLeafTubing_apply_tubes {t : OrderedTree α}
    (ht : t.IsDistinctLabels) (ℓ : IncreasingLabeling t) :
    (increasingLabelingEquivLeafTubing ht ℓ).tubes = t.tubingOfIncreasingLabeling ℓ := by
  rfl

@[simp, grind =]
theorem increasingLabelingEquivLeafTubing_symm_apply_of_mem {t : OrderedTree α}
    (ht : t.IsDistinctLabels) (τ : t.LeafTubing) {v : α} (hv : v ∈ t.vertexFinset) :
    ((increasingLabelingEquivLeafTubing ht).symm τ) v = t.labelingOfLeafTubing τ.tubes v :=
  IncreasingLabeling.mkOfIsIncreasing_apply_of_mem t (t.labelingOfLeafTubing τ.tubes)
    (isIncreasingLabeling_labelingOfLeafTubing ht τ.isLeafTubing) hv

end LeafTubingsAndIncreasingLabelings

/-! ### Bijection with PORTs, Double-Factorial Sum, and Witnesses -/

section PORTBijectionAndWitnesses

private noncomputable def sigmaIncreasingLabelingEquivPORT (n : ℕ) :
    (u : {u : OrderedTree Unit // u ∈ planeTreesOfSize (n + 1)}) ×
      u.val.indexPreOrder.IncreasingLabeling ≃ PlaneOrientedRecursiveTree (n + 1) where
  toFun p :=
    let u := p.1.val
    let ℓ := p.2
    have hu_nc : u.nodeCount = n + 1 := mem_planeTreesOfSize_iff.mp p.1.property
    have hP0 :
        (u.indexPreOrder.map ℓ).IsPlaneOrientedRecursiveTree u.indexPreOrder.nodeCount :=
      (isIncreasingLabeling_iff_isPlaneOrientedRecursiveTree
        u.isDistinctLabels_indexPreOrder ℓ).mp ℓ.isIncreasingLabeling
    have hP : (u.indexPreOrder.map ℓ).IsPlaneOrientedRecursiveTree (n + 1) := by
      rwa [nodeCount_indexPreOrder u, hu_nc] at hP0
    PlaneOrientedRecursiveTree.mk (u.indexPreOrder.map ℓ) hP
  invFun P :=
    let u := P.val.map (fun _ ↦ ())
    have hu_mem : u ∈ planeTreesOfSize (n + 1) := by
      rw [mem_planeTreesOfSize_iff, nodeCount_map, P.nodeCount_eq]
    have hskel : u.indexPreOrder.map (fun _ ↦ ()) = P.val.map (fun _ ↦ ()) := by
      rw [map_unit_indexPreOrder]
    let f := preOrderRelabel u.indexPreOrder P.val
    have hf_map : u.indexPreOrder.map f = P.val :=
      map_preOrderRelabel u.isDistinctLabels_indexPreOrder hskel
    have hf_inc : u.indexPreOrder.IsIncreasingLabeling f := by
      rw [isIncreasingLabeling_iff_isPlaneOrientedRecursiveTree u.isDistinctLabels_indexPreOrder,
        hf_map, nodeCount_indexPreOrder, nodeCount_map, P.nodeCount_eq]
      exact P.isPORT
    ⟨⟨u, hu_mem⟩, IncreasingLabeling.mkOfIsIncreasing u.indexPreOrder f hf_inc⟩
  left_inv p := by
    rcases p with ⟨⟨u, hu⟩, ℓ⟩
    dsimp only
    have hdep :
        ∀ {u₁ u₂ : OrderedTree Unit} (h₁ : u₁ ∈ planeTreesOfSize (n + 1))
          (h₂ : u₂ ∈ planeTreesOfSize (n + 1)) (hu_eq' : u₁ = u₂)
          (ℓ₁ : u₁.indexPreOrder.IncreasingLabeling) (ℓ₂ : u₂.indexPreOrder.IncreasingLabeling),
          (∀ v ∈ u₂.indexPreOrder.vertexFinset, ℓ₁ v = ℓ₂ v) →
          (⟨⟨u₁, h₁⟩, ℓ₁⟩ :
            (u : {u : OrderedTree Unit // u ∈ planeTreesOfSize (n + 1)}) ×
              u.val.indexPreOrder.IncreasingLabeling) = ⟨⟨u₂, h₂⟩, ℓ₂⟩ := by
      intro u₁ u₂ h₁ h₂ hu_eq'
      subst hu_eq'
      intro ℓ₁ ℓ₂ hfun
      congr 1
      exact IncreasingLabeling.ext hfun
    refine hdep _ hu ?_ _ ℓ fun v hv ↦ ?_
    · rw [PlaneOrientedRecursiveTree.val_mk, map_comp, map_unit_indexPreOrder]
    · rw [IncreasingLabeling.mkOfIsIncreasing_apply_of_mem _ _ _
        (by rwa [PlaneOrientedRecursiveTree.val_mk, map_comp, map_unit_indexPreOrder])]
      rw [PlaneOrientedRecursiveTree.val_mk, map_comp, map_unit_indexPreOrder]
      exact preOrderRelabel_eq_of_map_eq rfl hv
  right_inv P := by
    apply PlaneOrientedRecursiveTree.ext
    dsimp only
    rw [PlaneOrientedRecursiveTree.val_mk]
    have hskel :
        (P.val.map (fun _ ↦ ())).indexPreOrder.map (fun _ ↦ ()) = P.val.map (fun _ ↦ ()) :=
      map_unit_indexPreOrder _
    refine Eq.trans (map_congr fun v hv ↦ ?_)
      (map_preOrderRelabel (P.val.map (fun _ ↦ ())).isDistinctLabels_indexPreOrder hskel)
    exact IncreasingLabeling.mkOfIsIncreasing_apply_of_mem _ _ _ (mem_vertexFinset_iff.mpr hv)

/-- **PORT–leaf-tubing bijection**:
for every `n : ℕ`, sending `(u, τ)` with `u ∈ planeTreesOfSize (n + 1)` and
`τ : u.indexPreOrder.LeafTubing` to
`u.indexPreOrder.map (u.indexPreOrder.labelingOfLeafTubing τ.tubes)`
defines a canonical bijection onto `PlaneOrientedRecursiveTree (n + 1)`. -/
noncomputable def sigmaLeafTubingEquivPORT (n : ℕ) :
    (u : {u : OrderedTree Unit // u ∈ planeTreesOfSize (n + 1)}) ×
      u.val.indexPreOrder.LeafTubing ≃ PlaneOrientedRecursiveTree (n + 1) :=
  (Equiv.sigmaCongrRight fun u ↦
    (increasingLabelingEquivLeafTubing u.val.isDistinctLabels_indexPreOrder).symm).trans
    (sigmaIncreasingLabelingEquivPORT n)

@[simp, grind =]
theorem sigmaLeafTubingEquivPORT_apply_val (n : ℕ)
    (p : (u : {u : OrderedTree Unit // u ∈ planeTreesOfSize (n + 1)}) ×
      u.val.indexPreOrder.LeafTubing) :
    (sigmaLeafTubingEquivPORT n p).val =
      p.1.val.indexPreOrder.map (p.1.val.indexPreOrder.labelingOfLeafTubing p.2.tubes) := by
  dsimp only [sigmaLeafTubingEquivPORT, Equiv.trans_apply, Equiv.sigmaCongrRight_apply,
    sigmaIncreasingLabelingEquivPORT, Equiv.coe_fn_mk]
  rw [PlaneOrientedRecursiveTree.val_mk]
  refine map_congr fun v hv ↦ ?_
  exact increasingLabelingEquivLeafTubing_symm_apply_of_mem
    p.1.val.isDistinctLabels_indexPreOrder p.2 (mem_vertexFinset_iff.mpr hv)

/-- Total number of leaf tubings across all unlabeled plane rooted trees on `n + 1` vertices
equals `Fintype.card (PlaneOrientedRecursiveTree (n + 1))`. -/
theorem sum_card_leafTubing_planeTreesOfSize (n : ℕ) :
    ∑ u ∈ planeTreesOfSize (n + 1), Fintype.card u.indexPreOrder.LeafTubing =
      Fintype.card (PlaneOrientedRecursiveTree (n + 1)) := by
  rw [← Fintype.card_congr (sigmaLeafTubingEquivPORT n), Fintype.card_sigma]
  exact (Finset.sum_coe_sort (planeTreesOfSize (n + 1))
    fun u ↦ Fintype.card u.indexPreOrder.LeafTubing).symm

/-- **Double-factorial leaf-tubing enumeration ( part 2)**:
for every `n: ℕ`, the total number of leaf tubings across all unlabeled plane rooted trees on
`n + 1` vertices equals `(2 * n - 1)‼`. -/
theorem sum_card_leafTubing_planeTreesOfSize_eq_doubleFactorial (n : ℕ) :
    ∑ u ∈ planeTreesOfSize (n + 1), Fintype.card u.indexPreOrder.LeafTubing = (2 * n - 1)‼ := by
  rw [sum_card_leafTubing_planeTreesOfSize, card_planeOrientedRecursiveTree_succ]

/-! ### Non-Vacuity and Sharpness Witnesses -/

private theorem ladderTwo_indexPreOrder_eq :
    (ladderTree 2).indexPreOrder = node 0 [node 1 [node 2 []]] := by
  rfl

private theorem ladderTwo_vertexFinset :
    (ladderTree 2).indexPreOrder.vertexFinset = {0, 1, 2} := by
  decide

private theorem ladderTwo_edgeFinset :
    (ladderTree 2).indexPreOrder.edgeFinset = {(1, 0), (2, 1)} := by
  decide

private theorem ladderTwo_isTube_zero_one :
    (ladderTree 2).indexPreOrder.IsTube {0, 1} := by
  refine (isTube_def _ _).mpr ⟨by decide, by rw [ladderTwo_vertexFinset]; decide, ?_⟩
  have hfilt : (ladderTree 2).indexPreOrder.inducedEdgeFinset {0, 1} = {(1, 0)} := by
    ext ⟨a, b⟩
    rw [mem_inducedEdgeFinset_iff, ladderTwo_edgeFinset]
    simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]
    omega
  rw [hfilt]; decide

private theorem ladderTwo_isTube_one_two :
    (ladderTree 2).indexPreOrder.IsTube {1, 2} := by
  refine (isTube_def _ _).mpr ⟨by decide, by rw [ladderTwo_vertexFinset]; decide, ?_⟩
  have hfilt : (ladderTree 2).indexPreOrder.inducedEdgeFinset {1, 2} = {(2, 1)} := by
    ext ⟨a, b⟩
    rw [mem_inducedEdgeFinset_iff, ladderTwo_edgeFinset]
    simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]
    omega
  rw [hfilt]; decide

/-- Positive witness: `{{0, 1, 2}, {0, 1}, {0}, {1}, {2}}` is a leaf tubing of
`(ladderTree 2).indexPreOrder`. -/
theorem exists_isLeafTubing :
    ∃ τ : Finset (Finset ℕ), (ladderTree 2).indexPreOrder.IsLeafTubing τ := by
  let t := (ladderTree 2).indexPreOrder
  have ht : t.IsDistinctLabels := (ladderTree 2).isDistinctLabels_indexPreOrder
  let τ : Finset (Finset ℕ) := {{0, 1, 2}, {0, 1}, {0}, {1}, {2}}
  have hbin : t.IsBinaryTubing τ := by
    refine (isBinaryTubing_def _ _).mpr
      ⟨by decide, fun U hU ↦ ?_, by rw [ladderTwo_vertexFinset]; decide, by decide⟩
    simp only [τ, Finset.mem_insert, Finset.mem_singleton] at hU
    rcases hU with rfl | rfl | rfl | rfl | rfl
    · rw [← show t.vertexFinset = {0, 1, 2} from ladderTwo_vertexFinset]
      exact isTube_vertexFinset ht
    · exact ladderTwo_isTube_zero_one
    · exact isTube_singleton ht (by rw [ladderTwo_vertexFinset]; decide)
    · exact isTube_singleton ht (by rw [ladderTwo_vertexFinset]; decide)
    · exact isTube_singleton ht (by rw [ladderTwo_vertexFinset]; decide)
  have hleaf : t.IsLeafTubing τ := by
    refine (isLeafTubing_def _ _).mpr ⟨hbin, fun A hA ↦ ?_⟩
    obtain ⟨hAτ, hA2⟩ := mem_nonSingletonTubes_iff.mp hA
    simp only [τ, Finset.mem_insert, Finset.mem_singleton] at hAτ
    rcases hAτ with rfl | rfl | rfl | rfl | rfl
    · have hrt : t.tubeRoot ({0, 1, 2} : Finset ℕ) ∈ ({0, 1} : Finset ℕ) := by
        rw [← ladderTwo_vertexFinset, tubeRoot_vertexFinset ht]
        exact Finset.mem_insert_self 0 {1}
      have hparts := upperPart_and_lowerPart_eq_of_bipartition hbin
        (A := {0, 1, 2}) (B₁ := {0, 1}) (B₂ := {2})
        (by simp [τ]) (by simp [τ]) (by decide) (by decide) hrt
      rw [hparts.2]
      decide
    · have hrt : t.tubeRoot ({0, 1} : Finset ℕ) ∈ ({0} : Finset ℕ) := by
        have hrt0 : t.tubeRoot ({0, 1} : Finset ℕ) = 0 := by
          refine (eq_tubeRoot_of_notMem_parent ht ladderTwo_isTube_zero_one (by decide) ?_).symm
          intro p _ hp
          rw [ladderTwo_edgeFinset] at hp
          simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at hp
          omega
        rw [hrt0]
        exact Finset.mem_singleton_self 0
      have hparts := upperPart_and_lowerPart_eq_of_bipartition hbin
        (A := {0, 1}) (B₁ := {0}) (B₂ := {1})
        (by simp [τ]) (by simp [τ]) (by decide) (by decide) hrt
      rw [hparts.2]
      decide
    · simp at hA2
    · simp at hA2
    · simp at hA2
  exact ⟨τ, hleaf⟩

/-- Negative sharpness witness: on `(ladderTree 2).indexPreOrder` (`node 0 [node 1 [node 2 []]]`),
the family `{{0, 1, 2}, {1, 2}, {0}, {1}, {2}}` is a binary tubing that is not a leaf tubing
(since the lower part of `{0, 1, 2}` is `{1, 2}` of cardinality `2`). -/
theorem exists_isBinaryTubing_not_isLeafTubing :
    ∃ τ : Finset (Finset ℕ),
      (ladderTree 2).indexPreOrder.IsBinaryTubing τ ∧
        ¬ (ladderTree 2).indexPreOrder.IsLeafTubing τ := by
  let t := (ladderTree 2).indexPreOrder
  have ht : t.IsDistinctLabels := (ladderTree 2).isDistinctLabels_indexPreOrder
  let τ : Finset (Finset ℕ) := {{0, 1, 2}, {1, 2}, {0}, {1}, {2}}
  have hbin : t.IsBinaryTubing τ := by
    refine (isBinaryTubing_def _ _).mpr
      ⟨by decide, fun U hU ↦ ?_, by rw [ladderTwo_vertexFinset]; decide, by decide⟩
    simp only [τ, Finset.mem_insert, Finset.mem_singleton] at hU
    rcases hU with rfl | rfl | rfl | rfl | rfl
    · rw [← show t.vertexFinset = {0, 1, 2} from ladderTwo_vertexFinset]
      exact isTube_vertexFinset ht
    · exact ladderTwo_isTube_one_two
    · exact isTube_singleton ht (by rw [ladderTwo_vertexFinset]; decide)
    · exact isTube_singleton ht (by rw [ladderTwo_vertexFinset]; decide)
    · exact isTube_singleton ht (by rw [ladderTwo_vertexFinset]; decide)
  have hnot : ¬ t.IsLeafTubing τ := by
    intro hleaf
    have hV_ns : ({0, 1, 2} : Finset ℕ) ∈ nonSingletonTubes τ :=
      mem_nonSingletonTubes_iff.mpr ⟨by simp [τ], by decide⟩
    have hrt : t.tubeRoot ({0, 1, 2} : Finset ℕ) ∈ ({0} : Finset ℕ) := by
      rw [← ladderTwo_vertexFinset, tubeRoot_vertexFinset ht]
      exact Finset.mem_singleton_self 0
    have hparts := upperPart_and_lowerPart_eq_of_bipartition hbin
      (A := {0, 1, 2}) (B₁ := {0}) (B₂ := {1, 2})
      (by simp [τ]) (by simp [τ]) (by decide) (by decide) hrt
    have hcard := hleaf.lowerPart_card_eq_one hV_ns
    rw [hparts.2] at hcard
    simp at hcard
  exact ⟨τ, hbin, hnot⟩

/-- Positive witness for `IsIncreasingLabeling`: `fun v ↦ v + 1` on
`(ladderTree 2).indexPreOrder`. -/
theorem exists_isIncreasingLabeling :
    ∃ ℓ : ℕ → ℕ, (ladderTree 2).indexPreOrder.IsIncreasingLabeling ℓ := by
  refine ⟨(· + 1), (isIncreasingLabeling_def _ _).mpr ⟨?_, fun u v huv ↦ ?_⟩⟩
  · rw [ladderTwo_vertexFinset, nodeCount_indexPreOrder, nodeCount_ladderTree]
    refine ⟨fun x hx ↦ ?_, fun x _ y _ h ↦ Nat.add_right_cancel h, fun k hk ↦ ?_⟩
    · simp only [Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton, Finset.mem_Icc] at hx ⊢
      omega
    · simp only [Finset.mem_coe, Finset.mem_Icc] at hk
      refine ⟨k - 1, ?_, by dsimp only; omega⟩
      simp only [Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton]
      omega
  · rw [ladderTwo_edgeFinset] at huv
    simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at huv
    omega

/-- Negative witness for `IsIncreasingLabeling`: the identity function fails the range condition on
`(ladderTree 2).indexPreOrder` since `id 0 = 0 ∉ Finset.Icc 1 3`. -/
theorem exists_not_isIncreasingLabeling :
    ∃ ℓ : ℕ → ℕ, ¬ (ladderTree 2).indexPreOrder.IsIncreasingLabeling ℓ := by
  refine ⟨id, fun h ↦ ?_⟩
  have h0 : (0 : ℕ) ∈ (ladderTree 2).indexPreOrder.vertexFinset := by
    rw [ladderTwo_vertexFinset]; decide
  have hmem := ((isIncreasingLabeling_def _ _).mp h).1.mapsTo h0
  simp at hmem

end PORTBijectionAndWitnesses

end OrderedTree

end
