module

public import PaperLib.Combinatorics.Domination.Locating
public import Mathlib.Data.Set.Card

/-!
# Neighborhood Equivalence Relations, Partitions, and Representative Sets

Reusable foundations for neighborhood equivalence relations, equivalence classes, $X$-partitions
of vertex subsets, nontrivial equivalence classes, finite partition cardinality monotonicity and
rigidity, and sets of representatives (transversals) on canonical Mathlib `SimpleGraph` carriers
under standard Lean axioms.

## Main declarations

- **Neighborhood equivalence, classes, and partitions**: `SimpleGraph.locatingRel`,
  `SimpleGraph.locatingRel_equivalence`, `SimpleGraph.not_locatingRel_iff_distinguishes`,
  `SimpleGraph.locatingRel_iff_not_distinguishes`, `SimpleGraph.LocatingRel.anti`,
  `SimpleGraph.Iso.locatingRel_image_iff`, `SimpleGraph.locatingClass`,
  `SimpleGraph.locatingClass_eq_iff`, `SimpleGraph.disjoint_locatingClass_of_ne`,
  `SimpleGraph.locatingClass_anti_left`, `SimpleGraph.locatingPartition`,
  `SimpleGraph.pairwiseDisjoint_locatingPartition`, `SimpleGraph.sUnion_locatingPartition`,
  `SimpleGraph.nontrivialLocatingClasses`,
  `SimpleGraph.nontrivialLocatingClasses_eq_empty_iff`,
  `SimpleGraph.isLocatingSet_iff_nontrivialLocatingClasses_eq_empty`.
- **Finite partition cardinality and rigidity**:
  `SimpleGraph.ncard_locatingPartition_le_ncard`,
  `SimpleGraph.ncard_locatingPartition_mono_left`,
  `SimpleGraph.locatingPartition_eq_of_subset_of_ncard_eq`.
- **Sets of representatives (transversals)**: `SimpleGraph.IsLocatingRepSet`,
  `SimpleGraph.IsLocatingRepSet.ncard_inter_eq_one`,
  `SimpleGraph.IsLocatingRepSet.distinguishes_of_ne`,
  `SimpleGraph.IsLocatingRepSet.exists_mem_locatingRel`,
  `SimpleGraph.IsLocatingRepSet.bijOn_locatingClass`,
  `SimpleGraph.IsLocatingRepSet.ncard_eq`,
  `SimpleGraph.exists_isLocatingRepSet_inter_eq_singleton`,
  `SimpleGraph.exists_isLocatingRepSet`.

## References

* Nicolas Bousquet, Quentin Chuet, Victor Falgas-Ravry, Amaury Jacques, Laure Morelle, *A note
  on locating-dominating sets in twin-free graphs*, arXiv:2405.18162 (2024) (source licensed
  under CC BY 4.0).
-/

public section

open scoped Finset

namespace SimpleGraph

/-! ### 1. Neighborhood Equivalence, Classes, and Partitions -/

section EquivalenceAndPartition

variable {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}

/-- Two vertices `u` and `v` are **neighborhood-equivalent** relative to `X : Set V` in `G`
($u \sim_X v$) if $N_G(u) \cap X = N_G(v) \cap X$. -/
def locatingRel (G : SimpleGraph V) (X : Set V) (u v : V) : Prop :=
  G.neighborSet u ∩ X = G.neighborSet v ∩ X

theorem locatingRel_def (G : SimpleGraph V) (X : Set V) (u v : V) :
    G.locatingRel X u v = (G.neighborSet u ∩ X = G.neighborSet v ∩ X) := by rfl

@[grind =]
theorem locatingRel_iff {X : Set V} {u v : V} :
    G.locatingRel X u v ↔ G.neighborSet u ∩ X = G.neighborSet v ∩ X := Iff.rfl

@[refl, simp]
theorem locatingRel_refl (G : SimpleGraph V) (X : Set V) (u : V) :
    G.locatingRel X u u := locatingRel_iff.mpr rfl

@[symm]
theorem LocatingRel.symm {X : Set V} {u v : V} (h : G.locatingRel X u v) :
    G.locatingRel X v u := Eq.symm h

theorem locatingRel_comm {X : Set V} {u v : V} : G.locatingRel X u v ↔ G.locatingRel X v u :=
  ⟨LocatingRel.symm, LocatingRel.symm⟩

@[trans]
theorem LocatingRel.trans {X : Set V} {u v w : V} (huv : G.locatingRel X u v)
    (hvw : G.locatingRel X v w) : G.locatingRel X u w := Eq.trans huv hvw

/-- Neighborhood equivalence `G.locatingRel X` is an equivalence relation on `V`. -/
theorem locatingRel_equivalence (G : SimpleGraph V) (X : Set V) : Equivalence (G.locatingRel X) :=
  ⟨G.locatingRel_refl X, LocatingRel.symm, LocatingRel.trans⟩

/-- Negation of `G.locatingRel X u v` is equivalent to `G.Distinguishes X u v`. -/
theorem not_locatingRel_iff_distinguishes {X : Set V} {u v : V} :
    ¬ G.locatingRel X u v ↔ G.Distinguishes X u v := by
  rw [locatingRel_iff, distinguishes_iff]

/-- `G.locatingRel X u v` holds iff `X` does not distinguish `u` and `v`. -/
theorem locatingRel_iff_not_distinguishes {X : Set V} {u v : V} :
    G.locatingRel X u v ↔ ¬ G.Distinguishes X u v := by
  rw [locatingRel_iff, distinguishes_iff, not_ne_iff]

/-- Antitonicity of `SimpleGraph.locatingRel` in the test set `X`: equivalence over `X₂` implies
equivalence over any subset `X₁ ⊆ X₂`. -/
theorem LocatingRel.anti {X₁ X₂ : Set V} {u v : V} (hsub : X₁ ⊆ X₂) :
    G.locatingRel X₂ u v → G.locatingRel X₁ u v := fun h ↦ by
  rw [locatingRel_iff] at h ⊢
  rw [← Set.inter_eq_self_of_subset_right hsub, ← Set.inter_assoc, h, Set.inter_assoc]

/-- Every pair of vertices is neighborhood-equivalent relative to `∅`. -/
@[simp]
theorem locatingRel_empty (G : SimpleGraph V) (u v : V) : G.locatingRel ∅ u v := by
  simp [locatingRel_iff]

/-- Graph isomorphisms preserve and reflect `SimpleGraph.locatingRel` under direct image. -/
theorem Iso.locatingRel_image_iff (e : G ≃g H) {X : Set V} {u v : V} :
    H.locatingRel (e '' X) (e u) (e v) ↔ G.locatingRel X u v := by
  rw [locatingRel_iff_not_distinguishes, locatingRel_iff_not_distinguishes,
    e.distinguishes_image_iff]

/-- The **neighborhood equivalence class** $[u]_{X, Y} = \{v \in Y \mid v \sim_X u\}$ of `u` inside
`Y` with respect to `X`. -/
def locatingClass (G : SimpleGraph V) (X Y : Set V) (u : V) : Set V := {v ∈ Y | G.locatingRel X v u}

theorem locatingClass_def (G : SimpleGraph V) (X Y : Set V) (u : V) :
    G.locatingClass X Y u = {v ∈ Y | G.locatingRel X v u} := by rfl

@[simp, grind =]
theorem mem_locatingClass_iff {X Y : Set V} {u v : V} :
    v ∈ G.locatingClass X Y u ↔ v ∈ Y ∧ G.locatingRel X v u := Iff.rfl

/-- Every equivalence class $[u]_{X, Y}$ is contained in `Y`. -/
theorem locatingClass_subset {X Y : Set V} {u : V} : G.locatingClass X Y u ⊆ Y := fun _ hv ↦ hv.1

/-- Any vertex `u ∈ Y` belongs to its own equivalence class `[u]_{X, Y}`. -/
theorem mem_locatingClass_self {X Y : Set V} {u : V} (hu : u ∈ Y) : u ∈ G.locatingClass X Y u :=
  ⟨hu, G.locatingRel_refl X u⟩

/-- For `u ∈ Y`, the equivalence class `[u]_{X, Y}` is nonempty. -/
theorem locatingClass_nonempty {X Y : Set V} {u : V} (hu : u ∈ Y) :
    (G.locatingClass X Y u).Nonempty := ⟨u, mem_locatingClass_self hu⟩

/-- For `u ∈ Y`, the equivalence classes of `u` and `v` in `Y` coincide iff `u` and `v` are
`X`-equivalent. -/
theorem locatingClass_eq_iff {X Y : Set V} {u v : V} (hu : u ∈ Y) :
    G.locatingClass X Y u = G.locatingClass X Y v ↔ G.locatingRel X u v := by
  refine ⟨fun heq ↦ (heq ▸ mem_locatingClass_self hu).2, fun huv ↦ Set.ext fun w ↦ ?_⟩
  simp only [mem_locatingClass_iff]
  exact and_congr_right fun _ ↦
    ⟨fun hwu ↦ LocatingRel.trans hwu huv, fun hwv ↦ LocatingRel.trans hwv (LocatingRel.symm huv)⟩

/-- Distinct neighborhood equivalence classes in `Y` are disjoint. -/
theorem disjoint_locatingClass_of_ne {X Y : Set V} {u v : V}
    (hne : G.locatingClass X Y u ≠ G.locatingClass X Y v) :
    Disjoint (G.locatingClass X Y u) (G.locatingClass X Y v) := by
  rw [Set.disjoint_left]; intro w hwu hwv; refine hne (Set.ext fun z ↦ ?_)
  have huv : G.locatingRel X u v := LocatingRel.trans (LocatingRel.symm hwu.2) hwv.2
  simp only [mem_locatingClass_iff]
  exact and_congr_right fun _ ↦
    ⟨fun hzu ↦ LocatingRel.trans hzu huv, fun hzv ↦ LocatingRel.trans hzv (LocatingRel.symm huv)⟩

/-- Enlarging `X₁` to `X₂` refines equivalence classes: $[u]_{X₂, Y} \subseteq [u]_{X₁, Y}$. -/
theorem locatingClass_anti_left {X₁ X₂ : Set V} (hsub : X₁ ⊆ X₂) (Y : Set V) (u : V) :
    G.locatingClass X₂ Y u ⊆ G.locatingClass X₁ Y u :=
  fun _ hw ↦ ⟨hw.1, LocatingRel.anti hsub hw.2⟩

/-- Every equivalence class inside `∅` is empty. -/
@[simp]
theorem locatingClass_empty_right (G : SimpleGraph V) (X : Set V) (u : V) :
    G.locatingClass X ∅ u = ∅ := by ext; simp

/-- Relative to `∅`, every equivalence class on `Y` equals all of `Y`. -/
theorem locatingClass_empty_left (G : SimpleGraph V) (Y : Set V) (u : V) :
    G.locatingClass ∅ Y u = Y := by ext; simp

/-- The **$X$-partition** $\mathcal{P}_X(Y) = \{[y]_{X, Y} \mid y \in Y\}$ of `Y` into
neighborhood equivalence classes relative to `X`. -/
def locatingPartition (G : SimpleGraph V) (X Y : Set V) : Set (Set V) :=
  G.locatingClass X Y '' Y

theorem locatingPartition_def (G : SimpleGraph V) (X Y : Set V) :
    G.locatingPartition X Y = G.locatingClass X Y '' Y := by rfl

@[grind =]
theorem mem_locatingPartition_iff {X Y U : Set V} :
    U ∈ G.locatingPartition X Y ↔ ∃ y ∈ Y, G.locatingClass X Y y = U := Iff.rfl

/-- For `y ∈ Y`, `[y]_{X, Y}` belongs to `G.locatingPartition X Y`. -/
theorem locatingClass_mem_locatingPartition {X Y : Set V} {y : V} (hy : y ∈ Y) :
    G.locatingClass X Y y ∈ G.locatingPartition X Y := ⟨y, hy, rfl⟩

/-- Every part of `G.locatingPartition X Y` is nonempty. -/
theorem nonempty_of_mem_locatingPartition {X Y U : Set V}
    (hU : U ∈ G.locatingPartition X Y) : U.Nonempty := by
  obtain ⟨y, hy, rfl⟩ := hU; exact locatingClass_nonempty hy

/-- Every part of `G.locatingPartition X Y` is a subset of `Y`. -/
theorem subset_of_mem_locatingPartition {X Y U : Set V}
    (hU : U ∈ G.locatingPartition X Y) : U ⊆ Y := by
  obtain ⟨_, _, rfl⟩ := hU; exact locatingClass_subset

/-- Any element `u` of a class `U ∈ G.locatingPartition X Y` generates `U` as its equivalence
class `[u]_{X, Y} = U`. -/
theorem locatingClass_eq_of_mem_of_mem_locatingPartition {X Y U : Set V} {u : V}
    (hU : U ∈ G.locatingPartition X Y) (hu : u ∈ U) : G.locatingClass X Y u = U := by
  obtain ⟨_, _, rfl⟩ := hU; exact (locatingClass_eq_iff hu.1).mpr hu.2

/-- Any two elements of the same class `U ∈ G.locatingPartition X Y` are `X`-equivalent. -/
theorem locatingRel_of_mem_of_mem_locatingPartition {X Y U : Set V} {u v : V}
    (hU : U ∈ G.locatingPartition X Y) (hu : u ∈ U) (hv : v ∈ U) : G.locatingRel X u v := by
  obtain ⟨_, _, rfl⟩ := hU; exact LocatingRel.trans hu.2 (LocatingRel.symm hv.2)

/-- The classes in `G.locatingPartition X Y` are pairwise disjoint. -/
theorem pairwiseDisjoint_locatingPartition (G : SimpleGraph V) (X Y : Set V) :
    (G.locatingPartition X Y).PairwiseDisjoint id := by
  rintro _ ⟨_, _, rfl⟩ _ ⟨_, _, rfl⟩ hne; exact disjoint_locatingClass_of_ne hne

/-- The classes in `G.locatingPartition X Y` cover `Y`. -/
theorem sUnion_locatingPartition (G : SimpleGraph V) (X Y : Set V) :
    ⋃₀ G.locatingPartition X Y = Y := by
  ext y; simp only [Set.mem_sUnion, mem_locatingPartition_iff]
  exact ⟨fun ⟨_, ⟨_, _, rfl⟩, hy⟩ ↦ hy.1,
    fun hy ↦ ⟨G.locatingClass X Y y, ⟨y, hy, rfl⟩, mem_locatingClass_self hy⟩⟩

/-- The `X`-partition of the empty set is empty. -/
@[simp]
theorem locatingPartition_empty_right (G : SimpleGraph V) (X : Set V) :
    G.locatingPartition X ∅ = ∅ := Set.image_empty _

/-- `G.locatingPartition X Y` is empty iff `Y` is empty. -/
@[simp]
theorem locatingPartition_eq_empty_iff {X Y : Set V} :
    G.locatingPartition X Y = ∅ ↔ Y = ∅ := Set.image_eq_empty

/-- `G.locatingPartition X Y` is nonempty iff `Y` is nonempty. -/
theorem locatingPartition_nonempty_iff {X Y : Set V} :
    (G.locatingPartition X Y).Nonempty ↔ Y.Nonempty := Set.image_nonempty

/-- For a nonempty subset `Y`, the `∅`-partition of `Y` consists of the single block `{Y}`. -/
theorem locatingPartition_empty_left (G : SimpleGraph V) {Y : Set V} (hY : Y.Nonempty) :
    G.locatingPartition ∅ Y = {Y} := by
  ext U; rw [mem_locatingPartition_iff, Set.mem_singleton_iff]
  refine ⟨fun ⟨y, _, hUy⟩ ↦ ?_, fun hU ↦ ?_⟩
  · rw [← hUy, G.locatingClass_empty_left]
  · obtain ⟨y, hy⟩ := hY; exact ⟨y, hy, hU ▸ G.locatingClass_empty_left Y y⟩

/-- The collection of **nontrivial neighborhood equivalence classes** ($|U| \ge 2$) in
`G.locatingPartition X Y`. -/
def nontrivialLocatingClasses (G : SimpleGraph V) (X Y : Set V) : Set (Set V) :=
  {U ∈ G.locatingPartition X Y | U.Nontrivial}

theorem nontrivialLocatingClasses_def (G : SimpleGraph V) (X Y : Set V) :
    G.nontrivialLocatingClasses X Y = {U ∈ G.locatingPartition X Y | U.Nontrivial} := by rfl

@[simp, grind =]
theorem mem_nontrivialLocatingClasses_iff {X Y U : Set V} :
    U ∈ G.nontrivialLocatingClasses X Y ↔ U ∈ G.locatingPartition X Y ∧ U.Nontrivial := Iff.rfl

/-- Every nontrivial locating class belongs to `G.locatingPartition X Y`. -/
theorem nontrivialLocatingClasses_subset_locatingPartition {X Y : Set V} :
    G.nontrivialLocatingClasses X Y ⊆ G.locatingPartition X Y := fun _ h ↦ h.1

/-- `G.locatingPartition X Y` has no nontrivial classes iff `G.locatingRel X` separates all
distinct elements of `Y`. -/
theorem nontrivialLocatingClasses_eq_empty_iff {X Y : Set V} :
    G.nontrivialLocatingClasses X Y = ∅ ↔
      ∀ ⦃u⦄, u ∈ Y → ∀ ⦃v⦄, v ∈ Y → G.locatingRel X u v → u = v := by
  rw [Set.eq_empty_iff_forall_notMem]
  refine ⟨fun h u hu v hv huv ↦ by_contra fun hne ↦ ?_, fun hinj U ⟨hU, u, hu, v, hv, hne⟩ ↦ ?_⟩
  · exact h (G.locatingClass X Y v)
      ⟨locatingClass_mem_locatingPartition hv, u, ⟨hu, huv⟩, v, mem_locatingClass_self hv, hne⟩
  · exact hne (hinj (subset_of_mem_locatingPartition hU hu)
      (subset_of_mem_locatingPartition hU hv)
      (locatingRel_of_mem_of_mem_locatingPartition hU hu hv))

/-- A subset `A` is a locating set of `G` iff `G.locatingPartition A Aᶜ` has no nontrivial
classes. -/
theorem isLocatingSet_iff_nontrivialLocatingClasses_eq_empty {A : Set V} :
    G.IsLocatingSet A ↔ G.nontrivialLocatingClasses A Aᶜ = ∅ := by
  simp only [nontrivialLocatingClasses_eq_empty_iff, isLocatingSet_iff, locatingRel_iff,
    Set.mem_compl_iff]

end EquivalenceAndPartition

section FinitePartitionCard

variable {V : Type*}

/-- On a finite vertex type, the number of classes in `G.locatingPartition X Y` is at most
`Y.ncard`. -/
theorem ncard_locatingPartition_le_ncard [Finite V] (G : SimpleGraph V) (X Y : Set V) :
    (G.locatingPartition X Y).ncard ≤ Y.ncard :=
  Set.ncard_image_le

/-- Monotonicity of partition cardinality under enlarging `X₁` to `X₂`. -/
theorem ncard_locatingPartition_mono_left [Finite V] {G : SimpleGraph V} {X₁ X₂ : Set V}
    (hsub : X₁ ⊆ X₂) (Y : Set V) :
    (G.locatingPartition X₁ Y).ncard ≤ (G.locatingPartition X₂ Y).ncard := by
  classical
  let f : Set V → Set V := fun W ↦ if h : W.Nonempty then G.locatingClass X₂ Y h.some else ∅
  refine Set.ncard_le_ncard_of_injOn f (fun W hW ↦ ?_) (fun W₁ hW₁ W₂ hW₂ heq ↦ ?_)
  · have hne : W.Nonempty := nonempty_of_mem_locatingPartition hW
    simpa only [f, dite_eq_left hne] using
      locatingClass_mem_locatingPartition (subset_of_mem_locatingPartition hW hne.some_mem)
  · have hne₁ : W₁.Nonempty := nonempty_of_mem_locatingPartition hW₁
    have hne₂ : W₂.Nonempty := nonempty_of_mem_locatingPartition hW₂
    simp only [f, dite_eq_left hne₁, dite_eq_left hne₂] at heq
    have hy₁ : hne₁.some ∈ Y := subset_of_mem_locatingPartition hW₁ hne₁.some_mem
    have hrel : G.locatingRel X₁ hne₁.some hne₂.some :=
      LocatingRel.anti hsub ((locatingClass_eq_iff hy₁).mp heq)
    rw [← locatingClass_eq_of_mem_of_mem_locatingPartition hW₁ hne₁.some_mem,
      ← locatingClass_eq_of_mem_of_mem_locatingPartition hW₂ hne₂.some_mem]
    exact (locatingClass_eq_iff hy₁).mpr hrel

/-- If `Z ⊆ A` induces the same number of equivalence classes on `B` as `A`, then the two
partitions coincide: `G.locatingPartition Z B = G.locatingPartition A B`. -/
theorem locatingPartition_eq_of_subset_of_ncard_eq [Finite V] {G : SimpleGraph V} {Z A B : Set V}
    (hZA : Z ⊆ A) (hcard : (G.locatingPartition Z B).ncard = (G.locatingPartition A B).ncard) :
    G.locatingPartition Z B = G.locatingPartition A B := by
  classical
  let π : ∀ U ∈ G.locatingPartition A B, Set V := fun U hU ↦
    G.locatingClass Z B (nonempty_of_mem_locatingPartition hU).some
  have hπ_eq : ∀ {U} (hU : U ∈ G.locatingPartition A B) {u}, u ∈ U →
      π U hU = G.locatingClass Z B u := fun {U} hU {u} hu ↦ by
    have hne := nonempty_of_mem_locatingPartition hU
    exact (locatingClass_eq_iff (subset_of_mem_locatingPartition hU hne.some_mem)).mpr
      (LocatingRel.anti hZA (locatingRel_of_mem_of_mem_locatingPartition hU hne.some_mem hu))
  have hπ_mem : ∀ U hU, π U hU ∈ G.locatingPartition Z B := fun U hU ↦ by
    have hne := nonempty_of_mem_locatingPartition hU
    exact locatingClass_mem_locatingPartition (subset_of_mem_locatingPartition hU hne.some_mem)
  have hπ_surj : ∀ W ∈ G.locatingPartition Z B, ∃ U hU, π U hU = W := by
    rintro _ ⟨b, hb, rfl⟩
    exact ⟨G.locatingClass A B b, locatingClass_mem_locatingPartition hb,
      hπ_eq (locatingClass_mem_locatingPartition hb) (mem_locatingClass_self hb)⟩
  have hπ_id : ∀ U (hU : U ∈ G.locatingPartition A B), π U hU = U := fun U hU ↦ by
    obtain ⟨u, hu⟩ := nonempty_of_mem_locatingPartition hU
    rw [hπ_eq hU hu, ← locatingClass_eq_of_mem_of_mem_locatingPartition hU hu]
    refine Set.Subset.antisymm (fun v hv ↦ ?_) (locatingClass_anti_left hZA B u)
    have hUv : G.locatingClass A B v ∈ G.locatingPartition A B :=
      locatingClass_mem_locatingPartition hv.1
    have hinj : G.locatingClass A B v = G.locatingClass A B u :=
      Set.inj_on_of_surj_on_of_ncard_le π hπ_mem hπ_surj hcard.symm.le hUv
        (locatingClass_mem_locatingPartition (subset_of_mem_locatingPartition hU hu))
        (by rw [hπ_eq hUv (mem_locatingClass_self hv.1),
          hπ_eq (locatingClass_mem_locatingPartition (subset_of_mem_locatingPartition hU hu))
            (mem_locatingClass_self (subset_of_mem_locatingPartition hU hu)),
          (locatingClass_eq_iff hv.1).mpr hv.2])
    exact hinj ▸ mem_locatingClass_self hv.1
  ext W
  refine ⟨fun hW ↦ ?_, fun hW ↦ hπ_id W hW ▸ hπ_mem W hW⟩
  obtain ⟨U, hU, rfl⟩ := hπ_surj W hW
  rwa [hπ_id U hU]

end FinitePartitionCard

/-! ### 2. Sets of Representatives -/

section Representatives

variable {V : Type*} {G : SimpleGraph V}

/-- A subset `R ⊆ Y` is a **set of representatives** (or transversal) for
`G.locatingPartition X Y` if `R` meets every class `U ∈ G.locatingPartition X Y` in a unique
vertex. -/
def IsLocatingRepSet (G : SimpleGraph V) (X Y R : Set V) : Prop :=
  R ⊆ Y ∧ ∀ U ∈ G.locatingPartition X Y, ∃! r, r ∈ R ∧ r ∈ U

theorem isLocatingRepSet_def (G : SimpleGraph V) (X Y R : Set V) :
    G.IsLocatingRepSet X Y R =
      (R ⊆ Y ∧ ∀ U ∈ G.locatingPartition X Y, ∃! r, r ∈ R ∧ r ∈ U) := by rfl

@[grind =]
theorem isLocatingRepSet_iff {X Y R : Set V} :
    G.IsLocatingRepSet X Y R ↔ R ⊆ Y ∧ ∀ U ∈ G.locatingPartition X Y, ∃! r, r ∈ R ∧ r ∈ U :=
  Iff.rfl

/-- Every set of representatives for `G.locatingPartition X Y` is contained in `Y`. -/
theorem IsLocatingRepSet.subset {X Y R : Set V} (hR : G.IsLocatingRepSet X Y R) : R ⊆ Y := hR.1

/-- A set of representatives `R` intersects each class `U ∈ G.locatingPartition X Y` in a set of
cardinality `1`. -/
theorem IsLocatingRepSet.ncard_inter_eq_one {X Y R U : Set V}
    (hR : G.IsLocatingRepSet X Y R) (hU : U ∈ G.locatingPartition X Y) : (R ∩ U).ncard = 1 := by
  obtain ⟨r, hr, huniq⟩ := hR.2 U hU
  have heq : R ∩ U = {r} := Set.ext fun x ↦ ⟨fun hx ↦ huniq x hx, fun hx ↦ hx.symm ▸ hr⟩
  rw [heq, Set.ncard_singleton]

/-- Distinct vertices in a set of representatives for `G.locatingPartition X Y` are distinguished
by `X`. -/
theorem IsLocatingRepSet.distinguishes_of_ne {X Y R : Set V} {r₁ r₂ : V}
    (hR : G.IsLocatingRepSet X Y R) (hr₁ : r₁ ∈ R) (hr₂ : r₂ ∈ R) (hne : r₁ ≠ r₂) :
    G.Distinguishes X r₁ r₂ := by
  rw [← not_locatingRel_iff_distinguishes]; intro hrel
  have hy₂ : r₂ ∈ Y := hR.subset hr₂
  have hU := locatingClass_mem_locatingPartition (G := G) (X := X) hy₂
  exact hne ((hR.2 _ hU).unique ⟨hr₁, hR.subset hr₁, hrel⟩ ⟨hr₂, mem_locatingClass_self hy₂⟩)

/-- Every vertex `y ∈ Y` is `X`-equivalent to some representative `r ∈ R`. -/
theorem IsLocatingRepSet.exists_mem_locatingRel {X Y R : Set V} {y : V}
    (hR : G.IsLocatingRepSet X Y R) (hy : y ∈ Y) : ∃ r ∈ R, G.locatingRel X r y := by
  obtain ⟨r, ⟨hrR, hrU⟩, _⟩ :=
    hR.2 (G.locatingClass X Y y) (locatingClass_mem_locatingPartition hy)
  exact ⟨r, hrR, hrU.2⟩

/-- Sending `r ↦ [r]_{X, Y}` defines a bijection from any representative set `R` onto
`G.locatingPartition X Y`. -/
theorem IsLocatingRepSet.bijOn_locatingClass {X Y R : Set V} (hR : G.IsLocatingRepSet X Y R) :
    Set.BijOn (G.locatingClass X Y) R (G.locatingPartition X Y) := by
  refine ⟨fun r hr ↦ locatingClass_mem_locatingPartition (hR.subset hr),
    fun r₁ hr₁ r₂ hr₂ heq ↦ by_contra fun hne ↦ ?_, fun U hU ↦ ?_⟩
  · exact not_locatingRel_iff_distinguishes.mpr (hR.distinguishes_of_ne hr₁ hr₂ hne)
      ((locatingClass_eq_iff (hR.subset hr₁)).mp heq)
  · obtain ⟨r, ⟨hrR, hrU⟩, _⟩ := hR.2 U hU
    exact ⟨r, hrR, locatingClass_eq_of_mem_of_mem_locatingPartition hU hrU⟩

/-- Every set of representatives `R` for `G.locatingPartition X Y` has the same `Set.ncard` as
`G.locatingPartition X Y`. -/
theorem IsLocatingRepSet.ncard_eq {X Y R : Set V} (hR : G.IsLocatingRepSet X Y R) :
    R.ncard = (G.locatingPartition X Y).ncard := hR.bijOn_locatingClass.ncard_eq

/-- For any class `U₀ ∈ G.locatingPartition X Y` and any prescribed vertex `u₀ ∈ U₀`, there exists
a set of representatives `R` for `G.locatingPartition X Y` meeting `U₀` solely at `u₀`. -/
theorem exists_isLocatingRepSet_inter_eq_singleton {G : SimpleGraph V} {X Y U₀ : Set V} {u₀ : V}
    (hU₀ : U₀ ∈ G.locatingPartition X Y) (hu₀ : u₀ ∈ U₀) :
    ∃ R, G.IsLocatingRepSet X Y R ∧ R ∩ U₀ = {u₀} := by
  classical
  let ρ : G.locatingPartition X Y → V := fun U ↦
    if U.val = U₀ then u₀ else (nonempty_of_mem_locatingPartition U.property).some
  have hρ_mem : ∀ U : G.locatingPartition X Y, ρ U ∈ U.val := fun U ↦ by
    dsimp only [ρ]; split_ifs with h; · exact h ▸ hu₀
    exact (nonempty_of_mem_locatingPartition U.property).some_mem
  have hinter : ∀ W (hW : W ∈ G.locatingPartition X Y),
      Set.range ρ ∩ W = {ρ ⟨W, hW⟩} := fun W hW ↦ by
    ext r; simp only [Set.mem_inter_iff, Set.mem_range, Set.mem_singleton_iff]
    refine ⟨?_, fun hr ↦ hr ▸ ⟨⟨⟨W, hW⟩, rfl⟩, hρ_mem ⟨W, hW⟩⟩⟩
    rintro ⟨⟨U, rfl⟩, hrW⟩
    exact congrArg ρ (Subtype.ext ((G.pairwiseDisjoint_locatingPartition X Y).elim U.property hW
      (Set.not_disjoint_iff.mpr ⟨ρ U, hρ_mem U, hrW⟩)))
  refine ⟨Set.range ρ, ⟨?_, fun W hW ↦ ⟨ρ ⟨W, hW⟩, ?_, fun r hr ↦ ?_⟩⟩, ?_⟩
  · rintro _ ⟨U, rfl⟩; exact subset_of_mem_locatingPartition U.property (hρ_mem U)
  · exact ⟨⟨⟨W, hW⟩, rfl⟩, hρ_mem ⟨W, hW⟩⟩
  · exact Set.mem_singleton_iff.mp (hinter W hW ▸ hr)
  · simpa only [ρ, ite_true] using hinter U₀ hU₀

/-- Every neighborhood partition `G.locatingPartition X Y` admits a set of representatives. -/
theorem exists_isLocatingRepSet (G : SimpleGraph V) (X Y : Set V) :
    ∃ R, G.IsLocatingRepSet X Y R := by
  rcases Y.eq_empty_or_nonempty with rfl | ⟨u₀, hu₀⟩
  · exact ⟨∅, Set.Subset.rfl, by simp⟩
  · obtain ⟨R, hR, _⟩ := exists_isLocatingRepSet_inter_eq_singleton
      (locatingClass_mem_locatingPartition (G := G) (X := X) hu₀) (mem_locatingClass_self hu₀)
    exact ⟨R, hR⟩

end Representatives

end SimpleGraph
