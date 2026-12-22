module

public import PaperLib.Combinatorics.Digraph.Basic
public import Mathlib.Algebra.Order.Group.End

/-!
# Neighborhood Equivalence and Twin-Free Digraphs

This module develops out-neighborhood and in-neighborhood equivalence relations, their induced
vertex equivalence classes, twin-free digraphs, and digraph isomorphism transport on arbitrary
(possibly looped, empty, or infinite) vertex types `V`.

Two vertices `u v : V` in a digraph `D : Digraph V` are:
- *out-neighborhood equivalent* (`Digraph.SameOutNeighbor D u v`) if `D.outNeighborSet u =
  D.outNeighborSet v`;
- *in-neighborhood equivalent* (`Digraph.SameInNeighbor D u v`) if `D.inNeighborSet u =
  D.inNeighborSet v`;
- *twins* or *neighborhood equivalent* (`Digraph.SameNeighbor D u v`) if both hold.

A digraph `D` is *twin-free* (`Digraph.IsTwinFree D`) if distinct vertices cannot be twins,
equivalently if `D.inEquivClass v ∩ D.outEquivClass v = {v}` for every vertex `v : V`.

## Main declarations

- `Digraph.SameOutNeighbor`, `Digraph.SameInNeighbor`, `Digraph.SameNeighbor`,
  `Digraph.equivalence_sameOutNeighbor`, `Digraph.equivalence_sameInNeighbor`,
  `Digraph.equivalence_sameNeighbor`
- `Digraph.outEquivClass`, `Digraph.inEquivClass`, `Digraph.outEquivClass_eq_iff`,
  `Digraph.inEquivClass_eq_iff`, `Digraph.disjoint_or_eq_outEquivClass`,
  `Digraph.disjoint_or_eq_inEquivClass`
- `Digraph.IsTwinFree`, `Digraph.isTwinFree_iff_sameNeighbor_eq`,
  `Digraph.isTwinFree_iff_inter_eq_singleton`, `Digraph.isTwinFree_reverse_iff`
- `Digraph.Iso.image_outNeighborSet`, `Digraph.Iso.image_inNeighborSet`,
  `Digraph.Iso.sameOutNeighbor_iff`, `Digraph.Iso.sameInNeighbor_iff`,
  `Digraph.Iso.sameNeighbor_iff`, `Digraph.Iso.image_outEquivClass`,
  `Digraph.Iso.image_inEquivClass`, `Digraph.Iso.isTwinFree_iff`,
  `Digraph.Iso.toPermHom`, `Digraph.Iso.injective_toPermHom`
- `Digraph.exists_fin_two_isTwinFree`, `Digraph.exists_fin_two_not_isTwinFree`

## References

* Vineeth Chintala, *Centrality and Partition of Idempotents*, arXiv:2311.08404 (2023) (source
  licensed under CC BY 4.0).
-/

@[expose] public section

namespace Digraph

section NeighborhoodEquivalence
variable {V : Type*}

/-- Two vertices `u` and `v` in a digraph `D` are out-neighborhood equivalent if they share the
same out-neighborhood set `D.outNeighborSet u = D.outNeighborSet v`. -/
def SameOutNeighbor (D : Digraph V) (u v : V) : Prop :=
  D.outNeighborSet u = D.outNeighborSet v

/-- Definitional unfolding of `Digraph.SameOutNeighbor`. -/
lemma sameOutNeighbor_def (D : Digraph V) (u v : V) :
    D.SameOutNeighbor u v = (D.outNeighborSet u = D.outNeighborSet v) := rfl

/-- Two vertices are out-neighborhood equivalent if and only if they have the same outgoing
adjacencies to every vertex `w`. -/
@[grind =] theorem sameOutNeighbor_iff {D : Digraph V} {u v : V} :
    D.SameOutNeighbor u v ↔ ∀ w, D.Adj u w ↔ D.Adj v w := by
  rw [sameOutNeighbor_def, Set.ext_iff]; simp only [mem_outNeighborSet_iff]

/-- Extracting out-neighborhood set equality from `Digraph.SameOutNeighbor`. -/
theorem SameOutNeighbor.outNeighborSet_eq {D : Digraph V} {u v : V}
    (h : D.SameOutNeighbor u v) : D.outNeighborSet u = D.outNeighborSet v := h

/-- Out-neighborhood equivalence is reflexive. -/
@[refl] theorem SameOutNeighbor.refl (D : Digraph V) (v : V) : D.SameOutNeighbor v v := rfl

/-- Out-neighborhood equivalence is symmetric. -/
@[symm] theorem SameOutNeighbor.symm {D : Digraph V} {u v : V} (h : D.SameOutNeighbor u v) :
    D.SameOutNeighbor v u := Eq.symm h

/-- Out-neighborhood equivalence is transitive. -/
@[trans] theorem SameOutNeighbor.trans {D : Digraph V} {u v w : V}
    (h₁ : D.SameOutNeighbor u v) (h₂ : D.SameOutNeighbor v w) : D.SameOutNeighbor u w :=
  Eq.trans h₁ h₂

/-- `D.SameOutNeighbor` is an equivalence relation on `V`. -/
theorem equivalence_sameOutNeighbor (D : Digraph V) : Equivalence D.SameOutNeighbor :=
  ⟨SameOutNeighbor.refl D, fun h ↦ h.symm, fun h₁ h₂ ↦ h₁.trans h₂⟩

/-- Two vertices `u` and `v` in a digraph `D` are in-neighborhood equivalent if they share the
same in-neighborhood set `D.inNeighborSet u = D.inNeighborSet v`. -/
def SameInNeighbor (D : Digraph V) (u v : V) : Prop :=
  D.inNeighborSet u = D.inNeighborSet v

/-- Definitional unfolding of `Digraph.SameInNeighbor`. -/
lemma sameInNeighbor_def (D : Digraph V) (u v : V) :
    D.SameInNeighbor u v = (D.inNeighborSet u = D.inNeighborSet v) := rfl

/-- Two vertices are in-neighborhood equivalent if and only if they have the same incoming
adjacencies from every vertex `w`. -/
@[grind =] theorem sameInNeighbor_iff {D : Digraph V} {u v : V} :
    D.SameInNeighbor u v ↔ ∀ w, D.Adj w u ↔ D.Adj w v := by
  rw [sameInNeighbor_def, Set.ext_iff]; simp only [mem_inNeighborSet_iff]

/-- Extracting in-neighborhood set equality from `Digraph.SameInNeighbor`. -/
theorem SameInNeighbor.inNeighborSet_eq {D : Digraph V} {u v : V}
    (h : D.SameInNeighbor u v) : D.inNeighborSet u = D.inNeighborSet v := h

/-- In-neighborhood equivalence is reflexive. -/
@[refl] theorem SameInNeighbor.refl (D : Digraph V) (v : V) : D.SameInNeighbor v v := rfl

/-- In-neighborhood equivalence is symmetric. -/
@[symm] theorem SameInNeighbor.symm {D : Digraph V} {u v : V} (h : D.SameInNeighbor u v) :
    D.SameInNeighbor v u := Eq.symm h

/-- In-neighborhood equivalence is transitive. -/
@[trans] theorem SameInNeighbor.trans {D : Digraph V} {u v w : V}
    (h₁ : D.SameInNeighbor u v) (h₂ : D.SameInNeighbor v w) : D.SameInNeighbor u w :=
  Eq.trans h₁ h₂

/-- `D.SameInNeighbor` is an equivalence relation on `V`. -/
theorem equivalence_sameInNeighbor (D : Digraph V) : Equivalence D.SameInNeighbor :=
  ⟨SameInNeighbor.refl D, fun h ↦ h.symm, fun h₁ h₂ ↦ h₁.trans h₂⟩

/-- Two vertices `u` and `v` in a digraph `D` are twins (neighborhood equivalent) if they have
both the same out-neighborhood and the same in-neighborhood. -/
def SameNeighbor (D : Digraph V) (u v : V) : Prop :=
  D.SameOutNeighbor u v ∧ D.SameInNeighbor u v

/-- Definitional unfolding of `Digraph.SameNeighbor`. -/
lemma sameNeighbor_def (D : Digraph V) (u v : V) :
    D.SameNeighbor u v = (D.SameOutNeighbor u v ∧ D.SameInNeighbor u v) := rfl

/-- Characterization of `Digraph.SameNeighbor` as simultaneous out- and in-neighborhood
equivalence. -/
@[grind =] theorem sameNeighbor_iff {D : Digraph V} {u v : V} :
    D.SameNeighbor u v ↔ D.SameOutNeighbor u v ∧ D.SameInNeighbor u v := .rfl

/-- Twins share the same out-neighborhood. -/
theorem SameNeighbor.sameOutNeighbor {D : Digraph V} {u v : V} (h : D.SameNeighbor u v) :
    D.SameOutNeighbor u v := h.1

/-- Twins share the same in-neighborhood. -/
theorem SameNeighbor.sameInNeighbor {D : Digraph V} {u v : V} (h : D.SameNeighbor u v) :
    D.SameInNeighbor u v := h.2

/-- Neighborhood equivalence is reflexive. -/
@[refl] theorem SameNeighbor.refl (D : Digraph V) (v : V) : D.SameNeighbor v v := ⟨rfl, rfl⟩

/-- Neighborhood equivalence is symmetric. -/
@[symm] theorem SameNeighbor.symm {D : Digraph V} {u v : V} (h : D.SameNeighbor u v) :
    D.SameNeighbor v u := ⟨h.1.symm, h.2.symm⟩

/-- Neighborhood equivalence is transitive. -/
@[trans] theorem SameNeighbor.trans {D : Digraph V} {u v w : V}
    (h₁ : D.SameNeighbor u v) (h₂ : D.SameNeighbor v w) : D.SameNeighbor u w :=
  ⟨h₁.1.trans h₂.1, h₁.2.trans h₂.2⟩

/-- `D.SameNeighbor` is an equivalence relation on `V`. -/
theorem equivalence_sameNeighbor (D : Digraph V) : Equivalence D.SameNeighbor :=
  ⟨SameNeighbor.refl D, fun h ↦ h.symm, fun h₁ h₂ ↦ h₁.trans h₂⟩

/-- Out-neighborhood equivalence in `D.reverse` is in-neighborhood equivalence in `D`. -/
@[simp] theorem sameOutNeighbor_reverse_iff {D : Digraph V} {u v : V} :
    D.reverse.SameOutNeighbor u v ↔ D.SameInNeighbor u v := by
  simp only [sameOutNeighbor_def, sameInNeighbor_def, outNeighborSet_reverse]

/-- In-neighborhood equivalence in `D.reverse` is out-neighborhood equivalence in `D`. -/
@[simp] theorem sameInNeighbor_reverse_iff {D : Digraph V} {u v : V} :
    D.reverse.SameInNeighbor u v ↔ D.SameOutNeighbor u v := by
  simp only [sameInNeighbor_def, sameOutNeighbor_def, inNeighborSet_reverse]

/-- Neighborhood equivalence is invariant under arc reversal. -/
@[simp] theorem sameNeighbor_reverse_iff {D : Digraph V} {u v : V} :
    D.reverse.SameNeighbor u v ↔ D.SameNeighbor u v := by
  rw [sameNeighbor_iff, sameNeighbor_iff, sameOutNeighbor_reverse_iff, sameInNeighbor_reverse_iff,
    and_comm]

end NeighborhoodEquivalence

section EquivClasses
variable {V : Type*}

/-- The out-neighborhood equivalence class `{u | D.SameOutNeighbor u v}` of a vertex `v` in `D`. -/
def outEquivClass (D : Digraph V) (v : V) : Set V :=
  {u : V | D.SameOutNeighbor u v}

/-- Definitional unfolding of `Digraph.outEquivClass`. -/
lemma outEquivClass_def (D : Digraph V) (v : V) :
    D.outEquivClass v = {u : V | D.SameOutNeighbor u v} := rfl

/-- Membership characterization for `Digraph.outEquivClass`. -/
@[simp, grind =] theorem mem_outEquivClass_iff {D : Digraph V} {u v : V} :
    u ∈ D.outEquivClass v ↔ D.SameOutNeighbor u v := .rfl

/-- Every vertex belongs to its own out-neighborhood equivalence class. -/
theorem self_mem_outEquivClass (D : Digraph V) (v : V) : v ∈ D.outEquivClass v :=
  SameOutNeighbor.refl D v

/-- Every out-neighborhood equivalence class is nonempty. -/
theorem outEquivClass_nonempty (D : Digraph V) (v : V) : (D.outEquivClass v).Nonempty :=
  ⟨v, self_mem_outEquivClass D v⟩

/-- Vertices in the same out-neighborhood equivalence class determine the same class. -/
theorem outEquivClass_eq_of_mem {D : Digraph V} {u v : V} (h : u ∈ D.outEquivClass v) :
    D.outEquivClass u = D.outEquivClass v := by
  ext w; exact ⟨fun hwu ↦ hwu.trans h, fun hwv ↦ hwv.trans h.symm⟩

/-- Two vertices have equal out-neighborhood equivalence classes if and only if they are
out-neighborhood equivalent. -/
theorem outEquivClass_eq_iff {D : Digraph V} {u v : V} :
    D.outEquivClass u = D.outEquivClass v ↔ D.SameOutNeighbor u v :=
  ⟨fun h ↦ mem_outEquivClass_iff.mp (h ▸ self_mem_outEquivClass D u),
    outEquivClass_eq_of_mem⟩

/-- Any two out-neighborhood equivalence classes are either disjoint or equal. -/
theorem disjoint_or_eq_outEquivClass (D : Digraph V) (u v : V) :
    Disjoint (D.outEquivClass u) (D.outEquivClass v) ∨ D.outEquivClass u = D.outEquivClass v := by
  by_cases h : ∃ w, w ∈ D.outEquivClass u ∧ w ∈ D.outEquivClass v
  · rcases h with ⟨w, hwu, hwv⟩
    exact .inr ((outEquivClass_eq_of_mem hwu).symm.trans (outEquivClass_eq_of_mem hwv))
  · exact .inl (Set.disjoint_left.mpr fun w hwu hwv ↦ h ⟨w, hwu, hwv⟩)

/-- The in-neighborhood equivalence class `{u | D.SameInNeighbor u v}` of a vertex `v` in `D`. -/
def inEquivClass (D : Digraph V) (v : V) : Set V :=
  {u : V | D.SameInNeighbor u v}

/-- Definitional unfolding of `Digraph.inEquivClass`. -/
lemma inEquivClass_def (D : Digraph V) (v : V) :
    D.inEquivClass v = {u : V | D.SameInNeighbor u v} := rfl

/-- Membership characterization for `Digraph.inEquivClass`. -/
@[simp, grind =] theorem mem_inEquivClass_iff {D : Digraph V} {u v : V} :
    u ∈ D.inEquivClass v ↔ D.SameInNeighbor u v := .rfl

/-- Every vertex belongs to its own in-neighborhood equivalence class. -/
theorem self_mem_inEquivClass (D : Digraph V) (v : V) : v ∈ D.inEquivClass v :=
  SameInNeighbor.refl D v

/-- Every in-neighborhood equivalence class is nonempty. -/
theorem inEquivClass_nonempty (D : Digraph V) (v : V) : (D.inEquivClass v).Nonempty :=
  ⟨v, self_mem_inEquivClass D v⟩

/-- Vertices in the same in-neighborhood equivalence class determine the same class. -/
theorem inEquivClass_eq_of_mem {D : Digraph V} {u v : V} (h : u ∈ D.inEquivClass v) :
    D.inEquivClass u = D.inEquivClass v := by
  ext w; exact ⟨fun hwu ↦ hwu.trans h, fun hwv ↦ hwv.trans h.symm⟩

/-- Two vertices have equal in-neighborhood equivalence classes if and only if they are
in-neighborhood equivalent. -/
theorem inEquivClass_eq_iff {D : Digraph V} {u v : V} :
    D.inEquivClass u = D.inEquivClass v ↔ D.SameInNeighbor u v :=
  ⟨fun h ↦ mem_inEquivClass_iff.mp (h ▸ self_mem_inEquivClass D u), inEquivClass_eq_of_mem⟩

/-- Any two in-neighborhood equivalence classes are either disjoint or equal. -/
theorem disjoint_or_eq_inEquivClass (D : Digraph V) (u v : V) :
    Disjoint (D.inEquivClass u) (D.inEquivClass v) ∨ D.inEquivClass u = D.inEquivClass v := by
  by_cases h : ∃ w, w ∈ D.inEquivClass u ∧ w ∈ D.inEquivClass v
  · rcases h with ⟨w, hwu, hwv⟩
    exact .inr ((inEquivClass_eq_of_mem hwu).symm.trans (inEquivClass_eq_of_mem hwv))
  · exact .inl (Set.disjoint_left.mpr fun w hwu hwv ↦ h ⟨w, hwu, hwv⟩)

/-- The out-neighborhood equivalence class of `v` in `D.reverse` equals its in-neighborhood
equivalence class in `D`. -/
@[simp] theorem outEquivClass_reverse (D : Digraph V) (v : V) :
    D.reverse.outEquivClass v = D.inEquivClass v := by
  ext u; rw [mem_outEquivClass_iff, mem_inEquivClass_iff, sameOutNeighbor_reverse_iff]

/-- The in-neighborhood equivalence class of `v` in `D.reverse` equals its out-neighborhood
equivalence class in `D`. -/
@[simp] theorem inEquivClass_reverse (D : Digraph V) (v : V) :
    D.reverse.inEquivClass v = D.outEquivClass v := by
  ext u; rw [mem_inEquivClass_iff, mem_outEquivClass_iff, sameInNeighbor_reverse_iff]

end EquivClasses

section TwinFree
variable {V : Type*}

/-- A digraph `D` is twin-free if no two distinct vertices share both the same out-neighborhood
and the same in-neighborhood. -/
def IsTwinFree (D : Digraph V) : Prop :=
  ∀ ⦃u v : V⦄, D.SameOutNeighbor u v → D.SameInNeighbor u v → u = v

/-- Definitional unfolding of `Digraph.IsTwinFree`. -/
lemma isTwinFree_def (D : Digraph V) :
    D.IsTwinFree = ∀ ⦃u v : V⦄, D.SameOutNeighbor u v → D.SameInNeighbor u v → u = v :=
  rfl

/-- A digraph is twin-free if and only if simultaneous out- and in-neighborhood equivalence forces
vertex equality. -/
@[grind =] theorem isTwinFree_iff {D : Digraph V} :
    D.IsTwinFree ↔ ∀ ⦃u v : V⦄, D.SameOutNeighbor u v → D.SameInNeighbor u v → u = v :=
  .rfl

/-- A digraph is twin-free if and only if `D.SameNeighbor` implies equality. -/
theorem isTwinFree_iff_sameNeighbor_eq {D : Digraph V} :
    D.IsTwinFree ↔ ∀ ⦃u v : V⦄, D.SameNeighbor u v → u = v :=
  ⟨fun h _ _ huv ↦ h huv.1 huv.2, fun h _ _ hout hin ↦ h ⟨hout, hin⟩⟩

/-- In a twin-free digraph, every vertex is uniquely determined by the intersection of its in- and
out-neighborhood equivalence classes. -/
theorem IsTwinFree.inEquivClass_inter_outEquivClass_eq_singleton {D : Digraph V}
    (h : D.IsTwinFree) (v : V) : D.inEquivClass v ∩ D.outEquivClass v = {v} := by
  ext u
  exact ⟨fun ⟨hin, hout⟩ ↦ h hout hin, by
    rintro rfl; exact ⟨self_mem_inEquivClass D u, self_mem_outEquivClass D u⟩⟩

/-- A digraph is twin-free if and only if `D.inEquivClass v ∩ D.outEquivClass v = {v}` for every
vertex `v`. -/
theorem isTwinFree_iff_inter_eq_singleton {D : Digraph V} :
    D.IsTwinFree ↔ ∀ v, D.inEquivClass v ∩ D.outEquivClass v = {v} := by
  refine ⟨fun h ↦ h.inEquivClass_inter_outEquivClass_eq_singleton, fun h u v hout hin ↦ ?_⟩
  have hu : u ∈ D.inEquivClass v ∩ D.outEquivClass v := ⟨hin, hout⟩
  rw [h v] at hu; exact hu

/-- Arc reversal preserves and reflects being twin-free. -/
@[simp] theorem isTwinFree_reverse_iff {D : Digraph V} : D.reverse.IsTwinFree ↔ D.IsTwinFree := by
  refine ⟨fun h u v hout hin ↦ h (sameOutNeighbor_reverse_iff.mpr hin)
    (sameInNeighbor_reverse_iff.mpr hout), fun h u v hout hin ↦
    h (sameInNeighbor_reverse_iff.mp hin) (sameOutNeighbor_reverse_iff.mp hout)⟩

/-- Every digraph on a subsingleton (in particular, empty or one-vertex) carrier is twin-free. -/
theorem isTwinFree_of_subsingleton [Subsingleton V] (D : Digraph V) : D.IsTwinFree :=
  fun _ _ _ _ ↦ Subsingleton.elim _ _

/-- On any nontrivial vertex type, the empty digraph `⊥` is not twin-free. -/
theorem not_isTwinFree_bot [Nontrivial V] : ¬ (⊥ : Digraph V).IsTwinFree := by
  intro h; obtain ⟨u, v, huv⟩ := exists_pair_ne V
  exact huv (h (by rw [sameOutNeighbor_def, outNeighborSet_bot, outNeighborSet_bot])
    (by rw [sameInNeighbor_def, inNeighborSet_bot, inNeighborSet_bot]))

end TwinFree

section IsoTransport
variable {V W : Type*} {D : Digraph V} {E : Digraph W}

/-- A digraph isomorphism carries out-neighborhoods onto out-neighborhoods. -/
theorem Iso.image_outNeighborSet (φ : D.Iso E) (v : V) :
    φ '' D.outNeighborSet v = E.outNeighborSet (φ v) := by
  ext w; refine ⟨fun ⟨u, hu, hfu⟩ ↦ hfu ▸ φ.map_rel_iff.mpr hu, fun hw ↦ ?_⟩
  obtain ⟨u, rfl⟩ := φ.surjective w; exact ⟨u, φ.map_rel_iff.mp hw, rfl⟩

/-- A digraph isomorphism carries in-neighborhoods onto in-neighborhoods. -/
theorem Iso.image_inNeighborSet (φ : D.Iso E) (v : V) :
    φ '' D.inNeighborSet v = E.inNeighborSet (φ v) := by
  ext w; refine ⟨fun ⟨u, hu, hfu⟩ ↦ hfu ▸ φ.map_rel_iff.mpr hu, fun hw ↦ ?_⟩
  obtain ⟨u, rfl⟩ := φ.surjective w; exact ⟨u, φ.map_rel_iff.mp hw, rfl⟩

/-- Digraph isomorphisms preserve and reflect out-neighborhood equivalence. -/
theorem Iso.sameOutNeighbor_iff (φ : D.Iso E) (u v : V) :
    E.SameOutNeighbor (φ u) (φ v) ↔ D.SameOutNeighbor u v := by
  rw [sameOutNeighbor_def, sameOutNeighbor_def, ← φ.image_outNeighborSet u,
    ← φ.image_outNeighborSet v, Set.image_eq_image φ.injective]

/-- Digraph isomorphisms preserve and reflect in-neighborhood equivalence. -/
theorem Iso.sameInNeighbor_iff (φ : D.Iso E) (u v : V) :
    E.SameInNeighbor (φ u) (φ v) ↔ D.SameInNeighbor u v := by
  rw [sameInNeighbor_def, sameInNeighbor_def, ← φ.image_inNeighborSet u,
    ← φ.image_inNeighborSet v, Set.image_eq_image φ.injective]

/-- Digraph isomorphisms preserve and reflect neighborhood equivalence. -/
theorem Iso.sameNeighbor_iff (φ : D.Iso E) (u v : V) :
    E.SameNeighbor (φ u) (φ v) ↔ D.SameNeighbor u v := by
  rw [Digraph.sameNeighbor_iff, Digraph.sameNeighbor_iff, φ.sameOutNeighbor_iff,
    φ.sameInNeighbor_iff]

/-- A digraph isomorphism carries out-neighborhood equivalence classes onto out-neighborhood
equivalence classes. -/
theorem Iso.image_outEquivClass (φ : D.Iso E) (v : V) :
    φ '' D.outEquivClass v = E.outEquivClass (φ v) := by
  ext w
  refine ⟨fun ⟨u, hu, hfu⟩ ↦ hfu ▸ (φ.sameOutNeighbor_iff u v).mpr hu, fun hw ↦ ?_⟩
  obtain ⟨u, rfl⟩ := φ.surjective w; exact ⟨u, (φ.sameOutNeighbor_iff u v).mp hw, rfl⟩

/-- A digraph isomorphism carries in-neighborhood equivalence classes onto in-neighborhood
equivalence classes. -/
theorem Iso.image_inEquivClass (φ : D.Iso E) (v : V) :
    φ '' D.inEquivClass v = E.inEquivClass (φ v) := by
  ext w
  refine ⟨fun ⟨u, hu, hfu⟩ ↦ hfu ▸ (φ.sameInNeighbor_iff u v).mpr hu, fun hw ↦ ?_⟩
  obtain ⟨u, rfl⟩ := φ.surjective w; exact ⟨u, (φ.sameInNeighbor_iff u v).mp hw, rfl⟩

/-- Digraph isomorphisms preserve and reflect being twin-free. -/
theorem Iso.isTwinFree_iff (φ : D.Iso E) : D.IsTwinFree ↔ E.IsTwinFree := by
  constructor
  · intro h x y hout hin
    obtain ⟨u, rfl⟩ := φ.surjective x; obtain ⟨v, rfl⟩ := φ.surjective y
    exact congrArg φ (h ((φ.sameOutNeighbor_iff u v).mp hout)
      ((φ.sameInNeighbor_iff u v).mp hin))
  · intro h u v hout hin
    exact φ.injective (h ((φ.sameOutNeighbor_iff u v).mpr hout)
      ((φ.sameInNeighbor_iff u v).mpr hin))

/-- Faithful group homomorphism embedding the digraph automorphism group `D.Iso D` into
`Equiv.Perm V`. -/
def Iso.toPermHom (D : Digraph V) : (D.Iso D) →* Equiv.Perm V where
  toFun φ := φ.toEquiv
  map_one' := rfl
  map_mul' _ _ := rfl

/-- Definitional unfolding of `Digraph.Iso.toPermHom`. -/
lemma Iso.toPermHom_def (D : Digraph V) (φ : D.Iso D) :
    Iso.toPermHom D φ = φ.toEquiv := rfl

/-- Evaluation of `Digraph.Iso.toPermHom D φ` on a vertex `v : V`. -/
@[simp, grind =] theorem Iso.toPermHom_apply (φ : D.Iso D) (v : V) :
    Iso.toPermHom D φ v = φ v := rfl

/-- The canonical homomorphism `Digraph.Iso.toPermHom D` is injective. -/
theorem Iso.injective_toPermHom (D : Digraph V) : Function.Injective (Iso.toPermHom D) :=
  fun _ _ h ↦ RelIso.ext fun v ↦ Equiv.congr_fun h v

end IsoTransport

section Witnesses

/-- Nontrivial positive witness on `Fin 2`: the single-arc digraph `0 → 1` is twin-free, with `0`
and `1` having distinct out-neighborhoods and distinct in-neighborhoods. -/
theorem exists_fin_two_isTwinFree :
    ∃ D : Digraph (Fin 2),
      D.IsTwinFree ∧ ¬ D.SameOutNeighbor 0 1 ∧ ¬ D.SameInNeighbor 0 1 := by
  let D : Digraph (Fin 2) := ⟨fun u v ↦ u = 0 ∧ v = 1⟩
  have hnotOut : ¬ D.SameOutNeighbor 0 1 := fun h ↦ by
    have h01 : D.Adj 1 1 := (sameOutNeighbor_iff.mp h 1).mp ⟨rfl, rfl⟩
    exact Fin.zero_ne_one h01.1.symm
  have hnotIn : ¬ D.SameInNeighbor 0 1 := fun h ↦ by
    have h00 : D.Adj 0 0 := (sameInNeighbor_iff.mp h 0).mpr ⟨rfl, rfl⟩
    exact Fin.zero_ne_one h00.2
  refine ⟨D, ?_, hnotOut, hnotIn⟩
  intro u v hout _
  fin_cases u <;> fin_cases v
  · rfl
  · exact (hnotOut hout).elim
  · exact (hnotOut hout.symm).elim
  · rfl

/-- Nontrivial negative witness on `Fin 2`: in the empty digraph `⊥`, the distinct vertices `0`
and `1` share both out- and in-neighborhoods, so `⊥` is not twin-free. -/
theorem exists_fin_two_not_isTwinFree :
    ∃ D : Digraph (Fin 2),
      D.SameOutNeighbor 0 1 ∧ D.SameInNeighbor 0 1 ∧ ¬ D.IsTwinFree :=
  ⟨⊥, by rw [sameOutNeighbor_def, outNeighborSet_bot, outNeighborSet_bot],
    by rw [sameInNeighbor_def, inNeighborSet_bot, inNeighborSet_bot], not_isTwinFree_bot⟩

end Witnesses

end Digraph
