/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Combinatorics.GeneralPosition.IsometricCover

/-!
# Partition Characterization of General Position Sets

This module develops the Anand–Chandran–Changat–Klavžar–Thomas (2019) characterization of
general position sets `S : Set V` in a simple graph `G : SimpleGraph V` in terms of the
connected components of the induced subgraph `G.induce S`: `S` is a general position set if and
only if every component of `G.induce S` is a clique in `G` and the component vertex subsets form a
distance-constant, in-transitive partition of `S`. Both an unconditional extended-distance
formulation (`edist` + `Reachable`) and a connected finite-distance (`G.dist`) formulation are
established.

## Main declarations

- **Distance-constant and in-transitive partitions**: `SimpleGraph.IsDistanceConstant`,
  `SimpleGraph.isDistanceConstant_def`, `SimpleGraph.isDistanceConstant_iff`,
  `SimpleGraph.isDistanceConstant_empty`, `SimpleGraph.isDistanceConstant_singleton`,
  `SimpleGraph.Connected.isDistanceConstant_iff_dist`, `SimpleGraph.IsIntransitivePartition`,
  `SimpleGraph.isIntransitivePartition_def`, `SimpleGraph.isIntransitivePartition_iff`,
  `SimpleGraph.isIntransitivePartition_empty`, `SimpleGraph.isIntransitivePartition_singleton_iff`,
  `SimpleGraph.Connected.isIntransitivePartition_iff_dist`, `SimpleGraph.induceComponentSets`,
  `SimpleGraph.induceComponentSets_def`, `SimpleGraph.mem_induceComponentSets`,
  `SimpleGraph.induceComponentSets_empty`, `SimpleGraph.sUnion_induceComponentSets`.
- **Partition characterization theorems**:
  `SimpleGraph.isGeneralPositionSet_iff_induceComponentSets`,
  `SimpleGraph.Connected.isGeneralPositionSet_iff_components`.

## References

* Jing Tian, Sandi Klavžar, *General position sets, colinear sets, and Sierpiński product
  graphs*, arXiv:2404.05481 (2024) (source licensed under CC BY 4.0).
-/

public section

namespace SimpleGraph

open PaperLib.SimpleGraph

/-! ### 1. Distance-Constant and In-Transitive Partitions -/

section PartitionDefinitions

variable {V : Type*} {G : SimpleGraph V}

/-- A family `P` of vertex subsets of `G` is *distance-constant* if for any two distinct parts
`A, B ∈ P`, the extended distance `G.edist u v` is independent of `u ∈ A` and `v ∈ B`. -/
@[expose] def IsDistanceConstant (G : SimpleGraph V) (P : Set (Set V)) : Prop :=
  ∀ ⦃A B : Set V⦄, A ∈ P → B ∈ P → A ≠ B →
    ∀ ⦃u₁ u₂ : V⦄, u₁ ∈ A → u₂ ∈ A → ∀ ⦃v₁ v₂ : V⦄, v₁ ∈ B → v₂ ∈ B →
      G.edist u₁ v₁ = G.edist u₂ v₂

theorem isDistanceConstant_def (G : SimpleGraph V) (P : Set (Set V)) :
    G.IsDistanceConstant P = ∀ ⦃A B : Set V⦄, A ∈ P → B ∈ P → A ≠ B →
      ∀ ⦃u₁ u₂ : V⦄, u₁ ∈ A → u₂ ∈ A → ∀ ⦃v₁ v₂ : V⦄, v₁ ∈ B → v₂ ∈ B →
        G.edist u₁ v₁ = G.edist u₂ v₂ := rfl

-- `@[simp]` omitted so `empty` and `singleton` stay in `simpNF`.
@[grind =]
theorem isDistanceConstant_iff {P : Set (Set V)} :
    G.IsDistanceConstant P ↔ ∀ ⦃A B : Set V⦄, A ∈ P → B ∈ P → A ≠ B →
      ∀ ⦃u₁ u₂ : V⦄, u₁ ∈ A → u₂ ∈ A → ∀ ⦃v₁ v₂ : V⦄, v₁ ∈ B → v₂ ∈ B →
        G.edist u₁ v₁ = G.edist u₂ v₂ := Iff.rfl

@[simp] theorem isDistanceConstant_empty (G : SimpleGraph V) : G.IsDistanceConstant ∅ :=
  fun _ _ hA ↦ hA.elim

@[simp] theorem isDistanceConstant_singleton (G : SimpleGraph V) (A : Set V) :
    G.IsDistanceConstant {A} := fun _ _ hA hB hne ↦
  (hne ((Set.mem_singleton_iff.mp hA).trans (Set.mem_singleton_iff.mp hB).symm)).elim

/-- In a connected graph, distance-constancy is equivalently expressed via `G.dist`. -/
theorem Connected.isDistanceConstant_iff_dist (hG : G.Connected) {P : Set (Set V)} :
    G.IsDistanceConstant P ↔ ∀ ⦃A B : Set V⦄, A ∈ P → B ∈ P → A ≠ B →
      ∀ ⦃u₁ u₂ : V⦄, u₁ ∈ A → u₂ ∈ A → ∀ ⦃v₁ v₂ : V⦄, v₁ ∈ B → v₂ ∈ B →
        G.dist u₁ v₁ = G.dist u₂ v₂ := by
  simp only [isDistanceConstant_iff]
  refine forall₅_congr fun A B _ _ _ ↦ forall₂_congr fun u₁ u₂ ↦ forall₂_congr fun _ _ ↦
    forall₂_congr fun v₁ v₂ ↦ forall₂_congr fun _ _ ↦ ?_
  rw [← (hG u₁ v₁).coe_dist_eq_edist, ← (hG u₂ v₂).coe_dist_eq_edist, Nat.cast_inj]

/-- A family `P` of vertex subsets of `G` is an *in-transitive partition* if its members are
nonempty and pairwise disjoint, and no three distinct parts `A, B, C ∈ P` admit `a ∈ A, b ∈ B,
c ∈ C` with `a` reachable from `c` and `G.edist a b + G.edist b c = G.edist a c`. -/
@[expose] def IsIntransitivePartition (G : SimpleGraph V) (P : Set (Set V)) : Prop :=
  (∀ A ∈ P, A.Nonempty) ∧ P.PairwiseDisjoint id ∧
    ∀ ⦃A B C : Set V⦄, A ∈ P → B ∈ P → C ∈ P → A ≠ B → B ≠ C → A ≠ C →
      ∀ ⦃a b c : V⦄, a ∈ A → b ∈ B → c ∈ C →
        ¬ (G.Reachable a c ∧ G.edist a b + G.edist b c = G.edist a c)

theorem isIntransitivePartition_def (G : SimpleGraph V) (P : Set (Set V)) :
    G.IsIntransitivePartition P =
      ((∀ A ∈ P, A.Nonempty) ∧ P.PairwiseDisjoint id ∧
        ∀ ⦃A B C : Set V⦄, A ∈ P → B ∈ P → C ∈ P → A ≠ B → B ≠ C → A ≠ C →
          ∀ ⦃a b c : V⦄, a ∈ A → b ∈ B → c ∈ C →
            ¬ (G.Reachable a c ∧ G.edist a b + G.edist b c = G.edist a c)) := rfl

-- `@[simp]` omitted so `isIntransitivePartition_empty` stays in `simpNF`.
@[grind =]
theorem isIntransitivePartition_iff {P : Set (Set V)} :
    G.IsIntransitivePartition P ↔
      (∀ A ∈ P, A.Nonempty) ∧ P.PairwiseDisjoint id ∧
        ∀ ⦃A B C : Set V⦄, A ∈ P → B ∈ P → C ∈ P → A ≠ B → B ≠ C → A ≠ C →
          ∀ ⦃a b c : V⦄, a ∈ A → b ∈ B → c ∈ C →
            ¬ (G.Reachable a c ∧ G.edist a b + G.edist b c = G.edist a c) := Iff.rfl

@[simp] theorem isIntransitivePartition_empty (G : SimpleGraph V) : G.IsIntransitivePartition ∅ :=
  ⟨fun _ hA ↦ hA.elim, by simp, fun _ _ _ hA ↦ hA.elim⟩

/-- A singleton family `{A}` is an in-transitive partition if and only if `A` is nonempty. -/
theorem isIntransitivePartition_singleton_iff (G : SimpleGraph V) (A : Set V) :
    G.IsIntransitivePartition {A} ↔ A.Nonempty := by
  rw [isIntransitivePartition_iff]
  refine ⟨fun h ↦ h.1 A rfl, fun hA ↦
    ⟨fun B hB ↦ (Set.mem_singleton_iff.mp hB) ▸ hA, by simp, fun B C _ hB hC _ hBC ↦
      (hBC ((Set.mem_singleton_iff.mp hB).trans (Set.mem_singleton_iff.mp hC).symm)).elim⟩⟩

/-- In a connected graph, in-transitivity is equivalently expressed via
`G.dist a b + G.dist b c ≠ G.dist a c`. -/
theorem Connected.isIntransitivePartition_iff_dist (hG : G.Connected) {P : Set (Set V)} :
    G.IsIntransitivePartition P ↔
      (∀ A ∈ P, A.Nonempty) ∧ P.PairwiseDisjoint id ∧
        ∀ ⦃A B C : Set V⦄, A ∈ P → B ∈ P → C ∈ P → A ≠ B → B ≠ C → A ≠ C →
          ∀ ⦃a b c : V⦄, a ∈ A → b ∈ B → c ∈ C → G.dist a b + G.dist b c ≠ G.dist a c := by
  rw [isIntransitivePartition_iff]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦
    forall₃_congr fun A B C ↦ forall₃_congr fun _ _ _ ↦ forall₃_congr fun _ _ _ ↦
      forall₃_congr fun a b c ↦ forall₃_congr fun _ _ _ ↦ ?_
  rw [← (hG a b).coe_dist_eq_edist, ← (hG b c).coe_dist_eq_edist,
    ← (hG a c).coe_dist_eq_edist, ← Nat.cast_add, Nat.cast_inj]
  simp [hG a c]

/-- The set of vertex subsets corresponding to the connected components of `G.induce S`. -/
@[expose] def induceComponentSets (G : SimpleGraph V) (S : Set V) : Set (Set V) :=
  Set.range fun c : (G.induce S).ConnectedComponent ↦ Subtype.val '' c.supp

theorem induceComponentSets_def (G : SimpleGraph V) (S : Set V) :
    G.induceComponentSets S =
      Set.range fun c : (G.induce S).ConnectedComponent ↦ Subtype.val '' c.supp := rfl

theorem mem_induceComponentSets {S A : Set V} :
    A ∈ G.induceComponentSets S ↔
      ∃ c : (G.induce S).ConnectedComponent, Subtype.val '' c.supp = A := Iff.rfl

@[simp] theorem induceComponentSets_empty (G : SimpleGraph V) : G.induceComponentSets ∅ = ∅ := by
  ext A; simp only [mem_induceComponentSets, Set.mem_empty_iff_false, iff_false, not_exists]
  exact fun c _ ↦ c.nonempty_supp.elim fun x _ ↦ False.elim x.property

@[simp] theorem sUnion_induceComponentSets (G : SimpleGraph V) (S : Set V) :
    ⋃₀ G.induceComponentSets S = S := by
  ext v; simp only [Set.mem_sUnion, mem_induceComponentSets]
  exact ⟨fun ⟨_, ⟨c, rfl⟩, x, _, hx⟩ ↦ hx ▸ x.property, fun hv ↦
    ⟨_, ⟨(G.induce S).connectedComponentMk ⟨v, hv⟩, rfl⟩,
      ⟨v, hv⟩, ConnectedComponent.connectedComponentMk_mem, rfl⟩⟩

end PartitionDefinitions

/-! ### 2. Partition Characterization Theorems -/

section PartitionCharacterization

variable {V : Type*} {G : SimpleGraph V}

private lemma induceComponentSets_subset {S A : Set V} (hA : A ∈ G.induceComponentSets S) :
    A ⊆ S := by
  obtain ⟨_, rfl⟩ := mem_induceComponentSets.mp hA; rintro _ ⟨x, -, rfl⟩; exact x.property

private lemma induceComponentSets_nonempty {S A : Set V} (hA : A ∈ G.induceComponentSets S) :
    A.Nonempty := by
  obtain ⟨c, rfl⟩ := mem_induceComponentSets.mp hA; exact c.nonempty_supp.image _

private lemma induceComponentSets_pairwiseDisjoint (G : SimpleGraph V) (S : Set V) :
    (G.induceComponentSets S).PairwiseDisjoint id := by
  rintro A ⟨c₁, rfl⟩ B ⟨c₂, rfl⟩ hne
  have hdisj := pairwise_disjoint_supp_connectedComponent (G.induce S)
    (fun h ↦ hne (congrArg (fun c ↦ Subtype.val '' c.supp) h))
  exact Set.disjoint_left.mpr (by
    rintro _ ⟨x, hx, rfl⟩ ⟨y, hy, hxy⟩
    exact Set.disjoint_left.mp hdisj hx (Subtype.val_injective hxy ▸ hy))

private lemma mem_induceComponentSets_of_mem {S : Set V} {v : V} (hv : v ∈ S) :
    ∃ A ∈ G.induceComponentSets S, v ∈ A :=
  ⟨_, ⟨(G.induce S).connectedComponentMk ⟨v, hv⟩, rfl⟩,
    ⟨v, hv⟩, ConnectedComponent.connectedComponentMk_mem, rfl⟩

private lemma isClique_of_isGeneralPositionSet_mem_induceComponentSets {S A : Set V}
    (hS : G.IsGeneralPositionSet S) (hA : A ∈ G.induceComponentSets S) : G.IsClique A := by
  obtain ⟨c, rfl⟩ := mem_induceComponentSets.mp hA
  rintro x ⟨x', hx', rfl⟩ y ⟨y', hy', rfl⟩ hne
  have hreach : (G.induce S).Reachable x' y' := c.reachable_of_mem_supp hx' hy'
  obtain ⟨p, hp_len⟩ := hreach.exists_walk_length_eq_dist
  by_cases h1 : (G.induce S).dist x' y' = 1
  · exact induce_adj.mp (dist_eq_one_iff_adj.mp h1)
  · have hpos := hreach.pos_dist_of_ne (fun h ↦ hne (congrArg Subtype.val h))
    obtain ⟨x₀, a₀, b₀, hxa, hab, hnxb, hne_xb⟩ := Walk.exists_adj_adj_not_adj_ne hp_len (by omega)
    have hxa' : G.Adj x₀.val a₀.val := induce_adj.mp hxa
    have hab' : G.Adj a₀.val b₀.val := induce_adj.mp hab
    have hd_le : G.dist x₀.val b₀.val ≤ 2 := dist_le (Walk.cons hxa' (Walk.cons hab' Walk.nil))
    have hne_val : x₀.val ≠ b₀.val := fun h ↦ hne_xb (Subtype.ext h)
    have hgt1 := (hxa'.reachable.trans hab'.reachable).one_lt_dist_of_ne_of_not_adj
      hne_val (fun h ↦ hnxb (induce_adj.mpr h))
    have hbet : IsGeodesicBetween G x₀.val a₀.val b₀.val := by
      rw [isGeodesicBetween_iff_dist]
      refine ⟨hxa'.ne, hab'.ne, hne_val, hxa'.reachable, hab'.reachable, ?_⟩
      rw [dist_eq_one_iff_adj.mpr hxa', dist_eq_one_iff_adj.mpr hab']; omega
    exact (isGeneralPositionSet_iff_forall_not_isGeodesicBetween.mp hS x₀.property a₀.property
        b₀.property hbet).elim

private lemma isDistanceConstant_induceComponentSets_of_isGeneralPositionSet {S : Set V}
    (hS : G.IsGeneralPositionSet S) : G.IsDistanceConstant (G.induceComponentSets S) := by
  have hcl : ∀ A ∈ G.induceComponentSets S, G.IsClique A :=
    fun _ hA ↦ isClique_of_isGeneralPositionSet_mem_induceComponentSets hS hA
  have hle : ∀ ⦃A B : Set V⦄, A ∈ G.induceComponentSets S → B ∈ G.induceComponentSets S →
      A ≠ B → ∀ ⦃u₁ u₂ : V⦄, u₁ ∈ A → u₂ ∈ A → ∀ ⦃v : V⦄, v ∈ B →
        G.edist u₂ v ≤ G.edist u₁ v := by
    intro A B hA hB hAB u₁ u₂ hu₁ hu₂ v hv
    by_contra hlt; rw [not_le] at hlt
    have hne_u : u₁ ≠ u₂ := fun h ↦ by subst h; exact lt_irrefl _ hlt
    have hadj : G.Adj u₂ u₁ := hcl A hA hu₂ hu₁ hne_u.symm
    have htri : G.edist u₂ v ≤ 1 + G.edist u₁ v :=
      G.edist_triangle.trans (by rw [edist_eq_one_iff_adj.mpr hadj])
    have htop1 : G.edist u₁ v ≠ ⊤ := ne_top_of_lt hlt
    have hreach1 := reachable_of_edist_ne_top htop1
    have hreach2 := reachable_of_edist_ne_top
      (ne_top_of_le_ne_top (WithTop.add_ne_top.mpr ⟨ENat.one_ne_top, htop1⟩) htri)
    have hed_eq : G.edist u₂ u₁ + G.edist u₁ v = G.edist u₂ v := by
      rw [← hreach1.coe_dist_eq_edist, ← hreach2.coe_dist_eq_edist] at hlt htri
      rw [edist_eq_one_iff_adj.mpr hadj, ← hreach1.coe_dist_eq_edist, ← hreach2.coe_dist_eq_edist]
      norm_cast at hlt htri ⊢; omega
    have hdisj := G.induceComponentSets_pairwiseDisjoint S hA hB hAB
    exact isGeneralPositionSet_iff_forall_not_isGeodesicBetween.mp hS
      (induceComponentSets_subset hA hu₂) (induceComponentSets_subset hA hu₁)
      (induceComponentSets_subset hB hv)
      ⟨hne_u.symm, fun h ↦ Set.disjoint_left.mp hdisj hu₁ (h ▸ hv),
       fun h ↦ Set.disjoint_left.mp hdisj hu₂ (h ▸ hv), hreach2, hed_eq⟩
  intro A B hA hB hAB u₁ u₂ hu₁ hu₂ v₁ v₂ hv₁ hv₂
  refine (le_antisymm (hle hA hB hAB hu₂ hu₁ hv₁) (hle hA hB hAB hu₁ hu₂ hv₁)).trans ?_
  rw [edist_comm (u := u₂) (v := v₁), edist_comm (u := u₂) (v := v₂)]
  exact le_antisymm (hle hB hA hAB.symm hv₂ hv₁ hu₂) (hle hB hA hAB.symm hv₁ hv₂ hu₂)

/-- Partition characterization of general position sets (Anand et al. 2019), formulated
unconditionally using `edist` and reachability guards. -/
theorem isGeneralPositionSet_iff_induceComponentSets (G : SimpleGraph V) (S : Set V) :
    G.IsGeneralPositionSet S ↔
      (∀ A ∈ G.induceComponentSets S, G.IsClique A) ∧
        G.IsDistanceConstant (G.induceComponentSets S) ∧
        G.IsIntransitivePartition (G.induceComponentSets S) := by
  constructor
  · intro hS
    refine ⟨fun _ hA ↦ isClique_of_isGeneralPositionSet_mem_induceComponentSets hS hA,
      isDistanceConstant_induceComponentSets_of_isGeneralPositionSet hS,
      fun _ hA ↦ induceComponentSets_nonempty hA, G.induceComponentSets_pairwiseDisjoint S, ?_⟩
    intro A B C hA hB hC hAB hBC hAC a b c ha hb hc ⟨hreach, hed⟩
    have hdisj := G.induceComponentSets_pairwiseDisjoint S
    exact isGeneralPositionSet_iff_forall_not_isGeodesicBetween.mp hS
      (induceComponentSets_subset hA ha) (induceComponentSets_subset hB hb)
      (induceComponentSets_subset hC hc)
      ⟨fun h ↦ Set.disjoint_left.mp (hdisj hA hB hAB) ha (h ▸ hb),
       fun h ↦ Set.disjoint_left.mp (hdisj hB hC hBC) hb (h ▸ hc),
       fun h ↦ Set.disjoint_left.mp (hdisj hA hC hAC) ha (h ▸ hc), hreach, hed⟩
  · rintro ⟨hcl, hconst, hint⟩
    rw [isGeneralPositionSet_iff_forall_not_isGeodesicBetween]
    intro x y z hx hy hz hbet
    obtain ⟨A, hA, hxA⟩ := mem_induceComponentSets_of_mem hx
    obtain ⟨B, hB, hyB⟩ := mem_induceComponentSets_of_mem hy
    obtain ⟨C, hC, hzC⟩ := mem_induceComponentSets_of_mem hz
    by_cases hAC : A = C
    · exact hbet.not_adj (hcl A hA hxA (hAC ▸ hzC) hbet.2.2.1)
    · by_cases hAB : A = B
      · have heq_ed := hbet.2.2.2.2
        rw [edist_eq_one_iff_adj.mpr (hcl A hA hxA (hAB ▸ hyB) hbet.1),
          ← hconst hA hC hAC hxA (hAB ▸ hyB) hzC hzC, ← hbet.2.2.2.1.coe_dist_eq_edist] at heq_ed
        norm_cast at heq_ed; omega
      · by_cases hBC : B = C
        · have heq_ed := hbet.2.2.2.2
          rw [edist_eq_one_iff_adj.mpr (hcl B hB hyB (hBC ▸ hzC) hbet.2.1),
            ← hconst hA hB hAB hxA hxA (hBC ▸ hzC) hyB,
            ← hbet.2.2.2.1.coe_dist_eq_edist] at heq_ed
          norm_cast at heq_ed; omega
        · exact hint.2.2 hA hB hC hAB hBC hAC hxA hyB hzC ⟨hbet.2.2.2.1, hbet.2.2.2.2⟩

/-- **Anand–Chandran–Changat–Klavžar–Thomas characterization** for connected graphs: `S` is a
general position set if and only if the connected components of `G.induce S` are cliques forming a
distance-constant, in-transitive partition expressed directly via finite graph distances
`G.dist`. -/
theorem Connected.isGeneralPositionSet_iff_components (hG : G.Connected) {S : Set V} :
    G.IsGeneralPositionSet S ↔
      (∀ A ∈ G.induceComponentSets S, G.IsClique A) ∧
        (∀ ⦃A B : Set V⦄, A ∈ G.induceComponentSets S → B ∈ G.induceComponentSets S → A ≠ B →
          ∀ ⦃u₁ u₂ : V⦄, u₁ ∈ A → u₂ ∈ A → ∀ ⦃v₁ v₂ : V⦄, v₁ ∈ B → v₂ ∈ B →
            G.dist u₁ v₁ = G.dist u₂ v₂) ∧
        (∀ ⦃A B C : Set V⦄, A ∈ G.induceComponentSets S → B ∈ G.induceComponentSets S →
          C ∈ G.induceComponentSets S → A ≠ B → B ≠ C → A ≠ C →
          ∀ ⦃a b c : V⦄, a ∈ A → b ∈ B → c ∈ C →
            G.dist a b + G.dist b c ≠ G.dist a c) := by
  rw [G.isGeneralPositionSet_iff_induceComponentSets S, hG.isDistanceConstant_iff_dist,
    hG.isIntransitivePartition_iff_dist]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦
    ⟨fun h ↦ h.2.2, fun h ↦ ⟨fun _ hA ↦ induceComponentSets_nonempty hA,
      G.induceComponentSets_pairwiseDisjoint S, h⟩⟩

end PartitionCharacterization

/-! ### 3. Concrete Witnesses -/

section Witnesses

/-- Positive witness on `pathGraph 3`: the induced components of `{0, 2}` are cliques forming a
distance-constant, in-transitive partition. -/
theorem isDistanceConstant_and_isIntransitivePartition_pathGraph_three_endpoints :
    let G := pathGraph 3
    let S : Set (Fin 3) := {0, 2}
    (∀ A ∈ G.induceComponentSets S, G.IsClique A) ∧
      G.IsDistanceConstant (G.induceComponentSets S) ∧
      G.IsIntransitivePartition (G.induceComponentSets S) :=
  (isGeneralPositionSet_iff_induceComponentSets _ _).mp
    isGeneralPositionSet_pathGraph_three_endpoints

/-- Negative witness on `pathGraph 3`: the three-singleton partition `{{0}, {1}, {2}}` fails
`IsIntransitivePartition` because `1` lies on a shortest walk from `0` to `2`. -/
theorem not_isIntransitivePartition_pathGraph_three_singletons :
    ¬ (pathGraph 3).IsIntransitivePartition ({{0}, {1}, {2}} : Set (Set (Fin 3))) := by
  intro h
  have h01 : ({0} : Set (Fin 3)) ≠ {1} := fun heq ↦ by
    have : (0 : Fin 3) ∈ ({1} : Set (Fin 3)) := heq ▸ rfl
    simp at this
  have h12 : ({1} : Set (Fin 3)) ≠ {2} := fun heq ↦ by
    have : (1 : Fin 3) ∈ ({2} : Set (Fin 3)) := heq ▸ rfl
    simp at this
  have h02 : ({0} : Set (Fin 3)) ≠ {2} := fun heq ↦ by
    have : (0 : Fin 3) ∈ ({2} : Set (Fin 3)) := heq ▸ rfl
    simp at this
  refine h.2.2 (by simp) (by simp) (by simp) h01 h12 h02 rfl rfl rfl ?_
  exact ⟨isGeodesicBetween_pathGraph_three.2.2.2.1, isGeodesicBetween_pathGraph_three.2.2.2.2⟩

/-- Negative witness on `pathGraph 3`: the clique partition `{{0, 1}, {2}}` fails
`IsDistanceConstant` because `edist 0 2 = 2 ≠ 1 = edist 1 2`. -/
theorem not_isDistanceConstant_pathGraph_three :
    ¬ (pathGraph 3).IsDistanceConstant ({{0, 1}, {2}} : Set (Set (Fin 3))) := by
  intro h
  have hne : ({0, 1} : Set (Fin 3)) ≠ {2} := fun heq ↦ by
    have : (0 : Fin 3) ∈ ({2} : Set (Fin 3)) := heq ▸ by simp
    simp at this
  have heq := h (by simp) (by simp) hne (u₁ := 0) (u₂ := 1) (by simp) (by simp)
    (v₁ := 2) (v₂ := 2) (by simp) (by simp)
  rw [edist_eq_one_iff_adj.mpr (by decide : (pathGraph 3).Adj 1 2)] at heq
  exact (by decide : ¬ (pathGraph 3).Adj 0 2) (edist_eq_one_iff_adj.mp heq)

end Witnesses

end SimpleGraph
