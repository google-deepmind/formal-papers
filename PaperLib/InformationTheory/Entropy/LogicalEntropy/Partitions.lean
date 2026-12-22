module

public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Data.Finset.Prod
public import Mathlib.Order.Partition.Finpartition

import TauCeti.Order.Partition.Finpartition

/-!
# Finite Partitions, Distinction Sets, Apartness Relations, and Common Dits

This module develops the combinatorial and order-theoretic foundations of finite partitions for
logical entropy:

1. **Distinction and indistinction sets** (`PaperLib.Finpartition.ditset`,
   `PaperLib.Finpartition.inditset`): For a finite partition
   `π : Finpartition (Finset.univ : Finset U)` on a finite decidable type `U`, `ditset π` consists
   of all ordered pairs `(u, v)` in distinct blocks of `π`, and `inditset π` consists of all
   ordered pairs `(u, v)` in the same block of `π`.
2. **Equivalence relations and apartness relations**: We construct the equivalence relation
   `PaperLib.Finpartition.setoid` associated to a partition of `Finset.univ`, define apartness
   (partition) relations `PaperLib.InformationTheory.IsApartnessRel`, and establish the bijection
   between finite partitions and apartness relations.
3. **Refinement order, lattice operations, and function coimages**: We characterize the refinement
   order `π ≤ σ` via inclusion of ditsets and inditsets, evaluate `ditset` and `inditset` on `⊥`,
   `⊤`, and `⊓`, and develop the coimage partition `PaperLib.Finpartition.coimage` of a map
   `f : U → V`.
4. **Common Dits Theorem**: We prove the Common Dits theorem for arbitrary equivalence relations,
   finite partitions, and complement graphs.

## Main definitions

- `PaperLib.Finpartition.ditset`, `PaperLib.Finpartition.inditset`: distinction and indistinction
  sets of a finite partition of `Finset.univ`.
- `PaperLib.Finpartition.setoid`, `PaperLib.Finpartition.instDecidableRelSetoid`: the equivalence
  relation induced by a finite partition of `Finset.univ`.
- `PaperLib.InformationTheory.IsApartnessRel`, `PaperLib.InformationTheory.IsApartnessRel.toSetoid`:
  irreflexive, symmetric, cotransitive relations and their complementary equivalence relations.
- `PaperLib.Finpartition.ofApartnessRel`: the finite partition associated to an apartness relation.
- `PaperLib.Finpartition.coimage`: the inverse-image partition of `Finset.univ` induced by a map.

## Main results

- `PaperLib.Finpartition.ditset_def`, `PaperLib.Finpartition.inditset_def`,
  `PaperLib.Finpartition.mem_ditset`, `PaperLib.Finpartition.mem_inditset`,
  `PaperLib.Finpartition.mem_ditset_iff_exists`, `PaperLib.Finpartition.mem_inditset_iff_exists`,
  `PaperLib.Finpartition.inditset_eq_biUnion`, `PaperLib.Finpartition.disjoint_ditset_inditset`,
  `PaperLib.Finpartition.ditset_union_inditset`, `PaperLib.Finpartition.sdiff_inditset`,
  `PaperLib.Finpartition.sdiff_ditset`, `PaperLib.Finpartition.card_ditset_add_card_inditset`,
  `PaperLib.Finpartition.card_inditset`, `PaperLib.Finpartition.card_ditset`,
  `PaperLib.Finpartition.not_mem_ditset_self`, `PaperLib.Finpartition.mem_ditset_symm`,
  `PaperLib.Finpartition.mem_inditset_self`, `PaperLib.Finpartition.mem_inditset_symm`,
  `PaperLib.Finpartition.mem_inditset_trans`.
- `PaperLib.Finpartition.setoid_iff`, `PaperLib.Finpartition.ofSetoid_setoid`,
  `PaperLib.Finpartition.setoid_ofSetoid`, `PaperLib.InformationTheory.isApartnessRel_def`,
  `PaperLib.InformationTheory.isApartnessRel_iff`,
  `PaperLib.InformationTheory.isApartnessRel_iff_chain`,
  `PaperLib.Finpartition.isApartnessRel_ditset`,
  `PaperLib.Finpartition.mem_ditset_ofApartnessRel`.
- `PaperLib.Finpartition.le_iff_ditset_subset`, `PaperLib.Finpartition.le_iff_inditset_subset`,
  `PaperLib.Finpartition.ditset_bot`, `PaperLib.Finpartition.inditset_bot`,
  `PaperLib.Finpartition.ditset_top`, `PaperLib.Finpartition.inditset_top`,
  `PaperLib.Finpartition.ditset_inf`, `PaperLib.Finpartition.inditset_inf`,
  `PaperLib.Finpartition.ditset_eq_empty_iff`, `PaperLib.Finpartition.ditset_nonempty_iff`,
  `PaperLib.Finpartition.mem_ditset_coimage`, `PaperLib.Finpartition.mem_inditset_coimage`,
  `PaperLib.Finpartition.parts_coimage`, `PaperLib.Finpartition.card_parts_coimage`,
  `PaperLib.Finpartition.coimage_comp_le`, `PaperLib.Finpartition.coimage_prodMk`.
- `PaperLib.Setoid.exists_not_rel_and_not_rel`, `PaperLib.Finpartition.exists_mem_ditset_inter`,
  `PaperLib.Finpartition.eq_top_or_eq_top_of_inditset_union`,
  `PaperLib.SimpleGraph.preconnected_compl_of_not_preconnected`.

## References

- D. Ellerman, *The Logic of Partitions: Introduction to the Dual of the Logic of Subsets*,
  The Review of Symbolic Logic 3 (2010), 287–350, doi:10.1017/s1755020310000018.
- D. Ellerman, *New Foundations for Information Theory: Logical Entropy and Shannon Entropy*,
  SpringerBriefs in Philosophy, Springer, Cham, 2021, Chapter 1,
  doi:10.1007/978-3-030-86552-8, ISBN 978-3-030-86552-8.
* David Ellerman, *Introduction to Logical Entropy and its Relationship to Shannon Entropy*,
  arXiv:2112.01966 (2021) (source licensed under CC BY 4.0).
-/

public section

open scoped Finset

namespace PaperLib

namespace Finpartition

section Ditset

variable {U : Type*} [Fintype U] [DecidableEq U]

/-- The distinction set (`ditset`) of a partition `π` of `Finset.univ`: the finset of ordered pairs
`(u, v) : U × U` whose components lie in different blocks of `π`. -/
def ditset (π : _root_.Finpartition (Finset.univ : Finset U)) : Finset (U × U) :=
  Finset.univ.filter fun x : U × U ↦ π.part x.1 ≠ π.part x.2

/-- The indistinction set (`inditset`) of a partition `π` of `Finset.univ`: the finset of ordered
pairs `(u, v) : U × U` whose components lie in the same block of `π`. -/
def inditset (π : _root_.Finpartition (Finset.univ : Finset U)) : Finset (U × U) :=
  Finset.univ.filter fun x : U × U ↦ π.part x.1 = π.part x.2

/-- Definitional unfolding of `PaperLib.Finpartition.ditset`. -/
lemma ditset_def (π : _root_.Finpartition (Finset.univ : Finset U)) :
    ditset π = Finset.univ.filter fun x : U × U ↦ π.part x.1 ≠ π.part x.2 := by
  rw [ditset]

/-- Definitional unfolding of `PaperLib.Finpartition.inditset`. -/
lemma inditset_def (π : _root_.Finpartition (Finset.univ : Finset U)) :
    inditset π = Finset.univ.filter fun x : U × U ↦ π.part x.1 = π.part x.2 := by
  rw [inditset]

/-- An ordered pair `x : U × U` belongs to `ditset π` iff its components belong to distinct parts
of `π`. -/
@[simp, grind =]
theorem mem_ditset {π : _root_.Finpartition (Finset.univ : Finset U)} {x : U × U} :
    x ∈ ditset π ↔ π.part x.1 ≠ π.part x.2 := by
  simp [ditset_def]

/-- An ordered pair `x : U × U` belongs to `inditset π` iff its components belong to the same part
of `π`. -/
@[simp, grind =]
theorem mem_inditset {π : _root_.Finpartition (Finset.univ : Finset U)} {x : U × U} :
    x ∈ inditset π ↔ π.part x.1 = π.part x.2 := by
  simp [inditset_def]

/-- Existential characterization of `ditset π` in terms of the blocks `π.parts`: `x ∈ ditset π` iff
there is a block of `π` containing `x.1` and not `x.2`. -/
theorem mem_ditset_iff_exists {π : _root_.Finpartition (Finset.univ : Finset U)} {x : U × U} :
    x ∈ ditset π ↔ ∃ b ∈ π.parts, x.1 ∈ b ∧ x.2 ∉ b := by
  rw [mem_ditset]
  constructor
  · intro hne
    refine ⟨π.part x.1, π.part_mem.2 (Finset.mem_univ x.1),
      π.mem_part (Finset.mem_univ x.1), fun hx2 ↦ hne ?_⟩
    exact (π.part_eq_of_mem (π.part_mem.2 (Finset.mem_univ x.1)) hx2).symm
  · rintro ⟨b, hb, hx1, hx2⟩ heq
    rw [π.part_eq_of_mem hb hx1] at heq
    exact hx2 (heq ▸ π.mem_part (Finset.mem_univ x.2))

/-- Existential characterization of `inditset π` in terms of the blocks `π.parts`: `x ∈ inditset π`
iff there is a block of `π` containing both `x.1` and `x.2`. -/
theorem mem_inditset_iff_exists {π : _root_.Finpartition (Finset.univ : Finset U)} {x : U × U} :
    x ∈ inditset π ↔ ∃ b ∈ π.parts, x.1 ∈ b ∧ x.2 ∈ b := by
  rw [mem_inditset, ← π.mem_part_iff_part_eq_part (Finset.mem_univ x.1) (Finset.mem_univ x.2),
    π.mem_part_iff_exists]

/-- The inditset of `π` is the union of the Cartesian squares `b ×ˢ b` over all blocks
`b ∈ π.parts`. -/
theorem inditset_eq_biUnion (π : _root_.Finpartition (Finset.univ : Finset U)) :
    inditset π = π.parts.biUnion fun b ↦ b ×ˢ b := by
  ext x
  rw [mem_inditset_iff_exists, Finset.mem_biUnion]
  simp only [Finset.mem_product]

/-- The ditset and inditset of a partition `π` are disjoint. -/
theorem disjoint_ditset_inditset (π : _root_.Finpartition (Finset.univ : Finset U)) :
    Disjoint (ditset π) (inditset π) :=
  Finset.disjoint_left.2 fun _x hx1 hx2 ↦ (mem_ditset.1 hx1) (mem_inditset.1 hx2)

/-- The union of the ditset and inditset of `π` is all of `Finset.univ : Finset (U × U)`. -/
theorem ditset_union_inditset (π : _root_.Finpartition (Finset.univ : Finset U)) :
    ditset π ∪ inditset π = Finset.univ := by
  ext x
  by_cases h : π.part x.1 = π.part x.2 <;> simp [h]

/-- Removing `inditset π` from `Finset.univ : Finset (U × U)` yields `ditset π`. -/
theorem sdiff_inditset (π : _root_.Finpartition (Finset.univ : Finset U)) :
    Finset.univ \ inditset π = ditset π := by
  ext x
  simp

/-- Removing `ditset π` from `Finset.univ : Finset (U × U)` yields `inditset π`. -/
theorem sdiff_ditset (π : _root_.Finpartition (Finset.univ : Finset U)) :
    Finset.univ \ ditset π = inditset π := by
  ext x
  simp

/-- The cardinalities of `ditset π` and `inditset π` sum to `Fintype.card U ^ 2`. -/
theorem card_ditset_add_card_inditset (π : _root_.Finpartition (Finset.univ : Finset U)) :
    #(ditset π) + #(inditset π) = Fintype.card U ^ 2 := by
  rw [← Finset.card_union_of_disjoint (disjoint_ditset_inditset π), ditset_union_inditset π,
    Finset.card_univ, Fintype.card_prod, sq]

/-- The cardinality of `inditset π` equals `∑ b ∈ π.parts, #b ^ 2`. -/
theorem card_inditset (π : _root_.Finpartition (Finset.univ : Finset U)) :
    #(inditset π) = ∑ b ∈ π.parts, #b ^ 2 := by
  rw [inditset_eq_biUnion π, Finset.card_biUnion]
  · refine Finset.sum_congr rfl fun b _hb ↦ ?_
    rw [Finset.card_product, sq]
  · intro b hb c hc hbc
    exact Finset.disjoint_product.2 (Or.inl (π.disjoint hb hc hbc))

/-- The cardinality of `ditset π` equals `Fintype.card U ^ 2 - ∑ b ∈ π.parts, #b ^ 2`. -/
theorem card_ditset (π : _root_.Finpartition (Finset.univ : Finset U)) :
    #(ditset π) = Fintype.card U ^ 2 - ∑ b ∈ π.parts, #b ^ 2 := by
  have hsum := card_ditset_add_card_inditset π
  rw [card_inditset π] at hsum
  omega

/-- No diagonal pair `(u, u)` belongs to `ditset π`. -/
theorem not_mem_ditset_self (π : _root_.Finpartition (Finset.univ : Finset U)) (u : U) :
    (u, u) ∉ ditset π := by
  simp

/-- Membership in `ditset π` is symmetric. -/
theorem mem_ditset_symm {π : _root_.Finpartition (Finset.univ : Finset U)} {u v : U}
    (h : (u, v) ∈ ditset π) : (v, u) ∈ ditset π := by
  simpa [ne_comm] using h

/-- Every diagonal pair `(u, u)` belongs to `inditset π`. -/
theorem mem_inditset_self (π : _root_.Finpartition (Finset.univ : Finset U)) (u : U) :
    (u, u) ∈ inditset π := by
  simp

/-- Membership in `inditset π` is symmetric. -/
theorem mem_inditset_symm {π : _root_.Finpartition (Finset.univ : Finset U)} {u v : U}
    (h : (u, v) ∈ inditset π) : (v, u) ∈ inditset π := by
  simpa [eq_comm] using h

/-- Membership in `inditset π` is transitive. -/
theorem mem_inditset_trans {π : _root_.Finpartition (Finset.univ : Finset U)} {u v w : U}
    (huv : (u, v) ∈ inditset π) (hvw : (v, w) ∈ inditset π) : (u, w) ∈ inditset π := by
  simp only [mem_inditset] at huv hvw ⊢
  exact huv.trans hvw

end Ditset

section SetoidEquiv

variable {U : Type*} [Fintype U] [DecidableEq U]

/-- The equivalence relation (`Setoid`) on `U` induced by a partition `π` of `Finset.univ`,
relating two elements iff `(u, v) ∈ inditset π`. -/
def setoid (π : _root_.Finpartition (Finset.univ : Finset U)) : Setoid U where
  r u v := (u, v) ∈ inditset π
  iseqv :=
    ⟨mem_inditset_self π, fun h ↦ mem_inditset_symm h, fun h1 h2 ↦ mem_inditset_trans h1 h2⟩

/-- Decidability of `setoid π` inherited from membership in `inditset π`. -/
instance instDecidableRelSetoid (π : _root_.Finpartition (Finset.univ : Finset U)) :
    DecidableRel (setoid π).r :=
  fun u v ↦ inferInstanceAs (Decidable ((u, v) ∈ inditset π))

/-- Characterization of `setoid π` in terms of `inditset π`. -/
theorem setoid_iff {π : _root_.Finpartition (Finset.univ : Finset U)} {u v : U} :
    setoid π u v ↔ (u, v) ∈ inditset π :=
  Iff.rfl

/-- Constructing the partition of `Finset.univ` from `setoid π` recovers `π`. -/
theorem ofSetoid_setoid (π : _root_.Finpartition (Finset.univ : Finset U)) :
    _root_.Finpartition.ofSetoid (setoid π) = π := by
  refine _root_.Finpartition.ext_of_part fun u _hu ↦ ?_
  ext v
  rw [_root_.Finpartition.mem_part_ofSetoid_iff_rel, setoid_iff, mem_inditset,
    ← π.mem_part_iff_part_eq_part (Finset.mem_univ u) (Finset.mem_univ v),
    _root_.Finpartition.mem_part_comm]

/-- Taking the induced `Setoid` of `_root_.Finpartition.ofSetoid s` recovers `s`. -/
theorem setoid_ofSetoid (s : Setoid U) [DecidableRel s.r] :
    setoid (_root_.Finpartition.ofSetoid s) = s := by
  ext u v
  rw [setoid_iff, mem_inditset,
    ← (_root_.Finpartition.ofSetoid s).mem_part_iff_part_eq_part
      (Finset.mem_univ u) (Finset.mem_univ v),
    _root_.Finpartition.mem_part_ofSetoid_iff_rel]
  exact s.comm'

end SetoidEquiv

end Finpartition

namespace InformationTheory

/-- An apartness (or partition) relation on `U`: a binary relation `R : U → U → Prop` that is
irreflexive, symmetric, and cotransitive (`R u w → R u v ∨ R v w`). -/
def IsApartnessRel {U : Type*} (R : U → U → Prop) : Prop :=
  Std.Irrefl R ∧ Std.Symm R ∧ ∀ u v w, R u w → R u v ∨ R v w

/-- Definitional unfolding of `PaperLib.InformationTheory.IsApartnessRel`. -/
lemma isApartnessRel_def {U : Type*} (R : U → U → Prop) :
    IsApartnessRel R ↔
      Std.Irrefl R ∧ Std.Symm R ∧ ∀ u v w, R u w → R u v ∨ R v w :=
  Iff.rfl

/-- Elementwise characterization of `PaperLib.InformationTheory.IsApartnessRel`. -/
theorem isApartnessRel_iff {U : Type*} (R : U → U → Prop) :
    IsApartnessRel R ↔
      (∀ u, ¬ R u u) ∧ (∀ u v, R u v → R v u) ∧ ∀ u v w, R u w → R u v ∨ R v w :=
  ⟨fun ⟨⟨hirr⟩, ⟨hsymm⟩, hcot⟩ ↦ ⟨hirr, fun u v h ↦ hsymm u v h, hcot⟩,
   fun ⟨hirr, hsymm, hcot⟩ ↦ ⟨⟨hirr⟩, ⟨fun u v h ↦ hsymm u v h⟩, hcot⟩⟩

/-- Characterization of an apartness relation via finite-chain anti-transitivity: `R` is an
apartness relation iff it is irreflexive, symmetric, and for every finite sequence
`f : Fin (m + 2) → U` with `R (f 0) (f ⟨m + 1, _⟩)`, some adjacent pair satisfies
`R (f i.castSucc) (f i.succ)`. -/
theorem isApartnessRel_iff_chain {U : Type*} (R : U → U → Prop) :
    IsApartnessRel R ↔
      Std.Irrefl R ∧ Std.Symm R ∧
        ∀ (m : ℕ) (f : Fin (m + 2) → U),
          R (f 0) (f ⟨m + 1, Nat.lt_succ_self _⟩) →
            ∃ i : Fin (m + 1), R (f i.castSucc) (f i.succ) := by
  refine ⟨fun ⟨hirr, hsymm, hcotrans⟩ ↦ ⟨hirr, hsymm, fun m ↦ ?_⟩,
    fun ⟨hirr, hsymm, hchain⟩ ↦ ⟨hirr, hsymm, fun u v w huw ↦ ?_⟩⟩
  · induction m with
    | zero =>
      intro f hf
      exact ⟨0, hf⟩
    | succ m ih =>
      intro f hf
      rcases hcotrans (f 0) (f ⟨m + 1, by omega⟩) (f ⟨m + 2, Nat.lt_succ_self _⟩) hf with
        hhead | htail
      · obtain ⟨j, hj⟩ := ih (fun k : Fin (m + 2) ↦ f k.castSucc) hhead
        exact ⟨j.castSucc, hj⟩
      · exact ⟨Fin.last (m + 1), htail⟩
  · let f : Fin 3 → U := fun k ↦ match k with
      | ⟨0, _⟩ => u
      | ⟨1, _⟩ => v
      | ⟨2, _⟩ => w
    obtain ⟨i, hi⟩ := hchain 1 f huw
    rcases Fin.exists_fin_two.1 (⟨i, hi⟩ : ∃ k : Fin 2, R (f k.castSucc) (f k.succ)) with
      h0 | h1
    · exact Or.inl h0
    · exact Or.inr h1

/-- The equivalence relation (`Setoid`) associated to an apartness relation `R`, relating `u` and
`v` iff `¬ R u v`. -/
@[instance_reducible]
def IsApartnessRel.toSetoid {U : Type*} {R : U → U → Prop} (hR : IsApartnessRel R) :
    Setoid U where
  r u v := ¬ R u v
  iseqv :=
    ⟨fun u ↦ hR.1.irrefl u,
     fun huv hvu ↦ huv (hR.2.1.symm _ _ hvu),
     fun huv hvw huw ↦ (hR.2.2 _ _ _ huw).elim huv hvw⟩

end InformationTheory

namespace Finpartition

section Apartness

variable {U : Type*} [Fintype U] [DecidableEq U]

/-- The distinction relation `fun u v ↦ (u, v) ∈ ditset π` of a finite partition `π` is an
apartness relation. -/
theorem isApartnessRel_ditset (π : _root_.Finpartition (Finset.univ : Finset U)) :
    InformationTheory.IsApartnessRel fun u v ↦ (u, v) ∈ ditset π := by
  refine ⟨⟨not_mem_ditset_self π⟩, ⟨fun _u _v h ↦ mem_ditset_symm h⟩, fun u v w huw ↦ ?_⟩
  simp only [mem_ditset] at huw ⊢
  by_cases huv : π.part u = π.part v
  · exact Or.inr (huv ▸ huw)
  · exact Or.inl huv

/-- Construct a finite partition of `Finset.univ` from an apartness relation `R`, whose blocks are
the equivalence classes of `hR.toSetoid`. -/
noncomputable def ofApartnessRel (R : U → U → Prop) (hR : InformationTheory.IsApartnessRel R) :
    _root_.Finpartition (Finset.univ : Finset U) := by
  classical
  exact _root_.Finpartition.ofSetoid hR.toSetoid

/-- An ordered pair `x : U × U` belongs to `ditset (ofApartnessRel R hR)` iff `R x.1 x.2`. -/
@[simp 1100, grind =]
theorem mem_ditset_ofApartnessRel {R : U → U → Prop}
    (hR : InformationTheory.IsApartnessRel R) {x : U × U} :
    x ∈ ditset (ofApartnessRel R hR) ↔ R x.1 x.2 := by
  classical
  simp only [mem_ditset, ne_eq]
  rw [← (ofApartnessRel R hR).mem_part_iff_part_eq_part
    (Finset.mem_univ x.1) (Finset.mem_univ x.2)]
  change ¬ (x.1 ∈ (_root_.Finpartition.ofSetoid hR.toSetoid).part x.2) ↔ R x.1 x.2
  rw [_root_.Finpartition.mem_part_ofSetoid_iff_rel]
  change ¬ ¬ R x.2 x.1 ↔ R x.1 x.2
  rw [not_not]
  exact ⟨fun h ↦ hR.2.1.symm _ _ h, fun h ↦ hR.2.1.symm _ _ h⟩

end Apartness

section Lattice

variable {U : Type*} [Fintype U] [DecidableEq U]

/-- Refinement order in terms of ditsets: `π` refines `σ` iff `ditset σ ⊆ ditset π`. -/
theorem le_iff_ditset_subset {π σ : _root_.Finpartition (Finset.univ : Finset U)} :
    π ≤ σ ↔ ditset σ ⊆ ditset π := by
  rw [_root_.Finpartition.le_iff_forall_part_subset]
  constructor
  · intro h x hx
    simp only [mem_ditset] at hx ⊢
    intro hpi
    apply hx
    have hx2 : x.2 ∈ π.part x.1 := hpi ▸ π.mem_part (Finset.mem_univ x.2)
    exact (σ.part_eq_of_mem (σ.part_mem.2 (Finset.mem_univ x.1)) (h x.1 hx2)).symm
  · intro h a b hb
    have hab : (a, b) ∉ ditset π := by
      simp only [mem_ditset, not_not]
      exact (π.part_eq_of_mem (π.part_mem.2 (Finset.mem_univ a)) hb).symm
    have hab' : (a, b) ∉ ditset σ := fun hmem ↦ hab (h hmem)
    simp only [mem_ditset, not_not] at hab'
    exact hab' ▸ σ.mem_part (Finset.mem_univ b)

/-- Refinement order in terms of inditsets: `π` refines `σ` iff `inditset π ⊆ inditset σ`. -/
theorem le_iff_inditset_subset {π σ : _root_.Finpartition (Finset.univ : Finset U)} :
    π ≤ σ ↔ inditset π ⊆ inditset σ := by
  rw [le_iff_ditset_subset, ← sdiff_inditset π, ← sdiff_inditset σ]
  constructor
  · intro h x hx
    by_contra hxσ
    exact (Finset.mem_sdiff.1 (h (Finset.mem_sdiff.2 ⟨Finset.mem_univ x, hxσ⟩))).2 hx
  · intro h x hx
    rw [Finset.mem_sdiff] at hx ⊢
    exact ⟨Finset.mem_univ x, fun hxπ ↦ hx.2 (h hxπ)⟩

/-- The ditset of the discrete singleton partition `⊥` is `(Finset.univ : Finset U).offDiag`. -/
@[simp, grind =]
theorem ditset_bot :
    ditset (⊥ : _root_.Finpartition (Finset.univ : Finset U)) =
      (Finset.univ : Finset U).offDiag := by
  ext x
  simp [_root_.Finpartition.part_bot (Finset.mem_univ _)]

/-- The inditset of the discrete singleton partition `⊥` is `(Finset.univ : Finset U).diag`. -/
@[simp, grind =]
theorem inditset_bot :
    inditset (⊥ : _root_.Finpartition (Finset.univ : Finset U)) =
      (Finset.univ : Finset U).diag := by
  ext x
  simp [_root_.Finpartition.part_bot (Finset.mem_univ _)]

/-- The ditset of the indiscrete partition `⊤` is empty. -/
@[simp, grind =]
theorem ditset_top :
    ditset (⊤ : _root_.Finpartition (Finset.univ : Finset U)) = ∅ := by
  ext x
  simp [_root_.Finpartition.part_top (Finset.mem_univ _)]

/-- The inditset of the indiscrete partition `⊤` is `Finset.univ : Finset (U × U)`. -/
@[simp, grind =]
theorem inditset_top :
    inditset (⊤ : _root_.Finpartition (Finset.univ : Finset U)) = Finset.univ := by
  ext x
  simp [_root_.Finpartition.part_top (Finset.mem_univ _)]

/-- The ditset of the common refinement `π ⊓ σ` is `ditset π ∪ ditset σ`. -/
@[simp, grind =]
theorem ditset_inf (π σ : _root_.Finpartition (Finset.univ : Finset U)) :
    ditset (π ⊓ σ) = ditset π ∪ ditset σ := by
  ext x
  simp only [mem_ditset, ne_eq, Finset.mem_union]
  rw [← (π ⊓ σ).mem_part_iff_part_eq_part (Finset.mem_univ x.1) (Finset.mem_univ x.2),
    ← π.mem_part_iff_part_eq_part (Finset.mem_univ x.1) (Finset.mem_univ x.2),
    ← σ.mem_part_iff_part_eq_part (Finset.mem_univ x.1) (Finset.mem_univ x.2),
    _root_.Finpartition.part_inf, Finset.mem_inter, not_and_or]

/-- The inditset of the common refinement `π ⊓ σ` is `inditset π ∩ inditset σ`. -/
@[simp, grind =]
theorem inditset_inf (π σ : _root_.Finpartition (Finset.univ : Finset U)) :
    inditset (π ⊓ σ) = inditset π ∩ inditset σ := by
  ext x
  simp only [mem_inditset, Finset.mem_inter]
  rw [← (π ⊓ σ).mem_part_iff_part_eq_part (Finset.mem_univ x.1) (Finset.mem_univ x.2),
    ← π.mem_part_iff_part_eq_part (Finset.mem_univ x.1) (Finset.mem_univ x.2),
    ← σ.mem_part_iff_part_eq_part (Finset.mem_univ x.1) (Finset.mem_univ x.2),
    _root_.Finpartition.part_inf, Finset.mem_inter]

/-- A partition of `Finset.univ` has empty ditset iff it is the indiscrete partition `⊤`. -/
theorem ditset_eq_empty_iff {π : _root_.Finpartition (Finset.univ : Finset U)} :
    ditset π = ∅ ↔ π = ⊤ := by
  rw [← Finset.subset_empty, ← ditset_top (U := U), ← le_iff_ditset_subset, top_le_iff]

/-- A partition of `Finset.univ` has nonempty ditset iff it is not the indiscrete partition `⊤`. -/
theorem ditset_nonempty_iff {π : _root_.Finpartition (Finset.univ : Finset U)} :
    (ditset π).Nonempty ↔ π ≠ ⊤ := by
  rw [← Finset.ne_empty_iff_nonempty, ne_eq, ditset_eq_empty_iff]

end Lattice

section Coimage

/-- The inverse-image (coimage) partition of `Finset.univ : Finset U` induced by `f : U → V`,
whose blocks are the nonempty fibers `f ⁻¹' {y}` for `y ∈ Finset.univ.image f`. -/
def coimage {U V : Type*} [Fintype U] [DecidableEq U] [DecidableEq V] (f : U → V) :
    _root_.Finpartition (Finset.univ : Finset U) :=
  _root_.Finpartition.ofSetoid (Setoid.ker f)

/-- An ordered pair `x : U × U` belongs to `ditset (coimage f)` iff `f x.1 ≠ f x.2`. -/
@[simp 1100, grind =]
theorem mem_ditset_coimage {U V : Type*} [Fintype U] [DecidableEq U] [DecidableEq V]
    (f : U → V) {x : U × U} :
    x ∈ ditset (coimage f) ↔ f x.1 ≠ f x.2 := by
  simp only [mem_ditset, ne_eq]
  rw [← (coimage f).mem_part_iff_part_eq_part
    (Finset.mem_univ x.1) (Finset.mem_univ x.2)]
  change ¬ (x.1 ∈ (_root_.Finpartition.ofSetoid (Setoid.ker f)).part x.2) ↔ f x.1 ≠ f x.2
  rw [_root_.Finpartition.mem_part_ofSetoid_iff_rel, Setoid.ker_def, eq_comm]

/-- An ordered pair `x : U × U` belongs to `inditset (coimage f)` iff `f x.1 = f x.2`. -/
@[simp 1100, grind =]
theorem mem_inditset_coimage {U V : Type*} [Fintype U] [DecidableEq U] [DecidableEq V]
    (f : U → V) {x : U × U} :
    x ∈ inditset (coimage f) ↔ f x.1 = f x.2 := by
  rw [mem_inditset, ← (coimage f).mem_part_iff_part_eq_part
    (Finset.mem_univ x.1) (Finset.mem_univ x.2)]
  change x.1 ∈ (_root_.Finpartition.ofSetoid (Setoid.ker f)).part x.2 ↔ f x.1 = f x.2
  rw [_root_.Finpartition.mem_part_ofSetoid_iff_rel, Setoid.ker_def, eq_comm]

/-- The parts of `coimage f` are the fibers `{u ∈ Finset.univ | f u = y}` indexed by
`y ∈ Finset.univ.image f`. -/
theorem parts_coimage {U V : Type*} [Fintype U] [DecidableEq U] [DecidableEq V] (f : U → V) :
    (coimage f).parts =
      (Finset.univ.image f).image fun y ↦ Finset.univ.filter fun u ↦ f u = y := by
  change (_root_.Finpartition.ofSetSetoid (Setoid.ker f) Finset.univ).parts = _
  rw [_root_.Finpartition.ofSetSetoid_parts, Finset.image_image]
  refine Finset.image_congr fun u _hu ↦ ?_
  ext v
  simp [Setoid.ker_def, eq_comm]

/-- The number of blocks in `coimage f` equals `#(Finset.univ.image f)`. -/
theorem card_parts_coimage {U V : Type*} [Fintype U] [DecidableEq U] [DecidableEq V]
    (f : U → V) :
    #(coimage f).parts = #(Finset.univ.image f) := by
  rw [parts_coimage, Finset.card_image_of_injOn]
  intro y1 hy1 y2 _hy2 heq
  obtain ⟨u, _hu, rfl⟩ := Finset.mem_image.1 hy1
  have hu1 : u ∈ Finset.univ.filter fun w ↦ f w = f u :=
    Finset.mem_filter.2 ⟨Finset.mem_univ u, rfl⟩
  dsimp only at heq
  rw [heq, Finset.mem_filter] at hu1
  exact hu1.2

/-- Post-composing `f : U → V` with `g : V → W` coarsens the coimage partition:
`coimage f ≤ coimage (g ∘ f)`. -/
theorem coimage_comp_le {U V W : Type*} [Fintype U] [DecidableEq U] [DecidableEq V]
    [DecidableEq W] (f : U → V) (g : V → W) :
    coimage f ≤ coimage (g ∘ f) := by
  rw [le_iff_inditset_subset]
  intro x hx
  simp only [mem_inditset_coimage, Function.comp_apply] at hx ⊢
  exact congrArg g hx

/-- The coimage of the paired map `fun u ↦ (f u, g u)` equals the common refinement
`coimage f ⊓ coimage g`. -/
theorem coimage_prodMk {U V W : Type*} [Fintype U] [DecidableEq U] [DecidableEq V]
    [DecidableEq W] (f : U → V) (g : U → W) :
    coimage (fun u ↦ (f u, g u)) = coimage f ⊓ coimage g := by
  refine le_antisymm ?_ ?_ <;>
    · rw [le_iff_inditset_subset]
      intro x hx
      simp only [mem_inditset_coimage, inditset_inf, Finset.mem_inter, Prod.ext_iff] at hx ⊢
      exact hx

end Coimage

end Finpartition

section CommonDits

/-- **Common Dits Theorem for equivalence relations**: on any type `U`, if two equivalence
relations `r, s : Setoid U` are both non-indiscrete (`r ≠ ⊤` and `s ≠ ⊤`), then there exists a
pair `(u, v) : U × U` related by neither `r` nor `s`. -/
theorem Setoid.exists_not_rel_and_not_rel {U : Type*} {r s : _root_.Setoid U}
    (hr : r ≠ ⊤) (hs : s ≠ ⊤) : ∃ u v : U, ¬ r u v ∧ ¬ s u v := by
  rw [ne_eq, _root_.Setoid.eq_top_iff] at hr hs
  push Not at hr hs
  obtain ⟨u1, u2, hu⟩ := hr
  obtain ⟨v1, v2, hv⟩ := hs
  by_cases hsu : s u1 u2
  · by_cases hsuv : s u1 v1
    · have hu2v1 : s u2 v1 := s.trans' (s.symm' hsu) hsuv
      have hu1v2 : ¬ s u1 v2 := fun h ↦ hv (s.trans' (s.symm' hsuv) h)
      have hu2v2 : ¬ s u2 v2 := fun h ↦ hv (s.trans' (s.symm' hu2v1) h)
      by_cases hru1v2 : r u1 v2
      · exact ⟨u2, v2, fun h ↦ hu (r.trans' hru1v2 (r.symm' h)), hu2v2⟩
      · exact ⟨u1, v2, hru1v2, hu1v2⟩
    · have hu2v1 : ¬ s u2 v1 := fun h ↦ hsuv (s.trans' hsu h)
      by_cases hru1v1 : r u1 v1
      · exact ⟨u2, v1, fun h ↦ hu (r.trans' hru1v1 (r.symm' h)), hu2v1⟩
      · exact ⟨u1, v1, hru1v1, hsuv⟩
  · exact ⟨u1, u2, hu, hsu⟩

/-- **Common Dits Theorem for finite partitions**: any two nonempty ditsets of partitions of
`Finset.univ` have nonempty intersection. -/
theorem Finpartition.exists_mem_ditset_inter {U : Type*} [Fintype U] [DecidableEq U]
    {π σ : _root_.Finpartition (Finset.univ : Finset U)}
    (hπ : (Finpartition.ditset π).Nonempty) (hσ : (Finpartition.ditset σ).Nonempty) :
    (Finpartition.ditset π ∩ Finpartition.ditset σ).Nonempty := by
  have hr : Finpartition.setoid π ≠ ⊤ := by
    obtain ⟨x, hx⟩ := hπ
    intro htop
    have hmem : Finpartition.setoid π x.1 x.2 := htop ▸ trivial
    exact (Finpartition.mem_ditset.1 hx) (Finpartition.mem_inditset.1 hmem)
  have hs : Finpartition.setoid σ ≠ ⊤ := by
    obtain ⟨x, hx⟩ := hσ
    intro htop
    have hmem : Finpartition.setoid σ x.1 x.2 := htop ▸ trivial
    exact (Finpartition.mem_ditset.1 hx) (Finpartition.mem_inditset.1 hmem)
  obtain ⟨u, v, huvπ, huvσ⟩ := Setoid.exists_not_rel_and_not_rel hr hs
  refine ⟨(u, v), Finset.mem_inter.2 ⟨?_, ?_⟩⟩
  · by_contra hnot
    exact huvπ (Finpartition.mem_inditset.2
      (not_ne_iff.1 ((Finpartition.mem_ditset).not.1 hnot)))
  · by_contra hnot
    exact huvσ (Finpartition.mem_inditset.2
      (not_ne_iff.1 ((Finpartition.mem_ditset).not.1 hnot)))

/-- **Dual Common Dits Theorem for inditsets**: if the union of the inditsets of two partitions of
`Finset.univ` is all of `Finset.univ : Finset (U × U)`, then at least one of the two partitions is
the indiscrete partition `⊤`. -/
theorem Finpartition.eq_top_or_eq_top_of_inditset_union {U : Type*} [Fintype U] [DecidableEq U]
    {π σ : _root_.Finpartition (Finset.univ : Finset U)}
    (h : Finpartition.inditset π ∪ Finpartition.inditset σ = Finset.univ) : π = ⊤ ∨ σ = ⊤ := by
  by_contra hnot
  push Not at hnot
  have hπ : (Finpartition.ditset π).Nonempty := Finpartition.ditset_nonempty_iff.2 hnot.1
  have hσ : (Finpartition.ditset σ).Nonempty := Finpartition.ditset_nonempty_iff.2 hnot.2
  obtain ⟨x, hx⟩ := Finpartition.exists_mem_ditset_inter hπ hσ
  obtain ⟨hxπ, hxσ⟩ := Finset.mem_inter.1 hx
  have hxuniv : x ∈ Finpartition.inditset π ∪ Finpartition.inditset σ := h ▸ Finset.mem_univ x
  rcases Finset.mem_union.1 hxuniv with hxind | hxind
  · exact (Finpartition.mem_ditset.1 hxπ) (Finpartition.mem_inditset.1 hxind)
  · exact (Finpartition.mem_ditset.1 hxσ) (Finpartition.mem_inditset.1 hxind)

/-- **Graph-theoretic Common Dits Theorem (preconnected form)**: for any simple graph `G` on `U`,
if `G` is not preconnected, then its complement `Gᶜ` is preconnected. -/
theorem SimpleGraph.preconnected_compl_of_not_preconnected {U : Type*} {G : _root_.SimpleGraph U}
    (hG : ¬ G.Preconnected) : Gᶜ.Preconnected :=
  G.connected_or_preconnected_compl.resolve_left fun hc ↦ hG hc.preconnected

end CommonDits

end PaperLib
