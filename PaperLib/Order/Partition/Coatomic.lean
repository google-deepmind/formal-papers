/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Order.Partition.TwoRefinement

import Mathlib.Data.Fintype.Order
import PaperLib.Combinatorics.Enumerative.AssociatedStirling
import PaperLib.Combinatorics.Enumerative.Twelvefold

/-!
# Coatoms and Coatomicity of Equivalence Relations and Set Partitions

Coatom characterizations, coatomistic infimum decompositions, order isomorphisms between finite
partitions (`Finpartition`), equivalence relations (`Setoid`), and setoid partitions
(`Setoid.Partitions`), upper-interval bijections for 2-block coarsenings, and exact Stirling
enumerations of coatoms.

All results are proved unconditionally under standard Lean axioms.

## Main definitions

* `Finpartition.univSetoid`: kernel equivalence relation on `α` induced by a finite partition of
  `Finset.univ`.
* `Finpartition.setoidOrderIso`, `Finpartition.partitionsOrderIso`: canonical order isomorphisms
  `Finpartition (Finset.univ : Finset α) ≃o Setoid α` and
  `Finpartition (Finset.univ : Finset α) ≃o Setoid.Partitions α`.
* `Finpartition.twoBlockPartitionsIciEquiv`: bijection between coatoms of `Finpartition s` above
  `P` and coatoms of `Finpartition P.parts`.

## Main results

* `Setoid.isCoatom_ker_prop`, `Setoid.isCoatom_iff`, `Setoid.sInf_coatoms_above_eq`,
  `Setoid.isCoatomistic`, `Setoid.isCoatomic`: characterization of coatoms of `Setoid α` as
  two-class equivalence relations, infimum recovery from coatoms above `r`, and coatomicity of
  `Setoid α`.
* `Setoid.Partitions.isCoatom_iff`, `Setoid.Partitions.isCoatom_iff_exists_compl`,
  `Setoid.Partitions.sInf_coatoms_above_eq`, `Setoid.Partitions.isCoatomistic`,
  `Setoid.Partitions.isCoatomic`: corresponding coatom characterizations, infimum recovery, and
  coatomicity for `Setoid.Partitions α`.
* `Finpartition.univSetoid_le_iff`, `Finpartition.univSetoid_ofSetoid`,
  `Finpartition.ofSetoid_univSetoid`: refinement-order preservation and mutual inverse identities
  underlying the order isomorphisms with `Setoid α` and `Setoid.Partitions α`.
* `Finpartition.isCoatom_iff_card_parts_eq_two`,
  `Finpartition.isCoatom_iff_mem_twoBlockPartitions`, `Finpartition.isCoatomic`,
  `Finpartition.inf_coatoms_above_eq`, `Finpartition.inf_twoBlockPartitions_above_eq`:
  2-block characterization of coatoms in `Finpartition s` and recovery of every finite partition
  as the finset infimum of all coatoms above it.
* `Finpartition.card_twoBlockPartitions`, `Finpartition.card_twoBlockPartitions_above`: exact
  closed forms `2 ^ (#s - 1) - 1` and `2 ^ (#P.parts - 1) - 1` for 2-block partitions and coatoms
  above `P`.

## References

* G. Grätzer, *Lattice Theory: Foundation*, Springer, Basel, 2011,
  doi:10.1007/978-3-0348-0018-1, ISBN 978-3-0348-0018-1.
* B. A. Davey and H. A. Priestley, *Introduction to Lattices and Order*, 2nd ed., Cambridge
  University Press, New York, 2002, doi:10.1017/cbo9780511809088, ISBN 0-521-78451-4.
* R. P. Stanley, *Enumerative Combinatorics, Volume 1*, 2nd ed., Cambridge Studies in Advanced
  Mathematics 49, Cambridge University Press, 2012, ISBN 978-1-107-60262-5.
* G. Marrelec, A. Giron, *Inferring the finest pattern of mutual independence from data*,
  arXiv:2306.12984 (2023) (source licensed under CC BY 4.0).
-/

public section

open Finset

/-! ### 1. Coatoms and coatomicity of `Setoid` and `Setoid.Partitions` -/

namespace Setoid

section SetoidCoatoms
variable {α : Type*}

private lemma le_ker_rel (r : Setoid α) (a : α) : r ≤ Setoid.ker (fun z ↦ r z a) :=
  fun _ _ huv ↦ propext ⟨fun hua ↦ r.trans' (r.symm' huv) hua, fun hva ↦ r.trans' huv hva⟩

/-- If `p : α → Prop` takes both `True` and `False` values (`p a` and `¬ p b`), then the two-fiber
kernel equivalence relation `Setoid.ker p` is a coatom of `Setoid α`. -/
theorem isCoatom_ker_prop {p : α → Prop} {a b : α} (ha : p a) (hb : ¬ p b) :
    IsCoatom (Setoid.ker p) := by
  refine ⟨fun htop ↦ ?_, fun s hs ↦ ?_⟩
  · have hab : Setoid.ker p a b := by rw [htop]; trivial
    exact hb (hab ▸ ha)
  · obtain ⟨hs_le, hnot_le⟩ := lt_iff_le_not_ge.mp hs
    have hker : ∀ {z w : α}, (p z ↔ p w) → s z w := fun h ↦ hs_le (propext h)
    have hex : ∃ u v : α, s u v ∧ ¬ (p u ↔ p v) := by
      by_contra hall
      push Not at hall
      exact hnot_le fun u v huv ↦ propext (hall u v huv)
    obtain ⟨u, v, huv, hiff⟩ := hex
    have hab : s a b := by
      by_cases hu : p u
      · have hv : ¬ p v := fun hv ↦ hiff ⟨fun _ ↦ hv, fun _ ↦ hu⟩
        exact s.trans' (hker (iff_of_true ha hu))
          (s.trans' huv (hker (iff_of_false hv hb)))
      · have hv : p v := by
          by_contra hv
          exact hiff (iff_of_false hu hv)
        exact s.trans' (hker (iff_of_true ha hv))
          (s.trans' (s.symm' huv) (hker (iff_of_false hu hb)))
    rw [Setoid.eq_top_iff]
    intro x y
    by_cases hx : p x <;> by_cases hy : p y
    · exact hker (iff_of_true hx hy)
    · exact s.trans' (hker (iff_of_true hx ha)) (s.trans' hab (hker (iff_of_false hb hy)))
    · exact s.trans' (hker (iff_of_false hx hb))
        (s.trans' (s.symm' hab) (hker (iff_of_true ha hy)))
    · exact hker (iff_of_false hx hy)

/-- An equivalence relation `r : Setoid α` is a coatom in the complete lattice `Setoid α` if and
only if there exist `a, b : α` not related by `r` whose equivalence classes cover `α`. -/
theorem isCoatom_iff {r : Setoid α} :
    IsCoatom r ↔ ∃ a b : α, ¬ r a b ∧ ∀ x : α, r x a ∨ r x b := by
  constructor
  · intro hr
    have hnot : ¬ ∀ x y : α, r x y := fun hall ↦ hr.1 (Setoid.eq_top_iff.mpr hall)
    push Not at hnot
    obtain ⟨a, b, hab⟩ := hnot
    refine ⟨a, b, hab, fun x ↦ ?_⟩
    by_contra hx
    push Not at hx
    obtain ⟨hxa, hxb⟩ := hx
    let c : Setoid α := Setoid.ker (fun z ↦ r z a)
    have hba_not : ¬ r b a := fun hba ↦ hab (r.symm' hba)
    have hrc : r ≤ c := le_ker_rel r a
    have hc_not_top : c ≠ ⊤ := fun htop ↦ by
      have hca : c b a := by rw [htop]; trivial
      exact hba_not ((iff_of_eq hca).mpr (r.refl' a))
    have hcr : c ≤ r := by
      by_contra hnot_cr
      exact hc_not_top (hr.2 c (lt_iff_le_not_ge.mpr ⟨hrc, hnot_cr⟩))
    have hcbx : c b x := propext (iff_of_false hba_not hxa)
    exact hxb (r.symm' (hcr hcbx))
  · rintro ⟨a, b, hab, hcov⟩
    have heq : r = Setoid.ker (fun z ↦ r z a) := by
      refine le_antisymm (le_ker_rel r a) fun x y hiff ↦ ?_
      rcases hcov x with hxa | hxb
      · exact r.trans' hxa (r.symm' ((iff_of_eq hiff).mp hxa))
      · have hy_not_a : ¬ r y a := fun hya ↦
          hab (r.trans' (r.symm' ((iff_of_eq hiff).mpr hya)) hxb)
        exact r.trans' hxb (r.symm' ((hcov y).resolve_left hy_not_a))
    rw [heq]
    exact isCoatom_ker_prop (r.refl' a) fun hba ↦ hab (r.symm' hba)

/-- Every equivalence relation `r : Setoid α` equals the infimum of all coatoms of `Setoid α`
above `r`. -/
theorem sInf_coatoms_above_eq (r : Setoid α) :
    sInf {c : Setoid α | IsCoatom c ∧ r ≤ c} = r := by
  refine le_antisymm ?_ (le_sInf fun _ hc ↦ hc.2)
  intro x y hxy
  by_contra hnot
  let c : Setoid α := Setoid.ker (fun z ↦ r z x)
  have hyx_not : ¬ r y x := fun hyx ↦ hnot (r.symm' hyx)
  have hmem : c ∈ {c : Setoid α | IsCoatom c ∧ r ≤ c} :=
    ⟨isCoatom_ker_prop (r.refl' x) hyx_not, le_ker_rel r x⟩
  exact hyx_not ((iff_of_eq (sInf_iff.mp hxy c hmem)).mp (r.refl' x))

/-- The complete lattice `Setoid α` of equivalence relations on any type `α` is coatomistic. -/
theorem isCoatomistic (α : Type*) : IsCoatomistic (Setoid α) :=
  CompleteLattice.isCoatomistic_iff.mpr fun r ↦
    ⟨{c : Setoid α | IsCoatom c ∧ r ≤ c}, (sInf_coatoms_above_eq r).symm, fun _ hc ↦ hc.1⟩

/-- The complete lattice `Setoid α` of equivalence relations on any type `α` is coatomic. -/
theorem isCoatomic (α : Type*) : IsCoatomic (Setoid α) := by
  have := isCoatomistic α
  infer_instance

end SetoidCoatoms

/-! ### 2. Coatoms and coatomicity of `Setoid.Partitions` -/

namespace Partitions

section PartitionsCoatoms
variable {α : Type*}

/-- A partition `p : Setoid.Partitions α` is a coatom if and only if there exist distinct elements
`a, b : α` lying in different blocks of `p` such that every element of `α` lies in the same block
as `a` or `b`. -/
theorem isCoatom_iff {p : Setoid.Partitions α} :
    IsCoatom p ↔ ∃ a b : α,
      (¬ ∀ s ∈ p.toSet, a ∈ s → b ∈ s) ∧
        ∀ x : α, (∀ s ∈ p.toSet, x ∈ s → a ∈ s) ∨ (∀ s ∈ p.toSet, x ∈ s → b ∈ s) := by
  rw [← (Setoid.Partition.orderIso α).symm.isCoatom_iff, Setoid.isCoatom_iff]
  rfl

/-- Set-level characterization of coatoms in `Setoid.Partitions α`: `p` is a coatom if and only if
`p.toSet = {s, sᶜ}` for some nonempty subset `s : Set α` with nonempty complement `sᶜ`. -/
theorem isCoatom_iff_exists_compl {p : Setoid.Partitions α} :
    IsCoatom p ↔ ∃ s : Set α, s.Nonempty ∧ sᶜ.Nonempty ∧ p.toSet = {s, sᶜ} := by
  rw [← (Setoid.Partition.orderIso α).symm.isCoatom_iff, Setoid.isCoatom_iff]
  set r : Setoid α := (Setoid.Partition.orderIso α).symm p
  have hr_classes : r.classes = p.toSet := classes_mkClasses p.toSet p.isPartition
  constructor
  · rintro ⟨a, b, hab, hcov⟩
    refine ⟨{x | r x a}, ⟨a, r.refl' a⟩, ⟨b, fun hba ↦ hab (r.symm' hba)⟩, ?_⟩
    rw [← hr_classes]
    have hcompl : ({x | r x a} : Set α)ᶜ = {x | r x b} := by
      ext x
      simp only [Set.mem_compl_iff, Set.mem_ofPred_eq]
      exact ⟨fun hxa ↦ (hcov x).resolve_left hxa,
        fun hxb hxa ↦ hab (r.trans' (r.symm' hxa) hxb)⟩
    rw [hcompl]
    ext C
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · rintro ⟨y, rfl⟩
      rcases hcov y with hya | hyb
      · left
        ext x
        exact ⟨fun hxy ↦ r.trans' hxy hya, fun hxa ↦ r.trans' hxa (r.symm' hya)⟩
      · right
        ext x
        exact ⟨fun hxy ↦ r.trans' hxy hyb, fun hxb ↦ r.trans' hxb (r.symm' hyb)⟩
    · rintro (rfl | rfl)
      exacts [r.mem_classes a, r.mem_classes b]
  · rintro ⟨s, ⟨a, ha⟩, ⟨b, hb⟩, hp_eq⟩
    have hs_mem : s ∈ p.toSet := hp_eq ▸ Set.mem_insert s {sᶜ}
    have hsc_mem : sᶜ ∈ p.toSet :=
      hp_eq ▸ Set.mem_insert_of_mem s (Set.mem_singleton sᶜ)
    have hnot_ab : ¬ r a b := fun hab ↦ hb (hab s hs_mem ha)
    refine ⟨a, b, hnot_ab, fun x ↦ ?_⟩
    by_cases hxs : x ∈ s
    · left
      intro t ht hxt
      rwa [eq_of_mem_eqv_class p.isPartition.2 ht hxt hs_mem hxs]
    · right
      intro t ht hxt
      rwa [eq_of_mem_eqv_class p.isPartition.2 ht hxt hsc_mem hxs]

/-- Every partition `p : Setoid.Partitions α` equals the infimum of all coatoms of
`Setoid.Partitions α` above `p`. -/
theorem sInf_coatoms_above_eq (p : Setoid.Partitions α) :
    sInf {c : Setoid.Partitions α | IsCoatom c ∧ p ≤ c} = p := by
  let e := Setoid.Partition.orderIso α
  refine le_antisymm ?_ (le_sInf fun _ hc ↦ hc.2)
  rw [← e.symm.map_rel_iff]
  have hrhs : e.symm p = sInf {r : Setoid α | IsCoatom r ∧ e.symm p ≤ r} :=
    (Setoid.sInf_coatoms_above_eq (e.symm p)).symm
  rw [hrhs]
  refine le_sInf fun r ⟨hr, hpr⟩ ↦ ?_
  have hmem : e r ∈ {c : Setoid.Partitions α | IsCoatom c ∧ p ≤ c} :=
    ⟨(e.isCoatom_iff r).mpr hr, by simpa using e.monotone hpr⟩
  simpa using e.symm.monotone (sInf_le hmem)

/-- The complete lattice `Setoid.Partitions α` of set partitions on `α` is coatomistic. -/
theorem isCoatomistic (α : Type*) : IsCoatomistic (Setoid.Partitions α) :=
  CompleteLattice.isCoatomistic_iff.mpr fun p ↦
    ⟨{c : Setoid.Partitions α | IsCoatom c ∧ p ≤ c},
      (sInf_coatoms_above_eq p).symm, fun _ hc ↦ hc.1⟩

/-- The complete lattice `Setoid.Partitions α` of set partitions on any type `α` is coatomic. -/
theorem isCoatomic (α : Type*) : IsCoatomic (Setoid.Partitions α) := by
  have := isCoatomistic α
  infer_instance

end PartitionsCoatoms

end Partitions
end Setoid

/-! ### 3. Order isomorphisms between `Finpartition`, `Setoid`, and `Setoid.Partitions` -/

namespace Finpartition

section SetoidBridge
variable {α : Type*} [Fintype α] [DecidableEq α]

/-- Kernel equivalence relation on `α` induced by a finite partition `P` of `Finset.univ`,
relating `x` and `y` when `P.part x = P.part y`. -/
def univSetoid (P : Finpartition (Finset.univ : Finset α)) : Setoid α :=
  Setoid.ker P.part

/-- Definitional formula for `Finpartition.univSetoid` as `Setoid.ker P.part`. -/
theorem univSetoid_def (P : Finpartition (Finset.univ : Finset α)) :
    P.univSetoid = Setoid.ker P.part := by
  rfl

@[simp]
theorem univSetoid_rel_iff {P : Finpartition (Finset.univ : Finset α)} {x y : α} :
    P.univSetoid x y ↔ P.part x = P.part y := by
  rfl

/-- On a finite type `α`, `univSetoid` on `Finpartition (Finset.univ : Finset α)` preserves and
reflects the refinement order. -/
theorem univSetoid_le_iff {P Q : Finpartition (Finset.univ : Finset α)} :
    P.univSetoid ≤ Q.univSetoid ↔ P ≤ Q := by
  constructor
  · intro h
    rw [le_iff_forall_part_subset]
    intro x y hy
    have hxy : P.part y = P.part x :=
      (P.mem_part_iff_part_eq_part (mem_univ y) (mem_univ x)).mp hy
    exact (Q.mem_part_iff_part_eq_part (mem_univ y) (mem_univ x)).mpr (h hxy)
  · exact fun h x y hxy ↦ part_eq_part_of_le h hxy

/-- Left inverse identity `(ofSetoid s).univSetoid = s` on a finite type `α`. -/
@[simp]
theorem univSetoid_ofSetoid (s : Setoid α) [DecidableRel s.r] :
    (Finpartition.ofSetoid s).univSetoid = s := by
  ext x y
  rw [univSetoid_rel_iff,
    ← (Finpartition.ofSetoid s).mem_part_iff_part_eq_part (mem_univ x) (mem_univ y),
    mem_part_ofSetoid_iff_rel]
  exact s.comm'

/-- Right inverse identity `ofSetoid P.univSetoid = P` on a finite type `α`. -/
@[simp]
theorem ofSetoid_univSetoid (P : Finpartition (Finset.univ : Finset α))
    [DecidableRel P.univSetoid.r] :
    Finpartition.ofSetoid P.univSetoid = P := by
  refine ext_of_part fun x _ ↦ ?_
  ext y
  rw [mem_part_ofSetoid_iff_rel, univSetoid_rel_iff,
    P.mem_part_iff_part_eq_part (mem_univ y) (mem_univ x), eq_comm]

/-- Order isomorphism between finite partitions of `Finset.univ : Finset α` and equivalence
relations `Setoid α` on a finite type `α`. -/
noncomputable def setoidOrderIso : Finpartition (Finset.univ : Finset α) ≃o Setoid α where
  toFun := univSetoid
  invFun s := @Finpartition.ofSetoid _ _ _ s (Classical.decRel s.r)
  left_inv P := by classical exact ofSetoid_univSetoid P
  right_inv s := by classical exact univSetoid_ofSetoid s
  map_rel_iff' := univSetoid_le_iff

/-- Forward evaluation of `Finpartition.setoidOrderIso`. -/
@[simp, grind =]
theorem setoidOrderIso_apply (P : Finpartition (Finset.univ : Finset α)) :
    setoidOrderIso P = P.univSetoid := by
  rfl

/-- Inverse evaluation of `Finpartition.setoidOrderIso` for an equivalence relation with a
`DecidableRel` instance. -/
@[simp, grind =]
theorem setoidOrderIso_symm_apply (s : Setoid α) [DecidableRel s.r] :
    setoidOrderIso.symm s = Finpartition.ofSetoid s := by
  apply setoidOrderIso.injective
  rw [OrderIso.apply_symm_apply, setoidOrderIso_apply, univSetoid_ofSetoid]

/-- Order isomorphism between finite partitions of `Finset.univ : Finset α` and set partitions
`Setoid.Partitions α` on a finite type `α`. -/
noncomputable def partitionsOrderIso :
    Finpartition (Finset.univ : Finset α) ≃o Setoid.Partitions α :=
  setoidOrderIso.trans (Setoid.Partition.orderIso α)

/-- Definitional factorization of `Finpartition.partitionsOrderIso`. -/
theorem partitionsOrderIso_def :
    (partitionsOrderIso (α := α)) = setoidOrderIso.trans (Setoid.Partition.orderIso α) := by
  rfl

@[simp, grind =]
theorem partitionsOrderIso_apply (P : Finpartition (Finset.univ : Finset α)) :
    partitionsOrderIso P = Setoid.Partition.orderIso α P.univSetoid := by
  rfl

@[simp, grind =]
theorem partitionsOrderIso_symm_apply (p : Setoid.Partitions α) :
    partitionsOrderIso.symm p = setoidOrderIso.symm ((Setoid.Partition.orderIso α).symm p) := by
  rfl

end SetoidBridge

/-! ### 4. Coatoms, coatomicity, and infimum recovery for `Finpartition` -/

section FinpartitionCoatomBasic
variable {α : Type*} [DecidableEq α] {s : Finset α}

/-- A finite partition `P : Finpartition s` is a coatom if and only if `#P.parts = 2` (holding
uniformly for all finite sets `s`, including `s = ∅` and `#s = 1`). -/
theorem isCoatom_iff_card_parts_eq_two {P : Finpartition s} :
    IsCoatom P ↔ #P.parts = 2 := by
  rw [← covBy_top_iff, covBy_iff_card_parts]
  constructor
  · rintro ⟨-, hcard⟩
    by_cases hs : s = ∅
    · subst hs
      rw [parts_eq_empty_iff.mpr (rfl : (∅ : Finset α) = ⊥), card_empty] at hcard
      omega
    · rw [parts_top hs, card_singleton] at hcard
      exact hcard
  · intro hcard
    have hs : s ≠ ∅ := by
      rintro rfl
      rw [parts_eq_empty_iff.mpr (rfl : (∅ : Finset α) = ⊥), card_empty] at hcard
      omega
    exact ⟨le_top, by rw [hcard, parts_top hs, card_singleton]⟩

/-- A finite partition `P : Finpartition s` is a coatom iff `P ∈ twoBlockPartitions s`. -/
theorem isCoatom_iff_mem_twoBlockPartitions {P : Finpartition s} :
    IsCoatom P ↔ P ∈ twoBlockPartitions s :=
  isCoatom_iff_card_parts_eq_two.trans mem_twoBlockPartitions_iff.symm

end FinpartitionCoatomBasic

/-- Decidability of `IsCoatom` on `Finpartition s` via `#P.parts = 2`. -/
local instance instDecidablePredIsCoatomFinpartition {α : Type*} [DecidableEq α] {s : Finset α} :
    DecidablePred (IsCoatom : Finpartition s → Prop) :=
  fun _ ↦ decidable_of_iff _ isCoatom_iff_card_parts_eq_two.symm

section FinpartitionCoatoms
variable {α : Type*} [DecidableEq α] {s : Finset α}

/-- The poset `Finpartition s` of finite partitions of any `s : Finset α` is coatomic. -/
theorem isCoatomic (s : Finset α) : IsCoatomic (Finpartition s) :=
  inferInstance

private lemma eq_of_le_of_coatoms_le {P M : Finpartition s} (hPM : P ≤ M)
    (hco : ∀ Q : Finpartition s, IsCoatom Q → P ≤ Q → M ≤ Q) : M = P := by
  refine le_antisymm ?_ hPM
  rw [le_iff_forall_part_subset]
  intro x y hy
  have hxs : x ∈ s := M.part_nonempty.mp ⟨y, hy⟩
  have hys : y ∈ s := M.part_subset x hy
  by_contra hy_not
  have hPx_ne : (P.part x).Nonempty := ⟨x, P.mem_part hxs⟩
  have hs_diff_ne : (s \ P.part x).Nonempty := ⟨y, Finset.mem_sdiff.mpr ⟨hys, hy_not⟩⟩
  let Q : Finpartition s := splitPartition s (P.part x)
  have hQ_parts : Q.parts = {P.part x, s \ P.part x} :=
    parts_splitPartition_of_le (P.part_subset x) hPx_ne.ne_empty hs_diff_ne.ne_empty
  have hne_blocks : P.part x ≠ s \ P.part x := fun heq ↦
    (Finset.mem_sdiff.mp (heq ▸ P.mem_part hxs)).2 (P.mem_part hxs)
  have hQ_coatom : IsCoatom Q := by
    rw [isCoatom_iff_card_parts_eq_two, hQ_parts, Finset.card_pair hne_blocks]
  have hPQ : P ≤ Q := by
    intro B hB
    by_cases hB_eq : B = P.part x
    · exact ⟨P.part x, hQ_parts ▸ Finset.mem_insert_self _ _, hB_eq.le⟩
    · refine ⟨s \ P.part x,
        hQ_parts ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _), fun z hz ↦ ?_⟩
      exact Finset.mem_sdiff.mpr ⟨P.le hB hz,
        fun hzx ↦ hB_eq (P.eq_of_mem_parts hB (P.part_mem.mpr hxs) hz hzx)⟩
  have hyQ : y ∈ Q.part x := part_mono (hco Q hQ_coatom hPQ) x hy
  rw [part_splitPartition_of_subset_of_mem (P.part_subset x) (P.mem_part hxs)] at hyQ
  exact hy_not hyQ

/-- Every finite partition `P : Finpartition s` equals the finset infimum of all coatoms of
`Finpartition s` above `P` (including `P = ⊤`, where the empty filter has infimum `⊤`). -/
theorem inf_coatoms_above_eq (P : Finpartition s) :
    (Finset.univ.filter (fun Q : Finpartition s ↦ IsCoatom Q ∧ P ≤ Q)).inf id = P :=
  eq_of_le_of_coatoms_le
    (Finset.le_inf fun _ hQ ↦ (Finset.mem_filter.mp hQ).2.2)
    (fun Q hQ hPQ ↦ Finset.inf_le (Finset.mem_filter.mpr ⟨Finset.mem_univ Q, hQ, hPQ⟩))

/-- Variant of `Finpartition.inf_coatoms_above_eq` stated over `twoBlockPartitions s`. -/
theorem inf_twoBlockPartitions_above_eq (P : Finpartition s) :
    ((twoBlockPartitions s).filter (P ≤ ·)).inf id = P :=
  eq_of_le_of_coatoms_le
    (Finset.le_inf fun _ hQ ↦ (Finset.mem_filter.mp hQ).2)
    (fun _ hQ hPQ ↦ Finset.inf_le
      (Finset.mem_filter.mpr ⟨isCoatom_iff_mem_twoBlockPartitions.mp hQ, hPQ⟩))

end FinpartitionCoatoms

/-! ### 5. Upper-interval equivalence and Stirling enumeration of 2-block partitions -/

section Enumeration
variable {α : Type*} [DecidableEq α] {s : Finset α}

/-- Equivalence between coatoms of `Finpartition s` above `P` and coatoms of
`Finpartition P.parts`, induced by `P.coarseningOrderIsoParts`. -/
def twoBlockPartitionsIciEquiv (P : Finpartition s) :
    {Q : Finpartition s // IsCoatom Q ∧ P ≤ Q} ≃ {C : Finpartition P.parts // IsCoatom C} where
  toFun Q := ⟨P.coarseningOrderIsoParts.symm ⟨Q.val, Q.property.2⟩, by
    rw [OrderIso.isCoatom_iff]
    exact Q.property.1.Ici Q.property.2⟩
  invFun C := ⟨(P.coarseningOrderIsoParts C.val).val,
    IsCoatom.of_isCoatom_coe_Ici ((P.coarseningOrderIsoParts.isCoatom_iff C.val).mpr C.property),
    (P.coarseningOrderIsoParts C.val).property⟩
  left_inv Q := Subtype.ext <| by
    have h := congrArg Subtype.val
        (P.coarseningOrderIsoParts.apply_symm_apply ⟨Q.val, Q.property.2⟩)
    exact h
  right_inv C := Subtype.ext <| P.coarseningOrderIsoParts.symm_apply_apply C.val

@[simp, grind =]
theorem twoBlockPartitionsIciEquiv_apply (P : Finpartition s)
    (Q : {Q : Finpartition s // IsCoatom Q ∧ P ≤ Q}) :
    (P.twoBlockPartitionsIciEquiv Q).val =
        P.coarseningOrderIsoParts.symm ⟨Q.val, Q.property.2⟩ := by
  rfl

@[simp, grind =]
theorem twoBlockPartitionsIciEquiv_symm_apply (P : Finpartition s)
    (C : {C : Finpartition P.parts // IsCoatom C}) :
    (P.twoBlockPartitionsIciEquiv.symm C).val = P.coarsenPartitionParts C.val := by
  rfl

/-- For any nonempty finite set `s`, the number of 2-block partitions of `s` is
`2 ^ (#s - 1) - 1`. -/
theorem card_twoBlockPartitions (hs : s.Nonempty) :
    #(twoBlockPartitions s) = 2 ^ (#s - 1) - 1 := by
  rw [twoBlockPartitions_def, card_filter_card_parts_eq,
    Nat.stirlingSecond_two_right hs.card_pos]

/-- For any finite partition `P` of a nonempty finite set `s`, the number of coatoms of
`Finpartition s` above `P` equals `2 ^ (#P.parts - 1) - 1`. -/
theorem card_twoBlockPartitions_above (P : Finpartition s) (hs : s.Nonempty) :
    #{Q : Finpartition s | IsCoatom Q ∧ P ≤ Q} = 2 ^ (#P.parts - 1) - 1 := by
  have h1 : #{Q : Finpartition s | IsCoatom Q ∧ P ≤ Q} =
      Fintype.card {Q : Finpartition s // IsCoatom Q ∧ P ≤ Q} := by
    rw [Fintype.card_subtype]
  have h2 : Fintype.card {C : Finpartition P.parts // IsCoatom C} =
      #(twoBlockPartitions P.parts) := by
    rw [Fintype.card_subtype]
    exact congrArg Finset.card (Finset.ext fun C ↦ by
      simp [isCoatom_iff_mem_twoBlockPartitions])
  rw [h1, Fintype.card_congr P.twoBlockPartitionsIciEquiv, h2,
    card_twoBlockPartitions (P.parts_nonempty hs.ne_empty)]

end Enumeration

/-! ### 6. Concrete witnesses and sharpness on `Fin 3` and `Fin 4` -/

section Witnesses

private def splitFin4 (u : Finset (Fin 4)) : Finpartition (Finset.univ : Finset (Fin 4)) :=
  splitPartition Finset.univ u

/-- On `Fin 3`, the type of coatoms of `Finpartition (Finset.univ : Finset (Fin 3))` has
cardinality `3` and is nontrivial. -/
theorem nontrivial_coatoms_fin_three :
    Nontrivial {Q : Finpartition (Finset.univ : Finset (Fin 3)) // IsCoatom Q} ∧
      #(twoBlockPartitions (Finset.univ : Finset (Fin 3))) = 3 := by
  have hcard : #(twoBlockPartitions (Finset.univ : Finset (Fin 3))) = 3 := by
    rw [card_twoBlockPartitions Finset.univ_nonempty, Finset.card_univ, Fintype.card_fin]
    decide
  refine ⟨?_, hcard⟩
  rw [← Fintype.one_lt_card_iff_nontrivial]
  have hbij : Fintype.card {Q : Finpartition (Finset.univ : Finset (Fin 3)) // IsCoatom Q} =
      #(twoBlockPartitions (Finset.univ : Finset (Fin 3))) := by
    rw [Fintype.card_subtype]
    exact congrArg Finset.card (Finset.ext fun Q ↦ by
      simp [isCoatom_iff_mem_twoBlockPartitions])
  rw [hbij, hcard]
  decide

/-- Boundary witness at `⊤` on `Fin 3`: the filter of coatoms above `⊤` is empty, and its
finset infimum evaluates to `⊤`. -/
theorem inf_coatoms_above_top_fin_three :
    (Finset.univ.filter
        (fun Q : Finpartition (Finset.univ : Finset (Fin 3)) ↦ IsCoatom Q ∧ ⊤ ≤ Q)) = ∅ ∧
      (Finset.univ.filter
        (fun Q : Finpartition (Finset.univ : Finset (Fin 3)) ↦ IsCoatom Q ∧ ⊤ ≤ Q)).inf id =
          ⊤ := by
  refine ⟨?_, inf_coatoms_above_eq ⊤⟩
  ext Q
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false,
    not_and]
  exact fun hQ htop ↦ hQ.1 (top_le_iff.mp htop)

/-- Strict 2-block coatom separation witness on `Fin 4`: for the 2-block partition `P` with parts
`{{0, 1}, {2, 3}}`, there is a unique coatom above `P` (`P` itself), whereas `⊥` lies below `7`
coatoms, and meeting `P` with the distinct coatom `Q₂` with parts `{{0}, {1, 2, 3}}` yields a
3-block partition `⊥ < P ⊓ Q₂ < P`. -/
theorem exists_coatoms_sep_fin_four :
    ∃ (P Q₂ : Finpartition (Finset.univ : Finset (Fin 4))),
      IsCoatom P ∧ IsCoatom Q₂ ∧ P ≠ Q₂ ∧
        #{Q : Finpartition (Finset.univ : Finset (Fin 4)) | IsCoatom Q ∧ P ≤ Q} = 1 ∧
        #{Q : Finpartition (Finset.univ : Finset (Fin 4)) | IsCoatom Q ∧ ⊥ ≤ Q} = 7 ∧
        #(P ⊓ Q₂).parts = 3 ∧ ⊥ < P ⊓ Q₂ ∧ P ⊓ Q₂ < P := by
  let u : Finset (Fin 4) := {0, 1}
  let v : Finset (Fin 4) := {0}
  have hu_ne : u.Nonempty := ⟨0, by decide⟩
  have hv_ne : v.Nonempty := ⟨0, by decide⟩
  have huc_ne : (Finset.univ \ u).Nonempty := ⟨2, by decide⟩
  have hvc_ne : (Finset.univ \ v).Nonempty := ⟨1, by decide⟩
  let P := splitFin4 u
  let Q₂ := splitFin4 v
  have hP_parts : P.parts = {u, Finset.univ \ u} :=
    parts_splitPartition_of_le (Finset.subset_univ u) hu_ne.ne_empty huc_ne.ne_empty
  have hQ₂_parts : Q₂.parts = {v, Finset.univ \ v} :=
    parts_splitPartition_of_le (Finset.subset_univ v) hv_ne.ne_empty hvc_ne.ne_empty
  have hP_card : #P.parts = 2 := by
    rw [hP_parts]; decide
  have hQ₂_card : #Q₂.parts = 2 := by
    rw [hQ₂_parts]; decide
  have hP_coatom : IsCoatom P := isCoatom_iff_card_parts_eq_two.mpr hP_card
  have hQ₂_coatom : IsCoatom Q₂ := isCoatom_iff_card_parts_eq_two.mpr hQ₂_card
  have hne : P ≠ Q₂ := fun heq ↦ by
    have hmem : u ∈ Q₂.parts := heq ▸ (hP_parts ▸ Finset.mem_insert_self u _)
    rw [hQ₂_parts] at hmem
    revert hmem; decide
  have hP_above :
      #{Q : Finpartition (Finset.univ : Finset (Fin 4)) | IsCoatom Q ∧ P ≤ Q} = 1 := by
    rw [card_twoBlockPartitions_above P Finset.univ_nonempty, hP_card]
    decide
  have hbot_above :
      #{Q : Finpartition (Finset.univ : Finset (Fin 4)) | IsCoatom Q ∧ ⊥ ≤ Q} = 7 := by
    rw [card_twoBlockPartitions_above ⊥ Finset.univ_nonempty, card_bot, Finset.card_univ,
      Fintype.card_fin]
    decide
  have hinf_card : #(P ⊓ Q₂).parts = 3 := by
    rw [parts_inf, hP_parts, hQ₂_parts]
    decide
  have hbot_lt : ⊥ < P ⊓ Q₂ := by
    rw [bot_lt_iff_card_parts_lt, hinf_card, Finset.card_univ, Fintype.card_fin]
    decide
  have hlt_P : P ⊓ Q₂ < P :=
    lt_of_le_of_ne inf_le_left fun heq ↦ by
      have hc := congrArg (fun R ↦ #R.parts) heq
      rw [hinf_card, hP_card] at hc
      omega
  exact ⟨P, Q₂, hP_coatom, hQ₂_coatom, hne, hP_above, hbot_above, hinf_card, hbot_lt, hlt_P⟩

end Witnesses

end Finpartition
