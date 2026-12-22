/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Data.Set.Card
public import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
public import Mathlib.MeasureTheory.OuterMeasure.OfAddContent
public import Mathlib.Order.Filter.Ultrafilter.Basic
public import Mathlib.Topology.Compactness.Compact

/-!
# Loeb Product Spaces

This file constructs the no-quotient ultraproduct Loeb probability space associated to a sequence of
finite product spaces `∏ t : S, V n t` along a nonprincipal ultrafilter `𝒰` on `ℕ`, and establishes:

* `LoebProduct.loeb_saturation`: `ℵ₁`-saturation of internal sets;
* `LoebProduct.loebMeasure`: the complete Loeb probability measure via Carathéodory extension;
* `LoebProduct.exists_generateFrom_sandwich` and `LoebProduct.exists_internal_cover_of_null`:
  approximation of Loeb-measurable and null sets by internal sets.
-/

@[expose] public section

open Filter MeasureTheory Set
open scoped ENNReal Topology

namespace LoebProduct

section Space

/-- A finite-stage coordinate tuple over the part subset `S`. -/
abbrev Coord {m : ℕ} (V : ℕ → Fin m → Type) (S : Finset (Fin m)) (n : ℕ) : Type :=
  ∀ t : S, V n t.val

/-- The no-quotient ultraproduct space over part subset `S`, tagged by the ultrafilter `𝒰` so that
it carries a canonical Loeb `MeasurableSpace` instance. -/
@[ext]
structure Space {m : ℕ} (V : ℕ → Fin m → Type) (_𝒰 : Ultrafilter ℕ) (S : Finset (Fin m)) where
  /-- The sequence of finite-stage coordinate tuples. -/
  atStage : ∀ n : ℕ, Coord V S n

/-- The full ultraproduct space over all `m` parts. -/
abbrev FullSpace {m : ℕ} (V : ℕ → Fin m → Type) (𝒰 : Ultrafilter ℕ) : Type :=
  Space V 𝒰 Finset.univ

variable {m : ℕ} (V : ℕ → Fin m → Type) (𝒰 : Ultrafilter ℕ)

instance instNonemptySpace [∀ n t, Nonempty (V n t)] (S : Finset (Fin m)) :
    Nonempty (Space V 𝒰 S) :=
  ⟨⟨fun _ _ ↦ Classical.arbitrary _⟩⟩

/-- Restriction of a finite-stage coordinate tuple along `S ⊆ R`. -/
def projCoord {S R : Finset (Fin m)} (hSR : S ⊆ R) (n : ℕ)
    (x : Coord V R n) : Coord V S n :=
  fun t ↦ x ⟨t.val, hSR t.property⟩

/-- Coordinate projection along `S ⊆ R`. -/
def projSub {S R : Finset (Fin m)} (hSR : S ⊆ R)
    (x : Space V 𝒰 R) : Space V 𝒰 S :=
  ⟨fun n ↦ projCoord V hSR n (x.atStage n)⟩

/-- Projection from the full ultraproduct space onto part subset `S`. -/
def projFull (S : Finset (Fin m)) (x : FullSpace V 𝒰) : Space V 𝒰 S :=
  projSub V 𝒰 (Finset.subset_univ S) x

@[simp]
lemma projSub_atStage {S R : Finset (Fin m)} (hSR : S ⊆ R) (x : Space V 𝒰 R) (n : ℕ) :
    (projSub V 𝒰 hSR x).atStage n = projCoord V hSR n (x.atStage n) :=
  rfl

@[simp]
lemma projFull_atStage (S : Finset (Fin m)) (x : FullSpace V 𝒰) (n : ℕ) :
    (projFull V 𝒰 S x).atStage n = projCoord V (Finset.subset_univ S) n (x.atStage n) :=
  rfl

lemma projSub_comp {S T R : Finset (Fin m)} (hST : S ⊆ T) (hTR : T ⊆ R)
    (x : Space V 𝒰 R) :
    projSub V 𝒰 hST (projSub V 𝒰 hTR x) = projSub V 𝒰 (hST.trans hTR) x :=
  rfl

lemma projSub_projFull {S R : Finset (Fin m)} (hSR : S ⊆ R) (x : FullSpace V 𝒰) :
    projSub V 𝒰 hSR (projFull V 𝒰 R x) = projFull V 𝒰 S x :=
  rfl

/-- Splitting a finite-stage coordinate tuple on `R` into `S` and `R \ S`. -/
def splitCoord {S R : Finset (Fin m)} (hSR : S ⊆ R) (n : ℕ) :
    Coord V R n ≃ Coord V S n × Coord V (R \ S) n where
  toFun x := (projCoord V hSR n x, projCoord V Finset.sdiff_subset n x)
  invFun p t :=
    if h : t.val ∈ S then p.1 ⟨t.val, h⟩ else p.2 ⟨t.val, Finset.mem_sdiff.mpr ⟨t.property, h⟩⟩
  left_inv x := by
    funext t
    by_cases h : t.val ∈ S <;> simp [projCoord, h]
  right_inv p := by
    ext t
    · simp [projCoord, t.property]
    · have ht : t.val ∉ S := (Finset.mem_sdiff.mp t.property).2
      simp [projCoord, ht]

/-- Splitting `Space V 𝒰 R` into `Space V 𝒰 S × Space V 𝒰 (R \ S)`. -/
def splitSpace {S R : Finset (Fin m)} (hSR : S ⊆ R) :
    Space V 𝒰 R ≃ Space V 𝒰 S × Space V 𝒰 (R \ S) where
  toFun x := (projSub V 𝒰 hSR x, projSub V 𝒰 Finset.sdiff_subset x)
  invFun p := ⟨fun n ↦ (splitCoord V hSR n).symm (p.1.atStage n, p.2.atStage n)⟩
  left_inv x := by
    ext n t
    exact congrFun ((splitCoord V hSR n).left_inv (x.atStage n)) t
  right_inv p := by
    ext n t
    · exact congrFun (congrArg Prod.fst
        ((splitCoord V hSR n).right_inv (p.1.atStage n, p.2.atStage n))) t
    · exact congrFun (congrArg Prod.snd
        ((splitCoord V hSR n).right_inv (p.1.atStage n, p.2.atStage n))) t

@[simp]
lemma splitSpace_symm_atStage {S R : Finset (Fin m)} (hSR : S ⊆ R)
    (x : Space V 𝒰 S) (y : Space V 𝒰 (R \ S)) (n : ℕ) :
    ((splitSpace V 𝒰 hSR).symm (x, y)).atStage n =
      (splitCoord V hSR n).symm (x.atStage n, y.atStage n) :=
  rfl

@[simp]
lemma projSub_splitSpace_symm {S R : Finset (Fin m)} (hSR : S ⊆ R)
    (x : Space V 𝒰 S) (y : Space V 𝒰 (R \ S)) :
    projSub V 𝒰 hSR ((splitSpace V 𝒰 hSR).symm (x, y)) = x := by
  have h := (splitSpace V 𝒰 hSR).right_inv (x, y)
  exact congrArg Prod.fst h

@[simp]
lemma projFull_splitSpace_symm (S : Finset (Fin m))
    (x : Space V 𝒰 S) (y : Space V 𝒰 (Finset.univ \ S)) :
    projFull V 𝒰 S ((splitSpace V 𝒰 (Finset.subset_univ S)).symm (x, y)) = x :=
  projSub_splitSpace_symm V 𝒰 (Finset.subset_univ S) x y

/-- A right inverse to `projSub` obtained by filling missing coordinates arbitrarily. -/
noncomputable def secSub [∀ n t, Nonempty (V n t)] {S R : Finset (Fin m)} (hSR : S ⊆ R)
    (x : Space V 𝒰 S) : Space V 𝒰 R :=
  (splitSpace V 𝒰 hSR).symm (x, Classical.arbitrary _)

lemma projSub_secSub [∀ n t, Nonempty (V n t)] {S R : Finset (Fin m)} (hSR : S ⊆ R)
    (x : Space V 𝒰 S) :
    projSub V 𝒰 hSR (secSub V 𝒰 hSR x) = x :=
  projSub_splitSpace_symm V 𝒰 hSR x _

/-- The `y`-slice of a set `E ⊆ Space V 𝒰 R` along `S ⊆ R`. -/
def sliceSet {S R : Finset (Fin m)} (hSR : S ⊆ R)
    (E : Set (Space V 𝒰 R)) (y : Space V 𝒰 (R \ S)) : Set (Space V 𝒰 S) :=
  {x | (splitSpace V 𝒰 hSR).symm (x, y) ∈ E}

@[simp]
lemma mem_sliceSet {S R : Finset (Fin m)} (hSR : S ⊆ R)
    {E : Set (Space V 𝒰 R)} {y : Space V 𝒰 (R \ S)} {x : Space V 𝒰 S} :
    x ∈ sliceSet V 𝒰 hSR E y ↔ (splitSpace V 𝒰 hSR).symm (x, y) ∈ E :=
  Iff.rfl

@[simp]
lemma sliceSet_empty {S R : Finset (Fin m)} (hSR : S ⊆ R) (y : Space V 𝒰 (R \ S)) :
    sliceSet V 𝒰 hSR ∅ y = ∅ :=
  rfl

lemma sliceSet_compl {S R : Finset (Fin m)} (hSR : S ⊆ R)
    (E : Set (Space V 𝒰 R)) (y : Space V 𝒰 (R \ S)) :
    sliceSet V 𝒰 hSR Eᶜ y = (sliceSet V 𝒰 hSR E y)ᶜ :=
  rfl

lemma sliceSet_iUnion {S R : Finset (Fin m)} (hSR : S ⊆ R)
    {ι : Sort*} (f : ι → Set (Space V 𝒰 R)) (y : Space V 𝒰 (R \ S)) :
    sliceSet V 𝒰 hSR (⋃ i, f i) y = ⋃ i, sliceSet V 𝒰 hSR (f i) y := by
  ext x
  simp only [mem_sliceSet, Set.mem_iUnion]

lemma sliceSet_preimage_projSub {S R : Finset (Fin m)} (hSR : S ⊆ R)
    (E : Set (Space V 𝒰 S)) (y : Space V 𝒰 (R \ S)) :
    sliceSet V 𝒰 hSR (projSub V 𝒰 hSR ⁻¹' E) y = E := by
  ext x
  simp only [mem_sliceSet, Set.mem_preimage, projSub_splitSpace_symm]

lemma sdiff_inter_subset_univ_sdiff (S R : Finset (Fin m)) :
    R \ (R ∩ S) ⊆ Finset.univ \ S := by
  intro t ht
  rw [Finset.mem_sdiff] at ht ⊢
  refine ⟨Finset.mem_univ t, fun hS ↦ ht.2 (Finset.mem_inter.mpr ⟨ht.1, hS⟩)⟩

lemma projFull_splitSpace_symm_eq (S R : Finset (Fin m))
    (x : Space V 𝒰 S) (y : Space V 𝒰 (Finset.univ \ S)) :
    projFull V 𝒰 R ((splitSpace V 𝒰 (Finset.subset_univ S)).symm (x, y)) =
      (splitSpace V 𝒰 (Finset.inter_subset_left (s₁ := R) (s₂ := S))).symm
        (projSub V 𝒰 Finset.inter_subset_right x,
         projSub V 𝒰 (sdiff_inter_subset_univ_sdiff S R) y) := by
  ext n t
  simp only [projFull_atStage, splitSpace_symm_atStage, projCoord, splitCoord,
    Equiv.coe_fn_symm_mk, projSub_atStage]
  by_cases hS : t.val ∈ S
  · have hRS : t.val ∈ R ∩ S := Finset.mem_inter.mpr ⟨t.property, hS⟩
    simp [hS, hRS]
  · have hRS : t.val ∉ R ∩ S := fun h ↦ hS (Finset.mem_inter.mp h).2
    simp [hS, hRS]

end Space

section Internal

variable {m : ℕ} (V : ℕ → Fin m → Type) (𝒰 : Ultrafilter ℕ)

/-- The internal subset of `Space V 𝒰 S` defined by a sequence of finite-stage sets `A n`. -/
def intSet (S : Finset (Fin m)) (A : ∀ n, Set (Coord V S n)) : Set (Space V 𝒰 S) :=
  {x | {n | x.atStage n ∈ A n} ∈ 𝒰}

/-- A subset of `Space V 𝒰 S` is internal if it is `intSet V 𝒰 S A` for some sequence `A`. -/
def IsInternal (S : Finset (Fin m)) (E : Set (Space V 𝒰 S)) : Prop :=
  ∃ A, E = intSet V 𝒰 S A

@[simp]
lemma mem_intSet {S : Finset (Fin m)} {A : ∀ n, Set (Coord V S n)} {x : Space V 𝒰 S} :
    x ∈ intSet V 𝒰 S A ↔ {n | x.atStage n ∈ A n} ∈ 𝒰 :=
  Iff.rfl

lemma intSet_empty (S : Finset (Fin m)) :
    intSet V 𝒰 S (fun _ ↦ ∅) = ∅ := by
  ext x
  simp [intSet, Ultrafilter.empty_notMem]

lemma intSet_univ (S : Finset (Fin m)) :
    intSet V 𝒰 S (fun _ ↦ Set.univ) = Set.univ := by
  ext x
  simp only [mem_intSet, Set.mem_univ, Set.ofPred_true, iff_true]
  exact Filter.univ_mem

lemma intSet_compl (S : Finset (Fin m)) (A : ∀ n, Set (Coord V S n)) :
    (intSet V 𝒰 S A)ᶜ = intSet V 𝒰 S (fun n ↦ (A n)ᶜ) := by
  ext x
  simp only [mem_compl_iff, mem_intSet]
  rw [← Ultrafilter.compl_mem_iff_notMem]
  rfl

lemma intSet_inter (S : Finset (Fin m)) (A B : ∀ n, Set (Coord V S n)) :
    intSet V 𝒰 S A ∩ intSet V 𝒰 S B = intSet V 𝒰 S (fun n ↦ A n ∩ B n) := by
  ext x
  simp only [mem_inter_iff, mem_intSet]
  exact (Filter.inter_mem_iff (f := (𝒰 : Filter ℕ))).symm

lemma intSet_union (S : Finset (Fin m)) (A B : ∀ n, Set (Coord V S n)) :
    intSet V 𝒰 S A ∪ intSet V 𝒰 S B = intSet V 𝒰 S (fun n ↦ A n ∪ B n) := by
  ext x
  simp only [mem_union, mem_intSet]
  rw [← Ultrafilter.union_mem_iff]
  rfl

lemma intSet_sdiff (S : Finset (Fin m)) (A B : ∀ n, Set (Coord V S n)) :
    intSet V 𝒰 S A \ intSet V 𝒰 S B = intSet V 𝒰 S (fun n ↦ A n \ B n) := by
  rw [Set.sdiff_eq, intSet_compl, intSet_inter]
  rfl

lemma intSet_biInter {ι : Type*} (S : Finset (Fin m)) (I : Finset ι)
    (A : ι → ∀ n, Set (Coord V S n)) :
    (⋂ i ∈ I, intSet V 𝒰 S (A i)) = intSet V 𝒰 S (fun n ↦ ⋂ i ∈ I, A i n) := by
  classical
  induction I using Finset.induction_on with
  | empty => simp [intSet_univ]
  | insert a I ha ih =>
    simp only [Finset.mem_insert, Set.iInter_iInter_eq_or_left, ih, intSet_inter]

lemma intSet_biUnion {ι : Type*} (S : Finset (Fin m)) (I : Finset ι)
    (A : ι → ∀ n, Set (Coord V S n)) :
    (⋃ i ∈ I, intSet V 𝒰 S (A i)) = intSet V 𝒰 S (fun n ↦ ⋃ i ∈ I, A i n) := by
  classical
  induction I using Finset.induction_on with
  | empty => simp [intSet_empty]
  | insert a I ha ih =>
    simp only [Finset.mem_insert, Set.iUnion_iUnion_eq_or_left, ih, intSet_union]

lemma preimage_projSub_intSet {S R : Finset (Fin m)} (hSR : S ⊆ R)
    (A : ∀ n, Set (Coord V S n)) :
    projSub V 𝒰 hSR ⁻¹' intSet V 𝒰 S A =
      intSet V 𝒰 R (fun n ↦ projCoord V hSR n ⁻¹' A n) :=
  rfl

lemma preimage_projFull_intSet (S : Finset (Fin m)) (A : ∀ n, Set (Coord V S n)) :
    projFull V 𝒰 S ⁻¹' intSet V 𝒰 S A =
      intSet V 𝒰 Finset.univ (fun n ↦ projCoord V (Finset.subset_univ S) n ⁻¹' A n) :=
  rfl

lemma sliceSet_intSet {S R : Finset (Fin m)} (hSR : S ⊆ R)
    (A : ∀ n, Set (Coord V R n)) (y : Space V 𝒰 (R \ S)) :
    sliceSet V 𝒰 hSR (intSet V 𝒰 R A) y =
      intSet V 𝒰 S (fun n ↦ {u | (splitCoord V hSR n).symm (u, y.atStage n) ∈ A n}) :=
  rfl

lemma isInternal_intSet (S : Finset (Fin m)) (A : ∀ n, Set (Coord V S n)) :
    IsInternal V 𝒰 S (intSet V 𝒰 S A) :=
  ⟨A, rfl⟩

lemma isInternal_empty (S : Finset (Fin m)) : IsInternal V 𝒰 S ∅ :=
  ⟨fun _ ↦ ∅, (intSet_empty V 𝒰 S).symm⟩

lemma isInternal_univ (S : Finset (Fin m)) : IsInternal V 𝒰 S Set.univ :=
  ⟨fun _ ↦ Set.univ, (intSet_univ V 𝒰 S).symm⟩

lemma isSetRing_isInternal (S : Finset (Fin m)) :
    IsSetRing {E : Set (Space V 𝒰 S) | IsInternal V 𝒰 S E} where
  empty_mem := isInternal_empty V 𝒰 S
  union_mem := by
    rintro _ _ ⟨A, rfl⟩ ⟨B, rfl⟩
    exact ⟨fun n ↦ A n ∪ B n, intSet_union V 𝒰 S A B⟩
  sdiff_mem := by
    rintro _ _ ⟨A, rfl⟩ ⟨B, rfl⟩
    exact ⟨fun n ↦ A n \ B n, intSet_sdiff V 𝒰 S A B⟩

lemma isSetSemiring_isInternal (S : Finset (Fin m)) :
    IsSetSemiring {E : Set (Space V 𝒰 S) | IsInternal V 𝒰 S E} :=
  (isSetRing_isInternal V 𝒰 S).isSetSemiring

lemma isPiSystem_isInternal (S : Finset (Fin m)) :
    IsPiSystem {E : Set (Space V 𝒰 S) | IsInternal V 𝒰 S E} := by
  rintro _ ⟨A, rfl⟩ _ ⟨B, rfl⟩ _
  exact ⟨fun n ↦ A n ∩ B n, intSet_inter V 𝒰 S A B⟩

lemma intSet_eq_empty_iff [∀ n t, Nonempty (V n t)] (S : Finset (Fin m))
    (A : ∀ n, Set (Coord V S n)) :
    intSet V 𝒰 S A = ∅ ↔ {n | A n = ∅} ∈ 𝒰 := by
  classical
  constructor
  · intro hEmpty
    by_contra hNot
    have hNe : {n | (A n).Nonempty} ∈ 𝒰 := by
      have hc : ({n | A n = ∅}ᶜ : Set ℕ) ∈ 𝒰 := Ultrafilter.compl_mem_iff_notMem.mpr hNot
      convert hc using 1
      ext n
      simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, Set.ne_empty_iff_nonempty]
    let x : Space V 𝒰 S :=
      ⟨fun n ↦ if h : (A n).Nonempty then h.choose else Classical.arbitrary _⟩
    have hx : x ∈ intSet V 𝒰 S A := by
      rw [mem_intSet]
      refine 𝒰.sets_of_superset hNe ?_
      intro n hn
      change (if h : (A n).Nonempty then h.choose else Classical.arbitrary _) ∈ A n
      split_ifs with h
      · exact h.choose_spec
      · exact absurd hn h
    rw [hEmpty] at hx
    exact hx
  · intro hMem
    ext x
    simp only [mem_intSet, mem_empty_iff_false, iff_false]
    intro hx
    have hInter : ({n | x.atStage n ∈ A n} ∩ {n | A n = ∅}) ∈ 𝒰 :=
      Filter.inter_mem hx hMem
    have hEmptySet : ({n | x.atStage n ∈ A n} ∩ {n | A n = ∅}) = ∅ := by
      ext n
      simp only [mem_inter_iff, mem_ofPred_eq, mem_empty_iff_false, iff_false, not_and]
      intro hxn hAn
      rw [hAn] at hxn
      exact hxn
    rw [hEmptySet] at hInter
    exact Ultrafilter.empty_notMem hInter

lemma intSet_subset_iff [∀ n t, Nonempty (V n t)] (S : Finset (Fin m))
    (A B : ∀ n, Set (Coord V S n)) :
    intSet V 𝒰 S A ⊆ intSet V 𝒰 S B ↔ {n | A n ⊆ B n} ∈ 𝒰 := by
  rw [← Set.sdiff_eq_empty, intSet_sdiff, intSet_eq_empty_iff]
  simp_rw [Set.sdiff_eq_empty]

lemma intSet_eq_iff [∀ n t, Nonempty (V n t)] (S : Finset (Fin m))
    (A B : ∀ n, Set (Coord V S n)) :
    intSet V 𝒰 S A = intSet V 𝒰 S B ↔ {n | A n = B n} ∈ 𝒰 := by
  constructor
  · intro h
    have h1 := (intSet_subset_iff V 𝒰 S A B).mp h.subset
    have h2 := (intSet_subset_iff V 𝒰 S B A).mp h.symm.subset
    refine 𝒰.sets_of_superset (Filter.inter_mem h1 h2) ?_
    intro n ⟨hAB, hBA⟩
    exact Set.Subset.antisymm hAB hBA
  · intro h
    refine Set.Subset.antisymm ((intSet_subset_iff V 𝒰 S A B).mpr ?_)
      ((intSet_subset_iff V 𝒰 S B A).mpr ?_)
    · exact 𝒰.sets_of_superset h fun n hn ↦ hn.subset
    · exact 𝒰.sets_of_superset h fun n hn ↦ hn.symm.subset

lemma intSet_disjoint_iff [∀ n t, Nonempty (V n t)] (S : Finset (Fin m))
    (A B : ∀ n, Set (Coord V S n)) :
    Disjoint (intSet V 𝒰 S A) (intSet V 𝒰 S B) ↔ {n | Disjoint (A n) (B n)} ∈ 𝒰 := by
  rw [Set.disjoint_iff_inter_eq_empty, intSet_inter, intSet_eq_empty_iff]
  simp_rw [Set.disjoint_iff_inter_eq_empty]

/-- Countable (`ℵ₁`) saturation for internal sets along a nonprincipal ultrafilter `𝒰`. -/
theorem loeb_saturation [∀ n t, Nonempty (V n t)]
    (h𝒰 : (𝒰 : Filter ℕ) ≤ Filter.atTop)
    (S : Finset (Fin m)) (E : ℕ → Set (Space V 𝒰 S))
    (hInt : ∀ k, IsInternal V 𝒰 S (E k))
    (hFin : ∀ N : ℕ, (⋂ k ≤ N, E k).Nonempty) :
    (⋂ k, E k).Nonempty := by
  classical
  choose A hA using hInt
  have hBiInter : ∀ N : ℕ, (⋂ k ∈ Finset.range (N + 1), E k) =
      intSet V 𝒰 S (fun n ↦ ⋂ k ∈ Finset.range (N + 1), A k n) := by
    intro N
    have hEq : (⋂ k ∈ Finset.range (N + 1), E k) =
        (⋂ k ∈ Finset.range (N + 1), intSet V 𝒰 S (A k)) := by
      congr 1; ext k; rw [hA k]
    rw [hEq, intSet_biInter]
  have hU : ∀ N : ℕ,
      {n : ℕ | N ≤ n ∧ (⋂ k ∈ Finset.range (N + 1), A k n).Nonempty} ∈ 𝒰 := by
    intro N
    have hNe : (⋂ k ∈ Finset.range (N + 1), E k).Nonempty := by
      convert hFin N using 1
      ext x
      simp
    rw [hBiInter N] at hNe
    have hMem₁ : {n : ℕ | (⋂ k ∈ Finset.range (N + 1), A k n).Nonempty} ∈ 𝒰 := by
      have hNot : {n : ℕ | (⋂ k ∈ Finset.range (N + 1), A k n) = ∅} ∉ 𝒰 := by
        intro hEm
        rw [(intSet_eq_empty_iff V 𝒰 S _).mpr hEm] at hNe
        exact hNe.ne_empty rfl
      convert Ultrafilter.compl_mem_iff_notMem.mpr hNot using 1
      ext n
      simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, Set.ne_empty_iff_nonempty]
    have hMem₂ : Set.Ici N ∈ (𝒰 : Filter ℕ) := h𝒰 (Filter.mem_atTop N)
    exact Filter.inter_mem hMem₂ hMem₁
  let K : ℕ → Finset ℕ := fun n ↦
    (Finset.range (n + 1)).filter (fun k ↦ (⋂ j ∈ Finset.range (k + 1), A j n).Nonempty)
  let x : Space V 𝒰 S := ⟨fun n ↦
    if h : (K n).Nonempty then
      (Finset.mem_filter.mp ((K n).max'_mem h)).2.choose
    else
      Classical.arbitrary _⟩
  refine ⟨x, Set.mem_iInter.mpr fun N ↦ ?_⟩
  rw [hA N, mem_intSet]
  refine 𝒰.sets_of_superset (hU N) ?_
  intro n ⟨hNn, hNonempty⟩
  have hNK : N ∈ K n := Finset.mem_filter.mpr
    ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le hNn), hNonempty⟩
  have hKne : (K n).Nonempty := ⟨N, hNK⟩
  have hNle : N ≤ (K n).max' hKne := Finset.le_max' (K n) N hNK
  have hxSpec := (Finset.mem_filter.mp ((K n).max'_mem hKne)).2.choose_spec
  simp only [Set.mem_ofPred_eq, x, hKne, ↓reduceDIte]
  have hNmem : N ∈ Finset.range ((K n).max' hKne + 1) :=
    Finset.mem_range.mpr (Nat.lt_succ_of_le hNle)
  exact (Set.mem_iInter₂.mp hxSpec) N hNmem

end Internal

section LoebMeasure

variable {m : ℕ} (V : ℕ → Fin m → Type) [∀ n t, Fintype (V n t)]

/-- Normalized counting probability on the finite-stage coordinate space `Coord V S n`. -/
noncomputable def finProb (S : Finset (Fin m)) (n : ℕ) (B : Set (Coord V S n)) : ℝ :=
  (B.ncard : ℝ) / (Fintype.card (Coord V S n) : ℝ)

lemma card_coord_split {S R : Finset (Fin m)} (hSR : S ⊆ R) (n : ℕ) :
    Fintype.card (Coord V R n) =
      Fintype.card (Coord V S n) * Fintype.card (Coord V (R \ S) n) := by
  rw [Fintype.card_congr (splitCoord V hSR n), Fintype.card_prod]

lemma finProb_nonneg (S : Finset (Fin m)) (n : ℕ) (B : Set (Coord V S n)) :
    0 ≤ finProb V S n B := by
  unfold finProb
  positivity

lemma finProb_empty (S : Finset (Fin m)) (n : ℕ) :
    finProb V S n ∅ = 0 := by
  simp [finProb]

lemma finProb_union (S : Finset (Fin m)) (n : ℕ) {A B : Set (Coord V S n)}
    (hDisj : Disjoint A B) :
    finProb V S n (A ∪ B) = finProb V S n A + finProb V S n B := by
  unfold finProb
  rw [Set.ncard_union_eq hDisj (Set.toFinite A) (Set.toFinite B), Nat.cast_add, add_div]

lemma finProb_eq_div (S : Finset (Fin m)) (n : ℕ) (B : Set (Coord V S n)) :
    finProb V S n B = (B.ncard : ℝ) / (Fintype.card (Coord V S n) : ℝ) :=
  rfl

lemma finProb_fubini {S R : Finset (Fin m)} (hSR : S ⊆ R) (n : ℕ) (A : Set (Coord V R n)) :
    finProb V R n A =
      (∑ v : Coord V (R \ S) n,
        finProb V S n {u | (splitCoord V hSR n).symm (u, v) ∈ A}) /
        (Fintype.card (Coord V (R \ S) n) : ℝ) := by
  classical
  have hCard : A.ncard = ∑ v : Coord V (R \ S) n,
      ({u : Coord V S n | (splitCoord V hSR n).symm (u, v) ∈ A}).ncard := by
    have h1 : A.ncard = (Finset.univ.filter (fun z : Coord V R n ↦ z ∈ A)).card := by
      rw [Set.ncard_eq_toFinset_card A (Set.toFinite A)]
      congr 1; ext z; simp
    have h2 : (Finset.univ.filter (fun z : Coord V R n ↦ z ∈ A)).card =
        (Finset.univ.filter (fun p : Coord V S n × Coord V (R \ S) n ↦
          (splitCoord V hSR n).symm p ∈ A)).card := by
      refine Finset.card_bij (fun z _ ↦ splitCoord V hSR n z) ?_ ?_ ?_
      · intro z hz
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hz ⊢
        simpa using hz
      · intro z₁ _ z₂ _ h
        exact (splitCoord V hSR n).injective h
      · intro p hp
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
        exact ⟨(splitCoord V hSR n).symm p, by simp [hp], by simp⟩
    rw [h1, h2]
    calc (Finset.univ.filter (fun p : Coord V S n × Coord V (R \ S) n ↦
            (splitCoord V hSR n).symm p ∈ A)).card
        = ∑ p : Coord V S n × Coord V (R \ S) n,
            if (splitCoord V hSR n).symm p ∈ A then 1 else 0 := by
          rw [Finset.card_filter]
      _ = ∑ v : Coord V (R \ S) n, ∑ u : Coord V S n,
            if (splitCoord V hSR n).symm (u, v) ∈ A then 1 else 0 := by
          rw [Fintype.sum_prod_type_right]
      _ = ∑ v : Coord V (R \ S) n,
            ({u : Coord V S n | (splitCoord V hSR n).symm (u, v) ∈ A}).ncard := by
          refine Finset.sum_congr rfl fun v _ ↦ ?_
          rw [← Finset.card_filter, Set.ncard_eq_toFinset_card _ (Set.toFinite _)]
          congr 1; ext u; simp
  unfold finProb
  rw [hCard, card_coord_split V hSR n, Nat.cast_sum, Nat.cast_mul, ← Finset.sum_div, div_div]

variable [∀ n t, Nonempty (V n t)]

lemma card_coord_pos (S : Finset (Fin m)) (n : ℕ) :
    0 < Fintype.card (Coord V S n) :=
  Fintype.card_pos

lemma finProb_le_one (S : Finset (Fin m)) (n : ℕ) (B : Set (Coord V S n)) :
    finProb V S n B ≤ 1 := by
  unfold finProb
  have hPos : (0 : ℝ) < Fintype.card (Coord V S n) := Nat.cast_pos.mpr (card_coord_pos V S n)
  rw [div_le_one hPos]
  have hLe : B.ncard ≤ Fintype.card (Coord V S n) := by
    calc B.ncard ≤ (Set.univ : Set (Coord V S n)).ncard :=
          Set.ncard_le_ncard (Set.subset_univ B) Set.finite_univ
      _ = Fintype.card (Coord V S n) := by rw [Set.ncard_univ, Nat.card_eq_fintype_card]
  exact_mod_cast hLe

lemma finProb_mem_Icc (S : Finset (Fin m)) (n : ℕ) (B : Set (Coord V S n)) :
    finProb V S n B ∈ Set.Icc (0 : ℝ) 1 :=
  ⟨finProb_nonneg V S n B, finProb_le_one V S n B⟩

lemma finProb_univ (S : Finset (Fin m)) (n : ℕ) :
    finProb V S n Set.univ = 1 := by
  unfold finProb
  have hNe : (Fintype.card (Coord V S n) : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (card_coord_pos V S n).ne'
  rw [Set.ncard_univ, Nat.card_eq_fintype_card, div_self hNe]

lemma finProb_preimage_projCoord {S R : Finset (Fin m)} (hSR : S ⊆ R) (n : ℕ)
    (A : Set (Coord V S n)) :
    finProb V R n (projCoord V hSR n ⁻¹' A) = finProb V S n A := by
  rw [finProb_fubini V hSR n]
  have hSlice : ∀ v : Coord V (R \ S) n,
      {u : Coord V S n | (splitCoord V hSR n).symm (u, v) ∈ projCoord V hSR n ⁻¹' A} = A := by
    intro v
    ext u
    simp only [mem_ofPred_eq, mem_preimage]
    have hEq : projCoord V hSR n ((splitCoord V hSR n).symm (u, v)) = u :=
      congrArg Prod.fst ((splitCoord V hSR n).right_inv (u, v))
    rw [hEq]
  simp_rw [hSlice, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hNe : (Fintype.card (Coord V (R \ S) n) : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (card_coord_pos V (R \ S) n).ne'
  rw [mul_div_cancel_left₀ _ hNe]

/-- The ultralimit of a real sequence along `𝒰`. -/
noncomputable def ultralimIcc (𝒰 : Ultrafilter ℕ) (f : ℕ → ℝ) : ℝ :=
  Filter.limUnder (𝒰 : Filter ℕ) f

lemma tendsto_ultralimIcc (𝒰 : Ultrafilter ℕ) {f : ℕ → ℝ}
    (hf : ∀ n, f n ∈ Set.Icc (0 : ℝ) 1) :
    Tendsto f (𝒰 : Filter ℕ) (𝓝 (ultralimIcc 𝒰 f)) := by
  have hLe : (↑(𝒰.map f) : Filter ℝ) ≤ Filter.principal (Set.Icc (0 : ℝ) 1) := by
    rw [le_principal_iff]
    exact Filter.mem_map.mpr (Filter.Eventually.of_forall hf)
  obtain ⟨x, _, hx⟩ := isCompact_Icc.ultrafilter_le_nhds (𝒰.map f) hLe
  have hTend : Tendsto f (𝒰 : Filter ℕ) (𝓝 x) := hx
  rwa [ultralimIcc, hTend.limUnder_eq]

lemma ultralimIcc_mem_Icc (𝒰 : Ultrafilter ℕ) {f : ℕ → ℝ}
    (hf : ∀ n, f n ∈ Set.Icc (0 : ℝ) 1) :
    ultralimIcc 𝒰 f ∈ Set.Icc (0 : ℝ) 1 :=
  isClosed_Icc.mem_of_tendsto (tendsto_ultralimIcc 𝒰 hf) (Filter.Eventually.of_forall hf)

lemma ultralimIcc_congr (𝒰 : Ultrafilter ℕ) {f g : ℕ → ℝ}
    (hf : ∀ n, f n ∈ Set.Icc (0 : ℝ) 1) (hg : ∀ n, g n ∈ Set.Icc (0 : ℝ) 1)
    (hfg : {n | f n = g n} ∈ 𝒰) :
    ultralimIcc 𝒰 f = ultralimIcc 𝒰 g := by
  have h1 := tendsto_ultralimIcc 𝒰 hf
  have h2 := (tendsto_ultralimIcc 𝒰 hg).congr' (by filter_upwards [hfg] with n hn; exact hn.symm)
  exact tendsto_nhds_unique h1 h2

/-- Pre-measure on internal sets given by the `ℝ≥0∞`-valued ultralimit of counting densities. -/
noncomputable def loebPreVal (𝒰 : Ultrafilter ℕ) (S : Finset (Fin m))
    (E : Set (Space V 𝒰 S)) : ℝ≥0∞ :=
  @dite _ (IsInternal V 𝒰 S E) (Classical.propDecidable _)
    (fun h ↦ ENNReal.ofReal (ultralimIcc 𝒰 (fun n ↦ finProb V S n (h.choose n))))
    (fun _ ↦ 0)

lemma loebPreVal_intSet (𝒰 : Ultrafilter ℕ) (S : Finset (Fin m))
    (A : ∀ n, Set (Coord V S n)) :
    loebPreVal V 𝒰 S (intSet V 𝒰 S A) =
      ENNReal.ofReal (ultralimIcc 𝒰 (fun n ↦ finProb V S n (A n))) := by
  have hInt : IsInternal V 𝒰 S (intSet V 𝒰 S A) := ⟨A, rfl⟩
  rw [loebPreVal, dite_eq_left hInt]
  congr 1
  have hEq : {n | hInt.choose n = A n} ∈ 𝒰 :=
    (intSet_eq_iff V 𝒰 S hInt.choose A).mp hInt.choose_spec.symm
  refine ultralimIcc_congr 𝒰 (fun n ↦ finProb_mem_Icc V S n _)
    (fun n ↦ finProb_mem_Icc V S n _) ?_
  exact 𝒰.sets_of_superset hEq fun n (hn : hInt.choose n = A n) ↦ congrArg (finProb V S n) hn

lemma loebPreVal_empty (𝒰 : Ultrafilter ℕ) (S : Finset (Fin m)) :
    loebPreVal V 𝒰 S ∅ = 0 := by
  rw [← intSet_empty V 𝒰 S, loebPreVal_intSet]
  have h0 : ultralimIcc 𝒰 (fun n ↦ finProb V S n ∅) = 0 := by
    have hT : Tendsto (fun n ↦ finProb V S n ∅) (𝒰 : Filter ℕ) (𝓝 0) := by
      simp_rw [finProb_empty]
      exact tendsto_const_nhds
    exact tendsto_nhds_unique (tendsto_ultralimIcc 𝒰 fun n ↦ finProb_mem_Icc V S n _) hT
  simp [h0]

lemma loebPreVal_univ (𝒰 : Ultrafilter ℕ) (S : Finset (Fin m)) :
    loebPreVal V 𝒰 S Set.univ = 1 := by
  rw [← intSet_univ V 𝒰 S, loebPreVal_intSet]
  have h1 : ultralimIcc 𝒰 (fun n ↦ finProb V S n Set.univ) = 1 := by
    have hT : Tendsto (fun n ↦ finProb V S n Set.univ) (𝒰 : Filter ℕ) (𝓝 1) := by
      simp_rw [finProb_univ]
      exact tendsto_const_nhds
    exact tendsto_nhds_unique (tendsto_ultralimIcc 𝒰 fun n ↦ finProb_mem_Icc V S n _) hT
  simp [h1]

lemma loebPreVal_union (𝒰 : Ultrafilter ℕ) (S : Finset (Fin m))
    {E F : Set (Space V 𝒰 S)} (hE : IsInternal V 𝒰 S E) (hF : IsInternal V 𝒰 S F)
    (hDisj : Disjoint E F) :
    loebPreVal V 𝒰 S (E ∪ F) = loebPreVal V 𝒰 S E + loebPreVal V 𝒰 S F := by
  rcases hE with ⟨A, rfl⟩
  rcases hF with ⟨B, rfl⟩
  rw [intSet_union, loebPreVal_intSet, loebPreVal_intSet, loebPreVal_intSet]
  have hD : {n | Disjoint (A n) (B n)} ∈ 𝒰 := (intSet_disjoint_iff V 𝒰 S A B).mp hDisj
  have hTA := tendsto_ultralimIcc 𝒰 (fun n ↦ finProb_mem_Icc V S n (A n))
  have hTB := tendsto_ultralimIcc 𝒰 (fun n ↦ finProb_mem_Icc V S n (B n))
  have hTAB := tendsto_ultralimIcc 𝒰 (fun n ↦ finProb_mem_Icc V S n (A n ∪ B n))
  have hSum : Tendsto (fun n ↦ finProb V S n (A n ∪ B n)) (𝒰 : Filter ℕ)
      (𝓝 (ultralimIcc 𝒰 (fun n ↦ finProb V S n (A n)) +
        ultralimIcc 𝒰 (fun n ↦ finProb V S n (B n)))) := by
    refine (hTA.add hTB).congr' ?_
    filter_upwards [hD] with n hn
    exact (finProb_union V S n hn).symm
  have hEq : ultralimIcc 𝒰 (fun n ↦ finProb V S n (A n ∪ B n)) =
      ultralimIcc 𝒰 (fun n ↦ finProb V S n (A n)) +
      ultralimIcc 𝒰 (fun n ↦ finProb V S n (B n)) :=
    tendsto_nhds_unique hTAB hSum
  rw [hEq, ENNReal.ofReal_add
    (ultralimIcc_mem_Icc 𝒰 (fun n ↦ finProb_mem_Icc V S n (A n))).1
    (ultralimIcc_mem_Icc 𝒰 (fun n ↦ finProb_mem_Icc V S n (B n))).1]

/-- The finitely additive Loeb content on the ring of internal sets. -/
noncomputable def loebContent (𝒰 : Ultrafilter ℕ) (S : Finset (Fin m)) :
    AddContent ℝ≥0∞ {E : Set (Space V 𝒰 S) | IsInternal V 𝒰 S E} :=
  (isSetRing_isInternal V 𝒰 S).addContent_of_union (loebPreVal V 𝒰 S)
    (loebPreVal_empty V 𝒰 S) (fun hE hF hDisj ↦ loebPreVal_union V 𝒰 S hE hF hDisj)

lemma loebContent_apply (𝒰 : Ultrafilter ℕ) (S : Finset (Fin m)) (E : Set (Space V 𝒰 S)) :
    loebContent V 𝒰 S E = loebPreVal V 𝒰 S E :=
  rfl

lemma loebContent_isSigmaSubadditive (𝒰 : Ultrafilter ℕ) (h𝒰 : (𝒰 : Filter ℕ) ≤ Filter.atTop)
    (S : Finset (Fin m)) :
    (loebContent V 𝒰 S).IsSigmaSubadditive := by
  intro f hf hfUnion
  let R : ℕ → Set (Space V 𝒰 S) := fun k ↦ (⋃ i, f i) \ (⋃ i ∈ Finset.range k, f i)
  have hRInt : ∀ k, IsInternal V 𝒰 S (R k) := fun k ↦
    (isSetRing_isInternal V 𝒰 S).sdiff_mem hfUnion
      ((isSetRing_isInternal V 𝒰 S).biUnion_mem (Finset.range k) (fun i _ ↦ hf i))
  have hREmpty : (⋂ k, R k) = ∅ := by
    ext x
    simp only [Set.mem_iInter, Set.mem_empty_iff_false, iff_false]
    intro h
    obtain ⟨i, hi⟩ := Set.mem_iUnion.mp (h 0).1
    exact (h (i + 1)).2 (Set.mem_iUnion₂.mpr ⟨i, Finset.mem_range.mpr (Nat.lt_succ_self i), hi⟩)
  have hNotAll : ¬ ∀ N : ℕ, (⋂ k ≤ N, R k).Nonempty := fun hAll ↦ by
    have hNe := loeb_saturation V 𝒰 h𝒰 S R hRInt hAll
    rw [hREmpty] at hNe
    exact hNe.ne_empty rfl
  push Not at hNotAll
  obtain ⟨N, hNEmpty⟩ := hNotAll
  have hRAnti : Antitone R := by
    intro a b hab x hx
    refine ⟨hx.1, fun hxa ↦ hx.2 ?_⟩
    rcases Set.mem_iUnion₂.mp hxa with ⟨i, hi, hxi⟩
    exact Set.mem_iUnion₂.mpr ⟨i, Finset.mem_range.mpr ((Finset.mem_range.mp hi).trans_le hab), hxi⟩
  have hRN : R N = ∅ := by
    rw [← Set.subset_empty_iff, ← hNEmpty]
    exact Set.subset_iInter₂ fun k hk ↦ hRAnti hk
  have hEq : (⋃ i, f i) = ⋃ i ∈ Finset.range N, f i := by
    refine Set.Subset.antisymm (Set.sdiff_eq_empty.mp hRN) ?_
    exact Set.iUnion₂_subset fun i _ ↦ Set.subset_iUnion f i
  calc loebContent V 𝒰 S (⋃ i, f i)
      = loebContent V 𝒰 S (⋃ i ∈ Finset.range N, f i) := by rw [hEq]
    _ ≤ ∑ i ∈ Finset.range N, loebContent V 𝒰 S (f i) :=
        addContent_biUnion_le (isSetRing_isInternal V 𝒰 S) (fun i _ ↦ hf i)
    _ ≤ ∑' i, loebContent V 𝒰 S (f i) :=
        CompleteLattice.summable.sum_le_tsum (Finset.range N) (fun _ _ ↦ zero_le)

/-- The outer measure induced by the Loeb content on internal sets. -/
noncomputable def loebOuter (𝒰 : Ultrafilter ℕ) (S : Finset (Fin m)) :
    OuterMeasure (Space V 𝒰 S) :=
  inducedOuterMeasure (fun x _ ↦ loebContent V 𝒰 S x)
    (isSetSemiring_isInternal V 𝒰 S).empty_mem addContent_empty

/-- The Carathéodory σ-algebra of the Loeb outer measure. -/
@[instance_reducible]
noncomputable def loebMeasSpace (𝒰 : Ultrafilter ℕ) (S : Finset (Fin m)) :
    MeasurableSpace (Space V 𝒰 S) :=
  (loebOuter V 𝒰 S).caratheodory

noncomputable instance instMeasurableSpaceSpace (𝒰 : Ultrafilter ℕ) (S : Finset (Fin m)) :
    MeasurableSpace (Space V 𝒰 S) :=
  loebMeasSpace V 𝒰 S

/-- The complete Loeb probability measure on `Space V 𝒰 S`. -/
noncomputable def loebMeasure (𝒰 : Ultrafilter ℕ) (h𝒰 : (𝒰 : Filter ℕ) ≤ Filter.atTop)
    (S : Finset (Fin m)) : Measure (Space V 𝒰 S) :=
  (loebContent V 𝒰 S).measureCaratheodory (isSetSemiring_isInternal V 𝒰 S)
    (loebContent_isSigmaSubadditive V 𝒰 h𝒰 S)

/-- The Loeb probability measure on the full ultraproduct space `FullSpace V 𝒰`. -/
noncomputable abbrev loebFullMeasure (𝒰 : Ultrafilter ℕ) (h𝒰 : (𝒰 : Filter ℕ) ≤ Filter.atTop) :
    Measure (FullSpace V 𝒰) :=
  loebMeasure V 𝒰 h𝒰 Finset.univ

lemma loebMeasure_eq_loebOuter (𝒰 : Ultrafilter ℕ) (h𝒰 : (𝒰 : Filter ℕ) ≤ Filter.atTop)
    (S : Finset (Fin m)) (E : Set (Space V 𝒰 S)) :
    loebMeasure V 𝒰 h𝒰 S E = loebOuter V 𝒰 S E :=
  rfl

lemma measurableSet_of_isInternal (𝒰 : Ultrafilter ℕ) (S : Finset (Fin m))
    {E : Set (Space V 𝒰 S)} (hE : IsInternal V 𝒰 S E) :
    MeasurableSet E :=
  AddContent.isCaratheodory_inducedOuterMeasure_of_mem
    (isSetSemiring_isInternal V 𝒰 S) (loebContent V 𝒰 S) hE

lemma generateFrom_isInternal_le (𝒰 : Ultrafilter ℕ) (S : Finset (Fin m)) :
    MeasurableSpace.generateFrom {E : Set (Space V 𝒰 S) | IsInternal V 𝒰 S E} ≤
      instMeasurableSpaceSpace V 𝒰 S :=
  fun s hs ↦ AddContent.isCaratheodory_inducedOuterMeasure
    (isSetSemiring_isInternal V 𝒰 S) (loebContent V 𝒰 S) s hs

lemma loebMeasure_of_isInternal (𝒰 : Ultrafilter ℕ) (h𝒰 : (𝒰 : Filter ℕ) ≤ Filter.atTop)
    (S : Finset (Fin m)) {E : Set (Space V 𝒰 S)} (hE : IsInternal V 𝒰 S E) :
    loebMeasure V 𝒰 h𝒰 S E = loebContent V 𝒰 S E :=
  (loebContent V 𝒰 S).measureCaratheodory_eq
    (isSetSemiring_isInternal V 𝒰 S) (loebContent_isSigmaSubadditive V 𝒰 h𝒰 S) hE

lemma loebMeasure_intSet (𝒰 : Ultrafilter ℕ) (h𝒰 : (𝒰 : Filter ℕ) ≤ Filter.atTop)
    (S : Finset (Fin m)) (A : ∀ n, Set (Coord V S n)) :
    loebMeasure V 𝒰 h𝒰 S (intSet V 𝒰 S A) =
      ENNReal.ofReal (ultralimIcc 𝒰 (fun n ↦ finProb V S n (A n))) := by
  rw [loebMeasure_of_isInternal V 𝒰 h𝒰 S (isInternal_intSet V 𝒰 S A),
    loebContent_apply, loebPreVal_intSet]

instance instIsProbabilityMeasureLoeb (𝒰 : Ultrafilter ℕ) (h𝒰 : (𝒰 : Filter ℕ) ≤ Filter.atTop)
    (S : Finset (Fin m)) :
    IsProbabilityMeasure (loebMeasure V 𝒰 h𝒰 S) := by
  constructor
  rw [loebMeasure_of_isInternal V 𝒰 h𝒰 S (isInternal_univ V 𝒰 S),
    loebContent_apply, loebPreVal_univ]

lemma measurableSet_of_loebMeasure_eq_zero (𝒰 : Ultrafilter ℕ)
    (h𝒰 : (𝒰 : Filter ℕ) ≤ Filter.atTop) (S : Finset (Fin m))
    {E : Set (Space V 𝒰 S)} (hE : loebMeasure V 𝒰 h𝒰 S E = 0) :
    MeasurableSet E :=
  OuterMeasure.isCaratheodory_of_measure_eq_zero (loebOuter V 𝒰 S) hE

lemma measurable_of_ae_eq_loeb (𝒰 : Ultrafilter ℕ) (h𝒰 : (𝒰 : Filter ℕ) ≤ Filter.atTop)
    (S : Finset (Fin m)) {β : Type*} [MeasurableSpace β] {f g : Space V 𝒰 S → β}
    (hg : Measurable g) (hfg : f =ᵐ[loebMeasure V 𝒰 h𝒰 S] g) :
    Measurable f := by
  intro U hU
  let N : Set (Space V 𝒰 S) := {y | f y ≠ g y}
  have hN0 : loebMeasure V 𝒰 h𝒰 S N = 0 := ae_iff.mp hfg
  have hNm : MeasurableSet N := measurableSet_of_loebMeasure_eq_zero V 𝒰 h𝒰 S hN0
  have hSub0 : loebMeasure V 𝒰 h𝒰 S (f ⁻¹' U ∩ N) = 0 :=
    measure_mono_null Set.inter_subset_right hN0
  have hSubm : MeasurableSet (f ⁻¹' U ∩ N) :=
    measurableSet_of_loebMeasure_eq_zero V 𝒰 h𝒰 S hSub0
  have hEq : f ⁻¹' U = (g ⁻¹' U \ N) ∪ (f ⁻¹' U ∩ N) := by
    ext y
    by_cases hy : y ∈ N
    · simp [hy]
    · have hfy : f y = g y := by
        simp only [N, Set.mem_ofPred_eq, not_not] at hy
        exact hy
      simp [hy, hfy]
  rw [hEq]
  exact ((hg hU).diff hNm).union hSubm

lemma exists_internal_cover_lt (𝒰 : Ultrafilter ℕ) (h𝒰 : (𝒰 : Filter ℕ) ≤ Filter.atTop)
    (S : Finset (Fin m)) (E : Set (Space V 𝒰 S)) {ε : ℝ≥0∞} (hε : 0 < ε) :
    ∃ f : ℕ → Set (Space V 𝒰 S),
      (∀ i, IsInternal V 𝒰 S (f i)) ∧ E ⊆ ⋃ i, f i ∧
      ∑' i, loebMeasure V 𝒰 h𝒰 S (f i) < loebMeasure V 𝒰 h𝒰 S E + ε := by
  have hLt : loebMeasure V 𝒰 h𝒰 S E < loebMeasure V 𝒰 h𝒰 S E + ε :=
    ENNReal.lt_add_right (measure_ne_top _ E) hε.ne'
  have hInf : loebMeasure V 𝒰 h𝒰 S E =
      ⨅ (t : ℕ → Set (Space V 𝒰 S)) (_ : ∀ i, IsInternal V 𝒰 S (t i)) (_ : E ⊆ ⋃ i, t i),
        ∑' i, extend (fun x (_ : IsInternal V 𝒰 S x) ↦ loebContent V 𝒰 S x) (t i) := by
    rw [loebMeasure_eq_loebOuter, loebOuter, inducedOuterMeasure,
      OuterMeasure.ofFunction_eq_iInf_mem _ _ (fun _ h ↦ extend_eq_top _ h)]
    rfl
  rw [hInf] at hLt
  rcases iInf_lt_iff.mp hLt with ⟨f, hf⟩
  rcases iInf_lt_iff.mp hf with ⟨hfInt, hf⟩
  rcases iInf_lt_iff.mp hf with ⟨hCov, hSum⟩
  refine ⟨f, hfInt, hCov, ?_⟩
  rw [← hInf] at hSum
  refine lt_of_eq_of_lt ?_ hSum
  congr 1; ext i
  rw [loebMeasure_of_isInternal V 𝒰 h𝒰 S (hfInt i), extend_eq _ (hfInt i)]

lemma exists_internal_cover_of_null (𝒰 : Ultrafilter ℕ) (h𝒰 : (𝒰 : Filter ℕ) ≤ Filter.atTop)
    (S : Finset (Fin m)) {N : Set (Space V 𝒰 S)} (hN : loebMeasure V 𝒰 h𝒰 S N = 0)
    {ε : ℝ≥0∞} (hε : 0 < ε) :
    ∃ f : ℕ → Set (Space V 𝒰 S),
      (∀ i, IsInternal V 𝒰 S (f i)) ∧ N ⊆ ⋃ i, f i ∧
      ∑' i, loebMeasure V 𝒰 h𝒰 S (f i) < ε := by
  simpa [hN] using exists_internal_cover_lt V 𝒰 h𝒰 S N hε

lemma exists_generateFrom_superset (𝒰 : Ultrafilter ℕ) (h𝒰 : (𝒰 : Filter ℕ) ≤ Filter.atTop)
    (S : Finset (Fin m)) (E : Set (Space V 𝒰 S)) :
    ∃ B : Set (Space V 𝒰 S),
      MeasurableSet[MeasurableSpace.generateFrom {s | IsInternal V 𝒰 S s}] B ∧
      E ⊆ B ∧ loebMeasure V 𝒰 h𝒰 S B = loebMeasure V 𝒰 h𝒰 S E := by
  have hStep : ∀ k : ℕ, ∃ Bk : Set (Space V 𝒰 S),
      MeasurableSet[MeasurableSpace.generateFrom {s | IsInternal V 𝒰 S s}] Bk ∧
      E ⊆ Bk ∧
      loebMeasure V 𝒰 h𝒰 S Bk ≤
        loebMeasure V 𝒰 h𝒰 S E + ENNReal.ofReal (1 / ((k : ℝ) + 1)) := by
    intro k
    have hPos : (0 : ℝ≥0∞) < ENNReal.ofReal (1 / ((k : ℝ) + 1)) :=
      ENNReal.ofReal_pos.mpr (by positivity)
    obtain ⟨f, hfInt, hCov, hSum⟩ := exists_internal_cover_lt V 𝒰 h𝒰 S E hPos
    refine ⟨⋃ i, f i, ?_, hCov, (measure_iUnion_le f).trans hSum.le⟩
    exact MeasurableSet.iUnion fun i ↦ MeasurableSpace.measurableSet_generateFrom (hfInt i)
  choose B hBMeas hBCov hBLe using hStep
  refine ⟨⋂ k, B k, MeasurableSet.iInter hBMeas, Set.subset_iInter hBCov, ?_⟩
  refine le_antisymm ?_ (measure_mono (Set.subset_iInter hBCov))
  have hLeAll : ∀ k : ℕ,
      loebMeasure V 𝒰 h𝒰 S (⋂ j, B j) ≤
        loebMeasure V 𝒰 h𝒰 S E + ENNReal.ofReal (1 / ((k : ℝ) + 1)) := fun k ↦
    (measure_mono (Set.iInter_subset B k)).trans (hBLe k)
  have hLim : Tendsto (fun k : ℕ ↦ loebMeasure V 𝒰 h𝒰 S E +
      ENNReal.ofReal (1 / ((k : ℝ) + 1))) atTop (𝓝 (loebMeasure V 𝒰 h𝒰 S E + 0)) := by
    refine tendsto_const_nhds.add ?_
    rw [← ENNReal.ofReal_zero]
    exact (ENNReal.continuous_ofReal.tendsto 0).comp
      (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
  rw [add_zero] at hLim
  exact ge_of_tendsto hLim (Filter.Eventually.of_forall hLeAll)

lemma exists_generateFrom_sandwich (𝒰 : Ultrafilter ℕ) (h𝒰 : (𝒰 : Filter ℕ) ≤ Filter.atTop)
    (S : Finset (Fin m)) {E : Set (Space V 𝒰 S)} (hE : MeasurableSet E) :
    ∃ A B : Set (Space V 𝒰 S),
      MeasurableSet[MeasurableSpace.generateFrom {s | IsInternal V 𝒰 S s}] A ∧
      MeasurableSet[MeasurableSpace.generateFrom {s | IsInternal V 𝒰 S s}] B ∧
      A ⊆ E ∧ E ⊆ B ∧ loebMeasure V 𝒰 h𝒰 S (B \ A) = 0 := by
  obtain ⟨B, hBm, hEB, hBμ⟩ := exists_generateFrom_superset V 𝒰 h𝒰 S E
  obtain ⟨C, hCm, hEcC, hCμ⟩ := exists_generateFrom_superset V 𝒰 h𝒰 S Eᶜ
  refine ⟨Cᶜ, B, hCm.compl, hBm, Set.compl_subset_comm.mp hEcC, hEB, ?_⟩
  have hAm : MeasurableSet Cᶜ := generateFrom_isInternal_le V 𝒰 S _ hCm.compl
  have hAμ : loebMeasure V 𝒰 h𝒰 S Cᶜ = loebMeasure V 𝒰 h𝒰 S E := by
    rw [measure_compl (generateFrom_isInternal_le V 𝒰 S _ hCm) (measure_ne_top _ _),
      hCμ, measure_compl hE (measure_ne_top _ _),
      ENNReal.sub_sub_cancel (measure_ne_top _ _) (measure_mono (Set.subset_univ E))]
  have hAB : Cᶜ ⊆ B := (Set.compl_subset_comm.mp hEcC).trans hEB
  rw [measure_sdiff hAB hAm.nullMeasurableSet (measure_ne_top _ _), hBμ, hAμ, tsub_self]

end LoebMeasure

end LoebProduct
