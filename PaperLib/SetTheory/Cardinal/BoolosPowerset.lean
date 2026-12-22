/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.SetTheory.Ordinal.Family

/-!
# Boolos's Inductive and Transfinite Proofs of Cantor's Powerset Theorem

This module formalizes Boolos's maximal well-ordered subset proof and transfinite ordinal
sequence proof of Cantor's theorem (`¬ Function.Surjective F` for every `F : A → Set A`) over an
arbitrary type `A : Type u` under standard Lean axioms.

## Main definitions

* `Set.IsInitialSegSubset`: initial-segment extension `(B, r) ⊑ (B', r')` of ordered subsets of
  `A`.
* `Set.IsExactPredImage` and `Set.IsSubPredImage`: the exact predecessor-image condition
  `∀ b : B, F b.1 = {x : A | ∃ hx : x ∈ B, r ⟨x, hx⟩ b}` and its subset relaxation
  `∀ b : B, F b.1 ⊆ {x : A | ∃ hx : x ∈ B, r ⟨x, hx⟩ b}`.
* `Set.boolosOrdSeq`, `Set.boolosOrdSet`, `Set.boolosOrdIndex`, and `Set.boolosOrdRel`: the
  transfinite ordinal recursion `b_γ`, the resulting subset `B_ord(F) ⊆ A`, the stage index
  `idx`, and the induced well-order on `Set.boolosOrdSet F`.

## Main results

* `Set.isInitialSegSubset_iff_nonempty_initialSeg`: characterization of `Set.IsInitialSegSubset`
  via an `InitialSeg r r'` embedding extending the inclusion `B ⊆ B'`.
* `Set.notMem_range_of_maximal_isExactPredImage`,
  `Set.notMem_range_of_maximal_isSubPredImage`, `Set.exists_maximal_isExactPredImage`,
  `Set.exists_maximal_isSubPredImage`, and `Set.not_surjective_powerset_boolos`: Zorn's lemma
  guarantees maximal well-ordered subsets with these predecessor-image properties, yielding
  `¬ Function.Surjective F`.
* `Set.isWellOrder_boolosOrdRel`, `Set.isExactPredImage_boolosOrdSet`,
  `Set.maximal_isExactPredImage_boolosOrdSet`, and `Set.boolosOrdSet_notMem_range`: the
  transfinite ordinal recursion produces a canonical maximal well-ordered subset
  `Set.boolosOrdSet F ∉ Set.range F`.

## References

* George Boolos, *Constructing Cantorian counterexamples*, Journal of Philosophical Logic 26
  (1997), no. 3, 237–239, `doi:10.1023/a:1004209106100`.
* Thomas Jech, *Set Theory*, 3rd millennium ed., Springer-Verlag, Berlin, 2003,
  `doi:10.1007/3-540-44761-x`, ISBN `978-3-540-44085-7`.
* Kenneth Kunen, *Set Theory: An Introduction to Independence Proofs*, North-Holland, Amsterdam,
  1980, ISBN `978-0-444-85401-8`.
* Saeed Salehi, *Cantor's Non-Equinumerosity Theorems, Inductively*, arXiv:2510.15321 (2025)
  (source licensed under CC BY 4.0).
-/

public section

universe u

namespace Set

/-! ### Initial-Segment Inclusion and Predecessor-Image Conditions -/

section MaximalWellOrderedSubsets

variable {A : Type u}

/-- Initial-segment inclusion `(B, r) ⊑ (B', r')` of ordered subsets of `A`: `B ⊆ B'`, `r'`
restricts to `r` on `B`, and `B` is downward closed in `B'` with respect to `r'`. -/
@[expose] def IsInitialSegSubset (B : Set A) (r : B → B → Prop)
    (B' : Set A) (r' : B' → B' → Prop) : Prop :=
  ∃ hsub : B ⊆ B', (∀ x y : B, r x y ↔ r' ⟨x.val, hsub x.property⟩ ⟨y.val, hsub y.property⟩) ∧
    ∀ (x : B) (y : B'), r' y ⟨x.val, hsub x.property⟩ → y.val ∈ B

theorem isInitialSegSubset_def (B : Set A) (r : B → B → Prop)
    (B' : Set A) (r' : B' → B' → Prop) :
    IsInitialSegSubset B r B' r' =
      (∃ hsub : B ⊆ B', (∀ x y : B, r x y ↔ r' ⟨x.val, hsub x.property⟩ ⟨y.val, hsub y.property⟩) ∧
        ∀ (x : B) (y : B'), r' y ⟨x.val, hsub x.property⟩ → y.val ∈ B) :=
  rfl

@[simp, grind =]
theorem isInitialSegSubset_iff (B : Set A) (r : B → B → Prop)
    (B' : Set A) (r' : B' → B' → Prop) :
    IsInitialSegSubset B r B' r' ↔
      ∃ hsub : B ⊆ B', (∀ x y : B, r x y ↔ r' ⟨x.val, hsub x.property⟩ ⟨y.val, hsub y.property⟩) ∧
        ∀ (x : B) (y : B'), r' y ⟨x.val, hsub x.property⟩ → y.val ∈ B :=
  Iff.rfl

/-- `IsInitialSegSubset B r B' r'` holds if and only if there exists an `InitialSeg r r'`
embedding whose underlying map on `A` is the identity (`(f x).1 = x.1`). -/
theorem isInitialSegSubset_iff_nonempty_initialSeg (B : Set A) (r : B → B → Prop)
    (B' : Set A) (r' : B' → B' → Prop) :
    IsInitialSegSubset B r B' r' ↔
      Nonempty {f : InitialSeg r r' // ∀ x : B, (f x).val = x.val} := by
  constructor
  · rintro ⟨hsub, hiff, hdown⟩
    refine ⟨⟨⟨⟨fun x ↦ ⟨x.val, hsub x.property⟩, fun x y h ↦ Subtype.ext (Subtype.mk.inj h)⟩,
      fun {x y} ↦ (hiff x y).symm⟩, fun x y hy ↦ ⟨⟨y.val, hdown x y hy⟩, Subtype.ext rfl⟩⟩,
      fun _ ↦ rfl⟩
  · rintro ⟨⟨f, hf⟩⟩
    have hsub : B ⊆ B' := fun x hx ↦ by
      have hmem : (f ⟨x, hx⟩).val ∈ B' := (f ⟨x, hx⟩).property
      rwa [hf ⟨x, hx⟩] at hmem
    refine ⟨hsub, fun x y ↦ ?_, fun x y hy ↦ ?_⟩
    · have hfx : f x = ⟨x.val, hsub x.property⟩ := Subtype.ext (hf x)
      have hfy : f y = ⟨y.val, hsub y.property⟩ := Subtype.ext (hf y)
      rw [← hfx, ← hfy]
      exact f.map_rel_iff.symm
    · have hfx : f x = ⟨x.val, hsub x.property⟩ := Subtype.ext (hf x)
      rw [← hfx] at hy
      rcases f.mem_range_of_rel hy with ⟨z, rfl⟩
      rw [hf z]
      exact z.property

/-- Exact predecessor-image condition for `F : A → Set A` on `(B, r)`: for every `b : B`,
`F b.1` equals the set of `r`-predecessors of `b` in `B`. -/
@[expose] def IsExactPredImage (F : A → Set A) (B : Set A) (r : B → B → Prop) : Prop :=
  ∀ b : B, F b.val = {x : A | ∃ hx : x ∈ B, r ⟨x, hx⟩ b}

theorem isExactPredImage_def (F : A → Set A) (B : Set A) (r : B → B → Prop) :
    IsExactPredImage F B r = ∀ b : B, F b.val = {x : A | ∃ hx : x ∈ B, r ⟨x, hx⟩ b} :=
  rfl

@[simp, grind =]
theorem isExactPredImage_iff (F : A → Set A) (B : Set A) (r : B → B → Prop) :
    IsExactPredImage F B r ↔ ∀ b : B, F b.val = {x : A | ∃ hx : x ∈ B, r ⟨x, hx⟩ b} :=
  Iff.rfl

/-- Relaxed predecessor-image condition for `F : A → Set A` on `(B, r)`: for every `b : B`,
`F b.1` is contained in the set of `r`-predecessors of `b` in `B`. -/
@[expose] def IsSubPredImage (F : A → Set A) (B : Set A) (r : B → B → Prop) : Prop :=
  ∀ b : B, F b.val ⊆ {x : A | ∃ hx : x ∈ B, r ⟨x, hx⟩ b}

theorem isSubPredImage_def (F : A → Set A) (B : Set A) (r : B → B → Prop) :
    IsSubPredImage F B r = ∀ b : B, F b.val ⊆ {x : A | ∃ hx : x ∈ B, r ⟨x, hx⟩ b} :=
  rfl

@[simp, grind =]
theorem isSubPredImage_iff (F : A → Set A) (B : Set A) (r : B → B → Prop) :
    IsSubPredImage F B r ↔ ∀ b : B, F b.val ⊆ {x : A | ∃ hx : x ∈ B, r ⟨x, hx⟩ b} :=
  Iff.rfl

/-- `IsExactPredImage F B r` implies the relaxed condition `IsSubPredImage F B r`. -/
theorem IsExactPredImage.isSubPredImage {F : A → Set A} {B : Set A} {r : B → B → Prop}
    (h : IsExactPredImage F B r) : IsSubPredImage F B r :=
  fun b ↦ (h b).subset

private def appendTopRel (B : Set A) (r : B → B → Prop) (a : A) :
    ↑(B ∪ {a}) → ↑(B ∪ {a}) → Prop :=
  fun x y ↦ ∃ hx : x.val ∈ B, ∀ hy : y.val ∈ B, r ⟨x.val, hx⟩ ⟨y.val, hy⟩

private lemma isWellOrder_appendTopRel (B : Set A) (r : B → B → Prop) [IsWellOrder B r]
    {a : A} (haB : a ∉ B) :
    IsWellOrder (↑(B ∪ {a})) (appendTopRel B r a) where
  trichotomous x y hxy hyx := by
    rcases x.property with hx | hx <;> rcases y.property with hy | hy
    · have h₁ : ¬ r ⟨x.val, hx⟩ ⟨y.val, hy⟩ := fun h ↦ hxy ⟨hx, fun _ ↦ h⟩
      have h₂ : ¬ r ⟨y.val, hy⟩ ⟨x.val, hx⟩ := fun h ↦ hyx ⟨hy, fun _ ↦ h⟩
      exact Subtype.ext (Subtype.mk.inj (Std.Trichotomous.trichotomous _ _ h₁ h₂))
    · rw [mem_singleton_iff] at hy
      exact (hxy ⟨hx, fun hyB ↦ (haB (hy ▸ hyB)).elim⟩).elim
    · rw [mem_singleton_iff] at hx
      exact (hyx ⟨hy, fun hxB ↦ (haB (hx ▸ hxB)).elim⟩).elim
    · rw [mem_singleton_iff] at hx hy
      exact Subtype.ext (hx.trans hy.symm)
  wf := by
    have haccB : ∀ b : B, Acc (appendTopRel B r a) ⟨b.val, Or.inl b.property⟩ := by
      intro b
      refine (IsWellOrder.wf (r := r)).induction
        (C := fun d : B ↦ Acc (appendTopRel B r a) ⟨d.val, Or.inl d.property⟩) b fun c ih ↦ ?_
      refine Acc.intro _ fun y hy ↦ ?_
      rcases hy with ⟨hyB, hyc⟩
      exact ih ⟨y.val, hyB⟩ (hyc c.property)
    refine ⟨fun x ↦ ?_⟩
    rcases x.property with hx | hx
    · exact haccB ⟨x.val, hx⟩
    · refine Acc.intro x fun y hy ↦ ?_
      rcases hy with ⟨hyB, _⟩
      exact haccB ⟨y.val, hyB⟩

private lemma isInitialSegSubset_appendTopRel (B : Set A) (r : B → B → Prop) (a : A) :
    IsInitialSegSubset B r (B ∪ {a}) (appendTopRel B r a) :=
  ⟨subset_union_left, fun x y ↦ ⟨fun h ↦ ⟨x.property, fun _ ↦ h⟩, fun ⟨_, h⟩ ↦ h y.property⟩,
    fun _ _ hy ↦ hy.1⟩

private lemma predSet_appendTopRel_of_mem (B : Set A) (r : B → B → Prop) (a : A)
    {y : ↑(B ∪ {a})} (hy : y.val ∈ B) :
    {z : A | ∃ hz : z ∈ B ∪ {a}, appendTopRel B r a ⟨z, hz⟩ y} =
      {z : A | ∃ hz : z ∈ B, r ⟨z, hz⟩ ⟨y.val, hy⟩} := by
  ext z
  simp only [appendTopRel, mem_ofPred_eq]
  exact ⟨fun ⟨_, hzB, h⟩ ↦ ⟨hzB, h hy⟩, fun ⟨hzB, h⟩ ↦ ⟨Or.inl hzB, hzB, fun _ ↦ h⟩⟩

private lemma predSet_appendTopRel_top (B : Set A) (r : B → B → Prop)
    {a : A} (haB : a ∉ B) (y : ↑(B ∪ {a})) (hy : y.val = a) :
    {z : A | ∃ hz : z ∈ B ∪ {a}, appendTopRel B r a ⟨z, hz⟩ y} = B := by
  ext z
  simp only [appendTopRel, mem_ofPred_eq]
  exact ⟨fun ⟨_, hzB, _⟩ ↦ hzB, fun hzB ↦ ⟨Or.inl hzB, hzB, fun hyB ↦ (haB (hy ▸ hyB)).elim⟩⟩

private lemma notMem_range_of_maximal_predRel (F : A → Set A) (Q : A → Set A → Prop)
    (hQ_sub : ∀ x S, Q x S → F x ⊆ S) (hQ_self : ∀ x, Q x (F x))
    (B : Set A) (r : B → B → Prop) [IsWellOrder B r]
    (hB : ∀ b : B, Q b.val {x : A | ∃ hx : x ∈ B, r ⟨x, hx⟩ b})
    (hmax : ∀ (B' : Set A) (r' : B' → B' → Prop) [IsWellOrder B' r'],
      (∀ b : B', Q b.val {x : A | ∃ hx : x ∈ B', r' ⟨x, hx⟩ b}) →
      IsInitialSegSubset B r B' r' → B' = B) :
    B ∉ Set.range F := by
  rintro ⟨a, ha⟩
  have haB : a ∉ B := by
    intro ha_mem
    rcases hQ_sub a _ (hB ⟨a, ha_mem⟩) (ha.symm ▸ ha_mem) with ⟨_, hlt⟩
    exact irrefl_of r ⟨a, ha_mem⟩ hlt
  let r' := appendTopRel B r a
  have hwo' : IsWellOrder (↑(B ∪ {a})) r' := isWellOrder_appendTopRel B r haB
  have hB' : ∀ y : ↑(B ∪ {a}), Q y.val {z : A | ∃ hz : z ∈ B ∪ {a}, r' ⟨z, hz⟩ y} := by
    intro y
    rcases y.property with hy | hy
    · rw [predSet_appendTopRel_of_mem B r a hy]
      exact hB ⟨y.val, hy⟩
    · rw [mem_singleton_iff] at hy
      rw [predSet_appendTopRel_top B r haB y hy, hy]
      exact ha ▸ hQ_self a
  have heq : B ∪ {a} = B := @hmax (B ∪ {a}) r' hwo' hB' (isInitialSegSubset_appendTopRel B r a)
  exact haB (heq ▸ mem_union_right B (mem_singleton a))

/-- Any `⊑`-maximal well-ordered subset `(B, r)` of `A` satisfying `IsExactPredImage F B r`
does not belong to `Set.range F`. -/
theorem notMem_range_of_maximal_isExactPredImage (F : A → Set A)
    (B : Set A) (r : B → B → Prop) [IsWellOrder B r]
    (hB : IsExactPredImage F B r)
    (hmax : ∀ (B' : Set A) (r' : B' → B' → Prop) [IsWellOrder B' r'],
      IsExactPredImage F B' r' → IsInitialSegSubset B r B' r' → B' = B) :
    B ∉ Set.range F :=
  notMem_range_of_maximal_predRel F (fun x S ↦ F x = S)
    (fun _ _ h ↦ h.subset) (fun _ ↦ rfl) B r hB hmax

/-- Any `⊑`-maximal well-ordered subset `(B, r)` of `A` satisfying the relaxed condition
`IsSubPredImage F B r` does not belong to `Set.range F`. -/
theorem notMem_range_of_maximal_isSubPredImage (F : A → Set A)
    (B : Set A) (r : B → B → Prop) [IsWellOrder B r]
    (hB : IsSubPredImage F B r)
    (hmax : ∀ (B' : Set A) (r' : B' → B' → Prop) [IsWellOrder B' r'],
      IsSubPredImage F B' r' → IsInitialSegSubset B r B' r' → B' = B) :
    B ∉ Set.range F :=
  notMem_range_of_maximal_predRel F (fun x S ↦ F x ⊆ S)
    (fun _ _ h ↦ h) (fun _ ↦ Subset.rfl) B r hB hmax

private lemma isInitialSegSubset_refl (B : Set A) (r : B → B → Prop) :
    IsInitialSegSubset B r B r :=
  (isInitialSegSubset_iff_nonempty_initialSeg B r B r).mpr ⟨⟨InitialSeg.refl r, fun _ ↦ rfl⟩⟩

private lemma isInitialSegSubset_trans {B₁ : Set A} {r₁ : B₁ → B₁ → Prop}
    {B₂ : Set A} {r₂ : B₂ → B₂ → Prop} {B₃ : Set A} {r₃ : B₃ → B₃ → Prop}
    (h₁₂ : IsInitialSegSubset B₁ r₁ B₂ r₂) (h₂₃ : IsInitialSegSubset B₂ r₂ B₃ r₃) :
    IsInitialSegSubset B₁ r₁ B₃ r₃ := by
  rcases (isInitialSegSubset_iff_nonempty_initialSeg B₁ r₁ B₂ r₂).mp h₁₂ with ⟨⟨f₁₂, hf₁₂⟩⟩
  rcases (isInitialSegSubset_iff_nonempty_initialSeg B₂ r₂ B₃ r₃).mp h₂₃ with ⟨⟨f₂₃, hf₂₃⟩⟩
  exact (isInitialSegSubset_iff_nonempty_initialSeg B₁ r₁ B₃ r₃).mpr
    ⟨⟨f₁₂.trans f₂₃, fun x ↦ (hf₂₃ (f₁₂ x)).trans (hf₁₂ x)⟩⟩

private lemma exists_maximal_wellOrdered_of_predRel (Q : A → Set A → Prop) :
    ∃ (B : Set A) (r : B → B → Prop), IsWellOrder B r ∧
      (∀ b : B, Q b.val {x : A | ∃ hx : x ∈ B, r ⟨x, hx⟩ b}) ∧
      ∀ (B' : Set A) (r' : B' → B' → Prop) [IsWellOrder B' r'],
        (∀ b : B', Q b.val {x : A | ∃ hx : x ∈ B', r' ⟨x, hx⟩ b}) →
        IsInitialSegSubset B r B' r' → B' = B := by
  let Carrier :=
    {w : Σ B : Set A, {r : B → B → Prop // IsWellOrder B r} //
      ∀ b : w.1, Q b.val {x : A | ∃ hx : x ∈ w.1, w.2.val ⟨x, hx⟩ b}}
  let prec : Carrier → Carrier → Prop :=
    fun u v ↦ IsInitialSegSubset u.val.1 u.val.2.val v.val.1 v.val.2.val
  -- Step 1: Total order on chains and union carrier `(U, rU)`.
  have hex : ∃ m : Carrier, ∀ a : Carrier, prec m a → prec a m := by
    refine exists_maximal_of_chains_bounded (r := prec) (fun c hc ↦ ?_)
      (fun {_ _ _} h₁ h₂ ↦ isInitialSegSubset_trans h₁ h₂)
    have htot : ∀ {u v : Carrier}, u ∈ c → v ∈ c → prec u v ∨ prec v u := by
      intro u v hu hv
      by_cases huv : u = v
      · subst huv
        exact Or.inl (isInitialSegSubset_refl _ _)
      · exact hc hu hv huv
    let U : Set A := ⋃ u ∈ c, u.val.1
    let rU : U → U → Prop := fun x y ↦
      ∃ u ∈ c, ∃ (hx : x.val ∈ u.val.1) (hy : y.val ∈ u.val.1), u.val.2.val ⟨x.val, hx⟩ ⟨y.val, hy⟩
    -- Step 2: Equivalence of `rU` with chain-member orders and downward closure.
    have hrU_iff : ∀ {u : Carrier} (_ : u ∈ c) {x y : U} (hx : x.val ∈ u.val.1)
      (hy : y.val ∈ u.val.1),
        rU x y ↔ u.val.2.val ⟨x.val, hx⟩ ⟨y.val, hy⟩ := by
      intro u hu x y hx hy
      refine ⟨?_, fun h ↦ ⟨u, hu, hx, hy, h⟩⟩
      rintro ⟨v, hv, hxv, hyv, hrel⟩
      rcases htot hu hv with ⟨hsub, hiff, _⟩ | ⟨hsub, hiff, _⟩
      · exact (hiff ⟨x.val, hx⟩ ⟨y.val, hy⟩).mpr hrel
      · exact (hiff ⟨x.val, hxv⟩ ⟨y.val, hyv⟩).mp hrel
    have hdownU : ∀ {u : Carrier} (hu : u ∈ c) (x : u.val.1) (y : U),
        rU y ⟨x.val, mem_biUnion hu x.property⟩ → y.val ∈ u.val.1 := by
      intro u hu x y ⟨v, hv, hyv, hxv, hrel⟩
      rcases htot hu hv with ⟨hsub, _, hdown⟩ | ⟨hsub, _, _⟩
      · exact hdown x ⟨y.val, hyv⟩ hrel
      · exact hsub hyv
    -- Step 3: Verify `rU` is a well-order on `U` and preserves the predecessor condition `Q`.
    have hwoU : IsWellOrder U rU := by
      refine { trichotomous := ?_, wf := ?_ }
      · intro x y hxy hyx
        rcases mem_iUnion₂.mp x.property with ⟨u, hu, hxu⟩
        rcases mem_iUnion₂.mp y.property with ⟨v, hv, hyv⟩
        rcases htot hu hv with ⟨hsub, _, _⟩ | ⟨hsub, _, _⟩
        · have h₁ : ¬ v.val.2.val ⟨x.val, hsub hxu⟩ ⟨y.val, hyv⟩ :=
            mt (hrU_iff hv (hsub hxu) hyv).mpr hxy
          have h₂ : ¬ v.val.2.val ⟨y.val, hyv⟩ ⟨x.val, hsub hxu⟩ :=
            mt (hrU_iff hv hyv (hsub hxu)).mpr hyx
          exact Subtype.ext (Subtype.mk.inj
            (@Std.Trichotomous.trichotomous _ _ v.val.2.property.toTrichotomous _ _ h₁ h₂))
        · have h₁ : ¬ u.val.2.val ⟨x.val, hxu⟩ ⟨y.val, hsub hyv⟩ :=
            mt (hrU_iff hu hxu (hsub hyv)).mpr hxy
          have h₂ : ¬ u.val.2.val ⟨y.val, hsub hyv⟩ ⟨x.val, hxu⟩ :=
            mt (hrU_iff hu (hsub hyv) hxu).mpr hyx
          exact Subtype.ext (Subtype.mk.inj
            (@Std.Trichotomous.trichotomous _ _ u.val.2.property.toTrichotomous _ _ h₁ h₂))
      · refine ⟨fun x ↦ ?_⟩
        rcases mem_iUnion₂.mp x.property with ⟨u, hu, hxu⟩
        have hacc_u : ∀ b : u.val.1, Acc rU ⟨b.val, mem_biUnion hu b.property⟩ := by
          intro b
          refine u.val.2.property.wf.induction
            (C := fun d : u.val.1 ↦ Acc rU ⟨d.val, mem_biUnion hu d.property⟩) b fun c ih ↦ ?_
          refine Acc.intro _ fun y hy ↦ ?_
          have hyu : y.val ∈ u.val.1 := hdownU hu c y hy
          exact ih ⟨y.val, hyu⟩
            ((hrU_iff hu (x := y) (y := ⟨c.val, mem_biUnion hu c.property⟩) hyu c.property).mp hy)
        exact hacc_u ⟨x.val, hxu⟩
    have hQU : ∀ b : U, Q b.val {x : A | ∃ hx : x ∈ U, rU ⟨x, hx⟩ b} := by
      intro b
      rcases mem_iUnion₂.mp b.property with ⟨u, hu, hbu⟩
      have hpred : {x : A | ∃ hx : x ∈ U, rU ⟨x, hx⟩ b} =
          {x : A | ∃ hx : x ∈ u.val.1, u.val.2.val ⟨x, hx⟩ ⟨b.val, hbu⟩} := by
        ext x
        simp only [mem_ofPred_eq]
        refine ⟨fun ⟨hxU, hrel⟩ ↦ ?_, fun ⟨hxu, hrel⟩ ↦ ?_⟩
        · have hxu : x ∈ u.val.1 := hdownU hu ⟨b.val, hbu⟩ ⟨x, hxU⟩ hrel
          exact ⟨hxu, (hrU_iff hu (x := ⟨x, hxU⟩) (y := b) hxu hbu).mp hrel⟩
        · exact ⟨mem_biUnion hu hxu,
            (hrU_iff hu (x := ⟨x, mem_biUnion hu hxu⟩) (y := b) hxu hbu).mpr hrel⟩
      rw [hpred]
      exact u.property ⟨b.val, hbu⟩
    refine ⟨⟨⟨U, ⟨rU, hwoU⟩⟩, hQU⟩, fun u hu ↦ ?_⟩
    refine ⟨fun x hx ↦ mem_biUnion hu hx, fun x y ↦ ?_, fun x y hy ↦ hdownU hu x y hy⟩
    exact (hrU_iff hu (x := ⟨x.val, mem_biUnion hu x.property⟩) (y :=
      ⟨y.val, mem_biUnion hu y.property⟩)
      x.property y.property).symm
  -- Step 4: Extract the Zorn-maximal element `m` and deduce `B' = B`.
  rcases hex with ⟨m, hm⟩
  refine ⟨m.val.1, m.val.2.val, m.val.2.property, m.property, ?_⟩
  intro B' r' hwo' hQ' hinit
  have hrev : prec ⟨⟨B', ⟨r', hwo'⟩⟩, hQ'⟩ m := hm ⟨⟨B', ⟨r', hwo'⟩⟩, hQ'⟩ hinit
  exact Subset.antisymm hrev.1 hinit.1

/-- For every function `F : A → Set A`, there exists a `⊑`-maximal well-ordered subset `(B, r)` of
`A` satisfying `IsExactPredImage F B r`. -/
theorem exists_maximal_isExactPredImage (F : A → Set A) :
    ∃ (B : Set A) (r : B → B → Prop), IsWellOrder B r ∧ IsExactPredImage F B r ∧
      ∀ (B' : Set A) (r' : B' → B' → Prop) [IsWellOrder B' r'],
        IsExactPredImage F B' r' → IsInitialSegSubset B r B' r' → B' = B :=
  exists_maximal_wellOrdered_of_predRel (fun x S ↦ F x = S)

/-- For every function `F : A → Set A`, there exists a `⊑`-maximal well-ordered subset `(B, r)` of
`A` satisfying the relaxed condition `IsSubPredImage F B r`. -/
theorem exists_maximal_isSubPredImage (F : A → Set A) :
    ∃ (B : Set A) (r : B → B → Prop), IsWellOrder B r ∧ IsSubPredImage F B r ∧
      ∀ (B' : Set A) (r' : B' → B' → Prop) [IsWellOrder B' r'],
        IsSubPredImage F B' r' → IsInitialSegSubset B r B' r' → B' = B :=
  exists_maximal_wellOrdered_of_predRel (fun x S ↦ F x ⊆ S)

/-- Cantor's powerset theorem via maximal well-ordered subsets: no function `F : A → Set A` is
surjective. -/
theorem not_surjective_powerset_boolos (F : A → Set A) : ¬ Function.Surjective F := by
  rcases exists_maximal_isExactPredImage F with ⟨B, r, hwo, hB, hmax⟩
  intro hsurj
  obtain ⟨a, ha⟩ := hsurj B
  exact @notMem_range_of_maximal_isExactPredImage A F B r hwo hB hmax ⟨a, ha⟩

end MaximalWellOrderedSubsets

/-! ### Transfinite Ordinal Sequence Construction -/

section BoolosOrdinalSequence

variable {A : Type u}

/-- Transfinite sequence `b_γ : Option A` indexed by `γ : Ordinal.{u}` for `F : A → Set A`: if
`b_α` is defined (`some _`) for every `α < γ` and there exists `a : A` with
`F a = {b_α | α < γ}`, chooses such an `a`; otherwise returns `none`. -/
@[expose] noncomputable def boolosOrdSeq (F : A → Set A) : Ordinal.{u} → Option A := by
  classical
  exact WellFoundedLT.fix fun γ rec ↦
    if h : (∀ α (hα : α < γ), (rec α hα).isSome) ∧
        ∃ a : A, F a = {x : A | ∃ (α : Ordinal.{u}) (hα : α < γ), rec α hα = some x} then
      some h.2.choose
    else
      none

/-- Recursive unfolding equation for `boolosOrdSeq F γ`. -/
theorem boolosOrdSeq_apply (F : A → Set A) (γ : Ordinal.{u}) :
    boolosOrdSeq F γ = by
      classical
      exact if h : (∀ α < γ, (boolosOrdSeq F α).isSome) ∧
          ∃ a : A, F a = {x : A | ∃ α < γ, boolosOrdSeq F α = some x} then
        some h.2.choose
      else
        none := by
  classical
  let step : Set A → Option A := fun S ↦
    if h : (∀ α < γ, (boolosOrdSeq F α).isSome) ∧ ∃ a : A, F a = S then
      some h.2.choose
    else
      none
  have hfix : boolosOrdSeq F γ =
      step {x : A | ∃ (α : Ordinal.{u}) (_ : α < γ), boolosOrdSeq F α = some x} :=
    WellFoundedLT.fix_eq _ γ
  have hset : {x : A | ∃ (α : Ordinal.{u}) (_ : α < γ), boolosOrdSeq F α = some x} =
      {x : A | ∃ α < γ, boolosOrdSeq F α = some x} := by
    ext x
    simp only [mem_ofPred_eq, exists_prop]
  rw [hfix, hset]

/-- The subset `B = {b_γ}_{γ ∈ Ord} ⊆ A` of all elements selected at defined stages of
`boolosOrdSeq F`. -/
@[expose] def boolosOrdSet (F : A → Set A) : Set A :=
  {x : A | ∃ γ : Ordinal.{u}, boolosOrdSeq F γ = some x}

theorem boolosOrdSet_def (F : A → Set A) :
    boolosOrdSet F = {x : A | ∃ γ : Ordinal.{u}, boolosOrdSeq F γ = some x} :=
  rfl

@[simp, grind =]
theorem mem_boolosOrdSet_iff (F : A → Set A) (x : A) :
    x ∈ boolosOrdSet F ↔ ∃ γ : Ordinal.{u}, boolosOrdSeq F γ = some x :=
  Iff.rfl

private lemma apply_eq_of_boolosOrdSeq_eq_some {F : A → Set A} {γ : Ordinal.{u}} {a : A}
    (hγ : boolosOrdSeq F γ = some a) :
    (∀ α < γ, (boolosOrdSeq F α).isSome) ∧
      F a = {x : A | ∃ α < γ, boolosOrdSeq F α = some x} := by
  rw [boolosOrdSeq_apply] at hγ
  split_ifs at hγ with h
  exact ⟨h.1, Option.some.inj hγ ▸ h.2.choose_spec⟩

private lemma boolosOrdSeq_eq_none_of_le {F : A → Set A} {α γ : Ordinal.{u}}
    (hα : boolosOrdSeq F α = none) (hle : α ≤ γ) :
    boolosOrdSeq F γ = none := by
  rcases eq_or_lt_of_le hle with rfl | hlt
  · exact hα
  · rw [boolosOrdSeq_apply]
    split_ifs with h
    · have his : (boolosOrdSeq F α).isSome := h.1 α hlt
      rw [hα] at his
      exact absurd his Bool.false_ne_true
    · rfl

private lemma notMem_apply_of_boolosOrdSeq_eq_some {F : A → Set A} {γ : Ordinal.{u}} {a : A}
    (hγ : boolosOrdSeq F γ = some a) :
    a ∉ F a := by
  induction γ using WellFoundedLT.induction generalizing a with
  | ind γ ih =>
    have hspec := (apply_eq_of_boolosOrdSeq_eq_some hγ).2
    intro ha
    rcases (hspec ▸ ha : a ∈ {x : A | ∃ α < γ, boolosOrdSeq F α = some x}) with ⟨α, hα, hαa⟩
    exact ih α hα hαa ha

/-- Different ordinal stages of `boolosOrdSeq F` never produce the same element `some a`. -/
theorem boolosOrdSeq_some_injective {F : A → Set A} {α β : Ordinal.{u}} {a : A}
    (hα : boolosOrdSeq F α = some a) (hβ : boolosOrdSeq F β = some a) :
    α = β := by
  rcases lt_trichotomy α β with hlt | rfl | hgt
  · have ha_in : a ∈ F a := by
      rw [(apply_eq_of_boolosOrdSeq_eq_some hβ).2]
      exact ⟨α, hlt, hα⟩
    exact (notMem_apply_of_boolosOrdSeq_eq_some hα ha_in).elim
  · rfl
  · have ha_in : a ∈ F a := by
      rw [(apply_eq_of_boolosOrdSeq_eq_some hα).2]
      exact ⟨β, hgt, hβ⟩
    exact (notMem_apply_of_boolosOrdSeq_eq_some hβ ha_in).elim

/-- The transfinite sequence `boolosOrdSeq F` must eventually become `none` at some ordinal in
`Ordinal.{u}`. -/
theorem exists_boolosOrdSeq_eq_none (F : A → Set A) :
    ∃ γ : Ordinal.{u}, boolosOrdSeq F γ = none := by
  by_contra hnone
  push Not at hnone
  have his : ∀ γ : Ordinal.{u}, (boolosOrdSeq F γ).isSome :=
    fun γ ↦ Option.ne_none_iff_isSome.mp (hnone γ)
  let g : Ordinal.{u} → A := fun γ ↦ (boolosOrdSeq F γ).get (his γ)
  refine not_injective_of_ordinal g fun α β hαβ ↦ ?_
  have hβ' : boolosOrdSeq F β = some (g α) := by
    have h0 : boolosOrdSeq F β = some (g β) := (Option.some_get (his β)).symm
    rwa [← hαβ] at h0
  exact boolosOrdSeq_some_injective (Option.some_get (his α)).symm hβ'

/-- The unique ordinal stage `γ : Ordinal.{u}` at which `b ∈ boolosOrdSet F` appears in
`boolosOrdSeq F`. -/
@[expose] noncomputable def boolosOrdIndex (F : A → Set A) (b : boolosOrdSet F) : Ordinal.{u} :=
  b.property.choose

theorem boolosOrdIndex_def (F : A → Set A) (b : boolosOrdSet F) :
    boolosOrdIndex F b = b.property.choose :=
  rfl

@[simp, grind =]
theorem boolosOrdSeq_boolosOrdIndex (F : A → Set A) (b : boolosOrdSet F) :
    boolosOrdSeq F (boolosOrdIndex F b) = some b.val :=
  b.property.choose_spec

theorem boolosOrdIndex_eq_iff (F : A → Set A) (b : boolosOrdSet F) (γ : Ordinal.{u}) :
    boolosOrdIndex F b = γ ↔ boolosOrdSeq F γ = some b.val :=
  ⟨fun h ↦ h ▸ boolosOrdSeq_boolosOrdIndex F b,
    fun h ↦ boolosOrdSeq_some_injective (boolosOrdSeq_boolosOrdIndex F b) h⟩

/-- The canonical well-order on `boolosOrdSet F` induced by comparing ordinal stages
`boolosOrdIndex F`. -/
@[expose] def boolosOrdRel (F : A → Set A) (b₁ b₂ : boolosOrdSet F) : Prop :=
  boolosOrdIndex F b₁ < boolosOrdIndex F b₂

theorem boolosOrdRel_def (F : A → Set A) (b₁ b₂ : boolosOrdSet F) :
    boolosOrdRel F b₁ b₂ = (boolosOrdIndex F b₁ < boolosOrdIndex F b₂) :=
  rfl

@[simp, grind =]
theorem boolosOrdRel_iff (F : A → Set A) (b₁ b₂ : boolosOrdSet F) :
    boolosOrdRel F b₁ b₂ ↔ boolosOrdIndex F b₁ < boolosOrdIndex F b₂ :=
  Iff.rfl

/-- `boolosOrdRel F` is a well-ordering on `boolosOrdSet F`. -/
theorem isWellOrder_boolosOrdRel (F : A → Set A) :
    IsWellOrder (boolosOrdSet F) (boolosOrdRel F) where
  trichotomous b₁ b₂ h₁₂ h₂₁ := by
    have hidx : boolosOrdIndex F b₁ = boolosOrdIndex F b₂ :=
      le_antisymm (not_lt.mp h₂₁) (not_lt.mp h₁₂)
    have hsome : some b₁.val = some b₂.val := by
      rw [← boolosOrdSeq_boolosOrdIndex F b₁, hidx, boolosOrdSeq_boolosOrdIndex F b₂]
    exact Subtype.ext (Option.some.inj hsome)
  wf := InvImage.wf (boolosOrdIndex F) wellFounded_lt

/-- Scoped well-order instance for `boolosOrdRel F` on `boolosOrdSet F`. -/
scoped instance instIsWellOrderBoolosOrdRel (F : A → Set A) :
    IsWellOrder (boolosOrdSet F) (boolosOrdRel F) :=
  isWellOrder_boolosOrdRel F

/-- The canonically well-ordered subset `(boolosOrdSet F, boolosOrdRel F)` satisfies the exact
predecessor-image condition `IsExactPredImage F`. -/
theorem isExactPredImage_boolosOrdSet (F : A → Set A) :
    IsExactPredImage F (boolosOrdSet F) (boolosOrdRel F) := by
  intro b
  rw [(apply_eq_of_boolosOrdSeq_eq_some (boolosOrdSeq_boolosOrdIndex F b)).2]
  ext x
  simp only [mem_ofPred_eq, boolosOrdRel_iff]
  refine ⟨fun ⟨α, hα, hseq⟩ ↦ ?_, fun ⟨hx, hlt⟩ ↦ ?_⟩
  · have hx : x ∈ boolosOrdSet F := ⟨α, hseq⟩
    exact ⟨hx, ((boolosOrdIndex_eq_iff F ⟨x, hx⟩ α).mpr hseq).symm ▸ hα⟩
  · exact ⟨boolosOrdIndex F ⟨x, hx⟩, hlt, boolosOrdSeq_boolosOrdIndex F ⟨x, hx⟩⟩

private lemma not_exists_apply_eq_boolosOrdSet (F : A → Set A) :
    ¬ ∃ a : A, F a = boolosOrdSet F := by
  let S : Set Ordinal.{u} := {γ : Ordinal.{u} | boolosOrdSeq F γ = none}
  have hSne : S.Nonempty := exists_boolosOrdSeq_eq_none F
  let γ₀ : Ordinal.{u} := sInf S
  have hγ₀_none : boolosOrdSeq F γ₀ = none := csInf_mem hSne
  have hall_some : ∀ α < γ₀, (boolosOrdSeq F α).isSome := fun α hα ↦
    Option.ne_none_iff_isSome.mp (notMem_of_lt_csInf hα (OrderBot.bddBelow S))
  have hcut_eq : {x : A | ∃ α < γ₀, boolosOrdSeq F α = some x} = boolosOrdSet F := by
    ext x
    simp only [mem_ofPred_eq, mem_boolosOrdSet_iff]
    refine ⟨fun ⟨α, _, hα⟩ ↦ ⟨α, hα⟩, fun ⟨α, hα⟩ ↦ ⟨α, ?_, hα⟩⟩
    by_contra hge
    have hnone : boolosOrdSeq F α = none := boolosOrdSeq_eq_none_of_le hγ₀_none (not_lt.mp hge)
    rw [hnone] at hα
    cases hα
  intro hex
  rw [boolosOrdSeq_apply] at hγ₀_none
  split_ifs at hγ₀_none with h
  exact h ⟨hall_some, hcut_eq.symm ▸ hex⟩

/-- `(boolosOrdSet F, boolosOrdRel F)` is `⊑`-maximal among all well-ordered subsets `(B', r')` of
`A` satisfying `IsExactPredImage F B' r'`. -/
theorem maximal_isExactPredImage_boolosOrdSet (F : A → Set A)
    (B' : Set A) (r' : B' → B' → Prop) [IsWellOrder B' r']
    (hB' : IsExactPredImage F B' r')
    (hinit : IsInitialSegSubset (boolosOrdSet F) (boolosOrdRel F) B' r') :
    B' = boolosOrdSet F := by
  rcases hinit with ⟨hsub, _, hdown⟩
  refine Subset.antisymm ?_ hsub
  by_contra hnotSub
  have hRem : {y : B' | y.val ∉ boolosOrdSet F}.Nonempty := by
    by_contra hemp
    exact hnotSub fun z hzB' ↦ Classical.byContradiction fun hzNot ↦ hemp ⟨⟨z, hzB'⟩, hzNot⟩
  let m : B' := (IsWellOrder.wf (r := r')).min {y : B' | y.val ∉ boolosOrdSet F} hRem
  have hm_notMem : m.val ∉ boolosOrdSet F :=
    (IsWellOrder.wf (r := r')).min_mem {y : B' | y.val ∉ boolosOrdSet F} hRem
  have hpred_eq : {z : A | ∃ hz : z ∈ B', r' ⟨z, hz⟩ m} = boolosOrdSet F := by
    ext z
    simp only [mem_ofPred_eq]
    constructor
    · rintro ⟨hzB', hzm⟩
      by_contra hzNot
      exact (IsWellOrder.wf (r := r')).not_lt_min {y : B' | y.val ∉ boolosOrdSet F}
        (x := ⟨z, hzB'⟩) hzNot hzm
    · intro hzMem
      refine ⟨hsub hzMem, ?_⟩
      have hnot_mr : ¬ r' m ⟨z, hsub hzMem⟩ := fun hmz ↦ hm_notMem (hdown ⟨z, hzMem⟩ m hmz)
      have hne : (⟨z, hsub hzMem⟩ : B') ≠ m := fun heq ↦
        hm_notMem ((congrArg Subtype.val heq) ▸ hzMem)
      by_contra hnot_rm
      exact hne (Std.Trichotomous.trichotomous _ _ hnot_rm hnot_mr)
  exact not_exists_apply_eq_boolosOrdSet F ⟨m.val, (hB' m).trans hpred_eq⟩

/-- The ordinal-indexed subset `boolosOrdSet F` does not belong to `Set.range F`. -/
theorem boolosOrdSet_notMem_range (F : A → Set A) :
    boolosOrdSet F ∉ Set.range F :=
  notMem_range_of_maximal_isExactPredImage F (boolosOrdSet F) (boolosOrdRel F)
    (isExactPredImage_boolosOrdSet F) (maximal_isExactPredImage_boolosOrdSet F)

end BoolosOrdinalSequence

/-! ### Non-Vacuity and Concrete Witnesses on `ℕ` -/

section NatWitness

/-- On `ℕ` with `F n = {k : ℕ | k < n}`, the finite stages of `boolosOrdSeq F` recover `n`. -/
theorem boolosOrdSeq_nat_lt (n : ℕ) :
    boolosOrdSeq (fun m : ℕ ↦ {k : ℕ | k < m}) (n : Ordinal.{0}) = some n := by
  let F : ℕ → Set ℕ := fun m ↦ {k : ℕ | k < m}
  change boolosOrdSeq F (n : Ordinal.{0}) = some n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    have hpred : {x : ℕ | ∃ α < (n : Ordinal.{0}), boolosOrdSeq F α = some x} = F n := by
      ext x
      simp only [mem_ofPred_eq, F]
      constructor
      · rintro ⟨α, hα, hseq⟩
        obtain ⟨m, rfl⟩ := Ordinal.lt_omega0.mp (hα.trans (Ordinal.natCast_lt_omega0 n))
        have hmn : m < n := Nat.cast_lt.mp hα
        rw [ih m hmn] at hseq
        exact Option.some.inj hseq ▸ hmn
      · intro hxn
        exact ⟨(x : Ordinal.{0}), Nat.cast_lt.mpr hxn, ih x hxn⟩
    have hall : ∀ α < (n : Ordinal.{0}), (boolosOrdSeq F α).isSome := by
      intro α hα
      obtain ⟨m, rfl⟩ := Ordinal.lt_omega0.mp (hα.trans (Ordinal.natCast_lt_omega0 n))
      rw [ih m (Nat.cast_lt.mp hα)]
      rfl
    rw [boolosOrdSeq_apply]
    split_ifs with h
    · have ha_spec : F h.2.choose = F n := hpred ▸ h.2.choose_spec
      have ha_eq : h.2.choose = n := by
        rcases lt_trichotomy h.2.choose n with hlt | heq | hgt
        · have : h.2.choose ∈ F n := hlt
          rw [← ha_spec] at this
          simp only [F, mem_ofPred_eq] at this
          exact (lt_irrefl _ this).elim
        · exact heq
        · have : n ∈ F h.2.choose := hgt
          rw [ha_spec] at this
          simp only [F, mem_ofPred_eq] at this
          exact (lt_irrefl _ this).elim
      exact congrArg some ha_eq
    · exact absurd ⟨hall, ⟨n, hpred.symm⟩⟩ h

/-- Concrete membership witness: `0 ∈ boolosOrdSet (fun n : ℕ ↦ {k : ℕ | k < n})`. -/
theorem zero_mem_boolosOrdSet_nat_lt :
    (0 : ℕ) ∈ boolosOrdSet (fun n : ℕ ↦ {k : ℕ | k < n}) :=
  ⟨(0 : Ordinal.{0}), boolosOrdSeq_nat_lt 0⟩

/-- Concrete inhabitant witness for `IsExactPredImage` on `(ℕ, (<))` with
`F n = {k : ℕ | k < n}`. -/
theorem isExactPredImage_nat_lt :
    IsExactPredImage (fun n : ℕ ↦ {k : ℕ | k < n}) univ (fun x y : (univ : Set ℕ) ↦ x.val < y.val)
      := by
  intro b
  ext x
  simp only [mem_ofPred_eq, mem_univ, exists_true_left]

/-- Concrete inhabitant witness for `IsSubPredImage` on `(ℕ, (<))` with
`F n = {k : ℕ | k < n}`. -/
theorem isSubPredImage_nat_lt :
    IsSubPredImage (fun n : ℕ ↦ {k : ℕ | k < n}) univ (fun x y : (univ : Set ℕ) ↦ x.val < y.val) :=
  isExactPredImage_nat_lt.isSubPredImage

end NatWitness

end Set
