module

public import PaperLib.Combinatorics.Words.BlockSubstitution
public import PaperLib.Combinatorics.Words.Morphic
public import PaperLib.Combinatorics.Words.NonErasingMorphism
public import PaperLib.Combinatorics.Words.WeakSquareFree
public import PaperLib.Computability.AutomaticSequence.UniformMorphism

import Mathlib.Tactic.Ring

/-!
# Repetition-Avoiding Morphisms, Synchronization Criteria, and Leech's Morphism

This module develops morphism-level repetition avoidance on `Monoid.End (FreeMonoid α)` and
`TauCeti.UniformMorphism L α`, establishes a general synchronization and boundary-separation
criterion for uniform squarefree morphisms, and applies it to Leech's `13`-uniform ternary
morphism:
1. **Free-monoid morphism avoidance (`FreeMonoid`)**: `FreeMonoid.wordMap`,
   `FreeMonoid.IsUniformEnd`, `FreeMonoid.IsSquarefreeMorphism`,
   `FreeMonoid.IsKSquarefreeMorphism`, `FreeMonoid.IsCubefreeMorphism`,
   `FreeMonoid.IsOverlapFreeMorphism`, `FreeMonoid.IsWeaklySquarefreeMorphism`,
   `FreeMonoid.IsThueMorphism`, and
   `FreeMonoid.isProlongableAt_iff_exists_isInfiniteFixedPoint_and_unbounded`.
2. **Uniform morphism bridges (`TauCeti.UniformMorphism`)**: `toEnd`, `IsSquarefree`,
   `IsKSquarefree`, `IsCubefree`, `IsOverlapFree`, `IsWeaklySquarefree`, `IsThue`, and their
   equivalences with the free-monoid predicates.
3. **Synchronization criterion (`TauCeti.UniformMorphism.isSquarefree_of_synchronizing`)**: any
   `L`-uniform morphism (`2 ≤ L`) with prefix synchronization length `S₁`, suffix synchronization
   length `S₂` (`S₁ + S₂ ≤ L + 2`), boundary separation on `0 < r < L`, and squarefree images on
   squarefree words of length `≤ 3` is globally squarefree, and its infinite fixed point is
   squarefree (`TauCeti.UniformMorphism.isSquarefreeInf_fixedPoint`).
4. **Leech's `13`-uniform morphism (`FreeMonoid`)**: `FreeMonoid.leechMorphism`,
   `FreeMonoid.isSquarefree_leechMorphism`, and
   `FreeMonoid.isSquarefreeInf_fixedPoint_leechMorphism`.

## Main declarations

- `FreeMonoid.wordMap`, `FreeMonoid.IsUniformEnd`, `FreeMonoid.IsSquarefreeMorphism`,
  `FreeMonoid.IsKSquarefreeMorphism`, `FreeMonoid.IsCubefreeMorphism`,
  `FreeMonoid.IsOverlapFreeMorphism`, `FreeMonoid.IsWeaklySquarefreeMorphism`,
  `FreeMonoid.IsThueMorphism`,
  `FreeMonoid.isProlongableAt_iff_exists_isInfiniteFixedPoint_and_unbounded`.
- `TauCeti.UniformMorphism.toEnd`, `TauCeti.UniformMorphism.IsSquarefree`,
  `TauCeti.UniformMorphism.IsKSquarefree`, `TauCeti.UniformMorphism.IsCubefree`,
  `TauCeti.UniformMorphism.IsOverlapFree`, `TauCeti.UniformMorphism.IsWeaklySquarefree`,
  `TauCeti.UniformMorphism.IsThue`, `TauCeti.UniformMorphism.isThue_iff_toEnd`.
- `TauCeti.UniformMorphism.isSquarefree_of_synchronizing`,
  `TauCeti.UniformMorphism.isSquarefreeInf_fixedPoint`.
- `FreeMonoid.leechMorphism`, `FreeMonoid.isSquarefree_leechMorphism`,
  `FreeMonoid.isSquarefreeInf_fixedPoint_leechMorphism`.

## References

* Boris Zolotov, *Another Solution to the Thue Problem of Non-Repeating Words*, arXiv:1505.00019
  (2015) (source licensed under CC BY 3.0).
-/

public section

namespace FreeMonoid

section MorphismAvoidance

variable {α : Type*}

/-- Word action of `σ : Monoid.End (FreeMonoid α)` on `List α`, mapping `w` to
`(σ (ofList w)).toList`. -/
@[expose]
def wordMap (σ : Monoid.End (FreeMonoid α)) (w : List α) : List α :=
  (WordMorphism.ofEnd σ).expand w

lemma wordMap_def (σ : Monoid.End (FreeMonoid α)) (w : List α) :
    wordMap σ w = (σ (ofList w)).toList :=
  WordMorphism.expand_ofEnd σ w

@[simp, grind =]
lemma wordMap_nil (σ : Monoid.End (FreeMonoid α)) : wordMap σ [] = [] :=
  WordMorphism.expand_nil _

@[grind =]
lemma wordMap_singleton (σ : Monoid.End (FreeMonoid α)) (a : α) :
    wordMap σ [a] = (σ (.of a)).toList :=
  WordMorphism.expand_singleton _ _

@[simp, grind =]
lemma wordMap_cons (σ : Monoid.End (FreeMonoid α)) (a : α) (w : List α) :
    wordMap σ (a :: w) = (σ (.of a)).toList ++ wordMap σ w :=
  WordMorphism.expand_cons _ _ _

@[simp, grind =]
lemma wordMap_append (σ : Monoid.End (FreeMonoid α)) (u v : List α) :
    wordMap σ (u ++ v) = wordMap σ u ++ wordMap σ v :=
  WordMorphism.expand_append _ _ _

/-- `wordMap σ w` equals `w.flatMap (fun a ↦ (σ (.of a)).toList)`. -/
lemma wordMap_eq_flatMap (σ : Monoid.End (FreeMonoid α)) (w : List α) :
    wordMap σ w = w.flatMap (fun a ↦ (σ (.of a)).toList) :=
  rfl

/-- A free-monoid endomorphism `σ` is `L`-uniform (`0 < L`) if every letter image has length
`L`. -/
@[expose]
def IsUniformEnd (σ : Monoid.End (FreeMonoid α)) (L : ℕ) : Prop :=
  FreeMonoid.IsUniformOf σ L

lemma isUniformEnd_def (σ : Monoid.End (FreeMonoid α)) (L : ℕ) :
    IsUniformEnd σ L = (0 < L ∧ ∀ a : α, (σ (.of a)).toList.length = L) := rfl

lemma isUniformEnd_iff {σ : Monoid.End (FreeMonoid α)} {L : ℕ} :
    IsUniformEnd σ L ↔ 0 < L ∧ ∀ a : α, (σ (.of a)).toList.length = L := Iff.rfl

/-- `wordMap` under an `L`-uniform morphism multiplies word length by `L`. -/
lemma length_wordMap_of_isUniformEnd {σ : Monoid.End (FreeMonoid α)} {L : ℕ}
    (hσ : IsUniformEnd σ L) (w : List α) : (wordMap σ w).length = L * w.length := by
  have ha_len : ∀ a : α, (σ (.of a)).toList.length = L := hσ.2
  induction w with
  | nil => simp
  | cons a u ih =>
    simp only [wordMap_cons, List.length_append, ha_len a, ih, List.length_cons]
    ring

/-- A morphism `σ` is squarefree if `wordMap σ w` is squarefree whenever `w` is squarefree. -/
@[expose]
def IsSquarefreeMorphism (σ : Monoid.End (FreeMonoid α)) : Prop :=
  ∀ w : List α, w.IsSquarefreeWord → (wordMap σ w).IsSquarefreeWord

lemma isSquarefreeMorphism_def (σ : Monoid.End (FreeMonoid α)) :
    IsSquarefreeMorphism σ =
      ∀ w : List α, w.IsSquarefreeWord → (wordMap σ w).IsSquarefreeWord := rfl

lemma isSquarefreeMorphism_iff {σ : Monoid.End (FreeMonoid α)} :
    IsSquarefreeMorphism σ ↔ ∀ w : List α, w.IsSquarefreeWord → (wordMap σ w).IsSquarefreeWord :=
  Iff.rfl

/-- A morphism `σ` is `k`-squarefree if `wordMap σ w` is squarefree for every squarefree word `w`
of length `k`. -/
@[expose]
def IsKSquarefreeMorphism (σ : Monoid.End (FreeMonoid α)) (k : ℕ) : Prop :=
  ∀ w : List α, w.length = k → w.IsSquarefreeWord → (wordMap σ w).IsSquarefreeWord

lemma isKSquarefreeMorphism_def (σ : Monoid.End (FreeMonoid α)) (k : ℕ) :
    IsKSquarefreeMorphism σ k =
      ∀ w : List α, w.length = k → w.IsSquarefreeWord → (wordMap σ w).IsSquarefreeWord := rfl

lemma isKSquarefreeMorphism_iff {σ : Monoid.End (FreeMonoid α)} {k : ℕ} :
    IsKSquarefreeMorphism σ k ↔
      ∀ w : List α, w.length = k → w.IsSquarefreeWord → (wordMap σ w).IsSquarefreeWord :=
  Iff.rfl

/-- Every squarefree morphism is `k`-squarefree for every `k : ℕ`. -/
lemma IsSquarefreeMorphism.isKSquarefreeMorphism {σ : Monoid.End (FreeMonoid α)}
    (hσ : IsSquarefreeMorphism σ) (k : ℕ) : IsKSquarefreeMorphism σ k :=
  fun w _ hw ↦ hσ w hw

/-- A morphism `σ` is cubefree if `wordMap σ w` is cubefree whenever `w` is cubefree. -/
@[expose]
def IsCubefreeMorphism (σ : Monoid.End (FreeMonoid α)) : Prop :=
  ∀ w : List α, w.IsCubefreeWord → (wordMap σ w).IsCubefreeWord

lemma isCubefreeMorphism_def (σ : Monoid.End (FreeMonoid α)) :
    IsCubefreeMorphism σ = ∀ w : List α, w.IsCubefreeWord → (wordMap σ w).IsCubefreeWord := rfl

lemma isCubefreeMorphism_iff {σ : Monoid.End (FreeMonoid α)} :
    IsCubefreeMorphism σ ↔ ∀ w : List α, w.IsCubefreeWord → (wordMap σ w).IsCubefreeWord :=
  Iff.rfl

/-- A morphism `σ` is overlap-free if `wordMap σ w` is overlap-free whenever `w` is
overlap-free. -/
@[expose]
def IsOverlapFreeMorphism (σ : Monoid.End (FreeMonoid α)) : Prop :=
  ∀ w : List α, w.IsOverlapFreeWord → (wordMap σ w).IsOverlapFreeWord

lemma isOverlapFreeMorphism_def (σ : Monoid.End (FreeMonoid α)) :
    IsOverlapFreeMorphism σ =
      ∀ w : List α, w.IsOverlapFreeWord → (wordMap σ w).IsOverlapFreeWord := rfl

lemma isOverlapFreeMorphism_iff {σ : Monoid.End (FreeMonoid α)} :
    IsOverlapFreeMorphism σ ↔
      ∀ w : List α, w.IsOverlapFreeWord → (wordMap σ w).IsOverlapFreeWord :=
  Iff.rfl

/-- A morphism `σ` is weakly squarefree if `wordMap σ w` is weakly squarefree whenever `w` is
weakly squarefree. -/
@[expose]
def IsWeaklySquarefreeMorphism (σ : Monoid.End (FreeMonoid α)) : Prop :=
  ∀ w : List α, w.IsWeaklySquarefreeWord → (wordMap σ w).IsWeaklySquarefreeWord

lemma isWeaklySquarefreeMorphism_def (σ : Monoid.End (FreeMonoid α)) :
    IsWeaklySquarefreeMorphism σ =
      ∀ w : List α, w.IsWeaklySquarefreeWord → (wordMap σ w).IsWeaklySquarefreeWord := rfl

lemma isWeaklySquarefreeMorphism_iff {σ : Monoid.End (FreeMonoid α)} :
    IsWeaklySquarefreeMorphism σ ↔
      ∀ w : List α, w.IsWeaklySquarefreeWord → (wordMap σ w).IsWeaklySquarefreeWord :=
  Iff.rfl

/-- A morphism `σ : Monoid.End (FreeMonoid α)` is a Thue morphism if it is cubefree,
overlap-free, and prolongable at some initial letter `a : α`. -/
@[expose]
def IsThueMorphism (σ : Monoid.End (FreeMonoid α)) : Prop :=
  IsCubefreeMorphism σ ∧ IsOverlapFreeMorphism σ ∧ ∃ a : α, IsProlongableAt σ a

lemma isThueMorphism_def (σ : Monoid.End (FreeMonoid α)) :
    IsThueMorphism σ =
      (IsCubefreeMorphism σ ∧ IsOverlapFreeMorphism σ ∧ ∃ a : α, IsProlongableAt σ a) := rfl

lemma isThueMorphism_iff {σ : Monoid.End (FreeMonoid α)} :
    IsThueMorphism σ ↔
      IsCubefreeMorphism σ ∧ IsOverlapFreeMorphism σ ∧ ∃ a : α, IsProlongableAt σ a := Iff.rfl

/-- Characterization of `IsProlongableAt σ a` as existence of an infinite fixed point starting with
`a` together with unbounded iterate lengths `((σ ^ n) (.of a)).toList.length`. -/
theorem isProlongableAt_iff_exists_isInfiniteFixedPoint_and_unbounded
    {σ : Monoid.End (FreeMonoid α)} {a : α} :
    IsProlongableAt σ a ↔
      (∃ z : ℕ → α, IsInfiniteFixedPoint σ z ∧ z 0 = a) ∧
        (∀ N : ℕ, ∃ n : ℕ, N ≤ ((σ ^ n) (.of a)).toList.length) := by
  refine ⟨fun h ↦ ⟨⟨morphicFixedPoint σ a h, isInfiniteFixedPoint_morphicFixedPoint σ a h,
    morphicFixedPoint_zero σ a h⟩, (isProlongableAt_iff.mp h).2⟩, ?_⟩
  rintro ⟨⟨z, hz, hz0⟩, hunb⟩
  refine isProlongableAt_iff.2 ⟨?_, hunb⟩
  have h1 := (isInfiniteFixedPoint_iff.mp hz).1 1
  rw [List.range_one, List.flatMap_singleton, hz0] at h1
  obtain ⟨n, hn⟩ := hunb 2
  have hpos : 0 < (σ (.of a)).toList.length := by
    by_contra h0
    have hnil : (σ (.of a)).toList = [] := List.length_eq_zero_iff.mp (by omega)
    have hσ0 : σ (.of a) = 1 := FreeMonoid.ext hnil
    have hpow : ∀ m : ℕ, (σ ^ (m + 1)) (.of a) = 1 := by
      intro m
      induction m with
      | zero => simpa using hσ0
      | succ m ih => rw [pow_succ', Monoid.End.coe_mul, Function.comp_apply, ih, map_one]
    have hle1 : ((σ ^ n) (.of a)).toList.length ≤ 1 := by
      rcases eq_or_ne n 0 with rfl | hn0
      · simp
      · obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn0
        simp [hpow m]
    omega
  have hfirst := congrArg (·[0]?) h1
  rw [List.getElem?_infPrefix, ite_eq_left_iff.mpr (by omega), hz0,
    List.getElem?_eq_getElem hpos, Option.some.injEq] at hfirst
  obtain ⟨c, cs, hcs⟩ := List.exists_cons_of_ne_nil (List.ne_nil_of_length_pos hpos)
  have h0eq : (σ (.of a)).toList[0] = c := by simp [hcs]
  rw [h0eq] at hfirst
  exact ⟨cs, by rw [hcs, hfirst]; rfl⟩

end MorphismAvoidance

end FreeMonoid

/-! ## Uniform morphism bridges, synchronization criterion, and Leech's morphism -/

namespace TauCeti.UniformMorphism

section Bridges

variable {L : ℕ} {α : Type*}

/-- View a `L`-uniform morphism `φ` as a free-monoid endomorphism `Monoid.End (FreeMonoid α)`. -/
@[expose]
def toEnd (φ : UniformMorphism L α) : Monoid.End (FreeMonoid α) :=
  (WordMorphism.ofUniformMorphism φ).toEnd

lemma toEnd_def (φ : UniformMorphism L α) :
    φ.toEnd = FreeMonoid.lift fun a ↦ FreeMonoid.ofList (φ.wordBlock a) := rfl

@[simp, grind =]
lemma toEnd_of (φ : UniformMorphism L α) (a : α) :
    φ.toEnd (.of a) = FreeMonoid.ofList (φ.wordBlock a) :=
  WordMorphism.toEnd_of _ a

@[simp, grind =]
lemma wordMap_toEnd (φ : UniformMorphism L α) (w : List α) :
    FreeMonoid.wordMap φ.toEnd w = φ.expandWord w := by
  rw [FreeMonoid.wordMap, toEnd, WordMorphism.ofEnd_toEnd, WordMorphism.expand_ofUniformMorphism]

/-- For `0 < L`, `φ.toEnd` is `L`-uniform. -/
lemma isUniformEnd_toEnd (φ : UniformMorphism L α) (hL : 0 < L) :
    FreeMonoid.IsUniformEnd φ.toEnd L :=
  ⟨hL, fun a ↦ by change (φ.toEnd (.of a)).toList.length = L; simp⟩

/-- A `L`-uniform morphism `φ` is squarefree if `φ.expandWord w` is squarefree whenever `w` is
squarefree. -/
@[expose]
def IsSquarefree (φ : UniformMorphism L α) : Prop :=
  ∀ w : List α, w.IsSquarefreeWord → (φ.expandWord w).IsSquarefreeWord

lemma isSquarefree_def (φ : UniformMorphism L α) :
    φ.IsSquarefree = ∀ w : List α, w.IsSquarefreeWord → (φ.expandWord w).IsSquarefreeWord := rfl

lemma isSquarefree_iff {φ : UniformMorphism L α} :
    φ.IsSquarefree ↔ ∀ w : List α, w.IsSquarefreeWord → (φ.expandWord w).IsSquarefreeWord :=
  Iff.rfl

/-- Bridge between `UniformMorphism.IsSquarefree` and `FreeMonoid.IsSquarefreeMorphism`. -/
lemma isSquarefree_iff_toEnd {φ : UniformMorphism L α} :
    φ.IsSquarefree ↔ FreeMonoid.IsSquarefreeMorphism φ.toEnd := by
  simp only [isSquarefree_iff, FreeMonoid.isSquarefreeMorphism_iff, wordMap_toEnd]

/-- A `L`-uniform morphism `φ` is `k`-squarefree if `φ.expandWord w` is squarefree for every
squarefree `w` of length `k`. -/
@[expose]
def IsKSquarefree (φ : UniformMorphism L α) (k : ℕ) : Prop :=
  ∀ w : List α, w.length = k → w.IsSquarefreeWord → (φ.expandWord w).IsSquarefreeWord

lemma isKSquarefree_def (φ : UniformMorphism L α) (k : ℕ) :
    φ.IsKSquarefree k =
      ∀ w : List α, w.length = k → w.IsSquarefreeWord → (φ.expandWord w).IsSquarefreeWord := rfl

lemma isKSquarefree_iff {φ : UniformMorphism L α} {k : ℕ} :
    φ.IsKSquarefree k ↔
      ∀ w : List α, w.length = k → w.IsSquarefreeWord → (φ.expandWord w).IsSquarefreeWord :=
  Iff.rfl

/-- Bridge between `UniformMorphism.IsKSquarefree` and `FreeMonoid.IsKSquarefreeMorphism`. -/
lemma isKSquarefree_iff_toEnd {φ : UniformMorphism L α} {k : ℕ} :
    φ.IsKSquarefree k ↔ FreeMonoid.IsKSquarefreeMorphism φ.toEnd k := by
  simp only [isKSquarefree_iff, FreeMonoid.isKSquarefreeMorphism_iff, wordMap_toEnd]

/-- A `L`-uniform morphism `φ` is cubefree if `φ.expandWord w` is cubefree whenever `w` is
cubefree. -/
@[expose]
def IsCubefree (φ : UniformMorphism L α) : Prop :=
  ∀ w : List α, w.IsCubefreeWord → (φ.expandWord w).IsCubefreeWord

lemma isCubefree_def (φ : UniformMorphism L α) :
    φ.IsCubefree = ∀ w : List α, w.IsCubefreeWord → (φ.expandWord w).IsCubefreeWord := rfl

lemma isCubefree_iff {φ : UniformMorphism L α} :
    φ.IsCubefree ↔ ∀ w : List α, w.IsCubefreeWord → (φ.expandWord w).IsCubefreeWord := Iff.rfl

/-- Bridge between `UniformMorphism.IsCubefree` and `FreeMonoid.IsCubefreeMorphism`. -/
lemma isCubefree_iff_toEnd {φ : UniformMorphism L α} :
    φ.IsCubefree ↔ FreeMonoid.IsCubefreeMorphism φ.toEnd := by
  simp only [isCubefree_iff, FreeMonoid.isCubefreeMorphism_iff, wordMap_toEnd]

/-- A `L`-uniform morphism `φ` is overlap-free if `φ.expandWord w` is overlap-free whenever `w` is
overlap-free. -/
@[expose]
def IsOverlapFree (φ : UniformMorphism L α) : Prop :=
  ∀ w : List α, w.IsOverlapFreeWord → (φ.expandWord w).IsOverlapFreeWord

lemma isOverlapFree_def (φ : UniformMorphism L α) :
    φ.IsOverlapFree =
      ∀ w : List α, w.IsOverlapFreeWord → (φ.expandWord w).IsOverlapFreeWord := rfl

lemma isOverlapFree_iff {φ : UniformMorphism L α} :
    φ.IsOverlapFree ↔ ∀ w : List α, w.IsOverlapFreeWord → (φ.expandWord w).IsOverlapFreeWord :=
  Iff.rfl

/-- Bridge between `UniformMorphism.IsOverlapFree` and `FreeMonoid.IsOverlapFreeMorphism`. -/
lemma isOverlapFree_iff_toEnd {φ : UniformMorphism L α} :
    φ.IsOverlapFree ↔ FreeMonoid.IsOverlapFreeMorphism φ.toEnd := by
  simp only [isOverlapFree_iff, FreeMonoid.isOverlapFreeMorphism_iff, wordMap_toEnd]

/-- A `L`-uniform morphism `φ` is weakly squarefree if `φ.expandWord w` is weakly squarefree
whenever `w` is weakly squarefree. -/
@[expose]
def IsWeaklySquarefree (φ : UniformMorphism L α) : Prop :=
  ∀ w : List α, w.IsWeaklySquarefreeWord → (φ.expandWord w).IsWeaklySquarefreeWord

lemma isWeaklySquarefree_def (φ : UniformMorphism L α) :
    φ.IsWeaklySquarefree =
      ∀ w : List α, w.IsWeaklySquarefreeWord → (φ.expandWord w).IsWeaklySquarefreeWord := rfl

lemma isWeaklySquarefree_iff {φ : UniformMorphism L α} :
    φ.IsWeaklySquarefree ↔
      ∀ w : List α, w.IsWeaklySquarefreeWord → (φ.expandWord w).IsWeaklySquarefreeWord :=
  Iff.rfl

/-- Bridge between `UniformMorphism.IsWeaklySquarefree` and
`FreeMonoid.IsWeaklySquarefreeMorphism`. -/
lemma isWeaklySquarefree_iff_toEnd {φ : UniformMorphism L α} :
    φ.IsWeaklySquarefree ↔ FreeMonoid.IsWeaklySquarefreeMorphism φ.toEnd := by
  simp only [isWeaklySquarefree_iff, FreeMonoid.isWeaklySquarefreeMorphism_iff, wordMap_toEnd]

/-- A `L`-uniform morphism `φ` is a Thue morphism if `2 ≤ L`, `φ` is cubefree and overlap-free,
and `φ` is prolongable at some letter `a : α`. -/
@[expose]
def IsThue [NeZero L] (φ : UniformMorphism L α) : Prop :=
  2 ≤ L ∧ φ.IsCubefree ∧ φ.IsOverlapFree ∧ ∃ a : α, φ.IsProlongable a

lemma isThue_def [NeZero L] (φ : UniformMorphism L α) :
    φ.IsThue = (2 ≤ L ∧ φ.IsCubefree ∧ φ.IsOverlapFree ∧ ∃ a : α, φ.IsProlongable a) := rfl

lemma isThue_iff [NeZero L] {φ : UniformMorphism L α} :
    φ.IsThue ↔ 2 ≤ L ∧ φ.IsCubefree ∧ φ.IsOverlapFree ∧ ∃ a : α, φ.IsProlongable a := Iff.rfl

/-- For `2 ≤ L`, prolongability of `φ.toEnd` at `a` coincides with `φ.IsProlongable a`. -/
lemma isProlongableAt_toEnd_iff (φ : UniformMorphism L α) [NeZero L] (hL : 2 ≤ L) (a : α) :
    FreeMonoid.IsProlongableAt φ.toEnd a ↔ φ.IsProlongable a := by
  refine ⟨fun h ↦ ?_, fun h ↦ by
    simpa only [FreeMonoid.IsProlongableAt, toEnd, WordMorphism.ofEnd_toEnd] using
      WordMorphism.isProlongable_ofUniformMorphism hL h⟩
  obtain ⟨⟨t, ht⟩, _⟩ := FreeMonoid.isProlongableAt_iff.mp h
  rw [toEnd_of, FreeMonoid.toList_ofList] at ht
  have h0 := congrArg (·[0]?) ht
  rw [List.singleton_append, List.getElem?_cons_zero,
    List.getElem?_eq_getElem (by simp; omega), getElem_wordBlock, Option.some.injEq] at h0
  exact (isProlongable_iff φ a).mpr h0.symm

/-- For every positive rank `L`, `φ.IsThue ↔ FreeMonoid.IsThueMorphism φ.toEnd`. -/
lemma isThue_iff_toEnd (φ : UniformMorphism L α) [NeZero L] :
    φ.IsThue ↔ FreeMonoid.IsThueMorphism φ.toEnd := by
  by_cases hL : 2 ≤ L
  · simp only [isThue_iff, hL, true_and, FreeMonoid.isThueMorphism_iff, isCubefree_iff_toEnd,
      isOverlapFree_iff_toEnd, isProlongableAt_toEnd_iff φ hL]
  · have hL1 : L = 1 := by have := NeZero.pos L; omega
    subst hL1
    refine ⟨fun h ↦ absurd h.1 hL, fun ⟨_, _, a, ha⟩ ↦ ?_⟩
    obtain ⟨n, hn⟩ := ha.2 1
    rw [toEnd, WordMorphism.ofEnd_toEnd, WordMorphism.iterWord_ofUniformMorphism,
      length_iterWord, one_pow] at hn
    omega

end Bridges

section SynchronizingSquarefree

variable {L : ℕ} {α : Type*}

private lemma drop_eq_take_append_take_drop (w : List α) (k d : ℕ)
    (heq : (w.drop k).take d = (w.drop (k + d)).take d) :
    (w.drop k).take d ++ (w.drop k).take d ++ w.drop (k + 2 * d) = w.drop k := by
  have h1 := List.take_append_drop d (w.drop k)
  have h2 := List.take_append_drop d (w.drop (k + d))
  rw [List.drop_drop] at h1
  rw [List.drop_drop, show k + d + d = k + 2 * d by omega] at h2
  rw [heq, List.append_assoc, h2, ← heq, h1]

private lemma expandWord_drop_mul (φ : UniformMorphism L α) (w : List α) {k : ℕ}
    (hk : k ≤ w.length) :
    (φ.expandWord w).drop (L * k) = φ.expandWord (w.drop k) := by
  conv_lhs => rw [← List.take_append_drop k w, expandWord_append]
  rw [List.drop_left' (by rw [length_expandWord, List.length_take, Nat.min_eq_left hk])]

private lemma expandWord_take_mul (φ : UniformMorphism L α) (w : List α) {m : ℕ}
    (hm : m ≤ w.length) :
    (φ.expandWord w).take (L * m) = φ.expandWord (w.take m) := by
  conv_lhs => rw [← List.take_append_drop m w, expandWord_append]
  rw [List.take_left' (by rw [length_expandWord, List.length_take, Nat.min_eq_left hm])]

private lemma expandWord_block_slice (φ : UniformMorphism L α) (w : List α) {k : ℕ}
    (hk : k < w.length) :
    ((φ.expandWord w).drop (L * k)).take L = φ.wordBlock w[k] := by
  rw [expandWord_drop_mul φ w hk.le, List.drop_eq_getElem_cons hk, expandWord_cons,
    List.take_left' (length_wordBlock φ _)]

private lemma slice_eq_block_take (φ : UniformMorphism L α) (w : List α) {k m : ℕ}
    (hk : k < w.length) (hm : m ≤ L) :
    ((φ.expandWord w).drop (L * k)).take m = (φ.wordBlock w[k]).take m := by
  have h := congrArg (List.take m) (expandWord_block_slice φ w hk)
  rwa [List.take_take, Nat.min_eq_left hm] at h

private lemma slice_eq_two_blocks_drop_take (φ : UniformMorphism L α) (w : List α)
    {k off len : ℕ} (hk : k < w.length) (hoff : off ≤ L) (hlen : off + len ≤ 2 * L)
    (hbound : L * k + off + len ≤ L * w.length) :
    ((φ.expandWord w).drop (L * k + off)).take len =
      ((φ.wordBlock w[k] ++
        φ.wordBlock (if h : k + 1 < w.length then w[k + 1] else w[k])).drop off).take len := by
  by_cases hsingle : off + len ≤ L
  · have h1 := congrArg (fun l ↦ (l.drop off).take len) (expandWord_block_slice φ w hk)
    rw [List.drop_take, List.take_take, Nat.min_eq_left (by omega), List.drop_drop] at h1
    have h2 : ((φ.wordBlock w[k] ++
        φ.wordBlock (if h : k + 1 < w.length then w[k + 1] else w[k])).drop off).take len =
        ((φ.wordBlock w[k]).drop off).take len := by
      rw [List.drop_append_of_le_length (by simp [hoff]),
        List.take_append_of_le_length (by simp; omega)]
    exact h1.trans h2.symm
  · have hL_pos : 0 < L := by omega
    have hk1 : k + 1 < w.length := by
      refine (Nat.mul_lt_mul_left hL_pos).mp ?_
      rw [Nat.mul_succ]
      omega
    have htwo : ((φ.expandWord w).drop (L * k)).take (2 * L) =
        φ.wordBlock w[k] ++ φ.wordBlock w[k + 1] := by
      rw [expandWord_drop_mul φ w hk.le, show 2 * L = L * 2 by ring,
        expandWord_take_mul φ (w.drop k) (by simp; omega)]
      have hdrop2 : (w.drop k).take 2 = [w[k], w[k + 1]] := by
        rw [List.drop_eq_getElem_cons hk, List.take_succ_cons,
          List.drop_eq_getElem_cons hk1, List.take_one, List.head?_cons, Option.toList_some]
      rw [hdrop2, expandWord_cons, expandWord_singleton]
    have h1 := congrArg (fun l ↦ (l.drop off).take len) htwo
    have hmin : min len (2 * L - off) = len := Nat.min_eq_left (by omega)
    rw [List.drop_take, List.take_take, hmin, List.drop_drop] at h1
    simpa only [hk1, ↓reduceDIte] using h1

private lemma wordBlock_injective_of_syncPref (φ : UniformMorphism L α) {S₁ : ℕ}
    (hS₁_pos : 1 ≤ S₁) (hS₁_le : S₁ ≤ L)
    (hSyncPref : ∀ a b c : α, ∀ off : Fin L,
      ((φ.wordBlock a ++ φ.wordBlock b).drop off.val).take S₁ = (φ.wordBlock c).take S₁ →
        off.val = 0 ∧ a = c) :
    Function.Injective φ.wordBlock := by
  intro a c hac
  have hL_pos : 0 < L := lt_of_lt_of_le hS₁_pos hS₁_le
  have htake : ((φ.wordBlock a ++ φ.wordBlock a).drop 0).take S₁ = (φ.wordBlock c).take S₁ := by
    rw [List.drop_zero, List.take_append_of_le_length (by simp [hS₁_le]), hac]
  exact (hSyncPref a a c ⟨0, hL_pos⟩ htake).2

private lemma dvd_step_of_sync {φ : UniformMorphism L α} {S₁ S₂ : ℕ}
    (hS₁_pos : 1 ≤ S₁) (hS₁_le : S₁ ≤ L) (hS₂_pos : 1 ≤ S₂) (hS₂_le : S₂ ≤ L)
    (hSum : S₁ + S₂ ≤ L + 2)
    (hSyncPref : ∀ a b c : α, ∀ off : Fin L,
      ((φ.wordBlock a ++ φ.wordBlock b).drop off.val).take S₁ = (φ.wordBlock c).take S₁ →
        off.val = 0 ∧ a = c)
    (hSyncSuf : ∀ a b c : α, ∀ off : Fin L,
      ((φ.wordBlock a ++ φ.wordBlock b).drop (off.val + 1)).take S₂ =
        (φ.wordBlock c).drop (L - S₂) →
        off.val + 1 = L - S₂ ∧ a = c)
    {w : List α} {i l : ℕ} (hl_big : L + 1 ≤ l) (hbound : i + 2 * l ≤ L * w.length)
    (heq : ((φ.expandWord w).drop i).take l = ((φ.expandWord w).drop (i + l)).take l) :
    L ∣ l := by
  have hL_pos : 0 < L := lt_of_lt_of_le hS₁_pos hS₁_le
  have hdiv_lt : ∀ p q : ℕ, p < L * q → p / L < q :=
    fun p q hp ↦ (Nat.div_lt_iff_lt_mul hL_pos).mpr (mul_comm L q ▸ hp)
  let k := i / L
  let r := i % L
  have hik : i = L * k + r := (Nat.div_add_mod i L).symm
  have hr : r < L := Nat.mod_lt i hL_pos
  have hk : k < w.length := hdiv_lt i w.length (by omega)
  have hLk1 : L * (k + 1) = L * k + L := Nat.mul_succ L k
  rcases eq_or_ne r 0 with hr0 | hr_pos
  · have hi_eq : i = L * k := by omega
    have hS1_l : S₁ ≤ l := by omega
    have hL : ((φ.expandWord w).drop (L * k)).take S₁ = (φ.wordBlock w[k]).take S₁ :=
      slice_eq_block_take φ w hk hS₁_le
    have hR : ((φ.expandWord w).drop (L * k)).take S₁ =
        ((φ.expandWord w).drop (L * k + l)).take S₁ := by
      have h1 := congrArg (List.take S₁) heq
      rwa [List.take_take, List.take_take, Nat.min_eq_left hS1_l, hi_eq] at h1
    let m := (L * k + l) / L
    let off := (L * k + l) % L
    have hm_eq : L * k + l = L * m + off := (Nat.div_add_mod _ L).symm
    have hoff : off < L := Nat.mod_lt _ hL_pos
    have hm_lt : m < w.length := hdiv_lt (L * k + l) w.length (by rw [hi_eq] at hbound; omega)
    have hslice := slice_eq_two_blocks_drop_take φ w hm_lt hoff.le (len := S₁)
      (by omega) (by rw [hi_eq] at hbound; omega)
    rw [← hm_eq, ← hR, hL] at hslice
    have hoff0 : off = 0 := (hSyncPref w[m] _ w[k] ⟨off, hoff⟩ hslice.symm).1
    have hl_eq : l = L * (m - k) := by
      have h1 : L * k + l = L * m := by omega
      have hkm : k ≤ m := ((Nat.mul_lt_mul_left hL_pos).mp (by omega)).le
      refine ?_
      rw [Nat.mul_sub_left_distrib]
      omega
    exact ⟨m - k, hl_eq⟩
  · by_cases hS2_rem : S₂ ≤ L - r
    · have hp_ge : i ≤ L * (k + 1) - S₂ := by rw [hik, hLk1]; omega
      have hp_end : L * (k + 1) - S₂ + S₂ ≤ i + l := by rw [hik, hLk1]; omega
      have hsub1 : (((φ.expandWord w).drop i).take l).drop (L * (k + 1) - S₂ - i) =
          ((φ.expandWord w).drop (L * (k + 1) - S₂)).take (l - (L * (k + 1) - S₂ - i)) := by
        rw [List.drop_take, List.drop_drop,
          show i + (L * (k + 1) - S₂ - i) = L * (k + 1) - S₂ by omega]
      have hsub2 : (((φ.expandWord w).drop (i + l)).take l).drop (L * (k + 1) - S₂ - i) =
          ((φ.expandWord w).drop (L * (k + 1) - S₂ + l)).take (l - (L * (k + 1) - S₂ - i)) := by
        rw [List.drop_take, List.drop_drop,
          show i + l + (L * (k + 1) - S₂ - i) = L * (k + 1) - S₂ + l by omega]
      have hwin : ((φ.expandWord w).drop (L * (k + 1) - S₂)).take S₂ =
          ((φ.expandWord w).drop (L * (k + 1) - S₂ + l)).take S₂ := by
        have hdrop := congrArg (fun x ↦ (x.drop (L * (k + 1) - S₂ - i)).take S₂) heq
        rw [hsub1, hsub2, List.take_take, List.take_take, Nat.min_eq_left (by omega)] at hdrop
        exact hdrop
      have hsuf_blk : ((φ.expandWord w).drop (L * (k + 1) - S₂)).take S₂ =
          (φ.wordBlock w[k]).drop (L - S₂) := by
        have h1 := congrArg (List.drop (L - S₂)) (expandWord_block_slice φ w hk)
        rw [List.drop_take, List.drop_drop,
          show L * k + (L - S₂) = L * (k + 1) - S₂ by rw [hLk1]; omega,
          show L - (L - S₂) = S₂ by omega] at h1
        exact h1
      let pos := L * (k + 1) - S₂ + l
      have hpos_ge : 1 ≤ pos := by dsimp [pos]; rw [hLk1]; omega
      have hpos_end : pos + S₂ ≤ L * w.length := by
        dsimp [pos]
        rw [hLk1]
        rw [hik] at hbound
        omega
      let m := (pos - 1) / L
      let off := (pos - 1) % L
      have hpos_eq : pos = L * m + (off + 1) := by
        have hdm : L * m + off = pos - 1 := Nat.div_add_mod (pos - 1) L
        omega
      have hoff : off < L := Nat.mod_lt _ hL_pos
      have hm_lt : m < w.length := hdiv_lt (pos - 1) w.length (by omega)
      have hslice := slice_eq_two_blocks_drop_take φ w hm_lt (off := off + 1) (len := S₂)
        (by omega) (by omega) (by rw [← hpos_eq]; exact hpos_end)
      rw [← hpos_eq, ← hwin, hsuf_blk] at hslice
      have hoff_eq : off + 1 = L - S₂ := (hSyncSuf w[m] _ w[k] ⟨off, hoff⟩ hslice.symm).1
      rw [hoff_eq] at hpos_eq
      have hl_eq : l = L * (m - k) := by
        have h1 : L * k + L - S₂ + l = L * m + (L - S₂) := by
          dsimp [pos] at hpos_eq
          rw [hLk1] at hpos_eq
          exact hpos_eq
        have h2 : L * k + l = L * m := by omega
        have hkm : k ≤ m := ((Nat.mul_lt_mul_left hL_pos).mp (by omega)).le
        rw [Nat.mul_sub_left_distrib]
        omega
      exact ⟨m - k, hl_eq⟩
    · have hk1_lt : k + 1 < w.length := by
        refine (Nat.mul_lt_mul_left hL_pos).mp ?_
        rw [hLk1]
        rw [hik] at hbound
        omega
      have hS1_end : L * (k + 1) + S₁ ≤ i + l := by rw [hik, hLk1]; omega
      have hsub1 : (((φ.expandWord w).drop i).take l).drop (L * (k + 1) - i) =
          ((φ.expandWord w).drop (L * (k + 1))).take (l - (L * (k + 1) - i)) := by
        rw [List.drop_take, List.drop_drop, show i + (L * (k + 1) - i) = L * (k + 1) by omega]
      have hsub2 : (((φ.expandWord w).drop (i + l)).take l).drop (L * (k + 1) - i) =
          ((φ.expandWord w).drop (L * (k + 1) + l)).take (l - (L * (k + 1) - i)) := by
        rw [List.drop_take, List.drop_drop,
          show i + l + (L * (k + 1) - i) = L * (k + 1) + l by omega]
      have hwin : ((φ.expandWord w).drop (L * (k + 1))).take S₁ =
          ((φ.expandWord w).drop (L * (k + 1) + l)).take S₁ := by
        have hdrop := congrArg (fun x ↦ (x.drop (L * (k + 1) - i)).take S₁) heq
        rw [hsub1, hsub2, List.take_take, List.take_take, Nat.min_eq_left (by omega)] at hdrop
        exact hdrop
      have hpref_blk := slice_eq_block_take φ w hk1_lt hS₁_le
      let pos := L * (k + 1) + l
      let m := pos / L
      let off := pos % L
      have hpos_eq : pos = L * m + off := (Nat.div_add_mod pos L).symm
      have hoff : off < L := Nat.mod_lt _ hL_pos
      have hpos_bound : pos + S₁ ≤ L * w.length := by
        dsimp [pos]
        rw [hLk1]
        rw [hik] at hbound
        omega
      have hm_lt : m < w.length := hdiv_lt pos w.length (by omega)
      have hslice := slice_eq_two_blocks_drop_take φ w hm_lt hoff.le (len := S₁)
        (by omega) (by rw [← hpos_eq]; exact hpos_bound)
      rw [← hpos_eq, ← hwin, hpref_blk] at hslice
      have hoff0 : off = 0 := (hSyncPref w[m] _ w[k + 1] ⟨off, hoff⟩ hslice.symm).1
      rw [hoff0, add_zero] at hpos_eq
      have hl_eq : l = L * (m - (k + 1)) := by
        have h1 : L * (k + 1) + l = L * m := hpos_eq
        have hkm : k + 1 ≤ m := ((Nat.mul_lt_mul_left hL_pos).mp (by omega)).le
        rw [Nat.mul_sub_left_distrib]
        omega
      exact ⟨m - (k + 1), hl_eq⟩

/-- **Synchronization and boundary-separation criterion for uniform squarefree morphisms**:
if `φ : UniformMorphism L α` (`2 ≤ L`) synchronizes prefixes of length `S₁` and suffixes of length
`S₂` (`1 ≤ S₁, S₂ ≤ L`, `S₁ + S₂ ≤ L + 2`), separates boundary overlaps on `0 < r < L`, and maps
every squarefree word of length `≤ 3` to a squarefree word, then `φ.IsSquarefree`. -/
theorem isSquarefree_of_synchronizing (φ : UniformMorphism L α)
    (hL : 2 ≤ L) {S₁ S₂ : ℕ} (hS₁_pos : 1 ≤ S₁) (hS₁_le : S₁ ≤ L)
    (hS₂_pos : 1 ≤ S₂) (hS₂_le : S₂ ≤ L) (hSum : S₁ + S₂ ≤ L + 2)
    (hSyncPref : ∀ a b c : α, ∀ off : Fin L,
      ((φ.wordBlock a ++ φ.wordBlock b).drop off.val).take S₁ = (φ.wordBlock c).take S₁ →
        off.val = 0 ∧ a = c)
    (hSyncSuf : ∀ a b c : α, ∀ off : Fin L,
      ((φ.wordBlock a ++ φ.wordBlock b).drop (off.val + 1)).take S₂ =
        (φ.wordBlock c).drop (L - S₂) →
        off.val + 1 = L - S₂ ∧ a = c)
    (hSep : ∀ a b c : α, a ≠ b → b ≠ c → ∀ r : Fin L, 0 < r.val →
      ¬ ((φ.wordBlock a).drop r.val = (φ.wordBlock b).drop r.val ∧
          (φ.wordBlock b).take r.val = (φ.wordBlock c).take r.val))
    (hSF3 : ∀ u : List α, u.length ≤ 3 → u.IsSquarefreeWord → (φ.expandWord u).IsSquarefreeWord) :
    φ.IsSquarefree := by
  intro w hw
  rw [← List.isSquareFree_iff_isSquarefreeWord, List.isSquareFree_iff_forall_indices]
  intro i hi l _ hl_pos hbound heq
  rw [length_expandWord] at hbound
  have hL_pos : 0 < L := by omega
  have hdiv_lt : ∀ p q : ℕ, p < L * q → p / L < q :=
    fun p q hp ↦ (Nat.div_lt_iff_lt_mul hL_pos).mpr (mul_comm L q ▸ hp)
  let k := i / L
  let r := i % L
  have hik : i = L * k + r := (Nat.div_add_mod i L).symm
  have hr : r < L := Nat.mod_lt i hL_pos
  have hk : k < w.length := hdiv_lt i w.length (by omega)
  by_cases hl_le : l ≤ L
  · let m := min 3 (w.length - k)
    let u := (w.drop k).take m
    have hu_len : u.length ≤ 3 := by simp [u, m]
    have hu_len_eq : u.length = m := by
      rw [List.length_take, List.length_drop, Nat.min_eq_left (Nat.min_le_right 3 (w.length - k))]
    have hu_sf : u.IsSquarefreeWord :=
      hw.of_infix ((List.take_prefix m _).isInfix.trans (List.drop_suffix k w).isInfix)
    have hφu_sf := hSF3 u hu_len hu_sf
    rw [← List.isSquareFree_iff_isSquarefreeWord, List.isSquareFree_iff_forall_indices] at hφu_sf
    have hslice_u : ((φ.expandWord w).drop (L * k)).take (L * m) = φ.expandWord u := by
      rw [expandWord_drop_mul φ w hk.le, expandWord_take_mul φ (w.drop k) (by simp [m])]
    have hbound_u : r + 2 * l ≤ L * m := by
      have h1 : r + 2 * l ≤ 3 * L := by omega
      have h2 : r + 2 * l ≤ L * (w.length - k) := by
        rw [Nat.mul_sub_left_distrib]
        omega
      rcases le_total 3 (w.length - k) with h3 | h3
      · have hm3 : m = 3 := Nat.min_eq_left h3
        rw [hm3]
        linarith
      · have hmk : m = w.length - k := Nat.min_eq_right h3
        rw [hmk]
        exact h2
    have hlen_slice : L * m ≤ ((φ.expandWord w).drop (L * k)).length := by
      rw [List.length_drop, length_expandWord, ← Nat.mul_sub_left_distrib]
      exact Nat.mul_le_mul_left L (Nat.min_le_right 3 (w.length - k))
    have heq_u : (((φ.expandWord w).drop (L * k)).take (L * m) |>.drop r).take l =
        (((φ.expandWord w).drop (L * k)).take (L * m) |>.drop (r + l)).take l := by
      rw [List.drop_take, List.take_take, List.drop_drop, Nat.min_eq_left (by omega),
        List.drop_take, List.take_take, List.drop_drop, Nat.min_eq_left (by omega),
        show L * k + (r + l) = i + l by omega, ← heq, hik]
    rw [hslice_u] at heq_u
    exact hφu_sf r (by rw [length_expandWord, hu_len_eq]; omega) l
      (by rw [length_expandWord, hu_len_eq]; omega) hl_pos
      (by rw [length_expandWord, hu_len_eq]; omega) heq_u
  · have hl_big : L + 1 ≤ l := by omega
    obtain ⟨d, hd_eq⟩ := dvd_step_of_sync hS₁_pos hS₁_le hS₂_pos hS₂_le hSum hSyncPref hSyncSuf
      hl_big hbound heq
    subst hd_eq
    have hd_ge : 2 ≤ d := by
      by_contra h
      have hd1 : d ≤ 1 := by omega
      have hmul : L * d ≤ L * 1 := Nat.mul_le_mul_left L hd1
      omega
    have hLd_ge : L ≤ L * d := Nat.le_mul_of_pos_right L (by omega)
    have hinj := wordBlock_injective_of_syncPref φ hS₁_pos hS₁_le hSyncPref
    have hmid_blk : ∀ j : ℕ, 1 ≤ j → j < d →
        ∀ (hk1 : k + j < w.length) (hk2 : k + d + j < w.length),
          w[k + j] = w[k + d + j] := by
      intro j hj1 hjd hk1 hk2
      apply hinj
      rw [← expandWord_block_slice φ w hk1, ← expandWord_block_slice φ w hk2]
      have hkj_ge : i ≤ L * (k + j) := by
        rw [hik, Nat.mul_add]
        have hLj : L ≤ L * j := Nat.le_mul_of_pos_right L (by omega)
        omega
      have hkj_le : L * (k + j) + L ≤ i + L * d := by
        have h1 : L * (k + j) + L = L * (k + (j + 1)) := by ring
        have h2 : L * (k + (j + 1)) ≤ L * (k + d) := Nat.mul_le_mul_left L (by omega)
        have h3 : L * (k + d) = L * k + L * d := Nat.mul_add L k d
        omega
      have h1 : List.take L
          ((((φ.expandWord w).drop i).take (L * d)).drop (L * (k + j) - i)) =
          ((φ.expandWord w).drop (L * (k + j))).take L := by
        rw [List.drop_take, List.take_take, List.drop_drop,
          Nat.min_eq_left (by omega), show i + (L * (k + j) - i) = L * (k + j) by omega]
      have h2 : List.take L
          ((((φ.expandWord w).drop (i + L * d)).take (L * d)).drop (L * (k + j) - i)) =
          ((φ.expandWord w).drop (L * (k + d + j))).take L := by
        have hsum_eq : i + L * d + (L * (k + j) - i) = L * (k + d + j) := by
          have hlin : i + L * d + (L * (k + j) - i) = L * (k + j) + L * d := by omega
          rw [hlin, Nat.mul_add L (k + d) j, Nat.mul_add L k d, Nat.mul_add L k j]
          omega
        rw [List.drop_take, List.take_take, List.drop_drop,
          Nat.min_eq_left (by omega), hsum_eq]
      rw [← h1, heq, h2]
    rcases eq_or_ne r 0 with hr0 | hr_pos
    · have hi_eq : i = L * k := by omega
      have hkd_lt : k + d < w.length := by
        refine (Nat.mul_lt_mul_left hL_pos).mp ?_
        rw [Nat.mul_add]
        omega
      have h0_blk : w[k] = w[k + d] := by
        apply hinj
        rw [← expandWord_block_slice φ w hk, ← expandWord_block_slice φ w hkd_lt]
        have h1 := congrArg (List.take L) heq
        rwa [List.take_take, List.take_take, Nat.min_eq_left hLd_ge, hi_eq,
          show L * k + L * d = L * (k + d) by ring] at h1
      have hsq_w : (w.drop k).take d ++ (w.drop k).take d <+: w.drop k := by
        refine ⟨w.drop (k + 2 * d), ?_⟩
        have hkd2 : k + 2 * d ≤ w.length :=
          Nat.le_of_mul_le_mul_left
            (by rw [Nat.mul_add, show L * (2 * d) = 2 * (L * d) by ring]; omega) hL_pos
        have heq_take : (w.drop k).take d = (w.drop (k + d)).take d := by
          refine List.ext_getElem (by simp; omega) fun j hj _ ↦ ?_
          rw [List.length_take, List.length_drop] at hj
          have hj_lt : j < d := by omega
          rw [List.getElem_take, List.getElem_drop, List.getElem_take, List.getElem_drop]
          rcases eq_or_ne j 0 with rfl | hj0
          · simpa using h0_blk
          · exact hmid_blk j (by omega) hj_lt (by omega) (by omega)
        exact drop_eq_take_append_take_drop w k d heq_take
      exact hw ((w.drop k).take d ++ (w.drop k).take d)
        (hsq_w.isInfix.trans (List.drop_suffix k w).isInfix)
        ⟨(w.drop k).take d, List.ne_nil_of_length_pos (by simp; omega), rfl⟩
    · have hk2d_lt : k + 2 * d < w.length := by
        refine (Nat.mul_lt_mul_left hL_pos).mp ?_
        rw [Nat.mul_add, show L * (2 * d) = 2 * (L * d) by ring]
        omega
      have hsuf_eq : (φ.wordBlock w[k]).drop r = (φ.wordBlock w[k + d]).drop r := by
        have h1 := congrArg (List.drop r) (expandWord_block_slice φ w hk)
        have h2 := congrArg (List.drop r) (expandWord_block_slice φ w (by omega : k + d < w.length))
        rw [List.drop_take, List.drop_drop, ← hik] at h1
        rw [List.drop_take, List.drop_drop,
          show L * (k + d) + r = i + L * d by rw [hik]; ring] at h2
        have htake : ((φ.expandWord w).drop i).take (L - r) =
            ((φ.expandWord w).drop (i + L * d)).take (L - r) := by
          have ht := congrArg (List.take (L - r)) heq
          rwa [List.take_take, List.take_take, Nat.min_eq_left (by omega)] at ht
        rw [← h1, htake, h2]
      have hpref_eq : (φ.wordBlock w[k + d]).take r = (φ.wordBlock w[k + 2 * d]).take r := by
        have h1 := slice_eq_block_take φ w (by omega : k + d < w.length) hr.le
        have h2 := slice_eq_block_take φ w hk2d_lt hr.le
        have hkd_ge : i ≤ L * (k + d) := by
          rw [hik, Nat.mul_add]
          omega
        have hkd_add : L * (k + d) + r = i + L * d := by rw [hik]; ring
        have hwin : ((φ.expandWord w).drop (L * (k + d))).take r =
            ((φ.expandWord w).drop (L * (k + 2 * d))).take r := by
          have hsub1 : (((φ.expandWord w).drop i).take (L * d)).drop (L * (k + d) - i) =
              ((φ.expandWord w).drop (L * (k + d))).take r := by
            rw [List.drop_take, List.drop_drop,
              show i + (L * (k + d) - i) = L * (k + d) by omega,
              show L * d - (L * (k + d) - i) = r by omega]
          have hsub2 : (((φ.expandWord w).drop (i + L * d)).take (L * d)).drop (L * (k + d) - i) =
              ((φ.expandWord w).drop (L * (k + 2 * d))).take r := by
            have h2eq : L * (k + d) - i + r = L * d := by omega
            have h3eq : i + L * d + (L * (k + d) - i) = L * (k + 2 * d) := by
              rw [Nat.mul_add L k (2 * d), Nat.mul_add L k d,
                show L * (2 * d) = 2 * (L * d) by ring]
              omega
            rw [List.drop_take, List.drop_drop, h3eq, show L * d - (L * (k + d) - i) = r by omega]
          have hd := congrArg (List.drop (L * (k + d) - i)) heq
          rwa [hsub1, hsub2] at hd
        rw [← h1, hwin, h2]
      by_cases hwk : w[k] = w[k + d]
      · have hsq_w : (w.drop k).take d ++ (w.drop k).take d <+: w.drop k := by
          refine ⟨w.drop (k + 2 * d), ?_⟩
          have heq_take : (w.drop k).take d = (w.drop (k + d)).take d := by
            refine List.ext_getElem (by simp; omega) fun j hj _ ↦ ?_
            rw [List.length_take, List.length_drop] at hj
            have hj_lt : j < d := by omega
            rw [List.getElem_take, List.getElem_drop, List.getElem_take, List.getElem_drop]
            rcases eq_or_ne j 0 with rfl | hj0
            · simpa using hwk
            · exact hmid_blk j (by omega) hj_lt (by omega) (by omega)
          exact drop_eq_take_append_take_drop w k d heq_take
        exact hw ((w.drop k).take d ++ (w.drop k).take d)
          (hsq_w.isInfix.trans (List.drop_suffix k w).isInfix)
          ⟨(w.drop k).take d, List.ne_nil_of_length_pos (by simp; omega), rfl⟩
      · by_cases hwkd : w[k + d] = w[k + 2 * d]
        · have hsq_w : (w.drop (k + 1)).take d ++ (w.drop (k + 1)).take d <+: w.drop (k + 1) := by
            refine ⟨w.drop (k + 1 + 2 * d), ?_⟩
            have heq_take : (w.drop (k + 1)).take d = (w.drop (k + 1 + d)).take d := by
              refine List.ext_getElem (by simp; omega) fun j hj _ ↦ ?_
              rw [List.length_take, List.length_drop] at hj
              have hj_lt : j < d := by omega
              rw [List.getElem_take, List.getElem_drop, List.getElem_take, List.getElem_drop]
              by_cases hj_last : j + 1 = d
              · have h1 : k + 1 + j = k + d := by omega
                have h2 : k + 1 + d + j = k + 2 * d := by omega
                simp only [h1, h2, hwkd]
              · have h1 : k + 1 + j = k + (j + 1) := by omega
                have h2 : k + 1 + d + j = k + d + (j + 1) := by omega
                simp only [h1, h2]
                exact hmid_blk (j + 1) (by omega) (by omega) (by omega) (by omega)
            exact drop_eq_take_append_take_drop w (k + 1) d heq_take
          exact hw ((w.drop (k + 1)).take d ++ (w.drop (k + 1)).take d)
            (hsq_w.isInfix.trans (List.drop_suffix (k + 1) w).isInfix)
            ⟨(w.drop (k + 1)).take d, List.ne_nil_of_length_pos (by simp; omega), rfl⟩
        · exact hSep w[k] w[k + d] w[k + 2 * d] hwk hwkd ⟨r, hr⟩
            (Nat.pos_of_ne_zero hr_pos) ⟨hsuf_eq, hpref_eq⟩

/-- For `2 ≤ L`, if `φ` is squarefree and prolongable at `a₀`, then its infinite fixed point
`φ.fixedPoint a₀` is squarefree (`List.IsSquarefreeInf`). -/
theorem isSquarefreeInf_fixedPoint (φ : UniformMorphism L α)
    [NeZero L] (hL : 2 ≤ L) {a₀ : α} (hprol : φ.IsProlongable a₀) (hsf : φ.IsSquarefree) :
    List.IsSquarefreeInf (φ.fixedPoint a₀) := by
  have hiter_sf : ∀ m : ℕ, (φ.iterWord a₀ m).IsSquarefreeWord := by
    intro m
    induction m with
    | zero => simpa using List.isSquarefreeWord_singleton a₀
    | succ m ih => rw [iterWord_succ]; exact hsf _ ih
  rw [List.isSquarefreeInf_iff_forall_infPrefix]
  intro n
  have hle : n ≤ L ^ n := (Nat.lt_pow_self (by omega : 1 < L)).le
  have hpref : List.infPrefix (φ.fixedPoint a₀) (L ^ n) = φ.iterWord a₀ n := by
    rw [hprol.iterWord_eq_map_range hL n]
    refine List.ext_getElem (by simp) fun i hi _ ↦ by simp
  exact (hiter_sf n).of_prefix (hpref ▸ List.infPrefix_prefix_of_le hle)

end SynchronizingSquarefree

end TauCeti.UniformMorphism

namespace FreeMonoid

section LeechMorphism

private abbrev leechBlock (a : Fin 3) : List (Fin 3) :=
  ([0, 1, 2, 1, 0, 2, 1, 2, 0, 1, 2, 1, 0] : List (Fin 3)).map (· + a)

/-- **Leech's `13`-uniform morphism** (1957) over `Fin 3`:
- `0 ↦ 0121021201210`
- `1 ↦ 1202102012021`
- `2 ↦ 2010210120102` -/
@[expose]
def leechMorphism : TauCeti.UniformMorphism 13 (Fin 3) where
  block a d := ([0, 1, 2, 1, 0, 2, 1, 2, 0, 1, 2, 1, 0] : List (Fin 3))[d.val] + a

lemma leechMorphism_def :
    leechMorphism =
      ⟨fun a d ↦ ([0, 1, 2, 1, 0, 2, 1, 2, 0, 1, 2, 1, 0] : List (Fin 3))[d.val] + a⟩ :=
  rfl

/-- Explicit single-letter block formula for `leechMorphism`. -/
@[simp, grind =]
lemma wordBlock_leechMorphism (a : Fin 3) :
    leechMorphism.wordBlock a =
      ([0, 1, 2, 1, 0, 2, 1, 2, 0, 1, 2, 1, 0] : List (Fin 3)).map (· + a) := by
  refine List.ext_getElem (by simp) fun i hi _ ↦ ?_
  simp only [leechMorphism, TauCeti.UniformMorphism.getElem_wordBlock, List.getElem_map]

/-- Leech's morphism is prolongable at `0 : Fin 3`. -/
lemma isProlongable_leechMorphism : leechMorphism.IsProlongable 0 := by
  rw [TauCeti.UniformMorphism.isProlongable_iff]
  simp [leechMorphism]

private lemma leech_sync_pref_aux :
    ∀ a b c : Fin 3, ∀ off : Fin 13,
      ((leechBlock a ++ leechBlock b).drop off.val).take 7 = (leechBlock c).take 7 →
        off.val = 0 ∧ a = c := by
  decide

private lemma leech_sync_pref :
    ∀ a b c : Fin 3, ∀ off : Fin 13,
      ((leechMorphism.wordBlock a ++ leechMorphism.wordBlock b).drop off.val).take 7 =
        (leechMorphism.wordBlock c).take 7 → off.val = 0 ∧ a = c := by
  intro a b c off
  rw [wordBlock_leechMorphism a, wordBlock_leechMorphism b, wordBlock_leechMorphism c]
  exact leech_sync_pref_aux a b c off

private lemma leech_sync_suf_aux :
    ∀ a b c : Fin 3, ∀ off : Fin 13,
      ((leechBlock a ++ leechBlock b).drop (off.val + 1)).take 7 =
        (leechBlock c).drop (13 - 7) → off.val + 1 = 13 - 7 ∧ a = c := by
  decide

private lemma leech_sync_suf :
    ∀ a b c : Fin 3, ∀ off : Fin 13,
      ((leechMorphism.wordBlock a ++ leechMorphism.wordBlock b).drop (off.val + 1)).take 7 =
        (leechMorphism.wordBlock c).drop (13 - 7) → off.val + 1 = 13 - 7 ∧ a = c := by
  intro a b c off
  rw [wordBlock_leechMorphism a, wordBlock_leechMorphism b, wordBlock_leechMorphism c]
  exact leech_sync_suf_aux a b c off

private lemma leech_sep_aux :
    ∀ a b c : Fin 3, a ≠ b → b ≠ c → ∀ r : Fin 13, 0 < r.val →
      ¬ ((leechBlock a).drop r.val = (leechBlock b).drop r.val ∧
          (leechBlock b).take r.val = (leechBlock c).take r.val) := by
  decide

private lemma leech_sep :
    ∀ a b c : Fin 3, a ≠ b → b ≠ c → ∀ r : Fin 13, 0 < r.val →
      ¬ ((leechMorphism.wordBlock a).drop r.val = (leechMorphism.wordBlock b).drop r.val ∧
          (leechMorphism.wordBlock b).take r.val = (leechMorphism.wordBlock c).take r.val) := by
  intro a b c hab hbc r hr
  rw [wordBlock_leechMorphism a, wordBlock_leechMorphism b, wordBlock_leechMorphism c]
  exact leech_sep_aux a b c hab hbc r hr

private lemma leech_sf3_1 :
    ∀ a : Fin 3, List.isSquarefreeFast (leechBlock a) = true := by
  decide

private lemma leech_sf3_2 :
    ∀ a b : Fin 3, a ≠ b →
      List.isSquarefreeFast (leechBlock a ++ leechBlock b) = true := by
  decide

private lemma leech_sf3_3 :
    ∀ a b c : Fin 3, a ≠ b → b ≠ c →
      List.isSquarefreeFast (leechBlock a ++ leechBlock b ++ leechBlock c) = true := by
  decide

private lemma leech_sf3 :
    ∀ u : List (Fin 3), u.length ≤ 3 → u.IsSquarefreeWord →
      (leechMorphism.expandWord u).IsSquarefreeWord := by
  intro u hlen hu
  rcases u with _ | ⟨a, _ | ⟨b, _ | ⟨c, rest⟩⟩⟩
  · simp
  · have h1 := (List.isSquarefreeFast_eq_true_iff _).mp (leech_sf3_1 a)
    rw [TauCeti.UniformMorphism.expandWord_singleton, wordBlock_leechMorphism]
    exact h1
  · have hab : a ≠ b := by
      rintro rfl
      exact hu [a, a] ⟨[], [], rfl⟩ ⟨[a], by simp, rfl⟩
    have h2 := (List.isSquarefreeFast_eq_true_iff _).mp (leech_sf3_2 a b hab)
    rw [TauCeti.UniformMorphism.expandWord_cons, TauCeti.UniformMorphism.expandWord_singleton,
      wordBlock_leechMorphism, wordBlock_leechMorphism]
    exact h2
  · rcases rest with _ | ⟨_, _⟩
    · have hab : a ≠ b := by
        rintro rfl
        exact hu [a, a] ⟨[], [c], rfl⟩ ⟨[a], by simp, rfl⟩
      have hbc : b ≠ c := by
        rintro rfl
        exact hu [b, b] ⟨[a], [], rfl⟩ ⟨[b], by simp, rfl⟩
      have h3 := (List.isSquarefreeFast_eq_true_iff _).mp (leech_sf3_3 a b c hab hbc)
      rw [TauCeti.UniformMorphism.expandWord_cons, TauCeti.UniformMorphism.expandWord_cons,
        TauCeti.UniformMorphism.expandWord_singleton, wordBlock_leechMorphism,
        wordBlock_leechMorphism, wordBlock_leechMorphism, ← List.append_assoc]
      exact h3
    · simp at hlen
      omega

/-- **Leech's theorem (1957)**: `leechMorphism` is a squarefree `13`-uniform morphism on `Fin 3`. -/
theorem isSquarefree_leechMorphism : leechMorphism.IsSquarefree :=
  TauCeti.UniformMorphism.isSquarefree_of_synchronizing leechMorphism (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) leech_sync_pref leech_sync_suf leech_sep
    leech_sf3

/-- The infinite fixed point `leechMorphism.fixedPoint 0` is a squarefree ternary infinite word. -/
theorem isSquarefreeInf_fixedPoint_leechMorphism :
    List.IsSquarefreeInf (leechMorphism.fixedPoint 0) :=
  TauCeti.UniformMorphism.isSquarefreeInf_fixedPoint leechMorphism (by decide)
    isProlongable_leechMorphism isSquarefree_leechMorphism

end LeechMorphism

end FreeMonoid
