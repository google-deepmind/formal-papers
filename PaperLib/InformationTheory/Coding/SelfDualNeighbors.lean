module

public import PaperLib.InformationTheory.Coding.DivisibleCode
public import TauCeti.InformationTheory.Coding.Binary.Basic
public import TauCeti.InformationTheory.Coding.Binary.TypeII
public import TauCeti.InformationTheory.Coding.EuclideanDual
public import TauCeti.InformationTheory.Coding.MinimumDistance.Basic

import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.Tactic.FinCases
import TauCeti.InformationTheory.Coding.Elementary.Basic
import TauCeti.InformationTheory.Coding.Equivalence
import TauCeti.InformationTheory.Coding.GeneratorParityCheck
import TauCeti.InformationTheory.Coding.Matrix

/-!
# Neighbors of Binary Type I Self-Dual Codes

This module develops coding-theoretic foundations for singly-even binary words, Type I self-dual
binary linear codes, self-dual neighbors, four-coset decompositions of the dual of the maximal
doubly-even subcode, and the Brualdi–Pless neighbor existence and weight-bound theorems on
canonical `TauCeti` and `PaperLib` carriers.

## Main declarations

* `Coding.IsSinglyEvenWord`, `Coding.IsDoublyEvenWord`, `Coding.IsTypeI`,
  `Coding.isTypeI_iff_exists_isSinglyEvenWord`, `Coding.isTypeI_or_isTypeII_of_isSelfDual`,
  `Coding.isTypeI_iff_of_isPermutationEquivalent`: word parity predicates, binary Type I codes,
  and invariance under permutation equivalence.
* `Coding.one_mem_doublyEvenSubcode_of_four_dvd`,
  `Coding.not_one_mem_doublyEvenSubcode_of_mod_four_eq_two`,
  `Coding.finrank_doublyEvenSubcode_add_one_of_isTypeI`,
  `Coding.doublyEvenSubcode_lt_of_isTypeI`, `Coding.four_le_card_of_isTypeI_of_four_dvd`:
  codimension-one structure of the maximal doubly-even subcode of a Type I code.
* `Coding.AreNeighbors`, `Coding.not_exists_areNeighbors_of_card_eq_two`,
  `Coding.neighborSubcode`, `Coding.finrank_neighborSubcode_of_not_mem`:
  self-dual neighbor relation, length-two impossibility, and neighbor extension subcodes.
* `Coding.mem_euclideanDual_cases`, `Coding.areNeighbors_neighborSubcode_of_one_mem`,
  `Coding.isDoublyEven_neighborSubcode_iff`,
  `Coding.exists_two_neighbors_sharing_doublyEvenSubcode_of_four_dvd`,
  `Coding.exists_two_doublyEven_or_singlyEven_neighbors_of_four_le`,
  `Coding.odd_hammingNorm_and_not_isSelfDual_neighborSubcode_of_mod_four_eq_two`,
  `Coding.hammingNorm_bounds_of_mem_dual_inf_of_isSinglyEvenWord`,
  `Coding.hammingNorm_bounds_of_mem_dual_doublyEvenSubcode_of_isSinglyEvenWord`:
  four-coset decomposition and the Brualdi–Pless neighbor existence and weight-bound theorems.
* `Coding.exists_isTypeI_and_isTypeII_areNeighbors`,
  `Coding.exists_isTypeI_not_exists_areNeighbors`:
  non-vacuity witnesses at length `8` and sharpness witness at length `2`.

## References

* Carolin Hannusch, Roland S. Major, *The search of Type I codes*, arXiv:2110.09244 (2021)
  (source licensed under CC BY 4.0).
-/

public section

namespace Coding

open TauCeti (LinearCode)

section WordParityAndTypeI

private lemma zmod2_eq_zero_or_one (a : ZMod 2) : a = 0 ∨ a = 1 :=
  (by decide : ∀ x : ZMod 2, x = 0 ∨ x = 1) a

private lemma zmod2_add_eq_zero_iff (a b : ZMod 2) : a + b = 0 ↔ a = b :=
  (by decide : ∀ x y : ZMod 2, x + y = 0 ↔ x = y) a b

section WordParity

variable {ι : Type*} [Fintype ι]

/-- A binary word is *singly even* when its Hamming weight is even and not divisible by `4`. -/
def IsSinglyEvenWord (x : ι → ZMod 2) : Prop :=
  Even (hammingNorm x) ∧ ¬ 4 ∣ hammingNorm x

/-- Definitional expansion of `IsSinglyEvenWord`. -/
theorem isSinglyEvenWord_def (x : ι → ZMod 2) :
    IsSinglyEvenWord x = (Even (hammingNorm x) ∧ ¬ 4 ∣ hammingNorm x) := by
  rfl

/-- Characterization of `IsSinglyEvenWord`. -/
@[simp, grind =]
theorem isSinglyEvenWord_iff {x : ι → ZMod 2} :
    IsSinglyEvenWord x ↔ Even (hammingNorm x) ∧ ¬ 4 ∣ hammingNorm x := by
  rfl

/-- Decidability of `IsSinglyEvenWord`. -/
instance instDecidablePredIsSinglyEvenWord : DecidablePred (IsSinglyEvenWord (ι := ι)) :=
  fun x ↦ decidable_of_iff (2 ∣ hammingNorm x ∧ ¬ 4 ∣ hammingNorm x)
    (by simp [isSinglyEvenWord_iff, even_iff_two_dvd])

/-- A singly-even binary word has even Hamming weight. -/
theorem IsSinglyEvenWord.even {x : ι → ZMod 2} (hx : IsSinglyEvenWord x) :
    Even (hammingNorm x) :=
  (isSinglyEvenWord_iff.mp hx).1

/-- The Hamming weight of a singly-even binary word is not divisible by `4`. -/
theorem IsSinglyEvenWord.not_four_dvd {x : ι → ZMod 2} (hx : IsSinglyEvenWord x) :
    ¬ 4 ∣ hammingNorm x :=
  (isSinglyEvenWord_iff.mp hx).2

/-- A singly-even binary word is nonzero. -/
theorem IsSinglyEvenWord.ne_zero {x : ι → ZMod 2} (hx : IsSinglyEvenWord x) : x ≠ 0 := by
  intro h0
  apply hx.not_four_dvd
  rw [h0, hammingNorm_zero]
  exact dvd_zero 4

/-- A binary word is singly even if and only if its Hamming weight is `2` modulo `4`. -/
theorem isSinglyEvenWord_iff_mod_four_eq_two {x : ι → ZMod 2} :
    IsSinglyEvenWord x ↔ hammingNorm x % 4 = 2 := by
  rw [isSinglyEvenWord_iff, even_iff_two_dvd]
  omega

/-- A binary word is *doubly even* when its Hamming weight is divisible by `4`. -/
def IsDoublyEvenWord (x : ι → ZMod 2) : Prop :=
  4 ∣ hammingNorm x

/-- Definitional expansion of `IsDoublyEvenWord`. -/
theorem isDoublyEvenWord_def (x : ι → ZMod 2) :
    IsDoublyEvenWord x = (4 ∣ hammingNorm x) := by
  rfl

/-- Characterization of `IsDoublyEvenWord`. -/
@[simp, grind =]
theorem isDoublyEvenWord_iff {x : ι → ZMod 2} :
    IsDoublyEvenWord x ↔ 4 ∣ hammingNorm x := by
  rfl

/-- Decidability of `IsDoublyEvenWord`. -/
instance instDecidablePredIsDoublyEvenWord : DecidablePred (IsDoublyEvenWord (ι := ι)) :=
  fun x ↦ decidable_of_iff (4 ∣ hammingNorm x) isDoublyEvenWord_iff.symm

/-- A doubly-even binary word has even Hamming weight. -/
theorem IsDoublyEvenWord.even {x : ι → ZMod 2} (hx : IsDoublyEvenWord x) :
    Even (hammingNorm x) :=
  even_iff_two_dvd.mpr (dvd_trans (by decide : 2 ∣ 4) (isDoublyEvenWord_iff.mp hx))

/-- The zero binary word is doubly even. -/
theorem isDoublyEvenWord_zero : IsDoublyEvenWord (0 : ι → ZMod 2) := by
  rw [isDoublyEvenWord_iff, hammingNorm_zero]
  exact dvd_zero 4

/-- Among even-weight binary words, being singly even is the negation of being doubly even. -/
theorem isSinglyEvenWord_iff_not_isDoublyEvenWord_of_even {x : ι → ZMod 2}
    (hx : Even (hammingNorm x)) : IsSinglyEvenWord x ↔ ¬ IsDoublyEvenWord x := by
  simp [hx]

/-- Among even-weight binary words, being doubly even is the negation of being singly even. -/
theorem isDoublyEvenWord_iff_not_isSinglyEvenWord_of_even {x : ι → ZMod 2}
    (hx : Even (hammingNorm x)) : IsDoublyEvenWord x ↔ ¬ IsSinglyEvenWord x := by
  simp [hx]

/-- Adding the all-ones word complements the support of a binary word, so the weights of
`x + 1` and `x` sum to the code length. -/
theorem hammingNorm_add_one_add_hammingNorm (x : ι → ZMod 2) :
    hammingNorm (x + 1) + hammingNorm x = Fintype.card ι := by
  classical
  have hdisj : Disjoint (Finset.univ.filter fun i : ι ↦ (x + 1) i ≠ 0)
      (Finset.univ.filter fun i : ι ↦ x i ≠ 0) := by
    rw [Finset.disjoint_left]
    intro i hi1 hi2
    simp only [Finset.mem_filter, Finset.mem_univ, Pi.add_apply, Pi.one_apply,
      true_and] at hi1 hi2
    rcases zmod2_eq_zero_or_one (x i) with h | h
    · exact hi2 h
    · rw [h] at hi1
      exact hi1 (by decide)
  have hunion : (Finset.univ.filter fun i : ι ↦ (x + 1) i ≠ 0) ∪
      (Finset.univ.filter fun i : ι ↦ x i ≠ 0) = Finset.univ := by
    ext i
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, Pi.add_apply, Pi.one_apply,
      true_and, iff_true]
    rcases zmod2_eq_zero_or_one (x i) with h | h
    · left; rw [h]; decide
    · right; rw [h]; decide
  rw [hammingNorm, hammingNorm, ← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_univ]

end WordParity

section TypeICodes

variable {ι κ : Type*} [Fintype ι] [Fintype κ]

/-- A binary linear code is *Type I* when it is Euclidean self-dual and not doubly even. -/
def IsTypeI (C : LinearCode (ZMod 2) ι) : Prop :=
  C.IsSelfDual ∧ ¬ TauCeti.BinaryCode.IsDoublyEven C

/-- Definitional expansion of `IsTypeI`. -/
theorem isTypeI_def (C : LinearCode (ZMod 2) ι) :
    IsTypeI C = (C.IsSelfDual ∧ ¬ TauCeti.BinaryCode.IsDoublyEven C) := by
  rfl

/-- Characterization of `IsTypeI`. -/
@[simp, grind =]
theorem isTypeI_iff {C : LinearCode (ZMod 2) ι} :
    IsTypeI C ↔ C.IsSelfDual ∧ ¬ TauCeti.BinaryCode.IsDoublyEven C := by
  rfl

/-- Every Type I binary code is Euclidean self-dual. -/
theorem IsTypeI.isSelfDual {C : LinearCode (ZMod 2) ι} (hC : IsTypeI C) : C.IsSelfDual :=
  (isTypeI_iff.mp hC).1

/-- No Type I binary code is doubly even. -/
theorem IsTypeI.not_isDoublyEven {C : LinearCode (ZMod 2) ι} (hC : IsTypeI C) :
    ¬ TauCeti.BinaryCode.IsDoublyEven C :=
  (isTypeI_iff.mp hC).2

/-- Every Type I binary code is self-orthogonal. -/
theorem IsTypeI.isSelfOrthogonal {C : LinearCode (ZMod 2) ι} (hC : IsTypeI C) :
    C.IsSelfOrthogonal :=
  hC.isSelfDual.isSelfOrthogonal

/-- Every Type I binary code is even. -/
theorem IsTypeI.isEven {C : LinearCode (ZMod 2) ι} (hC : IsTypeI C) :
    TauCeti.BinaryCode.IsEven C :=
  TauCeti.BinaryCode.isEven_of_isSelfOrthogonal hC.isSelfOrthogonal

/-- Every Type I binary code contains the all-ones word. -/
theorem IsTypeI.one_mem {C : LinearCode (ZMod 2) ι} (hC : IsTypeI C) :
    (1 : ι → ZMod 2) ∈ C :=
  TauCeti.BinaryCode.one_mem_of_isSelfDual hC.isSelfDual

/-- A binary code is Type I if and only if it is self-dual and contains a singly-even codeword. -/
theorem isTypeI_iff_exists_isSinglyEvenWord {C : LinearCode (ZMod 2) ι} :
    IsTypeI C ↔ C.IsSelfDual ∧ ∃ x ∈ C, IsSinglyEvenWord x := by
  constructor
  · intro hC
    refine ⟨hC.isSelfDual, ?_⟩
    have hnot := hC.not_isDoublyEven
    rw [TauCeti.BinaryCode.isDoublyEven_iff] at hnot
    push Not at hnot
    obtain ⟨x, hx, hx4⟩ := hnot
    exact ⟨x, hx, TauCeti.BinaryCode.isEven_iff.mp hC.isEven x hx, hx4⟩
  · rintro ⟨hsd, x, hx, hxse⟩
    rw [isTypeI_iff]
    refine ⟨hsd, fun hde ↦ hxse.not_four_dvd (TauCeti.BinaryCode.isDoublyEven_iff.mp hde x hx)⟩

/-- Every Type I binary code contains a singly-even codeword. -/
theorem IsTypeI.exists_isSinglyEvenWord {C : LinearCode (ZMod 2) ι} (hC : IsTypeI C) :
    ∃ x ∈ C, IsSinglyEvenWord x :=
  (isTypeI_iff_exists_isSinglyEvenWord.mp hC).2

/-- Every Euclidean self-dual binary code is either Type I or Type II. -/
theorem isTypeI_or_isTypeII_of_isSelfDual {C : LinearCode (ZMod 2) ι} (hC : C.IsSelfDual) :
    IsTypeI C ∨ TauCeti.BinaryCode.IsTypeII C := by
  by_cases hde : TauCeti.BinaryCode.IsDoublyEven C
  · exact Or.inr (hde.isTypeII hC)
  · exact Or.inl (isTypeI_iff.mpr ⟨hC, hde⟩)

/-- No binary linear code is simultaneously Type I and Type II. -/
theorem not_isTypeI_and_isTypeII (C : LinearCode (ZMod 2) ι) :
    ¬ (IsTypeI C ∧ TauCeti.BinaryCode.IsTypeII C) := by
  rintro ⟨hI, hII⟩
  exact hI.not_isDoublyEven hII.isDoublyEven

/-- The Type I property of binary codes is invariant under permutation equivalence. -/
theorem isTypeI_iff_of_isPermutationEquivalent {C : LinearCode (ZMod 2) ι}
    {D : LinearCode (ZMod 2) κ} (h : TauCeti.IsPermutationEquivalent C D) :
    IsTypeI C ↔ IsTypeI D := by
  rw [isTypeI_iff, isTypeI_iff]
  exact and_congr h.isSelfDual_iff
    (not_congr (TauCeti.BinaryCode.isDoublyEven_iff_of_isPermutationEquivalent h))

end TypeICodes

end WordParityAndTypeI

section DoublyEvenSubcode

variable {ι : Type*} [Fintype ι]

/-- When `4` divides the code length, the all-ones word belongs to the maximal doubly-even
subcode of any self-dual binary code. -/
theorem one_mem_doublyEvenSubcode_of_four_dvd {C : LinearCode (ZMod 2) ι}
    (hC : C.IsSelfDual) (hn : 4 ∣ Fintype.card ι) :
    (1 : ι → ZMod 2) ∈ TauCeti.BinaryCode.doublyEvenSubcode C hC.isSelfOrthogonal := by
  rw [TauCeti.BinaryCode.mem_doublyEvenSubcode]
  refine ⟨TauCeti.BinaryCode.one_mem_of_isSelfDual hC, ?_⟩
  have h1 : (1 : ι → ZMod 2) = Function.const ι (1 : ZMod 2) := rfl
  rw [h1, TauCeti.hammingNorm_const]
  simpa using hn

/-- When the code length is congruent to `2` modulo `4`, the all-ones word does not belong to the
maximal doubly-even subcode of any self-dual binary code. -/
theorem not_one_mem_doublyEvenSubcode_of_mod_four_eq_two {C : LinearCode (ZMod 2) ι}
    (hC : C.IsSelfDual) (hn : Fintype.card ι % 4 = 2) :
    (1 : ι → ZMod 2) ∉ TauCeti.BinaryCode.doublyEvenSubcode C hC.isSelfOrthogonal := by
  rw [TauCeti.BinaryCode.mem_doublyEvenSubcode]
  rintro ⟨_, h4⟩
  have hwt : hammingNorm (1 : ι → ZMod 2) = Fintype.card ι := by
    have h1 : (1 : ι → ZMod 2) = Function.const ι (1 : ZMod 2) := rfl
    rw [h1, TauCeti.hammingNorm_const]
    simp
  rw [hwt] at h4
  omega

/-- The maximal doubly-even subcode of a Type I binary code has codimension `1`. -/
theorem finrank_doublyEvenSubcode_add_one_of_isTypeI {C : LinearCode (ZMod 2) ι}
    (hC : IsTypeI C) :
    Module.finrank (ZMod 2) (TauCeti.BinaryCode.doublyEvenSubcode C hC.isSelfOrthogonal) + 1 =
      Module.finrank (ZMod 2) C := by
  rcases TauCeti.BinaryCode.finrank_doublyEvenSubcode C hC.isSelfOrthogonal with heq | hcodim
  · exfalso
    have hsub : TauCeti.BinaryCode.doublyEvenSubcode C hC.isSelfOrthogonal = C :=
      Submodule.eq_of_le_of_finrank_eq
        (TauCeti.BinaryCode.doublyEvenSubcode_le C hC.isSelfOrthogonal) heq
    apply hC.not_isDoublyEven
    rw [← hsub]
    exact TauCeti.BinaryCode.isDoublyEven_doublyEvenSubcode C hC.isSelfOrthogonal
  · exact hcodim

/-- The maximal doubly-even subcode of a Type I binary code is strictly contained in the code. -/
theorem doublyEvenSubcode_lt_of_isTypeI {C : LinearCode (ZMod 2) ι} (hC : IsTypeI C) :
    TauCeti.BinaryCode.doublyEvenSubcode C hC.isSelfOrthogonal < C := by
  rw [lt_iff_le_and_ne]
  refine ⟨TauCeti.BinaryCode.doublyEvenSubcode_le C hC.isSelfOrthogonal, ?_⟩
  intro heq
  have hdim := finrank_doublyEvenSubcode_add_one_of_isTypeI hC
  rw [heq] at hdim
  omega

/-- Every Type I binary code of length divisible by `4` has length at least `4`. -/
theorem four_le_card_of_isTypeI_of_four_dvd {C : LinearCode (ZMod 2) ι} (hC : IsTypeI C)
    (hn : 4 ∣ Fintype.card ι) : 4 ≤ Fintype.card ι := by
  obtain ⟨x, _, hxse⟩ := hC.exists_isSinglyEvenWord
  have hx0 : x ≠ 0 := hxse.ne_zero
  have hcard_pos : 0 < Fintype.card ι := by
    by_contra h0
    have : IsEmpty ι := Fintype.card_eq_zero_iff.mp (by omega)
    exact hx0 (Subsingleton.elim _ _)
  obtain ⟨q, hq⟩ := hn
  omega

/-- Every Type I binary code of length divisible by `4` has dimension at least `2`. -/
theorem two_le_finrank_of_isTypeI_of_four_dvd {C : LinearCode (ZMod 2) ι} (hC : IsTypeI C)
    (hn : 4 ∣ Fintype.card ι) : 2 ≤ Module.finrank (ZMod 2) C := by
  have hcard := four_le_card_of_isTypeI_of_four_dvd hC hn
  have hdim := hC.isSelfDual.two_mul_finrank_eq_card
  omega

end DoublyEvenSubcode

section NeighborsAndNeighborSubcode

section ZMod2Helpers

variable {ι : Type*}

private lemma zmod2_fun_add_add_cancel (a b : ι → ZMod 2) : a + b + b = a :=
  funext fun i ↦ (by decide : ∀ u v : ZMod 2, u + v + v = u) (a i) (b i)

private lemma zmod2_fun_add_left_cancel (a b : ι → ZMod 2) : a + (a + b) = b :=
  funext fun i ↦ (by decide : ∀ u v : ZMod 2, u + (u + v) = v) (a i) (b i)

private lemma zmod2_fun_cancel_three (a b c : ι → ZMod 2) :
    (a + b) + (a + (b + c)) = c :=
  funext fun i ↦
    (by decide : ∀ u v w : ZMod 2, (u + v) + (u + (v + w)) = w) (a i) (b i) (c i)

end ZMod2Helpers

section NeighborRelation

variable {ι : Type*} [Fintype ι]

/-- Two binary linear codes `C₁` and `C₂` of length `n` are *self-dual neighbors* when both are
Euclidean self-dual and `dim (C₁ ⊓ C₂) + 1 = n / 2`. -/
def AreNeighbors (C₁ C₂ : LinearCode (ZMod 2) ι) : Prop :=
  C₁.IsSelfDual ∧ C₂.IsSelfDual ∧
    Module.finrank (ZMod 2) ↥(C₁ ⊓ C₂) + 1 = Fintype.card ι / 2

/-- Definitional expansion of `AreNeighbors`. -/
theorem areNeighbors_def (C₁ C₂ : LinearCode (ZMod 2) ι) :
    AreNeighbors C₁ C₂ =
      (C₁.IsSelfDual ∧ C₂.IsSelfDual ∧
        Module.finrank (ZMod 2) ↥(C₁ ⊓ C₂) + 1 = Fintype.card ι / 2) := by
  rfl

/-- Characterization of `AreNeighbors`. -/
@[simp, grind =]
theorem areNeighbors_iff {C₁ C₂ : LinearCode (ZMod 2) ι} :
    AreNeighbors C₁ C₂ ↔
      C₁.IsSelfDual ∧ C₂.IsSelfDual ∧
        Module.finrank (ZMod 2) ↥(C₁ ⊓ C₂) + 1 = Fintype.card ι / 2 := by
  rfl

/-- The left code in a neighbor pair is Euclidean self-dual. -/
theorem AreNeighbors.isSelfDual_left {C₁ C₂ : LinearCode (ZMod 2) ι}
    (h : AreNeighbors C₁ C₂) : C₁.IsSelfDual :=
  (areNeighbors_iff.mp h).1

/-- The right code in a neighbor pair is Euclidean self-dual. -/
theorem AreNeighbors.isSelfDual_right {C₁ C₂ : LinearCode (ZMod 2) ι}
    (h : AreNeighbors C₁ C₂) : C₂.IsSelfDual :=
  (areNeighbors_iff.mp h).2.1

/-- The intersection of two self-dual neighbors has dimension `n / 2 - 1`. -/
theorem AreNeighbors.finrank_inf_add_one {C₁ C₂ : LinearCode (ZMod 2) ι}
    (h : AreNeighbors C₁ C₂) :
    Module.finrank (ZMod 2) ↥(C₁ ⊓ C₂) + 1 = Fintype.card ι / 2 :=
  (areNeighbors_iff.mp h).2.2

/-- Symmetry of the self-dual neighbor relation. -/
theorem AreNeighbors.symm {C₁ C₂ : LinearCode (ZMod 2) ι} (h : AreNeighbors C₁ C₂) :
    AreNeighbors C₂ C₁ := by
  rw [areNeighbors_iff, inf_comm]
  exact ⟨h.isSelfDual_right, h.isSelfDual_left, h.finrank_inf_add_one⟩

/-- The self-dual neighbor relation is symmetric. -/
theorem areNeighbors_comm {C₁ C₂ : LinearCode (ZMod 2) ι} :
    AreNeighbors C₁ C₂ ↔ AreNeighbors C₂ C₁ :=
  ⟨AreNeighbors.symm, AreNeighbors.symm⟩

/-- The intersection of two self-dual neighbors has codimension `1` in the left code. -/
theorem AreNeighbors.finrank_inf_add_one_eq_finrank_left {C₁ C₂ : LinearCode (ZMod 2) ι}
    (h : AreNeighbors C₁ C₂) :
    Module.finrank (ZMod 2) ↥(C₁ ⊓ C₂) + 1 = Module.finrank (ZMod 2) C₁ := by
  have h1 := h.finrank_inf_add_one
  have h2 := h.isSelfDual_left.two_mul_finrank_eq_card
  omega

/-- The intersection of two self-dual neighbors has codimension `1` in the right code. -/
theorem AreNeighbors.finrank_inf_add_one_eq_finrank_right {C₁ C₂ : LinearCode (ZMod 2) ι}
    (h : AreNeighbors C₁ C₂) :
    Module.finrank (ZMod 2) ↥(C₁ ⊓ C₂) + 1 = Module.finrank (ZMod 2) C₂ := by
  have h1 := h.finrank_inf_add_one
  have h2 := h.isSelfDual_right.two_mul_finrank_eq_card
  omega

/-- Two self-dual neighbors are distinct. -/
theorem AreNeighbors.ne {C₁ C₂ : LinearCode (ZMod 2) ι} (h : AreNeighbors C₁ C₂) :
    C₁ ≠ C₂ := by
  intro heq
  have hdim := h.finrank_inf_add_one_eq_finrank_left
  rw [heq, inf_idem] at hdim
  omega

/-- The all-ones word belongs to the intersection of any two self-dual neighbors. -/
theorem AreNeighbors.one_mem_inf {C₁ C₂ : LinearCode (ZMod 2) ι} (h : AreNeighbors C₁ C₂) :
    (1 : ι → ZMod 2) ∈ C₁ ⊓ C₂ :=
  ⟨TauCeti.BinaryCode.one_mem_of_isSelfDual h.isSelfDual_left,
   TauCeti.BinaryCode.one_mem_of_isSelfDual h.isSelfDual_right⟩

/-- Any coordinate type admitting self-dual neighbors has cardinality at least `2`. -/
theorem AreNeighbors.two_le_card {C₁ C₂ : LinearCode (ZMod 2) ι} (h : AreNeighbors C₁ C₂) :
    2 ≤ Fintype.card ι := by
  have hdim := h.finrank_inf_add_one
  omega

/-- A binary self-dual code of length `2` has no self-dual neighbors. -/
theorem not_exists_areNeighbors_of_card_eq_two {C : LinearCode (ZMod 2) ι}
    (hcard : Fintype.card ι = 2) : ¬ ∃ C', AreNeighbors C C' := by
  rintro ⟨C', hN⟩
  have hdim : Module.finrank (ZMod 2) ↥(C ⊓ C') = 0 := by
    have h1 := hN.finrank_inf_add_one
    rw [hcard] at h1
    omega
  have hbot : C ⊓ C' = ⊥ := Submodule.finrank_eq_zero.mp hdim
  have h1 : (1 : ι → ZMod 2) ∈ C ⊓ C' := hN.one_mem_inf
  rw [hbot, Submodule.mem_bot] at h1
  obtain ⟨i⟩ := Fintype.card_pos_iff.mp (by omega : 0 < Fintype.card ι)
  have hi := congrFun h1 i
  exact (by decide : (1 : ZMod 2) ≠ 0) hi

end NeighborRelation

section NeighborSubcode

section BasicNeighborSubcode

variable {ι : Type*}

/-- Extension of a subcode `C₀` by a binary word `x`: `C₀ ⊔ span {x}`. -/
def neighborSubcode (C₀ : LinearCode (ZMod 2) ι) (x : ι → ZMod 2) :
    LinearCode (ZMod 2) ι :=
  C₀ ⊔ Submodule.span (ZMod 2) {x}

/-- Definitional expansion of `neighborSubcode`. -/
theorem neighborSubcode_def (C₀ : LinearCode (ZMod 2) ι) (x : ι → ZMod 2) :
    neighborSubcode C₀ x = C₀ ⊔ Submodule.span (ZMod 2) {x} := by
  rfl

/-- Every subcode `C₀` is contained in `neighborSubcode C₀ x`. -/
theorem le_neighborSubcode (C₀ : LinearCode (ZMod 2) ι) (x : ι → ZMod 2) :
    C₀ ≤ neighborSubcode C₀ x := by
  rw [neighborSubcode_def]
  exact le_sup_left

/-- The extending word `x` belongs to `neighborSubcode C₀ x`. -/
theorem mem_neighborSubcode_self (C₀ : LinearCode (ZMod 2) ι) (x : ι → ZMod 2) :
    x ∈ neighborSubcode C₀ x := by
  rw [neighborSubcode_def]
  exact Submodule.mem_sup_right (Submodule.mem_span_singleton_self x)

/-- Membership in `neighborSubcode C₀ x`. -/
@[simp, grind =]
theorem mem_neighborSubcode {C₀ : LinearCode (ZMod 2) ι} {x y : ι → ZMod 2} :
    y ∈ neighborSubcode C₀ x ↔ y ∈ C₀ ∨ y + x ∈ C₀ := by
  rw [neighborSubcode_def, Submodule.mem_sup]
  constructor
  · rintro ⟨c, hc, z, hz, rfl⟩
    obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.mp hz
    rcases zmod2_eq_zero_or_one a with rfl | rfl
    · left
      simpa using hc
    · right
      rwa [one_smul, zmod2_fun_add_add_cancel]
  · rintro (hy | hyx)
    · exact ⟨y, hy, 0, Submodule.zero_mem _, by simp⟩
    · refine ⟨y + x, hyx, x, Submodule.mem_span_singleton_self x, ?_⟩
      exact zmod2_fun_add_add_cancel y x

/-- Extending a subcode `C₀ ≤ C₁` by `y ∉ C₁` intersects `C₁` in `C₀`. -/
theorem inf_neighborSubcode_eq_of_not_mem {C₀ C₁ : LinearCode (ZMod 2) ι}
    (hle : C₀ ≤ C₁) {y : ι → ZMod 2} (hy : y ∉ C₁) :
    C₁ ⊓ neighborSubcode C₀ y = C₀ := by
  apply le_antisymm
  · intro z ⟨hz1, hz2⟩
    rcases mem_neighborSubcode.mp hz2 with hz0 | hzy
    · exact hz0
    · exfalso
      apply hy
      rw [← zmod2_fun_add_left_cancel z y]
      exact C₁.add_mem hz1 (hle hzy)
  · exact le_inf hle (le_neighborSubcode C₀ y)

/-- For `y ∉ C₀`, the extensions `neighborSubcode C₀ x` and `neighborSubcode C₀ (x + y)`
intersect in `C₀`. -/
theorem neighborSubcode_inf_neighborSubcode_add_eq {C₀ : LinearCode (ZMod 2) ι}
    {x y : ι → ZMod 2} (hy : y ∉ C₀) :
    neighborSubcode C₀ x ⊓ neighborSubcode C₀ (x + y) = C₀ := by
  apply le_antisymm
  · intro z ⟨hz1, hz2⟩
    rcases mem_neighborSubcode.mp hz1 with hz0 | hzx
    · exact hz0
    · rcases mem_neighborSubcode.mp hz2 with hz0 | hzxy
      · exact hz0
      · exfalso
        apply hy
        rw [← zmod2_fun_cancel_three z x y]
        exact C₀.add_mem hzx hzxy
  · exact le_inf (le_neighborSubcode C₀ x) (le_neighborSubcode C₀ (x + y))

/-- For `y ∉ C₀`, the extensions `neighborSubcode C₀ x` and `neighborSubcode C₀ (x + y)`
are distinct. -/
theorem neighborSubcode_ne_neighborSubcode_add {C₀ : LinearCode (ZMod 2) ι}
    {x y : ι → ZMod 2} (hy : y ∉ C₀) :
    neighborSubcode C₀ x ≠ neighborSubcode C₀ (x + y) := by
  intro heq
  have hx : x ∈ neighborSubcode C₀ (x + y) := by
    rw [← heq]
    exact mem_neighborSubcode_self C₀ x
  have hxy : x + y ∈ neighborSubcode C₀ x := by
    rw [heq]
    exact mem_neighborSubcode_self C₀ (x + y)
  rcases mem_neighborSubcode.mp hx with hx0 | hxx
  · rcases mem_neighborSubcode.mp hxy with hxy0 | hxyx
    · apply hy
      rw [← zmod2_fun_add_left_cancel x y]
      exact C₀.add_mem hx0 hxy0
    · apply hy
      rwa [add_comm x y, zmod2_fun_add_add_cancel] at hxyx
  · apply hy
    rwa [zmod2_fun_add_left_cancel] at hxx

end BasicNeighborSubcode

section FiniteNeighborSubcode

variable {ι : Type*} [Finite ι]

/-- Extending `C₀` by `x ∉ C₀` increases its dimension by `1`. -/
theorem finrank_neighborSubcode_of_not_mem {C₀ : LinearCode (ZMod 2) ι}
    {x : ι → ZMod 2} (hx : x ∉ C₀) :
    Module.finrank (ZMod 2) (neighborSubcode C₀ x) = Module.finrank (ZMod 2) C₀ + 1 := by
  have hx0 : x ≠ 0 := fun h0 ↦ hx (h0 ▸ C₀.zero_mem)
  have hinf : C₀ ⊓ Submodule.span (ZMod 2) {x} = ⊥ := by
    rw [eq_bot_iff]
    intro z ⟨hz0, hzx⟩
    obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.mp hzx
    rcases zmod2_eq_zero_or_one a with rfl | rfl
    · simp
    · rw [one_smul] at hz0
      exact absurd hz0 hx
  have hmod := Submodule.finrank_sup_add_finrank_inf_eq C₀ (Submodule.span (ZMod 2) {x})
  rw [← neighborSubcode_def, hinf, finrank_bot, add_zero, finrank_span_singleton hx0] at hmod
  exact hmod

/-- Any word `x ∈ C \ C₀` extends a codimension-`1` subcode `C₀ ≤ C` to `C`. -/
theorem neighborSubcode_eq_of_mem_of_not_mem {C₀ C : LinearCode (ZMod 2) ι}
    (hle : C₀ ≤ C) (hdim : Module.finrank (ZMod 2) C₀ + 1 = Module.finrank (ZMod 2) C)
    {x : ι → ZMod 2} (hxC : x ∈ C) (hx0 : x ∉ C₀) :
    neighborSubcode C₀ x = C := by
  refine Submodule.eq_of_le_of_finrank_eq ?_ ?_
  · rw [neighborSubcode_def]
    exact sup_le hle (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hxC))
  · rw [finrank_neighborSubcode_of_not_mem hx0, hdim]

/-- Any subcode of dimension `dim C - 1` leaves at least one codeword outside it. -/
theorem exists_mem_not_mem_of_codim_one {C₀ C : LinearCode (ZMod 2) ι}
    (hdim : Module.finrank (ZMod 2) C₀ + 1 = Module.finrank (ZMod 2) C) :
    ∃ x ∈ C, x ∉ C₀ := by
  have hnot : ¬ C ≤ C₀ := fun hle ↦ by
    have := Submodule.finrank_mono hle
    omega
  exact not_le_iff_exists_mem_notMem.mp hnot

private lemma exists_codim_one_subcode_containing_one {C : LinearCode (ZMod 2) ι}
    (hk : 2 ≤ Module.finrank (ZMod 2) C) (h1 : (1 : ι → ZMod 2) ∈ C) :
    ∃ C₀ : LinearCode (ZMod 2) ι,
      C₀ ≤ C ∧ (1 : ι → ZMod 2) ∈ C₀ ∧
        Module.finrank (ZMod 2) C₀ + 1 = Module.finrank (ZMod 2) C := by
  let S₁ : Submodule (ZMod 2) C := Submodule.span (ZMod 2) {(⟨(1 : ι → ZMod 2), h1⟩ : C)}
  have hS₁_le : Module.finrank (ZMod 2) S₁ ≤ 1 := by
    simpa [S₁] using finrank_span_le_card ({(⟨(1 : ι → ZMod 2), h1⟩ : C)} : Set C)
  have hquot_add := Submodule.finrank_quotient_add_finrank S₁
  have hquot_pos : 0 < Module.finrank (ZMod 2) (C ⧸ S₁) := by omega
  let b := Module.finBasis (ZMod 2) (C ⧸ S₁)
  let i₀ : Fin (Module.finrank (ZMod 2) (C ⧸ S₁)) := ⟨0, hquot_pos⟩
  let φ : C →ₗ[ZMod 2] ZMod 2 := (b.coord i₀).comp S₁.mkQ
  have hφ_surj : Function.Surjective φ := by
    intro a
    obtain ⟨v, hv⟩ := Submodule.mkQ_surjective S₁ (a • b i₀)
    exact ⟨v, by simp [φ, hv]⟩
  have hrn := φ.finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr hφ_surj, finrank_top, Module.finrank_self] at hrn
  let C₀ : LinearCode (ZMod 2) ι := (LinearMap.ker φ).map C.subtype
  refine ⟨C₀, Submodule.map_subtype_le C (LinearMap.ker φ), ?_, ?_⟩
  · refine Submodule.mem_map.mpr ⟨⟨1, h1⟩, ?_, rfl⟩
    rw [LinearMap.mem_ker]
    have hq : S₁.mkQ ⟨1, h1⟩ = 0 := (Submodule.mkQ_apply _ _).trans <|
      (Submodule.Quotient.mk_eq_zero S₁).mpr (Submodule.mem_span_singleton_self _)
    simp [φ, hq]
  · rw [Submodule.finrank_map_subtype_eq]; omega

end FiniteNeighborSubcode

end NeighborSubcode

end NeighborsAndNeighborSubcode

section FourCosetAndBrualdiPless

variable {ι : Type*} [Fintype ι]

section FourCoset

/-- A self-dual code `C` is contained in the Euclidean dual of any subcode `C₀ ≤ C`. -/
theorem le_euclideanDual_of_le_isSelfDual {C₀ C : LinearCode (ZMod 2) ι}
    (hC : C.IsSelfDual) (hle : C₀ ≤ C) : C ≤ C₀.euclideanDual := by
  calc
    C = C.euclideanDual := hC.euclideanDual_eq.symm
    _ ≤ C₀.euclideanDual := Submodule.euclideanDual_antitone hle

/-- The Euclidean dual of a codimension-`1` subcode of a self-dual code has dimension
`dim C + 1`. -/
theorem finrank_euclideanDual_of_codim_one {C₀ C : LinearCode (ZMod 2) ι}
    (hC : C.IsSelfDual)
    (hdim : Module.finrank (ZMod 2) C₀ + 1 = Module.finrank (ZMod 2) C) :
    Module.finrank (ZMod 2) C₀.euclideanDual = Module.finrank (ZMod 2) C + 1 := by
  have h1 := Submodule.finrank_add_finrank_euclideanDual C₀
  have h2 := hC.two_mul_finrank_eq_card
  omega

/-- The Euclidean dual of a codimension-`1` subcode of a self-dual code `C` contains a word
outside `C`. -/
theorem exists_mem_euclideanDual_not_mem {C₀ C : LinearCode (ZMod 2) ι}
    (hC : C.IsSelfDual)
    (hdim : Module.finrank (ZMod 2) C₀ + 1 = Module.finrank (ZMod 2) C) :
    ∃ y ∈ C₀.euclideanDual, y ∉ C := by
  have hdim_dual := finrank_euclideanDual_of_codim_one hC hdim
  have hnot : ¬ C₀.euclideanDual ≤ C := fun hle ↦ by
    have := Submodule.finrank_mono hle
    omega
  exact not_le_iff_exists_mem_notMem.mp hnot

/-- Any `x ∈ C \ C₀` and `y ∈ C₀^\perp \ C` satisfy `x ⬝ᵥ y = 1`. -/
theorem dotProduct_eq_one_of_not_mem {C₀ C : LinearCode (ZMod 2) ι}
    (hC : C.IsSelfDual) (hle : C₀ ≤ C)
    (hdim : Module.finrank (ZMod 2) C₀ + 1 = Module.finrank (ZMod 2) C)
    {x y : ι → ZMod 2} (hx : x ∈ C) (hx0 : x ∉ C₀)
    (hy : y ∈ C₀.euclideanDual) (hyC : y ∉ C) :
    x ⬝ᵥ y = 1 := by
  rcases zmod2_eq_zero_or_one (x ⬝ᵥ y) with hdot | hdot
  · exfalso
    apply hyC
    rw [← hC.euclideanDual_eq, Submodule.mem_euclideanDual]
    intro z hz
    rw [← neighborSubcode_eq_of_mem_of_not_mem hle hdim hx hx0] at hz
    rcases mem_neighborSubcode.mp hz with hz0 | hzx
    · exact Submodule.mem_euclideanDual.mp hy z hz0
    · rw [← zmod2_fun_add_add_cancel z x, add_dotProduct]
      rw [Submodule.mem_euclideanDual.mp hy (z + x) hzx, hdot, zero_add]
  · exact hdot

/-- Four-coset decomposition of `C₀^\perp`: for `C₀ ≤ C` of codimension `1` in a self-dual
code `C`, `x ∈ C \ C₀`, and `y ∈ C₀^\perp \ C`, the dual `C₀^\perp` is the union of the four
cosets `C₀`, `x + C₀`, `y + C₀`, and `(x + y) + C₀`. -/
theorem mem_euclideanDual_cases {C₀ C : LinearCode (ZMod 2) ι}
    (hC : C.IsSelfDual) (hle : C₀ ≤ C)
    (hdim : Module.finrank (ZMod 2) C₀ + 1 = Module.finrank (ZMod 2) C)
    {x y : ι → ZMod 2} (hx : x ∈ C) (hx0 : x ∉ C₀)
    (hy : y ∈ C₀.euclideanDual) (hyC : y ∉ C) (z : ι → ZMod 2) :
    z ∈ C₀.euclideanDual ↔ z ∈ C₀ ∨ z + x ∈ C₀ ∨ z + y ∈ C₀ ∨ z + (x + y) ∈ C₀ := by
  have hC_dual : C ≤ C₀.euclideanDual := le_euclideanDual_of_le_isSelfDual hC hle
  have hC_eq : neighborSubcode C₀ x = C := neighborSubcode_eq_of_mem_of_not_mem hle hdim hx hx0
  have hdual_eq : neighborSubcode C y = C₀.euclideanDual := by
    refine Submodule.eq_of_le_of_finrank_eq ?_ ?_
    · rw [neighborSubcode_def]
      exact sup_le hC_dual (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hy))
    · rw [finrank_neighborSubcode_of_not_mem hyC, finrank_euclideanDual_of_codim_one hC hdim]
  constructor
  · intro hz
    rw [← hdual_eq, mem_neighborSubcode] at hz
    rcases hz with hzC | hzyC
    · rw [← hC_eq, mem_neighborSubcode] at hzC
      rcases hzC with hz0 | hzx0
      · exact Or.inl hz0
      · exact Or.inr (Or.inl hzx0)
    · rw [← hC_eq, mem_neighborSubcode] at hzyC
      rcases hzyC with hzy0 | hzyx0
      · exact Or.inr (Or.inr (Or.inl hzy0))
      · refine Or.inr (Or.inr (Or.inr ?_))
        simpa [add_assoc, add_comm x y] using hzyx0
  · rintro (hz | hzx | hzy | hzxy)
    · exact hC_dual (hle hz)
    · rw [← zmod2_fun_add_add_cancel z x]
      exact C₀.euclideanDual.add_mem (hC_dual (hle hzx)) (hC_dual hx)
    · rw [← zmod2_fun_add_add_cancel z y]
      exact C₀.euclideanDual.add_mem (hC_dual (hle hzy)) hy
    · rw [← zmod2_fun_add_add_cancel z (x + y)]
      exact C₀.euclideanDual.add_mem (hC_dual (hle hzxy))
        (C₀.euclideanDual.add_mem (hC_dual hx) hy)

/-- If the all-ones word belongs to `C₀`, every word in `C₀^\perp` has even weight. -/
theorem even_hammingNorm_of_mem_euclideanDual_of_one_mem {C₀ : LinearCode (ZMod 2) ι}
    (h1 : (1 : ι → ZMod 2) ∈ C₀) {y : ι → ZMod 2} (hy : y ∈ C₀.euclideanDual) :
    Even (hammingNorm y) := by
  have hdot : (1 : ι → ZMod 2) ⬝ᵥ y = 0 := Submodule.mem_euclideanDual.mp hy 1 h1
  rw [dotProduct_comm, TauCeti.dotProduct_one_eq_hammingNorm,
    ZMod.natCast_eq_zero_iff_even] at hdot
  exact hdot

/-- Extending a self-orthogonal code `C₀` containing `1` by any word `y ∈ C₀^\perp` preserves
self-orthogonality. -/
theorem isSelfOrthogonal_neighborSubcode_of_one_mem {C₀ : LinearCode (ZMod 2) ι}
    (hSO : C₀.IsSelfOrthogonal) (h1 : (1 : ι → ZMod 2) ∈ C₀)
    {y : ι → ZMod 2} (hy : y ∈ C₀.euclideanDual) :
    (neighborSubcode C₀ y).IsSelfOrthogonal := by
  have hyy : y ⬝ᵥ y = 0 := by
    rw [TauCeti.dotProduct_self_eq_hammingNorm, ZMod.natCast_eq_zero_iff_even]
    exact even_hammingNorm_of_mem_euclideanDual_of_one_mem h1 hy
  have hdot : ∀ c ∈ C₀, c ⬝ᵥ y = 0 := fun c hc ↦ Submodule.mem_euclideanDual.mp hy c hc
  rw [Submodule.isSelfOrthogonal_iff]
  intro u hu v hv
  rcases mem_neighborSubcode.mp hu with hu0 | huy
  · rcases mem_neighborSubcode.mp hv with hv0 | hvy
    · exact Submodule.isSelfOrthogonal_iff.mp hSO u hu0 v hv0
    · have hv_eq : v = (v + y) + y := (zmod2_fun_add_add_cancel v y).symm
      rw [hv_eq, dotProduct_add,
        Submodule.isSelfOrthogonal_iff.mp hSO u hu0 (v + y) hvy, hdot u hu0, add_zero]
  · rcases mem_neighborSubcode.mp hv with hv0 | hvy
    · have hu_eq : u = (u + y) + y := (zmod2_fun_add_add_cancel u y).symm
      rw [hu_eq, add_dotProduct,
        Submodule.isSelfOrthogonal_iff.mp hSO (u + y) huy v hv0, dotProduct_comm y v,
        hdot v hv0, add_zero]
    · calc
        u ⬝ᵥ v = ((u + y) + y) ⬝ᵥ ((v + y) + y) := by
          rw [zmod2_fun_add_add_cancel, zmod2_fun_add_add_cancel]
        _ = (u + y) ⬝ᵥ (v + y) + (u + y) ⬝ᵥ y + (y ⬝ᵥ (v + y) + y ⬝ᵥ y) := by
          rw [add_dotProduct (u + y) y ((v + y) + y), dotProduct_add (u + y) (v + y) y,
            dotProduct_add y (v + y) y]
        _ = 0 := by
          rw [Submodule.isSelfOrthogonal_iff.mp hSO (u + y) huy (v + y) hvy,
            hdot (u + y) huy, dotProduct_comm y (v + y), hdot (v + y) hvy, hyy]
          ring

/-- Extending a codimension-`1` subcode `C₀ ≤ C₁` containing `1` of a self-dual code `C₁` by any
`y ∈ C₀^\perp \ C₁` produces a self-dual neighbor of `C₁`. -/
theorem areNeighbors_neighborSubcode_of_one_mem {C₀ C₁ : LinearCode (ZMod 2) ι}
    (hC₁ : C₁.IsSelfDual) (hle : C₀ ≤ C₁)
    (hdim : Module.finrank (ZMod 2) C₀ + 1 = Module.finrank (ZMod 2) C₁)
    (h1 : (1 : ι → ZMod 2) ∈ C₀) {y : ι → ZMod 2}
    (hy : y ∈ C₀.euclideanDual) (hyC : y ∉ C₁) :
    AreNeighbors C₁ (neighborSubcode C₀ y) := by
  have hy0 : y ∉ C₀ := fun h ↦ hyC (hle h)
  have hSO : (neighborSubcode C₀ y).IsSelfOrthogonal :=
    isSelfOrthogonal_neighborSubcode_of_one_mem (hC₁.isSelfOrthogonal.mono hle) h1 hy
  have hdim_n : Module.finrank (ZMod 2) (neighborSubcode C₀ y) =
      Module.finrank (ZMod 2) C₁ := by
    rw [finrank_neighborSubcode_of_not_mem hy0, hdim]
  have hcard : Fintype.card ι ≤ 2 * Module.finrank (ZMod 2) (neighborSubcode C₀ y) := by
    rw [hdim_n, hC₁.two_mul_finrank_eq_card]
  have hSD : (neighborSubcode C₀ y).IsSelfDual :=
    hSO.isSelfDual_of_card_le_two_mul_finrank hcard
  have hinf : C₁ ⊓ neighborSubcode C₀ y = C₀ := inf_neighborSubcode_eq_of_not_mem hle hyC
  have hinf_dim : Module.finrank (ZMod 2) ↥(C₁ ⊓ neighborSubcode C₀ y) + 1 =
      Fintype.card ι / 2 := by
    have h2 := hC₁.two_mul_finrank_eq_card
    rw [hinf]
    omega
  exact areNeighbors_iff.mpr ⟨hC₁, hSD, hinf_dim⟩

/-- Adding a word `c` from a doubly-even code `C₀` to a word `y ∈ C₀^\perp` preserves its
Hamming weight modulo `4`. -/
theorem hammingNorm_add_mod_four_eq_of_mem_doublyEven {C₀ : LinearCode (ZMod 2) ι}
    (hC₀ : TauCeti.BinaryCode.IsDoublyEven C₀) {c y : ι → ZMod 2}
    (hc : c ∈ C₀) (hy : y ∈ C₀.euclideanDual) :
    hammingNorm (c + y) % 4 = hammingNorm y % 4 := by
  have hc4 : 4 ∣ hammingNorm c := TauCeti.BinaryCode.isDoublyEven_iff.mp hC₀ c hc
  have horth : Even (hammingNorm (c * y)) := by
    rw [← ZMod.natCast_eq_zero_iff_even, ← TauCeti.dotProduct_eq_hammingNorm_mul]
    exact Submodule.mem_euclideanDual.mp hy c hc
  have hsum := TauCeti.hammingNorm_add_add_two_mul_hammingNorm_mul c y
  obtain ⟨q, hq⟩ := hc4
  obtain ⟨m, hm⟩ := horth
  omega

/-- For a doubly-even subcode `C₀` and `y ∈ C₀^\perp`, `neighborSubcode C₀ y` is doubly even
if and only if `4 ∣ hammingNorm y`. -/
theorem isDoublyEven_neighborSubcode_iff {C₀ : LinearCode (ZMod 2) ι}
    (hC₀ : TauCeti.BinaryCode.IsDoublyEven C₀) {y : ι → ZMod 2}
    (hy : y ∈ C₀.euclideanDual) :
    TauCeti.BinaryCode.IsDoublyEven (neighborSubcode C₀ y) ↔ 4 ∣ hammingNorm y := by
  rw [TauCeti.BinaryCode.isDoublyEven_iff]
  constructor
  · intro hde
    exact hde y (mem_neighborSubcode_self C₀ y)
  · intro hy4 z hz
    rcases mem_neighborSubcode.mp hz with hz0 | hzy
    · exact TauCeti.BinaryCode.isDoublyEven_iff.mp hC₀ z hz0
    · have hz_eq : z = (z + y) + y := (zmod2_fun_add_add_cancel z y).symm
      have hmod := hammingNorm_add_mod_four_eq_of_mem_doublyEven hC₀ hzy hy
      rw [hz_eq]
      exact Nat.dvd_of_mod_eq_zero (hmod.trans (Nat.mod_eq_zero_of_dvd hy4))

end FourCoset

section BrualdiPless

private lemma complex_I_pow_mod_four (n : ℕ) :
    (Complex.I : ℂ) ^ n = (Complex.I : ℂ) ^ (n % 4) := by
  conv_lhs => rw [← Nat.div_add_mod n 4]
  rw [pow_add, pow_mul, Complex.I_pow_four, one_pow, one_mul]

private lemma complex_I_pow_eq_one_iff_four_dvd {n : ℕ} (hn : Even n) :
    (Complex.I : ℂ) ^ n = 1 ↔ 4 ∣ n := by
  obtain ⟨m, rfl⟩ := hn
  have hsq : (Complex.I : ℂ) ^ (m + m) = (-1 : ℂ) ^ m := by
    rw [← two_mul, pow_mul, Complex.I_sq]
  rw [hsq, neg_one_pow_eq_one_iff_even (by norm_num)]
  constructor
  · rintro ⟨k, rfl⟩
    exact ⟨k, by omega⟩
  · rintro ⟨k, hk⟩
    exact ⟨k, by omega⟩

private lemma hammingNorm_add_mod_four_eq_of_dotProduct_eq_one
    {x y : ι → ZMod 2} (hx_mod : hammingNorm x % 4 = 2) (hy_ev : Even (hammingNorm y))
    (hdot : x ⬝ᵥ y = 1) :
    hammingNorm (x + y) % 4 = hammingNorm y % 4 := by
  have hmod2 : (hammingNorm (x * y) : ZMod 2) = 1 := by
    rw [← TauCeti.dotProduct_eq_hammingNorm_mul, hdot]
  have hxy_odd : Odd (hammingNorm (x * y)) :=
    Nat.not_even_iff_odd.mp fun hev ↦ (by decide : (0 : ZMod 2) ≠ 1)
      ((ZMod.natCast_eq_zero_iff_even.mpr hev).symm.trans hmod2)
  have hsum := TauCeti.hammingNorm_add_add_two_mul_hammingNorm_mul x y
  obtain ⟨m, hm⟩ := hxy_odd
  obtain ⟨k, hk⟩ := hy_ev
  omega

private lemma neighborSubcode_pair_areNeighbors {C₀ C₁ : LinearCode (ZMod 2) ι}
    (hC₁ : C₁.IsSelfDual) (hC₀_le : C₀ ≤ C₁)
    (hdim : Module.finrank (ZMod 2) C₀ + 1 = Module.finrank (ZMod 2) C₁)
    (h1 : (1 : ι → ZMod 2) ∈ C₀) {x y : ι → ZMod 2} (hxC₁ : x ∈ C₁) (hxC₀ : x ∉ C₀)
    (hyDual : y ∈ C₀.euclideanDual) (hyC₁ : y ∉ C₁) :
    x + y ∈ C₀.euclideanDual ∧ AreNeighbors C₁ (neighborSubcode C₀ y) ∧
      AreNeighbors C₁ (neighborSubcode C₀ (x + y)) ∧
      neighborSubcode C₀ y ≠ neighborSubcode C₀ (x + y) ∧
      C₁ ⊓ neighborSubcode C₀ y = C₀ ∧ C₁ ⊓ neighborSubcode C₀ (x + y) = C₀ ∧
      neighborSubcode C₀ y ⊓ neighborSubcode C₀ (x + y) = C₀ := by
  have hxyDual : x + y ∈ C₀.euclideanDual :=
    C₀.euclideanDual.add_mem (le_euclideanDual_of_le_isSelfDual hC₁ hC₀_le hxC₁) hyDual
  have hxyC₁ : x + y ∉ C₁ := fun h ↦ hyC₁ <| by
    rw [← zmod2_fun_add_left_cancel x y]
    exact C₁.add_mem hxC₁ h
  exact ⟨hxyDual,
    areNeighbors_neighborSubcode_of_one_mem hC₁ hC₀_le hdim h1 hyDual hyC₁,
    areNeighbors_neighborSubcode_of_one_mem hC₁ hC₀_le hdim h1 hxyDual hxyC₁,
    by rw [add_comm x y]; exact neighborSubcode_ne_neighborSubcode_add hxC₀,
    inf_neighborSubcode_eq_of_not_mem hC₀_le hyC₁,
    inf_neighborSubcode_eq_of_not_mem hC₀_le hxyC₁,
    by rw [add_comm x y]; exact neighborSubcode_inf_neighborSubcode_add_eq hxC₀⟩

private lemma four_dvd_hammingNorm_shadow_of_eight_dvd
    {C₀ C₁ : LinearCode (ZMod 2) ι} (hC₁ : IsTypeI C₁)
    (hC₀_le : C₀ ≤ C₁) (hC₀_de : TauCeti.BinaryCode.IsDoublyEven C₀)
    (hdim : Module.finrank (ZMod 2) C₀ + 1 = Module.finrank (ZMod 2) C₁)
    (h1 : (1 : ι → ZMod 2) ∈ C₀) (hn8 : 8 ∣ Fintype.card ι)
    {x y : ι → ZMod 2} (hxC₁ : x ∈ C₁) (hxC₀ : x ∉ C₀) (hx_mod : hammingNorm x % 4 = 2)
    (hyDual : y ∈ C₀.euclideanDual) (hyC₁ : y ∉ C₁) :
    4 ∣ hammingNorm y := by
  classical
  have hy_ev := even_hammingNorm_of_mem_euclideanDual_of_one_mem h1 hyDual
  have hdot_xy := dotProduct_eq_one_of_not_mem hC₁.isSelfDual hC₀_le hdim hxC₁ hxC₀ hyDual hyC₁
  have hmod_xy := hammingNorm_add_mod_four_eq_of_dotProduct_eq_one hx_mod hy_ev hdot_xy
  have hC_dual := le_euclideanDual_of_le_isSelfDual hC₁.isSelfDual hC₀_le
  let φ : C₀ × Bool × Bool → C₀.euclideanDual :=
    fun ⟨c, a, b⟩ ↦
      ⟨c.val + (if a then x else 0) + (if b then y else 0),
       C₀.euclideanDual.add_mem
         (C₀.euclideanDual.add_mem (hC_dual (hC₀_le c.property))
           (by
             split_ifs
             · exact hC_dual hxC₁
             · exact C₀.euclideanDual.zero_mem))
         (by
           split_ifs
           · exact hyDual
           · exact C₀.euclideanDual.zero_mem)⟩
  have hbij : Function.Bijective φ := by
    constructor
    · rintro ⟨c₁, a₁, b₁⟩ ⟨c₂, a₂, b₂⟩ hfeq
      have heq : c₁.val + (if a₁ then x else 0) + (if b₁ then y else 0) =
          c₂.val + (if a₂ then x else 0) + (if b₂ then y else 0) :=
        congrArg Subtype.val hfeq
      have hdot1 := congrArg (x ⬝ᵥ ·) heq
      have hxc1 : x ⬝ᵥ c₁.val = 0 :=
        Submodule.isSelfOrthogonal_iff.mp hC₁.isSelfOrthogonal x hxC₁
          c₁.val (hC₀_le c₁.property)
      have hxc2 : x ⬝ᵥ c₂.val = 0 :=
        Submodule.isSelfOrthogonal_iff.mp hC₁.isSelfOrthogonal x hxC₁
          c₂.val (hC₀_le c₂.property)
      have hxx : x ⬝ᵥ x = 0 :=
        Submodule.isSelfOrthogonal_iff.mp hC₁.isSelfOrthogonal x hxC₁ x hxC₁
      simp only [dotProduct_add, hxc1, hxc2, zero_add] at hdot1
      have hxa1 : x ⬝ᵥ (if a₁ then x else 0) = 0 := by cases a₁ <;> simp [hxx]
      have hxa2 : x ⬝ᵥ (if a₂ then x else 0) = 0 := by cases a₂ <;> simp [hxx]
      rw [hxa1, hxa2, zero_add, zero_add] at hdot1
      have hb : b₁ = b₂ := by cases b₁ <;> cases b₂ <;> simp [hdot_xy] at hdot1 ⊢
      subst hb
      have heq2 := add_right_cancel heq
      have ha : a₁ = a₂ := by
        cases a₁ <;> cases a₂
        · rfl
        · exfalso; apply hxC₀
          have : x = c₂.val + c₁.val := by
            simp only [Bool.false_eq_true, ↓reduceIte, add_zero] at heq2
            rw [heq2, zmod2_fun_add_left_cancel]
          rw [this]; exact C₀.add_mem c₂.property c₁.property
        · exfalso; apply hxC₀
          have : x = c₁.val + c₂.val := by
            simp only [Bool.false_eq_true, ↓reduceIte, add_zero] at heq2
            rw [← heq2, zmod2_fun_add_left_cancel]
          rw [this]; exact C₀.add_mem c₁.property c₂.property
        · rfl
      subst ha
      have hc : c₁ = c₂ := Subtype.ext (add_right_cancel heq2)
      subst hc; rfl
    · rintro ⟨z, hz⟩
      rcases (mem_euclideanDual_cases hC₁.isSelfDual hC₀_le hdim hxC₁ hxC₀ hyDual hyC₁ z).mp hz
        with hz0 | hzx | hzy | hzxy
      · exact ⟨⟨⟨z, hz0⟩, false, false⟩, Subtype.ext (by simp [φ])⟩
      · exact ⟨⟨⟨z + x, hzx⟩, true, false⟩, Subtype.ext (by simp [φ, zmod2_fun_add_add_cancel])⟩
      · exact ⟨⟨⟨z + y, hzy⟩, false, true⟩, Subtype.ext (by simp [φ, zmod2_fun_add_add_cancel])⟩
      · refine ⟨⟨⟨z + (x + y), hzxy⟩, true, true⟩, Subtype.ext ?_⟩
        simp only [φ, ↓reduceIte]; rw [add_assoc, zmod2_fun_add_add_cancel]
  let _ : Fintype C₀ := .ofFinite C₀
  let _ : Fintype C₀.euclideanDual := .ofFinite C₀.euclideanDual
  have hdual_eval :
      MvPolynomial.aeval ![1, Complex.I]
          (C₀.euclideanDual : Set (ι → ZMod 2)).weightEnumerator =
        (Nat.card C₀ : ℂ) * (2 * (Complex.I : ℂ) ^ hammingNorm y) := by
    rw [Set.weightEnumerator_eq_sum (Set.toFinite _)]
    simp only [map_sum, map_mul, map_pow, MvPolynomial.aeval_X, Matrix.cons_val_zero,
      Matrix.cons_val_one, one_pow, one_mul]
    rw [Finset.sum_subtype (F := ‹Fintype C₀.euclideanDual›) _
      (fun _ ↦ Set.Finite.mem_toFinset _)]
    rw [← Fintype.sum_bijective φ hbij _ _ (fun _ ↦ rfl)]
    simp only [Fintype.sum_prod_type, Fintype.sum_bool, φ, ↓reduceIte, Bool.false_eq_true]
    have hinner : ∀ c : C₀,
        (Complex.I : ℂ) ^ hammingNorm (c.val + x + y) +
            (Complex.I : ℂ) ^ hammingNorm (c.val + x + 0) +
            ((Complex.I : ℂ) ^ hammingNorm (c.val + 0 + y) +
              (Complex.I : ℂ) ^ hammingNorm (c.val + 0 + 0)) =
          2 * (Complex.I : ℂ) ^ hammingNorm y := by
      intro c
      have hc4 : 4 ∣ hammingNorm c.val :=
        TauCeti.BinaryCode.isDoublyEven_iff.mp hC₀_de c.val c.property
      have h00 : (Complex.I : ℂ) ^ hammingNorm (c.val + 0 + 0) = 1 := by
        obtain ⟨q, hq⟩ := hc4
        rw [add_zero, add_zero, hq, pow_mul, Complex.I_pow_four, one_pow]
      have h01 : (Complex.I : ℂ) ^ hammingNorm (c.val + 0 + y) =
          (Complex.I : ℂ) ^ hammingNorm y := by
        rw [add_zero, complex_I_pow_mod_four,
          hammingNorm_add_mod_four_eq_of_mem_doublyEven hC₀_de c.property hyDual,
          ← complex_I_pow_mod_four]
      have h10 : (Complex.I : ℂ) ^ hammingNorm (c.val + x + 0) = -1 := by
        rw [add_zero, complex_I_pow_mod_four,
          hammingNorm_add_mod_four_eq_of_mem_doublyEven hC₀_de c.property (hC_dual hxC₁),
          hx_mod, Complex.I_sq]
      have h11 : (Complex.I : ℂ) ^ hammingNorm (c.val + x + y) =
          (Complex.I : ℂ) ^ hammingNorm y := by
        rw [add_assoc, complex_I_pow_mod_four,
          hammingNorm_add_mod_four_eq_of_mem_doublyEven hC₀_de c.property
            (C₀.euclideanDual.add_mem (hC_dual hxC₁) hyDual),
          hmod_xy, ← complex_I_pow_mod_four]
      rw [h00, h01, h10, h11]; ring
    simp_rw [hinner, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
      Nat.card_eq_fintype_card]
  have hnegI : (-Complex.I : ℂ) ^ 4 = 1 := by linear_combination Complex.I_pow_four
  have htransform :
      MvPolynomial.aeval ![1 + Complex.I, 1 - Complex.I]
          (C₀ : Set (ι → ZMod 2)).weightEnumerator =
        (Nat.card C₀ : ℂ) * (1 + Complex.I) ^ Fintype.card ι := by
    have h := hC₀_de.aeval_weightEnumerator_mul_second hnegI (1 + Complex.I) (1 + Complex.I)
    have heq : -Complex.I * (1 + Complex.I) = 1 - Complex.I := by
      linear_combination -Complex.I_sq
    simpa only [heq, TauCeti.aeval_weightEnumerator_diag _ (Set.toFinite _),
      SetLike.coe_sort_coe] using h
  have hmac := congrArg
    (MvPolynomial.aeval ![1, Complex.I] : MvPolynomial (Fin 2) ℤ →ₐ[ℤ] ℂ)
    (Submodule.natCard_mul_weightEnumerator_euclideanDual C₀)
  rw [MvPolynomial.comp_aeval_apply] at hmac
  have heval : (fun i ↦
      (MvPolynomial.aeval ![1, Complex.I] : MvPolynomial (Fin 2) ℤ →ₐ[ℤ] ℂ)
        (![MvPolynomial.X 0 + (Nat.card (ZMod 2) - 1 : MvPolynomial (Fin 2) ℤ) *
            MvPolynomial.X 1,
           MvPolynomial.X 0 - MvPolynomial.X 1] i)) =
      ![1 + Complex.I, 1 - Complex.I] := by
    ext i; fin_cases i <;> norm_num [Nat.card_zmod]
  rw [heval, htransform, map_mul, map_natCast, hdual_eval] at hmac
  have hc0_ne : (Nat.card C₀ : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Nat.card_pos.ne'
  have h2_eq : 2 * Nat.card C₀ = 2 ^ (Fintype.card ι / 2) := by
    have hdim1 := hC₁.isSelfDual.two_mul_finrank_eq_card
    have hpow0 : Nat.card C₀ = 2 ^ Module.finrank (ZMod 2) C₀ := by
      simpa using Module.card_eq_pow_finrank (K := ZMod 2) (V := C₀)
    rw [hpow0, ← pow_succ', show Module.finrank (ZMod 2) C₀ + 1 = Fintype.card ι / 2 by omega]
  have hcancel := mul_left_cancel₀ hc0_ne hmac
  have hpow : (2 : ℂ) ^ (Fintype.card ι / 2) * (Complex.I : ℂ) ^ hammingNorm y =
      (1 + Complex.I) ^ Fintype.card ι := by
    calc
      (2 : ℂ) ^ (Fintype.card ι / 2) * (Complex.I : ℂ) ^ hammingNorm y
          = ((2 * Nat.card C₀ : ℕ) : ℂ) * (Complex.I : ℂ) ^ hammingNorm y := by
              rw [h2_eq]; push_cast; rfl
      _ = (Nat.card C₀ : ℂ) * (2 * (Complex.I : ℂ) ^ hammingNorm y) := by push_cast; ring
      _ = (1 + Complex.I) ^ Fintype.card ι := hcancel
  have hn_even : Fintype.card ι = 2 * (Fintype.card ι / 2) := by omega
  have hsquare : (1 + Complex.I) ^ 2 = 2 * Complex.I := by linear_combination Complex.I_sq
  have hroot : (Complex.I : ℂ) ^ hammingNorm y = (Complex.I : ℂ) ^ (Fintype.card ι / 2) := by
    conv_rhs at hpow => rw [hn_even, pow_mul, hsquare, mul_pow]
    exact mul_left_cancel₀ (pow_ne_zero (Fintype.card ι / 2) (by norm_num : (2 : ℂ) ≠ 0)) hpow
  have hfour_n : 4 ∣ Fintype.card ι / 2 := by obtain ⟨q, hq⟩ := hn8; exact ⟨q, by omega⟩
  have hhalf_even : Even (Fintype.card ι / 2) :=
    even_iff_two_dvd.mpr (dvd_trans (by decide : 2 ∣ 4) hfour_n)
  rw [(complex_I_pow_eq_one_iff_four_dvd hhalf_even).mpr hfour_n] at hroot
  exact (complex_I_pow_eq_one_iff_four_dvd hy_ev).mp hroot

/-- **Brualdi–Pless Theorem (divisible lengths `4 ∣ n`)**: every Type I binary self-dual code
`C₁` of length divisible by `4` has two distinct self-dual neighbors `C₂` and `C₃` that share
`doublyEvenSubcode C₁` pairwise with `C₁` and with each other. Moreover, both neighbors are
Type II when `8 ∣ n`, and both are Type I when `¬ 8 ∣ n`. -/
theorem exists_two_neighbors_sharing_doublyEvenSubcode_of_four_dvd
    {C₁ : LinearCode (ZMod 2) ι} (hC₁ : IsTypeI C₁) (hn : 4 ∣ Fintype.card ι) :
    ∃ C₂ C₃ : LinearCode (ZMod 2) ι,
      AreNeighbors C₁ C₂ ∧ AreNeighbors C₁ C₃ ∧ C₂ ≠ C₃ ∧
        C₁ ⊓ C₂ = TauCeti.BinaryCode.doublyEvenSubcode C₁ hC₁.isSelfOrthogonal ∧
        C₁ ⊓ C₃ = TauCeti.BinaryCode.doublyEvenSubcode C₁ hC₁.isSelfOrthogonal ∧
        C₂ ⊓ C₃ = TauCeti.BinaryCode.doublyEvenSubcode C₁ hC₁.isSelfOrthogonal ∧
        (8 ∣ Fintype.card ι →
          TauCeti.BinaryCode.IsTypeII C₂ ∧ TauCeti.BinaryCode.IsTypeII C₃) ∧
        (¬ 8 ∣ Fintype.card ι → IsTypeI C₂ ∧ IsTypeI C₃) := by
  set C₀ := TauCeti.BinaryCode.doublyEvenSubcode C₁ hC₁.isSelfOrthogonal
  have h1 := one_mem_doublyEvenSubcode_of_four_dvd hC₁.isSelfDual hn
  have hC₀_le := TauCeti.BinaryCode.doublyEvenSubcode_le C₁ hC₁.isSelfOrthogonal
  have hC₀_de := TauCeti.BinaryCode.isDoublyEven_doublyEvenSubcode C₁ hC₁.isSelfOrthogonal
  have hdim := finrank_doublyEvenSubcode_add_one_of_isTypeI hC₁
  obtain ⟨x, hxC₁, hxC₀⟩ := exists_mem_not_mem_of_codim_one hdim
  obtain ⟨y, hyDual, hyC₁⟩ := exists_mem_euclideanDual_not_mem hC₁.isSelfDual hdim
  obtain ⟨hxyDual, hN₂, hN₃, hne, hinf₁₂, hinf₁₃, hinf₂₃⟩ :=
    neighborSubcode_pair_areNeighbors hC₁.isSelfDual hC₀_le hdim h1 hxC₁ hxC₀ hyDual hyC₁
  let C₂ := neighborSubcode C₀ y
  let C₃ := neighborSubcode C₀ (x + y)
  have hx_se : IsSinglyEvenWord x :=
    ⟨TauCeti.BinaryCode.isEven_iff.mp hC₁.isEven x hxC₁,
     fun h4 ↦ hxC₀ ((TauCeti.BinaryCode.mem_doublyEvenSubcode _).mpr ⟨hxC₁, h4⟩)⟩
  have hx_mod := isSinglyEvenWord_iff_mod_four_eq_two.mp hx_se
  have hdot_xy := dotProduct_eq_one_of_not_mem hC₁.isSelfDual hC₀_le hdim hxC₁ hxC₀ hyDual hyC₁
  have hmod_xy := hammingNorm_add_mod_four_eq_of_dotProduct_eq_one hx_mod
    (even_hammingNorm_of_mem_euclideanDual_of_one_mem h1 hyDual) hdot_xy
  refine ⟨C₂, C₃, hN₂, hN₃, hne, hinf₁₂, hinf₁₃, hinf₂₃, ?_, ?_⟩
  · intro hn8
    have hy4 := four_dvd_hammingNorm_shadow_of_eight_dvd
      hC₁ hC₀_le hC₀_de hdim h1 hn8 hxC₁ hxC₀ hx_mod hyDual hyC₁
    have hxy4 : 4 ∣ hammingNorm (x + y) := by omega
    have hde₂ := (isDoublyEven_neighborSubcode_iff hC₀_de hyDual).mpr hy4
    have hde₃ := (isDoublyEven_neighborSubcode_iff hC₀_de hxyDual).mpr hxy4
    exact ⟨hde₂.isTypeII hN₂.isSelfDual_right, hde₃.isTypeII hN₃.isSelfDual_right⟩
  · intro hnot8
    have hnd₂ : ¬ TauCeti.BinaryCode.IsDoublyEven C₂ := fun hde ↦
      hnot8 (hde.isTypeII hN₂.isSelfDual_right).eight_dvd_card
    have hnd₃ : ¬ TauCeti.BinaryCode.IsDoublyEven C₃ := fun hde ↦
      hnot8 (hde.isTypeII hN₃.isSelfDual_right).eight_dvd_card
    exact ⟨isTypeI_iff.mpr ⟨hN₂.isSelfDual_right, hnd₂⟩,
           isTypeI_iff.mpr ⟨hN₃.isSelfDual_right, hnd₃⟩⟩

/-- **Brualdi–Pless Neighbor Existence Theorem**: every Type I binary self-dual code `C₁` of
length `n ≥ 4` has two distinct self-dual neighbors `C₂` and `C₃` that are either both Type II
or both Type I. -/
theorem exists_two_doublyEven_or_singlyEven_neighbors_of_four_le
    {C₁ : LinearCode (ZMod 2) ι} (hC₁ : IsTypeI C₁) (hn : 4 ≤ Fintype.card ι) :
    ∃ C₂ C₃ : LinearCode (ZMod 2) ι,
      AreNeighbors C₁ C₂ ∧ AreNeighbors C₁ C₃ ∧ C₂ ≠ C₃ ∧
        ((TauCeti.BinaryCode.IsTypeII C₂ ∧ TauCeti.BinaryCode.IsTypeII C₃) ∨
          (IsTypeI C₂ ∧ IsTypeI C₃)) := by
  by_cases h4 : 4 ∣ Fintype.card ι
  · obtain ⟨C₂, C₃, hN₂, hN₃, hne, _, _, _, h8, hn8⟩ :=
      exists_two_neighbors_sharing_doublyEvenSubcode_of_four_dvd hC₁ h4
    by_cases h8d : 8 ∣ Fintype.card ι
    · exact ⟨C₂, C₃, hN₂, hN₃, hne, Or.inl (h8 h8d)⟩
    · exact ⟨C₂, C₃, hN₂, hN₃, hne, Or.inr (hn8 h8d)⟩
  · have h2 := hC₁.isSelfDual.two_mul_finrank_eq_card
    have hk2 : 2 ≤ Module.finrank (ZMod 2) C₁ := by omega
    obtain ⟨C₀, hC₀_le, h1, hdim⟩ := exists_codim_one_subcode_containing_one hk2 hC₁.one_mem
    obtain ⟨x, hxC₁, hxC₀⟩ := exists_mem_not_mem_of_codim_one hdim
    obtain ⟨y, hyDual, hyC₁⟩ := exists_mem_euclideanDual_not_mem hC₁.isSelfDual hdim
    obtain ⟨_, hN₂, hN₃, hne, _⟩ :=
      neighborSubcode_pair_areNeighbors hC₁.isSelfDual hC₀_le hdim h1 hxC₁ hxC₀ hyDual hyC₁
    let C₂ := neighborSubcode C₀ y
    let C₃ := neighborSubcode C₀ (x + y)
    have hnot8 : ¬ 8 ∣ Fintype.card ι := fun h8 ↦ h4 (dvd_trans (by decide : 4 ∣ 8) h8)
    have hnd₂ : ¬ TauCeti.BinaryCode.IsDoublyEven C₂ := fun hde ↦
      hnot8 (hde.isTypeII hN₂.isSelfDual_right).eight_dvd_card
    have hnd₃ : ¬ TauCeti.BinaryCode.IsDoublyEven C₃ := fun hde ↦
      hnot8 (hde.isTypeII hN₃.isSelfDual_right).eight_dvd_card
    exact ⟨C₂, C₃, hN₂, hN₃, hne,
      Or.inr ⟨isTypeI_iff.mpr ⟨hN₂.isSelfDual_right, hnd₂⟩,
              isTypeI_iff.mpr ⟨hN₃.isSelfDual_right, hnd₃⟩⟩⟩

/-- When `n ≡ 2 (mod 4)`, extending `doublyEvenSubcode C₁` by any
`y ∈ (doublyEvenSubcode C₁)^\perp \ C₁` yields an odd-weight word `y` and fails to produce a
self-dual code. -/
theorem odd_hammingNorm_and_not_isSelfDual_neighborSubcode_of_mod_four_eq_two
    {C₁ : LinearCode (ZMod 2) ι} (hC₁ : IsTypeI C₁) (hn : Fintype.card ι % 4 = 2)
    {y : ι → ZMod 2}
    (hy : y ∈ (TauCeti.BinaryCode.doublyEvenSubcode C₁ hC₁.isSelfOrthogonal).euclideanDual)
    (hyC : y ∉ C₁) :
    Odd (hammingNorm y) ∧
      ¬ (neighborSubcode
        (TauCeti.BinaryCode.doublyEvenSubcode C₁ hC₁.isSelfOrthogonal) y).IsSelfDual := by
  set C₀ := TauCeti.BinaryCode.doublyEvenSubcode C₁ hC₁.isSelfOrthogonal
  have h1C₀ := not_one_mem_doublyEvenSubcode_of_mod_four_eq_two hC₁.isSelfDual hn
  have hC₀_le := TauCeti.BinaryCode.doublyEvenSubcode_le C₁ hC₁.isSelfOrthogonal
  have hdim := finrank_doublyEvenSubcode_add_one_of_isTypeI hC₁
  have hdot : (1 : ι → ZMod 2) ⬝ᵥ y = 1 :=
    dotProduct_eq_one_of_not_mem hC₁.isSelfDual hC₀_le hdim hC₁.one_mem h1C₀ hy hyC
  rw [dotProduct_comm, TauCeti.dotProduct_one_eq_hammingNorm] at hdot
  have hodd : Odd (hammingNorm y) := Nat.not_even_iff_odd.mp fun hev ↦
    (by decide : (0 : ZMod 2) ≠ 1) ((ZMod.natCast_eq_zero_iff_even.mpr hev).symm.trans hdot)
  refine ⟨hodd, fun hSD ↦ ?_⟩
  have hev := TauCeti.BinaryCode.isEven_iff.mp
    (TauCeti.BinaryCode.isEven_of_isSelfOrthogonal hSD.isSelfOrthogonal)
    y (mem_neighborSubcode_self C₀ y)
  exact (Nat.not_odd_iff_even.mpr hev) hodd

/-- If `C₁` is Type I and `C₂` is a doubly-even neighbor of `C₁`, their intersection equals
`doublyEvenSubcode C₁`. -/
theorem inf_eq_doublyEvenSubcode_of_areNeighbors
    {C₁ C₂ : LinearCode (ZMod 2) ι}
    (hC₁ : IsTypeI C₁) (hC₂ : TauCeti.BinaryCode.IsDoublyEven C₂)
    (hN : AreNeighbors C₁ C₂) :
    C₁ ⊓ C₂ = TauCeti.BinaryCode.doublyEvenSubcode C₁ hC₁.isSelfOrthogonal := by
  refine Submodule.eq_of_le_of_finrank_eq ?_ ?_
  · intro x ⟨hx1, hx2⟩
    exact (TauCeti.BinaryCode.mem_doublyEvenSubcode _).mpr
      ⟨hx1, TauCeti.BinaryCode.isDoublyEven_iff.mp hC₂ x hx2⟩
  · have h1 := hN.finrank_inf_add_one_eq_finrank_left
    have h2 := finrank_doublyEvenSubcode_add_one_of_isTypeI hC₁
    omega

/-- If `C₁` is Type I and `C₂` is a doubly-even neighbor of `C₁`, every word in `(C₁ ⊓ C₂)^\perp`
outside `C₁` is doubly even. -/
theorem isDoublyEvenWord_of_mem_dual_inf_of_not_mem
    {C₁ C₂ : LinearCode (ZMod 2) ι}
    (hC₁ : IsTypeI C₁) (hC₂ : TauCeti.BinaryCode.IsDoublyEven C₂)
    (hN : AreNeighbors C₁ C₂) {c : ι → ZMod 2}
    (hc : c ∈ (C₁ ⊓ C₂).euclideanDual) (hc1 : c ∉ C₁) :
    IsDoublyEvenWord c := by
  set C₀ := C₁ ⊓ C₂
  have hC₀_eq := inf_eq_doublyEvenSubcode_of_areNeighbors hC₁ hC₂ hN
  have hC₀_de := hC₂.mono (inf_le_right : C₀ ≤ C₂)
  have hdim1 := hN.finrank_inf_add_one_eq_finrank_left
  have hdim2 := hN.finrank_inf_add_one_eq_finrank_right
  obtain ⟨x, hx1, hx0⟩ := exists_mem_not_mem_of_codim_one hdim1
  obtain ⟨y, hy2, hy0⟩ := exists_mem_not_mem_of_codim_one hdim2
  have hy1 : y ∉ C₁ := fun h ↦ hy0 ⟨h, hy2⟩
  have hyDual : y ∈ C₀.euclideanDual :=
    le_euclideanDual_of_le_isSelfDual hN.isSelfDual_right inf_le_right hy2
  have hC_dual : C₁ ≤ C₀.euclideanDual :=
    le_euclideanDual_of_le_isSelfDual hC₁.isSelfDual inf_le_left
  rcases (mem_euclideanDual_cases hC₁.isSelfDual inf_le_left hdim1 hx1 hx0 hyDual hy1 c).mp hc
    with hc0 | hcx | hcy | hcxy
  · exact absurd hc0.1 hc1
  · exfalso; apply hc1
    rw [← zmod2_fun_add_add_cancel c x]; exact C₁.add_mem hcx.1 hx1
  · have hcC₂ : c ∈ C₂ := by rw [← zmod2_fun_add_add_cancel c y]; exact C₂.add_mem hcy.2 hy2
    exact TauCeti.BinaryCode.isDoublyEven_iff.mp hC₂ c hcC₂
  · have hx_se : IsSinglyEvenWord x :=
      ⟨TauCeti.BinaryCode.isEven_iff.mp hC₁.isEven x hx1,
       fun h4 ↦ hx0 <| by
         rw [hC₀_eq, TauCeti.BinaryCode.mem_doublyEvenSubcode]; exact ⟨hx1, h4⟩⟩
    have hy4 : 4 ∣ hammingNorm y := TauCeti.BinaryCode.isDoublyEven_iff.mp hC₂ y hy2
    have hdot_xy :=
      dotProduct_eq_one_of_not_mem hC₁.isSelfDual inf_le_left hdim1 hx1 hx0 hyDual hy1
    have hmod_xy := hammingNorm_add_mod_four_eq_of_dotProduct_eq_one
      (isSinglyEvenWord_iff_mod_four_eq_two.mp hx_se)
      (even_iff_two_dvd.mpr (dvd_trans (by decide : 2 ∣ 4) hy4)) hdot_xy
    have hxy4 : 4 ∣ hammingNorm (x + y) := by omega
    have hmod_c : hammingNorm c % 4 = hammingNorm (x + y) % 4 := by
      conv_lhs => rw [← zmod2_fun_add_add_cancel c (x + y)]
      exact hammingNorm_add_mod_four_eq_of_mem_doublyEven hC₀_de hcxy
        (C₀.euclideanDual.add_mem (hC_dual hx1) hyDual)
    rw [isDoublyEvenWord_iff]
    exact Nat.dvd_of_mod_eq_zero (hmod_c.trans (Nat.mod_eq_zero_of_dvd hxy4))

/-- If `C₁` is Type I and `C₂` is a doubly-even neighbor of `C₁`, every singly-even word in
`(C₁ ⊓ C₂)^\perp` lies in `C₁`. -/
theorem mem_left_of_mem_dual_inf_of_isSinglyEvenWord
    {C₁ C₂ : LinearCode (ZMod 2) ι}
    (hC₁ : IsTypeI C₁) (hC₂ : TauCeti.BinaryCode.IsDoublyEven C₂)
    (hN : AreNeighbors C₁ C₂) {c : ι → ZMod 2}
    (hc : c ∈ (C₁ ⊓ C₂).euclideanDual) (hse : IsSinglyEvenWord c) :
    c ∈ C₁ := by
  by_contra hc1
  have hde := isDoublyEvenWord_of_mem_dual_inf_of_not_mem hC₁ hC₂ hN hc hc1
  exact hse.not_four_dvd (isDoublyEvenWord_iff.mp hde)

/-- **Brualdi–Pless Weight-Distribution Theorem (neighbor form)**: if `C₁` is Type I and `C₂`
is a doubly-even neighbor of `C₁`, every singly-even word `c ∈ (C₁ ⊓ C₂)^\perp` satisfies
`c ∈ C₁` and `d(C₁) ≤ wt(c) ≤ n - d(C₁)`. -/
theorem hammingNorm_bounds_of_mem_dual_inf_of_isSinglyEvenWord
    {C₁ C₂ : LinearCode (ZMod 2) ι}
    (hC₁ : IsTypeI C₁) (hC₂ : TauCeti.BinaryCode.IsDoublyEven C₂)
    (hN : AreNeighbors C₁ C₂) {c : ι → ZMod 2}
    (hc : c ∈ (C₁ ⊓ C₂).euclideanDual) (hse : IsSinglyEvenWord c) :
    c ∈ C₁ ∧
      (C₁ : Set (ι → ZMod 2)).hammingMinDist ≤ hammingNorm c ∧
      hammingNorm c ≤ Fintype.card ι - (C₁ : Set (ι → ZMod 2)).hammingMinDist := by
  have hc1 : c ∈ C₁ := mem_left_of_mem_dual_inf_of_isSinglyEvenWord hC₁ hC₂ hN hc hse
  have hd_le : (C₁ : Set (ι → ZMod 2)).hammingMinDist ≤ hammingNorm c :=
    Set.hammingMinDist_le_hammingNorm C₁.zero_mem hc1 hse.ne_zero
  have hn8 : 8 ∣ Fintype.card ι := (hC₂.isTypeII hN.isSelfDual_right).eight_dvd_card
  have hc1_mem : c + 1 ∈ C₁ := C₁.add_mem hc1 hC₁.one_mem
  have hsum : hammingNorm (c + 1) + hammingNorm c = Fintype.card ι :=
    hammingNorm_add_one_add_hammingNorm c
  have hmod_c : hammingNorm c % 4 = 2 := isSinglyEvenWord_iff_mod_four_eq_two.mp hse
  have hc1_ne : c + 1 ≠ 0 := by
    intro h0
    rw [h0, hammingNorm_zero, zero_add] at hsum
    obtain ⟨q, hq⟩ := hn8
    omega
  have hd_comp : (C₁ : Set (ι → ZMod 2)).hammingMinDist ≤ hammingNorm (c + 1) :=
    Set.hammingMinDist_le_hammingNorm C₁.zero_mem hc1_mem hc1_ne
  refine ⟨hc1, hd_le, ?_⟩
  omega

/-- **Brualdi–Pless Weight-Distribution Theorem (doubly-even subcode form)**: if `C₁` is Type I
of length `n` divisible by `8`, every singly-even word `c ∈ (doublyEvenSubcode C₁)^\perp`
satisfies `c ∈ C₁` and `d(C₁) ≤ wt(c) ≤ n - d(C₁)`. -/
theorem hammingNorm_bounds_of_mem_dual_doublyEvenSubcode_of_isSinglyEvenWord
    {C₁ : LinearCode (ZMod 2) ι} (hC₁ : IsTypeI C₁) (hn : 8 ∣ Fintype.card ι)
    {c : ι → ZMod 2}
    (hc : c ∈ (TauCeti.BinaryCode.doublyEvenSubcode C₁ hC₁.isSelfOrthogonal).euclideanDual)
    (hse : IsSinglyEvenWord c) :
    c ∈ C₁ ∧
      (C₁ : Set (ι → ZMod 2)).hammingMinDist ≤ hammingNorm c ∧
      hammingNorm c ≤ Fintype.card ι - (C₁ : Set (ι → ZMod 2)).hammingMinDist := by
  have hn4 : 4 ∣ Fintype.card ι := dvd_trans (by decide : 4 ∣ 8) hn
  obtain ⟨C₂, _, hN₂, _, _, hinf₁₂, _, _, h8, _⟩ :=
    exists_two_neighbors_sharing_doublyEvenSubcode_of_four_dvd hC₁ hn4
  have hII := (h8 hn).1
  rw [← hinf₁₂] at hc
  exact hammingNorm_bounds_of_mem_dual_inf_of_isSinglyEvenWord hC₁ hII.isDoublyEven hN₂ hc hse

end BrualdiPless

end FourCosetAndBrualdiPless

section Witnesses

/-- Non-vacuity witness at length `8`: the `[8, 4, 2]` Type I code `D₄ ⊕ D₄` admits a Type II
self-dual neighbor. -/
theorem exists_isTypeI_and_isTypeII_areNeighbors :
    ∃ C₁ C₂ : LinearCode (ZMod 2) (Fin 4 ⊕ Fin 4),
      IsTypeI C₁ ∧ TauCeti.BinaryCode.IsTypeII C₂ ∧ AreNeighbors C₁ C₂ := by
  let G : Matrix (Fin 2) (Fin 4) (ZMod 2) :=
    Matrix.of fun r c ↦ if r.val * 2 ≤ c.val ∧ c.val < r.val * 2 + 2 then 1 else 0
  let D : LinearCode (ZMod 2) (Fin 4) := G.generatedBy
  have hrow : LinearIndependent (ZMod 2) G.row := by
    rw [Fintype.linearIndependent_iff]
    intro a ha r
    have h := congrFun ha ⟨r.val * 2, by omega⟩
    fin_cases r <;> simpa [G, Fin.sum_univ_two] using h
  have hSO : D.IsSelfOrthogonal :=
    (Matrix.generatedBy_isSelfOrthogonal_iff_mul_transpose_eq_zero G).mpr <| by
      ext r s
      fin_cases r <;> fin_cases s <;> decide
  have hdim : Module.finrank (ZMod 2) D = 2 := by
    have hfe : Module.finrank (ZMod 2) D =
        Module.finrank (ZMod 2) (Submodule.span (ZMod 2) (Set.range G.row)) :=
      LinearEquiv.finrank_eq (LinearEquiv.ofEq _ _ (Matrix.generatedBy_eq_span_rows G))
    rw [hfe, finrank_span_eq_card hrow, Fintype.card_fin]
  have hSD : D.IsSelfDual :=
    hSO.isSelfDual_of_card_le_two_mul_finrank (by rw [hdim, Fintype.card_fin])
  let C₁ : LinearCode (ZMod 2) (Fin 4 ⊕ Fin 4) := D.directSum D
  have hC₁_SD : C₁.IsSelfDual := Submodule.isSelfDual_directSum_iff.mpr ⟨hSD, hSD⟩
  have hrow0 : G.row 0 ∈ D := by
    rw [show D = Submodule.span (ZMod 2) (Set.range G.row) from
      Matrix.generatedBy_eq_span_rows G]
    exact Submodule.subset_span ⟨0, rfl⟩
  have hw0 : Sum.elim (G.row 0) 0 ∈ C₁ :=
    Submodule.mem_directSum_iff.mpr ⟨hrow0, D.zero_mem⟩
  have hwt0 : hammingNorm (Sum.elim (G.row 0) (0 : Fin 4 → ZMod 2)) = 2 := by
    decide
  have hC₁_I : IsTypeI C₁ := by
    rw [isTypeI_iff]
    refine ⟨hC₁_SD, fun hde ↦ ?_⟩
    have h4 := TauCeti.BinaryCode.isDoublyEven_iff.mp hde _ hw0
    rw [hwt0] at h4
    exact (by decide : ¬ 4 ∣ 2) h4
  have hn8 : 8 ∣ Fintype.card (Fin 4 ⊕ Fin 4) := by decide
  have hn4 : 4 ∣ Fintype.card (Fin 4 ⊕ Fin 4) := by decide
  obtain ⟨C₂, _, hN₂, _, _, _, _, _, h8, _⟩ :=
    exists_two_neighbors_sharing_doublyEvenSubcode_of_four_dvd hC₁_I hn4
  exact ⟨C₁, C₂, hC₁_I, (h8 hn8).1, hN₂⟩

/-- Non-vacuity and sharpness witness at length `2`: the `[2, 1, 2]` repetition code is Type I
and admits no self-dual neighbors. -/
theorem exists_isTypeI_not_exists_areNeighbors :
    ∃ C : LinearCode (ZMod 2) (Fin 2), IsTypeI C ∧ ¬ ∃ C', AreNeighbors C C' := by
  let C := TauCeti.repetitionCode (ZMod 2) (Fin 2)
  have hSD : C.IsSelfDual := by
    rw [Submodule.isSelfDual_iff]
    apply le_antisymm
    · intro x hx
      rw [TauCeti.euclideanDual_repetitionCode, TauCeti.mem_singleParityCheckCode]
      obtain ⟨a, rfl⟩ := (TauCeti.mem_repetitionCode (ZMod 2) (Fin 2)).mp hx
      rcases zmod2_eq_zero_or_one a with rfl | rfl <;> decide
    · intro x hx
      rw [TauCeti.euclideanDual_repetitionCode, TauCeti.mem_singleParityCheckCode,
        Fin.sum_univ_two, zmod2_add_eq_zero_iff] at hx
      exact (TauCeti.mem_repetitionCode (ZMod 2) (Fin 2)).mpr
        ⟨x 0, funext fun i ↦ by fin_cases i <;> simp [hx]⟩
  have hC_I : IsTypeI C := by
    rw [isTypeI_iff]
    refine ⟨hSD, fun hde ↦ ?_⟩
    have h1 : (1 : Fin 2 → ZMod 2) ∈ C := TauCeti.BinaryCode.one_mem_of_isSelfDual hSD
    have h4 := TauCeti.BinaryCode.isDoublyEven_iff.mp hde 1 h1
    have hwt : hammingNorm (1 : Fin 2 → ZMod 2) = 2 := by decide
    rw [hwt] at h4
    exact (by decide : ¬ 4 ∣ 2) h4
  exact ⟨C, hC_I, not_exists_areNeighbors_of_card_eq_two (Fintype.card_fin 2)⟩

end Witnesses

end Coding
