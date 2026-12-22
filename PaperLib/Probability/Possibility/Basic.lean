module

public import Mathlib.Basic.ENNReal.Real
public import Mathlib.Data.Finset.Lattice.Fold
public import Mathlib.Data.Set.Finite.Basic
import Mathlib.Data.Fintype.Lattice
import Mathlib.Tactic.Linarith

/-!
# Elementary Possibility Measures, Conjugate Necessity, and Finitely Additive Contrast

This module develops the axiomatic calculus of elementary possibility measures, conjugate necessity
measures, and finitely additive probability charges on arbitrary sample spaces:

1. **Elementary possibility measures and conjugate necessity**: real-valued
   (`ProbabilityTheory.IsPossibilityMeasure`) and extended-nonnegative-real-valued
   (`ProbabilityTheory.IsENNRealPossibilityMeasure`) possibility set functions defined from
   empty-set vanishing, full-space normalization, and binary union maxitivity; automatic
   monotonicity, unit-interval bounds, carrier nonemptiness, finite-union maxitivity, preimage
   pushforwards, exhaustive complement dichotomy, and conjugate necessity calculus
   (`ProbabilityTheory.necessity`) including involutive duality, finite-intersection minitivity,
   complement-minimum vanishing, and preimage commutation.
2. **Contrast with finitely additive probability**: `ProbabilityTheory.IsFinitelyAdditiveProb` with
   binary inclusion-exclusion `P (A ∪ B) + P (A ∩ B) = P A + P B`, contrasted with the global
   impossibility of unrestricted binary additivity
   (`ProbabilityTheory.not_exists_unrestricted_additive_setFun`).
3. **Bundled possibility measures**: `ProbabilityTheory.PossibilityMeasure` equipped with `FunLike`,
   extensionality, Dirac point-mass possibility measures
   (`ProbabilityTheory.PossibilityMeasure.dirac`), and functorial preimage pushforwards
   (`ProbabilityTheory.PossibilityMeasure.map`).

## Main declarations

* `ProbabilityTheory.IsPossibilityMeasure`, `ProbabilityTheory.IsENNRealPossibilityMeasure`:
  elementary real and `ℝ≥0∞` possibility measure typeclasses.
* `ProbabilityTheory.necessity`, `ProbabilityTheory.one_sub_necessity_compl`,
  `ProbabilityTheory.necessity_biInter_finset`, `ProbabilityTheory.necessity_min_compl_eq_zero`:
  conjugate necessity duality, finite-intersection minitivity, and complement dichotomy.
* `ProbabilityTheory.IsFinitelyAdditiveProb`,
  `ProbabilityTheory.IsFinitelyAdditiveProb.union_add_inter`,
  `ProbabilityTheory.not_exists_unrestricted_additive_setFun`: finitely additive inclusion-exclusion
  and impossibility of unrestricted union additivity.
* `ProbabilityTheory.PossibilityMeasure`, `ProbabilityTheory.PossibilityMeasure.map`,
  `ProbabilityTheory.PossibilityMeasure.dirac`: bundled possibility measures and pushforwards.

## References

* Oliver J. Maclaren, *Is profile likelihood a true likelihood? An argument in favor*,
  arXiv:1801.04369 (2018) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Set
open scoped ENNReal NNReal

namespace ProbabilityTheory

/-! ### 1. Elementary possibility measures, conjugate necessity, and additive contrast -/

section ElementaryPossibility
variable {Ω : Type*}

/-- An elementary real-valued possibility measure on `Ω` is a set function `P : Set Ω → ℝ`
assigning `0` to `∅`, `1` to `Set.univ`, and `max (P A) (P B)` to every binary union `A ∪ B`. -/
class IsPossibilityMeasure (P : Set Ω → ℝ) : Prop where
  /-- The empty event has possibility zero. -/
  map_empty : P ∅ = 0
  /-- The full sample space has possibility one. -/
  map_univ : P Set.univ = 1
  /-- Binary union maxitivity holds unconditionally for all `A, B : Set Ω`. -/
  map_union : ∀ A B : Set Ω, P (A ∪ B) = max (P A) (P B)

/-- Unfolding characterization of `IsPossibilityMeasure`. -/
theorem isPossibilityMeasure_def (P : Set Ω → ℝ) :
    IsPossibilityMeasure P ↔
      P ∅ = 0 ∧ P Set.univ = 1 ∧ ∀ A B : Set Ω, P (A ∪ B) = max (P A) (P B) :=
  ⟨fun h ↦ ⟨h.map_empty, h.map_univ, h.map_union⟩, fun ⟨h0, h1, hu⟩ ↦ ⟨h0, h1, hu⟩⟩

/-- Logical characterization of `IsPossibilityMeasure` by its three defining axioms. -/
@[simp, grind =] theorem isPossibilityMeasure_iff {P : Set Ω → ℝ} :
    IsPossibilityMeasure P ↔
      P ∅ = 0 ∧ P Set.univ = 1 ∧ ∀ A B : Set Ω, P (A ∪ B) = max (P A) (P B) :=
  isPossibilityMeasure_def P

/-- An elementary possibility measure vanishes on `∅`. -/
theorem IsPossibilityMeasure.empty {P : Set Ω → ℝ} (hP : IsPossibilityMeasure P) : P ∅ = 0 :=
  hP.map_empty

/-- An elementary possibility measure assigns `1` to `Set.univ`. -/
theorem IsPossibilityMeasure.univ {P : Set Ω → ℝ} (hP : IsPossibilityMeasure P) : P Set.univ = 1 :=
  hP.map_univ

/-- Binary union maxitivity `P (A ∪ B) = max (P A) (P B)` for an elementary possibility measure. -/
theorem IsPossibilityMeasure.union {P : Set Ω → ℝ} (hP : IsPossibilityMeasure P) (A B : Set Ω) :
    P (A ∪ B) = max (P A) (P B) := hP.map_union A B

/-- Monotonicity of an elementary possibility measure deduced solely from binary maxitivity. -/
theorem IsPossibilityMeasure.mono {P : Set Ω → ℝ} (hP : IsPossibilityMeasure P)
    {A B : Set Ω} (h : A ⊆ B) : P A ≤ P B := by
  rw [← Set.union_eq_right.mpr h, hP.map_union]; exact le_max_left (P A) (P B)

/-- Nonnegativity `0 ≤ P A` deduced from `P ∅ = 0` and monotonicity. -/
theorem IsPossibilityMeasure.nonneg {P : Set Ω → ℝ} (hP : IsPossibilityMeasure P) (A : Set Ω) :
    0 ≤ P A := by rw [← hP.map_empty]; exact hP.mono (Set.empty_subset A)

/-- Upper bound `P A ≤ 1` deduced from `P Set.univ = 1` and monotonicity. -/
theorem IsPossibilityMeasure.le_one {P : Set Ω → ℝ} (hP : IsPossibilityMeasure P) (A : Set Ω) :
    P A ≤ 1 := by rw [← hP.map_univ]; exact hP.mono (Set.subset_univ A)

/-- Every event possibility `P A` lies in the unit interval `[0, 1]`. -/
theorem IsPossibilityMeasure.mem_Icc {P : Set Ω → ℝ} (hP : IsPossibilityMeasure P) (A : Set Ω) :
    P A ∈ Set.Icc 0 1 := ⟨hP.nonneg A, hP.le_one A⟩

/-- Any carrier `Ω` admitting an elementary possibility measure is nonempty. -/
theorem IsPossibilityMeasure.nonempty {P : Set Ω → ℝ} (hP : IsPossibilityMeasure P) :
    Nonempty Ω := by
  by_contra h
  have huniv : (Set.univ : Set Ω) = ∅ := Set.univ_eq_empty_iff.mpr (not_nonempty_iff.mp h)
  exact one_ne_zero (by rw [← hP.map_univ, huniv, hP.map_empty])

/-- Complement maximum identity `max (P A) (P Aᶜ) = 1` for an elementary possibility measure. -/
theorem IsPossibilityMeasure.max_compl_eq_one {P : Set Ω → ℝ}
    (hP : IsPossibilityMeasure P) (A : Set Ω) : max (P A) (P Aᶜ) = 1 := by
  rw [← hP.map_union, Set.union_compl_self, hP.map_univ]

/-- Dichotomy law for possibility measures: for every event `A`, either `P A = 1` or `P Aᶜ = 1`. -/
theorem IsPossibilityMeasure.eq_one_or_compl_eq_one {P : Set Ω → ℝ}
    (hP : IsPossibilityMeasure P) (A : Set Ω) : P A = 1 ∨ P Aᶜ = 1 := by
  have hmax := hP.max_compl_eq_one A
  rcases max_choice (P A) (P Aᶜ) with h | h
  · exact Or.inl (h.symm.trans hmax)
  · exact Or.inr (h.symm.trans hmax)

private lemma biUnion_cons_eq {ι : Type*} (a : ι) (t : Finset ι) (hat : a ∉ t) (f : ι → Set Ω) :
    (⋃ i ∈ Finset.cons a t hat, f i) = f a ∪ ⋃ i ∈ t, f i := by ext ω; simp

private lemma biInter_cons_eq {ι : Type*} (a : ι) (t : Finset ι) (hat : a ∉ t) (f : ι → Set Ω) :
    (⋂ i ∈ Finset.cons a t hat, f i) = f a ∩ ⋂ i ∈ t, f i := by ext ω; simp

/-- Finite-union maxitivity over an arbitrary `Finset` expressed via `Finset.fold max 0`. -/
theorem IsPossibilityMeasure.biUnion_finset {ι : Type*} {P : Set Ω → ℝ}
    (hP : IsPossibilityMeasure P) (s : Finset ι) (f : ι → Set Ω) :
    P (⋃ i ∈ s, f i) = s.fold max 0 (fun i ↦ P (f i)) := by
  induction s using Finset.cons_induction with
  | empty =>
    rw [show (⋃ i ∈ (∅ : Finset ι), f i) = ∅ by ext; simp, hP.map_empty, Finset.fold_empty]
  | cons a t hat ih => rw [biUnion_cons_eq, hP.map_union, ih, Finset.fold_cons]

/-- Finite-union maxitivity over a nonempty `Finset` expressed via `Finset.sup'`. -/
theorem IsPossibilityMeasure.biUnion_finset_eq_sup' {ι : Type*} {P : Set Ω → ℝ}
    (hP : IsPossibilityMeasure P) {s : Finset ι} (hs : s.Nonempty) (f : ι → Set Ω) :
    P (⋃ i ∈ s, f i) = s.sup' hs (fun i ↦ P (f i)) := by
  induction hs using Finset.Nonempty.cons_induction with
  | singleton a => simp
  | cons a t hat ht ih => rw [biUnion_cons_eq, hP.map_union, ih, Finset.sup'_cons ht]

/-- Preimage pullback (pushforward of possibility) along any map `T : Ω → Ω'` preserves
`IsPossibilityMeasure`. -/
theorem IsPossibilityMeasure.comp_preimage {Ω' : Type*} {P : Set Ω → ℝ}
    (hP : IsPossibilityMeasure P) (T : Ω → Ω') :
    IsPossibilityMeasure (fun B : Set Ω' ↦ P (T ⁻¹' B)) where
  map_empty := by simpa using hP.map_empty
  map_univ := by simpa using hP.map_univ
  map_union A B := by simpa [Set.preimage_union] using hP.map_union (T ⁻¹' A) (T ⁻¹' B)

/-- The conjugate **necessity** function `N(A) := 1 - P(Aᶜ)` associated with `P : Set Ω → ℝ`. -/
def necessity (P : Set Ω → ℝ) (A : Set Ω) : ℝ := 1 - P Aᶜ

/-- Function-level unfolding of `necessity P`. -/
theorem necessity_def (P : Set Ω → ℝ) : necessity P = fun A ↦ 1 - P Aᶜ := rfl

/-- Pointwise evaluation formula `necessity P A = 1 - P Aᶜ`. -/
theorem necessity_apply (P : Set Ω → ℝ) (A : Set Ω) : necessity P A = 1 - P Aᶜ := rfl

/-- Complement-duality sum identity `necessity P A + P Aᶜ = 1`. -/
@[simp, grind =] theorem necessity_add_poss_compl (P : Set Ω → ℝ) (A : Set Ω) :
    necessity P A + P Aᶜ = 1 := sub_add_cancel 1 (P Aᶜ)

/-- Involutive duality `1 - necessity P Aᶜ = P A` recovering `P` from its conjugate necessity. -/
@[simp, grind =] theorem one_sub_necessity_compl (P : Set Ω → ℝ) (A : Set Ω) :
    1 - necessity P Aᶜ = P A := by rw [necessity_apply, compl_compl, sub_sub_cancel]

/-- Applying `necessity` twice recovers the original set function `P`. -/
@[simp, grind =] theorem necessity_necessity (P : Set Ω → ℝ) (A : Set Ω) :
    necessity (necessity P) A = P A := one_sub_necessity_compl P A

/-- Preimage commutation `necessity (fun C ↦ P (T ⁻¹' C)) B = necessity P (T ⁻¹' B)`. -/
theorem necessity_comp_preimage {Ω' : Type*} (P : Set Ω → ℝ) (T : Ω → Ω') (B : Set Ω') :
    necessity (fun C : Set Ω' ↦ P (T ⁻¹' C)) B = necessity P (T ⁻¹' B) := rfl

/-- Under `IsPossibilityMeasure P`, the necessity of `∅` is `0`. -/
@[simp, grind =] theorem necessity_empty (P : Set Ω → ℝ) [hP : IsPossibilityMeasure P] :
    necessity P ∅ = 0 := by rw [necessity_apply, Set.compl_empty, hP.map_univ, sub_self]

/-- Under `IsPossibilityMeasure P`, the necessity of `Set.univ` is `1`. -/
@[simp, grind =] theorem necessity_univ (P : Set Ω → ℝ) [hP : IsPossibilityMeasure P] :
    necessity P Set.univ = 1 := by rw [necessity_apply, Set.compl_univ, hP.map_empty, sub_zero]

/-- Binary intersection minitivity `necessity P (A ∩ B) = min (necessity P A) (necessity P B)`
dual to union maxitivity. -/
@[simp, grind =] theorem necessity_inter {P : Set Ω → ℝ} [hP : IsPossibilityMeasure P]
    (A B : Set Ω) : necessity P (A ∩ B) = min (necessity P A) (necessity P B) := by
  rw [necessity_apply, necessity_apply, necessity_apply, Set.compl_inter, hP.map_union]
  rcases le_total (P Aᶜ) (P Bᶜ) with h | h
  · rw [max_eq_right h, min_eq_right (sub_le_sub_left h 1)]
  · rw [max_eq_left h, min_eq_left (sub_le_sub_left h 1)]

/-- Finite-intersection minitivity over an arbitrary `Finset` expressed via `Finset.fold min 1`. -/
theorem necessity_biInter_finset {ι : Type*} {P : Set Ω → ℝ} [IsPossibilityMeasure P]
    (s : Finset ι) (f : ι → Set Ω) :
    necessity P (⋂ i ∈ s, f i) = s.fold min 1 (fun i ↦ necessity P (f i)) := by
  induction s using Finset.cons_induction with
  | empty =>
    rw [show (⋂ i ∈ (∅ : Finset ι), f i) = Set.univ by ext; simp, necessity_univ,
      Finset.fold_empty]
  | cons a t hat ih => rw [biInter_cons_eq, necessity_inter, ih, Finset.fold_cons]

/-- Finite-intersection minitivity over a nonempty `Finset` expressed via `Finset.inf'`. -/
theorem necessity_biInter_finset_eq_inf' {ι : Type*} {P : Set Ω → ℝ} [IsPossibilityMeasure P]
    {s : Finset ι} (hs : s.Nonempty) (f : ι → Set Ω) :
    necessity P (⋂ i ∈ s, f i) = s.inf' hs (fun i ↦ necessity P (f i)) := by
  induction hs using Finset.Nonempty.cons_induction with
  | singleton a => simp
  | cons a t hat ht ih => rw [biInter_cons_eq, necessity_inter, ih, Finset.inf'_cons ht]

/-- Monotonicity of conjugate necessity under `IsPossibilityMeasure P`. -/
theorem necessity_mono {P : Set Ω → ℝ} [hP : IsPossibilityMeasure P]
    {A B : Set Ω} (h : A ⊆ B) : necessity P A ≤ necessity P B :=
  sub_le_sub_left (hP.mono (Set.compl_subset_compl.mpr h)) 1

/-- Nonnegativity `0 ≤ necessity P A` under `IsPossibilityMeasure P`. -/
theorem necessity_nonneg (P : Set Ω → ℝ) [hP : IsPossibilityMeasure P] (A : Set Ω) :
    0 ≤ necessity P A := sub_nonneg.mpr (hP.le_one Aᶜ)

/-- Upper bound `necessity P A ≤ 1` under `IsPossibilityMeasure P`. -/
theorem necessity_le_one (P : Set Ω → ℝ) [hP : IsPossibilityMeasure P] (A : Set Ω) :
    necessity P A ≤ 1 := sub_le_self 1 (hP.nonneg Aᶜ)

/-- Every conjugate necessity value lies in `[0, 1]`. -/
theorem necessity_mem_Icc (P : Set Ω → ℝ) [IsPossibilityMeasure P] (A : Set Ω) :
    necessity P A ∈ Set.Icc 0 1 := ⟨necessity_nonneg P A, necessity_le_one P A⟩

/-- Complement minimum identity `min (necessity P A) (necessity P Aᶜ) = 0`. -/
theorem necessity_min_compl_eq_zero {P : Set Ω → ℝ} [IsPossibilityMeasure P] (A : Set Ω) :
    min (necessity P A) (necessity P Aᶜ) = 0 := by
  rw [← necessity_inter, Set.inter_compl_self, necessity_empty]

/-- Dichotomy for conjugate necessity: either `necessity P A = 0` or `necessity P Aᶜ = 0`. -/
theorem necessity_eq_zero_or_compl_eq_zero {P : Set Ω → ℝ} [IsPossibilityMeasure P] (A : Set Ω) :
    necessity P A = 0 ∨ necessity P Aᶜ = 0 := by
  have hmin := necessity_min_compl_eq_zero (P := P) A
  rcases min_choice (necessity P A) (necessity P Aᶜ) with h | h
  · exact Or.inl (h.symm.trans hmin)
  · exact Or.inr (h.symm.trans hmin)

/-- Strict positivity `0 < necessity P A` forces full possibility `P A = 1`. -/
theorem poss_eq_one_of_necessity_pos {P : Set Ω → ℝ} [hP : IsPossibilityMeasure P]
    {A : Set Ω} (h : 0 < necessity P A) : P A = 1 := by
  rcases hP.eq_one_or_compl_eq_one A with hA | hAc
  · exact hA
  · rw [necessity_apply, hAc, sub_self] at h; exact absurd h (lt_irrefl 0)

/-- Sub-unit possibility `P A < 1` forces vanishing necessity `necessity P A = 0`. -/
theorem necessity_eq_zero_of_poss_lt_one {P : Set Ω → ℝ} [IsPossibilityMeasure P]
    {A : Set Ω} (h : P A < 1) : necessity P A = 0 := by
  by_contra hne
  exact h.ne (poss_eq_one_of_necessity_pos (lt_of_le_of_ne (necessity_nonneg P A) (Ne.symm hne)))

/-- Conjugate necessity never exceeds possibility: `necessity P A ≤ P A` for every `A : Set Ω`. -/
theorem necessity_le_poss (P : Set Ω → ℝ) [hP : IsPossibilityMeasure P] (A : Set Ω) :
    necessity P A ≤ P A := by
  rcases hP.eq_one_or_compl_eq_one A with hA | hAc
  · exact (necessity_le_one P A).trans_eq hA.symm
  · rw [necessity_apply, hAc, sub_self]; exact hP.nonneg A

/-- An `ℝ≥0∞`-valued elementary possibility measure on `Ω` satisfies `P ∅ = 0`,
`P Set.univ = 1`, and `P (A ∪ B) = max (P A) (P B)` for all `A, B : Set Ω`. -/
class IsENNRealPossibilityMeasure (P : Set Ω → ℝ≥0∞) : Prop where
  /-- The empty event has possibility zero. -/
  map_empty : P ∅ = 0
  /-- The full sample space has possibility one. -/
  map_univ : P Set.univ = 1
  /-- Binary union maxitivity holds unconditionally for all `A, B : Set Ω`. -/
  map_union : ∀ A B : Set Ω, P (A ∪ B) = max (P A) (P B)

/-- Unfolding characterization of `IsENNRealPossibilityMeasure`. -/
theorem isENNRealPossibilityMeasure_def (P : Set Ω → ℝ≥0∞) :
    IsENNRealPossibilityMeasure P ↔
      P ∅ = 0 ∧ P Set.univ = 1 ∧ ∀ A B : Set Ω, P (A ∪ B) = max (P A) (P B) :=
  ⟨fun h ↦ ⟨h.map_empty, h.map_univ, h.map_union⟩, fun ⟨h0, h1, hu⟩ ↦ ⟨h0, h1, hu⟩⟩

/-- Logical characterization of `IsENNRealPossibilityMeasure` by its three defining axioms. -/
@[simp, grind =] theorem isENNRealPossibilityMeasure_iff {P : Set Ω → ℝ≥0∞} :
    IsENNRealPossibilityMeasure P ↔
      P ∅ = 0 ∧ P Set.univ = 1 ∧ ∀ A B : Set Ω, P (A ∪ B) = max (P A) (P B) :=
  isENNRealPossibilityMeasure_def P

/-- An `ℝ≥0∞`-valued possibility measure vanishes on `∅`. -/
theorem IsENNRealPossibilityMeasure.empty {P : Set Ω → ℝ≥0∞}
    (hP : IsENNRealPossibilityMeasure P) : P ∅ = 0 := hP.map_empty

/-- An `ℝ≥0∞`-valued possibility measure assigns `1` to `Set.univ`. -/
theorem IsENNRealPossibilityMeasure.univ {P : Set Ω → ℝ≥0∞}
    (hP : IsENNRealPossibilityMeasure P) : P Set.univ = 1 := hP.map_univ

/-- Binary union maxitivity for an `ℝ≥0∞`-valued possibility measure. -/
theorem IsENNRealPossibilityMeasure.union {P : Set Ω → ℝ≥0∞}
    (hP : IsENNRealPossibilityMeasure P) (A B : Set Ω) :
    P (A ∪ B) = max (P A) (P B) := hP.map_union A B

/-- Monotonicity of an `ℝ≥0∞`-valued possibility measure. -/
theorem IsENNRealPossibilityMeasure.mono {P : Set Ω → ℝ≥0∞}
    (hP : IsENNRealPossibilityMeasure P) {A B : Set Ω} (h : A ⊆ B) : P A ≤ P B := by
  rw [← Set.union_eq_right.mpr h, hP.map_union]; exact le_max_left (P A) (P B)

/-- Upper bound `P A ≤ 1` for an `ℝ≥0∞`-valued possibility measure. -/
theorem IsENNRealPossibilityMeasure.le_one {P : Set Ω → ℝ≥0∞}
    (hP : IsENNRealPossibilityMeasure P) (A : Set Ω) : P A ≤ 1 := by
  rw [← hP.map_univ]; exact hP.mono (Set.subset_univ A)

/-- Every value of an `ℝ≥0∞`-valued possibility measure lies in `Set.Icc 0 1`. -/
theorem IsENNRealPossibilityMeasure.mem_Icc {P : Set Ω → ℝ≥0∞}
    (hP : IsENNRealPossibilityMeasure P) (A : Set Ω) : P A ∈ Set.Icc 0 1 := ⟨zero_le, hP.le_one A⟩

/-- Any carrier `Ω` admitting an `ℝ≥0∞`-valued possibility measure is nonempty. -/
theorem IsENNRealPossibilityMeasure.nonempty {P : Set Ω → ℝ≥0∞}
    (hP : IsENNRealPossibilityMeasure P) : Nonempty Ω := by
  by_contra h
  have huniv : (Set.univ : Set Ω) = ∅ := Set.univ_eq_empty_iff.mpr (not_nonempty_iff.mp h)
  exact one_ne_zero (by rw [← hP.map_univ, huniv, hP.map_empty])

/-- Dichotomy `P A = 1 ∨ P Aᶜ = 1` for an `ℝ≥0∞`-valued possibility measure. -/
theorem IsENNRealPossibilityMeasure.eq_one_or_compl_eq_one {P : Set Ω → ℝ≥0∞}
    (hP : IsENNRealPossibilityMeasure P) (A : Set Ω) : P A = 1 ∨ P Aᶜ = 1 := by
  have hmax : max (P A) (P Aᶜ) = 1 := by
    rw [← hP.map_union, Set.union_compl_self, hP.map_univ]
  rcases max_choice (P A) (P Aᶜ) with h | h
  · exact Or.inl (h.symm.trans hmax)
  · exact Or.inr (h.symm.trans hmax)

/-- Preimage pullback of an `ℝ≥0∞`-valued possibility measure along `T : Ω → Ω'`. -/
theorem IsENNRealPossibilityMeasure.comp_preimage {Ω' : Type*} {P : Set Ω → ℝ≥0∞}
    (hP : IsENNRealPossibilityMeasure P) (T : Ω → Ω') :
    IsENNRealPossibilityMeasure (fun B : Set Ω' ↦ P (T ⁻¹' B)) where
  map_empty := by simpa using hP.map_empty
  map_univ := by simpa using hP.map_univ
  map_union A B := by simpa [Set.preimage_union] using hP.map_union (T ⁻¹' A) (T ⁻¹' B)

/-- Finite-union maxitivity `P (⋃ i ∈ s, f i) = s.sup (fun i ↦ P (f i))` in `ℝ≥0∞`. -/
theorem IsENNRealPossibilityMeasure.biUnion_finset {ι : Type*} {P : Set Ω → ℝ≥0∞}
    (hP : IsENNRealPossibilityMeasure P) (s : Finset ι) (f : ι → Set Ω) :
    P (⋃ i ∈ s, f i) = s.sup (fun i ↦ P (f i)) := by
  induction s using Finset.cons_induction with
  | empty =>
    rw [show (⋃ i ∈ (∅ : Finset ι), f i) = ∅ by ext; simp, hP.map_empty, Finset.sup_empty]
    rfl
  | cons a t hat ih => rw [biUnion_cons_eq, hP.map_union, ih, Finset.sup_cons]

/-- Composing a real-valued possibility measure with `ENNReal.ofReal` yields an
`ℝ≥0∞`-valued possibility measure. -/
theorem IsPossibilityMeasure.isENNRealPossibilityMeasure_ofReal {P : Set Ω → ℝ}
    (hP : IsPossibilityMeasure P) :
    IsENNRealPossibilityMeasure (fun A ↦ ENNReal.ofReal (P A)) where
  map_empty := by simp [hP.empty]
  map_univ := by simp [hP.univ]
  map_union A B := by
    rw [hP.map_union]
    rcases le_total (P A) (P B) with h | h
    · rw [max_eq_right h, max_eq_right (ENNReal.ofReal_le_ofReal h)]
    · rw [max_eq_left h, max_eq_left (ENNReal.ofReal_le_ofReal h)]

/-- A finitely additive probability on `Set Ω` is a nonnegative normalized set function that is
additive on **disjoint** pairs of events. -/
class IsFinitelyAdditiveProb (P : Set Ω → ℝ) : Prop where
  /-- Empty event has probability zero. -/
  map_empty : P ∅ = 0
  /-- Full space has probability one. -/
  map_univ : P Set.univ = 1
  /-- Every event has nonnegative probability. -/
  map_nonneg : ∀ A : Set Ω, 0 ≤ P A
  /-- Disjoint binary union additivity. -/
  map_union_disjoint : ∀ A B : Set Ω, Disjoint A B → P (A ∪ B) = P A + P B

/-- Unfolding characterization of `IsFinitelyAdditiveProb`. -/
theorem isFinitelyAdditiveProb_def (P : Set Ω → ℝ) :
    IsFinitelyAdditiveProb P ↔
      P ∅ = 0 ∧ P Set.univ = 1 ∧ (∀ A : Set Ω, 0 ≤ P A) ∧
        ∀ A B : Set Ω, Disjoint A B → P (A ∪ B) = P A + P B :=
  ⟨fun h ↦ ⟨h.map_empty, h.map_univ, h.map_nonneg, h.map_union_disjoint⟩,
    fun ⟨h0, h1, hn, hd⟩ ↦ ⟨h0, h1, hn, hd⟩⟩

/-- Logical characterization of `IsFinitelyAdditiveProb` by its four axioms. -/
@[simp, grind =] theorem isFinitelyAdditiveProb_iff {P : Set Ω → ℝ} :
    IsFinitelyAdditiveProb P ↔
      P ∅ = 0 ∧ P Set.univ = 1 ∧ (∀ A : Set Ω, 0 ≤ P A) ∧
        ∀ A B : Set Ω, Disjoint A B → P (A ∪ B) = P A + P B :=
  isFinitelyAdditiveProb_def P

/-- Any carrier `Ω` admitting a finitely additive probability is nonempty. -/
theorem IsFinitelyAdditiveProb.nonempty {P : Set Ω → ℝ} (hP : IsFinitelyAdditiveProb P) :
    Nonempty Ω := by
  by_contra h
  rw [not_nonempty_iff] at h
  have huniv : (Set.univ : Set Ω) = ∅ := Set.univ_eq_empty_iff.mpr h
  have h10 : (1 : ℝ) = 0 := by rw [← hP.map_univ, huniv, hP.map_empty]
  exact one_ne_zero h10

/-- Monotonicity of a finitely additive probability on `Set Ω`. -/
theorem IsFinitelyAdditiveProb.mono {P : Set Ω → ℝ} (hP : IsFinitelyAdditiveProb P)
    {A B : Set Ω} (h : A ⊆ B) : P A ≤ P B := by
  have hdecomp : A ∪ (B \ A) = B := Set.union_sdiff_cancel h
  rw [← hdecomp, hP.map_union_disjoint A (B \ A) disjoint_sdiff_self_right]
  linarith [hP.map_nonneg (B \ A)]

/-- Upper bound `P A ≤ 1` for a finitely additive probability. -/
theorem IsFinitelyAdditiveProb.le_one {P : Set Ω → ℝ} (hP : IsFinitelyAdditiveProb P)
    (A : Set Ω) : P A ≤ 1 := by
  rw [← hP.map_univ]; exact hP.mono (Set.subset_univ A)

/-- Complement law `P Aᶜ = 1 - P A` for a finitely additive probability. -/
theorem IsFinitelyAdditiveProb.map_compl {P : Set Ω → ℝ} (hP : IsFinitelyAdditiveProb P)
    (A : Set Ω) : P Aᶜ = 1 - P A := by
  have hu : P (A ∪ Aᶜ) = P A + P Aᶜ := hP.map_union_disjoint A Aᶜ disjoint_compl_right
  rw [Set.union_compl_self, hP.map_univ] at hu
  linarith

/-- Binary inclusion-exclusion `P (A ∪ B) + P (A ∩ B) = P A + P B` for a finitely additive
probability. -/
theorem IsFinitelyAdditiveProb.union_add_inter {P : Set Ω → ℝ}
    (hP : IsFinitelyAdditiveProb P) (A B : Set Ω) :
    P (A ∪ B) + P (A ∩ B) = P A + P B := by
  have hA : P A = P (A \ B) + P (A ∩ B) := calc
    P A = P ((A \ B) ∪ (A ∩ B)) := by rw [sdiff_union_inter]
    _ = P (A \ B) + P (A ∩ B) := hP.map_union_disjoint (A \ B) (A ∩ B)
        (disjoint_of_subset_right Set.inter_subset_right disjoint_sdiff_left)
  have hAB : P (A ∪ B) = P (A \ B) + P B := calc
    P (A ∪ B) = P ((A \ B) ∪ B) := by rw [sdiff_union_self]
    _ = P (A \ B) + P B := hP.map_union_disjoint (A \ B) B disjoint_sdiff_left
  linarith

/-- No set function `P : Set Ω → ℝ` on any carrier `Ω` can satisfy `P ∅ = 0`, `P Set.univ = 1`,
and unrestricted binary additivity `P (A ∪ B) = P A + P B` for all (not necessarily disjoint)
`A, B : Set Ω`, contrasting additive probability with unconditional maxitivity. -/
theorem not_exists_unrestricted_additive_setFun (Ω : Type*) :
    ¬ ∃ P : Set Ω → ℝ,
      P ∅ = 0 ∧ P Set.univ = 1 ∧ ∀ A B : Set Ω, P (A ∪ B) = P A + P B := by
  rintro ⟨P, hP⟩
  have huniv := hP.2.2 Set.univ Set.univ
  rw [Set.union_self, hP.2.1] at huniv
  linarith

end ElementaryPossibility

/-! ### 2. Bundled possibility measures and preimage pushforwards -/

/-- Bundled real-valued possibility measure on the power set of `Ω`. -/
structure PossibilityMeasure (Ω : Type*) where
  /-- Underlying set function `Set Ω → ℝ`. -/
  toFun : Set Ω → ℝ
  /-- Empty event has possibility zero. -/
  map_empty' : toFun ∅ = 0
  /-- Full space has possibility one. -/
  map_univ' : toFun Set.univ = 1
  /-- Binary union maxitivity. -/
  map_union' : ∀ A B : Set Ω, toFun (A ∪ B) = max (toFun A) (toFun B)

/-- Bundle an elementary set function satisfying `IsPossibilityMeasure` as a
`PossibilityMeasure Ω`. -/
def IsPossibilityMeasure.toPossibilityMeasure {Ω : Type*} {P : Set Ω → ℝ}
    (hP : IsPossibilityMeasure P) : PossibilityMeasure Ω :=
  ⟨P, hP.map_empty, hP.map_univ, hP.map_union⟩

namespace PossibilityMeasure
section Basic
variable {Ω Ω' Ω'' : Type*}

/-- `FunLike` coercion identifying `PossibilityMeasure Ω` with set functions `Set Ω → ℝ`. -/
instance instFunLike : FunLike (PossibilityMeasure Ω) (Set Ω) ℝ where
  coe := PossibilityMeasure.toFun
  coe_injective f g h := by cases f; cases g; congr

/-- Pointwise extensionality for `PossibilityMeasure Ω`. -/
@[ext] theorem ext {P Q : PossibilityMeasure Ω} (h : ∀ A : Set Ω, P A = Q A) : P = Q :=
  DFunLike.ext P Q h

/-- Function coercion of an explicitly constructed `PossibilityMeasure`. -/
@[simp, grind =] theorem coe_mk (f : Set Ω → ℝ) (h0 : f ∅ = 0) (h1 : f Set.univ = 1)
    (hu : ∀ A B : Set Ω, f (A ∪ B) = max (f A) (f B)) :
    ⇑(PossibilityMeasure.mk f h0 h1 hu) = f := rfl

/-- Unfolding `toFun` to `DFunLike` coercion. -/
@[simp] theorem toFun_eq_coe (P : PossibilityMeasure Ω) : P.toFun = P := rfl

/-- Every bundled `PossibilityMeasure Ω` satisfies `IsPossibilityMeasure`. -/
instance instIsPossibilityMeasure (P : PossibilityMeasure Ω) : IsPossibilityMeasure P :=
  ⟨P.map_empty', P.map_univ', P.map_union'⟩

/-- Evaluation of `IsPossibilityMeasure.toPossibilityMeasure`. -/
@[simp, grind =] theorem _root_.ProbabilityTheory.IsPossibilityMeasure.toPossibilityMeasure_apply
    {P : Set Ω → ℝ} (hP : IsPossibilityMeasure P) (A : Set Ω) :
    hP.toPossibilityMeasure A = P A := rfl

/-- A bundled possibility measure assigns `0` to `∅`. -/
@[simp, grind =] theorem apply_empty (P : PossibilityMeasure Ω) : P ∅ = 0 := P.map_empty'

/-- A bundled possibility measure assigns `1` to `Set.univ`. -/
@[simp, grind =] theorem apply_univ (P : PossibilityMeasure Ω) : P Set.univ = 1 := P.map_univ'

/-- Binary union maxitivity `P (A ∪ B) = max (P A) (P B)` for `P : PossibilityMeasure Ω`. -/
@[simp, grind =] theorem apply_union (P : PossibilityMeasure Ω) (A B : Set Ω) :
    P (A ∪ B) = max (P A) (P B) := P.map_union' A B

/-- Monotonicity of a bundled possibility measure. -/
theorem mono (P : PossibilityMeasure Ω) {A B : Set Ω} (h : A ⊆ B) : P A ≤ P B :=
  (inferInstance : IsPossibilityMeasure P).mono h

/-- Nonnegativity `0 ≤ P A` of a bundled possibility measure. -/
theorem apply_nonneg (P : PossibilityMeasure Ω) (A : Set Ω) : 0 ≤ P A :=
  (inferInstance : IsPossibilityMeasure P).nonneg A

/-- Upper bound `P A ≤ 1` of a bundled possibility measure. -/
theorem apply_le_one (P : PossibilityMeasure Ω) (A : Set Ω) : P A ≤ 1 :=
  (inferInstance : IsPossibilityMeasure P).le_one A

/-- Every value `P A` of a bundled possibility measure lies in `Set.Icc 0 1`. -/
theorem apply_mem_Icc (P : PossibilityMeasure Ω) (A : Set Ω) : P A ∈ Set.Icc 0 1 :=
  (inferInstance : IsPossibilityMeasure P).mem_Icc A

/-- Existence of a bundled possibility measure on `Ω` implies `Nonempty Ω`. -/
theorem nonempty (P : PossibilityMeasure Ω) : Nonempty Ω :=
  (inferInstance : IsPossibilityMeasure P).nonempty

/-- Dichotomy `P A = 1 ∨ P Aᶜ = 1` for a bundled possibility measure. -/
theorem eq_one_or_compl_eq_one (P : PossibilityMeasure Ω) (A : Set Ω) :
    P A = 1 ∨ P Aᶜ = 1 :=
  (inferInstance : IsPossibilityMeasure P).eq_one_or_compl_eq_one A

/-- Finite-union maxitivity over a `Finset` for a bundled possibility measure. -/
theorem apply_biUnion_finset {ι : Type*} (P : PossibilityMeasure Ω)
    (s : Finset ι) (f : ι → Set Ω) :
    P (⋃ i ∈ s, f i) = s.fold max 0 (fun i ↦ P (f i)) :=
  (inferInstance : IsPossibilityMeasure P).biUnion_finset s f

/-- Pushforward of a possibility measure `P : PossibilityMeasure Ω` along `T : Ω → Ω'`, defined by
`B ↦ P (T ⁻¹' B)`. -/
def map (T : Ω → Ω') (P : PossibilityMeasure Ω) : PossibilityMeasure Ω' :=
  (IsPossibilityMeasure.comp_preimage (inferInstance : IsPossibilityMeasure P) T)
    |>.toPossibilityMeasure

/-- Function-level unfolding of `PossibilityMeasure.map`. -/
theorem map_def (T : Ω → Ω') (P : PossibilityMeasure Ω) :
    ⇑(P.map T) = fun B : Set Ω' ↦ P (T ⁻¹' B) := rfl

/-- Pointwise evaluation of `PossibilityMeasure.map`. -/
@[simp, grind =] theorem map_apply (T : Ω → Ω') (P : PossibilityMeasure Ω) (B : Set Ω') :
    P.map T B = P (T ⁻¹' B) := rfl

/-- Conjugate necessity commutes with `PossibilityMeasure.map` via preimages. -/
@[simp, grind =] theorem necessity_map (T : Ω → Ω') (P : PossibilityMeasure Ω) (B : Set Ω') :
    necessity (P.map T) B = necessity P (T ⁻¹' B) := rfl

/-- Pushing forward along `id` acts as the identity on `PossibilityMeasure Ω`. -/
@[simp] theorem map_id (P : PossibilityMeasure Ω) : P.map id = P := by ext A; simp

/-- Functoriality of `PossibilityMeasure.map` under function composition. -/
theorem map_comp (S : Ω' → Ω'') (T : Ω → Ω') (P : PossibilityMeasure Ω) :
    (P.map T).map S = P.map (S ∘ T) := by ext C; simp [Set.preimage_comp]

/-- Dirac `{0, 1}`-valued possibility measure concentrated at a point `ω₀ : Ω`. -/
noncomputable def dirac (ω₀ : Ω) : PossibilityMeasure Ω where
  toFun A := by classical exact if ω₀ ∈ A then 1 else 0
  map_empty' := by classical simp
  map_univ' := by classical simp
  map_union' A B := by classical by_cases hA : ω₀ ∈ A <;> by_cases hB : ω₀ ∈ B <;> simp [hA, hB]

/-- Pointwise evaluation of `PossibilityMeasure.dirac` via membership `ite`. -/
theorem dirac_apply (ω₀ : Ω) (A : Set Ω) [Decidable (ω₀ ∈ A)] :
    dirac ω₀ A = if ω₀ ∈ A then 1 else 0 := by
  by_cases h : ω₀ ∈ A <;> simp [dirac, h]

/-- Canonical `Inhabited` structure on `PossibilityMeasure Ω` when `[Inhabited Ω]`. -/
noncomputable instance instInhabited [Inhabited Ω] : Inhabited (PossibilityMeasure Ω) :=
  ⟨dirac default⟩

end Basic
end PossibilityMeasure

/-- Every Dirac possibility measure `PossibilityMeasure.dirac ω₀` also satisfies
`IsFinitelyAdditiveProb`, witnessing the intersection of finitely additive probabilities and
possibility measures on `{0, 1}`-valued point masses. -/
theorem isFinitelyAdditiveProb_dirac {Ω : Type*} (ω₀ : Ω) :
    IsFinitelyAdditiveProb (PossibilityMeasure.dirac ω₀) where
  map_empty := by simp
  map_univ := by simp
  map_nonneg A := (PossibilityMeasure.dirac ω₀).apply_nonneg A
  map_union_disjoint A B hAB := by
    classical
    rw [PossibilityMeasure.dirac_apply, PossibilityMeasure.dirac_apply,
      PossibilityMeasure.dirac_apply]
    by_cases hA : ω₀ ∈ A
    · have hB : ω₀ ∉ B := Set.disjoint_left.mp hAB hA
      simp [hA, hB]
    · by_cases hB : ω₀ ∈ B <;> simp [hA, hB]

end ProbabilityTheory
