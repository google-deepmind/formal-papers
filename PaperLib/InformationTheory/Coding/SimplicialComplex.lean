module

public import PaperLib.InformationTheory.Coding.CompletelyRegular
public import Mathlib.Algebra.MvPolynomial.Eval

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Binary Simplicial Complexes, Generating Polynomials, and Disjointness Enumeration

This module develops binary simplicial complexes over $\mathbb{F}_2^m$, single-generator
simplicial complexes, the Chang–Hyun generating polynomial and its character-sum evaluations, and
exact enumeration formulas for disjointness and symmetric-difference configurations of finite
coordinate subsets:

1. **Binary simplicial complexes and maximal elements**:
   `TauCeti.IsSimplicialComplex` (downward-closed subsets of `Fin m → ZMod 2` under coordinate
   support inclusion `PaperLib.InformationTheory.Coding.wordSupport`),
   `TauCeti.IsMaximalSimplicialElement`, the coordinate indicator map `TauCeti.simplicialIndicator`,
   and single-generator simplicial complexes `TauCeti.singleGenSimplicialComplex` with exact
   cardinality and complement formulas.
2. **Chang–Hyun generating polynomial and character sums**:
   `TauCeti.simplicialGenPoly` in `MvPolynomial (Fin m) ℤ`, the complement identity
   `TauCeti.simplicialGenPoly_add_compl`, the product factorization
   `TauCeti.simplicialGenPoly_singleGenSimplicialComplex`, the disjointness indicator
   `TauCeti.disjointChar`, and exact Walsh–Hadamard character-sum evaluations over single-generator
   simplicial complexes (`TauCeti.sum_negOnePow_dotProduct_singleGenSimplicialComplex`) and their
   complements (`TauCeti.sum_negOnePow_dotProduct_compl_singleGenSimplicialComplex`).
3. **Disjointness and symmetric-difference pair enumeration**:
   exact counts of nonempty disjoint subsets (`TauCeti.card_filter_nonempty_disjoint`,
   `TauCeti.card_filter_nonempty_disjoint_two`), non-disjoint subsets
   (`TauCeti.card_filter_not_disjoint`, `TauCeti.card_filter_not_disjoint_two`), joint
   disjointness refinements (`TauCeti.card_filter_not_disjoint_not_disjoint`,
   `TauCeti.card_filter_not_disjoint_disjoint`, `TauCeti.card_filter_disjoint_not_disjoint`), and
   ordered distinct nonempty subset pairs `TauCeti.symmDiffPairCount` (`symmDiffPairCount_one_zero`,
   `symmDiffPairCount_one_one`, `symmDiffPairCount_one_two`, and `sum_symmDiffPairCount_zero`).
4. **Concrete non-vacuity witnesses**:
   `TauCeti.simplicialGenPoly_witness` and `TauCeti.symmDiffPairCount_witness`.

## Main declarations

- `TauCeti.IsSimplicialComplex`, `TauCeti.isSimplicialComplex_def`,
  `TauCeti.isSimplicialComplex_iff`, `TauCeti.zero_mem_of_isSimplicialComplex`
- `TauCeti.IsMaximalSimplicialElement`, `TauCeti.isMaximalSimplicialElement_def`,
  `TauCeti.isMaximalSimplicialElement_iff`
- `TauCeti.simplicialIndicator`, `TauCeti.simplicialIndicator_def`,
  `TauCeti.simplicialIndicator_apply`, `TauCeti.wordSupport_simplicialIndicator`,
  `TauCeti.simplicialIndicator_injective`, `TauCeti.simplicialIndicator_wordSupport`
- `TauCeti.singleGenSimplicialComplex`, `TauCeti.singleGenSimplicialComplex_def`,
  `TauCeti.mem_singleGenSimplicialComplex`,
  `TauCeti.isSimplicialComplex_singleGenSimplicialComplex`,
  `TauCeti.isMaximalSimplicialElement_singleGenSimplicialComplex_iff`,
  `TauCeti.card_singleGenSimplicialComplex`, `TauCeti.card_compl_singleGenSimplicialComplex`,
  `TauCeti.singleGenSimplicialComplex_ne_univ_iff`
- `TauCeti.simplicialGenPoly`, `TauCeti.simplicialGenPoly_def`,
  `TauCeti.simplicialGenPoly_add_compl`, `TauCeti.IsSimplicialComplex.simplicialGenPoly_add_compl`,
  `TauCeti.simplicialGenPoly_singleGenSimplicialComplex`
- `TauCeti.disjointChar`, `TauCeti.disjointChar_def`, `TauCeti.disjointChar_eq_one_iff`,
  `TauCeti.disjointChar_eq_zero_iff`, `TauCeti.disjointChar_zero_or_one`, `TauCeti.disjointChar_sq`
- `TauCeti.eval_simplicialGenPoly_negOnePow`,
  `TauCeti.sum_negOnePow_dotProduct_singleGenSimplicialComplex`,
  `TauCeti.sum_negOnePow_dotProduct_compl_singleGenSimplicialComplex`
- `TauCeti.card_filter_nonempty_disjoint`, `TauCeti.card_filter_not_disjoint`,
  `TauCeti.card_filter_nonempty_disjoint_two`, `TauCeti.card_filter_not_disjoint_two`,
  `TauCeti.symmDiffPairCount`, `TauCeti.symmDiffPairCount_def`,
  `TauCeti.symmDiffPairCount_one_zero`, `TauCeti.symmDiffPairCount_one_one`,
  `TauCeti.symmDiffPairCount_one_two`, `TauCeti.card_filter_not_disjoint_not_disjoint`,
  `TauCeti.card_filter_not_disjoint_disjoint`, `TauCeti.card_filter_disjoint_not_disjoint`,
  `TauCeti.sum_symmDiffPairCount_zero`
- `TauCeti.simplicialGenPoly_witness`, `TauCeti.symmDiffPairCount_witness`

## References

* Pramod Kumar Kewat, Nilay Kumar Mondal, *A class of few-Lee weight $\mathbb{Z}_2[u]$-linear
  codes using simplicial complexes and minimal codes via Gray map*, arXiv:2205.06470 (2022)
  (source licensed under CC BY 4.0).
-/

@[expose] public section

namespace TauCeti

open PaperLib.InformationTheory.Coding (wordSupport mem_wordSupport card_wordSupport)

private lemma zmod2_cases (a : ZMod 2) : a = 0 ∨ a = 1 := by
  fin_cases a
  · exact Or.inl rfl
  · exact Or.inr rfl

/-! ### 1. Binary Simplicial Complexes and Single-Generator Complexes -/

section SimplicialComplex

/-- A subset `Δ` of binary words `Fin m → ZMod 2` is a *binary simplicial complex* if it is
downward closed under coordinate support inclusion. -/
def IsSimplicialComplex {m : ℕ} (Δ : Set (Fin m → ZMod 2)) : Prop :=
  ∀ w₁ ∈ Δ, ∀ w₂ : Fin m → ZMod 2, wordSupport w₂ ⊆ wordSupport w₁ → w₂ ∈ Δ

/-- Definitional expansion of `TauCeti.IsSimplicialComplex`. -/
theorem isSimplicialComplex_def {m : ℕ} (Δ : Set (Fin m → ZMod 2)) :
    IsSimplicialComplex Δ ↔
      ∀ w₁ ∈ Δ, ∀ w₂ : Fin m → ZMod 2, wordSupport w₂ ⊆ wordSupport w₁ → w₂ ∈ Δ :=
  Iff.rfl

/-- Characterization of `TauCeti.IsSimplicialComplex`. -/
theorem isSimplicialComplex_iff {m : ℕ} {Δ : Set (Fin m → ZMod 2)} :
    IsSimplicialComplex Δ ↔
      ∀ w₁ ∈ Δ, ∀ w₂ : Fin m → ZMod 2, wordSupport w₂ ⊆ wordSupport w₁ → w₂ ∈ Δ :=
  Iff.rfl

/-- Every nonempty binary simplicial complex contains the all-zero word. -/
theorem zero_mem_of_isSimplicialComplex {m : ℕ} {Δ : Set (Fin m → ZMod 2)}
    (hΔ : IsSimplicialComplex Δ) (hne : Δ.Nonempty) : (0 : Fin m → ZMod 2) ∈ Δ := by
  rcases hne with ⟨w, hw⟩
  refine hΔ w hw 0 fun i hi ↦ ?_
  simp [mem_wordSupport] at hi

/-- A word `w` is a *maximal simplicial element* of `Δ` if `w ∈ Δ` and no element of `Δ` has
strictly larger coordinate support. -/
def IsMaximalSimplicialElement {m : ℕ} (Δ : Set (Fin m → ZMod 2)) (w : Fin m → ZMod 2) : Prop :=
  w ∈ Δ ∧ ∀ v ∈ Δ, wordSupport w ⊆ wordSupport v → v = w

/-- Definitional expansion of `TauCeti.IsMaximalSimplicialElement`. -/
theorem isMaximalSimplicialElement_def {m : ℕ} (Δ : Set (Fin m → ZMod 2))
    (w : Fin m → ZMod 2) :
    IsMaximalSimplicialElement Δ w ↔
      w ∈ Δ ∧ ∀ v ∈ Δ, wordSupport w ⊆ wordSupport v → v = w :=
  Iff.rfl

/-- Characterization of `TauCeti.IsMaximalSimplicialElement`. -/
theorem isMaximalSimplicialElement_iff {m : ℕ} {Δ : Set (Fin m → ZMod 2)}
    {w : Fin m → ZMod 2} :
    IsMaximalSimplicialElement Δ w ↔
      w ∈ Δ ∧ ∀ v ∈ Δ, wordSupport w ⊆ wordSupport v → v = w :=
  Iff.rfl

/-- The binary indicator word of a coordinate subset `S : Finset (Fin m)`. -/
def simplicialIndicator {m : ℕ} (S : Finset (Fin m)) : Fin m → ZMod 2 :=
  fun i ↦ if i ∈ S then 1 else 0

/-- Definitional expansion of `TauCeti.simplicialIndicator`. -/
theorem simplicialIndicator_def {m : ℕ} (S : Finset (Fin m)) :
    simplicialIndicator S = fun i ↦ if i ∈ S then 1 else 0 :=
  rfl

/-- Coordinate evaluation of `TauCeti.simplicialIndicator`. -/
@[simp, grind =]
theorem simplicialIndicator_apply {m : ℕ} (S : Finset (Fin m)) (i : Fin m) :
    simplicialIndicator S i = if i ∈ S then 1 else 0 :=
  rfl

/-- The coordinate support of `simplicialIndicator S` is `S`. -/
@[simp, grind =]
theorem wordSupport_simplicialIndicator {m : ℕ} (S : Finset (Fin m)) :
    wordSupport (simplicialIndicator S) = S := by
  ext i
  simp [mem_wordSupport, simplicialIndicator_apply]

/-- `TauCeti.simplicialIndicator` is injective. -/
theorem simplicialIndicator_injective {m : ℕ} :
    Function.Injective (@simplicialIndicator m) := by
  intro S T h
  rw [← wordSupport_simplicialIndicator S, ← wordSupport_simplicialIndicator T, h]

/-- Every binary word equals the indicator of its coordinate support. -/
@[simp, grind =]
theorem simplicialIndicator_wordSupport {m : ℕ} (w : Fin m → ZMod 2) :
    simplicialIndicator (wordSupport w) = w := by
  ext i
  rcases zmod2_cases (w i) with h | h <;>
    simp [simplicialIndicator_apply, mem_wordSupport, h]

/-- The single-generator binary simplicial complex generated by `S : Finset (Fin m)`, consisting
of all binary words whose support is contained in `S`. -/
def singleGenSimplicialComplex {m : ℕ} (S : Finset (Fin m)) : Finset (Fin m → ZMod 2) :=
  Finset.univ.filter fun w ↦ wordSupport w ⊆ S

/-- Definitional expansion of `TauCeti.singleGenSimplicialComplex`. -/
theorem singleGenSimplicialComplex_def {m : ℕ} (S : Finset (Fin m)) :
    singleGenSimplicialComplex S = Finset.univ.filter fun w ↦ wordSupport w ⊆ S :=
  rfl

/-- Membership in `TauCeti.singleGenSimplicialComplex S`. -/
@[simp, grind =]
theorem mem_singleGenSimplicialComplex {m : ℕ} {S : Finset (Fin m)} {w : Fin m → ZMod 2} :
    w ∈ singleGenSimplicialComplex S ↔ wordSupport w ⊆ S := by
  simp [singleGenSimplicialComplex]

/-- Every single-generator complex is a binary simplicial complex. -/
theorem isSimplicialComplex_singleGenSimplicialComplex {m : ℕ} (S : Finset (Fin m)) :
    IsSimplicialComplex (singleGenSimplicialComplex S : Set (Fin m → ZMod 2)) := by
  intro w₁ hw₁ w₂ hsub
  rw [Finset.mem_coe, mem_singleGenSimplicialComplex] at hw₁ ⊢
  exact hsub.trans hw₁

/-- The unique maximal element of `singleGenSimplicialComplex S` is `simplicialIndicator S`. -/
theorem isMaximalSimplicialElement_singleGenSimplicialComplex_iff {m : ℕ}
    (S : Finset (Fin m)) (w : Fin m → ZMod 2) :
    IsMaximalSimplicialElement (singleGenSimplicialComplex S : Set (Fin m → ZMod 2)) w ↔
      w = simplicialIndicator S := by
  rw [isMaximalSimplicialElement_iff]
  simp only [Finset.mem_coe, mem_singleGenSimplicialComplex]
  refine ⟨fun ⟨_, hmax⟩ ↦ ?_, fun hw ↦ ?_⟩
  · exact (hmax (simplicialIndicator S) (by simp) (by simpa)).symm
  · subst hw
    refine ⟨by simp, fun v hv hsub ↦ ?_⟩
    rw [wordSupport_simplicialIndicator] at hsub
    rw [← simplicialIndicator_wordSupport v, Finset.Subset.antisymm hv hsub]

private lemma singleGenSimplicialComplex_eq_image_powerset {m : ℕ} (S : Finset (Fin m)) :
    singleGenSimplicialComplex S = S.powerset.image simplicialIndicator := by
  ext w
  simp only [mem_singleGenSimplicialComplex, Finset.mem_image, Finset.mem_powerset]
  refine ⟨fun h ↦ ⟨wordSupport w, h, simplicialIndicator_wordSupport w⟩, ?_⟩
  rintro ⟨T, hT, rfl⟩
  simpa using hT

/-- The cardinality of `singleGenSimplicialComplex S` is `2 ^ S.card`. -/
theorem card_singleGenSimplicialComplex {m : ℕ} (S : Finset (Fin m)) :
    (singleGenSimplicialComplex S).card = 2 ^ S.card := by
  rw [singleGenSimplicialComplex_eq_image_powerset,
    Finset.card_image_of_injective S.powerset simplicialIndicator_injective,
    Finset.card_powerset]

/-- The complement of `singleGenSimplicialComplex S` has cardinality `2 ^ m - 2 ^ S.card`. -/
theorem card_compl_singleGenSimplicialComplex {m : ℕ} (S : Finset (Fin m)) :
    (singleGenSimplicialComplex S)ᶜ.card = 2 ^ m - 2 ^ S.card := by
  rw [Finset.card_compl, Fintype.card_pi, Finset.prod_const, Finset.card_univ,
    Fintype.card_fin, ZMod.card, card_singleGenSimplicialComplex]

/-- `singleGenSimplicialComplex S` is proper if and only if `S ≠ Finset.univ`. -/
theorem singleGenSimplicialComplex_ne_univ_iff {m : ℕ} (S : Finset (Fin m)) :
    singleGenSimplicialComplex S ≠ Finset.univ ↔ S ≠ Finset.univ := by
  rw [ne_eq, ne_eq, not_iff_not]
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · have hmem : simplicialIndicator Finset.univ ∈ singleGenSimplicialComplex S :=
      h ▸ Finset.mem_univ _
    rw [mem_singleGenSimplicialComplex, wordSupport_simplicialIndicator] at hmem
    exact Finset.univ_subset_iff.mp hmem
  · subst h
    ext w
    simp

end SimplicialComplex

/-! ### 2. Chang–Hyun Generating Polynomial and Character-Sum Evaluations -/

section GenPolyAndCharSum

/-- The Chang–Hyun generating polynomial of a finite subset `X` of `Fin m → ZMod 2`. -/
noncomputable def simplicialGenPoly {m : ℕ} (X : Finset (Fin m → ZMod 2)) :
    MvPolynomial (Fin m) ℤ :=
  ∑ u ∈ X, ∏ i : Fin m, MvPolynomial.X i ^ (u i).val

/-- Definitional expansion of `TauCeti.simplicialGenPoly`. -/
theorem simplicialGenPoly_def {m : ℕ} (X : Finset (Fin m → ZMod 2)) :
    simplicialGenPoly X = ∑ u ∈ X, ∏ i : Fin m, MvPolynomial.X i ^ (u i).val :=
  rfl

private lemma prod_X_pow_val_eq {m : ℕ} (u : Fin m → ZMod 2) :
    (∏ i : Fin m, (MvPolynomial.X i : MvPolynomial (Fin m) ℤ) ^ (u i).val) =
      ∏ i ∈ wordSupport u, (MvPolynomial.X i : MvPolynomial (Fin m) ℤ) := by
  rw [← Finset.prod_subset (f := fun i ↦ (MvPolynomial.X i : MvPolynomial (Fin m) ℤ) ^ (u i).val)
    (Finset.subset_univ (wordSupport u)) (fun i _ hi ↦ ?_)]
  · refine Finset.prod_congr rfl fun i hi ↦ ?_
    have hne : u i ≠ 0 := mem_wordSupport.mp hi
    rcases zmod2_cases (u i) with h | h
    · exact absurd h hne
    · rw [h]
      exact pow_one _
  · rw [mem_wordSupport, not_not] at hi
    rw [hi, ZMod.val_zero, pow_zero]

private lemma prod_X_pow_val_simplicialIndicator {m : ℕ} (T : Finset (Fin m)) :
    (∏ i : Fin m, (MvPolynomial.X i : MvPolynomial (Fin m) ℤ) ^
        (simplicialIndicator T i).val) =
      ∏ i ∈ T, (MvPolynomial.X i : MvPolynomial (Fin m) ℤ) := by
  rw [prod_X_pow_val_eq, wordSupport_simplicialIndicator]

/-- The generating polynomial of `singleGenSimplicialComplex S` factors as
`∏ i ∈ S, (1 + MvPolynomial.X i)`. -/
theorem simplicialGenPoly_singleGenSimplicialComplex {m : ℕ} (S : Finset (Fin m)) :
    simplicialGenPoly (singleGenSimplicialComplex S) = ∏ i ∈ S, (1 + MvPolynomial.X i) := by
  rw [simplicialGenPoly_def, singleGenSimplicialComplex_eq_image_powerset,
    Finset.sum_image (fun T₁ _ T₂ _ h ↦ simplicialIndicator_injective h)]
  simp_rw [prod_X_pow_val_simplicialIndicator]
  rw [Finset.prod_one_add]

/-- Complement identity for the Chang–Hyun generating polynomial. -/
theorem simplicialGenPoly_add_compl {m : ℕ} (Δ : Finset (Fin m → ZMod 2)) :
    simplicialGenPoly Δ + simplicialGenPoly Δᶜ = ∏ i : Fin m, (1 + MvPolynomial.X i) := by
  rw [simplicialGenPoly_def, simplicialGenPoly_def, Finset.sum_add_sum_compl]
  have huniv : singleGenSimplicialComplex (Finset.univ : Finset (Fin m)) = Finset.univ := by
    ext w
    simp
  rw [← huniv, ← simplicialGenPoly_def, simplicialGenPoly_singleGenSimplicialComplex]

/-- Complement identity for the Chang–Hyun generating polynomial of a binary simplicial
complex. -/
theorem IsSimplicialComplex.simplicialGenPoly_add_compl {m : ℕ}
    {Δ : Finset (Fin m → ZMod 2)}
    (hΔ : IsSimplicialComplex (Δ : Set (Fin m → ZMod 2))) :
    simplicialGenPoly Δ + simplicialGenPoly Δᶜ = ∏ i : Fin m, (1 + MvPolynomial.X i) :=
  let _ := hΔ
  TauCeti.simplicialGenPoly_add_compl Δ

/-- The `0`/`1`-valued disjointness indicator of two finite sets. -/
def disjointChar {α : Type*} [DecidableEq α] (X Y : Finset α) : ℤ :=
  if Disjoint X Y then 1 else 0

/-- Definitional expansion of `TauCeti.disjointChar`. -/
theorem disjointChar_def {α : Type*} [DecidableEq α] (X Y : Finset α) :
    disjointChar X Y = if Disjoint X Y then 1 else 0 :=
  rfl

/-- `disjointChar X Y = 1` if and only if `Disjoint X Y`. -/
@[simp, grind =]
theorem disjointChar_eq_one_iff {α : Type*} [DecidableEq α] (X Y : Finset α) :
    disjointChar X Y = 1 ↔ Disjoint X Y := by
  by_cases h : Disjoint X Y <;> simp [disjointChar, h]

/-- `disjointChar X Y = 0` if and only if `¬ Disjoint X Y`. -/
@[simp, grind =]
theorem disjointChar_eq_zero_iff {α : Type*} [DecidableEq α] (X Y : Finset α) :
    disjointChar X Y = 0 ↔ ¬ Disjoint X Y := by
  by_cases h : Disjoint X Y <;> simp [disjointChar, h]

/-- `TauCeti.disjointChar` takes values in `{0, 1}`. -/
theorem disjointChar_zero_or_one {α : Type*} [DecidableEq α] (X Y : Finset α) :
    disjointChar X Y = 0 ∨ disjointChar X Y = 1 := by
  by_cases h : Disjoint X Y
  · exact Or.inr ((disjointChar_eq_one_iff X Y).mpr h)
  · exact Or.inl ((disjointChar_eq_zero_iff X Y).mpr h)

/-- `TauCeti.disjointChar` is idempotent. -/
@[simp]
theorem disjointChar_sq {α : Type*} [DecidableEq α] (X Y : Finset α) :
    disjointChar X Y ^ 2 = disjointChar X Y := by
  rcases disjointChar_zero_or_one X Y with h | h <;> simp [h]

private lemma negOnePow_zmod2_add (a b : ZMod 2) :
    (-1 : ℤ) ^ (a + b).val = (-1 : ℤ) ^ a.val * (-1 : ℤ) ^ b.val := by
  fin_cases a <;> fin_cases b <;> decide

private lemma negOnePow_zmod2_mul (a b : ZMod 2) :
    (-1 : ℤ) ^ (a * b).val = ((-1 : ℤ) ^ a.val) ^ b.val := by
  fin_cases a <;> fin_cases b <;> decide

private lemma negOnePow_zmod2_sum {ι : Type*} (s : Finset ι) (f : ι → ZMod 2) :
    (-1 : ℤ) ^ (∑ i ∈ s, f i).val = ∏ i ∈ s, (-1 : ℤ) ^ (f i).val := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih => rw [Finset.sum_insert ha, Finset.prod_insert ha, negOnePow_zmod2_add, ih]

/-- Evaluating `simplicialGenPoly X` at `i ↦ (-1) ^ (p i).val` yields the Walsh–Hadamard
character sum `∑ u ∈ X, (-1) ^ (p ⬝ᵥ u).val`. -/
theorem eval_simplicialGenPoly_negOnePow {m : ℕ} (X : Finset (Fin m → ZMod 2))
    (p : Fin m → ZMod 2) :
    MvPolynomial.eval (fun i ↦ (-1 : ℤ) ^ (p i).val) (simplicialGenPoly X) =
      ∑ u ∈ X, (-1 : ℤ) ^ (p ⬝ᵥ u).val := by
  rw [simplicialGenPoly_def, map_sum]
  refine Finset.sum_congr rfl fun u _ ↦ ?_
  rw [map_prod]
  simp_rw [map_pow, MvPolynomial.eval_X, ← negOnePow_zmod2_mul]
  rw [← negOnePow_zmod2_sum]
  rfl

/-- Character-sum evaluation over `singleGenSimplicialComplex S`. -/
theorem sum_negOnePow_dotProduct_singleGenSimplicialComplex {m : ℕ} (S : Finset (Fin m))
    (p : Fin m → ZMod 2) :
    (∑ t ∈ singleGenSimplicialComplex S, (-1 : ℤ) ^ (p ⬝ᵥ t).val) =
      (2 : ℤ) ^ S.card * disjointChar (wordSupport p) S := by
  rw [← eval_simplicialGenPoly_negOnePow, simplicialGenPoly_singleGenSimplicialComplex, map_prod]
  simp_rw [map_add, map_one, MvPolynomial.eval_X]
  have hterm : ∀ i : Fin m, (1 : ℤ) + (-1 : ℤ) ^ (p i).val = if p i = 0 then 2 else 0 := by
    intro i
    rcases zmod2_cases (p i) with h | h
    · rw [h]
      decide
    · rw [h]
      decide
  simp_rw [hterm]
  by_cases hdisj : Disjoint (wordSupport p) S
  · rw [(disjointChar_eq_one_iff (wordSupport p) S).mpr hdisj, mul_one]
    have hprod : (∏ i ∈ S, if p i = 0 then (2 : ℤ) else 0) = ∏ _i ∈ S, (2 : ℤ) := by
      refine Finset.prod_congr rfl fun i hi ↦ ?_
      have hpi : p i = 0 := by
        by_contra hne
        exact Finset.disjoint_right.mp hdisj hi (mem_wordSupport.mpr hne)
      simp [hpi]
    rw [hprod, Finset.prod_const]
  · rw [(disjointChar_eq_zero_iff (wordSupport p) S).mpr hdisj, mul_zero]
    obtain ⟨i, hip, hiS⟩ := Finset.not_disjoint_iff.mp hdisj
    refine Finset.prod_eq_zero hiS ?_
    simp [mem_wordSupport.mp hip]

/-- Character-sum evaluation over the complement `(singleGenSimplicialComplex S)ᶜ`. -/
theorem sum_negOnePow_dotProduct_compl_singleGenSimplicialComplex {m : ℕ}
    (S : Finset (Fin m)) (p : Fin m → ZMod 2) :
    (∑ t ∈ (singleGenSimplicialComplex S)ᶜ, (-1 : ℤ) ^ (p ⬝ᵥ t).val) =
      (if p = 0 then (2 : ℤ) ^ m else 0) -
        (2 : ℤ) ^ S.card * disjointChar (wordSupport p) S := by
  have hsum := Finset.sum_add_sum_compl (singleGenSimplicialComplex S)
    (fun t ↦ (-1 : ℤ) ^ (p ⬝ᵥ t).val)
  have huniv_eq : singleGenSimplicialComplex (Finset.univ : Finset (Fin m)) = Finset.univ := by
    ext w
    simp
  have huniv_sum : (∑ t ∈ Finset.univ, (-1 : ℤ) ^ (p ⬝ᵥ t).val) =
      if p = 0 then (2 : ℤ) ^ m else 0 := by
    rw [← huniv_eq, sum_negOnePow_dotProduct_singleGenSimplicialComplex, Finset.card_univ,
      Fintype.card_fin]
    by_cases hp : p = 0
    · subst hp
      have hsupp : wordSupport (0 : Fin m → ZMod 2) = ∅ := by
        ext i
        simp [mem_wordSupport]
      simp [hsupp]
    · have hne : wordSupport p ≠ ∅ := by
        intro hemp
        apply hp
        ext i
        by_contra hpi
        have hi : i ∈ wordSupport p := mem_wordSupport.mpr hpi
        rw [hemp] at hi
        exact Finset.notMem_empty i hi
      obtain ⟨i, hi⟩ := Finset.ne_empty_iff_nonempty.mp hne
      have hndisj : ¬ Disjoint (wordSupport p) Finset.univ :=
        Finset.not_disjoint_iff.mpr ⟨i, hi, Finset.mem_univ i⟩
      simp [hp, (disjointChar_eq_zero_iff (wordSupport p) Finset.univ).mpr hndisj]
  rw [huniv_sum, sum_negOnePow_dotProduct_singleGenSimplicialComplex] at hsum
  omega

end GenPolyAndCharSum

/-! ### 3. Disjointness and Symmetric-Difference Pair Enumeration -/

section DisjointnessEnumeration

private lemma mem_powerset_compl_iff {m : ℕ} (X D : Finset (Fin m)) :
    X ∈ Dᶜ.powerset ↔ Disjoint X D := by
  rw [Finset.mem_powerset, Finset.subset_compl_iff_disjoint_right]

private lemma card_powerset_compl {m : ℕ} (D : Finset (Fin m)) :
    Dᶜ.powerset.card = 2 ^ (m - D.card) := by
  rw [Finset.card_powerset, Finset.card_compl, Fintype.card_fin]

/-- Number of nonempty subsets of `Fin m` disjoint from `D`. -/
theorem card_filter_nonempty_disjoint {m : ℕ} (D : Finset (Fin m)) :
    (Finset.univ.filter fun X : Finset (Fin m) ↦ X.Nonempty ∧ disjointChar X D = 1).card =
      2 ^ (m - D.card) - 1 := by
  have hset : (Finset.univ.filter fun X : Finset (Fin m) ↦
      X.Nonempty ∧ disjointChar X D = 1) = Dᶜ.powerset.erase ∅ := by
    ext X
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase, ne_eq,
      Finset.ne_empty_iff_nonempty.symm, disjointChar_eq_one_iff, mem_powerset_compl_iff, and_comm]
  have hempty : (∅ : Finset (Fin m)) ∈ Dᶜ.powerset :=
    Finset.mem_powerset.mpr (Finset.empty_subset _)
  rw [hset, Finset.card_erase_of_mem hempty, card_powerset_compl]

/-- Number of subsets of `Fin m` not disjoint from `D`. -/
theorem card_filter_not_disjoint {m : ℕ} (D : Finset (Fin m)) :
    (Finset.univ.filter fun X : Finset (Fin m) ↦ disjointChar X D = 0).card =
      2 ^ m - 2 ^ (m - D.card) := by
  have hset : (Finset.univ.filter fun X : Finset (Fin m) ↦ disjointChar X D = 0) =
      (Dᶜ.powerset)ᶜ := by
    ext X
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_compl,
      disjointChar_eq_zero_iff, mem_powerset_compl_iff]
  rw [hset, Finset.card_compl, Fintype.card_finset, Fintype.card_fin, card_powerset_compl]

private lemma disjointChar_union_right {α : Type*} [DecidableEq α] (X D E : Finset α) :
    disjointChar X (D ∪ E) = disjointChar X D * disjointChar X E := by
  by_cases hD : Disjoint X D <;> by_cases hE : Disjoint X E <;>
    simp [disjointChar, hD, hE]

/-- Number of nonempty subsets of `Fin m` disjoint from both `D` and `E`. -/
theorem card_filter_nonempty_disjoint_two {m : ℕ} (D E : Finset (Fin m)) :
    (Finset.univ.filter fun X : Finset (Fin m) ↦
        X.Nonempty ∧ disjointChar X D * disjointChar X E = 1).card =
      2 ^ (m - (D ∪ E).card) - 1 := by
  simp_rw [← disjointChar_union_right]
  exact card_filter_nonempty_disjoint (D ∪ E)

/-- Number of subsets of `Fin m` intersecting at least one of `D` or `E`. -/
theorem card_filter_not_disjoint_two {m : ℕ} (D E : Finset (Fin m)) :
    (Finset.univ.filter fun X : Finset (Fin m) ↦
        disjointChar X D * disjointChar X E = 0).card =
      2 ^ m - 2 ^ (m - (D ∪ E).card) := by
  simp_rw [← disjointChar_union_right]
  exact card_filter_not_disjoint (D ∪ E)

private lemma sub_card_eq_sub_union_add_sub_inter {m : ℕ} (D E : Finset (Fin m)) :
    m - E.card = (m - (D ∪ E).card) + (D.card - (D ∩ E).card) := by
  have h1 : (D ∩ E).card ≤ D.card := Finset.card_le_card Finset.inter_subset_left
  have h2 : (D ∪ E).card + (D ∩ E).card = D.card + E.card :=
    Finset.card_union_add_card_inter D E
  have h3 : (D ∪ E).card ≤ m := by
    simpa using Finset.card_le_univ (D ∪ E)
  omega

/-- Number of subsets of `Fin m` not disjoint from `D` and disjoint from `E`. -/
theorem card_filter_not_disjoint_disjoint {m : ℕ} (D E : Finset (Fin m)) :
    (Finset.univ.filter fun X : Finset (Fin m) ↦
        disjointChar X D = 0 ∧ disjointChar X E = 1).card =
      2 ^ (m - (D ∪ E).card) * (2 ^ (D.card - (D ∩ E).card) - 1) := by
  have hset : (Finset.univ.filter fun X : Finset (Fin m) ↦
      disjointChar X D = 0 ∧ disjointChar X E = 1) = Eᶜ.powerset \ (D ∪ E)ᶜ.powerset := by
    ext X
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_sdiff,
      disjointChar_eq_zero_iff, disjointChar_eq_one_iff, mem_powerset_compl_iff,
      Finset.disjoint_union_right]
    tauto
  have hsub : (D ∪ E)ᶜ.powerset ⊆ Eᶜ.powerset := by
    intro X hX
    rw [mem_powerset_compl_iff, Finset.disjoint_union_right] at hX
    exact (mem_powerset_compl_iff X E).mpr hX.2
  rw [hset, Finset.card_sdiff_of_subset hsub, card_powerset_compl, card_powerset_compl,
    sub_card_eq_sub_union_add_sub_inter D E, pow_add]
  set c := 2 ^ (m - (D ∪ E).card)
  set a := 2 ^ (D.card - (D ∩ E).card)
  have ha : 1 ≤ a := Nat.one_le_two_pow
  have hle : c ≤ c * a := Nat.le_mul_of_pos_right c (by omega)
  zify [ha, hle]
  ring

/-- Number of subsets of `Fin m` disjoint from `D` and not disjoint from `E`. -/
theorem card_filter_disjoint_not_disjoint {m : ℕ} (D E : Finset (Fin m)) :
    (Finset.univ.filter fun X : Finset (Fin m) ↦
        disjointChar X D = 1 ∧ disjointChar X E = 0).card =
      2 ^ (m - (D ∪ E).card) * (2 ^ (E.card - (D ∩ E).card) - 1) := by
  have hcomm : (Finset.univ.filter fun X : Finset (Fin m) ↦
      disjointChar X D = 1 ∧ disjointChar X E = 0) =
      Finset.univ.filter fun X : Finset (Fin m) ↦
        disjointChar X E = 0 ∧ disjointChar X D = 1 := by
    ext X
    simp [and_comm]
  rw [hcomm, card_filter_not_disjoint_disjoint E D, Finset.union_comm E D, Finset.inter_comm E D]

/-- Number of subsets of `Fin m` intersecting both `D` and `E`. -/
theorem card_filter_not_disjoint_not_disjoint {m : ℕ} (D E : Finset (Fin m)) :
    (Finset.univ.filter fun X : Finset (Fin m) ↦
        disjointChar X D = 0 ∧ disjointChar X E = 0).card =
      2 ^ m - 2 ^ (m - (D ∪ E).card) *
        (2 ^ (D.card - (D ∩ E).card) + 2 ^ (E.card - (D ∩ E).card) - 1) := by
  have hset : (Finset.univ.filter fun X : Finset (Fin m) ↦
      disjointChar X D = 0 ∧ disjointChar X E = 0) = (Dᶜ.powerset ∪ Eᶜ.powerset)ᶜ := by
    ext X
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_compl, Finset.mem_union,
      disjointChar_eq_zero_iff, mem_powerset_compl_iff]
    tauto
  have hinter : Dᶜ.powerset ∩ Eᶜ.powerset = (D ∪ E)ᶜ.powerset := by
    ext X
    simp only [Finset.mem_inter, mem_powerset_compl_iff, Finset.disjoint_union_right]
  rw [hset, Finset.card_compl, Fintype.card_finset, Fintype.card_fin, Finset.card_union, hinter,
    card_powerset_compl, card_powerset_compl, card_powerset_compl]
  congr 1
  set c := 2 ^ (m - (D ∪ E).card)
  set a := 2 ^ (D.card - (D ∩ E).card)
  set b := 2 ^ (E.card - (D ∩ E).card)
  have hD : 2 ^ (m - D.card) = c * b := by
    rw [sub_card_eq_sub_union_add_sub_inter E D, Finset.union_comm E D, Finset.inter_comm E D,
      pow_add]
  have hE : 2 ^ (m - E.card) = c * a := by
    rw [sub_card_eq_sub_union_add_sub_inter D E, pow_add]
  have ha : 1 ≤ a := Nat.one_le_two_pow
  have hb : 1 ≤ b := Nat.one_le_two_pow
  have hab : 1 ≤ a + b := by omega
  have hle : c ≤ c * b + c * a := Nat.le_add_left_of_le (Nat.le_mul_of_pos_right c (by omega))
  rw [hD, hE]
  zify [hab, hle]
  ring

/-- Number of ordered pairs `(X, Y)` of distinct nonempty subsets of `Fin m` with
`disjointChar Y E = cE` and `disjointChar X D + disjointChar (symmDiff X Y) D = i`. -/
def symmDiffPairCount (m : ℕ) (D E : Finset (Fin m)) (cE i : ℤ) : ℕ :=
  (Finset.univ.filter fun p : Finset (Fin m) × Finset (Fin m) ↦
    p.1.Nonempty ∧ p.2.Nonempty ∧ p.1 ≠ p.2 ∧ disjointChar p.2 E = cE ∧
      disjointChar p.1 D + disjointChar (symmDiff p.1 p.2) D = i).card

/-- Definitional expansion of `TauCeti.symmDiffPairCount`. -/
theorem symmDiffPairCount_def (m : ℕ) (D E : Finset (Fin m)) (cE i : ℤ) :
    symmDiffPairCount m D E cE i =
      (Finset.univ.filter fun p : Finset (Fin m) × Finset (Fin m) ↦
        p.1.Nonempty ∧ p.2.Nonempty ∧ p.1 ≠ p.2 ∧ disjointChar p.2 E = cE ∧
          disjointChar p.1 D + disjointChar (symmDiff p.1 p.2) D = i).card :=
  rfl

private lemma disjoint_symmDiff_iff {α : Type*} [DecidableEq α] (X Y D : Finset α) :
    Disjoint (symmDiff X Y) D ↔ X ∩ D = Y ∩ D := by
  rw [Finset.disjoint_left, Finset.ext_iff]
  simp only [Finset.mem_symmDiff, Finset.mem_inter]
  grind

private lemma disjointChar_add_eq_two_iff {α : Type*} [DecidableEq α] (X Y D : Finset α) :
    disjointChar X D + disjointChar (symmDiff X Y) D = 2 ↔
      Disjoint X D ∧ X ∩ D = Y ∩ D := by
  rw [← disjoint_symmDiff_iff, ← disjointChar_eq_one_iff X D,
    ← disjointChar_eq_one_iff (symmDiff X Y) D]
  rcases disjointChar_zero_or_one X D with h1 | h1 <;>
    rcases disjointChar_zero_or_one (symmDiff X Y) D with h2 | h2 <;>
    simp [h1, h2]

private lemma disjointChar_add_eq_one_iff {α : Type*} [DecidableEq α] (X Y D : Finset α) :
    disjointChar X D + disjointChar (symmDiff X Y) D = 1 ↔
      (Disjoint X D ∧ X ∩ D ≠ Y ∩ D) ∨ (¬ Disjoint X D ∧ X ∩ D = Y ∩ D) := by
  by_cases h1 : Disjoint X D <;> by_cases h2 : X ∩ D = Y ∩ D <;>
    simp [disjointChar_def, disjoint_symmDiff_iff, h1, h2]

private lemma disjointChar_add_eq_zero_iff {α : Type*} [DecidableEq α] (X Y D : Finset α) :
    disjointChar X D + disjointChar (symmDiff X Y) D = 0 ↔
      ¬ Disjoint X D ∧ X ∩ D ≠ Y ∩ D := by
  by_cases h1 : Disjoint X D <;> by_cases h2 : X ∩ D = Y ∩ D <;>
    simp [disjointChar_def, disjoint_symmDiff_iff, h1, h2]

private lemma card_filter_inter_eq {m : ℕ} (D B : Finset (Fin m)) (hBD : B ⊆ D) :
    (Finset.univ.filter fun X : Finset (Fin m) ↦ X ∩ D = B).card = 2 ^ (m - D.card) := by
  refine (Finset.card_bij (fun Z _ ↦ B ∪ Z) ?_ ?_ ?_).symm.trans (card_powerset_compl D)
  · intro Z hZ
    rw [mem_powerset_compl_iff] at hZ
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    rw [Finset.union_inter_distrib_right, Finset.inter_eq_left.mpr hBD,
      Finset.disjoint_iff_inter_eq_empty.mp hZ, Finset.union_empty]
  · intro Z₁ hZ₁ Z₂ hZ₂ heq
    rw [mem_powerset_compl_iff] at hZ₁ hZ₂
    have hd₁ : Disjoint B Z₁ := hZ₁.symm.mono_left hBD
    have hd₂ : Disjoint B Z₂ := hZ₂.symm.mono_left hBD
    rw [← Finset.union_sdiff_cancel_left hd₁, heq, Finset.union_sdiff_cancel_left hd₂]
  · intro X hX
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hX
    refine ⟨X \ D, (mem_powerset_compl_iff _ _).mpr Finset.sdiff_disjoint, ?_⟩
    rw [← hX]
    ext a
    simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]
    tauto

private lemma card_filter_prod_eq_sum {α β : Type*} [Fintype α] [Fintype β]
    (P : α → β → Prop) [∀ x y, Decidable (P x y)] :
    (Finset.univ.filter fun q : α × β ↦ P q.1 q.2).card =
      ∑ y : β, (Finset.univ.filter fun x : α ↦ P x y).card := by
  simp only [Finset.card_filter]
  exact Fintype.sum_prod_type_right _

private lemma not_disjoint_nonempty {α : Type*} {X D : Finset α} (h : ¬ Disjoint X D) :
    X.Nonempty := by
  obtain ⟨a, ha, _⟩ := Finset.not_disjoint_iff.mp h
  exact ⟨a, ha⟩

private lemma inter_eq_nonempty_of_not_disjoint {α : Type*} [DecidableEq α]
    {X Y D : Finset α} (hY : ¬ Disjoint Y D) (hinter : X ∩ D = Y ∩ D) :
    X.Nonempty ∧ ¬ Disjoint X D := by
  obtain ⟨a, haY, haD⟩ := Finset.not_disjoint_iff.mp hY
  have haX : a ∈ X := (Finset.mem_inter.mp (hinter ▸ Finset.mem_inter.mpr ⟨haY, haD⟩)).1
  exact ⟨⟨a, haX⟩, Finset.not_disjoint_iff.mpr ⟨a, haX, haD⟩⟩

/-- Closed-form evaluation of `symmDiffPairCount m D E 1 2` in `ℤ`. -/
theorem symmDiffPairCount_one_two (m : ℕ) (D E : Finset (Fin m)) :
    (symmDiffPairCount m D E 1 2 : ℤ) =
      ((2 : ℤ) ^ (m - D.card) - 2) * ((2 : ℤ) ^ (m - (D ∪ E).card) - 1) := by
  rw [symmDiffPairCount_def, card_filter_prod_eq_sum (fun X Y : Finset (Fin m) ↦
    X.Nonempty ∧ Y.Nonempty ∧ X ≠ Y ∧ disjointChar Y E = 1 ∧
      disjointChar X D + disjointChar (symmDiff X Y) D = 2)]
  have hsum_eq : (∑ Y : Finset (Fin m), (Finset.univ.filter fun X : Finset (Fin m) ↦
      X.Nonempty ∧ Y.Nonempty ∧ X ≠ Y ∧ disjointChar Y E = 1 ∧
        disjointChar X D + disjointChar (symmDiff X Y) D = 2).card) =
      (Finset.univ.filter fun Y : Finset (Fin m) ↦
        Y.Nonempty ∧ disjointChar Y D * disjointChar Y E = 1).card *
        (2 ^ (m - D.card) - 2) := by
    rw [Finset.card_filter, Finset.sum_mul]
    refine Finset.sum_congr rfl fun Y _ ↦ ?_
    split_ifs with hcond
    · have hYne : Y.Nonempty := hcond.1
      have hYD : Disjoint Y D := by
        rcases disjointChar_zero_or_one Y D with hD | hD
        · simp [hD] at hcond
        · exact (disjointChar_eq_one_iff Y D).mp hD
      have hYE : Disjoint Y E := by
        rcases disjointChar_zero_or_one Y E with hE | hE
        · simp [hE] at hcond
        · exact (disjointChar_eq_one_iff Y E).mp hE
      rw [one_mul]
      have hfilt : (Finset.univ.filter fun X : Finset (Fin m) ↦
          X.Nonempty ∧ Y.Nonempty ∧ X ≠ Y ∧ disjointChar Y E = 1 ∧
            disjointChar X D + disjointChar (symmDiff X Y) D = 2) =
          (Finset.univ.filter fun X : Finset (Fin m) ↦
            X.Nonempty ∧ disjointChar X D = 1).erase Y := by
        ext X
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase, ne_eq,
          disjointChar_add_eq_two_iff, disjointChar_eq_one_iff]
        have hYinter : Y ∩ D = ∅ := Finset.disjoint_iff_inter_eq_empty.mp hYD
        refine ⟨fun ⟨hXne, _, hne, _, hXD, hinter⟩ ↦ ⟨hne, hXne, hXD⟩,
          fun ⟨hne, hXne, hXD⟩ ↦ ⟨hXne, hYne, hne, hYE, hXD, ?_⟩⟩
        rw [Finset.disjoint_iff_inter_eq_empty.mp hXD, hYinter]
      have hYmem : Y ∈ Finset.univ.filter fun X : Finset (Fin m) ↦
          X.Nonempty ∧ disjointChar X D = 1 := by
        simp [hYne, hYD]
      rw [hfilt, Finset.card_erase_of_mem hYmem, card_filter_nonempty_disjoint]
      omega
    · rw [zero_mul, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro X _ ⟨_, hYne, _, hYE, hadd⟩
      rw [disjointChar_add_eq_two_iff] at hadd
      have hYD : Disjoint Y D := by
        rw [Finset.disjoint_iff_inter_eq_empty, ← hadd.2,
          Finset.disjoint_iff_inter_eq_empty.mp hadd.1]
      exact hcond ⟨hYne, by rw [(disjointChar_eq_one_iff Y D).mpr hYD, hYE, mul_one]⟩
  rw [hsum_eq, card_filter_nonempty_disjoint_two]
  by_cases hDE : (D ∪ E).card = m
  · simp [hDE]
  · have hDE_lt : (D ∪ E).card < m :=
      lt_of_le_of_ne (by simpa using Finset.card_le_univ (D ∪ E)) hDE
    have hD_lt : D.card < m := lt_of_le_of_lt (Finset.card_le_card Finset.subset_union_left) hDE_lt
    have h1 : 1 ≤ 2 ^ (m - (D ∪ E).card) := Nat.one_le_two_pow
    have h2 : 2 ≤ 2 ^ (m - D.card) := by
      have hexp : 1 ≤ m - D.card := by omega
      calc
        2 = 2 ^ 1 := by norm_num
        _ ≤ 2 ^ (m - D.card) := Nat.pow_le_pow_right (by norm_num) hexp
    push_cast [h1, h2]
    ring

/-- Closed-form evaluation of `symmDiffPairCount m D E 1 1` in `ℤ`. -/
theorem symmDiffPairCount_one_one (m : ℕ) (D E : Finset (Fin m)) :
    (symmDiffPairCount m D E 1 1 : ℤ) =
      2 * ((2 : ℤ) ^ (m - D.card) - 1) *
        ((2 : ℤ) ^ (m - E.card) - (2 : ℤ) ^ (m - (D ∪ E).card)) := by
  rw [symmDiffPairCount_def, card_filter_prod_eq_sum (fun X Y : Finset (Fin m) ↦
    X.Nonempty ∧ Y.Nonempty ∧ X ≠ Y ∧ disjointChar Y E = 1 ∧
      disjointChar X D + disjointChar (symmDiff X Y) D = 1)]
  have hsum_eq : (∑ Y : Finset (Fin m), (Finset.univ.filter fun X : Finset (Fin m) ↦
      X.Nonempty ∧ Y.Nonempty ∧ X ≠ Y ∧ disjointChar Y E = 1 ∧
        disjointChar X D + disjointChar (symmDiff X Y) D = 1).card) =
      (Finset.univ.filter fun Y : Finset (Fin m) ↦
        disjointChar Y D = 0 ∧ disjointChar Y E = 1).card *
        (2 * (2 ^ (m - D.card) - 1)) := by
    rw [Finset.card_filter, Finset.sum_mul]
    refine Finset.sum_congr rfl fun Y _ ↦ ?_
    split_ifs with hcond
    · have hYD : ¬ Disjoint Y D := (disjointChar_eq_zero_iff Y D).mp hcond.1
      have hYE : Disjoint Y E := (disjointChar_eq_one_iff Y E).mp hcond.2
      have hYne : Y.Nonempty := not_disjoint_nonempty hYD
      rw [one_mul]
      let S₁ : Finset (Finset (Fin m)) := Finset.univ.filter fun X ↦
        X.Nonempty ∧ disjointChar X D = 1
      let S₂ : Finset (Finset (Fin m)) :=
        (Finset.univ.filter fun X : Finset (Fin m) ↦ X ∩ D = Y ∩ D).erase Y
      have hsplit : (Finset.univ.filter fun X : Finset (Fin m) ↦
          X.Nonempty ∧ Y.Nonempty ∧ X ≠ Y ∧ disjointChar Y E = 1 ∧
            disjointChar X D + disjointChar (symmDiff X Y) D = 1) = S₁ ∪ S₂ := by
        ext X
        simp only [S₁, S₂, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union,
          Finset.mem_erase, ne_eq, disjointChar_add_eq_one_iff, disjointChar_eq_one_iff]
        constructor
        · rintro ⟨hXne, _, hne, _, (⟨hXD, _⟩ | ⟨_, hinter⟩)⟩
          · exact Or.inl ⟨hXne, hXD⟩
          · exact Or.inr ⟨hne, hinter⟩
        · rintro (⟨hXne, hXD⟩ | ⟨hne, hinter⟩)
          · have hne : X ≠ Y := fun heq ↦ hYD (heq ▸ hXD)
            have hinter : X ∩ D ≠ Y ∩ D := fun heq ↦
              hYD (Finset.disjoint_iff_inter_eq_empty.mpr
                (heq.symm.trans (Finset.disjoint_iff_inter_eq_empty.mp hXD)))
            exact ⟨hXne, hYne, hne, hYE, Or.inl ⟨hXD, hinter⟩⟩
          · obtain ⟨hXne, hXD⟩ := inter_eq_nonempty_of_not_disjoint hYD hinter
            exact ⟨hXne, hYne, hne, hYE, Or.inr ⟨hXD, hinter⟩⟩
      have hdisj : Disjoint S₁ S₂ := by
        rw [Finset.disjoint_left]
        intro X hX₁ hX₂
        simp only [S₁, S₂, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase,
          disjointChar_eq_one_iff] at hX₁ hX₂
        exact hYD (Finset.disjoint_iff_inter_eq_empty.mpr
          (hX₂.2.symm.trans (Finset.disjoint_iff_inter_eq_empty.mp hX₁.2)))
      have hYmem : Y ∈ Finset.univ.filter fun X : Finset (Fin m) ↦ X ∩ D = Y ∩ D := by
        simp
      rw [hsplit, Finset.card_union_of_disjoint hdisj]
      have hS₁ : S₁.card = 2 ^ (m - D.card) - 1 := card_filter_nonempty_disjoint D
      have hS₂ : S₂.card = 2 ^ (m - D.card) - 1 := by
        rw [Finset.card_erase_of_mem hYmem,
          card_filter_inter_eq D (Y ∩ D) Finset.inter_subset_right]
      rw [hS₁, hS₂, two_mul]
    · rw [zero_mul, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro X _ ⟨_, _, _, hYE, hadd⟩
      have hYD : Disjoint Y D := by
        by_contra hnd
        exact hcond ⟨(disjointChar_eq_zero_iff Y D).mpr hnd, hYE⟩
      rw [disjointChar_add_eq_one_iff] at hadd
      rcases hadd with ⟨hXD, hinter⟩ | ⟨hXD, hinter⟩
      · exact hinter ((Finset.disjoint_iff_inter_eq_empty.mp hXD).trans
          (Finset.disjoint_iff_inter_eq_empty.mp hYD).symm)
      · exact hXD (Finset.disjoint_iff_inter_eq_empty.mpr
          (hinter.trans (Finset.disjoint_iff_inter_eq_empty.mp hYD)))
  rw [hsum_eq, card_filter_not_disjoint_disjoint]
  have h1 : 1 ≤ 2 ^ (m - D.card) := Nat.one_le_two_pow
  have h2 : 1 ≤ 2 ^ (D.card - (D ∩ E).card) := Nat.one_le_two_pow
  have hexp : (2 : ℤ) ^ (m - E.card) =
      (2 : ℤ) ^ (m - (D ∪ E).card) * (2 : ℤ) ^ (D.card - (D ∩ E).card) := by
    rw [sub_card_eq_sub_union_add_sub_inter D E, pow_add]
  push_cast [h1, h2]
  rw [hexp]
  ring

/-- Closed-form evaluation of `symmDiffPairCount m D E 1 0` in `ℤ`. -/
theorem symmDiffPairCount_one_zero (m : ℕ) (D E : Finset (Fin m)) :
    (symmDiffPairCount m D E 1 0 : ℤ) =
      (2 : ℤ) ^ m * ((2 : ℤ) ^ (m - E.card) - 1) +
        (2 : ℤ) ^ (m - D.card) *
          (1 + (2 : ℤ) ^ (m - (D ∪ E).card) - (2 : ℤ) ^ (m + 1 - E.card)) := by
  rw [symmDiffPairCount_def, card_filter_prod_eq_sum (fun X Y : Finset (Fin m) ↦
    X.Nonempty ∧ Y.Nonempty ∧ X ≠ Y ∧ disjointChar Y E = 1 ∧
      disjointChar X D + disjointChar (symmDiff X Y) D = 0)]
  have hinner (Y : Finset (Fin m)) :
      ((Finset.univ.filter fun X : Finset (Fin m) ↦
        X.Nonempty ∧ Y.Nonempty ∧ X ≠ Y ∧ disjointChar Y E = 1 ∧
          disjointChar X D + disjointChar (symmDiff X Y) D = 0).card : ℤ) =
      (if Y.Nonempty ∧ disjointChar Y E = 1 then
        (2 : ℤ) ^ m - (2 : ℤ) ^ (m - D.card) else 0) -
      (if disjointChar Y D = 0 ∧ disjointChar Y E = 1 then
        (2 : ℤ) ^ (m - D.card) else 0) := by
    split_ifs with hcond1 hcond2 hcond2
    · have hYD : ¬ Disjoint Y D := (disjointChar_eq_zero_iff Y D).mp hcond2.1
      have hYE : Disjoint Y E := (disjointChar_eq_one_iff Y E).mp hcond1.2
      have hYne : Y.Nonempty := hcond1.1
      let A : Finset (Finset (Fin m)) :=
        Finset.univ.filter fun X : Finset (Fin m) ↦ disjointChar X D = 0
      let B : Finset (Finset (Fin m)) :=
        Finset.univ.filter fun X : Finset (Fin m) ↦ X ∩ D = Y ∩ D
      have hsub : B ⊆ A := by
        intro X hX
        simp only [A, B, Finset.mem_filter, Finset.mem_univ, true_and,
          disjointChar_eq_zero_iff] at hX ⊢
        exact (inter_eq_nonempty_of_not_disjoint hYD hX).2
      have hfilt : (Finset.univ.filter fun X : Finset (Fin m) ↦
          X.Nonempty ∧ Y.Nonempty ∧ X ≠ Y ∧ disjointChar Y E = 1 ∧
            disjointChar X D + disjointChar (symmDiff X Y) D = 0) = A \ B := by
        ext X
        simp only [A, B, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_sdiff,
          disjointChar_add_eq_zero_iff, disjointChar_eq_zero_iff, disjointChar_eq_one_iff]
        refine ⟨fun ⟨_, _, _, _, hXD, hinter⟩ ↦ ⟨hXD, hinter⟩, fun ⟨hXD, hinter⟩ ↦ ?_⟩
        exact ⟨not_disjoint_nonempty hXD, hYne, fun heq ↦ hinter (heq ▸ rfl), hYE, hXD, hinter⟩
      have hB_le_A : B.card ≤ A.card := Finset.card_le_card hsub
      rw [card_filter_inter_eq D (Y ∩ D) Finset.inter_subset_right,
        card_filter_not_disjoint D] at hB_le_A
      rw [hfilt, Finset.card_sdiff_of_subset hsub, card_filter_not_disjoint,
        card_filter_inter_eq D (Y ∩ D) Finset.inter_subset_right]
      have hle : 2 ^ (m - D.card) ≤ 2 ^ m := Nat.pow_le_pow_right (by norm_num) (Nat.sub_le m _)
      push_cast [hB_le_A, hle]
      rfl
    · have hYD : Disjoint Y D := by
        by_contra hnd
        exact hcond2 ⟨(disjointChar_eq_zero_iff Y D).mpr hnd, hcond1.2⟩
      have hYE : Disjoint Y E := (disjointChar_eq_one_iff Y E).mp hcond1.2
      have hYne : Y.Nonempty := hcond1.1
      have hfilt : (Finset.univ.filter fun X : Finset (Fin m) ↦
          X.Nonempty ∧ Y.Nonempty ∧ X ≠ Y ∧ disjointChar Y E = 1 ∧
            disjointChar X D + disjointChar (symmDiff X Y) D = 0) =
          Finset.univ.filter fun X : Finset (Fin m) ↦ disjointChar X D = 0 := by
        ext X
        simp only [Finset.mem_filter, Finset.mem_univ, true_and,
          disjointChar_add_eq_zero_iff, disjointChar_eq_zero_iff, disjointChar_eq_one_iff]
        refine ⟨fun ⟨_, _, _, _, hXD, _⟩ ↦ hXD, fun hXD ↦ ?_⟩
        have hinter : X ∩ D ≠ Y ∩ D := fun heq ↦
          hXD (Finset.disjoint_iff_inter_eq_empty.mpr
            (heq.trans (Finset.disjoint_iff_inter_eq_empty.mp hYD)))
        exact ⟨not_disjoint_nonempty hXD, hYne, fun heq ↦ hXD (heq ▸ hYD), hYE, hXD, hinter⟩
      rw [hfilt, card_filter_not_disjoint]
      have hle : 2 ^ (m - D.card) ≤ 2 ^ m := Nat.pow_le_pow_right (by norm_num) (Nat.sub_le m _)
      push_cast [hle]
      ring
    · exfalso
      exact hcond1 ⟨not_disjoint_nonempty ((disjointChar_eq_zero_iff Y D).mp hcond2.1), hcond2.2⟩
    · rw [sub_zero, Nat.cast_eq_zero, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro X _ ⟨_, hYne, _, hYE_eq, _⟩
      exact hcond1 ⟨hYne, hYE_eq⟩
  simp_rw [Nat.cast_sum, hinner, Finset.sum_sub_distrib, ← Finset.sum_filter]
  have hsum1 : (∑ _Y ∈ Finset.univ.filter (fun Y : Finset (Fin m) ↦
      Y.Nonempty ∧ disjointChar Y E = 1), ((2 : ℤ) ^ m - (2 : ℤ) ^ (m - D.card))) =
      ((2 : ℤ) ^ (m - E.card) - 1) * ((2 : ℤ) ^ m - (2 : ℤ) ^ (m - D.card)) := by
    rw [Finset.sum_const, nsmul_eq_mul, card_filter_nonempty_disjoint]
    have h1 : 1 ≤ 2 ^ (m - E.card) := Nat.one_le_two_pow
    push_cast [h1]
    rfl
  have hsum2 : (∑ _Y ∈ Finset.univ.filter (fun Y : Finset (Fin m) ↦
      disjointChar Y D = 0 ∧ disjointChar Y E = 1), (2 : ℤ) ^ (m - D.card)) =
      (2 : ℤ) ^ (m - (D ∪ E).card) * ((2 : ℤ) ^ (D.card - (D ∩ E).card) - 1) *
        (2 : ℤ) ^ (m - D.card) := by
    rw [Finset.sum_const, nsmul_eq_mul, card_filter_not_disjoint_disjoint]
    have h2 : 1 ≤ 2 ^ (D.card - (D ∩ E).card) := Nat.one_le_two_pow
    push_cast [h2]
    rfl
  have hE_le : E.card ≤ m := by simpa using Finset.card_le_univ E
  have hexp1 : (2 : ℤ) ^ (m + 1 - E.card) = 2 * (2 : ℤ) ^ (m - E.card) := by
    have hsub : m + 1 - E.card = (m - E.card) + 1 := by omega
    rw [hsub, pow_succ']
  have hexp2 : (2 : ℤ) ^ (m - (D ∪ E).card) * (2 : ℤ) ^ (D.card - (D ∩ E).card) =
      (2 : ℤ) ^ (m - E.card) := by
    rw [← pow_add, ← sub_card_eq_sub_union_add_sub_inter D E]
  rw [hsum1, hsum2, hexp1, ← hexp2]
  ring

/-- Sum of `symmDiffPairCount m D E 0 i` over `i ∈ ({0, 1, 2} : Finset ℤ)`. -/
theorem sum_symmDiffPairCount_zero (m : ℕ) (D E : Finset (Fin m)) :
    (∑ i ∈ ({0, 1, 2} : Finset ℤ), (symmDiffPairCount m D E 0 i : ℤ)) =
      ((2 : ℤ) ^ m - (2 : ℤ) ^ (m - E.card)) * ((2 : ℤ) ^ m - 2) := by
  have hnat : (∑ i ∈ ({0, 1, 2} : Finset ℤ), symmDiffPairCount m D E 0 i) =
      (Finset.univ.filter fun p : Finset (Fin m) × Finset (Fin m) ↦
        p.1.Nonempty ∧ p.2.Nonempty ∧ p.1 ≠ p.2 ∧ disjointChar p.2 E = 0).card := by
    rw [Finset.sum_congr rfl fun i _ ↦ symmDiffPairCount_def m D E 0 i]
    simp_rw [Finset.card_filter]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    split_ifs with hp
    · set s := disjointChar p.1 D + disjointChar (symmDiff p.1 p.2) D
      have hs : s = 0 ∨ s = 1 ∨ s = 2 := by
        rcases disjointChar_zero_or_one p.1 D with h1 | h1 <;>
          rcases disjointChar_zero_or_one (symmDiff p.1 p.2) D with h2 | h2 <;>
          simp [s, h1, h2]
      have hcond : ∀ x : ℤ, (p.1.Nonempty ∧ p.2.Nonempty ∧ p.1 ≠ p.2 ∧ disjointChar p.2 E = 0 ∧
          s = x) ↔ s = x :=
        fun _ ↦ ⟨fun h ↦ h.2.2.2.2, fun h ↦ ⟨hp.1, hp.2.1, hp.2.2.1, hp.2.2.2, h⟩⟩
      simp_rw [hcond]
      rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
      rcases hs with h | h | h <;> simp [h]
    · have hcond : ∀ x : ℤ, ¬ (p.1.Nonempty ∧ p.2.Nonempty ∧ p.1 ≠ p.2 ∧
          disjointChar p.2 E = 0 ∧
          disjointChar p.1 D + disjointChar (symmDiff p.1 p.2) D = x) :=
        fun _ h ↦ hp ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1⟩
      simp_rw [ite_eq_right_iff.mpr (fun h ↦ absurd h (hcond _))]
      exact Finset.sum_const_zero
  have hprod : (Finset.univ.filter fun p : Finset (Fin m) × Finset (Fin m) ↦
      p.1.Nonempty ∧ p.2.Nonempty ∧ p.1 ≠ p.2 ∧ disjointChar p.2 E = 0).card =
      (Finset.univ.filter fun Y : Finset (Fin m) ↦ disjointChar Y E = 0).card *
        (2 ^ m - 2) := by
    rw [card_filter_prod_eq_sum (fun X Y : Finset (Fin m) ↦
      X.Nonempty ∧ Y.Nonempty ∧ X ≠ Y ∧ disjointChar Y E = 0), Finset.card_filter, Finset.sum_mul]
    refine Finset.sum_congr rfl fun Y _ ↦ ?_
    split_ifs with hYE
    · have hYne : Y.Nonempty := not_disjoint_nonempty ((disjointChar_eq_zero_iff Y E).mp hYE)
      rw [one_mul]
      have hfilt : (Finset.univ.filter fun X : Finset (Fin m) ↦
          X.Nonempty ∧ Y.Nonempty ∧ X ≠ Y ∧ disjointChar Y E = 0) =
          ((Finset.univ : Finset (Finset (Fin m))).erase ∅).erase Y := by
        ext X
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase, ne_eq,
          Finset.ne_empty_iff_nonempty.symm, hYne.ne_empty, not_false_eq_true, hYE, and_true]
        exact and_comm
      have hYmem : Y ∈ (Finset.univ : Finset (Finset (Fin m))).erase ∅ :=
        Finset.mem_erase.mpr ⟨hYne.ne_empty, Finset.mem_univ Y⟩
      rw [hfilt, Finset.card_erase_of_mem hYmem, Finset.card_erase_of_mem (Finset.mem_univ _),
        Finset.card_univ, Fintype.card_finset, Fintype.card_fin]
      omega
    · rw [zero_mul, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro X _ ⟨_, _, _, h⟩
      exact hYE h
  rw [← Nat.cast_sum, hnat, hprod, card_filter_not_disjoint]
  by_cases hm : m = 0
  · subst hm
    simp
  · have hm1 : 1 ≤ m := Nat.one_le_iff_ne_zero.mpr hm
    have h1 : 2 ^ (m - E.card) ≤ 2 ^ m := Nat.pow_le_pow_right (by norm_num) (Nat.sub_le m _)
    have h2 : 2 ≤ 2 ^ m := by
      calc
        2 = 2 ^ 1 := by norm_num
        _ ≤ 2 ^ m := Nat.pow_le_pow_right (by norm_num) hm1
    push_cast [h1, h2]
    rfl

end DisjointnessEnumeration

/-! ### 4. Concrete Non-Vacuity Witnesses -/

section Witnesses

/-- Concrete non-vacuity witness for binary simplicial complexes, maximal elements, the
Chang–Hyun generating polynomial, and character-sum evaluations on `Fin 3 → ZMod 2`. -/
theorem simplicialGenPoly_witness :
    let Δ : Finset (Fin 3 → ZMod 2) :=
      singleGenSimplicialComplex ({0, 1} : Finset (Fin 3)) ∪
        singleGenSimplicialComplex ({1, 2} : Finset (Fin 3))
    IsSimplicialComplex (Δ : Set (Fin 3 → ZMod 2)) ∧
      IsMaximalSimplicialElement (Δ : Set (Fin 3 → ZMod 2)) (simplicialIndicator {0, 1}) ∧
      IsMaximalSimplicialElement (Δ : Set (Fin 3 → ZMod 2)) (simplicialIndicator {1, 2}) ∧
      simplicialGenPoly Δ + simplicialGenPoly Δᶜ =
        ∏ i : Fin 3, (1 + MvPolynomial.X i) ∧
      (∑ t ∈ singleGenSimplicialComplex ({0, 1} : Finset (Fin 3)),
        (-1 : ℤ) ^ (simplicialIndicator ({2} : Finset (Fin 3)) ⬝ᵥ t).val) = 4 ∧
      (∑ t ∈ singleGenSimplicialComplex ({0, 1} : Finset (Fin 3)),
        (-1 : ℤ) ^ (simplicialIndicator ({0} : Finset (Fin 3)) ⬝ᵥ t).val) = 0 := by
  intro Δ
  refine ⟨?_, ?_, ?_, simplicialGenPoly_add_compl Δ, ?_, ?_⟩
  · intro w₁ hw₁ w₂ hsub
    rw [Finset.mem_coe, Finset.mem_union] at hw₁ ⊢
    rcases hw₁ with h | h
    · exact Or.inl (isSimplicialComplex_singleGenSimplicialComplex _ w₁ h w₂ hsub)
    · exact Or.inr (isSimplicialComplex_singleGenSimplicialComplex _ w₁ h w₂ hsub)
  · refine ⟨Finset.mem_coe.mpr (Finset.mem_union_left _ (by simp)), fun v hv hsub ↦ ?_⟩
    rw [Finset.mem_coe, Finset.mem_union, mem_singleGenSimplicialComplex,
      mem_singleGenSimplicialComplex] at hv
    rw [wordSupport_simplicialIndicator] at hsub
    have hv01 : wordSupport v ⊆ ({0, 1} : Finset (Fin 3)) := by
      rcases hv with h | h
      · exact h
      · have h0 : (0 : Fin 3) ∈ wordSupport v := hsub (by decide)
        exact absurd (h h0) (by decide)
    rw [← simplicialIndicator_wordSupport v, Finset.Subset.antisymm hv01 hsub]
  · refine ⟨Finset.mem_coe.mpr (Finset.mem_union_right _ (by simp)), fun v hv hsub ↦ ?_⟩
    rw [Finset.mem_coe, Finset.mem_union, mem_singleGenSimplicialComplex,
      mem_singleGenSimplicialComplex] at hv
    rw [wordSupport_simplicialIndicator] at hsub
    have hv12 : wordSupport v ⊆ ({1, 2} : Finset (Fin 3)) := by
      rcases hv with h | h
      · have h2 : (2 : Fin 3) ∈ wordSupport v := hsub (by decide)
        exact absurd (h h2) (by decide)
      · exact h
    rw [← simplicialIndicator_wordSupport v, Finset.Subset.antisymm hv12 hsub]
  · rw [sum_negOnePow_dotProduct_singleGenSimplicialComplex, wordSupport_simplicialIndicator]
    have hc : ({0, 1} : Finset (Fin 3)).card = 2 := by decide
    have hd : disjointChar ({2} : Finset (Fin 3)) ({0, 1} : Finset (Fin 3)) = 1 := by decide
    rw [hc, hd]
    norm_num
  · rw [sum_negOnePow_dotProduct_singleGenSimplicialComplex, wordSupport_simplicialIndicator]
    have hd : disjointChar ({0} : Finset (Fin 3)) ({0, 1} : Finset (Fin 3)) = 0 := by decide
    rw [hd, mul_zero]

/-- Concrete non-vacuity witness for disjointness and symmetric-difference pair enumeration on
`Fin 4` with `D = {0, 1}` and `E = {1, 2}`. -/
theorem symmDiffPairCount_witness :
    let D : Finset (Fin 4) := {0, 1}
    let E : Finset (Fin 4) := {1, 2}
    (symmDiffPairCount 4 D E 1 0 : ℤ) = 28 ∧
      (symmDiffPairCount 4 D E 1 1 : ℤ) = 12 ∧
      (symmDiffPairCount 4 D E 1 2 : ℤ) = 2 ∧
      (∑ i ∈ ({0, 1, 2} : Finset ℤ), (symmDiffPairCount 4 D E 0 i : ℤ)) = 168 ∧
      (Finset.univ.filter fun X : Finset (Fin 4) ↦
        disjointChar X D = 0 ∧ disjointChar X E = 0).card = 10 ∧
      (Finset.univ.filter fun X : Finset (Fin 4) ↦
        disjointChar X D = 0 ∧ disjointChar X E = 1).card = 2 ∧
      (Finset.univ.filter fun X : Finset (Fin 4) ↦
        disjointChar X D = 1 ∧ disjointChar X E = 0).card = 2 := by
  intro D E
  have hD : D.card = 2 := by decide
  have hE : E.card = 2 := by decide
  have hU : (D ∪ E).card = 3 := by decide
  have hI : (D ∩ E).card = 1 := by decide
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [symmDiffPairCount_one_zero, hD, hE, hU]
    norm_num
  · rw [symmDiffPairCount_one_one, hD, hE, hU]
    norm_num
  · rw [symmDiffPairCount_one_two, hD, hU]
    norm_num
  · rw [sum_symmDiffPairCount_zero, hE]
    norm_num
  · rw [card_filter_not_disjoint_not_disjoint, hD, hE, hU, hI]; decide
  · rw [card_filter_not_disjoint_disjoint, hD, hU, hI]; decide
  · rw [card_filter_disjoint_not_disjoint, hE, hU, hI]; decide

end Witnesses

end TauCeti
