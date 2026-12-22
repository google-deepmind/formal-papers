module

public import PaperLib.Combinatorics.Ramsey.TrailingParamWord
public import Mathlib.SetTheory.Cardinal.Finite

import Mathlib.Basic.Finite.Prod
import Mathlib.Data.Finset.Card

/-!
# Canonical Hales--Jewett Theorem

This module proves the **Canonical Hales--Jewett theorem** (Prömel--Voigt 1983, Theorem C.7) for
rigid parameter words and combinatorial subspaces over any finite alphabet `α` with arbitrary
(possibly infinite) color palettes `κ`:

1. **Product-equivalence colorings and canonical subspaces (`Combinatorics.equivColoring`,
   `Combinatorics.Subspace.IsCanonical`, `Combinatorics.TrailingParamWord.IsCanonical`)**: For a
   setoid `s`
   on `α`, the canonical product coloring `equivColoring s : (Fin n → α) → (Fin n → Quotient s)`
   assigns to each word its coordinatewise `s`-equivalence classes. A subspace `W` is
   `r`-canonical for `c : (Fin n → α) → κ` if `r` is an equivalence relation on `α` and
   `c (W x) = c (W y) ↔ ∀ i, r (x i) (y i)` for all `x, y : Fin m → α`. We establish invariance
   and specialization lemmas showing that the universal relation gives monochromaticity (`IsMono`)
   and equality gives injectivity (`Set.InjOn c (Set.range W)`).
2. **Canonical Hales--Jewett theorem (`exists_canonical_in_high_dimension`)**: Applying
   `Combinatorics.TrailingParamWord.exists_mono_in_high_dimension` at dimension `4 * m + 1` with
   the finite
   two-point equality-pattern palette `(Fin m → α) → (Fin m → α) → Bool`, we show that there exists
   `N` depending only on `α` and `m` (independent of `κ`) such that every `κ`-coloring of
   `Fin N → α` admits a canonical `m`-parameter word `W : TrailingParamWord α m N` (and hence a
   canonical
   combinatorial subspace `W.toSubspace`), together with the setoid product-coloring formulation and
   threshold-monotonicity variants (`exists_canonical_in_high_dimension_ge`).
3. **Two-element specialization and three-element counterexample**: For any finite alphabet `α` with
   `Nat.card α ≤ 2` (in particular `Bool`), every equivalence relation on `α` is either universal or
   equality, yielding `Subspace.exists_mono_or_rainbow_of_card_le_two`. Conversely, for `α = Fin 3`
   with the nontrivial equivalence relation `0 ~ 1 ≁ 2`, `equivColoring` admits a canonical subspace
   everywhere while avoiding both monochromatic and rainbow `m`-dimensional subspaces for all
   `m ≥ 1` and `n : ℕ`.

## Main declarations

- `Combinatorics.equivColoring`, `Combinatorics.equivColoring_def`,
  `Combinatorics.equivColoring_apply`, `Combinatorics.equivColoring_eq_iff`: product-equivalence
  colorings.
- `Combinatorics.Subspace.IsCanonical`, `Combinatorics.TrailingParamWord.IsCanonical`: canonical
  subspace
  and parameter-word predicates, invariance, monochromaticity, and rainbow characterizations.
- `Combinatorics.TrailingParamWord.exists_canonical_in_high_dimension`,
  `Combinatorics.Subspace.exists_canonical_in_high_dimension`,
  `Combinatorics.Subspace.exists_canonical_equivColoring_in_high_dimension`: the Canonical
  Hales--Jewett theorem.
- `Combinatorics.TrailingParamWord.exists_canonical_in_high_dimension_ge`,
  `Combinatorics.Subspace.exists_canonical_in_high_dimension_ge`: threshold-monotonicity forms.
- `Combinatorics.Subspace.exists_mono_or_rainbow_of_card_le_two`,
  `Combinatorics.Subspace.exists_mono_or_rainbow_bool`: two-element monochromatic/rainbow dichotomy.
- `Combinatorics.exists_fin3_equivColoring_canonical_not_mono_not_rainbow`: three-element witness
  admitting canonical subspaces without monochromatic or rainbow subspaces.

## References

* Panna Gehér, Arsenii Sagdeev, Géza Tóth, *Canonical theorems in geometric Ramsey theory*,
  arXiv:2404.11454 (2025) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Function

namespace Combinatorics

/-! ### 1. Product-Equivalence Colorings and Canonical Subspaces -/

section CanonicalDefs

/-- The canonical product coloring on `Fin n → α` induced by a setoid `s` on `α`, mapping each
tuple `x` to its coordinatewise quotient classes `i ↦ Quotient.mk s (x i)`. -/
def equivColoring {α : Type*} {n : ℕ} (s : Setoid α) (x : Fin n → α) : Fin n → Quotient s :=
  fun i ↦ Quotient.mk s (x i)

/-- Definitional formula for `Combinatorics.equivColoring`. -/
theorem equivColoring_def {α : Type*} {n : ℕ} (s : Setoid α) (x : Fin n → α) :
    equivColoring s x = fun i ↦ Quotient.mk s (x i) := rfl

@[simp, grind =]
theorem equivColoring_apply {α : Type*} {n : ℕ} (s : Setoid α) (x : Fin n → α) (i : Fin n) :
    equivColoring s x i = Quotient.mk s (x i) := rfl

@[simp, grind =]
theorem equivColoring_eq_iff {α : Type*} {n : ℕ} (s : Setoid α) (x y : Fin n → α) :
    equivColoring s x = equivColoring s y ↔ ∀ i : Fin n, s.r (x i) (y i) := by
  simp [funext_iff, Quotient.eq]

namespace Subspace

variable {α κ κ' : Type*} {m n : ℕ}

/-- A combinatorial subspace `W : Subspace (Fin m) α (Fin n)` is `r`-canonical for a coloring
`c : (Fin n → α) → κ` if `r` is an equivalence relation on `α` and two points `W x`, `W y` share
the same color if and only if `r (x i) (y i)` holds for every `i : Fin m`. -/
def IsCanonical (r : α → α → Prop) (c : (Fin n → α) → κ)
    (W : Combinatorics.Subspace (Fin m) α (Fin n)) : Prop :=
  Equivalence r ∧ ∀ x y : Fin m → α, c (W x) = c (W y) ↔ ∀ i : Fin m, r (x i) (y i)

/-- Definitional formula for `Combinatorics.Subspace.IsCanonical`. -/
theorem isCanonical_def (r : α → α → Prop) (c : (Fin n → α) → κ)
    (W : Combinatorics.Subspace (Fin m) α (Fin n)) :
    W.IsCanonical r c =
      (Equivalence r ∧ ∀ x y : Fin m → α, c (W x) = c (W y) ↔ ∀ i : Fin m, r (x i) (y i)) := rfl

@[simp, grind =]
theorem isCanonical_iff {r : α → α → Prop} {c : (Fin n → α) → κ}
    {W : Combinatorics.Subspace (Fin m) α (Fin n)} :
    W.IsCanonical r c ↔
      Equivalence r ∧ ∀ x y : Fin m → α, c (W x) = c (W y) ↔ ∀ i : Fin m, r (x i) (y i) := Iff.rfl

/-- Transport `Subspace.IsCanonical` along a palette equivalence `e : κ ≃ κ'`. -/
theorem IsCanonical.of_equiv {r : α → α → Prop} {c : (Fin n → α) → κ}
    {W : Combinatorics.Subspace (Fin m) α (Fin n)} (hW : W.IsCanonical r c) (e : κ ≃ κ') :
    W.IsCanonical r (e ∘ c) :=
  ⟨hW.1, fun x y ↦ by simpa [Function.comp_apply, e.injective.eq_iff] using hW.2 x y⟩

/-- Transport `Subspace.IsCanonical` along an injective palette map `f : κ → κ'`. -/
theorem IsCanonical.comp_injective {r : α → α → Prop} {c : (Fin n → α) → κ}
    {W : Combinatorics.Subspace (Fin m) α (Fin n)} (hW : W.IsCanonical r c) {f : κ → κ'}
    (hf : Injective f) : W.IsCanonical r (f ∘ c) :=
  ⟨hW.1, fun x y ↦ by simpa [Function.comp_apply, hf.eq_iff] using hW.2 x y⟩

/-- Replace `r` by a pointwise equivalent relation in `Subspace.IsCanonical`. -/
theorem IsCanonical.of_rel {r r' : α → α → Prop} {c : (Fin n → α) → κ}
    {W : Combinatorics.Subspace (Fin m) α (Fin n)} (hW : W.IsCanonical r c)
    (hrr' : ∀ a b, r a b ↔ r' a b) : W.IsCanonical r' c :=
  ⟨⟨fun a ↦ (hrr' a a).mp (hW.1.refl a),
    fun hab ↦ (hrr' _ _).mp (hW.1.symm ((hrr' _ _).mpr hab)),
    fun hab hbc ↦ (hrr' _ _).mp (hW.1.trans ((hrr' _ _).mpr hab) ((hrr' _ _).mpr hbc))⟩,
   fun x y ↦ (hW.2 x y).trans (forall_congr' fun i ↦ hrr' (x i) (y i))⟩

/-- A subspace canonical for the universal relation `fun _ _ ↦ True` is monochromatic whenever
`Fin m → α` is nonempty. -/
theorem IsCanonical.isMono {c : (Fin n → α) → κ}
    {W : Combinatorics.Subspace (Fin m) α (Fin n)} (hW : W.IsCanonical (fun _ _ ↦ True) c)
    (hne : Nonempty (Fin m → α)) : W.IsMono c := by
  obtain ⟨x₀⟩ := hne
  exact ⟨c (W x₀), fun x ↦ (hW.2 x x₀).mpr (fun _ ↦ trivial)⟩

/-- Monochromaticity of `W` is equivalent to `W.IsCanonical (fun _ _ ↦ True) c` when `Fin m → α`
is nonempty. -/
theorem isMono_iff_isCanonical_top {c : (Fin n → α) → κ}
    {W : Combinatorics.Subspace (Fin m) α (Fin n)} (hne : Nonempty (Fin m → α)) :
    W.IsMono c ↔ W.IsCanonical (fun _ _ ↦ True) c :=
  ⟨fun ⟨col, hcol⟩ ↦ ⟨⟨fun _ ↦ trivial, fun _ ↦ trivial, fun _ _ ↦ trivial⟩,
    fun x y ↦ by simp [hcol x, hcol y]⟩, fun h ↦ h.isMono hne⟩

/-- A subspace canonical for equality is rainbow (`c` is injective on `Set.range W`). -/
theorem IsCanonical.injOn_range {c : (Fin n → α) → κ}
    {W : Combinatorics.Subspace (Fin m) α (Fin n)} (hW : W.IsCanonical (· = ·) c) :
    Set.InjOn c (Set.range W) := by
  rintro _ ⟨x, rfl⟩ _ ⟨y, rfl⟩ hxy
  exact congrArg W (funext ((hW.2 x y).mp hxy))

/-- A subspace canonical for equality induces an injective map `c ∘ W`. -/
theorem IsCanonical.injective_comp {c : (Fin n → α) → κ}
    {W : Combinatorics.Subspace (Fin m) α (Fin n)} (hW : W.IsCanonical (· = ·) c) :
    Injective (c ∘ W) := fun x y hxy ↦ funext ((hW.2 x y).mp hxy)

/-- Every canonical subspace `W.IsCanonical r c` induces a setoid `s` matching `equivColoring s`. -/
theorem IsCanonical.exists_setoid {r : α → α → Prop} {c : (Fin n → α) → κ}
    {W : Combinatorics.Subspace (Fin m) α (Fin n)} (hW : W.IsCanonical r c) :
    ∃ s : Setoid α, ∀ x y : Fin m → α, c (W x) = c (W y) ↔ equivColoring s x = equivColoring s y :=
  ⟨⟨r, hW.1⟩, fun x y ↦ (hW.2 x y).trans (equivColoring_eq_iff ⟨r, hW.1⟩ x y).symm⟩

end Subspace

namespace TrailingParamWord

variable {α κ κ' : Type*} {m n : ℕ}

/-- A rigid parameter word `W : TrailingParamWord α m n` is `r`-canonical for
`c : (Fin n → α) → κ` if
`W.toSubspace` is `r`-canonical for `c`. -/
def IsCanonical (r : α → α → Prop) (c : (Fin n → α) → κ) (W : TrailingParamWord α m n) : Prop :=
  W.toSubspace.IsCanonical r c

/-- Definitional formula for `Combinatorics.TrailingParamWord.IsCanonical`. -/
theorem isCanonical_def (r : α → α → Prop) (c : (Fin n → α) → κ) (W : TrailingParamWord α m n) :
    W.IsCanonical r c =
      (Equivalence r ∧ ∀ x y : Fin m → α, c (W x) = c (W y) ↔ ∀ i : Fin m, r (x i) (y i)) :=
  rfl

@[simp, grind =]
theorem isCanonical_iff {r : α → α → Prop} {c : (Fin n → α) → κ} {W : TrailingParamWord α m n} :
    W.IsCanonical r c ↔
      Equivalence r ∧ ∀ x y : Fin m → α, c (W x) = c (W y) ↔ ∀ i : Fin m, r (x i) (y i) :=
  Iff.rfl

/-- Bridge from `TrailingParamWord.IsCanonical` to `Subspace.IsCanonical`. -/
theorem IsCanonical.toSubspace {r : α → α → Prop} {c : (Fin n → α) → κ}
    {W : TrailingParamWord α m n}
    (hW : W.IsCanonical r c) : W.toSubspace.IsCanonical r c := hW

/-- Transport `TrailingParamWord.IsCanonical` along a palette equivalence `e : κ ≃ κ'`. -/
theorem IsCanonical.of_equiv {r : α → α → Prop} {c : (Fin n → α) → κ} {W : TrailingParamWord α m n}
    (hW : W.IsCanonical r c) (e : κ ≃ κ') : W.IsCanonical r (e ∘ c) :=
  hW.toSubspace.of_equiv e

/-- Replace `r` by a pointwise equivalent relation in `TrailingParamWord.IsCanonical`. -/
theorem IsCanonical.of_rel {r r' : α → α → Prop} {c : (Fin n → α) → κ} {W : TrailingParamWord α m n}
    (hW : W.IsCanonical r c) (hrr' : ∀ a b, r a b ↔ r' a b) : W.IsCanonical r' c :=
  hW.toSubspace.of_rel hrr'

/-- A `TrailingParamWord` canonical for `fun _ _ ↦ True` is monochromatic on `Fin m → α` when
nonempty. -/
theorem IsCanonical.isMono {c : (Fin n → α) → κ} {W : TrailingParamWord α m n}
    (hW : W.IsCanonical (fun _ _ ↦ True) c) (hne : Nonempty (Fin m → α)) :
    W.toSubspace.IsMono c :=
  hW.toSubspace.isMono hne

/-- A `TrailingParamWord` canonical for equality is rainbow (`c` is injective on `Set.range W`). -/
theorem IsCanonical.injOn_range {c : (Fin n → α) → κ} {W : TrailingParamWord α m n}
    (hW : W.IsCanonical (· = ·) c) : Set.InjOn c (Set.range W) :=
  hW.toSubspace.injOn_range

/-- A `TrailingParamWord` canonical for equality induces an injective map `c ∘ W`. -/
theorem IsCanonical.injective_comp {c : (Fin n → α) → κ} {W : TrailingParamWord α m n}
    (hW : W.IsCanonical (· = ·) c) : Injective (c ∘ W) :=
  hW.toSubspace.injective_comp

end TrailingParamWord

end CanonicalDefs

/-! ### 2. Canonical Hales--Jewett via Graham--Rothschild -/

namespace TrailingParamWord

section ProofHelpers

private def stdWord {α : Type*} (a₀ : α) (m : ℕ) : TrailingParamWord α m (4 * m + 1) where
  idxFun p := if hp : p.val < m then Sum.inr ⟨p.val, hp⟩ else Sum.inl a₀
  proper e := ⟨⟨e.val, by omega⟩, by simp [e.isLt]⟩
  rigid {e₁ e₂} _ p hp := by
    have hlt : p.val < m := by by_contra hnot; simp [hnot] at hp
    simp only [hlt, ↓reduceDIte, Sum.inr.injEq] at hp
    have h1 : p.val = e₁.val := congrArg Fin.val hp
    exact ⟨⟨e₂.val, by omega⟩, by change p.val < e₂.val; omega, by simp [e₂.isLt]⟩

private def posLeft (m : ℕ) (i e : Fin m) : Fin (4 * m + 1) :=
  if e.val < i.val then ⟨e.val, by omega⟩
  else if e = i then ⟨2 * m, by omega⟩
  else ⟨2 * m + 1 + e.val, by omega⟩

private lemma posLeft_strictMono (m : ℕ) (i : Fin m) : StrictMono (posLeft m i) := by
  intro e₁ e₂ he
  have h12 : e₁.val < e₂.val := he
  simp only [posLeft]
  split_ifs <;> simp only [Fin.lt_def] <;> omega

private def swapLeftIdx {α : Type*} {m : ℕ} (z w : Fin m → α) (i : Fin m)
    (p : Fin (4 * m + 1)) : α ⊕ Fin m :=
  if h1 : p.val < m then
    if p.val < i.val then Sum.inr ⟨p.val, h1⟩ else Sum.inl (z ⟨p.val, h1⟩)
  else if h2 : p.val < 2 * m then Sum.inl (w ⟨p.val - m, by omega⟩)
  else if h3 : p.val = 2 * m then Sum.inr i
  else if h4 : p.val < 3 * m + 1 then
    if i.val < p.val - (2 * m + 1) then Sum.inr ⟨p.val - (2 * m + 1), by omega⟩
    else Sum.inl (z ⟨p.val - (2 * m + 1), by omega⟩)
  else Sum.inl (w ⟨p.val - (3 * m + 1), by omega⟩)

private lemma swapLeftIdx_posLeft {α : Type*} {m : ℕ} (z w : Fin m → α) (i e : Fin m) :
    swapLeftIdx z w i (posLeft m i e) = Sum.inr e := by
  by_cases hlt : e.val < i.val
  · simp [swapLeftIdx, posLeft, hlt, e.isLt]
  · by_cases heq : e = i
    · subst heq
      have h1 : ¬ 2 * m < m := by omega
      simp [swapLeftIdx, posLeft, h1]
    · have h1 : ¬ 2 * m + 1 + e.val < m := by omega
      have h2 : ¬ 2 * m + 1 + e.val < 2 * m := by omega
      have h3 : 2 * m + 1 + e.val ≠ 2 * m := by omega
      have h4 : 2 * m + 1 + e.val < 3 * m + 1 := by omega
      have h5 : i.val < e.val :=
          Nat.lt_of_le_of_ne (Nat.not_lt.mp hlt) (fun h ↦ heq (Fin.ext h.symm))
      simp [swapLeftIdx, posLeft, hlt, heq, h1, h2, h3, h4, h5]

private def swapLeft {α : Type*} {m : ℕ} (z w : Fin m → α) (i : Fin m) :
    TrailingParamWord α m (4 * m + 1) where
  idxFun := swapLeftIdx z w i
  proper e := ⟨posLeft m i e, swapLeftIdx_posLeft z w i e⟩
  rigid {e₁ e₂} he p hp := by
    have hpos : p = posLeft m i e₁ := by
      dsimp only [swapLeftIdx] at hp
      split_ifs at hp with h1 hlt h2 h3 h4 hgt
      · have hval : p.val = e₁.val := congrArg Fin.val (Sum.inr.inj hp)
        ext; simp [posLeft, ← hval, hlt]
      · have heq : i = e₁ := Sum.inr.inj hp
        subst heq; ext; simp [posLeft, h3]
      · have hval : p.val - (2 * m + 1) = e₁.val := congrArg Fin.val (Sum.inr.inj hp)
        have hnot1 : ¬ e₁.val < i.val := by omega
        have hne : e₁ ≠ i := fun h ↦ by have := congrArg Fin.val h; omega
        ext; simp [posLeft, hnot1, hne]; omega
    exact ⟨posLeft m i e₂, hpos ▸ posLeft_strictMono m i he, swapLeftIdx_posLeft z w i e₂⟩

private def posRight (m : ℕ) (j e : Fin m) : Fin (4 * m + 1) :=
  if e.val < j.val then ⟨m + e.val, by omega⟩
  else if e = j then ⟨2 * m, by omega⟩
  else ⟨3 * m + 1 + e.val, by omega⟩

private lemma posRight_strictMono (m : ℕ) (j : Fin m) : StrictMono (posRight m j) := by
  intro e₁ e₂ he
  have h12 : e₁.val < e₂.val := he
  simp only [posRight]
  split_ifs <;> simp only [Fin.lt_def] <;> omega

private def swapRightIdx {α : Type*} {m : ℕ} (z w : Fin m → α) (j : Fin m)
    (p : Fin (4 * m + 1)) : α ⊕ Fin m :=
  if h1 : p.val < m then Sum.inl (z ⟨p.val, h1⟩)
  else if h2 : p.val < 2 * m then
    if p.val - m < j.val then Sum.inr ⟨p.val - m, by omega⟩ else Sum.inl (w ⟨p.val - m, by omega⟩)
  else if h3 : p.val = 2 * m then Sum.inr j
  else if h4 : p.val < 3 * m + 1 then Sum.inl (z ⟨p.val - (2 * m + 1), by omega⟩)
  else if j.val < p.val - (3 * m + 1) then Sum.inr ⟨p.val - (3 * m + 1), by omega⟩
  else Sum.inl (w ⟨p.val - (3 * m + 1), by omega⟩)

private lemma swapRightIdx_posRight {α : Type*} {m : ℕ} (z w : Fin m → α) (j e : Fin m) :
    swapRightIdx z w j (posRight m j e) = Sum.inr e := by
  by_cases hlt : e.val < j.val
  · have h1 : ¬ m + e.val < m := by omega
    have h2 : m + e.val < 2 * m := by omega
    simp [swapRightIdx, posRight, hlt, h1, h2]
  · by_cases heq : e = j
    · subst heq
      have h1 : ¬ 2 * m < m := by omega
      simp [swapRightIdx, posRight, h1]
    · have h1 : ¬ 3 * m + 1 + e.val < m := by omega
      have h2 : ¬ 3 * m + 1 + e.val < 2 * m := by omega
      have h3 : 3 * m + 1 + e.val ≠ 2 * m := by omega
      have h4 : ¬ 3 * m + 1 + e.val < 3 * m + 1 := by omega
      have h5 : j.val < e.val :=
          Nat.lt_of_le_of_ne (Nat.not_lt.mp hlt) (fun h ↦ heq (Fin.ext h.symm))
      simp [swapRightIdx, posRight, hlt, heq, h1, h2, h3, h4, h5]

private def swapRight {α : Type*} {m : ℕ} (z w : Fin m → α) (j : Fin m) :
    TrailingParamWord α m (4 * m + 1) where
  idxFun := swapRightIdx z w j
  proper e := ⟨posRight m j e, swapRightIdx_posRight z w j e⟩
  rigid {e₁ e₂} he p hp := by
    have hpos : p = posRight m j e₁ := by
      dsimp only [swapRightIdx] at hp
      split_ifs at hp with h1 h2 hlt h3 h4 hgt
      · have hval : p.val - m = e₁.val := congrArg Fin.val (Sum.inr.inj hp)
        have hlt' : e₁.val < j.val := by omega
        ext; simp [posRight, hlt']; omega
      · have heq : j = e₁ := Sum.inr.inj hp
        subst heq; ext; simp [posRight, h3]
      · have hval : p.val - (3 * m + 1) = e₁.val := congrArg Fin.val (Sum.inr.inj hp)
        have hnot1 : ¬ e₁.val < j.val := by omega
        have hne : e₁ ≠ j := fun h ↦ by have := congrArg Fin.val h; omega
        ext; simp [posRight, hnot1, hne]; omega
    exact ⟨posRight m j e₂, hpos ▸ posRight_strictMono m j he, swapRightIdx_posRight z w j e₂⟩

private lemma swapLeft_eval_eq_swapRight {α : Type*} {m : ℕ} (z w : Fin m → α) (i j : Fin m)
    (t : α) :
    swapLeft z w i (Function.update z i t) = swapRight z w j (Function.update w j t) := by
  ext p
  simp only [coe_apply, swapLeft, swapRight, swapLeftIdx, swapRightIdx]
  by_cases h1 : p.val < m
  · simp only [h1, ↓reduceDIte]
    split_ifs with hlt <;> simp only [Sum.elim_inr, Sum.elim_inl, _root_.id]
    · exact Function.update_of_ne (Fin.ne_of_lt (show (⟨p.val, h1⟩ : Fin m) < i from hlt)) t z
  · by_cases h2 : p.val < 2 * m
    · simp only [h1, ↓reduceDIte, h2]
      split_ifs with hlt <;> simp only [Sum.elim_inr, Sum.elim_inl, _root_.id]
      · exact (Function.update_of_ne (Fin.ne_of_lt (show (⟨p.val - m, by omega⟩ : Fin m) < j from
          hlt)) t w).symm
    · by_cases h3 : p.val = 2 * m
      · rw [h3] at h1; simp [h1, h3]
      · by_cases h4 : p.val < 3 * m + 1
        · simp only [h1, ↓reduceDIte, h2, h3, h4]
          split_ifs with hgt <;> simp only [Sum.elim_inr, Sum.elim_inl, _root_.id]
          · exact Function.update_of_ne (Fin.ne_of_gt (show i < ⟨p.val - (2 * m + 1), by omega⟩ from
              hgt)) t z
        · simp only [h1, ↓reduceDIte, h2, h3, h4]
          split_ifs with hgt <;> simp only [Sum.elim_inr, Sum.elim_inl, _root_.id]
          · exact (Function.update_of_ne (Fin.ne_of_gt (show j < ⟨p.val - (3 * m +
              1), by omega⟩ from
              hgt)) t w).symm

private def shiftId {α : Type*} {m : ℕ} (a₀ : α) (i₀ : Fin m) :
    TrailingParamWord α m (4 * m + 1) where
  idxFun p :=
    if h0 : p.val = 0 then Sum.inr i₀
    else if hp : p.val ≤ m then Sum.inr ⟨p.val - 1, by omega⟩
    else Sum.inl a₀
  proper e := ⟨⟨e.val + 1, by omega⟩, by have h1 : e.val + 1 ≤ m := e.isLt; simp [h1]⟩
  rigid {e₁ e₂} he p hp := by
    have hq : e₂.val + 1 ≤ m := e₂.isLt
    refine ⟨⟨e₂.val + 1, by omega⟩, ?_, by simp [hq]⟩
    change p.val < e₂.val + 1
    by_cases hp0 : p.val = 0
    · omega
    · by_cases hpm : p.val ≤ m
      · simp only [hp0, ↓reduceDIte, hpm, Sum.inr.injEq] at hp
        have h1 : p.val - 1 = e₁.val := congrArg Fin.val hp
        have hlt : e₁.val < e₂.val := he
        omega
      · simp [hp0, hpm] at hp

private def shiftConst {α : Type*} {m : ℕ} (a a₀ : α) :
    TrailingParamWord α m (4 * m + 1) where
  idxFun p :=
    if h0 : p.val = 0 then Sum.inl a
    else if hp : p.val ≤ m then Sum.inr ⟨p.val - 1, by omega⟩
    else Sum.inl a₀
  proper e := ⟨⟨e.val + 1, by omega⟩, by have h1 : e.val + 1 ≤ m := e.isLt; simp [h1]⟩
  rigid {e₁ e₂} he p hp := by
    by_cases hp0 : p.val = 0
    · simp [hp0] at hp
    · by_cases hpm : p.val ≤ m
      · simp only [hp0, ↓reduceDIte, hpm, Sum.inr.injEq] at hp
        have h1 : p.val - 1 = e₁.val := congrArg Fin.val hp
        have hlt : e₁.val < e₂.val := he
        have hq : e₂.val + 1 ≤ m := e₂.isLt
        exact ⟨⟨e₂.val + 1, by omega⟩, by change p.val < e₂.val + 1; omega, by simp [hq]⟩
      · simp [hp0, hpm] at hp

private def shiftSwap {α : Type*} {m : ℕ} (hm : 0 < m) (a a₀ : α) :
    TrailingParamWord α m (4 * m + 1) where
  idxFun p :=
    if hp0 : p.val = 0 then Sum.inr ⟨0, hm⟩
    else if hp1 : p.val = 1 then Sum.inl a
    else if hpm : p.val ≤ m then Sum.inr ⟨p.val - 1, by omega⟩
    else Sum.inl a₀
  proper e := by
    by_cases he0 : e.val = 0
    · exact ⟨⟨0, by omega⟩, by simp [show (⟨0, hm⟩ : Fin m) = e from Fin.ext he0.symm]⟩
    · refine ⟨⟨e.val + 1, by omega⟩, ?_⟩
      have h3 : e.val + 1 ≤ m := e.isLt
      simp [he0, h3]
  rigid {e₁ e₂} he p hp := by
    have hlt : e₁.val < e₂.val := he
    have hne0 : e₂.val ≠ 0 := by omega
    have hq3 : e₂.val + 1 ≤ m := e₂.isLt
    refine ⟨⟨e₂.val + 1, by omega⟩, ?_, by simp [hne0, hq3]⟩
    change p.val < e₂.val + 1
    by_cases hp0 : p.val = 0
    · omega
    · by_cases hp1 : p.val = 1
      · simp [hp1] at hp
      · by_cases hpm : p.val ≤ m
        · simp only [hp0, ↓reduceDIte, hp1, hpm, Sum.inr.injEq] at hp
          have h1 : p.val - 1 = e₁.val := congrArg Fin.val hp
          omega
        · simp [hp0, hp1, hpm] at hp

private lemma shiftId_eq_shiftConst {α : Type*} {m : ℕ} (a₀ : α) (i₀ : Fin m) (y : Fin m → α) :
    shiftId a₀ i₀ y = shiftConst (y i₀) a₀ y := by
  ext p; simp only [coe_apply, shiftId, shiftConst]; split_ifs <;> simp

private lemma shiftSwap_update_eq_shiftId {α : Type*} {m : ℕ} (hm : 0 < m) (a₀ : α)
    (i₀ : Fin m) (x : Fin m → α) :
    shiftSwap hm (x ⟨0, hm⟩) a₀ (Function.update x ⟨0, hm⟩ (x i₀)) = shiftId a₀ i₀ x := by
  ext p
  simp only [coe_apply, shiftSwap, shiftId]
  by_cases hp0 : p.val = 0
  · simp [hp0]
  · by_cases hp1 : p.val = 1
    · have hpm : 1 ≤ m := hm
      simp [hp1, hpm, show (⟨0, hm⟩ : Fin m) = ⟨1 - 1, by omega⟩ from rfl]
    · by_cases hpm : p.val ≤ m
      · simp only [hp0, ↓reduceDIte, hp1, hpm, Sum.elim_inr]
        exact Function.update_of_ne (fun h ↦ hp1 (by
          have hval : p.val - 1 = 0 := congrArg Fin.val h; omega)) _ x
      · simp [hp0, hp1, hpm]

private lemma shiftSwap_update_eq_shiftConst {α : Type*} {m : ℕ} (hm : 0 < m) (a₀ : α)
    (x y : Fin m → α) (i₀ : Fin m) :
    shiftSwap hm (x ⟨0, hm⟩) a₀ (Function.update x ⟨0, hm⟩ (y i₀)) = shiftConst (y i₀) a₀ x := by
  ext p
  simp only [coe_apply, shiftSwap, shiftConst]
  by_cases hp0 : p.val = 0
  · simp [hp0]
  · by_cases hp1 : p.val = 1
    · have hpm : 1 ≤ m := hm
      simp [hp1, hpm, show (⟨0, hm⟩ : Fin m) = ⟨1 - 1, by omega⟩ from rfl]
    · by_cases hpm : p.val ≤ m
      · simp only [hp0, ↓reduceDIte, hp1, hpm, Sum.elim_inr]
        exact Function.update_of_ne (fun h ↦ hp1 (by
          have hval : p.val - 1 = 0 := congrArg Fin.val h; omega)) _ x
      · simp [hp0, hp1, hpm]

private lemma hybridize_eq {α : Type*} {m : ℕ} (E : (Fin m → α) → (Fin m → α) → Prop)
    (hE : Equivalence E) (r : α → α → Prop)
    (hstep : ∀ (z : Fin m → α) (i : Fin m) (a b : α),
      E (Function.update z i a) (Function.update z i b) ↔ r a b)
    (x y : Fin m → α) (hxy : ∀ i : Fin m, r (x i) (y i)) : E x y := by
  have hprefix : ∀ k : ℕ, k ≤ m → E x (fun i ↦ if i.val < k then y i else x i) := by
    intro k
    induction k with
    | zero => intro _; simpa using hE.refl x
    | succ k ih =>
      intro hk
      have ihk := ih (Nat.le_of_succ_le hk)
      let hk_fin : Fin m := ⟨k, hk⟩
      let z : Fin m → α := fun i ↦ if i.val < k then y i else x i
      have hz1 : Function.update z hk_fin (x hk_fin) = z := by
        ext i
        by_cases hi : i = hk_fin
        · subst hi; simp [z, hk_fin]
        · rw [Function.update_of_ne hi]
      have hz2 : Function.update z hk_fin (y hk_fin) =
          fun i ↦ if i.val < k + 1 then y i else x i := by
        ext i
        by_cases hi : i = hk_fin
        · subst hi; simp [hk_fin]
        · have hne : i.val ≠ k := fun h ↦ hi (Fin.ext h)
          rw [Function.update_of_ne hi]
          simp only [z]
          split_ifs <;> first | rfl | omega
      have hupd : E (Function.update z hk_fin (x hk_fin)) (Function.update z hk_fin (y hk_fin)) :=
        (hstep z hk_fin (x hk_fin) (y hk_fin)).mpr (hxy hk_fin)
      rw [hz1, hz2] at hupd
      exact hE.trans ihk hupd
  simpa using hprefix m le_rfl

end ProofHelpers

/-- **Canonical Hales--Jewett theorem for parameter words**: for every finite alphabet `α` and
dimension `m : ℕ`, there exists `N : ℕ` (independent of the color type `κ`) such that every
coloring `c : (Fin N → α) → κ` admits a rigid parameter word `W : TrailingParamWord α m N` and an
equivalence relation `r : α → α → Prop` with `c (W x) = c (W y) ↔ ∀ i, r (x i) (y i)`. -/
theorem exists_canonical_in_high_dimension (α : Type*) [Finite α] (m : ℕ) :
    ∃ N : ℕ, ∀ {κ : Type*} (c : (Fin N → α) → κ),
      ∃ (W : TrailingParamWord α m N) (r : α → α → Prop),
        Equivalence r ∧ ∀ x y : Fin m → α, c (W x) = c (W y) ↔ ∀ i : Fin m, r (x i) (y i) := by
  classical
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · refine ⟨0, fun c ↦ ⟨id α 0, (· = ·), eq_equivalence, fun x y ↦ ?_⟩⟩
    have hxy : x = y := Subsingleton.elim x y
    subst hxy
    simp
  · by_cases hα : Nonempty α
    · obtain ⟨a₀⟩ := hα
      let κ₀ : Type _ := (Fin m → α) → (Fin m → α) → Bool
      obtain ⟨N, hN⟩ := exists_mono_in_high_dimension α m (4 * m + 1) κ₀
      refine ⟨N, fun {κ} c ↦ ?_⟩
      let c' : TrailingParamWord α m N → κ₀ := fun u x y ↦ decide (c (u x) = c (u y))
      obtain ⟨W, col, hW⟩ := hN c'
      let E : (Fin m → α) → (Fin m → α) → Prop := fun x y ↦ col x y = true
      have hE_iff : ∀ (σ : TrailingParamWord α m (4 * m + 1)) (x y : Fin m → α),
          c (W (σ x)) = c (W (σ y)) ↔ E x y := by
        intro σ x y
        have h1 : c' (W.comp σ) = col := hW σ
        have h2 := congrFun (congrFun h1 x) y
        simp only [c', comp_apply] at h2
        simp [E, ← h2]
      let σ₀ : TrailingParamWord α m (4 * m + 1) := stdWord a₀ m
      have hE : Equivalence E :=
        ⟨fun x ↦ (hE_iff σ₀ x x).mp rfl,
         fun hxy ↦ (hE_iff σ₀ _ _).mp ((hE_iff σ₀ _ _).mpr hxy).symm,
         fun hxy hyz ↦
           (hE_iff σ₀ _ _).mp (((hE_iff σ₀ _ _).mpr hxy).trans ((hE_iff σ₀ _ _).mpr hyz))⟩
      let iZero : Fin m := ⟨0, hm⟩
      let r : α → α → Prop := fun a b ↦
        E (Function.update (fun _ ↦ a₀) iZero a) (Function.update (fun _ ↦ a₀) iZero b)
      have hr : Equivalence r :=
        ⟨fun a ↦ hE.refl _, fun h ↦ hE.symm h, fun h1 h2 ↦ hE.trans h1 h2⟩
      have hcoord_indep : ∀ (z w : Fin m → α) (i j : Fin m) (a b : α),
          E (Function.update z i a) (Function.update z i b) ↔
            E (Function.update w j a) (Function.update w j b) := by
        intro z w i j a b
        have ha := swapLeft_eval_eq_swapRight z w i j a
        have hb := swapLeft_eval_eq_swapRight z w i j b
        rw [← hE_iff (swapLeft z w i), ← hE_iff (swapRight z w j), ha, hb]
      have hstep : ∀ (z : Fin m → α) (i : Fin m) (a b : α),
          E (Function.update z i a) (Function.update z i b) ↔ r a b :=
        fun z i a b ↦ hcoord_indep z (fun _ ↦ a₀) i iZero a b
      refine ⟨W.comp σ₀, r, hr, fun x y ↦ ?_⟩
      rw [comp_apply, comp_apply, hE_iff σ₀ x y]
      refine ⟨fun hxy i₀ ↦ ?_, fun hxy ↦ hybridize_eq E hE r hstep x y hxy⟩
      have heq1 : c (W (shiftId a₀ i₀ y)) = c (W (shiftConst (y i₀) a₀ y)) := by
        rw [shiftId_eq_shiftConst]
      have heq2 : c (W (shiftId a₀ i₀ x)) = c (W (shiftConst (y i₀) a₀ x)) := by
        have h1 : c (W (shiftId a₀ i₀ x)) = c (W (shiftId a₀ i₀ y)) := (hE_iff _ x y).mpr hxy
        have h2 : c (W (shiftConst (y i₀) a₀ x)) = c (W (shiftConst (y i₀) a₀ y)) :=
          (hE_iff _ x y).mpr hxy
        exact h1.trans (heq1.trans h2.symm)
      rw [← shiftSwap_update_eq_shiftId hm a₀ i₀ x,
          ← shiftSwap_update_eq_shiftConst hm a₀ x y i₀] at heq2
      exact (hstep x iZero (x i₀) (y i₀)).mp ((hE_iff (shiftSwap hm (x iZero) a₀) _ _).mp heq2)
    · rw [not_nonempty_iff] at hα
      refine ⟨m, fun c ↦ ⟨id α m, (· = ·), eq_equivalence, fun x ↦ isEmptyElim (x ⟨0, hm⟩)⟩⟩

private def padLeftWord {α : Type*} {m N₀ N : ℕ} (a : α) (h : N₀ ≤ N)
    (w : TrailingParamWord α m N₀) : TrailingParamWord α m N where
  idxFun i := if hi : i.val < N - N₀ then Sum.inl a else w.idxFun ⟨i.val - (N - N₀), by omega⟩
  proper e := by
    obtain ⟨j, hj⟩ := w.proper e
    exact ⟨⟨N - N₀ + j.val, by omega⟩, by simp [show ¬ N - N₀ + j.val < N - N₀ by omega, hj]⟩
  rigid {e₁ e₂} he i hi := by
    have hnot : ¬ i.val < N - N₀ := by by_contra hlt; simp [hlt] at hi
    simp only [hnot, ↓reduceDIte] at hi
    obtain ⟨j₀, hj₀_lt, hj₀⟩ := w.rigid he ⟨i.val - (N - N₀), by omega⟩ hi
    refine ⟨⟨N - N₀ + j₀.val, by omega⟩, ?_, ?_⟩
    · change i.val < N - N₀ + j₀.val; change i.val - (N - N₀) < j₀.val at hj₀_lt; omega
    · simp [show ¬ N - N₀ + j₀.val < N - N₀ by omega, hj₀]

private def padLeftFun {α : Type*} {N₀ N : ℕ} (a : α) (h : N₀ ≤ N) (u : Fin N₀ → α) : Fin N → α :=
  fun i ↦ if hi : i.val < N - N₀ then a else u ⟨i.val - (N - N₀), by omega⟩

private lemma padLeftWord_apply {α : Type*} {m N₀ N : ℕ} (a : α) (h : N₀ ≤ N)
    (w : TrailingParamWord α m N₀) (x : Fin m → α) :
    padLeftWord a h w x = padLeftFun a h (w x) := by
  ext i; by_cases hi : i.val < N - N₀ <;> simp [padLeftWord, padLeftFun, hi]

/-- Threshold-monotonicity form of the Canonical Hales--Jewett theorem for parameter words:
whenever `α` is nonempty or `0 < m`, there exists `N₀` such that every `N ≥ N₀` admits an
`r`-canonical `m`-parameter word for any coloring `c : (Fin N → α) → κ`. -/
theorem exists_canonical_in_high_dimension_ge (α : Type*) [Finite α] (m : ℕ)
    (h : Nonempty α ∨ 0 < m) :
    ∃ N₀ : ℕ, ∀ N ≥ N₀, ∀ {κ : Type*} (c : (Fin N → α) → κ),
      ∃ (W : TrailingParamWord α m N) (r : α → α → Prop), W.IsCanonical r c := by
  by_cases hα : Nonempty α
  · obtain ⟨a₀⟩ := hα
    obtain ⟨N₀, hN₀⟩ := exists_canonical_in_high_dimension α m
    refine ⟨N₀, fun N hle {κ} c ↦ ?_⟩
    obtain ⟨W₀, r, hr, hW₀⟩ := hN₀ (fun u ↦ c (padLeftFun a₀ hle u))
    refine ⟨padLeftWord a₀ hle W₀, r, hr, fun x y ↦ ?_⟩
    simpa [padLeftWord_apply] using hW₀ x y
  · rw [not_nonempty_iff] at hα
    have hm : 0 < m := h.resolve_left (not_nonempty_iff.mpr hα)
    refine ⟨m, fun N hle {κ} c ↦ ⟨⟨fun i ↦ if hi : i.val < m then Sum.inr ⟨i.val, hi⟩
      else Sum.inr ⟨m - 1, Nat.sub_lt hm Nat.zero_lt_one⟩,
      fun e ↦ ⟨⟨e.val, lt_of_lt_of_le e.isLt hle⟩, by simp [e.isLt]⟩,
      fun {e₁ e₂} he i hi ↦ by
        by_cases hi_lt : i.val < m
        · simp only [hi_lt, ↓reduceDIte, Sum.inr.injEq] at hi
          have h1 : i.val = e₁.val := congrArg Fin.val hi
          exact ⟨⟨e₂.val, lt_of_lt_of_le e₂.isLt hle⟩, by change i.val < e₂.val; omega, by simp
              [e₂.isLt]⟩
        · simp only [hi_lt, ↓reduceDIte, Sum.inr.injEq] at hi
          have h1 : e₁.val = m - 1 := congrArg Fin.val hi.symm
          have hlt : e₁.val < e₂.val := he
          omega⟩, (· = ·), eq_equivalence, fun x ↦ isEmptyElim (x ⟨0, hm⟩)⟩⟩

end TrailingParamWord

namespace Subspace

/-- **Canonical Hales--Jewett theorem**: for every finite alphabet `α` and dimension `m : ℕ`,
there exists `N : ℕ` (independent of `κ`) such that every coloring `c : (Fin N → α) → κ` admits
an `r`-canonical combinatorial subspace `W : Combinatorics.Subspace (Fin m) α (Fin N)`. -/
theorem exists_canonical_in_high_dimension (α : Type*) [Finite α] (m : ℕ) :
    ∃ N : ℕ, ∀ {κ : Type*} (c : (Fin N → α) → κ),
      ∃ (W : Combinatorics.Subspace (Fin m) α (Fin N)) (r : α → α → Prop), W.IsCanonical r c := by
  obtain ⟨N, hN⟩ := TrailingParamWord.exists_canonical_in_high_dimension α m
  refine ⟨N, fun c ↦ ?_⟩
  obtain ⟨W, r, hr, hW⟩ := hN c
  exact ⟨W.toSubspace, r, hr, fun x y ↦ by simpa using hW x y⟩

/-- Setoid product-coloring formulation of the Canonical Hales--Jewett theorem: every coloring of
`Fin N → α` admits a subspace `W` and a setoid `s` on `α` such that `c (W x) = c (W y)` iff
`equivColoring s x = equivColoring s y`. -/
theorem exists_canonical_equivColoring_in_high_dimension (α : Type*) [Finite α] (m : ℕ) :
    ∃ N : ℕ, ∀ {κ : Type*} (c : (Fin N → α) → κ),
      ∃ (W : Combinatorics.Subspace (Fin m) α (Fin N)) (s : Setoid α),
        ∀ x y : Fin m → α, c (W x) = c (W y) ↔ equivColoring s x = equivColoring s y := by
  obtain ⟨N, hN⟩ := exists_canonical_in_high_dimension α m
  refine ⟨N, fun c ↦ ?_⟩
  obtain ⟨W, _, hW⟩ := hN c
  exact ⟨W, hW.exists_setoid⟩

/-- Threshold-monotonicity form of the Canonical Hales--Jewett theorem for subspaces. -/
theorem exists_canonical_in_high_dimension_ge (α : Type*) [Finite α] (m : ℕ)
    (h : Nonempty α ∨ 0 < m) :
    ∃ N₀ : ℕ, ∀ N ≥ N₀, ∀ {κ : Type*} (c : (Fin N → α) → κ),
      ∃ (W : Combinatorics.Subspace (Fin m) α (Fin N)) (r : α → α → Prop), W.IsCanonical r c := by
  obtain ⟨N₀, hN₀⟩ := TrailingParamWord.exists_canonical_in_high_dimension_ge α m h
  refine ⟨N₀, fun N hle {κ} c ↦ ?_⟩
  obtain ⟨W, r, hr, hW⟩ := hN₀ N hle c
  exact ⟨W.toSubspace, r, hr, fun x y ↦ by simpa using hW x y⟩

private lemma equivalence_trivial_of_card_le_two {α : Type*} [Finite α]
    (hcard : Nat.card α ≤ 2) {r : α → α → Prop} (hr : Equivalence r) :
    (∀ a b : α, r a b) ∨ (∀ a b : α, r a b ↔ a = b) := by
  classical
  cases nonempty_fintype α
  have hfc : Fintype.card α ≤ 2 := by simpa [Nat.card_eq_fintype_card] using hcard
  by_cases hsub : Subsingleton α
  · left
    intro a b
    rw [Subsingleton.elim a b]
    exact hr.refl b
  · rw [not_subsingleton_iff_nontrivial] at hsub
    obtain ⟨a, b, hab⟩ := exists_pair_ne α
    have hmem : ∀ x : α, x = a ∨ x = b := by
      intro x
      by_contra hnot
      push Not at hnot
      have h3 : ({a, b, x} : Finset α).card = 3 := by
        rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
        · simp [hnot.2.symm]
        · simp [hab, hnot.1.symm]
      have hle : ({a, b, x} : Finset α).card ≤ Fintype.card α := Finset.card_le_univ _
      omega
    by_cases hrab : r a b
    · left; intro u v
      rcases hmem u with rfl | rfl <;> rcases hmem v with rfl | rfl <;>
        first | exact hr.refl _ | exact hrab | exact hr.symm hrab
    · right; intro u v
      refine ⟨fun huv ↦ ?_, by rintro rfl; exact hr.refl _⟩
      rcases hmem u with rfl | rfl <;> rcases hmem v with rfl | rfl <;>
        first | rfl | exact absurd huv hrab | exact absurd (hr.symm huv) hrab

/-- Two-element specialization of the Canonical Hales--Jewett theorem: when `Nat.card α ≤ 2`,
every equivalence relation on `α` is trivial, so every arbitrary-palette coloring of `Fin N → α`
contains either a monochromatic or a rainbow `m`-dimensional subspace. -/
theorem exists_mono_or_rainbow_of_card_le_two (α : Type*) [Finite α] (hcard : Nat.card α ≤ 2)
    (m : ℕ) :
    ∃ N : ℕ, ∀ {κ : Type*} (c : (Fin N → α) → κ),
      ∃ W : Combinatorics.Subspace (Fin m) α (Fin N),
        W.IsMono c ∨ Set.InjOn c (Set.range W) := by
  obtain ⟨N, hN⟩ := exists_canonical_in_high_dimension α m
  refine ⟨N, fun c ↦ ?_⟩
  obtain ⟨W, r, hW⟩ := hN c
  by_cases hne : Nonempty (Fin m → α)
  · rcases equivalence_trivial_of_card_le_two hcard hW.1 with hall | heq
    · exact ⟨W, Or.inl ((hW.of_rel fun a b ↦ ⟨fun _ ↦ trivial, fun _ ↦ hall a b⟩).isMono hne)⟩
    · exact ⟨W, Or.inr (hW.of_rel heq).injOn_range⟩
  · refine ⟨W, Or.inr ?_⟩
    rintro _ ⟨x, rfl⟩
    exact False.elim (hne ⟨x⟩)

/-- Binary-alphabet (`Bool`) Canonical Hales--Jewett dichotomy: there exists `N` (independent of
the color palette `κ`) such that every coloring of `Fin N → Bool` contains either a monochromatic
or a rainbow `m`-dimensional subspace. -/
theorem exists_mono_or_rainbow_bool (m : ℕ) :
    ∃ N : ℕ, ∀ {κ : Type*} (c : (Fin N → Bool) → κ),
      ∃ W : Combinatorics.Subspace (Fin m) Bool (Fin N),
        W.IsMono c ∨ Set.InjOn c (Set.range W) :=
  exists_mono_or_rainbow_of_card_le_two Bool (by simp) m

end Subspace

/-! ### 3. Three-Element Counterexample to Monochromatic/Rainbow Dichotomy -/

section Witness

/-- Positive and negative three-element witness for the Canonical Hales--Jewett theorem: for the
nontrivial equivalence relation `r x y ↔ (x = 2 ↔ y = 2)` on `Fin 3` (`0 ~ 1 ≁ 2`) with setoid `s`,
every `m`-dimensional subspace of `Fin n → Fin 3` is `r`-canonical for `equivColoring s`, while
for all `m ≥ 1` and `n : ℕ` no `m`-dimensional subspace is monochromatic or rainbow. -/
theorem exists_fin3_equivColoring_canonical_not_mono_not_rainbow :
    ∃ s : Setoid (Fin 3),
      (∀ (m n : ℕ) (W : Combinatorics.Subspace (Fin m) (Fin 3) (Fin n)),
        W.IsCanonical s.r (equivColoring s)) ∧
      (∀ (m n : ℕ), 0 < m → ∀ W : Combinatorics.Subspace (Fin m) (Fin 3) (Fin n),
        ¬ W.IsMono (equivColoring s) ∧ ¬ Set.InjOn (equivColoring s) (Set.range W)) := by
  let r : Fin 3 → Fin 3 → Prop := fun x y ↦ (x = 2 ↔ y = 2)
  have hr : Equivalence r := ⟨fun _ ↦ Iff.rfl, fun h ↦ h.symm, fun h1 h2 ↦ h1.trans h2⟩
  let s : Setoid (Fin 3) := ⟨r, hr⟩
  refine ⟨s, fun m n W ↦ ⟨hr, fun x y ↦ ?_⟩, fun m n hm W ↦ ?_⟩
  · rw [equivColoring_eq_iff]
    constructor
    · intro h e
      obtain ⟨i, hi⟩ := W.proper e
      simpa [Subspace.apply_inr hi] using h i
    · intro h i
      cases hi : W.idxFun i with
      | inl a => simp [Subspace.apply_inl hi]
      | inr e => simpa [Subspace.apply_inr hi] using h e
  · obtain ⟨i₀, hi₀⟩ := W.proper ⟨0, hm⟩
    constructor
    · rintro ⟨col, hcol⟩
      have h02 : equivColoring s (W fun _ ↦ 0) = equivColoring s (W fun _ ↦ 2) :=
        (hcol (fun _ ↦ 0)).trans (hcol (fun _ ↦ 2)).symm
      have hr02 : s.r (W (fun _ ↦ 0) i₀) (W (fun _ ↦ 2) i₀) :=
        (equivColoring_eq_iff s _ _).mp h02 i₀
      rw [Subspace.apply_inr hi₀, Subspace.apply_inr hi₀] at hr02
      change ((0 : Fin 3) = 2 ↔ (2 : Fin 3) = 2) at hr02
      exact absurd (hr02.mpr rfl) (by decide)
    · intro hinj
      have h01 : equivColoring s (W fun _ ↦ 0) = equivColoring s (W fun _ ↦ 1) := by
        rw [equivColoring_eq_iff]
        intro i
        cases hi : W.idxFun i with
        | inl a => simp [Subspace.apply_inl hi]
        | inr e =>
          simp only [Subspace.apply_inr hi]
          change (0 : Fin 3) = 2 ↔ (1 : Fin 3) = 2
          decide
      have hW01 : W (fun _ ↦ 0) = W (fun _ ↦ 1) :=
        hinj ⟨fun _ ↦ 0, rfl⟩ ⟨fun _ ↦ 1, rfl⟩ h01
      have hcoord : W (fun _ ↦ 0) i₀ = W (fun _ ↦ 1) i₀ := congrFun hW01 i₀
      simp [Subspace.apply_inr hi₀] at hcoord

end Witness

end Combinatorics
