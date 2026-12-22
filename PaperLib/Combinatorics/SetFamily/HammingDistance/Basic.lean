module

public import Mathlib.Data.ZMod.Basic
public import Mathlib.InformationTheory.Hamming
public import PaperLib.InformationTheory.Coding.PrescribedDistance

import TauCeti.InformationTheory.Hamming

/-!
# Hamming Distance Sets, Positive Distance Sets, and Rainbow Subsets

This module develops foundational combinatorial infrastructure for Hamming distance sets and
rainbow subsets on finite product spaces `∀ i, β i` (`[Fintype ι]`, `[∀ i, DecidableEq (β i)]`),
together with binary even-weight codes, all proved unconditionally under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`).

All public declarations live in `namespace PaperLib.Finset`.

1. **Hamming distance sets `PaperLib.Finset.hammingDistSet`**:
   the set of all pairwise Hamming distances `{hammingDist x y | x, y ∈ S}` realized by a finite
   subset `S`, with membership, monotonicity, interval bound `⊆ Finset.Icc 0 (Fintype.card ι)`,
   cardinality bound `≤ Fintype.card ι + 1`, and invariance under coordinatewise symbol injections,
   coordinate bijections, `TauCeti.hammingIsometry`, left/right group translations, and the
   zero-padding embedding `PaperLib.Finset.zeroPadEmb` from `Fin m → α` to `Fin n → α` (`m ≤ n`).
2. **Positive Hamming distance sets `PaperLib.Finset.hammingPosDistSet`**:
   the set of all nonzero pairwise Hamming distances `{hammingDist x y | x, y ∈ S, x ≠ y}`,
   its relation `hammingDistSet S = insert 0 (hammingPosDistSet S)` for nonempty `S`, the
   cardinality bound `#(hammingPosDistSet S) ≤ (#S).choose 2` via `S.powersetCard 2`, and the full
   invariance API.
3. **Rainbow subsets `PaperLib.Finset.IsRainbow` and extremal rainbow size
   `PaperLib.Finset.maxRainbowCard`**:
   subsets `R` whose `(R.card).choose 2` unordered pairs realize pairwise distinct Hamming
   distances, characterized by `(hammingPosDistSet R).card = R.card.choose 2 ↔ IsRainbow R`,
   decidability (`IsRainbow.instDecidable`), heredity, invariance under all distance-preserving
   embeddings/isometries, attainment `exists_isRainbow_subset_card_eq_maxRainbowCard`, extremal
   characterization `maxRainbowCard_eq_iff`, and lower bounds on `#(hammingPosDistSet S)` and
   `#(hammingDistSet S)`.
4. **Binary even-weight codes `PaperLib.Finset.evenWeightCode`**:
   exact cardinality `(evenWeightCode n).card = 2 ^ (n - 1)` for `1 ≤ n`, evenness of pairwise
   distances, and the upper bound `#(hammingDistSet (evenWeightCode n)) ≤ n / 2 + 1`.

## Main definitions

* `PaperLib.Finset.zeroPadEmb`: zero-padding embedding from `Fin m → α` to `Fin n → α` (`m ≤ n`).
* `PaperLib.Finset.hammingDistSet`: set of all pairwise Hamming distances realized in `S`.
* `PaperLib.Finset.hammingPosDistSet`: set of nonzero pairwise Hamming distances realized in `S`.
* `PaperLib.Finset.IsRainbow`: predicate asserting distinct pairs in `R` realize distinct distances.
* `PaperLib.Finset.maxRainbowCard`: maximum cardinality of a rainbow subset of `S`.
* `PaperLib.Finset.evenWeightCode`: binary even-weight code of length `n` over `ZMod 2`.

## Main results

* `PaperLib.Finset.zeroPadEmb_apply`, `PaperLib.Finset.hammingDist_zeroPadEmb`,
  `PaperLib.Finset.hammingNorm_zeroPadEmb`, `PaperLib.Finset.hammingDistSet_def`,
  `PaperLib.Finset.mem_hammingDistSet`, `PaperLib.Finset.hammingDistSet_empty`,
  `PaperLib.Finset.hammingDistSet_singleton`, `PaperLib.Finset.zero_mem_hammingDistSet`,
  `PaperLib.Finset.hammingDistSet_mono`, `PaperLib.Finset.hammingDistSet_subset_Icc`,
  `PaperLib.Finset.card_hammingDistSet_le`, `PaperLib.Finset.hammingDistSet_image_comp`,
  `PaperLib.Finset.hammingDistSet_image_equiv`,
  `PaperLib.Finset.hammingDistSet_image_hammingIsometry`,
  `PaperLib.Finset.hammingDistSet_image_add_left`,
  `PaperLib.Finset.hammingDistSet_image_add_right`,
  `PaperLib.Finset.hammingDistSet_image_zeroPadEmb`.
* `PaperLib.Finset.hammingPosDistSet_def`, `PaperLib.Finset.mem_hammingPosDistSet`,
  `PaperLib.Finset.hammingPosDistSet_empty`, `PaperLib.Finset.hammingPosDistSet_singleton`,
  `PaperLib.Finset.zero_notMem_hammingPosDistSet`,
  `PaperLib.Finset.hammingPosDistSet_subset_hammingDistSet`,
  `PaperLib.Finset.hammingPosDistSet_mono`, `PaperLib.Finset.hammingPosDistSet_subset_Icc`,
  `PaperLib.Finset.hammingDistSet_eq_insert_hammingPosDistSet`,
  `PaperLib.Finset.card_hammingDistSet_eq_card_hammingPosDistSet_add_one`,
  `PaperLib.Finset.card_hammingPosDistSet_le_choose_two`,
  `PaperLib.Finset.hammingPosDistSet_image_comp`,
  `PaperLib.Finset.hammingPosDistSet_image_equiv`,
  `PaperLib.Finset.hammingPosDistSet_image_hammingIsometry`,
  `PaperLib.Finset.hammingPosDistSet_image_add_left`,
  `PaperLib.Finset.hammingPosDistSet_image_add_right`,
  `PaperLib.Finset.hammingPosDistSet_image_zeroPadEmb`.
* `PaperLib.Finset.isRainbow_def`, `PaperLib.Finset.isRainbow_iff`,
  `PaperLib.Finset.IsRainbow.instDecidable`, `PaperLib.Finset.IsRainbow.mono`,
  `PaperLib.Finset.isRainbow_empty`, `PaperLib.Finset.isRainbow_of_subsingleton`,
  `PaperLib.Finset.isRainbow_singleton`, `PaperLib.Finset.isRainbow_pair`,
  `PaperLib.Finset.IsRainbow.image_comp`, `PaperLib.Finset.IsRainbow.image_equiv`,
  `PaperLib.Finset.IsRainbow.image_hammingIsometry`, `PaperLib.Finset.IsRainbow.image_add_left`,
  `PaperLib.Finset.IsRainbow.image_add_right`, `PaperLib.Finset.IsRainbow.image_zeroPadEmb`,
  `PaperLib.Finset.card_hammingPosDistSet_eq_choose_two_iff_isRainbow`,
  `PaperLib.Finset.IsRainbow.card_choose_two_le_card_hammingPosDistSet`,
  `PaperLib.Finset.IsRainbow.card_choose_two_le_card_hammingDistSet`.
* `PaperLib.Finset.maxRainbowCard_def`,
  `PaperLib.Finset.exists_isRainbow_subset_card_eq_maxRainbowCard`,
  `PaperLib.Finset.IsRainbow.card_le_maxRainbowCard`, `PaperLib.Finset.maxRainbowCard_le_iff`,
  `PaperLib.Finset.maxRainbowCard_eq_iff`, `PaperLib.Finset.maxRainbowCard_mono`,
  `PaperLib.Finset.maxRainbowCard_empty`, `PaperLib.Finset.maxRainbowCard_singleton`,
  `PaperLib.Finset.maxRainbowCard_le_card`, `PaperLib.Finset.one_le_maxRainbowCard_of_nonempty`,
  `PaperLib.Finset.two_le_maxRainbowCard_iff`, `PaperLib.Finset.maxRainbowCard_image_comp`,
  `PaperLib.Finset.maxRainbowCard_image_equiv`,
  `PaperLib.Finset.maxRainbowCard_image_hammingIsometry`,
  `PaperLib.Finset.maxRainbowCard_image_add_left`,
  `PaperLib.Finset.maxRainbowCard_image_add_right`,
  `PaperLib.Finset.maxRainbowCard_image_zeroPadEmb`,
  `PaperLib.Finset.maxRainbowCard_choose_two_le_card_hammingPosDistSet`,
  `PaperLib.Finset.maxRainbowCard_choose_two_le_card_hammingDistSet`.
* `PaperLib.Finset.evenWeightCode_def`, `PaperLib.Finset.mem_evenWeightCode`,
  `PaperLib.Finset.card_evenWeightCode`, `PaperLib.Finset.even_hammingDist_of_mem_evenWeightCode`,
  `PaperLib.Finset.card_hammingDistSet_evenWeightCode_le`.

## References

* F. J. MacWilliams and N. J. A. Sloane (1977), *The Theory of Error-Correcting Codes*,
  North-Holland, `doi:10.1016/s0924-6509(08)x7030-8`.
* P. Frankl and V. Rödl (1987), *Forbidden Intersections*, Transactions of the American Mathematical
  Society **300**, 259–286, `doi:10.1090/s0002-9947-1987-0871675-6`.
* N. Alon and J. H. Spencer (2000), *The Probabilistic Method*, John Wiley & Sons,
  `doi:10.1002/0471722154`.
* P. Keevash, N. Lifshitz, E. Long, and D. Minzer (2023), *Forbidden intersections for codes*,
  Journal of the London Mathematical Society, `doi:10.1112/jlms.12801`.
* Nataly Brukhim, Ariel Bruner, Orit E. Raz, *A note on the distinct distances problem over
  finite fields*, arXiv:2510.10869 (2025) (source licensed under CC BY 4.0).

## Tags

combinatorics, set families, Hamming distance, rainbow subsets, even-weight codes
-/

public section

open _root_.Finset

namespace PaperLib.Finset

/-! ### Helper lemmas for invariance under distance-preserving embeddings -/

private lemma hammingDistSet_image_of_dist {ι κ : Type*} {β : ι → Type*} {γ : κ → Type*}
    [Fintype ι] [Fintype κ] [∀ i, DecidableEq (β i)] [∀ j, DecidableEq (γ j)]
    (S : Finset (∀ i, β i)) (Φ : (∀ i, β i) → (∀ j, γ j))
    (hΦ : ∀ x y, hammingDist (Φ x) (Φ y) = hammingDist x y) :
    ((S.image Φ) ×ˢ (S.image Φ)).image (fun p ↦ hammingDist p.1 p.2) =
      (S ×ˢ S).image (fun p ↦ hammingDist p.1 p.2) := by
  ext d
  simp only [mem_image, mem_product, Prod.exists]
  constructor
  · rintro ⟨_, _, ⟨⟨x, hx, rfl⟩, ⟨y, hy, rfl⟩⟩, rfl⟩
    exact ⟨x, y, ⟨hx, hy⟩, (hΦ x y).symm⟩
  · rintro ⟨x, y, ⟨hx, hy⟩, rfl⟩
    exact ⟨Φ x, Φ y, ⟨⟨x, hx, rfl⟩, ⟨y, hy, rfl⟩⟩, hΦ x y⟩

private lemma hammingPosDistSet_image_of_inj_dist {ι κ : Type*} {β : ι → Type*} {γ : κ → Type*}
    [Fintype ι] [Fintype κ] [∀ i, DecidableEq (β i)] [∀ j, DecidableEq (γ j)]
    (S : Finset (∀ i, β i)) (Φ : (∀ i, β i) → (∀ j, γ j))
    (hinj : Function.Injective Φ) (hΦ : ∀ x y, hammingDist (Φ x) (Φ y) = hammingDist x y) :
    (S.image Φ).offDiag.image (fun p ↦ hammingDist p.1 p.2) =
      S.offDiag.image (fun p ↦ hammingDist p.1 p.2) := by
  ext d
  simp only [mem_image, mem_offDiag, Prod.exists]
  constructor
  · rintro ⟨_, _, ⟨⟨x, hx, rfl⟩, ⟨y, hy, rfl⟩, hne⟩, rfl⟩
    exact ⟨x, y, ⟨hx, hy, fun h ↦ hne (congrArg Φ h)⟩, (hΦ x y).symm⟩
  · rintro ⟨x, y, ⟨hx, hy, hne⟩, rfl⟩
    exact ⟨Φ x, Φ y, ⟨⟨x, hx, rfl⟩, ⟨y, hy, rfl⟩, fun h ↦ hne (hinj h)⟩, hΦ x y⟩

private lemma hammingDist_comp_equiv {ι κ : Type*} {β : ι → Type*}
    [Fintype ι] [Fintype κ] [∀ i, DecidableEq (β i)]
    (e : κ ≃ ι) (x y : ∀ i, β i) :
    hammingDist (fun j ↦ x (e j)) (fun j ↦ y (e j)) = hammingDist x y := by
  simp only [hammingDist]
  exact card_equiv e (by simp)

private lemma comp_equiv_injective {ι κ : Type*} {β : ι → Type*} (e : κ ≃ ι) :
    Function.Injective (fun (x : ∀ i, β i) (j : κ) ↦ x (e j)) := by
  intro x y hxy
  funext i
  exact (fun a (ha : a = i) (h : x a = y a) ↦ ha ▸ h)
    (e (e.symm i)) (e.apply_symm_apply i) (congrFun hxy (e.symm i))

private lemma comp_symbol_injective {ι : Type*} {β γ : ι → Type*}
    (f : ∀ i, β i → γ i) (hf : ∀ i, Function.Injective (f i)) :
    Function.Injective (fun (x : ∀ i, β i) (i : ι) ↦ f i (x i)) :=
  fun _ _ hxy ↦ funext fun i ↦ hf i (congrFun hxy i)

/-! ### Zero-padding embedding -/

section ZeroPad

/-- Zero-padding embedding from `Fin m → α` into `Fin n → α` (when `m ≤ n`), extending each
length-`m` word by zeros at coordinates `i ≥ m`. -/
@[expose]
def zeroPadEmb {α : Type*} [Zero α] {m n : ℕ} (hmn : m ≤ n) : (Fin m → α) ↪ (Fin n → α) where
  toFun x i := if h : i.val < m then x ⟨i.val, h⟩ else 0
  inj' x y h := by
    funext j
    have hj := congrFun h ⟨j.val, lt_of_lt_of_le j.isLt hmn⟩
    simpa [j.isLt] using hj

@[simp, grind =]
theorem zeroPadEmb_apply {α : Type*} [Zero α] {m n : ℕ} (hmn : m ≤ n)
    (x : Fin m → α) (i : Fin n) :
    zeroPadEmb hmn x i = if h : i.val < m then x ⟨i.val, h⟩ else 0 :=
  rfl

/-- Zero-padding preserves Hamming distance when `m ≤ n`. -/
@[simp]
theorem hammingDist_zeroPadEmb {α : Type*} [Zero α] [DecidableEq α] {m n : ℕ} (hmn : m ≤ n)
    (x y : Fin m → α) :
    hammingDist (zeroPadEmb hmn x) (zeroPadEmb hmn y) = hammingDist x y := by
  rw [hammingDist, hammingDist]
  symm
  refine card_bij (fun (j : Fin m) _ ↦ Fin.castLE hmn j) ?_ ?_ ?_
  · intro j hj
    rw [mem_filter] at hj ⊢
    refine ⟨mem_univ _, ?_⟩
    simpa [zeroPadEmb_apply, j.isLt] using hj.2
  · intro j₁ _ j₂ _ h
    exact Fin.castLE_injective hmn h
  · intro i hi
    rw [mem_filter] at hi
    have hne : zeroPadEmb hmn x i ≠ zeroPadEmb hmn y i := hi.2
    rw [zeroPadEmb_apply, zeroPadEmb_apply] at hne
    have him : i.val < m := by
      by_contra hge
      simp [hge] at hne
    refine ⟨⟨i.val, him⟩, mem_filter.mpr ⟨mem_univ _, ?_⟩, Fin.ext rfl⟩
    simpa [him] using hne

/-- Zero-padding preserves Hamming weight when `m ≤ n`. -/
@[simp]
theorem hammingNorm_zeroPadEmb {α : Type*} [Zero α] [DecidableEq α] {m n : ℕ} (hmn : m ≤ n)
    (x : Fin m → α) :
    hammingNorm (zeroPadEmb hmn x) = hammingNorm x := by
  have h0 : zeroPadEmb hmn (0 : Fin m → α) = 0 := by
    ext i
    simp [zeroPadEmb_apply]
  rw [← hammingDist_zero_right, ← h0, hammingDist_zeroPadEmb, hammingDist_zero_right]

end ZeroPad

/-! ### Hamming distance sets -/

section HammingDistSet

variable {ι : Type*} {β : ι → Type*} [Fintype ι] [∀ i, DecidableEq (β i)]

/-- The finite set of all pairwise Hamming distances realized by elements of `S`. -/
@[expose]
def hammingDistSet (S : Finset (∀ i, β i)) : Finset ℕ :=
  (S ×ˢ S).image fun p ↦ hammingDist p.1 p.2

/-- Definitional expansion of `PaperLib.Finset.hammingDistSet`. -/
theorem hammingDistSet_def (S : Finset (∀ i, β i)) :
    hammingDistSet S = (S ×ˢ S).image fun p ↦ hammingDist p.1 p.2 :=
  rfl

/-- Membership characterization for `PaperLib.Finset.hammingDistSet`. -/
@[simp, grind =]
theorem mem_hammingDistSet {S : Finset (∀ i, β i)} {d : ℕ} :
    d ∈ hammingDistSet S ↔ ∃ x ∈ S, ∃ y ∈ S, hammingDist x y = d := by
  simp only [hammingDistSet_def, mem_image, mem_product, Prod.exists]
  constructor
  · rintro ⟨x, y, ⟨hx, hy⟩, rfl⟩
    exact ⟨x, hx, y, hy, rfl⟩
  · rintro ⟨x, hx, y, hy, rfl⟩
    exact ⟨x, y, ⟨hx, hy⟩, rfl⟩

@[simp]
theorem hammingDistSet_empty :
    hammingDistSet (∅ : Finset (∀ i, β i)) = ∅ := by
  simp [hammingDistSet_def]

@[simp]
theorem hammingDistSet_singleton (x : ∀ i, β i) :
    hammingDistSet ({x} : Finset (∀ i, β i)) = {0} := by
  ext d
  simp [eq_comm]

/-- Zero belongs to `hammingDistSet S` whenever `S` is nonempty. -/
theorem zero_mem_hammingDistSet {S : Finset (∀ i, β i)} (hS : S.Nonempty) :
    0 ∈ hammingDistSet S := by
  obtain ⟨x, hx⟩ := hS
  exact mem_hammingDistSet.mpr ⟨x, hx, x, hx, hammingDist_self x⟩

/-- Monotonicity of `PaperLib.Finset.hammingDistSet` under subset inclusion. -/
@[gcongr]
theorem hammingDistSet_mono {S T : Finset (∀ i, β i)} (hST : S ⊆ T) :
    hammingDistSet S ⊆ hammingDistSet T := by
  intro d hd
  obtain ⟨x, hx, y, hy, rfl⟩ := mem_hammingDistSet.mp hd
  exact mem_hammingDistSet.mpr ⟨x, hST hx, y, hST hy, rfl⟩

/-- Every realized Hamming distance lies in `Finset.Icc 0 (Fintype.card ι)`. -/
theorem hammingDistSet_subset_Icc (S : Finset (∀ i, β i)) :
    hammingDistSet S ⊆ Icc 0 (Fintype.card ι) := by
  intro d hd
  obtain ⟨x, _, y, _, rfl⟩ := mem_hammingDistSet.mp hd
  exact mem_Icc.mpr ⟨Nat.zero_le _, hammingDist_le_card_fintype⟩

/-- A code in `∀ i, β i` realizes at most `Fintype.card ι + 1` distinct Hamming distances. -/
theorem card_hammingDistSet_le (S : Finset (∀ i, β i)) :
    (hammingDistSet S).card ≤ Fintype.card ι + 1 := by
  simpa [Nat.card_Icc] using card_le_card (hammingDistSet_subset_Icc S)

/-- Coordinatewise symbol injections preserve `PaperLib.Finset.hammingDistSet`. -/
theorem hammingDistSet_image_comp {γ : ι → Type*} [∀ i, DecidableEq (γ i)]
    (S : Finset (∀ i, β i)) (f : ∀ i, β i → γ i) (hf : ∀ i, Function.Injective (f i)) :
    hammingDistSet (S.image fun x i ↦ f i (x i)) = hammingDistSet S :=
  hammingDistSet_image_of_dist S _ fun _ _ ↦ hammingDist_comp f hf

/-- Relabeling coordinates along an equivalence `e : κ ≃ ι` preserves
`PaperLib.Finset.hammingDistSet`. -/
@[simp]
theorem hammingDistSet_image_equiv {κ : Type*} [Fintype κ]
    (S : Finset (∀ i, β i)) (e : κ ≃ ι) :
    hammingDistSet (S.image fun x j ↦ x (e j)) = hammingDistSet S :=
  hammingDistSet_image_of_dist S _ (hammingDist_comp_equiv e)

/-- Left group translation preserves `PaperLib.Finset.hammingDistSet`. -/
theorem hammingDistSet_image_add_left [∀ i, AddGroup (β i)]
    (S : Finset (∀ i, β i)) (a : ∀ i, β i) :
    hammingDistSet (S.image (a + ·)) = hammingDistSet S :=
  hammingDistSet_image_of_dist S (a + ·) fun _ _ ↦
    hammingDist_comp (fun i b ↦ a i + b) (fun i ↦ add_right_injective (a i))

/-- Right group translation preserves `PaperLib.Finset.hammingDistSet`. -/
theorem hammingDistSet_image_add_right [∀ i, AddGroup (β i)]
    (S : Finset (∀ i, β i)) (a : ∀ i, β i) :
    hammingDistSet (S.image (· + a)) = hammingDistSet S :=
  hammingDistSet_image_of_dist S (· + a) fun _ _ ↦
    hammingDist_comp (fun i b ↦ b + a i) (fun i ↦ add_left_injective (a i))

end HammingDistSet

/-- `TauCeti.hammingIsometry` preserves `PaperLib.Finset.hammingDistSet`. -/
@[simp]
theorem hammingDistSet_image_hammingIsometry {ι κ α β : Type*}
    [Fintype ι] [Fintype κ] [DecidableEq α] [DecidableEq β]
    (S : Finset (ι → α)) (e : κ ≃ ι) (σ : κ → α ≃ β) :
    hammingDistSet (S.image (TauCeti.hammingIsometry e σ)) = hammingDistSet S :=
  hammingDistSet_image_of_dist S _ (TauCeti.hammingDist_hammingIsometry e σ)

/-- Zero-padding from `Fin m → α` to `Fin n → α` (`m ≤ n`) preserves
`PaperLib.Finset.hammingDistSet`. -/
@[simp]
theorem hammingDistSet_image_zeroPadEmb {α : Type*} [Zero α] [DecidableEq α]
    {m n : ℕ} (hmn : m ≤ n) (S : Finset (Fin m → α)) :
    hammingDistSet (S.image (zeroPadEmb hmn)) = hammingDistSet S :=
  hammingDistSet_image_of_dist S (zeroPadEmb hmn) (hammingDist_zeroPadEmb hmn)

/-! ### Positive Hamming distance sets -/

section HammingPosDistSet

variable {ι : Type*} {β : ι → Type*} [Fintype ι] [∀ i, DecidableEq (β i)]

/-- The finite set of all nonzero pairwise Hamming distances realized by distinct elements
of `S`. -/
@[expose]
def hammingPosDistSet (S : Finset (∀ i, β i)) : Finset ℕ :=
  S.offDiag.image fun p ↦ hammingDist p.1 p.2

/-- Definitional expansion of `PaperLib.Finset.hammingPosDistSet`. -/
theorem hammingPosDistSet_def (S : Finset (∀ i, β i)) :
    hammingPosDistSet S = S.offDiag.image fun p ↦ hammingDist p.1 p.2 :=
  rfl

/-- Membership characterization for `PaperLib.Finset.hammingPosDistSet`. -/
@[simp, grind =]
theorem mem_hammingPosDistSet {S : Finset (∀ i, β i)} {d : ℕ} :
    d ∈ hammingPosDistSet S ↔ ∃ x ∈ S, ∃ y ∈ S, x ≠ y ∧ hammingDist x y = d := by
  simp only [hammingPosDistSet_def, mem_image, mem_offDiag, Prod.exists]
  constructor
  · rintro ⟨x, y, ⟨hx, hy, hne⟩, rfl⟩
    exact ⟨x, hx, y, hy, hne, rfl⟩
  · rintro ⟨x, hx, y, hy, hne, rfl⟩
    exact ⟨x, y, ⟨hx, hy, hne⟩, rfl⟩

@[simp]
theorem hammingPosDistSet_empty :
    hammingPosDistSet (∅ : Finset (∀ i, β i)) = ∅ := by
  simp [hammingPosDistSet_def]

@[simp]
theorem hammingPosDistSet_singleton (x : ∀ i, β i) :
    hammingPosDistSet ({x} : Finset (∀ i, β i)) = ∅ := by
  ext d
  simp

/-- Zero never belongs to `PaperLib.Finset.hammingPosDistSet`. -/
theorem zero_notMem_hammingPosDistSet (S : Finset (∀ i, β i)) :
    0 ∉ hammingPosDistSet S := by
  intro h0
  obtain ⟨x, _, y, _, hxy, hdist⟩ := mem_hammingPosDistSet.mp h0
  exact hxy (hammingDist_eq_zero.mp hdist)

/-- Every positive distance belongs to the full distance set. -/
theorem hammingPosDistSet_subset_hammingDistSet (S : Finset (∀ i, β i)) :
    hammingPosDistSet S ⊆ hammingDistSet S := by
  intro d hd
  obtain ⟨x, hx, y, hy, _, rfl⟩ := mem_hammingPosDistSet.mp hd
  exact mem_hammingDistSet.mpr ⟨x, hx, y, hy, rfl⟩

/-- Monotonicity of `PaperLib.Finset.hammingPosDistSet` under subset inclusion. -/
@[gcongr]
theorem hammingPosDistSet_mono {S T : Finset (∀ i, β i)} (hST : S ⊆ T) :
    hammingPosDistSet S ⊆ hammingPosDistSet T := by
  intro d hd
  obtain ⟨x, hx, y, hy, hxy, rfl⟩ := mem_hammingPosDistSet.mp hd
  exact mem_hammingPosDistSet.mpr ⟨x, hST hx, y, hST hy, hxy, rfl⟩

/-- Every nonzero Hamming distance realized in `S` lies in `Finset.Icc 1 (Fintype.card ι)`. -/
theorem hammingPosDistSet_subset_Icc (S : Finset (∀ i, β i)) :
    hammingPosDistSet S ⊆ Icc 1 (Fintype.card ι) := by
  intro d hd
  obtain ⟨x, _, y, _, hxy, rfl⟩ := mem_hammingPosDistSet.mp hd
  exact mem_Icc.mpr ⟨hammingDist_pos.mpr hxy, hammingDist_le_card_fintype⟩

/-- For nonempty `S`, `hammingDistSet S` is obtained by inserting `0` into `hammingPosDistSet S`. -/
theorem hammingDistSet_eq_insert_hammingPosDistSet {S : Finset (∀ i, β i)} (hS : S.Nonempty) :
    hammingDistSet S = insert 0 (hammingPosDistSet S) := by
  ext d
  simp only [mem_hammingDistSet, mem_insert, mem_hammingPosDistSet]
  constructor
  · rintro ⟨x, hx, y, hy, rfl⟩
    by_cases hxy : x = y
    · subst hxy
      exact Or.inl (hammingDist_self x)
    · exact Or.inr ⟨x, hx, y, hy, hxy, rfl⟩
  · rintro (rfl | ⟨x, hx, y, hy, _, rfl⟩)
    · obtain ⟨x, hx⟩ := hS
      exact ⟨x, hx, x, hx, hammingDist_self x⟩
    · exact ⟨x, hx, y, hy, rfl⟩

/-- For nonempty `S`, `#(hammingDistSet S) = #(hammingPosDistSet S) + 1`. -/
theorem card_hammingDistSet_eq_card_hammingPosDistSet_add_one {S : Finset (∀ i, β i)}
    (hS : S.Nonempty) :
    (hammingDistSet S).card = (hammingPosDistSet S).card + 1 := by
  rw [hammingDistSet_eq_insert_hammingPosDistSet hS,
    card_insert_of_notMem (zero_notMem_hammingPosDistSet S)]

private def pairDist (p : Finset (∀ i, β i)) : ℕ :=
  (p ×ˢ p).sup fun q ↦ hammingDist q.1 q.2

private lemma pairDist_pair (x y : ∀ i, β i) :
    pairDist ({x, y} : Finset (∀ i, β i)) = hammingDist x y := by
  dsimp only [pairDist]
  apply le_antisymm
  · refine Finset.sup_le fun ⟨q₁, q₂⟩ hq ↦ ?_
    simp only [mem_product, mem_insert, mem_singleton] at hq
    rcases hq with ⟨rfl | rfl, rfl | rfl⟩
    · simp
    · exact le_rfl
    · rw [hammingDist_comm]
    · simp
  · exact Finset.le_sup (f := fun q : (∀ i, β i) × (∀ i, β i) ↦ hammingDist q.1 q.2)
      (b := (x, y)) (mem_product.mpr ⟨mem_insert_self x ({y} : Finset (∀ i, β i)),
        mem_insert_of_mem (mem_singleton_self y)⟩)

private lemma hammingPosDistSet_eq_image_powersetCard (S : Finset (∀ i, β i)) :
    hammingPosDistSet S = (S.powersetCard 2).image pairDist := by
  ext d
  simp only [mem_hammingPosDistSet, mem_image, mem_powersetCard]
  constructor
  · rintro ⟨x, hx, y, hy, hxy, rfl⟩
    exact ⟨{x, y}, ⟨insert_subset_iff.mpr ⟨hx, singleton_subset_iff.mpr hy⟩, card_pair hxy⟩,
      pairDist_pair x y⟩
  · rintro ⟨p, ⟨hpS, hp2⟩, rfl⟩
    obtain ⟨x, y, hxy, rfl⟩ := card_eq_two.mp hp2
    exact ⟨x, hpS (mem_insert_self x {y}), y, hpS (mem_insert_of_mem (mem_singleton_self y)),
      hxy, (pairDist_pair x y).symm⟩

/-- A code `S` realizes at most `(S.card).choose 2` distinct nonzero Hamming distances. -/
theorem card_hammingPosDistSet_le_choose_two (S : Finset (∀ i, β i)) :
    (hammingPosDistSet S).card ≤ S.card.choose 2 := by
  rw [hammingPosDistSet_eq_image_powersetCard]
  exact card_image_le.trans (card_powersetCard 2 S).le

/-- Coordinatewise symbol injections preserve `PaperLib.Finset.hammingPosDistSet`. -/
theorem hammingPosDistSet_image_comp {γ : ι → Type*} [∀ i, DecidableEq (γ i)]
    (S : Finset (∀ i, β i)) (f : ∀ i, β i → γ i) (hf : ∀ i, Function.Injective (f i)) :
    hammingPosDistSet (S.image fun x i ↦ f i (x i)) = hammingPosDistSet S :=
  hammingPosDistSet_image_of_inj_dist S _ (comp_symbol_injective f hf)
    fun _ _ ↦ hammingDist_comp f hf

/-- Relabeling coordinates along an equivalence `e : κ ≃ ι` preserves
`PaperLib.Finset.hammingPosDistSet`. -/
@[simp]
theorem hammingPosDistSet_image_equiv {κ : Type*} [Fintype κ]
    (S : Finset (∀ i, β i)) (e : κ ≃ ι) :
    hammingPosDistSet (S.image fun x j ↦ x (e j)) = hammingPosDistSet S :=
  hammingPosDistSet_image_of_inj_dist S _ (comp_equiv_injective e) (hammingDist_comp_equiv e)

/-- Left group translation preserves `PaperLib.Finset.hammingPosDistSet`. -/
theorem hammingPosDistSet_image_add_left [∀ i, AddGroup (β i)]
    (S : Finset (∀ i, β i)) (a : ∀ i, β i) :
    hammingPosDistSet (S.image (a + ·)) = hammingPosDistSet S :=
  hammingPosDistSet_image_of_inj_dist S (a + ·) (add_right_injective a) fun _ _ ↦
    hammingDist_comp (fun i b ↦ a i + b) (fun i ↦ add_right_injective (a i))

/-- Right group translation preserves `PaperLib.Finset.hammingPosDistSet`. -/
theorem hammingPosDistSet_image_add_right [∀ i, AddGroup (β i)]
    (S : Finset (∀ i, β i)) (a : ∀ i, β i) :
    hammingPosDistSet (S.image (· + a)) = hammingPosDistSet S :=
  hammingPosDistSet_image_of_inj_dist S (· + a) (add_left_injective a) fun _ _ ↦
    hammingDist_comp (fun i b ↦ b + a i) (fun i ↦ add_left_injective (a i))

end HammingPosDistSet

/-- `TauCeti.hammingIsometry` preserves `PaperLib.Finset.hammingPosDistSet`. -/
@[simp]
theorem hammingPosDistSet_image_hammingIsometry {ι κ α β : Type*}
    [Fintype ι] [Fintype κ] [DecidableEq α] [DecidableEq β]
    (S : Finset (ι → α)) (e : κ ≃ ι) (σ : κ → α ≃ β) :
    hammingPosDistSet (S.image (TauCeti.hammingIsometry e σ)) = hammingPosDistSet S :=
  hammingPosDistSet_image_of_inj_dist S _ (TauCeti.hammingIsometry e σ).injective
    (TauCeti.hammingDist_hammingIsometry e σ)

/-- Zero-padding from `Fin m → α` to `Fin n → α` (`m ≤ n`) preserves
`PaperLib.Finset.hammingPosDistSet`. -/
@[simp]
theorem hammingPosDistSet_image_zeroPadEmb {α : Type*} [Zero α] [DecidableEq α]
    {m n : ℕ} (hmn : m ≤ n) (S : Finset (Fin m → α)) :
    hammingPosDistSet (S.image (zeroPadEmb hmn)) = hammingPosDistSet S :=
  hammingPosDistSet_image_of_inj_dist S (zeroPadEmb hmn) (zeroPadEmb hmn).injective
    (hammingDist_zeroPadEmb hmn)

/-! ### Rainbow subsets -/

section Rainbow

variable {ι : Type*} {β : ι → Type*} [Fintype ι] [∀ i, DecidableEq (β i)]

/-- A finite subset `R ⊆ ∀ i, β i` is **rainbow** if all unordered pairs of distinct words in `R`
have pairwise distinct Hamming distances. -/
@[expose]
def IsRainbow (R : Finset (∀ i, β i)) : Prop :=
  ∀ ⦃x⦄, x ∈ R → ∀ ⦃y⦄, y ∈ R → ∀ ⦃z⦄, z ∈ R → ∀ ⦃w⦄, w ∈ R →
    x ≠ y → hammingDist x y = hammingDist z w → (x = z ∧ y = w) ∨ (x = w ∧ y = z)

/-- Definitional expansion of `PaperLib.Finset.IsRainbow`. -/
theorem isRainbow_def (R : Finset (∀ i, β i)) :
    IsRainbow R =
      (∀ ⦃x⦄, x ∈ R → ∀ ⦃y⦄, y ∈ R → ∀ ⦃z⦄, z ∈ R → ∀ ⦃w⦄, w ∈ R →
        x ≠ y → hammingDist x y = hammingDist z w → (x = z ∧ y = w) ∨ (x = w ∧ y = z)) :=
  rfl

/-- Equivalence characterization of `PaperLib.Finset.IsRainbow`. -/
@[grind =]
theorem isRainbow_iff {R : Finset (∀ i, β i)} :
    IsRainbow R ↔
      ∀ ⦃x⦄, x ∈ R → ∀ ⦃y⦄, y ∈ R → ∀ ⦃z⦄, z ∈ R → ∀ ⦃w⦄, w ∈ R →
        x ≠ y → hammingDist x y = hammingDist z w → (x = z ∧ y = w) ∨ (x = w ∧ y = z) :=
  Iff.rfl

/-- Decidability of `PaperLib.Finset.IsRainbow`. -/
instance IsRainbow.instDecidable (R : Finset (∀ i, β i)) : Decidable (IsRainbow R) :=
  decidable_of_iff
    (∀ x ∈ R, ∀ y ∈ R, ∀ z ∈ R, ∀ w ∈ R,
      x ≠ y → hammingDist x y = hammingDist z w → (x = z ∧ y = w) ∨ (x = w ∧ y = z))
    isRainbow_iff.symm

/-- Every subset of a rainbow set is rainbow. -/
theorem IsRainbow.mono {R₁ R₂ : Finset (∀ i, β i)} (hR : IsRainbow R₂) (hsub : R₁ ⊆ R₂) :
    IsRainbow R₁ :=
  fun _ hx _ hy _ hz _ hw ↦ hR (hsub hx) (hsub hy) (hsub hz) (hsub hw)

/-- The empty finite set is rainbow. -/
@[simp]
theorem isRainbow_empty : IsRainbow (∅ : Finset (∀ i, β i)) := by
  simp [isRainbow_iff]

/-- Every subsingleton finite set is rainbow. -/
theorem isRainbow_of_subsingleton {R : Finset (∀ i, β i)}
    (hR : (R : Set (∀ i, β i)).Subsingleton) : IsRainbow R :=
  fun _ hx _ hy _ _ _ _ hne _ ↦ (hne (hR hx hy)).elim

/-- Every singleton finite set is rainbow. -/
@[simp]
theorem isRainbow_singleton (x : ∀ i, β i) :
    IsRainbow ({x} : Finset (∀ i, β i)) := by
  simp [isRainbow_iff]

/-- Every two-element (or pair) subset `{x, y}` is rainbow. -/
theorem isRainbow_pair (x y : ∀ i, β i) :
    IsRainbow ({x, y} : Finset (∀ i, β i)) := by
  intro a ha b hb c hc d hd hab hdist
  have hcd : c ≠ d := by
    intro h
    subst h
    rw [hammingDist_self, hammingDist_eq_zero] at hdist
    exact hab hdist
  simp only [mem_insert, mem_singleton] at ha hb hc hd
  rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;>
    rcases hc with rfl | rfl <;> rcases hd with rfl | rfl <;>
    first
    | exact absurd rfl hab
    | exact absurd rfl hcd
    | exact Or.inl ⟨rfl, rfl⟩
    | exact Or.inr ⟨rfl, rfl⟩

private lemma isRainbow_image_iff_of_inj_dist {κ : Type*} {γ : κ → Type*}
    [Fintype κ] [∀ j, DecidableEq (γ j)] (R : Finset (∀ i, β i))
    (Φ : (∀ i, β i) → (∀ j, γ j)) (hinj : Function.Injective Φ)
    (hΦ : ∀ x y, hammingDist (Φ x) (Φ y) = hammingDist x y) :
    IsRainbow (R.image Φ) ↔ IsRainbow R := by
  constructor
  · intro hR x hx y hy z hz w hw hxy hdist
    have hΦne : Φ x ≠ Φ y := fun h ↦ hxy (hinj h)
    have hΦdist : hammingDist (Φ x) (Φ y) = hammingDist (Φ z) (Φ w) := by
      rw [hΦ x y, hΦ z w, hdist]
    rcases hR (mem_image_of_mem Φ hx) (mem_image_of_mem Φ hy)
      (mem_image_of_mem Φ hz) (mem_image_of_mem Φ hw) hΦne hΦdist with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact Or.inl ⟨hinj h1, hinj h2⟩
    · exact Or.inr ⟨hinj h1, hinj h2⟩
  · intro hR a ha b hb c hc d hd hab hdist
    rcases mem_image.mp ha with ⟨x, hx, rfl⟩
    rcases mem_image.mp hb with ⟨y, hy, rfl⟩
    rcases mem_image.mp hc with ⟨z, hz, rfl⟩
    rcases mem_image.mp hd with ⟨w, hw, rfl⟩
    have hxy : x ≠ y := fun h ↦ hab (congrArg Φ h)
    have hxy_dist : hammingDist x y = hammingDist z w := by
      rwa [← hΦ x y, ← hΦ z w]
    rcases hR hx hy hz hw hxy hxy_dist with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact Or.inl ⟨rfl, rfl⟩
    · exact Or.inr ⟨rfl, rfl⟩

/-- Coordinatewise symbol injections preserve `PaperLib.Finset.IsRainbow`. -/
theorem IsRainbow.image_comp {γ : ι → Type*} [∀ i, DecidableEq (γ i)]
    {R : Finset (∀ i, β i)} (hR : IsRainbow R) (f : ∀ i, β i → γ i)
    (hf : ∀ i, Function.Injective (f i)) :
    IsRainbow (R.image fun x i ↦ f i (x i)) :=
  (isRainbow_image_iff_of_inj_dist R _ (comp_symbol_injective f hf)
    fun _ _ ↦ hammingDist_comp f hf).mpr hR

/-- Relabeling coordinates along an equivalence `e : κ ≃ ι` preserves
`PaperLib.Finset.IsRainbow`. -/
theorem IsRainbow.image_equiv {κ : Type*} [Fintype κ]
    {R : Finset (∀ i, β i)} (hR : IsRainbow R) (e : κ ≃ ι) :
    IsRainbow (R.image fun x j ↦ x (e j)) :=
  (isRainbow_image_iff_of_inj_dist R _ (comp_equiv_injective e)
    (hammingDist_comp_equiv e)).mpr hR

/-- Left group translation preserves `PaperLib.Finset.IsRainbow`. -/
theorem IsRainbow.image_add_left [∀ i, AddGroup (β i)]
    {R : Finset (∀ i, β i)} (hR : IsRainbow R) (a : ∀ i, β i) :
    IsRainbow (R.image (a + ·)) :=
  (isRainbow_image_iff_of_inj_dist R (a + ·) (add_right_injective a) fun _ _ ↦
    hammingDist_comp (fun i b ↦ a i + b) (fun i ↦ add_right_injective (a i))).mpr hR

/-- Right group translation preserves `PaperLib.Finset.IsRainbow`. -/
theorem IsRainbow.image_add_right [∀ i, AddGroup (β i)]
    {R : Finset (∀ i, β i)} (hR : IsRainbow R) (a : ∀ i, β i) :
    IsRainbow (R.image (· + a)) :=
  (isRainbow_image_iff_of_inj_dist R (· + a) (add_left_injective a) fun _ _ ↦
    hammingDist_comp (fun i b ↦ b + a i) (fun i ↦ add_left_injective (a i))).mpr hR

/-- A finite set `R` is rainbow if and only if its positive Hamming distance set attains the full
size `(R.card).choose 2`. -/
theorem card_hammingPosDistSet_eq_choose_two_iff_isRainbow (R : Finset (∀ i, β i)) :
    (hammingPosDistSet R).card = R.card.choose 2 ↔ IsRainbow R := by
  rw [hammingPosDistSet_eq_image_powersetCard, ← card_powersetCard 2 R, card_image_iff]
  constructor
  · intro hinj x hx y hy z hz w hw hxy hdist
    have hzw : z ≠ w := by
      intro h
      subst h
      rw [hammingDist_self, hammingDist_eq_zero] at hdist
      exact hxy hdist
    have hp1 : ({x, y} : Finset (∀ i, β i)) ∈ R.powersetCard 2 :=
      mem_powersetCard.mpr
        ⟨insert_subset_iff.mpr ⟨hx, singleton_subset_iff.mpr hy⟩, card_pair hxy⟩
    have hp2 : ({z, w} : Finset (∀ i, β i)) ∈ R.powersetCard 2 :=
      mem_powersetCard.mpr
        ⟨insert_subset_iff.mpr ⟨hz, singleton_subset_iff.mpr hw⟩, card_pair hzw⟩
    have hpeq : ({x, y} : Finset (∀ i, β i)) = {z, w} :=
      hinj hp1 hp2 (by rw [pairDist_pair, pairDist_pair, hdist])
    have hxmem : x ∈ ({z, w} : Finset (∀ i, β i)) := hpeq ▸ mem_insert_self x {y}
    have hymem : y ∈ ({z, w} : Finset (∀ i, β i)) :=
      hpeq ▸ mem_insert_of_mem (mem_singleton_self y)
    simp only [mem_insert, mem_singleton] at hxmem hymem
    rcases hxmem with rfl | rfl <;> rcases hymem with rfl | rfl
    · exact absurd rfl hxy
    · exact Or.inl ⟨rfl, rfl⟩
    · exact Or.inr ⟨rfl, rfl⟩
    · exact absurd rfl hxy
  · intro hR p hp q hq hpq
    rw [mem_coe, mem_powersetCard] at hp hq
    obtain ⟨x, y, hxy, rfl⟩ := card_eq_two.mp hp.2
    obtain ⟨z, w, hzw, rfl⟩ := card_eq_two.mp hq.2
    rw [pairDist_pair, pairDist_pair] at hpq
    have hx : x ∈ R := hp.1 (mem_insert_self x {y})
    have hy : y ∈ R := hp.1 (mem_insert_of_mem (mem_singleton_self y))
    have hz : z ∈ R := hq.1 (mem_insert_self z {w})
    have hw : w ∈ R := hq.1 (mem_insert_of_mem (mem_singleton_self w))
    rcases hR hx hy hz hw hxy hpq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rfl
    · exact pair_comm x y

/-- Every rainbow set `R` realizes at least `(R.card).choose 2` distinct nonzero Hamming
distances. -/
theorem IsRainbow.card_choose_two_le_card_hammingPosDistSet {R : Finset (∀ i, β i)}
    (hR : IsRainbow R) :
    R.card.choose 2 ≤ (hammingPosDistSet R).card :=
  ((card_hammingPosDistSet_eq_choose_two_iff_isRainbow R).mpr hR).ge

/-- Every rainbow set `R` realizes at least `(R.card).choose 2` distinct Hamming distances. -/
theorem IsRainbow.card_choose_two_le_card_hammingDistSet {R : Finset (∀ i, β i)}
    (hR : IsRainbow R) :
    R.card.choose 2 ≤ (hammingDistSet R).card :=
  hR.card_choose_two_le_card_hammingPosDistSet.trans
    (card_le_card (hammingPosDistSet_subset_hammingDistSet R))

end Rainbow

/-- `TauCeti.hammingIsometry` preserves `PaperLib.Finset.IsRainbow`. -/
theorem IsRainbow.image_hammingIsometry {ι κ α β : Type*}
    [Fintype ι] [Fintype κ] [DecidableEq α] [DecidableEq β]
    {R : Finset (ι → α)} (hR : IsRainbow R) (e : κ ≃ ι) (σ : κ → α ≃ β) :
    IsRainbow (R.image (TauCeti.hammingIsometry e σ)) :=
  (isRainbow_image_iff_of_inj_dist R _ (TauCeti.hammingIsometry e σ).injective
    (TauCeti.hammingDist_hammingIsometry e σ)).mpr hR

/-- Zero-padding from `Fin m → α` to `Fin n → α` (`m ≤ n`) preserves `PaperLib.Finset.IsRainbow`. -/
theorem IsRainbow.image_zeroPadEmb {α : Type*} [Zero α] [DecidableEq α]
    {m n : ℕ} (hmn : m ≤ n) {R : Finset (Fin m → α)} (hR : IsRainbow R) :
    IsRainbow (R.image (zeroPadEmb hmn)) :=
  (isRainbow_image_iff_of_inj_dist R (zeroPadEmb hmn) (zeroPadEmb hmn).injective
    (hammingDist_zeroPadEmb hmn)).mpr hR

/-! ### Extremal rainbow subset cardinality -/

section MaxRainbowCard

variable {ι : Type*} {β : ι → Type*} [Fintype ι] [∀ i, DecidableEq (β i)]

/-- The maximum cardinality of a rainbow subset of `S`. -/
@[expose]
def maxRainbowCard (S : Finset (∀ i, β i)) : ℕ :=
  (S.powerset.filter IsRainbow).sup Finset.card

/-- Definitional expansion of `PaperLib.Finset.maxRainbowCard`. -/
theorem maxRainbowCard_def (S : Finset (∀ i, β i)) :
    maxRainbowCard S = (S.powerset.filter IsRainbow).sup Finset.card :=
  rfl

/-- There exists a rainbow subset `R ⊆ S` attaining `R.card = maxRainbowCard S`. -/
theorem exists_isRainbow_subset_card_eq_maxRainbowCard (S : Finset (∀ i, β i)) :
    ∃ R ⊆ S, IsRainbow R ∧ R.card = maxRainbowCard S := by
  have hne : (S.powerset.filter IsRainbow).Nonempty :=
    ⟨∅, mem_filter.mpr ⟨mem_powerset.mpr (empty_subset S), isRainbow_empty⟩⟩
  obtain ⟨R, hR, hsup⟩ := exists_mem_eq_sup (S.powerset.filter IsRainbow) hne Finset.card
  rw [mem_filter, mem_powerset] at hR
  exact ⟨R, hR.1, hR.2, hsup.symm⟩

/-- Every rainbow subset `R ⊆ S` satisfies `R.card ≤ maxRainbowCard S`. -/
theorem IsRainbow.card_le_maxRainbowCard {S R : Finset (∀ i, β i)}
    (hR : IsRainbow R) (hRS : R ⊆ S) :
    R.card ≤ maxRainbowCard S := by
  rw [maxRainbowCard_def]
  exact le_sup (f := Finset.card) (mem_filter.mpr ⟨mem_powerset.mpr hRS, hR⟩)

/-- Upper bound characterization `maxRainbowCard S ≤ k`. -/
theorem maxRainbowCard_le_iff {S : Finset (∀ i, β i)} {k : ℕ} :
    maxRainbowCard S ≤ k ↔ ∀ R ⊆ S, IsRainbow R → R.card ≤ k := by
  rw [maxRainbowCard_def, Finset.sup_le_iff]
  simp only [mem_filter, mem_powerset, and_imp]

/-- Exact characterization of `maxRainbowCard S = k`. -/
theorem maxRainbowCard_eq_iff (S : Finset (∀ i, β i)) (k : ℕ) :
    maxRainbowCard S = k ↔
      (∃ R ⊆ S, IsRainbow R ∧ R.card = k) ∧ (∀ R ⊆ S, IsRainbow R → R.card ≤ k) := by
  constructor
  · rintro rfl
    exact ⟨exists_isRainbow_subset_card_eq_maxRainbowCard S,
      fun _ hRS hR ↦ hR.card_le_maxRainbowCard hRS⟩
  · rintro ⟨⟨R, hRS, hR, hcard⟩, hle⟩
    exact le_antisymm (maxRainbowCard_le_iff.mpr hle) (hcard ▸ hR.card_le_maxRainbowCard hRS)

/-- Monotonicity of `PaperLib.Finset.maxRainbowCard` under subset inclusion. -/
@[gcongr]
theorem maxRainbowCard_mono {S T : Finset (∀ i, β i)} (hST : S ⊆ T) :
    maxRainbowCard S ≤ maxRainbowCard T := by
  obtain ⟨R, hRS, hR, hcard⟩ := exists_isRainbow_subset_card_eq_maxRainbowCard S
  exact hcard ▸ hR.card_le_maxRainbowCard (hRS.trans hST)

@[simp]
theorem maxRainbowCard_empty :
    maxRainbowCard (∅ : Finset (∀ i, β i)) = 0 := by
  simp [maxRainbowCard_def]

@[simp]
theorem maxRainbowCard_singleton (x : ∀ i, β i) :
    maxRainbowCard ({x} : Finset (∀ i, β i)) = 1 := by
  apply le_antisymm
  · rw [maxRainbowCard_le_iff]
    intro R hR _
    exact (card_le_card hR).trans_eq (card_singleton x)
  · simpa using (isRainbow_singleton x).card_le_maxRainbowCard Subset.rfl

/-- The maximum rainbow subset cardinality of `S` never exceeds `S.card`. -/
theorem maxRainbowCard_le_card (S : Finset (∀ i, β i)) :
    maxRainbowCard S ≤ S.card :=
  maxRainbowCard_le_iff.mpr fun _ hRS _ ↦ card_le_card hRS

/-- Every nonempty set `S` has `1 ≤ maxRainbowCard S`. -/
theorem one_le_maxRainbowCard_of_nonempty {S : Finset (∀ i, β i)} (hS : S.Nonempty) :
    1 ≤ maxRainbowCard S := by
  obtain ⟨x, hx⟩ := hS
  simpa using (isRainbow_singleton x).card_le_maxRainbowCard (singleton_subset_iff.mpr hx)

/-- `2 ≤ maxRainbowCard S` holds if and only if `2 ≤ S.card`. -/
theorem two_le_maxRainbowCard_iff (S : Finset (∀ i, β i)) :
    2 ≤ maxRainbowCard S ↔ 2 ≤ S.card := by
  constructor
  · intro h
    exact h.trans (maxRainbowCard_le_card S)
  · intro h
    have hlt : 1 < S.card := by omega
    obtain ⟨x, hx, y, hy, hxy⟩ := one_lt_card.mp hlt
    have hsub : ({x, y} : Finset (∀ i, β i)) ⊆ S :=
      insert_subset_iff.mpr ⟨hx, singleton_subset_iff.mpr hy⟩
    simpa [card_pair hxy] using (isRainbow_pair x y).card_le_maxRainbowCard hsub

private lemma maxRainbowCard_image_of_inj_dist {κ : Type*} {γ : κ → Type*}
    [Fintype κ] [∀ j, DecidableEq (γ j)] (S : Finset (∀ i, β i))
    (Φ : (∀ i, β i) → (∀ j, γ j)) (hinj : Function.Injective Φ)
    (hΦ : ∀ x y, hammingDist (Φ x) (Φ y) = hammingDist x y) :
    maxRainbowCard (S.image Φ) = maxRainbowCard S := by
  apply le_antisymm
  · rw [maxRainbowCard_le_iff]
    intro R' hR'S hR'
    let R : Finset (∀ i, β i) := S.filter fun x ↦ Φ x ∈ R'
    have hRS : R ⊆ S := filter_subset _ S
    have hR_img : R.image Φ = R' := by
      ext y
      simp only [mem_image, mem_filter, R]
      constructor
      · rintro ⟨x, ⟨_, hx'⟩, rfl⟩
        exact hx'
      · intro hy
        obtain ⟨x, hx, rfl⟩ := mem_image.mp (hR'S hy)
        exact ⟨x, ⟨hx, hy⟩, rfl⟩
    have hR : IsRainbow R :=
      (isRainbow_image_iff_of_inj_dist R Φ hinj hΦ).mp (hR_img ▸ hR')
    calc
      R'.card = (R.image Φ).card := by rw [hR_img]
      _ = R.card := card_image_of_injective R hinj
      _ ≤ maxRainbowCard S := hR.card_le_maxRainbowCard hRS
  · rw [maxRainbowCard_le_iff]
    intro R hRS hR
    have himg : IsRainbow (R.image Φ) :=
      (isRainbow_image_iff_of_inj_dist R Φ hinj hΦ).mpr hR
    calc
      R.card = (R.image Φ).card := (card_image_of_injective R hinj).symm
      _ ≤ maxRainbowCard (S.image Φ) := himg.card_le_maxRainbowCard (image_subset_image hRS)

/-- Coordinatewise symbol injections preserve `PaperLib.Finset.maxRainbowCard`. -/
theorem maxRainbowCard_image_comp {γ : ι → Type*} [∀ i, DecidableEq (γ i)]
    (S : Finset (∀ i, β i)) (f : ∀ i, β i → γ i) (hf : ∀ i, Function.Injective (f i)) :
    maxRainbowCard (S.image fun x i ↦ f i (x i)) = maxRainbowCard S :=
  maxRainbowCard_image_of_inj_dist S _ (comp_symbol_injective f hf)
    fun _ _ ↦ hammingDist_comp f hf

/-- Relabeling coordinates along an equivalence `e : κ ≃ ι` preserves
`PaperLib.Finset.maxRainbowCard`. -/
@[simp]
theorem maxRainbowCard_image_equiv {κ : Type*} [Fintype κ]
    (S : Finset (∀ i, β i)) (e : κ ≃ ι) :
    maxRainbowCard (S.image fun x j ↦ x (e j)) = maxRainbowCard S :=
  maxRainbowCard_image_of_inj_dist S _ (comp_equiv_injective e) (hammingDist_comp_equiv e)

/-- Left group translation preserves `PaperLib.Finset.maxRainbowCard`. -/
theorem maxRainbowCard_image_add_left [∀ i, AddGroup (β i)]
    (S : Finset (∀ i, β i)) (a : ∀ i, β i) :
    maxRainbowCard (S.image (a + ·)) = maxRainbowCard S :=
  maxRainbowCard_image_of_inj_dist S (a + ·) (add_right_injective a) fun _ _ ↦
    hammingDist_comp (fun i b ↦ a i + b) (fun i ↦ add_right_injective (a i))

/-- Right group translation preserves `PaperLib.Finset.maxRainbowCard`. -/
theorem maxRainbowCard_image_add_right [∀ i, AddGroup (β i)]
    (S : Finset (∀ i, β i)) (a : ∀ i, β i) :
    maxRainbowCard (S.image (· + a)) = maxRainbowCard S :=
  maxRainbowCard_image_of_inj_dist S (· + a) (add_left_injective a) fun _ _ ↦
    hammingDist_comp (fun i b ↦ b + a i) (fun i ↦ add_left_injective (a i))

/-- Every set `S` realizes at least `(maxRainbowCard S).choose 2` distinct nonzero Hamming
distances. -/
theorem maxRainbowCard_choose_two_le_card_hammingPosDistSet (S : Finset (∀ i, β i)) :
    (maxRainbowCard S).choose 2 ≤ (hammingPosDistSet S).card := by
  obtain ⟨R, hRS, hR, hcard⟩ := exists_isRainbow_subset_card_eq_maxRainbowCard S
  calc
    (maxRainbowCard S).choose 2 = R.card.choose 2 := by rw [hcard]
    _ ≤ (hammingPosDistSet R).card := hR.card_choose_two_le_card_hammingPosDistSet
    _ ≤ (hammingPosDistSet S).card := card_le_card (hammingPosDistSet_mono hRS)

/-- Every set `S` realizes at least `(maxRainbowCard S).choose 2` distinct Hamming distances. -/
theorem maxRainbowCard_choose_two_le_card_hammingDistSet (S : Finset (∀ i, β i)) :
    (maxRainbowCard S).choose 2 ≤ (hammingDistSet S).card :=
  (maxRainbowCard_choose_two_le_card_hammingPosDistSet S).trans
    (card_le_card (hammingPosDistSet_subset_hammingDistSet S))

end MaxRainbowCard

/-- `TauCeti.hammingIsometry` preserves `PaperLib.Finset.maxRainbowCard`. -/
@[simp]
theorem maxRainbowCard_image_hammingIsometry {ι κ α β : Type*}
    [Fintype ι] [Fintype κ] [DecidableEq α] [DecidableEq β]
    (S : Finset (ι → α)) (e : κ ≃ ι) (σ : κ → α ≃ β) :
    maxRainbowCard (S.image (TauCeti.hammingIsometry e σ)) = maxRainbowCard S :=
  maxRainbowCard_image_of_inj_dist S _ (TauCeti.hammingIsometry e σ).injective
    (TauCeti.hammingDist_hammingIsometry e σ)

/-- Zero-padding from `Fin m → α` to `Fin n → α` (`m ≤ n`) preserves
`PaperLib.Finset.maxRainbowCard`. -/
@[simp]
theorem maxRainbowCard_image_zeroPadEmb {α : Type*} [Zero α] [DecidableEq α]
    {m n : ℕ} (hmn : m ≤ n) (S : Finset (Fin m → α)) :
    maxRainbowCard (S.image (zeroPadEmb hmn)) = maxRainbowCard S :=
  maxRainbowCard_image_of_inj_dist S (zeroPadEmb hmn) (zeroPadEmb hmn).injective
    (hammingDist_zeroPadEmb hmn)

/-! ### Binary even-weight code and concrete witnesses -/

section EvenWeightCode

/-- The binary even-weight code of length `n`, consisting of all `x : Fin n → ZMod 2` with even
Hamming weight `hammingNorm x`. -/
@[expose]
def evenWeightCode (n : ℕ) : Finset (Fin n → ZMod 2) :=
  univ.filter fun x ↦ Even (hammingNorm x)

/-- Definitional expansion of `PaperLib.Finset.evenWeightCode`. -/
theorem evenWeightCode_def (n : ℕ) :
    evenWeightCode n = univ.filter fun x ↦ Even (hammingNorm x) :=
  rfl

/-- Membership characterization for `PaperLib.Finset.evenWeightCode`. -/
@[simp, grind =]
theorem mem_evenWeightCode {n : ℕ} {x : Fin n → ZMod 2} :
    x ∈ evenWeightCode n ↔ Even (hammingNorm x) := by
  simp [evenWeightCode_def]

private lemma zmod_two_add_one_ne_zero_iff : ∀ a : ZMod 2, a + 1 ≠ 0 ↔ a = 0 := by
  decide

private lemma zmod_two_add_one_add_one : ∀ a : ZMod 2, a + 1 + 1 = a := by
  decide

private lemma zmod_two_sub_eq_add : ∀ a b : ZMod 2, a - b = a + b := by
  decide

/-- For `1 ≤ n`, the binary even-weight code `evenWeightCode n` has cardinality `2 ^ (n - 1)`. -/
theorem card_evenWeightCode {n : ℕ} (hn : 1 ≤ n) :
    (evenWeightCode n).card = 2 ^ (n - 1) := by
  let i₀ : Fin n := ⟨0, hn⟩
  let toggle : (Fin n → ZMod 2) → (Fin n → ZMod 2) :=
    fun x i ↦ if i = i₀ then x i + 1 else x i
  have htoggle_invol : ∀ x, toggle (toggle x) = x := by
    intro x
    ext i
    by_cases hi : i = i₀ <;> simp [toggle, hi, zmod_two_add_one_add_one]
  have htoggle_inj : Function.Injective toggle :=
    fun x y h ↦ by simpa [htoggle_invol] using congrArg toggle h
  have hnorm_parity : ∀ x, Even (hammingNorm (toggle x)) ↔ ¬ Even (hammingNorm x) := by
    intro x
    let Sx : Finset (Fin n) := univ.filter fun i ↦ x i ≠ 0
    let St : Finset (Fin n) := univ.filter fun i ↦ toggle x i ≠ 0
    have hother : ∀ i ≠ i₀, (i ∈ St ↔ i ∈ Sx) := fun i hi ↦ by
      simp [St, Sx, toggle, hi]
    by_cases hx0 : x i₀ = 0
    · have hi₀_not : i₀ ∉ Sx := by simp [Sx, hx0]
      have hSt_eq : St = insert i₀ Sx := by
        ext i
        by_cases hi : i = i₀
        · subst hi
          simp [St, toggle, hx0]
        · rw [mem_insert, hother i hi]
          simp [hi]
      have hcard : hammingNorm (toggle x) = hammingNorm x + 1 := by
        change St.card = Sx.card + 1
        rw [hSt_eq, card_insert_of_notMem hi₀_not]
      rw [hcard, Nat.even_add_one]
    · have hi₀_not : i₀ ∉ St := by
        simp [St, toggle, zmod_two_add_one_ne_zero_iff, hx0]
      have hSx_eq : Sx = insert i₀ St := by
        ext i
        by_cases hi : i = i₀
        · subst hi
          simp [Sx, hx0]
        · rw [mem_insert, (hother i hi).symm]
          simp [hi]
      have hcard : hammingNorm x = hammingNorm (toggle x) + 1 := by
        change Sx.card = St.card + 1
        rw [hSx_eq, card_insert_of_notMem hi₀_not]
      rw [hcard, Nat.even_add_one, not_not]
  have himg_eq : (evenWeightCode n).image toggle = (evenWeightCode n)ᶜ := by
    ext y
    simp only [mem_image, mem_compl, mem_evenWeightCode]
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact fun h ↦ (hnorm_parity x).mp h hx
    · intro hy
      exact ⟨toggle y, (hnorm_parity y).mpr hy, htoggle_invol y⟩
  have hcard_compl : (evenWeightCode n).card = (evenWeightCode n)ᶜ.card := by
    rw [← himg_eq, card_image_of_injective _ htoggle_inj]
  have hsum : (evenWeightCode n).card + (evenWeightCode n).card = 2 ^ n := by
    calc
      (evenWeightCode n).card + (evenWeightCode n).card
          = (evenWeightCode n).card + (evenWeightCode n)ᶜ.card := by rw [← hcard_compl]
      _ = Fintype.card (Fin n → ZMod 2) := card_add_card_compl _
      _ = 2 ^ n := by simp [ZMod.card]
  have hpow : 2 ^ n = 2 ^ (n - 1) + 2 ^ (n - 1) := by
    conv_lhs => rw [← Nat.sub_add_cancel hn, pow_succ, mul_two]
  omega

/-- Every pair of codewords in `evenWeightCode n` has even Hamming distance. -/
theorem even_hammingDist_of_mem_evenWeightCode {n : ℕ} {x y : Fin n → ZMod 2}
    (hx : x ∈ evenWeightCode n) (hy : y ∈ evenWeightCode n) :
    Even (hammingDist x y) := by
  have hsub : x - y = x + y := funext fun i ↦ zmod_two_sub_eq_add (x i) (y i)
  have h2 : ∀ a : ZMod 2, a = 0 ∨ a = 1 := by decide
  have h11 : (1 : ZMod 2) + 1 = 0 := by decide
  have hsdiff :
      Function.support x \ Function.support (x + y) = Function.support x ∩ Function.support y := by
    ext i
    simp only [Set.mem_sdiff, Function.mem_support, Pi.add_apply, Set.mem_inter_iff]
    rcases h2 (x i) with hxi | hxi <;> rcases h2 (y i) with hyi | hyi <;>
      simp [hxi, hyi, h11]
  have hwt := TauCeti.hammingNorm_add_add_ncard_inter_add_ncard_sdiff x y
  rw [hsdiff, ← hsub, ← TauCeti.hammingDist_eq_hammingNorm_sub] at hwt
  rw [mem_evenWeightCode, Nat.even_iff] at hx hy
  rw [Nat.even_iff]
  omega

/-- The binary even-weight code `evenWeightCode n` realizes at most `n / 2 + 1` distinct Hamming
distances. -/
theorem card_hammingDistSet_evenWeightCode_le (n : ℕ) :
    (hammingDistSet (evenWeightCode n)).card ≤ n / 2 + 1 := by
  have hsub : hammingDistSet (evenWeightCode n) ⊆ (range (n / 2 + 1)).image (2 * ·) := by
    intro d hd
    have hle : d ≤ n := by
      simpa using (mem_Icc.mp (hammingDistSet_subset_Icc (evenWeightCode n) hd)).2
    obtain ⟨x, hx, y, hy, rfl⟩ := mem_hammingDistSet.mp hd
    obtain ⟨k, hk⟩ := even_hammingDist_of_mem_evenWeightCode hx hy
    refine mem_image.mpr ⟨k, mem_range.mpr ?_, by omega⟩
    omega
  calc
    (hammingDistSet (evenWeightCode n)).card
        ≤ ((range (n / 2 + 1)).image (2 * ·)).card := card_le_card hsub
    _ ≤ (range (n / 2 + 1)).card := card_image_le
    _ = n / 2 + 1 := card_range _

/- Positive witness for `PaperLib.Finset.IsRainbow` on `Fin 3 → ZMod 2`: the `3`-element set
`{![0, 0, 0], ![1, 0, 0], ![1, 1, 1]}` is rainbow with positive distance set `{1, 2, 3}`, and
`Finset.univ : Finset (Fin 3 → ZMod 2)` has `maxRainbowCard = 3`. -/
private theorem isRainbow_fin_three_zmod_two_witness :
    let R : Finset (Fin 3 → ZMod 2) := {![0, 0, 0], ![1, 0, 0], ![1, 1, 1]}
    IsRainbow R ∧ R.card = 3 ∧ hammingPosDistSet R = {1, 2, 3} ∧
      maxRainbowCard (univ : Finset (Fin 3 → ZMod 2)) = 3 := by
  intro R
  have hR : IsRainbow R := by decide
  have hcard : R.card = 3 := by decide
  have hpos : hammingPosDistSet R = {1, 2, 3} := by decide
  have hmax : maxRainbowCard (univ : Finset (Fin 3 → ZMod 2)) = 3 := by
    apply le_antisymm
    · by_contra! hlt
      have h4 : 4 ≤ maxRainbowCard (univ : Finset (Fin 3 → ZMod 2)) := hlt
      have hchoose : 6 ≤ (maxRainbowCard (univ : Finset (Fin 3 → ZMod 2))).choose 2 := by
        calc
          6 = Nat.choose 4 2 := by decide
          _ ≤ (maxRainbowCard (univ : Finset (Fin 3 → ZMod 2))).choose 2 :=
            Nat.choose_le_choose 2 h4
      have hle : (hammingPosDistSet (univ : Finset (Fin 3 → ZMod 2))).card ≤ 3 := by
        calc
          (hammingPosDistSet (univ : Finset (Fin 3 → ZMod 2))).card
              ≤ (Icc 1 (Fintype.card (Fin 3))).card :=
                card_le_card (hammingPosDistSet_subset_Icc _)
          _ = 3 := by simp
      have := hchoose.trans (maxRainbowCard_choose_two_le_card_hammingPosDistSet _)
      omega
    · exact hcard ▸ hR.card_le_maxRainbowCard (subset_univ R)
  exact ⟨hR, hcard, hpos, hmax⟩

/- Negative witness for `PaperLib.Finset.IsRainbow` on `Fin 3 → ZMod 2`: the `3`-element set
`{![0, 0, 0], ![1, 0, 0], ![0, 1, 0]}` is not rainbow (two pairs have distance `1`), has
`hammingPosDistSet = {1, 2}`, and satisfies `maxRainbowCard = 2`. -/
private theorem not_isRainbow_fin_three_zmod_two_witness :
    let S : Finset (Fin 3 → ZMod 2) := {![0, 0, 0], ![1, 0, 0], ![0, 1, 0]}
    ¬ IsRainbow S ∧ S.card = 3 ∧ hammingPosDistSet S = {1, 2} ∧ maxRainbowCard S = 2 := by
  intro S
  have hnot : ¬ IsRainbow S := by decide
  have hcard : S.card = 3 := by decide
  have hpos : hammingPosDistSet S = {1, 2} := by decide
  have hmax : maxRainbowCard S = 2 := by
    apply le_antisymm
    · rw [maxRainbowCard_le_iff]
      intro R hRS hR
      by_contra! hgt
      have h3 : 3 ≤ R.card := hgt
      have hR_eq : R = S := eq_of_subset_of_card_le hRS (hcard.symm ▸ h3)
      exact hnot (hR_eq ▸ hR)
    · exact (two_le_maxRainbowCard_iff S).mpr (by omega)
  exact ⟨hnot, hcard, hpos, hmax⟩

end EvenWeightCode

end PaperLib.Finset
