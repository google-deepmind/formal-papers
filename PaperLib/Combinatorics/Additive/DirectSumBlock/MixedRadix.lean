module

public import PaperLib.Combinatorics.Additive.DirectSumBlock.Basic
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Data.Fintype.Pi
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.BigOperators

/-!
# Iterated Mixed-Radix De Bruijn Decomposition

This module formalizes N. G. de Bruijn's full iterated mixed-radix characterization of additive
direct-sum decompositions of initial intervals `Finset.range n` in `ℕ`, building on the one-step
block decomposition in `PaperLib.Combinatorics.Additive.DirectSumBlock.Basic`:

1. **Mixed-radix weights**: `PaperLib.Finset.mixedRadixWeights f i` is the prefix product
   `∏ j < i, f j` of a radix tuple `f : Fin t → ℕ`, equipped with boundary values, adjacent and
   `Fin.cons` recurrences, positivity, and total-product recovery at the last coordinate.
2. **Mixed-radix digit subsets**: `PaperLib.Finset.mixedRadixSubset f I` is the set of natural
   numbers representable as `∑ i, d i * mixedRadixWeights f i` with digits `0 ≤ d i < f i` for
   `i ∈ I` and `d i = 0` for `i ∉ I`. We prove its membership characterization, empty/zero
   evaluations, exact cardinality `∏ i ∈ I, f i`, exact maximum
   `∑ i ∈ I, mixedRadixWeights f i * (f i - 1)`, and `Fin.cons` block-inflation and scaling
   recurrences.
3. **Converse mixed-radix tiling**: Every partition `I ∪ J = univ` with `Disjoint I J` yields an
   additive direct-sum decomposition `IsRangeAddDirectSum (∏ i, f i)` of `range (∏ i, f i)`.
4. **Full iterated de Bruijn theorem**: Every `IsRangeAddDirectSum n X Y` with `0 < n` arises
   from a radix tuple `f : Fin t → ℕ` with `∀ i, 2 ≤ f i`, `∏ i, f i = n`, and a complementary
   partition `IX ∪ IY = univ`, `Disjoint IX IY`, simultaneously yielding exact formulas for
   `X`, `Y`, `X.card`, `Y.card`, `X.max'`, and `Y.max'`.
5. **Witnesses and sharpness**: Concrete mixed-radix witnesses for `n = 1` and `n = 12` together
   with a sharpness refutation showing that disjointness of `I` and `J` cannot be dropped.

## Main declarations

- `PaperLib.Finset.mixedRadixWeights`: prefix-product weights for a mixed-radix basis.
- `PaperLib.Finset.mixedRadixSubset`: mixed-radix subset indexed by a set of active coordinates.
- `PaperLib.Finset.card_mixedRadixSubset`, `PaperLib.Finset.max'_mixedRadixSubset`: exact
  cardinality and maximum.
- `PaperLib.Finset.mixedRadixSubset_cons_image_succ`,
  `PaperLib.Finset.mixedRadixSubset_cons_insert_zero`: `Fin.cons` recursion formulas matching
  de Bruijn block inflation and scaling.
- `PaperLib.Finset.isRangeAddDirectSum_mixedRadixSubset`: converse mixed-radix tiling theorem.
- `PaperLib.Finset.IsRangeAddDirectSum.deBruijn_mixedRadix`: full iterated de Bruijn mixed-radix
  interval tiling theorem.

## References

- N. G. de Bruijn, "On number systems", *Nieuw Archief voor Wiskunde* 4 (1956), 15–17.
- M. B. Nathanson, "Additive systems and a theorem of de Bruijn", *Amer. Math. Monthly*
  121 (2014), 5–17.

All results are proved under standard Lean axioms.
* Ryann Cartor, Rafael G. L. D'Oliveira, Salim El Rouayheb, Daniel Heinlein, David Karpuk, et
  al., *Secure Distributed Matrix Multiplication with Precomputation*, arXiv:2405.06121 (2026)
  (source licensed under CC0 1.0).
-/

public section

namespace PaperLib.Finset

open _root_.Finset

/-! ### Mixed-Radix Weights -/

/-- Mixed-radix place weight at index `i : Fin t` for radices `f : Fin t → ℕ`, defined as
the prefix product `∏ j < i, f j`. -/
@[expose]
def mixedRadixWeights {t : ℕ} (f : Fin t → ℕ) (i : Fin t) : ℕ :=
  ∏ j : Fin i.val, f ⟨j.val, lt_trans j.isLt i.isLt⟩

lemma mixedRadixWeights_def {t : ℕ} (f : Fin t → ℕ) (i : Fin t) :
    mixedRadixWeights f i = ∏ j : Fin i.val, f ⟨j.val, lt_trans j.isLt i.isLt⟩ :=
  rfl

/-- The initial mixed-radix weight at index `0` equals `1`. -/
@[simp]
lemma mixedRadixWeights_zero {t : ℕ} (f : Fin (t + 1) → ℕ) :
    mixedRadixWeights f 0 = 1 := by
  simp [mixedRadixWeights_def]

/-- Adjacent-coordinate recurrence for mixed-radix weights:
`w (i + 1) = w i * f i`. -/
lemma mixedRadixWeights_succ {t : ℕ} (f : Fin (t + 1) → ℕ) (i : Fin t) :
    mixedRadixWeights f i.succ = mixedRadixWeights f i.castSucc * f i.castSucc := by
  simp only [mixedRadixWeights_def, Fin.val_succ, Fin.val_castSucc]
  rw [Fin.prod_univ_castSucc]
  rfl

/-- The initial weight of a prepended radix tuple `Fin.cons r f` equals `1`. -/
lemma mixedRadixWeights_cons_zero {t : ℕ} (r : ℕ) (f : Fin t → ℕ) :
    mixedRadixWeights (Fin.cons r f) 0 = 1 :=
  mixedRadixWeights_zero (Fin.cons r f)

/-- Tail recurrence for a prepended radix tuple: prepending `r` scales all subsequent weights by
`r`. -/
@[simp]
lemma mixedRadixWeights_cons_succ {t : ℕ} (r : ℕ) (f : Fin t → ℕ) (i : Fin t) :
    mixedRadixWeights (Fin.cons r f) i.succ = r * mixedRadixWeights f i := by
  simp only [mixedRadixWeights_def, Fin.val_succ]
  rw [Fin.prod_univ_succ]
  rfl

/-- Every mixed-radix weight is strictly positive when all radices are positive. -/
theorem mixedRadixWeights_pos {t : ℕ} {f : Fin t → ℕ} (hf : ∀ j, 0 < f j) (i : Fin t) :
    0 < mixedRadixWeights f i := by
  rw [mixedRadixWeights_def]
  exact Nat.pos_of_ne_zero (prod_ne_zero_iff.mpr fun j _ ↦ Nat.ne_of_gt (hf ⟨j.val,
    lt_trans j.isLt i.isLt⟩))

/-- Multiplying the last mixed-radix weight by the last radix recovers the full product of radices.
-/
theorem mixedRadixWeights_mul_last {t : ℕ} (ht : 0 < t) (f : Fin t → ℕ) :
    mixedRadixWeights f ⟨t - 1, Nat.sub_lt ht Nat.zero_lt_one⟩ *
        f ⟨t - 1, Nat.sub_lt ht Nat.zero_lt_one⟩ =
      ∏ i : Fin t, f i := by
  cases t with
  | zero => exact absurd ht (Nat.lt_irrefl 0)
  | succ m =>
    simp only [mixedRadixWeights_def, Nat.add_sub_cancel]
    rw [Fin.prod_univ_castSucc]
    rfl

/-! ### Mixed-Radix Digit Subsets -/

/-- The subset of `ℕ` obtained by allowing mixed-radix digits `d i ∈ range (f i)` for active
coordinates `i ∈ I` and fixing `d i = 0` for `i ∉ I`. -/
@[expose]
def mixedRadixSubset {t : ℕ} (f : Fin t → ℕ) (I : Finset (Fin t)) : Finset ℕ :=
  (Fintype.piFinset fun i : Fin t ↦ if i ∈ I then range (f i) else {0}).image
    fun d ↦ ∑ i : Fin t, d i * mixedRadixWeights f i

lemma mixedRadixSubset_def {t : ℕ} (f : Fin t → ℕ) (I : Finset (Fin t)) :
    mixedRadixSubset f I =
      (Fintype.piFinset fun i : Fin t ↦ if i ∈ I then range (f i) else {0}).image
        fun d ↦ ∑ i : Fin t, d i * mixedRadixWeights f i :=
  rfl

/-- Membership characterization of `mixedRadixSubset f I` in terms of mixed-radix digit tuples. -/
lemma mem_mixedRadixSubset_iff {t : ℕ} (f : Fin t → ℕ) (I : Finset (Fin t)) (x : ℕ) :
    x ∈ mixedRadixSubset f I ↔
      ∃ d : Fin t → ℕ, (∀ i ∈ I, d i < f i) ∧ (∀ i ∉ I, d i = 0) ∧
        ∑ i : Fin t, d i * mixedRadixWeights f i = x := by
  simp only [mixedRadixSubset_def, mem_image, Fintype.mem_piFinset]
  constructor
  · rintro ⟨d, hd, rfl⟩
    refine ⟨d, fun i hi ↦ ?_, fun i hi ↦ ?_, rfl⟩
    · have h := hd i
      split_ifs at h
      exact mem_range.mp h
    · have h := hd i
      split_ifs at h
      exact mem_singleton.mp h
  · rintro ⟨d, hdI, hdnotI, rfl⟩
    refine ⟨d, fun i ↦ ?_, rfl⟩
    split_ifs with hi
    · exact mem_range.mpr (hdI i hi)
    · exact mem_singleton.mpr (hdnotI i hi)

/-- For `t = 0`, every mixed-radix subset equals `{0}`. -/
@[simp]
lemma mixedRadixSubset_zero (f : Fin 0 → ℕ) (I : Finset (Fin 0)) :
    mixedRadixSubset f I = {0} := by
  ext x
  simp only [mem_mixedRadixSubset_iff, mem_singleton]
  constructor
  · rintro ⟨_, _, _, rfl⟩
    simp
  · rintro rfl
    exact ⟨Fin.elim0, fun i _ ↦ i.elim0, fun i _ ↦ i.elim0, by simp⟩

/-- Selecting no active coordinates always yields `{0}`. -/
@[simp]
lemma mixedRadixSubset_empty {t : ℕ} (f : Fin t → ℕ) :
    mixedRadixSubset f ∅ = {0} := by
  ext x
  simp only [mem_mixedRadixSubset_iff, notMem_empty, false_implies, implies_true, true_and,
    mem_singleton]
  constructor
  · rintro ⟨d, hd0, rfl⟩
    simp [hd0]
  · rintro rfl
    exact ⟨fun _ ↦ 0, fun _ _ ↦ rfl, by simp⟩

/-- When all radices are positive, `0` belongs to every `mixedRadixSubset f I`. -/
theorem zero_mem_mixedRadixSubset {t : ℕ} {f : Fin t → ℕ} (hf : ∀ i, 0 < f i)
    (I : Finset (Fin t)) : 0 ∈ mixedRadixSubset f I := by
  rw [mem_mixedRadixSubset_iff]
  exact ⟨fun _ ↦ 0, fun i _ ↦ hf i, fun _ _ ↦ rfl, by simp⟩

/-- When all radices are positive, every `mixedRadixSubset f I` is nonempty. -/
theorem mixedRadixSubset_nonempty {t : ℕ} {f : Fin t → ℕ} (hf : ∀ i, 0 < f i)
    (I : Finset (Fin t)) : (mixedRadixSubset f I).Nonempty :=
  ⟨0, zero_mem_mixedRadixSubset hf I⟩

/-- Helper: weight decomposition for `f : Fin (t + 1) → ℕ` at successor indices. -/
private lemma mixedRadixWeights_succ_eq_mul {t : ℕ} (f : Fin (t + 1) → ℕ) (i : Fin t) :
    mixedRadixWeights f i.succ = f 0 * mixedRadixWeights (f ∘ Fin.succ) i := by
  have hcons : Fin.cons (f 0) (f ∘ Fin.succ) = f := Fin.cons_self_tail f
  simpa [hcons] using mixedRadixWeights_cons_succ (f 0) (f ∘ Fin.succ) i

/-- Helper: uniqueness of mixed-radix digit representations when `∀ i, d i < f i`. -/
private theorem mixedRadix_digits_inj {t : ℕ} (f : Fin t → ℕ) {d₁ d₂ : Fin t → ℕ}
    (h₁ : ∀ i, d₁ i < f i) (h₂ : ∀ i, d₂ i < f i)
    (heq : ∑ i : Fin t, d₁ i * mixedRadixWeights f i =
      ∑ i : Fin t, d₂ i * mixedRadixWeights f i) : d₁ = d₂ := by
  induction t with
  | zero =>
    funext i
    exact i.elim0
  | succ m ih =>
    rw [Fin.sum_univ_succ, Fin.sum_univ_succ] at heq
    simp only [mixedRadixWeights_zero, mul_one, mixedRadixWeights_succ_eq_mul] at heq
    have hf0 : 0 < f 0 := lt_of_le_of_lt (Nat.zero_le _) (h₁ 0)
    have hmul₁ :
        ∑ i : Fin m, d₁ i.succ * (f 0 * mixedRadixWeights (f ∘ Fin.succ) i) =
          f 0 * ∑ i : Fin m, d₁ i.succ * mixedRadixWeights (f ∘ Fin.succ) i := by
      rw [mul_sum]
      refine sum_congr rfl fun i _ ↦ Nat.mul_left_comm _ _ _
    have hmul₂ :
        ∑ i : Fin m, d₂ i.succ * (f 0 * mixedRadixWeights (f ∘ Fin.succ) i) =
          f 0 * ∑ i : Fin m, d₂ i.succ * mixedRadixWeights (f ∘ Fin.succ) i := by
      rw [mul_sum]
      refine sum_congr rfl fun i _ ↦ Nat.mul_left_comm _ _ _
    rw [hmul₁, hmul₂] at heq
    have h0 : d₁ 0 = d₂ 0 := by
      have hmod := congrArg (· % f 0) heq
      rw [add_comm (d₁ 0), add_comm (d₂ 0), Nat.mul_add_mod, Nat.mul_add_mod,
        Nat.mod_eq_of_lt (h₁ 0), Nat.mod_eq_of_lt (h₂ 0)] at hmod
      exact hmod
    have htail_sum :
        ∑ i : Fin m, d₁ i.succ * mixedRadixWeights (f ∘ Fin.succ) i =
          ∑ i : Fin m, d₂ i.succ * mixedRadixWeights (f ∘ Fin.succ) i := by
      apply Nat.eq_of_mul_eq_mul_left hf0
      omega
    have htail : (d₁ ∘ Fin.succ) = (d₂ ∘ Fin.succ) :=
      ih (f ∘ Fin.succ) (fun i ↦ h₁ i.succ) (fun i ↦ h₂ i.succ) htail_sum
    funext i
    refine Fin.cases h0 (fun j ↦ congrFun htail j) i

/-- Exact cardinality of a mixed-radix digit subset: `#(mixedRadixSubset f I) = ∏ i ∈ I, f i`. -/
theorem card_mixedRadixSubset {t : ℕ} {f : Fin t → ℕ} (hf : ∀ i, 0 < f i)
    (I : Finset (Fin t)) :
    (mixedRadixSubset f I).card = ∏ i ∈ I, f i := by
  rw [mixedRadixSubset_def, card_image_of_injOn]
  · rw [Fintype.card_piFinset]
    have hcard :
        (∏ i : Fin t, (if i ∈ I then range (f i) else {0}).card) =
          ∏ i : Fin t, if i ∈ I then f i else 1 := by
      refine prod_congr rfl fun i _ ↦ ?_
      split_ifs <;> simp
    rw [hcard, ← prod_filter]
    congr 1
    ext i
    simp
  · intro d₁ hd₁ d₂ hd₂ heq
    rw [mem_coe, Fintype.mem_piFinset] at hd₁ hd₂
    refine mixedRadix_digits_inj f (fun i ↦ ?_) (fun i ↦ ?_) heq
    · have hi := hd₁ i
      split_ifs at hi with hmem
      · exact mem_range.mp hi
      · rw [mem_singleton.mp hi]
        exact hf i
    · have hi := hd₂ i
      split_ifs at hi with hmem
      · exact mem_range.mp hi
      · rw [mem_singleton.mp hi]
        exact hf i

/-- Exact maximum element of a mixed-radix digit subset:
`(mixedRadixSubset f I).max' _ = ∑ i ∈ I, mixedRadixWeights f i * (f i - 1)`. -/
theorem max'_mixedRadixSubset {t : ℕ} {f : Fin t → ℕ} (hf : ∀ i, 0 < f i)
    (I : Finset (Fin t)) :
    (mixedRadixSubset f I).max' (mixedRadixSubset_nonempty hf I) =
      ∑ i ∈ I, mixedRadixWeights f i * (f i - 1) := by
  rw [max'_eq_iff]
  constructor
  · rw [mem_mixedRadixSubset_iff]
    refine ⟨fun i ↦ if i ∈ I then f i - 1 else 0, fun i hi ↦ ?_, fun i hi ↦ ?_, ?_⟩
    · dsimp only
      rw [ite_eq_left_iff.mpr (fun h ↦ absurd hi h)]
      exact Nat.sub_lt (hf i) Nat.zero_lt_one
    · simp [hi]
    · calc
        ∑ i : Fin t, (if i ∈ I then f i - 1 else 0) * mixedRadixWeights f i
            = ∑ i : Fin t, if i ∈ I then mixedRadixWeights f i * (f i - 1) else 0 := by
              refine sum_congr rfl fun i _ ↦ ?_
              split_ifs <;> simp [Nat.mul_comm]
        _ = ∑ i ∈ I, mixedRadixWeights f i * (f i - 1) := by
              rw [← sum_filter]
              congr 1
              ext i
              simp
  · intro x hx
    rw [mem_mixedRadixSubset_iff] at hx
    rcases hx with ⟨d, hdI, hdnotI, rfl⟩
    calc
      ∑ i : Fin t, d i * mixedRadixWeights f i
          = ∑ i : Fin t, if i ∈ I then d i * mixedRadixWeights f i else 0 := by
            refine sum_congr rfl fun i _ ↦ ?_
            split_ifs with hi
            · rfl
            · simp [hdnotI i hi]
      _ = ∑ i ∈ I, d i * mixedRadixWeights f i := by
            rw [← sum_filter]
            congr 1
            ext i
            simp
      _ ≤ ∑ i ∈ I, mixedRadixWeights f i * (f i - 1) := by
            refine sum_le_sum fun i hi ↦ ?_
            rw [Nat.mul_comm (mixedRadixWeights f i)]
            exact Nat.mul_le_mul_right _ (Nat.le_sub_one_of_lt (hdI i hi))

/-! ### `Fin.cons` Recursion for Mixed-Radix Subsets -/

/-- Shifting active coordinates by `Fin.succ` under `Fin.cons r f` scales the mixed-radix subset
by `r`. -/
theorem mixedRadixSubset_cons_image_succ {t : ℕ} (r : ℕ) (f : Fin t → ℕ)
    (I' : Finset (Fin t)) :
    mixedRadixSubset (Fin.cons r f) (I'.image Fin.succ) =
      (mixedRadixSubset f I').image (r * ·) := by
  ext x
  rw [mem_mixedRadixSubset_iff, mem_image]
  constructor
  · rintro ⟨d, hdI, hdnotI, rfl⟩
    have hd0 : d 0 = 0 := hdnotI 0 (by simp)
    refine ⟨∑ i : Fin t, d i.succ * mixedRadixWeights f i, ?_, ?_⟩
    · rw [mem_mixedRadixSubset_iff]
      refine ⟨d ∘ Fin.succ, fun i hi ↦ ?_, fun i hi ↦ ?_, rfl⟩
      · have hmem : i.succ ∈ I'.image Fin.succ := mem_image_of_mem Fin.succ hi
        simpa [Fin.cons_succ] using hdI i.succ hmem
      · have hnot : i.succ ∉ I'.image Fin.succ := by
          simpa [Fin.succ_inj] using hi
        exact hdnotI i.succ hnot
    · rw [Fin.sum_univ_succ, hd0, zero_mul, zero_add, mul_sum]
      refine sum_congr rfl fun i _ ↦ ?_
      rw [mixedRadixWeights_cons_succ, Nat.mul_left_comm]
  · rintro ⟨y, hy, rfl⟩
    rw [mem_mixedRadixSubset_iff] at hy
    rcases hy with ⟨d', hdI', hdnotI', rfl⟩
    refine ⟨Fin.cons 0 d', fun i hi ↦ ?_, fun i hi ↦ ?_, ?_⟩
    · rcases mem_image.mp hi with ⟨j, hj, rfl⟩
      simpa [Fin.cons_succ] using hdI' j hj
    · refine Fin.cases (by simp) (fun j hj ↦ ?_) i hi
      have hjnot : j ∉ I' := fun hj' ↦ hj (mem_image_of_mem Fin.succ hj')
      simpa [Fin.cons_succ] using hdnotI' j hjnot
    · rw [Fin.sum_univ_succ, Fin.cons_zero, zero_mul, zero_add, mul_sum]
      refine sum_congr rfl fun i _ ↦ ?_
      rw [Fin.cons_succ, mixedRadixWeights_cons_succ, Nat.mul_left_comm]

/-- Inserting coordinate `0` alongside `I'.image Fin.succ` under `Fin.cons r f` inflates each
element of `mixedRadixSubset f I'` into a length-`r` block. -/
theorem mixedRadixSubset_cons_insert_zero {t : ℕ} (r : ℕ) (f : Fin t → ℕ)
    (I' : Finset (Fin t)) :
    mixedRadixSubset (Fin.cons r f) (insert 0 (I'.image Fin.succ)) =
      (mixedRadixSubset f I' ×ˢ range r).image (fun p ↦ r * p.1 + p.2) := by
  ext x
  rw [mem_mixedRadixSubset_iff, mem_image]
  constructor
  · rintro ⟨d, hdI, hdnotI, rfl⟩
    have hd0 : d 0 < r := by
      simpa [Fin.cons_zero] using hdI 0 (mem_insert_self 0 _)
    refine ⟨(∑ i : Fin t, d i.succ * mixedRadixWeights f i, d 0), ?_, ?_⟩
    · rw [mem_product, mem_mixedRadixSubset_iff, mem_range]
      refine ⟨⟨d ∘ Fin.succ, fun i hi ↦ ?_, fun i hi ↦ ?_, rfl⟩, hd0⟩
      · have hmem : i.succ ∈ insert 0 (I'.image Fin.succ) :=
          mem_insert_of_mem (mem_image_of_mem Fin.succ hi)
        simpa [Fin.cons_succ] using hdI i.succ hmem
      · have hnot : i.succ ∉ insert 0 (I'.image Fin.succ) := by
          simp [Fin.succ_ne_zero, hi]
        exact hdnotI i.succ hnot
    · rw [Fin.sum_univ_succ, mixedRadixWeights_cons_zero, mul_one, mul_sum, add_comm]
      congr 1
      refine sum_congr rfl fun i _ ↦ ?_
      rw [mixedRadixWeights_cons_succ, Nat.mul_left_comm]
  · rintro ⟨⟨a', s⟩, has, rfl⟩
    rw [mem_product, mem_mixedRadixSubset_iff, mem_range] at has
    rcases has with ⟨⟨d', hdI', hdnotI', rfl⟩, hs⟩
    refine ⟨Fin.cons s d', fun i hi ↦ ?_, fun i hi ↦ ?_, ?_⟩
    · refine Fin.cases (by simpa [Fin.cons_zero] using hs) (fun j hj ↦ ?_) i hi
      have hj' : j ∈ I' := by
        simpa [Fin.succ_ne_zero] using hj
      simpa [Fin.cons_succ] using hdI' j hj'
    · refine Fin.cases (fun h0 ↦ absurd (mem_insert_self 0 _) h0) (fun j hj ↦ ?_) i hi
      have hjnot : j ∉ I' := fun hj' ↦ hj (mem_insert_of_mem (mem_image_of_mem Fin.succ hj'))
      simpa [Fin.cons_succ] using hdnotI' j hjnot
    · rw [Fin.sum_univ_succ, Fin.cons_zero, mixedRadixWeights_cons_zero, mul_one, mul_sum,
        add_comm]
      congr 1
      refine sum_congr rfl fun i _ ↦ ?_
      rw [Fin.cons_succ, mixedRadixWeights_cons_succ, Nat.mul_left_comm]

/-! ### Converse Mixed-Radix Interval Tiling -/

/-- Helper: decomposing a subset `S : Finset (Fin (t + 1))` into `0` and `S'.image Fin.succ`. -/
private lemma eq_insert_zero_image_succ_of_mem {t : ℕ} {S : Finset (Fin (t + 1))} (h0 : 0 ∈ S) :
    S = insert 0 ((univ.filter fun i : Fin t ↦ i.succ ∈ S).image Fin.succ) := by
  ext x
  refine Fin.cases ?_ (fun j ↦ ?_) x
  · simp [h0]
  · simp [Fin.succ_ne_zero]

/-- Helper: decomposing a subset `S : Finset (Fin (t + 1))` not containing `0` as
`S'.image Fin.succ`. -/
private lemma eq_image_succ_of_notMem {t : ℕ} {S : Finset (Fin (t + 1))} (h0 : 0 ∉ S) :
    S = (univ.filter fun i : Fin t ↦ i.succ ∈ S).image Fin.succ := by
  ext x
  refine Fin.cases ?_ (fun j ↦ ?_) x
  · simp [h0]
  · simp

/-- **Converse Mixed-Radix Tiling Theorem**: any partition of `Fin t` into disjoint sets `I` and
`J` induces an additive direct-sum decomposition of `Finset.range (∏ i, f i)` into
`mixedRadixSubset f I` and `mixedRadixSubset f J`. -/
theorem isRangeAddDirectSum_mixedRadixSubset {t : ℕ} (f : Fin t → ℕ) (hf : ∀ i, 0 < f i)
    {I J : Finset (Fin t)} (hdisj : Disjoint I J) (hunion : I ∪ J = univ) :
    IsRangeAddDirectSum (∏ i, f i) (mixedRadixSubset f I) (mixedRadixSubset f J) := by
  induction t with
  | zero =>
    simp only [univ_eq_empty, prod_empty, mixedRadixSubset_zero]
    exact (isRangeAddDirectSum_one_iff {0} {0}).mpr ⟨rfl, rfl⟩
  | succ m ih =>
    let I' : Finset (Fin m) := univ.filter fun i ↦ i.succ ∈ I
    let J' : Finset (Fin m) := univ.filter fun i ↦ i.succ ∈ J
    have hdisj' : Disjoint I' J' := by
      rw [disjoint_left]
      intro i hiI hiJ
      exact disjoint_left.mp hdisj (mem_filter.mp hiI).2 (mem_filter.mp hiJ).2
    have hunion' : I' ∪ J' = univ := by
      ext i
      simp only [mem_union, mem_filter, mem_univ, true_and, iff_true, I', J']
      have hi : i.succ ∈ I ∪ J := hunion.symm ▸ mem_univ i.succ
      exact mem_union.mp hi
    have hsub := ih (f ∘ Fin.succ) (fun i ↦ hf i.succ) hdisj' hunion'
    have hcons : Fin.cons (f 0) (f ∘ Fin.succ) = f := Fin.cons_self_tail f
    have h0mem : (0 : Fin (m + 1)) ∈ I ∨ (0 : Fin (m + 1)) ∈ J := by
      have : (0 : Fin (m + 1)) ∈ I ∪ J := hunion.symm ▸ mem_univ 0
      exact mem_union.mp this
    rw [Fin.prod_univ_succ]
    rcases h0mem with h0I | h0J
    · have h0notJ : (0 : Fin (m + 1)) ∉ J := disjoint_left.mp hdisj h0I
      have hIeq : I = insert 0 (I'.image Fin.succ) := eq_insert_zero_image_succ_of_mem h0I
      have hJeq : J = J'.image Fin.succ := eq_image_succ_of_notMem h0notJ
      have hinf := isRangeAddDirectSum_blockInflate (hf 0) hsub
      rw [← mixedRadixSubset_cons_insert_zero (f 0) (f ∘ Fin.succ) I',
        ← mixedRadixSubset_cons_image_succ (f 0) (f ∘ Fin.succ) J', hcons, ← hIeq, ← hJeq] at hinf
      exact hinf
    · have h0notI : (0 : Fin (m + 1)) ∉ I := disjoint_right.mp hdisj h0J
      have hJeq : J = insert 0 (J'.image Fin.succ) := eq_insert_zero_image_succ_of_mem h0J
      have hIeq : I = I'.image Fin.succ := eq_image_succ_of_notMem h0notI
      have hinf := (isRangeAddDirectSum_blockInflate (hf 0) hsub.symm).symm
      rw [← mixedRadixSubset_cons_insert_zero (f 0) (f ∘ Fin.succ) J',
        ← mixedRadixSubset_cons_image_succ (f 0) (f ∘ Fin.succ) I', hcons, ← hIeq, ← hJeq] at hinf
      exact hinf

/-! ### Full Iterated De Bruijn Mixed-Radix Theorem -/

/-- Helper: one inductive step of `deBruijn_mixedRadix` when `1 ∈ X`. -/
private theorem deBruijn_mixedRadix_step_left {n : ℕ} {X Y : Finset ℕ}
    (h : IsRangeAddDirectSum n X Y) (hn : 0 < n) (h1 : 1 ∈ X)
    (ih : ∀ m < n, 0 < m → ∀ {A B : Finset ℕ}, IsRangeAddDirectSum m A B →
      ∃ (t : ℕ) (f : Fin t → ℕ) (IA IB : Finset (Fin t)),
        (∀ i, 2 ≤ f i) ∧ (∏ i, f i = m) ∧ Disjoint IA IB ∧ IA ∪ IB = univ ∧
        A = mixedRadixSubset f IA ∧ B = mixedRadixSubset f IB) :
    ∃ (t : ℕ) (f : Fin t → ℕ) (IX IY : Finset (Fin t)),
      (∀ i, 2 ≤ f i) ∧ (∏ i, f i = n) ∧ Disjoint IX IY ∧ IX ∪ IY = univ ∧
      X = mixedRadixSubset f IX ∧ Y = mixedRadixSubset f IY := by
  set r := minPosNotMem X
  have ⟨hr2, _, hrdvd⟩ := h.two_le_minPosNotMem_of_one_mem hn h1
  have hmul : r * (n / r) = n := Nat.mul_div_cancel' hrdvd
  have hq_pos : 0 < n / r := by
    by_contra hq0
    push Not at hq0
    have hq_eq : n / r = 0 := Nat.le_zero.mp hq0
    rw [hq_eq, mul_zero] at hmul
    omega
  have hq_lt : n / r < n := Nat.div_lt_self hn (by omega)
  have hdb := h.deBruijn hn
  have hquot : IsRangeAddDirectSum (n / r)
      ((range (n / r)).filter fun q ↦ r * q ∈ X) (Y.image (· / r)) := hdb.2.2.2.2.2.2.1
  have hXeq : X = (((range (n / r)).filter fun q ↦ r * q ∈ X) ×ˢ range r).image
      (fun p ↦ r * p.1 + p.2) := hdb.2.2.2.2.2.2.2.1
  have hYeq : Y = (Y.image (· / r)).image (r * ·) := hdb.2.2.2.2.2.2.2.2
  obtain ⟨t', f', IX', IY', hf', hprod', hdisj', hunion', hX', hY'⟩ := ih (n / r) hq_lt hq_pos hquot
  refine ⟨t' + 1, Fin.cons r f', insert 0 (IX'.image Fin.succ), IY'.image Fin.succ,
    ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i
    refine Fin.cases hr2 (fun j ↦ ?_) i
    simpa [Fin.cons_succ] using hf' j
  · rw [Fin.prod_univ_succ, Fin.cons_zero]
    simp only [Fin.cons_succ, hprod', hmul]
  · rw [disjoint_insert_left]
    refine ⟨by simp, ?_⟩
    rw [disjoint_left]
    intro a haX haY
    rcases mem_image.mp haX with ⟨i, hiX, rfl⟩
    rcases mem_image.mp haY with ⟨j, hjY, hij⟩
    have heq : j = i := Fin.succ_injective _ hij
    subst heq
    exact disjoint_left.mp hdisj' hiX hjY
  · ext a
    simp only [mem_union, mem_insert, mem_image, mem_univ, iff_true]
    refine Fin.cases (Or.inl (Or.inl rfl)) (fun j ↦ ?_) a
    have hj : j ∈ IX' ∪ IY' := hunion'.symm ▸ mem_univ j
    rcases mem_union.mp hj with hjX | hjY
    · exact Or.inl (Or.inr ⟨j, hjX, rfl⟩)
    · exact Or.inr ⟨j, hjY, rfl⟩
  · rw [mixedRadixSubset_cons_insert_zero, ← hX', ← hXeq]
  · rw [mixedRadixSubset_cons_image_succ, ← hY', ← hYeq]

/-- Helper: core structural existence statement for `deBruijn_mixedRadix`. -/
private theorem deBruijn_mixedRadix_core :
    ∀ n : ℕ, 0 < n → ∀ {X Y : Finset ℕ}, IsRangeAddDirectSum n X Y →
      ∃ (t : ℕ) (f : Fin t → ℕ) (IX IY : Finset (Fin t)),
        (∀ i, 2 ≤ f i) ∧ (∏ i, f i = n) ∧ Disjoint IX IY ∧ IX ∪ IY = univ ∧
        X = mixedRadixSubset f IX ∧ Y = mixedRadixSubset f IY := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro hn X Y h
    rcases eq_or_lt_of_le (Nat.succ_le_of_lt hn) with rfl | hn1
    · obtain ⟨rfl, rfl⟩ := (isRangeAddDirectSum_one_iff X Y).mp h
      exact ⟨0, Fin.elim0, ∅, ∅, fun i ↦ i.elim0, by simp, disjoint_empty_left _, by simp,
        by simp, by simp⟩
    · rcases h.one_mem_left_or_right hn1 with h1X | h1Y
      · exact deBruijn_mixedRadix_step_left h hn h1X ih
      · obtain ⟨t, f, IY, IX, hf, hprod, hdisj, hunion, hYeq, hXeq⟩ :=
          deBruijn_mixedRadix_step_left h.symm hn h1Y ih
        exact ⟨t, f, IX, IY, hf, hprod, hdisj.symm, by rwa [union_comm], hXeq, hYeq⟩

/-- **De Bruijn's Iterated Mixed-Radix Interval Tiling Theorem**: every additive direct-sum
decomposition `IsRangeAddDirectSum n X Y` of `Finset.range n` with `0 < n` is realized by a
mixed-radix system `f : Fin t → ℕ` with radices `f i ≥ 2`, product `∏ i, f i = n`, and a
complementary partition `IX ∪ IY = univ`, `Disjoint IX IY`, giving exact formulas for `X`, `Y`,
their cardinalities, and their maxima. -/
theorem IsRangeAddDirectSum.deBruijn_mixedRadix {n : ℕ} {X Y : Finset ℕ}
    (h : IsRangeAddDirectSum n X Y) (hn : 0 < n) :
    ∃ (t : ℕ) (f : Fin t → ℕ) (IX IY : Finset (Fin t)),
      (∀ i, 2 ≤ f i) ∧ (∏ i, f i = n) ∧ Disjoint IX IY ∧ IX ∪ IY = univ ∧
      X = mixedRadixSubset f IX ∧ Y = mixedRadixSubset f IY ∧
      X.card = ∏ i ∈ IX, f i ∧ Y.card = ∏ i ∈ IY, f i ∧
      (∀ hX : X.Nonempty, X.max' hX = ∑ i ∈ IX, mixedRadixWeights f i * (f i - 1)) ∧
      (∀ hY : Y.Nonempty, Y.max' hY = ∑ i ∈ IY, mixedRadixWeights f i * (f i - 1)) := by
  obtain ⟨t, f, IX, IY, hf, hprod, hdisj, hunion, hXeq, hYeq⟩ := deBruijn_mixedRadix_core n hn h
  have hfpos : ∀ i, 0 < f i := fun i ↦ lt_of_lt_of_le (by decide) (hf i)
  refine ⟨t, f, IX, IY, hf, hprod, hdisj, hunion, hXeq, hYeq, ?_, ?_, ?_, ?_⟩
  · rw [hXeq, card_mixedRadixSubset hfpos]
  · rw [hYeq, card_mixedRadixSubset hfpos]
  · intro hX
    subst hXeq
    exact max'_mixedRadixSubset hfpos IX
  · intro hY
    subst hYeq
    exact max'_mixedRadixSubset hfpos IY

/-! ### Concrete Witnesses and Sharpness -/

/-- Boundary witness at `n = 1` (`t = 0`): `{0} ⊕ {0} = range 1` arises from the empty mixed-radix
basis. -/
theorem isRangeAddDirectSum_one_mixedRadix :
    mixedRadixSubset Fin.elim0 (∅ : Finset (Fin 0)) = {0} ∧
      IsRangeAddDirectSum 1
        (mixedRadixSubset Fin.elim0 (∅ : Finset (Fin 0)))
        (mixedRadixSubset Fin.elim0 (∅ : Finset (Fin 0))) := by
  refine ⟨mixedRadixSubset_zero Fin.elim0 ∅, ?_⟩
  have h := isRangeAddDirectSum_mixedRadixSubset (t := 0) Fin.elim0 (fun i ↦ i.elim0)
    (I := ∅) (J := ∅) (disjoint_empty_left _) (by simp)
  rwa [univ_eq_empty, prod_empty] at h

/-- Non-trivial three-factor mixed-radix witness at `n = 12` with radices `(2, 3, 2)` and active
sets `{0, 2}` and `{1}`, yielding `{0, 1, 6, 7} ⊕ {0, 2, 4} = range 12`. -/
theorem isRangeAddDirectSum_twelve_mixedRadix :
    let f : Fin 3 → ℕ := Fin.cons 2 (Fin.cons 3 (Fin.cons 2 Fin.elim0))
    let IX : Finset (Fin 3) := {0, 2}
    let IY : Finset (Fin 3) := {1}
    mixedRadixSubset f IX = {0, 1, 6, 7} ∧
      mixedRadixSubset f IY = {0, 2, 4} ∧
      IsRangeAddDirectSum 12 {0, 1, 6, 7} {0, 2, 4} := by
  let f : Fin 3 → ℕ := Fin.cons 2 (Fin.cons 3 (Fin.cons 2 Fin.elim0))
  let IX : Finset (Fin 3) := {0, 2}
  let IY : Finset (Fin 3) := {1}
  have hf : ∀ i, 0 < f i := by decide
  have hprod : ∏ i, f i = 12 := by decide
  have hdisj : Disjoint IX IY := by decide
  have hunion : IX ∪ IY = univ := by decide
  have hX : mixedRadixSubset f IX = {0, 1, 6, 7} := by decide
  have hY : mixedRadixSubset f IY = {0, 2, 4} := by decide
  have hds := isRangeAddDirectSum_mixedRadixSubset f hf hdisj hunion
  rw [hprod, hX, hY] at hds
  exact ⟨hX, hY, hds⟩

/-- Sharpness witness: dropping `Disjoint I J` in `isRangeAddDirectSum_mixedRadixSubset` fails
already for `t = 1`, `f = Fin.cons 2 Fin.elim0`, `I = J = {0}`. -/
theorem not_isRangeAddDirectSum_mixedRadixSubset_overlap :
    let f : Fin 1 → ℕ := Fin.cons 2 Fin.elim0
    ¬ IsRangeAddDirectSum (∏ i, f i) (mixedRadixSubset f {0}) (mixedRadixSubset f {0}) := by
  dsimp only
  intro h
  have hcard := h.card_mul
  have h1 : (mixedRadixSubset (Fin.cons 2 Fin.elim0) {0}).card = 2 := by decide
  have h2 : (∏ i : Fin 1, Fin.cons 2 Fin.elim0 i) = 2 := by decide
  rw [h1, h2] at hcard
  omega

end PaperLib.Finset
