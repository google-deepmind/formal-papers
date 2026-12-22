/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Data.List.Sort
public import Mathlib.Data.ZMod.Defs
public import Mathlib.Order.Prod.Lex.Basic

import Mathlib.Data.List.Perm.Basic

/-!
# Signed Alphabets, Standardization, and Signed Two-Rowed Arrays

This module develops the order-theoretic foundation for $\mathbb{Z}/2\mathbb{Z}$-graded (signed)
totally ordered alphabets $(\Sigma, \varepsilon)$:

1. **Row and column relations (`superRowRel`, `superColRel`)**: given a parity map
   $\varepsilon : \alpha \to \mathrm{ZMod}\ 2$, row admissibility allows equality on even letters
   ($\varepsilon(x) = 0$) while column admissibility allows equality on odd letters
   ($\varepsilon(x) = 1$). We prove transitivity, mixed strict transitivity, exact dichotomy
   ($\neg (y \le^{\mathrm{row}}_\varepsilon x) \iff x \le^{\mathrm{col}}_\varepsilon y$),
   parity flip (`flipParity`), order-dual reversal (`dualParity`), $(m \mid n)$-hook parity
   (`hookParity`), and the $\mathbb{Z}/2\mathbb{Z}$ word grading (`wordParity`).
2. **Order-preserving standardization (`stdTag`, `stdWord`)**: mapping an occurrence of $x$ at
   index $k \in \mathbb{Z}$ to $\mathrm{toLex}\,(x, (-1)^{\varepsilon(x)} k)$ in
   $\alpha \times_{\mathrm{lex}} \mathbb{Z}$ yields an injective standardization whose strict order
   agrees with `superRowRel` for ascending indices and `superColRel` for descending indices.
3. **Signed product orderings and two-rowed arrays (`signedProdLT`, `signedProdRowRel`)**:
   formalizes the signed product total order and super two-rowed array condition on
   $\Sigma \times \Sigma'$ together with sorting and inversion $w \mapsto w^{\mathrm{inv}}$.

## Main declarations

- `SuperPlactic.superRowRel`, `SuperPlactic.superColRel`: row and column comparison relations for
  a parity map `ε : α → ZMod 2`.
- `SuperPlactic.flipParity`, `SuperPlactic.dualParity`, `SuperPlactic.hookParity`: parity-flip,
  opposite-alphabet, and $(m \mid n)$-hook parity maps.
- `SuperPlactic.wordParity`: the $\mathbb{Z}/2\mathbb{Z}$-grading on words over a signed alphabet.
- `SuperPlactic.stdTag`, `SuperPlactic.stdWord`: order-preserving standardization into
  lexicographic pairs.
- `SuperPlactic.signedProdLT`, `SuperPlactic.signedProdParity`, `SuperPlactic.signedProdRowRel`,
  `SuperPlactic.IsSignedTwoRowed`, `SuperPlactic.sortSignedPairs`,
  `SuperPlactic.signedTwoRowInv`: signed two-rowed arrays and their inversion involution.

## References

* Nohra Hage, *A super Robinson-Schensted-Knuth correspondence with symmetry and the super
  Littlewood-Richardson rule*, arXiv:2206.15451 (2022) (source licensed under CC BY 4.0).
-/

@[expose] public section

namespace SuperPlactic

section ZModTwoHelpers

private theorem zmod2_eq_zero_or_one (c : ZMod 2) : c = 0 ∨ c = 1 := by
  rcases c with ⟨_ | _ | n, hn⟩
  · exact Or.inl rfl
  · exact Or.inr rfl
  · exact absurd (Nat.lt_of_succ_lt_succ (Nat.lt_of_succ_lt_succ hn)) (Nat.not_lt_zero _)

private theorem zmod2_ne_zero_iff {c : ZMod 2} : c ≠ 0 ↔ c = 1 := by
  rcases zmod2_eq_zero_or_one c with rfl | rfl <;> decide

private theorem zmod2_ne_one_iff {c : ZMod 2} : c ≠ 1 ↔ c = 0 := by
  rcases zmod2_eq_zero_or_one c with rfl | rfl <;> decide

private theorem zmod2_add_one_eq_zero_iff {c : ZMod 2} : c + 1 = 0 ↔ c = 1 := by
  rcases zmod2_eq_zero_or_one c with rfl | rfl <;> decide

end ZModTwoHelpers

/-! ### Parity maps and $\mathbb{Z}/2\mathbb{Z}$ word grading -/

section ParityMaps

variable {α : Type*}

/-- Flipped parity swaps even (`0`) and odd (`1`) letters, interchanging row and column rules. -/
def flipParity (ε : α → ZMod 2) : α → ZMod 2 :=
  fun x ↦ ε x + 1

/-- Evaluation of `SuperPlactic.flipParity`. -/
@[simp, grind =]
theorem flipParity_apply (ε : α → ZMod 2) (x : α) : flipParity ε x = ε x + 1 :=
  rfl

/-- Flipping parity twice recovers the original parity map. -/
@[simp]
theorem flipParity_flipParity (ε : α → ZMod 2) : flipParity (flipParity ε) = ε := by
  funext x
  rcases zmod2_eq_zero_or_one (ε x) with h | h <;> simp only [flipParity_apply, h] <;> decide

/-- Order-dual parity lifts `ε` from `α` to the opposite alphabet `αᵒᵈ`. -/
def dualParity (ε : α → ZMod 2) : αᵒᵈ → ZMod 2 :=
  fun x ↦ ε (OrderDual.ofDual x)

/-- Evaluation of `SuperPlactic.dualParity`. -/
@[simp, grind =]
theorem dualParity_apply (ε : α → ZMod 2) (x : αᵒᵈ) :
    dualParity ε x = ε (OrderDual.ofDual x) :=
  rfl

/-- Transferring `dualParity` across `OrderDual.toDual` recovers `ε`. -/
@[simp]
theorem dualParity_toDual (ε : α → ZMod 2) (x : α) :
    dualParity ε (OrderDual.toDual x) = ε x :=
  rfl

/-- Flipping parity commutes with passing to the order dual. -/
@[simp]
theorem flipParity_dualParity (ε : α → ZMod 2) :
    flipParity (dualParity ε) = dualParity (flipParity ε) :=
  rfl

/-- Standard $(m \mid n)$-hook parity on `Fin (m + n)`: indices `< m` are even (`0`) and indices
`≥ m` are odd (`1`). -/
def hookParity (m n : ℕ) : Fin (m + n) → ZMod 2 :=
  fun i ↦ if i.val < m then 0 else 1

/-- Evaluation of `SuperPlactic.hookParity`. -/
@[simp, grind =]
theorem hookParity_apply (m n : ℕ) (i : Fin (m + n)) :
    hookParity m n i = if i.val < m then 0 else 1 :=
  rfl

/-- Total $\mathbb{Z}/2\mathbb{Z}$-parity of a word `w : List α` under `ε : α → ZMod 2`. -/
def wordParity (ε : α → ZMod 2) (w : List α) : ZMod 2 :=
  (w.map ε).sum

/-- Explicit unfolding of `SuperPlactic.wordParity`. -/
theorem wordParity_def (ε : α → ZMod 2) (w : List α) : wordParity ε w = (w.map ε).sum :=
  rfl

@[simp]
theorem wordParity_nil (ε : α → ZMod 2) : wordParity ε [] = 0 :=
  rfl

@[simp]
theorem wordParity_cons (ε : α → ZMod 2) (x : α) (w : List α) :
    wordParity ε (x :: w) = ε x + wordParity ε w :=
  rfl

theorem wordParity_singleton (ε : α → ZMod 2) (x : α) : wordParity ε [x] = ε x := by
  simp [wordParity]

@[simp]
theorem wordParity_append (ε : α → ZMod 2) (u v : List α) :
    wordParity ε (u ++ v) = wordParity ε u + wordParity ε v := by
  simp [wordParity, List.sum_append]

private theorem sum_perm_zmod2 {u v : List (ZMod 2)} (h : u.Perm v) : u.sum = v.sum := by
  induction h with
  | nil => rfl
  | cons _ _ ih => simp [ih]
  | swap _ _ _ => simp [add_left_comm]
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂

@[simp]
theorem wordParity_reverse (ε : α → ZMod 2) (w : List α) :
    wordParity ε w.reverse = wordParity ε w := by
  simp [wordParity, List.map_reverse]

/-- Permutations preserve `wordParity`. -/
theorem wordParity_perm {ε : α → ZMod 2} {u v : List α} (h : u.Perm v) :
    wordParity ε u = wordParity ε v :=
  sum_perm_zmod2 (h.map ε)

end ParityMaps

/-! ### Row and column relations on a signed alphabet -/

section SignedAlphabet

variable {α : Type*} [LinearOrder α]

/-- Row admissibility on a signed alphabet `(α, ε)`: `x < y`, or `x = y` with `ε x = 0` (even). -/
def superRowRel (ε : α → ZMod 2) (x y : α) : Prop :=
  x < y ∨ (x = y ∧ ε x = 0)

/-- Column admissibility on a signed alphabet `(α, ε)`: `x < y`, or `x = y` with `ε x = 1` (odd). -/
def superColRel (ε : α → ZMod 2) (x y : α) : Prop :=
  x < y ∨ (x = y ∧ ε x = 1)

/-- Explicit unfolding of `SuperPlactic.superRowRel`. -/
theorem superRowRel_def (ε : α → ZMod 2) (x y : α) :
    superRowRel ε x y ↔ x < y ∨ (x = y ∧ ε x = 0) :=
  Iff.rfl

/-- Explicit unfolding of `SuperPlactic.superColRel`. -/
theorem superColRel_def (ε : α → ZMod 2) (x y : α) :
    superColRel ε x y ↔ x < y ∨ (x = y ∧ ε x = 1) :=
  Iff.rfl

instance instDecidableRelSuperRowRel (ε : α → ZMod 2) : DecidableRel (superRowRel ε) :=
  fun x y ↦ decidable_of_iff (x < y ∨ (x = y ∧ ε x = 0)) (superRowRel_def ε x y).symm

instance instDecidableRelSuperColRel (ε : α → ZMod 2) : DecidableRel (superColRel ε) :=
  fun x y ↦ decidable_of_iff (x < y ∨ (x = y ∧ ε x = 1)) (superColRel_def ε x y).symm

@[simp, grind =]
theorem superRowRel_refl_iff (ε : α → ZMod 2) (x : α) : superRowRel ε x x ↔ ε x = 0 := by
  simp [superRowRel]

@[simp, grind =]
theorem superColRel_refl_iff (ε : α → ZMod 2) (x : α) : superColRel ε x x ↔ ε x = 1 := by
  simp [superColRel]

/-- Strict inequality implies `superRowRel`. -/
theorem superRowRel_of_lt {ε : α → ZMod 2} {x y : α} (h : x < y) : superRowRel ε x y :=
  Or.inl h

/-- Strict inequality implies `superColRel`. -/
theorem superColRel_of_lt {ε : α → ZMod 2} {x y : α} (h : x < y) : superColRel ε x y :=
  Or.inl h

/-- Row admissibility implies weak inequality. -/
theorem superRowRel.le {ε : α → ZMod 2} {x y : α} (h : superRowRel ε x y) : x ≤ y := by
  rcases h with h | ⟨rfl, _⟩
  · exact h.le
  · exact le_rfl

/-- Column admissibility implies weak inequality. -/
theorem superColRel.le {ε : α → ZMod 2} {x y : α} (h : superColRel ε x y) : x ≤ y := by
  rcases h with h | ⟨rfl, _⟩
  · exact h.le
  · exact le_rfl

/-- Row admissibility when `ε x = 0` is equivalent to weak inequality. -/
theorem superRowRel_iff_le_of_eq_zero {ε : α → ZMod 2} {x y : α} (hx : ε x = 0) :
    superRowRel ε x y ↔ x ≤ y := by
  rw [superRowRel_def]
  constructor
  · rintro (h | ⟨rfl, _⟩) <;> [exact h.le; exact le_rfl]
  · intro h
    rcases h.lt_or_eq with h | rfl
    · exact Or.inl h
    · exact Or.inr ⟨rfl, hx⟩

/-- Row admissibility when `ε x = 1` is equivalent to strict inequality. -/
theorem superRowRel_iff_lt_of_eq_one {ε : α → ZMod 2} {x y : α} (hx : ε x = 1) :
    superRowRel ε x y ↔ x < y := by
  rw [superRowRel_def]
  constructor
  · rintro (h | ⟨rfl, hx0⟩)
    · exact h
    · exact absurd (hx.symm.trans hx0) (by decide)
  · exact Or.inl

/-- Column admissibility when `ε x = 1` is equivalent to weak inequality. -/
theorem superColRel_iff_le_of_eq_one {ε : α → ZMod 2} {x y : α} (hx : ε x = 1) :
    superColRel ε x y ↔ x ≤ y := by
  rw [superColRel_def]
  constructor
  · rintro (h | ⟨rfl, _⟩) <;> [exact h.le; exact le_rfl]
  · intro h
    rcases h.lt_or_eq with h | rfl
    · exact Or.inl h
    · exact Or.inr ⟨rfl, hx⟩

/-- Column admissibility when `ε x = 0` is equivalent to strict inequality. -/
theorem superColRel_iff_lt_of_eq_zero {ε : α → ZMod 2} {x y : α} (hx : ε x = 0) :
    superColRel ε x y ↔ x < y := by
  rw [superColRel_def]
  constructor
  · rintro (h | ⟨rfl, hx1⟩)
    · exact h
    · exact absurd (hx.symm.trans hx1) (by decide)
  · exact Or.inl

/-- Transitivity of `superRowRel`. -/
theorem superRowRel.trans {ε : α → ZMod 2} {x y z : α}
    (h₁ : superRowRel ε x y) (h₂ : superRowRel ε y z) : superRowRel ε x z := by
  rcases h₁ with hxy | ⟨rfl, _⟩
  · exact Or.inl (lt_of_lt_of_le hxy h₂.le)
  · exact h₂

/-- Transitivity of `superColRel`. -/
theorem superColRel.trans {ε : α → ZMod 2} {x y z : α}
    (h₁ : superColRel ε x y) (h₂ : superColRel ε y z) : superColRel ε x z := by
  rcases h₁ with hxy | ⟨rfl, _⟩
  · exact Or.inl (lt_of_lt_of_le hxy h₂.le)
  · exact h₂

/-- Combining `superRowRel` and `superColRel` forces a strict inequality. -/
theorem lt_of_superRowRel_of_superColRel {ε : α → ZMod 2} {x y z : α}
    (h₁ : superRowRel ε x y) (h₂ : superColRel ε y z) : x < z := by
  rcases h₁ with hxy | ⟨rfl, hx⟩
  · exact lt_of_lt_of_le hxy h₂.le
  · rcases h₂ with hyz | ⟨rfl, hy⟩
    · exact hyz
    · rw [hx] at hy
      exact absurd hy (by decide)

/-- Combining `superColRel` and `superRowRel` forces a strict inequality. -/
theorem lt_of_superColRel_of_superRowRel {ε : α → ZMod 2} {x y z : α}
    (h₁ : superColRel ε x y) (h₂ : superRowRel ε y z) : x < z := by
  rcases h₁ with hxy | ⟨rfl, hx⟩
  · exact lt_of_lt_of_le hxy h₂.le
  · rcases h₂ with hyz | ⟨rfl, hy⟩
    · exact hyz
    · rw [hx] at hy
      exact absurd hy (by decide)

/-- Exact signed dichotomy: `¬ superRowRel ε y x ↔ superColRel ε x y`. -/
@[simp]
theorem not_superRowRel_iff (ε : α → ZMod 2) (x y : α) :
    ¬ superRowRel ε y x ↔ superColRel ε x y := by
  rw [superRowRel_def, superColRel_def]
  rcases lt_trichotomy x y with hxy | rfl | hyx
  · simp [hxy, hxy.not_gt, hxy.ne']
  · rcases zmod2_eq_zero_or_one (ε x) with h | h <;>
      simp only [lt_self_iff_false, h, true_and, false_or] <;> decide
  · simp [hyx, hyx.not_gt, hyx.ne']

/-- Exact signed dichotomy: `¬ superColRel ε y x ↔ superRowRel ε x y`. -/
@[simp]
theorem not_superColRel_iff (ε : α → ZMod 2) (x y : α) :
    ¬ superColRel ε y x ↔ superRowRel ε x y := by
  rw [superRowRel_def, superColRel_def]
  rcases lt_trichotomy x y with hxy | rfl | hyx
  · simp [hxy, hxy.not_gt, hxy.ne']
  · rcases zmod2_eq_zero_or_one (ε x) with h | h <;>
      simp only [lt_self_iff_false, h, true_and, false_or] <;> decide
  · simp [hyx, hyx.not_gt, hyx.ne']

/-- Flipping parity swaps `superRowRel` into `superColRel`. -/
@[simp]
theorem superRowRel_flipParity_iff (ε : α → ZMod 2) (x y : α) :
    superRowRel (flipParity ε) x y ↔ superColRel ε x y := by
  simp [superRowRel_def, superColRel_def, flipParity, zmod2_add_one_eq_zero_iff]

/-- Flipping parity swaps `superColRel` into `superRowRel`. -/
@[simp]
theorem superColRel_flipParity_iff (ε : α → ZMod 2) (x y : α) :
    superColRel (flipParity ε) x y ↔ superRowRel ε x y := by
  simp [superRowRel_def, superColRel_def, flipParity]

/-- Reversing order via `OrderDual` reverses `superRowRel`. -/
@[simp]
theorem superRowRel_dualParity_iff (ε : α → ZMod 2) (x y : α) :
    superRowRel (dualParity ε) (OrderDual.toDual x) (OrderDual.toDual y) ↔
      superRowRel ε y x := by
  simp only [superRowRel_def, OrderDual.toDual_lt_toDual, EmbeddingLike.apply_eq_iff_eq,
    dualParity_toDual]
  constructor
  · rintro (h | ⟨rfl, hy⟩) <;> [exact Or.inl h; exact Or.inr ⟨rfl, hy⟩]
  · rintro (h | ⟨rfl, hx⟩) <;> [exact Or.inl h; exact Or.inr ⟨rfl, hx⟩]

/-- Reversing order via `OrderDual` reverses `superColRel`. -/
@[simp]
theorem superColRel_dualParity_iff (ε : α → ZMod 2) (x y : α) :
    superColRel (dualParity ε) (OrderDual.toDual x) (OrderDual.toDual y) ↔
      superColRel ε y x := by
  simp only [superColRel_def, OrderDual.toDual_lt_toDual, EmbeddingLike.apply_eq_iff_eq,
    dualParity_toDual]
  constructor
  · rintro (h | ⟨rfl, hy⟩) <;> [exact Or.inl h; exact Or.inr ⟨rfl, hy⟩]
  · rintro (h | ⟨rfl, hx⟩) <;> [exact Or.inl h; exact Or.inr ⟨rfl, hx⟩]

end SignedAlphabet

/-! ### Order-preserving standardization -/

section StandardizationBasic

variable {α : Type*}

/-- Map `(x, k) ∈ α × ℤ` to `toLex (x, if ε x = 0 then k else -k) ∈ α ×ₗ ℤ`, turning signed
row/column comparisons into strict lexicographic comparison when indices are ordered. -/
def stdTag (ε : α → ZMod 2) (x : α) (k : ℤ) : α ×ₗ ℤ :=
  toLex (x, if ε x = 0 then k else -k)

/-- Explicit unfolding of `SuperPlactic.stdTag`. -/
theorem stdTag_def (ε : α → ZMod 2) (x : α) (k : ℤ) :
    stdTag ε x k = toLex (x, if ε x = 0 then k else -k) :=
  rfl

@[simp]
theorem fst_ofLex_stdTag (ε : α → ZMod 2) (x : α) (k : ℤ) :
    (ofLex (stdTag ε x k)).1 = x :=
  rfl

/-- `stdTag` is injective in `(x, k)`. -/
@[simp]
theorem stdTag_eq_iff (ε : α → ZMod 2) (x y : α) (k l : ℤ) :
    stdTag ε x k = stdTag ε y l ↔ x = y ∧ k = l := by
  simp only [stdTag, toLex_inj, Prod.mk.injEq]
  constructor
  · rintro ⟨rfl, hkl⟩
    split_ifs at hkl
    · exact ⟨rfl, hkl⟩
    · exact ⟨rfl, neg_inj.mp hkl⟩
  · rintro ⟨rfl, rfl⟩
    exact ⟨rfl, rfl⟩

/-- Standardize a word `w : List α` by tagging position `i` with `stdTag ε w[i] i`. -/
def stdWord (ε : α → ZMod 2) (w : List α) : List (α ×ₗ ℤ) :=
  w.zipIdx.map fun p ↦ stdTag ε p.1 (p.2 : ℤ)

/-- Explicit unfolding of `SuperPlactic.stdWord`. -/
theorem stdWord_def (ε : α → ZMod 2) (w : List α) :
    stdWord ε w = w.zipIdx.map fun p ↦ stdTag ε p.1 (p.2 : ℤ) :=
  rfl

@[simp]
theorem stdWord_nil (ε : α → ZMod 2) : stdWord ε [] = [] :=
  rfl

@[simp]
theorem length_stdWord (ε : α → ZMod 2) (w : List α) : (stdWord ε w).length = w.length := by
  simp [stdWord]

@[simp]
theorem getElem_stdWord (ε : α → ZMod 2) (w : List α) {i : ℕ} (hi : i < (stdWord ε w).length) :
    (stdWord ε w)[i] = stdTag ε (w[i]'(by simpa using hi)) (i : ℤ) := by
  simp [stdWord]

/-- Every element of `stdWord ε w` has distinct `(letter, position)` tag. -/
theorem nodup_stdWord (ε : α → ZMod 2) (w : List α) : (stdWord ε w).Nodup := by
  rw [List.nodup_iff_injective_get]
  intro i j h
  have h1 := getElem_stdWord ε w i.isLt
  have h2 := getElem_stdWord ε w j.isLt
  simp only [List.get_eq_getElem] at h
  rw [h1, h2, stdTag_eq_iff] at h
  exact Fin.ext (Int.ofNat.inj h.2)

/-- Forgetting tags from `stdWord ε w` recovers `w`. -/
@[simp]
theorem map_fst_stdWord (ε : α → ZMod 2) (w : List α) :
    (stdWord ε w).map (fun t ↦ (ofLex t).1) = w := by
  refine List.ext_getElem (by simp) fun i hi₁ hi₂ ↦ ?_
  rw [List.getElem_map, getElem_stdWord]
  rfl

end StandardizationBasic

section StandardizationOrder

variable {α : Type*} [LinearOrder α]

/-- If `x < y`, then `stdTag ε x k < stdTag ε y l` regardless of `k` and `l`. -/
theorem stdTag_lt_stdTag_of_lt (ε : α → ZMod 2) {x y : α} (hxy : x < y) (k l : ℤ) :
    stdTag ε x k < stdTag ε y l :=
  Prod.Lex.toLex_lt_toLex.mpr (Or.inl hxy)

/-- For ascending indices `k < l`, `stdTag ε x k < stdTag ε y l ↔ superRowRel ε x y`. -/
theorem stdTag_lt_stdTag_iff_superRowRel (ε : α → ZMod 2) {x y : α} {k l : ℤ} (hkl : k < l) :
    stdTag ε x k < stdTag ε y l ↔ superRowRel ε x y := by
  rw [stdTag, stdTag, Prod.Lex.toLex_lt_toLex, superRowRel_def]
  constructor
  · rintro (h | ⟨rfl, hk⟩)
    · exact Or.inl h
    · right
      refine ⟨rfl, ?_⟩
      by_contra h0
      rw [ite_eq_right h0, ite_eq_right h0] at hk
      omega
  · rintro (h | ⟨rfl, hx⟩)
    · exact Or.inl h
    · right
      exact ⟨rfl, by simpa [hx] using hkl⟩

/-- For ascending indices `k < l`, `stdTag ε y l < stdTag ε x k ↔ superColRel ε y x`. -/
theorem stdTag_lt_stdTag_rev_iff_superColRel (ε : α → ZMod 2) {x y : α} {k l : ℤ} (hkl : k < l) :
    stdTag ε y l < stdTag ε x k ↔ superColRel ε y x := by
  rw [stdTag, stdTag, Prod.Lex.toLex_lt_toLex, superColRel_def]
  constructor
  · rintro (h | ⟨rfl, hk⟩)
    · exact Or.inl h
    · right
      refine ⟨rfl, ?_⟩
      by_contra h1
      have h0 : ε y = 0 := zmod2_ne_one_iff.mp h1
      rw [ite_eq_left h0, ite_eq_left h0] at hk
      omega
  · rintro (h | ⟨rfl, hy⟩)
    · exact Or.inl h
    · right
      have h0 : ε y ≠ 0 := by
        rw [hy]
        decide
      exact ⟨rfl, by simpa [h0] using Int.neg_lt_neg hkl⟩

/-- In `stdWord ε w`, earlier positions precede later ones iff `superRowRel ε` holds. -/
theorem stdTag_lt_iff_superRowRel (ε : α → ZMod 2) {w : List α} {i j : ℕ}
    (hij : i < j) (hj : j < w.length) :
    (stdWord ε w)[i]'(by simpa using hij.trans hj) < (stdWord ε w)[j]'(by simpa using hj) ↔
      superRowRel ε (w[i]'(hij.trans hj)) w[j] := by
  rw [getElem_stdWord, getElem_stdWord]
  exact stdTag_lt_stdTag_iff_superRowRel ε (Int.ofNat_lt.mpr hij)

/-- In `stdWord ε w`, later positions precede earlier ones iff `superColRel ε` holds. -/
theorem stdTag_gt_iff_superColRel (ε : α → ZMod 2) {w : List α} {i j : ℕ}
    (hij : i < j) (hj : j < w.length) :
    (stdWord ε w)[j]'(by simpa using hj) < (stdWord ε w)[i]'(by simpa using hij.trans hj) ↔
      superColRel ε w[j] (w[i]'(hij.trans hj)) := by
  rw [getElem_stdWord, getElem_stdWord]
  exact stdTag_lt_stdTag_rev_iff_superColRel ε (Int.ofNat_lt.mpr hij)

end StandardizationOrder

/-! ### Signed product order and signed two-rowed arrays -/

section SignedTwoRowedOrder

variable {α₁ α₂ : Type*} [LinearOrder α₁] [LinearOrder α₂]

/-- The signed product strict total order on `α₁ × α₂`: compare first coordinates, breaking ties
in ascending order of the second coordinate when `ε₁ p.1 = 0` and in descending order when
`ε₁ p.1 = 1`. -/
def signedProdLT (ε₁ : α₁ → ZMod 2) (p q : α₁ × α₂) : Prop :=
  p.1 < q.1 ∨ (p.1 = q.1 ∧ ((ε₁ p.1 = 0 ∧ p.2 < q.2) ∨ (ε₁ p.1 ≠ 0 ∧ q.2 < p.2)))

/-- Product parity `‖(x, y)‖ = ε₁ x + ε₂ y` on `α₁ × α₂`. -/
def signedProdParity (ε₁ : α₁ → ZMod 2) (ε₂ : α₂ → ZMod 2) (p : α₁ × α₂) : ZMod 2 :=
  ε₁ p.1 + ε₂ p.2

/-- Super two-rowed row relation on `(α₁ × α₂, signedProdParity ε₁ ε₂)`:
`p < q` under `signedProdLT ε₁`, or `p = q` with even product parity `ε₁ p.1 + ε₂ p.2 = 0`. -/
def signedProdRowRel (ε₁ : α₁ → ZMod 2) (ε₂ : α₂ → ZMod 2) (p q : α₁ × α₂) : Prop :=
  signedProdLT ε₁ p q ∨ (p = q ∧ signedProdParity ε₁ ε₂ p = 0)

theorem signedProdLT_def (ε₁ : α₁ → ZMod 2) (p q : α₁ × α₂) :
    signedProdLT ε₁ p q ↔
      p.1 < q.1 ∨ (p.1 = q.1 ∧ ((ε₁ p.1 = 0 ∧ p.2 < q.2) ∨ (ε₁ p.1 ≠ 0 ∧ q.2 < p.2))) :=
  Iff.rfl

theorem signedProdRowRel_def (ε₁ : α₁ → ZMod 2) (ε₂ : α₂ → ZMod 2) (p q : α₁ × α₂) :
    signedProdRowRel ε₁ ε₂ p q ↔ signedProdLT ε₁ p q ∨ (p = q ∧ signedProdParity ε₁ ε₂ p = 0) :=
  Iff.rfl

instance instDecidableRelSignedProdLT (ε₁ : α₁ → ZMod 2) :
    DecidableRel (signedProdLT (α₂ := α₂) ε₁) :=
  fun (p q : α₁ × α₂) ↦ decidable_of_iff
    (p.1 < q.1 ∨ (p.1 = q.1 ∧ ((ε₁ p.1 = 0 ∧ p.2 < q.2) ∨ (ε₁ p.1 ≠ 0 ∧ q.2 < p.2))))
    (signedProdLT_def ε₁ p q).symm

instance instDecidableRelSignedProdRowRel (ε₁ : α₁ → ZMod 2) (ε₂ : α₂ → ZMod 2) :
    DecidableRel (signedProdRowRel ε₁ ε₂) :=
  fun (p q : α₁ × α₂) ↦ decidable_of_iff
    (signedProdLT ε₁ p q ∨ (p = q ∧ signedProdParity ε₁ ε₂ p = 0))
    (signedProdRowRel_def ε₁ ε₂ p q).symm

/-- Irreflexivity of `signedProdLT`. -/
@[simp]
theorem signedProdLT_irrefl (ε₁ : α₁ → ZMod 2) (p : α₁ × α₂) : ¬ signedProdLT ε₁ p p := by
  rintro (h | ⟨_, (⟨_, h⟩ | ⟨_, h⟩)⟩) <;> exact lt_irrefl _ h

/-- Strict order implies weak first-coordinate order. -/
theorem signedProdLT.fst_le {ε₁ : α₁ → ZMod 2} {p q : α₁ × α₂}
    (h : signedProdLT ε₁ p q) : p.1 ≤ q.1 := by
  rcases h with h | ⟨h, _⟩
  · exact h.le
  · exact h.le

/-- Transitivity of `signedProdLT`. -/
theorem signedProdLT_trans {ε₁ : α₁ → ZMod 2} {p q r : α₁ × α₂}
    (hpq : signedProdLT ε₁ p q) (hqr : signedProdLT ε₁ q r) : signedProdLT ε₁ p r := by
  rcases hpq with h₁ | ⟨h₁eq, h₁sub⟩
  · exact Or.inl (lt_of_lt_of_le h₁ hqr.fst_le)
  · rcases hqr with h₂ | ⟨h₂eq, h₂sub⟩
    · exact Or.inl (h₁eq ▸ h₂)
    · refine Or.inr ⟨h₁eq.trans h₂eq, ?_⟩
      rw [h₁eq] at h₁sub
      rcases h₁sub with ⟨he, h₁⟩ | ⟨ho, h₁⟩ <;>
        rcases h₂sub with ⟨he', h₂⟩ | ⟨ho', h₂⟩
      · exact Or.inl ⟨h₁eq ▸ he, h₁.trans h₂⟩
      · exact absurd he ho'
      · exact absurd he' ho
      · exact Or.inr ⟨h₁eq ▸ ho, h₂.trans h₁⟩

/-- Asymmetry of `signedProdLT`. -/
theorem signedProdLT_asymm {ε₁ : α₁ → ZMod 2} {p q : α₁ × α₂}
    (hpq : signedProdLT ε₁ p q) : ¬ signedProdLT ε₁ q p :=
  fun hqp ↦ signedProdLT_irrefl ε₁ p (signedProdLT_trans hpq hqp)

/-- Trichotomy for `signedProdLT`. -/
theorem signedProdLT_trichotomy (ε₁ : α₁ → ZMod 2) (p q : α₁ × α₂) :
    signedProdLT ε₁ p q ∨ p = q ∨ signedProdLT ε₁ q p := by
  rcases lt_trichotomy p.1 q.1 with hpq | hpq | hqp
  · exact Or.inl (Or.inl hpq)
  · rcases lt_trichotomy p.2 q.2 with h2 | h2 | h2
    · by_cases he : ε₁ p.1 = 0
      · exact Or.inl (Or.inr ⟨hpq, Or.inl ⟨he, h2⟩⟩)
      · exact Or.inr (Or.inr (Or.inr ⟨hpq.symm, Or.inr ⟨hpq ▸ he, h2⟩⟩))
    · exact Or.inr (Or.inl (Prod.ext hpq h2))
    · by_cases he : ε₁ p.1 = 0
      · exact Or.inr (Or.inr (Or.inr ⟨hpq.symm, Or.inl ⟨hpq ▸ he, h2⟩⟩))
      · exact Or.inl (Or.inr ⟨hpq, Or.inr ⟨he, h2⟩⟩)
  · exact Or.inr (Or.inr (Or.inl hqp))

@[simp]
theorem signedProdRowRel_refl_iff (ε₁ : α₁ → ZMod 2) (ε₂ : α₂ → ZMod 2) (p : α₁ × α₂) :
    signedProdRowRel ε₁ ε₂ p p ↔ signedProdParity ε₁ ε₂ p = 0 := by
  simp [signedProdRowRel]

theorem signedProdRowRel.fst_le {ε₁ : α₁ → ZMod 2} {ε₂ : α₂ → ZMod 2} {p q : α₁ × α₂}
    (h : signedProdRowRel ε₁ ε₂ p q) : p.1 ≤ q.1 := by
  rcases h with h | ⟨rfl, _⟩
  · exact h.fst_le
  · exact le_rfl

/-- Transitivity of `signedProdRowRel`. -/
theorem signedProdRowRel.trans {ε₁ : α₁ → ZMod 2} {ε₂ : α₂ → ZMod 2} {p q r : α₁ × α₂}
    (h₁ : signedProdRowRel ε₁ ε₂ p q) (h₂ : signedProdRowRel ε₁ ε₂ q r) :
    signedProdRowRel ε₁ ε₂ p r := by
  rcases h₁ with hpq | ⟨rfl, _⟩
  · rcases h₂ with hqr | ⟨rfl, _⟩
    · exact Or.inl (signedProdLT_trans hpq hqr)
    · exact Or.inl hpq
  · exact h₂

/-- When first coordinates are equal and even (`ε₁ x = 0`), `signedProdRowRel` reduces to
`superRowRel ε₂` on the second coordinates. -/
theorem superRowRel_snd_of_signedProdRowRel_of_eq_zero {ε₁ : α₁ → ZMod 2} {ε₂ : α₂ → ZMod 2}
    {p q : α₁ × α₂} (hpq : signedProdRowRel ε₁ ε₂ p q) (hfst : p.1 = q.1)
    (heven : ε₁ p.1 = 0) : superRowRel ε₂ p.2 q.2 := by
  rcases hpq with hlt | ⟨rfl, hpar⟩
  · rcases hlt with h | ⟨_, ⟨_, h⟩ | ⟨ho, _⟩⟩
    · exact absurd h (not_lt_of_ge hfst.symm.le)
    · exact Or.inl h
    · exact absurd heven ho
  · refine Or.inr ⟨rfl, ?_⟩
    simp only [signedProdParity, heven, zero_add] at hpar
    exact hpar

/-- When first coordinates are equal and odd (`ε₁ x = 1`), `signedProdRowRel` reduces to
`superColRel ε₂ q.2 p.2` (reversed). -/
theorem superColRel_snd_swap_of_signedProdRowRel_of_eq_one {ε₁ : α₁ → ZMod 2} {ε₂ : α₂ → ZMod 2}
    {p q : α₁ × α₂} (hpq : signedProdRowRel ε₁ ε₂ p q) (hfst : p.1 = q.1)
    (hodd : ε₁ p.1 = 1) : superColRel ε₂ q.2 p.2 := by
  rcases hpq with hlt | ⟨rfl, hpar⟩
  · rcases hlt with h | ⟨_, ⟨he, _⟩ | ⟨_, h⟩⟩
    · exact absurd h (not_lt_of_ge hfst.symm.le)
    · exact absurd (hodd.symm.trans he) (by decide)
    · exact Or.inl h
  · refine Or.inr ⟨rfl, ?_⟩
    simp only [signedProdParity, hodd] at hpar
    rcases zmod2_eq_zero_or_one (ε₂ p.2) with h | h
    · rw [h] at hpar
      exact absurd hpar (by decide)
    · exact h

/-- A list of couples `w : List (α₁ × α₂)` is a *signed two-rowed array* when consecutive (and hence
all ordered) pairs satisfy `signedProdRowRel ε₁ ε₂`. -/
def IsSignedTwoRowed (ε₁ : α₁ → ZMod 2) (ε₂ : α₂ → ZMod 2) (w : List (α₁ × α₂)) : Prop :=
  w.Pairwise (signedProdRowRel ε₁ ε₂)

theorem isSignedTwoRowed_def (ε₁ : α₁ → ZMod 2) (ε₂ : α₂ → ZMod 2) (w : List (α₁ × α₂)) :
    IsSignedTwoRowed ε₁ ε₂ w ↔ w.Pairwise (signedProdRowRel ε₁ ε₂) :=
  Iff.rfl

instance instDecidableIsSignedTwoRowed (ε₁ : α₁ → ZMod 2) (ε₂ : α₂ → ZMod 2)
    (w : List (α₁ × α₂)) : Decidable (IsSignedTwoRowed ε₁ ε₂ w) :=
  inferInstanceAs (Decidable (w.Pairwise (signedProdRowRel ε₁ ε₂)))

@[simp]
theorem isSignedTwoRowed_nil (ε₁ : α₁ → ZMod 2) (ε₂ : α₂ → ZMod 2) :
    IsSignedTwoRowed ε₁ ε₂ ([] : List (α₁ × α₂)) :=
  List.Pairwise.nil

/-- Sublists (and in particular taking prefixes, dropping suffixes, or filtering) preserve
`IsSignedTwoRowed`. -/
theorem IsSignedTwoRowed.sublist {ε₁ : α₁ → ZMod 2} {ε₂ : α₂ → ZMod 2} {u w : List (α₁ × α₂)}
    (hu : u.Sublist w) (hw : IsSignedTwoRowed ε₁ ε₂ w) : IsSignedTwoRowed ε₁ ε₂ u :=
  List.Pairwise.sublist hu hw

/-- The first row of a signed two-rowed array is weakly increasing. -/
theorem IsSignedTwoRowed.pairwise_fst_le {ε₁ : α₁ → ZMod 2} {ε₂ : α₂ → ZMod 2}
    {w : List (α₁ × α₂)} (hw : IsSignedTwoRowed ε₁ ε₂ w) : (w.map Prod.fst).SortedLE := by
  rw [List.sortedLE_iff_pairwise, List.pairwise_map]
  exact hw.imp fun h ↦ h.fst_le

/-- A chain-adjacent check suffices to verify `IsSignedTwoRowed` by transitivity. -/
theorem isSignedTwoRowed_of_chain {ε₁ : α₁ → ZMod 2} {ε₂ : α₂ → ZMod 2} (w : List (α₁ × α₂))
    (h : ∀ (i : ℕ) (hi : i + 1 < w.length), signedProdRowRel ε₁ ε₂ w[i] w[i + 1]) :
    IsSignedTwoRowed ε₁ ε₂ w := by
  rw [isSignedTwoRowed_def, List.pairwise_iff_getElem]
  intro i j _ hj hij
  induction j generalizing i with
  | zero => omega
  | succ j ih =>
    rcases (Nat.lt_succ_iff.mp hij).lt_or_eq with hij' | rfl
    · exact (ih (i := i) (Nat.lt_trans hij' (Nat.lt_of_succ_lt hj))
        (Nat.lt_of_succ_lt hj) hij').trans (h j hj)
    · exact h i hj

private theorem signedPairLE_total (ε₁ : α₁ → ZMod 2) (p q : α₁ × α₂) :
    (decide (signedProdLT ε₁ p q ∨ p = q) || decide (signedProdLT ε₁ q p ∨ q = p)) = true := by
  rw [Bool.or_eq_true]
  simp only [decide_eq_true_eq]
  rcases signedProdLT_trichotomy ε₁ p q with h | h | h
  · exact Or.inl (Or.inl h)
  · exact Or.inl (Or.inr h)
  · exact Or.inr (Or.inl h)

private theorem signedPairLE_trans (ε₁ : α₁ → ZMod 2) {p q r : α₁ × α₂}
    (hpq : decide (signedProdLT ε₁ p q ∨ p = q) = true)
    (hqr : decide (signedProdLT ε₁ q r ∨ q = r) = true) :
    decide (signedProdLT ε₁ p r ∨ p = r) = true := by
  simp only [decide_eq_true_eq] at hpq hqr ⊢
  rcases hpq with h1 | rfl
  · rcases hqr with h2 | rfl
    · exact Or.inl (signedProdLT_trans h1 h2)
    · exact Or.inl h1
  · exact hqr

/-- Sort a list of couples in `α₁ × α₂` with respect to the signed product total order `≤`. -/
def sortSignedPairs (ε₁ : α₁ → ZMod 2) (w : List (α₁ × α₂)) : List (α₁ × α₂) :=
  w.mergeSort (fun p q ↦ decide (signedProdLT ε₁ p q ∨ p = q))

@[simp]
theorem sortSignedPairs_nil (ε₁ : α₁ → ZMod 2) :
    sortSignedPairs (α₂ := α₂) ε₁ [] = [] := by
  simp [sortSignedPairs]

/-- `sortSignedPairs ε₁ w` is a permutation of `w`. -/
theorem sortSignedPairs_perm (ε₁ : α₁ → ZMod 2) (w : List (α₁ × α₂)) :
    (sortSignedPairs ε₁ w).Perm w :=
  List.mergeSort_perm w _

@[simp]
theorem length_sortSignedPairs (ε₁ : α₁ → ZMod 2) (w : List (α₁ × α₂)) :
    (sortSignedPairs ε₁ w).length = w.length :=
  (sortSignedPairs_perm ε₁ w).length_eq

/-- `sortSignedPairs ε₁ w` is sorted under `signedProdLT ε₁ p q ∨ p = q`. -/
theorem pairwise_sortSignedPairs (ε₁ : α₁ → ZMod 2) (w : List (α₁ × α₂)) :
    (sortSignedPairs ε₁ w).Pairwise (fun p q ↦ signedProdLT ε₁ p q ∨ p = q) := by
  have h := List.pairwise_mergeSort
    (le := fun p q : α₁ × α₂ ↦ decide (signedProdLT ε₁ p q ∨ p = q))
    (fun _ _ _ hab hbc ↦ signedPairLE_trans ε₁ hab hbc)
    (signedPairLE_total ε₁) w
  simpa [sortSignedPairs] using h

private theorem two_le_count_of_getElem_eq {β : Type*} [BEq β] [LawfulBEq β]
    (L : List β) {i j : ℕ} (hi : i < L.length) (hj : j < L.length)
    (hij : i < j) (hval : L[i] = L[j]) : 2 ≤ L.count L[i] := by
  induction L generalizing i j with
  | nil => simp at hi
  | cons x L ih =>
    rcases i with _ | i
    · rcases j with _ | j
      · omega
      · simp only [List.getElem_cons_zero, List.getElem_cons_succ] at hval
        have hm : x ∈ L := hval ▸ List.getElem_mem (Nat.succ_lt_succ_iff.mp hj)
        have hc : 1 ≤ L.count x := List.count_pos_iff.mpr hm
        simp only [List.getElem_cons_zero, List.count_cons_self]
        omega
    · rcases j with _ | j
      · omega
      · have hL := ih (Nat.succ_lt_succ_iff.mp hi) (Nat.succ_lt_succ_iff.mp hj)
          (Nat.succ_lt_succ_iff.mp hij) hval
        simp only [List.getElem_cons_succ, List.count_cons] at hL ⊢
        omega

/-- Sorting a list of couples yields a `IsSignedTwoRowed` array whenever every repeated couple has
even product parity `ε₁ p.1 + ε₂ p.2 = 0`. -/
theorem isSignedTwoRowed_sortSignedPairs {ε₁ : α₁ → ZMod 2} {ε₂ : α₂ → ZMod 2}
    {w : List (α₁ × α₂)}
    (hodd : ∀ p ∈ w, signedProdParity ε₁ ε₂ p = 1 → w.count p ≤ 1) :
    IsSignedTwoRowed ε₁ ε₂ (sortSignedPairs ε₁ w) := by
  rw [isSignedTwoRowed_def, List.pairwise_iff_getElem]
  have hp := List.pairwise_iff_getElem.mp (pairwise_sortSignedPairs ε₁ w)
  intro i j hi hj hij
  rcases hp (i := i) (j := j) hi hj hij with hlt | heq
  · exact Or.inl hlt
  · refine Or.inr ⟨heq, ?_⟩
    by_contra hne
    have hpar : signedProdParity ε₁ ε₂ (sortSignedPairs ε₁ w)[i] = 1 :=
      zmod2_ne_zero_iff.mp hne
    have hcnt : (sortSignedPairs ε₁ w).count (sortSignedPairs ε₁ w)[i] ≤ 1 := by
      rw [(sortSignedPairs_perm ε₁ w).count_eq]
      exact hodd _ ((sortSignedPairs_perm ε₁ w).mem_iff.mp (List.getElem_mem hi)) hpar
    have h2 : 2 ≤ (sortSignedPairs ε₁ w).count (sortSignedPairs ε₁ w)[i] :=
      two_le_count_of_getElem_eq _ hi hj hij heq
    omega

/-- Any `IsSignedTwoRowed` list is already uniquely determined by its underlying multiset (`Perm`):
two permutations satisfy `IsSignedTwoRowed` iff they are equal. -/
theorem eq_of_isSignedTwoRowed_of_perm {ε₁ : α₁ → ZMod 2} {ε₂ : α₂ → ZMod 2}
    {u v : List (α₁ × α₂)} (hperm : u.Perm v)
    (hu : IsSignedTwoRowed ε₁ ε₂ u) (hv : IsSignedTwoRowed ε₁ ε₂ v) : u = v := by
  refine List.Perm.eq_of_pairwise ?_ hu hv hperm
  intro a _ b _ hab hba
  rcases hab with hab | ⟨rfl, _⟩
  · rcases hba with hba | ⟨rfl, _⟩
    · exact absurd hba (signedProdLT_asymm hab)
    · rfl
  · rfl

/-- The *inverse* $w^{\mathrm{inv}}$ of a signed two-rowed array `w` swaps every couple `(x, y)` to
`(y, x)` and sorts the resulting list into a signed two-rowed array on `α₂ × α₁`. -/
def signedTwoRowInv (ε₂ : α₂ → ZMod 2) (w : List (α₁ × α₂)) : List (α₂ × α₁) :=
  sortSignedPairs ε₂ (w.map Prod.swap)

/-- Explicit unfolding of `SuperPlactic.signedTwoRowInv`. -/
theorem signedTwoRowInv_def (ε₂ : α₂ → ZMod 2) (w : List (α₁ × α₂)) :
    signedTwoRowInv ε₂ w = sortSignedPairs ε₂ (w.map Prod.swap) :=
  rfl

@[simp]
theorem length_signedTwoRowInv (ε₂ : α₂ → ZMod 2) (w : List (α₁ × α₂)) :
    (signedTwoRowInv ε₂ w).length = w.length := by
  simp [signedTwoRowInv]

@[simp]
theorem signedTwoRowInv_nil (ε₂ : α₂ → ZMod 2) :
    signedTwoRowInv ε₂ ([] : List (α₁ × α₂)) = [] := by
  simp [signedTwoRowInv]

/-- `signedTwoRowInv ε₂ w` is a permutation of `w.map Prod.swap`. -/
theorem signedTwoRowInv_perm (ε₂ : α₂ → ZMod 2) (w : List (α₁ × α₂)) :
    (signedTwoRowInv ε₂ w).Perm (w.map Prod.swap) :=
  sortSignedPairs_perm ε₂ (w.map Prod.swap)

private theorem count_map_swap (w : List (α₁ × α₂)) (q : α₂ × α₁) :
    (w.map Prod.swap).count q = w.count q.swap := by
  induction w with
  | nil => simp
  | cons p w ih =>
    have hsw : (p.swap == q) = (p == q.swap) := by
      rw [Bool.eq_iff_iff, beq_iff_eq, beq_iff_eq]
      rcases p with ⟨a, b⟩
      rcases q with ⟨c, d⟩
      simp only [Prod.swap, Prod.mk.injEq]
      tauto
    simp [List.count_cons, ih, hsw]

private theorem exists_lt_getElem_eq_of_two_le_count (w : List (α₁ × α₂)) (a : α₁ × α₂)
    (h : 2 ≤ w.count a) :
    ∃ (i j : ℕ) (_hi : i < w.length) (hj : j < w.length),
      i < j ∧ w[i] = a ∧ w[j] = a := by
  induction w with
  | nil => simp at h
  | cons x w ih =>
    by_cases hxa : x = a
    · subst hxa
      rw [List.count_cons_self] at h
      have hc : 0 < w.count x := by omega
      obtain ⟨j, hj, hLj⟩ := List.mem_iff_getElem.mp (List.count_pos_iff.mp hc)
      exact ⟨0, j + 1, Nat.zero_lt_succ _, Nat.succ_lt_succ hj, Nat.zero_lt_succ _, rfl, hLj⟩
    · rw [List.count_cons_of_ne (by simpa [beq_iff_eq] using hxa)] at h
      obtain ⟨i, j, hi, hj, hij, hwi, hwj⟩ := ih h
      exact ⟨i + 1, j + 1, Nat.succ_lt_succ hi, Nat.succ_lt_succ hj,
        Nat.succ_lt_succ hij, hwi, hwj⟩

/-- The inverse of a valid signed two-rowed array is again a valid signed two-rowed array. -/
theorem isSignedTwoRowed_signedTwoRowInv {ε₁ : α₁ → ZMod 2} {ε₂ : α₂ → ZMod 2}
    {w : List (α₁ × α₂)} (hw : IsSignedTwoRowed ε₁ ε₂ w) :
    IsSignedTwoRowed ε₂ ε₁ (signedTwoRowInv ε₂ w) := by
  refine isSignedTwoRowed_sortSignedPairs (ε₁ := ε₂) (ε₂ := ε₁) fun q hq hpar ↦ ?_
  have hmem : q.swap ∈ w := by
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hq
    simpa using hp
  have hpar' : signedProdParity ε₁ ε₂ q.swap = 1 := by
    simpa [signedProdParity, add_comm] using hpar
  rw [count_map_swap]
  by_contra! hgt
  rw [isSignedTwoRowed_def, List.pairwise_iff_getElem] at hw
  obtain ⟨i, j, hi, hj, hij, hwi, hwj⟩ := exists_lt_getElem_eq_of_two_le_count w q.swap (by omega)
  have hrel := hw (i := i) (j := j) hi hj hij
  rw [hwi, hwj, signedProdRowRel_refl_iff, hpar'] at hrel
  exact (by decide : (1 : ZMod 2) ≠ 0) hrel

/-- `signedTwoRowInv` is an involution on valid signed two-rowed arrays. -/
@[simp]
theorem signedTwoRowInv_signedTwoRowInv {ε₁ : α₁ → ZMod 2} {ε₂ : α₂ → ZMod 2}
    {w : List (α₁ × α₂)} (hw : IsSignedTwoRowed ε₁ ε₂ w) :
    signedTwoRowInv ε₁ (signedTwoRowInv ε₂ w) = w := by
  refine eq_of_isSignedTwoRowed_of_perm ?_
    (isSignedTwoRowed_signedTwoRowInv (isSignedTwoRowed_signedTwoRowInv hw)) hw
  refine (signedTwoRowInv_perm ε₁ _).trans ?_
  have h1 := (signedTwoRowInv_perm ε₂ w).map Prod.swap
  simpa [List.map_map, Function.comp_def] using h1

end SignedTwoRowedOrder

end SuperPlactic
