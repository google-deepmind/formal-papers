/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Combinatorics.Additive.RainbowSchur.Basic
public import Mathlib.Algebra.Group.Prod
public import Mathlib.Data.Finset.Prod
public import Mathlib.Data.Set.Pairwise.Basic

/-!
# 2D Grid Rainbow Schur Numbers

This module develops additive rainbow Schur theory on two-dimensional integer grids
`Finset.gridBox m n = {1, ..., m} × {1, ..., n}` under componentwise addition:

1. **Grid boxes and diagonal decomposition**: decomposes `{1, ..., m} × {1, ..., n}` into
   `m + n - 1` pairwise disjoint diagonals `D_k = Finset.gridDiag m n k` parallel to the main
   diagonal `D_m = {(i, i) : 1 ≤ i ≤ min m n}`.
2. **Landing Lemma**: tracks diagonal indices under componentwise sums and differences, showing
   that differences of distinct points on the same diagonal lie on `D_m`.
3. **Main-diagonal logarithmic bounds and off-diagonal color excess**: transports 1D logarithmic
   palette bounds along `i ↦ (i, i)` to `D_m` and proves that every diagonal `D_x` contributes at
   most one color outside `c(D_m)`, yielding `rb(G_{m, n}) ≤ m + n + Nat.log 2 m` for
   `1 ≤ m ≤ n`.
4. **Lower bound coloring and exact grid formulas**: constructs the explicit rainbow-free
   `(m + n)`-coloring `Nat.gridLowerColoring m n` for `2 ≤ m, n` and evaluates
   `rb({1, ..., m} × {1, ..., n})` exactly for `m ∈ {1, 2, 3}`.

## Main definitions

- `Finset.gridBox`: the two-dimensional integer grid `{1, ..., m} × {1, ..., n}` in `ℕ × ℕ`.
- `Finset.gridDiag`: the `k`-th diagonal `{(i, j) ∈ gridBox m n : i + k = m + j}`.
- `Nat.gridLowerColoring`: explicit rainbow-free `(m + n)`-coloring of `Finset.gridBox m n`.

## Main results

- `Finset.gridBox_def`, `Finset.mem_gridBox_iff`, `Finset.card_gridBox`,
  `Finset.add_mem_gridBox_iff`: definition, membership, cardinality, and sum characterization for
  `Finset.gridBox`.
- `Finset.gridDiag_def`, `Finset.mem_gridDiag_iff`, `Finset.mem_gridDiag_main_iff`,
  `Finset.gridDiag_one_eq`, `Finset.gridDiag_top_eq`, `Finset.gridDiag_eq_empty_of_zero`,
  `Finset.gridDiag_eq_empty_of_le`, `Finset.mem_gridDiag_of_mem_gridBox`, `Finset.gridDiag_inj`,
  `Finset.biUnion_gridDiag_eq_gridBox`, `Finset.pairwiseDisjoint_gridDiag`: diagonal partition and
  disjointness on `Finset.gridBox m n`.
- `Finset.gridDiag_add_mem`, `Finset.gridDiag_sub_mem`,
  `Finset.exists_add_mainDiag_of_mem_gridDiag`: Landing Lemma for sums and differences.
- `Finset.isRainbowAddFree_mainDiag`, `Finset.image_gridDiag_main_eq`,
  `Finset.card_image_gridDiag_main_le_log_add_one`,
  `Finset.card_image_gridDiag_main_le_logb_add_one`,
  `Finset.two_pow_sub_two_mul_second_le_of_grid`,
  `Finset.card_image_gridDiag_main_le_logb_add_two`: logarithmic palette bounds along the main
  diagonal.
- `Finset.card_image_gridDiag_sdiff_main_le_one`, `Finset.card_image_gridBox_sdiff_main_le`,
  `Finset.card_image_gridBox_le`: off-diagonal color-excess and total palette upper bounds.
- `Nat.gridLowerColoring_def`, `Nat.gridLowerColoring_of_lt_of_lt`,
  `Nat.gridLowerColoring_of_lt_of_le`, `Nat.gridLowerColoring_of_le`,
  `Nat.isExactColoring_gridLowerColoring`, `Nat.isRainbowAddFree_gridLowerColoring`,
  `Nat.rainbowSchurNumber_gridBox_le`, `Nat.le_rainbowSchurNumber_gridBox`,
  `Nat.rainbowSchurNumber_gridBox_one`, `Nat.rainbowSchurNumber_gridBox_two`,
  `Nat.rainbowSchurNumber_gridBox_three`: lower bound coloring and grid rainbow Schur numbers.

## References

- J. Nešetřil and V. Rödl, *Mathematics of Ramsey Theory*, Springer, 1990,
  doi:10.1007/978-3-642-72905-8.
- T. Tao and V. H. Vu, *Additive Combinatorics*, Cambridge Studies in Advanced Mathematics 105,
  Cambridge University Press, 2006, doi:10.1017/cbo9780511755149.
- V. Jungić, J. Licht, M. Mahdian, J. Nešetřil, and R. Radoičić, *Rainbow Arithmetic Progressions
  and Anti-Ramsey Results*, Combin. Probab. Comput. 12 (2003), no. 5–6, 599–620,
  doi:10.1017/s096354830300587x.
- B. Llano and A. Montejano, *Rainbow-free colorings for x+y=cz in Zp*, Discrete Math. 312 (2011),
  no. 17, 2566–2573, doi:10.1016/j.disc.2011.09.005.
- A. Montejano and O. Serra, *Rainbow-free 3-colorings of Abelian Groups*, Electron. J. Combin. 19
  (2012), no. 1, doi:10.37236/2054.
* Kean Fallon, Ethan Manhart, Joe Miller, Hunter Rehm, Nathan Warnberg, et al., *Rainbow numbers
  of $[m] \times [n]$ for $x_1 + x_2 = x_3$*, arXiv:2301.10349 (2023) (source licensed under CC
  BY 4.0).

## Tags

rainbow Schur number, grid, diagonal decomposition, additive combinatorics, anti-Ramsey
-/

public section

namespace Finset

section GridBox

/-- The two-dimensional integer grid `{1, ..., m} × {1, ..., n}` in `ℕ × ℕ`. -/
@[expose] def gridBox (m n : ℕ) : Finset (ℕ × ℕ) :=
  Finset.Icc 1 m ×ˢ Finset.Icc 1 n

/-- Definitional equality for `Finset.gridBox`. -/
theorem gridBox_def (m n : ℕ) :
    gridBox m n = Finset.Icc 1 m ×ˢ Finset.Icc 1 n :=
  rfl

/-- Membership characterization for `Finset.gridBox`. -/
@[simp, grind =]
theorem mem_gridBox_iff {m n : ℕ} {p : ℕ × ℕ} :
    p ∈ gridBox m n ↔ 1 ≤ p.1 ∧ p.1 ≤ m ∧ 1 ≤ p.2 ∧ p.2 ≤ n := by
  rw [gridBox_def, mem_product, mem_Icc, mem_Icc, and_assoc]

/-- Cardinality of the two-dimensional integer grid `Finset.gridBox m n`. -/
theorem card_gridBox (m n : ℕ) : (gridBox m n).card = m * n := by
  rw [gridBox_def, card_product, Nat.card_Icc, Nat.card_Icc, Nat.add_sub_cancel,
    Nat.add_sub_cancel]

/-- Membership characterization for a componentwise sum in `Finset.gridBox`. -/
theorem add_mem_gridBox_iff {m n : ℕ} {α β : ℕ × ℕ} :
    α + β ∈ gridBox m n ↔
      1 ≤ α.1 + β.1 ∧ α.1 + β.1 ≤ m ∧ 1 ≤ α.2 + β.2 ∧ α.2 + β.2 ≤ n :=
  mem_gridBox_iff

end GridBox

section GridDiag

/-- The `k`-th diagonal of `Finset.gridBox m n`, consisting of points `(i, j)` with
`i + k = m + j`. -/
@[expose] def gridDiag (m n k : ℕ) : Finset (ℕ × ℕ) :=
  (gridBox m n).filter fun p ↦ p.1 + k = m + p.2

/-- Definitional equality for `Finset.gridDiag`. -/
theorem gridDiag_def (m n k : ℕ) :
    gridDiag m n k = (gridBox m n).filter fun p ↦ p.1 + k = m + p.2 :=
  rfl

/-- Membership characterization for `Finset.gridDiag`. -/
@[simp, grind =]
theorem mem_gridDiag_iff {m n k : ℕ} {p : ℕ × ℕ} :
    p ∈ gridDiag m n k ↔ p ∈ gridBox m n ∧ p.1 + k = m + p.2 :=
  mem_filter

/-- When `m ≤ n`, the main diagonal `Finset.gridDiag m n m` consists of `(i, i)` for
`1 ≤ i ≤ m`. -/
theorem mem_gridDiag_main_iff {m n : ℕ} (hmn : m ≤ n) {p : ℕ × ℕ} :
    p ∈ gridDiag m n m ↔ ∃ i ∈ Finset.Icc 1 m, p = (i, i) := by
  rw [mem_gridDiag_iff, mem_gridBox_iff]
  constructor
  · rintro ⟨⟨hp1, hpm, _, _⟩, hdiag⟩
    refine ⟨p.1, mem_Icc.mpr ⟨hp1, hpm⟩, Prod.ext rfl (by omega)⟩
  · rintro ⟨i, hi, rfl⟩
    rw [mem_Icc] at hi
    exact ⟨⟨hi.1, hi.2, hi.1, hi.2.trans hmn⟩, Nat.add_comm i m⟩

/-- For `1 ≤ m` and `1 ≤ n`, the bottom-left diagonal `Finset.gridDiag m n 1` is `{(m, 1)}`. -/
theorem gridDiag_one_eq {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n) :
    gridDiag m n 1 = {(m, 1)} := by
  ext ⟨i, j⟩
  rw [mem_gridDiag_iff, mem_gridBox_iff, mem_singleton, Prod.ext_iff]
  omega

/-- For `1 ≤ m` and `1 ≤ n`, the top-right diagonal `Finset.gridDiag m n (m + n - 1)` is
`{(1, n)}`. -/
theorem gridDiag_top_eq {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n) :
    gridDiag m n (m + n - 1) = {(1, n)} := by
  ext ⟨i, j⟩
  rw [mem_gridDiag_iff, mem_gridBox_iff, mem_singleton, Prod.ext_iff]
  omega

/-- The `0`-th diagonal `Finset.gridDiag m n 0` is empty. -/
theorem gridDiag_eq_empty_of_zero (m n : ℕ) : gridDiag m n 0 = ∅ := by
  ext ⟨i, j⟩
  simp only [mem_gridDiag_iff, mem_gridBox_iff, notMem_empty, iff_false]
  omega

/-- Any diagonal `Finset.gridDiag m n k` with `m + n ≤ k` is empty. -/
theorem gridDiag_eq_empty_of_le {m n k : ℕ} (hk : m + n ≤ k) :
    gridDiag m n k = ∅ := by
  ext ⟨i, j⟩
  simp only [mem_gridDiag_iff, mem_gridBox_iff, notMem_empty, iff_false]
  omega

/-- Every point `p ∈ Finset.gridBox m n` belongs to `Finset.gridDiag m n (m + p.2 - p.1)` with
`m + p.2 - p.1 ∈ Finset.Icc 1 (m + n - 1)`. -/
theorem mem_gridDiag_of_mem_gridBox {m n : ℕ} {p : ℕ × ℕ} (hp : p ∈ gridBox m n) :
    m + p.2 - p.1 ∈ Finset.Icc 1 (m + n - 1) ∧ p ∈ gridDiag m n (m + p.2 - p.1) := by
  rw [mem_gridBox_iff] at hp
  rw [mem_Icc, mem_gridDiag_iff, mem_gridBox_iff]
  omega

/-- Diagonal indices are uniquely determined by any point in `Finset.gridDiag`. -/
theorem gridDiag_inj {m n a b : ℕ} {p : ℕ × ℕ}
    (ha : p ∈ gridDiag m n a) (hb : p ∈ gridDiag m n b) : a = b := by
  rw [mem_gridDiag_iff] at ha hb
  omega

/-- `Finset.gridBox m n` is the union of `Finset.gridDiag m n k` over
`k ∈ Finset.Icc 1 (m + n - 1)`. -/
theorem biUnion_gridDiag_eq_gridBox (m n : ℕ) :
    (Finset.Icc 1 (m + n - 1)).biUnion (gridDiag m n) = gridBox m n := by
  ext p
  rw [mem_biUnion]
  constructor
  · rintro ⟨k, _, hk⟩
    exact (mem_gridDiag_iff.mp hk).1
  · intro hp
    exact ⟨m + p.2 - p.1, mem_gridDiag_of_mem_gridBox hp⟩

/-- Distinct diagonal indices give disjoint diagonals in `Finset.gridBox m n`. -/
theorem pairwiseDisjoint_gridDiag (m n : ℕ) :
    (Set.univ : Set ℕ).PairwiseDisjoint (gridDiag m n) := by
  intro a _ b _ hab
  change Disjoint (gridDiag m n a) (gridDiag m n b)
  rw [Finset.disjoint_left]
  intro p ha hb
  exact hab (gridDiag_inj ha hb)

end GridDiag

section LandingLemma

/-- **Landing Lemma for sums**: if `α ∈ gridDiag m n a` and `β ∈ gridDiag m n b` satisfy
`α + β ∈ gridBox m n`, then `m < a + b` and `α + β ∈ gridDiag m n (a + b - m)`. -/
theorem gridDiag_add_mem {m n a b : ℕ} {α β : ℕ × ℕ}
    (hα : α ∈ gridDiag m n a) (hβ : β ∈ gridDiag m n b) (hsum : α + β ∈ gridBox m n) :
    m < a + b ∧ α + β ∈ gridDiag m n (a + b - m) := by
  rw [mem_gridDiag_iff, mem_gridBox_iff] at hα hβ
  rw [mem_gridBox_iff] at hsum
  rw [mem_gridDiag_iff, mem_gridBox_iff]
  simp only [Prod.fst_add, Prod.snd_add] at hsum ⊢
  exact ⟨by omega, hsum, by omega⟩

/-- **Landing Lemma for differences**: if `α ∈ gridDiag m n a` and `β ∈ gridDiag m n b` satisfy
`β.1 < α.1` and `β.2 < α.2`, then `(α.1 - β.1, α.2 - β.2) ∈ gridBox m n`, `b < a + m`, and
`(α.1 - β.1, α.2 - β.2) ∈ gridDiag m n (a + m - b)`. -/
theorem gridDiag_sub_mem {m n a b : ℕ} {α β : ℕ × ℕ}
    (hα : α ∈ gridDiag m n a) (hβ : β ∈ gridDiag m n b)
    (h1 : β.1 < α.1) (h2 : β.2 < α.2) :
    (α.1 - β.1, α.2 - β.2) ∈ gridBox m n ∧ b < a + m ∧
      (α.1 - β.1, α.2 - β.2) ∈ gridDiag m n (a + m - b) := by
  rw [mem_gridDiag_iff, mem_gridBox_iff] at hα hβ
  rw [mem_gridDiag_iff, mem_gridBox_iff]
  exact ⟨⟨by omega, by omega, by omega, by omega⟩, by omega,
    ⟨by omega, by omega, by omega, by omega⟩, by omega⟩

/-- Two points `α, β ∈ gridDiag m n k` with `α.1 < β.1` differ by `(d, d)` for some
`d ∈ Finset.Icc 1 m`. -/
theorem exists_add_mainDiag_of_mem_gridDiag {m n k : ℕ} {α β : ℕ × ℕ}
    (hα : α ∈ gridDiag m n k) (hβ : β ∈ gridDiag m n k) (h1 : α.1 < β.1) :
    ∃ d ∈ Finset.Icc 1 m, α + (d, d) = β := by
  rw [mem_gridDiag_iff, mem_gridBox_iff] at hα hβ
  refine ⟨β.1 - α.1, mem_Icc.mpr ⟨by omega, by omega⟩, Prod.ext ?_ ?_⟩
  · simp only [Prod.fst_add]
    omega
  · simp only [Prod.snd_add]
    omega

end LandingLemma

section MainDiagBounds

/-- Pulling back a rainbow-free coloring of `Finset.gridBox m n` (`m ≤ n`) along `i ↦ (i, i)`
yields a rainbow-free coloring of `Finset.Icc 1 m`. -/
theorem isRainbowAddFree_mainDiag {β : Type*} {m n : ℕ} {c : ℕ × ℕ → β}
    (hfree : (gridBox m n).IsRainbowAddFree c) (hmn : m ≤ n) :
    (Finset.Icc 1 m).IsRainbowAddFree (fun i ↦ c (i, i)) := by
  let f : ℕ →+ ℕ × ℕ :=
    { toFun := fun i ↦ (i, i)
      map_zero' := rfl
      map_add' := fun _ _ ↦ rfl }
  refine hfree.of_addHom f fun i hi ↦ ?_
  rw [mem_Icc] at hi
  rw [mem_gridBox_iff]
  exact ⟨hi.1, hi.2, hi.1, hi.2.trans hmn⟩

/-- When `m ≤ n`, the color image of the main diagonal `Finset.gridDiag m n m` under `c` equals
the color image of `Finset.Icc 1 m` under `fun i ↦ c (i, i)`. -/
theorem image_gridDiag_main_eq {β : Type*} [DecidableEq β] {m n : ℕ}
    (c : ℕ × ℕ → β) (hmn : m ≤ n) :
    (gridDiag m n m).image c = (Finset.Icc 1 m).image (fun i ↦ c (i, i)) := by
  ext b
  simp only [mem_image, mem_gridDiag_main_iff hmn]
  constructor
  · rintro ⟨p, ⟨i, hi, rfl⟩, rfl⟩
    exact ⟨i, hi, rfl⟩
  · rintro ⟨i, hi, rfl⟩
    exact ⟨(i, i), ⟨i, hi, rfl⟩, rfl⟩

/-- Main-diagonal logarithmic color bound: for `m ≤ n` and any rainbow-free coloring `c`
of `Finset.gridBox m n`, `((gridDiag m n m).image c).card ≤ Nat.log 2 m + 1`. -/
theorem card_image_gridDiag_main_le_log_add_one {β : Type*} [DecidableEq β] {m n : ℕ}
    {c : ℕ × ℕ → β} (hmn : m ≤ n) (hfree : (gridBox m n).IsRainbowAddFree c) :
    ((gridDiag m n m).image c).card ≤ Nat.log 2 m + 1 := by
  rw [image_gridDiag_main_eq c hmn]
  exact Nat.card_image_Icc_le_log_add_one (isRainbowAddFree_mainDiag hfree hmn)

/-- Floor-logarithm main-diagonal color bound: for `m ≤ n` and any rainbow-free coloring
`c` of `Finset.gridBox m n`, `(((gridDiag m n m).image c).card : ℝ) ≤ ⌊Real.logb 2 m + 1⌋`. -/
theorem card_image_gridDiag_main_le_logb_add_one {β : Type*} [DecidableEq β] {m n : ℕ}
    {c : ℕ × ℕ → β} (hmn : m ≤ n) (hfree : (gridBox m n).IsRainbowAddFree c) :
    (((gridDiag m n m).image c).card : ℝ) ≤ ⌊Real.logb 2 m + 1⌋ := by
  rw [image_gridDiag_main_eq c hmn]
  exact Nat.card_image_Icc_le_logb_add_one (isRainbowAddFree_mainDiag hfree hmn)

/-- Exponential growth bound with the second main-diagonal first-appearance index: when `m ≤ n`,
`c` is rainbow-free on `Finset.gridBox m n`, and `2 ≤ ((gridDiag m n m).image c).card`,
we have
`2 ^ (((gridDiag m n m).image c).card - 2) * Nat.firstColorIndex (fun i ↦ c (i, i)) m 1 ≤ m`. -/
theorem two_pow_sub_two_mul_second_le_of_grid {β : Type*} [DecidableEq β] {m n : ℕ}
    {c : ℕ × ℕ → β} (hmn : m ≤ n) (hfree : (gridBox m n).IsRainbowAddFree c)
    (h2 : 2 ≤ ((gridDiag m n m).image c).card) :
    2 ^ (((gridDiag m n m).image c).card - 2) *
      Nat.firstColorIndex (fun i ↦ c (i, i)) m 1 ≤ m := by
  rw [image_gridDiag_main_eq c hmn] at h2 ⊢
  exact Nat.two_pow_sub_two_mul_firstColorIndex_one_le (isRainbowAddFree_mainDiag hfree hmn) h2

/-- Refined real-logarithmic main-diagonal color bound using the second first-appearance index
along the main diagonal. -/
theorem card_image_gridDiag_main_le_logb_add_two {β : Type*} [DecidableEq β] {m n : ℕ}
    {c : ℕ × ℕ → β} (hmn : m ≤ n) (hfree : (gridBox m n).IsRainbowAddFree c)
    (h2 : 2 ≤ ((gridDiag m n m).image c).card) :
    (((gridDiag m n m).image c).card : ℝ) ≤
      Real.logb 2 ((m : ℝ) / (Nat.firstColorIndex (fun i ↦ c (i, i)) m 1 : ℝ)) + 2 := by
  rw [image_gridDiag_main_eq c hmn] at h2 ⊢
  exact Nat.card_image_Icc_le_logb_add_two (isRainbowAddFree_mainDiag hfree hmn) h2

end MainDiagBounds

section OffDiagExcess

private lemma false_of_gridDiag_sdiff_main_lt {β : Type*} [DecidableEq β] {m n x : ℕ}
    {c : ℕ × ℕ → β} (hfree : (gridBox m n).IsRainbowAddFree c) (hmn : m ≤ n)
    {u v : ℕ × ℕ} (hu : u ∈ gridDiag m n x) (hv : v ∈ gridDiag m n x)
    (hu_not : c u ∉ (gridDiag m n m).image c) (hv_not : c v ∉ (gridDiag m n m).image c)
    (huv : c u ≠ c v) (huv1 : u.1 < v.1) : False := by
  obtain ⟨d, hd, hudv⟩ := exists_add_mainDiag_of_mem_gridDiag hu hv huv1
  have hdd : (d, d) ∈ gridDiag m n m := (mem_gridDiag_main_iff hmn).mpr ⟨d, hd, rfl⟩
  have hdd_img : c (d, d) ∈ (gridDiag m n m).image c := mem_image_of_mem c hdd
  have hc_ud : c u ≠ c (d, d) := fun h ↦ hu_not (h ▸ hdd_img)
  have hc_dv : c (d, d) ≠ c v := fun h ↦ hv_not (h.symm ▸ hdd_img)
  rw [isRainbowAddFree_iff] at hfree
  exact hfree u (mem_gridDiag_iff.mp hu).1 (d, d) (mem_gridDiag_iff.mp hdd).1
    v (mem_gridDiag_iff.mp hv).1 ⟨hudv, hc_ud, huv, hc_dv⟩

/-- **Diagonal color-excess bound**: for `m ≤ n`, any rainbow-free coloring `c` of
`Finset.gridBox m n`, and any `x : ℕ`, the diagonal `Finset.gridDiag m n x` introduces at most
one color not already present on the main diagonal `Finset.gridDiag m n m` (trivially `0` when
`x = m`). -/
theorem card_image_gridDiag_sdiff_main_le_one {β : Type*} [DecidableEq β] {m n x : ℕ}
    {c : ℕ × ℕ → β} (hfree : (gridBox m n).IsRainbowAddFree c) (hmn : m ≤ n) :
    ((gridDiag m n x).image c \ (gridDiag m n m).image c).card ≤ 1 := by
  rw [Finset.card_le_one]
  intro γ₁ hγ₁ γ₂ hγ₂
  rw [mem_sdiff, mem_image] at hγ₁ hγ₂
  obtain ⟨⟨p₁, hp₁, rfl⟩, hp₁_not⟩ := hγ₁
  obtain ⟨⟨p₂, hp₂, rfl⟩, hp₂_not⟩ := hγ₂
  by_contra hne
  have hp₁_diag := mem_gridDiag_iff.mp hp₁
  have hp₂_diag := mem_gridDiag_iff.mp hp₂
  have hp₁_ne : p₁.1 ≠ p₂.1 := by
    intro h1
    have h2 : p₁.2 = p₂.2 := by omega
    exact hne (congrArg c (Prod.ext h1 h2))
  rcases lt_or_gt_of_ne hp₁_ne with hlt | hgt
  · exact false_of_gridDiag_sdiff_main_lt hfree hmn hp₁ hp₂ hp₁_not hp₂_not hne hlt
  · exact false_of_gridDiag_sdiff_main_lt hfree hmn hp₂ hp₁ hp₂_not hp₁_not (Ne.symm hne) hgt

/-- Total off-diagonal color excess: for `1 ≤ m ≤ n` and any rainbow-free coloring `c` of
`Finset.gridBox m n`, at most `m + n - 2` colors appear outside the main diagonal
`Finset.gridDiag m n m`. -/
theorem card_image_gridBox_sdiff_main_le {β : Type*} [DecidableEq β] {m n : ℕ}
    {c : ℕ × ℕ → β} (hfree : (gridBox m n).IsRainbowAddFree c) (hm : 1 ≤ m) (hmn : m ≤ n) :
    ((gridBox m n).image c \ (gridDiag m n m).image c).card ≤ m + n - 2 := by
  let I := (Finset.Icc 1 (m + n - 1)).erase m
  -- Step 1: Cover colors outside `c(D_m)` by off-diagonal differences `c(D_x) \ c(D_m)`.
  have hsub : (gridBox m n).image c \ (gridDiag m n m).image c ⊆
      I.biUnion fun x ↦ (gridDiag m n x).image c \ (gridDiag m n m).image c := by
    intro γ hγ
    rw [mem_sdiff, mem_image] at hγ
    obtain ⟨⟨p, hp, rfl⟩, hp_not⟩ := hγ
    obtain ⟨hx_icc, hp_diag⟩ := mem_gridDiag_of_mem_gridBox hp
    have hxm : m + p.2 - p.1 ≠ m := by
      intro h
      rw [h] at hp_diag
      exact hp_not (mem_image_of_mem c hp_diag)
    exact mem_biUnion.mpr ⟨m + p.2 - p.1, mem_erase.mpr ⟨hxm, hx_icc⟩,
      mem_sdiff.mpr ⟨mem_image_of_mem c hp_diag, hp_not⟩⟩
  -- Step 2: Sum the per-diagonal bound `≤ 1` over the `m + n - 2` indices in `I`.
  have hsum_le : ∑ x ∈ I, ((gridDiag m n x).image c \ (gridDiag m n m).image c).card ≤
      ∑ _x ∈ I, 1 :=
    sum_le_sum fun _ _ ↦ card_image_gridDiag_sdiff_main_le_one hfree hmn
  have hm_mem : m ∈ Finset.Icc 1 (m + n - 1) := mem_Icc.mpr ⟨hm, by omega⟩
  have hcard_I : I.card = m + n - 2 := by
    rw [card_erase_of_mem hm_mem, Nat.card_Icc]
    omega
  calc ((gridBox m n).image c \ (gridDiag m n m).image c).card
      ≤ (I.biUnion fun x ↦ (gridDiag m n x).image c \ (gridDiag m n m).image c).card :=
        card_le_card hsub
    _ ≤ ∑ x ∈ I, ((gridDiag m n x).image c \ (gridDiag m n m).image c).card := card_biUnion_le
    _ ≤ ∑ _x ∈ I, 1 := hsum_le
    _ = m + n - 2 := by rw [sum_const, smul_eq_mul, mul_one, hcard_I]

/-- Total palette bound on `Finset.gridBox m n`: for `1 ≤ m ≤ n` and any rainbow-free coloring
`c` of `Finset.gridBox m n`, `((gridBox m n).image c).card ≤ m + n + Nat.log 2 m - 1`. -/
theorem card_image_gridBox_le {β : Type*} [DecidableEq β] {m n : ℕ} {c : ℕ × ℕ → β}
    (hm : 1 ≤ m) (hmn : m ≤ n) (hfree : (gridBox m n).IsRainbowAddFree c) :
    ((gridBox m n).image c).card ≤ m + n + Nat.log 2 m - 1 := by
  have h1 := card_image_gridBox_sdiff_main_le hfree hm hmn
  have h2 := card_image_gridDiag_main_le_log_add_one hmn hfree
  have h3 : ((gridBox m n).image c).card ≤
      ((gridBox m n).image c \ (gridDiag m n m).image c).card +
        ((gridDiag m n m).image c).card :=
    card_le_card_sdiff_add_card
  omega

end OffDiagExcess

end Finset

namespace Nat

section GridLowerBound

/-- Explicit rainbow-free `(m + n)`-coloring on `Finset.gridBox m n`: assigns color `1` to
`(i, j)` with `i < m` and `j < n`, color `i + 1` when `i < m` and `n ≤ j`, and color `j + m`
when `m ≤ i`. -/
@[expose] def gridLowerColoring (m n : ℕ) (p : ℕ × ℕ) : ℕ :=
  if p.1 < m ∧ p.2 < n then 1
  else if p.1 < m then p.1 + 1
  else p.2 + m

/-- Definitional equality for `Nat.gridLowerColoring`. -/
theorem gridLowerColoring_def (m n : ℕ) (p : ℕ × ℕ) :
    gridLowerColoring m n p =
      if p.1 < m ∧ p.2 < n then 1
      else if p.1 < m then p.1 + 1
      else p.2 + m :=
  rfl

/-- Evaluation of `Nat.gridLowerColoring` on the interior `p.1 < m` and `p.2 < n`. -/
@[simp]
theorem gridLowerColoring_of_lt_of_lt {m n : ℕ} {p : ℕ × ℕ}
    (h1 : p.1 < m) (h2 : p.2 < n) :
    gridLowerColoring m n p = 1 := by
  simp [gridLowerColoring_def, h1, h2]

/-- Evaluation of `Nat.gridLowerColoring` on the right boundary `p.1 < m` and `n ≤ p.2`. -/
@[simp]
theorem gridLowerColoring_of_lt_of_le {m n : ℕ} {p : ℕ × ℕ}
    (h1 : p.1 < m) (h2 : n ≤ p.2) :
    gridLowerColoring m n p = p.1 + 1 := by
  simp [gridLowerColoring_def, h1, not_lt.mpr h2]

/-- Evaluation of `Nat.gridLowerColoring` on the bottom boundary `m ≤ p.1`. -/
@[simp]
theorem gridLowerColoring_of_le {m n : ℕ} {p : ℕ × ℕ}
    (h1 : m ≤ p.1) :
    gridLowerColoring m n p = p.2 + m := by
  simp [gridLowerColoring_def, not_lt.mpr h1]

/-- For `2 ≤ m` and `2 ≤ n`, `Nat.gridLowerColoring m n` is an exact `(m + n)`-coloring
of `Finset.gridBox m n` onto `Finset.Icc 1 (m + n)`. -/
theorem isExactColoring_gridLowerColoring {m n : ℕ} (hm : 2 ≤ m) (hn : 2 ≤ n) :
    (Finset.gridBox m n).IsExactColoring (Finset.Icc 1 (m + n)) (gridLowerColoring m n) := by
  rw [Finset.isExactColoring_iff]
  ext k
  simp only [Finset.mem_image, Finset.mem_gridBox_iff, Finset.mem_Icc]
  constructor
  · rintro ⟨⟨i, j⟩, ⟨hi1, him, hj1, hjn⟩, rfl⟩
    rcases lt_or_ge i m with him_lt | him_le
    · rcases lt_or_ge j n with hjn_lt | hjn_le
      · rw [gridLowerColoring_of_lt_of_lt him_lt hjn_lt]
        omega
      · rw [gridLowerColoring_of_lt_of_le him_lt hjn_le]
        omega
    · rw [gridLowerColoring_of_le him_le]
      omega
  · rintro ⟨hk1, hkmn⟩
    rcases eq_or_lt_of_le hk1 with rfl | hk2
    · exact ⟨(1, 1), ⟨le_rfl, by omega, le_rfl, by omega⟩,
        gridLowerColoring_of_lt_of_lt (by omega) (by omega)⟩
    · rcases le_or_gt k m with hkm | hmk
      · refine ⟨(k - 1, n), ⟨by omega, by omega, by omega, le_rfl⟩, ?_⟩
        rw [gridLowerColoring_of_lt_of_le (m := m) (n := n) (by omega) le_rfl]
        omega
      · refine ⟨(m, k - m), ⟨by omega, le_rfl, by omega, by omega⟩, ?_⟩
        rw [gridLowerColoring_of_le (m := m) (n := n) le_rfl]
        omega

/-- `Nat.gridLowerColoring m n` is rainbow-free on `Finset.gridBox m n`. -/
theorem isRainbowAddFree_gridLowerColoring (m n : ℕ) :
    (Finset.gridBox m n).IsRainbowAddFree (gridLowerColoring m n) := by
  rw [Finset.isRainbowAddFree_iff]
  intro α hα β hβ γ hγ ⟨hsum, hαβ, _, _⟩
  rw [Finset.mem_gridBox_iff] at hα hβ hγ
  have hfst : α.1 + β.1 = γ.1 := congrArg Prod.fst hsum
  have hsnd : α.2 + β.2 = γ.2 := congrArg Prod.snd hsum
  have h1 : α.1 < m ∧ α.2 < n := ⟨by omega, by omega⟩
  have h2 : β.1 < m ∧ β.2 < n := ⟨by omega, by omega⟩
  rw [gridLowerColoring_of_lt_of_lt h1.1 h1.2, gridLowerColoring_of_lt_of_lt h2.1 h2.2] at hαβ
  exact hαβ rfl

/-- Upper bound on the grid rainbow Schur number: for `1 ≤ m ≤ n`,
`(Finset.gridBox m n).rainbowSchurNumber ≤ m + n + Nat.log 2 m`. -/
theorem rainbowSchurNumber_gridBox_le {m n : ℕ} (hm : 1 ≤ m) (hmn : m ≤ n) :
    (Finset.gridBox m n).rainbowSchurNumber ≤ m + n + Nat.log 2 m := by
  rw [Finset.rainbowSchurNumber_le_iff]
  refine ⟨by omega, fun c hc ↦ ?_⟩
  by_contra hnot
  have hfree : (Finset.gridBox m n).IsRainbowAddFree c := hnot
  have hcard_le := Finset.card_image_gridBox_le hm hmn hfree
  rw [Finset.isExactColoring_iff] at hc
  have hcard_eq : ((Finset.gridBox m n).image c).card = m + n + Nat.log 2 m := by
    rw [hc, Nat.card_Icc]
    omega
  omega

/-- Lower bound on the grid rainbow Schur number: for `2 ≤ m` and `2 ≤ n`,
`m + n + 1 ≤ (Finset.gridBox m n).rainbowSchurNumber`. -/
theorem le_rainbowSchurNumber_gridBox {m n : ℕ} (hm : 2 ≤ m) (hn : 2 ≤ n) :
    m + n + 1 ≤ (Finset.gridBox m n).rainbowSchurNumber := by
  have hlt : m + n < (Finset.gridBox m n).rainbowSchurNumber := by
    rw [Finset.lt_rainbowSchurNumber_iff (by omega : 1 ≤ m + n)]
    exact ⟨gridLowerColoring m n,
      isExactColoring_gridLowerColoring hm hn,
      isRainbowAddFree_gridLowerColoring m n⟩
  omega

/-- Exact rainbow Schur number of a `1 × n` grid:
`(Finset.gridBox 1 n).rainbowSchurNumber = n + 1`. -/
theorem rainbowSchurNumber_gridBox_one (n : ℕ) :
    (Finset.gridBox 1 n).rainbowSchurNumber = n + 1 := by
  have hno : ∀ x ∈ Finset.gridBox 1 n, ∀ y ∈ Finset.gridBox 1 n,
      ∀ z ∈ Finset.gridBox 1 n, x + y ≠ z := by
    intro x hx y hy z hz hsum
    rw [Finset.mem_gridBox_iff] at hx hy hz
    have hfst : x.1 + y.1 = z.1 := congrArg Prod.fst hsum
    omega
  rw [Finset.rainbowSchurNumber_eq_card_add_one_of_no_add hno, Finset.card_gridBox, one_mul]

/-- Exact rainbow Schur number of a `2 × n` grid: for `2 ≤ n`,
`(Finset.gridBox 2 n).rainbowSchurNumber = n + 3`. -/
theorem rainbowSchurNumber_gridBox_two {n : ℕ} (hn : 2 ≤ n) :
    (Finset.gridBox 2 n).rainbowSchurNumber = n + 3 := by
  have hle := rainbowSchurNumber_gridBox_le (by decide : 1 ≤ 2) hn
  have hge := le_rainbowSchurNumber_gridBox (by decide : 2 ≤ 2) hn
  have hlog : Nat.log 2 2 = 1 := by decide
  omega

/-- Exact rainbow Schur number of a `3 × n` grid: for `3 ≤ n`,
`(Finset.gridBox 3 n).rainbowSchurNumber = n + 4`. -/
theorem rainbowSchurNumber_gridBox_three {n : ℕ} (hn : 3 ≤ n) :
    (Finset.gridBox 3 n).rainbowSchurNumber = n + 4 := by
  have hle := rainbowSchurNumber_gridBox_le (by decide : 1 ≤ 3) hn
  have hge := le_rainbowSchurNumber_gridBox (by decide : 2 ≤ 3) (by omega : 2 ≤ n)
  have hlog : Nat.log 2 3 = 1 := by decide
  omega

end GridLowerBound

end Nat
