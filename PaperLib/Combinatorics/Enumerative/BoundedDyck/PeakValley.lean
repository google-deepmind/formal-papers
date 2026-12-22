module

public import PaperLib.Combinatorics.Enumerative.BoundedDyck.Basic

/-!
# Bounded-Height Dyck Words: Elevated Factors, Valleys, Peaks at Given Height, and Duality

Extends `PaperLib.Combinatorics.Enumerative.BoundedDyck.Basic` and
`PaperLib.Combinatorics.Enumerative.Krattenthaler` with general textbook combinatorics on
height-bounded Dyck words:

* **Prefix height and `zigZag` structural API**: helper height identities (`height_add_left`,
  `height_length_add`, `height_add_right`, `height_nest`, `height_succ_of_U`,
  `height_eq_succ_of_D`, `height_pos_of_D`, `height_succ_of_D`, `height_mod_two`) together with
  step-list and injectivity properties of `PaperLib.DyckWord.zigZag` (`(UD)^k`).
* **Elevated prime factors `PaperLib.DyckWord.elev`**: `elev k = (zigZag k).nest`
  representing `U (UD)^k D` of semilength `k + 1` and height at most `2`, unique prime-head
  cancellation (`elev_add_eq_elev_add_iff`), and prime decomposition at height at most `2`
  (`eq_elev_add_of_heightBounded_two`).
* **Finite sets of bounded-height Dyck words**: `PaperLib.DyckWord.semilengthFinset`,
  `PaperLib.DyckWord.boundedDyckFinset`, and `card_boundedDyckFinset` connecting to
  `PaperLib.DyckWord.boundedDyckCount`.
* **Valleys, peaks and valleys at height `h`, and consecutive runs**:
  `PaperLib.DyckWord.IsValley`, `PaperLib.DyckWord.IsPeakAtHeight`,
  `PaperLib.DyckWord.IsValleyAtHeight`, `PaperLib.DyckWord.ConsecPeaksAt`, and
  `PaperLib.DyckWord.ConsecValleysAt`, with reflection symmetries and suffix shift laws.
* **Peak–valley duality at height at most `2`**: equivalence between avoiding `q + 1` consecutive
  `1`-peaks and avoiding `q` consecutive `1`-valleys
  (`forall_not_consecPeaksAt_one_iff_forall_not_consecValleysAt_one`), plus the sharp boundary
  property that `q` consecutive `1`-peaks in a `(q + 1)`-peak-avoiding path of height at most `2`
  are followed by a `0`-valley or terminate the path
  (`isValleyAtHeight_zero_or_end_of_consecPeaksAt_one`).
* **Non-vacuity and sharpness witnesses**: concrete height-`≤ 2` and height-`3` witnesses.

## Main declarations

* `PaperLib.DyckWord.elev`, `PaperLib.DyckWord.elev_add_eq_elev_add_iff`,
  `PaperLib.DyckWord.eq_elev_add_of_heightBounded_two`
* `PaperLib.DyckWord.semilengthFinset`, `PaperLib.DyckWord.boundedDyckFinset`,
  `PaperLib.DyckWord.card_boundedDyckFinset`
* `PaperLib.DyckWord.IsValley`, `PaperLib.DyckWord.IsPeakAtHeight`,
  `PaperLib.DyckWord.IsValleyAtHeight`, `PaperLib.DyckWord.ConsecPeaksAt`,
  `PaperLib.DyckWord.ConsecValleysAt`
* `PaperLib.DyckWord.isValleyAtHeight_one_of_adj_peaks`,
  `PaperLib.DyckWord.isPeakAtHeight_one_of_isValleyAtHeight_one`,
  `PaperLib.DyckWord.forall_not_consecPeaksAt_one_iff_forall_not_consecValleysAt_one`,
  `PaperLib.DyckWord.isValleyAtHeight_zero_or_end_of_consecPeaksAt_one`
* `PaperLib.DyckWord.exists_consecValleysAt_one_not_consecPeaksAt_one_height_three`

## References

- N. G. de Bruijn, D. E. Knuth, and S. O. Rice, *The Average Height of Planted Plane Trees*, in
  *Graph Theory and Computing*, Academic Press, 1972. DOI: `10.1016/b978-1-4832-3187-7.50007-6`.
- P. Flajolet, *Combinatorial aspects of continued fractions*, Discrete Mathematics 32 (1980),
  125–161. DOI: `10.1016/0012-365x(80)90050-3`.
- P. Flajolet and R. Sedgewick, *Analytic Combinatorics*, Cambridge University Press, 2009.
  DOI: `10.1017/cbo9780511801655`.
- C. Krattenthaler, *Permutations with Restricted Patterns and Dyck Paths*, Advances in Applied
  Mathematics 27 (2001), 510–530. DOI: `10.1006/aama.2001.0747`.
- R. P. Stanley, *Enumerative Combinatorics*, Vol. 2, Cambridge University Press, 1999.
  DOI: `10.1017/cbo9780511609589`.
* Elena Barcucci, Antonio Bernini, Stefano Bilotta, Renzo Pinzani, *Dyck Paths Enumerated by the
  Q-bonacci Numbers*, arXiv:2406.16394 (2024) (source licensed under CC BY 4.0).
-/

public section

open DyckWord DyckStep

namespace PaperLib.DyckWord

/-! ### Prefix height and `zigZag` structural API -/

private theorem toList_zero_eq : (0 : DyckWord).toList = [] :=
  toList_eq_nil.mpr rfl

private theorem toList_add_eq (p q : DyckWord) : (p + q).toList = p.toList ++ q.toList :=
  rfl

private theorem toList_nest_eq (p : DyckWord) : p.nest.toList = [U] ++ p.toList ++ [D] :=
  rfl

/-- A Dyck word has semilength `0` if and only if it is the empty word `0`. -/
theorem semilength_eq_zero_iff {p : DyckWord} : p.semilength = 0 ↔ p = 0 := by
  rw [← toList_eq_nil, ← List.length_eq_zero_iff, ← two_mul_semilength_eq_length]
  omega

/-- For `i ≤ p.toList.length`, `p.height i + 2 * (p.toList.take i).count D = i`. -/
theorem height_add_two_mul_count_D {p : DyckWord} {i : ℕ} (hi : i ≤ p.toList.length) :
    p.height i + 2 * (p.toList.take i).count D = i := by
  have h1 := two_mul_count_U_eq_height_add p i
  have h2 := height_add_count_D p i
  rw [← p.two_mul_semilength_eq_length] at hi
  rw [min_eq_left hi] at h1
  omega

/-- For `i ≤ p.toList.length`, the height `p.height i` has the same parity as `i`. -/
theorem height_mod_two {p : DyckWord} {i : ℕ} (hi : i ≤ p.toList.length) :
    p.height i % 2 = i % 2 := by
  have h := height_add_two_mul_count_D hi
  omega

/-- On the left prefix `i ≤ p.toList.length`, `(p + q).height i = p.height i`. -/
theorem height_add_left {p q : DyckWord} {i : ℕ} (hi : i ≤ p.toList.length) :
    (p + q).height i = p.height i := by
  rw [← p.two_mul_semilength_eq_length] at hi
  exact height_add_of_le p q hi

/-- After `p.toList.length + i` steps in `p + q`, the height equals `q.height i`. -/
theorem height_length_add (p q : DyckWord) (i : ℕ) :
    (p + q).height (p.toList.length + i) = q.height i := by
  rw [← p.two_mul_semilength_eq_length]
  exact height_add_left_add p q i

/-- On the right suffix `p.toList.length ≤ i`, `(p + q).height i = q.height (i - p.toList.length)`.
-/
theorem height_add_right {p q : DyckWord} {i : ℕ} (hi : p.toList.length ≤ i) :
    (p + q).height i = q.height (i - p.toList.length) := by
  rw [← p.two_mul_semilength_eq_length] at hi ⊢
  exact height_add_of_ge p q hi

/-- Complete height profile of `p.nest` at every index `i : ℕ`. -/
theorem height_nest (p : DyckWord) (i : ℕ) :
    p.nest.height i =
      if i = 0 ∨ p.toList.length + 2 ≤ i then 0 else p.height (i - 1) + 1 := by
  have hlen : p.nest.toList.length = p.toList.length + 2 := by simp [toList_nest_eq]
  split_ifs with h
  · rcases h with rfl | hge
    · exact height_zero _
    · rw [← p.nest.two_mul_semilength_eq_length] at hlen
      exact height_eq_zero_of_ge p.nest (by omega)
  · push Not at h
    have hex : i = (i - 1) + 1 := by omega
    rw [hex, height_nest_succ p (by omega)]
    simp

/-- An up step `U` at index `i` increments the path height by `1`. -/
theorem height_succ_of_U {p : DyckWord} {i : ℕ} (hi : i < p.toList.length)
    (hU : p.toList[i] = U) : p.height (i + 1) = p.height i + 1 := by
  have h1 := height_add_two_mul_count_D (by omega : i ≤ p.toList.length)
  have h2 := height_add_two_mul_count_D (by omega : i + 1 ≤ p.toList.length)
  have hc : (p.toList.take (i + 1)).count D = (p.toList.take i).count D := by
    rw [List.take_add_one, List.count_append, List.getElem?_eq_getElem hi, hU]
    simp
  omega

/-- Before a down step `D` at index `i`, `p.height i = p.height (i + 1) + 1`. -/
theorem height_eq_succ_of_D {p : DyckWord} {i : ℕ} (hi : i < p.toList.length)
    (hD : p.toList[i] = D) : p.height i = p.height (i + 1) + 1 := by
  have h1 := height_add_two_mul_count_D (by omega : i ≤ p.toList.length)
  have h2 := height_add_two_mul_count_D (by omega : i + 1 ≤ p.toList.length)
  have hc : (p.toList.take (i + 1)).count D = (p.toList.take i).count D + 1 := by
    rw [List.take_add_one, List.count_append, List.getElem?_eq_getElem hi, hD]
    simp
  omega

/-- Any down step `D` at index `i` starts from a strictly positive height `0 < p.height i`. -/
theorem height_pos_of_D {p : DyckWord} {i : ℕ} (hi : i < p.toList.length)
    (hD : p.toList[i] = D) : 0 < p.height i := by
  rw [height_eq_succ_of_D hi hD]
  omega

/-- A down step `D` at index `i` decrements the path height by `1`. -/
theorem height_succ_of_D {p : DyckWord} {i : ℕ} (hi : i < p.toList.length)
    (hD : p.toList[i] = D) : p.height (i + 1) = p.height i - 1 := by
  rw [height_eq_succ_of_D hi hD]
  omega

/-- Piecewise unfolding characterization of `PaperLib.DyckWord.zigZag`. -/
theorem zigZag_def (k : ℕ) :
    zigZag k = if k = 0 then 0 else (0 : DyckWord).nest + zigZag (k - 1) := by
  cases k with
  | zero => rw [zigZag_zero]; rfl
  | succ k => simp [zigZag_succ]

/-- `zigZag 1` is the single-peak Dyck word `UD = (0 : DyckWord).nest`. -/
theorem zigZag_one : zigZag 1 = (0 : DyckWord).nest := by
  rw [zigZag_succ, zigZag_zero, add_zero]

/-- Addition of exponents in `PaperLib.DyckWord.zigZag` corresponds to concatenation of Dyck
words. -/
theorem zigZag_add (k₁ k₂ : ℕ) : zigZag (k₁ + k₂) = zigZag k₁ + zigZag k₂ := by
  induction k₁ with
  | zero => simp
  | succ k₁ ih => rw [Nat.succ_add, zigZag_succ, zigZag_succ, ih, add_assoc]

/-- Right-appending form of `PaperLib.DyckWord.zigZag_succ`. -/
theorem zigZag_succ_right (k : ℕ) : zigZag (k + 1) = zigZag k + (0 : DyckWord).nest := by
  rw [zigZag_add, zigZag_one]

/-- The step list length of `zigZag k` is `2 * k`. -/
theorem length_toList_zigZag (k : ℕ) : (zigZag k).toList.length = 2 * k := by
  rw [← two_mul_semilength_eq_length, semilength_zigZag]

/-- Explicit step list of `zigZag k` as `k` concatenated copies of `[U, D]`. -/
theorem toList_zigZag (k : ℕ) :
    (zigZag k).toList = (List.replicate k [U, D]).flatten := by
  induction k with
  | zero => rw [zigZag_zero]; rfl
  | succ k ih =>
    rw [zigZag_succ, toList_add_eq, toList_nest_eq, toList_zero_eq, ih, List.replicate_succ,
      List.flatten_cons]
    rfl

private theorem toList_zigZag_succ (k : ℕ) :
    (zigZag (k + 1)).toList = U :: D :: (zigZag k).toList := by
  rw [zigZag_succ, toList_add_eq, toList_nest_eq, toList_zero_eq]
  rfl

/-- At step `i < 2 * k`, `(zigZag k).toList[i]` alternates between `U` (even `i`) and `D`
(odd `i`). -/
theorem getElem_toList_zigZag {k i : ℕ} (hi : i < (zigZag k).toList.length) :
    (zigZag k).toList[i] = if i % 2 = 0 then U else D := by
  induction k generalizing i with
  | zero =>
    rw [length_toList_zigZag] at hi
    omega
  | succ k ih =>
    rcases i with _ | _ | i
    · rw [List.getElem_of_eq (toList_zigZag_succ k) hi]; rfl
    · rw [List.getElem_of_eq (toList_zigZag_succ k) hi]; rfl
    · have hi' : i < (zigZag k).toList.length := by rw [length_toList_zigZag] at hi ⊢; omega
      have hget : (zigZag (k + 1)).toList[i + 2] = (zigZag k).toList[i] := by
        rw [List.getElem_of_eq (toList_zigZag_succ k) hi]; rfl
      have hmod : (i + 1 + 1) % 2 = i % 2 := by omega
      rw [hget, ih hi', hmod]

/-- Complete height profile of `zigZag k`: height `1` at odd indices `< 2 * k` and `0` elsewhere.
-/
theorem height_zigZag (k i : ℕ) :
    (zigZag k).height i = if i < 2 * k ∧ i % 2 = 1 then 1 else 0 := by
  induction k generalizing i with
  | zero =>
    rw [zigZag_zero]
    simp [height_eq_zero_of_ge]
  | succ k ih =>
    rw [zigZag_succ]
    have hlen : ((0 : DyckWord).nest).toList.length = 2 := rfl
    rcases i with _ | _ | i
    · simp
    · have h1 : ((0 : DyckWord).nest + zigZag k).height 1 = 1 := by
        rw [height_add_left (by rw [hlen]; omega), height_nest_succ 0 (by simp [toList_zero_eq])]
        simp
      have hcond : 1 < 2 * (k + 1) ∧ 1 % 2 = 1 := by omega
      rw [h1]
      simp [hcond]
    · rw [height_add_right (by rw [hlen]; omega)]
      have hsub : i + 1 + 1 - ((0 : DyckWord).nest).toList.length = i := by rw [hlen]; omega
      rw [hsub, ih i]
      by_cases h₁ : i < 2 * k ∧ i % 2 = 1
      · have h₂ : i + 1 + 1 < 2 * (k + 1) ∧ (i + 1 + 1) % 2 = 1 := by omega
        simp [h₁, h₂]
      · have h₂ : ¬ (i + 1 + 1 < 2 * (k + 1) ∧ (i + 1 + 1) % 2 = 1) := by omega
        simp [h₁, h₂]

/-- `PaperLib.DyckWord.zigZag` is injective. -/
theorem zigZag_injective : Function.Injective zigZag := fun _ _ h ↦ by
  simpa using congrArg semilength h

/-- Injectivity equivalence for `PaperLib.DyckWord.zigZag`. -/
theorem zigZag_inj {k₁ k₂ : ℕ} : zigZag k₁ = zigZag k₂ ↔ k₁ = k₂ :=
  zigZag_injective.eq_iff

/-- `zigZag k = 0` if and only if `k = 0`. -/
theorem zigZag_eq_zero_iff {k : ℕ} : zigZag k = 0 ↔ k = 0 := by
  rw [← zigZag_zero, zigZag_inj]

/-- Prepending `D` to `(zigZag m).toList` shifts `[U, D]` copies into `[D, U]` copies ending with
`D`. -/
theorem cons_D_toList_zigZag (m : ℕ) :
    D :: (zigZag m).toList = (List.replicate m [D, U]).flatten ++ [D] := by
  induction m with
  | zero => rw [zigZag_zero]; rfl
  | succ m ih =>
    rw [toList_zigZag_succ, List.replicate_succ, List.flatten_cons, List.append_assoc, ← ih]
    rfl

/-! ### Elevated prime factors `PaperLib.DyckWord.elev` and height-`≤ 2` decomposition -/

/-- The elevated prime Dyck word `U (UD)^k D` of semilength `k + 1` and height at most `2`,
defined as `(zigZag k).nest` (with `elev 0 = (0 : DyckWord).nest` representing `UD`). -/
def elev (k : ℕ) : DyckWord :=
  (zigZag k).nest

/-- Definitional expansion of `PaperLib.DyckWord.elev`. -/
theorem elev_def (k : ℕ) : elev k = (zigZag k).nest := by
  rw [elev]

/-- `elev 0` is the single-peak Dyck word `UD = (0 : DyckWord).nest`. -/
theorem elev_zero : elev 0 = (0 : DyckWord).nest := by
  rw [elev_def, zigZag_zero]

@[simp]
theorem semilength_elev (k : ℕ) : (elev k).semilength = k + 1 := by
  rw [elev, semilength_nest, semilength_zigZag]

@[simp]
theorem length_toList_elev (k : ℕ) : (elev k).toList.length = 2 * k + 2 := by
  rw [← two_mul_semilength_eq_length, semilength_elev]
  omega

@[simp]
theorem elev_ne_zero (k : ℕ) : elev k ≠ 0 :=
  nest_ne_zero

@[simp]
theorem firstReturn_elev (k : ℕ) : (elev k).firstReturn = 2 * k + 1 := by
  rw [elev, firstReturn_nest, length_toList_zigZag]

@[simp]
theorem insidePart_elev (k : ℕ) : (elev k).insidePart = zigZag k :=
  insidePart_nest

@[simp]
theorem outsidePart_elev (k : ℕ) : (elev k).outsidePart = 0 :=
  outsidePart_nest

/-- Explicit step list of `elev k` as `[U] ++ (zigZag k).toList ++ [D]`. -/
theorem toList_elev (k : ℕ) : (elev k).toList = [U] ++ (zigZag k).toList ++ [D] := by
  rw [elev_def, toList_nest_eq]

/-- Explicit step list of `elev k + zigZag m` as `U (UD)^k (DU)^m D`. -/
theorem toList_elev_add_zigZag (k m : ℕ) :
    (elev k + zigZag m).toList =
      [U] ++ (List.replicate k [U, D]).flatten ++ (List.replicate m [D, U]).flatten ++ [D] := by
  rw [toList_add_eq, toList_elev, toList_zigZag]
  have hcons := cons_D_toList_zigZag m
  simpa [List.append_assoc] using congrArg ([U] ++ (List.replicate k [U, D]).flatten ++ ·) hcons

/-- Step indexing inside `elev k + r` on the prefix `i < 2 * k + 2`. -/
theorem getElem_elev_add_left {k : ℕ} {r : DyckWord} {i : ℕ} (hi : i < 2 * k + 2)
    (hbounds : i < (elev k + r).toList.length) :
    (elev k + r).toList[i] =
      if i = 0 then U
      else if i = 2 * k + 1 then D
      else if (i - 1) % 2 = 0 then U else D := by
  have hadd : (elev k + r).toList = (elev k).toList ++ r.toList := rfl
  have hi_elev : i < (elev k).toList.length := by rw [length_toList_elev]; exact hi
  rw [List.getElem_of_eq hadd hbounds, List.getElem_append_left hi_elev]
  have helev : (elev k).toList = U :: ((zigZag k).toList ++ [D]) := rfl
  rcases i with _ | i
  · rw [List.getElem_of_eq helev hi_elev]; rfl
  · simp only [Nat.succ_ne_zero, ite_false, Nat.add_sub_cancel]
    have hi_tail : i < ((zigZag k).toList ++ [D]).length := by
      rw [List.length_append, length_toList_zigZag, List.length_singleton]; omega
    have hcons : (elev k).toList[i + 1] = ((zigZag k).toList ++ [D])[i] := by
      rw [List.getElem_of_eq helev hi_elev]; rfl
    rw [hcons]
    rcases eq_or_lt_of_le (by omega : i ≤ 2 * k) with rfl | hilt
    · have hge_zz : (zigZag k).toList.length ≤ 2 * k := by rw [length_toList_zigZag]
      simp only [ite_true]; rw [List.getElem_append_right hge_zz]
      simp [length_toList_zigZag]
    · have hilt' : i < (zigZag k).toList.length := by rw [length_toList_zigZag]; exact hilt
      have hne : i + 1 ≠ 2 * k + 1 := by omega
      simp only [hne, ite_false]
      rw [List.getElem_append_left hilt', getElem_toList_zigZag hilt']

/-- Height profile of `elev k + r` on `i ≤ 2 * k + 2`. -/
theorem height_elev_add_left {k : ℕ} {r : DyckWord} {i : ℕ} (hi : i ≤ 2 * k + 2) :
    (elev k + r).height i =
      if i = 0 ∨ i = 2 * k + 2 then 0
      else if i % 2 = 0 then 2 else 1 := by
  have hi_elev : i ≤ (elev k).toList.length := by rw [length_toList_elev]; exact hi
  rw [height_add_left hi_elev, elev, height_nest, length_toList_zigZag]
  rcases eq_or_ne i 0 with rfl | hi0
  · simp
  · rcases eq_or_lt_of_le hi with rfl | hilt
    · simp
    · have hge : ¬ (2 * k + 2 ≤ i) := by omega
      have heq2 : i ≠ 2 * k + 2 := by omega
      simp only [hi0, hge, heq2, or_self, ite_false, height_zigZag]
      rcases eq_or_lt_of_le (by omega : i - 1 ≤ 2 * k) with hlast | hmid
      · have hmod1 : i % 2 ≠ 0 := by omega
        have hnlt : ¬ (i - 1 < 2 * k) := by omega
        simp [hnlt, hmod1]
      · by_cases heven : i % 2 = 0
        · have hodd : i - 1 < 2 * k ∧ (i - 1) % 2 = 1 := by omega
          simp [heven, hodd]
        · have hnodd : ¬ (i - 1 < 2 * k ∧ (i - 1) % 2 = 1) := by omega
          simp [heven, hnodd]

/-- Every elevated word `elev k` has height bounded by `2`. -/
theorem heightBounded_two_elev (k : ℕ) : HeightBounded 2 (elev k) :=
  (heightBounded_nest_iff 1 (zigZag k)).mpr (heightBounded_zigZag_one k)

/-- `PaperLib.DyckWord.elev` is injective. -/
theorem elev_injective : Function.Injective elev := fun _ _ h ↦ by
  simpa using congrArg semilength h

@[simp]
theorem elev_inj {k₁ k₂ : ℕ} : elev k₁ = elev k₂ ↔ k₁ = k₂ :=
  elev_injective.eq_iff

/-- **Unique prime-head decomposition for `elev`**: `elev k₁ + r₁ = elev k₂ + r₂` holds if and
only if `k₁ = k₂` and `r₁ = r₂`. -/
theorem elev_add_eq_elev_add_iff {k₁ k₂ : ℕ} {r₁ r₂ : DyckWord} :
    elev k₁ + r₁ = elev k₂ + r₂ ↔ k₁ = k₂ ∧ r₁ = r₂ := by
  refine ⟨fun h ↦ ?_, ?_⟩
  · have hin : (elev k₁ + r₁).insidePart = (elev k₂ + r₂).insidePart := congrArg insidePart h
    rw [insidePart_add (elev_ne_zero k₁), insidePart_add (elev_ne_zero k₂),
      insidePart_elev, insidePart_elev, zigZag_inj] at hin
    subst hin
    exact ⟨rfl, add_left_cancel h⟩
  · rintro ⟨rfl, rfl⟩
    rfl

/-- A nonempty Dyck word `p` has height bounded by `2` if and only if `p.insidePart` has height
bounded by `1` and `p.outsidePart` has height bounded by `2`. -/
theorem heightBounded_two_iff_inside_outside {p : DyckWord} (hp : p ≠ 0) :
    HeightBounded 2 p ↔ HeightBounded 1 p.insidePart ∧ HeightBounded 2 p.outsidePart := by
  conv_lhs => rw [← nest_insidePart_add_outsidePart hp]
  rw [heightBounded_add_iff, heightBounded_nest_iff]

/-- Every nonempty Dyck word `p` of height at most `2` decomposes as
`elev p.insidePart.semilength + p.outsidePart` with `HeightBounded 2 p.outsidePart`. -/
theorem eq_elev_add_of_heightBounded_two {p : DyckWord} (hp : p ≠ 0)
    (h2 : HeightBounded 2 p) :
    p = elev p.insidePart.semilength + p.outsidePart ∧ HeightBounded 2 p.outsidePart := by
  obtain ⟨hin, hout⟩ := (heightBounded_two_iff_inside_outside hp).mp h2
  exact ⟨by rw [elev, ← eq_zigZag_of_heightBounded_one hin, nest_insidePart_add_outsidePart hp],
    hout⟩

/-! ### Finite sets of semilength-`k` and height-bounded Dyck words -/

/-- The finite set of all Dyck words of semilength `n`. -/
def semilengthFinset (n : ℕ) : Finset DyckWord :=
  (Finset.univ : Finset { p : DyckWord // p.semilength = n }).map
    ⟨Subtype.val, Subtype.val_injective⟩

/-- Definitional expansion of `PaperLib.DyckWord.semilengthFinset`. -/
theorem semilengthFinset_def (n : ℕ) :
    semilengthFinset n =
      (Finset.univ : Finset { p : DyckWord // p.semilength = n }).map
        ⟨Subtype.val, Subtype.val_injective⟩ := by
  rw [semilengthFinset]

@[simp]
theorem mem_semilengthFinset {n : ℕ} {p : DyckWord} :
    p ∈ semilengthFinset n ↔ p.semilength = n := by
  rw [semilengthFinset, Finset.mem_map]
  exact ⟨fun ⟨q, _, hq⟩ ↦ hq ▸ q.property, fun hp ↦ ⟨⟨p, hp⟩, Finset.mem_univ _, rfl⟩⟩

@[simp]
theorem semilengthFinset_zero : semilengthFinset 0 = {0} := by
  ext p
  rw [mem_semilengthFinset, Finset.mem_singleton, semilength_eq_zero_iff]

/-- Cardinality of `semilengthFinset n` is the `n`-th Catalan number. -/
theorem card_semilengthFinset (n : ℕ) : (semilengthFinset n).card = catalan n := by
  rw [semilengthFinset_def, Finset.card_map, Finset.card_univ, card_dyckWord_semilength_eq_catalan]

/-- The finite set of all Dyck words of semilength `k` and height bounded by `n`. -/
def boundedDyckFinset (n k : ℕ) : Finset DyckWord :=
  (semilengthFinset k).filter (HeightBounded n)

/-- Definitional expansion of `PaperLib.DyckWord.boundedDyckFinset`. -/
theorem boundedDyckFinset_def (n k : ℕ) :
    boundedDyckFinset n k = (semilengthFinset k).filter (HeightBounded n) := by
  rw [boundedDyckFinset]

@[simp]
theorem mem_boundedDyckFinset {n k : ℕ} {p : DyckWord} :
    p ∈ boundedDyckFinset n k ↔ p.semilength = k ∧ HeightBounded n p := by
  rw [boundedDyckFinset_def, Finset.mem_filter, mem_semilengthFinset]

@[simp]
theorem boundedDyckFinset_zero_right (n : ℕ) : boundedDyckFinset n 0 = {0} := by
  ext p
  rw [mem_boundedDyckFinset, Finset.mem_singleton, semilength_eq_zero_iff]
  exact ⟨fun ⟨h, _⟩ ↦ h, fun h ↦ ⟨h, h ▸ heightBounded_zero_left n⟩⟩

/-- Cardinality of `boundedDyckFinset n k` equals `PaperLib.DyckWord.boundedDyckCount n k`. -/
theorem card_boundedDyckFinset (n k : ℕ) :
    (boundedDyckFinset n k).card = boundedDyckCount n k := by
  rw [boundedDyckFinset_def, semilengthFinset_def, Finset.filter_map, Finset.card_map,
    boundedDyckCount_def]
  rfl

/-! ### Valleys, peaks and valleys at height `h`, and consecutive runs -/

/-- A Dyck word `p` has a valley (`DU`) at `0`-based step index `k` if step `k` is `D` and step
`k + 1` is `U`. -/
def IsValley (p : DyckWord) (k : ℕ) : Prop :=
  p.toList[k]? = some D ∧ p.toList[k + 1]? = some U

/-- Decidability of `PaperLib.DyckWord.IsValley`. -/
instance instDecidableIsValley (p : DyckWord) (k : ℕ) : Decidable (IsValley p k) :=
  inferInstanceAs (Decidable (p.toList[k]? = some D ∧ p.toList[k + 1]? = some U))

/-- Definitional expansion of `PaperLib.DyckWord.IsValley`. -/
theorem isValley_def (p : DyckWord) (k : ℕ) :
    IsValley p k ↔ p.toList[k]? = some D ∧ p.toList[k + 1]? = some U :=
  Iff.rfl

/-- Any valley index `k` satisfies `k + 1 < p.toList.length`. -/
theorem IsValley.add_one_lt_length {p : DyckWord} {k : ℕ} (hk : IsValley p k) :
    k + 1 < p.toList.length := by
  by_contra! hge
  have hnone := List.getElem?_eq_none hge
  rw [hk.2] at hnone
  cases hnone

/-- Bounded-index characterization of `PaperLib.DyckWord.IsValley`. -/
theorem isValley_iff (p : DyckWord) (k : ℕ) :
    IsValley p k ↔ ∃ h : k + 1 < p.toList.length,
      p.toList[k]'(by omega) = D ∧ p.toList[k + 1]'h = U := by
  refine ⟨fun hk ↦ ?_, fun ⟨hlt, h1, h2⟩ ↦
    ⟨by rw [List.getElem?_eq_getElem (by omega), h1],
      by rw [List.getElem?_eq_getElem hlt, h2]⟩⟩
  have hlt := IsValley.add_one_lt_length hk
  exact ⟨hlt, Option.some.inj (by rw [← List.getElem?_eq_getElem (by omega), hk.1]),
    Option.some.inj (by rw [← List.getElem?_eq_getElem hlt, hk.2])⟩

/-- Valley symmetry under `PaperLib.DyckWord.reflect`. -/
theorem isValley_reflect_iff (p : DyckWord) {k : ℕ} (hk : k + 1 < 2 * p.semilength) :
    IsValley (reflect p) k ↔ IsValley p (2 * p.semilength - 2 - k) := by
  have hlen : p.toList.length = 2 * p.semilength := p.two_mul_semilength_eq_length.symm
  have hlenR : (reflect p).toList.length = 2 * p.semilength := by
    rw [← (reflect p).two_mul_semilength_eq_length, semilength_reflect]
  have hget : ∀ m (hm : m < 2 * p.semilength),
      (reflect p).toList[m]'(by omega) =
        PaperLib.DyckStep.flip (p.toList[2 * p.semilength - 1 - m]'(by omega)) := by
    intro m hm; simp only [toList_reflect, List.getElem_map, List.getElem_reverse]; congr 2; omega
  rw [isValley_iff, isValley_iff]
  refine ⟨fun ⟨_, h1, h2⟩ ↦ ⟨by omega, ?_, ?_⟩, fun ⟨_, h1, h2⟩ ↦ ⟨by omega, ?_, ?_⟩⟩
  · rw [hget (k + 1) hk, PaperLib.DyckStep.flip_eq_U_iff] at h2
    simpa only [show 2 * p.semilength - 2 - k = 2 * p.semilength - 1 - (k + 1) by omega] using h2
  · rw [hget k (by omega), PaperLib.DyckStep.flip_eq_D_iff] at h1
    simpa only [show 2 * p.semilength - 2 - k + 1 = 2 * p.semilength - 1 - k by omega] using h1
  · rw [hget k (by omega), PaperLib.DyckStep.flip_eq_D_iff]
    simpa only [show 2 * p.semilength - 1 - k = 2 * p.semilength - 2 - k + 1 by omega] using h2
  · rw [hget (k + 1) hk, PaperLib.DyckStep.flip_eq_U_iff]
    simpa only [show 2 * p.semilength - 1 - (k + 1) = 2 * p.semilength - 2 - k by omega] using h1

/-- A step index `i` begins a peak `UD` at ordinate `h` in `p` (a `h`-peak) when `p.toList[i] = U`,
`p.toList[i + 1] = D`, and the down step reaches height `p.height (i + 2) = h`. -/
def IsPeakAtHeight (p : DyckWord) (h i : ℕ) : Prop :=
  ∃ hi : i + 1 < p.toList.length,
    p.toList[i]'(Nat.lt_of_succ_lt hi) = U ∧ p.toList[i + 1]'hi = D ∧ p.height (i + 2) = h

/-- Definitional expansion of `PaperLib.DyckWord.IsPeakAtHeight`. -/
theorem isPeakAtHeight_def (p : DyckWord) (h i : ℕ) :
    IsPeakAtHeight p h i ↔
      ∃ hi : i + 1 < p.toList.length,
        p.toList[i]'(Nat.lt_of_succ_lt hi) = U ∧ p.toList[i + 1]'hi = D ∧ p.height (i + 2) = h :=
  Iff.rfl

/-- Option-based characterization of `PaperLib.DyckWord.IsPeakAtHeight`. -/
theorem isPeakAtHeight_iff {p : DyckWord} {h i : ℕ} :
    IsPeakAtHeight p h i ↔
      p.toList[i]? = some U ∧ p.toList[i + 1]? = some D ∧ p.height (i + 2) = h := by
  constructor
  · rintro ⟨hi, hU, hD, hh⟩
    rw [List.getElem?_eq_getElem (Nat.lt_of_succ_lt hi), List.getElem?_eq_getElem hi, hU, hD]
    exact ⟨rfl, rfl, hh⟩
  · rintro ⟨hU, hD, hh⟩
    obtain ⟨hi, hD'⟩ := List.getElem?_eq_some_iff.mp hD
    obtain ⟨_, hU'⟩ := List.getElem?_eq_some_iff.mp hU
    exact ⟨hi, hU', hD', hh⟩

/-- Decidability of `PaperLib.DyckWord.IsPeakAtHeight`. -/
instance instDecidableIsPeakAtHeight (p : DyckWord) (h i : ℕ) :
    Decidable (IsPeakAtHeight p h i) :=
  decidable_of_iff
    (p.toList[i]? = some U ∧ p.toList[i + 1]? = some D ∧ p.height (i + 2) = h)
    isPeakAtHeight_iff.symm

/-- `IsPeakAtHeight p h i` holds if and only if `p.IsPeak i` and `p.height (i + 2) = h`. -/
theorem isPeakAtHeight_iff_isPeak_and_height (p : DyckWord) (h i : ℕ) :
    IsPeakAtHeight p h i ↔ p.IsPeak i ∧ p.height (i + 2) = h := by
  rw [isPeakAtHeight_iff, isPeak_def, and_assoc]

@[simp]
theorem not_isPeakAtHeight_zero_word (h i : ℕ) : ¬ IsPeakAtHeight (0 : DyckWord) h i := by
  intro hp
  obtain ⟨hlt, _⟩ := hp
  rw [toList_zero_eq, List.length_nil] at hlt
  omega

/-- Reflection symmetry for `h`-peaks under `DyckWord.reflect`. -/
theorem isPeakAtHeight_reflect_iff (p : DyckWord) (h : ℕ) {k : ℕ}
    (hk : k + 1 < 2 * p.semilength) :
    IsPeakAtHeight (reflect p) h k ↔ IsPeakAtHeight p h (2 * p.semilength - 2 - k) := by
  rw [isPeakAtHeight_iff_isPeak_and_height, isPeakAtHeight_iff_isPeak_and_height,
    isPeak_reflect_iff p hk]
  refine and_congr_right fun hpk ↦ ?_
  have hk_lt : k + 2 ≤ 2 * p.semilength := by omega
  rw [height_reflect p hk_lt]
  have hp_lt : 2 * p.semilength - 2 - k + 1 < p.toList.length := hpk.add_one_lt_length
  obtain ⟨hlt, hU, hD⟩ := (isPeak_iff p _).mp hpk
  have hu := height_succ_of_U (by omega) hU
  have hd := height_eq_succ_of_D hlt hD
  have hsub : 2 * p.semilength - (k + 2) = 2 * p.semilength - 2 - k := by omega
  have hadd : 2 * p.semilength - 2 - k + 2 = (2 * p.semilength - 2 - k + 1) + 1 := rfl
  rw [hsub, hadd]
  omega

/-- A step index `i` begins a valley `DU` at ordinate `h` in `p` (an `h`-valley) when
`p.toList[i] = D`, `p.toList[i + 1] = U`, and the down step reaches height
`p.height (i + 1) = h`. -/
def IsValleyAtHeight (p : DyckWord) (h i : ℕ) : Prop :=
  ∃ hi : i + 1 < p.toList.length,
    p.toList[i]'(Nat.lt_of_succ_lt hi) = D ∧ p.toList[i + 1]'hi = U ∧ p.height (i + 1) = h

/-- Definitional expansion of `PaperLib.DyckWord.IsValleyAtHeight`. -/
theorem isValleyAtHeight_def (p : DyckWord) (h i : ℕ) :
    IsValleyAtHeight p h i ↔
      ∃ hi : i + 1 < p.toList.length,
        p.toList[i]'(Nat.lt_of_succ_lt hi) = D ∧ p.toList[i + 1]'hi = U ∧
          p.height (i + 1) = h :=
  Iff.rfl

/-- Option-based characterization of `PaperLib.DyckWord.IsValleyAtHeight`. -/
theorem isValleyAtHeight_iff {p : DyckWord} {h i : ℕ} :
    IsValleyAtHeight p h i ↔
      p.toList[i]? = some D ∧ p.toList[i + 1]? = some U ∧ p.height (i + 1) = h := by
  constructor
  · rintro ⟨hi, hD, hU, hh⟩
    rw [List.getElem?_eq_getElem (Nat.lt_of_succ_lt hi), List.getElem?_eq_getElem hi, hD, hU]
    exact ⟨rfl, rfl, hh⟩
  · rintro ⟨hD, hU, hh⟩
    obtain ⟨hi, hU'⟩ := List.getElem?_eq_some_iff.mp hU
    obtain ⟨_, hD'⟩ := List.getElem?_eq_some_iff.mp hD
    exact ⟨hi, hD', hU', hh⟩

/-- Decidability of `PaperLib.DyckWord.IsValleyAtHeight`. -/
instance instDecidableIsValleyAtHeight (p : DyckWord) (h i : ℕ) :
    Decidable (IsValleyAtHeight p h i) :=
  decidable_of_iff
    (p.toList[i]? = some D ∧ p.toList[i + 1]? = some U ∧ p.height (i + 1) = h)
    isValleyAtHeight_iff.symm

/-- `IsValleyAtHeight p h i` holds if and only if `IsValley p i` and `p.height (i + 1) = h`. -/
theorem isValleyAtHeight_iff_isValley_and_height (p : DyckWord) (h i : ℕ) :
    IsValleyAtHeight p h i ↔ IsValley p i ∧ p.height (i + 1) = h := by
  rw [isValleyAtHeight_iff, isValley_def, and_assoc]

@[simp]
theorem not_isValleyAtHeight_zero_word (h i : ℕ) : ¬ IsValleyAtHeight (0 : DyckWord) h i := by
  intro hv
  obtain ⟨hlt, _⟩ := hv
  rw [toList_zero_eq, List.length_nil] at hlt
  omega

/-- Reflection symmetry for `h`-valleys under `DyckWord.reflect`. -/
theorem isValleyAtHeight_reflect_iff (p : DyckWord) (h : ℕ) {k : ℕ}
    (hk : k + 1 < 2 * p.semilength) :
    IsValleyAtHeight (reflect p) h k ↔ IsValleyAtHeight p h (2 * p.semilength - 2 - k) := by
  rw [isValleyAtHeight_iff_isValley_and_height, isValleyAtHeight_iff_isValley_and_height,
    isValley_reflect_iff p hk, height_reflect p (by omega)]
  have hsub : 2 * p.semilength - (k + 1) = 2 * p.semilength - 2 - k + 1 := by omega
  rw [hsub]

/-- Run of `k` consecutive `h`-peaks starting at step index `i`
(at indices `i, i + 2, …, i + 2 * (k - 1)`). -/
def ConsecPeaksAt (p : DyckWord) (h k i : ℕ) : Prop :=
  ∀ j < k, IsPeakAtHeight p h (i + 2 * j)

/-- Definitional expansion of `PaperLib.DyckWord.ConsecPeaksAt`. -/
theorem consecPeaksAt_def (p : DyckWord) (h k i : ℕ) :
    ConsecPeaksAt p h k i ↔ ∀ j < k, IsPeakAtHeight p h (i + 2 * j) :=
  Iff.rfl

/-- Decidability of `PaperLib.DyckWord.ConsecPeaksAt`. -/
instance instDecidableConsecPeaksAt (p : DyckWord) (h k i : ℕ) :
    Decidable (ConsecPeaksAt p h k i) :=
  inferInstanceAs (Decidable (∀ j < k, IsPeakAtHeight p h (i + 2 * j)))

@[simp]
theorem consecPeaksAt_zero (p : DyckWord) (h i : ℕ) : ConsecPeaksAt p h 0 i := fun _ hj ↦
  absurd hj (Nat.not_lt_zero _)

/-- Inductive unfolding of `ConsecPeaksAt` at `k + 1`. -/
theorem consecPeaksAt_succ_iff {p : DyckWord} {h k i : ℕ} :
    ConsecPeaksAt p h (k + 1) i ↔ IsPeakAtHeight p h i ∧ ConsecPeaksAt p h k (i + 2) := by
  refine ⟨fun hc ↦ ⟨by simpa using hc 0 (Nat.succ_pos k), fun j hj ↦ ?_⟩, fun ⟨h0, htail⟩ j hj ↦ ?_⟩
  · have hidx : i + 2 + 2 * j = i + 2 * (j + 1) := by omega
    rw [hidx]
    exact hc (j + 1) (Nat.succ_lt_succ hj)
  · rcases j with _ | j
    · simpa using h0
    · have hidx : i + 2 * (j + 1) = i + 2 + 2 * j := by omega
      rw [hidx]
      exact htail j (Nat.lt_of_succ_lt_succ hj)

/-- Monotonicity of `PaperLib.DyckWord.ConsecPeaksAt` in the run length `k`. -/
theorem consecPeaksAt_mono {p : DyckWord} {h k₁ k₂ i : ℕ} (hk : k₁ ≤ k₂)
    (hc : ConsecPeaksAt p h k₂ i) : ConsecPeaksAt p h k₁ i := fun j hj ↦
  hc j (lt_of_lt_of_le hj hk)

/-- Run of `v` consecutive `h`-valleys starting at step index `i`
(at indices `i, i + 2, …, i + 2 * (v - 1)`). -/
def ConsecValleysAt (p : DyckWord) (h v i : ℕ) : Prop :=
  ∀ j < v, IsValleyAtHeight p h (i + 2 * j)

/-- Definitional expansion of `PaperLib.DyckWord.ConsecValleysAt`. -/
theorem consecValleysAt_def (p : DyckWord) (h v i : ℕ) :
    ConsecValleysAt p h v i ↔ ∀ j < v, IsValleyAtHeight p h (i + 2 * j) :=
  Iff.rfl

/-- Decidability of `PaperLib.DyckWord.ConsecValleysAt`. -/
instance instDecidableConsecValleysAt (p : DyckWord) (h v i : ℕ) :
    Decidable (ConsecValleysAt p h v i) :=
  inferInstanceAs (Decidable (∀ j < v, IsValleyAtHeight p h (i + 2 * j)))

@[simp]
theorem consecValleysAt_zero (p : DyckWord) (h i : ℕ) : ConsecValleysAt p h 0 i := fun _ hj ↦
  absurd hj (Nat.not_lt_zero _)

/-- Inductive unfolding of `ConsecValleysAt` at `v + 1`. -/
theorem consecValleysAt_succ_iff {p : DyckWord} {h v i : ℕ} :
    ConsecValleysAt p h (v + 1) i ↔ IsValleyAtHeight p h i ∧ ConsecValleysAt p h v (i + 2) := by
  refine ⟨fun hc ↦ ⟨by simpa using hc 0 (Nat.succ_pos v), fun j hj ↦ ?_⟩, fun ⟨h0, htail⟩ j hj ↦ ?_⟩
  · have hidx : i + 2 + 2 * j = i + 2 * (j + 1) := by omega
    rw [hidx]
    exact hc (j + 1) (Nat.succ_lt_succ hj)
  · rcases j with _ | j
    · simpa using h0
    · have hidx : i + 2 * (j + 1) = i + 2 + 2 * j := by omega
      rw [hidx]
      exact htail j (Nat.lt_of_succ_lt_succ hj)

/-- Monotonicity of `PaperLib.DyckWord.ConsecValleysAt` in the run length `v`. -/
theorem consecValleysAt_mono {p : DyckWord} {h v₁ v₂ i : ℕ} (hv : v₁ ≤ v₂)
    (hc : ConsecValleysAt p h v₂ i) : ConsecValleysAt p h v₁ i := fun j hj ↦
  hc j (lt_of_lt_of_le hj hv)

/-- If `p` has a peak at height `h` starting at `i`, then `p.height i = h` and
`p.height (i + 1) = h + 1`. -/
theorem height_of_isPeakAtHeight {p : DyckWord} {h i : ℕ} (hp : IsPeakAtHeight p h i) :
    p.height i = h ∧ p.height (i + 1) = h + 1 := by
  obtain ⟨hlt, hU, hD, hh⟩ := hp
  have hu : p.height (i + 1) = p.height i + 1 := height_succ_of_U (by omega) hU
  have hd : p.height (i + 1) = p.height (i + 2) + 1 := height_eq_succ_of_D hlt hD
  omega

/-- Alternating words `zigZag m` have height at most `1` and therefore contain no `1`-peaks. -/
theorem not_isPeakAtHeight_one_zigZag (m i : ℕ) : ¬ IsPeakAtHeight (zigZag m) 1 i := by
  intro hp
  have hh := (height_of_isPeakAtHeight hp).2
  have hmax : (zigZag m).height (i + 1) ≤ 1 :=
    (heightBounded_def _ _).mp (heightBounded_zigZag_one m) (i + 1)
  omega

/-- On the suffix `p.toList.length ≤ i`, peaks of `p + r` at height `h` correspond to peaks of `r`
at `i - p.toList.length`. -/
theorem isPeakAtHeight_add_right_iff {p r : DyckWord} {h i : ℕ} (hi : p.toList.length ≤ i) :
    IsPeakAtHeight (p + r) h i ↔ IsPeakAtHeight r h (i - p.toList.length) := by
  have hadd : (p + r).toList = p.toList ++ r.toList := rfl
  have hlen : (p + r).toList.length = p.toList.length + r.toList.length := List.length_append
  have hi1 : p.toList.length ≤ i + 1 := by omega
  have hi2 : p.toList.length ≤ i + 2 := by omega
  have hsub1 : i + 1 - p.toList.length = i - p.toList.length + 1 := by omega
  have hsub2 : i + 2 - p.toList.length = i - p.toList.length + 2 := by omega
  constructor
  · rintro ⟨hlt, hU, hD, hh⟩
    refine ⟨by omega, ?_, ?_, ?_⟩
    · rwa [List.getElem_of_eq hadd (by omega), List.getElem_append_right hi] at hU
    · rw [List.getElem_of_eq hadd hlt, List.getElem_append_right hi1] at hD
      simpa [hsub1] using hD
    · rwa [height_add_right hi2, hsub2] at hh
  · rintro ⟨hlt', hU, hD, hh⟩
    refine ⟨by omega, ?_, ?_, ?_⟩
    · rw [List.getElem_of_eq hadd (by omega), List.getElem_append_right hi]
      exact hU
    · rw [List.getElem_of_eq hadd (by omega), List.getElem_append_right hi1]
      simpa [hsub1] using hD
    · rwa [height_add_right hi2, hsub2]

/-- On the suffix `p.toList.length ≤ i`, valleys of `p + r` at height `h` correspond to valleys of
`r` at `i - p.toList.length`. -/
theorem isValleyAtHeight_add_right_iff {p r : DyckWord} {h i : ℕ} (hi : p.toList.length ≤ i) :
    IsValleyAtHeight (p + r) h i ↔ IsValleyAtHeight r h (i - p.toList.length) := by
  have hadd : (p + r).toList = p.toList ++ r.toList := rfl
  have hlen : (p + r).toList.length = p.toList.length + r.toList.length := List.length_append
  have hi1 : p.toList.length ≤ i + 1 := by omega
  have hsub1 : i + 1 - p.toList.length = i - p.toList.length + 1 := by omega
  constructor
  · rintro ⟨hlt, hD, hU, hh⟩
    refine ⟨by omega, ?_, ?_, ?_⟩
    · rwa [List.getElem_of_eq hadd (by omega), List.getElem_append_right hi] at hD
    · rw [List.getElem_of_eq hadd hlt, List.getElem_append_right hi1] at hU
      simpa [hsub1] using hU
    · rwa [height_add_right hi1, hsub1] at hh
  · rintro ⟨hlt', hD, hU, hh⟩
    refine ⟨by omega, ?_, ?_, ?_⟩
    · rw [List.getElem_of_eq hadd (by omega), List.getElem_append_right hi]
      exact hD
    · rw [List.getElem_of_eq hadd (by omega), List.getElem_append_right hi1]
      simpa [hsub1] using hU
    · rwa [height_add_right hi1, hsub1]

/-- Consecutive peak runs on the suffix `p.toList.length ≤ i` shift cleanly across `p + r`. -/
theorem consecPeaksAt_add_right_iff {p r : DyckWord} {h k i : ℕ} (hi : p.toList.length ≤ i) :
    ConsecPeaksAt (p + r) h k i ↔ ConsecPeaksAt r h k (i - p.toList.length) := by
  refine forall₂_congr fun j _ ↦ ?_
  have hij : p.toList.length ≤ i + 2 * j := by omega
  have hsub : i + 2 * j - p.toList.length = i - p.toList.length + 2 * j := by omega
  rw [isPeakAtHeight_add_right_iff hij, hsub]

/-- Consecutive valley runs on the suffix `p.toList.length ≤ i` shift cleanly across `p + r`. -/
theorem consecValleysAt_add_right_iff {p r : DyckWord} {h v i : ℕ} (hi : p.toList.length ≤ i) :
    ConsecValleysAt (p + r) h v i ↔ ConsecValleysAt r h v (i - p.toList.length) := by
  refine forall₂_congr fun j _ ↦ ?_
  have hij : p.toList.length ≤ i + 2 * j := by omega
  have hsub : i + 2 * j - p.toList.length = i - p.toList.length + 2 * j := by omega
  rw [isValleyAtHeight_add_right_iff hij, hsub]

/-! ### Peak–valley duality at height at most `2` -/

/-- Two adjacent `1`-peaks at `i` and `i + 2` enclose a `1`-valley at `i + 1`. -/
theorem isValleyAtHeight_one_of_adj_peaks {p : DyckWord} {i : ℕ}
    (hp₁ : IsPeakAtHeight p 1 i) (hp₂ : IsPeakAtHeight p 1 (i + 2)) :
    IsValleyAtHeight p 1 (i + 1) := by
  obtain ⟨_, _, hD₁, hh₁⟩ := hp₁
  obtain ⟨hlt₂, hU₂, _, _⟩ := hp₂
  exact ⟨by omega, hD₁, hU₂, hh₁⟩

/-- In a Dyck path of height at most `2`, every `1`-valley at index `j` satisfies `1 ≤ j` and is
flanked by `1`-peaks at `j - 1` and `j + 1`. -/
theorem isPeakAtHeight_one_of_isValleyAtHeight_one {p : DyckWord} {j : ℕ}
    (hmax : HeightBounded 2 p) (hv : IsValleyAtHeight p 1 j) :
    1 ≤ j ∧ IsPeakAtHeight p 1 (j - 1) ∧ IsPeakAtHeight p 1 (j + 1) := by
  obtain ⟨hlt, hD, hU, hh⟩ := hv
  have hj0 : 1 ≤ j := by
    rcases j with _ | j
    · have hpos := height_pos_of_D (by omega : 0 < p.toList.length) hD
      rw [height_zero] at hpos
      omega
    · omega
  have hjh : p.height j = 2 := by
    have hd := height_eq_succ_of_D (by omega) hD
    omega
  have hprevU : p.toList[j - 1] = U := by
    rcases DyckStep.dichotomy (p.toList[j - 1]) with hstep | hstep
    · exact hstep
    · have hd := height_eq_succ_of_D (by omega : j - 1 < p.toList.length) hstep
      have hsub : j - 1 + 1 = j := by omega
      rw [hsub, hjh] at hd
      have hbound : p.height (j - 1) ≤ 2 := (heightBounded_def _ _).mp hmax (j - 1)
      omega
  have hpeakL : IsPeakAtHeight p 1 (j - 1) :=
    ⟨by omega, hprevU, by simpa [show j - 1 + 1 = j by omega] using hD,
      by simpa [show j - 1 + 2 = j + 1 by omega] using hh⟩
  have hj2h : p.height (j + 2) = 2 := by
    have hu : p.height (j + 2) = p.height (j + 1) + 1 := height_succ_of_U hlt hU
    omega
  have hj2lt : j + 2 < p.toList.length := by
    by_contra hge
    have hzero := height_eq_zero_of_ge p (by rw [p.two_mul_semilength_eq_length]; omega :
      2 * p.semilength ≤ j + 2)
    omega
  have hnextD : p.toList[j + 2] = D := by
    rcases DyckStep.dichotomy (p.toList[j + 2]) with hstep | hstep
    · have hu : p.height (j + 3) = p.height (j + 2) + 1 := height_succ_of_U hj2lt hstep
      have hbound : p.height (j + 3) ≤ 2 := (heightBounded_def _ _).mp hmax (j + 3)
      omega
    · exact hstep
  have hpeakR : IsPeakAtHeight p 1 (j + 1) :=
    ⟨hj2lt, hU, hnextD, by
      have hd : p.height (j + 2) = p.height (j + 1 + 2) + 1 := height_eq_succ_of_D hj2lt hnextD
      omega⟩
  exact ⟨hj0, hpeakL, hpeakR⟩

/-- Any run of `q + 1` consecutive `1`-peaks starting at step index `i` encloses a run of `q`
consecutive `1`-valleys starting at `i + 1`. -/
theorem consecValleysAt_one_of_consecPeaksAt_one {p : DyckWord} {q i : ℕ}
    (hp : ConsecPeaksAt p 1 (q + 1) i) :
    ConsecValleysAt p 1 q (i + 1) := by
  intro k hk
  have hp₁ : IsPeakAtHeight p 1 (i + 2 * k) := hp k (Nat.lt_succ_of_lt hk)
  have hp₂ : IsPeakAtHeight p 1 (i + 2 * k + 2) := by
    have hidx : i + 2 * k + 2 = i + 2 * (k + 1) := by omega
    rw [hidx]
    exact hp (k + 1) (Nat.succ_lt_succ hk)
  have hv := isValleyAtHeight_one_of_adj_peaks hp₁ hp₂
  have hidx : i + 1 + 2 * k = i + 2 * k + 1 := by omega
  rwa [hidx]

/-- In a Dyck path of height at most `2`, any run of `q ≥ 1` consecutive `1`-valleys starting at
step index `j` satisfies `1 ≤ j` and is flanked by a run of `q + 1` consecutive `1`-peaks starting
at `j - 1`. -/
theorem consecPeaksAt_one_of_consecValleysAt_one {p : DyckWord} {q j : ℕ}
    (hmax : HeightBounded 2 p) (hq : 1 ≤ q) (hv : ConsecValleysAt p 1 q j) :
    1 ≤ j ∧ ConsecPeaksAt p 1 (q + 1) (j - 1) := by
  have hv0 : IsValleyAtHeight p 1 j := by simpa using hv 0 hq
  have hj1 : 1 ≤ j := (isPeakAtHeight_one_of_isValleyAtHeight_one hmax hv0).1
  refine ⟨hj1, fun k hk ↦ ?_⟩
  rcases lt_or_eq_of_le (Nat.le_of_lt_succ hk) with hlt | rfl
  · have hvk := isPeakAtHeight_one_of_isValleyAtHeight_one hmax (hv k hlt)
    have hidx : j - 1 + 2 * k = j + 2 * k - 1 := by omega
    rw [hidx]
    exact hvk.2.1
  · have hvlast := isPeakAtHeight_one_of_isValleyAtHeight_one hmax (hv (k - 1) (by omega))
    have hidx : j - 1 + 2 * k = j + 2 * (k - 1) + 1 := by omega
    rw [hidx]
    exact hvlast.2.2

/-- In a Dyck path of height at most `2` with `1 ≤ q`, avoiding `q + 1` consecutive `1`-peaks is
equivalent to avoiding `q` consecutive `1`-valleys. -/
theorem forall_not_consecPeaksAt_one_iff_forall_not_consecValleysAt_one {p : DyckWord} {q : ℕ}
    (hmax : HeightBounded 2 p) (hq : 1 ≤ q) :
    (∀ i : ℕ, ¬ ConsecPeaksAt p 1 (q + 1) i) ↔ ∀ i : ℕ, ¬ ConsecValleysAt p 1 q i := by
  refine ⟨fun hpeaks j hv ↦ ?_, fun hvalleys i hp ↦ ?_⟩
  · obtain ⟨_, hp⟩ := consecPeaksAt_one_of_consecValleysAt_one hmax hq hv
    exact hpeaks (j - 1) hp
  · exact hvalleys (i + 1) (consecValleysAt_one_of_consecPeaksAt_one hp)

/-- In a Dyck path `p` of height at most `2` avoiding `q + 1` consecutive `1`-peaks (`1 ≤ q`), any
block of `q` consecutive `1`-peaks starting at `i` either terminates the path
(`i + 2 * q + 1 = p.toList.length`) or is immediately followed by a `0`-valley at `i + 2 * q`. -/
theorem isValleyAtHeight_zero_or_end_of_consecPeaksAt_one {p : DyckWord} {q i : ℕ}
    (hmax : HeightBounded 2 p) (hq : 1 ≤ q) (hno : ∀ j : ℕ, ¬ ConsecPeaksAt p 1 (q + 1) j)
    (hc : ConsecPeaksAt p 1 q i) :
    i + 2 * q + 1 = p.toList.length ∨ IsValleyAtHeight p 0 (i + 2 * q) := by
  have hlast : IsPeakAtHeight p 1 (i + 2 * (q - 1)) := hc (q - 1) (by omega)
  obtain ⟨hlt_last, _, _, hh_last⟩ := hlast
  have hidx1 : i + 2 * (q - 1) + 2 = i + 2 * q := by omega
  rw [hidx1] at hh_last
  have hlt_next : i + 2 * q < p.toList.length := by
    by_contra! hge
    have h0 := height_eq_zero_of_ge p (k := i + 2 * q)
      (by rw [p.two_mul_semilength_eq_length]; exact hge)
    omega
  have hstepD : p.toList[i + 2 * q] = D := by
    rcases DyckStep.dichotomy p.toList[i + 2 * q] with hU | hD
    · have h2 : p.height (i + 2 * q + 1) = 2 := by
        rw [height_succ_of_U hlt_next hU, hh_last]
      have hlt_after : i + 2 * q + 1 < p.toList.length := by
        by_contra! hge
        have h0 := height_eq_zero_of_ge p (k := i + 2 * q + 1)
          (by rw [p.two_mul_semilength_eq_length]; exact hge)
        omega
      have hstepD' : p.toList[i + 2 * q + 1] = D := by
        rcases DyckStep.dichotomy p.toList[i + 2 * q + 1] with hU' | hD'
        · have h3 := height_succ_of_U hlt_after hU'
          have hbd := (heightBounded_def _ _).mp hmax (i + 2 * q + 1 + 1)
          omega
        · exact hD'
      have hpeak_next : IsPeakAtHeight p 1 (i + 2 * q) :=
        ⟨hlt_after, hU, hstepD', by rw [height_succ_of_D hlt_after hstepD', h2]⟩
      exact absurd (consecPeaksAt_succ_iff.mpr ⟨by simpa using hc 0 hq, fun k hk ↦ by
        rcases lt_or_eq_of_le (by omega : k ≤ q - 1) with hlt | rfl
        · have hstep := hc (k + 1) (by omega)
          have hsub : i + 2 + 2 * k = i + 2 * (k + 1) := by omega
          rwa [hsub]
        · have hsub : i + 2 + 2 * (q - 1) = i + 2 * q := by omega
          rwa [hsub]⟩) (hno i)
    · exact hD
  have hheight0 : p.height (i + 2 * q + 1) = 0 := by
    rw [height_succ_of_D hlt_next hstepD, hh_last]
  rcases eq_or_lt_of_le (by omega : i + 2 * q + 1 ≤ p.toList.length) with hend | hcont
  · exact Or.inl hend
  · refine Or.inr ⟨hcont, hstepD, ?_, hheight0⟩
    rcases DyckStep.dichotomy p.toList[i + 2 * q + 1] with hU | hD
    · exact hU
    · have hpos := height_pos_of_D hcont hD
      omega

/-! ### Non-vacuity and sharpness witnesses -/

/-- Positive witness for `PaperLib.DyckWord.elev`: `elev 1` (`UUDD`) has semilength `2` and height
bounded by `2`. -/
private theorem exists_elev_semilength_two :
    ∃ p : DyckWord, p.semilength = 2 ∧ HeightBounded 2 p ∧ p = elev 1 :=
  ⟨elev 1, semilength_elev 1, heightBounded_two_elev 1, rfl⟩

/-- Positive witness for `PaperLib.DyckWord.IsValley` at height `1`: `elev 2` (`UUDUDD`) has
semilength `3` and a `1`-valley at index `2`. -/
private theorem exists_isValley_two :
    ∃ p : DyckWord, p.semilength = 3 ∧ IsValley p 2 ∧ IsValleyAtHeight p 1 2 := by
  refine ⟨elev 2, semilength_elev 2, ?_, ?_⟩
  · rw [isValley_iff]
    refine ⟨by rw [length_toList_elev]; omega, ?_, ?_⟩
    · have hs := getElem_elev_add_left (k := 2) (r := 0) (i := 2) (by omega)
        (by rw [toList_add_eq, List.length_append, length_toList_elev]; omega)
      simpa using hs
    · have hs := getElem_elev_add_left (k := 2) (r := 0) (i := 3) (by omega)
        (by rw [toList_add_eq, List.length_append, length_toList_elev]; omega)
      simpa using hs
  · refine ⟨by rw [length_toList_elev]; omega, ?_, ?_, ?_⟩
    · have hs := getElem_elev_add_left (k := 2) (r := 0) (i := 2) (by omega)
        (by rw [toList_add_eq, List.length_append, length_toList_elev]; omega)
      simpa using hs
    · have hs := getElem_elev_add_left (k := 2) (r := 0) (i := 3) (by omega)
        (by rw [toList_add_eq, List.length_append, length_toList_elev]; omega)
      simpa using hs
    · have hh := height_elev_add_left (k := 2) (r := 0) (i := 3) (by omega)
      simpa using hh

/-- Sharpness witness for `consecPeaksAt_one_of_consecValleysAt_one`: the height-`3` Dyck word
`(0.nest + 0.nest.nest).nest` (`UUDUUDDD`) has a `1`-valley at step `2`, yet its step `3` is `U`
at height `2` (`IsPeak` at height `2`, not `1`), so `HeightBounded 2` cannot be omitted. -/
theorem exists_consecValleysAt_one_not_consecPeaksAt_one_height_three :
    ∃ p : DyckWord, HeightBounded 3 p ∧ ¬ HeightBounded 2 p ∧
      IsValleyAtHeight p 1 2 ∧ ¬ ConsecPeaksAt p 1 2 1 := by
  let q : DyckWord := (0 : DyckWord).nest + (0 : DyckWord).nest.nest
  let p : DyckWord := q.nest
  have hq_len : q.toList.length = 6 := by
    change ((0 : DyckWord).nest + (0 : DyckWord).nest.nest).toList.length = 6
    rw [toList_add_eq, List.length_append, toList_nest_eq, toList_nest_eq, toList_nest_eq,
      toList_zero_eq]
    rfl
  have hp_list : p.toList = [U, U, D, U, U, D, D, D] := by
    change q.nest.toList = _
    rw [toList_nest_eq, show q.toList = [U, D, U, U, D, D] from rfl]
    rfl
  have hq_bd : HeightBounded 2 q := (heightBounded_add_iff 2 _ _).mpr
    ⟨(heightBounded_nest_iff 1 0).mpr (heightBounded_zero_left 1),
      (heightBounded_nest_iff 1 _).mpr
        ((heightBounded_nest_iff 0 0).mpr (heightBounded_zero_left 0))⟩
  have hp_bd : HeightBounded 3 p := (heightBounded_nest_iff 2 q).mpr hq_bd
  have hp_not2 : ¬ HeightBounded 2 p := by
    intro h2
    have h4 := (heightBounded_def _ _).mp h2 5
    have hq4 : q.height 4 = 2 := by
      change ((0 : DyckWord).nest + (0 : DyckWord).nest.nest).height 4 = 2
      rw [height_add_of_ge _ _ (by simp), show (2 : ℕ) * (0 : DyckWord).nest.semilength = 2 by simp,
        show (4 : ℕ) - 2 = 2 by rfl,
        height_nest_succ _ (by simp [toList_nest_eq, toList_zero_eq]),
        height_nest_succ 0 (by simp [toList_zero_eq]), height_zero]
    rw [show p = q.nest from rfl, height_nest_succ q (by omega), hq4] at h4
    omega
  have hp_val : IsValleyAtHeight p 1 2 := by
    rw [isValleyAtHeight_iff]
    refine ⟨by rw [hp_list]; rfl, by rw [hp_list]; rfl, ?_⟩
    have hq2 : q.height 2 = 0 := by
      change ((0 : DyckWord).nest + (0 : DyckWord).nest.nest).height 2 = 0
      rw [height_add_of_ge _ _ (by simp), show (2 : ℕ) * (0 : DyckWord).nest.semilength = 2 by simp,
        Nat.sub_self, height_zero]
    rw [show p = q.nest from rfl, height_nest_succ q (by omega), hq2]
  have hp_not_peaks : ¬ ConsecPeaksAt p 1 2 1 := by
    intro hc
    have hp3 : IsPeakAtHeight p 1 3 := hc 1 (by decide)
    rw [isPeakAtHeight_iff] at hp3
    rw [hp_list] at hp3
    cases hp3.2.1
  exact ⟨p, hp_bd, hp_not2, hp_val, hp_not_peaks⟩

end PaperLib.DyckWord

end
