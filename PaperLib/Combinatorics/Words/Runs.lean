module

public import PaperLib.Combinatorics.Words.PrimitiveCount
public import Mathlib.Algebra.Order.Field.Rat

import Mathlib.Tactic.Linarith

/-!
# Positional Runs, Primitive Period Representatives, and Major-Run Uniqueness

This module develops positional factor slices (`List.slice`), maximal `p`-periodic factor
occurrences (`List.IsRun`, positional runs), primitive period prefix and suffix representatives of
`p`-periodic words, and major runs (`List.IsMajorRun`) on `List α` over an arbitrary alphabet `α`.

## Main declarations

- `List.slice`, `List.slice_def`, `List.length_slice`, `List.getElem_slice`, `List.slice_infix`,
  `List.slice_zero_right`, `List.slice_full`, `List.slice_eq_append`, `List.take_slice`,
  `List.drop_slice`:
  half-open positional factor slices `v[l..r)` and their concatenation, prefix, and suffix laws.
- `List.HasBoundedPeriod.of_infix_dvd`, `List.hasBoundedPeriod_slice_union`,
  `List.isPPeriodic_slice_union`:
  extending divisor periods from factors of length at least `p` and gluing overlapping
  `p`-periodic slices.
- `List.IsRun`, `List.isRun_def`, `List.isRun_iff`, `List.IsRun.le`, `List.IsRun.le_length`,
  `List.IsRun.pos`, `List.IsRun.hasBoundedPeriod`, `List.IsRun.two_mul_le`,
  `List.isRun_iff_boundary_mismatch`, `List.isRun_iff_isPPeriodic_eq`,
  `List.exists_isRun_of_isPPeriodic`, `List.exists_isRun_of_hasBoundedPeriod`,
  `List.IsRun.eq_of_overlap`:
  positional runs, boundary-mismatch characterization, constructive decidability under
  `[DecidableEq α]`, existence from any `p`-periodic or doubly periodic factor, and uniqueness of
  sufficiently overlapping same-period runs.
- `List.HasBoundedPeriod.eq_of_drop_sub_eq`, `List.isPrimitive_take_of_isPPeriodic`,
  `List.isPrimitive_slice_suffix_of_isPPeriodic`, `List.IsPPeriodic.eq_of_take_eq`,
  `List.IsPPeriodic.eq_of_drop_sub_eq`:
  primitivity of minimal-period prefix and suffix representatives of `p`-periodic words and unique
  determination from length and period-length prefix or suffix.
- `List.IsMajorRun`, `List.isMajorRun_def`, `List.isMajorRun_iff`, `List.isMajorRun_iff_rat`,
  `List.majorRun_unique`:
  major runs (`|v| + 2 * p ≤ 2 * (r - l)`, equivalently `|v| / 2 + p ≤ r - l` in `ℚ`) and the
  uniqueness theorem asserting that every word admits at most one major run.
- `List.isMajorRun_witness_full`, `List.isMajorRun_witness`, `List.not_isRun_proper_subinterval`,
  `List.not_isMajorRun_of_isRun_witness`:
  concrete binary witnesses over `Fin 2` demonstrating non-vacuity, strict interior boundaries,
  non-maximality of proper subintervals, and sharpness of the major-run length threshold.

## References

* Shay Golan, Arseny M. Shur, *Expected Density of Random Minimizers*, arXiv:2410.16968 (2024)
  (source licensed under CC BY 4.0).
-/

@[expose] public section

namespace List

/-! ### Contiguous factor slices -/

section Slices

variable {α : Type*}

/-- The half-open contiguous slice of `v` on indices `[l, r)`, defined as
`(v.drop l).take (r - l)`. -/
def slice (v : List α) (l r : ℕ) : List α :=
  (v.drop l).take (r - l)

lemma slice_def (v : List α) (l r : ℕ) : v.slice l r = (v.drop l).take (r - l) :=
  rfl

/-- Exact length of the slice `v.slice l r`. -/
@[simp, grind =] lemma length_slice (v : List α) (l r : ℕ) :
    (v.slice l r).length = min (r - l) (v.length - l) := by
  simp only [slice, length_take, length_drop]

/-- When `r ≤ v.length`, the slice `v.slice l r` has length `r - l`. -/
lemma length_slice_of_le {v : List α} {l r : ℕ} (hr : r ≤ v.length) :
    (v.slice l r).length = r - l := by
  rw [length_slice]
  omega

/-- The length of `v.slice l r` is at most `r - l`. -/
lemma length_slice_le (v : List α) (l r : ℕ) : (v.slice l r).length ≤ r - l := by
  rw [length_slice]
  exact Nat.min_le_left _ _

/-- The length of `v.slice l r` is at most `v.length`. -/
lemma length_slice_le_length (v : List α) (l r : ℕ) : (v.slice l r).length ≤ v.length := by
  rw [length_slice]
  exact (Nat.min_le_right _ _).trans (Nat.sub_le _ _)

/-- Element access in a slice `v.slice l r`: `(v.slice l r)[i] = v[l + i]`. -/
@[simp, grind =] lemma getElem_slice (v : List α) (l r i : ℕ) (hi : i < (v.slice l r).length) :
    (v.slice l r)[i] = v[l + i]'(by simp only [length_slice] at hi; omega) := by
  simp only [slice, getElem_take, getElem_drop]

private lemma getElem?_slice (v : List α) (l r i : ℕ) :
    (v.slice l r)[i]? = if i < r - l then v[l + i]? else none := by
  simp only [slice, getElem?_take, getElem?_drop]

/-- Every slice `v.slice l r` is a contiguous infix of `v`. -/
lemma slice_infix (v : List α) (l r : ℕ) : v.slice l r <:+: v :=
  (take_prefix (r - l) (v.drop l)).isInfix.trans (drop_suffix l v).isInfix

/-- Any slice ending at `0` is empty. -/
@[grind =] lemma slice_zero_right (v : List α) (l : ℕ) : v.slice l 0 = [] := by
  simp only [slice, Nat.zero_sub, take_zero]

/-- Any slice with `r ≤ l` is empty. -/
@[simp, grind =] lemma slice_of_le (v : List α) {l r : ℕ} (h : r ≤ l) : v.slice l r = [] := by
  simp only [slice, Nat.sub_eq_zero_of_le h, take_zero]

/-- The diagonal slice `v.slice l l` is empty. -/
lemma slice_self (v : List α) (l : ℕ) : v.slice l l = [] :=
  slice_of_le v le_rfl

/-- A slice starting at `0` is a prefix `v.take r`. -/
@[simp, grind =] lemma slice_zero_left (v : List α) (r : ℕ) : v.slice 0 r = v.take r := by
  simp only [slice, drop_zero, Nat.sub_zero]

/-- The full slice `v.slice 0 v.length` recovers `v`. -/
@[grind =] lemma slice_full (v : List α) : v.slice 0 v.length = v := by
  simp only [slice_zero_left, take_length]

/-- A slice `v.slice l r` is nonempty when `l < r` and `l < v.length`. -/
lemma slice_ne_nil_of_lt {v : List α} {l r : ℕ} (hlr : l < r) (hlv : l < v.length) :
    v.slice l r ≠ [] :=
  ne_nil_of_length_pos (by rw [length_slice]; omega)

/-- Characterization of when `v.slice l r` is empty. -/
lemma slice_eq_nil_iff {v : List α} {l r : ℕ} : v.slice l r = [] ↔ r ≤ l ∨ v.length ≤ l := by
  rw [← length_eq_zero_iff, length_slice]
  omega

/-- Taking a prefix and appending an adjacent slice yields the longer prefix. -/
lemma take_append_slice (v : List α) {l r : ℕ} (hlr : l ≤ r) :
    v.take l ++ v.slice l r = v.take r := by
  rw [slice_def]
  have h1 : (v.take r).take l = v.take l := by rw [take_take, Nat.min_eq_left hlr]
  have h2 : (v.take r).drop l = (v.drop l).take (r - l) := drop_take
  rw [← h1, ← h2, take_append_drop]

/-- Decomposition of `v` around a slice `[l, r)` for `l ≤ r`. -/
lemma take_append_slice_append_drop (v : List α) {l r : ℕ} (hlr : l ≤ r) :
    v.take l ++ v.slice l r ++ v.drop r = v := by
  rw [take_append_slice v hlr, take_append_drop]

/-- Splitting a slice at an intermediate index `l ≤ m ≤ r`. -/
lemma slice_eq_append (v : List α) {l m r : ℕ} (hlm : l ≤ m) (hmr : m ≤ r) :
    v.slice l r = v.slice l m ++ v.slice m r := by
  refine ext_getElem (by simp only [length_append, length_slice]; omega) fun i hi₁ hi₂ ↦ ?_
  simp only [length_append, length_slice] at hi₁ hi₂
  rw [getElem_slice]
  by_cases him : i < (v.slice l m).length
  · rw [getElem_append_left him, getElem_slice]
  · rw [getElem_append_right (Nat.le_of_not_lt him), getElem_slice]
    congr 1
    simp only [length_slice] at hi₁ him ⊢
    omega

/-- Taking a prefix of length `m` from `v.slice l r`. -/
lemma take_slice (v : List α) (l r m : ℕ) : (v.slice l r).take m = v.slice l (min r (l + m)) := by
  simp only [slice, take_take]
  congr 1
  omega

/-- When `l + m ≤ r`, taking `m` letters from `v.slice l r` yields `v.slice l (l + m)`. -/
lemma take_slice_of_le (v : List α) {l r m : ℕ} (hm : l + m ≤ r) :
    (v.slice l r).take m = v.slice l (l + m) := by
  rw [take_slice, Nat.min_eq_right hm]

/-- Dropping the first `m` letters of `v.slice l r` shifts the left endpoint by `m`. -/
lemma drop_slice (v : List α) (l r m : ℕ) : (v.slice l r).drop m = v.slice (l + m) r := by
  simp only [slice, drop_take, drop_drop]
  congr 1
  omega

/-- Slicing inside a slice `v.slice l r`. -/
lemma slice_slice (v : List α) (l r a b : ℕ) :
    (v.slice l r).slice a b = v.slice (l + a) (min r (l + b)) := by
  rw [slice_def (v.slice l r), drop_slice, take_slice]
  by_cases hab : a ≤ b
  · congr 2; omega
  · rw [slice_of_le v (min_le_of_right_le (by omega)),
      slice_of_le v (min_le_of_right_le (by omega))]

/-- Representing a subslice `v.slice l' r'` as a slice of `v.slice l r`. -/
lemma slice_slice_of_le (v : List α) {l r l' r' : ℕ} (hl : l ≤ l') (hr : r' ≤ r) :
    v.slice l' r' = (v.slice l r).slice (l' - l) (r' - l) := by
  rw [slice_slice, Nat.add_sub_cancel' hl]
  by_cases h : l' ≤ r'
  · rw [Nat.add_sub_cancel' (hl.trans h), Nat.min_eq_right hr]
  · have hr'_lt : r' < l' := Nat.lt_of_not_ge h
    rw [slice_of_le v hr'_lt.le, slice_of_le v]
    exact min_le_of_right_le (by omega)

/-- Any subinterval slice `v.slice l' r'` with `l ≤ l'` and `r' ≤ r` is an infix of
`v.slice l r`. -/
lemma slice_infix_slice (v : List α) {l r l' r' : ℕ} (hl : l ≤ l') (hr : r' ≤ r) :
    v.slice l' r' <:+: v.slice l r := by
  rw [slice_slice_of_le v hl hr]
  exact slice_infix _ _ _

/-- The `p`-length suffix expressed via `slice` equals `x.drop (x.length - p)`. -/
lemma slice_suffix_eq_drop (x : List α) (p : ℕ) :
    x.slice (x.length - p) x.length = x.drop (x.length - p) := by
  rw [slice_def, take_of_length_le]
  rw [length_drop]

end Slices

/-! ### Period extension from infixes and gluing overlapping slices -/

section PeriodExtension

variable {α : Type*}

/-- If `w` has bounded period `p` and contains an infix `y` of length at least `p` that admits a
divisor bounded period `g ∣ p`, then `w` itself has bounded period `g`. -/
theorem HasBoundedPeriod.of_infix_dvd {w y : List α} {p g : ℕ} (hw : HasBoundedPeriod w p)
    (hyw : y <:+: w) (hp : p ≤ y.length) (hyg : HasBoundedPeriod y g) (hg : g ∣ p) :
    HasBoundedPeriod w g := by
  have hg_le_p : g ≤ p := Nat.le_of_dvd hw.pos hg
  refine hasBoundedPeriod_iff_getElem.mpr ⟨hyg.pos, hg_le_p.trans hw.le_length, fun i hi ↦ ?_⟩
  rcases hyw with ⟨s, t, rfl⟩
  have hs_le : s.length ≤ i + p * (s.length + 1) := by
    have hp1 : 1 ≤ p := hw.pos
    have hmul : s.length + 1 ≤ p * (s.length + 1) := Nat.le_mul_of_pos_left _ hp1
    omega
  set base : ℕ := i + p * (s.length + 1) - s.length
  set k₁ : ℕ := base % p
  set k₂ : ℕ := (base + g) % p
  have hk₁_lt : k₁ < y.length := (Nat.mod_lt base hw.pos).trans_le hp
  have hk₂_lt : k₂ < y.length := (Nat.mod_lt (base + g) hw.pos).trans_le hp
  have hsk₁_lt : s.length + k₁ < (s ++ y ++ t).length := by
    rw [length_append, length_append]; omega
  have hsk₂_lt : s.length + k₂ < (s ++ y ++ t).length := by
    rw [length_append, length_append]; omega
  have hbase_add : s.length + base = i + (s.length + 1) * p := by
    dsimp only [base]
    rw [Nat.add_sub_cancel' hs_le, Nat.mul_comm p (s.length + 1)]
  have hbase_g_add : s.length + (base + g) = (i + g) + (s.length + 1) * p := by
    rw [← Nat.add_assoc, hbase_add]
    omega
  have hmod₁ : i % p = (s.length + k₁) % p := by
    calc i % p
        = (i + (s.length + 1) * p) % p := (Nat.add_mul_mod_self_right i (s.length + 1) p).symm
      _ = (s.length + base) % p := by rw [hbase_add]
      _ = (s.length % p + base % p) % p := Nat.add_mod s.length base p
      _ = (s.length % p + k₁ % p) % p := by dsimp only [k₁]; rw [Nat.mod_mod]
      _ = (s.length + k₁) % p := (Nat.add_mod s.length k₁ p).symm
  have hmod₂ : (i + g) % p = (s.length + k₂) % p := by
    calc (i + g) % p
        = ((i + g) + (s.length + 1) * p) % p :=
          (Nat.add_mul_mod_self_right (i + g) (s.length + 1) p).symm
      _ = (s.length + (base + g)) % p := by rw [hbase_g_add]
      _ = (s.length % p + (base + g) % p) % p := Nat.add_mod s.length (base + g) p
      _ = (s.length % p + k₂ % p) % p := by dsimp only [k₂]; rw [Nat.mod_mod]
      _ = (s.length + k₂) % p := (Nat.add_mod s.length k₂ p).symm
  have hmod_g : k₁ % g = k₂ % g := by
    calc k₁ % g = base % g := Nat.mod_mod_of_dvd base hg
      _ = (base + g) % g := (Nat.add_mod_right base g).symm
      _ = k₂ % g := (Nat.mod_mod_of_dvd (base + g) hg).symm
  have hu_get : ∀ k (hk : k < y.length),
      (s ++ y ++ t)[s.length + k]'(by rw [length_append, length_append]; omega) = y[k]'hk := by
    intro k hk
    have hlt : s.length + k < (s ++ y).length := by rw [length_append]; omega
    rw [getElem_append_left hlt, getElem_append_right (Nat.le_add_right _ _)]
    simp only [Nat.add_sub_cancel_left]
  have hw1 : (s ++ y ++ t)[i] = (s ++ y ++ t)[s.length + k₁] :=
    hw.getElem_eq_of_mod_eq (by omega) hsk₁_lt hmod₁
  have hw2 : (s ++ y ++ t)[s.length + k₁] = y[k₁] := hu_get k₁ hk₁_lt
  have hw3 : y[k₁] = y[k₂] := hyg.getElem_eq_of_mod_eq hk₁_lt hk₂_lt hmod_g
  have hw4 : y[k₂] = (s ++ y ++ t)[s.length + k₂] := (hu_get k₂ hk₂_lt).symm
  have hw5 : (s ++ y ++ t)[s.length + k₂] = (s ++ y ++ t)[i + g] :=
    (hw.getElem_eq_of_mod_eq hi hsk₂_lt hmod₂).symm
  exact hw1.trans (hw2.trans (hw3.trans (hw4.trans hw5)))

/-- Restricting a periodic slice to a subslice of length at least `p` preserves bounded period `p`.
-/
lemma HasBoundedPeriod.slice {v : List α} {l r l' r' p : ℕ} (h : HasBoundedPeriod (v.slice l r) p)
    (hl : l ≤ l') (hr : r' ≤ r) (hp : p ≤ (v.slice l' r').length) :
    HasBoundedPeriod (v.slice l' r') p :=
  h.infix (slice_infix_slice v hl hr) hp

private lemma hasBoundedPeriod_slice_union_ordered {v : List α} {l₁ r₁ l₂ r₂ p : ℕ}
    (hr₁ : r₁ ≤ v.length) (hr₂ : r₂ ≤ v.length) (hl₁₂ : l₁ ≤ l₂)
    (h₁ : HasBoundedPeriod (v.slice l₁ r₁) p) (h₂ : HasBoundedPeriod (v.slice l₂ r₂) p)
    (hov : p ≤ min r₁ r₂ - max l₁ l₂) :
    HasBoundedPeriod (v.slice (min l₁ l₂) (max r₁ r₂)) p := by
  set L := min l₁ l₂
  set R := max r₁ r₂
  have hL_eq : L = l₁ := min_eq_left hl₁₂
  have hR_le : R ≤ v.length := max_le hr₁ hr₂
  have hlen_R : (v.slice L R).length = R - L := length_slice_of_le hR_le
  have hlen_1 : (v.slice l₁ r₁).length = r₁ - l₁ := length_slice_of_le hr₁
  have hlen_2 : (v.slice l₂ r₂).length = r₂ - l₂ := length_slice_of_le hr₂
  have hp_pos : 0 < p := h₁.pos
  have hp_le_1 : p ≤ r₁ - l₁ := hlen_1 ▸ h₁.le_length
  have hp_le_R : p ≤ (v.slice L R).length := by
    rw [hlen_R, hL_eq]
    exact hp_le_1.trans (Nat.sub_le_sub_right (le_max_left _ _) l₁)
  refine hasBoundedPeriod_iff_getElem.mpr ⟨hp_pos, hp_le_R, fun i hi ↦ ?_⟩
  rw [hlen_R] at hi
  rw [getElem_slice, getElem_slice]
  set a := L + i
  have ha_ge1 : l₁ ≤ a := by dsimp only [a]; rw [hL_eq]; exact Nat.le_add_right _ _
  by_cases ha : a + p < r₁
  · have h1 := h₁.getElem_eq_add (i := a - l₁) (by rw [hlen_1]; omega)
    rw [getElem_slice, getElem_slice] at h1
    have ha_eq : l₁ + (a - l₁) = L + i := by dsimp only [a]; omega
    have hap_eq : l₁ + (a - l₁ + p) = L + (i + p) := by dsimp only [a]; omega
    simpa only [ha_eq, hap_eq] using h1
  · have hr₁₂ : r₁ < r₂ := by
      by_contra hle
      have hmax : R = r₁ := max_eq_left (Nat.le_of_not_lt hle)
      dsimp only [a] at ha
      rw [hL_eq, hmax] at hi
      rw [hL_eq] at ha
      omega
    have hmin_r : min r₁ r₂ = r₁ := min_eq_left hr₁₂.le
    have hmax_l : max l₁ l₂ = l₂ := max_eq_right hl₁₂
    have hmax_r : R = r₂ := max_eq_right hr₁₂.le
    rw [hmin_r, hmax_l] at hov
    have ha_ge2 : l₂ ≤ a := by omega
    have hap_lt2 : a + p < r₂ := by dsimp only [a] at *; rw [hmax_r] at hi; omega
    have h2 := h₂.getElem_eq_add (i := a - l₂) (by rw [hlen_2]; omega)
    rw [getElem_slice, getElem_slice] at h2
    have ha_eq₂ : l₂ + (a - l₂) = L + i := by dsimp only [a]; omega
    have hap_eq₂ : l₂ + (a - l₂ + p) = L + (i + p) := by dsimp only [a]; omega
    simpa only [ha_eq₂, hap_eq₂] using h2

/-- Gluing two overlapping slices with the same bounded period `p` whose overlap has length at
least `p`. -/
theorem hasBoundedPeriod_slice_union {v : List α} {l₁ r₁ l₂ r₂ p : ℕ}
    (hr₁ : r₁ ≤ v.length) (hr₂ : r₂ ≤ v.length)
    (h₁ : HasBoundedPeriod (v.slice l₁ r₁) p) (h₂ : HasBoundedPeriod (v.slice l₂ r₂) p)
    (hov : p ≤ min r₁ r₂ - max l₁ l₂) :
    HasBoundedPeriod (v.slice (min l₁ l₂) (max r₁ r₂)) p := by
  rcases le_total l₁ l₂ with hl₁₂ | hl₂₁
  · exact hasBoundedPeriod_slice_union_ordered hr₁ hr₂ hl₁₂ h₁ h₂ hov
  · rw [min_comm l₁ l₂, max_comm r₁ r₂]
    rw [min_comm r₁ r₂, max_comm l₁ l₂] at hov
    exact hasBoundedPeriod_slice_union_ordered hr₂ hr₁ hl₂₁ h₂ h₁ hov

private lemma isPPeriodic_of_hasBoundedPeriod_of_infix {x y : List α} {p : ℕ}
    (hp_pos : 0 < p) (hx_per : HasBoundedPeriod x p) (hyx : y <:+: x) (hy : IsPPeriodic y p) :
    IsPPeriodic x p := by
  have hy_pos : 0 < y.length := by have := hy.le_half_length; omega
  have hp_le_y : p ≤ y.length := by have := hy.le_half_length; omega
  have h2p_x : 2 * p ≤ x.length := hy.le_half_length.trans hyx.length_le
  have hx_ne : x ≠ [] := ne_nil_of_length_pos (hy_pos.trans_le hyx.length_le)
  set q := x.minimalPeriod
  have hq_per : HasBoundedPeriod x q :=
    hasBoundedPeriod_minimalPeriod ⟨x.length, hasBoundedPeriod_length (length_pos_of_ne_nil hx_ne)⟩
  have hq_le_p : q ≤ p := minimalPeriod_le hx_per
  have hy_q : HasBoundedPeriod y q := hq_per.infix hyx (hq_le_p.trans hp_le_y)
  have hp_le_q : p ≤ q := hy.1 ▸ minimalPeriod_le hy_q
  exact ⟨le_antisymm hq_le_p hp_le_q, h2p_x⟩

/-- Gluing two overlapping `p`-periodic slices whose overlap has length at least `p` preserves
`p`-periodicity. -/
theorem isPPeriodic_slice_union {v : List α} {l₁ r₁ l₂ r₂ p : ℕ}
    (hl₁ : l₁ ≤ r₁) (hr₁ : r₁ ≤ v.length) (hl₂ : l₂ ≤ r₂) (hr₂ : r₂ ≤ v.length)
    (hp : 0 < p) (h₁ : IsPPeriodic (v.slice l₁ r₁) p) (h₂ : IsPPeriodic (v.slice l₂ r₂) p)
    (hov : p ≤ min r₁ r₂ - max l₁ l₂) :
    IsPPeriodic (v.slice (min l₁ l₂) (max r₁ r₂)) p := by
  have hne₁ : v.slice l₁ r₁ ≠ [] :=
    ne_nil_of_length_pos (by rw [length_slice_of_le hr₁]; have := h₁.le_half_length; omega)
  have hne₂ : v.slice l₂ r₂ ≠ [] :=
    ne_nil_of_length_pos (by rw [length_slice_of_le hr₂]; have := h₂.le_half_length; omega)
  have hper_u :=
    hasBoundedPeriod_slice_union hr₁ hr₂ (h₁.hasBoundedPeriod hne₁) (h₂.hasBoundedPeriod hne₂) hov
  exact isPPeriodic_of_hasBoundedPeriod_of_infix hp hper_u
    (slice_infix_slice v (min_le_left _ _) (le_max_left _ _)) h₁

end PeriodExtension

/-! ### Positional runs and boundary-mismatch characterization -/

section PositionalRuns

variable {α : Type*}

/-- A positional run (maximal `p`-periodic factor occurrence) in `v` on `[l, r)` is an interval
`l ≤ r ≤ v.length` with `0 < p` such that `v.slice l r` is `p`-periodic and no strictly larger
interval `[l', r')` inside `[0, v.length]` containing `[l, r)` is `p`-periodic. -/
def IsRun (v : List α) (l r p : ℕ) : Prop :=
  l ≤ r ∧ r ≤ v.length ∧ 0 < p ∧ IsPPeriodic (v.slice l r) p ∧
    ∀ l' r', l' ≤ l → r ≤ r' → r' ≤ v.length → IsPPeriodic (v.slice l' r') p →
      l' = l ∧ r' = r

lemma isRun_def (v : List α) (l r p : ℕ) :
    IsRun v l r p =
      (l ≤ r ∧ r ≤ v.length ∧ 0 < p ∧ IsPPeriodic (v.slice l r) p ∧
        ∀ l' r', l' ≤ l → r ≤ r' → r' ≤ v.length → IsPPeriodic (v.slice l' r') p →
          l' = l ∧ r' = r) :=
  rfl

@[simp, grind =] lemma isRun_iff {v : List α} {l r p : ℕ} :
    IsRun v l r p ↔
      l ≤ r ∧ r ≤ v.length ∧ 0 < p ∧ IsPPeriodic (v.slice l r) p ∧
        ∀ l' r', l' ≤ l → r ≤ r' → r' ≤ v.length → IsPPeriodic (v.slice l' r') p →
          l' = l ∧ r' = r :=
  Iff.rfl

/-- Endpoint order `l ≤ r` for any run `[l, r)`. -/
lemma IsRun.le {v : List α} {l r p : ℕ} (h : IsRun v l r p) : l ≤ r :=
  h.1

/-- Upper bound `r ≤ v.length` for any run `[l, r)` in `v`. -/
lemma IsRun.le_length {v : List α} {l r p : ℕ} (h : IsRun v l r p) : r ≤ v.length :=
  h.2.1

/-- Strict positivity `0 < p` of the period of any run. -/
lemma IsRun.pos {v : List α} {l r p : ℕ} (h : IsRun v l r p) : 0 < p :=
  h.2.2.1

/-- The underlying slice `v.slice l r` of a run is `p`-periodic. -/
lemma IsRun.isPPeriodic {v : List α} {l r p : ℕ} (h : IsRun v l r p) :
    IsPPeriodic (v.slice l r) p :=
  h.2.2.2.1

/-- Every run `[l, r)` with period `p` has length at least `2 * p`. -/
lemma IsRun.two_mul_le {v : List α} {l r p : ℕ} (h : IsRun v l r p) : 2 * p ≤ r - l := by
  have h2p := h.isPPeriodic.le_half_length
  rwa [length_slice_of_le h.le_length] at h2p

/-- Strict endpoint order `l < r` for any run `[l, r)`. -/
lemma IsRun.lt {v : List α} {l r p : ℕ} (h : IsRun v l r p) : l < r := by
  have := h.pos
  have := h.two_mul_le
  omega

/-- The slice `v.slice l r` of a run is nonempty. -/
lemma IsRun.slice_ne_nil {v : List α} {l r p : ℕ} (h : IsRun v l r p) : v.slice l r ≠ [] :=
  ne_nil_of_length_pos (by rw [length_slice_of_le h.le_length]; have := h.lt; omega)

/-- The slice `v.slice l r` of a run has bounded period `p` (`List.HasBoundedPeriod`). -/
lemma IsRun.hasBoundedPeriod {v : List α} {l r p : ℕ} (h : IsRun v l r p) :
    HasBoundedPeriod (v.slice l r) p :=
  h.isPPeriodic.hasBoundedPeriod h.slice_ne_nil

/-- Maximality elimination for `IsRun`. -/
lemma IsRun.maximal {v : List α} {l r p : ℕ} (h : IsRun v l r p) {l' r' : ℕ}
    (hl : l' ≤ l) (hr : r ≤ r') (hrv : r' ≤ v.length) (hper : IsPPeriodic (v.slice l' r') p) :
    l' = l ∧ r' = r :=
  h.2.2.2.2 l' r' hl hr hrv hper

private lemma isPPeriodic_slice_sub_one {v : List α} {l r p : ℕ}
    (hlr : l ≤ r) (hrv : r ≤ v.length) (hp : 0 < p) (hper : IsPPeriodic (v.slice l r) p)
    (hl : 0 < l)
    (heq : v[l - 1]'(by omega) =
      v[l - 1 + p]'(by have := hper.le_half_length; rw [length_slice_of_le hrv] at this; omega)) :
    IsPPeriodic (v.slice (l - 1) r) p := by
  have hlen : (v.slice l r).length = r - l := length_slice_of_le hrv
  have hlen' : (v.slice (l - 1) r).length = r - (l - 1) := length_slice_of_le hrv
  have h2p : 2 * p ≤ r - l := hlen ▸ hper.le_half_length
  have hne : v.slice l r ≠ [] := ne_nil_of_length_pos (by omega)
  have hper_base : HasBoundedPeriod (v.slice l r) p := hper.hasBoundedPeriod hne
  have hper_ext : HasBoundedPeriod (v.slice (l - 1) r) p := by
    refine hasBoundedPeriod_iff_getElem.mpr ⟨hp, by omega, fun i hi ↦ ?_⟩
    rw [hlen'] at hi
    rw [getElem_slice, getElem_slice]
    rcases i with _ | j
    · simpa only [Nat.add_zero, Nat.zero_add] using heq
    · have hj : j + p < (v.slice l r).length := by rw [hlen]; omega
      have step := hper_base.getElem_eq_add hj
      rw [getElem_slice, getElem_slice] at step
      simpa only [show l - 1 + (j + 1) = l + j by omega,
        show l - 1 + (j + 1 + p) = l + (j + p) by omega] using step
  exact isPPeriodic_of_hasBoundedPeriod_of_infix hp hper_ext
    (slice_infix_slice v (Nat.sub_le l 1) le_rfl) hper

private lemma isPPeriodic_slice_add_one {v : List α} {l r p : ℕ}
    (hlr : l ≤ r) (hrv : r ≤ v.length) (hp : 0 < p) (hper : IsPPeriodic (v.slice l r) p)
    (hr : r < v.length)
    (heq : v[r - p]'(by omega) = v[r]'hr) :
    IsPPeriodic (v.slice l (r + 1)) p := by
  have hlen : (v.slice l r).length = r - l := length_slice_of_le hrv
  have hlen' : (v.slice l (r + 1)).length = r + 1 - l := length_slice_of_le hr
  have h2p : 2 * p ≤ r - l := hlen ▸ hper.le_half_length
  have hne : v.slice l r ≠ [] := ne_nil_of_length_pos (by omega)
  have hper_base : HasBoundedPeriod (v.slice l r) p := hper.hasBoundedPeriod hne
  have hper_ext : HasBoundedPeriod (v.slice l (r + 1)) p := by
    refine hasBoundedPeriod_iff_getElem.mpr ⟨hp, by omega, fun i hi ↦ ?_⟩
    rw [hlen'] at hi
    rw [getElem_slice, getElem_slice]
    by_cases hir : i + p < r - l
    · have step := hper_base.getElem_eq_add (i := i) (by rw [hlen]; exact hir)
      rw [getElem_slice, getElem_slice] at step
      exact step
    · have hir_eq : i + p = r - l := by omega
      have hl_i : l + i = r - p := by omega
      have hl_ip : l + (i + p) = r := by omega
      simpa only [hl_i, hl_ip] using heq
  exact isPPeriodic_of_hasBoundedPeriod_of_infix hp hper_ext
    (slice_infix_slice v le_rfl (Nat.le_succ r)) hper

/-- Left boundary mismatch of a run starting at `l > 0`: `v[l - 1] ≠ v[l - 1 + p]`. -/
lemma IsRun.left_mismatch {v : List α} {l r p : ℕ} (h : IsRun v l r p) (hl : 0 < l) :
    v[l - 1]'(by have := h.le; have := h.le_length; omega) ≠
      v[l - 1 + p]'(by have := h.two_mul_le; have := h.le_length; have := h.pos; omega) := by
  intro heq
  have hper' := isPPeriodic_slice_sub_one h.le h.le_length h.pos h.isPPeriodic hl heq
  have hl' := (h.maximal (Nat.sub_le l 1) le_rfl h.le_length hper').1
  omega

/-- Right boundary mismatch of a run ending at `r < v.length`: `v[r - p] ≠ v[r]`. -/
lemma IsRun.right_mismatch {v : List α} {l r p : ℕ} (h : IsRun v l r p) (hr : r < v.length) :
    v[r - p]'(by omega) ≠ v[r]'hr := by
  intro heq
  have hper' := isPPeriodic_slice_add_one h.le h.le_length h.pos h.isPPeriodic hr heq
  have hr' := (h.maximal le_rfl (Nat.le_succ r) hr hper').2
  omega

/-- Boundary-mismatch characterization of positional runs: a `p`-periodic slice `v.slice l r` with
`0 < p` is a run iff it cannot be extended by one letter on either side. -/
theorem isRun_iff_boundary_mismatch {v : List α} {l r p : ℕ} :
    IsRun v l r p ↔
      l ≤ r ∧ r ≤ v.length ∧ 0 < p ∧ IsPPeriodic (v.slice l r) p ∧
        (∀ (_ : 0 < l) (hi : l - 1 + p < v.length), v[l - 1]'(by omega) ≠ v[l - 1 + p]'hi) ∧
        (∀ hr : r < v.length, v[r - p]'(by omega) ≠ v[r]'hr) := by
  constructor
  · intro h
    exact ⟨h.le, h.le_length, h.pos, h.isPPeriodic, fun hl _ ↦ h.left_mismatch hl,
      fun hr ↦ h.right_mismatch hr⟩
  · rintro ⟨hlr, hrv, hp, hper, hleft, hright⟩
    refine ⟨hlr, hrv, hp, hper, fun l' r' hl' hr' hr'v hper' ↦ ?_⟩
    have hlen : (v.slice l r).length = r - l := length_slice_of_le hrv
    have h2p : 2 * p ≤ r - l := hlen ▸ hper.le_half_length
    have hlen' : (v.slice l' r').length = r' - l' := length_slice_of_le hr'v
    have hne' : v.slice l' r' ≠ [] := ne_nil_of_length_pos (by rw [hlen']; omega)
    have hper_base' : HasBoundedPeriod (v.slice l' r') p := hper'.hasBoundedPeriod hne'
    have hll' : l' = l := by
      by_contra hne_l
      have hl'_lt : l' < l := lt_of_le_of_ne hl' hne_l
      have hl_pos : 0 < l := Nat.zero_lt_of_lt hl'_lt
      have hi_lt : l - 1 + p < v.length := by omega
      have hidx : (l - 1 - l') + p < (v.slice l' r').length := by rw [hlen']; omega
      have step := hper_base'.getElem_eq_add hidx
      rw [getElem_slice, getElem_slice] at step
      have heq_l : v[l - 1]'(by omega) = v[l - 1 + p]'hi_lt := by
        simpa only [show l' + (l - 1 - l') = l - 1 by omega,
          show l' + (l - 1 - l' + p) = l - 1 + p by omega] using step
      exact hleft hl_pos hi_lt heq_l
    have hrr' : r' = r := by
      by_contra hne_r
      have hr_lt : r < r' := lt_of_le_of_ne hr' (Ne.symm hne_r)
      have hr_v : r < v.length := lt_of_lt_of_le hr_lt hr'v
      have hidx : (r - p - l') + p < (v.slice l' r').length := by rw [hlen']; omega
      have step := hper_base'.getElem_eq_add hidx
      rw [getElem_slice, getElem_slice] at step
      have heq_r : v[r - p]'(by omega) = v[r]'hr_v := by
        simpa only [show l' + (r - p - l') = r - p by omega,
          show l' + (r - p - l' + p) = r by omega] using step
      exact hright hr_v heq_r
    exact ⟨hll', hrr'⟩

/-- Constructive decidability of `IsRun v l r p` when `α` has decidable equality. -/
instance instDecidableIsRun [DecidableEq α] (v : List α) (l r p : ℕ) :
    Decidable (IsRun v l r p) :=
  decidable_of_iff _ isRun_iff_boundary_mismatch.symm

/-- One-step non-extendability characterization of positional runs. -/
theorem isRun_iff_isPPeriodic_eq {v : List α} {l r p : ℕ} :
    IsRun v l r p ↔
      l ≤ r ∧ r ≤ v.length ∧ 0 < p ∧ IsPPeriodic (v.slice l r) p ∧
        (0 < l → ¬ IsPPeriodic (v.slice (l - 1) r) p) ∧
        (r < v.length → ¬ IsPPeriodic (v.slice l (r + 1)) p) := by
  constructor
  · intro h
    refine ⟨h.le, h.le_length, h.pos, h.isPPeriodic, fun hl hper' ↦ ?_, fun hr hper' ↦ ?_⟩
    · have := (h.maximal (Nat.sub_le l 1) le_rfl h.le_length hper').1
      omega
    · have := (h.maximal le_rfl (Nat.le_succ r) hr hper').2
      omega
  · rintro ⟨hlr, hrv, hp, hper, hnotL, hnotR⟩
    rw [isRun_iff_boundary_mismatch]
    refine ⟨hlr, hrv, hp, hper, fun hl hi heq ↦ ?_, fun hr heq ↦ ?_⟩
    · exact hnotL hl (isPPeriodic_slice_sub_one hlr hrv hp hper hl heq)
    · exact hnotR hr (isPPeriodic_slice_add_one hlr hrv hp hper hr heq)

/-- Every `p`-periodic slice (`0 < p`) extends to a positional run of period `p`. -/
theorem exists_isRun_of_isPPeriodic {v : List α} {l r p : ℕ} (hlr : l ≤ r) (hrv : r ≤ v.length)
    (hp : 0 < p) (hper : IsPPeriodic (v.slice l r) p) :
    ∃ l' r', l' ≤ l ∧ r ≤ r' ∧ IsRun v l' r' p := by
  classical
  suffices h : ∀ k l r : ℕ, l + (v.length - r) ≤ k → l ≤ r → r ≤ v.length →
      IsPPeriodic (v.slice l r) p → ∃ l' r', l' ≤ l ∧ r ≤ r' ∧ IsRun v l' r' p from
    h (l + (v.length - r)) l r le_rfl hlr hrv hper
  intro k
  induction k with
  | zero =>
    intro l r hk hlr' hrv' hper'
    have hl0 : l = 0 := by omega
    have hr_eq : r = v.length := by omega
    refine ⟨l, r, le_rfl, le_rfl, ?_⟩
    rw [isRun_iff_boundary_mismatch]
    exact ⟨hlr', hrv', hp, hper', fun hpos _ ↦ absurd hpos (by omega),
      fun hlt ↦ absurd hlt (by omega)⟩
  | succ k ih =>
    intro l r hk hlr' hrv' hper'
    have hlen : (v.slice l r).length = r - l := length_slice_of_le hrv'
    have h2p : 2 * p ≤ r - l := hlen ▸ hper'.le_half_length
    by_cases hL : ∃ hl : 0 < l,
        v[l - 1]'(by omega) = v[l - 1 + p]'(by omega)
    · rcases hL with ⟨hl, heq⟩
      have hper_sub := isPPeriodic_slice_sub_one hlr' hrv' hp hper' hl heq
      obtain ⟨l', r', hl', hr', hrun⟩ :=
        ih (l - 1) r (by omega) (by omega) hrv' hper_sub
      exact ⟨l', r', hl'.trans (Nat.sub_le l 1), hr', hrun⟩
    · by_cases hR : ∃ hr : r < v.length, v[r - p]'(by omega) = v[r]'hr
      · rcases hR with ⟨hr, heq⟩
        have hper_add := isPPeriodic_slice_add_one hlr' hrv' hp hper' hr heq
        obtain ⟨l', r', hl', hr', hrun⟩ :=
          ih l (r + 1) (by omega) (by omega) hr hper_add
        exact ⟨l', r', hl', (Nat.le_succ r).trans hr', hrun⟩
      · refine ⟨l, r, le_rfl, le_rfl, ?_⟩
        rw [isRun_iff_boundary_mismatch]
        refine ⟨hlr', hrv', hp, hper', fun hl _ heq ↦ hL ⟨hl, heq⟩, fun hr heq ↦ hR ⟨hr, heq⟩⟩

/-- Extending any slice `v.slice l r` with bounded period `q` and length `r - l ≥ 2 * q` to a
positional run of its minimal period `p ∣ q`. -/
theorem exists_isRun_dvd_of_hasBoundedPeriod {v : List α} {l r q : ℕ} (hlr : l ≤ r)
    (hrv : r ≤ v.length) (hq : HasBoundedPeriod (v.slice l r) q) (h2q : 2 * q ≤ r - l) :
    ∃ l' r' p, l' ≤ l ∧ r ≤ r' ∧ p ∣ q ∧ p ≤ q ∧ IsRun v l' r' p := by
  have hlen : (v.slice l r).length = r - l := length_slice_of_le hrv
  have hne : v.slice l r ≠ [] := ne_nil_of_length_pos (by have := hq.pos; omega)
  set p := (v.slice l r).minimalPeriod
  have hp_pos : 0 < p := minimalPeriod_pos hne
  have hp_le : p ≤ q := minimalPeriod_le hq
  have hp_dvd : p ∣ q := minimalPeriod_dvd hq (by rw [hlen]; omega)
  have hper : IsPPeriodic (v.slice l r) p := ⟨rfl, by rw [hlen]; omega⟩
  obtain ⟨l', r', hl', hr', hrun⟩ := exists_isRun_of_isPPeriodic hlr hrv hp_pos hper
  exact ⟨l', r', p, hl', hr', hp_dvd, hp_le, hrun⟩

/-- Extending any slice `v.slice l r` with bounded period `q` and length `r - l ≥ 2 * q` to a
positional run of period `p ≤ q`. -/
theorem exists_isRun_of_hasBoundedPeriod {v : List α} {l r q : ℕ} (hlr : l ≤ r)
    (hrv : r ≤ v.length) (hq : HasBoundedPeriod (v.slice l r) q) (h2q : 2 * q ≤ r - l) :
    ∃ l' r' p, l' ≤ l ∧ r ≤ r' ∧ p ≤ q ∧ IsRun v l' r' p := by
  obtain ⟨l', r', p, hl', hr', _, hpq, hrun⟩ :=
    exists_isRun_dvd_of_hasBoundedPeriod hlr hrv hq h2q
  exact ⟨l', r', p, hl', hr', hpq, hrun⟩

/-- Uniqueness of same-period runs overlapping by at least `p` letters. -/
theorem IsRun.eq_of_overlap {v : List α} {l₁ r₁ l₂ r₂ p : ℕ}
    (h₁ : IsRun v l₁ r₁ p) (h₂ : IsRun v l₂ r₂ p) (hov : p ≤ min r₁ r₂ - max l₁ l₂) :
    l₁ = l₂ ∧ r₁ = r₂ := by
  have hper_u : IsPPeriodic (v.slice (min l₁ l₂) (max r₁ r₂)) p :=
    isPPeriodic_slice_union h₁.le h₁.le_length h₂.le h₂.le_length h₁.pos
      h₁.isPPeriodic h₂.isPPeriodic hov
  have hmaxR : max r₁ r₂ ≤ v.length := max_le h₁.le_length h₂.le_length
  have hm₁ := h₁.maximal (min_le_left _ _) (le_max_left _ _) hmaxR hper_u
  have hm₂ := h₂.maximal (min_le_right _ _) (le_max_right _ _) hmaxR hper_u
  exact ⟨hm₁.1.symm.trans hm₂.1, hm₁.2.symm.trans hm₂.2⟩

end PositionalRuns

/-! ### Primitive period prefix and suffix representatives -/

section PrimitiveRepresentatives

variable {α : Type*}

private lemma take_reverse_eq_reverse_drop {w : List α} {p : ℕ} (hp : p ≤ w.length) :
    w.reverse.take p = (w.drop (w.length - p)).reverse := by
  refine ext_getElem (by simp only [length_take, length_reverse, length_drop]; omega)
    fun i hi₁ hi₂ ↦ ?_
  simp only [length_take, length_reverse, length_drop] at hi₁ hi₂
  rw [getElem_take, getElem_reverse, getElem_reverse, getElem_drop]
  simp only [length_drop]
  congr 1
  omega

/-- Two equal-length words with the same bounded period `p` and identical `p`-length suffixes are
equal. -/
theorem HasBoundedPeriod.eq_of_drop_sub_eq {u v : List α} {p : ℕ}
    (hu : HasBoundedPeriod u p) (hv : HasBoundedPeriod v p) (hlen : u.length = v.length)
    (hdrop : u.drop (u.length - p) = v.drop (v.length - p)) : u = v := by
  have hrev_take : u.reverse.take p = v.reverse.take p := by
    rw [take_reverse_eq_reverse_drop hu.le_length, take_reverse_eq_reverse_drop hv.le_length, hdrop]
  have hrev_eq : u.reverse = v.reverse :=
    hu.reverse.eq_of_take_eq hv.reverse (by simp only [length_reverse, hlen]) hrev_take
  exact reverse_inj.mp hrev_eq

/-- The length-`p` prefix of any nonempty `p`-periodic word is primitive. -/
theorem isPrimitive_take_of_isPPeriodic {x : List α} {p : ℕ}
    (h : IsPPeriodic x p) (hx : x ≠ []) : (x.take p).IsPrimitive :=
  h.1 ▸ isPrimitive_take_minimalPeriod hx

/-- The length-`p` suffix `x.drop (x.length - p)` of any nonempty `p`-periodic word is primitive. -/
theorem isPrimitive_slice_suffix_of_isPPeriodic {x : List α} {p : ℕ}
    (h : IsPPeriodic x p) (hx : x ≠ []) : (x.drop (x.length - p)).IsPrimitive := by
  have hp_le : p ≤ x.length := by have := h.le_half_length; omega
  have hlen : (x.drop (x.length - p)).length = x.minimalPeriod := by
    rw [length_drop, h.1]; omega
  exact isPrimitive_infix_of_minimalPeriod hx (drop_suffix _ _).isInfix hlen

/-- Slice form of `isPrimitive_slice_suffix_of_isPPeriodic`: the suffix slice
`x.slice (x.length - p) x.length` of a nonempty `p`-periodic word is primitive. -/
theorem isPrimitive_slice_suffix_of_isPPeriodic' {x : List α} {p : ℕ}
    (h : IsPPeriodic x p) (hx : x ≠ []) : (x.slice (x.length - p) x.length).IsPrimitive := by
  rw [slice_suffix_eq_drop]
  exact isPrimitive_slice_suffix_of_isPPeriodic h hx

/-- Two equal-length nonempty `p`-periodic words with the same `p`-prefix are equal. -/
theorem IsPPeriodic.eq_of_take_eq {u v : List α} {p : ℕ}
    (hu : IsPPeriodic u p) (hv : IsPPeriodic v p) (hu_ne : u ≠ [])
    (hlen : u.length = v.length) (htake : u.take p = v.take p) : u = v := by
  have hv_ne : v ≠ [] := by
    intro hv_nil
    apply hu_ne
    rw [← length_eq_zero_iff, hlen, hv_nil, length_nil]
  exact (hu.hasBoundedPeriod hu_ne).eq_of_take_eq (hv.hasBoundedPeriod hv_ne) hlen htake

/-- Two equal-length nonempty `p`-periodic words with the same `p`-suffix are equal. -/
theorem IsPPeriodic.eq_of_drop_sub_eq {u v : List α} {p : ℕ}
    (hu : IsPPeriodic u p) (hv : IsPPeriodic v p) (hu_ne : u ≠ [])
    (hlen : u.length = v.length) (hdrop : u.drop (u.length - p) = v.drop (v.length - p)) :
    u = v := by
  have hv_ne : v ≠ [] := by
    intro hv_nil
    apply hu_ne
    rw [← length_eq_zero_iff, hlen, hv_nil, length_nil]
  exact (hu.hasBoundedPeriod hu_ne).eq_of_drop_sub_eq (hv.hasBoundedPeriod hv_ne) hlen hdrop

/-- The length-`p` prefix of the slice of a run is primitive. -/
theorem IsRun.isPrimitive_take {v : List α} {l r p : ℕ} (h : IsRun v l r p) :
    ((v.slice l r).take p).IsPrimitive :=
  isPrimitive_take_of_isPPeriodic h.isPPeriodic h.slice_ne_nil

/-- The slice `v.slice l (l + p)` of length `p` at the start of a run is primitive. -/
theorem IsRun.isPrimitive_slice_prefix {v : List α} {l r p : ℕ} (h : IsRun v l r p) :
    (v.slice l (l + p)).IsPrimitive := by
  have hp := h.pos
  have h2p := h.two_mul_le
  have htake : (v.slice l r).take p = v.slice l (l + p) := take_slice_of_le v (by omega)
  exact htake ▸ h.isPrimitive_take

/-- The length-`p` suffix of the slice of a run is primitive. -/
theorem IsRun.isPrimitive_drop_sub {v : List α} {l r p : ℕ} (h : IsRun v l r p) :
    ((v.slice l r).drop ((v.slice l r).length - p)).IsPrimitive :=
  isPrimitive_slice_suffix_of_isPPeriodic h.isPPeriodic h.slice_ne_nil

/-- The suffix slice `v.slice (r - p) r` of length `p` at the end of a run is primitive. -/
theorem IsRun.isPrimitive_slice_suffix {v : List α} {l r p : ℕ} (h : IsRun v l r p) :
    (v.slice (r - p) r).IsPrimitive := by
  have hp := h.pos
  have hlen : (v.slice l r).length = r - l := length_slice_of_le h.le_length
  have h2p := h.two_mul_le
  have hdrop : (v.slice l r).drop ((v.slice l r).length - p) = v.slice (r - p) r := by
    rw [hlen, drop_slice]
    congr 1
    omega
  exact hdrop ▸ h.isPrimitive_drop_sub

end PrimitiveRepresentatives

/-! ### Major runs and uniqueness -/

section MajorRuns

variable {α : Type*}

/-- A positional run `IsRun v l r p` is a *major run* if `v.length + 2 * p ≤ 2 * (r - l)`,
equivalently `|v| / 2 + p ≤ r - l` in `ℚ`. -/
def IsMajorRun (v : List α) (l r p : ℕ) : Prop :=
  IsRun v l r p ∧ v.length + 2 * p ≤ 2 * (r - l)

lemma isMajorRun_def (v : List α) (l r p : ℕ) :
    IsMajorRun v l r p = (IsRun v l r p ∧ v.length + 2 * p ≤ 2 * (r - l)) :=
  rfl

@[simp, grind =] lemma isMajorRun_iff {v : List α} {l r p : ℕ} :
    IsMajorRun v l r p ↔ IsRun v l r p ∧ v.length + 2 * p ≤ 2 * (r - l) :=
  Iff.rfl

/-- Every major run is a positional run. -/
lemma IsMajorRun.isRun {v : List α} {l r p : ℕ} (h : IsMajorRun v l r p) : IsRun v l r p :=
  h.1

/-- Length lower bound `v.length + 2 * p ≤ 2 * (r - l)` of a major run. -/
lemma IsMajorRun.two_mul_length_ge {v : List α} {l r p : ℕ} (h : IsMajorRun v l r p) :
    v.length + 2 * p ≤ 2 * (r - l) :=
  h.2

/-- Exact equivalence between the integer major-run condition `v.length + 2 * p ≤ 2 * (r - l)`
and the rational inequality `(v.length : ℚ) / 2 + p ≤ (r : ℚ) - l`. -/
theorem isMajorRun_iff_rat {v : List α} {l r p : ℕ} :
    IsMajorRun v l r p ↔
      IsRun v l r p ∧ (v.length : ℚ) / 2 + (p : ℚ) ≤ (r : ℚ) - (l : ℚ) := by
  constructor
  · rintro ⟨hrun, hineq⟩
    refine ⟨hrun, ?_⟩
    have hcast : ((v.length + 2 * p : ℕ) : ℚ) ≤ ((2 * (r - l) : ℕ) : ℚ) :=
      Nat.cast_le.mpr hineq
    push_cast [Nat.cast_sub hrun.le] at hcast
    linarith
  · rintro ⟨hrun, hrat⟩
    refine ⟨hrun, ?_⟩
    have hcast : ((v.length + 2 * p : ℕ) : ℚ) ≤ ((2 * (r - l) : ℕ) : ℚ) := by
      push_cast [Nat.cast_sub hrun.le]
      linarith
    exact Nat.cast_le.mp hcast

/-- Constructive decidability of `IsMajorRun v l r p` when `α` has decidable equality. -/
instance instDecidableIsMajorRun [DecidableEq α] (v : List α) (l r p : ℕ) :
    Decidable (IsMajorRun v l r p) :=
  decidable_of_iff _ isMajorRun_iff.symm

/-- **Uniqueness of major runs**: any word `v : List α` admits at most one major run. -/
theorem majorRun_unique {v : List α} {l₁ r₁ p₁ l₂ r₂ p₂ : ℕ}
    (h₁ : IsMajorRun v l₁ r₁ p₁) (h₂ : IsMajorRun v l₂ r₂ p₂) :
    l₁ = l₂ ∧ r₁ = r₂ ∧ p₁ = p₂ := by
  have hr₁ : r₁ ≤ v.length := h₁.isRun.le_length
  have hr₂ : r₂ ≤ v.length := h₂.isRun.le_length
  have hl₁ : l₁ ≤ r₁ := h₁.isRun.le
  have hl₂ : l₂ ≤ r₂ := h₂.isRun.le
  have hineq₁ := h₁.two_mul_length_ge
  have hineq₂ := h₂.two_mul_length_ge
  set L := max l₁ l₂
  set R := min r₁ r₂
  have hov_sum : p₁ + p₂ ≤ R - L := by omega
  have hLR : L ≤ R := by
    have hp₁ := h₁.isRun.pos
    omega
  have hR_le : R ≤ v.length := (min_le_left _ _).trans hr₁
  let y := v.slice L R
  have hy_len : y.length = R - L := length_slice_of_le hR_le
  have hy_inf₁ : y <:+: v.slice l₁ r₁ := slice_infix_slice v (le_max_left _ _) (min_le_left _ _)
  have hy_inf₂ : y <:+: v.slice l₂ r₂ := slice_infix_slice v (le_max_right _ _) (min_le_right _ _)
  have hp₁_le_y : p₁ ≤ y.length := by rw [hy_len]; omega
  have hp₂_le_y : p₂ ≤ y.length := by rw [hy_len]; omega
  have hy_p₁ : HasBoundedPeriod y p₁ := h₁.isRun.hasBoundedPeriod.infix hy_inf₁ hp₁_le_y
  have hy_p₂ : HasBoundedPeriod y p₂ := h₂.isRun.hasBoundedPeriod.infix hy_inf₂ hp₂_le_y
  set g := Nat.gcd p₁ p₂
  have hy_g : HasBoundedPeriod y g := hy_p₁.gcd hy_p₂ (by rw [hy_len]; omega)
  have hper₁_g : HasBoundedPeriod (v.slice l₁ r₁) g :=
    h₁.isRun.hasBoundedPeriod.of_infix_dvd hy_inf₁ hp₁_le_y hy_g (Nat.gcd_dvd_left p₁ p₂)
  have hper₂_g : HasBoundedPeriod (v.slice l₂ r₂) g :=
    h₂.isRun.hasBoundedPeriod.of_infix_dvd hy_inf₂ hp₂_le_y hy_g (Nat.gcd_dvd_right p₁ p₂)
  have hp₁_eq_g : p₁ = g := by
    have hle := h₁.isRun.isPPeriodic.1 ▸ minimalPeriod_le hper₁_g
    exact le_antisymm hle (Nat.gcd_le_left p₂ h₁.isRun.pos)
  have hp₂_eq_g : p₂ = g := by
    have hle := h₂.isRun.isPPeriodic.1 ▸ minimalPeriod_le hper₂_g
    exact le_antisymm hle (Nat.gcd_le_right p₁ h₂.isRun.pos)
  have hp_eq : p₁ = p₂ := hp₁_eq_g.trans hp₂_eq_g.symm
  have hrun₂ : IsRun v l₂ r₂ p₁ := hp_eq ▸ h₂.isRun
  have hpos_eq := h₁.isRun.eq_of_overlap hrun₂ (by omega)
  exact ⟨hpos_eq.1, hpos_eq.2, hp_eq⟩

end MajorRuns

/-! ### Concrete binary witnesses -/

section Witnesses

/-- Full-word major run witness over `Fin 2`: `[0, 1, 0, 1, 0, 1]` on `[0, 6)` with period `2`. -/
theorem isMajorRun_witness_full :
    IsMajorRun ([0, 1, 0, 1, 0, 1] : List (Fin 2)) 0 6 2 := by
  decide

/-- Interior major run witness hitting the exact threshold `8 + 2 * 2 = 12 = 2 * (7 - 1)` with
strict interior endpoints `0 < 1` and `7 < 8`. -/
theorem isMajorRun_witness :
    IsMajorRun ([0, 0, 1, 0, 1, 0, 1, 1] : List (Fin 2)) 1 7 2 := by
  decide

/-- Proper subintervals of `[1, 7)` inside `[0, 0, 1, 0, 1, 0, 1, 1]` fail maximality and are
not runs of period `2`. -/
theorem not_isRun_proper_subinterval :
    ¬ IsRun ([0, 0, 1, 0, 1, 0, 1, 1] : List (Fin 2)) 2 7 2 ∧
      ¬ IsRun ([0, 0, 1, 0, 1, 0, 1, 1] : List (Fin 2)) 1 6 2 := by
  decide

/-- Without the major-run length condition (`2 * 5 = 10 = 7 + 2 * 2 - 1`), a word can contain
multiple distinct runs. -/
theorem not_isMajorRun_of_isRun_witness :
    IsRun ([0, 1, 0, 1, 0, 0, 0] : List (Fin 2)) 0 5 2 ∧
      IsRun ([0, 1, 0, 1, 0, 0, 0] : List (Fin 2)) 4 7 1 ∧
      ¬ IsMajorRun ([0, 1, 0, 1, 0, 0, 0] : List (Fin 2)) 0 5 2 ∧
      ¬ IsMajorRun ([0, 1, 0, 1, 0, 0, 0] : List (Fin 2)) 4 7 1 := by
  decide

end Witnesses

end List
