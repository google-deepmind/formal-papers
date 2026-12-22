/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# The Arithmetic Kakeya Conjecture

This module formalizes directional projections of finite subsets `B ⊆ ℤ × ℤ`, the Arithmetic
Kakeya Conjecture of Katz and Tao (listed as Conjecture 3 in Green and Ruzsa), fractional linear
(Möbius) transformation invariance of directional projection cardinalities, the conditional
reduction of the conjecture to finite rational slopes strictly greater than `-1`, and unconditional
square-grid base cases and single-direction sharpness obstructions.

All theorems are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`),
with the open Arithmetic Kakeya Conjecture formulated as a `Prop` predicate
`Int.ArithmeticKakeyaConjecture`.

## Main definitions

* `Int.kakeyaProj`: directional projection `π_r(B)` of `B : Finset (ℤ × ℤ)` for `r : WithTop ℚ`.
* `Int.ArithmeticKakeyaConjecture`: the Katz–Tao Arithmetic Kakeya Conjecture (`Prop`).
* `Int.mobiusProj`: fractional linear map `r ↦ (a r + b) / (c r + d)` on `WithTop ℚ`.

## Main results

* `Int.card_kakeyaProj_mobius_rat`, `Int.card_kakeyaProj_linearTransform`: fractional linear
  transformation invariance of directional projection cardinalities.
* `Int.exists_rat_gt_neg_one_of_arithmeticKakeya`: conditional reduction of
  `Int.ArithmeticKakeyaConjecture` to finite rational slopes `r_i > -1`.
* `Int.card_kakeyaProj_square_zero`, `Int.card_kakeyaProj_square_top`,
  `Int.card_kakeyaProj_square_neg_one`, `Int.not_arithmeticKakeya_one_direction`: unconditional
  grid base cases and single-direction sharpness obstruction.

## References

* N. H. Katz and T. Tao, *New bounds for Kakeya problems*, J. Anal. Math. **87** (2002), 231–263.
* B. Green and I. Z. Ruzsa, *On the arithmetic Kakeya conjecture of Katz and Tao*, Period. Math.
  Hungar. **78** (2019), no. 2, 135–151.
* Pitchayut Saengrungkongka, *Sparse $k$-AP Covering Sets and the Arithmetic Kakeya Conjecture*,
  arXiv:2609.02041 (2026) (source licensed under CC BY 4.0).

## Tags

arithmetic Kakeya conjecture, directional projection, additive combinatorics, lattice points
-/

public section

open Finset

namespace Int

section Projections

/-- Directional projection `π_r(B)` of a finite set `B ⊆ ℤ × ℤ` along `r ∈ ℚ ∪ {∞}`
(`WithTop ℚ`), sending `(x, y) ↦ x + r y` for `r ∈ ℚ` and `(x, y) ↦ y` for `r = ⊤` (`∞`). -/
@[expose] def kakeyaProj (r : WithTop ℚ) (B : Finset (ℤ × ℤ)) : Finset ℚ :=
  match r with
  | ⊤ => B.image fun p ↦ (p.2 : ℚ)
  | (q : ℚ) => B.image fun p ↦ (p.1 : ℚ) + q * (p.2 : ℚ)

/-- Definitional unfolding of `kakeyaProj`. -/
lemma kakeyaProj_def (r : WithTop ℚ) (B : Finset (ℤ × ℤ)) :
    kakeyaProj r B =
      match r with
      | ⊤ => B.image fun p ↦ (p.2 : ℚ)
      | (q : ℚ) => B.image fun p ↦ (p.1 : ℚ) + q * (p.2 : ℚ) :=
  rfl

/-- Evaluation of `kakeyaProj` along the infinite direction `⊤`. -/
@[simp, grind =]
lemma kakeyaProj_top (B : Finset (ℤ × ℤ)) :
    kakeyaProj ⊤ B = B.image fun p ↦ (p.2 : ℚ) :=
  rfl

/-- Evaluation of `kakeyaProj` along a finite rational slope `q : ℚ`. -/
@[simp, grind =]
lemma kakeyaProj_coe (q : ℚ) (B : Finset (ℤ × ℤ)) :
    kakeyaProj (q : WithTop ℚ) B = B.image fun p ↦ (p.1 : ℚ) + q * (p.2 : ℚ) :=
  rfl

/-- The directional projection of the empty set is empty. -/
@[simp, grind =]
lemma kakeyaProj_empty (r : WithTop ℚ) : kakeyaProj r ∅ = ∅ := by
  cases r with
  | top => rfl
  | coe q => rfl

/-- Membership characterization for `kakeyaProj ⊤ B`. -/
lemma mem_kakeyaProj_top_iff {B : Finset (ℤ × ℤ)} {z : ℚ} :
    z ∈ kakeyaProj ⊤ B ↔ ∃ p ∈ B, (p.2 : ℚ) = z := by
  simp [kakeyaProj_top]

/-- Membership characterization for `kakeyaProj (q : WithTop ℚ) B`. -/
lemma mem_kakeyaProj_coe_iff {q : ℚ} {B : Finset (ℤ × ℤ)} {z : ℚ} :
    z ∈ kakeyaProj (q : WithTop ℚ) B ↔ ∃ p ∈ B, (p.1 : ℚ) + q * (p.2 : ℚ) = z := by
  simp [kakeyaProj_coe]

/-- Any directional projection of `B` has cardinality at most `B.card`. -/
lemma card_kakeyaProj_le_card (r : WithTop ℚ) (B : Finset (ℤ × ℤ)) :
    (kakeyaProj r B).card ≤ B.card := by
  cases r with
  | top => exact Finset.card_image_le
  | coe q => exact Finset.card_image_le

/-- Monotonicity of `kakeyaProj` with respect to subset inclusion on `B`. -/
lemma kakeyaProj_mono {r : WithTop ℚ} {B₁ B₂ : Finset (ℤ × ℤ)} (h : B₁ ⊆ B₂) :
    kakeyaProj r B₁ ⊆ kakeyaProj r B₂ := by
  cases r with
  | top => exact Finset.image_subset_image h
  | coe q => exact Finset.image_subset_image h

end Projections

section Conjecture

/-- **The Arithmetic Kakeya Conjecture** (Katz–Tao 2002; Green–Ruzsa 2019, Conjecture 3): for
every `ε > 0`, there exist `ℓ ≥ 1` and slopes `r₁, ..., r_ℓ ∈ (ℚ ∪ {∞}) \ {-1}` such that every
finite subset `B ⊆ ℤ²` satisfies `|π_{-1}(B)| ≤ (max_i |π_{r_i}(B)|)^{1 + ε}`. -/
@[expose] def ArithmeticKakeyaConjecture : Prop :=
  ∀ ε : ℝ, 0 < ε →
    ∃ (ℓ : ℕ) (r : Fin ℓ → WithTop ℚ),
      0 < ℓ ∧ (∀ i, r i ≠ ((-1 : ℚ) : WithTop ℚ)) ∧
        ∀ B : Finset (ℤ × ℤ),
          ((kakeyaProj ((-1 : ℚ) : WithTop ℚ) B).card : ℝ) ≤
            ((Finset.univ.sup (fun i ↦ (kakeyaProj (r i) B).card) : ℕ) : ℝ) ^ (1 + ε)

/-- Definitional unfolding of `ArithmeticKakeyaConjecture`. -/
lemma arithmeticKakeyaConjecture_def :
    ArithmeticKakeyaConjecture =
      (∀ ε : ℝ, 0 < ε →
        ∃ (ℓ : ℕ) (r : Fin ℓ → WithTop ℚ),
          0 < ℓ ∧ (∀ i, r i ≠ ((-1 : ℚ) : WithTop ℚ)) ∧
            ∀ B : Finset (ℤ × ℤ),
              ((kakeyaProj ((-1 : ℚ) : WithTop ℚ) B).card : ℝ) ≤
                ((Finset.univ.sup (fun i ↦ (kakeyaProj (r i) B).card) : ℕ) : ℝ) ^ (1 + ε)) :=
  rfl

/-- Iff characterization of `ArithmeticKakeyaConjecture`. -/
@[simp, grind =]
lemma arithmeticKakeyaConjecture_iff :
    ArithmeticKakeyaConjecture ↔
      ∀ ε : ℝ, 0 < ε →
        ∃ (ℓ : ℕ) (r : Fin ℓ → WithTop ℚ),
          0 < ℓ ∧ (∀ i, r i ≠ ((-1 : ℚ) : WithTop ℚ)) ∧
            ∀ B : Finset (ℤ × ℤ),
              ((kakeyaProj ((-1 : ℚ) : WithTop ℚ) B).card : ℝ) ≤
                ((Finset.univ.sup (fun i ↦ (kakeyaProj (r i) B).card) : ℕ) : ℝ) ^ (1 + ε) :=
  Iff.rfl

end Conjecture

section MobiusInvariance

/-- Fractional linear map `r ↦ (a r + b) / (c r + d)` on `WithTop ℚ` (`ℚ ∪ {∞}`). -/
@[expose] def mobiusProj (a b c d : ℚ) (r : WithTop ℚ) : WithTop ℚ :=
  match r with
  | ⊤ => if c = 0 then ⊤ else ((a / c : ℚ) : WithTop ℚ)
  | (q : ℚ) => if c * q + d = 0 then ⊤ else (((a * q + b) / (c * q + d) : ℚ) : WithTop ℚ)

/-- Definitional unfolding of `mobiusProj`. -/
lemma mobiusProj_def (a b c d : ℚ) (r : WithTop ℚ) :
    mobiusProj a b c d r =
      match r with
      | ⊤ => if c = 0 then ⊤ else ((a / c : ℚ) : WithTop ℚ)
      | (q : ℚ) => if c * q + d = 0 then ⊤ else (((a * q + b) / (c * q + d) : ℚ) : WithTop ℚ) :=
  rfl

/-- Evaluation of `mobiusProj` at `⊤`. -/
@[simp, grind =]
lemma mobiusProj_top (a b c d : ℚ) :
    mobiusProj a b c d ⊤ = if c = 0 then ⊤ else ((a / c : ℚ) : WithTop ℚ) :=
  rfl

/-- Evaluation of `mobiusProj` at a finite rational slope `q : ℚ`. -/
@[simp, grind =]
lemma mobiusProj_coe (a b c d q : ℚ) :
    mobiusProj a b c d (q : WithTop ℚ) =
      if c * q + d = 0 then ⊤ else (((a * q + b) / (c * q + d) : ℚ) : WithTop ℚ) :=
  rfl

private lemma card_image_mul_left_rat {α : Type*} (B : Finset α) (f : α → ℚ) {c : ℚ}
    (hc : c ≠ 0) :
    (B.image (fun p ↦ c * f p)).card = (B.image f).card := by
  have hcomp : (B.image fun p ↦ c * f p) = (B.image f).image (fun t ↦ c * t) := by
    rw [Finset.image_image]; rfl
  rw [hcomp]
  exact Finset.card_image_of_injective _ (mul_right_injective₀ hc)

/-- Applying the integer linear map `(x, y) ↦ m • (d x + b y, c x + a y)` (where `m ≠ 0` clears
denominators of `a, b, c, d : ℚ` with `a d - b c ≠ 0`) replaces projection direction `r` by the
Möbius image `mobiusProj a b c d r`. -/
theorem card_kakeyaProj_mobius_rat {a b c d : ℚ} (hdet : a * d - b * c ≠ 0) {m : ℤ}
    (hm : m ≠ 0) {a' b' c' d' : ℤ} (ha : (a' : ℚ) = m * a) (hb : (b' : ℚ) = m * b)
    (hc : (c' : ℚ) = m * c) (hd : (d' : ℚ) = m * d) (r : WithTop ℚ) (B : Finset (ℤ × ℤ)) :
    (kakeyaProj r (B.image fun p ↦ (d' * p.1 + b' * p.2, c' * p.1 + a' * p.2))).card =
      (kakeyaProj (mobiusProj a b c d r) B).card := by
  have hmQ : (m : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hm
  cases r with
  | top =>
    rw [kakeyaProj_top, Finset.image_image, mobiusProj_top]
    simp only [Function.comp_def]
    have hfun : (fun p : ℤ × ℤ ↦ ((c' * p.1 + a' * p.2 : ℤ) : ℚ)) =
        fun p ↦ (m : ℚ) * (c * p.1 + a * p.2) := by
      ext p; push_cast [hc, ha]; ring
    rw [hfun]
    by_cases hc0 : c = 0
    · have ha0 : a ≠ 0 := by intro h; apply hdet; simp [hc0, h]
      simp only [hc0, ↓reduceIte, kakeyaProj_top, zero_mul, zero_add, ← mul_assoc]
      exact card_image_mul_left_rat B (fun p ↦ (p.2 : ℚ)) (mul_ne_zero hmQ ha0)
    · simp only [hc0, ↓reduceIte, kakeyaProj_coe]
      have hfun2 : (fun p : ℤ × ℤ ↦ (m : ℚ) * (c * p.1 + a * p.2)) =
          fun p ↦ ((m : ℚ) * c) * ((p.1 : ℚ) + (a / c) * (p.2 : ℚ)) := by
        ext p; field_simp [hc0]
      rw [hfun2]
      exact card_image_mul_left_rat B (fun p ↦ (p.1 : ℚ) + (a / c) * (p.2 : ℚ))
        (mul_ne_zero hmQ hc0)
  | coe q =>
    rw [kakeyaProj_coe, Finset.image_image, mobiusProj_coe]
    simp only [Function.comp_def]
    have hfun : (fun p : ℤ × ℤ ↦
        ((d' * p.1 + b' * p.2 : ℤ) : ℚ) + q * ((c' * p.1 + a' * p.2 : ℤ) : ℚ)) =
        fun p ↦ (m : ℚ) * ((c * q + d) * p.1 + (a * q + b) * p.2) := by
      ext p; push_cast [ha, hb, hc, hd]; ring
    rw [hfun]
    by_cases hden : c * q + d = 0
    · have hnum : a * q + b ≠ 0 := by
        intro h
        apply hdet
        have : (a * q + b) * c - (c * q + d) * a = b * c - a * d := by ring
        rw [h, hden] at this
        linarith
      simp only [hden, ↓reduceIte, kakeyaProj_top, zero_mul, zero_add, ← mul_assoc]
      exact card_image_mul_left_rat B (fun p ↦ (p.2 : ℚ)) (mul_ne_zero hmQ hnum)
    · simp only [hden, ↓reduceIte, kakeyaProj_coe]
      have hfun2 : (fun p : ℤ × ℤ ↦ (m : ℚ) * ((c * q + d) * p.1 + (a * q + b) * p.2)) =
          fun p ↦ ((m : ℚ) * (c * q + d)) *
            ((p.1 : ℚ) + ((a * q + b) / (c * q + d)) * (p.2 : ℚ)) := by
        ext p; field_simp [hden]
      rw [hfun2]
      exact card_image_mul_left_rat B
        (fun p ↦ (p.1 : ℚ) + ((a * q + b) / (c * q + d)) * (p.2 : ℚ))
        (mul_ne_zero hmQ hden)

/-- Integer specialization (`m = 1`) of `Int.card_kakeyaProj_mobius_rat`. -/
theorem card_kakeyaProj_linearTransform {a b c d : ℤ}
    (hdet : (a : ℚ) * d - b * c ≠ 0) (r : WithTop ℚ) (B : Finset (ℤ × ℤ)) :
    (kakeyaProj r (B.image fun p ↦ (d * p.1 + b * p.2, c * p.1 + a * p.2))).card =
      (kakeyaProj (mobiusProj a b c d r) B).card :=
  card_kakeyaProj_mobius_rat hdet (m := 1) one_ne_zero (by push_cast; ring)
    (by push_cast; ring) (by push_cast; ring) (by push_cast; ring) r B

private lemma exists_rat_gt_neg_one_avoiding {ℓ : ℕ} (r : Fin ℓ → WithTop ℚ) :
    ∃ u : ℚ, -1 < u ∧ ∀ i : Fin ℓ, ∀ q : ℚ, r i = q → ¬ (-1 < q ∧ q ≤ u) := by
  let T : Finset ℚ := Finset.univ.biUnion fun i ↦ match r i with
    | ⊤ => ∅
    | (q : ℚ) => if -1 < q then {q} else ∅
  by_cases hT : T.Nonempty
  · refine ⟨(-1 + T.min' hT) / 2, ?_, ?_⟩
    · have hmin : -1 < T.min' hT := by
        obtain ⟨i, _, hi⟩ := Finset.mem_biUnion.mp (Finset.min'_mem T hT)
        cases hri : r i with
        | top => simp [hri] at hi
        | coe q =>
          simp only [hri] at hi
          split_ifs at hi with hq
          · simp only [Finset.mem_singleton] at hi
            exact hi ▸ hq
          · simp at hi
      linarith
    · intro i q hri ⟨hq1, hqu⟩
      have hmem : q ∈ T := Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, by simp [hri, hq1]⟩
      have hle : T.min' hT ≤ q := Finset.min'_le T q hmem
      linarith
  · refine ⟨0, by norm_num, ?_⟩
    intro i q hri ⟨hq1, _⟩
    apply hT
    exact ⟨q, Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, by simp [hri, hq1]⟩⟩

/-- Assuming `Int.ArithmeticKakeyaConjecture`, for every `ε > 0` there exist `ℓ > 0` and finite
rational slopes `r₁, ..., r_ℓ : ℚ` strictly greater than `-1` satisfying the Arithmetic Kakeya
inequality. -/
theorem exists_rat_gt_neg_one_of_arithmeticKakeya (hAK : ArithmeticKakeyaConjecture)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ (ℓ : ℕ) (r : Fin ℓ → ℚ), 0 < ℓ ∧ (∀ i, -1 < r i) ∧
      ∀ B : Finset (ℤ × ℤ),
        ((kakeyaProj ((-1 : ℚ) : WithTop ℚ) B).card : ℝ) ≤
          ((Finset.univ.sup (fun i ↦ (kakeyaProj (r i : WithTop ℚ) B).card) : ℕ) : ℝ) ^
            (1 + ε) := by
  -- Step 1: choose `u > -1` avoiding all finite slopes in `s`, and map `s` via `(1 + u)/(z - u)`.
  obtain ⟨ℓ, s, hℓ, hs_ne, hs_bound⟩ := hAK ε hε
  obtain ⟨u, hu, hu_avoid⟩ := exists_rat_gt_neg_one_avoiding s
  let a : ℚ := 0
  let b : ℚ := 1 + u
  let c : ℚ := 1
  let d : ℚ := -u
  have hdet : a * d - b * c ≠ 0 := by
    dsimp [a, b, c, d]
    linarith
  have hmob_finite : ∀ i : Fin ℓ, ∃ ri : ℚ,
      mobiusProj a b c d (s i) = (ri : WithTop ℚ) ∧ -1 < ri := by
    intro i
    cases hsi : s i with
    | top =>
      refine ⟨0, ?_, by norm_num⟩
      simp [mobiusProj_top, a, c]
    | coe q =>
      have hq_ne : q ≠ -1 := fun hq ↦ hs_ne i (by rw [hsi, hq])
      have hq_avoid : ¬ (-1 < q ∧ q ≤ u) := hu_avoid i q hsi
      have hden : c * q + d ≠ 0 := by
        dsimp [c, d]
        intro h
        have hqu : q = u := by linarith
        exact hq_avoid ⟨by linarith, hqu.le⟩
      refine ⟨(a * q + b) / (c * q + d), ?_, ?_⟩
      · simp [mobiusProj_coe, hden]
      · dsimp [a, b, c, d]
        have hlt_or_gt : q < -1 ∨ u < q := by
          rcases lt_trichotomy q (-1) with hlt | heq | hgt
          · exact Or.inl hlt
          · exact False.elim (hq_ne heq)
          · exact Or.inr (lt_of_not_ge fun hle ↦ hq_avoid ⟨hgt, hle⟩)
        rcases hlt_or_gt with hlt | hgt
        · have hneg : 1 * q + -u < 0 := by linarith
          rw [lt_div_iff_of_neg hneg]
          linarith
        · have hpos : 0 < 1 * q + -u := by linarith
          rw [lt_div_iff₀ hpos]
          linarith
  choose r hr_eq hr_gt using hmob_finite
  -- Step 2: clear the denominator of `u` via `m = u.den` to form an integral transform `B'`.
  let m : ℤ := (u.den : ℤ)
  have hm_pos : (0 : ℤ) < m := Int.natCast_pos.mpr u.pos
  have hm_ne : m ≠ 0 := hm_pos.ne'
  have hmu : (m : ℚ) * u = (u.num : ℚ) := by
    dsimp [m]
    rw [mul_comm]
    exact Rat.mul_den_eq_num (q := u)
  refine ⟨ℓ, r, hℓ, hr_gt, fun B ↦ ?_⟩
  let B' : Finset (ℤ × ℤ) := B.image fun p ↦ ((-u.num) * p.1 + (m + u.num) * p.2, m * p.1)
  have hmob_card : ∀ t : WithTop ℚ,
      (kakeyaProj t B').card = (kakeyaProj (mobiusProj a b c d t) B).card := fun t ↦ by
    have h := card_kakeyaProj_mobius_rat hdet hm_ne (a' := 0) (b' := m + u.num)
      (c' := m) (d' := -u.num) (by simp [a]) (by push_cast [b]; linarith [hmu])
      (by simp [c]) (by push_cast [d]; linarith [hmu]) t B
    simpa only [zero_mul, add_zero] using h
  -- Step 3: transfer the Arithmetic Kakeya inequality from `B'` back to `B` via `hmob_card`.
  have hneg1 : mobiusProj a b c d ((-1 : ℚ) : WithTop ℚ) = ((-1 : ℚ) : WithTop ℚ) := by
    have hden : c * (-1) + d ≠ 0 := by dsimp [c, d]; linarith
    simp only [mobiusProj_coe, hden, ↓reduceIte, WithTop.coe_eq_coe]
    dsimp [a, b, c, d]
    have hden' : (-1 - u : ℚ) ≠ 0 := by linarith
    rw [zero_mul, zero_add, show (1 : ℚ) * (-1) + -u = -1 - u by ring, div_eq_iff hden']
    ring
  have hcard_neg1 :
      (kakeyaProj ((-1 : ℚ) : WithTop ℚ) B).card =
        (kakeyaProj ((-1 : ℚ) : WithTop ℚ) B').card := by
    have h := (hmob_card ((-1 : ℚ) : WithTop ℚ)).symm
    rwa [hneg1] at h
  have hcard_i : ∀ i : Fin ℓ,
      (kakeyaProj (s i) B').card = (kakeyaProj (r i : WithTop ℚ) B).card := fun i ↦ by
    have h := hmob_card (s i)
    rwa [hr_eq i] at h
  calc ((kakeyaProj ((-1 : ℚ) : WithTop ℚ) B).card : ℝ)
      = ((kakeyaProj ((-1 : ℚ) : WithTop ℚ) B').card : ℝ) := by rw [hcard_neg1]
    _ ≤ ((Finset.univ.sup (fun i ↦ (kakeyaProj (s i) B').card) : ℕ) : ℝ) ^ (1 + ε) :=
        hs_bound B'
    _ = ((Finset.univ.sup (fun i ↦ (kakeyaProj (r i : WithTop ℚ) B).card) : ℕ) : ℝ) ^
          (1 + ε) := by
        congr 2
        exact Finset.sup_congr rfl fun i _ ↦ hcard_i i

end MobiusInvariance

section BaseCasesAndSharpness

/-- Square lattice witness `{0, ..., N}² ⊆ ℤ²`: `|π₀(Q_N)| = N + 1`. -/
theorem card_kakeyaProj_square_zero (N : ℕ) :
    (kakeyaProj (0 : ℚ) (Finset.Icc (0 : ℤ) N ×ˢ Finset.Icc (0 : ℤ) N)).card = N + 1 := by
  have himg : kakeyaProj (0 : ℚ) (Finset.Icc (0 : ℤ) N ×ˢ Finset.Icc (0 : ℤ) N) =
      (Finset.Icc (0 : ℤ) N).image (fun x : ℤ ↦ (x : ℚ)) := by
    ext z
    simp only [mem_kakeyaProj_coe_iff, zero_mul, add_zero, Finset.mem_image, Finset.mem_product,
      Finset.mem_Icc, Prod.exists]
    constructor
    · rintro ⟨x, y, ⟨hx, _⟩, rfl⟩; exact ⟨x, hx, rfl⟩
    · rintro ⟨x, hx, rfl⟩; exact ⟨x, 0, ⟨hx, by omega, by omega⟩, rfl⟩
  rw [himg, Finset.card_image_of_injective _ Int.cast_injective]
  simp only [Int.card_Icc, sub_zero]
  omega

/-- Square lattice witness `{0, ..., N}² ⊆ ℤ²`: `|π_∞(Q_N)| = N + 1`. -/
theorem card_kakeyaProj_square_top (N : ℕ) :
    (kakeyaProj ⊤ (Finset.Icc (0 : ℤ) N ×ˢ Finset.Icc (0 : ℤ) N)).card = N + 1 := by
  have himg : kakeyaProj ⊤ (Finset.Icc (0 : ℤ) N ×ˢ Finset.Icc (0 : ℤ) N) =
      (Finset.Icc (0 : ℤ) N).image (fun y : ℤ ↦ (y : ℚ)) := by
    ext z
    simp only [mem_kakeyaProj_top_iff, Finset.mem_image, Finset.mem_product,
      Finset.mem_Icc, Prod.exists]
    constructor
    · rintro ⟨x, y, ⟨_, hy⟩, rfl⟩; exact ⟨y, hy, rfl⟩
    · rintro ⟨y, hy, rfl⟩; exact ⟨0, y, ⟨⟨by omega, by omega⟩, hy⟩, rfl⟩
  rw [himg, Finset.card_image_of_injective _ Int.cast_injective]
  simp only [Int.card_Icc, sub_zero]
  omega

/-- Square lattice witness `{0, ..., N}² ⊆ ℤ²`: `|π_{-1}(Q_N)| = 2 N + 1`. -/
theorem card_kakeyaProj_square_neg_one (N : ℕ) :
    (kakeyaProj ((-1 : ℚ) : WithTop ℚ)
      (Finset.Icc (0 : ℤ) N ×ˢ Finset.Icc (0 : ℤ) N)).card = 2 * N + 1 := by
  have himg : kakeyaProj ((-1 : ℚ) : WithTop ℚ)
      (Finset.Icc (0 : ℤ) N ×ˢ Finset.Icc (0 : ℤ) N) =
      (Finset.Icc (-(N : ℤ)) N).image (fun z : ℤ ↦ (z : ℚ)) := by
    ext z
    simp only [mem_kakeyaProj_coe_iff, Finset.mem_image, Finset.mem_product,
      Finset.mem_Icc, Prod.exists]
    constructor
    · rintro ⟨x, y, ⟨hx, hy⟩, rfl⟩
      refine ⟨x - y, ⟨by omega, by omega⟩, ?_⟩
      push_cast; ring
    · rintro ⟨k, hk, rfl⟩
      by_cases hk0 : 0 ≤ k
      · refine ⟨k, 0, ⟨⟨hk0, hk.2⟩, ⟨le_rfl, by omega⟩⟩, ?_⟩
        push_cast; ring
      · refine ⟨0, -k, ⟨⟨le_rfl, by omega⟩, ⟨by omega, by omega⟩⟩, ?_⟩
        push_cast; ring
  rw [himg, Finset.card_image_of_injective _ Int.cast_injective]
  simp only [Int.card_Icc]
  omega

/-- Single-direction sharpness obstruction: no single slope `r ≠ -1` (`ℓ = 1`) can satisfy
`|π_{-1}(B)| ≤ |π_r(B)|^{1 + ε}` for all finite `B ⊆ ℤ × ℤ` and any `ε ≥ 0`. -/
theorem not_arithmeticKakeya_one_direction (r : WithTop ℚ)
    (hr : r ≠ ((-1 : ℚ) : WithTop ℚ)) (ε : ℝ) :
    ¬ ∀ B : Finset (ℤ × ℤ),
      ((kakeyaProj ((-1 : ℚ) : WithTop ℚ) B).card : ℝ) ≤
        ((kakeyaProj r B).card : ℝ) ^ (1 + ε) := by
  intro h
  cases r with
  | top =>
    let B : Finset (ℤ × ℤ) := {(0, 0), (1, 0)}
    have h1 : (kakeyaProj ⊤ B).card = 1 := by
      have : kakeyaProj ⊤ B = {(0 : ℚ)} := by
        ext z; simp [B]
      rw [this, Finset.card_singleton]
    have h2 : (kakeyaProj ((-1 : ℚ) : WithTop ℚ) B).card = 2 := by
      have : kakeyaProj ((-1 : ℚ) : WithTop ℚ) B = {(0 : ℚ), (1 : ℚ)} := by
        ext z
        simp only [mem_kakeyaProj_coe_iff, B, Finset.mem_insert, Finset.mem_singleton]
        constructor
        · rintro ⟨p, rfl | rfl, rfl⟩
          · left; norm_num
          · right; norm_num
        · rintro (rfl | rfl)
          · exact ⟨(0, 0), Or.inl rfl, by norm_num⟩
          · exact ⟨(1, 0), Or.inr rfl, by norm_num⟩
      rw [this, Finset.card_pair (by norm_num)]
    have hB := h B
    rw [h1, h2] at hB
    norm_num at hB
  | coe q =>
    have hq_ne : q ≠ -1 := fun hq ↦ hr (by rw [hq])
    let B : Finset (ℤ × ℤ) := {(0, 0), (-q.num, (q.den : ℤ))}
    have hq_mul : q * (q.den : ℚ) = (q.num : ℚ) := Rat.mul_den_eq_num (q := q)
    have h1 : (kakeyaProj (q : WithTop ℚ) B).card = 1 := by
      have : kakeyaProj (q : WithTop ℚ) B = {(0 : ℚ)} := by
        ext z
        simp only [mem_kakeyaProj_coe_iff, B, Finset.mem_insert, Finset.mem_singleton]
        constructor
        · rintro ⟨p, rfl | rfl, rfl⟩
          · norm_num
          · push_cast; linarith [hq_mul]
        · rintro rfl
          exact ⟨(0, 0), Or.inl rfl, by norm_num⟩
      rw [this, Finset.card_singleton]
    have h2 : (kakeyaProj ((-1 : ℚ) : WithTop ℚ) B).card = 2 := by
      have hne_val : ((-q.num : ℤ) : ℚ) + (-1 : ℚ) * ((q.den : ℤ) : ℚ) ≠ 0 := by
        intro hz
        apply hq_ne
        have hdn : (q.den : ℚ) ≠ 0 := by positivity
        apply mul_right_cancel₀ hdn
        push_cast at hz
        linarith [hq_mul]
      have : kakeyaProj ((-1 : ℚ) : WithTop ℚ) B =
          {(0 : ℚ), ((-q.num : ℤ) : ℚ) + (-1 : ℚ) * ((q.den : ℤ) : ℚ)} := by
        ext z
        simp only [mem_kakeyaProj_coe_iff, B, Finset.mem_insert, Finset.mem_singleton]
        constructor
        · rintro ⟨p, rfl | rfl, rfl⟩
          · left; norm_num
          · right; push_cast; ring
        · rintro (rfl | rfl)
          · exact ⟨(0, 0), Or.inl rfl, by norm_num⟩
          · exact ⟨(-q.num, (q.den : ℤ)), Or.inr rfl, by push_cast; ring⟩
      rw [this, Finset.card_pair hne_val.symm]
    have hB := h B
    rw [h1, h2] at hB
    norm_num at hB

end BaseCasesAndSharpness

end Int
