module

public import PaperLib.Analysis.BanachLocalTheory.Kahane
public import PaperLib.Computability.CommunicationComplexity.BooleanFourier

/-!
# Mixed-Norm Minkowski, Blei's Inequality, and Multilinear Bohnenblust--Hille

This module establishes the mixed-norm Minkowski inequality, Blei's mixed-norm inequality, and the
multilinear Bohnenblust--Hille inequality with exponential constant `(√3) ^ (k - 1)`:

1. **Mixed-norm Minkowski inequality** (`Real.sum_rpow_sum_rpow_le_mixed`): for `1 ≤ p ≤ q` and
   nonnegative `a : α → β → ℝ`,
   `(∑ y ∈ t, (∑ x ∈ s, a x y ^ p) ^ (q / p)) ^ (1 / q) ≤`
   `(∑ x ∈ s, (∑ y ∈ t, a x y ^ q) ^ (p / q)) ^ (1 / p)`.
2. **`k`-fold Hölder inequality** (`Real.sum_prod_le_prod_sum_rpow`) and **Blei's mixed-norm
   inequality** (`Real.blei_mixed_norm_le`) at the Bohnenblust--Hille exponent
   `TauCeti.bhExponent k = 2 * k / (k + 1)`.
3. **Multilinear Bohnenblust--Hille inequality** (`TauCeti.bh_multilinear_rpow_le`) for real
   multilinear forms bounded on Boolean sign vectors, together with its `MultilinearMap`
   corollaries (`TauCeti.bh_multilinearMap_rpow_le_of_bool`, `TauCeti.bh_multilinearMap_rpow_le`).
4. **Non-vacuity and sharpness witnesses**: exact attainment of `Real.blei_mixed_norm_le` on the
   `2 × 2` Hadamard/Walsh bilinear tensor `x₀ y₀ + x₀ y₁ + x₁ y₀ - x₁ y₁`, active evaluation of
   the Bohnenblust--Hille bound at `k = 2`, strict separation in mixed-norm Minkowski, and failure
   of mixed-norm Minkowski when `p > q`.

## Main declarations

- `Real.sum_rpow_sum_rpow_le_mixed`: finite mixed-norm Minkowski inequality for `1 ≤ p ≤ q`.
- `Real.sum_prod_le_prod_sum_rpow`: `k`-fold Hölder inequality for finite products.
- `TauCeti.bhExponent`, `TauCeti.bhExponent_def`, `TauCeti.one_le_bhExponent`,
  `TauCeti.bhExponent_lt_two`, `TauCeti.bhExponent_mono`: the Bohnenblust--Hille exponent
  `2 * k / (k + 1)` and its structural properties.
- `Real.blei_mixed_norm_le`: Blei's mixed-norm inequality for tensors on `Fin (m + 2) → Fin n`.
- `TauCeti.bh_multilinear_rpow_le`, `TauCeti.multilinearMap_apply_eq_sum`,
  `TauCeti.bh_multilinearMap_rpow_le_of_bool`, `TauCeti.bh_multilinearMap_rpow_le`: multilinear
  Bohnenblust--Hille inequality and its `MultilinearMap` corollaries.
- `TauCeti.hadamardBilinCoeff`, `TauCeti.hadamardBilinForm`,
  `TauCeti.hadamardBilinCoeff_witness`, `TauCeti.hadamardBilinForm_witness`,
  `Real.blei_mixed_norm_fin_two_eq`, `Real.sum_rpow_sum_rpow_mixed_strict_and_sharp`: active
  non-vacuity and sharpness witnesses.

## References

* Alexandros Eskenazis, Haonan Zhang, *Approximation of polynomials from Walsh tail spaces*,
  arXiv:2311.09021 (2023) (source licensed under CC BY 4.0).
-/

@[expose] public section

noncomputable section

open Finset
open PaperLib.BanachLocalTheory
open scoped BigOperators

/-! ### Section 1: Mixed-norm Minkowski and `k`-fold Hölder inequalities -/

namespace Real

private lemma sum_rpow_sum_le_sum_rpow {α β : Type*} (s : Finset α) (t : Finset β)
    (b : α → β → ℝ) (hb : ∀ x ∈ s, ∀ y ∈ t, 0 ≤ b x y) {r : ℝ} (hr : 1 ≤ r) :
    (∑ y ∈ t, (∑ x ∈ s, b x y) ^ r) ^ (1 / r) ≤
      ∑ x ∈ s, (∑ y ∈ t, b x y ^ r) ^ (1 / r) := by
  classical
  have hr0 : 0 < r := zero_lt_one.trans_le hr
  induction s using Finset.induction with
  | empty =>
    simp [Real.zero_rpow hr0.ne', Real.zero_rpow (inv_ne_zero hr0.ne')]
  | insert x₀ s' hx₀ ih =>
    have hb_s' : ∀ x ∈ s', ∀ y ∈ t, 0 ≤ b x y := fun x hx ↦ hb x (mem_insert_of_mem hx)
    have hf : ∀ y ∈ t, 0 ≤ b x₀ y := fun y hy ↦ hb x₀ (mem_insert_self x₀ s') y hy
    have hg : ∀ y ∈ t, 0 ≤ ∑ x ∈ s', b x y :=
      fun y hy ↦ sum_nonneg fun x hx ↦ hb_s' x hx y hy
    have hadd :
        (∑ y ∈ t, (∑ x ∈ insert x₀ s', b x y) ^ r) ^ (1 / r) =
          (∑ y ∈ t, (b x₀ y + ∑ x ∈ s', b x y) ^ r) ^ (1 / r) := by
      congr 1
      refine sum_congr rfl fun y _ ↦ ?_
      rw [sum_insert hx₀]
    rw [hadd, sum_insert hx₀]
    exact (Real.Lp_add_le_of_nonneg t hr hf hg).trans (add_le_add le_rfl (ih hb_s'))

/-- **Mixed-norm Minkowski inequality.** For finite sets `s : Finset α`, `t : Finset β`,
nonnegative `a : α → β → ℝ`, and exponents `1 ≤ p ≤ q`,
`(∑ y ∈ t, (∑ x ∈ s, a x y ^ p) ^ (q / p)) ^ (1 / q) ≤`
`(∑ x ∈ s, (∑ y ∈ t, a x y ^ q) ^ (p / q)) ^ (1 / p)`. -/
theorem sum_rpow_sum_rpow_le_mixed {α β : Type*} (s : Finset α) (t : Finset β)
    (a : α → β → ℝ) (ha : ∀ x ∈ s, ∀ y ∈ t, 0 ≤ a x y) {p q : ℝ} (hp : 1 ≤ p)
    (hpq : p ≤ q) :
    (∑ y ∈ t, (∑ x ∈ s, a x y ^ p) ^ (q / p)) ^ (1 / q) ≤
      (∑ x ∈ s, (∑ y ∈ t, a x y ^ q) ^ (p / q)) ^ (1 / p) := by
  have hp0 : 0 < p := zero_lt_one.trans_le hp
  have hq0 : 0 < q := hp0.trans_le hpq
  have hr1 : 1 ≤ q / p := (one_le_div hp0).2 hpq
  have hbase := sum_rpow_sum_le_sum_rpow s t (fun x y ↦ a x y ^ p)
    (fun x hx y hy ↦ Real.rpow_nonneg (ha x hx y hy) p) hr1
  have hrhs_eq :
      (∑ x ∈ s, (∑ y ∈ t, (a x y ^ p) ^ (q / p)) ^ (p / q)) =
        ∑ x ∈ s, (∑ y ∈ t, a x y ^ q) ^ (p / q) := by
    refine sum_congr rfl fun x hx ↦ congrArg (· ^ (p / q)) (sum_congr rfl fun y hy ↦ ?_)
    rw [← Real.rpow_mul (ha x hx y hy), mul_div_cancel₀ q hp0.ne']
  rw [one_div_div, hrhs_eq] at hbase
  have h_nn : 0 ≤ ∑ y ∈ t, (∑ x ∈ s, a x y ^ p) ^ (q / p) := sum_nonneg fun y hy ↦
    Real.rpow_nonneg (sum_nonneg fun x hx ↦ Real.rpow_nonneg (ha x hx y hy) p) _
  have hpow := Real.rpow_le_rpow (Real.rpow_nonneg h_nn _) hbase (one_div_nonneg.2 hp0.le)
  rwa [← Real.rpow_mul h_nn,
    show (p / q) * (1 / p) = 1 / q by field_simp [hp0.ne', hq0.ne']] at hpow

/-- **`k`-fold Hölder inequality.** For finite sets `s : Finset α`, `t : Finset β`, nonnegative
`f : β → α → ℝ`, and positive exponents `p : β → ℝ` satisfying `∑ j ∈ t, 1 / p j = 1`,
`∑ x ∈ s, ∏ j ∈ t, f j x ≤ ∏ j ∈ t, (∑ x ∈ s, f j x ^ p j) ^ (1 / p j)`. -/
theorem sum_prod_le_prod_sum_rpow {α β : Type*} (s : Finset α) (t : Finset β)
    (f : β → α → ℝ) (hf : ∀ j ∈ t, ∀ x ∈ s, 0 ≤ f j x)
    (p : β → ℝ) (hp : ∀ j ∈ t, 0 < p j) (hsum : ∑ j ∈ t, 1 / p j = 1) :
    ∑ x ∈ s, ∏ j ∈ t, f j x ≤ ∏ j ∈ t, (∑ x ∈ s, f j x ^ p j) ^ (1 / p j) := by
  let A : β → ℝ := fun j ↦ (∑ x ∈ s, f j x ^ p j) ^ (1 / p j)
  have hA_nn : ∀ j ∈ t, 0 ≤ A j := fun j hj ↦
    Real.rpow_nonneg (sum_nonneg fun x hx ↦ Real.rpow_nonneg (hf j hj x hx) _) _
  by_cases hzero : ∃ j ∈ t, A j = 0
  · obtain ⟨j₀, hj₀, hAj₀⟩ := hzero
    have hsum0 : ∑ x ∈ s, f j₀ x ^ p j₀ = 0 :=
      (Real.rpow_eq_zero
        (sum_nonneg fun x hx ↦ Real.rpow_nonneg (hf j₀ hj₀ x hx) _)
        (one_div_ne_zero (hp j₀ hj₀).ne')).1 hAj₀
    have hfx0 : ∀ x ∈ s, f j₀ x = 0 := fun x hx ↦ by
      have hp0 := (sum_eq_zero_iff_of_nonneg fun x' hx' ↦
        Real.rpow_nonneg (hf j₀ hj₀ x' hx') _).1 hsum0 x hx
      exact (Real.rpow_eq_zero (hf j₀ hj₀ x hx) (hp j₀ hj₀).ne').1 hp0
    have hlhs0 : ∑ x ∈ s, ∏ j ∈ t, f j x = 0 :=
      sum_eq_zero fun x hx ↦ prod_eq_zero hj₀ (hfx0 x hx)
    rw [hlhs0]
    exact prod_nonneg hA_nn
  · push Not at hzero
    have hA_pos : ∀ j ∈ t, 0 < A j :=
      fun j hj ↦ lt_of_le_of_ne (hA_nn j hj) (Ne.symm (hzero j hj))
    have hprod_pos : 0 < ∏ j ∈ t, A j := prod_pos hA_pos
    have hpoint (x : α) (hx : x ∈ s) :
        ∏ j ∈ t, (f j x / A j) ≤ ∑ j ∈ t, (1 / p j) * (f j x / A j) ^ p j := by
      have hgm := Real.geom_mean_le_arith_mean_weighted t (fun j ↦ 1 / p j)
        (fun j ↦ (f j x / A j) ^ p j)
        (fun j hj ↦ one_div_nonneg.2 (hp j hj).le) hsum
        (fun j hj ↦ Real.rpow_nonneg (div_nonneg (hf j hj x hx) (hA_nn j hj)) _)
      refine le_trans (le_of_eq (prod_congr rfl fun j hj ↦ ?_)) hgm
      rw [← Real.rpow_mul (div_nonneg (hf j hj x hx) (hA_nn j hj)),
        mul_one_div_cancel (hp j hj).ne', Real.rpow_one]
    have hdiv_sum :
        (∑ x ∈ s, ∏ j ∈ t, f j x) / (∏ j ∈ t, A j) ≤ 1 := by
      calc (∑ x ∈ s, ∏ j ∈ t, f j x) / (∏ j ∈ t, A j)
          = ∑ x ∈ s, (∏ j ∈ t, f j x) / (∏ j ∈ t, A j) := by rw [sum_div]
        _ = ∑ x ∈ s, ∏ j ∈ t, (f j x / A j) := by
            refine sum_congr rfl fun x _ ↦ ?_
            rw [prod_div_distrib]
        _ ≤ ∑ x ∈ s, ∑ j ∈ t, (1 / p j) * (f j x / A j) ^ p j :=
            sum_le_sum fun x hx ↦ hpoint x hx
        _ = ∑ j ∈ t, (1 / p j) * ∑ x ∈ s, (f j x / A j) ^ p j := by
            rw [sum_comm]
            exact sum_congr rfl fun j _ ↦ (mul_sum _ _ _).symm
        _ = ∑ j ∈ t, (1 / p j) * 1 := by
            refine sum_congr rfl fun j hj ↦ ?_
            have hAp : A j ^ p j = ∑ x ∈ s, f j x ^ p j := by
              dsimp [A]
              rw [← Real.rpow_mul (sum_nonneg fun x hx ↦ Real.rpow_nonneg (hf j hj x hx) _),
                one_div_mul_cancel (hp j hj).ne', Real.rpow_one]
            have hsum_pos : 0 < ∑ x ∈ s, f j x ^ p j := by
              rw [← hAp]; exact Real.rpow_pos_of_pos (hA_pos j hj) _
            have hsplit : ∑ x ∈ s, (f j x / A j) ^ p j =
                (∑ x ∈ s, f j x ^ p j) / A j ^ p j := by
              rw [sum_div]
              exact sum_congr rfl fun x hx ↦ Real.div_rpow (hf j hj x hx) (hA_nn j hj) _
            rw [hsplit, hAp, div_self hsum_pos.ne']
        _ = 1 := by
            simp_rw [mul_one]
            exact hsum
    exact (div_le_one hprod_pos).1 hdiv_sum

end Real

/-! ### Section 2: The Bohnenblust--Hille exponent `bhExponent` -/

namespace TauCeti

/-- The Bohnenblust--Hille exponent `2 * k / (k + 1)` for `k`-linear forms (`0` at `k = 0`, `1`
at `k = 1`, `4 / 3` at `k = 2`, strictly increasing toward `2`). -/
def bhExponent (k : ℕ) : ℝ :=
  2 * (k : ℝ) / ((k : ℝ) + 1)

/-- Defining formula for `TauCeti.bhExponent`. -/
theorem bhExponent_def (k : ℕ) :
    bhExponent k = 2 * (k : ℝ) / ((k : ℝ) + 1) :=
  rfl

/-- At `k = 0`, `bhExponent 0 = 0`. -/
@[simp, grind =]
theorem bhExponent_zero : bhExponent 0 = 0 := by
  simp [bhExponent_def]

/-- At `k = 1`, `bhExponent 1 = 1`. -/
@[simp, grind =]
theorem bhExponent_one : bhExponent 1 = 1 := by
  norm_num [bhExponent_def]

/-- At `k = 2`, `bhExponent 2 = 4 / 3`. -/
@[simp, grind =]
theorem bhExponent_two : bhExponent 2 = 4 / 3 := by
  norm_num [bhExponent_def]

/-- For every `k ≥ 1`, `bhExponent k` is strictly positive. -/
theorem bhExponent_pos {k : ℕ} (hk : 1 ≤ k) : 0 < bhExponent k := by
  have hkR : (1 : ℝ) ≤ k := Nat.one_le_cast.2 hk
  rw [bhExponent_def]
  positivity

/-- For every `k ≥ 1`, `1 ≤ bhExponent k`. -/
theorem one_le_bhExponent {k : ℕ} (hk : 1 ≤ k) : 1 ≤ bhExponent k := by
  have hkR : (1 : ℝ) ≤ k := Nat.one_le_cast.2 hk
  rw [bhExponent_def, one_le_div (by linarith)]
  linarith

/-- For every `k : ℕ`, `bhExponent k < 2`. -/
theorem bhExponent_lt_two (k : ℕ) : bhExponent k < 2 := by
  rw [bhExponent_def, div_lt_iff₀ (by positivity)]
  linarith

/-- `bhExponent` is monotone increasing on `ℕ`. -/
theorem bhExponent_mono {k l : ℕ} (hkl : k ≤ l) : bhExponent k ≤ bhExponent l := by
  have hklR : (k : ℝ) ≤ l := Nat.cast_le.2 hkl
  rw [bhExponent_def, bhExponent_def, div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith

end TauCeti

/-! ### Section 3: Blei's mixed-norm inequality -/

namespace Real

open TauCeti

private def glueFin {k n : ℕ} (S : Finset (Fin k))
    (u : S → Fin n) (v : {t : Fin k // t ∉ S} → Fin n) : Fin k → Fin n :=
  fun t ↦ if h : t ∈ S then u ⟨t, h⟩ else v ⟨t, h⟩

private def insertPredEquiv {k n : ℕ} {P Q : Fin k → Prop} (r : Fin k) (hr : ¬ P r)
    (hiff : ∀ t, Q t ↔ t = r ∨ P t) :
    (Fin n × ({t : Fin k // P t} → Fin n)) ≃ ({t : Fin k // Q t} → Fin n) where
  toFun p t := if h : t.val =
      r then p.1 else p.2 ⟨t.val, ((hiff t.val).mp t.property).resolve_left h⟩
  invFun f := (f ⟨r, (hiff r).mpr (Or.inl rfl)⟩, fun t ↦ f ⟨t.val, (hiff t.val).mpr
      (Or.inr t.property)⟩)
  left_inv p := by
    refine Prod.ext (by simp) ?_
    funext t
    have hne : t.val ≠ r := fun h ↦ hr (h ▸ t.property)
    dsimp only; simp [hne]
  right_inv f := by
    funext t; dsimp only
    split_ifs with h
    · exact congrArg f (Subtype.ext h.symm)
    · rfl

private def splitRestEquiv {k n : ℕ} {S : Finset (Fin k)} {r : Fin k} (hr : r ∉ S) :
    (Fin n × ({t : Fin k // t ∉ insert r S} → Fin n)) ≃ ({t : Fin k // t ∉ S} → Fin n) :=
  insertPredEquiv r (not_not.mpr (mem_insert_self r S)) fun t ↦ by
    by_cases h : t = r <;> simp [h, mem_insert, hr]

private def insertSubEquiv {k n : ℕ} {T : Finset (Fin k)} {r : Fin k} (hr : r ∉ T) :
    (Fin n × (T → Fin n)) ≃ (↥(insert r T) → Fin n) :=
  insertPredEquiv r hr fun _ ↦ mem_insert

private def insertEraseEquiv {k n : ℕ} {S : Finset (Fin k)} {r j : Fin k}
    (hr : r ∉ S) (hj : j ∈ S) :
    (Fin n × ((S.erase j) → Fin n)) ≃ (((insert r S).erase j) → Fin n) :=
  insertPredEquiv r (fun h ↦ hr (mem_erase.mp h).2) fun t ↦ by
    simp only [mem_erase, mem_insert]
    rcases eq_or_ne t r with rfl | hne
    · exact ⟨fun _ ↦ Or.inl rfl, fun _ ↦ ⟨fun h ↦ hr (h ▸ hj), Or.inl rfl⟩⟩
    · tauto

private def eraseInsertSelfEquiv {k n : ℕ} {S : Finset (Fin k)} {r : Fin k} (hr : r ∉ S) :
    (S → Fin n) ≃ (((insert r S).erase r) → Fin n) where
  toFun u t := u ⟨t.val, (mem_insert.mp (mem_erase.mp t.property).2).resolve_left
      (mem_erase.mp t.property).1⟩
  invFun u' t :=
    u' ⟨t.val, mem_erase.mpr ⟨fun h ↦ hr (h ▸ t.property), mem_insert_of_mem t.property⟩⟩
  left_inv _ := rfl
  right_inv _ := rfl

private def succAboveEraseEquiv {m : ℕ} (j : Fin (m + 2)) :
    Fin (m + 1) ≃ {t : Fin (m + 2) // t ∈ (univ : Finset (Fin (m + 2))).erase j} :=
  Equiv.ofBijective
    (fun i ↦ ⟨j.succAbove i, mem_erase.mpr ⟨Fin.succAbove_ne j i, mem_univ _⟩⟩)
    ⟨fun _ _ h ↦ Fin.succAbove_right_injective (Subtype.ext_iff.mp h),
     fun ⟨_, ht⟩ ↦ let ⟨i, hi⟩ := Fin.exists_succAbove_eq (mem_erase.mp ht).1
       ⟨i, Subtype.ext hi⟩⟩

private def extendCoord {k n : ℕ} (S : Finset (Fin k)) (j : Fin k)
    (x : Fin n) (u' : (S.erase j) → Fin n) (t : S) : Fin n :=
  if ht : t.val = j then x else u' ⟨t.val, mem_erase.mpr ⟨ht, t.property⟩⟩

private lemma glueFin_insert {k n : ℕ} {S : Finset (Fin k)} {r : Fin k} (hr : r ∉ S)
    (u : S → Fin n) (x : Fin n) (v' : {t : Fin k // t ∉ insert r S} → Fin n) :
    glueFin S u (splitRestEquiv hr (x, v')) =
      glueFin (insert r S) (insertSubEquiv hr (x, u)) v' := by
  funext t
  dsimp [glueFin, splitRestEquiv, insertSubEquiv, insertPredEquiv]
  by_cases htS : t ∈ S
  · have htr : t ≠ r := fun h ↦ hr (h ▸ htS)
    simp [htS, htr]
  · by_cases htr : t = r
    · subst htr; simp [htS]
    · simp [htS, htr]

private lemma glueFin_insert_extend {k n : ℕ} {S : Finset (Fin k)} {r j : Fin k}
    (hr : r ∉ S) (hj : j ∈ S) (x₀ x : Fin n) (u' : (S.erase j) → Fin n)
    (v' : {t : Fin k // t ∉ insert r S} → Fin n) :
    glueFin S (extendCoord S j x₀ u') (splitRestEquiv hr (x, v')) =
      glueFin (insert r S) (extendCoord (insert r S) j x₀ (insertEraseEquiv hr hj (x, u'))) v' := by
  funext t
  dsimp [glueFin, extendCoord, splitRestEquiv, insertEraseEquiv, insertPredEquiv]
  by_cases htj : t = j
  · subst htj; simp [hj]
  · by_cases htS : t ∈ S
    · have htr : t ≠ r := fun h ↦ hr (h ▸ htS)
      simp [htS, htj, htr]
    · by_cases htr : t = r
      · subst htr; simp [htS, htj]
      · simp [htS, htr]

private lemma glueFin_insert_self {k n : ℕ} {S : Finset (Fin k)} {r : Fin k}
    (hr : r ∉ S) (x : Fin n) (u : S → Fin n)
    (v' : {t : Fin k // t ∉ insert r S} → Fin n) :
    glueFin S u (splitRestEquiv hr (x, v')) =
      glueFin (insert r S) (extendCoord (insert r S) r x (eraseInsertSelfEquiv hr u)) v' := by
  funext t
  dsimp [glueFin, extendCoord, splitRestEquiv, eraseInsertSelfEquiv, insertPredEquiv]
  by_cases htr : t = r
  · subst htr; simp [hr]
  · by_cases htS : t ∈ S
    · simp [htS, htr]
    · simp [htS, htr]

private def bleiPhi {m n : ℕ} (b : (Fin (m + 2) → Fin n) → ℝ)
    (S : Finset (Fin (m + 2))) (j : Fin (m + 2))
    (v : {t : Fin (m + 2) // t ∉ S} → Fin n) : ℝ :=
  let p : ℝ := ((m + 1 : ℕ) : ℝ) * ((m + 3 : ℕ) : ℝ) / ((m + 2 : ℕ) : ℝ)
  let q : ℝ := ((m + 3 : ℕ) : ℝ)
  if _ : j ∈ S then
    (∑ u' : (S.erase j) → Fin n,
      (∑ x : Fin n, b (glueFin S (extendCoord S j x u') v) ^ q) ^ (p / q)) ^ (1 / p)
  else
    (∑ u : S → Fin n, b (glueFin S u v) ^ p) ^ (1 / p)

private lemma bleiPhi_nonneg {m n : ℕ} (b : (Fin (m + 2) → Fin n) → ℝ) (hb : ∀ i, 0 ≤ b i)
    (S : Finset (Fin (m + 2))) (j : Fin (m + 2))
    (v : {t : Fin (m + 2) // t ∉ S} → Fin n) : 0 ≤ bleiPhi b S j v := by
  dsimp [bleiPhi]
  split_ifs
  · exact Real.rpow_nonneg
      (sum_nonneg fun _ _ ↦ Real.rpow_nonneg
        (sum_nonneg fun _ _ ↦ Real.rpow_nonneg (hb _) _) _) _
  · exact Real.rpow_nonneg (sum_nonneg fun _ _ ↦ Real.rpow_nonneg (hb _) _) _

private lemma blei_step {m n : ℕ} (b : (Fin (m + 2) → Fin n) → ℝ) (hb : ∀ i, 0 ≤ b i)
    (S : Finset (Fin (m + 2))) (r : Fin (m + 2)) (hr : r ∉ S) :
    ∑ v : {t : Fin (m + 2) // t ∉ S} → Fin n, ∏ j : Fin (m + 2), bleiPhi b S j v ≤
      ∑ v' : {t : Fin (m + 2) // t ∉ insert r S} → Fin n,
        ∏ j : Fin (m + 2), bleiPhi b (insert r S) j v' := by
  set p : ℝ := ((m + 1 : ℕ) : ℝ) * ((m + 3 : ℕ) : ℝ) / ((m + 2 : ℕ) : ℝ)
  set q : ℝ := ((m + 3 : ℕ) : ℝ)
  have hp1 : 1 ≤ p := by
    dsimp [p]
    rw [one_le_div (by positivity)]
    push_cast
    nlinarith
  have hp0 : 0 < p := zero_lt_one.trans_le hp1
  have hq0 : 0 < q := by dsimp [q]; positivity
  have hpq : p ≤ q := by
    dsimp [p, q]
    rw [div_le_iff₀ (by positivity)]
    push_cast
    nlinarith
  rw [← (splitRestEquiv hr).sum_comp, Fintype.sum_prod_type, sum_comm]
  refine sum_le_sum fun v' _ ↦ ?_
  let expFn : Fin (m + 2) → ℝ := fun j ↦ if j = r then q else p
  have hexp_pos (j : Fin (m + 2)) : 0 < expFn j := by
    dsimp [expFn]; split_ifs <;> assumption
  have hexp_sum : ∑ j : Fin (m + 2), 1 / expFn j = 1 := by
    have hsplit : (∑ j : Fin (m + 2), 1 / expFn j) =
        ∑ j : Fin (m + 2), (if j = r then 1 / q else 1 / p) :=
      sum_congr rfl fun j _ ↦ by dsimp [expFn]; split_ifs <;> rfl
    rw [hsplit, sum_ite, sum_const, sum_const]
    have hfilter1 : ({j : Fin (m + 2) | j = r} : Finset _) = {r} := by
      ext j; simp
    have hfilter2 : ({j : Fin (m + 2) | ¬ j = r} : Finset _) = univ.erase r := by
      ext j; simp [ne_comm]
    rw [hfilter1, hfilter2, card_singleton, card_erase_of_mem (mem_univ r), card_univ,
      Fintype.card_fin]
    have hsub : ((m + 2 - 1 : ℕ) : ℝ) = ((m + 1 : ℕ) : ℝ) := by norm_num
    rw [nsmul_eq_mul, nsmul_eq_mul, Nat.cast_one, one_mul, hsub]
    dsimp [p, q]
    push_cast
    field_simp
    ring
  have hholder := Real.sum_prod_le_prod_sum_rpow (univ : Finset (Fin n))
    (univ : Finset (Fin (m + 2)))
    (fun j x ↦ bleiPhi b S j (splitRestEquiv hr (x, v')))
    (fun j _ x _ ↦ bleiPhi_nonneg b hb S j _) expFn (fun j _ ↦ hexp_pos j) hexp_sum
  refine hholder.trans (prod_le_prod₀ (fun j _ ↦ Real.rpow_nonneg
    (sum_nonneg fun x _ ↦ Real.rpow_nonneg (bleiPhi_nonneg b hb S j _) _) _) fun j _ ↦ ?_)
  by_cases hjr : j = r
  · subst hjr
    have heval (x : Fin n) :
        bleiPhi b S j (splitRestEquiv hr (x, v')) ^ expFn j =
          (∑ u : S → Fin n,
            b (glueFin (insert j S) (extendCoord (insert j S) j x
              (eraseInsertSelfEquiv hr u)) v') ^ p) ^ (q / p) := by
      simp only [bleiPhi, expFn, hr, ↓reduceDIte, ↓reduceIte]
      rw [← Real.rpow_mul (sum_nonneg fun _ _ ↦ Real.rpow_nonneg (hb _) _),
        one_div_mul_eq_div]
      congr 1
      refine sum_congr rfl fun u _ ↦ ?_
      rw [glueFin_insert_self hr]
    simp only [expFn, ↓reduceIte]
    simp_rw [show ∀ x : Fin n,
        bleiPhi b S j (splitRestEquiv hr (x, v')) ^ q =
          (∑ u : S → Fin n,
            b (glueFin (insert j S) (extendCoord (insert j S) j x
              (eraseInsertSelfEquiv hr u)) v') ^ p) ^ (q / p) from fun x ↦ by
      simpa [expFn] using heval x]
    have hmink := Real.sum_rpow_sum_rpow_le_mixed (univ : Finset (S → Fin n))
      (univ : Finset (Fin n))
      (fun u x ↦ b (glueFin (insert j S) (extendCoord (insert j S) j x
        (eraseInsertSelfEquiv hr u)) v'))
      (fun u _ x _ ↦ hb _) hp1 hpq
    refine hmink.trans_eq ?_
    simp only [bleiPhi, mem_insert_self, ↓reduceDIte]
    congr 1
    exact Fintype.sum_equiv (eraseInsertSelfEquiv hr) _ _ fun _ ↦ rfl
  · by_cases hjS : j ∈ S
    · have hjS' : j ∈ insert r S := mem_insert_of_mem hjS
      have hpow_inner (x : Fin n) :
          bleiPhi b S j (splitRestEquiv hr (x, v')) ^ p =
            ∑ u' : (S.erase j) → Fin n,
              (∑ x₀ : Fin n,
                b (glueFin (insert r S) (extendCoord (insert r S) j x₀
                  (insertEraseEquiv hr hjS (x, u'))) v') ^ q) ^ (p / q) := by
        simp only [bleiPhi, hjS, ↓reduceDIte]
        rw [← Real.rpow_mul (sum_nonneg fun _ _ ↦ Real.rpow_nonneg
            (sum_nonneg fun _ _ ↦ Real.rpow_nonneg (hb _) _) _),
          one_div_mul_cancel hp0.ne', Real.rpow_one]
        refine sum_congr rfl fun u' _ ↦ ?_
        congr 1
        refine sum_congr rfl fun x₀ _ ↦ ?_
        rw [glueFin_insert_extend hr hjS]
      simp only [expFn, hjr, ↓reduceIte]
      simp_rw [hpow_inner]
      simp only [bleiPhi, hjS', ↓reduceDIte]
      rw [← (insertEraseEquiv hr hjS).sum_comp, Fintype.sum_prod_type]
    · have hjS' : j ∉ insert r S := by simp [hjS, hjr]
      have hpow_inner (x : Fin n) :
          bleiPhi b S j (splitRestEquiv hr (x, v')) ^ p =
            ∑ u : S → Fin n, b (glueFin (insert r S) (insertSubEquiv hr (x, u)) v') ^ p := by
        simp only [bleiPhi, hjS, ↓reduceDIte]
        rw [← Real.rpow_mul (sum_nonneg fun _ _ ↦ Real.rpow_nonneg (hb _) _),
          one_div_mul_cancel hp0.ne', Real.rpow_one]
        refine sum_congr rfl fun u _ ↦ ?_
        rw [glueFin_insert hr]
      simp only [expFn, hjr, ↓reduceIte]
      simp_rw [hpow_inner]
      simp only [bleiPhi, hjS', ↓reduceDIte]
      rw [← (insertSubEquiv hr).sum_comp, Fintype.sum_prod_type]

private lemma blei_loop {m n : ℕ} (b : (Fin (m + 2) → Fin n) → ℝ) (hb : ∀ i, 0 ≤ b i)
    (S : Finset (Fin (m + 2))) :
    ∑ i : Fin (m + 2) → Fin n, b i ^ ((m + 2 : ℕ) : ℝ) ≤
      ∑ v : {t : Fin (m + 2) // t ∉ S} → Fin n, ∏ j : Fin (m + 2), bleiPhi b S j v := by
  induction S using Finset.induction with
  | empty =>
    let e : ({t : Fin (m + 2) // t ∉ (∅ : Finset (Fin (m + 2)))} → Fin n) ≃
        (Fin (m + 2) → Fin n) :=
      { toFun := fun v t ↦ v ⟨t, notMem_empty t⟩
        invFun := fun w t ↦ w t.val
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl }
    rw [← e.sum_comp]
    refine le_of_eq (sum_congr rfl fun v _ ↦ ?_)
    have hfactor (j : Fin (m + 2)) : bleiPhi b ∅ j v = b (e v) := by
      simp only [bleiPhi, notMem_empty, ↓reduceDIte]
      have huniq :
          (univ : Finset (↥(∅ : Finset (Fin (m + 2))) → Fin n)) =
            {fun t ↦ False.elim (notMem_empty t.val t.property)} := by
        ext u
        simp only [mem_univ, mem_singleton, true_iff]
        funext t
        exact False.elim (notMem_empty t.val t.property)
      rw [huniq, sum_singleton]
      have hp0 : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) * ((m + 3 : ℕ) : ℝ) / ((m + 2 : ℕ) : ℝ) := by
        positivity
      rw [← Real.rpow_mul (hb _), mul_one_div_cancel hp0.ne', Real.rpow_one]
      congr 1
    simp_rw [hfactor, prod_const, card_univ, Fintype.card_fin]
    rw [Real.rpow_natCast]
  | insert r S hr ih =>
    exact ih.trans (blei_step b hb S r hr)

/-- **Blei's mixed-norm inequality.** For all `m n : ℕ` and nonnegative
`a : (Fin (m + 2) → Fin n) → ℝ`,
`(∑ i, a i ^ bhExponent (m + 2)) ^ (1 / bhExponent (m + 2)) ≤`
`(∏ j, (∑ i', (∑ x, a (Fin.insertNth j x i') ^ 2) ^ (bhExponent (m + 1) / 2)) ^`
`  (1 / bhExponent (m + 1))) ^ (1 / ((m + 2 : ℕ) : ℝ))`. -/
theorem blei_mixed_norm_le {m n : ℕ} (a : (Fin (m + 2) → Fin n) → ℝ) (ha : ∀ i, 0 ≤ a i) :
    (∑ i : Fin (m + 2) → Fin n, a i ^ bhExponent (m + 2)) ^ (1 / bhExponent (m + 2)) ≤
      (∏ j : Fin (m + 2),
        (∑ i' : Fin (m + 1) → Fin n,
          (∑ x : Fin n, a (Fin.insertNth j x i') ^ 2) ^ (bhExponent (m + 1) / 2)) ^
            (1 / bhExponent (m + 1))) ^ (1 / ((m + 2 : ℕ) : ℝ)) := by
  let b : (Fin (m + 2) → Fin n) → ℝ := fun i ↦ a i ^ ((2 : ℝ) / ((m + 3 : ℕ) : ℝ))
  have hb : ∀ i, 0 ≤ b i := fun i ↦ Real.rpow_nonneg (ha i) _
  have hloop := blei_loop b hb univ
  let v₀ : {t : Fin (m + 2) // t ∉ (univ : Finset (Fin (m + 2)))} → Fin n :=
    fun t ↦ False.elim (t.property (mem_univ t.val))
  have hv₀_uniq :
      (univ : Finset ({t : Fin (m + 2) // t ∉ (univ : Finset (Fin (m + 2)))} → Fin n)) = {v₀} := by
    ext v
    simp only [mem_univ, mem_singleton, true_iff]
    funext t
    exact False.elim (t.property (mem_univ t.val))
  rw [hv₀_uniq, sum_singleton] at hloop
  have hpow_lhs (i : Fin (m + 2) → Fin n) :
      b i ^ ((m + 2 : ℕ) : ℝ) = a i ^ bhExponent (m + 2) := by
    dsimp [b]
    rw [← Real.rpow_mul (ha i), bhExponent_def]
    congr 1
    push_cast
    ring
  have hfactor (j : Fin (m + 2)) :
      bleiPhi b univ j v₀ =
        (∑ i' : Fin (m + 1) → Fin n,
          (∑ x : Fin n, a (Fin.insertNth j x i') ^ 2) ^ (bhExponent (m + 1) / 2)) ^
            (1 / (((m + 1 : ℕ) : ℝ) * ((m + 3 : ℕ) : ℝ) / ((m + 2 : ℕ) : ℝ))) := by
    simp only [bleiPhi, mem_univ, ↓reduceDIte]
    congr 1
    let e' : (Fin (m + 1) → Fin n) ≃
        (((univ : Finset (Fin (m + 2))).erase j) → Fin n) :=
      Equiv.arrowCongr (succAboveEraseEquiv j) (Equiv.refl (Fin n))
    rw [← e'.sum_comp]
    refine sum_congr rfl fun i' _ ↦ ?_
    have hinner :
        (∑ x : Fin n,
          b (glueFin univ (extendCoord univ j x (e' i')) v₀) ^ ((m + 3 : ℕ) : ℝ)) =
          ∑ x : Fin n, a (Fin.insertNth j x i') ^ 2 := by
      refine sum_congr rfl fun x _ ↦ ?_
      have hglue : glueFin univ (extendCoord univ j x (e' i')) v₀ = Fin.insertNth j x i' := by
        funext t
        induction t using Fin.succAboveCases j with
        | x => simp [glueFin, extendCoord]
        | p k =>
          have hne : j.succAbove k ≠ j := Fin.succAbove_ne j k
          simp only [glueFin, mem_univ, ↓reduceDIte, extendCoord, hne,
            Fin.insertNth_apply_succAbove]
          change i' ((succAboveEraseEquiv j).symm (succAboveEraseEquiv j k)) = i' k
          simp
      rw [hglue]
      dsimp [b]
      rw [← Real.rpow_mul (ha _), div_mul_cancel₀ _ (by positivity), Real.rpow_two]
    rw [hinner]
    congr 1
    rw [bhExponent_def]
    push_cast
    field_simp
    ring
  simp_rw [hpow_lhs, hfactor] at hloop
  have hexp_pos : 0 < bhExponent (m + 2) := bhExponent_pos (by omega)
  have hpow := Real.rpow_le_rpow
    (sum_nonneg fun i _ ↦ Real.rpow_nonneg (ha i) _) hloop (one_div_nonneg.2 hexp_pos.le)
  refine hpow.trans_eq ?_
  have hsum_nn (j : Fin (m + 2)) :
      0 ≤ ∑ i' : Fin (m + 1) → Fin n,
        (∑ x : Fin n, a (Fin.insertNth j x i') ^ 2) ^ (bhExponent (m + 1) / 2) :=
    sum_nonneg fun _ _ ↦ Real.rpow_nonneg (sum_nonneg fun _ _ ↦ sq_nonneg _) _
  rw [← Real.finsetProd_rpow univ _ (fun j _ ↦ Real.rpow_nonneg (hsum_nn j) _),
    ← Real.finsetProd_rpow univ _ (fun j _ ↦ Real.rpow_nonneg (hsum_nn j) _)]
  refine prod_congr rfl fun j _ ↦ ?_
  rw [← Real.rpow_mul (hsum_nn j), ← Real.rpow_mul (hsum_nn j)]
  congr 1
  rw [bhExponent_def, bhExponent_def]
  push_cast; field_simp; ring

end Real

/-! ### Section 4: Multilinear Bohnenblust--Hille inequality -/

namespace TauCeti

private lemma boolSign_decide_eq_coe (u : ℤˣ) :
    CommunicationComplexity.boolSign (decide (u = -1)) = ((u : ℤ) : ℝ) := by
  rcases Int.units_eq_one_or u with rfl | rfl <;> simp

private lemma bh_multilinear_rpow_le_step {m n : ℕ}
    (ih : ∀ (c' : (Fin (m + 1) → Fin n) → ℝ) {M : ℝ}, 0 ≤ M →
      (∀ x' : Fin (m + 1) → Fin n → Bool,
        |∑ i' : Fin (m + 1) → Fin n,
          c' i' * ∏ r : Fin (m + 1), CommunicationComplexity.boolSign (x' r (i' r))| ≤ M) →
      (∑ i' : Fin (m + 1) → Fin n, |c' i'| ^ bhExponent (m + 1)) ^ (1 / bhExponent (m + 1)) ≤
        (Real.sqrt 3) ^ m * M)
    (c : (Fin (m + 2) → Fin n) → ℝ) {M : ℝ} (hM₀ : 0 ≤ M)
    (hM : ∀ x : Fin (m + 2) → Fin n → Bool,
      |∑ i : Fin (m + 2) → Fin n,
        c i * ∏ r : Fin (m + 2), CommunicationComplexity.boolSign (x r (i r))| ≤ M) :
    (∑ i : Fin (m + 2) → Fin n, |c i| ^ bhExponent (m + 2)) ^ (1 / bhExponent (m + 2)) ≤
      (Real.sqrt 3) ^ (m + 1) * M := by
  refine (Real.blei_mixed_norm_le (fun i : Fin (m + 2) → Fin n ↦ |c i|)
    (fun _ ↦ abs_nonneg _)).trans ?_
  set p : ℝ := bhExponent (m + 1)
  have hp1 : 1 ≤ p := one_le_bhExponent (by omega)
  have hp0 : 0 < p := zero_lt_one.trans_le hp1
  have hp2 : p < 2 := bhExponent_lt_two (m + 1)
  have hbranch (j : Fin (m + 2)) :
      (∑ i' : Fin (m + 1) → Fin n,
        (∑ y : Fin n, |c (Fin.insertNth j y i')| ^ 2) ^ (p / 2)) ^ (1 / p) ≤
        (Real.sqrt 3) ^ (m + 1) * M := by
    have hpoint (i' : Fin (m + 1) → Fin n) :
        (∑ y : Fin n, |c (Fin.insertNth j y i')| ^ 2) ^ (p / 2) ≤
          (Real.sqrt 3) ^ p *
            𝔼 ε : Fin n → ℤˣ, |∑ y : Fin n, ((ε y : ℤ) : ℝ) * c (Fin.insertNth j y i')| ^ p := by
      let v : Fin n → ℝ := fun y ↦ c (Fin.insertNth j y i')
      have hk := khintchineLowerConst_mul_norm_toLp_two_le_rademacherMoment hp1 v
      rw [khintchineLowerConst_of_lt_two hp2] at hk
      have hv_norm : ‖WithLp.toLp 2 v‖ = (∑ y : Fin n, |v y| ^ 2) ^ (1 / 2 : ℝ) := by
        rw [PiLp.norm_eq_of_L2, Real.sqrt_eq_rpow]
        simp [Real.norm_eq_abs]
      have hk' : ‖WithLp.toLp 2 v‖ ≤ Real.sqrt 3 * rademacherMomentKhintchine p v := by
        rw [one_div, mul_comm, ← div_eq_mul_inv,
          div_le_iff₀ (Real.sqrt_pos.2 (by norm_num))] at hk
        linarith
      have hpow := Real.rpow_le_rpow (norm_nonneg _) hk' hp0.le
      rw [hv_norm, ← Real.rpow_mul (sum_nonneg fun _ _ ↦ sq_nonneg _), one_div_mul_eq_div,
        Real.mul_rpow (Real.sqrt_nonneg 3) (rademacherMoment_nonneg_khintchine p v),
        rademacherMoment_rpow_khintchine hp0.ne'] at hpow
      refine hpow.trans_eq ?_
      congr 1
      refine expect_congr rfl fun ε _ ↦ ?_
      simp [Real.norm_eq_abs, Units.smul_def, zsmul_eq_mul, v]
    have hsum_le :
        ∑ i' : Fin (m + 1) → Fin n,
          (∑ y : Fin n, |c (Fin.insertNth j y i')| ^ 2) ^ (p / 2) ≤
          (Real.sqrt 3) ^ p *
            𝔼 ε : Fin n → ℤˣ, ∑ i' : Fin (m + 1) → Fin n,
              |∑ y : Fin n, ((ε y : ℤ) : ℝ) * c (Fin.insertNth j y i')| ^ p := by
      refine (sum_le_sum fun i' _ ↦ hpoint i').trans_eq ?_
      rw [← mul_sum, expect_sum_comm]
    have hexp_le :
        (𝔼 ε : Fin n → ℤˣ, ∑ i' : Fin (m + 1) → Fin n,
            |∑ y : Fin n, ((ε y : ℤ) : ℝ) * c (Fin.insertNth j y i')| ^ p) ≤
          ((Real.sqrt 3) ^ m * M) ^ p := by
      refine expect_le univ_nonempty fun ε _ ↦ ?_
      let cε : (Fin (m + 1) → Fin n) → ℝ :=
        fun i' ↦ ∑ y : Fin n, ((ε y : ℤ) : ℝ) * c (Fin.insertNth j y i')
      have hMε : ∀ x' : Fin (m + 1) → Fin n → Bool,
          |∑ i' : Fin (m + 1) → Fin n,
            cε i' * ∏ r : Fin (m + 1), CommunicationComplexity.boolSign (x' r (i' r))| ≤ M := by
        intro x'
        let bε : Fin n → Bool := fun y ↦ decide (ε y = -1)
        let x : Fin (m + 2) → Fin n → Bool := Fin.insertNth j bε x'
        have hsum_eq :
            (∑ i' : Fin (m + 1) → Fin n,
              cε i' * ∏ r : Fin (m + 1), CommunicationComplexity.boolSign (x' r (i' r))) =
              ∑ i : Fin (m + 2) → Fin n,
                c i * ∏ s : Fin (m + 2), CommunicationComplexity.boolSign (x s (i s)) := by
          rw [← (Fin.insertNthEquiv (fun _ ↦ Fin n) j).sum_comp, Fintype.sum_prod_type, sum_comm]
          refine sum_congr rfl fun i' _ ↦ ?_
          dsimp [cε]
          rw [sum_mul]
          refine sum_congr rfl fun y _ ↦ ?_
          have hprod :
              (∏ s : Fin (m + 2),
                CommunicationComplexity.boolSign
                  (x s (Fin.insertNth (α := fun _ ↦ Fin n) j y i' s))) =
                ((ε y : ℤ) : ℝ) *
                  ∏ r : Fin (m + 1), CommunicationComplexity.boolSign (x' r (i' r)) := by
            rw [Fin.prod_univ_succAbove
              (fun s ↦ CommunicationComplexity.boolSign
                (x s (Fin.insertNth (α := fun _ ↦ Fin n) j y i' s))) j]
            simp [x, bε, boolSign_decide_eq_coe]
          rw [hprod]
          ring
        rw [hsum_eq]
        exact hM x
      have hih := ih cε hM₀ hMε
      have hih_pow := Real.rpow_le_rpow
        (Real.rpow_nonneg (sum_nonneg fun _ _ ↦ Real.rpow_nonneg (abs_nonneg _) _) _)
        hih hp0.le
      rwa [← Real.rpow_mul (sum_nonneg fun _ _ ↦ Real.rpow_nonneg (abs_nonneg _) _),
        one_div_mul_cancel hp0.ne', Real.rpow_one] at hih_pow
    have htotal :
        ∑ i' : Fin (m + 1) → Fin n,
          (∑ y : Fin n, |c (Fin.insertNth j y i')| ^ 2) ^ (p / 2) ≤
          ((Real.sqrt 3) ^ (m + 1) * M) ^ p := by
      refine hsum_le.trans ((mul_le_mul_of_nonneg_left hexp_le
        (Real.rpow_nonneg (Real.sqrt_nonneg 3) p)).trans_eq ?_)
      rw [← Real.mul_rpow (Real.sqrt_nonneg 3) (mul_nonneg (pow_nonneg (Real.sqrt_nonneg 3) m)
        hM₀), pow_succ']
      congr 1; ring
    have hpow := Real.rpow_le_rpow
      (sum_nonneg fun _ _ ↦ Real.rpow_nonneg (sum_nonneg fun _ _ ↦ sq_nonneg _) _)
      htotal (one_div_nonneg.2 hp0.le)
    rwa [← Real.rpow_mul (mul_nonneg (pow_nonneg (Real.sqrt_nonneg 3) (m + 1)) hM₀),
      mul_one_div_cancel hp0.ne', Real.rpow_one] at hpow
  have hprod_le :
      ∏ j : Fin (m + 2),
        (∑ i' : Fin (m + 1) → Fin n,
          (∑ y : Fin n, |c (Fin.insertNth j y i')| ^ 2) ^ (p / 2)) ^ (1 / p) ≤
        ((Real.sqrt 3) ^ (m + 1) * M) ^ ((m + 2 : ℕ) : ℝ) := by
    calc ∏ j : Fin (m + 2),
          (∑ i' : Fin (m + 1) → Fin n,
            (∑ y : Fin n, |c (Fin.insertNth j y i')| ^ 2) ^ (p / 2)) ^ (1 / p)
        ≤ ∏ _j : Fin (m + 2), ((Real.sqrt 3) ^ (m + 1) * M) :=
          prod_le_prod₀ (fun j _ ↦ Real.rpow_nonneg
            (sum_nonneg fun _ _ ↦ Real.rpow_nonneg (sum_nonneg fun _ _ ↦ sq_nonneg _) _) _)
            (fun j _ ↦ hbranch j)
      _ = ((Real.sqrt 3) ^ (m + 1) * M) ^ ((m + 2 : ℕ) : ℝ) := by
          rw [prod_const, card_univ, Fintype.card_fin, Real.rpow_natCast]
  have hpow_outer := Real.rpow_le_rpow
    (prod_nonneg fun j _ ↦ Real.rpow_nonneg
      (sum_nonneg fun _ _ ↦ Real.rpow_nonneg (sum_nonneg fun _ _ ↦ sq_nonneg _) _) _)
    hprod_le (by positivity : (0 : ℝ) ≤ 1 / ((m + 2 : ℕ) : ℝ))
  refine hpow_outer.trans_eq ?_
  rw [← Real.rpow_mul (mul_nonneg (pow_nonneg (Real.sqrt_nonneg 3) (m + 1)) hM₀),
    mul_one_div_cancel (by positivity), Real.rpow_one]

private theorem bh_multilinear_rpow_le_aux (m n : ℕ) :
    ∀ (c : (Fin (m + 1) → Fin n) → ℝ) {M : ℝ}, 0 ≤ M →
      (∀ x : Fin (m + 1) → Fin n → Bool,
        |∑ i : Fin (m + 1) → Fin n,
          c i * ∏ r : Fin (m + 1), CommunicationComplexity.boolSign (x r (i r))| ≤ M) →
      (∑ i : Fin (m + 1) → Fin n, |c i| ^ bhExponent (m + 1)) ^ (1 / bhExponent (m + 1)) ≤
        (Real.sqrt 3) ^ m * M := by
  induction m with
  | zero =>
    intro c M hM₀ hM
    simp only [Nat.zero_add, bhExponent_one, Real.rpow_one, div_one, pow_zero, one_mul]
    let x : Fin 1 → Fin n → Bool := fun _ s ↦ decide (c (fun _ ↦ s) < 0)
    have hterm (i : Fin 1 → Fin n) :
        c i * ∏ r : Fin 1, CommunicationComplexity.boolSign (x r (i r)) = |c i| := by
      have hi : i = fun _ ↦ i 0 := funext fun r ↦ by rw [Fin.eq_zero r]
      rw [Fin.prod_univ_one]
      dsimp [x]
      conv_lhs => rw [hi]
      conv_rhs => rw [hi]
      by_cases hc : c (fun _ ↦ i 0) < 0
      · simp [hc, abs_of_neg hc]
      · simp [hc, abs_of_nonneg (not_lt.1 hc)]
    have hsum_eq :
        ∑ i : Fin 1 → Fin n, |c i| =
          |∑ i : Fin 1 → Fin n,
            c i * ∏ r : Fin 1, CommunicationComplexity.boolSign (x r (i r))| := by
      simp_rw [hterm]
      exact (abs_of_nonneg (sum_nonneg fun _ _ ↦ abs_nonneg _)).symm
    rw [hsum_eq]
    exact hM x
  | succ m ih =>
    intro c M hM₀ hM
    exact bh_multilinear_rpow_le_step ih c hM₀ hM

/-- **Multilinear Bohnenblust--Hille inequality.** For `k ≥ 1`, `n : ℕ`, any coefficient tensor
`c : (Fin k → Fin n) → ℝ` whose multilinear sign sums are uniformly bounded by `M ≥ 0` satisfies
`(∑ i, |c i| ^ bhExponent k) ^ (1 / bhExponent k) ≤ (Real.sqrt 3) ^ (k - 1) * M`. -/
theorem bh_multilinear_rpow_le {k n : ℕ} (hk : 1 ≤ k) (c : (Fin k → Fin n) → ℝ)
    {M : ℝ} (hM₀ : 0 ≤ M)
    (hM : ∀ x : Fin k → Fin n → Bool,
      |∑ i : Fin k → Fin n,
        c i * ∏ r : Fin k, CommunicationComplexity.boolSign (x r (i r))| ≤ M) :
    (∑ i : Fin k → Fin n, |c i| ^ bhExponent k) ^ (1 / bhExponent k) ≤
      (Real.sqrt 3) ^ (k - 1) * M := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
  simpa using bh_multilinear_rpow_le_aux m n c hM₀ hM

/-- Expansion of a real multilinear map
`T : MultilinearMap (RingHom.id ℝ) (fun _ : Fin k ↦ Fin n → ℝ) ℝ` in the standard coordinate basis
`Pi.single j 1`. -/
theorem multilinearMap_apply_eq_sum {k n : ℕ}
    (T : MultilinearMap (RingHom.id ℝ) (fun _ : Fin k ↦ Fin n → ℝ) ℝ) (x : Fin k → Fin n → ℝ) :
    T x = ∑ i : Fin k → Fin n,
      T (fun r ↦ Pi.single (i r) (1 : ℝ)) * ∏ r : Fin k, x r (i r) := by
  have hx_eq : x = fun r ↦ ∑ j : Fin n, x r j • Pi.single j (1 : ℝ) := by
    funext r
    have h := (Finset.univ_sum_single (x r)).symm
    conv_lhs => rw [h]
    refine sum_congr rfl fun j _ ↦ ?_
    ext s
    by_cases hs : s = j
    · subst hs; simp
    · simp [hs]
  conv_lhs => rw [hx_eq, MultilinearMap.map_sum]
  refine sum_congr rfl fun i _ ↦ ?_
  rw [T.map_smul_univ (fun r ↦ x r (i r)) (fun r ↦ Pi.single (i r) (1 : ℝ)), smul_eq_mul,
    mul_comm]
  simp only [RingHom.id_apply]

/-- **Multilinear Bohnenblust--Hille inequality for `MultilinearMap` bounded on Boolean sign
vectors.** -/
theorem bh_multilinearMap_rpow_le_of_bool {k n : ℕ} (hk : 1 ≤ k)
    (T : MultilinearMap (RingHom.id ℝ) (fun _ : Fin k ↦ Fin n → ℝ) ℝ) {M : ℝ} (hM₀ : 0 ≤ M)
    (hM : ∀ x : Fin k → Fin n → Bool,
      |T (fun r j ↦ CommunicationComplexity.boolSign (x r j))| ≤ M) :
    (∑ i : Fin k → Fin n, |T (fun r ↦ Pi.single (i r) (1 : ℝ))| ^ bhExponent k) ^
        (1 / bhExponent k) ≤
      (Real.sqrt 3) ^ (k - 1) * M := by
  refine bh_multilinear_rpow_le hk (fun i ↦ T (fun r ↦ Pi.single (i r) (1 : ℝ))) hM₀ fun x ↦ ?_
  rw [← multilinearMap_apply_eq_sum T (fun r j ↦ CommunicationComplexity.boolSign (x r j))]
  exact hM x

/-- **Multilinear Bohnenblust--Hille inequality for `MultilinearMap`.** If
`T : MultilinearMap (RingHom.id ℝ) (fun _ : Fin k ↦ Fin n → ℝ) ℝ` satisfies `|T x| ≤ M` whenever
`‖x r‖ ≤ 1` for all `r`, then
`(∑ i, |T (fun r ↦ Pi.single (i r) 1)| ^ bhExponent k) ^ (1 / bhExponent k)`
`≤ (Real.sqrt 3) ^ (k - 1) * M`. -/
theorem bh_multilinearMap_rpow_le {k n : ℕ} (hk : 1 ≤ k)
    (T : MultilinearMap (RingHom.id ℝ) (fun _ : Fin k ↦ Fin n → ℝ) ℝ) {M : ℝ} (hM₀ : 0 ≤ M)
    (hM : ∀ x : Fin k → Fin n → ℝ, (∀ r, ‖x r‖ ≤ 1) → |T x| ≤ M) :
    (∑ i : Fin k → Fin n, |T (fun r ↦ Pi.single (i r) (1 : ℝ))| ^ bhExponent k) ^
        (1 / bhExponent k) ≤
      (Real.sqrt 3) ^ (k - 1) * M := by
  refine bh_multilinearMap_rpow_le_of_bool hk T hM₀ fun x ↦ hM _ fun r ↦ ?_
  rw [pi_norm_le_iff_of_nonneg zero_le_one]
  intro j
  rw [Real.norm_eq_abs, CommunicationComplexity.abs_boolSign]

/-! ### Section 5: Active non-vacuity and sharpness witnesses -/

/-- Coefficient tensor of the `2 × 2` Hadamard/Walsh bilinear form
`x₀ y₀ + x₀ y₁ + x₁ y₀ - x₁ y₁`. -/
def hadamardBilinCoeff (i : Fin 2 → Fin 2) : ℝ :=
  if i 0 = 1 ∧ i 1 = 1 then -1 else 1

/-- Definitional formula for `TauCeti.hadamardBilinCoeff`. -/
theorem hadamardBilinCoeff_def (i : Fin 2 → Fin 2) :
    hadamardBilinCoeff i = if i 0 = 1 ∧ i 1 = 1 then -1 else 1 :=
  rfl

/-- Every entry of `hadamardBilinCoeff` has absolute value `1`. -/
@[simp, grind =]
theorem abs_hadamardBilinCoeff (i : Fin 2 → Fin 2) : |hadamardBilinCoeff i| = 1 := by
  rw [hadamardBilinCoeff_def]
  split_ifs <;> norm_num

/-- The `2 × 2` Hadamard/Walsh bilinear form `x₀ y₀ + x₀ y₁ + x₁ y₀ - x₁ y₁` packaged as a
`MultilinearMap`. -/
def hadamardBilinForm : MultilinearMap (RingHom.id ℝ) (fun _ : Fin 2 ↦ Fin 2 → ℝ) ℝ where
  toFun x := x 0 0 * x 1 0 + x 0 0 * x 1 1 + x 0 1 * x 1 0 - x 0 1 * x 1 1
  map_update_add' m i a b := by
    fin_cases i <;> simp <;> ring
  map_update_smul' m i c a := by
    fin_cases i <;> simp <;> ring

/-- Evaluation of `hadamardBilinForm` on basis vectors equals `hadamardBilinCoeff`. -/
@[simp]
theorem hadamardBilinForm_single (i : Fin 2 → Fin 2) :
    hadamardBilinForm (fun r ↦ Pi.single (i r) (1 : ℝ)) = hadamardBilinCoeff i := by
  have hfin2 (a : Fin 2) : a = 0 ∨ a = 1 := by fin_cases a <;> simp
  rcases hfin2 (i 0) with h0 | h0 <;> rcases hfin2 (i 1) with h1 | h1 <;>
    simp [hadamardBilinForm, hadamardBilinCoeff_def, h0, h1]

private lemma abs_hadamard_eval_le (x : Fin 2 → Fin 2 → ℝ)
    (hx : ∀ r s, |x r s| ≤ 1) :
    |x 0 0 * x 1 0 + x 0 0 * x 1 1 + x 0 1 * x 1 0 - x 0 1 * x 1 1| ≤ 2 := by
  have hsum : x 0 0 * x 1 0 + x 0 0 * x 1 1 + x 0 1 * x 1 0 - x 0 1 * x 1 1 =
      x 0 0 * (x 1 0 + x 1 1) + x 0 1 * (x 1 0 - x 1 1) := by ring
  rw [hsum]
  calc |x 0 0 * (x 1 0 + x 1 1) + x 0 1 * (x 1 0 - x 1 1)|
      ≤ |x 0 0 * (x 1 0 + x 1 1)| + |x 0 1 * (x 1 0 - x 1 1)| := abs_add_le _ _
    _ = |x 0 0| * |x 1 0 + x 1 1| + |x 0 1| * |x 1 0 - x 1 1| := by rw [abs_mul, abs_mul]
    _ ≤ 1 * |x 1 0 + x 1 1| + 1 * |x 1 0 - x 1 1| := by gcongr <;> exact hx _ _
    _ = |x 1 0 + x 1 1| + |x 1 0 - x 1 1| := by ring
    _ ≤ 2 := by
        rcases abs_cases (x 1 0 + x 1 1) with ⟨_, h1⟩ | ⟨_, h1⟩ <;>
          rcases abs_cases (x 1 0 - x 1 1) with ⟨_, h2⟩ | ⟨_, h2⟩ <;>
          rcases abs_cases (x 1 0) with ⟨_, hu'⟩ | ⟨_, hu'⟩ <;>
          rcases abs_cases (x 1 1) with ⟨_, hv'⟩ | ⟨_, hv'⟩ <;>
          linarith [hx 1 0, hx 1 1]

/-- **Active `k = 2` Hadamard/Walsh witness for `TauCeti.bh_multilinear_rpow_le`.**
The tensor `hadamardBilinCoeff` satisfies the Boolean supremum bound `M = 2` (attained at all
`false`), has `ℓ_{4/3}` norm `2 * √2 = √2 * M < √3 * M` (matching the optimal
Latała--Oleszkiewicz constant `√2`), and actively satisfies `bh_multilinear_rpow_le`. -/
theorem hadamardBilinCoeff_witness :
    (∀ x : Fin 2 → Fin 2 → Bool,
      |∑ i : Fin 2 → Fin 2,
        hadamardBilinCoeff i * ∏ r : Fin 2, CommunicationComplexity.boolSign (x r (i r))| ≤ 2) ∧
      |∑ i : Fin 2 → Fin 2,
        hadamardBilinCoeff i *
          ∏ r : Fin 2, CommunicationComplexity.boolSign ((fun _ _ ↦ false) r (i r))| = 2 ∧
      (∑ i : Fin 2 → Fin 2, |hadamardBilinCoeff i| ^ bhExponent 2) ^ (1 / bhExponent 2) =
        2 * Real.sqrt 2 ∧
      2 * Real.sqrt 2 < Real.sqrt 3 * 2 := by
  have hsum_eval (x : Fin 2 → Fin 2 → Bool) :
      (∑ i : Fin 2 → Fin 2,
        hadamardBilinCoeff i * ∏ r : Fin 2, CommunicationComplexity.boolSign (x r (i r))) =
        hadamardBilinForm (fun r j ↦ CommunicationComplexity.boolSign (x r j)) := by
    rw [multilinearMap_apply_eq_sum hadamardBilinForm]
    exact sum_congr rfl fun i _ ↦ by rw [hadamardBilinForm_single]
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro x
    rw [hsum_eval x]
    exact abs_hadamard_eval_le _ fun r s ↦ (CommunicationComplexity.abs_boolSign _).le
  · rw [hsum_eval (fun _ _ ↦ false)]
    simp [hadamardBilinForm]
    norm_num
  · simp_rw [abs_hadamardBilinCoeff, Real.one_rpow, sum_const, card_univ, Fintype.card_fun,
      Fintype.card_fin, nsmul_eq_mul, mul_one, Nat.cast_pow, Nat.cast_ofNat, bhExponent_two]
    rw [show (1 : ℝ) / (4 / 3) = 3 / 4 by norm_num,
      show (2 : ℝ) ^ (2 : ℕ) = (2 : ℝ) ^ (2 : ℝ) by norm_num,
      ← Real.rpow_mul zero_le_two, show (2 : ℝ) * (3 / 4) = 1 + 1 / 2 by norm_num,
      Real.rpow_add two_pos, Real.rpow_one, Real.sqrt_eq_rpow]
  · have hlt : Real.sqrt 2 < Real.sqrt 3 := Real.sqrt_lt_sqrt zero_le_two (by norm_num)
    linarith

/-- **Active `MultilinearMap` witness on `hadamardBilinForm`.** `hadamardBilinForm` has
sup-norm `≤ 2` on the unit ball of `Fin 2 → ℝ`, attains `2` at `(1, 1)`, and satisfies
`bh_multilinearMap_rpow_le` with `ℓ_{4/3}` coefficient norm `2 * √2`. -/
theorem hadamardBilinForm_witness :
    (∀ x : Fin 2 → Fin 2 → ℝ, (∀ r, ‖x r‖ ≤ 1) → |hadamardBilinForm x| ≤ 2) ∧
      |hadamardBilinForm (fun _ _ ↦ 1)| = 2 ∧
      (∑ i : Fin 2 → Fin 2, |hadamardBilinForm (fun r ↦ Pi.single (i r) (1 : ℝ))| ^
        bhExponent 2) ^ (1 / bhExponent 2) = 2 * Real.sqrt 2 := by
  refine ⟨fun x hx ↦ abs_hadamard_eval_le x fun r s ↦ ?_, ?_, ?_⟩
  · simpa [Real.norm_eq_abs] using (pi_norm_le_iff_of_nonneg zero_le_one).1 (hx r) s
  · simp [hadamardBilinForm]; norm_num
  · simp_rw [hadamardBilinForm_single]; exact hadamardBilinCoeff_witness.2.2.1

end TauCeti

namespace Real

open TauCeti

/-- **Exact attainment of `Real.blei_mixed_norm_le` on the `2 × 2` all-ones magnitude tensor.**
Both sides of `Real.blei_mixed_norm_le` at `m = 0, n = 2` for `fun _ ↦ 1` equal `2 * √2`. -/
theorem blei_mixed_norm_fin_two_eq :
    (∑ _ : Fin 2 → Fin 2, (1 : ℝ) ^ bhExponent 2) ^ (1 / bhExponent 2) = 2 * Real.sqrt 2 ∧
      (∏ _ : Fin 2,
        (∑ _ : Fin 1 → Fin 2,
          (∑ _ : Fin 2, (1 : ℝ) ^ 2) ^ (bhExponent 1 / 2)) ^ (1 / bhExponent 1)) ^
          (1 / ((2 : ℕ) : ℝ)) = 2 * Real.sqrt 2 := by
  constructor
  · have h := hadamardBilinCoeff_witness.2.2.1
    simpa [abs_hadamardBilinCoeff] using h
  · simp only [one_pow, sum_const, card_univ, Fintype.card_fin, Fintype.card_fun,
      nsmul_eq_mul, mul_one, bhExponent_one, div_one, Real.rpow_one, Nat.cast_ofNat,
      prod_const]
    have hsq : ((2 : ℝ) ^ (1 / 2 : ℝ)) = Real.sqrt 2 := (Real.sqrt_eq_rpow 2).symm
    rw [hsq, pow_one]
    push_cast
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
    norm_num

/-- **Strict separation and sharpness of `p ≤ q` in `Real.sum_rpow_sum_rpow_le_mixed`.**
1. On `Fin 2 × Fin 2`, the matrix `fun x y ↦ if x = 0 ∨ y = 0 then 1 else 0` yields strict
   inequality `√5 < √2 + 1` in `sum_rpow_sum_rpow_le_mixed` at `p = 1, q = 2`.
2. On the `2 × 2` identity matrix at `p = 2 > 1 = q`, the conclusion fails: `√2 < 2`. -/
theorem sum_rpow_sum_rpow_mixed_strict_and_sharp :
    (let a : Fin 2 → Fin 2 → ℝ := fun x y ↦ if x = 0 ∨ y = 0 then 1 else 0
     (∑ y : Fin 2, (∑ x : Fin 2, a x y ^ (1 : ℝ)) ^ (2 / (1 : ℝ))) ^ (1 / (2 : ℝ)) <
       (∑ x : Fin 2, (∑ y : Fin 2, a x y ^ (2 : ℝ)) ^ ((1 : ℝ) / 2)) ^ (1 / (1 : ℝ))) ∧
    (let idMat : Fin 2 → Fin 2 → ℝ := fun x y ↦ if x = y then 1 else 0
     (∑ x : Fin 2, (∑ y : Fin 2, idMat x y ^ (1 : ℝ)) ^ ((2 : ℝ) / 1)) ^ (1 / (2 : ℝ)) <
       (∑ y : Fin 2, (∑ x : Fin 2, idMat x y ^ (2 : ℝ)) ^ ((1 : ℝ) / 2)) ^ (1 / (1 : ℝ))) := by
  constructor
  · dsimp only
    rw [Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two]
    norm_num
    rw [← Real.sqrt_eq_rpow, ← Real.sqrt_eq_rpow]
    have hlt : 5 < (Real.sqrt 2 + 1) ^ 2 := by
      have hsq2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt zero_le_two
      have h1 : 1 < Real.sqrt 2 := (Real.lt_sqrt zero_le_one).2 (by norm_num)
      nlinarith
    have hsqrt : Real.sqrt 5 < Real.sqrt 2 + 1 := by
      nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 5), Real.sqrt_nonneg 5, Real.sqrt_nonneg 2]
    linarith
  · dsimp only
    rw [Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two]
    norm_num
    rw [← Real.sqrt_eq_rpow]
    exact (Real.sqrt_lt' (by norm_num)).2 (by norm_num)

end Real

end
