module

public import PaperLib.Combinatorics.SetFamily.Shifting

import PaperLib.Combinatorics.SetFamily.ErdosKoRado
import PaperLib.Combinatorics.SetFamily.Katona
import PaperLib.Combinatorics.SetFamily.LexInitialSegment
import PaperLib.Combinatorics.SetFamily.LovaszShadow
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Positivity

/-!
# Hilton's Cross-Intersecting Sum Theorem and the Hilton–Milner Theorem

This module proves Hilton's cross-intersecting sum theorem for equal-uniformity nonempty families
and the Hilton–Milner theorem bounding the cardinality of intersecting non-star uniform families,
together with attainment via `Finset.hiltonMilnerFamily` and `[Nontrivial]` boundary witnesses.

## Main declarations

- `Finset.card_add_card_le_of_sized_crossIntersecting_fin`,
  `Finset.card_add_card_le_of_sized_crossIntersecting`,
  `Finset.card_add_card_le_of_sized_of_crossIntersecting_coe`: Hilton's cross-intersecting sum
  theorem (`#𝒜 + #ℬ ≤ n.choose r - (n - r).choose r + 1` for nonempty `r`-uniform
  cross-intersecting families when `1 ≤ r` and `2 * r ≤ n`).
- `Finset.card_le_hiltonMilner_of_sized_intersecting_not_isStarFamily_fin`,
  `Finset.card_le_hiltonMilner_of_sized_intersecting_not_isStarFamily`,
  `Finset.card_le_hiltonMilner_of_sized_of_intersecting_coe_not_isStarFamily`,
  `Finset.isStarFamily_of_hiltonMilner_lt_card`: the Hilton–Milner theorem and its stability
  corollary (`#ℱ ≤ (n - 1).choose (k - 1) - (n - k - 1).choose (k - 1) + 1` for `k`-uniform
  intersecting non-star families when `1 ≤ k` and `2 * k < n`).
- `Finset.exists_sized_crossIntersecting_card_add_card_eq`,
  `Finset.exists_sized_intersecting_not_isStarFamily_card_eq_hiltonMilner`,
  `Finset.exists_hiltonMilner_counterexample_fin_five`: exact attainment and `[Nontrivial]`
  boundary sharpness witnesses.

## References

* Stijn Cambie, Jaehoon Kim, Hong Liu, Tuan Tran, *A proof of Frankl's conjecture on cross-union
  families*, arXiv:2202.10365 (2022) (source licensed under CC BY 4.0).
-/

@[expose] public section

open scoped FinsetFamily

namespace Finset

/-! ### 1. Binomial and real-variable lemmas for Hilton's cross-intersecting sum theorem -/

section HiltonSumHelpers

private lemma choose_eq_choose_pred_add {n r : ℕ} (hn : 1 ≤ n) (hr : 1 ≤ r) :
    n.choose r = (n - 1).choose (r - 1) + (n - 1).choose r := by
  have h := Nat.choose_succ_succ (n - 1) (r - 1)
  rwa [Nat.succ_eq_add_one, Nat.succ_eq_add_one, Nat.sub_add_cancel hn,
    Nat.sub_add_cancel hr] at h

private lemma choose_sub_add_choose_sub_le_choose_pred {n r : ℕ} (hr : 2 ≤ r) (h2r : 2 * r ≤ n) :
    (n - 1).choose (r - 2) + (n - r).choose (r - 1) ≤ (n - 1).choose (r - 1) := by
  have h1 : (n - r + 1) * (n - r).choose (r - 1) ≤
      (n - 2 * r + 2) * (n - 1).choose (r - 1) := by
    have hmul := Nat.choose_mul_succ_eq (n - r) (r - 1)
    rw [show n - r + 1 - (r - 1) = n - 2 * r + 2 by omega] at hmul
    calc (n - r + 1) * (n - r).choose (r - 1)
        = (n - 2 * r + 2) * (n - r + 1).choose (r - 1) := by
          rw [Nat.mul_comm, hmul, Nat.mul_comm]
      _ ≤ (n - 2 * r + 2) * (n - 1).choose (r - 1) :=
          Nat.mul_le_mul_left _ (Nat.choose_le_choose (r - 1) (by omega))
  have h2 : (n - r + 1) * (n - 1).choose (r - 2) = (r - 1) * (n - 1).choose (r - 1) := by
    have hmul := Nat.choose_succ_right_eq (n - 1) (r - 2)
    rw [show r - 2 + 1 = r - 1 by omega, show n - 1 - (r - 2) = n - r + 1 by omega] at hmul
    rw [Nat.mul_comm, ← hmul, Nat.mul_comm]
  have hcomb : (n - r + 1) * ((n - 1).choose (r - 2) + (n - r).choose (r - 1)) ≤
      (n - r + 1) * (n - 1).choose (r - 1) := by
    calc (n - r + 1) * ((n - 1).choose (r - 2) + (n - r).choose (r - 1))
        = (n - r + 1) * (n - 1).choose (r - 2) + (n - r + 1) * (n - r).choose (r - 1) :=
          Nat.mul_add _ _ _
      _ ≤ (r - 1) * (n - 1).choose (r - 1) + (n - 2 * r + 2) * (n - 1).choose (r - 1) :=
          Nat.add_le_add h2.le h1
      _ = (n - r + 1) * (n - 1).choose (r - 1) := by rw [← Nat.add_mul]; congr 1; omega
  exact Nat.le_of_mul_le_mul_left hcomb (by omega)

private lemma choose_pred_add_choose_sub_le_choose_add_one {n r : ℕ} (hr : 1 ≤ r)
    (h2r : 2 * r ≤ n) :
    (n - 1).choose (r - 1) + (n - r).choose r ≤ (n - 1).choose r + 1 := by
  rcases eq_or_lt_of_le hr with rfl | hr2
  · simp only [Nat.sub_self, Nat.choose_zero_right, Nat.choose_one_right]; omega
  · obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le h2r
    subst hd; induction d with
    | zero =>
      simp only [add_zero]
      have hsymm : (2 * r - 1).choose (r - 1) = (2 * r - 1).choose r := by
        rw [← Nat.choose_symm (by omega : r ≤ 2 * r - 1)]; congr 1; omega
      rw [hsymm, show 2 * r - r = r by omega, Nat.choose_self]
    | succ d ih =>
      set m := 2 * r + d
      have hm_ge : 2 * r ≤ m := Nat.le_add_right _ _
      have ih' := ih hm_ge
      have hp1 : m.choose (r - 1) = (m - 1).choose (r - 2) + (m - 1).choose (r - 1) := by
        simpa [show r - 1 - 1 = r - 2 by omega] using
          choose_eq_choose_pred_add (by omega : 1 ≤ m) (by omega : 1 ≤ r - 1)
      have hp2 : (m + 1 - r).choose r = (m - r).choose (r - 1) + (m - r).choose r := by
        simpa [show m + 1 - r - 1 = m - r by omega] using
          choose_eq_choose_pred_add (by omega : 1 ≤ m + 1 - r) (by omega : 1 ≤ r)
      have hp3 := choose_eq_choose_pred_add (by omega : 1 ≤ m) (by omega : 1 ≤ r)
      have hstep := choose_sub_add_choose_sub_le_choose_pred hr2 hm_ge
      rw [show 2 * r + (d + 1) - 1 = m by omega, show 2 * r + (d + 1) - r = m + 1 - r by omega,
        hp1, hp2, hp3]; omega

private lemma two_mul_choose_pred_le_choose_sub_choose_add_one {n r : ℕ} (hr : 1 ≤ r)
    (h2r : 2 * r ≤ n) :
    2 * (n - 1).choose (r - 1) ≤ n.choose r - (n - r).choose r + 1 := by
  have hle : (n - r).choose r ≤ n.choose r := Nat.choose_le_choose r (Nat.sub_le n r)
  have hpascal := choose_eq_choose_pred_add (by omega : 1 ≤ n) hr
  have hmain := choose_pred_add_choose_sub_le_choose_add_one hr h2r
  omega

private lemma choose_le_choose_of_add_le {m a b : ℕ} (hab : a ≤ b) (hsum : a + b ≤ m) :
    m.choose a ≤ m.choose b := by
  have hhalf : ∀ x y : ℕ, x ≤ y → y ≤ m / 2 → m.choose x ≤ m.choose y := fun x y hxy hym ↦ by
    induction hxy using Nat.decreasingInduction with
    | self => exact le_rfl
    | of_succ j hj ih => exact (Nat.choose_le_succ_of_lt_half_left (hj.trans_le hym)).trans ih
  by_cases hb : b ≤ m / 2
  · exact hhalf a b hab hb
  · have hle := hhalf a (m - b) (by omega) (by omega)
    rwa [Nat.choose_symm (by omega : b ≤ m)] at hle

private lemma choose_real_sub_choose_real_sub_one (y : ℝ) {m : ℕ} (hm : 1 ≤ m) :
    Ring.choose y m - Ring.choose (y - 1) m = Ring.choose (y - 1) (m - 1) := by
  obtain ⟨m', rfl⟩ := Nat.exists_eq_add_of_le' hm
  rw [Nat.add_sub_cancel, Ring.choose_real_eq_prod, Ring.choose_real_eq_prod,
    Ring.choose_real_eq_prod]
  have hp1 : ∏ i ∈ Finset.range (m' + 1), (y - i) =
      y * ∏ i ∈ Finset.range m', (y - 1 - i) := by
    rw [Finset.prod_range_succ']
    simp only [Nat.cast_zero, sub_zero, Nat.cast_add, Nat.cast_one]
    exact (mul_comm _ _).trans (congrArg (y * ·) (Finset.prod_congr rfl fun _ _ ↦ by ring))
  have hp2 := Finset.prod_range_succ (fun i : ℕ ↦ y - 1 - i) m'
  rw [hp1, hp2, Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
  have hmf : (m'.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr m'.factorial_ne_zero
  have hm1 : ((m' : ℝ) + 1) ≠ 0 := by positivity
  field_simp; ring

private lemma choose_real_le_choose_real_of_mem_Icc {r k : ℕ} (hr : 2 ≤ r) (hrk : r < k) {y : ℝ}
    (hy1 : ((k - 1 : ℕ) : ℝ) ≤ y) (hy2 : y ≤ ((k + r - 2 : ℕ) : ℝ)) :
    Ring.choose y (k - 1) ≤ Ring.choose y (r - 1) := by
  have hdisj : Disjoint (Finset.range (r - 1)) (Finset.Ico (r - 1) (k - 1)) :=
    Finset.disjoint_left.mpr fun i h1 h2 ↦ by
      rw [Finset.mem_range] at h1; rw [Finset.mem_Ico] at h2; omega
  have hprod_split : ∏ i ∈ Finset.range (k - 1), (y - i) =
      (∏ i ∈ Finset.range (r - 1), (y - i)) * ∏ i ∈ Finset.Ico (r - 1) (k - 1), (y - i) := by
    rw [← Finset.prod_union hdisj]
    congr 1; ext i; simp only [Finset.mem_union, Finset.mem_range, Finset.mem_Ico]; omega
  have hfac_split : ((k - 1).factorial : ℝ) =
      ((r - 1).factorial : ℝ) * ∏ i ∈ Finset.Ico (r - 1) (k - 1), ((i + 1 : ℕ) : ℝ) := by
    have hid : ∀ m : ℕ, m.factorial = ∏ i ∈ Finset.range m, (i + 1) := fun m ↦ by
      induction m with
      | zero => simp
      | succ m ih => rw [Nat.factorial_succ, Finset.prod_range_succ, ih, Nat.mul_comm]
    have hnat : (k - 1).factorial =
        (r - 1).factorial * ∏ i ∈ Finset.Ico (r - 1) (k - 1), (i + 1) := by
      rw [hid (k - 1), hid (r - 1), ← Finset.prod_union hdisj]
      congr 1; ext i; simp only [Finset.mem_union, Finset.mem_range, Finset.mem_Ico]; omega
    exact_mod_cast hnat
  have hnum_le : ∏ i ∈ Finset.Ico (r - 1) (k - 1), (y - i) ≤
      ∏ i ∈ Finset.Ico (r - 1) (k - 1), ((i + 1 : ℕ) : ℝ) := by
    calc ∏ i ∈ Finset.Ico (r - 1) (k - 1), (y - i)
        ≤ ∏ i ∈ Finset.Ico (r - 1) (k - 1), (((k + r - 2 : ℕ) : ℝ) - i) :=
          Finset.prod_le_prod₀ (fun i hi ↦ by
            have : (i : ℝ) ≤ ((k - 1 : ℕ) : ℝ) := by exact_mod_cast (Finset.mem_Ico.mp hi).2.le
            linarith) fun _ _ ↦ sub_le_sub_right hy2 _
      _ = ∏ i ∈ Finset.Ico (r - 1) (k - 1), ((i + 1 : ℕ) : ℝ) :=
          Finset.prod_bij (fun i _ ↦ k + r - 3 - i)
            (fun i hi ↦ by rw [Finset.mem_Ico] at hi ⊢; omega)
            (fun i₁ hi₁ i₂ hi₂ _ ↦ by rw [Finset.mem_Ico] at hi₁ hi₂; omega)
            (fun j hj ↦ by
              rw [Finset.mem_Ico] at hj
              exact ⟨k + r - 3 - j, Finset.mem_Ico.mpr ⟨by omega, by omega⟩, by omega⟩)
            fun i hi ↦ by
              rw [Finset.mem_Ico] at hi
              rw [show (k + r - 2 : ℕ) = (k + r - 3 - i) + (i + 1) by omega]; push_cast; ring
  have hden_pos : (0 : ℝ) < ∏ i ∈ Finset.Ico (r - 1) (k - 1), ((i + 1 : ℕ) : ℝ) :=
    Finset.prod_pos fun _ _ ↦ by positivity
  have hr1_nonneg : 0 ≤ Ring.choose y (r - 1) := Ring.choose_real_nonneg_of_sub_one_le
    ((by exact_mod_cast (by omega : r - 1 - 1 ≤ k - 1) :
      ((r - 1 - 1 : ℕ) : ℝ) ≤ ((k - 1 : ℕ) : ℝ)).trans hy1)
  rw [Ring.choose_real_eq_prod] at hr1_nonneg
  rw [Ring.choose_real_eq_prod, Ring.choose_real_eq_prod, hprod_split, hfac_split,
    ← div_mul_div_comm]
  exact mul_le_of_le_one_right hr1_nonneg ((div_le_one hden_pos).mpr hnum_le)

private lemma choose_real_sub_step_le {r k : ℕ} (hr : 2 ≤ r) (hrk : r < k) {x : ℝ}
    (hx1 : (k : ℝ) ≤ x) (hx2 : x ≤ ((k + r - 1 : ℕ) : ℝ)) :
    Ring.choose (x - 1) r - Ring.choose (x - 1) k ≤ Ring.choose x r - Ring.choose x k := by
  have hy1 : ((k - 1 : ℕ) : ℝ) ≤ x - 1 := by
    have : ((k - 1 : ℕ) : ℝ) + 1 = (k : ℝ) := by
      exact_mod_cast Nat.sub_add_cancel (by omega : 1 ≤ k)
    linarith
  have hy2 : x - 1 ≤ ((k + r - 2 : ℕ) : ℝ) := by
    have : ((k + r - 2 : ℕ) : ℝ) + 1 = ((k + r - 1 : ℕ) : ℝ) := by
      exact_mod_cast (by omega : k + r - 2 + 1 = k + r - 1)
    linarith
  have hle := choose_real_le_choose_real_of_mem_Icc hr hrk hy1 hy2
  have hsr := choose_real_sub_choose_real_sub_one x (by omega : 1 ≤ r)
  have hsk := choose_real_sub_choose_real_sub_one x (by omega : 1 ≤ k)
  linarith

private lemma prod_Icc_one_add_div_le (s k : ℕ) (hs : 1 ≤ s) (hsk : s ≤ k + 1) {t : ℝ}
    (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    ∏ i ∈ Finset.Icc s k, (1 + t / (i : ℝ)) ≤ 1 + (((k + 1 - s : ℕ) : ℝ) / (s : ℝ)) * t := by
  obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hsk
  induction d generalizing s with
  | zero =>
    rw [Finset.Icc_eq_empty_of_lt (by omega), Finset.prod_empty, show k + 1 - s = 0 by omega]; simp
  | succ d ih =>
    have hnot : s ∉ Finset.Icc (s + 1) k := fun hm ↦ by have := (Finset.mem_Icc.mp hm).1; omega
    have hIcc : Finset.Icc s k = insert s (Finset.Icc (s + 1) k) := by
      ext i; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have ih' := ih (s + 1) (by omega) (by omega) (by omega)
    rw [hIcc, Finset.prod_insert hnot]
    have hmul : (1 + t / (s : ℝ)) * ∏ i ∈ Finset.Icc (s + 1) k, (1 + t / (i : ℝ)) ≤
        (1 + t / (s : ℝ)) * (1 + (((k + 1 - (s + 1) : ℕ) : ℝ) / ((s + 1 : ℕ) : ℝ)) * t) :=
      mul_le_mul_of_nonneg_left ih' (by positivity)
    set m : ℕ := k - s
    rw [show k + 1 - (s + 1) = m by omega] at hmul
    rw [show k + 1 - s = m + 1 by omega]
    have hsq : t * t ≤ t := mul_le_of_le_one_right ht0 ht1
    have hstep : (1 + t / (s : ℝ)) * (1 + (m : ℝ) / ((s + 1 : ℕ) : ℝ) * t) =
        1 + (1 / (s : ℝ) + (m : ℝ) / ((s + 1 : ℕ) : ℝ)) * t +
          (m : ℝ) / ((s : ℝ) * ((s + 1 : ℕ) : ℝ)) * (t * t) := by ring
    have hsum : 1 / (s : ℝ) + (m : ℝ) / ((s + 1 : ℕ) : ℝ) +
        (m : ℝ) / ((s : ℝ) * ((s + 1 : ℕ) : ℝ)) = ((m + 1 : ℕ) : ℝ) / (s : ℝ) := by
      push_cast; field_simp; ring
    have hlin : 1 + (1 / (s : ℝ) + (m : ℝ) / ((s + 1 : ℕ) : ℝ)) * t +
        (m : ℝ) / ((s : ℝ) * ((s + 1 : ℕ) : ℝ)) * (t * t) ≤
        1 + ((m + 1 : ℕ) : ℝ) / (s : ℝ) * t :=
      (by gcongr : _ ≤ 1 + (1 / (s : ℝ) + (m : ℝ) / ((s + 1 : ℕ) : ℝ)) * t +
        (m : ℝ) / ((s : ℝ) * ((s + 1 : ℕ) : ℝ)) * t).trans_eq (by rw [← hsum]; ring)
    exact hmul.trans (hstep.le.trans hlin)

private lemma choose_real_le_iff_le {r : ℕ} (hr : 1 ≤ r) {a b : ℝ}
    (ha : ((r - 1 : ℕ) : ℝ) ≤ a) (hb : ((r - 1 : ℕ) : ℝ) ≤ b) :
    Ring.choose a r ≤ Ring.choose b r ↔ a ≤ b :=
  (Ring.strictMonoOn_choose_real hr).le_iff_le (Set.mem_Ici.mpr ha) (Set.mem_Ici.mpr hb)

private lemma choose_real_lt_iff_lt {r : ℕ} (hr : 1 ≤ r) {a b : ℝ}
    (ha : ((r - 1 : ℕ) : ℝ) ≤ a) (hb : ((r - 1 : ℕ) : ℝ) ≤ b) :
    Ring.choose a r < Ring.choose b r ↔ a < b :=
  (Ring.strictMonoOn_choose_real hr).lt_iff_lt (Set.mem_Ici.mpr ha) (Set.mem_Ici.mpr hb)

private lemma descFactorial_eq_prod_range_nat (k m : ℕ) :
    k.descFactorial m = ∏ j ∈ Finset.range m, (k - j) := by
  induction m with
  | zero => simp
  | succ m ih => rw [Nat.descFactorial_succ, Finset.prod_range_succ, ih, Nat.mul_comm]

private lemma choose_real_add_eq_choose_mul_prod (k m : ℕ) (hmk : m ≤ k) (t : ℝ) :
    Ring.choose ((k : ℝ) + t) m =
      (k.choose m : ℝ) * ∏ i ∈ Finset.Icc (k - m + 1) k, (1 + t / (i : ℝ)) := by
  have hbij {M : Type} [CommMonoid M] (g : ℕ → M) :
      ∏ j ∈ Finset.range m, g (k - j) = ∏ i ∈ Finset.Icc (k - m + 1) k, g i :=
    Finset.prod_bij (fun j _ ↦ k - j)
      (fun j hj ↦ by rw [Finset.mem_range] at hj; rw [Finset.mem_Icc]; omega)
      (fun j₁ hj₁ j₂ hj₂ _ ↦ by rw [Finset.mem_range] at hj₁ hj₂; omega)
      (fun i hi ↦ by
        rw [Finset.mem_Icc] at hi; exact ⟨k - i, Finset.mem_range.mpr (by omega), by omega⟩)
      fun _ _ ↦ rfl
  have hnum : ∏ j ∈ Finset.range m, ((k : ℝ) + t - j) =
      ∏ i ∈ Finset.Icc (k - m + 1) k, ((i : ℝ) + t) :=
    (Finset.prod_congr rfl fun j hj ↦ by
      rw [Nat.cast_sub (by rw [Finset.mem_range] at hj; omega)]; ring).trans
      (hbij fun n : ℕ ↦ (n : ℝ) + t)
  have hden : (k.choose m : ℝ) * (m.factorial : ℝ) =
      ∏ i ∈ Finset.Icc (k - m + 1) k, (i : ℝ) := by
    have hnat : k.choose m * m.factorial = ∏ i ∈ Finset.Icc (k - m + 1) k, i := by
      rw [Nat.mul_comm, ← Nat.descFactorial_eq_factorial_mul_choose,
        descFactorial_eq_prod_range_nat]
      exact hbij id
    simpa [Nat.cast_mul, Nat.cast_prod] using congrArg (Nat.cast (R := ℝ)) hnat
  have hsplit : ∏ i ∈ Finset.Icc (k - m + 1) k, ((i : ℝ) + t) =
      (∏ i ∈ Finset.Icc (k - m + 1) k, (i : ℝ)) *
        ∏ i ∈ Finset.Icc (k - m + 1) k, (1 + t / (i : ℝ)) := by
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i hi ↦ ?_
    have hi_ne : (i : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by have := (Finset.mem_Icc.mp hi).1; omega)
    field_simp
  have hmf : (m.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr m.factorial_ne_zero
  rw [Ring.choose_real_eq_prod, hnum, hsplit, ← hden]; field_simp

private lemma one_add_sum_le_prod {ι : Type*} (s : Finset ι) {f : ι → ℝ}
    (hf : ∀ i ∈ s, 0 ≤ f i) :
    1 + ∑ i ∈ s, f i ≤ ∏ i ∈ s, (1 + f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.prod_insert ha]
    have hfa : 0 ≤ f a := hf a (Finset.mem_insert_self a s)
    have ih' := ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    have hsum := Finset.sum_nonneg fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    nlinarith

private lemma choose_sub_one_le_choose_real_sub_unit {r k : ℕ} (hr : 2 ≤ r) (hrk : r < k)
    {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    (k.choose r : ℝ) - 1 ≤ Ring.choose ((k : ℝ) + t) r - Ring.choose ((k : ℝ) + t) k := by
  have hk_prod : Ring.choose ((k : ℝ) + t) k =
      ∏ i ∈ Finset.Icc 1 k, (1 + t / (i : ℝ)) := by
    rw [choose_real_add_eq_choose_mul_prod k k le_rfl t, Nat.choose_self, Nat.cast_one, one_mul,
      Nat.sub_self, zero_add]
  have hr_prod := choose_real_add_eq_choose_mul_prod k r hrk.le t
  rcases eq_or_lt_of_le hr with rfl | hr3
  · have hIcc : Finset.Icc 1 k = insert 1 (Finset.Icc 2 k) := by
      ext i; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have hnot : (1 : ℕ) ∉ Finset.Icc 2 k := fun h ↦ by have := (Finset.mem_Icc.mp h).1; omega
    have hprod2 := prod_Icc_one_add_div_le 2 k (by omega) (by omega) ht0 ht1
    have hkp_le : Ring.choose ((k : ℝ) + t) k ≤ (1 + t) * (1 + ((k : ℝ) - 1) / 2 * t) := by
      rw [hk_prod, hIcc, Finset.prod_insert hnot]
      have hcast : (((k + 1 - 2 : ℕ) : ℝ)) = (k : ℝ) - 1 := by
        rw [show k + 1 - 2 = k - 1 by omega, Nat.cast_sub (by omega : 1 ≤ k), Nat.cast_one]
      rw [hcast] at hprod2
      simpa [div_eq_mul_inv, mul_comm, mul_left_comm, mul_assoc] using
        mul_le_mul_of_nonneg_left hprod2 (by positivity : 0 ≤ 1 + t / ((1 : ℕ) : ℝ))
    have hr2_eq : Ring.choose ((k : ℝ) + t) 2 = ((k : ℝ) + t) * ((k : ℝ) + t - 1) / 2 := by
      rw [Ring.choose_real_eq_prod, Finset.prod_range_succ, Finset.prod_range_one]; norm_num
    have hch2_eq : (k.choose 2 : ℝ) = (k : ℝ) * ((k : ℝ) - 1) / 2 := by
      rw [← Ring.choose_natCast (R := ℝ), Ring.choose_real_eq_prod, Finset.prod_range_succ,
        Finset.prod_range_one]; norm_num
    have hk_ge3 : (3 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (by omega : 3 ≤ k)
    have hnonneg : 0 ≤ ((k : ℝ) - 2) / 2 * t * (1 - t) :=
      mul_nonneg (mul_nonneg (by linarith) ht0) (sub_nonneg.mpr ht1)
    have halg : (k : ℝ) * ((k : ℝ) - 1) / 2 - 1 + ((k : ℝ) - 2) / 2 * t * (1 - t) =
        ((k : ℝ) + t) * ((k : ℝ) + t - 1) / 2 - ((1 + t) * (1 + ((k : ℝ) - 1) / 2 * t)) := by ring
    rw [hr2_eq, hch2_eq]; linarith
  · have hprod1 := prod_Icc_one_add_div_le 1 k le_rfl (by omega) ht0 ht1
    rw [show (((k + 1 - 1 : ℕ) : ℝ)) = (k : ℝ) by exact_mod_cast (by omega : k + 1 - 1 = k)]
      at hprod1
    have hkp_le : Ring.choose ((k : ℝ) + t) k ≤ 1 + (k : ℝ) * t := by
      rw [hk_prod]; simpa using hprod1
    have hr_ge : (k.choose r : ℝ) * (1 + t * ∑ i ∈ Finset.Icc (k - r + 1) k, (1 / (i : ℝ))) ≤
        Ring.choose ((k : ℝ) + t) r := by
      rw [hr_prod, Finset.mul_sum, show ∑ x ∈ Finset.Icc (k - r + 1) k, t * (1 / (x : ℝ)) =
        ∑ i ∈ Finset.Icc (k - r + 1) k, (t / (i : ℝ)) from Finset.sum_congr rfl fun _ _ ↦ by ring]
      exact mul_le_mul_of_nonneg_left (one_add_sum_le_prod _ fun _ _ ↦ by positivity)
        (Nat.cast_nonneg _)
    have hcoeff_ge :
        (k : ℝ) ≤ (k.choose r : ℝ) * ∑ i ∈ Finset.Icc (k - r + 1) k, (1 / (i : ℝ)) := by
      rcases eq_or_lt_of_le (show r ≤ k - 1 by omega) with rfl | hr_le
      · have hch : k.choose (k - 1) = k := by
          rw [← Nat.choose_symm (by omega : k - 1 ≤ k), show k - (k - 1) = 1 by omega,
            Nat.choose_one_right]
        have hsub : ({2, 3, 4} : Finset ℕ) ⊆ Finset.Icc (k - (k - 1) + 1) k := fun i hi ↦ by
          simp only [Finset.mem_insert, Finset.mem_singleton] at hi
          rw [Finset.mem_Icc]; rcases hi with rfl | rfl | rfl <;> omega
        have hsum_ge : (1 : ℝ) ≤ ∑ i ∈ Finset.Icc (k - (k - 1) + 1) k, (1 / (i : ℝ)) :=
          (by norm_num : (1 : ℝ) ≤ ∑ i ∈ ({2, 3, 4} : Finset ℕ), (1 / (i : ℝ))).trans
            (Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ by positivity)
        rw [hch]; exact le_mul_of_one_le_right (Nat.cast_nonneg k) hsum_ge
      · have hk5 : 5 ≤ k := by omega
        have hsum_ge : (r : ℝ) / (k : ℝ) ≤ ∑ i ∈ Finset.Icc (k - r + 1) k, (1 / (i : ℝ)) := by
          calc (r : ℝ) / (k : ℝ) = ∑ _ ∈ Finset.Icc (k - r + 1) k, (1 / (k : ℝ)) := by
                rw [Finset.sum_const, Nat.card_Icc, show k + 1 - (k - r + 1) = r by omega,
                  nsmul_eq_mul]; ring
            _ ≤ ∑ i ∈ Finset.Icc (k - r + 1) k, (1 / (i : ℝ)) := Finset.sum_le_sum fun i hi ↦ by
                rw [Finset.mem_Icc] at hi
                exact one_div_le_one_div_of_le (by exact_mod_cast (by omega : 0 < i))
                  (by exact_mod_cast hi.2)
        have habs : (k.choose r : ℝ) * ((r : ℝ) / (k : ℝ)) = ((k - 1).choose (r - 1) : ℝ) := by
          have hnat : k * (k - 1).choose (r - 1) = k.choose r * r := by
            simpa [Nat.sub_add_cancel (by omega : 1 ≤ k), Nat.sub_add_cancel (by omega : 1 ≤ r)]
              using Nat.add_one_mul_choose_eq (k - 1) (r - 1)
          have hk_ne : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
          have hcast : (k : ℝ) * ((k - 1).choose (r - 1) : ℝ) = (k.choose r : ℝ) * (r : ℝ) := by
            exact_mod_cast hnat
          field_simp; linarith
        have hch_ge : k ≤ (k - 1).choose (r - 1) := by
          have h1 : (k - 1).choose 2 ≤ (k - 1).choose (r - 1) :=
            choose_le_choose_of_add_le (by omega) (by omega)
          have h2 : 2 * k ≤ (k - 1) * (k - 2) := by
            obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk5
            rw [show m + 5 - 1 = m + 4 by omega, show m + 5 - 2 = m + 3 by omega]; nlinarith
          have h3 := Nat.choose_succ_right_eq (k - 1) 1
          simp only [Nat.choose_one_right, Nat.reduceAdd, show (k - 1) - 1 = k - 2 by omega] at h3
          omega
        calc (k : ℝ) ≤ ((k - 1).choose (r - 1) : ℝ) := by exact_mod_cast hch_ge
          _ = (k.choose r : ℝ) * ((r : ℝ) / (k : ℝ)) := habs.symm
          _ ≤ (k.choose r : ℝ) * ∑ i ∈ Finset.Icc (k - r + 1) k, (1 / (i : ℝ)) :=
            mul_le_mul_of_nonneg_left hsum_ge (Nat.cast_nonneg _)
    have hk_le : (k : ℝ) * t ≤
        (k.choose r : ℝ) * (t * ∑ i ∈ Finset.Icc (k - r + 1) k, (1 / (i : ℝ))) := by
      simpa [mul_assoc, mul_left_comm, mul_comm] using mul_le_mul_of_nonneg_right hcoeff_ge ht0
    linarith

private lemma choose_sub_one_le_choose_real_sub {r k : ℕ} (hr : 2 ≤ r) (hrk : r < k) {x : ℝ}
    (hx1 : (k : ℝ) ≤ x) (hx2 : x ≤ ((k + r - 1 : ℕ) : ℝ)) :
    (k.choose r : ℝ) - 1 ≤ Ring.choose x r - Ring.choose x k := by
  suffices h : ∀ d : ℕ, ∀ {x : ℝ}, (k : ℝ) ≤ x → x ≤ ((k + r - 1 : ℕ) : ℝ) →
      x - (k : ℝ) ≤ ((d + 1 : ℕ) : ℝ) →
      (k.choose r : ℝ) - 1 ≤ Ring.choose x r - Ring.choose x k by
    refine h (r - 1) hx1 hx2 ?_
    have hcast : ((k + r - 1 : ℕ) : ℝ) = (k : ℝ) + ((r - 1 : ℕ) : ℝ) := by
      exact_mod_cast (by omega : k + r - 1 = k + (r - 1))
    have hle_d : ((r - 1 : ℕ) : ℝ) ≤ (((r - 1) + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.le_succ _
    linarith
  intro d; induction d with
  | zero =>
    intro x hx1' _ hx_le
    rw [zero_add, Nat.cast_one] at hx_le; rw [show x = (k : ℝ) + (x - k) by ring]
    exact choose_sub_one_le_choose_real_sub_unit hr hrk (sub_nonneg.mpr hx1') hx_le
  | succ d ih =>
    intro x hx1' hx2' hx_le
    by_cases h1 : x - (k : ℝ) ≤ 1
    · rw [show x = (k : ℝ) + (x - k) by ring]
      exact choose_sub_one_le_choose_real_sub_unit hr hrk (sub_nonneg.mpr hx1') h1
    · push Not at h1
      have hx_sub_d : x - 1 - (k : ℝ) ≤ ((d + 1 : ℕ) : ℝ) := by
        have : ((d + 1 + 1 : ℕ) : ℝ) = ((d + 1 : ℕ) : ℝ) + 1 := by push_cast; ring
        linarith
      exact (ih (by linarith) (by linarith) hx_sub_d).trans
        (choose_real_sub_step_le hr hrk hx1' hx2')

end HiltonSumHelpers

/-! ### 2. Hilton's cross-intersecting sum theorem (equal uniformity) -/

section HiltonCrossSum

private lemma zero_notMem_map_succEmb {m : ℕ} (S : Finset (Fin m)) :
    (0 : Fin (m + 1)) ∉ S.map (Fin.succEmb m) := fun hz ↦ by
  obtain ⟨y, -, hy⟩ := mem_map.mp hz; exact Fin.succ_ne_zero y hy

private lemma exists_map_succEmb_eq {m : ℕ} {T : Finset (Fin (m + 1))}
    (hz : (0 : Fin (m + 1)) ∉ T) : ∃ S : Finset (Fin m), S.map (Fin.succEmb m) = T := by
  refine ⟨univ.filter (fun i : Fin m ↦ Fin.succEmb m i ∈ T), ?_⟩
  ext y; rw [mem_map]
  refine ⟨fun ⟨i, hi, heq⟩ ↦ heq ▸ (mem_filter.mp hi).2, fun hy ↦ ?_⟩
  have hy0 : y ≠ 0 := fun h ↦ hz (h ▸ hy)
  exact ⟨y.pred hy0, mem_filter.mpr ⟨mem_univ _, by simpa [Fin.succ_pred] using hy⟩,
    Fin.succ_pred y hy0⟩

private def finPeelZeroMem {m : ℕ} (ℱ : Finset (Finset (Fin (m + 1)))) : Finset (Finset (Fin m)) :=
  univ.filter fun A ↦ insert 0 (A.map (Fin.succEmb m)) ∈ ℱ

private def finPeelZeroNotMem {m : ℕ} (ℱ : Finset (Finset (Fin (m + 1)))) :
    Finset (Finset (Fin m)) :=
  univ.filter fun B ↦ B.map (Fin.succEmb m) ∈ ℱ

private lemma card_finPeelZeroMem {m : ℕ} (ℱ : Finset (Finset (Fin (m + 1)))) :
    #(finPeelZeroMem ℱ) = #{F ∈ ℱ | (0 : Fin (m + 1)) ∈ F} := by
  refine card_nbij (fun A ↦ insert 0 (A.map (Fin.succEmb m)))
    (fun A hA ↦ mem_coe.mpr (mem_filter.mpr ⟨(mem_filter.mp (mem_coe.mp hA)).2,
      mem_insert_self _ _⟩)) (fun A₁ _ A₂ _ heq ↦ ?_) fun T hT ↦ ?_
  · have h := congrArg (fun S : Finset (Fin (m + 1)) ↦ S.erase 0) heq
    rw [erase_insert (zero_notMem_map_succEmb A₁), erase_insert (zero_notMem_map_succEmb A₂)] at h
    exact map_injective (Fin.succEmb m) h
  · obtain ⟨hTℱ, h0T⟩ := mem_filter.mp (mem_coe.mp hT)
    obtain ⟨S, hSeq⟩ := exists_map_succEmb_eq (notMem_erase 0 T)
    have hins : insert 0 (S.map (Fin.succEmb m)) = T := by rw [hSeq, insert_erase h0T]
    exact ⟨S, mem_coe.mpr (mem_filter.mpr ⟨mem_univ S, hins ▸ hTℱ⟩), hins⟩

private lemma card_finPeelZeroNotMem {m : ℕ} (ℱ : Finset (Finset (Fin (m + 1)))) :
    #(finPeelZeroNotMem ℱ) = #{F ∈ ℱ | (0 : Fin (m + 1)) ∉ F} := by
  refine card_nbij (fun B ↦ B.map (Fin.succEmb m))
    (fun B hB ↦ mem_coe.mpr (mem_filter.mpr ⟨(mem_filter.mp (mem_coe.mp hB)).2,
      zero_notMem_map_succEmb B⟩)) (fun _ _ _ _ h ↦ map_injective (Fin.succEmb m) h) fun T hT ↦ ?_
  obtain ⟨hTℱ, h0T⟩ := mem_filter.mp (mem_coe.mp hT)
  obtain ⟨S, rfl⟩ := exists_map_succEmb_eq h0T
  exact ⟨S, mem_coe.mpr (mem_filter.mpr ⟨mem_univ S, hTℱ⟩), rfl⟩

private lemma sized_finPeelZeroMem {m k : ℕ} {ℱ : Finset (Finset (Fin (m + 1)))}
    (hℱ : (ℱ : Set (Finset (Fin (m + 1)))).Sized k) :
    (finPeelZeroMem ℱ : Set (Finset (Fin m))).Sized (k - 1) := fun A hA ↦ by
  have hc := hℱ (mem_filter.mp (mem_coe.mp hA)).2
  rw [card_insert_of_notMem (zero_notMem_map_succEmb A), card_map] at hc; omega

private lemma sized_finPeelZeroNotMem {m k : ℕ} {ℱ : Finset (Finset (Fin (m + 1)))}
    (hℱ : (ℱ : Set (Finset (Fin (m + 1)))).Sized k) :
    (finPeelZeroNotMem ℱ : Set (Finset (Fin m))).Sized k := fun B hB ↦ by
  simpa only [card_map] using hℱ (mem_filter.mp (mem_coe.mp hB)).2

private lemma card_add_card_le_of_sized_crossIntersecting_fin_le {n r : ℕ} (hr : 1 ≤ r)
    (h2r : 2 * r ≤ n) {𝒜 ℬ : Finset (Finset (Fin n))} (h𝒜ne : 𝒜.Nonempty) (hℬne : ℬ.Nonempty)
    (h𝒜 : (𝒜 : Set (Finset (Fin n))).Sized r) (hℬ : (ℬ : Set (Finset (Fin n))).Sized r)
    (hcross : Set.CrossIntersecting (𝒜 : Set (Finset (Fin n))) (ℬ : Set (Finset (Fin n))))
    (hle : #𝒜 ≤ #ℬ) :
    #𝒜 + #ℬ ≤ n.choose r - (n - r).choose r + 1 := by
  set ℒ := lexInitSeg n r #𝒜
  set ℒ' := lexInitSeg n r #ℬ
  have h𝒜_le : #𝒜 ≤ n.choose r := by simpa [Fintype.card_fin] using h𝒜.card_le
  have hℬ_le : #ℬ ≤ n.choose r := by simpa [Fintype.card_fin] using hℬ.card_le
  have hℒ_card : #ℒ = #𝒜 := card_lexInitSeg_of_le h𝒜_le
  have hℒ'_card : #ℒ' = #ℬ := card_lexInitSeg_of_le hℬ_le
  have hℒ_sz : (ℒ : Set (Finset (Fin n))).Sized r := sized_lexInitSeg n r #𝒜
  have hℒ'_sz : (ℒ' : Set (Finset (Fin n))).Sized r := sized_lexInitSeg n r #ℬ
  have hcrossℒ : Set.CrossIntersecting (ℒ : Set (Finset (Fin n))) (ℒ' : Set (Finset (Fin n))) :=
    lexInitSeg_crossIntersecting h𝒜 hℬ hcross
  have hnot_both := not_choose_pred_lt_of_crossIntersecting_fin h2r hℒ_sz hℒ'_sz hcrossℒ
  have hℒ_le_star : #ℒ ≤ (n - 1).choose (r - 1) := by
    by_contra! hgt; exact hnot_both ⟨hgt, hgt.trans_le (by omega)⟩
  by_cases hℒ'_le : #ℒ' ≤ (n - 1).choose (r - 1)
  · have hbound := two_mul_choose_pred_le_choose_sub_choose_add_one hr h2r; omega
  · push Not at hℒ'_le
    have hr2 : 2 ≤ r := by
      by_contra! hr1
      have hr_eq : r = 1 := by omega
      subst hr_eq
      have hℒ1 : #ℒ = 1 := by
        have := h𝒜ne.card_pos; simp only [Nat.sub_self, Nat.choose_zero_right] at hℒ_le_star; omega
      have : NeZero n := ⟨by omega⟩
      have hℒ_eq : ℒ = {({0} : Finset (Fin n))} := by
        have hpred := lexInitSeg_choose_pred (n := n) (k := 1) le_rfl
        simp only [Nat.sub_self, Nat.choose_zero_right] at hpred
        have hℒ_is :
            ℒ = ((univ : Finset (Fin n)).powersetCard 1).filter fun A ↦ (0 : Fin n) ∈ A := by
          simpa [ℒ, hℒ_card.symm.trans hℒ1] using hpred
        rw [hℒ_is]; ext A; simp only [mem_filter, mem_powersetCard_univ, mem_singleton]
        exact ⟨fun ⟨hc, h0⟩ ↦ eq_singleton_iff_unique_mem.mpr ⟨h0, fun x hx ↦
          by_contra fun hne ↦ by
            have : 2 ≤ #A := one_lt_card.mpr ⟨0, h0, x, hx, Ne.symm hne⟩; omega⟩,
          fun h ↦ h ▸ ⟨by simp, mem_singleton_self _⟩⟩
      have hℒ'_sub : ℒ' ⊆ {({0} : Finset (Fin n))} := fun B hB ↦ by
        have h0B : (0 : Fin n) ∈ B := not_disjoint_iff.mp
          (hcrossℒ (hℒ_eq ▸ mem_singleton_self {0}) hB) |>.elim fun x ⟨hx0, hxB⟩ ↦
          (mem_singleton.mp hx0) ▸ hxB
        exact mem_singleton.mpr (eq_singleton_iff_unique_mem.mpr ⟨h0B, fun x hx ↦
          by_contra fun hne ↦ by
            have : 2 ≤ #B := one_lt_card.mpr ⟨0, h0B, x, hx, Ne.symm hne⟩
            have := hℒ'_sz hB; omega⟩)
      have : #ℒ' ≤ 1 := (card_le_card hℒ'_sub).trans_eq (card_singleton _)
      simp only [Nat.sub_self, Nat.choose_zero_right] at hℒ'_le; omega
    rcases eq_or_lt_of_le h2r with h2r_eq | h2r_lt
    · have hsum := card_add_card_shadow_iterate_compls_le_choose_fin
        (by omega : r + r ≤ n) hℒ_sz hℒ'_sz hcrossℒ
      rw [show n - r - r = 0 by omega, Function.iterate_zero, id_eq, card_compls] at hsum
      have hch1 : (n - r).choose r = 1 := by rw [show n - r = r by omega, Nat.choose_self]
      have h1le : 1 ≤ n.choose r := Nat.choose_pos (by omega)
      omega
    · obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
      simp only [Nat.add_sub_cancel] at hℒ_le_star hℒ'_le
      have hstar := lexInitSeg_choose_pred (n := m + 1) (k := r) hr
      simp only [Nat.add_sub_cancel] at hstar
      have hℒ_sub : ℒ ⊆ lexInitSeg (m + 1) r (m.choose (r - 1)) :=
        lexInitSeg_mono (hℒ_card ▸ hℒ_le_star)
      have hstar_sub : lexInitSeg (m + 1) r (m.choose (r - 1)) ⊆ ℒ' :=
        lexInitSeg_mono (hℒ'_card ▸ hℒ'_le.le)
      let 𝒜₁ := finPeelZeroMem ℒ
      let ℬ₁ := finPeelZeroNotMem ℒ'
      have h𝒜₁_card : #𝒜₁ = #ℒ := by
        rw [card_finPeelZeroMem, filter_true_of_mem]
        intro A hA; have hmem := hℒ_sub hA; rw [hstar, mem_filter] at hmem; exact hmem.2
      have hℒ'_split : #ℒ' = m.choose (r - 1) + #ℬ₁ := by
        have hpart := card_filter_add_card_filter_not (s := ℒ')
          (fun B : Finset (Fin (m + 1)) ↦ (0 : Fin (m + 1)) ∈ B)
        have hfilt : {B ∈ ℒ' | (0 : Fin (m + 1)) ∈ B} =
            ((univ : Finset (Fin (m + 1))).powersetCard r).filter fun B ↦ 0 ∈ B := by
          ext B; simp only [mem_filter, mem_powersetCard_univ]
          exact ⟨fun ⟨hB, h0⟩ ↦ ⟨hℒ'_sz hB, h0⟩, fun ⟨hrB, h0⟩ ↦
            ⟨hstar_sub (hstar ▸ mem_filter.mpr ⟨mem_powersetCard_univ.mpr hrB, h0⟩), h0⟩⟩
        have hcard_star : #{B ∈ ℒ' | (0 : Fin (m + 1)) ∈ B} = m.choose (r - 1) := by
          rw [hfilt, ← hstar, card_lexInitSeg_of_le]
          rw [choose_eq_choose_pred_add (by omega : 1 ≤ m + 1) hr]
          simp only [Nat.add_sub_cancel]; omega
        rw [card_finPeelZeroNotMem]; omega
      have h𝒜₁_sz : (𝒜₁ : Set (Finset (Fin m))).Sized (r - 1) := sized_finPeelZeroMem hℒ_sz
      have hℬ₁_sz : (ℬ₁ : Set (Finset (Fin m))).Sized r := sized_finPeelZeroNotMem hℒ'_sz
      have hcross₁ : Set.CrossIntersecting (𝒜₁ : Set (Finset (Fin m)))
          (ℬ₁ : Set (Finset (Fin m))) := fun A hA B hB hdisj ↦
        hcrossℒ (mem_filter.mp (mem_coe.mp hA)).2 (mem_filter.mp (mem_coe.mp hB)).2
          (disjoint_insert_left.mpr ⟨zero_notMem_map_succEmb B, by simp [hdisj]⟩)
      have hkk_sum := card_add_card_shadow_iterate_compls_le_choose_fin
        (by omega : (r - 1) + r ≤ m) h𝒜₁_sz hℬ₁_sz hcross₁
      rw [show m - (r - 1) - r = m + 1 - 2 * r by omega] at hkk_sum
      set k := m + 1 - r
      have hk_gt : r < k := by omega
      have h𝒜₁cs_sz : (𝒜₁ᶜˢ : Set (Finset (Fin m))).Sized k := by
        have h := h𝒜₁_sz.compls; rwa [Fintype.card_fin, show m - (r - 1) = k by omega] at h
      have h𝒜₁cs_card : #(𝒜₁ᶜˢ) = #ℒ := by rw [card_compls, h𝒜₁_card]
      have h𝒜₁_le_m : #ℒ ≤ m.choose k := by
        have hsymm : m.choose (r - 1) = m.choose k := by
          rw [← Nat.choose_symm (by omega : r - 1 ≤ m)]; congr 1; omega
        rwa [← hsymm]
      have h𝒜₁_ge_1 : 1 ≤ #ℒ := hℒ_card ▸ h𝒜ne.card_pos
      obtain ⟨x, hx_sub, hx_eq⟩ :=
        Ring.exists_choose_real_eq (by omega : 1 ≤ k) (Nat.cast_nonneg #(𝒜₁ᶜˢ))
      have hx_ge_k : (k : ℝ) ≤ x := (choose_real_le_iff_le (by omega : 1 ≤ k)
        (by exact_mod_cast Nat.sub_le k 1) hx_sub).mp
        (by rw [Ring.choose_natCast, Nat.choose_self, Nat.cast_one, hx_eq, h𝒜₁cs_card];
            exact_mod_cast h𝒜₁_ge_1)
      have hx_le_m : x ≤ ((k + r - 1 : ℕ) : ℝ) := by
        rw [← show m = k + r - 1 by omega]
        exact (choose_real_le_iff_le (by omega : 1 ≤ k) hx_sub
          (by exact_mod_cast (by omega : k - 1 ≤ m))).mp
          (by rw [Ring.choose_natCast, hx_eq, h𝒜₁cs_card]; exact_mod_cast h𝒜₁_le_m)
      have hlov := choose_sub_le_card_shadow_iterate (k := m + 1 - 2 * r)
        (by omega : m + 1 - 2 * r ≤ k) hx_ge_k h𝒜₁cs_sz hx_eq.le
      rw [show k - (m + 1 - 2 * r) = r by omega] at hlov
      have hreal := choose_sub_one_le_choose_real_sub hr2 hk_gt hx_ge_k hx_le_m
      have hpascal := choose_eq_choose_pred_add (by omega : 1 ≤ m + 1) hr
      have hle_choose : k.choose r ≤ (m + 1).choose r := Nat.choose_le_choose r (by omega)
      have hreal_bound : (#ℒ + #ℒ' : ℝ) ≤ ((m + 1).choose r : ℝ) - (k.choose r : ℝ) + 1 := by
        have h1 : (#ℒ : ℝ) = Ring.choose x k := by rw [← h𝒜₁cs_card, hx_eq]
        have h2 : (#ℒ' : ℝ) = (m.choose (r - 1) : ℝ) + (#ℬ₁ : ℝ) := by exact_mod_cast hℒ'_split
        have h3 : (#ℬ₁ : ℝ) + (#(∂^[m + 1 - 2 * r] 𝒜₁ᶜˢ) : ℝ) ≤ (m.choose r : ℝ) := by
          exact_mod_cast hkk_sum
        have h4 : ((m + 1).choose r : ℝ) = (m.choose (r - 1) : ℝ) + (m.choose r : ℝ) := by
          exact_mod_cast hpascal
        linarith
      have hnat_cast : ((#𝒜 + #ℬ : ℕ) : ℝ) ≤ (((m + 1).choose r - k.choose r + 1 : ℕ) : ℝ) := by
        rw [Nat.cast_add, Nat.cast_add, Nat.cast_sub hle_choose, Nat.cast_one]
        rwa [hℒ_card, hℒ'_card] at hreal_bound
      exact_mod_cast hnat_cast

/-- **Hilton's Cross-Intersecting Sum Theorem** on `Fin n`: if `1 ≤ r`, `2 * r ≤ n`, and
`𝒜, ℬ : Finset (Finset (Fin n))` are nonempty, `r`-uniform, and cross-intersecting, then
`#𝒜 + #ℬ ≤ n.choose r - (n - r).choose r + 1`. -/
theorem card_add_card_le_of_sized_crossIntersecting_fin {n r : ℕ} (hr : 1 ≤ r) (h2r : 2 * r ≤ n)
    {𝒜 ℬ : Finset (Finset (Fin n))} (h𝒜ne : 𝒜.Nonempty) (hℬne : ℬ.Nonempty)
    (h𝒜 : (𝒜 : Set (Finset (Fin n))).Sized r) (hℬ : (ℬ : Set (Finset (Fin n))).Sized r)
    (hcross : Set.CrossIntersecting (𝒜 : Set (Finset (Fin n))) (ℬ : Set (Finset (Fin n)))) :
    #𝒜 + #ℬ ≤ n.choose r - (n - r).choose r + 1 := by
  rcases le_total #𝒜 #ℬ with hle | hle
  · exact card_add_card_le_of_sized_crossIntersecting_fin_le hr h2r h𝒜ne hℬne h𝒜 hℬ hcross hle
  · rw [add_comm]
    exact card_add_card_le_of_sized_crossIntersecting_fin_le hr h2r hℬne h𝒜ne hℬ h𝒜 hcross.symm hle

/-- **Hilton's Cross-Intersecting Sum Theorem** on any finite type `α`: if `1 ≤ r`,
`2 * r ≤ Fintype.card α`, and `𝒜, ℬ : Finset (Finset α)` are nonempty, `r`-uniform, and
cross-intersecting, then
`#𝒜 + #ℬ ≤ (Fintype.card α).choose r - (Fintype.card α - r).choose r + 1`. -/
theorem card_add_card_le_of_sized_crossIntersecting {α : Type*} [Fintype α] [DecidableEq α]
    {r : ℕ} (hr : 1 ≤ r) (h2r : 2 * r ≤ Fintype.card α) {𝒜 ℬ : Finset (Finset α)}
    (h𝒜ne : 𝒜.Nonempty) (hℬne : ℬ.Nonempty)
    (h𝒜 : (𝒜 : Set (Finset α)).Sized r) (hℬ : (ℬ : Set (Finset α)).Sized r)
    (hcross : Set.CrossIntersecting (𝒜 : Set (Finset α)) (ℬ : Set (Finset α))) :
    #𝒜 + #ℬ ≤ (Fintype.card α).choose r - (Fintype.card α - r).choose r + 1 := by
  set n := Fintype.card α
  let e : α ≃ Fin n := Fintype.equivFin α
  set 𝒜' : Finset (Finset (Fin n)) := 𝒜.map e.finsetCongr.toEmbedding
  set ℬ' : Finset (Finset (Fin n)) := ℬ.map e.finsetCongr.toEmbedding
  have h𝒜' : (𝒜' : Set (Finset (Fin n))).Sized r := fun A' hA' ↦ by
    obtain ⟨A, hA, rfl⟩ := mem_map.mp hA'; simpa [Equiv.finsetCongr_apply] using h𝒜 hA
  have hℬ' : (ℬ' : Set (Finset (Fin n))).Sized r := fun B' hB' ↦ by
    obtain ⟨B, hB, rfl⟩ := mem_map.mp hB'; simpa [Equiv.finsetCongr_apply] using hℬ hB
  have hcross' : Set.CrossIntersecting (𝒜' : Set (Finset (Fin n))) (ℬ' : Set (Finset (Fin n))) := by
    intro A' hA' B' hB' hdisj
    obtain ⟨A, hA, rfl⟩ := mem_map.mp hA'; obtain ⟨B, hB, rfl⟩ := mem_map.mp hB'
    simp only [Equiv.coe_toEmbedding, Equiv.finsetCongr_apply, disjoint_map] at hdisj
    exact hcross hA hB hdisj
  obtain ⟨A₀, hA₀⟩ := h𝒜ne
  obtain ⟨B₀, hB₀⟩ := hℬne
  have h𝒜'ne : 𝒜'.Nonempty := ⟨_, mem_map.mpr ⟨A₀, hA₀, rfl⟩⟩
  have hℬ'ne : ℬ'.Nonempty := ⟨_, mem_map.mpr ⟨B₀, hB₀, rfl⟩⟩
  have hbound := card_add_card_le_of_sized_crossIntersecting_fin hr h2r
    h𝒜'ne hℬ'ne h𝒜' hℬ' hcross'
  rwa [card_map, card_map] at hbound

/-- `[DecidableEq α]`-free **Hilton's Cross-Intersecting Sum Theorem** on any finite type `α`
via `Set.CrossIntersecting` on coerced `Set α` images. -/
theorem card_add_card_le_of_sized_of_crossIntersecting_coe {α : Type*} [Fintype α] {r : ℕ}
    (hr : 1 ≤ r) (h2r : 2 * r ≤ Fintype.card α) {𝒜 ℬ : Finset (Finset α)}
    (h𝒜ne : 𝒜.Nonempty) (hℬne : ℬ.Nonempty)
    (h𝒜 : (𝒜 : Set (Finset α)).Sized r) (hℬ : (ℬ : Set (Finset α)).Sized r)
    (hcross : Set.CrossIntersecting (((↑) : Finset α → Set α) '' (𝒜 : Set (Finset α)))
      (((↑) : Finset α → Set α) '' (ℬ : Set (Finset α)))) :
    #𝒜 + #ℬ ≤ (Fintype.card α).choose r - (Fintype.card α - r).choose r + 1 := by
  classical
  exact card_add_card_le_of_sized_crossIntersecting hr h2r h𝒜ne hℬne h𝒜 hℬ
    (crossIntersecting_image_coe.mp hcross)

end HiltonCrossSum

/-! ### 3. The Hilton–Milner theorem -/

section HiltonMilnerTheorem

private lemma eq_pair_of_card_eq_two {α : Type*} [DecidableEq α] {F : Finset α} (hF : #F = 2)
    {u v : α} (huv : u ≠ v) (hu : u ∈ F) (hv : v ∈ F) : F = {u, v} :=
  (eq_of_subset_of_card_le (insert_subset hu (singleton_subset_iff.mpr hv))
    (by rw [card_pair huv, hF])).symm

private lemma card_le_hiltonMilner_k_one {n : ℕ} (hn : 2 * 1 < n)
    {ℱ : Finset (Finset (Fin n))} (hℱ : (ℱ : Set (Finset (Fin n))).Sized 1)
    (hint : (ℱ : Set (Finset (Fin n))).Intersecting)
    (hnot : ¬ Set.IsStarFamily (ℱ : Set (Finset (Fin n)))) :
    #ℱ ≤ (n - 1).choose 0 - (n - 1 - 1).choose 0 + 1 := by
  exfalso
  have hle : #ℱ ≤ (n - 1).choose 0 := by
    simpa [Fintype.card_fin] using
      PaperLib.Finset.card_le_choose_pred_of_sized_intersecting le_rfl
        (by rw [Fintype.card_fin]; omega) hℱ hint
  rw [Nat.choose_zero_right] at hle
  rcases eq_empty_or_nonempty ℱ with rfl | ⟨F, hF⟩
  · exact hnot ⟨⟨0, by omega⟩, fun A hA ↦ (notMem_empty A hA).elim⟩
  · obtain ⟨x, rfl⟩ := card_eq_one.mp (hℱ hF)
    have hℱeq : ℱ = {{x}} := eq_singleton_iff_unique_mem.mpr ⟨hF, fun G hG ↦ by
      by_contra hne
      have : 2 ≤ #ℱ := one_lt_card.mpr ⟨{x}, hF, G, hG, fun h ↦ hne h.symm⟩
      omega⟩
    exact hnot ⟨x, fun G hG ↦ by
      rw [hℱeq, mem_coe, mem_singleton] at hG; subst hG; exact mem_singleton_self x⟩

private lemma card_le_hiltonMilner_k_two {n : ℕ} (hn : 2 * 2 < n)
    {ℱ : Finset (Finset (Fin n))} (hℱ : (ℱ : Set (Finset (Fin n))).Sized 2)
    (hint : (ℱ : Set (Finset (Fin n))).Intersecting)
    (hnot : ¬ Set.IsStarFamily (ℱ : Set (Finset (Fin n)))) :
    #ℱ ≤ (n - 1).choose 1 - (n - 2 - 1).choose 1 + 1 := by
  have hℱne : ℱ.Nonempty := by
    by_contra hemp
    rw [not_nonempty_iff_eq_empty] at hemp; subst hemp
    exact hnot ⟨⟨0, by omega⟩, fun A hA ↦ (notMem_empty A hA).elim⟩
  obtain ⟨A, hA⟩ := hℱne
  obtain ⟨a, b, hab, rfl⟩ := card_eq_two.mp (hℱ hA)
  have hnot_a : ∃ B ∈ ℱ, a ∉ B := by by_contra! h; exact hnot ⟨a, fun G hG ↦ h G hG⟩
  have hnot_b : ∃ C ∈ ℱ, b ∉ C := by by_contra! h; exact hnot ⟨b, fun G hG ↦ h G hG⟩
  obtain ⟨B, hB, haB⟩ := hnot_a
  obtain ⟨C, hC, hbC⟩ := hnot_b
  have hbB : b ∈ B := by
    obtain ⟨x, hxA, hxB⟩ := not_disjoint_iff.mp (hint hA hB)
    exact (mem_insert.mp hxA).elim (fun h ↦ (haB (h ▸ hxB)).elim) fun h ↦ mem_singleton.mp h ▸ hxB
  obtain ⟨c, hcb, rfl⟩ : ∃ c, c ≠ b ∧ B = {b, c} := by
    obtain ⟨c, hc⟩ := card_eq_one.mp (by rw [card_erase_of_mem hbB, hℱ hB] : #(B.erase b) = 1)
    have hc_mem : c ∈ B.erase b := hc ▸ mem_singleton_self c
    exact ⟨c, ne_of_mem_erase hc_mem, by rw [← insert_erase hbB, hc]⟩
  have hca : c ≠ a := fun h ↦ haB (by simp [h])
  have haC : a ∈ C := by
    obtain ⟨x, hxA, hxC⟩ := not_disjoint_iff.mp (hint hA hC)
    exact (mem_insert.mp hxA).elim (fun h ↦ h ▸ hxC) fun h ↦ (hbC (mem_singleton.mp h ▸ hxC)).elim
  have hcC : c ∈ C := by
    obtain ⟨x, hxB, hxC⟩ := not_disjoint_iff.mp (hint hB hC)
    exact (mem_insert.mp hxB).elim (fun h ↦ (hbC (h ▸ hxC)).elim) fun h ↦ mem_singleton.mp h ▸ hxC
  have hC_eq : C = {a, c} := eq_pair_of_card_eq_two (hℱ hC) hca.symm haC hcC
  have hsub : ℱ ⊆ {{a, b}, {b, c}, {a, c}} := fun F hF ↦ by
    by_cases haF : a ∈ F
    · obtain ⟨x, hxB, hxF⟩ := not_disjoint_iff.mp (hint hB hF)
      rcases mem_insert.mp hxB with rfl | hxc
      · rw [eq_pair_of_card_eq_two (hℱ hF) hab haF hxF]; simp
      · rw [mem_singleton.mp hxc] at hxF
        rw [eq_pair_of_card_eq_two (hℱ hF) hca.symm haF hxF]; simp
    · have hbF : b ∈ F := by
        obtain ⟨x, hxA, hxF⟩ := not_disjoint_iff.mp (hint hA hF)
        exact (mem_insert.mp hxA).elim (fun h ↦ (haF (h ▸ hxF)).elim)
          fun h ↦ mem_singleton.mp h ▸ hxF
      have hcF : c ∈ F := by
        obtain ⟨x, hxC, hxF⟩ := not_disjoint_iff.mp (hint hC hF)
        rw [hC_eq] at hxC
        exact (mem_insert.mp hxC).elim (fun h ↦ (haF (h ▸ hxF)).elim)
          fun h ↦ mem_singleton.mp h ▸ hxF
      rw [eq_pair_of_card_eq_two (hℱ hF) hcb.symm hbF hcF]; simp
  have h3 : #ℱ ≤ 3 := (card_le_card hsub).trans <|
    (card_insert_le _ _).trans (Nat.add_le_add_right
      ((card_insert_le _ _).trans (by rw [card_singleton])) 1)
  simp only [Nat.choose_one_right]; omega

private lemma hiltonMilner_shift_star_step {n k : ℕ} (hk : 3 ≤ k) (h2k : 2 * k < n)
    {ℱ : Finset (Finset (Fin n))} (hℱ : (ℱ : Set (Finset (Fin n))).Sized k)
    (hint : (ℱ : Set (Finset (Fin n))).Intersecting)
    (hnot : ¬ Set.IsStarFamily (ℱ : Set (Finset (Fin n))))
    {i j : Fin n} (hij : i < j) (hne : coordShift i j ℱ ≠ ℱ)
    (hstar : Set.IsStarFamily (coordShift i j ℱ : Set (Finset (Fin n)))) :
    #ℱ ≤ (n - 1).choose (k - 1) - (n - k - 1).choose (k - 1) + 1 := by
  obtain ⟨x₀, hx₀⟩ := hstar
  have hx₀_eq : x₀ = i := by
    by_contra hxi
    refine hnot ⟨x₀, fun G hG ↦ ?_⟩
    by_cases hGsh : G ∈ coordShift i j ℱ
    · exact hx₀ hGsh
    · have hcond : i ∉ G ∧ j ∈ G ∧ insert i (G.erase j) ∉ ℱ := by
        by_contra hnot_c
        refine hGsh (mem_coordShift.mpr (Or.inl ⟨hG, fun hi hj ↦ ?_⟩))
        by_contra hins; exact hnot_c ⟨hi, hj, hins⟩
      have hmem : insert i (G.erase j) ∈ coordShift i j ℱ := by
        refine mem_coordShift.mpr (Or.inr ⟨hcond.2.2, mem_insert_self _ _, ?_, ?_⟩)
        · exact fun hj ↦ (mem_insert.mp hj).elim (fun hji ↦ hij.ne hji.symm) (notMem_erase j G)
        · rwa [erase_insert (mt mem_of_mem_erase hcond.1), insert_erase hcond.2.1]
      exact (mem_insert.mp (hx₀ hmem)).elim (fun h ↦ (hxi h).elim) mem_of_mem_erase
  subst hx₀_eq
  have hij_mem : ∀ F ∈ ℱ, x₀ ∈ F ∨ j ∈ F := fun F hF ↦ by
    by_cases hFsh : F ∈ coordShift x₀ j ℱ
    · exact Or.inl (hx₀ hFsh)
    · exact Or.inr (by_contra fun hj ↦
        hFsh (mem_coordShift.mpr (Or.inl ⟨hF, fun _ hj' ↦ (hj hj').elim⟩)))
  let ℱ_i := ℱ.filter fun F ↦ x₀ ∈ F ∧ j ∉ F
  let ℱ_j := ℱ.filter fun F ↦ j ∈ F ∧ x₀ ∉ F
  let ℱ_ij := ℱ.filter fun F ↦ x₀ ∈ F ∧ j ∈ F
  have hpart : #ℱ = #ℱ_i + #ℱ_j + #ℱ_ij := by
    have h1 := card_filter_add_card_filter_not (s := ℱ) (fun F ↦ x₀ ∈ F)
    have h2 := card_filter_add_card_filter_not (s := ℱ.filter fun F ↦ x₀ ∈ F) (fun F ↦ j ∈ F)
    have hfi : (ℱ.filter fun F ↦ x₀ ∈ F).filter (fun F ↦ ¬ j ∈ F) = ℱ_i := by
      ext F; simp [ℱ_i, and_assoc]
    have hfij : (ℱ.filter fun F ↦ x₀ ∈ F).filter (fun F ↦ j ∈ F) = ℱ_ij := by
      ext F; simp [ℱ_ij, and_assoc]
    have hfj : ℱ.filter (fun F ↦ ¬ x₀ ∈ F) = ℱ_j := by
      ext F; simp only [ℱ_j, mem_filter]
      exact ⟨fun ⟨hF, hi⟩ ↦ ⟨hF, (hij_mem F hF).resolve_left hi, hi⟩, fun ⟨hF, _, hi⟩ ↦ ⟨hF, hi⟩⟩
    rw [hfi, hfij] at h2; rw [hfj, ← h2] at h1; omega
  have hℱj_ne : ℱ_j.Nonempty := by
    by_contra hemp
    rw [not_nonempty_iff_eq_empty, filter_eq_empty_iff] at hemp
    refine hne (Finset.ext fun F ↦ ?_)
    rw [mem_coordShift]
    refine ⟨?_, fun hF ↦ Or.inl ⟨hF, fun hi hj ↦ ((hemp hF) ⟨hj, hi⟩).elim⟩⟩
    rintro (⟨hF, _⟩ | ⟨_, _, _, hins⟩)
    · exact hF
    · exact ((hemp hins) ⟨mem_insert_self _ _, fun hi ↦
        (mem_insert.mp hi).elim (fun hji ↦ hij.ne hji) (notMem_erase x₀ F)⟩).elim
  have hℱi_ne : ℱ_i.Nonempty := by
    by_contra hemp
    rw [not_nonempty_iff_eq_empty, filter_eq_empty_iff] at hemp
    exact hnot ⟨j, fun F hF ↦ (hij_mem F hF).elim
      (fun hi ↦ by_contra fun hj ↦ hemp hF ⟨hi, hj⟩) id⟩
  let α := {x : Fin n // x ≠ x₀ ∧ x ≠ j}
  let emb : α ↪ Fin n := ⟨Subtype.val, Subtype.val_injective⟩
  have hcard_α : Fintype.card α = n - 2 := by
    have heq : (univ : Finset α).map emb = (univ : Finset (Fin n)) \ {x₀, j} := by
      ext x; simp only [emb, mem_map, mem_univ, Function.Embedding.coeFn_mk, true_and, mem_sdiff]
      refine ⟨fun ⟨a, hax⟩ ↦ hax ▸ fun h ↦ ?_, fun ha ↦ ⟨⟨x, ?_⟩, rfl⟩⟩
      · exact (mem_insert.mp h).elim (fun h1 ↦ a.property.1 h1) fun h2 ↦ a.property.2
          (mem_singleton.mp h2)
      · exact ⟨fun h ↦ ha (mem_insert.mpr (Or.inl h)),
          fun h ↦ ha (mem_insert.mpr (Or.inr (mem_singleton.mpr h)))⟩
    rw [← card_univ, ← card_map emb, heq, card_sdiff_of_subset (subset_univ _), card_univ,
      Fintype.card_fin, card_pair hij.ne]
  let pre : Finset (Fin n) → Finset α := fun S ↦ S.preimage Subtype.val Subtype.val_injective.injOn
  have hpre_map {S : Finset (Fin n)} (hS : x₀ ∉ S ∧ j ∉ S) : (pre S).map emb = S := by
    ext x; simp only [pre, emb, mem_map, mem_preimage, Function.Embedding.coeFn_mk]
    exact ⟨fun ⟨a, hx, hax⟩ ↦ hax ▸ hx,
      fun hx ↦ ⟨⟨x, fun h ↦ hS.1 (h ▸ hx), fun h ↦ hS.2 (h ▸ hx)⟩, hx, rfl⟩⟩
  let 𝒜 : Finset (Finset α) := ℱ_i.image fun F ↦ pre (F.erase x₀)
  let ℬ : Finset (Finset α) := ℱ_j.image fun G ↦ pre (G.erase j)
  have hpre_i : ∀ F ∈ ℱ_i, (pre (F.erase x₀)).map emb = F.erase x₀ := fun F hF ↦
    hpre_map ⟨notMem_erase x₀ F, mt mem_of_mem_erase (mem_filter.mp hF).2.2⟩
  have hpre_j : ∀ G ∈ ℱ_j, (pre (G.erase j)).map emb = G.erase j := fun G hG ↦
    hpre_map ⟨mt mem_of_mem_erase (mem_filter.mp hG).2.2, notMem_erase j G⟩
  have h𝒜_card : #𝒜 = #ℱ_i := card_image_of_injOn fun F₁ hF₁ F₂ hF₂ heq ↦ by
    have h1 : (pre (F₁.erase x₀)).map emb = (pre (F₂.erase x₀)).map emb := congrArg (map emb) heq
    rw [hpre_i F₁ hF₁, hpre_i F₂ hF₂] at h1
    rw [← insert_erase (mem_filter.mp hF₁).2.1, ← insert_erase (mem_filter.mp hF₂).2.1, h1]
  have hℬ_card : #ℬ = #ℱ_j := card_image_of_injOn fun G₁ hG₁ G₂ hG₂ heq ↦ by
    have h1 : (pre (G₁.erase j)).map emb = (pre (G₂.erase j)).map emb := congrArg (map emb) heq
    rw [hpre_j G₁ hG₁, hpre_j G₂ hG₂] at h1
    rw [← insert_erase (mem_filter.mp hG₁).2.1, ← insert_erase (mem_filter.mp hG₂).2.1, h1]
  have h𝒜_sz : (𝒜 : Set (Finset α)).Sized (k - 1) := fun A hA ↦ by
    obtain ⟨F, hF, rfl⟩ := mem_image.mp (mem_coe.mp hA)
    rw [← card_map emb, hpre_i F hF, card_erase_of_mem (mem_filter.mp hF).2.1,
      hℱ (mem_filter.mp hF).1]
  have hℬ_sz : (ℬ : Set (Finset α)).Sized (k - 1) := fun B hB ↦ by
    obtain ⟨G, hG, rfl⟩ := mem_image.mp (mem_coe.mp hB)
    rw [← card_map emb, hpre_j G hG, card_erase_of_mem (mem_filter.mp hG).2.1,
      hℱ (mem_filter.mp hG).1]
  have hcross : Set.CrossIntersecting (𝒜 : Set (Finset α)) (ℬ : Set (Finset α)) := by
    intro A hA B hB hdisj
    obtain ⟨F, hF, rfl⟩ := mem_image.mp (mem_coe.mp hA)
    obtain ⟨G, hG, rfl⟩ := mem_image.mp (mem_coe.mp hB)
    obtain ⟨x, hxF, hxG⟩ := not_disjoint_iff.mp (hint (mem_filter.mp hF).1 (mem_filter.mp hG).1)
    have hxi : x ≠ x₀ := fun h ↦ (mem_filter.mp hG).2.2 (h ▸ hxG)
    have hxj : x ≠ j := fun h ↦ (mem_filter.mp hF).2.2 (h ▸ hxF)
    let x' : α := ⟨x, hxi, hxj⟩
    exact disjoint_left.mp hdisj
      (mem_preimage.mpr (mem_erase.mpr ⟨hxi, hxF⟩) : x' ∈ pre (F.erase x₀))
      (mem_preimage.mpr (mem_erase.mpr ⟨hxj, hxG⟩) : x' ∈ pre (G.erase j))
  have hsum_ij := card_add_card_le_of_sized_crossIntersecting (α := α) (r := k - 1)
    (by omega) (by omega) (hℱi_ne.image _) (hℱj_ne.image _) h𝒜_sz hℬ_sz hcross
  rw [h𝒜_card, hℬ_card, hcard_α, show n - 2 - (k - 1) = n - k - 1 by omega] at hsum_ij
  have hℱij_le : #ℱ_ij ≤ (n - 2).choose (k - 2) := by
    let 𝒞 := ℱ_ij.image fun F ↦ pre ((F.erase x₀).erase j)
    have hpre_ij : ∀ F : Finset (Fin n),
        (pre ((F.erase x₀).erase j)).map emb = (F.erase x₀).erase j := fun F ↦
      hpre_map ⟨mt mem_of_mem_erase (notMem_erase x₀ F), notMem_erase j _⟩
    have h𝒞_sub : 𝒞 ⊆ (univ : Finset α).powersetCard (k - 2) := fun C hC ↦ by
      obtain ⟨F, hF, rfl⟩ := mem_image.mp hC
      rw [mem_powersetCard]; refine ⟨subset_univ _, ?_⟩
      rw [← card_map emb, hpre_ij F,
        card_erase_of_mem (mem_erase.mpr ⟨hij.ne', (mem_filter.mp hF).2.2⟩),
        card_erase_of_mem (mem_filter.mp hF).2.1, hℱ (mem_filter.mp hF).1]; omega
    have h𝒞_card : #𝒞 = #ℱ_ij := card_image_of_injOn fun F₁ hF₁ F₂ hF₂ heq ↦ by
      have h1 : (pre ((F₁.erase x₀).erase j)).map emb =
          (pre ((F₂.erase x₀).erase j)).map emb := congrArg (map emb) heq
      rw [hpre_ij F₁, hpre_ij F₂] at h1
      have h2 := congrArg (fun S ↦ insert x₀ (insert j S)) h1
      simpa only [insert_erase (mem_erase.mpr ⟨hij.ne', (mem_filter.mp hF₁).2.2⟩),
        insert_erase (mem_filter.mp hF₁).2.1,
        insert_erase (mem_erase.mpr ⟨hij.ne', (mem_filter.mp hF₂).2.2⟩),
        insert_erase (mem_filter.mp hF₂).2.1] using h2
    calc #ℱ_ij = #𝒞 := h𝒞_card.symm
      _ ≤ #((univ : Finset α).powersetCard (k - 2)) := card_le_card h𝒞_sub
      _ = (n - 2).choose (k - 2) := by rw [card_powersetCard, card_univ, hcard_α]
  have hpascal : (n - 1).choose (k - 1) = (n - 2).choose (k - 2) + (n - 2).choose (k - 1) := by
    simpa [show n - 1 - 1 = n - 2 by omega, show k - 1 - 1 = k - 2 by omega] using
      choose_eq_choose_pred_add (by omega : 1 ≤ n - 1) (by omega : 1 ≤ k - 1)
  have hle_sub : (n - k - 1).choose (k - 1) ≤ (n - 2).choose (k - 1) :=
    Nat.choose_le_choose _ (by omega)
  omega

private def prefixTail {n : ℕ} (k : ℕ) (hk : k < n) : Finset (Fin n) :=
  (Finset.Icc 1 k).attach.image fun i ↦ ⟨i.val, (mem_Icc.mp i.property).2.trans_lt hk⟩

private lemma mem_prefixTail_iff {n k : ℕ} {hk : k < n} {x : Fin n} :
    x ∈ prefixTail k hk ↔ 1 ≤ x.val ∧ x.val ≤ k := by
  simp only [prefixTail, mem_image, mem_attach, true_and, Subtype.exists, mem_Icc, Fin.ext_iff]
  exact ⟨fun ⟨i, hi, hix⟩ ↦ hix ▸ hi, fun hx ↦ ⟨x.val, hx, rfl⟩⟩

private lemma card_prefixTail {n k : ℕ} (hk : k < n) : #(prefixTail k hk) = k := by
  rw [prefixTail, card_image_of_injOn (fun a _ b _ heq ↦ Subtype.ext (congrArg Fin.val heq)),
    card_attach, Nat.card_Icc]; omega

private lemma zero_notMem_prefixTail {n k : ℕ} [NeZero n] (hk : k < n) :
    (0 : Fin n) ∉ prefixTail k hk := by
  rw [mem_prefixTail_iff, Fin.val_zero]; omega

private lemma prefixTail_mem_of_isLeftCompressed_not_isStarFamily {n k : ℕ} (hk : 3 ≤ k)
    (h2k : 2 * k < n) {ℱ : Finset (Finset (Fin n))} (hℱ : (ℱ : Set (Finset (Fin n))).Sized k)
    (hlc : IsLeftCompressed ℱ) (hnot : ¬ Set.IsStarFamily (ℱ : Set (Finset (Fin n)))) :
    prefixTail k (by omega) ∈ ℱ := by
  have : NeZero n := ⟨by omega⟩
  have h0 : ∃ F ∈ ℱ, (0 : Fin n) ∉ F := by by_contra! h; exact hnot ⟨0, fun F hF ↦ h F hF⟩
  obtain ⟨F, hF, h0F⟩ := h0
  have hcoord : IsCoordLe (prefixTail k (by omega)) F := by
    rw [isCoordLe_iff_card_filter_le]
    refine ⟨(card_prefixTail (by omega)).trans (hℱ hF).symm, fun m ↦ ?_⟩
    by_cases hm : m.val ≤ k
    · have hcard_p : #{x ∈ prefixTail k (by omega : k < n) | x ≤ m} = m.val := by
        have heq : {x ∈ prefixTail k (by omega : k < n) | x ≤ m} =
            prefixTail m.val m.isLt := by
          ext x; simp only [mem_filter, mem_prefixTail_iff, Fin.le_def]; omega
        rw [heq, card_prefixTail]
      rw [hcard_p, ← card_prefixTail m.isLt]
      refine card_le_card fun x hx ↦ ?_
      rcases mem_filter.mp hx with ⟨hxF, hxm⟩
      have hx0 : x.val ≠ 0 := fun h ↦ h0F ((Fin.ext (h.trans (Fin.val_zero n).symm)) ▸ hxF)
      exact mem_prefixTail_iff.mpr ⟨by omega, Fin.le_def.mp hxm⟩
    · have heq : {x ∈ prefixTail k (by omega : k < n) | x ≤ m} = prefixTail k (by omega) := by
        ext x; simp only [mem_filter, and_iff_left_iff_imp, mem_prefixTail_iff, Fin.le_def]
        omega
      rw [heq, card_prefixTail]
      exact (card_le_card (filter_subset _ _)).trans_eq (hℱ hF)
  exact (isCoordShifted_iff_isLeftCompressed.mpr hlc) hF hcoord

private lemma card_add_sub_le_card_shadow_of_isTIntersecting_two {k : ℕ} (hk : 3 ≤ k)
    {𝒞 : Finset (Finset (Fin (2 * k)))} (h𝒞ne : 𝒞.Nonempty)
    (h𝒞 : (𝒞 : Set (Finset (Fin (2 * k)))).Sized k)
    (h𝒞2 : (𝒞 : Set (Finset (Fin (2 * k)))).IsTIntersecting 2) :
    #𝒞 + (k - 1) ≤ #(∂ 𝒞) := by
  have hch_k : k.choose (k - 1) = k := by
    rw [← Nat.choose_symm (by omega : k - 1 ≤ k), show k - (k - 1) = 1 by omega,
      Nat.choose_one_right]
  have hsub_shad : ∀ C ∈ 𝒞, C.powersetCard (k - 1) ⊆ ∂ 𝒞 := fun C hC S hS ↦ by
    rw [mem_powersetCard] at hS
    exact mem_shadow_iff_exists_mem_card_add_one.mpr
      ⟨C, hC, hS.1, by rw [h𝒞 hC, hS.2]; omega⟩
  by_cases h1 : #𝒞 = 1
  · obtain ⟨C, hC⟩ := card_eq_one.mp h1
    have hcard := card_le_card (hsub_shad C (hC ▸ mem_singleton_self C))
    rw [card_powersetCard, h𝒞 (hC ▸ mem_singleton_self C), hch_k] at hcard; omega
  · by_cases hle_k : #𝒞 ≤ k
    · obtain ⟨C₁, hC₁, C₂, hC₂, hne⟩ := one_lt_card.mp (by have := h𝒞ne.card_pos; omega : 1 < #𝒞)
      have hinter_le : #(C₁.powersetCard (k - 1) ∩ C₂.powersetCard (k - 1)) ≤ 1 := by
        rw [card_le_one]; intro S₁ hS₁ S₂ hS₂
        rw [mem_inter, mem_powersetCard, mem_powersetCard] at hS₁ hS₂
        have hlt_inter : #(C₁ ∩ C₂) ≤ k - 1 := by
          by_contra! hge
          exact hne ((eq_of_subset_of_card_le inter_subset_left (by rw [h𝒞 hC₁]; omega)).symm.trans
            (eq_of_subset_of_card_le inter_subset_right (by rw [h𝒞 hC₂]; omega)))
        exact (eq_of_subset_of_card_le (subset_inter hS₁.1.1 hS₁.2.1)
          (by rw [hS₁.1.2]; exact hlt_inter)).trans
          (eq_of_subset_of_card_le (subset_inter hS₂.1.1 hS₂.2.1)
            (by rw [hS₂.1.2]; exact hlt_inter)).symm
      have hunion := card_union_add_card_inter (C₁.powersetCard (k - 1)) (C₂.powersetCard (k - 1))
      have hc1 : #(C₁.powersetCard (k - 1)) = k := by rw [card_powersetCard, h𝒞 hC₁, hch_k]
      have hc2 : #(C₂.powersetCard (k - 1)) = k := by rw [card_powersetCard, h𝒞 hC₂, hch_k]
      have hcard_u : #(C₁.powersetCard (k - 1) ∪ C₂.powersetCard (k - 1)) ≤ #(∂ 𝒞) :=
        card_le_card (union_subset (hsub_shad C₁ hC₁) (hsub_shad C₂ hC₂))
      omega
    · by_cases hle_prod : #𝒞 ≤ (k - 1) * (k - 2)
      · have hk4 : 4 ≤ k := by
          by_contra! hlt
          have hkeq : k = 3 := by omega
          have hprod3 : (k - 1) * (k - 2) = 2 := by rw [hkeq]
          omega
        obtain ⟨x, hx_sub, hx_eq⟩ := Ring.exists_choose_real_eq (by omega : 1 ≤ k)
          (Nat.cast_nonneg #𝒞)
        have hge_k1 : k + 1 ≤ #𝒞 := by omega
        have hx_ge : (k + 1 : ℝ) ≤ x := by
          have hle : Ring.choose ((k + 1 : ℕ) : ℝ) k ≤ Ring.choose x k := by
            rw [Ring.choose_natCast, ← Nat.choose_symm (by omega : k ≤ k + 1),
              show k + 1 - k = 1 by omega, Nat.choose_one_right, hx_eq]
            exact_mod_cast hge_k1
          have hle' := (choose_real_le_iff_le (by omega : 1 ≤ k)
            (by exact_mod_cast (by omega : k - 1 ≤ k + 1)) hx_sub).mp hle
          push_cast at hle'; exact hle'
        have hx_ub : 2 * x ≤ 3 * (k : ℝ) - 1 := by
          rcases eq_or_lt_of_le hk4 with rfl | hk5
          · have hx_lt : x < 26 / 5 := (choose_real_lt_iff_lt (r := 4) (by omega) hx_sub
              (by norm_num : ((4 - 1 : ℕ) : ℝ) ≤ 26 / 5)).mp <| by
              calc Ring.choose x 4 ≤ 6 := by rw [hx_eq]; exact_mod_cast (by omega : #𝒞 ≤ 6)
                _ < Ring.choose (26 / 5 : ℝ) 4 := by
                  rw [Ring.choose_real_eq_prod]; norm_num [Finset.prod_range_succ, Nat.factorial]
            norm_num; linarith
          · rcases le_or_gt k 6 with hk6 | hk7
            · have hlt_ch : (k - 1) * (k - 2) < (k + 2).choose k := by
                rcases (by omega : k = 5 ∨ k = 6) with rfl | rfl <;> decide
              have hx_lt : x < ((k + 2 : ℕ) : ℝ) := (choose_real_lt_iff_lt (by omega : 1 ≤ k)
                hx_sub (by exact_mod_cast (by omega : k - 1 ≤ k + 2))).mp
                (by rw [Ring.choose_natCast, hx_eq]; exact_mod_cast hle_prod.trans_lt hlt_ch)
              have hk5r : (5 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk5
              push_cast at hx_lt; linarith
            · have hlt_ch : (k - 1) * (k - 2) < (k + 3).choose k := by
                have h3 : (k + 3).choose k * 6 = (k + 3) * (k + 2) * (k + 1) := by
                  rw [← Nat.choose_symm (by omega : k ≤ k + 3), show k + 3 - k = 3 by omega]
                  have h1 := Nat.choose_succ_right_eq (k + 3) 2
                  have h2 := Nat.choose_succ_right_eq (k + 3) 1
                  simp only [Nat.choose_one_right, Nat.reduceAdd,
                    show k + 3 - 2 = k + 1 by omega, show k + 3 - 1 = k + 2 by omega] at h1 h2
                  nlinarith
                obtain ⟨m, hm_eq⟩ := Nat.exists_eq_add_of_le' hk7
                rw [show k - 1 = m + 6 by omega, show k - 2 = m + 5 by omega]
                rw [hm_eq] at h3 ⊢; nlinarith
              have hx_lt : x < ((k + 3 : ℕ) : ℝ) := (choose_real_lt_iff_lt (by omega : 1 ≤ k)
                hx_sub (by exact_mod_cast (by omega : k - 1 ≤ k + 3))).mp
                (by rw [Ring.choose_natCast, hx_eq]; exact_mod_cast hle_prod.trans_lt hlt_ch)
              have hk7r : (7 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk7
              push_cast at hx_lt; linarith
        have hlov := choose_pred_le_card_shadow (by omega : 1 ≤ k) (by linarith : (k : ℝ) ≤ x)
          h𝒞 hx_eq.le
        have habs := Ring.choose_real_sub_one_add_one x (k - 1)
        rw [show k - 1 + 1 = k by omega] at habs
        have hcast_k1 : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := by
          rw [Nat.cast_sub (by omega : 1 ≤ k), Nat.cast_one]
        rw [hcast_k1, hx_eq] at habs
        have hden_pos : 0 < x - ((k : ℝ) - 1) := by linarith
        have h2k1 : 0 ≤ 2 * (k : ℝ) - 1 - x := by
          have : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (by omega : 1 ≤ k)
          linarith
        have h𝒞_ge : ((k : ℝ) + 1) ≤ (#𝒞 : ℝ) := by exact_mod_cast hge_k1
        have hdiff_eq : (x - ((k : ℝ) - 1)) * (Ring.choose x (k - 1) - (#𝒞 : ℝ)) =
            (2 * (k : ℝ) - 1 - x) * (#𝒞 : ℝ) := by linarith
        have hprod_ge : (x - ((k : ℝ) - 1)) * ((k : ℝ) - 1) ≤
            (x - ((k : ℝ) - 1)) * (Ring.choose x (k - 1) - (#𝒞 : ℝ)) := by
          have halg : (2 * (k : ℝ) - 1 - x) * ((k : ℝ) + 1) -
              (x - ((k : ℝ) - 1)) * ((k : ℝ) - 1) =
              (k : ℝ) * (3 * (k : ℝ) - 1 - 2 * x) := by ring
          have hrhs : 0 ≤ (k : ℝ) * (3 * (k : ℝ) - 1 - 2 * x) :=
            mul_nonneg (Nat.cast_nonneg k) (by linarith)
          have hmul : (2 * (k : ℝ) - 1 - x) * ((k : ℝ) + 1) ≤
              (2 * (k : ℝ) - 1 - x) * (#𝒞 : ℝ) := mul_le_mul_of_nonneg_left h𝒞_ge h2k1
          linarith
        have hsub_ge : (k : ℝ) - 1 ≤ Ring.choose x (k - 1) - (#𝒞 : ℝ) :=
          le_of_mul_le_mul_left hprod_ge hden_pos
        have hnat_le : ((#𝒞 + (k - 1) : ℕ) : ℝ) ≤ (#(∂ 𝒞) : ℝ) := by
          rw [Nat.cast_add, hcast_k1]; linarith
        exact_mod_cast hnat_le
      · have hkat := mul_card_le_mul_card_shadow_iterate_of_isTIntersecting
          (by omega : 1 ≤ 2) (by omega : 2 ≤ k) h𝒞 h𝒞2
        rw [show 2 - 1 = 1 by omega, Function.iterate_one, show k - 2 + 1 = k - 1 by omega] at hkat
        by_contra! hlt
        have hle : #(∂ 𝒞) ≤ #𝒞 + k - 2 := by omega
        have hmul := Nat.mul_le_mul_left (k - 1) hle
        have hid1 : (k - 1) * (#𝒞 + k - 2) = (k - 1) * #𝒞 + (k - 1) * (k - 2) := by
          rw [show #𝒞 + k - 2 = #𝒞 + (k - 2) by omega, Nat.mul_add]
        have hid2 : k * #𝒞 = (k - 1) * #𝒞 + #𝒞 := by
          rw [← Nat.add_one_mul, Nat.sub_add_cancel (by omega : 1 ≤ k)]
        omega

private lemma hiltonMilner_leftCompressed_base {k : ℕ} (hk : 3 ≤ k)
    {ℱ : Finset (Finset (Fin (2 * k + 1)))} (hℱ : (ℱ : Set (Finset (Fin (2 * k + 1)))).Sized k)
    (hint : (ℱ : Set (Finset (Fin (2 * k + 1)))).Intersecting)
    (hlc : IsLeftCompressed ℱ) (hnot : ¬ Set.IsStarFamily (ℱ : Set (Finset (Fin (2 * k + 1))))) :
    #ℱ ≤ (2 * k).choose (k - 1) - (2 * k + 1 - k - 1).choose (k - 1) + 1 := by
  let 𝒜 := finPeelZeroMem ℱ
  let ℬ := finPeelZeroNotMem ℱ
  have hℱ_split : #ℱ = #𝒜 + #ℬ := by
    rw [card_finPeelZeroMem, card_finPeelZeroNotMem]
    exact (card_filter_add_card_filter_not (s := ℱ) (fun F : Finset (Fin (2 * k + 1)) ↦
      (0 : Fin (2 * k + 1)) ∈ F)).symm
  have h𝒜_sz : (𝒜 : Set (Finset (Fin (2 * k)))).Sized (k - 1) := sized_finPeelZeroMem hℱ
  have hℬ_sz : (ℬ : Set (Finset (Fin (2 * k)))).Sized k := sized_finPeelZeroNotMem hℱ
  have hℬ_ne : ℬ.Nonempty := by
    by_contra hemp
    rw [not_nonempty_iff_eq_empty, ← card_eq_zero, card_finPeelZeroNotMem, card_eq_zero,
      filter_eq_empty_iff] at hemp
    exact hnot ⟨0, fun F hF ↦ by_contra fun h0 ↦ hemp hF h0⟩
  have hcross : Set.CrossIntersecting (ℬ : Set (Finset (Fin (2 * k))))
      (𝒜 : Set (Finset (Fin (2 * k)))) := fun B hB A hA hdisj ↦
    hint (mem_filter.mp (mem_coe.mp hB)).2 (mem_filter.mp (mem_coe.mp hA)).2
      (disjoint_insert_right.mpr ⟨zero_notMem_map_succEmb B, by simp [hdisj]⟩)
  have hℬ_2int : (ℬ : Set (Finset (Fin (2 * k)))).IsTIntersecting 2 := by
    intro B₁ hB₁ B₂ hB₂
    set F₁ := B₁.map (Fin.succEmb (2 * k))
    set F₂ := B₂.map (Fin.succEmb (2 * k))
    have hF₁ : F₁ ∈ ℱ := (mem_filter.mp (mem_coe.mp hB₁)).2
    have hF₂ : F₂ ∈ ℱ := (mem_filter.mp (mem_coe.mp hB₂)).2
    rw [← show #(F₁ ∩ F₂) = #(B₁ ∩ B₂) by rw [← map_inter, card_map]]
    by_contra! hlt
    have h1le : 1 ≤ #(F₁ ∩ F₂) := card_pos.mpr (not_disjoint_iff_nonempty_inter.mp (hint hF₁ hF₂))
    obtain ⟨z, hz⟩ := card_eq_one.mp (by omega : #(F₁ ∩ F₂) = 1)
    have hzF₁ : z ∈ F₁ := (mem_inter.mp (hz ▸ mem_singleton_self z)).1
    have hz_pos : (0 : Fin (2 * k + 1)) < z :=
      Fin.pos_of_ne_zero fun h ↦ zero_notMem_map_succEmb B₁ (h ▸ hzF₁)
    have hshift : insert 0 (F₁.erase z) ∈ ℱ :=
      hlc.insert_erase_mem hz_pos hF₁ hzF₁ (zero_notMem_map_succEmb B₁)
    refine hint hshift hF₂ (disjoint_left.mpr fun x hx1 hx2 ↦ ?_)
    rcases mem_insert.mp hx1 with rfl | hxer
    · exact zero_notMem_map_succEmb B₂ hx2
    · have hx_in : x ∈ F₁ ∩ F₂ := mem_inter.mpr ⟨mem_of_mem_erase hxer, hx2⟩
      rw [hz, mem_singleton] at hx_in
      exact ne_of_mem_erase hxer hx_in
  have h𝒞_sz : (ℬᶜˢ : Set (Finset (Fin (2 * k)))).Sized k := by
    have h := hℬ_sz.compls
    rwa [Fintype.card_fin, show 2 * k - k = k by omega] at h
  have h𝒞_2int : (ℬᶜˢ : Set (Finset (Fin (2 * k)))).IsTIntersecting 2 := by
    intro C₁ hC₁ C₂ hC₂
    have hc1 := h𝒞_sz hC₁; have hc2 := h𝒞_sz hC₂
    rw [mem_coe, mem_compls] at hC₁ hC₂
    have hb₁ := hℬ_sz hC₁; have hb₂ := hℬ_sz hC₂
    have h12 := hℬ_2int hC₁ hC₂
    have hcu := card_union_add_card_inter C₁ᶜ C₂ᶜ
    have hunion : #(C₁ᶜ ∪ C₂ᶜ) = 2 * k - #(C₁ ∩ C₂) := by
      rw [← compl_inter, card_compl, Fintype.card_fin]
    have hsub_le : #(C₁ ∩ C₂) ≤ 2 * k := (card_le_univ _).trans_eq (Fintype.card_fin _)
    omega
  have h𝒞_ne : (ℬᶜˢ).Nonempty := by
    obtain ⟨B, hB⟩ := hℬ_ne; exact ⟨Bᶜ, mem_compls.mpr (by simpa using hB)⟩
  have hkk := card_add_card_shadow_iterate_compls_le_choose_fin
    (by omega : k + (k - 1) ≤ 2 * k) hℬ_sz h𝒜_sz hcross
  rw [show 2 * k - k - (k - 1) = 1 by omega, Function.iterate_one] at hkk
  have hshad := card_add_sub_le_card_shadow_of_isTIntersecting_two hk h𝒞_ne h𝒞_sz h𝒞_2int
  rw [card_compls] at hshad
  have hch_eq : (2 * k + 1 - k - 1).choose (k - 1) = k := by
    rw [show 2 * k + 1 - k - 1 = k by omega, ← Nat.choose_symm (by omega : k - 1 ≤ k),
      show k - (k - 1) = 1 by omega, Nat.choose_one_right]
  have hle_choose : k ≤ (2 * k).choose (k - 1) := by
    have h1 : (2 * k).choose 1 ≤ (2 * k).choose (k - 1) :=
      choose_le_choose_of_add_le (by omega) (by omega)
    rw [Nat.choose_one_right] at h1; omega
  rw [hch_eq, hℱ_split]; omega

private lemma hiltonMilner_leftCompressed_succ {m k : ℕ} (hk : 3 ≤ k) (hm : 2 * k + 1 ≤ m)
    (ih : ∀ k' : ℕ, 1 ≤ k' → 2 * k' < m → ∀ ℱ' : Finset (Finset (Fin m)),
      (ℱ' : Set (Finset (Fin m))).Sized k' → (ℱ' : Set (Finset (Fin m))).Intersecting →
      ¬ Set.IsStarFamily (ℱ' : Set (Finset (Fin m))) →
      #ℱ' ≤ (m - 1).choose (k' - 1) - (m - k' - 1).choose (k' - 1) + 1)
    {ℱ : Finset (Finset (Fin (m + 1)))} (hℱ : (ℱ : Set (Finset (Fin (m + 1)))).Sized k)
    (hint : (ℱ : Set (Finset (Fin (m + 1)))).Intersecting)
    (hlc : IsLeftCompressed ℱ) (hnot : ¬ Set.IsStarFamily (ℱ : Set (Finset (Fin (m + 1))))) :
    #ℱ ≤ m.choose (k - 1) - (m - k).choose (k - 1) + 1 := by
  have : NeZero m := ⟨by omega⟩
  set ℒ₁ := finTraceNotMemLast ℱ
  set ℒ₂ := finTraceMemLast ℱ
  have hsplit : #ℱ = #ℒ₁ + #ℒ₂ := card_eq_card_finTraceNotMemLast_add_card_finTraceMemLast ℱ
  have hℒ₁_sz : (ℒ₁ : Set (Finset (Fin m))).Sized k := sized_finTraceNotMemLast hℱ
  have hℒ₂_sz : (ℒ₂ : Set (Finset (Fin m))).Sized (k - 1) := sized_finTraceMemLast hℱ
  have hℒ₁_lc : IsLeftCompressed ℒ₁ := isLeftCompressed_finTraceNotMemLast hlc
  have hℒ₂_lc : IsLeftCompressed ℒ₂ := isLeftCompressed_finTraceMemLast hlc
  have hℒ₁_int : (ℒ₁ : Set (Finset (Fin m))).Intersecting := fun A hA B hB hdisj ↦ by
    rw [mem_coe, mem_finTraceNotMemLast] at hA hB
    exact hint hA hB (by simp [hdisj])
  have hE_mem : prefixTail k (by omega : k < m) ∈ ℒ₁ := by
    rw [mem_finTraceNotMemLast]
    have heq : (prefixTail k (by omega : k < m)).map Fin.castSuccEmb =
        prefixTail k (by omega : k < m + 1) := by
      ext y; simp only [mem_map, Fin.castSuccEmb_apply, mem_prefixTail_iff]
      refine ⟨?_, fun hy ↦ ⟨⟨y.val, by omega⟩, hy, Fin.ext rfl⟩⟩
      rintro ⟨x, hx, rfl⟩; exact hx
    rw [heq]
    exact prefixTail_mem_of_isLeftCompressed_not_isStarFamily hk (by omega) hℱ hlc hnot
  have hℒ₁_not_star : ¬ Set.IsStarFamily (ℒ₁ : Set (Finset (Fin m))) := by
    rintro ⟨x₀, hx₀⟩
    have hx₀_mem := hx₀ hE_mem
    have hx₀_ne : x₀ ≠ 0 := fun h ↦ zero_notMem_prefixTail (by omega : k < m) (h ▸ hx₀_mem)
    have hx₀_pos : (0 : Fin m) < x₀ := Fin.pos_iff_ne_zero.mpr hx₀_ne
    have hshift := hℒ₁_lc.insert_erase_mem hx₀_pos hE_mem hx₀_mem
      (zero_notMem_prefixTail (by omega))
    exact notMem_erase x₀ _ ((mem_insert.mp (hx₀ hshift)).resolve_left hx₀_pos.ne')
  have hℒ₁_le := ih k (by omega) (by omega) ℒ₁ hℒ₁_sz hℒ₁_int hℒ₁_not_star
  have hℒ₂_int : (ℒ₂ : Set (Finset (Fin m))).Intersecting := fun A hA B hB hdisj ↦ by
    have hA_sz := hℒ₂_sz hA
    have hB_sz := hℒ₂_sz hB
    rw [mem_coe, mem_finTraceMemLast] at hA hB
    have hcu := card_union_add_card_inter A B
    rw [hA_sz, hB_sz] at hcu
    obtain ⟨y, hy⟩ := card_pos.mp (by rw [card_compl, Fintype.card_fin]; omega : 0 < #(A ∪ B)ᶜ)
    have hyA : y ∉ A := fun h ↦ (mem_compl.mp hy) (mem_union_left B h)
    have hyB : y ∉ B := fun h ↦ (mem_compl.mp hy) (mem_union_right A h)
    have hcast_not : Fin.castSucc y ∉ insert (Fin.last m) (A.map Fin.castSuccEmb) := by
      rw [mem_insert]; rintro (heq | hmap)
      · exact (Fin.castSucc_lt_last y).ne heq
      · obtain ⟨z, hzA, hz⟩ := mem_map.mp hmap
        exact hyA (Fin.castSucc_injective m hz ▸ hzA)
    have hsh := hlc.insert_erase_mem (Fin.castSucc_lt_last y) hA (mem_insert_self _ _) hcast_not
    rw [erase_insert (by simp [Fin.castSucc_ne_last])] at hsh
    refine hint hsh hB (disjoint_left.mpr fun z hz1 hz2 ↦ ?_)
    rcases mem_insert.mp hz1 with rfl | hzA
    · rcases mem_insert.mp hz2 with hlast | hzB
      · exact Fin.castSucc_ne_last y hlast
      · obtain ⟨w, hwB, hw⟩ := mem_map.mp hzB
        exact hyB (Fin.castSucc_injective m hw ▸ hwB)
    · rcases mem_insert.mp hz2 with rfl | hzB
      · obtain ⟨w, -, hw⟩ := mem_map.mp hzA
        exact Fin.castSucc_ne_last w hw
      · obtain ⟨w₁, hwA, hw₁⟩ := mem_map.mp hzA
        obtain ⟨w₂, hwB, hw₂⟩ := mem_map.mp hzB
        exact disjoint_left.mp hdisj hwA (Fin.castSucc_injective m (hw₁.trans hw₂.symm) ▸ hwB)
  have hp1 : m.choose (k - 1) = (m - 1).choose (k - 2) + (m - 1).choose (k - 1) := by
    simpa [show k - 1 - 1 = k - 2 by omega] using
      choose_eq_choose_pred_add (by omega : 1 ≤ m) (by omega : 1 ≤ k - 1)
  have hp2 : (m - k).choose (k - 1) = (m - k - 1).choose (k - 2) + (m - k - 1).choose (k - 1) := by
    simpa [show k - 1 - 1 = k - 2 by omega] using
      choose_eq_choose_pred_add (by omega : 1 ≤ m - k) (by omega : 1 ≤ k - 1)
  have hle_k1 : (m - k - 1).choose (k - 1) ≤ (m - 1).choose (k - 1) :=
    Nat.choose_le_choose _ (by omega)
  have hle_k2 : (m - k - 1).choose (k - 2) ≤ (m - 1).choose (k - 2) :=
    Nat.choose_le_choose _ (by omega)
  have hrhs_eq : m.choose (k - 1) - (m - k).choose (k - 1) =
      ((m - 1).choose (k - 1) - (m - k - 1).choose (k - 1)) +
        ((m - 1).choose (k - 2) - (m - k - 1).choose (k - 2)) := by
    rw [hp1, hp2]; omega
  rw [hsplit, hrhs_eq]
  rcases eq_empty_or_nonempty ℒ₂ with hℒ₂_emp | hℒ₂_ne
  · rw [hℒ₂_emp, card_empty]; omega
  · by_cases hℒ₂_star : Set.IsStarFamily (ℒ₂ : Set (Finset (Fin m)))
    · obtain ⟨x₀, hx₀⟩ := hℒ₂_star
      have h0_mem : ∀ B ∈ ℒ₂, (0 : Fin m) ∈ B := fun B hB ↦ by
        by_contra h0B
        have hx₀_ne : x₀ ≠ 0 := fun h ↦ h0B (h ▸ hx₀ hB)
        have hx₀_pos : (0 : Fin m) < x₀ := Fin.pos_iff_ne_zero.mpr hx₀_ne
        have hsh := hℒ₂_lc.insert_erase_mem hx₀_pos hB (hx₀ hB) h0B
        exact notMem_erase x₀ B ((mem_insert.mp (hx₀ hsh)).resolve_left hx₀_pos.ne')
      have hmeet : ∀ B ∈ ℒ₂, ¬ Disjoint B (prefixTail k (by omega : k < m)) := fun B hB hdisj ↦ by
        refine hint (mem_finTraceMemLast.mp hB) (mem_finTraceNotMemLast.mp hE_mem) ?_
        rw [disjoint_insert_left]
        refine ⟨?_, by simp [hdisj]⟩
        simp only [mem_map, Fin.castSuccEmb_apply, not_exists, not_and]
        exact fun x _ ↦ Fin.castSucc_ne_last x
      let E₀ := prefixTail k (by omega : k < m)
      let S := ((univ : Finset (Fin m)).erase 0).powersetCard (k - 2)
      let 𝒞 := ℒ₂.image fun B ↦ B.erase 0
      have h𝒞_card : #𝒞 = #ℒ₂ := card_image_of_injOn fun B₁ hB₁ B₂ hB₂ heq ↦ by
        rw [← insert_erase (h0_mem B₁ hB₁), ← insert_erase (h0_mem B₂ hB₂), heq]
      have h𝒞_sub : 𝒞 ⊆ {C ∈ S | ¬ Disjoint C E₀} := fun C hC ↦ by
        obtain ⟨B, hB, rfl⟩ := mem_image.mp hC
        rw [mem_filter, mem_powersetCard]
        refine ⟨⟨subset_erase.mpr ⟨subset_univ _, notMem_erase 0 B⟩, ?_⟩, fun hdisj ↦ hmeet B hB ?_⟩
        · rw [card_erase_of_mem (h0_mem B hB), hℒ₂_sz hB]; omega
        · refine disjoint_left.mpr fun x hxB hxE ↦ ?_
          have hx0 : x ≠ 0 := fun h ↦ zero_notMem_prefixTail (by omega : k < m) (h ▸ hxE)
          exact disjoint_left.mp hdisj (mem_erase.mpr ⟨hx0, hxB⟩) hxE
      have hpart_S := card_filter_add_card_filter_not (s := S) (fun C ↦ Disjoint C E₀)
      have hS_card : #S = (m - 1).choose (k - 2) := by
        rw [card_powersetCard, card_erase_of_mem (mem_univ _), card_univ, Fintype.card_fin]
      have hdisj_eq : {C ∈ S | Disjoint C E₀} =
          (((univ : Finset (Fin m)).erase 0) \ E₀).powersetCard (k - 2) := by
        ext C; simp only [S, mem_filter, mem_powersetCard, subset_sdiff]; tauto
      have hS0_card : #{C ∈ S | Disjoint C E₀} = (m - k - 1).choose (k - 2) := by
        rw [hdisj_eq, card_powersetCard, card_sdiff_of_subset,
          card_erase_of_mem (mem_univ _), card_univ, Fintype.card_fin, card_prefixTail]
        · congr 1; omega
        · exact fun x hx ↦ mem_erase.mpr
            ⟨fun h ↦ zero_notMem_prefixTail (by omega : k < m) (h ▸ hx), mem_univ _⟩
      have hℒ₂_le : #ℒ₂ ≤ (m - 1).choose (k - 2) - (m - k - 1).choose (k - 2) := by
        have := card_le_card h𝒞_sub; omega
      omega
    · have hℒ₂_le := ih (k - 1) (by omega) (by omega) ℒ₂ hℒ₂_sz hℒ₂_int hℒ₂_star
      rw [show m - (k - 1) - 1 = m - k by omega, show k - 1 - 1 = k - 2 by omega] at hℒ₂_le
      have hp3 : (m - k).choose (k - 2) =
          (m - k - 1).choose (k - 3) + (m - k - 1).choose (k - 2) := by
        simpa [show k - 2 - 1 = k - 3 by omega] using
          choose_eq_choose_pred_add (by omega : 1 ≤ m - k) (by omega : 1 ≤ k - 2)
      have hpos3 : 1 ≤ (m - k - 1).choose (k - 3) := Nat.choose_pos (by omega)
      have hle_mk : (m - k).choose (k - 2) ≤ (m - 1).choose (k - 2) :=
        Nat.choose_le_choose _ (by omega)
      have hℒ₂_le' : #ℒ₂ ≤ (m - 1).choose (k - 2) - (m - k - 1).choose (k - 2) := by omega
      omega

private lemma card_le_hiltonMilner_fin_aux :
    ∀ n k : ℕ, 1 ≤ k → 2 * k < n → ∀ ℱ : Finset (Finset (Fin n)),
      (ℱ : Set (Finset (Fin n))).Sized k → (ℱ : Set (Finset (Fin n))).Intersecting →
      ¬ Set.IsStarFamily (ℱ : Set (Finset (Fin n))) →
      #ℱ ≤ (n - 1).choose (k - 1) - (n - k - 1).choose (k - 1) + 1 := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro k hk h2k ℱ hℱ hint hnot
    rcases eq_or_lt_of_le hk with rfl | hk2
    · exact card_le_hiltonMilner_k_one h2k hℱ hint hnot
    · rcases eq_or_lt_of_le (Nat.succ_le_of_lt hk2) with rfl | hk3
      · exact card_le_hiltonMilner_k_two h2k hℱ hint hnot
      · set w := familyCoordSum ℱ
        have hw : familyCoordSum ℱ = w := rfl
        clear_value w
        induction w using Nat.strong_induction_on generalizing ℱ with
        | ind w ihw =>
          by_cases hlc : IsLeftCompressed ℱ
          · rcases eq_or_lt_of_le (Nat.succ_le_of_lt h2k) with hbase | hsucc
            · subst hbase
              exact hiltonMilner_leftCompressed_base hk3 hℱ hint hlc hnot
            · obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
              simpa [Nat.add_sub_cancel, show m + 1 - k - 1 = m - k by omega] using
                hiltonMilner_leftCompressed_succ hk3 (by omega)
                  (fun k' hk' h2k' ℱ' ↦ ih m (Nat.lt_succ_self m) k' hk' h2k' ℱ')
                  hℱ hint hlc hnot
          · rw [not_isLeftCompressed_iff_exists_coordShift_lt] at hlc
            obtain ⟨i, j, hij, hlt_sum⟩ := hlc
            have hne : coordShift i j ℱ ≠ ℱ :=
              (familyCoordSum_coordShift_lt_iff hij).mp hlt_sum
            by_cases hstar : Set.IsStarFamily (coordShift i j ℱ : Set (Finset (Fin n)))
            · exact hiltonMilner_shift_star_step hk3 h2k hℱ hint hnot hij hne hstar
            · have hcard_sh := ihw _ (hw ▸ hlt_sum) (coordShift i j ℱ) hℱ.coordShift
                (hint.coordShift hij.ne) hstar rfl
              rwa [card_coordShift] at hcard_sh

/-- **Hilton–Milner Theorem** on `Fin n`: if `1 ≤ k`, `2 * k < n`, and `ℱ : Finset (Finset (Fin n))`
is `k`-uniform, intersecting, and not a star family, then
`#ℱ ≤ (n - 1).choose (k - 1) - (n - k - 1).choose (k - 1) + 1`. -/
theorem card_le_hiltonMilner_of_sized_intersecting_not_isStarFamily_fin {n k : ℕ}
    (hk : 1 ≤ k) (h2k : 2 * k < n) {ℱ : Finset (Finset (Fin n))}
    (hℱ : (ℱ : Set (Finset (Fin n))).Sized k) (hint : (ℱ : Set (Finset (Fin n))).Intersecting)
    (hnot : ¬ Set.IsStarFamily (ℱ : Set (Finset (Fin n)))) :
    #ℱ ≤ (n - 1).choose (k - 1) - (n - k - 1).choose (k - 1) + 1 :=
  card_le_hiltonMilner_fin_aux n k hk h2k ℱ hℱ hint hnot

/-- **Hilton–Milner Theorem** on any finite type `α`: if `1 ≤ k`, `2 * k < Fintype.card α`, and
`ℱ : Finset (Finset α)` is `k`-uniform, intersecting, and not a star family, then
`#ℱ ≤ (Fintype.card α - 1).choose (k - 1) - (Fintype.card α - k - 1).choose (k - 1) + 1`. -/
theorem card_le_hiltonMilner_of_sized_intersecting_not_isStarFamily {α : Type*} [Fintype α]
    [DecidableEq α] {k : ℕ} (hk : 1 ≤ k) (h2k : 2 * k < Fintype.card α) {ℱ : Finset (Finset α)}
    (hℱ : (ℱ : Set (Finset α)).Sized k) (hint : (ℱ : Set (Finset α)).Intersecting)
    (hnot : ¬ Set.IsStarFamily (ℱ : Set (Finset α))) :
    #ℱ ≤ (Fintype.card α - 1).choose (k - 1) - (Fintype.card α - k - 1).choose (k - 1) + 1 := by
  set n := Fintype.card α
  let e : α ≃ Fin n := Fintype.equivFin α
  set ℱ' : Finset (Finset (Fin n)) := ℱ.map e.finsetCongr.toEmbedding
  have hℱ' : (ℱ' : Set (Finset (Fin n))).Sized k := fun F' hF' ↦ by
    obtain ⟨F, hF, rfl⟩ := mem_map.mp hF'; simpa [Equiv.finsetCongr_apply] using hℱ hF
  have hint' : (ℱ' : Set (Finset (Fin n))).Intersecting := fun F₁ hF₁ F₂ hF₂ hdisj ↦ by
    obtain ⟨A, hA, rfl⟩ := mem_map.mp hF₁; obtain ⟨B, hB, rfl⟩ := mem_map.mp hF₂
    simp only [Equiv.coe_toEmbedding, Equiv.finsetCongr_apply, disjoint_map] at hdisj
    exact hint hA hB hdisj
  have hnot' : ¬ Set.IsStarFamily (ℱ' : Set (Finset (Fin n))) := by
    rintro ⟨y, hy⟩
    apply hnot; refine ⟨e.symm y, fun F hF ↦ ?_⟩
    simpa [Equiv.finsetCongr_apply] using hy (mem_map_of_mem _ hF)
  have hbound := card_le_hiltonMilner_of_sized_intersecting_not_isStarFamily_fin hk h2k hℱ' hint'
    hnot'
  rwa [card_map] at hbound

/-- `[DecidableEq α]`-free **Hilton–Milner Theorem** on any finite type `α` via `Set.Intersecting`
on coerced `Set α` images. -/
theorem card_le_hiltonMilner_of_sized_of_intersecting_coe_not_isStarFamily {α : Type*} [Fintype α]
    {k : ℕ} (hk : 1 ≤ k) (h2k : 2 * k < Fintype.card α) {ℱ : Finset (Finset α)}
    (hℱ : (ℱ : Set (Finset α)).Sized k)
    (hint : (((↑) : Finset α → Set α) '' (ℱ : Set (Finset α))).Intersecting)
    (hnot : ¬ Set.IsStarFamily (ℱ : Set (Finset α))) :
    #ℱ ≤ (Fintype.card α - 1).choose (k - 1) - (Fintype.card α - k - 1).choose (k - 1) + 1 := by
  classical
  exact card_le_hiltonMilner_of_sized_intersecting_not_isStarFamily hk h2k hℱ
    (PaperLib.Finset.intersecting_image_coe.mp hint) hnot

/-- **Stability form of the Hilton–Milner Theorem**: for `1 ≤ k` and `2 * k < Fintype.card α`, any
`k`-uniform intersecting family `ℱ : Finset (Finset α)` with cardinality strictly exceeding
`(Fintype.card α - 1).choose (k - 1) - (Fintype.card α - k - 1).choose (k - 1) + 1` must be a
star family. -/
theorem isStarFamily_of_hiltonMilner_lt_card {α : Type*} [Fintype α] [DecidableEq α] {k : ℕ}
    (hk : 1 ≤ k) (h2k : 2 * k < Fintype.card α) {ℱ : Finset (Finset α)}
    (hℱ : (ℱ : Set (Finset α)).Sized k) (hint : (ℱ : Set (Finset α)).Intersecting)
    (hgt : (Fintype.card α - 1).choose (k - 1) - (Fintype.card α - k - 1).choose (k - 1) + 1 < #ℱ) :
    Set.IsStarFamily (ℱ : Set (Finset α)) := by
  by_contra hnot
  exact hgt.not_ge (card_le_hiltonMilner_of_sized_intersecting_not_isStarFamily hk h2k hℱ hint hnot)

end HiltonMilnerTheorem

/-! ### 4. Attainment via `hiltonMilnerFamily` and `[Nontrivial]` sharpness witnesses -/

section HiltonMilnerSharpness

/-- Sharpness of Hilton's cross-intersecting sum theorem: whenever `1 ≤ r` and
`2 * r ≤ Fintype.card α`, taking `𝒜 = {E}` and `ℬ = {B ∈ powersetCard r univ | ¬ Disjoint B E}`
yields nonempty `r`-uniform cross-intersecting families with
`#𝒜 + #ℬ = (Fintype.card α).choose r - (Fintype.card α - r).choose r + 1`. -/
theorem exists_sized_crossIntersecting_card_add_card_eq {α : Type*} [Fintype α] [DecidableEq α]
    {r : ℕ} (hr : 1 ≤ r) (h2r : 2 * r ≤ Fintype.card α) :
    ∃ 𝒜 ℬ : Finset (Finset α), 𝒜.Nonempty ∧ ℬ.Nonempty ∧
      (𝒜 : Set (Finset α)).Sized r ∧ (ℬ : Set (Finset α)).Sized r ∧
      Set.CrossIntersecting (𝒜 : Set (Finset α)) (ℬ : Set (Finset α)) ∧
      #𝒜 + #ℬ = (Fintype.card α).choose r - (Fintype.card α - r).choose r + 1 := by
  obtain ⟨E, -, hE⟩ := exists_subset_card_eq (s := (univ : Finset α))
    (by rw [card_univ]; omega : r ≤ #(univ : Finset α))
  let 𝒜 : Finset (Finset α) := {E}
  let ℬ : Finset (Finset α) := ((univ : Finset α).powersetCard r).filter fun B ↦ ¬ Disjoint B E
  have hE_mem : E ∈ ℬ := mem_filter.mpr ⟨mem_powersetCard_univ.mpr hE, by
    rw [disjoint_self_iff_empty]; exact (card_pos.mp (by omega : 0 < #E)).ne_empty⟩
  have hpart := card_filter_add_card_filter_not (s := (univ : Finset α).powersetCard r)
    (fun B ↦ Disjoint B E)
  have htot : #((univ : Finset α).powersetCard r) = (Fintype.card α).choose r := by
    rw [card_powersetCard, card_univ]
  have hdisj : #{B ∈ (univ : Finset α).powersetCard r | Disjoint B E} =
      (Fintype.card α - r).choose r := by
    have heq : {B ∈ (univ : Finset α).powersetCard r | Disjoint B E} =
        ((univ : Finset α) \ E).powersetCard r := by
      ext B; simp only [mem_filter, mem_powersetCard, subset_sdiff, subset_univ, true_and]
      exact ⟨fun ⟨hB, hd⟩ ↦ ⟨hd, hB⟩, fun ⟨hd, hB⟩ ↦ ⟨hB, hd⟩⟩
    rw [heq, card_powersetCard, card_sdiff_of_subset (subset_univ E), card_univ, hE]
  have h𝒜1 : #𝒜 = 1 := card_singleton E
  have hℬ_eq : #ℬ = (Fintype.card α).choose r - (Fintype.card α - r).choose r := by
    change #{B ∈ (univ : Finset α).powersetCard r | ¬ Disjoint B E} = _; omega
  refine ⟨𝒜, ℬ, singleton_nonempty E, ⟨E, hE_mem⟩, by simp [𝒜, Set.Sized, hE],
    fun B hB ↦ (mem_powersetCard.mp (mem_filter.mp hB).1).2, fun A hA B hB ↦ ?_, by omega⟩
  rw [mem_coe, mem_singleton] at hA; subst hA
  exact fun hdisj ↦ (mem_filter.mp (mem_coe.mp hB)).2 hdisj.symm

/-- Attainment of the Hilton–Milner bound via `Finset.hiltonMilnerFamily`: whenever `1 ≤ k` and
`2 * k < Fintype.card α`, there exist `x₀ : α` and `E : Finset α` with `x₀ ∉ E` and `#E = k` such
that `ℋ := hiltonMilnerFamily x₀ E` is `k`-uniform, intersecting, has cardinality
`(Fintype.card α - 1).choose (k - 1) - (Fintype.card α - k - 1).choose (k - 1) + 1`, and is
non-star whenever `2 ≤ k`. -/
theorem exists_sized_intersecting_not_isStarFamily_card_eq_hiltonMilner {α : Type*} [Fintype α]
    [DecidableEq α] {k : ℕ} (hk : 1 ≤ k) (h2k : 2 * k < Fintype.card α) :
    ∃ (x₀ : α) (E : Finset α), x₀ ∉ E ∧ #E = k ∧
      (hiltonMilnerFamily x₀ E : Set (Finset α)).Sized k ∧
      (hiltonMilnerFamily x₀ E : Set (Finset α)).Intersecting ∧
      (2 ≤ k → ¬ Set.IsStarFamily (hiltonMilnerFamily x₀ E : Set (Finset α))) ∧
      #(hiltonMilnerFamily x₀ E) =
        (Fintype.card α - 1).choose (k - 1) - (Fintype.card α - k - 1).choose (k - 1) + 1 := by
  obtain ⟨x₀⟩ := Fintype.card_pos_iff.mp (by omega : 0 < Fintype.card α)
  have her : k ≤ #((univ : Finset α).erase x₀) := by
    rw [card_erase_of_mem (mem_univ x₀), card_univ]; omega
  obtain ⟨E, hE_sub, hE_card⟩ := exists_subset_card_eq her
  have hx₀E : x₀ ∉ E := fun h ↦ notMem_erase x₀ univ (hE_sub h)
  refine ⟨x₀, E, hx₀E, hE_card, hE_card ▸ sized_hiltonMilnerFamily x₀ E,
    intersecting_hiltonMilnerFamily (by omega : 1 ≤ #E),
    fun hk2 ↦ not_isStarFamily_hiltonMilnerFamily (by omega : 2 ≤ #E) hx₀E, ?_⟩
  rw [card_hiltonMilnerFamily (by omega : 1 ≤ #E) hx₀E, hE_card]

/-- `[Nontrivial]` threshold-sharpness counterexample to the Hilton–Milner bound when `n < 2 * k`
on `Fin 5` (`k = 3`): `(univ : Finset (Fin 5)).powersetCard 3` is `3`-uniform, intersecting, and
non-star, yet has cardinality `10 > (5 - 1).choose (3 - 1) - (5 - 3 - 1).choose (3 - 1) + 1 = 7`. -/
theorem exists_hiltonMilner_counterexample_fin_five :
    let ℱ : Finset (Finset (Fin 5)) := (univ : Finset (Fin 5)).powersetCard 3
    Nontrivial (Fin 5) ∧ (ℱ : Set (Finset (Fin 5))).Sized 3 ∧
      (ℱ : Set (Finset (Fin 5))).Intersecting ∧ ¬ Set.IsStarFamily (ℱ : Set (Finset (Fin 5))) ∧
      (5 - 1).choose (3 - 1) - (5 - 3 - 1).choose (3 - 1) + 1 < #ℱ := by
  dsimp only
  refine ⟨inferInstance, Set.sized_powersetCard univ 3, fun A hA B hB hdisj ↦ ?_, ?_, by decide⟩
  · have hAB : #(A ∪ B) ≤ 5 := (card_le_univ (A ∪ B)).trans_eq (Fintype.card_fin 5)
    rw [card_union_of_disjoint hdisj, (mem_powersetCard.mp hA).2, (mem_powersetCard.mp hB).2] at hAB
    omega
  · rintro ⟨x₀, hx₀⟩
    have her : 3 ≤ #((univ : Finset (Fin 5)).erase x₀) := by
      rw [card_erase_of_mem (mem_univ x₀), card_univ, Fintype.card_fin]
      decide
    obtain ⟨A, hA_sub, hA_card⟩ := exists_subset_card_eq her
    exact notMem_erase x₀ univ (hA_sub (hx₀ (mem_powersetCard_univ.mpr hA_card)))

end HiltonMilnerSharpness

end Finset

end
