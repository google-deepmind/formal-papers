module

public import PaperLib.NumericalAnalysis.Approximation.BezierBlossom.Trivariate

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Order.Compact

/-!
# Quadratic Subdivision Convergence and Positivity Thresholds for Trivariate Bézier Functions

Develops the quadratic `O(h^2)` Greville-abscissa error estimate for subdivided trivariate
tensor-product Bézier control nets via multivariate blossoming, uniform positivity of subdivided
control nets on sufficiently fine uniform subdivisions when `evalVol > 0` on `[0, 1]^3`, and a
convex-hull sharpness obstruction when an interior or boundary point is strictly negative.

## Main declarations

- `Bezier.subdivideVolControl_sub_evalVol_greville_le`
- `Bezier.exists_subdivideVolControl_pos_of_pos`
- `Bezier.exists_subdivideVolControl_not_pos_of_interior_neg`

## References

* Yingying Yu, Yashu Liu, Jiaxuan Li, Xin Li, Ye Ji, et al., *Regularity analysis and
  verification of Coons volume mappings*, arXiv:2512.21656 (2025) (source licensed under CC BY
  4.0).
-/

public section

namespace Bezier

section SubdivisionConvergence

private lemma nat_le_three_pow (n : ℕ) : (n : ℝ) ≤ 3 ^ n := by
  induction n with
  | zero => norm_num
  | succ m ihm =>
    have hm1 : (1 : ℝ) ≤ 3 ^ m := one_le_pow₀ (by norm_num)
    rw [Nat.cast_succ, pow_succ]
    linarith

private lemma prod_perturb_bound {n : ℕ} (a ξ : Fin n → ℝ) {δ B : ℝ}
    (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1) (ha : ∀ k, |a k| ≤ B) (hξ : ∀ k, |ξ k| ≤ δ) (hB : 1 ≤ B) :
    |∏ k : Fin n, (a k + ξ k) - ∏ k : Fin n, a k -
      ∑ k : Fin n, ξ k * ∏ j ∈ Finset.univ.erase k, a j| ≤
      (3 ^ n * B ^ n) * δ ^ 2 := by
  induction n with
  | zero =>
    simp only [Finset.univ_eq_empty, Finset.prod_empty, sub_self, Finset.notMem_empty,
      not_false_eq_true, Finset.erase_eq_of_notMem, Finset.sum_empty, abs_zero, pow_zero, one_mul]
    positivity
  | succ n ih =>
    let a' : Fin n → ℝ := fun k ↦ a k.succ
    let ξ' : Fin n → ℝ := fun k ↦ ξ k.succ
    have ih' := ih a' ξ' (fun k ↦ ha k.succ) (fun k ↦ hξ k.succ)
    have hprod : ∏ k : Fin (n + 1), (a k + ξ k) =
        (a 0 + ξ 0) * ∏ k : Fin n, (a' k + ξ' k) := Fin.prod_univ_succ _
    have hprod0 : ∏ k : Fin (n + 1), a k = a 0 * ∏ k : Fin n, a' k := Fin.prod_univ_succ _
    have hsum : ∑ k : Fin (n + 1), ξ k * ∏ j ∈ Finset.univ.erase k, a j =
        ξ 0 * ∏ k : Fin n, a' k +
          a 0 * ∑ k : Fin n, ξ' k * ∏ j ∈ Finset.univ.erase k, a' j := by
      rw [Fin.sum_univ_succ]
      congr 1
      · congr 1
        have he : Finset.univ.erase (0 : Fin (n + 1)) = Finset.univ.map (Fin.succEmb n) := by
          ext x
          refine Fin.cases ?_ ?_ x <;> simp [Fin.succ_ne_zero]
        rw [he, Finset.prod_map]
        rfl
      · rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        have he : Finset.univ.erase k.succ =
            insert 0 ((Finset.univ.erase k).map (Fin.succEmb n)) := by
          ext x
          refine Fin.cases ?_ ?_ x
          · simp [(Fin.succ_ne_zero k).symm]
          · intro y; simp [Fin.succ_inj]
        have hnot : (0 : Fin (n + 1)) ∉ (Finset.univ.erase k).map (Fin.succEmb n) := by
          simp [Fin.succ_ne_zero]
        rw [he, Finset.prod_insert hnot, Finset.prod_map]
        change ξ k.succ * (a 0 * ∏ j ∈ Finset.univ.erase k, a j.succ) =
          a 0 * (ξ k.succ * ∏ j ∈ Finset.univ.erase k, a j.succ)
        ring
    let P0 := ∏ k : Fin n, a' k
    let L := ∑ k : Fin n, ξ' k * ∏ j ∈ Finset.univ.erase k, a' j
    let R := ∏ k : Fin n, (a' k + ξ' k) - P0 - L
    have hdecomp : ∏ k : Fin (n + 1), (a k + ξ k) - ∏ k : Fin (n + 1), a k -
        ∑ k : Fin (n + 1), ξ k * ∏ j ∈ Finset.univ.erase k, a j =
        a 0 * R + ξ 0 * (R + L) := by
      rw [hprod, hprod0, hsum]
      have hP0L : ∏ k : Fin n, (a' k + ξ' k) = P0 + L + R := by simp only [P0, L, R]; ring
      rw [hP0L]
      change (a 0 + ξ 0) * (P0 + L + R) - a 0 * P0 - (ξ 0 * P0 + a 0 * L) = _
      ring
    have hL : |L| ≤ (n : ℝ) * B ^ n * δ := by
      have hterm : ∀ k : Fin n, |ξ' k * ∏ j ∈ Finset.univ.erase k, a' j| ≤ δ * B ^ n := fun k ↦ by
        rw [abs_mul, Finset.abs_prod]
        have hp : ∏ j ∈ Finset.univ.erase k, |a' j| ≤ B ^ (Finset.univ.erase k).card := by
          calc
            ∏ j ∈ Finset.univ.erase k, |a' j|
                ≤ ∏ _j ∈ Finset.univ.erase k, B :=
              Finset.prod_le_prod₀ (fun _ _ ↦ abs_nonneg _) fun j _ ↦ ha j.succ
            _ = B ^ (Finset.univ.erase k).card := Finset.prod_const B
        have hcard : (Finset.univ.erase k).card ≤ n := by
          have : (Finset.univ.erase k).card = n - 1 := by
            rw [Finset.card_erase_of_mem (Finset.mem_univ k), Finset.card_univ, Fintype.card_fin]
          omega
        have hpow : B ^ (Finset.univ.erase k).card ≤ B ^ n := pow_le_pow_right₀ hB hcard
        exact mul_le_mul (hξ k.succ) (hp.trans hpow) (by positivity) (by positivity)
      calc
        |L| ≤ ∑ k : Fin n, |ξ' k * ∏ j ∈ Finset.univ.erase k, a' j| := Finset.abs_sum_le_sum_abs ..
        _ ≤ ∑ _k : Fin n, (δ * B ^ n) := Finset.sum_le_sum fun k _ ↦ hterm k
        _ = (n : ℝ) * B ^ n * δ := by simp [Finset.sum_const, nsmul_eq_mul]; ring
    have hR : |R| ≤ (3 ^ n * B ^ n) * δ ^ 2 := ih'
    have hR' : |R| ≤ (3 ^ n * B ^ n) * δ := by
      have : δ ^ 2 ≤ δ := by nlinarith
      exact hR.trans (mul_le_mul_of_nonneg_left this (by positivity))
    have hB1 : B ^ n ≤ B ^ (n + 1) := pow_le_pow_right₀ hB (Nat.le_succ n)
    have hn3 : (n : ℝ) ≤ 3 ^ n := nat_le_three_pow n
    calc
      |∏ k : Fin (n + 1), (a k + ξ k) - ∏ k : Fin (n + 1), a k -
          ∑ k : Fin (n + 1), ξ k * ∏ j ∈ Finset.univ.erase k, a j|
          = |a 0 * R + ξ 0 * (R + L)| := by rw [hdecomp]
      _ ≤ |a 0| * |R| + |ξ 0| * (|R| + |L|) := by
          refine (abs_add_le _ _).trans (add_le_add (by rw [abs_mul]) ?_)
          rw [abs_mul]; exact mul_le_mul_of_nonneg_left (abs_add_le _ _) (abs_nonneg _)
      _ ≤ B * ((3 ^ n * B ^ n) * δ ^ 2) + δ * ((3 ^ n * B ^ n) * δ + (n : ℝ) * B ^ n * δ) := by
          refine add_le_add (mul_le_mul (ha 0) hR (abs_nonneg _) (by positivity)) ?_
          exact mul_le_mul (hξ 0) (add_le_add hR' hL) (by positivity) (by positivity)
      _ = (3 ^ n * B ^ (n + 1) + (3 ^ n + (n : ℝ)) * B ^ n) * δ ^ 2 := by
          rw [pow_succ' B n]; ring
      _ ≤ (3 ^ n * B ^ (n + 1) + (3 ^ n + 3 ^ n) * B ^ (n + 1)) * δ ^ 2 := by gcongr
      _ = (3 ^ (n + 1) * B ^ (n + 1)) * δ ^ 2 := by rw [pow_succ' 3 n]; ring

private lemma prod_perturb_symmetric_linear_zero {d : ℕ} (Q : Fin (d + 1) → ℝ) (t : ℝ)
    (ξ : Fin d → ℝ) (hsum : ∑ r : Fin d, ξ r = 0) :
    ∑ S : Finset (Fin d),
      (∑ r : Fin d, (if r ∈ S then ξ r else -ξ r) *
        ∏ j ∈ Finset.univ.erase r, (if j ∈ S then t else 1 - t)) *
        Q ⟨S.card, finset_card_lt_succ S⟩ = 0 := by
  have hterm : ∀ (r : Fin d) (S : Finset (Fin d)),
      (if r ∈ S then ξ r else -ξ r) *
        ∏ j ∈ Finset.univ.erase r, (if j ∈ S then t else 1 - t) =
      ξ r * ((if r ∈ S then (1 : ℝ) else -1) *
        t ^ (if r ∈ S then S.card - 1 else S.card) *
        (1 - t) ^ (if r ∈ S then d - S.card else d - S.card - 1)) := by
    intro r S
    have hprod : ∏ j ∈ Finset.univ.erase r, (if j ∈ S then t else 1 - t) =
        t ^ (S.erase r).card * (1 - t) ^ ((Finset.univ \ S).erase r).card := by
      have hdisj : Disjoint (S.erase r) ((Finset.univ \ S).erase r) := by
        rw [Finset.disjoint_left]; intro x hx1 hx2
        simp only [Finset.mem_erase, Finset.mem_sdiff] at hx1 hx2
        exact hx2.2.2 hx1.2
      have hunion : Finset.univ.erase r = (S.erase r) ∪ ((Finset.univ \ S).erase r) := by
        ext x; simp only [Finset.mem_erase, Finset.mem_union, Finset.mem_sdiff, Finset.mem_univ,
          true_and]; tauto
      rw [hunion, Finset.prod_union hdisj]
      congr 1
      · calc ∏ j ∈ S.erase r, (if j ∈ S then t else 1 - t)
            = ∏ _j ∈ S.erase r, t := Finset.prod_congr rfl fun j hj ↦ by
              simp [(Finset.mem_erase.mp hj).2]
          _ = t ^ (S.erase r).card := Finset.prod_const ..
      · calc ∏ j ∈ (Finset.univ \ S).erase r, (if j ∈ S then t else 1 - t)
            = ∏ _j ∈ (Finset.univ \ S).erase r, (1 - t) := Finset.prod_congr rfl fun j hj ↦ by
              simp [(Finset.mem_sdiff.mp (Finset.mem_erase.mp hj).2).2]
          _ = (1 - t) ^ ((Finset.univ \ S).erase r).card := Finset.prod_const ..
    rw [hprod]
    by_cases hr : r ∈ S
    · have hc1 : (S.erase r).card = S.card - 1 := Finset.card_erase_of_mem hr
      have hc2 : ((Finset.univ \ S).erase r).card = d - S.card := by
        have hrnot : r ∉ Finset.univ \ S := by simp [hr]
        rw [Finset.erase_eq_of_notMem hrnot, Finset.card_sdiff, Finset.inter_univ,
          Finset.card_univ, Fintype.card_fin]
      simp only [hr, ↓reduceIte, hc1, hc2]; ring
    · have hrnot : r ∈ Finset.univ \ S := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hr⟩
      have hc1 : (S.erase r).card = S.card := by rw [Finset.erase_eq_of_notMem hr]
      have hc2 : ((Finset.univ \ S).erase r).card = d - S.card - 1 := by
        rw [Finset.card_erase_of_mem hrnot, Finset.card_sdiff, Finset.inter_univ,
          Finset.card_univ, Fintype.card_fin]
      simp only [hr, ↓reduceIte, hc1, hc2]; ring
  simp_rw [hterm, Finset.sum_mul]
  rw [Finset.sum_comm]
  have hconst_r : ∀ r₁ r₂ : Fin d,
      (∑ S : Finset (Fin d),
        ((if r₁ ∈ S then (1 : ℝ) else -1) *
          t ^ (if r₁ ∈ S then S.card - 1 else S.card) *
          (1 - t) ^ (if r₁ ∈ S then d - S.card else d - S.card - 1)) *
          Q ⟨S.card, finset_card_lt_succ S⟩) =
      (∑ S : Finset (Fin d),
        ((if r₂ ∈ S then (1 : ℝ) else -1) *
          t ^ (if r₂ ∈ S then S.card - 1 else S.card) *
          (1 - t) ^ (if r₂ ∈ S then d - S.card else d - S.card - 1)) *
          Q ⟨S.card, finset_card_lt_succ S⟩) := by
    intro r₁ r₂
    let σ : Equiv.Perm (Fin d) := Equiv.swap r₁ r₂
    refine Fintype.sum_equiv (Equiv.finsetCongr σ) _ _ fun S ↦ ?_
    have hmem : (r₂ ∈ Equiv.finsetCongr σ S) ↔ (r₁ ∈ S) := by
      simp [σ, Equiv.finsetCongr_apply]
    have hcard : (Equiv.finsetCongr σ S).card = S.card := by
      simp [Equiv.finsetCongr_apply]
    have hfin : (⟨(Equiv.finsetCongr σ S).card,
        finset_card_lt_succ (Equiv.finsetCongr σ S)⟩ : Fin (d + 1)) =
        ⟨S.card, finset_card_lt_succ S⟩ := Fin.ext hcard
    rw [hfin]; simp only [hmem, hcard]
  by_cases hd : d = 0
  · subst hd; simp
  · let r₀ : Fin d := ⟨0, Nat.pos_of_ne_zero hd⟩
    let C : ℝ := ∑ S : Finset (Fin d),
      ((if r₀ ∈ S then (1 : ℝ) else -1) *
        t ^ (if r₀ ∈ S then S.card - 1 else S.card) *
        (1 - t) ^ (if r₀ ∈ S then d - S.card else d - S.card - 1)) *
        Q ⟨S.card, finset_card_lt_succ S⟩
    have hrewrite : ∀ r : Fin d,
        ∑ S : Finset (Fin d),
          ξ r * ((if r ∈ S then (1 : ℝ) else -1) *
            t ^ (if r ∈ S then S.card - 1 else S.card) *
            (1 - t) ^ (if r ∈ S then d - S.card else d - S.card - 1)) *
            Q ⟨S.card, finset_card_lt_succ S⟩ =
        ξ r * C := fun r ↦ by
      simp_rw [mul_assoc, ← Finset.mul_sum]
      congr 1
      simp_rw [← mul_assoc]
      exact hconst_r r r₀
    simp_rw [hrewrite, ← Finset.sum_mul, hsum, zero_mul]

private lemma unit_subset_prod_abs_le_one (m : ℕ) (x : Fin m → ℝ)
    (hx : ∀ s, 0 ≤ x s ∧ x s ≤ 1) (S : Finset (Fin m)) :
    |(∏ s ∈ S, x s) * ∏ s ∈ Finset.univ \ S, (1 - x s)| ≤ 1 := by
  have h1 : |∏ s ∈ S, x s| ≤ 1 := by
    rw [Finset.abs_prod]
    calc
      ∏ s ∈ S, |x s| ≤ ∏ _s ∈ S, (1 : ℝ) :=
        Finset.prod_le_prod₀ (fun _ _ ↦ abs_nonneg _) fun s _ ↦ by
          rw [abs_le]; constructor <;> linarith [(hx s).1, (hx s).2]
      _ = 1 := Finset.prod_const_one
  have h2 : |∏ s ∈ Finset.univ \ S, (1 - x s)| ≤ 1 := by
    rw [Finset.abs_prod]
    calc
      ∏ s ∈ Finset.univ \ S, |1 - x s| ≤ ∏ _s ∈ Finset.univ \ S, (1 : ℝ) :=
        Finset.prod_le_prod₀ (fun _ _ ↦ abs_nonneg _) fun s _ ↦ by
          rw [abs_le]; constructor <;> linarith [(hx s).1, (hx s).2]
      _ = 1 := Finset.prod_const_one
  rw [abs_mul]
  exact (mul_le_mul h1 h2 (abs_nonneg _) zero_le_one).trans_eq (one_mul 1)

private lemma perturb_1d_error_bound (m : ℕ) {t δ : ℝ} (ht : 0 ≤ t ∧ t ≤ 1)
    (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1) (ξ : Fin m → ℝ) (hξ : ∀ s, |ξ s| ≤ δ) (S : Finset (Fin m)) :
    |(∏ s ∈ S, (t + ξ s)) * (∏ s ∈ Finset.univ \ S, (1 - (t + ξ s))) -
      (∏ _s ∈ S, t) * (∏ _s ∈ Finset.univ \ S, (1 - t)) -
      ∑ s : Fin m, (if s ∈ S then ξ s else -ξ s) *
        ∏ j ∈ Finset.univ.erase s, (if j ∈ S then t else 1 - t)| ≤ 3 ^ m * δ ^ 2 := by
  let a_vec : Fin m → ℝ := fun s ↦ if s ∈ S then t else 1 - t
  let ξ_vec : Fin m → ℝ := fun s ↦ if s ∈ S then ξ s else -ξ s
  have ha_vec : ∀ s, |a_vec s| ≤ 1 := fun s ↦ by
    simp only [a_vec]; split_ifs <;> rw [abs_le] <;> constructor <;> linarith [ht.1, ht.2]
  have hξ_vec : ∀ s, |ξ_vec s| ≤ δ := fun s ↦ by
    simp only [ξ_vec]; split_ifs
    · exact hξ s
    · rw [abs_neg]; exact hξ s
  have hfilt1 : (Finset.univ.filter fun s : Fin m ↦ s ∈ S) = S := by ext x; simp
  have hfilt2 : (Finset.univ.filter fun s : Fin m ↦ s ∉ S) = Finset.univ \ S := by ext x; simp
  have hp1 : ∏ s : Fin m, (a_vec s + ξ_vec s) =
      (∏ s ∈ S, (t + ξ s)) * ∏ s ∈ Finset.univ \ S, (1 - (t + ξ s)) := by
    rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun s ↦ s ∈ S), hfilt1, hfilt2]
    congr 1
    · refine Finset.prod_congr rfl fun s hs ↦ ?_
      simp [a_vec, ξ_vec, hs]
    · refine Finset.prod_congr rfl fun s hs ↦ ?_
      have hms : s ∉ S := (Finset.mem_sdiff.mp hs).2
      simp only [a_vec, ξ_vec, hms, ↓reduceIte]; ring
  have hp0 : ∏ s : Fin m, a_vec s = (∏ _s ∈ S, t) * ∏ _s ∈ Finset.univ \ S, (1 - t) := by
    rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun s ↦ s ∈ S), hfilt1, hfilt2]
    congr 1
    · refine Finset.prod_congr rfl fun s hs ↦ ?_
      simp only [a_vec, hs, ↓reduceIte]
    · refine Finset.prod_congr rfl fun s hs ↦ ?_
      have hms : s ∉ S := (Finset.mem_sdiff.mp hs).2
      simp only [a_vec, hms, ↓reduceIte]
  have hsum_eq : ∑ s : Fin m, ξ_vec s * ∏ j ∈ Finset.univ.erase s, a_vec j =
      ∑ s : Fin m, (if s ∈ S then ξ s else -ξ s) *
        ∏ j ∈ Finset.univ.erase s, (if j ∈ S then t else 1 - t) := rfl
  have hp := prod_perturb_bound a_vec ξ_vec hδ0 hδ1 ha_vec hξ_vec le_rfl
  rw [hp1, hp0, hsum_eq, one_pow, mul_one] at hp
  exact hp

private lemma perturb_1d_linear_bound (m : ℕ) {t δ : ℝ} (ht : 0 ≤ t ∧ t ≤ 1)
    (hδ0 : 0 ≤ δ) (ξ : Fin m → ℝ) (hξ : ∀ s, |ξ s| ≤ δ) (S : Finset (Fin m)) :
    |∑ s : Fin m, (if s ∈ S then ξ s else -ξ s) *
      ∏ j ∈ Finset.univ.erase s, (if j ∈ S then t else 1 - t)| ≤ (m : ℝ) * δ := by
  refine (Finset.abs_sum_le_sum_abs ..).trans ?_
  calc
    ∑ s : Fin m, |(if s ∈ S then ξ s else -ξ s) *
        ∏ j ∈ Finset.univ.erase s, (if j ∈ S then t else 1 - t)|
        ≤ ∑ _s : Fin m, δ := by
      refine Finset.sum_le_sum fun s _ ↦ ?_
      rw [abs_mul, Finset.abs_prod]
      have h1 : |if s ∈ S then ξ s else -ξ s| ≤ δ := by
        split_ifs
        · exact hξ s
        · rw [abs_neg]; exact hξ s
      have h2 : ∏ j ∈ Finset.univ.erase s, |if j ∈ S then t else 1 - t| ≤ 1 := by
        calc
          ∏ j ∈ Finset.univ.erase s, |if j ∈ S then t else 1 - t|
              ≤ ∏ _j ∈ Finset.univ.erase s, (1 : ℝ) :=
            Finset.prod_le_prod₀ (fun _ _ ↦ abs_nonneg _) fun j _ ↦ by
              split_ifs <;> rw [abs_le] <;> constructor <;> linarith [ht.1, ht.2]
          _ = 1 := Finset.prod_const_one
      exact (mul_le_mul h1 h2 (by positivity) hδ0).trans_eq (mul_one δ)
    _ = (m : ℝ) * δ := by simp [Finset.sum_const, nsmul_eq_mul]

private lemma three_way_pert_error_bound (W₁ W₀₁ L₁ W₂ W₀₂ L₂ W₃ W₀₃ L₃ : ℝ)
    (d₁ d₂ d₃ : ℕ) {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1)
    (hW₀₁ : |W₀₁| ≤ 1) (hL₁ : |L₁| ≤ (d₁ : ℝ) * δ)
    (hR₁ : |W₁ - W₀₁ - L₁| ≤ 3 ^ d₁ * δ ^ 2)
    (hW₂ : |W₂| ≤ 1) (hW₀₂ : |W₀₂| ≤ 1) (hL₂ : |L₂| ≤ (d₂ : ℝ) * δ)
    (hR₂ : |W₂ - W₀₂ - L₂| ≤ 3 ^ d₂ * δ ^ 2)
    (hW₃ : |W₃| ≤ 1)
    (hR₃ : |W₃ - W₀₃ - L₃| ≤ 3 ^ d₃ * δ ^ 2) (hL₃ : |L₃| ≤ (d₃ : ℝ) * δ) :
    |W₁ * W₂ * W₃ - W₀₁ * W₀₂ * W₀₃ -
        (L₁ * W₀₂ * W₀₃ + W₀₁ * L₂ * W₀₃ + W₀₁ * W₀₂ * L₃)| ≤
      (3 ^ d₁ + 3 ^ d₂ + 3 ^ d₃ + (d₁ : ℝ) * ((d₂ : ℝ) + 3 ^ d₂) +
        (d₁ : ℝ) * ((d₃ : ℝ) + 3 ^ d₃) + (d₂ : ℝ) * ((d₃ : ℝ) + 3 ^ d₃) + 2) * δ ^ 2 := by
  let R₁ := W₁ - W₀₁ - L₁
  let R₂ := W₂ - W₀₂ - L₂
  let R₃ := W₃ - W₀₃ - L₃
  have hδsq : δ ^ 2 ≤ δ := by nlinarith
  have hD₂ : |W₂ - W₀₂| ≤ ((d₂ : ℝ) + 3 ^ d₂) * δ := by
    have hR₂' : |R₂| ≤ 3 ^ d₂ * δ := hR₂.trans (mul_le_mul_of_nonneg_left hδsq (by positivity))
    have heq : W₂ - W₀₂ = L₂ + R₂ := by simp only [R₂]; ring
    rw [heq]
    exact (abs_add_le _ _).trans ((add_le_add hL₂ hR₂').trans_eq (by ring))
  have hD₃ : |W₃ - W₀₃| ≤ ((d₃ : ℝ) + 3 ^ d₃) * δ := by
    have hR₃' : |R₃| ≤ 3 ^ d₃ * δ := hR₃.trans (mul_le_mul_of_nonneg_left hδsq (by positivity))
    have heq : W₃ - W₀₃ = L₃ + R₃ := by simp only [R₃]; ring
    rw [heq]
    exact (abs_add_le _ _).trans ((add_le_add hL₃ hR₃').trans_eq (by ring))
  have hid : W₁ * W₂ * W₃ - W₀₁ * W₀₂ * W₀₃ -
      (L₁ * W₀₂ * W₀₃ + W₀₁ * L₂ * W₀₃ + W₀₁ * W₀₂ * L₃) =
      R₁ * W₂ * W₃ + W₀₁ * R₂ * W₃ + W₀₁ * W₀₂ * R₃ +
        L₁ * (W₂ - W₀₂) * W₃ + L₁ * W₀₂ * (W₃ - W₀₃) + W₀₁ * L₂ * (W₃ - W₀₃) := by
    simp only [R₁, R₂, R₃]; ring
  rw [hid]
  have ha1 : |R₁ * W₂ * W₃| ≤ 3 ^ d₁ * δ ^ 2 := by
    rw [abs_mul, abs_mul]
    calc |R₁| * |W₂| * |W₃| ≤ (3 ^ d₁ * δ ^ 2) * 1 * 1 :=
        mul_le_mul (mul_le_mul hR₁ hW₂ (abs_nonneg _) (by positivity)) hW₃ (abs_nonneg _)
          (by positivity)
      _ = 3 ^ d₁ * δ ^ 2 := by ring
  have ha2 : |W₀₁ * R₂ * W₃| ≤ 3 ^ d₂ * δ ^ 2 := by
    rw [abs_mul, abs_mul]
    calc |W₀₁| * |R₂| * |W₃| ≤ 1 * (3 ^ d₂ * δ ^ 2) * 1 :=
        mul_le_mul (mul_le_mul hW₀₁ hR₂ (abs_nonneg _) zero_le_one) hW₃ (abs_nonneg _)
          (by positivity)
      _ = 3 ^ d₂ * δ ^ 2 := by ring
  have ha3 : |W₀₁ * W₀₂ * R₃| ≤ 3 ^ d₃ * δ ^ 2 := by
    rw [abs_mul, abs_mul]
    calc |W₀₁| * |W₀₂| * |R₃| ≤ 1 * 1 * (3 ^ d₃ * δ ^ 2) :=
        mul_le_mul (mul_le_mul hW₀₁ hW₀₂ (abs_nonneg _) zero_le_one) hR₃ (abs_nonneg _)
          (by positivity)
      _ = 3 ^ d₃ * δ ^ 2 := by ring
  have ha4 : |L₁ * (W₂ - W₀₂) * W₃| ≤ (d₁ : ℝ) * ((d₂ : ℝ) + 3 ^ d₂) * δ ^ 2 := by
    rw [abs_mul, abs_mul]
    calc |L₁| * |W₂ - W₀₂| * |W₃| ≤ ((d₁ : ℝ) * δ) * (((d₂ : ℝ) + 3 ^ d₂) * δ) * 1 :=
        mul_le_mul (mul_le_mul hL₁ hD₂ (abs_nonneg _) (by positivity)) hW₃ (abs_nonneg _)
          (by positivity)
      _ = (d₁ : ℝ) * ((d₂ : ℝ) + 3 ^ d₂) * δ ^ 2 := by ring
  have ha5 : |L₁ * W₀₂ * (W₃ - W₀₃)| ≤ (d₁ : ℝ) * ((d₃ : ℝ) + 3 ^ d₃) * δ ^ 2 := by
    rw [abs_mul, abs_mul]
    calc |L₁| * |W₀₂| * |W₃ - W₀₃| ≤ ((d₁ : ℝ) * δ) * 1 * (((d₃ : ℝ) + 3 ^ d₃) * δ) :=
        mul_le_mul (mul_le_mul hL₁ hW₀₂ (abs_nonneg _) (by positivity)) hD₃ (abs_nonneg _)
          (by positivity)
      _ = (d₁ : ℝ) * ((d₃ : ℝ) + 3 ^ d₃) * δ ^ 2 := by ring
  have ha6 : |W₀₁ * L₂ * (W₃ - W₀₃)| ≤ (d₂ : ℝ) * ((d₃ : ℝ) + 3 ^ d₃) * δ ^ 2 := by
    rw [abs_mul, abs_mul]
    calc |W₀₁| * |L₂| * |W₃ - W₀₃| ≤ 1 * ((d₂ : ℝ) * δ) * (((d₃ : ℝ) + 3 ^ d₃) * δ) :=
        mul_le_mul (mul_le_mul hW₀₁ hL₂ (abs_nonneg _) zero_le_one) hD₃ (abs_nonneg _)
          (by positivity)
      _ = (d₂ : ℝ) * ((d₃ : ℝ) + 3 ^ d₃) * δ ^ 2 := by ring
  have h12 : |R₁ * W₂ * W₃ + W₀₁ * R₂ * W₃| ≤ 3 ^ d₁ * δ ^ 2 + 3 ^ d₂ * δ ^ 2 :=
    (abs_add_le _ _).trans (add_le_add ha1 ha2)
  have h123 : |R₁ * W₂ * W₃ + W₀₁ * R₂ * W₃ + W₀₁ * W₀₂ * R₃| ≤
      3 ^ d₁ * δ ^ 2 + 3 ^ d₂ * δ ^ 2 + 3 ^ d₃ * δ ^ 2 :=
    (abs_add_le _ _).trans (add_le_add h12 ha3)
  have h1234 : |R₁ * W₂ * W₃ + W₀₁ * R₂ * W₃ + W₀₁ * W₀₂ * R₃ + L₁ * (W₂ - W₀₂) * W₃| ≤
      3 ^ d₁ * δ ^ 2 + 3 ^ d₂ * δ ^ 2 + 3 ^ d₃ * δ ^ 2 +
        (d₁ : ℝ) * ((d₂ : ℝ) + 3 ^ d₂) * δ ^ 2 :=
    (abs_add_le _ _).trans (add_le_add h123 ha4)
  have h12345 : |R₁ * W₂ * W₃ + W₀₁ * R₂ * W₃ + W₀₁ * W₀₂ * R₃ + L₁ * (W₂ - W₀₂) * W₃ +
      L₁ * W₀₂ * (W₃ - W₀₃)| ≤
      3 ^ d₁ * δ ^ 2 + 3 ^ d₂ * δ ^ 2 + 3 ^ d₃ * δ ^ 2 +
        (d₁ : ℝ) * ((d₂ : ℝ) + 3 ^ d₂) * δ ^ 2 + (d₁ : ℝ) * ((d₃ : ℝ) + 3 ^ d₃) * δ ^ 2 :=
    (abs_add_le _ _).trans (add_le_add h1234 ha5)
  have h123456 : |R₁ * W₂ * W₃ + W₀₁ * R₂ * W₃ + W₀₁ * W₀₂ * R₃ + L₁ * (W₂ - W₀₂) * W₃ +
      L₁ * W₀₂ * (W₃ - W₀₃) + W₀₁ * L₂ * (W₃ - W₀₃)| ≤
      3 ^ d₁ * δ ^ 2 + 3 ^ d₂ * δ ^ 2 + 3 ^ d₃ * δ ^ 2 +
        (d₁ : ℝ) * ((d₂ : ℝ) + 3 ^ d₂) * δ ^ 2 + (d₁ : ℝ) * ((d₃ : ℝ) + 3 ^ d₃) * δ ^ 2 +
        (d₂ : ℝ) * ((d₃ : ℝ) + 3 ^ d₃) * δ ^ 2 :=
    (abs_add_le _ _).trans (add_le_add h12345 ha6)
  refine h123456.trans ?_
  have hnonneg : 0 ≤ 2 * δ ^ 2 := by positivity
  linarith

private lemma greville_pert_bound {m : ℕ} (hm : 0 < m) {x₀ x₁ δ : ℝ}
    (hx : x₀ ≤ x₁) (hdiff : x₁ - x₀ ≤ δ) (idx : Fin (m + 1)) (s : Fin m) :
    |(if (s : ℕ) < m - (idx : ℕ) then x₀ else x₁) -
      (x₀ + ((idx : ℝ) / (m : ℝ)) * (x₁ - x₀))| ≤ δ := by
  have hdiv0 : 0 ≤ (idx : ℝ) / (m : ℝ) := by positivity
  have hdiv1 : (idx : ℝ) / (m : ℝ) ≤ 1 :=
    (div_le_one (Nat.cast_pos.mpr hm)).mpr (Nat.cast_le.mpr (Nat.lt_succ_iff.mp idx.isLt))
  split_ifs
  · rw [show x₀ - (x₀ + (idx : ℝ) / (m : ℝ) * (x₁ - x₀)) =
        -(((idx : ℝ) / (m : ℝ)) * (x₁ - x₀)) by ring,
      abs_neg, abs_of_nonneg (mul_nonneg hdiv0 (sub_nonneg.mpr hx))]
    exact (mul_le_of_le_one_left (sub_nonneg.mpr hx) hdiv1).trans hdiff
  · rw [show x₁ - (x₀ + (idx : ℝ) / (m : ℝ) * (x₁ - x₀)) =
        (1 - (idx : ℝ) / (m : ℝ)) * (x₁ - x₀) by ring,
      abs_of_nonneg (mul_nonneg (sub_nonneg.mpr hdiv1) (sub_nonneg.mpr hx))]
    exact (mul_le_of_le_one_left (sub_nonneg.mpr hx) (by linarith)).trans hdiff

private lemma greville_pert_sum_zero {m : ℕ} (hm : 0 < m) (x₀ x₁ : ℝ) (idx : Fin (m + 1)) :
    ∑ s : Fin m, ((if (s : ℕ) < m - (idx : ℕ) then x₀ else x₁) -
      (x₀ + ((idx : ℝ) / (m : ℝ)) * (x₁ - x₀))) = 0 := by
  have hidx : idx.val ≤ m := Nat.lt_succ_iff.mp idx.isLt
  have hmne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
  have hcard : (Finset.univ.filter fun s : Fin m ↦ (s : ℕ) < m - (idx : ℕ)).card =
      m - (idx : ℕ) := by
    let g : Fin (m - idx.val) → Fin m := fun j ↦
      ⟨j.val, Nat.lt_of_lt_of_le j.isLt (Nat.sub_le m idx.val)⟩
    have hginj : Function.Injective g :=
      fun j₁ j₂ h ↦ Fin.ext (by simpa [g] using congrArg Fin.val h)
    have hbij : (Finset.univ.filter fun s : Fin m ↦ (s : ℕ) < m - (idx : ℕ)) =
        Finset.image g Finset.univ := by
      ext s; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
        Fin.ext_iff, g]
      exact ⟨fun hs ↦ ⟨⟨s.val, hs⟩, rfl⟩, fun ⟨j, hj⟩ ↦ hj ▸ j.isLt⟩
    rw [hbij, Finset.card_image_of_injective Finset.univ hginj, Finset.card_univ, Fintype.card_fin]
  rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    Finset.sum_ite, Finset.sum_const, Finset.sum_const, hcard]
  have hcompl : (Finset.univ.filter fun s : Fin m ↦ ¬((s : ℕ) < m - (idx : ℕ))).card =
      idx.val := by
    have htot := Finset.card_filter_add_card_filter_not
      (s := (Finset.univ : Finset (Fin m))) (fun s ↦ (s : ℕ) < m - (idx : ℕ))
    rw [Finset.card_univ, Fintype.card_fin, hcard] at htot
    omega
  rw [hcompl, nsmul_eq_mul, nsmul_eq_mul, nsmul_eq_mul, Nat.cast_sub hidx]
  field_simp [hmne]
  ring

private lemma blossomVol_abs_le_sum {d₁ d₂ d₃ : ℕ}
    (P : Fin (d₁ + 1) → Fin (d₂ + 1) → Fin (d₃ + 1) → ℝ)
    (u : Fin d₁ → ℝ) (v : Fin d₂ → ℝ) (w : Fin d₃ → ℝ)
    (hu : ∀ s, 0 ≤ u s ∧ u s ≤ 1) (hv : ∀ s, 0 ≤ v s ∧ v s ≤ 1) (hw : ∀ s, 0 ≤ w s ∧ w s ≤ 1) :
    |blossomVol d₁ d₂ d₃ P u v w| ≤
      ∑ S₁ : Finset (Fin d₁), ∑ S₂ : Finset (Fin d₂), ∑ S₃ : Finset (Fin d₃),
        |P ⟨S₁.card, finset_card_lt_succ S₁⟩ ⟨S₂.card, finset_card_lt_succ S₂⟩
          ⟨S₃.card, finset_card_lt_succ S₃⟩| := by
  rw [blossomVol_eq_sum_finset]
  refine (Finset.abs_sum_le_sum_abs ..).trans (Finset.sum_le_sum fun S₁ _ ↦ ?_)
  refine (Finset.abs_sum_le_sum_abs ..).trans (Finset.sum_le_sum fun S₂ _ ↦ ?_)
  refine (Finset.abs_sum_le_sum_abs ..).trans (Finset.sum_le_sum fun S₃ _ ↦ ?_)
  have h1 := unit_subset_prod_abs_le_one d₁ u hu S₁
  have h2 := unit_subset_prod_abs_le_one d₂ v hv S₂
  have h3 := unit_subset_prod_abs_le_one d₃ w hw S₃
  rw [abs_mul, abs_mul, abs_mul]
  have h12 : |((∏ r ∈ S₁, u r) * ∏ r ∈ Finset.univ \ S₁, (1 - u r))| *
      |((∏ r ∈ S₂, v r) * ∏ r ∈ Finset.univ \ S₂, (1 - v r))| ≤ 1 :=
    (mul_le_mul h1 h2 (abs_nonneg _) zero_le_one).trans_eq (one_mul 1)
  have h123 : |((∏ r ∈ S₁, u r) * ∏ r ∈ Finset.univ \ S₁, (1 - u r))| *
      |((∏ r ∈ S₂, v r) * ∏ r ∈ Finset.univ \ S₂, (1 - v r))| *
      |((∏ r ∈ S₃, w r) * ∏ r ∈ Finset.univ \ S₃, (1 - w r))| ≤ 1 :=
    (mul_le_mul h12 h3 (abs_nonneg _) zero_le_one).trans_eq (one_mul 1)
  exact mul_le_of_le_one_left (abs_nonneg _) h123

/-- **Quadratic `O(h^2)` Greville-abscissa error bound for trivariate B\'ezier subdivision**:
there exists `C ≥ 0` (depending only on `d₁, d₂, d₃` and `P`) such that for every box
`[a, b] × [c, d] × [e, f] ⊆ [0, 1]^3` with `a ≤ b`, `c ≤ d`, `e ≤ f`, and
`max (b - a) (max (d - c) (f - e)) ≤ δ`, and for every control-net index `(p, q, r)` with
Greville abscissa `a_p = a + p/d₁ * (b - a)`, `c_q = c + q/d₂ * (d - c)`,
`e_r = e + r/d₃ * (f - e)`, one has
`|subdivideVolControl d₁ d₂ d₃ P a b c d e f p q r - evalVol d₁ d₂ d₃ P a_p c_q e_r| ≤ C * δ^2`.
-/
theorem subdivideVolControl_sub_evalVol_greville_le
    {d₁ d₂ d₃ : ℕ} (hd₁ : 0 < d₁) (hd₂ : 0 < d₂) (hd₃ : 0 < d₃)
    (P : Fin (d₁ + 1) → Fin (d₂ + 1) → Fin (d₃ + 1) → ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ {a b c d e f δ : ℝ},
        0 ≤ a → a ≤ b → b ≤ 1 →
        0 ≤ c → c ≤ d → d ≤ 1 →
        0 ≤ e → e ≤ f → f ≤ 1 →
        b - a ≤ δ → d - c ≤ δ → f - e ≤ δ →
        ∀ (p : Fin (d₁ + 1)) (q : Fin (d₂ + 1)) (r : Fin (d₃ + 1)),
          |subdivideVolControl d₁ d₂ d₃ P a b c d e f p q r -
            evalVol d₁ d₂ d₃ P
              (a + ((p : ℝ) / (d₁ : ℝ)) * (b - a))
              (c + ((q : ℝ) / (d₂ : ℝ)) * (d - c))
              (e + ((r : ℝ) / (d₃ : ℝ)) * (f - e))| ≤ C * δ ^ 2 := by
  let Pmax : ℝ := ∑ S₁ : Finset (Fin d₁), ∑ S₂ : Finset (Fin d₂), ∑ S₃ : Finset (Fin d₃),
    |P ⟨S₁.card, finset_card_lt_succ S₁⟩ ⟨S₂.card, finset_card_lt_succ S₂⟩
      ⟨S₃.card, finset_card_lt_succ S₃⟩|
  let K : ℝ := 3 ^ d₁ + 3 ^ d₂ + 3 ^ d₃ +
    (d₁ : ℝ) * ((d₂ : ℝ) + 3 ^ d₂) + (d₁ : ℝ) * ((d₃ : ℝ) + 3 ^ d₃) +
    (d₂ : ℝ) * ((d₃ : ℝ) + 3 ^ d₃) + 2
  let C : ℝ := Pmax * K
  refine ⟨C, by positivity, ?_⟩
  intro a b c d e f δ ha0 hab hb1 hc0 hcd hd1 he0 hef hf1 hba hdc hfe p q r
  have hδ0 : 0 ≤ δ := le_trans (sub_nonneg.mpr hab) hba
  let u := a + ((p : ℝ) / (d₁ : ℝ)) * (b - a)
  let v := c + ((q : ℝ) / (d₂ : ℝ)) * (d - c)
  let w := e + ((r : ℝ) / (d₃ : ℝ)) * (f - e)
  have hgrev : ∀ {m : ℕ} (_ : 0 < m) {x₀ x₁ : ℝ}, 0 ≤ x₀ → x₀ ≤ x₁ → x₁ ≤ 1 →
      ∀ idx : Fin (m + 1),
        0 ≤ x₀ + ((idx : ℝ) / (m : ℝ)) * (x₁ - x₀) ∧
          x₀ + ((idx : ℝ) / (m : ℝ)) * (x₁ - x₀) ≤ 1 := by
    intro m hm x₀ x₁ hx0 hxx hx1 idx
    have hdiv : (idx : ℝ) / (m : ℝ) ≤ 1 :=
      (div_le_one (Nat.cast_pos.mpr hm)).mpr (Nat.cast_le.mpr (Nat.lt_succ_iff.mp idx.isLt))
    refine ⟨add_nonneg hx0 (mul_nonneg (by positivity) (sub_nonneg.mpr hxx)), ?_⟩
    have := mul_le_of_le_one_left (sub_nonneg.mpr hxx) hdiv
    linarith
  have hu := hgrev hd₁ ha0 hab hb1 p
  have hv := hgrev hd₂ hc0 hcd hd1 q
  have hw := hgrev hd₃ he0 hef hf1 r
  by_cases hδ1 : 1 < δ
  · have hsub_le : |subdivideVolControl d₁ d₂ d₃ P a b c d e f p q r| ≤ Pmax := by
      rw [subdivideVolControl_def]
      exact blossomVol_abs_le_sum P _ _ _
        (fun _ ↦ by split_ifs <;> constructor <;> linarith)
        (fun _ ↦ by split_ifs <;> constructor <;> linarith)
        (fun _ ↦ by split_ifs <;> constructor <;> linarith)
    have heval_le : |evalVol d₁ d₂ d₃ P u v w| ≤ Pmax := by
      rw [← blossomVol_const_eq_evalVol]
      exact blossomVol_abs_le_sum P _ _ _ (fun _ ↦ hu) (fun _ ↦ hv) (fun _ ↦ hw)
    have hδsq : 1 ≤ δ ^ 2 := by nlinarith
    have hPmax0 : 0 ≤ Pmax := by positivity
    have h2K : 2 ≤ K := by
      have : (0 : ℝ) ≤ 3 ^ d₁ + 3 ^ d₂ + 3 ^ d₃ +
          (d₁ : ℝ) * ((d₂ : ℝ) + 3 ^ d₂) + (d₁ : ℝ) * ((d₃ : ℝ) + 3 ^ d₃) +
          (d₂ : ℝ) * ((d₃ : ℝ) + 3 ^ d₃) := by positivity
      linarith
    calc
      |subdivideVolControl d₁ d₂ d₃ P a b c d e f p q r - evalVol d₁ d₂ d₃ P u v w|
          ≤ |subdivideVolControl d₁ d₂ d₃ P a b c d e f p q r| +
            |evalVol d₁ d₂ d₃ P u v w| := abs_sub ..
      _ ≤ Pmax + Pmax := add_le_add hsub_le heval_le
      _ = Pmax * 2 := by ring
      _ ≤ Pmax * K := mul_le_mul_of_nonneg_left h2K hPmax0
      _ = C := rfl
      _ ≤ C * δ ^ 2 := le_mul_of_one_le_right (by positivity) hδsq
  · push Not at hδ1
    rw [subdivideVolControl_def, ← blossomVol_const_eq_evalVol d₁ d₂ d₃ P u v w,
      blossomVol_eq_sum_finset, blossomVol_eq_sum_finset]
    let ξ₁ : Fin d₁ → ℝ := fun s ↦ (if (s : ℕ) < d₁ - (p : ℕ) then a else b) - u
    let ξ₂ : Fin d₂ → ℝ := fun s ↦ (if (s : ℕ) < d₂ - (q : ℕ) then c else d) - v
    let ξ₃ : Fin d₃ → ℝ := fun s ↦ (if (s : ℕ) < d₃ - (r : ℕ) then e else f) - w
    have hξ₁_bound : ∀ s, |ξ₁ s| ≤ δ := greville_pert_bound hd₁ hab hba p
    have hξ₂_bound : ∀ s, |ξ₂ s| ≤ δ := greville_pert_bound hd₂ hcd hdc q
    have hξ₃_bound : ∀ s, |ξ₃ s| ≤ δ := greville_pert_bound hd₃ hef hfe r
    have hξ₁_sum : ∑ s : Fin d₁, ξ₁ s = 0 := greville_pert_sum_zero hd₁ a b p
    have hξ₂_sum : ∑ s : Fin d₂, ξ₂ s = 0 := greville_pert_sum_zero hd₂ c d q
    have hξ₃_sum : ∑ s : Fin d₃, ξ₃ s = 0 := greville_pert_sum_zero hd₃ e f r
    let W₀₁ : Finset (Fin d₁) → ℝ := fun S₁ ↦ (∏ _s ∈ S₁, u) * ∏ _s ∈ Finset.univ \ S₁, (1 - u)
    let W₀₂ : Finset (Fin d₂) → ℝ := fun S₂ ↦ (∏ _s ∈ S₂, v) * ∏ _s ∈ Finset.univ \ S₂, (1 - v)
    let W₀₃ : Finset (Fin d₃) → ℝ := fun S₃ ↦ (∏ _s ∈ S₃, w) * ∏ _s ∈ Finset.univ \ S₃, (1 - w)
    let W₁ : Finset (Fin d₁) → ℝ := fun S₁ ↦
      (∏ s ∈ S₁, (u + ξ₁ s)) * ∏ s ∈ Finset.univ \ S₁, (1 - (u + ξ₁ s))
    let W₂ : Finset (Fin d₂) → ℝ := fun S₂ ↦
      (∏ s ∈ S₂, (v + ξ₂ s)) * ∏ s ∈ Finset.univ \ S₂, (1 - (v + ξ₂ s))
    let W₃ : Finset (Fin d₃) → ℝ := fun S₃ ↦
      (∏ s ∈ S₃, (w + ξ₃ s)) * ∏ s ∈ Finset.univ \ S₃, (1 - (w + ξ₃ s))
    let L₁ : Finset (Fin d₁) → ℝ := fun S₁ ↦
      ∑ s : Fin d₁, (if s ∈ S₁ then ξ₁ s else -ξ₁ s) *
        ∏ j ∈ Finset.univ.erase s, (if j ∈ S₁ then u else 1 - u)
    let L₂ : Finset (Fin d₂) → ℝ := fun S₂ ↦
      ∑ s : Fin d₂, (if s ∈ S₂ then ξ₂ s else -ξ₂ s) *
        ∏ j ∈ Finset.univ.erase s, (if j ∈ S₂ then v else 1 - v)
    let L₃ : Finset (Fin d₃) → ℝ := fun S₃ ↦
      ∑ s : Fin d₃, (if s ∈ S₃ then ξ₃ s else -ξ₃ s) *
        ∏ j ∈ Finset.univ.erase s, (if j ∈ S₃ then w else 1 - w)
    have hW₁_eq : ∀ S₁ : Finset (Fin d₁),
        (∏ s ∈ S₁, if (s : ℕ) < d₁ - (p : ℕ) then a else b) *
          ∏ s ∈ Finset.univ \ S₁, (1 - if (s : ℕ) < d₁ - (p : ℕ) then a else b) = W₁ S₁ :=
      fun S₁ ↦ by simp only [W₁, ξ₁, add_sub_cancel]
    have hW₂_eq : ∀ S₂ : Finset (Fin d₂),
        (∏ s ∈ S₂, if (s : ℕ) < d₂ - (q : ℕ) then c else d) *
          ∏ s ∈ Finset.univ \ S₂, (1 - if (s : ℕ) < d₂ - (q : ℕ) then c else d) = W₂ S₂ :=
      fun S₂ ↦ by simp only [W₂, ξ₂, add_sub_cancel]
    have hW₃_eq : ∀ S₃ : Finset (Fin d₃),
        (∏ s ∈ S₃, if (s : ℕ) < d₃ - (r : ℕ) then e else f) *
          ∏ s ∈ Finset.univ \ S₃, (1 - if (s : ℕ) < d₃ - (r : ℕ) then e else f) = W₃ S₃ :=
      fun S₃ ↦ by simp only [W₃, ξ₃, add_sub_cancel]
    simp_rw [hW₁_eq, hW₂_eq, hW₃_eq]
    have hzeroL : (∑ S₁ : Finset (Fin d₁), ∑ S₂ : Finset (Fin d₂), ∑ S₃ : Finset (Fin d₃),
        (L₁ S₁ * W₀₂ S₂ * W₀₃ S₃ + W₀₁ S₁ * L₂ S₂ * W₀₃ S₃ + W₀₁ S₁ * W₀₂ S₂ * L₃ S₃) *
          P ⟨S₁.card, finset_card_lt_succ S₁⟩ ⟨S₂.card, finset_card_lt_succ S₂⟩
            ⟨S₃.card, finset_card_lt_succ S₃⟩) = 0 := by
      have hz1 : (∑ S₁ : Finset (Fin d₁), ∑ S₂ : Finset (Fin d₂), ∑ S₃ : Finset (Fin d₃),
          (L₁ S₁ * W₀₂ S₂ * W₀₃ S₃) *
            P ⟨S₁.card, finset_card_lt_succ S₁⟩ ⟨S₂.card, finset_card_lt_succ S₂⟩
              ⟨S₃.card, finset_card_lt_succ S₃⟩) = 0 := by
        rw [Finset.sum_comm]
        refine Finset.sum_eq_zero fun S₂ _ ↦ ?_
        rw [Finset.sum_comm]
        refine Finset.sum_eq_zero fun S₃ _ ↦ ?_
        have hs : ∀ S₁ : Finset (Fin d₁),
            (L₁ S₁ * W₀₂ S₂ * W₀₃ S₃) *
              P ⟨S₁.card, finset_card_lt_succ S₁⟩ ⟨S₂.card, finset_card_lt_succ S₂⟩
                ⟨S₃.card, finset_card_lt_succ S₃⟩ =
            (W₀₂ S₂ * W₀₃ S₃) * (L₁ S₁ *
              P ⟨S₁.card, finset_card_lt_succ S₁⟩ ⟨S₂.card, finset_card_lt_succ S₂⟩
                ⟨S₃.card, finset_card_lt_succ S₃⟩) := fun S₁ ↦ by ring
        simp_rw [hs, ← Finset.mul_sum]
        rw [prod_perturb_symmetric_linear_zero
          (fun i ↦ P i ⟨S₂.card, finset_card_lt_succ S₂⟩ ⟨S₃.card, finset_card_lt_succ S₃⟩)
          u ξ₁ hξ₁_sum, mul_zero]
      have hz2 : (∑ S₁ : Finset (Fin d₁), ∑ S₂ : Finset (Fin d₂), ∑ S₃ : Finset (Fin d₃),
          (W₀₁ S₁ * L₂ S₂ * W₀₃ S₃) *
            P ⟨S₁.card, finset_card_lt_succ S₁⟩ ⟨S₂.card, finset_card_lt_succ S₂⟩
              ⟨S₃.card, finset_card_lt_succ S₃⟩) = 0 := by
        refine Finset.sum_eq_zero fun S₁ _ ↦ ?_
        rw [Finset.sum_comm]
        refine Finset.sum_eq_zero fun S₃ _ ↦ ?_
        have hs : ∀ S₂ : Finset (Fin d₂),
            (W₀₁ S₁ * L₂ S₂ * W₀₃ S₃) *
              P ⟨S₁.card, finset_card_lt_succ S₁⟩ ⟨S₂.card, finset_card_lt_succ S₂⟩
                ⟨S₃.card, finset_card_lt_succ S₃⟩ =
            (W₀₁ S₁ * W₀₃ S₃) * (L₂ S₂ *
              P ⟨S₁.card, finset_card_lt_succ S₁⟩ ⟨S₂.card, finset_card_lt_succ S₂⟩
                ⟨S₃.card, finset_card_lt_succ S₃⟩) := fun S₂ ↦ by ring
        simp_rw [hs, ← Finset.mul_sum]
        rw [prod_perturb_symmetric_linear_zero
          (fun j ↦ P ⟨S₁.card, finset_card_lt_succ S₁⟩ j ⟨S₃.card, finset_card_lt_succ S₃⟩)
          v ξ₂ hξ₂_sum, mul_zero]
      have hz3 : (∑ S₁ : Finset (Fin d₁), ∑ S₂ : Finset (Fin d₂), ∑ S₃ : Finset (Fin d₃),
          (W₀₁ S₁ * W₀₂ S₂ * L₃ S₃) *
            P ⟨S₁.card, finset_card_lt_succ S₁⟩ ⟨S₂.card, finset_card_lt_succ S₂⟩
              ⟨S₃.card, finset_card_lt_succ S₃⟩) = 0 := by
        refine Finset.sum_eq_zero fun S₁ _ ↦ Finset.sum_eq_zero fun S₂ _ ↦ ?_
        have hs : ∀ S₃ : Finset (Fin d₃),
            (W₀₁ S₁ * W₀₂ S₂ * L₃ S₃) *
              P ⟨S₁.card, finset_card_lt_succ S₁⟩ ⟨S₂.card, finset_card_lt_succ S₂⟩
                ⟨S₃.card, finset_card_lt_succ S₃⟩ =
            (W₀₁ S₁ * W₀₂ S₂) * (L₃ S₃ *
              P ⟨S₁.card, finset_card_lt_succ S₁⟩ ⟨S₂.card, finset_card_lt_succ S₂⟩
                ⟨S₃.card, finset_card_lt_succ S₃⟩) := fun S₃ ↦ by ring
        simp_rw [hs, ← Finset.mul_sum]
        rw [prod_perturb_symmetric_linear_zero
          (fun k ↦ P ⟨S₁.card, finset_card_lt_succ S₁⟩ ⟨S₂.card, finset_card_lt_succ S₂⟩ k)
          w ξ₃ hξ₃_sum, mul_zero]
      simp_rw [add_mul, Finset.sum_add_distrib]
      rw [hz1, hz2, hz3, zero_add, zero_add]
    have hW₂_le : ∀ S₂, |W₂ S₂| ≤ 1 := fun S₂ ↦ by
      rw [← hW₂_eq S₂]
      exact unit_subset_prod_abs_le_one d₂ (fun s ↦ if (s : ℕ) < d₂ - (q : ℕ) then c else d)
        (fun _ ↦ by split_ifs <;> constructor <;> linarith) S₂
    have hW₃_le : ∀ S₃, |W₃ S₃| ≤ 1 := fun S₃ ↦ by
      rw [← hW₃_eq S₃]
      exact unit_subset_prod_abs_le_one d₃ (fun s ↦ if (s : ℕ) < d₃ - (r : ℕ) then e else f)
        (fun _ ↦ by split_ifs <;> constructor <;> linarith) S₃
    have hterm_bound : ∀ S₁ S₂ S₃,
        |W₁ S₁ * W₂ S₂ * W₃ S₃ - W₀₁ S₁ * W₀₂ S₂ * W₀₃ S₃ -
          (L₁ S₁ * W₀₂ S₂ * W₀₃ S₃ + W₀₁ S₁ * L₂ S₂ * W₀₃ S₃ +
            W₀₁ S₁ * W₀₂ S₂ * L₃ S₃)| ≤ K * δ ^ 2 := fun S₁ S₂ S₃ ↦
      three_way_pert_error_bound (W₁ S₁) (W₀₁ S₁) (L₁ S₁) (W₂ S₂) (W₀₂ S₂) (L₂ S₂)
        (W₃ S₃) (W₀₃ S₃) (L₃ S₃) d₁ d₂ d₃ hδ0 hδ1
        (unit_subset_prod_abs_le_one d₁ (fun _ ↦ u) (fun _ ↦ hu) S₁)
        (perturb_1d_linear_bound d₁ hu hδ0 ξ₁ hξ₁_bound S₁)
        (perturb_1d_error_bound d₁ hu hδ0 hδ1 ξ₁ hξ₁_bound S₁)
        (hW₂_le S₂)
        (unit_subset_prod_abs_le_one d₂ (fun _ ↦ v) (fun _ ↦ hv) S₂)
        (perturb_1d_linear_bound d₂ hv hδ0 ξ₂ hξ₂_bound S₂)
        (perturb_1d_error_bound d₂ hv hδ0 hδ1 ξ₂ hξ₂_bound S₂)
        (hW₃_le S₃)
        (perturb_1d_error_bound d₃ hw hδ0 hδ1 ξ₃ hξ₃_bound S₃)
        (perturb_1d_linear_bound d₃ hw hδ0 ξ₃ hξ₃_bound S₃)
    change |(∑ S₁ : Finset (Fin d₁), ∑ S₂ : Finset (Fin d₂), ∑ S₃ : Finset (Fin d₃),
            W₁ S₁ * W₂ S₂ * W₃ S₃ * P ⟨S₁.card, finset_card_lt_succ S₁⟩
              ⟨S₂.card, finset_card_lt_succ S₂⟩ ⟨S₃.card, finset_card_lt_succ S₃⟩) -
          (∑ S₁ : Finset (Fin d₁), ∑ S₂ : Finset (Fin d₂), ∑ S₃ : Finset (Fin d₃),
            W₀₁ S₁ * W₀₂ S₂ * W₀₃ S₃ * P ⟨S₁.card, finset_card_lt_succ S₁⟩
              ⟨S₂.card, finset_card_lt_succ S₂⟩ ⟨S₃.card, finset_card_lt_succ S₃⟩)| ≤ C * δ ^ 2
    calc
      |(∑ S₁ : Finset (Fin d₁), ∑ S₂ : Finset (Fin d₂), ∑ S₃ : Finset (Fin d₃),
            W₁ S₁ * W₂ S₂ * W₃ S₃ * P ⟨S₁.card, finset_card_lt_succ S₁⟩
              ⟨S₂.card, finset_card_lt_succ S₂⟩ ⟨S₃.card, finset_card_lt_succ S₃⟩) -
          (∑ S₁ : Finset (Fin d₁), ∑ S₂ : Finset (Fin d₂), ∑ S₃ : Finset (Fin d₃),
            W₀₁ S₁ * W₀₂ S₂ * W₀₃ S₃ * P ⟨S₁.card, finset_card_lt_succ S₁⟩
              ⟨S₂.card, finset_card_lt_succ S₂⟩ ⟨S₃.card, finset_card_lt_succ S₃⟩)|
          = |∑ S₁ : Finset (Fin d₁), ∑ S₂ : Finset (Fin d₂), ∑ S₃ : Finset (Fin d₃),
              (W₁ S₁ * W₂ S₂ * W₃ S₃ - W₀₁ S₁ * W₀₂ S₂ * W₀₃ S₃ -
                (L₁ S₁ * W₀₂ S₂ * W₀₃ S₃ + W₀₁ S₁ * L₂ S₂ * W₀₃ S₃ +
                  W₀₁ S₁ * W₀₂ S₂ * L₃ S₃)) *
                P ⟨S₁.card, finset_card_lt_succ S₁⟩ ⟨S₂.card, finset_card_lt_succ S₂⟩
                  ⟨S₃.card, finset_card_lt_succ S₃⟩| := by
            rw [← sub_zero (_ - _), ← hzeroL]
            congr 1
            simp_rw [← Finset.sum_sub_distrib, ← sub_mul]
      _ ≤ ∑ S₁ : Finset (Fin d₁), ∑ S₂ : Finset (Fin d₂), ∑ S₃ : Finset (Fin d₃),
            K * δ ^ 2 * |P ⟨S₁.card, finset_card_lt_succ S₁⟩ ⟨S₂.card, finset_card_lt_succ S₂⟩
              ⟨S₃.card, finset_card_lt_succ S₃⟩| := by
          refine (Finset.abs_sum_le_sum_abs ..).trans (Finset.sum_le_sum fun S₁ _ ↦ ?_)
          refine (Finset.abs_sum_le_sum_abs ..).trans (Finset.sum_le_sum fun S₂ _ ↦ ?_)
          refine (Finset.abs_sum_le_sum_abs ..).trans (Finset.sum_le_sum fun S₃ _ ↦ ?_)
          rw [abs_mul]
          exact mul_le_mul_of_nonneg_right (hterm_bound S₁ S₂ S₃) (abs_nonneg _)
      _ = C * δ ^ 2 := by
          simp_rw [← Finset.mul_sum]
          simp only [Pmax, C]
          ring

/-- **Necessary condition via subdivision and blossoming**: if a trivariate Bézier function is
strictly positive everywhere on `[0, 1]^3`, then for all sufficiently fine uniform subdivisions `σ`,
all subdivided control-net coefficients `subdivideVolControl` on every sub-box
`[i/σ, (i+1)/σ] × [j/σ, (j+1)/σ] × [k/σ, (k+1)/σ]` are strictly positive. -/
theorem exists_subdivideVolControl_pos_of_pos
    {d₁ d₂ d₃ : ℕ} (hd₁ : 0 < d₁) (hd₂ : 0 < d₂) (hd₃ : 0 < d₃)
    {P : Fin (d₁ + 1) → Fin (d₂ + 1) → Fin (d₃ + 1) → ℝ}
    (hpos : ∀ u v w : ℝ, 0 ≤ u → u ≤ 1 → 0 ≤ v → v ≤ 1 → 0 ≤ w → w ≤ 1 →
      0 < evalVol d₁ d₂ d₃ P u v w) :
    ∃ σ₀ : ℕ, 0 < σ₀ ∧ ∀ (σ : ℕ), σ₀ ≤ σ →
      ∀ (i j k : Fin σ) (p : Fin (d₁ + 1)) (q : Fin (d₂ + 1)) (r : Fin (d₃ + 1)),
        0 < subdivideVolControl d₁ d₂ d₃ P
          ((i : ℝ) / (σ : ℝ)) (((i : ℝ) + 1) / (σ : ℝ))
          ((j : ℝ) / (σ : ℝ)) (((j : ℝ) + 1) / (σ : ℝ))
          ((k : ℝ) / (σ : ℝ)) (((k : ℝ) + 1) / (σ : ℝ)) p q r := by
  let K : Set (ℝ × ℝ × ℝ) := Set.Icc 0 1 ×ˢ Set.Icc 0 1 ×ˢ Set.Icc 0 1
  have hKc : IsCompact K := isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)
  have hKne : K.Nonempty := ⟨(0, 0, 0), ⟨le_rfl, zero_le_one⟩, ⟨le_rfl, zero_le_one⟩,
    ⟨le_rfl, zero_le_one⟩⟩
  let F : ℝ × ℝ × ℝ → ℝ := fun x ↦ evalVol d₁ d₂ d₃ P x.1 x.2.1 x.2.2
  obtain ⟨x₀, hx₀, hmin⟩ := hKc.exists_isMinOn hKne (continuous_evalVol d₁ d₂ d₃ P).continuousOn
  let ρ : ℝ := F x₀
  have hρ : 0 < ρ := hpos x₀.1 x₀.2.1 x₀.2.2 hx₀.1.1 hx₀.1.2 hx₀.2.1.1 hx₀.2.1.2
    hx₀.2.2.1 hx₀.2.2.2
  obtain ⟨C, -, hbound⟩ := subdivideVolControl_sub_evalVol_greville_le hd₁ hd₂ hd₃ P
  obtain ⟨N, hN⟩ := exists_nat_gt (C / ρ)
  refine ⟨N + 1, Nat.succ_pos N, ?_⟩
  intro σ hσ i j k p q r
  have hσ_pos : 0 < σ := lt_of_lt_of_le (Nat.succ_pos N) hσ
  have hσR : (0 : ℝ) < (σ : ℝ) := Nat.cast_pos.mpr hσ_pos
  have hNσ : C / ρ < (σ : ℝ) :=
    lt_of_lt_of_le hN (Nat.cast_le.mpr (le_trans (Nat.le_succ N) hσ))
  have hσsq : C / (σ : ℝ) ^ 2 < ρ := by
    have hC_lt : C < ρ * (σ : ℝ) := by rw [mul_comm]; exact (div_lt_iff₀ hρ).mp hNσ
    have hσ1 : (1 : ℝ) ≤ (σ : ℝ) := by exact_mod_cast hσ_pos
    have hσ_le : (σ : ℝ) ≤ (σ : ℝ) ^ 2 := le_self_pow₀ hσ1 two_ne_zero
    have hC_lt2 : C < ρ * (σ : ℝ) ^ 2 :=
      lt_of_lt_of_le hC_lt (mul_le_mul_of_nonneg_left hσ_le hρ.le)
    exact (div_lt_iff₀ (sq_pos_of_pos hσR)).mpr hC_lt2
  have hbox : ∀ (m : Fin σ),
      0 ≤ (m : ℝ) / (σ : ℝ) ∧ (m : ℝ) / (σ : ℝ) ≤ ((m : ℝ) + 1) / (σ : ℝ) ∧
      ((m : ℝ) + 1) / (σ : ℝ) ≤ 1 ∧ ((m : ℝ) + 1) / (σ : ℝ) - (m : ℝ) / (σ : ℝ) ≤ 1 / (σ : ℝ) := by
    intro m
    have hm1 : (m : ℝ) + 1 ≤ (σ : ℝ) := by exact_mod_cast m.isLt
    refine ⟨div_nonneg (Nat.cast_nonneg _) hσR.le, div_le_div_of_nonneg_right (by linarith) hσR.le,
      (div_le_one hσR).mpr hm1, by rw [← sub_div]; ring_nf; exact le_rfl⟩
  obtain ⟨hi0, hii, hi1, hid⟩ := hbox i
  obtain ⟨hj0, hjj, hj1, hjd⟩ := hbox j
  obtain ⟨hk0, hkk, hk1, hkd⟩ := hbox k
  have herr := hbound hi0 hii hi1 hj0 hjj hj1 hk0 hkk hk1 hid hjd hkd p q r
  have hmem_grev : ∀ {m : ℕ} (_ : 0 < m) {x₀ x₁ : ℝ}, 0 ≤ x₀ → x₀ ≤ x₁ → x₁ ≤ 1 →
      ∀ idx : Fin (m + 1), x₀ + ((idx : ℝ) / (m : ℝ)) * (x₁ - x₀) ∈ Set.Icc (0 : ℝ) 1 := by
    intro m hm x₀ x₁ hx0 hxx hx1 idx
    have hmR : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
    have hdiv0 : 0 ≤ (idx : ℝ) / (m : ℝ) := div_nonneg (Nat.cast_nonneg _) hmR.le
    have hdiv : (idx : ℝ) / (m : ℝ) ≤ 1 :=
      (div_le_one hmR).mpr (Nat.cast_le.mpr (Nat.lt_succ_iff.mp idx.isLt))
    refine ⟨add_nonneg hx0 (mul_nonneg hdiv0 (sub_nonneg.mpr hxx)), ?_⟩
    have := mul_le_of_le_one_left (sub_nonneg.mpr hxx) hdiv
    linarith
  let gp : ℝ := (i : ℝ) / (σ : ℝ) +
    ((p : ℝ) / (d₁ : ℝ)) * (((i : ℝ) + 1) / (σ : ℝ) - (i : ℝ) / (σ : ℝ))
  let gq : ℝ := (j : ℝ) / (σ : ℝ) +
    ((q : ℝ) / (d₂ : ℝ)) * (((j : ℝ) + 1) / (σ : ℝ) - (j : ℝ) / (σ : ℝ))
  let gr : ℝ := (k : ℝ) / (σ : ℝ) +
    ((r : ℝ) / (d₃ : ℝ)) * (((k : ℝ) + 1) / (σ : ℝ) - (k : ℝ) / (σ : ℝ))
  have hmem : (gp, gq, gr) ∈ K :=
    ⟨hmem_grev hd₁ hi0 hii hi1 p, hmem_grev hd₂ hj0 hjj hj1 q, hmem_grev hd₃ hk0 hkk hk1 r⟩
  have hge_ρ : ρ ≤ F (gp, gq, gr) := hmin hmem
  have herr' := (abs_le.mp herr).1
  have hsq : C * (1 / (σ : ℝ)) ^ 2 = C / (σ : ℝ) ^ 2 := by ring
  rw [hsq] at herr'
  change -(C / (σ : ℝ) ^ 2) ≤ subdivideVolControl d₁ d₂ d₃ P
    ((i : ℝ) / (σ : ℝ)) (((i : ℝ) + 1) / (σ : ℝ))
    ((j : ℝ) / (σ : ℝ)) (((j : ℝ) + 1) / (σ : ℝ))
    ((k : ℝ) / (σ : ℝ)) (((k : ℝ) + 1) / (σ : ℝ)) p q r - F (gp, gq, gr) at herr'
  linarith

/-- Sharpness witness for `exists_subdivideVolControl_pos_of_pos`: if a Bézier function takes a
negative value at a point `(u, v, w) ∈ [0, 1]^3`, no subdivision `σ ≥ 1` can have all sub-box
control-net coefficients positive (by convex-hull positivity on the containing sub-box). -/
theorem exists_subdivideVolControl_not_pos_of_interior_neg
    {d₁ d₂ d₃ : ℕ} {P : Fin (d₁ + 1) → Fin (d₂ + 1) → Fin (d₃ + 1) → ℝ}
    {u v w : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1) (hv0 : 0 ≤ v) (hv1 : v ≤ 1)
    (hw0 : 0 ≤ w) (hw1 : w ≤ 1) (hneg : evalVol d₁ d₂ d₃ P u v w < 0)
    {σ : ℕ} (hσ : 0 < σ) :
    ∃ (i j k : Fin σ) (p : Fin (d₁ + 1)) (q : Fin (d₂ + 1)) (r : Fin (d₃ + 1)),
      subdivideVolControl d₁ d₂ d₃ P
        ((i : ℝ) / (σ : ℝ)) (((i : ℝ) + 1) / (σ : ℝ))
        ((j : ℝ) / (σ : ℝ)) (((j : ℝ) + 1) / (σ : ℝ))
        ((k : ℝ) / (σ : ℝ)) (((k : ℝ) + 1) / (σ : ℝ)) p q r < 0 := by
  have hcell : ∀ x : ℝ, 0 ≤ x → x ≤ 1 →
      ∃ (m : Fin σ) (s : ℝ), 0 ≤ s ∧ s ≤ 1 ∧
        (1 - s) * ((m : ℝ) / (σ : ℝ)) + s * (((m : ℝ) + 1) / (σ : ℝ)) = x := by
    intro x hx0 hx1
    have hσR : (0 : ℝ) < (σ : ℝ) := Nat.cast_pos.mpr hσ
    by_cases hx_top : x = 1
    · subst hx_top
      refine ⟨⟨σ - 1, Nat.sub_lt hσ zero_lt_one⟩, 1, zero_le_one, le_rfl, ?_⟩
      have hcast : (((σ - 1 : ℕ) : ℝ) + 1) = (σ : ℝ) := by
        have := Nat.sub_add_cancel hσ
        exact_mod_cast this
      simp only [sub_self, zero_mul, one_mul, zero_add, hcast, div_self hσR.ne']
    · have hlt : x < 1 := lt_of_le_of_ne hx1 hx_top
      let m_nat := Nat.floor (x * (σ : ℝ))
      have hm_lt : m_nat < σ := by
        rw [← Nat.cast_lt (α := ℝ)]
        exact (Nat.floor_le (by positivity)).trans_lt (by nlinarith)
      let m : Fin σ := ⟨m_nat, hm_lt⟩
      let s : ℝ := x * (σ : ℝ) - (m_nat : ℝ)
      have hs0 : 0 ≤ s := sub_nonneg.mpr (Nat.floor_le (by positivity))
      have hs1 : s ≤ 1 := by
        have := Nat.lt_floor_add_one (x * (σ : ℝ))
        linarith
      refine ⟨m, s, hs0, hs1, ?_⟩
      change (1 - s) * ((m_nat : ℝ) / (σ : ℝ)) + s * (((m_nat : ℝ) + 1) / (σ : ℝ)) = x
      field_simp [hσR.ne']
      simp only [s]; ring
  obtain ⟨i, s₁, hs₁0, hs₁1, hsu⟩ := hcell u hu0 hu1
  obtain ⟨j, s₂, hs₂0, hs₂1, hsv⟩ := hcell v hv0 hv1
  obtain ⟨k, s₃, hs₃0, hs₃1, hsw⟩ := hcell w hw0 hw1
  by_contra hall
  push Not at hall
  have hnonneg : 0 ≤ evalVol d₁ d₂ d₃
      (subdivideVolControl d₁ d₂ d₃ P
        ((i : ℝ) / (σ : ℝ)) (((i : ℝ) + 1) / (σ : ℝ))
        ((j : ℝ) / (σ : ℝ)) (((j : ℝ) + 1) / (σ : ℝ))
        ((k : ℝ) / (σ : ℝ)) (((k : ℝ) + 1) / (σ : ℝ))) s₁ s₂ s₃ :=
    evalVol_nonneg_of_forall_nonneg (fun p q r ↦ hall i j k p q r)
      ⟨hs₁0, hs₁1⟩ ⟨hs₂0, hs₂1⟩ ⟨hs₃0, hs₃1⟩
  rw [evalVol_subdivideVolControl, hsu, hsv, hsw] at hnonneg
  linarith

end SubdivisionConvergence

end Bezier
