module

public import PaperLib.InformationTheory.RateDistortion.SigmaDeltaQuantization.Basic

import Mathlib.Analysis.Convex.Jensen
import Mathlib.Analysis.Convex.SpecificFunctions.Pow

/-!
# Traveling Salesman Ordering and Suboptimal Frame Variation Bounds

Reflected binary Gray code on `{0, 1}^d`, the dyadic-subcube exponent inequality for `d ≥ 3`,
Wang's `O(N^{1 - 1/d})` traveling salesman path-length bound in the unit cube `[0, 1]^d` and
centered cube `[-1/2, 1/2]^d`, the Benedetto--Oktay--Tangboondouangjit unit-norm frame variation
bound, and the suboptimal first-order $\Sigma\Delta$ quantization error bound.

## Main definitions

- `PaperLib.InformationTheory.grayCodeEquiv`:
  reflected binary Gray code bijection `Fin (2 ^ d) ≃ (Fin d → Bool)`.

## Main results

- `PaperLib.InformationTheory.grayCodeEquiv_adj`:
  single-coordinate adjacency between consecutive Gray code indices.
- `PaperLib.InformationTheory.dyadic_subcube_rpow_ineq`:
  exponent inequality `(r - 1) * √d ≤ 2 * √(d + 3) * (r ^ (1 - 1 / d) - 1)` for `d ≥ 3` and
  `2 ≤ r ≤ 2 ^ d`.
- `PaperLib.InformationTheory.wangTSP_unitCube`,
  `PaperLib.InformationTheory.wangTSP_centeredCube`:
  Wang's upper bound on the minimum polygonal path variation `frameVariation y p` for `N ≥ 1`
  points in `[0, 1]^d` or `[-1/2, 1/2]^d` (`d ≥ 3`).
- `PaperLib.InformationTheory.bot_frameVariation_exists`:
  existence of a permutation `p` with `frameVariation F p ≤ 4 * √(d + 3) * (N ^ (1 - 1 / d) - 1)`
  for any unit-norm family `F : Fin N → EuclideanSpace ℝ (Fin d)` (`d ≥ 3`, `N ≥ 1`).
- `PaperLib.InformationTheory.sigmaDeltaApprox_subopt_error_le`:
  first-order $\Sigma\Delta$ reconstruction bound
  `‖x - x̄‖ ≤ (δ * d / (2 * N)) * (4 * √(d + 3) * N ^ (1 - 1 / d) - 4 * √(d + 3) + 1)`.

## References

- C. S. Güntürk, *One-bit sigma-delta quantization with exponential accuracy*, Comm. Pure Appl.
  Math. **56** (2003), 1608–1630. DOI: `10.1002/cpa.3044`.
- J. J. Benedetto, A. M. Powell, and Ö. Yılmaz, *Sigma-delta quantization and finite frames*,
  IEEE ICASSP (2004). DOI: `10.1109/icassp.2004.1326700`.
- B. G. Bodmann and V. I. Paulsen, *Frame paths and error bounds for sigma-delta quantization*,
  Appl. Comput. Harmon. Anal. **22** (2007), 176–197. DOI: `10.1016/j.acha.2006.05.010`.
- O. Christensen, *An Introduction to Frames and Riesz Bases*, Birkhäuser, 2003.
  DOI: `10.1007/978-0-8176-8224-8`.
- S. F. D. Waldron, *An Introduction to Finite Tight Frames*, Birkhäuser, 2018.
  DOI: `10.1007/978-0-8176-4815-2`.
* Wojciech Czaja, Sanghoon Na, *Frame Quantization of Neural Networks*, arXiv:2404.08131 (2024)
  (source licensed under CC BY 4.0).
-/

public section
noncomputable section

open Module (finrank)
open FiniteFrame (IsTight)
open scoped InnerProductSpace

namespace PaperLib.InformationTheory

/-! ### Reflected Binary Gray Code -/

section GrayCode

private lemma lt_two_pow_succ_sub {d k : ℕ} (hk : k < 2 ^ d) :
    2 ^ (d + 1) - 1 - k < 2 ^ (d + 1) := by
  rw [pow_succ]; omega

private lemma sub_lt_two_pow_of_ge {d k : ℕ} (hk_lt : k < 2 ^ (d + 1)) (hk_ge : ¬ k < 2 ^ d) :
    2 ^ (d + 1) - 1 - k < 2 ^ d := by
  rw [pow_succ] at hk_lt; omega

private lemma not_sub_lt_two_pow {d k : ℕ} (hk : k < 2 ^ d) :
    ¬ (2 ^ (d + 1) - 1 - k < 2 ^ d) := by
  rw [pow_succ]; omega

private def grayCodeToFun : (d : ℕ) → Fin (2 ^ d) → (Fin d → Bool)
  | 0 => fun _ ↦ Fin.elim0
  | d + 1 => fun i ↦
    if hi : i.val < 2 ^ d then
      Fin.cons false (grayCodeToFun d ⟨i.val, hi⟩)
    else
      Fin.cons true (grayCodeToFun d ⟨2 ^ (d + 1) - 1 - i.val,
        sub_lt_two_pow_of_ge i.isLt hi⟩)

private def grayCodeInvFun : (d : ℕ) → (Fin d → Bool) → Fin (2 ^ d)
  | 0 => fun _ ↦ ⟨0, by simp⟩
  | d + 1 => fun v ↦
    let u := grayCodeInvFun d (Fin.tail v)
    if v 0 = false then
      ⟨u.val, Nat.lt_of_lt_of_le u.isLt (by rw [pow_succ]; omega)⟩
    else
      ⟨2 ^ (d + 1) - 1 - u.val, lt_two_pow_succ_sub u.isLt⟩

private lemma grayCode_left_inv :
    ∀ (d : ℕ) (i : Fin (2 ^ d)), grayCodeInvFun d (grayCodeToFun d i) = i
  | 0, i => by fin_cases i; rfl
  | d + 1, i => by
    by_cases hi : i.val < 2 ^ d
    · have ih := grayCode_left_inv d ⟨i.val, hi⟩
      simp only [grayCodeToFun, hi, ↓reduceDIte, grayCodeInvFun, Fin.cons_zero, ↓reduceIte,
        Fin.tail_cons]
      apply Fin.ext
      change (grayCodeInvFun d (grayCodeToFun d ⟨i.val, hi⟩)).val = i.val
      rw [ih]
    · have ih := grayCode_left_inv d ⟨2 ^ (d + 1) - 1 - i.val, sub_lt_two_pow_of_ge i.isLt hi⟩
      simp only [grayCodeToFun, hi, ↓reduceDIte, grayCodeInvFun, Fin.cons_zero,
        Bool.true_eq_false, ↓reduceIte, Fin.tail_cons]
      apply Fin.ext
      change 2 ^ (d + 1) - 1 -
          (grayCodeInvFun d (grayCodeToFun d ⟨2 ^ (d + 1) - 1 - i.val,
            sub_lt_two_pow_of_ge i.isLt hi⟩)).val = i.val
      rw [ih]
      dsimp only
      omega

private lemma grayCode_right_inv :
    ∀ (d : ℕ) (v : Fin d → Bool), grayCodeToFun d (grayCodeInvFun d v) = v
  | 0, v => by ext i; exact i.elim0
  | d + 1, v => by
    let u := grayCodeInvFun d (Fin.tail v)
    have ih : grayCodeToFun d u = Fin.tail v := grayCode_right_inv d (Fin.tail v)
    by_cases hv : v 0 = false
    · have hlt : u.val < 2 ^ d := u.isLt
      have hinv : grayCodeInvFun (d + 1) v =
          ⟨u.val, Nat.lt_of_lt_of_le hlt (by rw [pow_succ]; omega)⟩ := by
        simp only [grayCodeInvFun, hv, ↓reduceIte, u]
      rw [hinv]
      simp only [grayCodeToFun, hlt, ↓reduceDIte]
      have heta : (⟨u.val, hlt⟩ : Fin (2 ^ d)) = u := Fin.eta u hlt
      rw [heta, ih]
      ext j
      rcases Fin.eq_zero_or_eq_succ j with rfl | ⟨k, rfl⟩
      · simp [hv]
      · simp [Fin.tail]
    · have hv' : v 0 = true := Bool.eq_true_of_not_eq_false hv
      have hlt : u.val < 2 ^ d := u.isLt
      have hnot : ¬ (2 ^ (d + 1) - 1 - u.val < 2 ^ d) := not_sub_lt_two_pow hlt
      have hinv : grayCodeInvFun (d + 1) v =
          ⟨2 ^ (d + 1) - 1 - u.val, lt_two_pow_succ_sub hlt⟩ := by
        simp only [grayCodeInvFun, hv', Bool.true_eq_false, ↓reduceIte, u]
      rw [hinv]
      simp only [grayCodeToFun, hnot, ↓reduceDIte]
      have hidx : (⟨2 ^ (d + 1) - 1 - (2 ^ (d + 1) - 1 - u.val),
          sub_lt_two_pow_of_ge (lt_two_pow_succ_sub hlt) hnot⟩ : Fin (2 ^ d)) = u := by
        apply Fin.ext
        change 2 ^ (d + 1) - 1 - (2 ^ (d + 1) - 1 - u.val) = u.val
        have hlt' : u.val < 2 ^ (d + 1) :=
          Nat.lt_of_lt_of_le hlt (by rw [pow_succ]; omega)
        omega
      rw [hidx, ih]
      ext j
      rcases Fin.eq_zero_or_eq_succ j with rfl | ⟨k, rfl⟩
      · simp [hv']
      · simp [Fin.tail]

/-- Reflected binary Gray code bijection `Fin (2 ^ d) ≃ (Fin d → Bool)`. -/
def grayCodeEquiv (d : ℕ) : Fin (2 ^ d) ≃ (Fin d → Bool) where
  toFun := grayCodeToFun d
  invFun := grayCodeInvFun d
  left_inv := grayCode_left_inv d
  right_inv := grayCode_right_inv d

private lemma grayCodeEquiv_succ_lt {d i : ℕ} (hi : i < 2 ^ d) (hi' : i < 2 ^ (d + 1)) :
    grayCodeEquiv (d + 1) ⟨i, hi'⟩ = Fin.cons false (grayCodeEquiv d ⟨i, hi⟩) := by
  change grayCodeToFun (d + 1) ⟨i, hi'⟩ = Fin.cons false (grayCodeToFun d ⟨i, hi⟩)
  simp only [grayCodeToFun, hi, ↓reduceDIte]

private lemma grayCodeEquiv_succ_ge {d i : ℕ} (hi : ¬ i < 2 ^ d) (hi' : i < 2 ^ (d + 1)) :
    grayCodeEquiv (d + 1) ⟨i, hi'⟩ =
      Fin.cons true (grayCodeEquiv d ⟨2 ^ (d + 1) - 1 - i, sub_lt_two_pow_of_ge hi' hi⟩) := by
  change grayCodeToFun (d + 1) ⟨i, hi'⟩ =
    Fin.cons true (grayCodeToFun d ⟨2 ^ (d + 1) - 1 - i, sub_lt_two_pow_of_ge hi' hi⟩)
  simp only [grayCodeToFun, hi, ↓reduceDIte]

/-- Consecutive outputs of `grayCodeEquiv d` differ in at most one coordinate. -/
theorem grayCodeEquiv_adj :
    ∀ {d i : ℕ} (hi : i + 1 < 2 ^ d),
      ∃ k : Fin d, ∀ j : Fin d, j ≠ k →
        grayCodeEquiv d ⟨i, Nat.lt_of_succ_lt hi⟩ j = grayCodeEquiv d ⟨i + 1, hi⟩ j
  | 0, i, hi => by
    simp at hi
  | d + 1, i, hi => by
    by_cases h1 : i + 1 < 2 ^ d
    · have h0 : i < 2 ^ d := Nat.lt_of_succ_lt h1
      obtain ⟨k, hk⟩ := grayCodeEquiv_adj h1
      refine ⟨k.succ, fun j hj ↦ ?_⟩
      rw [grayCodeEquiv_succ_lt h0 (Nat.lt_of_succ_lt hi), grayCodeEquiv_succ_lt h1 hi]
      rcases Fin.eq_zero_or_eq_succ j with rfl | ⟨r, rfl⟩
      · rfl
      · exact hk r (fun h ↦ hj (congrArg Fin.succ h))
    · by_cases heq : i + 1 = 2 ^ d
      · have h0 : i < 2 ^ d := by omega
        have hnot : ¬ (i + 1 < 2 ^ d) := h1
        have heq_idx : ⟨2 ^ (d + 1) - 1 - (i + 1), sub_lt_two_pow_of_ge hi hnot⟩ =
            (⟨i, h0⟩ : Fin (2 ^ d)) := by
          apply Fin.ext
          change 2 ^ (d + 1) - 1 - (i + 1) = i
          rw [pow_succ]
          omega
        refine ⟨0, fun j hj ↦ ?_⟩
        rw [grayCodeEquiv_succ_lt h0 (Nat.lt_of_succ_lt hi),
          grayCodeEquiv_succ_ge hnot hi, heq_idx]
        rcases Fin.eq_zero_or_eq_succ j with rfl | ⟨r, rfl⟩
        · exact absurd rfl hj
        · rfl
      · have hnot0 : ¬ (i < 2 ^ d) := by omega
        have hnot1 : ¬ (i + 1 < 2 ^ d) := h1
        let b : ℕ := 2 ^ (d + 1) - 1 - (i + 1)
        have hb_succ : b + 1 < 2 ^ d := by
          dsimp [b]
          rw [pow_succ] at hi ⊢
          omega
        have ha_eq : ⟨2 ^ (d + 1) - 1 - i,
            sub_lt_two_pow_of_ge (Nat.lt_of_succ_lt hi) hnot0⟩ =
            (⟨b + 1, hb_succ⟩ : Fin (2 ^ d)) := by
          apply Fin.ext
          dsimp [b]
          rw [pow_succ] at hi ⊢
          omega
        have hb_eq : ⟨2 ^ (d + 1) - 1 - (i + 1), sub_lt_two_pow_of_ge hi hnot1⟩ =
            (⟨b, Nat.lt_of_succ_lt hb_succ⟩ : Fin (2 ^ d)) := rfl
        obtain ⟨k, hk⟩ := grayCodeEquiv_adj hb_succ
        refine ⟨k.succ, fun j hj ↦ ?_⟩
        rw [grayCodeEquiv_succ_ge hnot0 (Nat.lt_of_succ_lt hi),
          grayCodeEquiv_succ_ge hnot1 hi, ha_eq, hb_eq]
        rcases Fin.eq_zero_or_eq_succ j with rfl | ⟨r, rfl⟩
        · rfl
        · exact (hk r (fun h ↦ hj (congrArg Fin.succ h))).symm

end GrayCode

/-! ### Dyadic-Subcube Exponent Inequality -/

section CubeIneq

private lemma sub_pow_eq_sub_mul_sum (t : ℝ) :
    ∀ m : ℕ, t ^ m - 1 = (t - 1) * ∑ k ∈ Finset.range m, t ^ k
  | 0 => by simp
  | m + 1 => by
    rw [Finset.sum_range_succ, mul_add, ← sub_pow_eq_sub_mul_sum t m]
    ring

private lemma add_inv_sub_one_mul_sqrt_le {d : ℕ} (hd : 3 ≤ d) :
    (2 + 1 / ((d : ℝ) - 1)) * Real.sqrt (d : ℝ) ≤ 2 * Real.sqrt ((d : ℝ) + 3) := by
  have hd_ge : (3 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have hd1_pos : (0 : ℝ) < (d : ℝ) - 1 := by linarith
  have h1 : 0 ≤ (2 + 1 / ((d : ℝ) - 1)) * Real.sqrt (d : ℝ) := by positivity
  have h2 : 0 ≤ 2 * Real.sqrt ((d : ℝ) + 3) := by positivity
  have hsq : ((2 + 1 / ((d : ℝ) - 1)) * Real.sqrt (d : ℝ)) ^ 2 ≤
      (2 * Real.sqrt ((d : ℝ) + 3)) ^ 2 := by
    rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]
    have hrew : 2 + 1 / ((d : ℝ) - 1) = (2 * (d : ℝ) - 1) / ((d : ℝ) - 1) := by
      field_simp [hd1_pos.ne']
      ring
    rw [hrew, div_pow, div_mul_eq_mul_div, div_le_iff₀ (pow_pos hd1_pos 2)]
    have hpoly : 4 * ((d : ℝ) + 3) * ((d : ℝ) - 1) ^ 2 - (2 * (d : ℝ) - 1) ^ 2 * (d : ℝ) =
        (d : ℝ) * (8 * (d : ℝ) - 21) + 12 := by ring
    have hnn : 0 ≤ (d : ℝ) * (8 * (d : ℝ) - 21) + 12 := by nlinarith
    linarith [hpoly, hnn]
  nlinarith [sq_nonneg (2 * Real.sqrt ((d : ℝ) + 3) -
    (2 + 1 / ((d : ℝ) - 1)) * Real.sqrt (d : ℝ)), h1, h2]

/-- **Dyadic-subcube exponent inequality.** For every `d ≥ 3` and `2 ≤ r ≤ 2 ^ d`,
`(r - 1) * √d ≤ 2 * √(d + 3) * (r ^ (1 - 1 / d) - 1)`. -/
theorem dyadic_subcube_rpow_ineq {d r : ℕ} (hd : 3 ≤ d) (hr2 : 2 ≤ r) (hr2d : r ≤ 2 ^ d) :
    ((r : ℝ) - 1) * Real.sqrt (d : ℝ) ≤
      2 * Real.sqrt ((d : ℝ) + 3) * ((r : ℝ) ^ (1 - 1 / (d : ℝ)) - 1) := by
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (by omega)
  have hd1_pos : (0 : ℝ) < (d : ℝ) - 1 := by
    have : (3 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
    linarith
  have hr_gt1 : (1 : ℝ) < (r : ℝ) := by exact_mod_cast (by omega : 1 < r)
  have hr_pos : (0 : ℝ) < (r : ℝ) := by linarith
  let t : ℝ := (r : ℝ) ^ (1 / (d : ℝ))
  have ht_pos : 0 < t := Real.rpow_pos_of_pos hr_pos _
  have ht_ge1 : 1 ≤ t := (Real.one_lt_rpow hr_gt1 (by positivity)).le
  have ht_pow_d : t ^ d = (r : ℝ) := by
    rw [← Real.rpow_natCast t d, ← Real.rpow_mul hr_pos.le, one_div_mul_cancel hd_pos.ne',
      Real.rpow_one]
  have ht_le2 : t ≤ 2 := by
    have h2pow : t ^ d ≤ (2 : ℝ) ^ d := by
      rw [ht_pow_d]
      exact_mod_cast hr2d
    exact (pow_le_pow_iff_left₀ ht_pos.le (by norm_num) (by omega : d ≠ 0)).mp h2pow
  have ht_pow_d1 : t ^ (d - 1) = (r : ℝ) ^ (1 - 1 / (d : ℝ)) := by
    have hcast : ((d - 1 : ℕ) : ℝ) = (d : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega), Nat.cast_one]
    have hexp : (1 / (d : ℝ)) * ((d : ℝ) - 1) = 1 - 1 / (d : ℝ) := by
      field_simp [hd_pos.ne']
    rw [← Real.rpow_natCast t (d - 1), ← Real.rpow_mul hr_pos.le, hcast, hexp]
  have hsum_ge : ((d : ℝ) - 1) * (t - 1) ≤ t ^ (d - 1) - 1 := by
    rw [sub_pow_eq_sub_mul_sum t (d - 1)]
    have hterm_ge : ∑ k ∈ Finset.range (d - 1), t ^ k ≥ (d - 1 : ℝ) := by
      calc
        ∑ k ∈ Finset.range (d - 1), t ^ k ≥ ∑ _ ∈ Finset.range (d - 1), (1 : ℝ) :=
          Finset.sum_le_sum fun k _ ↦ one_le_pow₀ ht_ge1
        _ = (d - 1 : ℝ) := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one,
            Nat.cast_sub (by omega), Nat.cast_one]
    nlinarith [mul_le_mul_of_nonneg_left hterm_ge (sub_nonneg.mpr ht_ge1)]
  have ht_sub_le : t - 1 ≤ (t ^ (d - 1) - 1) / ((d : ℝ) - 1) :=
    (le_div_iff₀ hd1_pos).mpr (by linarith)
  have hpow_decomp : (r : ℝ) - 1 = t * (t ^ (d - 1) - 1) + (t - 1) := by
    have hmul : t ^ d = t * t ^ (d - 1) := by
      conv_lhs => rw [show d = 1 + (d - 1) by omega, pow_add, pow_one]
    rw [← ht_pow_d, hmul]
    ring
  have htd1_nn : 0 ≤ t ^ (d - 1) - 1 := sub_nonneg.mpr (one_le_pow₀ ht_ge1)
  have hr_sub_le : (r : ℝ) - 1 ≤ (2 + 1 / ((d : ℝ) - 1)) * (t ^ (d - 1) - 1) := by
    rw [hpow_decomp]
    have h1 : t * (t ^ (d - 1) - 1) ≤ 2 * (t ^ (d - 1) - 1) :=
      mul_le_mul_of_nonneg_right ht_le2 htd1_nn
    linarith [show (t ^ (d - 1) - 1) / ((d : ℝ) - 1) =
        (1 / ((d : ℝ) - 1)) * (t ^ (d - 1) - 1) by ring]
  calc
    ((r : ℝ) - 1) * Real.sqrt (d : ℝ)
        ≤ ((2 + 1 / ((d : ℝ) - 1)) * (t ^ (d - 1) - 1)) * Real.sqrt (d : ℝ) :=
          mul_le_mul_of_nonneg_right hr_sub_le (Real.sqrt_nonneg _)
    _ = ((2 + 1 / ((d : ℝ) - 1)) * Real.sqrt (d : ℝ)) * (t ^ (d - 1) - 1) := by ring
    _ ≤ (2 * Real.sqrt ((d : ℝ) + 3)) * (t ^ (d - 1) - 1) :=
          mul_le_mul_of_nonneg_right (add_inv_sub_one_mul_sqrt_le hd) htd1_nn
    _ = 2 * Real.sqrt ((d : ℝ) + 3) * ((r : ℝ) ^ (1 - 1 / (d : ℝ)) - 1) := by
          rw [ht_pow_d1]

end CubeIneq

/-! ### List Tour Variation and Permutation Helpers -/

section ListVariation

private def listVariation {E : Type*} [SeminormedAddCommGroup E] : List E → ℝ
  | [] => 0
  | [_] => 0
  | x :: y :: xs => ‖x - y‖ + listVariation (y :: xs)

private lemma listVariation_nonneg {E : Type*} [SeminormedAddCommGroup E] :
    ∀ L : List E, 0 ≤ listVariation L
  | [] => le_rfl
  | [_] => le_rfl
  | _ :: y :: xs => add_nonneg (norm_nonneg _) (listVariation_nonneg (y :: xs))

private lemma listVariation_append {E : Type*} [SeminormedAddCommGroup E] :
    ∀ (xs ys : List E) (hxs : xs ≠ []) (hys : ys ≠ []),
      listVariation (xs ++ ys) =
        listVariation xs + ‖xs.getLast hxs - ys.head hys‖ + listVariation ys
  | [], _, hxs, _ => absurd rfl hxs
  | [x], ys, _, hys => by
    cases ys with
    | nil => exact absurd rfl hys
    | cons y ys' => simp [listVariation]
  | x :: x' :: xs', ys, _, hys => by
    have hne : x' :: xs' ≠ [] := List.cons_ne_nil x' xs'
    have happ : (x :: x' :: xs') ++ ys = x :: (x' :: (xs' ++ ys)) := rfl
    rw [happ, listVariation]
    have ih := listVariation_append (x' :: xs') ys hne hys
    change ‖x - x'‖ + listVariation ((x' :: xs') ++ ys) = _
    rw [ih, List.getLast_cons hne]
    change ‖x - x'‖ + (listVariation (x' :: xs') + ‖(x' :: xs').getLast hne - ys.head hys‖ +
        listVariation ys) =
      (‖x - x'‖ + listVariation (x' :: xs')) + ‖(x' :: xs').getLast hne - ys.head hys‖ +
        listVariation ys
    ring

private lemma listVariation_map_smul {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    (c : ℝ) : ∀ L : List E, listVariation (L.map (fun x ↦ c • x)) = |c| * listVariation L
  | [] => by simp [listVariation]
  | [_] => by simp [listVariation]
  | x :: y :: xs => by
    have ih := listVariation_map_smul c (y :: xs)
    simp only [List.map_cons, listVariation] at ih ⊢
    rw [← smul_sub, norm_smul, Real.norm_eq_abs, ih, mul_add]

private lemma listVariation_eq_sum {E : Type*} [SeminormedAddCommGroup E] :
    ∀ L : List E,
      listVariation L =
        ∑ k : Fin (L.length - 1),
          ‖L[k.val]'(by omega) - L[k.val + 1]'(by omega)‖
  | [] => by simp [listVariation]
  | [_] => by simp [listVariation]
  | x :: y :: xs => by
    have ih := listVariation_eq_sum (y :: xs)
    simp only [listVariation, ih, List.length_cons, Nat.add_one_sub_one, Fin.sum_univ_succ]
    congr 1

private lemma listVariation_flatten_le {E : Type*} [SeminormedAddCommGroup E]
    (B : ℝ) (hB : 0 ≤ B) :
    ∀ (Ls : List (List E))
      (hne : ∀ L ∈ Ls, L ≠ [])
      (_hadj : ∀ i : ℕ, ∀ hi : i + 1 < Ls.length,
        ‖(Ls[i]'(Nat.lt_of_succ_lt hi)).getLast (hne _ (List.getElem_mem _)) -
          (Ls[i + 1]'hi).head (hne _ (List.getElem_mem _))‖ ≤ B),
      listVariation Ls.flatten ≤
        (Ls.map listVariation).sum + ((Ls.length - 1 : ℕ) : ℝ) * B
  | [], _, _ => by simp [listVariation]
  | [L], _, _ => by simp
  | L₁ :: L₂ :: Ls', hne, hadj => by
    have hL1 : L₁ ≠ [] := hne L₁ (by simp)
    have hL2 : L₂ ≠ [] := hne L₂ (by simp)
    have hflat : (L₂ :: Ls').flatten ≠ [] := by
      simp only [List.flatten_cons]
      exact List.append_ne_nil_of_left_ne_nil hL2 _
    have hhead : (L₂ :: Ls').flatten.head hflat = L₂.head hL2 := by
      cases L₂ with
      | nil => exact absurd rfl hL2
      | cons a as => simp
    have hih := listVariation_flatten_le B hB (L₂ :: Ls')
      (fun L hL ↦ hne L (by simp [hL]))
      (fun i hi ↦ hadj (i + 1) (by simpa using Nat.succ_lt_succ hi))
    have hjump : ‖L₁.getLast hL1 - (L₂ :: Ls').flatten.head hflat‖ ≤ B := by
      rw [hhead]
      exact hadj 0 (by simp)
    rw [List.flatten_cons, listVariation_append L₁ (L₂ :: Ls').flatten hL1 hflat]
    simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.add_one_sub_one] at hih ⊢
    have hlen : (((Ls'.length + 1 : ℕ) : ℝ)) = 1 + ((Ls'.length : ℕ) : ℝ) := by
      push_cast; ring
    nlinarith

private noncomputable def listToPerm {N : ℕ} (L : List (Fin N)) (hnodup : L.Nodup)
    (hlen : L.length = N) : Equiv.Perm (Fin N) :=
  Equiv.ofBijective (fun k : Fin N ↦ L[k.val]'(by omega))
    ((Fintype.bijective_iff_injective_and_card _).mpr
      ⟨fun i j hij ↦ Fin.ext ((hnodup.getElem_inj_iff (i := i.val) (j := j.val)).mp hij), rfl⟩)

private lemma frameVariation_listToPerm {E : Type*} [SeminormedAddCommGroup E] {N : ℕ}
    (y : Fin N → E) (L : List (Fin N)) (hnodup : L.Nodup) (hlen : L.length = N) :
    frameVariation y (listToPerm L hnodup hlen) = listVariation (L.map y) := by
  rw [frameVariation_def, listVariation_eq_sum]
  have hlen_eq : N - 1 = (L.map y).length - 1 := by simp [hlen]
  refine Fintype.sum_equiv (Fin.castOrderIso hlen_eq).toEquiv _ _ fun k ↦ ?_
  have h0 : (listToPerm L hnodup hlen) ⟨k.val, by omega⟩ = L[k.val]'(by omega) := rfl
  have h1 : (listToPerm L hnodup hlen) ⟨k.val + 1, by omega⟩ = L[k.val + 1]'(by omega) := rfl
  simp only [RelIso.coe_fn_toEquiv, Fin.castOrderIso_apply, Fin.val_cast, h0, h1, List.getElem_map]

end ListVariation

/-! ### Wang's Traveling Salesman Bound and Frame Variation Corollary -/

section WangTSP

private lemma norm_sub_le_sqrt_dim {d : ℕ} (z₁ z₂ : EuclideanSpace ℝ (Fin d))
    (hz₁ : ∀ i : Fin d, z₁ i ∈ Set.Icc (0 : ℝ) 1)
    (hz₂ : ∀ i : Fin d, z₂ i ∈ Set.Icc (0 : ℝ) 1) :
    ‖z₁ - z₂‖ ≤ Real.sqrt (d : ℝ) := by
  have hsq : ‖z₁ - z₂‖ ^ 2 ≤ (d : ℝ) := by
    rw [EuclideanSpace.norm_sq_eq]
    simp only [PiLp.sub_apply, Real.norm_eq_abs, sq_abs]
    calc
      ∑ i : Fin d, (z₁ i - z₂ i) ^ 2 ≤ ∑ _ : Fin d, (1 : ℝ) := by
        refine Finset.sum_le_sum fun i _ ↦ ?_
        have h1 := hz₁ i
        have h2 := hz₂ i
        have habs : |z₁ i - z₂ i| ≤ 1 :=
          abs_le.mpr ⟨by linarith [h1.1, h2.2], by linarith [h1.2, h2.1]⟩
        simpa [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) habs 2
      _ = (d : ℝ) := by simp
  have h1 : 0 ≤ ‖z₁ - z₂‖ := norm_nonneg _
  have h2 : 0 ≤ Real.sqrt (d : ℝ) := Real.sqrt_nonneg _
  nlinarith [sq_nonneg (Real.sqrt (d : ℝ) - ‖z₁ - z₂‖), Real.sq_sqrt (Nat.cast_nonneg d), h1, h2]

private lemma norm_sub_le_adj_subcube {d : ℕ} (hd : 1 ≤ d)
    (z₁ z₂ : EuclideanSpace ℝ (Fin d))
    (hz₁ : ∀ i : Fin d, z₁ i ∈ Set.Icc (0 : ℝ) 1)
    (hz₂ : ∀ i : Fin d, z₂ i ∈ Set.Icc (0 : ℝ) 1)
    (b₁ b₂ : Fin d → Bool)
    (hmem₁ : ∀ i : Fin d, if b₁ i then 1 / 2 ≤ z₁ i else z₁ i ≤ 1 / 2)
    (hmem₂ : ∀ i : Fin d, if b₂ i then 1 / 2 ≤ z₂ i else z₂ i ≤ 1 / 2)
    (hadj : ∃ k₀ : Fin d, ∀ i : Fin d, i ≠ k₀ → b₁ i = b₂ i) :
    ‖z₁ - z₂‖ ≤ (1 / 2 : ℝ) * Real.sqrt ((d : ℝ) + 3) := by
  obtain ⟨k₀, hk₀⟩ := hadj
  have hsq : ‖z₁ - z₂‖ ^ 2 ≤ ((d : ℝ) + 3) / 4 := by
    rw [EuclideanSpace.norm_sq_eq]
    simp only [PiLp.sub_apply, Real.norm_eq_abs, sq_abs]
    have hsplit : ∑ i : Fin d, (z₁ i - z₂ i) ^ 2 =
        (z₁ k₀ - z₂ k₀) ^ 2 + ∑ i ∈ Finset.univ.erase k₀, (z₁ i - z₂ i) ^ 2 := by
      rw [← Finset.add_sum_erase Finset.univ (fun i ↦ (z₁ i - z₂ i) ^ 2) (Finset.mem_univ k₀)]
    rw [hsplit]
    have hk₀_le : (z₁ k₀ - z₂ k₀) ^ 2 ≤ 1 := by
      have h1 := hz₁ k₀
      have h2 := hz₂ k₀
      have habs : |z₁ k₀ - z₂ k₀| ≤ 1 :=
        abs_le.mpr ⟨by linarith [h1.1, h2.2], by linarith [h1.2, h2.1]⟩
      simpa [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) habs 2
    have hrest_le : ∑ i ∈ Finset.univ.erase k₀, (z₁ i - z₂ i) ^ 2 ≤ ((d : ℝ) - 1) / 4 := by
      calc
        ∑ i ∈ Finset.univ.erase k₀, (z₁ i - z₂ i) ^ 2 ≤
            ∑ _ ∈ Finset.univ.erase k₀, (1 / 4 : ℝ) := by
          refine Finset.sum_le_sum fun i hi ↦ ?_
          have hne : i ≠ k₀ := (Finset.mem_erase.mp hi).1
          have hb := hk₀ i hne
          have h1 := hz₁ i
          have h2 := hz₂ i
          have hm1 := hmem₁ i
          have hm2 := hmem₂ i
          rw [← hb] at hm2
          have habs : |z₁ i - z₂ i| ≤ 1 / 2 := by
            cases hbi : b₁ i
            · simp only [hbi, Bool.false_eq_true, ↓reduceIte] at hm1 hm2
              exact abs_le.mpr ⟨by linarith [h1.1], by linarith [h2.1]⟩
            · simp only [hbi, ↓reduceIte] at hm1 hm2
              exact abs_le.mpr ⟨by linarith [h2.2], by linarith [h1.2]⟩
          have hsq' := pow_le_pow_left₀ (abs_nonneg _) habs 2
          simpa [sq_abs] using hsq'.trans_eq (by norm_num)
        _ = ((d - 1 : ℕ) : ℝ) * (1 / 4 : ℝ) := by
          rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ k₀),
            Finset.card_fin, nsmul_eq_mul]
        _ = ((d : ℝ) - 1) / 4 := by
          rw [Nat.cast_sub hd, Nat.cast_one]; ring
    linarith
  have hrhs : ((1 / 2 : ℝ) * Real.sqrt ((d : ℝ) + 3)) ^ 2 = ((d : ℝ) + 3) / 4 := by
    rw [mul_pow, Real.sq_sqrt (by positivity)]
    ring
  have h1 : 0 ≤ ‖z₁ - z₂‖ := norm_nonneg _
  have h2 : 0 ≤ (1 / 2 : ℝ) * Real.sqrt ((d : ℝ) + 3) := by positivity
  nlinarith [sq_nonneg ((1 / 2 : ℝ) * Real.sqrt ((d : ℝ) + 3) - ‖z₁ - z₂‖), h1, h2]

private lemma jensen_sum_rpow_le {ι : Type*} (T : Finset ι) (hT : T.Nonempty)
    (n : ι → ℕ) {d N : ℕ} (hd : 3 ≤ d) (hsum : ∑ t ∈ T, n t = N) :
    ∑ t ∈ T, ((n t : ℝ) ^ (1 - 1 / (d : ℝ))) ≤
      (T.card : ℝ) ^ (1 / (d : ℝ)) * (N : ℝ) ^ (1 - 1 / (d : ℝ)) := by
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (by omega)
  let p : ℝ := 1 - 1 / (d : ℝ)
  have hp0 : 0 ≤ p := by
    dsimp [p]
    have : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast (by omega : 1 ≤ d)
    have : 1 / (d : ℝ) ≤ 1 := div_le_one_of_le₀ this hd_pos.le
    linarith
  have hp1 : p ≤ 1 := by
    dsimp [p]
    have : 0 ≤ 1 / (d : ℝ) := by positivity
    linarith
  have hr_pos : (0 : ℝ) < (T.card : ℝ) := Nat.cast_pos.mpr hT.card_pos
  have hconc := (Real.concaveOn_rpow hp0 hp1).le_map_sum
    (t := T) (w := fun _ ↦ (T.card : ℝ)⁻¹) (p := fun t ↦ (n t : ℝ))
    (fun _ _ ↦ by positivity)
    (by rw [Finset.sum_const, nsmul_eq_mul, mul_inv_cancel₀ hr_pos.ne'])
    (fun _ _ ↦ Nat.cast_nonneg _)
  simp only [smul_eq_mul, ← Finset.mul_sum] at hconc
  have hN_eq : ∑ t ∈ T, (n t : ℝ) = (N : ℝ) := by exact_mod_cast hsum
  rw [hN_eq] at hconc
  have hmul : ∑ t ∈ T, (n t : ℝ) ^ p ≤
      (T.card : ℝ) * ((T.card : ℝ)⁻¹ * (N : ℝ)) ^ p :=
    (inv_mul_le_iff₀ hr_pos).mp hconc
  refine hmul.trans_eq ?_
  rw [Real.mul_rpow (by positivity) (Nat.cast_nonneg _), Real.inv_rpow hr_pos.le,
    ← mul_assoc]
  congr 1
  calc
    (T.card : ℝ) * ((T.card : ℝ) ^ p)⁻¹ = (T.card : ℝ) ^ (1 : ℝ) * (T.card : ℝ) ^ (-p) := by
      rw [Real.rpow_one, Real.rpow_neg hr_pos.le]
    _ = (T.card : ℝ) ^ (1 - p) := by
      rw [← Real.rpow_add hr_pos, sub_eq_add_neg]
    _ = (T.card : ℝ) ^ (1 / (d : ℝ)) := by
      congr 1; dsimp [p]; ring

private lemma wangTSP_step_r_eq_two_pow {d r N : ℕ} (hd : 3 ≤ d) (hr : r = 2 ^ d) (hrN : r ≤ N) :
    Real.sqrt ((d : ℝ) + 3) * ((r : ℝ) ^ (1 / (d : ℝ)) * (N : ℝ) ^ (1 - 1 / (d : ℝ)) - (r : ℝ)) +
        ((r - 1 : ℕ) : ℝ) * ((1 / 2 : ℝ) * Real.sqrt ((d : ℝ) + 3)) ≤
      2 * Real.sqrt ((d : ℝ) + 3) * ((N : ℝ) ^ (1 - 1 / (d : ℝ)) - 1) := by
  subst hr
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (by omega)
  have hrpow2 : ((2 ^ d : ℕ) : ℝ) ^ (1 / (d : ℝ)) = 2 := by
    push_cast
    rw [← Real.rpow_natCast (2 : ℝ) d, ← Real.rpow_mul (by norm_num),
      mul_one_div_cancel hd_pos.ne', Real.rpow_one]
  have h2d_ge : (8 : ℝ) ≤ ((2 ^ d : ℕ) : ℝ) := by
    have : 2 ^ 3 ≤ 2 ^ d := Nat.pow_le_pow_right (by norm_num) hd
    exact_mod_cast this
  have hcast : ((2 ^ d - 1 : ℕ) : ℝ) = ((2 ^ d : ℕ) : ℝ) - 1 := by
    have : 1 ≤ 2 ^ d := Nat.one_le_two_pow
    rw [Nat.cast_sub this, Nat.cast_one]
  rw [hrpow2, hcast]
  have hdiff : 2 * Real.sqrt ((d : ℝ) + 3) * ((N : ℝ) ^ (1 - 1 / (d : ℝ)) - 1) -
      (Real.sqrt ((d : ℝ) + 3) * (2 * (N : ℝ) ^ (1 - 1 / (d : ℝ)) - ((2 ^ d : ℕ) : ℝ)) +
        (((2 ^ d : ℕ) : ℝ) - 1) * ((1 / 2 : ℝ) * Real.sqrt ((d : ℝ) + 3))) =
      Real.sqrt ((d : ℝ) + 3) * ((((2 ^ d : ℕ) : ℝ) - 3) / 2) := by ring
  have hnn : 0 ≤ Real.sqrt ((d : ℝ) + 3) * ((((2 ^ d : ℕ) : ℝ) - 3) / 2) := by
    refine mul_nonneg (Real.sqrt_nonneg _) (by linarith)
  linarith [hdiff, hnn]

private lemma wangTSP_step_r_lt_two_pow {d r N : ℕ} (hd : 3 ≤ d) (hr2 : 2 ≤ r)
    (hr_lt : r < 2 ^ d) (hrN : r ≤ N) :
    Real.sqrt ((d : ℝ) + 3) * ((r : ℝ) ^ (1 / (d : ℝ)) * (N : ℝ) ^ (1 - 1 / (d : ℝ)) - (r : ℝ)) +
        ((r - 1 : ℕ) : ℝ) * Real.sqrt (d : ℝ) ≤
      2 * Real.sqrt ((d : ℝ) + 3) * ((N : ℝ) ^ (1 - 1 / (d : ℝ)) - 1) := by
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (by omega)
  have hr_pos : (0 : ℝ) < (r : ℝ) := Nat.cast_pos.mpr (by omega)
  have hr2_le : (r : ℝ) ^ (1 / (d : ℝ)) ≤ 2 := by
    have hr_le : (r : ℝ) ≤ (2 : ℝ) ^ d := by exact_mod_cast hr_lt.le
    have hpow : ((r : ℝ) ^ (1 / (d : ℝ))) ^ d ≤ (2 : ℝ) ^ d := by
      rw [← Real.rpow_natCast _ d, ← Real.rpow_mul hr_pos.le, one_div_mul_cancel hd_pos.ne',
        Real.rpow_one]
      exact hr_le
    exact (pow_le_pow_iff_left₀ (Real.rpow_nonneg hr_pos.le _) (by norm_num)
      (by omega : d ≠ 0)).mp hpow
  have hp_nn : 0 ≤ 1 - 1 / (d : ℝ) := by
    have : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast (by omega : 1 ≤ d)
    have : 1 / (d : ℝ) ≤ 1 := div_le_one_of_le₀ this hd_pos.le
    linarith
  have hNr_pow : (r : ℝ) ^ (1 - 1 / (d : ℝ)) ≤ (N : ℝ) ^ (1 - 1 / (d : ℝ)) :=
    Real.rpow_le_rpow hr_pos.le (by exact_mod_cast hrN) hp_nn
  have hrr_pow : (r : ℝ) ^ (1 / (d : ℝ)) * (r : ℝ) ^ (1 - 1 / (d : ℝ)) = (r : ℝ) := by
    rw [← Real.rpow_add hr_pos, add_sub_cancel, Real.rpow_one]
  have hmain_part : (2 - (r : ℝ) ^ (1 / (d : ℝ))) * (r : ℝ) ^ (1 - 1 / (d : ℝ)) ≤
      (2 - (r : ℝ) ^ (1 / (d : ℝ))) * (N : ℝ) ^ (1 - 1 / (d : ℝ)) :=
    mul_le_mul_of_nonneg_left hNr_pow (sub_nonneg.mpr hr2_le)
  have hcomb : (r : ℝ) ^ (1 / (d : ℝ)) * (N : ℝ) ^ (1 - 1 / (d : ℝ)) - (r : ℝ) ≤
      2 * ((N : ℝ) ^ (1 - 1 / (d : ℝ)) - (r : ℝ) ^ (1 - 1 / (d : ℝ))) := by
    nlinarith [hmain_part, hrr_pow]
  have hineq := dyadic_subcube_rpow_ineq hd hr2 hr_lt.le
  have hcast : ((r - 1 : ℕ) : ℝ) = (r : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega), Nat.cast_one]
  rw [hcast]
  have h1 : Real.sqrt ((d : ℝ) + 3) *
      ((r : ℝ) ^ (1 / (d : ℝ)) * (N : ℝ) ^ (1 - 1 / (d : ℝ)) - (r : ℝ)) ≤
      2 * Real.sqrt ((d : ℝ) + 3) *
        ((N : ℝ) ^ (1 - 1 / (d : ℝ)) - (r : ℝ) ^ (1 - 1 / (d : ℝ))) := by
    nlinarith [Real.sqrt_nonneg ((d : ℝ) + 3), hcomb]
  linarith

/-- **Wang's traveling salesman bound in the unit cube `[0, 1]^d`.** For `d ≥ 3`, `N ≥ 1`, and
any `y : Fin N → EuclideanSpace ℝ (Fin d)` with coordinates in `[0, 1]`, there exists a
permutation `p : Equiv.Perm (Fin N)` with
`frameVariation y p ≤ 2 * √(d + 3) * (N ^ (1 - 1 / d) - 1)`. -/
theorem wangTSP_unitCube {d N : ℕ} (hd : 3 ≤ d) (hN : 1 ≤ N)
    (y : Fin N → EuclideanSpace ℝ (Fin d))
    (hy : ∀ (j : Fin N) (i : Fin d), y j i ∈ Set.Icc (0 : ℝ) 1) :
    ∃ p : Equiv.Perm (Fin N),
      frameVariation y p ≤ 2 * Real.sqrt ((d : ℝ) + 3) * ((N : ℝ) ^ (1 - 1 / (d : ℝ)) - 1) := by
  classical
  induction N using Nat.strong_induction_on with
  | ind N ih =>
    rcases eq_or_lt_of_le hN with rfl | hN2
    · refine ⟨1, ?_⟩
      simp [frameVariation_eq_zero_of_le_one]
    · by_cases hconst : ∀ j₁ j₂ : Fin N, y j₁ = y j₂
      · refine ⟨1, ?_⟩
        have hzero : frameVariation y 1 = 0 := by
          rw [frameVariation_def]
          refine Finset.sum_eq_zero fun k _ ↦ ?_
          rw [hconst ((1 : Equiv.Perm (Fin N)) ⟨k.val, by omega⟩)
            ((1 : Equiv.Perm (Fin N)) ⟨k.val + 1, by omega⟩), sub_self, norm_zero]
        rw [hzero]
        have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (by omega)
        have hp_nn : 0 ≤ 1 - 1 / (d : ℝ) := by
          have : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast (by omega : 1 ≤ d)
          have : 1 / (d : ℝ) ≤ 1 := div_le_one_of_le₀ this hd_pos.le
          linarith
        have hN_ge1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
        have hrpow_ge1 : (1 : ℝ) ≤ (N : ℝ) ^ (1 - 1 / (d : ℝ)) := Real.one_le_rpow hN_ge1 hp_nn
        exact mul_nonneg (by positivity) (sub_nonneg.mpr hrpow_ge1)
      · push Not at hconst
        obtain ⟨j₁, j₂, hj_ne⟩ := hconst
        have hcoord_ne : ∃ i₀ : Fin d, y j₁ i₀ ≠ y j₂ i₀ := by
          by_contra h
          push Not at h
          exact hj_ne (PiLp.ext h)
        obtain ⟨i₀, hi₀⟩ := hcoord_ne
        let FitsBox : ℕ → Prop := fun m ↦ ∃ a : Fin d → ℝ,
          ∀ (j : Fin N) (i : Fin d), a i ≤ y j i ∧ y j i ≤ a i + (2 : ℝ)⁻¹ ^ m
        have hFits0 : FitsBox 0 := ⟨fun _ ↦ 0, fun j i ↦ by
          simpa using hy j i⟩
        have hnot_all : ∃ m : ℕ, ¬ FitsBox m := by
          have hgap : 0 < |y j₁ i₀ - y j₂ i₀| := abs_pos.mpr (sub_ne_zero.mpr hi₀)
          obtain ⟨m₀, hm₀⟩ := exists_pow_lt_of_lt_one hgap (by norm_num : (2 : ℝ)⁻¹ < 1)
          refine ⟨m₀, fun ⟨a, ha⟩ ↦ ?_⟩
          have ha1 := ha j₁ i₀
          have ha2 := ha j₂ i₀
          have hdiff : |y j₁ i₀ - y j₂ i₀| ≤ (2 : ℝ)⁻¹ ^ m₀ :=
            abs_le.mpr ⟨by linarith [ha1.1, ha2.2], by linarith [ha1.2, ha2.1]⟩
          linarith
        let M' : ℕ := Nat.find hnot_all
        have hM'_spec : ¬ FitsBox M' := Nat.find_spec hnot_all
        have hM'_pos : 0 < M' := by
          by_contra h0
          have : M' = 0 := by omega
          rw [this] at hM'_spec
          exact hM'_spec hFits0
        let M : ℕ := M' - 1
        have hM_fits : FitsBox M := not_not.mp (Nat.find_min hnot_all (by omega : M < M'))
        have hM1_not : ¬ FitsBox (M + 1) := by
          simpa [M, Nat.sub_add_cancel hM'_pos] using hM'_spec
        obtain ⟨a, ha⟩ := hM_fits
        let L : ℝ := (2 : ℝ)⁻¹ ^ M
        have hL_pos : 0 < L := by positivity
        have hL_le1 : L ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
        let z : Fin N → EuclideanSpace ℝ (Fin d) := fun j ↦
          WithLp.toLp 2 (fun i ↦ (y j i - a i) / L)
        have hz_mem : ∀ (j : Fin N) (i : Fin d), z j i ∈ Set.Icc (0 : ℝ) 1 := fun j i ↦ by
          have hij := ha j i
          change a i ≤ y j i ∧ y j i ≤ a i + L at hij
          change (y j i - a i) / L ∈ Set.Icc (0 : ℝ) 1
          exact ⟨div_nonneg (by linarith [hij.1]) hL_pos.le,
            (div_le_one hL_pos).mpr (by linarith [hij.2])⟩
        have hz_dist : ∀ u v : Fin N, ‖y u - y v‖ = L * ‖z u - z v‖ := fun u v ↦ by
          have hvec : y u - y v = L • (z u - z v) := by
            ext i
            change y u i - y v i = L * ((y u i - a i) / L - (y v i - a i) / L)
            field_simp [hL_pos.ne']
            ring
          rw [hvec, norm_smul, Real.norm_eq_abs, abs_of_pos hL_pos]
        let cell : EuclideanSpace ℝ (Fin d) → (Fin d → Bool) := fun w i ↦ decide (1 / 2 ≤ w i)
        let γ := grayCodeEquiv d
        let bucket : Fin (2 ^ d) → Finset (Fin N) := fun t ↦
          Finset.univ.filter fun j ↦ cell (z j) = γ t
        have hbucket_lt : ∀ t : Fin (2 ^ d), (bucket t).card < N := fun t ↦ by
          by_contra hge
          have hle : (bucket t).card ≤ N := by
            simpa [Finset.card_fin] using Finset.card_le_univ (bucket t)
          have heq : (bucket t).card = N := by omega
          have huniv : bucket t = Finset.univ :=
            Finset.eq_univ_of_card _ (by simpa [Finset.card_fin] using heq)
          have hall : ∀ j : Fin N, cell (z j) = γ t := fun j ↦ by
            have hjmem : j ∈ bucket t := huniv ▸ Finset.mem_univ j
            exact (Finset.mem_filter.mp hjmem).2
          let a' : Fin d → ℝ := fun i ↦ if (γ t) i then a i + L / 2 else a i
          apply hM1_not
          refine ⟨a', fun j i ↦ ?_⟩
          have hci := congrFun (hall j) i
          have hpow1 : (2 : ℝ)⁻¹ ^ (M + 1) = L / 2 := by
            dsimp [L]; rw [pow_succ]; ring
          rw [hpow1]
          by_cases hbi : (γ t) i = true
          · simp only [a', hbi, ↓reduceIte]
            have hdec : (1 / 2 : ℝ) ≤ z j i := by
              have : decide (1 / 2 ≤ z j i) = true := hci.trans hbi
              exact decide_eq_true_eq.mp this
            change (1 / 2 : ℝ) ≤ (y j i - a i) / L at hdec
            have h1 : a i + L / 2 ≤ y j i := by
              have := (le_div_iff₀ hL_pos).mp hdec
              linarith
            have h2 : y j i ≤ a i + L / 2 + L / 2 := by
              have hhi := (ha j i).2
              change y j i ≤ a i + L at hhi
              linarith
            exact ⟨h1, h2⟩
          · have hbf : (γ t) i = false := Bool.eq_false_iff.mpr hbi
            simp only [a', hbf, Bool.false_eq_true, ↓reduceIte]
            have hdec : z j i < 1 / 2 := by
              have : decide (1 / 2 ≤ z j i) = false := hci.trans hbf
              exact not_le.mp (decide_eq_false_iff_not.mp this)
            change (y j i - a i) / L < 1 / 2 at hdec
            have h1 : a i ≤ y j i := (ha j i).1
            have h2 : y j i ≤ a i + L / 2 := by
              have := (div_lt_iff₀ hL_pos).mp hdec
              linarith
            exact ⟨h1, h2⟩
        have hsum_card : ∑ t : Fin (2 ^ d), (bucket t).card = N := by
          have := Finset.card_eq_sum_card_fiberwise (f := fun j : Fin N ↦ γ.symm (cell (z j)))
            (s := Finset.univ) (t := Finset.univ) (fun j _ ↦ Finset.mem_univ _)
          simpa only [Finset.card_fin, Equiv.symm_apply_eq] using this.symm
        let T : Finset (Fin (2 ^ d)) := Finset.univ.filter fun t ↦ (bucket t).Nonempty
        have hsum_T : ∑ t ∈ T, (bucket t).card = N := by
          have hsub : ∑ t ∈ T, (bucket t).card = ∑ t : Fin (2 ^ d), (bucket t).card := by
            refine Finset.sum_subset (Finset.filter_subset _ _) fun t _ ht ↦ ?_
            simp only [T, Finset.mem_filter, Finset.mem_univ, true_and,
              Finset.not_nonempty_iff_eq_empty] at ht
            simp [ht]
          exact hsub.trans hsum_card
        have hr2 : 2 ≤ T.card := by
          by_contra hlt1
          have hle1 : T.card ≤ 1 := by omega
          rcases Finset.card_le_one_iff_subset_singleton.mp hle1 with ⟨t₀, ht₀⟩
          have hleN : N ≤ (bucket t₀).card := by
            calc
              N = ∑ t ∈ T, (bucket t).card := hsum_T.symm
              _ ≤ ∑ t ∈ ({t₀} : Finset (Fin (2 ^ d))), (bucket t).card :=
                Finset.sum_le_sum_of_subset_of_nonneg ht₀ (fun _ _ _ ↦ Nat.zero_le _)
              _ = (bucket t₀).card := Finset.sum_singleton _ _
          exact (hbucket_lt t₀).not_ge hleN
        have hT_ne : T.Nonempty := Finset.card_pos.mp (by omega)
        let subcubeTour : ∀ t : Fin (2 ^ d), t ∈ T →
            { L : List (Fin N) // L ≠ [] ∧ L.Nodup ∧ L.length = (bucket t).card ∧
              (∀ j ∈ L, j ∈ bucket t) ∧
              listVariation (L.map z) ≤
                Real.sqrt ((d : ℝ) + 3) * (((bucket t).card : ℝ) ^ (1 - 1 / (d : ℝ)) - 1) } :=
          fun t ht ↦ by
            have ht_ne : (bucket t).Nonempty := (Finset.mem_filter.mp ht).2
            let nt : ℕ := (bucket t).card
            have hnt_pos : 1 ≤ nt := ht_ne.card_pos
            have hnt_lt : nt < N := hbucket_lt t
            let e : Fin nt ≃ (bucket t) := (bucket t).equivFin.symm
            let w : Fin nt → EuclideanSpace ℝ (Fin d) := fun u ↦
              WithLp.toLp 2 (fun i ↦ 2 * (z (e u).val i - if (γ t) i then (1 / 2 : ℝ) else 0))
            have hw_mem : ∀ (u : Fin nt) (i : Fin d), w u i ∈ Set.Icc (0 : ℝ) 1 := fun u i ↦ by
              have hu_mem : (e u).val ∈ bucket t := (e u).property
              have hcell : cell (z (e u).val) = γ t := (Finset.mem_filter.mp hu_mem).2
              have hci := congrFun hcell i
              have hzi := hz_mem (e u).val i
              change 2 * (z (e u).val i - if (γ t) i then (1 / 2 : ℝ) else 0) ∈ Set.Icc (0 : ℝ) 1
              by_cases hbi : (γ t) i = true
              · have hdec : 1 / 2 ≤ z (e u).val i := decide_eq_true_eq.mp (hci.trans hbi)
                simp only [hbi, ↓reduceIte]
                exact ⟨by linarith, by linarith [hzi.2]⟩
              · have hbf : (γ t) i = false := Bool.eq_false_iff.mpr hbi
                have hdec : z (e u).val i < 1 / 2 :=
                  not_le.mp (decide_eq_false_iff_not.mp (hci.trans hbf))
                simp only [hbf, Bool.false_eq_true, ↓reduceIte, sub_zero]
                exact ⟨by linarith [hzi.1], by linarith⟩
            have hih := ih nt hnt_lt hnt_pos w hw_mem
            let qt := Classical.choose hih
            have hqt : frameVariation w qt ≤
                2 * Real.sqrt ((d : ℝ) + 3) * ((nt : ℝ) ^ (1 - 1 / (d : ℝ)) - 1) :=
              Classical.choose_spec hih
            let Lt : List (Fin N) := List.ofFn fun u : Fin nt ↦ (e (qt u)).val
            have hLt_ne : Lt ≠ [] := by
              rw [← List.length_pos_iff_ne_nil, List.length_ofFn]
              exact hnt_pos
            have hLt_nodup : Lt.Nodup := by
              refine List.nodup_ofFn.mpr fun u₁ u₂ hu ↦ ?_
              exact qt.injective (e.injective (Subtype.ext hu))
            have hLt_len : Lt.length = nt := List.length_ofFn
            have hLt_mem : ∀ j ∈ Lt, j ∈ bucket t := fun j hj ↦ by
              obtain ⟨u, rfl⟩ := List.mem_ofFn.mp hj
              exact (e (qt u)).property
            have hLt_var : listVariation (Lt.map z) ≤
                Real.sqrt ((d : ℝ) + 3) * ((nt : ℝ) ^ (1 - 1 / (d : ℝ)) - 1) := by
              have hw_dist : ∀ u₁ u₂ : Fin nt,
                  ‖w u₁ - w u₂‖ = 2 * ‖z (e u₁).val - z (e u₂).val‖ := fun u₁ u₂ ↦ by
                have hvec : w u₁ - w u₂ = (2 : ℝ) • (z (e u₁).val - z (e u₂).val) := by
                  ext i
                  change 2 * (z (e u₁).val i - if (γ t) i then (1 / 2 : ℝ) else 0) -
                      2 * (z (e u₂).val i - if (γ t) i then (1 / 2 : ℝ) else 0) =
                    2 * (z (e u₁).val i - z (e u₂).val i)
                  ring
                rw [hvec, norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num)]
              have hvar_eq : frameVariation w qt = 2 * listVariation (Lt.map z) := by
                rw [frameVariation_def, listVariation_eq_sum, Finset.mul_sum]
                have hlen_eq : nt - 1 = (Lt.map z).length - 1 := by simp [hLt_len]
                refine Fintype.sum_equiv (Fin.castOrderIso hlen_eq).toEquiv _ _ fun k ↦ ?_
                have hk0 : Lt[k.val]'(by rw [hLt_len]; omega) = (e (qt ⟨k.val, by omega⟩)).val := by
                  simp [Lt]
                have hk1 : Lt[k.val + 1]'(by rw [hLt_len]; omega) =
                    (e (qt ⟨k.val + 1, by omega⟩)).val := by
                  simp [Lt]
                simp only [RelIso.coe_fn_toEquiv, Fin.castOrderIso_apply, Fin.val_cast,
                  List.getElem_map, hk0, hk1, hw_dist]
              linarith
            exact ⟨Lt, hLt_ne, hLt_nodup, hLt_len, hLt_mem, hLt_var⟩
        let Ts : List { t : Fin (2 ^ d) // t ∈ T } :=
          (List.finRange (2 ^ d)).filterMap fun t ↦ if ht : t ∈ T then some ⟨t, ht⟩ else none
        have hTs_map_val : Ts.map Subtype.val =
            (List.finRange (2 ^ d)).filter fun t ↦ t ∈ T := by
          have hgen : ∀ l : List (Fin (2 ^ d)),
              (l.filterMap fun t ↦ if ht : t ∈ T then some ⟨t, ht⟩ else none).map Subtype.val =
                l.filter fun t ↦ decide (t ∈ T) := by
            intro l
            induction l with
            | nil => simp
            | cons x xs ihl =>
              by_cases hx : x ∈ T <;> simp [hx, ihl]
          simpa using hgen (List.finRange (2 ^ d))
        have hTs_nodup_val : (Ts.map Subtype.val).Nodup := by
          rw [hTs_map_val]
          exact (List.nodup_finRange (2 ^ d)).filter _
        have hTs_nodup : Ts.Nodup := hTs_nodup_val.of_map Subtype.val
        have hTs_mem_iff : ∀ t : Fin (2 ^ d), (∃ ht : t ∈ T, ⟨t, ht⟩ ∈ Ts) ↔ t ∈ T := by
          intro t
          constructor
          · rintro ⟨ht, _⟩; exact ht
          · intro ht
            refine ⟨ht, List.mem_filterMap.mpr ⟨t, List.mem_finRange t, ?_⟩⟩
            simp [ht]
        have hTs_len : Ts.length = T.card := by
          rw [← List.length_map (f := Subtype.val), ← List.toFinset_card_of_nodup hTs_nodup_val]
          congr 1
          ext t
          simp [hTs_map_val]
        let Ls : List (List (Fin N)) := Ts.map fun s ↦ (subcubeTour s.val s.property).val
        let Lall : List (Fin N) := Ls.flatten
        have hLs_ne : ∀ L ∈ Ls, L ≠ [] := fun L hL ↦ by
          obtain ⟨s, _, rfl⟩ := List.mem_map.mp hL
          exact (subcubeTour s.val s.property).property.1
        have hLs_nodup_each : ∀ L ∈ Ls, L.Nodup := fun L hL ↦ by
          obtain ⟨s, _, rfl⟩ := List.mem_map.mp hL
          exact (subcubeTour s.val s.property).property.2.1
        have hLs_pairwise : Ls.Pairwise List.Disjoint := by
          rw [List.pairwise_map]
          refine hTs_nodup.imp ?_
          intro s₁ s₂ hne j hj₁ hj₂
          have hm1 := (subcubeTour s₁.val s₁.property).property.2.2.2.1 j hj₁
          have hm2 := (subcubeTour s₂.val s₂.property).property.2.2.2.1 j hj₂
          have hc1 : cell (z j) = γ s₁.val := (Finset.mem_filter.mp hm1).2
          have hc2 : cell (z j) = γ s₂.val := (Finset.mem_filter.mp hm2).2
          exact hne (Subtype.ext (γ.injective (hc1.symm.trans hc2)))
        have hLall_nodup : Lall.Nodup :=
          List.nodup_flatten.mpr ⟨hLs_nodup_each, hLs_pairwise⟩
        have hsum_Ts_eq : ∀ {M : Type} [AddCommMonoid M] (f : Fin (2 ^ d) → M),
            (Ts.map fun s ↦ f s.val).sum = ∑ t ∈ T, f t := fun f ↦ by
          rw [← List.sum_toFinset _ hTs_nodup]
          symm
          refine Finset.sum_bij (fun t ht ↦ ⟨t, ht⟩) (fun t ht ↦ ?_)
            (fun _ _ _ _ h ↦ congrArg Subtype.val h)
            (fun s _ ↦ ⟨s.val, s.property, rfl⟩) (fun _ _ ↦ rfl)
          simp only [List.mem_toFinset]
          exact ((hTs_mem_iff t).mpr ht).2
        have hLall_len : Lall.length = N := by
          calc
            Lall.length = (Ls.map List.length).sum := List.length_flatten
            _ = (Ts.map fun s ↦ (subcubeTour s.val s.property).val.length).sum := by
                  simp [Ls, Function.comp_def]
            _ = (Ts.map fun s ↦ (bucket s.val).card).sum := by
                  congr 1
                  refine List.map_congr_left fun s _ ↦ (subcubeTour s.val s.property).property.2.2.1
            _ = ∑ t ∈ T, (bucket t).card := hsum_Ts_eq (fun t ↦ (bucket t).card)
            _ = N := hsum_T
        let p : Equiv.Perm (Fin N) := listToPerm Lall hLall_nodup hLall_len
        have hvar_z_eq : frameVariation z p = listVariation (Ls.map (List.map z)).flatten := by
          rw [frameVariation_listToPerm z Lall hLall_nodup hLall_len]
          simp [Lall, List.map_flatten]
        have hLs_map_ne : ∀ M ∈ Ls.map (List.map z), M ≠ [] := fun M hM ↦ by
          obtain ⟨L, hL, rfl⟩ := List.mem_map.mp hM
          simp [hLs_ne L hL]
        have hinternal_sum :
            ((Ls.map (List.map z)).map listVariation).sum ≤
              Real.sqrt ((d : ℝ) + 3) *
                (∑ t ∈ T, ((bucket t).card : ℝ) ^ (1 - 1 / (d : ℝ)) - (T.card : ℝ)) := by
          let gvar : Fin (2 ^ d) → ℝ := fun t ↦
            if ht : t ∈ T then listVariation ((subcubeTour t ht).val.map z) else 0
          have hsum_term : ((Ls.map (List.map z)).map listVariation).sum = ∑ t ∈ T, gvar t := by
            have h1 : ((Ls.map (List.map z)).map listVariation).sum =
                (Ts.map fun s ↦ gvar s.val).sum := by
              simp only [Ls, List.map_map, Function.comp_def, gvar]
              congr 1
              refine List.map_congr_left fun s _ ↦ ?_
              simp [s.property]
            exact h1.trans (hsum_Ts_eq gvar)
          have hbound_fin : ∑ t ∈ T, gvar t ≤
              ∑ t ∈ T, Real.sqrt ((d : ℝ) + 3) *
                (((bucket t).card : ℝ) ^ (1 - 1 / (d : ℝ)) - 1) := by
            refine Finset.sum_le_sum fun t ht ↦ ?_
            simp only [gvar, ht, ↓reduceDIte]
            exact (subcubeTour t ht).property.2.2.2.2
          have hrhs_eq : ∑ t ∈ T, Real.sqrt ((d : ℝ) + 3) *
                (((bucket t).card : ℝ) ^ (1 - 1 / (d : ℝ)) - 1) =
              Real.sqrt ((d : ℝ) + 3) *
                (∑ t ∈ T, ((bucket t).card : ℝ) ^ (1 - 1 / (d : ℝ)) - (T.card : ℝ)) := by
            rw [← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, mul_one]
          exact hsum_term.trans_le (hbound_fin.trans_eq hrhs_eq)
        have hjensen := jensen_sum_rpow_le T hT_ne (fun t ↦ (bucket t).card) hd hsum_T
        have hT_le : T.card ≤ 2 ^ d := by
          simpa [Finset.card_fin] using Finset.card_le_univ T
        have hT_le_N : T.card ≤ N := by
          calc
            T.card = ∑ _ ∈ T, 1 := by simp
            _ ≤ ∑ t ∈ T, (bucket t).card := Finset.sum_le_sum fun t ht ↦
              (Finset.mem_filter.mp ht).2.card_pos
            _ = N := hsum_T
        have hvar_z_le : frameVariation z p ≤
            2 * Real.sqrt ((d : ℝ) + 3) * ((N : ℝ) ^ (1 - 1 / (d : ℝ)) - 1) := by
          rw [hvar_z_eq]
          by_cases hfull : T.card = 2 ^ d
          · have hT_univ : T = Finset.univ :=
              Finset.eq_univ_of_card _ (by simpa [Finset.card_fin] using hfull)
            have hTs_val_full : Ts.map Subtype.val = List.finRange (2 ^ d) := by
              rw [hTs_map_val]
              simp [hT_univ]
            have hlen_full : (Ls.map (List.map z)).length = 2 ^ d := by
              simp [Ls, hTs_len, hfull]
            have hadj : ∀ i : ℕ, ∀ hi : i + 1 < (Ls.map (List.map z)).length,
                ‖((Ls.map (List.map z))[i]'(Nat.lt_of_succ_lt hi)).getLast
                      (hLs_map_ne _ (List.getElem_mem _)) -
                    ((Ls.map (List.map z))[i + 1]'hi).head
                      (hLs_map_ne _ (List.getElem_mem _))‖ ≤
                  (1 / 2 : ℝ) * Real.sqrt ((d : ℝ) + 3) := fun i hi ↦ by
              have hi2d : i + 1 < 2 ^ d := by simpa [hlen_full] using hi
              have hi_Ts : i + 1 < Ts.length := by simpa [Ls] using hi
              let s₁ := Ts[i]'(Nat.lt_of_succ_lt hi_Ts)
              let s₂ := Ts[i + 1]'hi_Ts
              have hs1_val : s₁.val = ⟨i, Nat.lt_of_succ_lt hi2d⟩ := by
                have hopt := congrArg (fun l : List (Fin (2 ^ d)) ↦ l[i]?) hTs_val_full
                have hi_map : i < (Ts.map Subtype.val).length := by
                  simp [Nat.lt_of_succ_lt hi_Ts]
                have hi_fr : i < (List.finRange (2 ^ d)).length := by
                  simp [Nat.lt_of_succ_lt hi2d]
                rw [List.getElem?_eq_getElem hi_map, List.getElem?_eq_getElem hi_fr] at hopt
                simpa [s₁] using hopt
              have hs2_val : s₂.val = ⟨i + 1, hi2d⟩ := by
                have hopt := congrArg (fun l : List (Fin (2 ^ d)) ↦ l[i + 1]?) hTs_val_full
                have hi_map : i + 1 < (Ts.map Subtype.val).length := by simp [hi_Ts]
                have hi_fr : i + 1 < (List.finRange (2 ^ d)).length := by simp [hi2d]
                rw [List.getElem?_eq_getElem hi_map, List.getElem?_eq_getElem hi_fr] at hopt
                simpa [s₂] using hopt
              let L₁ := (subcubeTour s₁.val s₁.property).val
              let L₂ := (subcubeTour s₂.val s₂.property).val
              have hL1_ne : L₁ ≠ [] := (subcubeTour s₁.val s₁.property).property.1
              have hL2_ne : L₂ ≠ [] := (subcubeTour s₂.val s₂.property).property.1
              let a₁ : Fin N := L₁.getLast hL1_ne
              let a₂ : Fin N := L₂.head hL2_ne
              have ha1_mem : a₁ ∈ bucket s₁.val :=
                (subcubeTour s₁.val s₁.property).property.2.2.2.1 a₁ (List.getLast_mem hL1_ne)
              have ha2_mem : a₂ ∈ bucket s₂.val :=
                (subcubeTour s₂.val s₂.property).property.2.2.2.1 a₂ (List.head_mem hL2_ne)
              have hc1 : cell (z a₁) = γ ⟨i, Nat.lt_of_succ_lt hi2d⟩ := by
                rw [← hs1_val]; exact (Finset.mem_filter.mp ha1_mem).2
              have hc2 : cell (z a₂) = γ ⟨i + 1, hi2d⟩ := by
                rw [← hs2_val]; exact (Finset.mem_filter.mp ha2_mem).2
              have hmem1 : ∀ j : Fin d,
                  if γ ⟨i, Nat.lt_of_succ_lt hi2d⟩ j then 1 / 2 ≤ z a₁ j else z a₁ j ≤ 1 / 2 := by
                intro j
                have hcj := congrFun hc1 j
                by_cases hb : γ ⟨i, Nat.lt_of_succ_lt hi2d⟩ j = true
                · simp only [hb, ↓reduceIte]
                  exact decide_eq_true_eq.mp (hcj.trans hb)
                · have hbf := Bool.eq_false_iff.mpr hb
                  simp only [hbf, Bool.false_eq_true, ↓reduceIte]
                  exact (not_le.mp (decide_eq_false_iff_not.mp (hcj.trans hbf))).le
              have hmem2 : ∀ j : Fin d,
                  if γ ⟨i + 1, hi2d⟩ j then 1 / 2 ≤ z a₂ j else z a₂ j ≤ 1 / 2 := by
                intro j
                have hcj := congrFun hc2 j
                by_cases hb : γ ⟨i + 1, hi2d⟩ j = true
                · simp only [hb, ↓reduceIte]
                  exact decide_eq_true_eq.mp (hcj.trans hb)
                · have hbf := Bool.eq_false_iff.mpr hb
                  simp only [hbf, Bool.false_eq_true, ↓reduceIte]
                  exact (not_le.mp (decide_eq_false_iff_not.mp (hcj.trans hbf))).le
              have hlast_eq : ((Ls.map (List.map z))[i]'(Nat.lt_of_succ_lt hi)).getLast
                    (hLs_map_ne _ (List.getElem_mem _)) = z a₁ := by
                simp only [List.getElem_map, Ls, s₁, L₁, a₁, List.getLast_map]
              have hhead_eq : ((Ls.map (List.map z))[i + 1]'hi).head
                    (hLs_map_ne _ (List.getElem_mem _)) = z a₂ := by
                simp only [List.getElem_map, Ls, s₂, L₂, a₂, List.head_map]
              rw [hlast_eq, hhead_eq]
              exact norm_sub_le_adj_subcube (by omega : 1 ≤ d) (z a₁) (z a₂)
                (hz_mem a₁) (hz_mem a₂) (γ ⟨i, Nat.lt_of_succ_lt hi2d⟩) (γ ⟨i + 1, hi2d⟩)
                hmem1 hmem2 (grayCodeEquiv_adj hi2d)
            have hflat_le := listVariation_flatten_le ((1 / 2 : ℝ) * Real.sqrt ((d : ℝ) + 3))
              (by positivity) (Ls.map (List.map z)) hLs_map_ne hadj
            rw [hlen_full, ← hfull] at hflat_le
            have hstep := wangTSP_step_r_eq_two_pow hd hfull hT_le_N
            have h1 : ((Ls.map (List.map z)).map listVariation).sum ≤
                Real.sqrt ((d : ℝ) + 3) *
                  ((T.card : ℝ) ^ (1 / (d : ℝ)) * (N : ℝ) ^ (1 - 1 / (d : ℝ)) - (T.card : ℝ)) := by
              nlinarith [Real.sqrt_nonneg ((d : ℝ) + 3), hinternal_sum, hjensen]
            linarith
          · have hT_lt : T.card < 2 ^ d := lt_of_le_of_ne hT_le hfull
            have hadj : ∀ i : ℕ, ∀ hi : i + 1 < (Ls.map (List.map z)).length,
                ‖((Ls.map (List.map z))[i]'(Nat.lt_of_succ_lt hi)).getLast
                      (hLs_map_ne _ (List.getElem_mem _)) -
                    ((Ls.map (List.map z))[i + 1]'hi).head
                      (hLs_map_ne _ (List.getElem_mem _))‖ ≤
                  Real.sqrt (d : ℝ) := fun i hi ↦ by
              have hi_Ts : i + 1 < Ts.length := by simpa [Ls] using hi
              let s₁ := Ts[i]'(Nat.lt_of_succ_lt hi_Ts)
              let s₂ := Ts[i + 1]'hi_Ts
              let L₁ := (subcubeTour s₁.val s₁.property).val
              let L₂ := (subcubeTour s₂.val s₂.property).val
              have hL1_ne : L₁ ≠ [] := (subcubeTour s₁.val s₁.property).property.1
              have hL2_ne : L₂ ≠ [] := (subcubeTour s₂.val s₂.property).property.1
              have hlast_eq : ((Ls.map (List.map z))[i]'(Nat.lt_of_succ_lt hi)).getLast
                    (hLs_map_ne _ (List.getElem_mem _)) = z (L₁.getLast hL1_ne) := by
                simp only [List.getElem_map, Ls, s₁, L₁, List.getLast_map]
              have hhead_eq : ((Ls.map (List.map z))[i + 1]'hi).head
                    (hLs_map_ne _ (List.getElem_mem _)) = z (L₂.head hL2_ne) := by
                simp only [List.getElem_map, Ls, s₂, L₂, List.head_map]
              rw [hlast_eq, hhead_eq]
              exact norm_sub_le_sqrt_dim (z (L₁.getLast hL1_ne)) (z (L₂.head hL2_ne))
                (hz_mem _) (hz_mem _)
            have hflat_le := listVariation_flatten_le (Real.sqrt (d : ℝ)) (Real.sqrt_nonneg _)
              (Ls.map (List.map z)) hLs_map_ne hadj
            have hlen_Ls : (Ls.map (List.map z)).length = T.card := by
              simp [Ls, hTs_len]
            rw [hlen_Ls] at hflat_le
            have hstep := wangTSP_step_r_lt_two_pow hd hr2 hT_lt hT_le_N
            have h1 : ((Ls.map (List.map z)).map listVariation).sum ≤
                Real.sqrt ((d : ℝ) + 3) *
                  ((T.card : ℝ) ^ (1 / (d : ℝ)) * (N : ℝ) ^ (1 - 1 / (d : ℝ)) - (T.card : ℝ)) := by
              nlinarith [Real.sqrt_nonneg ((d : ℝ) + 3), hinternal_sum, hjensen]
            linarith
        refine ⟨p, ?_⟩
        have hvar_y_eq : frameVariation y p = L * frameVariation z p := by
          rw [frameVariation_def, frameVariation_def, Finset.mul_sum]
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          exact hz_dist _ _
        have hvar_y_le : frameVariation y p ≤ frameVariation z p := by
          rw [hvar_y_eq]
          exact mul_le_of_le_one_left (frameVariation_nonneg z p) hL_le1
        exact hvar_y_le.trans hvar_z_le

/-- **Wang's traveling salesman bound in `[-1/2, 1/2]^d`.** For `d ≥ 3`, `N ≥ 1`, and any
`y : Fin N → EuclideanSpace ℝ (Fin d)` with coordinates in `[-1/2, 1/2]`, there exists a
permutation `p : Equiv.Perm (Fin N)` with
`frameVariation y p ≤ 2 * √(d + 3) * (N ^ (1 - 1 / d) - 1)`. -/
theorem wangTSP_centeredCube {d N : ℕ} (hd : 3 ≤ d) (hN : 1 ≤ N)
    (y : Fin N → EuclideanSpace ℝ (Fin d))
    (hy : ∀ (j : Fin N) (i : Fin d), y j i ∈ Set.Icc (-1 / 2 : ℝ) (1 / 2)) :
    ∃ p : Equiv.Perm (Fin N),
      frameVariation y p ≤ 2 * Real.sqrt ((d : ℝ) + 3) * ((N : ℝ) ^ (1 - 1 / (d : ℝ)) - 1) := by
  let shift : EuclideanSpace ℝ (Fin d) := WithLp.toLp 2 (fun _ : Fin d ↦ (1 / 2 : ℝ))
  let y' : Fin N → EuclideanSpace ℝ (Fin d) := fun j ↦ y j + shift
  have hy' : ∀ (j : Fin N) (i : Fin d), y' j i ∈ Set.Icc (0 : ℝ) 1 := fun j i ↦ by
    have hij := hy j i
    change y j i + 1 / 2 ∈ Set.Icc (0 : ℝ) 1
    exact ⟨by linarith [hij.1], by linarith [hij.2]⟩
  obtain ⟨p, hp⟩ := wangTSP_unitCube hd hN y' hy'
  refine ⟨p, ?_⟩
  have heq : frameVariation y p = frameVariation y' p := by
    rw [frameVariation_def, frameVariation_def]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hsub : y (p ⟨k.val, by omega⟩) - y (p ⟨k.val + 1, by omega⟩) =
        y' (p ⟨k.val, by omega⟩) - y' (p ⟨k.val + 1, by omega⟩) := by
      ext i
      change y (p ⟨k.val, by omega⟩) i - y (p ⟨k.val + 1, by omega⟩) i =
        (y (p ⟨k.val, by omega⟩) i + 1 / 2) - (y (p ⟨k.val + 1, by omega⟩) i + 1 / 2)
      ring
    rw [hsub]
  rwa [heq]

/-- **Benedetto--Oktay--Tangboondouangjit frame variation bound.** For every `d ≥ 3`, `N ≥ 1`, and
unit-norm family `F : Fin N → EuclideanSpace ℝ (Fin d)`, there exists a permutation
`p : Equiv.Perm (Fin N)` such that
`frameVariation F p ≤ 4 * √(d + 3) * N ^ (1 - 1 / d) - 4 * √(d + 3)`. -/
theorem bot_frameVariation_exists {d N : ℕ} (hd : 3 ≤ d) (hN : 1 ≤ N)
    (F : Fin N → EuclideanSpace ℝ (Fin d)) (hunit : ∀ j : Fin N, ‖F j‖ = 1) :
    ∃ p : Equiv.Perm (Fin N),
      frameVariation F p ≤
        4 * Real.sqrt ((d : ℝ) + 3) * (N : ℝ) ^ (1 - 1 / (d : ℝ)) -
          4 * Real.sqrt ((d : ℝ) + 3) := by
  let y : Fin N → EuclideanSpace ℝ (Fin d) := fun j ↦ (1 / 2 : ℝ) • F j
  have hy : ∀ (j : Fin N) (i : Fin d), y j i ∈ Set.Icc (-1 / 2 : ℝ) (1 / 2) := fun j i ↦ by
    have hcoord : |F j i| ≤ ‖F j‖ := PiLp.norm_apply_le (F j) i
    rw [hunit j] at hcoord
    have hbd := abs_le.mp hcoord
    change (1 / 2 : ℝ) * F j i ∈ Set.Icc (-1 / 2 : ℝ) (1 / 2)
    exact ⟨by linarith [hbd.1], by linarith [hbd.2]⟩
  obtain ⟨p, hp⟩ := wangTSP_centeredCube hd hN y hy
  refine ⟨p, ?_⟩
  have hvar : frameVariation F p = 2 * frameVariation y p := by
    rw [frameVariation_def, frameVariation_def, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hvec : y (p ⟨k.val, by omega⟩) - y (p ⟨k.val + 1, by omega⟩) =
        (1 / 2 : ℝ) • (F (p ⟨k.val, by omega⟩) - F (p ⟨k.val + 1, by omega⟩)) := by
      dsimp [y]
      rw [smul_sub]
    rw [hvec, norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num)]
    ring
  linarith

/-- **Suboptimal first-order $\Sigma\Delta$ error bound.** For a unit-norm tight frame
`F : Fin N → EuclideanSpace ℝ (Fin d)` (`d ≥ 3`) and a permutation `p` satisfying
`frameVariation F p ≤ 4 * √(d + 3) * N ^ (1 - 1 / d) - 4 * √(d + 3)`, every `x` with
`‖x‖ ≤ (K - 1 / 2) * δ` satisfies
`‖x - sigmaDeltaApprox F p Q x‖ ≤`
`(δ * d / (2 * N)) * (4 * √(d + 3) * N ^ (1 - 1 / d) - 4 * √(d + 3) + 1)`.
-/
theorem sigmaDeltaApprox_subopt_error_le {d N K : ℕ} (hd : 3 ≤ d) {A δ : ℝ}
    {F : Fin N → EuclideanSpace ℝ (Fin d)} (hF : IsTight ℝ A F)
    (hunit : ∀ i : Fin N, ‖F i‖ = 1) (hδ : 0 < δ) {Q : ℝ → ℝ} (hQ : IsMidriseQuantizer K δ Q)
    (p : Equiv.Perm (Fin N))
    (hp : frameVariation F p ≤
      4 * Real.sqrt ((d : ℝ) + 3) * (N : ℝ) ^ (1 - 1 / (d : ℝ)) - 4 * Real.sqrt ((d : ℝ) + 3))
    {x : EuclideanSpace ℝ (Fin d)} (hx : ‖x‖ ≤ ((K : ℝ) - 1 / 2) * δ) :
    ‖x - sigmaDeltaApprox F p Q x‖ ≤
      (δ * (d : ℝ) / (2 * (N : ℝ))) *
        (4 * Real.sqrt ((d : ℝ) + 3) * (N : ℝ) ^ (1 - 1 / (d : ℝ)) -
          4 * Real.sqrt ((d : ℝ) + 3) + 1) := by
  have hd_fr : 0 < finrank ℝ (EuclideanSpace ℝ (Fin d)) := by
    simpa [finrank_euclideanSpace_fin] using (by omega : 0 < d)
  have herr := sigmaDeltaApprox_error_le hF hunit hd_fr hδ hQ p hx
  rw [finrank_euclideanSpace_fin] at herr
  refine herr.trans ?_
  refine mul_le_mul_of_nonneg_left (by linarith) (by positivity)

end WangTSP

end PaperLib.InformationTheory

