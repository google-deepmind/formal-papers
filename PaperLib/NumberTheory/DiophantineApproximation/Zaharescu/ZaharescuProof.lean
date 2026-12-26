/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.NumberTheory.Analytic.FareyArcs.Defs
public import PaperLib.NumberTheory.DiophantineApproximation.Zaharescu.BurgessMoments

import PaperLib.NumberTheory.DiophantineApproximation.Zaharescu.Lemma1
import PaperLib.NumberTheory.DiophantineApproximation.Zaharescu.Lemma34
import Mathlib.NumberTheory.Real.Irrational

/-!
# Zaharescu's uniform approximation theorem

Combine the coprime form of Lemma 1 with Lemmas 3 and 4 to obtain the exponent
`4/7 - ε`. The finite-field bound is supplied by the final theorem in the parent module.
-/

public section

open Real

namespace Zaharescu

private lemma distInt_int_mul_le (k : ℤ) (x : ℝ) : distInt ((k : ℝ) * x) ≤
    |(k : ℝ)| * distInt x := by
  calc
    distInt ((k : ℝ) * x) ≤ |(k : ℝ) * x - ((k * round x : ℤ) : ℝ)| := distInt_le_abs_sub_int _ _
    _ = |(k : ℝ) * (x - (round x : ℝ))| := by push_cast; ring_nf
    _ = |(k : ℝ)| * distInt x := by rw [distInt_def, abs_mul]

/-- Elementary continued-fraction convergent finder for irrational `ξ`:
for any irrational `ξ : ℝ` and `X ≥ 1`, there exist coprime `1 ≤ k₁ ≤ X < k₂` with
`distInt (k₁ * ξ) ≤ 1 / k₂` and `distInt (k₂ * ξ) ≤ 1 / k₂`. -/
private lemma exists_convergent_pair_of_irrational {ξ : ℝ} (hξ : Irrational ξ)
    {X : ℝ} (hX : 1 ≤ X) :
    ∃ (k₁ k₂ : ℕ), 1 ≤ k₁ ∧ (k₁ : ℝ) ≤ X ∧ X < (k₂ : ℝ) ∧ Nat.Coprime k₁ k₂ ∧
      distInt ((k₁ : ℝ) * ξ) ≤ 1 / (k₂ : ℝ) ∧ distInt ((k₂ : ℝ) * ξ) ≤ 1 / (k₂ : ℝ) := by
  -- Strong induction on the fuel `M = 2 * ⌊X⌋ + 2 - (q_cur + q_prev)`
  suffices hstep : ∀ (M : ℕ) (p_prev p_cur : ℤ) (q_prev q_cur : ℕ) (r : ℝ),
      1 ≤ q_cur → (q_cur : ℝ) ≤ X → q_prev ≤ q_cur →
      0 < r → r < 1 →
      (p_cur * (q_prev : ℤ) - p_prev * (q_cur : ℤ)) ^ 2 = 1 →
      ξ * ((q_cur : ℝ) + r * (q_prev : ℝ)) = (p_cur : ℝ) + r * (p_prev : ℝ) →
      2 * Nat.floor X + 2 - (q_cur + q_prev) ≤ M →
      ∃ (k₁ k₂ : ℕ), 1 ≤ k₁ ∧ (k₁ : ℝ) ≤ X ∧ X < (k₂ : ℝ) ∧ Nat.Coprime k₁ k₂ ∧
        distInt ((k₁ : ℝ) * ξ) ≤ 1 / (k₂ : ℝ) ∧ distInt ((k₂ : ℝ) * ξ) ≤ 1 / (k₂ : ℝ) by
    let p₀ : ℤ := ⌊ξ⌋
    let r₀ : ℝ := ξ - (p₀ : ℝ)
    have hr₀_ge : 0 ≤ r₀ := sub_nonneg.mpr (Int.floor_le ξ)
    have hr₀_lt : r₀ < 1 := sub_lt_iff_lt_add'.mpr (Int.lt_floor_add_one ξ)
    have hr₀_pos : 0 < r₀ := by
      rcases lt_or_eq_of_le hr₀_ge with h | h
      · exact h
      · exfalso
        have hrat : ξ = ((p₀ : ℚ) : ℝ) := by
          have : ξ = (p₀ : ℝ) := by linarith
          simpa using this
        exact hξ ⟨(p₀ : ℚ), hrat.symm⟩
    exact hstep (2 * Nat.floor X + 2) 1 p₀ 0 1 r₀ le_rfl (by simpa using hX) (by omega)
      hr₀_pos hr₀_lt (by norm_num) (by dsimp only [r₀]; ring) (by omega)
  intro M
  induction M with
  | zero =>
    intro p_prev p_cur q_prev q_cur r hq_cur hq_leX hq_prev _ _ _ _ hfuel
    have h1 : q_cur ≤ Nat.floor X := Nat.le_floor hq_leX
    omega
  | succ M ih =>
    intro p_prev p_cur q_prev q_cur r hq_cur hq_leX hq_prev hr_pos hr_lt hdet hid hfuel
    let a : ℕ := Nat.floor (1 / r)
    have h1r_gt1 : 1 < 1 / r := (one_lt_div hr_pos).mpr hr_lt
    have ha_ge1 : 1 ≤ a := Nat.le_floor (by simpa using h1r_gt1.le)
    let r' : ℝ := 1 / r - (a : ℝ)
    have hr'_ge : 0 ≤ r' := sub_nonneg.mpr (Nat.floor_le (by positivity))
    have hr'_lt : r' < 1 := sub_lt_iff_lt_add'.mpr (Nat.lt_floor_add_one (1 / r))
    let p_next : ℤ := (a : ℤ) * p_cur + p_prev
    let q_next : ℕ := a * q_cur + q_prev
    have hq_next_ge : q_cur ≤ q_next := by
      dsimp only [q_next]; nlinarith
    have hq_next_ge1 : 1 ≤ q_next := le_trans hq_cur hq_next_ge
    have hdet' : (p_next * (q_cur : ℤ) - p_cur * (q_next : ℤ)) ^ 2 = 1 := by
      have hsub : p_next * (q_cur : ℤ) - p_cur * (q_next : ℤ) =
          -(p_cur * (q_prev : ℤ) - p_prev * (q_cur : ℤ)) := by
        dsimp only [p_next, q_next]; push_cast; ring
      rw [hsub, neg_sq]; exact hdet
    have hid' : ξ * ((q_next : ℝ) + r' * (q_cur : ℝ)) = (p_next : ℝ) + r' * (p_cur : ℝ) := by
      have hmul := congrArg (fun t => t * (1 / r)) hid
      have h1r : (1 / r) = (a : ℝ) + r' := by dsimp only [r']; ring
      have hr_ne : r ≠ 0 := hr_pos.ne'
      have hL : ξ * ((q_cur : ℝ) + r * (q_prev : ℝ)) * (1 / r) =
          ξ * ((q_next : ℝ) + r' * (q_cur : ℝ)) := by
        dsimp only [q_next]; push_cast
        calc
          ξ * ((q_cur : ℝ) + r * (q_prev : ℝ)) * (1 / r)
            = ξ * ((q_cur : ℝ) * (1 / r) + (q_prev : ℝ)) := by field_simp [hr_ne]
          _ = ξ * ((q_cur : ℝ) * ((a : ℝ) + r') + (q_prev : ℝ)) := by rw [h1r]
          _ = ξ * ((a : ℝ) * (q_cur : ℝ) + (q_prev : ℝ) + r' * (q_cur : ℝ)) := by ring
      have hR : ((p_cur : ℝ) + r * (p_prev : ℝ)) * (1 / r) =
          (p_next : ℝ) + r' * (p_cur : ℝ) := by
        dsimp only [p_next]; push_cast
        calc
          ((p_cur : ℝ) + r * (p_prev : ℝ)) * (1 / r)
            = (p_cur : ℝ) * (1 / r) + (p_prev : ℝ) := by field_simp [hr_ne]
          _ = (p_cur : ℝ) * ((a : ℝ) + r') + (p_prev : ℝ) := by rw [h1r]
          _ = (a : ℝ) * (p_cur : ℝ) + (p_prev : ℝ) + r' * (p_cur : ℝ) := by ring
      linarith
    have hr'_pos : 0 < r' := by
      rcases lt_or_eq_of_le hr'_ge with h | h
      · exact h
      · exfalso
        have hq_ne : (q_next : ℝ) ≠ 0 := by exact_mod_cast (by omega : q_next ≠ 0)
        have hrat : ((((p_next : ℚ) / (q_next : ℚ)) : ℚ) : ℝ) = ξ := by
          have h1 : ξ * (q_next : ℝ) = (p_next : ℝ) := by
            rw [← h, zero_mul, add_zero, zero_mul, add_zero] at hid'; exact hid'
          push_cast
          exact (eq_div_of_mul_eq hq_ne h1).symm
        exact hξ ⟨(p_next : ℚ) / (q_next : ℚ), hrat⟩
    by_cases hgtX : X < (q_next : ℝ)
    · -- Found the consecutive convergent pair (q_cur, q_next)!
      have hcop : Nat.Coprime q_cur q_next := by
        have hbez : IsCoprime (q_cur : ℤ) (q_next : ℤ) := by
          have hpm : p_next * (q_cur : ℤ) - p_cur * (q_next : ℤ) = 1 ∨
              p_next * (q_cur : ℤ) - p_cur * (q_next : ℤ) = -1 := sq_eq_one_iff.mp hdet'
          rcases hpm with h1 | h1
          · exact ⟨p_next, -p_cur, by linarith⟩
          · exact ⟨-p_next, p_cur, by linarith⟩
        rw [Int.isCoprime_iff_gcd_eq_one] at hbez
        simpa [Int.gcd] using hbez
      have hden_pos : (0 : ℝ) < (q_next : ℝ) + r' * (q_cur : ℝ) := by positivity
      have hq_next_pos : (0 : ℝ) < (q_next : ℝ) := by exact_mod_cast hq_next_ge1
      have hdiff1 : ((q_cur : ℝ) * ξ - (p_cur : ℝ)) * ((q_next : ℝ) + r' * (q_cur : ℝ)) =
          (p_next : ℝ) * (q_cur : ℝ) - (p_cur : ℝ) * (q_next : ℝ) := by
        have h1 : ((q_cur : ℝ) * ξ) * ((q_next : ℝ) + r' * (q_cur : ℝ)) =
            (q_cur : ℝ) * ((p_next : ℝ) + r' * (p_cur : ℝ)) := by
          calc
            ((q_cur : ℝ) * ξ) * ((q_next : ℝ) + r' * (q_cur : ℝ))
              = (q_cur : ℝ) * (ξ * ((q_next : ℝ) + r' * (q_cur : ℝ))) := by ring
            _ = (q_cur : ℝ) * ((p_next : ℝ) + r' * (p_cur : ℝ)) := by rw [hid']
        linarith
      have habs_det : |(p_next : ℝ) * (q_cur : ℝ) - (p_cur : ℝ) * (q_next : ℝ)| = 1 := by
        have h1 : ((p_next : ℝ) * (q_cur : ℝ) - (p_cur : ℝ) * (q_next : ℝ)) ^ 2 = 1 := by
          exact_mod_cast hdet'
        have h2 : |(p_next : ℝ) * (q_cur : ℝ) - (p_cur : ℝ) * (q_next : ℝ)| ^ 2 = 1 := by
          rw [sq_abs]; exact h1
        nlinarith [abs_nonneg ((p_next : ℝ) * (q_cur : ℝ) - (p_cur : ℝ) * (q_next : ℝ))]
      have herr1 : |(q_cur : ℝ) * ξ - (p_cur : ℝ)| ≤ 1 / (q_next : ℝ) := by
        have habs := congrArg abs hdiff1
        rw [abs_mul, abs_of_pos hden_pos, habs_det] at habs
        have heq : |(q_cur : ℝ) * ξ - (p_cur : ℝ)| = 1 / ((q_next : ℝ) + r' * (q_cur : ℝ)) :=
          eq_one_div_of_mul_eq_one_left habs
        rw [heq]
        exact one_div_le_one_div_of_le hq_next_pos (by nlinarith)
      have herr2 : |(q_next : ℝ) * ξ - (p_next : ℝ)| ≤ 1 / (q_next : ℝ) := by
        have hrel : (q_next : ℝ) * ξ - (p_next : ℝ) = -r' * ((q_cur : ℝ) * ξ - (p_cur : ℝ)) := by
          linarith
        rw [hrel, abs_mul, abs_neg, abs_of_pos hr'_pos]
        calc
          r' * |(q_cur : ℝ) * ξ - (p_cur : ℝ)| ≤ 1 * (1 / (q_next : ℝ)) :=
            mul_le_mul hr'_lt.le herr1 (abs_nonneg _) (by norm_num)
          _ = 1 / (q_next : ℝ) := one_mul _
      exact ⟨q_cur, q_next, hq_cur, hq_leX, hgtX, hcop,
        (distInt_le_abs_sub_int _ p_cur).trans herr1,
        (distInt_le_abs_sub_int _ p_next).trans herr2⟩
    · -- Recurse with (p_cur, p_next, q_cur, q_next, r')
      push Not at hgtX
      have hinc : q_cur + q_prev + 1 ≤ q_next + q_cur := by
        dsimp only [q_next]; nlinarith
      exact ih p_cur p_next q_cur q_next r' hq_next_ge1 hgtX hq_next_ge
        hr'_pos hr'_lt hdet' hid' (by omega)

/-- **Theorem 2 of Zaharescu (1995)** (p. 384):
From a quadratic-residue-mod-`q` bound with exponent `η ∈ (0, 1/2)` (and `(h, q) = 1`),
obtain `min_{1 ≤ n ≤ N} distInt (n² ξ) ≪_ε N ^ (-2 / (3 + 2 η) + ε)`. -/
theorem zaharescu_quad_distInt_bound_of_H_bound {η : ℝ} (hη_pos : 0 < η) (hη_lt : η < 1 / 2)
    {C₁ : ℝ} (hC₁ : 0 < C₁)
    (hH : ∀ (q : ℕ) (a : ℤ), 1 ≤ q → Int.gcd a q = 1 →
      ∃ (h c : ℕ), 1 ≤ h ∧ (h : ℝ) ≤ C₁ * (q : ℝ) ^ η ∧ Nat.Coprime h q ∧
        a * (c : ℤ) ^ 2 ≡ (h : ℤ) [ZMOD q])
    {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ (ξ : ℝ) (N : ℕ), 1 ≤ N →
      ∃ n : ℕ, 1 ≤ n ∧ n ≤ N ∧
        distInt ((n : ℝ) ^ 2 * ξ) ≤ C * (N : ℝ) ^ (-(2 / (3 + 2 * η)) + ε) := by
  classical
  let ε' : ℝ := min (ε / 4) (1 / 4)
  have hε' : 0 < ε' := lt_min (by positivity) (by norm_num)
  obtain ⟨C₄, hC₄, hL4⟩ := zaharescu_lemma4 hε'
  let C : ℝ := 40 * (C₁ + 1) + 4 * C₄ + 2
  have hC_pos : 0 < C := by positivity
  refine ⟨C, hC_pos, fun ξ N hN => ?_⟩
  have hNR1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hN_pos : (0 : ℝ) < (N : ℝ) := by linarith
  -- Perturb ξ to an irrational ξ' within 1 / N^3
  let ξ' : ℝ := if Irrational ξ then ξ else ξ + Real.sqrt 2 / (4 * (N : ℝ) ^ 3)
  have hξ'_irr : Irrational ξ' := by
    dsimp only [ξ']
    split_ifs with h
    · exact h
    · rw [Irrational] at h
      push Not at h
      obtain ⟨q, rfl⟩ := h
      have hq' : Irrational (Real.sqrt 2 / (4 * (N : ℝ) ^ 3)) := by
        have hpos : ((4 * (N : ℚ) ^ 3) : ℚ) ≠ 0 := by positivity
        have h1 := irrational_sqrt_two.div_ratCast (q := 4 * (N : ℚ) ^ 3) hpos
        simpa using h1
      simpa [add_comm] using hq'.add_ratCast q
  have hpert : |ξ - ξ'| ≤ 1 / (N : ℝ) ^ 3 := by
    dsimp only [ξ']
    split_ifs
    · simp only [sub_self, abs_zero]; positivity
    · have hsub : ξ - (ξ + Real.sqrt 2 / (4 * (N : ℝ) ^ 3)) =
        -(Real.sqrt 2 / (4 * (N : ℝ) ^ 3)) := by ring
      rw [hsub, abs_neg, abs_of_nonneg (by positivity)]
      have hsqrt2 : Real.sqrt 2 ≤ 4 := by
        have hsq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
        nlinarith [Real.sqrt_nonneg 2]
      calc
        Real.sqrt 2 / (4 * (N : ℝ) ^ 3) ≤ 4 / (4 * (N : ℝ) ^ 3) :=
          div_le_div_of_nonneg_right hsqrt2 (by positivity)
        _ = 1 / (N : ℝ) ^ 3 := by field_simp
  -- Suffices to prove the bound for ξ' with constant C - 1
  suffices hmain : ∃ n : ℕ, 1 ≤ n ∧ n ≤ N ∧
      distInt ((n : ℝ) ^ 2 * ξ') ≤ (C - 1) * (N : ℝ) ^ (-(2 / (3 + 2 * η)) + ε) by
    obtain ⟨n, hn1, hnN, hbound⟩ := hmain
    refine ⟨n, hn1, hnN, ?_⟩
    have hsplit : (n : ℝ) ^ 2 * ξ = (n : ℝ) ^ 2 * ξ' + (n : ℝ) ^ 2 * (ξ - ξ') := by ring
    have hpert_n : distInt ((n : ℝ) ^ 2 * (ξ - ξ')) ≤ (N : ℝ) ^ (-(2 / (3 + 2 * η)) + ε) := by
      have h1 : distInt ((n : ℝ) ^ 2 * (ξ - ξ')) ≤ |(n : ℝ) ^ 2 * (ξ - ξ')| := by
        simpa only [Int.cast_zero, sub_zero] using distInt_le_abs_sub_int ((n : ℝ) ^ 2 * (ξ - ξ')) 0
      have h2 : |(n : ℝ) ^ 2 * (ξ - ξ')| ≤ 1 / (N : ℝ) := by
        rw [abs_mul, abs_of_nonneg (sq_nonneg _)]
        have hn2 : (n : ℝ) ^ 2 ≤ (N : ℝ) ^ 2 :=
          pow_le_pow_left₀ (Nat.cast_nonneg _) (by exact_mod_cast hnN) 2
        calc
          (n : ℝ) ^ 2 * |ξ - ξ'| ≤ (N : ℝ) ^ 2 * (1 / (N : ℝ) ^ 3) :=
            mul_le_mul hn2 hpert (abs_nonneg _) (sq_nonneg _)
          _ = 1 / (N : ℝ) := by field_simp [hN_pos.ne']
      have h3 : 1 / (N : ℝ) ≤ (N : ℝ) ^ (-(2 / (3 + 2 * η)) + ε) := by
        rw [one_div, ← Real.rpow_neg_one]
        refine Real.rpow_le_rpow_of_exponent_le hNR1 ?_
        have hden : (0 : ℝ) < 3 + 2 * η := by linarith
        have hlt1 : 2 / (3 + 2 * η) ≤ 1 := by rw [div_le_one hden]; linarith
        linarith
      exact h1.trans (h2.trans h3)
    calc
      distInt ((n : ℝ) ^ 2 * ξ)
        ≤ distInt ((n : ℝ) ^ 2 * ξ') + distInt ((n : ℝ) ^ 2 * (ξ - ξ')) := by
          rw [hsplit]; exact distInt_add_le _ _
      _ ≤ (C - 1) * (N : ℝ) ^ (-(2 / (3 + 2 * η)) + ε) + (N : ℝ) ^ (-(2 / (3 + 2 * η)) + ε) :=
          add_le_add hbound hpert_n
      _ = C * (N : ℝ) ^ (-(2 / (3 + 2 * η)) + ε) := by ring
  -- Main proof for irrational ξ'
  have hden_pos : (0 : ℝ) < 3 + 2 * η := by linarith
  let X : ℝ := (N : ℝ) ^ (4 / (3 + 2 * η))
  let Y : ℝ := (N : ℝ) ^ ((4 + 4 * η) / (3 + 2 * η))
  have hX_ge1 : 1 ≤ X := Real.one_le_rpow hNR1 (by positivity)
  have hX_pos : 0 < X := by linarith
  have hY_pos : 0 < Y := by positivity
  obtain ⟨k₁, k₂, hk₁, hk₁_leX, hX_lt_k₂, hcop, herr₁, herr₂⟩ :=
    exists_convergent_pair_of_irrational hξ'_irr hX_ge1
  have hk₂ : 1 ≤ k₂ := by
    have : (1 : ℝ) < (k₂ : ℝ) := lt_of_le_of_lt hX_ge1 hX_lt_k₂
    exact_mod_cast this.le
  have hk₁_lt_k₂ : k₁ < k₂ := by
    have : (k₁ : ℝ) < (k₂ : ℝ) := lt_of_le_of_lt hk₁_leX hX_lt_k₂
    exact_mod_cast this
  have hk₁_pos : (0 : ℝ) < (k₁ : ℝ) := by exact_mod_cast hk₁
  have hk₂_pos : (0 : ℝ) < (k₂ : ℝ) := by exact_mod_cast hk₂
  have hk₂R1 : (1 : ℝ) ≤ (k₂ : ℝ) := by exact_mod_cast hk₂
  by_cases hcase : Y < (k₂ : ℝ)
  · -- Case 1: k₂ > Y. Apply hH to (k₁, k₂⁻¹ mod k₁) + Lemma 3.
    have hcopZ : IsCoprime (k₂ : ℤ) (k₁ : ℤ) := by
      rw [Int.isCoprime_iff_gcd_eq_one]; simpa [Int.gcd] using hcop.symm
    rcases hcopZ with ⟨a, bk, hbez⟩
    have ha_cop : Int.gcd a k₁ = 1 := by
      rw [← Int.isCoprime_iff_gcd_eq_one]
      exact ⟨(k₂ : ℤ), bk, by linarith⟩
    have ha_inv : a * (k₂ : ℤ) ≡ 1 [ZMOD (k₁ : ℤ)] := by
      rw [Int.modEq_iff_dvd]; exact ⟨bk, by linarith⟩
    obtain ⟨h, c, hh1, hh_up, hh_cop, hmod⟩ := hH k₁ a hk₁ ha_cop
    -- Multiply a * c^2 ≡ h [ZMOD k₁] by k₂ to get h * k₂ ≡ c^2 [ZMOD k₁]
    have hcong : (h : ℤ) * (k₂ : ℤ) ≡ (c : ℤ) ^ 2 [ZMOD (k₁ : ℤ)] := by
      have h1 : (h : ℤ) * (k₂ : ℤ) ≡ (a * (c : ℤ) ^ 2) * (k₂ : ℤ) [ZMOD (k₁ : ℤ)] :=
        hmod.symm.mul_right (k₂ : ℤ)
      have h2 : (a * (c : ℤ) ^ 2) * (k₂ : ℤ) = (a * (k₂ : ℤ)) * (c : ℤ) ^ 2 := by ring
      have h3 : (a * (k₂ : ℤ)) * (c : ℤ) ^ 2 ≡ 1 * (c : ℤ) ^ 2 [ZMOD (k₁ : ℤ)] :=
        ha_inv.mul_right ((c : ℤ) ^ 2)
      rw [one_mul] at h3
      exact h1.trans (h2 ▸ h3)
    have hc_cop : Int.gcd (c : ℤ) k₁ = 1 := by
      have hcop_prod : Nat.Coprime (h * k₂) k₁ := hh_cop.mul_left hcop.symm
      have hmodN : h * k₂ ≡ c ^ 2 [MOD k₁] :=
        Int.natCast_modEq_iff.mp (by simpa using hcong)
      have hcop_c2 : Nat.Coprime (c ^ 2) k₁ := by
        rw [Nat.Coprime, Nat.ModEq.gcd_eq hmodN.symm]
        exact hcop_prod
      have hcop_c : Nat.Coprime c k₁ :=
        Nat.Coprime.coprime_dvd_left (dvd_pow_self c (by norm_num)) hcop_c2
      simpa [Int.gcd] using hcop_c
    have hhR1 : (1 : ℝ) ≤ (h : ℝ) := by exact_mod_cast hh1
    obtain ⟨n, x₁, x₂, hn1, hnN, hrep, hx₁, hx₂⟩ :=
      zaharescu_lemma3 hk₁ hk₂ (h : ℤ) (c : ℤ) (h : ℝ) hhR1
        (by simp [abs_of_nonneg (Nat.cast_nonneg (α := ℝ) h)]) hc_cop hcong N hN
    refine ⟨n, hn1, hnN, ?_⟩
    have hdist_le : distInt ((n : ℝ) ^ 2 * ξ') ≤ (|(x₁ : ℝ)| + |(x₂ : ℝ)|) / (k₂ : ℝ) := by
      have hrepR : (n : ℝ) ^ 2 * ξ' = (x₁ : ℝ) * ((k₁ : ℝ) * ξ') + (x₂ : ℝ) * ((k₂ : ℝ) * ξ') := by
        have hR : (n : ℝ) ^ 2 = (x₁ : ℝ) * (k₁ : ℝ) + (x₂ : ℝ) * (k₂ : ℝ) := by exact_mod_cast hrep
        rw [hR]; ring
      rw [hrepR]
      calc
        distInt ((x₁ : ℝ) * ((k₁ : ℝ) * ξ') + (x₂ : ℝ) * ((k₂ : ℝ) * ξ'))
          ≤ distInt ((x₁ : ℝ) * ((k₁ : ℝ) * ξ')) + distInt ((x₂ : ℝ) * ((k₂ : ℝ) * ξ')) :=
          distInt_add_le _ _
        _ ≤ |(x₁ : ℝ)| * distInt ((k₁ : ℝ) * ξ') + |(x₂ : ℝ)| * distInt ((k₂ : ℝ) * ξ') :=
          add_le_add (distInt_int_mul_le x₁ _) (distInt_int_mul_le x₂ _)
        _ ≤ |(x₁ : ℝ)| * (1 / (k₂ : ℝ)) + |(x₂ : ℝ)| * (1 / (k₂ : ℝ)) :=
          add_le_add (mul_le_mul_of_nonneg_left herr₁ (abs_nonneg _))
            (mul_le_mul_of_nonneg_left herr₂ (abs_nonneg _))
        _ = (|(x₁ : ℝ)| + |(x₂ : ℝ)|) / (k₂ : ℝ) := by ring
    -- Simplify the bound using k₁ + k₂ ≤ 2 * k₂, h ≤ C₁ * k₁^η, k₁ ≤ X, k₂ > Y
    have h12_le : (k₁ : ℝ) + (k₂ : ℝ) ≤ 2 * (k₂ : ℝ) := by
      have : (k₁ : ℝ) ≤ (k₂ : ℝ) := by exact_mod_cast hk₁_lt_k₂.le
      linarith
    have hterm1 : ((k₁ : ℝ) + (k₂ : ℝ)) ^ (1 / 2 : ℝ) * (h : ℝ) ^ (1 / 2 : ℝ) / (k₂ : ℝ) ≤
        2 * (C₁ + 1) * (N : ℝ) ^ (-(2 / (3 + 2 * η))) := by
      have hA : ((k₁ : ℝ) + (k₂ : ℝ)) ^ (1 / 2 : ℝ) ≤
          (2 : ℝ) ^ (1 / 2 : ℝ) * (k₂ : ℝ) ^ (1 / 2 : ℝ) := by
        calc
          ((k₁ : ℝ) + (k₂ : ℝ)) ^ (1 / 2 : ℝ) ≤ (2 * (k₂ : ℝ)) ^ (1 / 2 : ℝ) :=
            Real.rpow_le_rpow (by positivity) h12_le (by norm_num)
          _ = (2 : ℝ) ^ (1 / 2 : ℝ) * (k₂ : ℝ) ^ (1 / 2 : ℝ) :=
            Real.mul_rpow (by norm_num) hk₂_pos.le
      have hB : (h : ℝ) ^ (1 / 2 : ℝ) ≤ C₁ ^ (1 / 2 : ℝ) * X ^ (η / 2) := by
        have h1 : (h : ℝ) ≤ C₁ * X ^ η := hh_up.trans
          (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hk₁_pos.le hk₁_leX hη_pos.le) hC₁.le)
        calc
          (h : ℝ) ^ (1 / 2 : ℝ) ≤ (C₁ * X ^ η) ^ (1 / 2 : ℝ) :=
            Real.rpow_le_rpow (by positivity) h1 (by norm_num)
          _ = C₁ ^ (1 / 2 : ℝ) * (X ^ η) ^ (1 / 2 : ℝ) :=
            Real.mul_rpow hC₁.le (by positivity)
          _ = C₁ ^ (1 / 2 : ℝ) * X ^ (η / 2) := by
            rw [← Real.rpow_mul hX_pos.le]; congr 2; ring
      have hconst : (2 : ℝ) ^ (1 / 2 : ℝ) * C₁ ^ (1 / 2 : ℝ) ≤ 2 * (C₁ + 1) := by
        have h2 : (2 : ℝ) ^ (1 / 2 : ℝ) ≤ 2 := by
          have hsq : ((2 : ℝ) ^ (1 / 2 : ℝ)) ^ 2 = 2 := by
            rw [← Real.rpow_natCast (_ ^ _), ← Real.rpow_mul (by norm_num)]; norm_num
          nlinarith [Real.rpow_nonneg (by norm_num : (0 : ℝ) ≤ 2) (1 / 2 : ℝ)]
        have hC : C₁ ^ (1 / 2 : ℝ) ≤ C₁ + 1 := by
          have hsq : (C₁ ^ (1 / 2 : ℝ)) ^ 2 = C₁ := by
            rw [← Real.rpow_natCast (_ ^ _), ← Real.rpow_mul hC₁.le]; norm_num
          nlinarith [Real.rpow_nonneg hC₁.le (1 / 2 : ℝ)]
        exact mul_le_mul h2 hC (by positivity) (by norm_num)
      have hk2_div : (k₂ : ℝ) ^ (1 / 2 : ℝ) / (k₂ : ℝ) = (k₂ : ℝ) ^ (-(1 / 2 : ℝ)) := by
        conv_lhs => rhs; rw [← Real.rpow_one (k₂ : ℝ)]
        rw [← Real.rpow_sub hk₂_pos]; congr 1; norm_num
      have hk2_Y : (k₂ : ℝ) ^ (-(1 / 2 : ℝ)) ≤ Y ^ (-(1 / 2 : ℝ)) := by
        rw [Real.rpow_neg hk₂_pos.le, Real.rpow_neg hY_pos.le]
        exact inv_anti₀ (by positivity) (Real.rpow_le_rpow hY_pos.le hcase.le (by norm_num))
      have hXY_eq : X ^ (η / 2) * Y ^ (-(1 / 2 : ℝ)) = (N : ℝ) ^ (-(2 / (3 + 2 * η))) := by
        dsimp only [X, Y]
        rw [← Real.rpow_mul hN_pos.le, ← Real.rpow_mul hN_pos.le, ← Real.rpow_add hN_pos]
        congr 1; field_simp [hden_pos.ne']; ring
      calc
        ((k₁ : ℝ) + (k₂ : ℝ)) ^ (1 / 2 : ℝ) * (h : ℝ) ^ (1 / 2 : ℝ) / (k₂ : ℝ)
          ≤ ((2 : ℝ) ^ (1 / 2 : ℝ) * (k₂ : ℝ) ^ (1 / 2 : ℝ)) * (C₁ ^ (1 / 2 : ℝ) * X ^ (η / 2)) /
              (k₂ : ℝ) :=
          div_le_div_of_nonneg_right (mul_le_mul hA hB (by positivity) (by positivity)) hk₂_pos.le
        _ = ((2 : ℝ) ^ (1 / 2 : ℝ) * C₁ ^ (1 / 2 : ℝ)) *
              (X ^ (η / 2) * ((k₂ : ℝ) ^ (1 / 2 : ℝ) / (k₂ : ℝ))) := by ring
        _ = ((2 : ℝ) ^ (1 / 2 : ℝ) * C₁ ^ (1 / 2 : ℝ)) * (X ^ (η /
            2) * (k₂ : ℝ) ^ (-(1 / 2 : ℝ))) := by
          rw [hk2_div]
        _ ≤ (2 * (C₁ + 1)) * (X ^ (η / 2) * Y ^ (-(1 / 2 : ℝ))) :=
          mul_le_mul hconst (mul_le_mul_of_nonneg_left hk2_Y (by positivity))
            (by positivity) (by positivity)
        _ = 2 * (C₁ + 1) * (N : ℝ) ^ (-(2 / (3 + 2 * η))) := by rw [hXY_eq]
    have hterm2 : (k₁ : ℝ) * ((k₁ : ℝ) + (k₂ : ℝ)) * (h : ℝ) / (N : ℝ) ^ 2 / (k₂ : ℝ) ≤
        2 * C₁ * (N : ℝ) ^ (-(2 / (3 + 2 * η))) := by
      have h1 : (k₁ : ℝ) * (h : ℝ) ≤ C₁ * X ^ (1 + η) := by
        have hhX : (h : ℝ) ≤ C₁ * X ^ η := hh_up.trans
          (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hk₁_pos.le hk₁_leX hη_pos.le) hC₁.le)
        calc
          (k₁ : ℝ) * (h : ℝ) ≤ X * (C₁ * X ^ η) := mul_le_mul hk₁_leX hhX (by positivity) hX_pos.le
          _ = C₁ * (X * X ^ η) := by ring
          _ = C₁ * X ^ (1 + η) := by rw [Real.rpow_add hX_pos, Real.rpow_one]
      have hXN_eq : X ^ (1 + η) / (N : ℝ) ^ 2 = (N : ℝ) ^ (-(2 / (3 + 2 * η))) := by
        dsimp only [X]
        rw [← Real.rpow_mul hN_pos.le, ← Real.rpow_natCast (N : ℝ) 2, ← Real.rpow_sub hN_pos]
        congr 1; push_cast; field_simp [hden_pos.ne']; ring
      calc
        (k₁ : ℝ) * ((k₁ : ℝ) + (k₂ : ℝ)) * (h : ℝ) / (N : ℝ) ^ 2 / (k₂ : ℝ)
          ≤ (k₁ : ℝ) * (2 * (k₂ : ℝ)) * (h : ℝ) / (N : ℝ) ^ 2 / (k₂ : ℝ) := by
          gcongr
        _ = 2 * ((k₁ : ℝ) * (h : ℝ)) / (N : ℝ) ^ 2 := by field_simp [hk₂_pos.ne']
        _ ≤ 2 * (C₁ * X ^ (1 + η)) / (N : ℝ) ^ 2 := by gcongr
        _ = 2 * C₁ * (X ^ (1 + η) / (N : ℝ) ^ 2) := by ring
        _ = 2 * C₁ * (N : ℝ) ^ (-(2 / (3 + 2 * η))) := by rw [hXN_eq]
    have hpow_mono : (N : ℝ) ^ (-(2 / (3 + 2 * η))) ≤ (N : ℝ) ^ (-(2 / (3 + 2 * η)) + ε) :=
      Real.rpow_le_rpow_of_exponent_le hNR1 (by linarith)
    calc
      distInt ((n : ℝ) ^ 2 * ξ') ≤ (|(x₁ : ℝ)| + |(x₂ : ℝ)|) / (k₂ : ℝ) := hdist_le
      _ ≤ 10 * (((k₁ : ℝ) + (k₂ : ℝ)) ^ (1 / 2 : ℝ) * (h : ℝ) ^ (1 / 2 : ℝ) / (k₂ : ℝ) +
            (k₁ : ℝ) * ((k₁ : ℝ) + (k₂ : ℝ)) * (h : ℝ) / (N : ℝ) ^ 2 / (k₂ : ℝ)) := by
        have hsum : |(x₁ : ℝ)| + |(x₂ : ℝ)| ≤
            10 * (((k₁ : ℝ) + (k₂ : ℝ)) ^ (1 / 2 : ℝ) * (h : ℝ) ^ (1 / 2 : ℝ) +
              (k₁ : ℝ) * ((k₁ : ℝ) + (k₂ : ℝ)) * (h : ℝ) / (N : ℝ) ^ 2) := by
                linarith only [hx₁, hx₂]
        have hdiv := div_le_div_of_nonneg_right hsum hk₂_pos.le
        have hring : 10 * (((k₁ : ℝ) + (k₂ : ℝ)) ^ (1 / 2 : ℝ) * (h : ℝ) ^ (1 / 2 : ℝ) +
            (k₁ : ℝ) * ((k₁ : ℝ) + (k₂ : ℝ)) * (h : ℝ) / (N : ℝ) ^ 2) / (k₂ : ℝ) =
            10 * (((k₁ : ℝ) + (k₂ : ℝ)) ^ (1 / 2 : ℝ) * (h : ℝ) ^ (1 / 2 : ℝ) / (k₂ : ℝ) +
            (k₁ : ℝ) * ((k₁ : ℝ) + (k₂ : ℝ)) * (h : ℝ) / (N : ℝ) ^ 2 / (k₂ : ℝ)) := by ring
        linarith only [hdiv, hring]
      _ ≤ 10 * (2 * (C₁ + 1) * (N : ℝ) ^ (-(2 / (3 + 2 * η))) +
            2 * C₁ * (N : ℝ) ^ (-(2 / (3 + 2 * η)))) := by linarith only [hterm1, hterm2]
      _ ≤ 40 * (C₁ + 1) * (N : ℝ) ^ (-(2 / (3 + 2 * η)) + ε) := by
        have h1 : 10 * (2 * (C₁ + 1) * (N : ℝ) ^ (-(2 / (3 + 2 * η))) +
            2 * C₁ * (N : ℝ) ^ (-(2 / (3 + 2 * η)))) ≤
            40 * (C₁ + 1) * (N : ℝ) ^ (-(2 / (3 + 2 * η))) := by
          have hnn : 0 ≤ (N : ℝ) ^ (-(2 / (3 + 2 * η))) := by positivity
          nlinarith only [hnn]
        exact h1.trans (mul_le_mul_of_nonneg_left hpow_mono (by positivity))
      _ ≤ (C - 1) * (N : ℝ) ^ (-(2 / (3 + 2 * η)) + ε) :=
        mul_le_mul_of_nonneg_right (by dsimp only [C]; linarith only [hC₁, hC₄]) (by positivity)
  · -- Case 2: X < k₂ ≤ Y. Apply Lemma 4 directly to (k₁, k₂, N).
    push Not at hcase
    obtain ⟨n, x₁, x₂, hn1, hnN, hrep, hx₁, hx₂⟩ := hL4 k₁ k₂ N hk₁ hk₁_lt_k₂.le hN hcop
    refine ⟨n, hn1, hnN, ?_⟩
    have hdist_le : distInt ((n : ℝ) ^ 2 * ξ') ≤ (|(x₁ : ℝ)| + |(x₂ : ℝ)|) / (k₂ : ℝ) := by
      have hrepR : (n : ℝ) ^ 2 * ξ' = (x₁ : ℝ) * ((k₁ : ℝ) * ξ') + (x₂ : ℝ) * ((k₂ : ℝ) * ξ') := by
        have hR : (n : ℝ) ^ 2 = (x₁ : ℝ) * (k₁ : ℝ) + (x₂ : ℝ) * (k₂ : ℝ) := by exact_mod_cast hrep
        rw [hR]; ring
      rw [hrepR]
      calc
        distInt ((x₁ : ℝ) * ((k₁ : ℝ) * ξ') + (x₂ : ℝ) * ((k₂ : ℝ) * ξ'))
          ≤ distInt ((x₁ : ℝ) * ((k₁ : ℝ) * ξ')) + distInt ((x₂ : ℝ) * ((k₂ : ℝ) * ξ')) :=
          distInt_add_le _ _
        _ ≤ |(x₁ : ℝ)| * distInt ((k₁ : ℝ) * ξ') + |(x₂ : ℝ)| * distInt ((k₂ : ℝ) * ξ') :=
          add_le_add (distInt_int_mul_le x₁ _) (distInt_int_mul_le x₂ _)
        _ ≤ |(x₁ : ℝ)| * (1 / (k₂ : ℝ)) + |(x₂ : ℝ)| * (1 / (k₂ : ℝ)) :=
          add_le_add (mul_le_mul_of_nonneg_left herr₁ (abs_nonneg _))
            (mul_le_mul_of_nonneg_left herr₂ (abs_nonneg _))
        _ = (|(x₁ : ℝ)| + |(x₂ : ℝ)|) / (k₂ : ℝ) := by ring
    have hε'_le4 : ε' ≤ ε / 4 := min_le_left _ _
    have hε'_le_quarter : ε' ≤ 1 / 4 := min_le_right _ _
    have hterm1 : (k₂ : ℝ) ^ (1 / 2 + ε') / (k₂ : ℝ) ≤ (N : ℝ) ^ (-(2 / (3 + 2 * η)) + ε) := by
      have hdiv : (k₂ : ℝ) ^ (1 / 2 + ε') / (k₂ : ℝ) = (k₂ : ℝ) ^ (-(1 / 2 - ε')) := by
        conv_lhs => rhs; rw [← Real.rpow_one (k₂ : ℝ)]
        rw [← Real.rpow_sub hk₂_pos]; congr 1; ring
      rw [hdiv]
      have hleX : (k₂ : ℝ) ^ (-(1 / 2 - ε')) ≤ X ^ (-(1 / 2 - ε')) := by
        rw [Real.rpow_neg hk₂_pos.le, Real.rpow_neg hX_pos.le]
        exact inv_anti₀ (by positivity)
          (Real.rpow_le_rpow hX_pos.le hX_lt_k₂.le (by linarith))
      refine hleX.trans ?_
      dsimp only [X]
      rw [← Real.rpow_mul hN_pos.le]
      refine Real.rpow_le_rpow_of_exponent_le hNR1 ?_
      have h1 : 4 / (3 + 2 * η) * -(1 / 2 - ε') = -(2 / (3 + 2 * η)) + 4 * ε' / (3 + 2 * η) := by
        ring
      rw [h1]
      have h2 : 4 * ε' / (3 + 2 * η) ≤ ε := by
        rw [div_le_iff₀ hden_pos]
        nlinarith only [hε, hε', hε'_le4, hη_pos]
      linarith only [h2]
    have hterm2 : (k₂ : ℝ) ^ (2 + ε') / (N : ℝ) ^ 2 / (k₂ : ℝ) ≤
        (N : ℝ) ^ (-(2 / (3 + 2 * η)) + ε) := by
      have hdiv : (k₂ : ℝ) ^ (2 + ε') / (N : ℝ) ^ 2 / (k₂ : ℝ) =
          (k₂ : ℝ) ^ (1 + ε') / (N : ℝ) ^ 2 := by
        have hk2_eq : (k₂ : ℝ) ^ (2 + ε') / (k₂ : ℝ) = (k₂ : ℝ) ^ (1 + ε') := by
          conv_lhs => rhs; rw [← Real.rpow_one (k₂ : ℝ)]
          rw [← Real.rpow_sub hk₂_pos]; congr 1; ring
        rw [div_right_comm, hk2_eq]
      rw [hdiv]
      have hleY : (k₂ : ℝ) ^ (1 + ε') / (N : ℝ) ^ 2 ≤ Y ^ (1 + ε') / (N : ℝ) ^ 2 :=
        div_le_div_of_nonneg_right
          (Real.rpow_le_rpow hk₂_pos.le hcase (by positivity)) (sq_nonneg _)
      refine hleY.trans ?_
      dsimp only [Y]
      rw [← Real.rpow_mul hN_pos.le, ← Real.rpow_natCast (N : ℝ) 2, ← Real.rpow_sub hN_pos]
      refine Real.rpow_le_rpow_of_exponent_le hNR1 ?_
      push_cast
      have h1 : (4 + 4 * η) / (3 + 2 * η) * (1 + ε') - 2 =
          -(2 / (3 + 2 * η)) + ε' * (4 + 4 * η) / (3 + 2 * η) := by
        field_simp [hden_pos.ne']; ring
      rw [h1]
      have h2 : ε' * (4 + 4 * η) / (3 + 2 * η) ≤ ε := by
        rw [div_le_iff₀ hden_pos]
        nlinarith only [hε, hε', hε'_le4, hη_pos, hη_lt]
      linarith only [h2]
    calc
      distInt ((n : ℝ) ^ 2 * ξ') ≤ (|(x₁ : ℝ)| + |(x₂ : ℝ)|) / (k₂ : ℝ) := hdist_le
      _ ≤ 2 * C₄ * ((k₂ : ℝ) ^ (1 / 2 + ε') / (k₂ : ℝ) +
            (k₂ : ℝ) ^ (2 + ε') / (N : ℝ) ^ 2 / (k₂ : ℝ)) := by
        have hsum : |(x₁ : ℝ)| + |(x₂ : ℝ)| ≤
            2 * C₄ * ((k₂ : ℝ) ^ (1 / 2 + ε') + (k₂ : ℝ) ^ (2 + ε') / (N : ℝ) ^ 2) := by
              linarith only [hx₁, hx₂]
        have hdiv := div_le_div_of_nonneg_right hsum hk₂_pos.le
        have hring : 2 * C₄ * ((k₂ : ℝ) ^ (1 / 2 + ε') +
            (k₂ : ℝ) ^ (2 + ε') / (N : ℝ) ^ 2) / (k₂ : ℝ) =
            2 * C₄ * ((k₂ : ℝ) ^ (1 / 2 + ε') / (k₂ : ℝ) +
            (k₂ : ℝ) ^ (2 + ε') / (N : ℝ) ^ 2 / (k₂ : ℝ)) := by ring
        linarith only [hdiv, hring]
      _ ≤ 4 * C₄ * (N : ℝ) ^ (-(2 / (3 + 2 * η)) + ε) := by nlinarith only [hC₄, hterm1, hterm2]
      _ ≤ (C - 1) * (N : ℝ) ^ (-(2 / (3 + 2 * η)) + ε) :=
        mul_le_mul_of_nonneg_right (by dsimp only [C]; linarith only [hC₁, hC₄]) (by positivity)


/-- Zaharescu (1995), Theorem 2, conditional on the finite-field character-sum estimate. -/
theorem zaharescu_quad_distInt_bound_of_weil (hWeil : QuadraticWeilHyp) {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ (ξ : ℝ) (N : ℕ), 1 ≤ N →
      ∃ n : ℕ, 1 ≤ n ∧ n ≤ N ∧ distInt ((n : ℝ) ^ 2 * ξ) ≤ C * (N : ℝ) ^ (-(4 / 7 : ℝ) + ε) := by
  let δ : ℝ := min (ε / 2) (1 / 8)
  have hδ : 0 < δ := lt_min (by positivity) (by norm_num)
  have hδ_le_eps : δ ≤ ε / 2 := min_le_left _ _
  have hδ_le_eighth : δ ≤ 1 / 8 := min_le_right _ _
  obtain ⟨C₁, hC₁, hL1⟩ := zaharescu_lemma1_coprime hWeil hδ
  have hη_pos : (0 : ℝ) < 1 / 4 + δ := by linarith
  have hη_lt : (1 / 4 : ℝ) + δ < 1 / 2 := by linarith
  obtain ⟨C, hC, hmain⟩ :=
    zaharescu_quad_distInt_bound_of_H_bound hη_pos hη_lt hC₁ hL1 (ε := ε / 2) (by positivity)
  refine ⟨C, hC, fun ξ N hN => ?_⟩
  obtain ⟨n, hn1, hnN, hbound⟩ := hmain ξ N hN
  refine ⟨n, hn1, hnN, hbound.trans ?_⟩
  refine mul_le_mul_of_nonneg_left ?_ hC.le
  have hNR1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  refine Real.rpow_le_rpow_of_exponent_le hNR1 ?_
  have hden : (0 : ℝ) < 3 + 2 * (1 / 4 + δ) := by linarith
  -- Show 4 / 7 - 2 / (3 + 2*(1/4 + δ)) ≤ ε / 2
  have hgap : (4 / 7 : ℝ) - 2 / (3 + 2 * (1 / 4 + δ)) ≤ ε / 2 := by
    have heq : (4 / 7 : ℝ) - 2 / (3 + 2 * (1 / 4 + δ)) =
        (8 * δ) / (7 * (3 + 2 * (1 / 4 + δ))) := by
      field_simp [hden.ne']; ring
    rw [heq, div_le_iff₀ (by positivity : (0 : ℝ) < 7 * (3 + 2 * (1 / 4 + δ)))]
    nlinarith
  linarith

end Zaharescu

end
