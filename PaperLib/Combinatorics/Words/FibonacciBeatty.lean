module

public import PaperLib.Combinatorics.Words.FibonacciWord
public import PaperLib.NumberTheory.Beatty.Basic

import PaperLib.Combinatorics.Words.FibonacciDensity
import PaperLib.NumberTheory.Additive.ChungGraham.GoldenShift
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Beatty-Sequence Characterization of the Infinite Fibonacci Word

This module connects the substitution-defined infinite Fibonacci word
`List.fibonacciWord : ℕ → Bool` (`PaperLib.Combinatorics.Words.FibonacciWord`) to the
complementary golden-ratio Beatty partition (`PaperLib.NumberTheory.Beatty.Basic`,
`PaperLib.NumberTheory.Additive.ChungGraham.GoldenShift`):

1. **Nested golden-ratio floor identity**: `Beatty.floor_add_floor_mul_goldenRatio` proving
   `⌊((⌊m * φ⌋₊ + m : ℕ) : ℝ) * φ⌋₊ = 2 * ⌊m * φ⌋₊ + m` for all `m : ℕ`.
2. **Stolarsky–Beatty characterization**: `List.fibonacciWord_eq_false_iff_exists_beatty` and
   `List.fibonacciWord_eq_true_iff_exists_beattySq` identifying the `1`-based indices of `false`
   and `true` in `List.fibonacciWord` with `{Beatty.natSeq φ m | m ≥ 1}` and
   `{Beatty.natSeq (φ ^ 2) m | m ≥ 1}` respectively.
3. **Neighbor and integer-index bridges**: `Beatty.exists_beatty_add_one_and_sub_one_of_not_mem`
   for missing indices `n ≥ 1`, and `Beatty.exists_int_floor_mul_goldenRatio_iff` relating `ℤ`- and
   `ℕ`-indexed floor membership.

## Main declarations

- `Beatty.floor_add_floor_mul_goldenRatio`
- `List.fibonacciWord_eq_false_iff_exists_beatty`
- `List.fibonacciWord_eq_true_iff_not_exists_beatty`
- `List.fibonacciWord_eq_true_iff_exists_beattySq`
- `Beatty.exists_beatty_add_one_and_sub_one_of_not_mem`
- `Beatty.exists_int_floor_mul_goldenRatio_iff`

## References

* William J. Wesley, *Improved Ramsey-type theorems for Fibonacci numbers and other sequences*,
  arXiv:2211.05167 (2022) (source licensed under CC BY 4.0).
-/

@[expose] public section

namespace Beatty

/-- Nested golden-ratio floor identity: for all `m : ℕ`,
`⌊((⌊(m : ℝ) * Real.goldenRatio⌋₊ + m : ℕ) : ℝ) * Real.goldenRatio⌋₊ =
2 * ⌊(m : ℝ) * Real.goldenRatio⌋₊ + m`. -/
theorem floor_add_floor_mul_goldenRatio (m : ℕ) :
    ⌊((⌊(m : ℝ) * Real.goldenRatio⌋₊ + m : ℕ) : ℝ) * Real.goldenRatio⌋₊ =
      2 * ⌊(m : ℝ) * Real.goldenRatio⌋₊ + m := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp
  · set φ : ℝ := Real.goldenRatio
    set a : ℕ := ⌊(m : ℝ) * φ⌋₊
    set δ : ℝ := (m : ℝ) * φ - (a : ℝ)
    have hφ_pos : 0 < φ := Real.goldenRatio_pos
    have hφ_gt1 : 1 < φ := Real.one_lt_goldenRatio
    have hφ_lt2 : φ < 2 := Real.goldenRatio_lt_two
    have hφ_sq : φ ^ 2 = φ + 1 := Real.goldenRatio_sq
    have hnn : 0 ≤ (m : ℝ) * φ := mul_nonneg m.cast_nonneg hφ_pos.le
    have hfl_le : (a : ℝ) ≤ (m : ℝ) * φ := Nat.floor_le hnn
    have hirr : Irrational ((m : ℝ) * φ) := Real.goldenRatio_irrational.natCast_mul hm.ne'
    have hlt_a : (a : ℝ) < (m : ℝ) * φ := lt_of_le_of_ne hfl_le (hirr.ne_nat a).symm
    have hδ_pos : 0 < δ := sub_pos.mpr hlt_a
    have hδ_lt : δ < 1 := by
      have hfl_lt : (m : ℝ) * φ < (a : ℝ) + 1 := Nat.lt_floor_add_one _
      dsimp [δ]
      linarith
    have halg : ((a + m : ℕ) : ℝ) * φ - ((2 * a + m : ℕ) : ℝ) = δ * (2 - φ) := by
      have ha_eq : (a : ℝ) = (m : ℝ) * φ - δ := by dsimp [δ]; ring
      push_cast
      rw [ha_eq]
      nlinarith [hφ_sq]
    have htwo_sub : 0 < 2 - φ ∧ 2 - φ < 1 := ⟨by linarith, by linarith⟩
    have hprod_pos : 0 < δ * (2 - φ) := mul_pos hδ_pos htwo_sub.1
    have hprod_lt : δ * (2 - φ) < 1 := by nlinarith [htwo_sub.1, htwo_sub.2]
    rw [Nat.floor_eq_iff (mul_nonneg (Nat.cast_nonneg _) hφ_pos.le)]
    exact ⟨by linarith, by linarith⟩

/-- An integer `m : ℤ` witnesses `n = ⌊(m : ℝ) * Real.goldenRatio⌋` for `1 ≤ n` if and only if
some positive natural `m' ≥ 1` satisfies `n = Beatty.natSeq Real.goldenRatio m'`. -/
theorem exists_int_floor_mul_goldenRatio_iff {n : ℕ} (hn : 1 ≤ n) :
    (∃ m : ℤ, (n : ℤ) = ⌊(m : ℝ) * Real.goldenRatio⌋) ↔
      ∃ m : ℕ, 1 ≤ m ∧ n = natSeq Real.goldenRatio m := by
  constructor
  · rintro ⟨m, hm⟩
    have hm_pos : (0 : ℤ) < m := by
      by_contra hle
      have hm0 : (m : ℝ) ≤ 0 := by exact_mod_cast (Int.not_lt.mp hle)
      have hmul : (m : ℝ) * Real.goldenRatio ≤ 0 :=
        mul_nonpos_of_nonpos_of_nonneg hm0 Real.goldenRatio_pos.le
      have hfl : ⌊(m : ℝ) * Real.goldenRatio⌋ ≤ 0 := Int.floor_nonpos hmul
      omega
    obtain ⟨m', rfl⟩ := Int.eq_ofNat_of_zero_le hm_pos.le
    refine ⟨m', by omega, ?_⟩
    rw [natSeq_def]
    have hnn : 0 ≤ ((m' : ℕ) : ℝ) * Real.goldenRatio :=
      mul_nonneg (Nat.cast_nonneg _) Real.goldenRatio_pos.le
    have hfl : (⌊((m' : ℕ) : ℝ) * Real.goldenRatio⌋₊ : ℤ) = ⌊(m' : ℝ) * Real.goldenRatio⌋ :=
      Int.natCast_floor_eq_floor hnn
    have heq : (n : ℤ) = (⌊((m' : ℕ) : ℝ) * Real.goldenRatio⌋₊ : ℤ) := by
      simpa [hfl] using hm
    exact Int.ofNat.inj heq
  · rintro ⟨m, _, rfl⟩
    refine ⟨m, ?_⟩
    rw [natSeq_def, Int.natCast_floor_eq_floor
      (mul_nonneg m.cast_nonneg Real.goldenRatio_pos.le)]
    simp

end Beatty

namespace List

private lemma lt_fib_add_two_beatty (k : ℕ) : k < Nat.fib (k + 2) := by
  induction k with
  | zero => decide
  | succ k ih =>
    have hlt : Nat.fib (k + 2) < Nat.fib (k + 1 + 2) :=
      Nat.fib_add_two_strictMono (Nat.lt_succ_self k)
    omega

private lemma ofFn_append_singleton {α : Type*} (w : ℕ → α) (n : ℕ) :
    List.ofFn (fun i : Fin n ↦ w i) ++ [w n] = List.ofFn (fun i : Fin (n + 1) ↦ w i) := by
  rw [List.ofFn_succ', List.concat_eq_append]
  simp

private lemma ofFn_prefix_congr {α : Type*} (w : ℕ → α) {a b : ℕ} (h : a = b) :
    List.ofFn (fun i : Fin a ↦ w i) = List.ofFn (fun i : Fin b ↦ w i) := by
  subst h
  rfl

private lemma floor_div_goldenRatio_succ_step (k : ℕ) (w : ℕ → Bool)
    (hw : ∀ j : ℕ, w j = false ↔ ∃ m : ℕ, 1 ≤ m ∧ Beatty.natSeq Real.goldenRatio m = j + 1) :
    ⌊((k : ℝ) + 2) / Real.goldenRatio⌋₊ =
      ⌊((k : ℝ) + 1) / Real.goldenRatio⌋₊ + if w k then 0 else 1 := by
  have hφ_pos : 0 < Real.goldenRatio := Real.goldenRatio_pos
  have hφ_gt1 : 1 < Real.goldenRatio := Real.one_lt_goldenRatio
  have hhrs := Beatty.holderConjugate_fraenkel 1
  have hirr := Beatty.irrational_fraenkelAlpha (le_refl 1)
  cases hwk : w k with
  | false =>
    obtain ⟨m, hm1, hm⟩ := (hw k).mp hwk
    rw [Beatty.natSeq_def] at hm
    have hfl_lt : (m : ℝ) * Real.goldenRatio < (k : ℝ) + 2 := by
      have h := Nat.lt_floor_add_one ((m : ℝ) * Real.goldenRatio)
      rw [hm] at h
      push_cast at h
      linarith
    have hirr_m : Irrational ((m : ℝ) * Real.goldenRatio) :=
      Real.goldenRatio_irrational.natCast_mul (by omega)
    have hfl_le : (k : ℝ) + 1 < (m : ℝ) * Real.goldenRatio := by
      have hle := Nat.floor_le (mul_nonneg m.cast_nonneg hφ_pos.le)
      rw [hm] at hle
      have hs : ((k + 1 : ℕ) : ℝ) < (m : ℝ) * Real.goldenRatio :=
        lt_of_le_of_ne hle (hirr_m.ne_nat (k + 1)).symm
      push_cast at hs
      exact hs
    have hdiv_lo : (m : ℝ) - 1 < ((k : ℝ) + 1) / Real.goldenRatio := by
      rw [lt_div_iff₀ hφ_pos]
      nlinarith [hfl_lt, hφ_gt1]
    have hdiv_hi : ((k : ℝ) + 1) / Real.goldenRatio < (m : ℝ) :=
      (div_lt_iff₀ hφ_pos).mpr hfl_le
    have hc1 : ⌊((k : ℝ) + 1) / Real.goldenRatio⌋₊ = m - 1 := by
      rw [Nat.floor_eq_iff (div_nonneg (by positivity) hφ_pos.le),
        Nat.cast_sub hm1, Nat.cast_one]
      exact ⟨hdiv_lo.le, by rw [sub_add_cancel]; exact hdiv_hi⟩
    have hc2 : ⌊((k : ℝ) + 2) / Real.goldenRatio⌋₊ = m := by
      rw [Nat.floor_eq_iff (div_nonneg (by positivity) hφ_pos.le)]
      have hk2_lo : (m : ℝ) < ((k : ℝ) + 2) / Real.goldenRatio := by
        rw [lt_div_iff₀ hφ_pos]
        linarith
      have hk2_hi : ((k : ℝ) + 2) / Real.goldenRatio < (m : ℝ) + 1 := by
        rw [div_lt_iff₀ hφ_pos]
        nlinarith [hfl_le, hφ_gt1]
      exact ⟨hk2_lo.le, hk2_hi⟩
    simp only [hc1, hc2]
    change m = m - 1 + 1
    omega
  | true =>
    have hnot : ¬ ∃ m : ℕ, 1 ≤ m ∧ Beatty.natSeq Real.goldenRatio m = k + 1 := by
      intro h
      have hf := (hw k).mpr h
      rw [hwk] at hf
      cases hf
    obtain ⟨m, ⟨hm1, hmor⟩, _⟩ := Beatty.existsUnique_natSeq_pos hhrs hirr (Nat.succ_pos k)
    rcases hmor with hm_a | hm_b
    · exfalso
      apply hnot
      refine ⟨m, hm1, ?_⟩
      rwa [Beatty.fraenkelAlpha_one] at hm_a
    · rw [Beatty.fraenkelBeta_one, Beatty.natSeq_def,
        ← PaperLib.Nat.floor_mul_goldenRatio_add m] at hm_b
      set a : ℕ := ⌊(m : ℝ) * Real.goldenRatio⌋₊
      have ha1 : 1 ≤ a := Beatty.natSeq_pos hφ_gt1.le hm1
      have hlo_fl : ⌊(a : ℝ) * Real.goldenRatio⌋₊ = a + m - 1 :=
        PaperLib.Nat.floor_floor_mul_goldenRatio_mul_goldenRatio hm1
      have hhi_fl : ⌊((a + 1 : ℕ) : ℝ) * Real.goldenRatio⌋₊ = a + m + 1 :=
        PaperLib.Nat.floor_succ_floor_mul_goldenRatio_mul_goldenRatio m
      have hirr_a1 : Irrational (((a + 1 : ℕ) : ℝ) * Real.goldenRatio) :=
        Real.goldenRatio_irrational.natCast_mul (by omega)
      have h_a_lt : (a : ℝ) * Real.goldenRatio < (k : ℝ) + 1 := by
        have hlt := Nat.lt_floor_add_one ((a : ℝ) * Real.goldenRatio)
        rw [hlo_fl] at hlt
        have hcast : ((a + m - 1 : ℕ) : ℝ) + 1 = ((k + 1 : ℕ) : ℝ) := by
          have : a + m - 1 + 1 = k + 1 := by omega
          exact_mod_cast this
        rw [hcast] at hlt
        push_cast at hlt
        exact hlt
      have h_lt_a1 : (k : ℝ) + 2 < ((a : ℝ) + 1) * Real.goldenRatio := by
        have hle := Nat.floor_le (mul_nonneg (Nat.cast_nonneg (a + 1)) hφ_pos.le)
        rw [hhi_fl] at hle
        have hcast : ((a + m + 1 : ℕ) : ℝ) = ((k + 2 : ℕ) : ℝ) := by
          have : a + m + 1 = k + 2 := by omega
          exact_mod_cast this
        rw [hcast] at hle
        have hs : ((k + 2 : ℕ) : ℝ) < ((a + 1 : ℕ) : ℝ) * Real.goldenRatio :=
          lt_of_le_of_ne hle (hirr_a1.ne_nat (k + 2)).symm
        push_cast at hs
        exact hs
      have hdiv1_lo : (a : ℝ) < ((k : ℝ) + 1) / Real.goldenRatio :=
        (lt_div_iff₀ hφ_pos).mpr h_a_lt
      have hdiv1_hi : ((k : ℝ) + 1) / Real.goldenRatio < (a : ℝ) + 1 := by
        rw [div_lt_iff₀ hφ_pos]
        linarith
      have hdiv2_lo : (a : ℝ) < ((k : ℝ) + 2) / Real.goldenRatio := by
        rw [lt_div_iff₀ hφ_pos]
        linarith
      have hdiv2_hi : ((k : ℝ) + 2) / Real.goldenRatio < (a : ℝ) + 1 :=
        (div_lt_iff₀ hφ_pos).mpr h_lt_a1
      have hc1 : ⌊((k : ℝ) + 1) / Real.goldenRatio⌋₊ = a := by
        rw [Nat.floor_eq_iff (div_nonneg (by positivity) hφ_pos.le)]
        exact ⟨hdiv1_lo.le, hdiv1_hi⟩
      have hc2 : ⌊((k : ℝ) + 2) / Real.goldenRatio⌋₊ = a := by
        rw [Nat.floor_eq_iff (div_nonneg (by positivity) hφ_pos.le)]
        exact ⟨hdiv2_lo.le, hdiv2_hi⟩
      simp [hc1, hc2]

private lemma beatty_indicator_prefix_fixed (N : ℕ) (w : ℕ → Bool)
    (hw : ∀ j : ℕ, w j = false ↔ ∃ m : ℕ, 1 ≤ m ∧ Beatty.natSeq Real.goldenRatio m = j + 1) :
    fibonacciSubst (List.ofFn (fun i : Fin N ↦ w i)) =
      List.ofFn (fun i : Fin (N + ⌊((N : ℝ) + 1) / Real.goldenRatio⌋₊) ↦ w i) := by
  let c : ℕ → ℕ := fun k ↦ ⌊((k : ℝ) + 1) / Real.goldenRatio⌋₊
  have hφ_pos : 0 < Real.goldenRatio := Real.goldenRatio_pos
  have hφ_gt1 : 1 < Real.goldenRatio := Real.one_lt_goldenRatio
  have hc0 : c 0 = 0 := by
    dsimp [c]
    rw [Nat.floor_eq_iff (div_nonneg (by positivity) hφ_pos.le)]
    simp only [Nat.cast_zero, zero_add]
    exact ⟨div_nonneg zero_le_one hφ_pos.le, (div_lt_one hφ_pos).mpr hφ_gt1⟩
  have hhrs := Beatty.holderConjugate_fraenkel 1
  have hirr := Beatty.irrational_fraenkelAlpha (le_refl 1)
  have hdisj := Beatty.disjoint_natSeq_pos hhrs hirr
  induction N with
  | zero =>
    change fibonacciSubst [] = List.ofFn (fun i : Fin (0 + c 0) ↦ w i)
    simp [fibonacciSubst_nil, hc0]
  | succ k ih =>
    have hsplit : List.ofFn (fun i : Fin (k + 1) ↦ w i) =
        List.ofFn (fun i : Fin k ↦ w i) ++ [w k] := (ofFn_append_singleton w k).symm
    have hstep := floor_div_goldenRatio_succ_step k w hw
    have hc_succ : c (k + 1) = c k + if w k then 0 else 1 := by
      dsimp [c]
      rw [Nat.cast_add, Nat.cast_one, add_assoc, one_add_one_eq_two]
      exact hstep
    rw [hsplit, fibonacciSubst_append, ih]
    cases hwk : w k with
    | false =>
      obtain ⟨m, hm1, hm⟩ := (hw k).mp hwk
      rw [Beatty.natSeq_def] at hm
      have hfl_lt : (m : ℝ) * Real.goldenRatio < (k : ℝ) + 2 := by
        have h := Nat.lt_floor_add_one ((m : ℝ) * Real.goldenRatio)
        rw [hm] at h
        push_cast at h
        linarith
      have hirr_m : Irrational ((m : ℝ) * Real.goldenRatio) :=
        Real.goldenRatio_irrational.natCast_mul (by omega)
      have hfl_le : (k : ℝ) + 1 < (m : ℝ) * Real.goldenRatio := by
        have hle := Nat.floor_le (mul_nonneg m.cast_nonneg hφ_pos.le)
        rw [hm] at hle
        have hs : ((k + 1 : ℕ) : ℝ) < (m : ℝ) * Real.goldenRatio :=
          lt_of_le_of_ne hle (hirr_m.ne_nat (k + 1)).symm
        push_cast at hs
        exact hs
      have hck : c k = m - 1 := by
        dsimp [c]
        rw [Nat.floor_eq_iff (div_nonneg (by positivity) hφ_pos.le),
          Nat.cast_sub hm1, Nat.cast_one, sub_add_cancel]
        refine ⟨((lt_div_iff₀ hφ_pos).mpr ?_).le, (div_lt_iff₀ hφ_pos).mpr hfl_le⟩
        nlinarith [hfl_lt, hφ_gt1]
      have hm_fl_pos : 1 ≤ Beatty.natSeq Real.goldenRatio m := Beatty.natSeq_pos hφ_gt1.le hm1
      have hwp0 : w (k + c k) = false := by
        rw [hw]
        refine ⟨Beatty.natSeq Real.goldenRatio m, hm_fl_pos, ?_⟩
        rw [Beatty.natSeq_def, Beatty.natSeq_def,
          PaperLib.Nat.floor_floor_mul_goldenRatio_mul_goldenRatio hm1]
        omega
      have hwp1 : w (k + c k + 1) = true := by
        by_contra hf
        have hfa : w (k + c k + 1) = false := Bool.eq_false_iff.mpr hf
        obtain ⟨r, hr1, hr⟩ := (hw (k + c k + 1)).mp hfa
        have hmem_a : k + c k + 1 + 1 ∈ Beatty.natSeq (Beatty.fraenkelAlpha 1) '' Set.Ioi 0 :=
          ⟨r, hr1, by rw [Beatty.fraenkelAlpha_one]; exact hr⟩
        have hmem_b : k + c k + 1 + 1 ∈ Beatty.natSeq (Beatty.fraenkelBeta 1) '' Set.Ioi 0 := by
          refine ⟨m, hm1, ?_⟩
          rw [Beatty.fraenkelBeta_one, Beatty.natSeq_def,
            ← PaperLib.Nat.floor_mul_goldenRatio_add m]
          omega
        exact Set.disjoint_left.mp hdisj hmem_a hmem_b
      have hlen_eq : k + 1 + c (k + 1) = k + c k + 1 + 1 := by
        rw [hc_succ, hwk]
        simp only [Bool.false_eq_true, ↓reduceIte]
        omega
      have hpair :
          [w (k + c k), w (k + c k + 1)] = [w (k + c k)] ++ [w (k + c k + 1)] := rfl
      simp only [fibonacciSubst_cons, Bool.false_eq_true, ↓reduceIte, fibonacciSubst_nil,
        append_nil]
      rw [← hwp0, ← hwp1, hpair, ← List.append_assoc,
        ofFn_append_singleton w (k + c k), ofFn_append_singleton w (k + c k + 1)]
      exact ofFn_prefix_congr w hlen_eq.symm
    | true =>
      have hnot : ¬ ∃ m : ℕ, 1 ≤ m ∧ Beatty.natSeq Real.goldenRatio m = k + 1 := by
        intro h
        have hf := (hw k).mpr h
        rw [hwk] at hf
        cases hf
      obtain ⟨m, ⟨hm1, hmor⟩, _⟩ := Beatty.existsUnique_natSeq_pos hhrs hirr (Nat.succ_pos k)
      have hm_b : Beatty.natSeq (Real.goldenRatio ^ 2) m = k + 1 := by
        rcases hmor with h1 | h2
        · exfalso
          apply hnot
          refine ⟨m, hm1, ?_⟩
          rwa [Beatty.fraenkelAlpha_one] at h1
        · rwa [Beatty.fraenkelBeta_one] at h2
      rw [Beatty.natSeq_def, ← PaperLib.Nat.floor_mul_goldenRatio_add m] at hm_b
      set a : ℕ := ⌊(m : ℝ) * Real.goldenRatio⌋₊
      have ha1 : 1 ≤ a := Beatty.natSeq_pos hφ_gt1.le hm1
      have hlo_fl : ⌊(a : ℝ) * Real.goldenRatio⌋₊ = a + m - 1 :=
        PaperLib.Nat.floor_floor_mul_goldenRatio_mul_goldenRatio hm1
      have hhi_fl : ⌊((a + 1 : ℕ) : ℝ) * Real.goldenRatio⌋₊ = a + m + 1 :=
        PaperLib.Nat.floor_succ_floor_mul_goldenRatio_mul_goldenRatio m
      have hirr_a1 : Irrational (((a + 1 : ℕ) : ℝ) * Real.goldenRatio) :=
        Real.goldenRatio_irrational.natCast_mul (by omega)
      have h_a_lt : (a : ℝ) * Real.goldenRatio < (k : ℝ) + 1 := by
        have hlt := Nat.lt_floor_add_one ((a : ℝ) * Real.goldenRatio)
        rw [hlo_fl] at hlt
        have hcast : ((a + m - 1 : ℕ) : ℝ) + 1 = ((k + 1 : ℕ) : ℝ) := by
          have : a + m - 1 + 1 = k + 1 := by omega
          exact_mod_cast this
        rw [hcast] at hlt
        push_cast at hlt
        exact hlt
      have h_lt_a1 : (k : ℝ) + 1 < ((a : ℝ) + 1) * Real.goldenRatio := by
        have hle := Nat.floor_le (mul_nonneg (Nat.cast_nonneg (a + 1)) hφ_pos.le)
        rw [hhi_fl] at hle
        have hcast : ((a + m + 1 : ℕ) : ℝ) = ((k + 2 : ℕ) : ℝ) := by
          have : a + m + 1 = k + 2 := by omega
          exact_mod_cast this
        rw [hcast] at hle
        have hs : ((k + 2 : ℕ) : ℝ) < ((a + 1 : ℕ) : ℝ) * Real.goldenRatio :=
          lt_of_le_of_ne hle (hirr_a1.ne_nat (k + 2)).symm
        push_cast at hs
        linarith
      have hck : c k = a := by
        dsimp [c]
        rw [Nat.floor_eq_iff (div_nonneg (by positivity) hφ_pos.le)]
        exact ⟨((lt_div_iff₀ hφ_pos).mpr h_a_lt).le, (div_lt_iff₀ hφ_pos).mpr h_lt_a1⟩
      have hwp0 : w (k + c k) = false := by
        rw [hw]
        refine ⟨a + m, by omega, ?_⟩
        rw [Beatty.natSeq_def, Beatty.floor_add_floor_mul_goldenRatio m]
        change 2 * a + m = k + c k + 1
        omega
      have hlen_eq : k + 1 + c (k + 1) = k + c k + 1 := by
        rw [hc_succ, hwk]
        simp only [↓reduceIte, add_zero]
        omega
      simp only [fibonacciSubst_cons, ↓reduceIte, fibonacciSubst_nil, append_nil]
      rw [← hwp0, ofFn_append_singleton w (k + c k)]
      exact ofFn_prefix_congr w hlen_eq.symm

/-- **Stolarsky–Beatty characterization of the Fibonacci word**: `List.fibonacciWord k = false`
if and only if `k + 1 = Beatty.natSeq Real.goldenRatio m` for some `m ≥ 1`. -/
theorem fibonacciWord_eq_false_iff_exists_beatty (k : ℕ) :
    fibonacciWord k = false ↔ ∃ m : ℕ, 1 ≤ m ∧ k + 1 = Beatty.natSeq Real.goldenRatio m := by
  classical
  let w : ℕ → Bool := fun j ↦
    if ∃ m : ℕ, 1 ≤ m ∧ Beatty.natSeq Real.goldenRatio m = j + 1 then false else true
  have hw : ∀ j : ℕ, w j = false ↔ ∃ m : ℕ, 1 ≤ m ∧ Beatty.natSeq Real.goldenRatio m = j + 1 := by
    intro j
    dsimp [w]
    split_ifs with h
    · exact ⟨fun _ ↦ h, fun _ ↦ rfl⟩
    · exact ⟨by simp, fun hj ↦ absurd hj h⟩
  have hiter : ∀ n : ℕ,
      fibonacciWordIter n = List.ofFn (fun i : Fin (Nat.fib (n + 2)) ↦ w i) := by
    intro n
    induction n with
    | zero =>
      rw [fibonacciWordIter_zero]
      refine List.ext_getElem (by simp) fun i hi₁ hi₂ ↦ ?_
      have hi0 : i = 0 := by simp at hi₁; omega
      subst hi0
      rw [List.getElem_singleton, List.getElem_ofFn]
      symm
      rw [hw]
      refine ⟨1, le_rfl, ?_⟩
      rw [← Beatty.fraenkelAlpha_one]
      exact Beatty.natSeq_fraenkelAlpha_one_values.2.1
    | succ n ih =>
      have hsub := beatty_indicator_prefix_fixed (Nat.fib (n + 2)) w hw
      rw [← ih, ← fibonacciWordIter_succ] at hsub
      have hlen1 : (fibonacciWordIter (n + 1)).length = Nat.fib (n + 1 + 2) :=
        length_fibonacciWordIter (n + 1)
      have hlen2 :
          (List.ofFn (fun i : Fin (Nat.fib (n + 2) +
            ⌊((Nat.fib (n + 2) : ℝ) + 1) / Real.goldenRatio⌋₊) ↦ w i)).length =
              Nat.fib (n + 2) + ⌊((Nat.fib (n + 2) : ℝ) + 1) / Real.goldenRatio⌋₊ :=
        List.length_ofFn
      have hlen : Nat.fib (n + 2) + ⌊((Nat.fib (n + 2) : ℝ) + 1) / Real.goldenRatio⌋₊ =
          Nat.fib (n + 1 + 2) := by
        rw [← hlen2, ← hsub, hlen1]
      rw [hsub]
      exact ofFn_prefix_congr w hlen
  have hk_lt : k < (fibonacciWordIter k).length := by
    rw [length_fibonacciWordIter]
    exact lt_fib_add_two_beatty k
  have hwk : fibonacciWord k = w k := by
    rw [fibonacciWord_eq_getElem hk_lt]
    have hget := congrArg (fun l ↦ l[k]?) (hiter k)
    have hlt_fib : k < Nat.fib (k + 2) := lt_fib_add_two_beatty k
    rw [List.getElem?_eq_getElem hk_lt, List.getElem?_eq_getElem (by simpa)] at hget
    rw [List.getElem_ofFn] at hget
    exact Option.some.inj hget
  rw [hwk, hw]
  exact ⟨fun ⟨m, hm, heq⟩ ↦ ⟨m, hm, heq.symm⟩, fun ⟨m, hm, heq⟩ ↦ ⟨m, hm, heq.symm⟩⟩

/-- Complementary Beatty characterization: `List.fibonacciWord k = true` if and only if `k + 1` is
not of the form `Beatty.natSeq Real.goldenRatio m` for any `m ≥ 1`. -/
theorem fibonacciWord_eq_true_iff_not_exists_beatty (k : ℕ) :
    fibonacciWord k = true ↔ ¬ ∃ m : ℕ, 1 ≤ m ∧ k + 1 = Beatty.natSeq Real.goldenRatio m := by
  rw [← Bool.not_eq_false, (fibonacciWord_eq_false_iff_exists_beatty k).not]

/-- Upper Beatty characterization of `List.fibonacciWord`: `List.fibonacciWord k = true` if and
only if `k + 1 = Beatty.natSeq (Real.goldenRatio ^ 2) m` for some `m ≥ 1`. -/
theorem fibonacciWord_eq_true_iff_exists_beattySq (k : ℕ) :
    fibonacciWord k = true ↔
      ∃ m : ℕ, 1 ≤ m ∧ k + 1 = Beatty.natSeq (Real.goldenRatio ^ 2) m := by
  have hhrs := Beatty.holderConjugate_fraenkel 1
  have hirr := Beatty.irrational_fraenkelAlpha (le_refl 1)
  have hdisj := Beatty.disjoint_natSeq_pos hhrs hirr
  rw [fibonacciWord_eq_true_iff_not_exists_beatty]
  constructor
  · intro hnot
    obtain ⟨m, ⟨hm1, hmor⟩, _⟩ := Beatty.existsUnique_natSeq_pos hhrs hirr (Nat.succ_pos k)
    rcases hmor with ha | hb
    · exfalso
      apply hnot
      refine ⟨m, hm1, ?_⟩
      rw [Beatty.fraenkelAlpha_one] at ha
      exact ha.symm
    · refine ⟨m, hm1, ?_⟩
      rw [Beatty.fraenkelBeta_one] at hb
      exact hb.symm
  · rintro ⟨m, hm1, hm⟩ ⟨r, hr1, hr⟩
    have hmem_a : k + 1 ∈ Beatty.natSeq (Beatty.fraenkelAlpha 1) '' Set.Ioi 0 :=
      ⟨r, hr1, by rw [Beatty.fraenkelAlpha_one]; exact hr.symm⟩
    have hmem_b : k + 1 ∈ Beatty.natSeq (Beatty.fraenkelBeta 1) '' Set.Ioi 0 :=
      ⟨m, hm1, by rw [Beatty.fraenkelBeta_one]; exact hm.symm⟩
    exact Set.disjoint_left.mp hdisj hmem_a hmem_b

end List

namespace Beatty

/-- Neighbor property for complementary golden-ratio Beatty sequences: if `1 ≤ n` and `n` is not
in `{Beatty.natSeq Real.goldenRatio m | m ≥ 1}`, then both `n + 1` and `n - 1` belong to
`{Beatty.natSeq Real.goldenRatio m | m ≥ 1}`. -/
theorem exists_beatty_add_one_and_sub_one_of_not_mem {n : ℕ} (hn : 1 ≤ n)
    (hnot : ¬ ∃ m : ℕ, 1 ≤ m ∧ natSeq Real.goldenRatio m = n) :
    (∃ m' : ℕ, 1 ≤ m' ∧ natSeq Real.goldenRatio m' = n + 1) ∧
      (∃ m'' : ℕ, 1 ≤ m'' ∧ natSeq Real.goldenRatio m'' = n - 1) := by
  have ht : List.fibonacciWord (n - 1) = true := by
    rw [List.fibonacciWord_eq_true_iff_not_exists_beatty, Nat.sub_add_cancel hn]
    exact fun ⟨m, hm1, hm⟩ ↦ hnot ⟨m, hm1, hm.symm⟩
  have hn2 : 2 ≤ n := by
    by_contra hlt
    have hn1 : n = 1 := by omega
    subst hn1
    have hf : List.fibonacciWord 0 = false := List.fibonacciWord_zero
    rw [hf] at ht
    cases ht
  obtain ⟨hprev, hnext⟩ := List.fibonacciWord_pred_succ_of_true (by omega) ht
  have hp := (List.fibonacciWord_eq_false_iff_exists_beatty (n - 1 - 1)).mp hprev
  have hs := (List.fibonacciWord_eq_false_iff_exists_beatty (n - 1 + 1)).mp hnext
  refine ⟨?_, ?_⟩
  · obtain ⟨m', hm1, hm'⟩ := hs
    refine ⟨m', hm1, ?_⟩
    omega
  · obtain ⟨m'', hm1, hm''⟩ := hp
    refine ⟨m'', hm1, ?_⟩
    omega

end Beatty
