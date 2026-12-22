module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import TauCeti.Combinatorics.Young.Partitions
public import TauCeti.RepresentationTheory.Symmetric.Specht.Character

import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Nat.Log
import PaperLib.RepresentationTheory.SymmetricGroup.RoichmanAbacus
import PaperLib.RepresentationTheory.SymmetricGroup.RoichmanCorner
import PaperLib.RepresentationTheory.SymmetricGroup.RoichmanFinite
import PaperLib.RepresentationTheory.SymmetricGroup.RoichmanRimHook
import PaperLib.RepresentationTheory.SymmetricGroup.RoichmanTwoStep
import TauCeti.Combinatorics.Young.Diagram
import TauCeti.RepresentationTheory.Symmetric.Specht.StandardBasis

/-!
# Bulk Character Ratio Decay for Roichman's Theorem

This module proves the bulk regime (`max(μ_1, (μᵀ)_1) ≤ (999 / 1000) * n` with
`n ≥ 80000 * 2 ^ 17`) of Roichman's (1996) uniform character ratio bound:

- `PaperLib.Roichman.roichman_bulk_bound`: for every `n ≥ 80000 * 2 ^ 17`, every partition `μ ⊢ n`
  with `1000 * rowLen 0 ≤ 999 * n` and `1000 * colLen 0 ≤ 999 * n`, and every permutation
  `σ : Equiv.Perm (Fin n)`,
  $$\left|\frac{\chi^\mu(\sigma)}{\chi^\mu(1)}\right|
    \le \left(\frac{999}{1000}\right)^{10^{-11} \, |\mathrm{supp}(\sigma)|}.$$

The proof combines:
1. Monotonicity and multiplicative tail bounds for `PaperLib.Roichman.rimHookWeight`.
2. Iterated abacus doubling `W(D; 2^(t+1) :: rs) ≤ W(D; replicate (2^t) 2 ++ rs)` and repeated
   `[2, 2]`-pair decay from `RoichmanTwoStep.rimHookWeight_two_two_le`.
3. Unified single-cycle bulk decay for `3 ≤ r ≤ D.card / 8000` (combining `RoichmanTwoStep` for
   `r < 4 * 2 ^ 17` and `RoichmanAbacus.rimHookWeight_large_cycle_le` for `r ≥ 4 * 2 ^ 17`).
4. Case splitting on `σ.cycleType`: support `≤ 2` (transposition bound), a big cycle
   `r ≥ n / 16000`, 2-cycle dominance (`2 * twos.sum ≥ k`), and `≥ 3`-cycle dominance
   (`2 * ge3s.sum ≥ k`) via maximal bounded-sum prefixes.

## References

- Y. Roichman, *Upper bound on the characters of the symmetric groups*, Invent. Math. **125**
  (1996), 451–485.
-/

public section

open scoped BigOperators Nat

namespace PaperLib.Roichman

open YoungDiagram TauCeti

/-! ### 1. List Monotonicity and Tail-Multiplicativity of `rimHookWeight` -/

/-- Removing additional cycles can only decrease `rimHookWeight`. -/
private theorem rimHookWeight_append_le_left (D : YoungDiagram) (xs ys : List ℕ) :
    rimHookWeight D (xs ++ ys) ≤ rimHookWeight D xs := by
  induction xs generalizing D with
  | nil =>
    simpa [rimHookWeight_nil] using rimHookWeight_le_standardCount D ys
  | cons r rs ih =>
    simp only [List.cons_append, rimHookWeight_cons]
    exact Finset.sum_le_sum fun ν _ => ih ν

/-- Tail monotonicity of `rimHookWeight`: a uniform bound after removing `xs` lifts to `D`. -/
private theorem rimHookWeight_append_mono {D : YoungDiagram} {xs ys₁ ys₂ : List ℕ}
    (h : ∀ E : YoungDiagram, E ≤ D → E.card + xs.sum = D.card →
      rimHookWeight E ys₁ ≤ rimHookWeight E ys₂) :
    rimHookWeight D (xs ++ ys₁) ≤ rimHookWeight D (xs ++ ys₂) := by
  induction xs generalizing D with
  | nil => exact h D le_rfl (by simp)
  | cons r rs ih =>
    simp only [List.cons_append, rimHookWeight_cons]
    refine Finset.sum_le_sum fun ν hν => ih fun E hE hcard => ?_
    obtain ⟨hrim, hνcard⟩ := mem_rimHookRemovals.mp hν
    exact h E (hE.trans hrim.le) (by simp only [List.sum_cons]; omega)

/-- Real-valued multiplicative tail bound for `rimHookWeight`. -/
private theorem rimHookWeight_append_le_mul {D : YoungDiagram} {xs ys : List ℕ} {α : ℝ}
    (h : ∀ E : YoungDiagram, E ≤ D → E.card + xs.sum = D.card →
      (rimHookWeight E ys : ℝ) ≤ α * (TauCeti.standardCount E : ℝ)) :
    (rimHookWeight D (xs ++ ys) : ℝ) ≤ α * (rimHookWeight D xs : ℝ) := by
  induction xs generalizing D with
  | nil =>
    simpa [rimHookWeight_nil] using h D le_rfl (by simp)
  | cons r rs ih =>
    simp only [List.cons_append, rimHookWeight_cons, Nat.cast_sum, Finset.mul_sum]
    refine Finset.sum_le_sum fun ν hν => ih fun E hE hcard => ?_
    obtain ⟨hrim, hνcard⟩ := mem_rimHookRemovals.mp hν
    exact h E (hE.trans hrim.le) (by simp only [List.sum_cons]; omega)

/-- Iterated abacus doubling: a cycle of length `2^(t+1)` is bounded by `2^t` two-cycles. -/
private theorem rimHookWeight_two_pow_cons_le (D : YoungDiagram) (t : ℕ) (rs : List ℕ) :
    rimHookWeight D (2 ^ (t + 1) :: rs) ≤ rimHookWeight D (List.replicate (2 ^ t) 2 ++ rs) := by
  induction t generalizing D rs with
  | zero => simp
  | succ k ih =>
    have hpow : 2 ^ (k + 2) = 2 * 2 ^ (k + 1) := by ring
    have hpos : 1 ≤ 2 ^ (k + 1) := Nat.one_le_two_pow
    have h1 : rimHookWeight D (2 ^ (k + 2) :: rs) ≤
        rimHookWeight D (2 ^ (k + 1) :: 2 ^ (k + 1) :: rs) := by
      rw [hpow]
      exact rimHookWeight_two_mul_cons_le D hpos rs
    have h2 : rimHookWeight D (2 ^ (k + 1) :: 2 ^ (k + 1) :: rs) ≤
        rimHookWeight D (List.replicate (2 ^ k) 2 ++ (2 ^ (k + 1) :: rs)) :=
      ih D (2 ^ (k + 1) :: rs)
    have h3 : rimHookWeight D (List.replicate (2 ^ k) 2 ++ (2 ^ (k + 1) :: rs)) ≤
        rimHookWeight D (List.replicate (2 ^ k) 2 ++ (List.replicate (2 ^ k) 2 ++ rs)) :=
      rimHookWeight_append_mono fun E _ _ => ih E rs
    have hrep : List.replicate (2 ^ k) 2 ++ (List.replicate (2 ^ k) 2 ++ rs) =
        List.replicate (2 ^ (k + 1)) 2 ++ rs := by
      rw [← List.append_assoc, ← List.replicate_add]
      have : 2 ^ k + 2 ^ k = 2 ^ (k + 1) := by ring
      rw [this]
    rw [hrep] at h3
    exact h1.trans (h2.trans h3)

/-! ### 2. Bulk Sub-diagram Persistence and Elementary Exponential Comparisons -/

/-- Removing at most `D.card / 4000` cells from a bulk diagram preserves the `1999 / 2000` bulk
hypotheses of `rimHookWeight_two_two_le` and `rimHookWeight_single_le_of_ge_three`. -/
private theorem bulk_subdiagram_hyp {D E : YoungDiagram} (hcard : 200 ≤ D.card)
    (hrow : 1000 * D.rowLen 0 ≤ 999 * D.card)
    (hcol : 1000 * D.colLen 0 ≤ 999 * D.card)
    (hE : E ≤ D) (hrem : 4000 * (D.card - E.card) ≤ D.card) :
    100 ≤ E.card ∧ 2000 * E.rowLen 0 ≤ 1999 * E.card ∧ 2000 * E.colLen 0 ≤ 1999 * E.card := by
  have hEcard_le : E.card ≤ D.card := Finset.card_le_card hE
  have hEr : E.rowLen 0 ≤ D.rowLen 0 := rowLen_le_of_le hE 0
  have hEc : E.colLen 0 ≤ D.colLen 0 := colLen_le_of_le hE 0
  refine ⟨by omega, ?_, ?_⟩
  · have h4E : 3999 * D.card ≤ 4000 * E.card := by omega
    have h2r : 2000 * E.rowLen 0 ≤ 1998 * D.card := by omega
    omega
  · have h4E : 3999 * D.card ≤ 4000 * E.card := by omega
    have h2c : 2000 * E.colLen 0 ≤ 1998 * D.card := by omega
    omega

/-- Repeated `[2, 2]`-pair decay from any sub-diagram `E ≤ D` as long as total removed cells from
`D` remain at most `D.card / 4000`. -/
private theorem rimHookWeight_replicate_two_le {D E : YoungDiagram} (hcard : 200 ≤ D.card)
    (hrow : 1000 * D.rowLen 0 ≤ 999 * D.card)
    (hcol : 1000 * D.colLen 0 ≤ 999 * D.card)
    (hE : E ≤ D) (m : ℕ) (hrem : 4000 * ((D.card - E.card) + 4 * m) ≤ D.card) :
    (rimHookWeight E (List.replicate (2 * m) 2) : ℝ) ≤
      (3999 / 4000 : ℝ) ^ m * (TauCeti.standardCount E : ℝ) := by
  induction m with
  | zero => simp [rimHookWeight_nil]
  | succ k ih =>
    have hrep : List.replicate (2 * (k + 1)) 2 = List.replicate (2 * k) 2 ++ [2, 2] := by
      have : 2 * (k + 1) = 2 * k + 2 := by omega
      rw [this, List.replicate_add]
      rfl
    rw [hrep]
    have hsum_rep : (List.replicate (2 * k) 2).sum = 4 * k := by
      rw [List.sum_replicate]; simp; omega
    have htail : (rimHookWeight E (List.replicate (2 * k) 2 ++ [2, 2]) : ℝ) ≤
        (3999 / 4000 : ℝ) * (rimHookWeight E (List.replicate (2 * k) 2) : ℝ) := by
      refine rimHookWeight_append_le_mul fun F hFE hFcard => ?_
      have hFD : F ≤ D := hFE.trans hE
      have hE_le : E.card ≤ D.card := Finset.card_le_card hE
      have hF_rem : 4000 * (D.card - F.card) ≤ D.card := by omega
      obtain ⟨hFc, hFr, hFco⟩ := bulk_subdiagram_hyp hcard hrow hcol hFD hF_rem
      exact rimHookWeight_two_two_le hFc hFr hFco
    have hih := ih (by omega)
    calc
      (rimHookWeight E (List.replicate (2 * k) 2 ++ [2, 2]) : ℝ)
        ≤ (3999 / 4000 : ℝ) * (rimHookWeight E (List.replicate (2 * k) 2) : ℝ) := htail
      _ ≤ (3999 / 4000 : ℝ) * ((3999 / 4000 : ℝ) ^ k * (TauCeti.standardCount E : ℝ)) :=
          mul_le_mul_of_nonneg_left hih (by norm_num)
      _ = (3999 / 4000 : ℝ) ^ (k + 1) * (TauCeti.standardCount E : ℝ) := by ring

/-- Elementary bound: `3 * (3999 / 4000) ^ 8000 ≤ 1`. -/
private theorem three_mul_pow_8000_le_one : (3 : ℝ) * (3999 / 4000 : ℝ) ^ 8000 ≤ 1 := by
  have hstep : (3999 / 4000 : ℝ) ≤ Real.exp (-1 / 4000 : ℝ) := by
    have h := Real.add_one_le_exp (-1 / 4000 : ℝ)
    linarith
  have hpow : (3999 / 4000 : ℝ) ^ (8000 : ℕ) ≤ Real.exp (-2 : ℝ) := by
    calc
      (3999 / 4000 : ℝ) ^ (8000 : ℕ)
        ≤ (Real.exp (-1 / 4000 : ℝ)) ^ (8000 : ℕ) :=
            pow_le_pow_left₀ (by norm_num) hstep 8000
      _ = Real.exp ((8000 : ℕ) * (-1 / 4000 : ℝ)) := (Real.exp_natCast_mul _ _).symm
      _ = Real.exp (-2 : ℝ) := by congr 1; norm_num
  have hexp1 : (2 : ℝ) ≤ Real.exp 1 := by
    have h := Real.add_one_le_exp (1 : ℝ)
    linarith
  have hexp2 : (4 : ℝ) ≤ Real.exp 2 := by
    have hsq : (2 : ℝ) ^ 2 ≤ (Real.exp 1) ^ 2 := pow_le_pow_left₀ (by norm_num) hexp1 2
    rw [← Real.exp_natCast_mul] at hsq
    norm_num at hsq ⊢
    exact hsq
  have hinv : Real.exp (-2 : ℝ) ≤ 1 / 4 := by
    rw [Real.exp_neg, one_div]
    exact inv_anti₀ (by norm_num) hexp2
  calc
    (3 : ℝ) * (3999 / 4000 : ℝ) ^ (8000 : ℕ)
      ≤ 3 * Real.exp (-2 : ℝ) := mul_le_mul_of_nonneg_left hpow (by norm_num)
    _ ≤ 3 * (1 / 4 : ℝ) := mul_le_mul_of_nonneg_left hinv (by norm_num)
    _ ≤ 1 := by norm_num

/-- Conversion from `(3999 / 4000) ^ m` to `(999 / 1000) ^ x` whenever `0 ≤ x` and `5 * x ≤ m`. -/
private theorem pow_3999_le_rpow_999 {m : ℕ} {x : ℝ} (hx0 : 0 ≤ x) (h5 : 5 * x ≤ (m : ℝ)) :
    (3999 / 4000 : ℝ) ^ m ≤ (999 / 1000 : ℝ) ^ x := by
  have h5base : (3999 / 4000 : ℝ) ^ (5 : ℕ) ≤ (999 / 1000 : ℝ) := by norm_num
  have h1 : (3999 / 4000 : ℝ) ^ m = (3999 / 4000 : ℝ) ^ (m : ℝ) := (Real.rpow_natCast _ _).symm
  rw [h1]
  calc
    (3999 / 4000 : ℝ) ^ (m : ℝ)
      ≤ (3999 / 4000 : ℝ) ^ (5 * x) :=
          Real.rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num) h5
    _ = ((3999 / 4000 : ℝ) ^ (5 : ℝ)) ^ x := Real.rpow_mul (by norm_num) 5 x
    _ = ((3999 / 4000 : ℝ) ^ (5 : ℕ)) ^ x := by norm_cast
    _ ≤ (999 / 1000 : ℝ) ^ x := Real.rpow_le_rpow (by positivity) h5base hx0

/-- Conversion from `7999 / 8000` to `(999 / 1000) ^ x` whenever `10 * x ≤ 1`. -/
private theorem frac_7999_le_rpow_999 {x : ℝ} (h10 : 10 * x ≤ 1) :
    (7999 / 8000 : ℝ) ≤ (999 / 1000 : ℝ) ^ x := by
  have h10base : (7999 / 8000 : ℝ) ^ (10 : ℕ) ≤ (999 / 1000 : ℝ) := by norm_num
  have h1 : (7999 / 8000 : ℝ) = ((7999 / 8000 : ℝ) ^ (10 : ℕ)) ^ ((1 : ℝ) / 10) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
    norm_num
  rw [h1]
  calc
    ((7999 / 8000 : ℝ) ^ (10 : ℕ)) ^ ((1 : ℝ) / 10)
      ≤ (999 / 1000 : ℝ) ^ ((1 : ℝ) / 10) :=
          Real.rpow_le_rpow (by positivity) h10base (by norm_num)
    _ ≤ (999 / 1000 : ℝ) ^ x :=
          Real.rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num) (by linarith)

/-- Given `2 * (4 * 2^t) ≤ r` with `16 ≤ t` and a sub-diagram `E ≤ D` with
`4000 * ((D.card - E.card) + 4 * 2^t) ≤ D.card`, we obtain
`rimHookWeight E [r] ≤ (3999 / 4000) ^ (2 ^ t / 2) * standardCount E`. -/
private theorem rimHookWeight_of_abacus_pow {D E : YoungDiagram} {r t : ℕ}
    (hcard : 200 ≤ D.card)
    (hrow : 1000 * D.rowLen 0 ≤ 999 * D.card)
    (hcol : 1000 * D.colLen 0 ≤ 999 * D.card)
    (hE : E ≤ D)
    (ht : 16 ≤ t)
    (h2s : 2 * (4 * 2 ^ t) ≤ r)
    (hrem : 4000 * ((D.card - E.card) + 4 * 2 ^ t) ≤ D.card) :
    (rimHookWeight E [r] : ℝ) ≤
      (3999 / 4000 : ℝ) ^ (2 ^ t / 2) * (TauCeti.standardCount E : ℝ) := by
  set m : ℕ := 2 ^ t
  set s : ℕ := 4 * m
  have hm_ge : 16000 ≤ m := by
    have h1 : 2 ^ 16 ≤ 2 ^ t := Nat.pow_le_pow_right (by omega) ht
    dsimp [m]; omega
  have hs_pos : 1 ≤ s := by dsimp [s, m]; omega
  have hstep1 := rimHookWeight_large_cycle_le E hs_pos h2s
  have hs_pow : s = 2 ^ ((t + 1) + 1) := by dsimp [s, m]; ring
  have h2m_eq : 2 ^ (t + 1) = 2 * m := by dsimp [m]; ring
  have hstep2 : (rimHookWeight E [s] : ℝ) ≤
      (rimHookWeight E (List.replicate (2 * m) 2) : ℝ) := by
    have hnat := rimHookWeight_two_pow_cons_le E (t + 1) []
    rw [← hs_pow, h2m_eq, List.append_nil] at hnat
    exact_mod_cast hnat
  have hstep3 := rimHookWeight_replicate_two_le hcard hrow hcol hE m hrem
  have hinv2 : (TauCeti.standardCount E : ℝ) / (2 : ℝ) ^ s ≤
      (3999 / 4000 : ℝ) ^ m * (TauCeti.standardCount E : ℝ) := by
    have hbase : (1 / 2 : ℝ) ^ s ≤ (3999 / 4000 : ℝ) ^ m := by
      have hs4 : (1 / 2 : ℝ) ^ s = ((1 / 2 : ℝ) ^ 4) ^ m := by
        dsimp [s]; rw [pow_mul]
      rw [hs4]
      exact pow_le_pow_left₀ (by norm_num) (by norm_num) m
    rw [div_eq_mul_inv, mul_comm, ← inv_pow, ← one_div]
    exact mul_le_mul_of_nonneg_right hbase (Nat.cast_nonneg _)
  have hcomb : (rimHookWeight E [r] : ℝ) ≤
      3 * (3999 / 4000 : ℝ) ^ m * (TauCeti.standardCount E : ℝ) := by
    linarith
  have hsplit : 3 * (3999 / 4000 : ℝ) ^ m ≤ (3999 / 4000 : ℝ) ^ (m / 2) := by
    have hm_split : m = 8000 + (m - 8000) := by omega
    have hm_half : m / 2 ≤ m - 8000 := by omega
    calc
      3 * (3999 / 4000 : ℝ) ^ m
        = (3 * (3999 / 4000 : ℝ) ^ (8000 : ℕ)) * (3999 / 4000 : ℝ) ^ (m - 8000) := by
            conv_lhs => rw [hm_split, pow_add]
            rw [mul_assoc]
      _ ≤ 1 * (3999 / 4000 : ℝ) ^ (m - 8000) :=
          mul_le_mul_of_nonneg_right three_mul_pow_8000_le_one (by positivity)
      _ = (3999 / 4000 : ℝ) ^ (m - 8000) := one_mul _
      _ ≤ (3999 / 4000 : ℝ) ^ (m / 2) :=
          pow_le_pow_of_le_one (by norm_num) (by norm_num) hm_half
  exact hcomb.trans (mul_le_mul_of_nonneg_right hsplit (Nat.cast_nonneg _))

/-! ### 3. Unified Single-Cycle Bulk Decay (`3 ≤ r ≤ D.card / 8000`) -/

/-- Unified single-cycle bulk decay: for `E ≤ D` with `8000 * (D.card - E.card) ≤ D.card` and
`3 ≤ r ≤ D.card / 8000`,
`(rimHookWeight E [r] : ℝ) ≤ (999 / 1000) ^ (r / (10 * 4 * 2^17)) * standardCount E`. -/
private theorem rimHookWeight_single_bulk_le {D E : YoungDiagram} {r : ℕ}
    (hcard : 80000 * 2 ^ 17 ≤ D.card)
    (hrow : 1000 * D.rowLen 0 ≤ 999 * D.card)
    (hcol : 1000 * D.colLen 0 ≤ 999 * D.card)
    (hE : E ≤ D) (hErem : 8000 * (D.card - E.card) ≤ D.card)
    (hr3 : 3 ≤ r) (hr_lt : 8000 * r ≤ D.card) :
    (rimHookWeight E [r] : ℝ) ≤
      (999 / 1000 : ℝ) ^ ((1 / (10 * 4 * (2 ^ 17 : ℝ))) * (r : ℝ)) *
        (TauCeti.standardCount E : ℝ) := by
  by_cases hsmall : r < 4 * 2 ^ 17
  · obtain ⟨hEc, hEr, hEco⟩ := bulk_subdiagram_hyp (by omega) hrow hcol hE (by omega)
    have hrE : r ≤ E.card := by
      have := Finset.card_le_card hE; omega
    have h1 := rimHookWeight_single_le_of_ge_three hEc hEr hEco hr3 hrE
    have hrR : (r : ℝ) ≤ 4 * (2 ^ 17 : ℝ) := by exact_mod_cast hsmall.le
    have h10 : 10 * ((1 / (10 * 4 * (2 ^ 17 : ℝ))) * (r : ℝ)) ≤ 1 := by
      have hpos : (0 : ℝ) < 4 * (2 ^ 17 : ℝ) := by positivity
      calc
        10 * ((1 / (10 * 4 * (2 ^ 17 : ℝ))) * (r : ℝ))
          = (r : ℝ) / (4 * (2 ^ 17 : ℝ)) := by ring
        _ ≤ 1 := (div_le_one hpos).mpr hrR
    have h2 := frac_7999_le_rpow_999 h10
    exact h1.trans (mul_le_mul_of_nonneg_right h2 (Nat.cast_nonneg _))
  · push Not at hsmall
    set L := Nat.log 2 (r / 2)
    have hL_ge : 18 ≤ L := by
      have h1 : 2 ^ 18 ≤ r / 2 := by omega
      exact (Nat.le_log_iff_pow_le (by omega) (by omega)).mpr h1
    set t := L - 2
    have ht_ge : 16 ≤ t := by omega
    have h4m_eq : 4 * 2 ^ t = 2 ^ L := by
      have : L = t + 2 := by omega
      rw [this, pow_add]; ring
    have hs_le : 4 * 2 ^ t ≤ r / 2 := by
      rw [h4m_eq]
      exact Nat.pow_log_le_self 2 (by omega)
    have h2s : 2 * (4 * 2 ^ t) ≤ r := by omega
    have hr_lt_2s : r / 2 < 2 * (4 * 2 ^ t) := by
      rw [h4m_eq]
      have h := Nat.lt_pow_succ_log_self (by omega : 1 < 2) (r / 2)
      rw [pow_succ, mul_comm] at h
      exact h
    have hrem : 4000 * ((D.card - E.card) + 4 * 2 ^ t) ≤ D.card := by omega
    have h1 := rimHookWeight_of_abacus_pow (by omega) hrow hcol hE ht_ge h2s hrem
    have h5x : 5 * ((1 / (10 * 4 * (2 ^ 17 : ℝ))) * (r : ℝ)) ≤ ((2 ^ t / 2 : ℕ) : ℝ) := by
      have h2t_pos : 2 ^ 16 ≤ 2 ^ t := Nat.pow_le_pow_right (by omega) ht_ge
      have hnat : r ≤ 100 * (2 ^ t / 2) := by omega
      have hrR : (r : ℝ) ≤ 100 * ((2 ^ t / 2 : ℕ) : ℝ) := by exact_mod_cast hnat
      have hcoeff : 5 * (1 / (10 * 4 * (2 ^ 17 : ℝ))) ≤ 1 / 100 := by norm_num
      nlinarith [Nat.cast_nonneg (α := ℝ) r]
    exact h1.trans (mul_le_mul_of_nonneg_right
      (pow_3999_le_rpow_999 (mul_nonneg (by norm_num) (Nat.cast_nonneg _)) h5x)
      (Nat.cast_nonneg _))

/-- Product of unified single-cycle bounds over a list of `≥ 3`-cycles of total sum
`≤ D.card / 8000`. -/
private theorem rimHookWeight_list_ge3_bulk_le {D E : YoungDiagram} (ps : List ℕ)
    (hcard : 80000 * 2 ^ 17 ≤ D.card)
    (hrow : 1000 * D.rowLen 0 ≤ 999 * D.card)
    (hcol : 1000 * D.colLen 0 ≤ 999 * D.card)
    (hE : E ≤ D)
    (hps : ∀ r ∈ ps, 3 ≤ r)
    (hsum : 8000 * ((D.card - E.card) + ps.sum) ≤ D.card) :
    (rimHookWeight E ps : ℝ) ≤
      (999 / 1000 : ℝ) ^ ((1 / (10 * 4 * (2 ^ 17 : ℝ))) * (ps.sum : ℝ)) *
        (TauCeti.standardCount E : ℝ) := by
  induction ps generalizing E with
  | nil => simp [rimHookWeight_nil]
  | cons r rs ih =>
    simp only [rimHookWeight_cons, Nat.cast_sum]
    have hr3 : 3 ≤ r := hps r (List.mem_cons_self ..)
    have hE_le : E.card ≤ D.card := Finset.card_le_card hE
    have hstep1 : ∑ ν ∈ rimHookRemovals E r, (rimHookWeight ν rs : ℝ) ≤
        (999 / 1000 : ℝ) ^ ((1 / (10 * 4 * (2 ^ 17 : ℝ))) * (rs.sum : ℝ)) *
          (rimHookWeight E [r] : ℝ) := by
      rw [rimHookWeight_cons]
      simp only [rimHookWeight_nil, Nat.cast_sum, Finset.mul_sum]
      refine Finset.sum_le_sum fun ν hν => ?_
      obtain ⟨hrim, hνcard⟩ := mem_rimHookRemovals.mp hν
      have hνD : ν ≤ D := hrim.le.trans hE
      have hνsum : 8000 * ((D.card - ν.card) + rs.sum) ≤ D.card := by
        simp only [List.sum_cons] at hsum; omega
      exact ih hνD (fun x hx => hps x (List.mem_cons_of_mem r hx)) hνsum
    have hstep2 := rimHookWeight_single_bulk_le hcard hrow hcol hE
      (by simp only [List.sum_cons] at hsum; omega) hr3
      (by simp only [List.sum_cons] at hsum; omega)
    calc
      ∑ ν ∈ rimHookRemovals E r, (rimHookWeight ν rs : ℝ)
        ≤ (999 / 1000 : ℝ) ^ ((1 / (10 * 4 * (2 ^ 17 : ℝ))) * (rs.sum : ℝ)) *
            (rimHookWeight E [r] : ℝ) := hstep1
      _ ≤ (999 / 1000 : ℝ) ^ ((1 / (10 * 4 * (2 ^ 17 : ℝ))) * (rs.sum : ℝ)) *
            ((999 / 1000 : ℝ) ^ ((1 / (10 * 4 * (2 ^ 17 : ℝ))) * (r : ℝ)) *
              (TauCeti.standardCount E : ℝ)) :=
          mul_le_mul_of_nonneg_left hstep2 (by positivity)
      _ = (999 / 1000 : ℝ) ^ ((1 / (10 * 4 * (2 ^ 17 : ℝ))) * ((r :: rs).sum : ℝ)) *
            (TauCeti.standardCount E : ℝ) := by
          rw [← mul_assoc, ← Real.rpow_add (by norm_num)]
          simp only [List.sum_cons, Nat.cast_add]
          congr 2
          ring

/-- Extract a maximal prefix `p` of `l` (whose elements all satisfy `2 * r ≤ B`) with `p.sum ≤ B`,
so either `p = l` (`q = []`) or `B < 2 * p.sum`. -/
private theorem exists_prefix_sum_between (l : List ℕ) (B : ℕ)
    (hlt : ∀ r ∈ l, 2 * r ≤ B) :
    ∃ p q : List ℕ, l = p ++ q ∧ p.sum ≤ B ∧ (q = [] ∨ B < 2 * p.sum) := by
  let S : Finset ℕ := (Finset.range (l.length + 1)).filter fun j => (l.take j).sum ≤ B
  have h0 : 0 ∈ S := by simp [S]
  have hS_ne : S.Nonempty := ⟨0, h0⟩
  let j := S.max' hS_ne
  have hj_mem : j ∈ S := Finset.max'_mem S hS_ne
  have hj_le : j ≤ l.length := by
    have := (Finset.mem_filter.mp hj_mem).1
    rw [Finset.mem_range] at this; omega
  have hj_sum : (l.take j).sum ≤ B := (Finset.mem_filter.mp hj_mem).2
  refine ⟨l.take j, l.drop j, (List.take_append_drop j l).symm, hj_sum, ?_⟩
  by_cases hfull : j = l.length
  · left; simp [hfull]
  · right
    have hj_lt : j < l.length := by omega
    have hnot : j + 1 ∉ S := fun hm => by
      have := Finset.le_max' S (j + 1) hm
      omega
    have hgt : B < (l.take (j + 1)).sum := by
      by_contra hle
      push Not at hle
      exact hnot (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hle⟩)
    have htake : l.take (j + 1) = l.take j ++ [l[j]] := List.take_succ_eq_append_getElem hj_lt
    rw [htake, List.sum_append, List.sum_singleton] at hgt
    have hlj : 2 * l[j] ≤ B := hlt l[j] (List.getElem_mem hj_lt)
    omega


/-! ### 4. Main Bulk Regime Theorem (`PaperLib.Roichman.roichman_bulk_bound`) -/

/-- **Roichman's character ratio bound in the bulk regime**: for every `n ≥ 80000 * 2 ^ 17`,
every partition `μ ⊢ n` satisfying `1000 * rowLen 0 ≤ 999 * n` and `1000 * colLen 0 ≤ 999 * n`,
and every permutation `σ ∈ S_n`,
`|(spechtChar μ σ : ℝ) / (spechtChar μ 1 : ℝ)| ≤ (999 / 1000) ^ (10⁻¹¹ * |supp(σ)|)`. -/
theorem roichman_bulk_bound {n : ℕ} (hn : 80000 * 2 ^ 17 ≤ n) (μ : n.Partition)
    (hrow : 1000 * (YoungDiagram.ofPartition μ).rowLen 0 ≤ 999 * n)
    (hcol : 1000 * (YoungDiagram.ofPartition μ).colLen 0 ≤ 999 * n)
    (σ : Equiv.Perm (Fin n)) :
    |(spechtChar μ σ : ℝ) / (spechtChar μ 1 : ℝ)| ≤
      (999 / 1000 : ℝ) ^ ((1 / (10 ^ 11 : ℝ)) * (σ.supportFinset.card : ℝ)) := by
  set D := YoungDiagram.ofPartition μ
  have hDcard : D.card = n := YoungDiagram.card_ofPartition μ
  have hrowD : 1000 * D.rowLen 0 ≤ 999 * D.card := by omega
  have hcolD : 1000 * D.colLen 0 ≤ 999 * D.card := by omega
  have hcardD : 80000 * 2 ^ 17 ≤ D.card := by omega
  have h1eq : (spechtChar μ 1 : ℝ) = (standardCount D : ℝ) := by
    rw [spechtChar_one, finrank_spechtModule]; rfl
  have hfpos : (0 : ℝ) < (standardCount D : ℝ) :=
    Nat.cast_pos.mpr (PaperLib.Roichman.standardCount_pos D)
  have hk_le_n : σ.supportFinset.card ≤ n := by
    have := Finset.card_le_univ σ.supportFinset; simpa using this
  -- Handle small support `k ≤ 2`
  by_cases hk0 : σ.supportFinset.card = 0
  · have hσ1 : σ = 1 :=
      Equiv.Perm.supportFinset_eq_empty_iff.mp (Finset.card_eq_zero.mp hk0)
    subst hσ1
    simp
  · by_cases hk1 : σ.supportFinset.card = 1
    · exfalso
      have hsum : σ.cycleType.sum = 1 := by rw [Equiv.Perm.sum_cycleType]; exact hk1
      by_cases h0 : σ.cycleType = 0
      · rw [h0, Multiset.sum_zero] at hsum; omega
      · obtain ⟨r, hr⟩ := Multiset.exists_mem_of_ne_zero h0
        have hr2 : 2 ≤ r := Equiv.Perm.two_le_of_mem_cycleType hr
        have hle : r ≤ σ.cycleType.sum := Multiset.le_sum_of_mem hr
        omega
    · by_cases hk2 : σ.supportFinset.card = 2
      · have hswap := abs_spechtChar_div_le_of_support_two (by omega) μ hk2
        have hmax_le : max ((D.rowLen 0 : ℝ) / (n : ℝ)) ((D.colLen 0 : ℝ) / (n : ℝ)) ≤
            999 / 1000 := by
          have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
          rw [max_le_iff, div_le_iff₀ hn_pos, div_le_iff₀ hn_pos]
          have hrR : 1000 * (D.rowLen 0 : ℝ) ≤ 999 * (n : ℝ) := by exact_mod_cast hrow
          have hcR : 1000 * (D.colLen 0 : ℝ) ≤ 999 * (n : ℝ) := by exact_mod_cast hcol
          constructor <;> linarith
        have hrpow : (999 / 1000 : ℝ) ≤
            (999 / 1000 : ℝ) ^ ((1 / (10 ^ 11 : ℝ)) * (σ.supportFinset.card : ℝ)) := by
          conv_lhs => rw [← Real.rpow_one (999 / 1000 : ℝ)]
          refine Real.rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num) ?_
          rw [hk2]; norm_num
        exact hswap.trans (hmax_le.trans hrpow)
      · -- Now `3 ≤ σ.supportFinset.card`
        have hk3 : 3 ≤ σ.supportFinset.card := by omega
        -- Reduce goal to `rimHookWeight D rs` for any list `rs` representing `σ.cycleType`
        have hreduce : ∀ rs : List ℕ, (rs : Multiset ℕ) = σ.cycleType →
            (PaperLib.Roichman.rimHookWeight D rs : ℝ) ≤
              (999 / 1000 : ℝ) ^ ((1 / (10 ^ 11 : ℝ)) * (σ.supportFinset.card : ℝ)) *
                (standardCount D : ℝ) →
            |(spechtChar μ σ : ℝ) / (spechtChar μ 1 : ℝ)| ≤
              (999 / 1000 : ℝ) ^ ((1 / (10 ^ 11 : ℝ)) * (σ.supportFinset.card : ℝ)) := by
          intro rs hrs hbd
          rw [abs_div, h1eq, abs_of_pos hfpos, div_le_iff₀ hfpos]
          have hmn : |(spechtChar μ σ : ℝ)| ≤ (PaperLib.Roichman.rimHookWeight D rs : ℝ) := by
            exact_mod_cast PaperLib.Roichman.abs_spechtChar_le_rimHookWeight μ σ rs hrs
          exact hmn.trans hbd
        -- Case 1: there exists a big cycle `r ∈ σ.cycleType` with `16000 * r ≥ n`
        by_cases hbig : ∃ r ∈ σ.cycleType, n ≤ 16000 * r
        · obtain ⟨r, hr_mem, hr_ge⟩ := hbig
          let rest := (σ.cycleType.erase r).toList
          have hrs : ((r :: rest : List ℕ) : Multiset ℕ) = σ.cycleType := by
            change r ::ₘ (rest : Multiset ℕ) = σ.cycleType
            simp only [rest, Multiset.coe_toList]
            exact Multiset.cons_erase hr_mem
          refine hreduce (r :: rest) hrs ?_
          have hdrop : (PaperLib.Roichman.rimHookWeight D (r :: rest) : ℝ) ≤
              (PaperLib.Roichman.rimHookWeight D [r] : ℝ) := by
            exact_mod_cast PaperLib.Roichman.rimHookWeight_append_le_left D [r] rest
          set L := Nat.log 2 (n / 32000)
          have hL_ge : 18 ≤ L := by
            have h1 : 2 ^ 18 ≤ n / 32000 := by omega
            exact (Nat.le_log_iff_pow_le (by omega) (by omega)).mpr h1
          set t := L - 2
          have ht_ge : 16 ≤ t := by omega
          have h4m_eq : 4 * 2 ^ t = 2 ^ L := by
            have : L = t + 2 := by omega
            rw [this, pow_add]; ring
          have hs_le : 4 * 2 ^ t ≤ n / 32000 := by
            rw [h4m_eq]
            exact Nat.pow_log_le_self 2 (by omega)
          have h2s : 2 * (4 * 2 ^ t) ≤ r := by omega
          have hn_lt_2s : n / 32000 < 2 * (4 * 2 ^ t) := by
            rw [h4m_eq]
            have h := Nat.lt_pow_succ_log_self (by omega : 1 < 2) (n / 32000)
            rw [pow_succ, mul_comm] at h
            exact h
          have hrem : 4000 * ((D.card - D.card) + 4 * 2 ^ t) ≤ D.card := by omega
          have hpow := PaperLib.Roichman.rimHookWeight_of_abacus_pow (by omega) hrowD hcolD le_rfl
            ht_ge h2s hrem
          have h5x : 5 * ((1 / (10 ^ 11 : ℝ)) * (σ.supportFinset.card : ℝ)) ≤
              ((2 ^ t / 2 : ℕ) : ℝ) := by
            have h2t_pos : 2 ^ 16 ≤ 2 ^ t := Nat.pow_le_pow_right (by omega) ht_ge
            have hnat : n ≤ 600000 * (2 ^ t / 2) := by omega
            have hkR : (σ.supportFinset.card : ℝ) ≤ 600000 * ((2 ^ t / 2 : ℕ) : ℝ) := by
              exact_mod_cast (hk_le_n.trans hnat)
            have hcoeff : 5 * (1 / (10 ^ 11 : ℝ)) ≤ 1 / 600000 := by norm_num
            nlinarith [Nat.cast_nonneg (α := ℝ) σ.supportFinset.card]
          exact hdrop.trans (hpow.trans (mul_le_mul_of_nonneg_right
            (pow_3999_le_rpow_999
              (mul_nonneg (by norm_num) (Nat.cast_nonneg _)) h5x)
            (Nat.cast_nonneg _)))
        · -- Case 2: all cycles satisfy `16000 * r < n`
          push Not at hbig
          let allList := σ.cycleType.toList
          let twos := allList.filter (· == 2)
          let ge3s := allList.filter (· != 2)
          have hall_eq : (allList : Multiset ℕ) = σ.cycleType := Multiset.coe_toList _
          have hpart_mset : ((twos ++ ge3s : List ℕ) : Multiset ℕ) = σ.cycleType := by
            rw [← hall_eq]
            have hperm : ∀ l : List ℕ, List.Perm (l.filter (· == 2) ++ l.filter (· != 2)) l := by
              intro l
              induction l with
              | nil => simp
              | cons x xs ih =>
                by_cases hx : x = 2
                · subst hx; simp [ih]
                · simp only [List.filter_cons, beq_iff_eq, bne_iff_ne, hx, ↓reduceIte,
                    ne_eq, not_false_eq_true]
                  exact List.perm_middle.trans (List.Perm.cons x ih)
            exact Multiset.coe_eq_coe.mpr (hperm allList)
          have hsum_split : twos.sum + ge3s.sum = σ.supportFinset.card := by
            have h1 : (twos ++ ge3s).sum = σ.cycleType.sum := by
              have := congrArg Multiset.sum hpart_mset
              simpa using this
            rw [List.sum_append, Equiv.Perm.sum_cycleType] at h1
            exact h1
          have htwos_eq : ∀ r ∈ twos, r = 2 := fun r hr => by
            simpa using (List.mem_filter.mp hr).2
          have hge3_mem : ∀ r ∈ ge3s, 3 ≤ r ∧ 16000 * r < n := fun r hr => by
            have h1 := List.mem_filter.mp hr
            have hmem : r ∈ σ.cycleType := by rw [← hall_eq]; exact h1.1
            have h2 := Equiv.Perm.two_le_of_mem_cycleType hmem
            have hne : r ≠ 2 := by simpa using h1.2
            exact ⟨by omega, hbig r hmem⟩
          -- Split on whether 2-cycles or `≥ 3`-cycles account for at least half the support
          by_cases h2dom : σ.supportFinset.card ≤ 2 * twos.sum
          · have htwos_rep : twos = List.replicate twos.length 2 :=
              List.eq_replicate_iff.mpr ⟨rfl, htwos_eq⟩
            have htwos_sum : twos.sum = 2 * twos.length := by
              rw [htwos_rep, List.sum_replicate]; simp; omega
            have htwos_ge2 : 2 ≤ twos.length := by
              by_contra hlt
              have hle1 : twos.length ≤ 1 := by omega
              rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hle1 with h0 | h1
              · omega
              · have hge3_sum : ge3s.sum = σ.supportFinset.card - 2 := by omega
                rcases ge3s with _ | ⟨r, rs⟩
                · simp at hge3_sum; omega
                · have hr3 := (hge3_mem r (List.mem_cons_self ..)).1
                  simp only [List.sum_cons] at hge3_sum
                  omega
            let m : ℕ := min (twos.length / 2) (n / 16000)
            have h2m_le : 2 * m ≤ twos.length := by dsimp [m]; omega
            have htwos_split : twos = List.replicate (2 * m) 2 ++
                List.replicate (twos.length - 2 * m) 2 := by
              rw [← List.replicate_add]
              have : 2 * m + (twos.length - 2 * m) = twos.length := by omega
              rw [this, ← htwos_rep]
            refine hreduce (twos ++ ge3s) hpart_mset ?_
            have hdrop : (PaperLib.Roichman.rimHookWeight D (twos ++ ge3s) : ℝ) ≤
                (PaperLib.Roichman.rimHookWeight D (List.replicate (2 * m) 2) : ℝ) := by
              rw [htwos_split, List.append_assoc]
              exact_mod_cast PaperLib.Roichman.rimHookWeight_append_le_left D
                (List.replicate (2 * m) 2) (List.replicate (twos.length - 2 * m) 2 ++ ge3s)
            have hrem : 4000 * ((D.card - D.card) + 4 * m) ≤ D.card := by dsimp [m]; omega
            have hrep_bd := PaperLib.Roichman.rimHookWeight_replicate_two_le (by omega) hrowD hcolD
              le_rfl m hrem
            have h5x : 5 * ((1 / (10 ^ 11 : ℝ)) * (σ.supportFinset.card : ℝ)) ≤ (m : ℝ) := by
              have hnat : σ.supportFinset.card ≤ 32000 * m := by
                dsimp [m]
                rcases le_total (twos.length / 2) (n / 16000) with hle | hle
                · rw [min_eq_left hle]; omega
                · rw [min_eq_right hle]; omega
              have hkR : (σ.supportFinset.card : ℝ) ≤ 32000 * (m : ℝ) := by exact_mod_cast hnat
              have hcoeff : 5 * (1 / (10 ^ 11 : ℝ)) ≤ 1 / 32000 := by norm_num
              nlinarith [Nat.cast_nonneg (α := ℝ) σ.supportFinset.card]
            exact hdrop.trans (hrep_bd.trans (mul_le_mul_of_nonneg_right
              (pow_3999_le_rpow_999
                (mul_nonneg (by norm_num) (Nat.cast_nonneg _)) h5x)
              (Nat.cast_nonneg _)))
          · -- `≥ 3`-cycles dominate: `σ.supportFinset.card ≤ 2 * ge3s.sum`
            have hge3_dom : σ.supportFinset.card ≤ 2 * ge3s.sum := by omega
            have hpart_mset' : ((ge3s ++ twos : List ℕ) : Multiset ℕ) = σ.cycleType := by
              rw [← hpart_mset]
              exact Multiset.coe_eq_coe.mpr List.perm_append_comm
            obtain ⟨p, q, hge3_eq, hp_sum, hq_or⟩ :=
              exists_prefix_sum_between ge3s (n / 8000) fun r hr => by
                have := (hge3_mem r hr).2; omega
            refine hreduce (ge3s ++ twos) hpart_mset' ?_
            have hdrop : (PaperLib.Roichman.rimHookWeight D (ge3s ++ twos) : ℝ) ≤
                (PaperLib.Roichman.rimHookWeight D p : ℝ) := by
              rw [hge3_eq, List.append_assoc]
              exact_mod_cast PaperLib.Roichman.rimHookWeight_append_le_left D p (q ++ twos)
            have hp_ge3 : ∀ r ∈ p, 3 ≤ r := fun r hr =>
              (hge3_mem r (by rw [hge3_eq]; exact List.mem_append_left q hr)).1
            have hp_rem : 8000 * ((D.card - D.card) + p.sum) ≤ D.card := by omega
            have hlist_bd := PaperLib.Roichman.rimHookWeight_list_ge3_bulk_le p hcardD hrowD hcolD
              le_rfl hp_ge3 hp_rem
            have hexp_le : (1 / (10 ^ 11 : ℝ)) * (σ.supportFinset.card : ℝ) ≤
                (1 / (10 * 4 * (2 ^ 17 : ℝ))) * (p.sum : ℝ) := by
              have hnat : σ.supportFinset.card ≤ 16001 * p.sum := by
                rcases hq_or with rfl | hbigp
                · simp only [List.append_nil] at hge3_eq
                  rw [← hge3_eq]; omega
                · omega
              have hkR : (σ.supportFinset.card : ℝ) ≤ 16001 * (p.sum : ℝ) := by exact_mod_cast hnat
              have hcoeff : (1 / (10 ^ 11 : ℝ)) * 16001 ≤ 1 / (10 * 4 * (2 ^ 17 : ℝ)) := by
                norm_num
              nlinarith [Nat.cast_nonneg (α := ℝ) p.sum]
            have hrpow : (999 / 1000 : ℝ) ^ ((1 / (10 * 4 * (2 ^ 17 : ℝ))) * (p.sum : ℝ)) ≤
                (999 / 1000 : ℝ) ^ ((1 / (10 ^ 11 : ℝ)) * (σ.supportFinset.card : ℝ)) :=
              Real.rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num) hexp_le
            exact hdrop.trans (hlist_bd.trans (mul_le_mul_of_nonneg_right hrpow
              (Nat.cast_nonneg _)))

end PaperLib.Roichman
