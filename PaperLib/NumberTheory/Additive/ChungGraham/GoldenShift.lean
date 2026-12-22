module

public import PaperLib.Data.Nat.Zeckendorf
public import Mathlib.NumberTheory.Real.GoldenRatio

import PaperLib.NumberTheory.Beatty.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Golden-Ratio Binet Shifts, Zeckendorf Residuals, and Beatty Partitions

This module establishes the general bridge connecting `Nat.fib`, the Carlitz–Knuth Fibonacci
successor-shift operator `Nat.fibSuccShift` (`PaperLib.Data.Nat.Zeckendorf`),
`Real.goldenRatio` (`Mathlib.NumberTheory.Real.GoldenRatio`), and Beatty sequences
(`PaperLib.NumberTheory.Beatty.Basic`), formalized under standard Lean axioms.

## Main declarations

* `PaperLib.Real.fib_mul_goldenRatio`, `PaperLib.Real.fib_mul_goldenRatio_sq`: exact Binet-shift
  Fibonacci identities `(Nat.fib m : ℝ) * φ = Nat.fib (m + 1) - (-φ) ^ (-m)` and
  `(Nat.fib m : ℝ) * φ ^ 2 = Nat.fib (m + 2) - (-φ) ^ (-m)` for all `m : ℕ`.
* `PaperLib.Real.zeckendorfGoldenResidual`, `PaperLib.Real.zeckendorfGoldenResidual_def`,
  `PaperLib.Real.zeckendorfGoldenResidual_zero`: the Zeckendorf golden-ratio residual
  `∑_{k ∈ Z(n)} (-φ) ^ (-k)`, together with exact shift expansions
  `PaperLib.Real.natCast_mul_goldenRatio_eq_fibSuccShift_sub` and
  `PaperLib.Real.natCast_mul_goldenRatio_sq_eq_fibSuccShift_sub`.
* `PaperLib.Real.zeckendorfGoldenResidual_bounds`,
  `PaperLib.Real.zeckendorfGoldenResidual_bounds_of_evenMin`,
  `PaperLib.Real.zeckendorfGoldenResidual_bounds_of_oddMin`: sharp interval bounds
  `(-φ ^ (-2), φ ^ (-1))` on the residual, refined to `(0, φ ^ (-1))` and `(-φ ^ (-2), 0)`
  according to the parity of the minimal Zeckendorf index.
* `PaperLib.Nat.fibSuccShift_eq_floor`, `PaperLib.Nat.fibSuccShift_two_eq_floor`: floor formulas
  `fibSuccShift n = ⌊(n + 1) * φ⌋₊ - 1` and `fibSuccShift (fibSuccShift n) = ⌊(n + 1) * φ^2⌋₊ - 2`.
* `PaperLib.Nat.floor_div_goldenRatio_eq`, `PaperLib.Nat.floor_mul_goldenRatio_add`,
  `PaperLib.Nat.floor_floor_mul_goldenRatio_mul_goldenRatio`,
  `PaperLib.Nat.floor_succ_floor_mul_goldenRatio_mul_goldenRatio`,
  `PaperLib.Nat.floor_succ_floor_mul_goldenRatio_mul_goldenRatio_sq`,
  `PaperLib.Nat.floor_div_goldenRatio_succ_floor_mul`: golden-ratio floor algebra identities.
* `PaperLib.Nat.fibSuccShift_beatty_inv_fib`, `PaperLib.Nat.fibSuccShift_beatty_add_sq_div_fib`,
  `PaperLib.Nat.fib_add_one_le_floor_mul_goldenRatio_fib`,
  `PaperLib.Nat.fibSuccShift_beatty_mul_sub_fib`,
  `PaperLib.Nat.fibSuccShift_succ_mul_add_beatty_fib`: action of `Nat.fibSuccShift` on the four
  Beatty–Fibonacci linear families.
* `PaperLib.Nat.zeckendorf_evenMin_iff_mem_beatty_phi`,
  `PaperLib.Nat.zeckendorf_oddMin_iff_mem_beatty_phiSq`: exact equivalence between minimal-index
  parity in `n.zeckendorf` and membership in the complementary golden-ratio Beatty partition
  `{⌊m * φ⌋₊ : m ≥ 1}` and `{⌊m * φ^2⌋₊ : m ≥ 1}`.

## References

* K. B. Stolarsky, *Beatty Sequences, Continued Fractions, and Certain Shift Operators*, Canadian
  Mathematical Bulletin (1976), `doi:10.4153/cmb-1976-071-6`.
* A. S. Fraenkel, *How to Beat Your Wythoff Games' Opponent on Three Fronts*, American Mathematical
  Monthly (1982), `doi:10.1080/00029890.1982.11995454`.
* A. S. Fraenkel, *Wythoff games, continued fractions, cedar trees and Fibonacci searches*,
  Theoretical Computer Science (1984), `doi:10.1016/0304-3975(84)90012-4`.
* D. E. Knuth, *Fibonacci Multiplication*, Applied Mathematics Letters (1988),
  `doi:10.1016/0893-9659(88)90176-0`.
* J.-P. Allouche and J. Shallit, *Automatic Sequences: Theory, Applications, Generalizations*,
  Cambridge University Press, 2003, `doi:10.1017/cbo9780511546563`.
* G. H. Hardy and E. M. Wright, *An Introduction to the Theory of Numbers*, Oxford University
  Press, 2008, `doi:10.1093/oso/9780199219858.001.0001`.
* Rob Burns, *Shifting Zeckendorf and Chung-Graham representations*, arXiv:2507.06162 (2025)
  (source licensed under CC BY 4.0).
-/

public section

namespace PaperLib.Real

open _root_.Real

/-! ### Golden-ratio power identities and Binet-shift Fibonacci formulas -/

private lemma neg_goldenRatio_zpow_neg (m : ℕ) :
    (-goldenRatio) ^ (-(m : ℤ)) = goldenConj ^ m := by
  rw [zpow_neg, zpow_natCast, ← inv_pow, inv_neg, inv_goldenRatio, neg_neg]

private lemma neg_goldenRatio_zpow_neg_of_even {k : ℕ} (hk : Even k) :
    (-goldenRatio) ^ (-(k : ℤ)) = goldenRatio ^ (-(k : ℤ)) := by
  rw [show (-goldenRatio) = (-1 : ℝ) * goldenRatio by ring, mul_zpow, zpow_neg, zpow_natCast,
    hk.neg_one_pow, inv_one, one_mul]

private lemma neg_goldenRatio_zpow_neg_of_odd {k : ℕ} (hk : Odd k) :
    (-goldenRatio) ^ (-(k : ℤ)) = -(goldenRatio ^ (-(k : ℤ))) := by
  rw [show (-goldenRatio) = (-1 : ℝ) * goldenRatio by ring, mul_zpow, zpow_neg, zpow_natCast,
    hk.neg_one_pow, inv_neg_one, neg_one_mul]

private lemma abs_neg_goldenRatio_zpow (z : ℤ) :
    |(-goldenRatio) ^ z| = goldenRatio ^ z := by
  have h1sq : ((-1 : ℝ) ^ z) ^ (2 : ℕ) = 1 := by
    rw [← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul]
    simp
  have h1abs : |(-1 : ℝ) ^ z| = 1 := by
    rcases sq_eq_one_iff.mp h1sq with h | h <;> simp [h]
  rw [show (-goldenRatio) = (-1 : ℝ) * goldenRatio by ring, mul_zpow, abs_mul, h1abs, one_mul,
    abs_of_pos (zpow_pos goldenRatio_pos z)]

private lemma neg_goldenRatio_zpow_step (m : ℕ) :
    (-goldenRatio) ^ (-(m : ℤ)) =
      (-goldenRatio) * (-goldenRatio) ^ (-(m : ℤ) - 1) := by
  have hne : -goldenRatio ≠ 0 := neg_ne_zero.mpr goldenRatio_ne_zero
  calc
    (-goldenRatio) ^ (-(m : ℤ))
      = (-goldenRatio) ^ ((1 : ℤ) + (-(m : ℤ) - 1)) := by
        congr 1
        omega
    _ = (-goldenRatio) ^ (1 : ℤ) * (-goldenRatio) ^ (-(m : ℤ) - 1) :=
        zpow_add₀ hne 1 (-(m : ℤ) - 1)
    _ = (-goldenRatio) * (-goldenRatio) ^ (-(m : ℤ) - 1) := by rw [zpow_one]

private lemma goldenRatio_zpow_neg_one : goldenRatio ^ (-1 : ℤ) = goldenRatio - 1 := by
  rw [zpow_neg_one]
  apply inv_eq_of_mul_eq_one_right
  have hsq : goldenRatio ^ 2 = goldenRatio + 1 := goldenRatio_sq
  nlinarith

private lemma goldenRatio_zpow_neg_two : goldenRatio ^ (-2 : ℤ) = 2 - goldenRatio := by
  rw [show (-2 : ℤ) = -((2 : ℕ) : ℤ) by rfl, zpow_neg, zpow_natCast]
  apply inv_eq_of_mul_eq_one_right
  have hsq : goldenRatio ^ 2 = goldenRatio + 1 := goldenRatio_sq
  nlinarith

private lemma goldenRatio_zpow_add_two (k : ℤ) :
    goldenRatio ^ (k + 2) = goldenRatio ^ (k + 1) + goldenRatio ^ k := by
  have hne : goldenRatio ≠ 0 := goldenRatio_ne_zero
  calc
    goldenRatio ^ (k + 2) = goldenRatio ^ k * goldenRatio ^ (2 : ℤ) := zpow_add₀ hne k 2
    _ = goldenRatio ^ k * (goldenRatio + 1) := by
      rw [show (2 : ℤ) = ((2 : ℕ) : ℤ) by rfl, zpow_natCast, goldenRatio_sq]
    _ = goldenRatio ^ k * goldenRatio ^ (1 : ℤ) + goldenRatio ^ k := by
      rw [zpow_one]
      ring
    _ = goldenRatio ^ (k + 1) + goldenRatio ^ k := by rw [zpow_add₀ hne k 1]

private lemma goldenRatio_zpow_add_one (k : ℤ) :
    goldenRatio ^ (k + 1) = goldenRatio ^ k + goldenRatio ^ (k - 1) := by
  have h := goldenRatio_zpow_add_two (k - 1)
  rwa [show k - 1 + 2 = k + 1 by omega, show k - 1 + 1 = k by omega] at h

private lemma goldenRatio_zpow_sub_sub_two (k : ℤ) :
    goldenRatio ^ k - goldenRatio ^ (k - 2) = goldenRatio ^ (k - 1) := by
  have h := goldenRatio_zpow_add_two (k - 2)
  rw [show k - 2 + 2 = k by omega, show k - 2 + 1 = k - 1 by omega] at h
  linarith

/-- Binet-shift identity for the golden ratio:
`(Nat.fib m : ℝ) * Real.goldenRatio = Nat.fib (m + 1) - (-Real.goldenRatio) ^ (-(m : ℤ))`. -/
theorem fib_mul_goldenRatio (m : ℕ) :
    (Nat.fib m : ℝ) * goldenRatio = Nat.fib (m + 1) - (-goldenRatio) ^ (-(m : ℤ)) := by
  have h := fib_succ_sub_goldenRatio_mul_fib m
  rw [neg_goldenRatio_zpow_neg]
  linarith

/-- Binet-shift identity for `Real.goldenRatio ^ 2`:
`(Nat.fib m : ℝ) * Real.goldenRatio ^ 2 = Nat.fib (m + 2) - (-Real.goldenRatio) ^ (-(m : ℤ))`. -/
theorem fib_mul_goldenRatio_sq (m : ℕ) :
    (Nat.fib m : ℝ) * goldenRatio ^ 2 = Nat.fib (m + 2) - (-goldenRatio) ^ (-(m : ℤ)) := by
  have hfib : (Nat.fib (m + 2) : ℝ) = Nat.fib m + Nat.fib (m + 1) := by
    exact_mod_cast Nat.fib_add_two (n := m)
  calc
    (Nat.fib m : ℝ) * goldenRatio ^ 2 = (Nat.fib m : ℝ) * (goldenRatio + 1) := by
      rw [goldenRatio_sq]
    _ = (Nat.fib m : ℝ) * goldenRatio + Nat.fib m := by ring
    _ = (Nat.fib (m + 1) - (-goldenRatio) ^ (-(m : ℤ))) + Nat.fib m := by
      rw [fib_mul_goldenRatio]
    _ = Nat.fib (m + 2) - (-goldenRatio) ^ (-(m : ℤ)) := by linarith

/-! ### Zeckendorf golden-ratio residual and exact shift expansions -/

/-- The Zeckendorf golden-ratio residual
`∑_{k ∈ n.zeckendorf} (-Real.goldenRatio) ^ (-(k : ℤ))`. -/
noncomputable def zeckendorfGoldenResidual (n : ℕ) : ℝ :=
  (n.zeckendorf.map fun (k : ℕ) ↦ (-goldenRatio) ^ (-(k : ℤ))).sum

/-- Definitional unfolding of `PaperLib.Real.zeckendorfGoldenResidual`. -/
theorem zeckendorfGoldenResidual_def (n : ℕ) :
    zeckendorfGoldenResidual n =
      (n.zeckendorf.map fun (k : ℕ) ↦ (-goldenRatio) ^ (-(k : ℤ))).sum := by
  rfl

/-- The Zeckendorf golden-ratio residual of `0` is `0`. -/
@[simp, grind =]
theorem zeckendorfGoldenResidual_zero : zeckendorfGoldenResidual 0 = 0 := by
  simp [zeckendorfGoldenResidual_def]

private lemma sum_map_fib_mul_goldenRatio (l : List ℕ) :
    ((l.map Nat.fib).sum : ℝ) * goldenRatio =
      ((l.map fun k ↦ Nat.fib (k + 1)).sum : ℝ) -
        (l.map fun (k : ℕ) ↦ (-goldenRatio) ^ (-(k : ℤ))).sum := by
  induction l with
  | nil => simp
  | cons a t ih =>
    simp only [List.map_cons, List.sum_cons, Nat.cast_add]
    rw [add_mul, ih, fib_mul_goldenRatio]
    linarith

private lemma sum_map_fib_mul_goldenRatio_sq (l : List ℕ) :
    ((l.map Nat.fib).sum : ℝ) * goldenRatio ^ 2 =
      ((l.map fun k ↦ Nat.fib (k + 2)).sum : ℝ) -
        (l.map fun (k : ℕ) ↦ (-goldenRatio) ^ (-(k : ℤ))).sum := by
  induction l with
  | nil => simp
  | cons a t ih =>
    simp only [List.map_cons, List.sum_cons, Nat.cast_add]
    rw [add_mul, ih, fib_mul_goldenRatio_sq]
    linarith

/-- Expansion of `(n : ℝ) * Real.goldenRatio` as `(Nat.fibSuccShift n : ℝ)` minus the Zeckendorf
golden-ratio residual. -/
theorem natCast_mul_goldenRatio_eq_fibSuccShift_sub (n : ℕ) :
    (n : ℝ) * goldenRatio = (Nat.fibSuccShift n : ℝ) - zeckendorfGoldenResidual n := by
  have h := sum_map_fib_mul_goldenRatio n.zeckendorf
  rw [Nat.sum_zeckendorf_fib, ← Nat.fibSuccShift_def, ← zeckendorfGoldenResidual_def] at h
  exact h

/-- Expansion of `(n : ℝ) * Real.goldenRatio ^ 2` as
`(Nat.fibSuccShift (Nat.fibSuccShift n) : ℝ)` minus the Zeckendorf golden-ratio residual. -/
theorem natCast_mul_goldenRatio_sq_eq_fibSuccShift_sub (n : ℕ) :
    (n : ℝ) * goldenRatio ^ 2 =
      (Nat.fibSuccShift (Nat.fibSuccShift n) : ℝ) - zeckendorfGoldenResidual n := by
  have h := sum_map_fib_mul_goldenRatio_sq n.zeckendorf
  have h2 : (n.zeckendorf.map fun k ↦ Nat.fib (k + 2)).sum =
      Nat.fibSuccShift (Nat.fibSuccShift n) := by
    rw [Nat.fibSuccShift_def, Nat.zeckendorf_fibSuccShift, List.map_map]
    rfl
  rw [Nat.sum_zeckendorf_fib, h2, ← zeckendorfGoldenResidual_def] at h
  exact h

private lemma list_residual_bounds :
    ∀ (k : ℕ) (t : List ℕ), (k :: t).Pairwise (fun a b ↦ a + 2 ≤ b) →
      (Even k → goldenRatio ^ (-(k : ℤ) - 1) <
        ((k :: t).map fun (j : ℕ) ↦ (-goldenRatio) ^ (-(j : ℤ))).sum ∧
        ((k :: t).map fun (j : ℕ) ↦ (-goldenRatio) ^ (-(j : ℤ))).sum <
          goldenRatio ^ (-(k : ℤ) + 1)) ∧
      (Odd k → -(goldenRatio ^ (-(k : ℤ) + 1)) <
        ((k :: t).map fun (j : ℕ) ↦ (-goldenRatio) ^ (-(j : ℤ))).sum ∧
        ((k :: t).map fun (j : ℕ) ↦ (-goldenRatio) ^ (-(j : ℤ))).sum <
          -(goldenRatio ^ (-(k : ℤ) - 1)))
  | k, [], _ => by
    have hphi : 1 < goldenRatio := one_lt_goldenRatio
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
    constructor
    · intro hk
      rw [neg_goldenRatio_zpow_neg_of_even hk]
      exact ⟨zpow_lt_zpow_right₀ hphi (by omega), zpow_lt_zpow_right₀ hphi (by omega)⟩
    · intro hk
      rw [neg_goldenRatio_zpow_neg_of_odd hk]
      exact ⟨neg_lt_neg (zpow_lt_zpow_right₀ hphi (by omega)),
        neg_lt_neg (zpow_lt_zpow_right₀ hphi (by omega))⟩
  | k, b :: u, hp => by
    have hphi : 1 < goldenRatio := one_lt_goldenRatio
    rw [List.pairwise_cons] at hp
    have hkb : k + 2 ≤ b := hp.1 b List.mem_cons_self
    have ih := list_residual_bounds b u hp.2
    set tailSum : ℝ := ((b :: u).map fun (j : ℕ) ↦ (-goldenRatio) ^ (-(j : ℤ))).sum
    have hsum : ((k :: b :: u).map fun (j : ℕ) ↦ (-goldenRatio) ^ (-(j : ℤ))).sum =
        (-goldenRatio) ^ (-(k : ℤ)) + tailSum := rfl
    have hrec : goldenRatio ^ (-(k : ℤ) + 1) =
        goldenRatio ^ (-(k : ℤ)) + goldenRatio ^ (-(k : ℤ) - 1) :=
      goldenRatio_zpow_add_one (-(k : ℤ))
    have hsub : goldenRatio ^ (-(k : ℤ)) - goldenRatio ^ (-(k : ℤ) - 2) =
        goldenRatio ^ (-(k : ℤ) - 1) :=
      goldenRatio_zpow_sub_sub_two (-(k : ℤ))
    have hlt_pow : goldenRatio ^ (-(k : ℤ) - 1) < goldenRatio ^ (-(k : ℤ)) :=
      zpow_lt_zpow_right₀ hphi (by omega)
    have hlt_pow2 : goldenRatio ^ (-(k : ℤ)) < goldenRatio ^ (-(k : ℤ) + 1) :=
      zpow_lt_zpow_right₀ hphi (by omega)
    rw [hsum]
    constructor
    · intro hk
      rw [neg_goldenRatio_zpow_neg_of_even hk]
      rcases Nat.even_or_odd b with hb | hb
      · obtain ⟨ht_lo, ht_hi⟩ := ih.1 hb
        have hpos : 0 < tailSum := lt_trans (zpow_pos goldenRatio_pos _) ht_lo
        have hle_b : goldenRatio ^ (-(b : ℤ) + 1) ≤ goldenRatio ^ (-(k : ℤ) - 1) :=
          zpow_le_zpow_right₀ hphi.le (by omega)
        exact ⟨by linarith, by linarith⟩
      · obtain ⟨ht_lo, ht_hi⟩ := ih.2 hb
        have hneg : tailSum < 0 := lt_trans ht_hi (neg_lt_zero.mpr (zpow_pos goldenRatio_pos _))
        have hkb3 : k + 3 ≤ b := by rcases hk with ⟨r, rfl⟩; rcases hb with ⟨s, rfl⟩; omega
        have hle_b : goldenRatio ^ (-(b : ℤ) + 1) ≤ goldenRatio ^ (-(k : ℤ) - 2) :=
          zpow_le_zpow_right₀ hphi.le (by omega)
        exact ⟨by linarith, by linarith⟩
    · intro hk
      rw [neg_goldenRatio_zpow_neg_of_odd hk]
      rcases Nat.even_or_odd b with hb | hb
      · obtain ⟨ht_lo, ht_hi⟩ := ih.1 hb
        have hpos : 0 < tailSum := lt_trans (zpow_pos goldenRatio_pos _) ht_lo
        have hkb3 : k + 3 ≤ b := by rcases hk with ⟨r, rfl⟩; rcases hb with ⟨s, rfl⟩; omega
        have hle_b : goldenRatio ^ (-(b : ℤ) + 1) ≤ goldenRatio ^ (-(k : ℤ) - 2) :=
          zpow_le_zpow_right₀ hphi.le (by omega)
        exact ⟨by linarith, by linarith⟩
      · obtain ⟨ht_lo, ht_hi⟩ := ih.2 hb
        have hneg : tailSum < 0 := lt_trans ht_hi (neg_lt_zero.mpr (zpow_pos goldenRatio_pos _))
        have hle_b : goldenRatio ^ (-(b : ℤ) + 1) ≤ goldenRatio ^ (-(k : ℤ) - 1) :=
          zpow_le_zpow_right₀ hphi.le (by omega)
        exact ⟨by linarith, by linarith⟩

private lemma zeckendorf_reverse_cons {n : ℕ} (hn : 0 < n) :
    ∃ k t, n.zeckendorf.reverse = k :: t ∧ 2 ≤ k ∧
      (k :: t).Pairwise (fun a b ↦ a + 2 ≤ b) ∧
      (∀ j ∈ n.zeckendorf, k ≤ j) := by
  have hne : n.zeckendorf ≠ [] := by
    intro hnil
    have hsum := Nat.sum_zeckendorf_fib n
    rw [hnil, List.map_nil, List.sum_nil] at hsum
    omega
  have hrev_ne : n.zeckendorf.reverse ≠ [] := by simpa [List.reverse_eq_nil_iff] using hne
  cases hrev : n.zeckendorf.reverse with
  | nil => exact (hrev_ne hrev).elim
  | cons k t =>
    have hp : (k :: t).Pairwise (fun a b ↦ a + 2 ≤ b) := by
      rw [← hrev]
      exact List.pairwise_reverse.mpr (Nat.isZeckendorfRep_zeckendorf n).pairwise_add_two_le
    have hk_mem : k ∈ n.zeckendorf := by
      rw [← List.mem_reverse, hrev]
      exact List.mem_cons_self
    have hk2 : 2 ≤ k := (Nat.isZeckendorfRep_zeckendorf n).two_le_of_mem hk_mem
    have hmin : ∀ j ∈ n.zeckendorf, k ≤ j := by
      intro j hj
      rw [← List.mem_reverse, hrev, List.mem_cons] at hj
      rcases hj with rfl | hjt
      · exact le_rfl
      · have hkj := (List.pairwise_cons.mp hp).1 j hjt
        omega
    exact ⟨k, t, rfl, hk2, hp, hmin⟩

/-- When `0 < n` and the smallest index in `n.zeckendorf` is even, the Zeckendorf golden-ratio
residual satisfies
`0 < PaperLib.Real.zeckendorfGoldenResidual n < Real.goldenRatio ^ (-1 : ℤ)`. -/
theorem zeckendorfGoldenResidual_bounds_of_evenMin {n : ℕ} (hn : 0 < n)
    (h : ∃ k ∈ n.zeckendorf, Even k ∧ ∀ j ∈ n.zeckendorf, k ≤ j) :
    0 < zeckendorfGoldenResidual n ∧ zeckendorfGoldenResidual n < goldenRatio ^ (-1 : ℤ) := by
  obtain ⟨k₀, hk₀_mem, hk₀_even, hk₀_min⟩ := h
  obtain ⟨k, t, hrev, _, hp, hmin⟩ := zeckendorf_reverse_cons hn
  have hkk₀ : k = k₀ := le_antisymm (hmin k₀ hk₀_mem)
    (hk₀_min k (by rw [← List.mem_reverse, hrev]; exact List.mem_cons_self))
  subst hkk₀
  have hres_eq : zeckendorfGoldenResidual n =
      ((k :: t).map fun (j : ℕ) ↦ (-goldenRatio) ^ (-(j : ℤ))).sum := by
    rw [zeckendorfGoldenResidual_def, ← hrev, List.map_reverse, List.sum_reverse]
  obtain ⟨hlo, hhi⟩ := (list_residual_bounds k t hp).1 hk₀_even
  rw [← hres_eq] at hlo hhi
  have hpos : 0 < goldenRatio ^ (-(k : ℤ) - 1) := zpow_pos goldenRatio_pos _
  have _hk2 : 2 ≤ k := (_root_.Nat.isZeckendorfRep_zeckendorf n).two_le_of_mem hk₀_mem
  have hle : goldenRatio ^ (-(k : ℤ) + 1) ≤ goldenRatio ^ (-1 : ℤ) :=
    zpow_le_zpow_right₀ one_lt_goldenRatio.le (by omega)
  exact ⟨lt_trans hpos hlo, lt_of_lt_of_le hhi hle⟩

/-- When `0 < n` and the smallest index in `n.zeckendorf` is odd, the Zeckendorf golden-ratio
residual satisfies
`-(Real.goldenRatio ^ (-2 : ℤ)) < PaperLib.Real.zeckendorfGoldenResidual n < 0`. -/
theorem zeckendorfGoldenResidual_bounds_of_oddMin {n : ℕ} (hn : 0 < n)
    (h : ∃ k ∈ n.zeckendorf, Odd k ∧ ∀ j ∈ n.zeckendorf, k ≤ j) :
    -(goldenRatio ^ (-2 : ℤ)) < zeckendorfGoldenResidual n ∧ zeckendorfGoldenResidual n < 0 := by
  obtain ⟨k₀, hk₀_mem, hk₀_odd, hk₀_min⟩ := h
  obtain ⟨k, t, hrev, hk2, hp, hmin⟩ := zeckendorf_reverse_cons hn
  have hkk₀ : k = k₀ := le_antisymm (hmin k₀ hk₀_mem)
    (hk₀_min k (by rw [← List.mem_reverse, hrev]; exact List.mem_cons_self))
  subst hkk₀
  have hk3 : 3 ≤ k := by rcases hk₀_odd with ⟨s, rfl⟩; omega
  have hres_eq : zeckendorfGoldenResidual n =
      ((k :: t).map fun (j : ℕ) ↦ (-goldenRatio) ^ (-(j : ℤ))).sum := by
    rw [zeckendorfGoldenResidual_def, ← hrev, List.map_reverse, List.sum_reverse]
  obtain ⟨hlo, hhi⟩ := (list_residual_bounds k t hp).2 hk₀_odd
  rw [← hres_eq] at hlo hhi
  have hle : goldenRatio ^ (-(k : ℤ) + 1) ≤ goldenRatio ^ (-2 : ℤ) :=
    zpow_le_zpow_right₀ one_lt_goldenRatio.le (by omega)
  have hneg : -(goldenRatio ^ (-(k : ℤ) - 1)) < 0 :=
    neg_lt_zero.mpr (zpow_pos goldenRatio_pos _)
  exact ⟨lt_of_le_of_lt (neg_le_neg hle) hlo, lt_trans hhi hneg⟩

/-- Universal tight residual bounds: for every `n : ℕ`,
`-(Real.goldenRatio ^ (-2 : ℤ)) < PaperLib.Real.zeckendorfGoldenResidual n` and
`PaperLib.Real.zeckendorfGoldenResidual n < Real.goldenRatio ^ (-1 : ℤ)`. -/
theorem zeckendorfGoldenResidual_bounds (n : ℕ) :
    -(goldenRatio ^ (-2 : ℤ)) < zeckendorfGoldenResidual n ∧
      zeckendorfGoldenResidual n < goldenRatio ^ (-1 : ℤ) := by
  rcases eq_zero_or_pos n with rfl | hn
  · rw [zeckendorfGoldenResidual_zero]
    exact ⟨neg_lt_zero.mpr (zpow_pos goldenRatio_pos _), zpow_pos goldenRatio_pos _⟩
  · obtain ⟨k, _, hrev, _, _, hmin⟩ := zeckendorf_reverse_cons hn
    have hk_mem : k ∈ n.zeckendorf := by
      rw [← List.mem_reverse, hrev]
      exact List.mem_cons_self
    rcases Nat.even_or_odd k with hk_even | hk_odd
    · obtain ⟨hpos, hhi⟩ := zeckendorfGoldenResidual_bounds_of_evenMin hn ⟨k, hk_mem, hk_even, hmin⟩
      exact ⟨lt_trans (neg_lt_zero.mpr (zpow_pos goldenRatio_pos _)) hpos, hhi⟩
    · obtain ⟨hlo, hneg⟩ := zeckendorfGoldenResidual_bounds_of_oddMin hn ⟨k, hk_mem, hk_odd, hmin⟩
      exact ⟨hlo, lt_trans hneg (zpow_pos goldenRatio_pos _)⟩

end PaperLib.Real

namespace PaperLib.Nat

open _root_.Nat

/-! ### Floor formulas for `Nat.fibSuccShift` -/

/-- Floor formula for a single Carlitz–Knuth Fibonacci successor shift:
`Nat.fibSuccShift n = ⌊((n + 1 : ℕ) : ℝ) * Real.goldenRatio⌋₊ - 1`. -/
theorem fibSuccShift_eq_floor (n : ℕ) :
    fibSuccShift n = ⌊((n + 1 : ℕ) : ℝ) * _root_.Real.goldenRatio⌋₊ - 1 := by
  have hmul := PaperLib.Real.natCast_mul_goldenRatio_eq_fibSuccShift_sub n
  obtain ⟨hr_lo, hr_hi⟩ := PaperLib.Real.zeckendorfGoldenResidual_bounds n
  rw [PaperLib.Real.goldenRatio_zpow_neg_two] at hr_lo
  rw [PaperLib.Real.goldenRatio_zpow_neg_one] at hr_hi
  have hfl : ⌊((n + 1 : ℕ) : ℝ) * _root_.Real.goldenRatio⌋₊ = fibSuccShift n + 1 := by
    rw [_root_.Nat.floor_eq_iff
      (mul_nonneg (_root_.Nat.cast_nonneg _) _root_.Real.goldenRatio_pos.le)]
    push_cast
    rw [add_mul, one_mul, hmul]
    exact ⟨by linarith, by linarith⟩
  omega

/-- Floor formula for the double Carlitz–Knuth Fibonacci successor shift:
`Nat.fibSuccShift (Nat.fibSuccShift n) = ⌊((n + 1 : ℕ) : ℝ) * Real.goldenRatio ^ 2⌋₊ - 2`. -/
theorem fibSuccShift_two_eq_floor (n : ℕ) :
    fibSuccShift (fibSuccShift n) =
      ⌊((n + 1 : ℕ) : ℝ) * _root_.Real.goldenRatio ^ 2⌋₊ - 2 := by
  have hmul := PaperLib.Real.natCast_mul_goldenRatio_sq_eq_fibSuccShift_sub n
  obtain ⟨hr_lo, hr_hi⟩ := PaperLib.Real.zeckendorfGoldenResidual_bounds n
  have hsq : _root_.Real.goldenRatio ^ 2 = _root_.Real.goldenRatio + 1 :=
    _root_.Real.goldenRatio_sq
  rw [PaperLib.Real.goldenRatio_zpow_neg_two] at hr_lo
  rw [PaperLib.Real.goldenRatio_zpow_neg_one] at hr_hi
  have hfl : ⌊((n + 1 : ℕ) : ℝ) * _root_.Real.goldenRatio ^ 2⌋₊ =
      fibSuccShift (fibSuccShift n) + 2 := by
    rw [_root_.Nat.floor_eq_iff (mul_nonneg (_root_.Nat.cast_nonneg _) (sq_nonneg _))]
    push_cast
    rw [add_mul, one_mul, hmul]
    exact ⟨by linarith, by linarith⟩
  omega

private lemma fibSuccShift_eq_of_add_one_mul_bounds {x y : ℕ}
    (hlo : (y : ℝ) + 1 < ((x + 1 : ℕ) : ℝ) * _root_.Real.goldenRatio)
    (hhi : ((x + 1 : ℕ) : ℝ) * _root_.Real.goldenRatio < (y : ℝ) + 2) :
    fibSuccShift x = y := by
  have hfl : ⌊((x + 1 : ℕ) : ℝ) * _root_.Real.goldenRatio⌋₊ = y + 1 := by
    rw [_root_.Nat.floor_eq_iff
      (mul_nonneg (_root_.Nat.cast_nonneg _) _root_.Real.goldenRatio_pos.le)]
    push_cast at hlo hhi ⊢
    exact ⟨hlo.le, by linarith⟩
  rw [fibSuccShift_eq_floor, hfl]
  omega

/-! ### Golden-ratio floor algebra helpers -/

/-- Division by `Real.goldenRatio` under natural floor:
`⌊(n : ℝ) / Real.goldenRatio⌋₊ = ⌊(n : ℝ) * Real.goldenRatio⌋₊ - n`. -/
theorem floor_div_goldenRatio_eq (n : ℕ) :
    ⌊(n : ℝ) / _root_.Real.goldenRatio⌋₊ = ⌊(n : ℝ) * _root_.Real.goldenRatio⌋₊ - n := by
  have hdiv_nn : 0 ≤ (n : ℝ) / _root_.Real.goldenRatio :=
    div_nonneg (_root_.Nat.cast_nonneg n) _root_.Real.goldenRatio_pos.le
  have hinv : _root_.Real.goldenRatio⁻¹ = _root_.Real.goldenRatio - 1 := by
    rw [← zpow_neg_one, PaperLib.Real.goldenRatio_zpow_neg_one]
  have hmul_eq :
      (n : ℝ) / _root_.Real.goldenRatio + (n : ℕ) = (n : ℝ) * _root_.Real.goldenRatio := by
    rw [div_eq_mul_inv, hinv]
    linarith
  have hfl : ⌊(n : ℝ) * _root_.Real.goldenRatio⌋₊ = ⌊(n : ℝ) / _root_.Real.goldenRatio⌋₊ + n := by
    rw [← hmul_eq, _root_.Nat.floor_add_natCast hdiv_nn]
  omega

/-- Multiplication by `Real.goldenRatio ^ 2` under natural floor:
`⌊(n : ℝ) * Real.goldenRatio⌋₊ + n = ⌊(n : ℝ) * Real.goldenRatio ^ 2⌋₊`. -/
theorem floor_mul_goldenRatio_add (n : ℕ) :
    ⌊(n : ℝ) * _root_.Real.goldenRatio⌋₊ + n = ⌊(n : ℝ) * _root_.Real.goldenRatio ^ 2⌋₊ := by
  have hnn : 0 ≤ (n : ℝ) * _root_.Real.goldenRatio :=
    mul_nonneg (_root_.Nat.cast_nonneg n) _root_.Real.goldenRatio_pos.le
  have hmul :
      (n : ℝ) * _root_.Real.goldenRatio ^ 2 = (n : ℝ) * _root_.Real.goldenRatio + (n : ℕ) := by
    rw [_root_.Real.goldenRatio_sq]
    linarith
  rw [hmul, _root_.Nat.floor_add_natCast hnn]

/-- Nested golden-ratio floor identity: for `1 ≤ m`,
`⌊(⌊(m : ℝ) * Real.goldenRatio⌋₊ : ℝ) * Real.goldenRatio⌋₊ = ⌊(m : ℝ) * Real.goldenRatio⌋₊ + m - 1`.
-/
theorem floor_floor_mul_goldenRatio_mul_goldenRatio {m : ℕ} (hm : 1 ≤ m) :
    ⌊(⌊(m : ℝ) * _root_.Real.goldenRatio⌋₊ : ℝ) * _root_.Real.goldenRatio⌋₊ =
      ⌊(m : ℝ) * _root_.Real.goldenRatio⌋₊ + m - 1 := by
  set x : ℕ := ⌊(m : ℝ) * _root_.Real.goldenRatio⌋₊
  have hpos : 0 < _root_.Real.goldenRatio := _root_.Real.goldenRatio_pos
  have hfl_le : (x : ℝ) ≤ (m : ℝ) * _root_.Real.goldenRatio :=
    _root_.Nat.floor_le (mul_nonneg (_root_.Nat.cast_nonneg m) hpos.le)
  have hfl_lt : (m : ℝ) * _root_.Real.goldenRatio < (x : ℝ) + 1 := _root_.Nat.lt_floor_add_one _
  have hirr : Irrational ((m : ℝ) * _root_.Real.goldenRatio) :=
    _root_.Real.goldenRatio_irrational.natCast_mul (by omega)
  have hlt_x : (x : ℝ) < (m : ℝ) * _root_.Real.goldenRatio :=
    lt_of_le_of_ne hfl_le (hirr.ne_nat x).symm
  have hx1 : 1 ≤ x := by
    rw [_root_.Nat.le_floor_iff (mul_nonneg (_root_.Nat.cast_nonneg m) hpos.le),
      _root_.Nat.cast_one]
    have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
    exact one_le_mul_of_one_le_of_one_le hm1 _root_.Real.one_lt_goldenRatio.le
  have h1lt : 1 < _root_.Real.goldenRatio := _root_.Real.one_lt_goldenRatio
  have hlo_div : (m : ℝ) - 1 < (x : ℝ) / _root_.Real.goldenRatio := by
    rw [lt_div_iff₀ hpos]
    have _hsub : ((m : ℝ) - 1) * _root_.Real.goldenRatio =
        (m : ℝ) * _root_.Real.goldenRatio - _root_.Real.goldenRatio := by ring
    linarith
  have hhi_div : (x : ℝ) / _root_.Real.goldenRatio < (m : ℝ) := (div_lt_iff₀ hpos).mpr hlt_x
  have hinv : _root_.Real.goldenRatio⁻¹ = _root_.Real.goldenRatio - 1 := by
    rw [← zpow_neg_one, PaperLib.Real.goldenRatio_zpow_neg_one]
  have hmul_div :
      (x : ℝ) * _root_.Real.goldenRatio = (x : ℝ) + (x : ℝ) / _root_.Real.goldenRatio := by
    rw [div_eq_mul_inv, hinv]
    linarith
  rw [_root_.Nat.floor_eq_iff (mul_nonneg (_root_.Nat.cast_nonneg x) hpos.le)]
  have hsub_cast : ((x + m - 1 : ℕ) : ℝ) = (x : ℝ) + (m : ℝ) - 1 := by
    rw [_root_.Nat.cast_sub (by omega), _root_.Nat.cast_add, _root_.Nat.cast_one]
  rw [hsub_cast]
  exact ⟨by linarith, by linarith⟩

/-- Successor nested golden-ratio floor identity for all `m : ℕ`:
`⌊((⌊(m : ℝ) * Real.goldenRatio⌋₊ + 1 : ℕ) : ℝ) * Real.goldenRatio⌋₊ =`
`⌊(m : ℝ) * Real.goldenRatio⌋₊ + m + 1`. -/
theorem floor_succ_floor_mul_goldenRatio_mul_goldenRatio (m : ℕ) :
    ⌊((⌊(m : ℝ) * _root_.Real.goldenRatio⌋₊ + 1 : ℕ) : ℝ) * _root_.Real.goldenRatio⌋₊ =
      ⌊(m : ℝ) * _root_.Real.goldenRatio⌋₊ + m + 1 := by
  set x : ℕ := ⌊(m : ℝ) * _root_.Real.goldenRatio⌋₊
  have hpos : 0 < _root_.Real.goldenRatio := _root_.Real.goldenRatio_pos
  have h1lt : 1 < _root_.Real.goldenRatio := _root_.Real.one_lt_goldenRatio
  have hfl_le : (x : ℝ) ≤ (m : ℝ) * _root_.Real.goldenRatio :=
    _root_.Nat.floor_le (mul_nonneg (_root_.Nat.cast_nonneg m) hpos.le)
  have hfl_lt : (m : ℝ) * _root_.Real.goldenRatio < (x : ℝ) + 1 := _root_.Nat.lt_floor_add_one _
  have hlo_div : (m : ℝ) < ((x : ℝ) + 1) / _root_.Real.goldenRatio := (lt_div_iff₀ hpos).mpr hfl_lt
  have hhi_div : ((x : ℝ) + 1) / _root_.Real.goldenRatio < (m : ℝ) + 1 := by
    rw [div_lt_iff₀ hpos]
    have _hadd : ((m : ℝ) + 1) * _root_.Real.goldenRatio =
        (m : ℝ) * _root_.Real.goldenRatio + _root_.Real.goldenRatio := by ring
    linarith
  have hinv : _root_.Real.goldenRatio⁻¹ = _root_.Real.goldenRatio - 1 := by
    rw [← zpow_neg_one, PaperLib.Real.goldenRatio_zpow_neg_one]
  have hmul_div : ((x : ℝ) + 1) * _root_.Real.goldenRatio =
      ((x : ℝ) + 1) + ((x : ℝ) + 1) / _root_.Real.goldenRatio := by
    rw [div_eq_mul_inv, hinv]
    linarith
  rw [_root_.Nat.floor_eq_iff (mul_nonneg (_root_.Nat.cast_nonneg _) hpos.le)]
  push_cast
  exact ⟨by linarith, by linarith⟩

/-- Successor nested golden-ratio-squared floor identity for all `m : ℕ`:
`⌊((⌊(m : ℝ) * Real.goldenRatio⌋₊ + 1 : ℕ) : ℝ) * Real.goldenRatio ^ 2⌋₊ =`
`2 * ⌊(m : ℝ) * Real.goldenRatio⌋₊ + m + 2`. -/
theorem floor_succ_floor_mul_goldenRatio_mul_goldenRatio_sq (m : ℕ) :
    ⌊((⌊(m : ℝ) * _root_.Real.goldenRatio⌋₊ + 1 : ℕ) : ℝ) * _root_.Real.goldenRatio ^ 2⌋₊ =
      2 * ⌊(m : ℝ) * _root_.Real.goldenRatio⌋₊ + m + 2 := by
  rw [← floor_mul_goldenRatio_add (⌊(m : ℝ) * _root_.Real.goldenRatio⌋₊ + 1),
    floor_succ_floor_mul_goldenRatio_mul_goldenRatio m]
  omega

/-- Left inverse of `s ↦ ⌊s * φ⌋₊ + 1` under `k ↦ ⌊k / φ⌋₊` for `1 ≤ s`:
`⌊((⌊(s : ℝ) * Real.goldenRatio⌋₊ + 1 : ℕ) : ℝ) / Real.goldenRatio⌋₊ = s`. -/
theorem floor_div_goldenRatio_succ_floor_mul {s : ℕ} (hs : 1 ≤ s) :
    ⌊((⌊(s : ℝ) * _root_.Real.goldenRatio⌋₊ + 1 : ℕ) : ℝ) / _root_.Real.goldenRatio⌋₊ = s := by
  rw [floor_div_goldenRatio_eq, floor_succ_floor_mul_goldenRatio_mul_goldenRatio s]
  omega

/-! ### Action of `Nat.fibSuccShift` on Beatty–Fibonacci families -/

private lemma one_lt_goldenRatio_sub_lt_two_of_abs_lt {δ : ℝ}
    (hδ : |δ| < _root_.Real.goldenRatio ^ (-2 : ℤ)) :
    1 < _root_.Real.goldenRatio - δ ∧ _root_.Real.goldenRatio - δ < 2 := by
  obtain ⟨hlo, hhi⟩ := abs_lt.mp hδ
  have hlt1 : _root_.Real.goldenRatio ^ (-2 : ℤ) < _root_.Real.goldenRatio ^ (-1 : ℤ) :=
    zpow_lt_zpow_right₀ _root_.Real.one_lt_goldenRatio (by decide)
  rw [PaperLib.Real.goldenRatio_zpow_neg_one, PaperLib.Real.goldenRatio_zpow_neg_two] at hlt1
  rw [PaperLib.Real.goldenRatio_zpow_neg_two] at hlo hhi
  exact ⟨by linarith, by linarith⟩

private lemma add_one_mul_goldenRatio_linear_fib (a b m : ℕ) :
    ((a * fib m + b * fib (m + 1) + 1 : ℕ) : ℝ) * _root_.Real.goldenRatio =
      ((a * fib (m + 1) + b * fib (m + 2) : ℕ) : ℝ) +
        (_root_.Real.goldenRatio -
          ((b : ℝ) - (a : ℝ) * _root_.Real.goldenRatio) *
            (-_root_.Real.goldenRatio) ^ (-(m : ℤ) - 1)) := by
  have h1 : (fib m : ℝ) * _root_.Real.goldenRatio =
      (fib (m + 1) : ℝ) - (-_root_.Real.goldenRatio) ^ (-(m : ℤ)) :=
    PaperLib.Real.fib_mul_goldenRatio m
  have h2 : (fib (m + 1) : ℝ) * _root_.Real.goldenRatio =
      (fib (m + 2) : ℝ) - (-_root_.Real.goldenRatio) ^ (-(m : ℤ) - 1) := by
    have hraw := PaperLib.Real.fib_mul_goldenRatio (m + 1)
    rwa [show m + 1 + 1 = m + 2 from rfl,
      show -((m + 1 : ℕ) : ℤ) = -(m : ℤ) - 1 by omega] at hraw
  have hpow := PaperLib.Real.neg_goldenRatio_zpow_step m
  simp only [_root_.Nat.cast_add, _root_.Nat.cast_mul, _root_.Nat.cast_one]
  rw [add_mul, add_mul, mul_assoc (a : ℝ), mul_assoc (b : ℝ), h1, h2, one_mul, hpow]
  generalize (-_root_.Real.goldenRatio) ^ (-(m : ℤ) - 1) = p
  linarith

private lemma fibSuccShift_linear_fib_of_sub_neg {a b m : ℕ} (hm : 2 ≤ m)
    (hlo : -(_root_.Real.goldenRatio ^ 2) < (b : ℝ) - (a : ℝ) * _root_.Real.goldenRatio)
    (hhi : (b : ℝ) - (a : ℝ) * _root_.Real.goldenRatio < 0) :
    fibSuccShift (a * fib m + b * fib (m + 1)) = a * fib (m + 1) + b * fib (m + 2) := by
  set c : ℝ := (b : ℝ) - (a : ℝ) * _root_.Real.goldenRatio
  set δ : ℝ := c * (-_root_.Real.goldenRatio) ^ (-(m : ℤ) - 1)
  have hc_neg : 0 < -c := by linarith
  have hc_lt : -c < _root_.Real.goldenRatio ^ (2 : ℤ) := by
    rw [show (2 : ℤ) = ((2 : ℕ) : ℤ) by rfl, zpow_natCast]
    linarith
  have h1lt : 1 < _root_.Real.goldenRatio := _root_.Real.one_lt_goldenRatio
  have hpow_pos_abs : 0 < _root_.Real.goldenRatio ^ (-(m : ℤ) - 1) :=
    zpow_pos _root_.Real.goldenRatio_pos _
  have hbounds : 1 < _root_.Real.goldenRatio - δ ∧ _root_.Real.goldenRatio - δ < 2 := by
    rcases _root_.Nat.even_or_odd m with hm_even | hm_odd
    · have hpow_neg : (-_root_.Real.goldenRatio) ^ (-(m : ℤ) - 1) =
          -(_root_.Real.goldenRatio ^ (-(m : ℤ) - 1)) := by
        simpa [_root_.Nat.cast_add, neg_add_rev, sub_eq_add_neg, add_comm] using
          PaperLib.Real.neg_goldenRatio_zpow_neg_of_odd hm_even.add_one
      have hδ_eq : δ = (-c) * _root_.Real.goldenRatio ^ (-(m : ℤ) - 1) := by
        dsimp [δ]; rw [hpow_neg]; ring
      have hδ_pos : 0 < δ := hδ_eq ▸ mul_pos hc_neg hpow_pos_abs
      have hδ_lt : δ < _root_.Real.goldenRatio ^ (-1 : ℤ) := by
        calc
          δ = (-c) * _root_.Real.goldenRatio ^ (-(m : ℤ) - 1) := hδ_eq
          _ < _root_.Real.goldenRatio ^ (2 : ℤ) * _root_.Real.goldenRatio ^ (-(m : ℤ) - 1) := by
            gcongr
          _ = _root_.Real.goldenRatio ^ ((2 : ℤ) + (-(m : ℤ) - 1)) :=
            (zpow_add₀ _root_.Real.goldenRatio_ne_zero 2 (-(m : ℤ) - 1)).symm
          _ ≤ _root_.Real.goldenRatio ^ (-1 : ℤ) := zpow_le_zpow_right₀ h1lt.le (by omega)
      rw [PaperLib.Real.goldenRatio_zpow_neg_one] at hδ_lt
      have hlt2 : _root_.Real.goldenRatio < 2 := _root_.Real.goldenRatio_lt_two
      exact ⟨by linarith, by linarith⟩
    · have hm3 : 3 ≤ m := by rcases hm_odd with ⟨r, rfl⟩; omega
      have hpow_pos : (-_root_.Real.goldenRatio) ^ (-(m : ℤ) - 1) =
          _root_.Real.goldenRatio ^ (-(m : ℤ) - 1) := by
        simpa [_root_.Nat.cast_add, neg_add_rev, sub_eq_add_neg, add_comm] using
          PaperLib.Real.neg_goldenRatio_zpow_neg_of_even hm_odd.add_one
      have hδ_eq : δ = c * _root_.Real.goldenRatio ^ (-(m : ℤ) - 1) := by
        dsimp [δ]; rw [hpow_pos]
      have hδ_neg : δ < 0 := hδ_eq ▸ mul_neg_of_neg_of_pos hhi hpow_pos_abs
      have hneg_δ_lt : -δ < _root_.Real.goldenRatio ^ (-2 : ℤ) := by
        calc
          -δ = (-c) * _root_.Real.goldenRatio ^ (-(m : ℤ) - 1) := by rw [hδ_eq]; ring
          _ < _root_.Real.goldenRatio ^ (2 : ℤ) * _root_.Real.goldenRatio ^ (-(m : ℤ) - 1) := by
            gcongr
          _ = _root_.Real.goldenRatio ^ ((2 : ℤ) + (-(m : ℤ) - 1)) :=
            (zpow_add₀ _root_.Real.goldenRatio_ne_zero 2 (-(m : ℤ) - 1)).symm
          _ ≤ _root_.Real.goldenRatio ^ (-2 : ℤ) := zpow_le_zpow_right₀ h1lt.le (by omega)
      rw [PaperLib.Real.goldenRatio_zpow_neg_two] at hneg_δ_lt
      exact ⟨by linarith, by linarith⟩
  have heq := add_one_mul_goldenRatio_linear_fib a b m
  exact fibSuccShift_eq_of_add_one_mul_bounds (by linarith [hbounds.1]) (by linarith [hbounds.2])

/-- Action of `Nat.fibSuccShift` on the inverse-golden-ratio Beatty–Fibonacci family:
for `3 < m`,
`fibSuccShift ((n + 1) * fib m + fib (m - 1) * ⌊n / φ⌋₊) =`
`(n + 1) * fib (m + 1) + fib m * ⌊n / φ⌋₊`. -/
theorem fibSuccShift_beatty_inv_fib {n m : ℕ} (hm : 3 < m) :
    fibSuccShift ((n + 1) * fib m + fib (m - 1) * ⌊(n : ℝ) / _root_.Real.goldenRatio⌋₊) =
      (n + 1) * fib (m + 1) + fib m * ⌊(n : ℝ) / _root_.Real.goldenRatio⌋₊ := by
  obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
  have _hk3 : 3 ≤ k := by omega
  set a : ℕ := ⌊(n : ℝ) / _root_.Real.goldenRatio⌋₊
  have hdiv_nn : 0 ≤ (n : ℝ) / _root_.Real.goldenRatio :=
    div_nonneg (_root_.Nat.cast_nonneg n) _root_.Real.goldenRatio_pos.le
  have hfl_le : (a : ℝ) * _root_.Real.goldenRatio ≤ (n : ℝ) :=
    (le_div_iff₀ _root_.Real.goldenRatio_pos).mp (_root_.Nat.floor_le hdiv_nn)
  have hfl_lt : (n : ℝ) < ((a : ℝ) + 1) * _root_.Real.goldenRatio :=
    (div_lt_iff₀ _root_.Real.goldenRatio_pos).mp (_root_.Nat.lt_floor_add_one _)
  have hsq : _root_.Real.goldenRatio ^ 2 = _root_.Real.goldenRatio + 1 :=
    _root_.Real.goldenRatio_sq
  have hc_pos : 0 < ((n + 1 : ℕ) : ℝ) - (a : ℝ) * _root_.Real.goldenRatio := by
    push_cast; linarith
  have hc_lt : ((n + 1 : ℕ) : ℝ) - (a : ℝ) * _root_.Real.goldenRatio <
      _root_.Real.goldenRatio ^ (2 : ℤ) := by
    rw [show (2 : ℤ) = ((2 : ℕ) : ℤ) by rfl, zpow_natCast]
    push_cast
    linarith
  have habs : |(((n + 1 : ℕ) : ℝ) - (a : ℝ) * _root_.Real.goldenRatio) *
      (-_root_.Real.goldenRatio) ^ (-(k : ℤ) - 1)| < _root_.Real.goldenRatio ^ (-2 : ℤ) := by
    rw [abs_mul, PaperLib.Real.abs_neg_goldenRatio_zpow, abs_of_pos hc_pos]
    calc
      (((n + 1 : ℕ) : ℝ) - (a : ℝ) * _root_.Real.goldenRatio) *
          _root_.Real.goldenRatio ^ (-(k : ℤ) - 1)
        < _root_.Real.goldenRatio ^ (2 : ℤ) * _root_.Real.goldenRatio ^ (-(k : ℤ) - 1) := by
          gcongr
          exact zpow_pos _root_.Real.goldenRatio_pos _
      _ = _root_.Real.goldenRatio ^ ((2 : ℤ) + (-(k : ℤ) - 1)) :=
          (zpow_add₀ _root_.Real.goldenRatio_ne_zero 2 (-(k : ℤ) - 1)).symm
      _ ≤ _root_.Real.goldenRatio ^ (-2 : ℤ) :=
          zpow_le_zpow_right₀ _root_.Real.one_lt_goldenRatio.le (by omega)
  obtain ⟨hlo, hhi⟩ := one_lt_goldenRatio_sub_lt_two_of_abs_lt habs
  have heq := add_one_mul_goldenRatio_linear_fib a (n + 1) k
  have hsh : fibSuccShift (a * fib k + (n + 1) * fib (k + 1)) =
      a * fib (k + 1) + (n + 1) * fib (k + 2) :=
    fibSuccShift_eq_of_add_one_mul_bounds (by linarith) (by linarith)
  rw [show k + 1 + 1 = k + 2 from rfl, _root_.Nat.add_sub_cancel,
    add_comm ((n + 1) * fib (k + 1)), add_comm ((n + 1) * fib (k + 2)),
    mul_comm (fib k) a, mul_comm (fib (k + 1)) a]
  exact hsh

/-- Action of `Nat.fibSuccShift` on the shifted-square Beatty–Fibonacci family:
for `2 ≤ m`,
`fibSuccShift (⌊(n + φ^2) / φ⌋₊ * fib m + n * fib (m + 1)) =`
`⌊(n + φ^2) / φ⌋₊ * fib (m + 1) + n * fib (m + 2)`. -/
theorem fibSuccShift_beatty_add_sq_div_fib {n m : ℕ} (hm : 2 ≤ m) :
    fibSuccShift (⌊((n : ℝ) + _root_.Real.goldenRatio ^ 2) / _root_.Real.goldenRatio⌋₊ * fib m +
        n * fib (m + 1)) =
      ⌊((n : ℝ) + _root_.Real.goldenRatio ^ 2) / _root_.Real.goldenRatio⌋₊ * fib (m + 1) +
        n * fib (m + 2) := by
  set a : ℕ := ⌊((n : ℝ) + _root_.Real.goldenRatio ^ 2) / _root_.Real.goldenRatio⌋₊
  have hnn : 0 ≤ ((n : ℝ) + _root_.Real.goldenRatio ^ 2) / _root_.Real.goldenRatio :=
    div_nonneg (add_nonneg (_root_.Nat.cast_nonneg n) (sq_nonneg _)) _root_.Real.goldenRatio_pos.le
  have hfl_le : (a : ℝ) * _root_.Real.goldenRatio ≤ (n : ℝ) + _root_.Real.goldenRatio ^ 2 :=
    (le_div_iff₀ _root_.Real.goldenRatio_pos).mp (_root_.Nat.floor_le hnn)
  have hfl_lt : (n : ℝ) + _root_.Real.goldenRatio ^ 2 < ((a : ℝ) + 1) * _root_.Real.goldenRatio :=
    (div_lt_iff₀ _root_.Real.goldenRatio_pos).mp (_root_.Nat.lt_floor_add_one _)
  have hsq : _root_.Real.goldenRatio ^ 2 = _root_.Real.goldenRatio + 1 :=
    _root_.Real.goldenRatio_sq
  have hne : (a : ℝ) * _root_.Real.goldenRatio ≠ (n : ℝ) + _root_.Real.goldenRatio ^ 2 := by
    intro heq
    have heq' : (((a : ℤ) - 1 : ℤ) : ℝ) * _root_.Real.goldenRatio = ((n + 1 : ℤ) : ℝ) := by
      push_cast; linarith
    have hcoeff : (a : ℤ) - 1 ≠ 0 := by
      intro hz
      rw [hz, Int.cast_zero, zero_mul] at heq'
      have hpos : (0 : ℝ) < ((n + 1 : ℤ) : ℝ) := by exact_mod_cast _root_.Nat.succ_pos n
      linarith
    have hrat : _root_.Real.goldenRatio = (((n + 1 : ℤ) / ((a : ℤ) - 1) : ℚ) : ℝ) := by
      push_cast
      rw [eq_div_iff (by exact_mod_cast hcoeff), mul_comm]
      push_cast at heq'
      exact heq'
    exact _root_.Real.goldenRatio_irrational ⟨(n + 1 : ℤ) / ((a : ℤ) - 1), hrat.symm⟩
  have hfl_strict : (a : ℝ) * _root_.Real.goldenRatio < (n : ℝ) + _root_.Real.goldenRatio ^ 2 :=
    lt_of_le_of_ne hfl_le hne
  exact fibSuccShift_linear_fib_of_sub_neg hm (by linarith) (by linarith)

/-- Non-negativity / subtraction guard for the `⌊n * φ⌋₊`-shifted Beatty–Fibonacci family:
for `1 ≤ n` and `1 ≤ m`, `fib (m + 1) ≤ ⌊(n : ℝ) * Real.goldenRatio⌋₊ * fib m + n * fib (m - 1)`. -/
theorem fib_add_one_le_floor_mul_goldenRatio_fib {n m : ℕ} (hn : 1 ≤ n) (hm : 1 ≤ m) :
    fib (m + 1) ≤ ⌊(n : ℝ) * _root_.Real.goldenRatio⌋₊ * fib m + n * fib (m - 1) := by
  have hfl1 : 1 ≤ ⌊(n : ℝ) * _root_.Real.goldenRatio⌋₊ := by
    rw [_root_.Nat.le_floor_iff
      (mul_nonneg (_root_.Nat.cast_nonneg n) _root_.Real.goldenRatio_pos.le), _root_.Nat.cast_one]
    have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    exact one_le_mul_of_one_le_of_one_le hn1 _root_.Real.one_lt_goldenRatio.le
  have hfib : fib (m + 1) = fib (m - 1) + fib m := by
    rw [show m + 1 = (m - 1) + 2 by omega, fib_add_two, _root_.Nat.sub_add_cancel hm]
  have hmul1 : fib m ≤ ⌊(n : ℝ) * _root_.Real.goldenRatio⌋₊ * fib m :=
    _root_.Nat.le_mul_of_pos_left (fib m) hfl1
  have hmul2 : fib (m - 1) ≤ n * fib (m - 1) :=
    _root_.Nat.le_mul_of_pos_left (fib (m - 1)) hn
  omega

/-- Action of `Nat.fibSuccShift` on the subtracted Beatty–Fibonacci family:
for `1 ≤ n` and `1 ≤ m`,
`fibSuccShift (⌊n * φ⌋₊ * fib m + n * fib (m - 1) - fib (m + 1)) =`
`⌊n * φ⌋₊ * fib (m + 1) + n * fib m - fib (m + 2)`. -/
theorem fibSuccShift_beatty_mul_sub_fib {n m : ℕ} (hn : 1 ≤ n) (hm : 1 ≤ m) :
    fibSuccShift
        (⌊(n : ℝ) * _root_.Real.goldenRatio⌋₊ * fib m + n * fib (m - 1) - fib (m + 1)) =
      ⌊(n : ℝ) * _root_.Real.goldenRatio⌋₊ * fib (m + 1) + n * fib m - fib (m + 2) := by
  set s : ℕ := ⌊(n : ℝ) * _root_.Real.goldenRatio⌋₊
  set x : ℕ := s * fib m + n * fib (m - 1) - fib (m + 1)
  set y : ℕ := s * fib (m + 1) + n * fib m - fib (m + 2)
  have hle1 : fib (m + 1) ≤ s * fib m + n * fib (m - 1) :=
    fib_add_one_le_floor_mul_goldenRatio_fib hn hm
  have hle2 : fib (m + 2) ≤ s * fib (m + 1) + n * fib m := by
    simpa [_root_.Nat.add_sub_cancel] using
      fib_add_one_le_floor_mul_goldenRatio_fib hn (_root_.Nat.le_add_left 1 m)
  have hfm : (fib m : ℝ) * _root_.Real.goldenRatio =
      (fib (m + 1) : ℝ) - (-_root_.Real.goldenRatio) ^ (-(m : ℤ)) :=
    PaperLib.Real.fib_mul_goldenRatio m
  have hfm1 : (fib (m - 1) : ℝ) * _root_.Real.goldenRatio =
      (fib m : ℝ) - (-_root_.Real.goldenRatio) ^ (-((m - 1 : ℕ) : ℤ)) := by
    simpa [_root_.Nat.sub_add_cancel hm] using PaperLib.Real.fib_mul_goldenRatio (m - 1)
  have hfp1 : (fib (m + 1) : ℝ) * _root_.Real.goldenRatio =
      (fib (m + 2) : ℝ) - (-_root_.Real.goldenRatio) ^ (-(m : ℤ) - 1) := by
    have hraw := PaperLib.Real.fib_mul_goldenRatio (m + 1)
    rwa [show m + 1 + 1 = m + 2 from rfl,
      show -((m + 1 : ℕ) : ℤ) = -(m : ℤ) - 1 by omega] at hraw
  have hne : -_root_.Real.goldenRatio ≠ 0 := neg_ne_zero.mpr _root_.Real.goldenRatio_ne_zero
  have hpow1 := PaperLib.Real.neg_goldenRatio_zpow_step m
  have hpow2 : (-_root_.Real.goldenRatio) ^ (-((m - 1 : ℕ) : ℤ)) =
      (_root_.Real.goldenRatio + 1) * (-_root_.Real.goldenRatio) ^ (-(m : ℤ) - 1) := by
    calc
      (-_root_.Real.goldenRatio) ^ (-((m - 1 : ℕ) : ℤ))
        = (-_root_.Real.goldenRatio) ^ ((2 : ℤ) + (-(m : ℤ) - 1)) := by congr 1; omega
      _ = (-_root_.Real.goldenRatio) ^ (2 : ℤ) * (-_root_.Real.goldenRatio) ^ (-(m : ℤ) - 1) :=
          zpow_add₀ hne 2 (-(m : ℤ) - 1)
      _ = (_root_.Real.goldenRatio + 1) * (-_root_.Real.goldenRatio) ^ (-(m : ℤ) - 1) := by
          rw [show (2 : ℤ) = ((2 : ℕ) : ℤ) by rfl, zpow_natCast, neg_sq,
            _root_.Real.goldenRatio_sq]
  have hcast_x : ((x + 1 : ℕ) : ℝ) =
      (s : ℝ) * fib m + (n : ℝ) * fib (m - 1) - fib (m + 1) + 1 := by
    dsimp [x]
    rw [_root_.Nat.cast_add, _root_.Nat.cast_sub hle1, _root_.Nat.cast_add, _root_.Nat.cast_mul,
      _root_.Nat.cast_mul, _root_.Nat.cast_one]
  have hcast_y : (y : ℝ) = (s : ℝ) * fib (m + 1) + (n : ℝ) * fib m - fib (m + 2) := by
    dsimp [y]
    rw [_root_.Nat.cast_sub hle2, _root_.Nat.cast_add, _root_.Nat.cast_mul, _root_.Nat.cast_mul]
  set δ : ℝ := (((n : ℝ) * _root_.Real.goldenRatio - (s : ℝ)) * _root_.Real.goldenRatio - 1) *
      (-_root_.Real.goldenRatio) ^ (-(m : ℤ) - 1)
  have hexp : ((x + 1 : ℕ) : ℝ) * _root_.Real.goldenRatio =
      (y : ℝ) + (_root_.Real.goldenRatio - δ) := by
    rw [hcast_x, hcast_y]
    dsimp [δ]
    have hsq : _root_.Real.goldenRatio ^ 2 = _root_.Real.goldenRatio + 1 :=
      _root_.Real.goldenRatio_sq
    calc
      ((s : ℝ) * fib m + (n : ℝ) * fib (m - 1) - fib (m + 1) + 1) * _root_.Real.goldenRatio
        = (s : ℝ) * ((fib m : ℝ) * _root_.Real.goldenRatio) +
            (n : ℝ) * ((fib (m - 1) : ℝ) * _root_.Real.goldenRatio) -
            (fib (m + 1) : ℝ) * _root_.Real.goldenRatio + _root_.Real.goldenRatio := by ring
      _ = (s : ℝ) * ((fib (m + 1) : ℝ) - (-_root_.Real.goldenRatio) ^ (-(m : ℤ))) +
            (n : ℝ) * ((fib m : ℝ) - (-_root_.Real.goldenRatio) ^ (-((m - 1 : ℕ) : ℤ))) -
            ((fib (m + 2) : ℝ) - (-_root_.Real.goldenRatio) ^ (-(m : ℤ) - 1)) +
            _root_.Real.goldenRatio := by rw [hfm, hfm1, hfp1]
      _ = ((s : ℝ) * fib (m + 1) + (n : ℝ) * fib m - fib (m + 2)) +
            (_root_.Real.goldenRatio -
              ((n : ℝ) * (_root_.Real.goldenRatio + 1) - (s : ℝ) * _root_.Real.goldenRatio - 1) *
                (-_root_.Real.goldenRatio) ^ (-(m : ℤ) - 1)) := by
          rw [hpow1, hpow2]
          generalize (-_root_.Real.goldenRatio) ^ (-(m : ℤ) - 1) = p
          linarith
      _ = ((s : ℝ) * fib (m + 1) + (n : ℝ) * fib m - fib (m + 2)) +
            (_root_.Real.goldenRatio -
              (((n : ℝ) * _root_.Real.goldenRatio - (s : ℝ)) * _root_.Real.goldenRatio - 1) *
                (-_root_.Real.goldenRatio) ^ (-(m : ℤ) - 1)) := by
          have hlin : (n : ℝ) * (_root_.Real.goldenRatio + 1) - (s : ℝ) * _root_.Real.goldenRatio -
              1 = ((n : ℝ) * _root_.Real.goldenRatio - (s : ℝ)) * _root_.Real.goldenRatio - 1 := by
            calc
              (n : ℝ) * (_root_.Real.goldenRatio + 1) - (s : ℝ) * _root_.Real.goldenRatio - 1
                = (n : ℝ) * _root_.Real.goldenRatio ^ 2 -
                    (s : ℝ) * _root_.Real.goldenRatio - 1 := by rw [hsq]
              _ = ((n : ℝ) * _root_.Real.goldenRatio - (s : ℝ)) *
                    _root_.Real.goldenRatio - 1 := by ring
          rw [hlin]
  have hfl_le : (s : ℝ) ≤ (n : ℝ) * _root_.Real.goldenRatio :=
    _root_.Nat.floor_le (mul_nonneg (_root_.Nat.cast_nonneg n) _root_.Real.goldenRatio_pos.le)
  have hfl_lt : (n : ℝ) * _root_.Real.goldenRatio < (s : ℝ) + 1 := _root_.Nat.lt_floor_add_one _
  have hirr : Irrational ((n : ℝ) * _root_.Real.goldenRatio) :=
    _root_.Real.goldenRatio_irrational.natCast_mul (by omega)
  have hlt_s : (s : ℝ) < (n : ℝ) * _root_.Real.goldenRatio :=
    lt_of_le_of_ne hfl_le (hirr.ne_nat s).symm
  have hpos_frac : 0 < (n : ℝ) * _root_.Real.goldenRatio - (s : ℝ) := sub_pos.mpr hlt_s
  have hlt_frac : (n : ℝ) * _root_.Real.goldenRatio - (s : ℝ) < 1 := by linarith
  have hpos_phi : 0 < _root_.Real.goldenRatio := _root_.Real.goldenRatio_pos
  have hlt2 : _root_.Real.goldenRatio < 2 := _root_.Real.goldenRatio_lt_two
  have hmul_pos : 0 < ((n : ℝ) * _root_.Real.goldenRatio - (s : ℝ)) * _root_.Real.goldenRatio :=
    mul_pos hpos_frac hpos_phi
  have hmul_lt :
      ((n : ℝ) * _root_.Real.goldenRatio - (s : ℝ)) * _root_.Real.goldenRatio <
        _root_.Real.goldenRatio :=
    (mul_lt_iff_lt_one_left hpos_phi).mpr hlt_frac
  have hc_abs :
      |((n : ℝ) * _root_.Real.goldenRatio - (s : ℝ)) * _root_.Real.goldenRatio - 1| < 1 := by
    rw [abs_lt]
    exact ⟨by linarith, by linarith⟩
  have habs : |δ| < _root_.Real.goldenRatio ^ (-2 : ℤ) := by
    dsimp [δ]
    rw [abs_mul, PaperLib.Real.abs_neg_goldenRatio_zpow]
    have hpow_le : _root_.Real.goldenRatio ^ (-(m : ℤ) - 1) ≤ _root_.Real.goldenRatio ^ (-2 : ℤ) :=
      zpow_le_zpow_right₀ _root_.Real.one_lt_goldenRatio.le (by omega)
    have hpow_pos : 0 < _root_.Real.goldenRatio ^ (-(m : ℤ) - 1) := zpow_pos hpos_phi _
    nlinarith
  obtain ⟨hlo, hhi⟩ := one_lt_goldenRatio_sub_lt_two_of_abs_lt habs
  exact fibSuccShift_eq_of_add_one_mul_bounds (by linarith) (by linarith)

/-- Action of `Nat.fibSuccShift` on the `(n + 1, ⌊n * φ⌋₊)` Beatty–Fibonacci family:
for `2 ≤ m`,
`fibSuccShift ((n + 1) * fib m + ⌊n * φ⌋₊ * fib (m + 1)) =`
`(n + 1) * fib (m + 1) + ⌊n * φ⌋₊ * fib (m + 2)`. -/
theorem fibSuccShift_succ_mul_add_beatty_fib {n m : ℕ} (hm : 2 ≤ m) :
    fibSuccShift ((n + 1) * fib m + ⌊(n : ℝ) * _root_.Real.goldenRatio⌋₊ * fib (m + 1)) =
      (n + 1) * fib (m + 1) + ⌊(n : ℝ) * _root_.Real.goldenRatio⌋₊ * fib (m + 2) := by
  set b : ℕ := ⌊(n : ℝ) * _root_.Real.goldenRatio⌋₊
  have hnn : 0 ≤ (n : ℝ) * _root_.Real.goldenRatio :=
    mul_nonneg (_root_.Nat.cast_nonneg n) _root_.Real.goldenRatio_pos.le
  have hfl_le : (b : ℝ) ≤ (n : ℝ) * _root_.Real.goldenRatio := _root_.Nat.floor_le hnn
  have hfl_lt : (n : ℝ) * _root_.Real.goldenRatio < (b : ℝ) + 1 := _root_.Nat.lt_floor_add_one _
  have hsq : _root_.Real.goldenRatio ^ 2 = _root_.Real.goldenRatio + 1 :=
    _root_.Real.goldenRatio_sq
  have hpos : 0 < _root_.Real.goldenRatio := _root_.Real.goldenRatio_pos
  have hlo : -(_root_.Real.goldenRatio ^ 2) <
      (b : ℝ) - ((n + 1 : ℕ) : ℝ) * _root_.Real.goldenRatio := by
    push_cast; linarith
  have hhi : (b : ℝ) - ((n + 1 : ℕ) : ℝ) * _root_.Real.goldenRatio < 0 := by
    push_cast; linarith
  exact fibSuccShift_linear_fib_of_sub_neg hm hlo hhi

/-! ### Zeckendorf minimal-index parity and the golden-ratio Beatty partition -/

private lemma evenMin_imp_mem_beatty_phi {n : ℕ} (hn : 0 < n)
    (h : ∃ k ∈ n.zeckendorf, Even k ∧ ∀ j ∈ n.zeckendorf, k ≤ j) :
    ∃ m ≥ (1 : ℕ), n = ⌊(m : ℝ) * _root_.Real.goldenRatio⌋₊ := by
  have hlt : n < fibSuccShift n := lt_fibSuccShift hn
  refine ⟨fibSuccShift n - n, _root_.Nat.sub_pos_of_lt hlt, ?_⟩
  have hmul := PaperLib.Real.natCast_mul_goldenRatio_eq_fibSuccShift_sub n
  obtain ⟨hr_pos, hr_lt⟩ := PaperLib.Real.zeckendorfGoldenResidual_bounds_of_evenMin hn h
  have hphi_pos : 0 < _root_.Real.goldenRatio := _root_.Real.goldenRatio_pos
  have hsq : _root_.Real.goldenRatio ^ 2 = _root_.Real.goldenRatio + 1 :=
    _root_.Real.goldenRatio_sq
  have hcast : ((fibSuccShift n - n : ℕ) : ℝ) * _root_.Real.goldenRatio =
      (n : ℝ) + _root_.Real.goldenRatio * PaperLib.Real.zeckendorfGoldenResidual n := by
    rw [_root_.Nat.cast_sub hlt.le]
    nlinarith
  have hprod_lt : _root_.Real.goldenRatio * PaperLib.Real.zeckendorfGoldenResidual n < 1 := by
    calc
      _root_.Real.goldenRatio * PaperLib.Real.zeckendorfGoldenResidual n
        < _root_.Real.goldenRatio * _root_.Real.goldenRatio ^ (-1 : ℤ) := by gcongr
      _ = 1 := by rw [zpow_neg_one, mul_inv_cancel₀ _root_.Real.goldenRatio_ne_zero]
  have hprod_pos : 0 < _root_.Real.goldenRatio * PaperLib.Real.zeckendorfGoldenResidual n :=
    mul_pos hphi_pos hr_pos
  symm
  rw [_root_.Nat.floor_eq_iff (mul_nonneg (_root_.Nat.cast_nonneg _) hphi_pos.le), hcast]
  exact ⟨by linarith, by linarith⟩

private lemma oddMin_imp_mem_beatty_phiSq {n : ℕ} (hn : 0 < n)
    (h : ∃ k ∈ n.zeckendorf, Odd k ∧ ∀ j ∈ n.zeckendorf, k ≤ j) :
    ∃ m ≥ (1 : ℕ), n = ⌊(m : ℝ) * _root_.Real.goldenRatio ^ 2⌋₊ := by
  have hmul := PaperLib.Real.natCast_mul_goldenRatio_eq_fibSuccShift_sub n
  obtain ⟨hr_lo, hr_neg⟩ := PaperLib.Real.zeckendorfGoldenResidual_bounds_of_oddMin hn h
  have hsq : _root_.Real.goldenRatio ^ 2 = _root_.Real.goldenRatio + 1 :=
    _root_.Real.goldenRatio_sq
  have hphi2_pos : 0 < _root_.Real.goldenRatio ^ 2 := sq_pos_of_pos _root_.Real.goldenRatio_pos
  set mReal : ℝ := 2 * (n : ℝ) - (fibSuccShift n : ℝ)
  have hm_eq : mReal * _root_.Real.goldenRatio ^ 2 =
      (n : ℝ) - _root_.Real.goldenRatio ^ 2 * PaperLib.Real.zeckendorfGoldenResidual n := by
    dsimp [mReal]; nlinarith
  have hprod_pos :
      0 < -(_root_.Real.goldenRatio ^ 2 * PaperLib.Real.zeckendorfGoldenResidual n) := by
    nlinarith
  have hprod_lt :
      -(_root_.Real.goldenRatio ^ 2 * PaperLib.Real.zeckendorfGoldenResidual n) < 1 := by
    have hmul_lt : _root_.Real.goldenRatio ^ 2 * (-(_root_.Real.goldenRatio ^ (-2 : ℤ))) <
        _root_.Real.goldenRatio ^ 2 * PaperLib.Real.zeckendorfGoldenResidual n := by gcongr
    have hinv : _root_.Real.goldenRatio ^ 2 * _root_.Real.goldenRatio ^ (-2 : ℤ) = 1 := by
      rw [show (-2 : ℤ) = -((2 : ℕ) : ℤ) by rfl, zpow_neg, zpow_natCast,
        mul_inv_cancel₀ hphi2_pos.ne']
    linarith
  have hm_pos : 0 < mReal := by
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
    have hmul_pos : 0 < mReal * _root_.Real.goldenRatio ^ 2 := by linarith
    exact (mul_pos_iff_of_pos_right hphi2_pos).mp hmul_pos
  have hlt2n : fibSuccShift n < 2 * n := by
    have hcast : ((fibSuccShift n : ℕ) : ℝ) < ((2 * n : ℕ) : ℝ) := by
      push_cast; dsimp [mReal] at hm_pos; linarith
    exact _root_.Nat.cast_lt.mp hcast
  refine ⟨2 * n - fibSuccShift n, _root_.Nat.sub_pos_of_lt hlt2n, ?_⟩
  have hcast_m : ((2 * n - fibSuccShift n : ℕ) : ℝ) = mReal := by
    rw [_root_.Nat.cast_sub hlt2n.le, _root_.Nat.cast_mul, _root_.Nat.cast_two]
  symm
  rw [_root_.Nat.floor_eq_iff (mul_nonneg (_root_.Nat.cast_nonneg _) hphi2_pos.le),
    hcast_m, hm_eq]
  exact ⟨by linarith, by linarith⟩

private lemma beatty_phi_ne_phiSq {m₁ m₂ : ℕ} (hm₁ : 1 ≤ m₁) (hm₂ : 1 ≤ m₂) :
    ⌊(m₁ : ℝ) * _root_.Real.goldenRatio⌋₊ ≠ ⌊(m₂ : ℝ) * _root_.Real.goldenRatio ^ 2⌋₊ := by
  have hdisj := Beatty.disjoint_natSeq_pos (Beatty.holderConjugate_fraenkel 1)
    (Beatty.irrational_fraenkelAlpha (le_refl 1))
  have hmem₁ : ⌊(m₁ : ℝ) * _root_.Real.goldenRatio⌋₊ ∈
      Beatty.natSeq (Beatty.fraenkelAlpha 1) '' Set.Ioi 0 :=
    ⟨m₁, hm₁, by rw [Beatty.natSeq_def, Beatty.fraenkelAlpha_one]⟩
  have hmem₂ : ⌊(m₂ : ℝ) * _root_.Real.goldenRatio ^ 2⌋₊ ∈
      Beatty.natSeq (Beatty.fraenkelBeta 1) '' Set.Ioi 0 :=
    ⟨m₂, hm₂, by rw [Beatty.natSeq_def, Beatty.fraenkelBeta_one]⟩
  intro heq
  exact Set.disjoint_left.mp hdisj hmem₁ (heq ▸ hmem₂)

private lemma zeckendorf_evenMin_or_oddMin {n : ℕ} (hn : 0 < n) :
    (∃ k ∈ n.zeckendorf, Even k ∧ ∀ j ∈ n.zeckendorf, k ≤ j) ∨
      (∃ k ∈ n.zeckendorf, Odd k ∧ ∀ j ∈ n.zeckendorf, k ≤ j) := by
  have hne : n.zeckendorf ≠ [] := by
    intro hnil
    have hsum := sum_zeckendorf_fib n
    rw [hnil, List.map_nil, List.sum_nil] at hsum
    omega
  have hfs_ne : n.zeckendorf.toFinset.Nonempty := by
    cases h : n.zeckendorf with
    | nil => exact (hne h).elim
    | cons a t => exact ⟨a, by simp⟩
  set k : ℕ := n.zeckendorf.toFinset.min' hfs_ne
  have hk_mem : k ∈ n.zeckendorf := List.mem_toFinset.mp (Finset.min'_mem _ hfs_ne)
  have hk_min : ∀ j ∈ n.zeckendorf, k ≤ j :=
    fun j hj ↦ Finset.min'_le _ j (List.mem_toFinset.mpr hj)
  rcases _root_.Nat.even_or_odd k with hk_even | hk_odd
  · exact Or.inl ⟨k, hk_mem, hk_even, hk_min⟩
  · exact Or.inr ⟨k, hk_mem, hk_odd, hk_min⟩

/-- Minimal-index parity characterization for the lower golden-ratio Beatty sequence:
for `0 < n`, the smallest index in `n.zeckendorf` is even if and only if
`n = ⌊(m : ℝ) * Real.goldenRatio⌋₊` for some `m ≥ 1`. -/
theorem zeckendorf_evenMin_iff_mem_beatty_phi {n : ℕ} (hn : 0 < n) :
    (∃ k ∈ n.zeckendorf, Even k ∧ ∀ j ∈ n.zeckendorf, k ≤ j) ↔
      ∃ m ≥ (1 : ℕ), n = ⌊(m : ℝ) * _root_.Real.goldenRatio⌋₊ := by
  constructor
  · exact evenMin_imp_mem_beatty_phi hn
  · rintro ⟨m, hm, rfl⟩
    rcases zeckendorf_evenMin_or_oddMin hn with h | h
    · exact h
    · obtain ⟨m', hm', heq⟩ := oddMin_imp_mem_beatty_phiSq hn h
      exact False.elim (beatty_phi_ne_phiSq hm hm' heq)

/-- Minimal-index parity characterization for the upper golden-ratio Beatty sequence:
for `0 < n`, the smallest index in `n.zeckendorf` is odd if and only if
`n = ⌊(m : ℝ) * Real.goldenRatio ^ 2⌋₊` for some `m ≥ 1`. -/
theorem zeckendorf_oddMin_iff_mem_beatty_phiSq {n : ℕ} (hn : 0 < n) :
    (∃ k ∈ n.zeckendorf, Odd k ∧ ∀ j ∈ n.zeckendorf, k ≤ j) ↔
      ∃ m ≥ (1 : ℕ), n = ⌊(m : ℝ) * _root_.Real.goldenRatio ^ 2⌋₊ := by
  constructor
  · exact oddMin_imp_mem_beatty_phiSq hn
  · rintro ⟨m, hm, rfl⟩
    rcases zeckendorf_evenMin_or_oddMin hn with h | h
    · obtain ⟨m', hm', heq⟩ := evenMin_imp_mem_beatty_phi hn h
      exact False.elim (beatty_phi_ne_phiSq hm' hm heq.symm)
    · exact h

end PaperLib.Nat
