/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.NumberTheory.DiophantineApproximation.Zaharescu.BurgessSquarefree

/-!
# Character sums and square roots for Zaharescu's Lemma 1

We extend the Burgess estimate to long intervals and derive the period bound for the
Jacobi symbol modulo an odd squarefree integer greater than one. We then lift square
roots modulo prime powers and combine them into a square root modulo the full modulus.
-/

public section

open scoped BigOperators
open Finset Real

namespace Zaharescu

/-! ### Section 1: Arbitrary-Length Burgess Bound and Period Bound -/

private lemma shiftedCharSum_add (d : ℕ) (M : ℤ) (H1 H2 : ℕ) :
    shiftedCharSum d M (H1 + H2) =
      shiftedCharSum d M H1 + shiftedCharSum d (M + (H1 : ℤ)) H2 := by
  unfold shiftedCharSum
  have hunion : Finset.Icc 1 (H1 + H2) = Finset.Icc 1 H1 ∪ Finset.Icc (H1 + 1) (H1 + H2) := by
    ext x; simp only [Finset.mem_Icc, Finset.mem_union]; omega
  have hdisj : Disjoint (Finset.Icc 1 H1) (Finset.Icc (H1 + 1) (H1 + H2)) := by
    rw [Finset.disjoint_left]; intro x hx1 hx2
    rw [Finset.mem_Icc] at hx1 hx2; omega
  rw [hunion, Finset.sum_union hdisj]
  congr 1
  refine Finset.sum_bij (fun m _ => m - H1) ?_ ?_ ?_ ?_
  · intro m hm; rw [Finset.mem_Icc] at hm ⊢; omega
  · intro m1 hm1 m2 hm2 heq; rw [Finset.mem_Icc] at hm1 hm2; omega
  · intro n hn; rw [Finset.mem_Icc] at hn
    exact ⟨n + H1, Finset.mem_Icc.mpr (by omega), by omega⟩
  · intro m hm; rw [Finset.mem_Icc] at hm
    congr 2; omega

private lemma shiftedCharSum_mul_blocks (d : ℕ) (M : ℤ) (k L : ℕ) :
    shiftedCharSum d M (k * L) =
      ∑ j ∈ Finset.range k, shiftedCharSum d (M + ((j * L : ℕ) : ℤ)) L := by
  induction k with
  | zero => simp [shiftedCharSum]
  | succ k ih =>
    rw [Nat.succ_mul, shiftedCharSum_add, ih, Finset.sum_range_succ]

/-- Extend the Burgess bound to arbitrary long intervals by cutting them into blocks. -/
theorem burgess_squarefree_any_length (hWeil : QuadraticWeilHyp) {δ : ℝ} (hδ : 0 < δ) :
    ∃ η : ℝ, 0 < η ∧ ∃ D0 : ℕ, 1 ≤ D0 ∧
      ∀ (d : ℕ), D0 ≤ d → Squarefree d → Odd d →
        ∀ (M : ℤ) (H : ℕ),
          (d : ℝ) ^ (1 / 4 + δ) ≤ (H : ℝ) →
          |shiftedCharSum d M H| ≤ (H : ℝ) * (d : ℝ) ^ (-η) := by
  let δ1 : ℝ := min δ (1 / 12)
  have hδ1 : 0 < δ1 := lt_min hδ (by norm_num)
  have hδ1_le : δ1 ≤ δ := min_le_left _ _
  have hδ1_12 : δ1 ≤ 1 / 12 := min_le_right _ _
  obtain ⟨η1, hη1, D1, _, hB1⟩ := burgess_squarefree_saving hWeil hδ1
  let η2 : ℝ := min η1 (1 / 48)
  have hη2 : 0 < η2 := lt_min hη1 (by norm_num)
  let η : ℝ := η2 / 2
  have hη : 0 < η := by positivity
  obtain ⟨N1, _, hN1⟩ := eventually_le_rpow (C := 2) (α := (1 / 48 : ℝ)) (by norm_num)
  obtain ⟨N2, _, hN2⟩ := eventually_le_rpow (C := 2) (α := η) hη
  let D0 : ℕ := max (max D1 N1) (max N2 16)
  refine ⟨η, hη, D0, by omega, fun d hd_ge hd_sqf hd_odd M H hH_low => ?_⟩
  have hd1 : 1 ≤ d := by omega
  have hdR1 : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd1
  have hd_pos : (0 : ℝ) < (d : ℝ) := by linarith
  by_cases hH_small : (H : ℝ) ≤ (d : ℝ) ^ (3 / 8 : ℝ)
  · have hH_low1 : (d : ℝ) ^ (1 / 4 + δ1) ≤ (H : ℝ) :=
      (Real.rpow_le_rpow_of_exponent_le hdR1 (by linarith)).trans hH_low
    have h1 := hB1 d (by omega) hd_sqf hd_odd M H hH_low1 hH_small
    have hη_le : η ≤ η1 := by
      have : η2 ≤ η1 := min_le_left _ _
      dsimp only [η]; linarith
    have hpow : (d : ℝ) ^ (-η1) ≤ (d : ℝ) ^ (-η) :=
      Real.rpow_le_rpow_of_exponent_le hdR1 (by linarith)
    exact h1.trans (mul_le_mul_of_nonneg_left hpow (Nat.cast_nonneg H))
  · push Not at hH_small
    let L : ℕ := Nat.floor ((d : ℝ) ^ (17 / 48 : ℝ))
    have hL_up : (L : ℝ) ≤ (d : ℝ) ^ (17 / 48 : ℝ) := Nat.floor_le (by positivity)
    have hL_le38 : (L : ℝ) ≤ (d : ℝ) ^ (3 / 8 : ℝ) :=
      hL_up.trans (Real.rpow_le_rpow_of_exponent_le hdR1 (by norm_num))
    have hL_low1 : (d : ℝ) ^ (1 / 4 + δ1) ≤ (L : ℝ) := by
      have h1 : (d : ℝ) ^ (1 / 3 : ℝ) + 1 ≤ (d : ℝ) ^ (17 / 48 : ℝ) := by
        have hN1' : (2 : ℝ) ≤ (d : ℝ) ^ (1 / 48 : ℝ) := hN1 d (by omega)
        have hmul := mul_le_mul_of_nonneg_left hN1' (Real.rpow_nonneg (le_of_lt hd_pos) (1 / 3 : ℝ))
        rw [← Real.rpow_add hd_pos] at hmul
        have h13 : (1 : ℝ) ≤ (d : ℝ) ^ (1 / 3 : ℝ) := Real.one_le_rpow hdR1 (by norm_num)
        have hexp : (1 / 3 : ℝ) + 1 / 48 = 17 / 48 := by norm_num
        rw [hexp] at hmul
        linarith
      have hlt : (d : ℝ) ^ (17 / 48 : ℝ) < (L : ℝ) + 1 := Nat.lt_floor_add_one _
      have h13_ge : (d : ℝ) ^ (1 / 4 + δ1) ≤ (d : ℝ) ^ (1 / 3 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le hdR1 (by linarith)
      linarith
    have hL_pos : 0 < L := by
      have : (1 : ℝ) ≤ (L : ℝ) := (Real.one_le_rpow hdR1 (by positivity)).trans hL_low1
      exact_mod_cast (by linarith : (0 : ℝ) < (L : ℝ))
    let k : ℕ := H / L
    let rem : ℕ := H % L
    have hH_split : H = k * L + rem := by
      have := Nat.div_add_mod H L
      dsimp only [k, rem]; nlinarith
    have hrem_lt : rem < L := Nat.mod_lt H hL_pos
    have hsum_split : shiftedCharSum d M H =
        (∑ j ∈ Finset.range k, shiftedCharSum d (M + ((j * L : ℕ) : ℤ)) L) +
        shiftedCharSum d (M + ((k * L : ℕ) : ℤ)) rem := by
      conv_lhs => rw [hH_split]
      rw [shiftedCharSum_add, shiftedCharSum_mul_blocks]
    have hblocks : |∑ j ∈ Finset.range k, shiftedCharSum d (M + ((j * L : ℕ) : ℤ)) L| ≤
        (H : ℝ) * (d : ℝ) ^ (-η1) := by
      calc
        |∑ j ∈ Finset.range k, shiftedCharSum d (M + ((j * L : ℕ) : ℤ)) L|
            ≤ ∑ j ∈ Finset.range k, |shiftedCharSum d (M + ((j * L : ℕ) : ℤ)) L| :=
              Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _j ∈ Finset.range k, ((L : ℝ) * (d : ℝ) ^ (-η1)) :=
              Finset.sum_le_sum fun j _ => hB1 d (by omega) hd_sqf hd_odd _ L hL_low1 hL_le38
        _ = ((k * L : ℕ) : ℝ) * (d : ℝ) ^ (-η1) := by
              simp [Finset.sum_const, nsmul_eq_mul, mul_assoc]
        _ ≤ (H : ℝ) * (d : ℝ) ^ (-η1) := by
              refine mul_le_mul_of_nonneg_right ?_ (by positivity)
              exact_mod_cast (by omega : k * L ≤ H)
    have hrem_bound : |shiftedCharSum d (M + ((k * L : ℕ) : ℤ)) rem| ≤
        (H : ℝ) * (d : ℝ) ^ (-(1 / 48 : ℝ)) := by
      have htriv : |shiftedCharSum d (M + ((k * L : ℕ) : ℤ)) rem| ≤ (rem : ℝ) := by
        unfold shiftedCharSum
        calc
          |∑ m ∈ Finset.Icc 1 rem, (jacobiSym (M + ↑(k * L) + ↑m) d : ℝ)|
              ≤ ∑ m ∈ Finset.Icc 1 rem, |(jacobiSym (M + ↑(k * L) + ↑m) d : ℝ)| :=
                Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ _m ∈ Finset.Icc 1 rem, (1 : ℝ) :=
                Finset.sum_le_sum fun _ _ => abs_jacobiSym_le_one _ _
          _ = (rem : ℝ) := by simp [Nat.card_Icc]
      have hrem_le_L : (rem : ℝ) ≤ (d : ℝ) ^ (17 / 48 : ℝ) :=
        (by exact_mod_cast hrem_lt.le : (rem : ℝ) ≤ (L : ℝ)).trans hL_up
      have hd17 : (d : ℝ) ^ (17 / 48 : ℝ) = (d : ℝ) ^ (3 / 8 : ℝ) * (d : ℝ) ^ (-(1 / 48 : ℝ)) := by
        rw [← Real.rpow_add hd_pos]; norm_num
      have h38_le_H : (d : ℝ) ^ (3 / 8 : ℝ) * (d : ℝ) ^ (-(1 / 48 : ℝ)) ≤
          (H : ℝ) * (d : ℝ) ^ (-(1 / 48 : ℝ)) :=
        mul_le_mul_of_nonneg_right (le_of_lt hH_small) (by positivity)
      exact htriv.trans (hrem_le_L.trans (hd17 ▸ h38_le_H))
    have htri : |shiftedCharSum d M H| ≤
        (H : ℝ) * (d : ℝ) ^ (-η1) + (H : ℝ) * (d : ℝ) ^ (-(1 / 48 : ℝ)) := by
      rw [hsum_split]
      exact (abs_add_le _ _).trans (add_le_add hblocks hrem_bound)
    have hp1 : (d : ℝ) ^ (-η1) ≤ (d : ℝ) ^ (-η2) :=
      Real.rpow_le_rpow_of_exponent_le hdR1 (by linarith [min_le_left η1 (1 / 48 : ℝ)])
    have hp2 : (d : ℝ) ^ (-(1 / 48 : ℝ)) ≤ (d : ℝ) ^ (-η2) :=
      Real.rpow_le_rpow_of_exponent_le hdR1 (by linarith [min_le_right η1 (1 / 48 : ℝ)])
    have h2le : 2 * (d : ℝ) ^ (-η2) ≤ (d : ℝ) ^ (-η) := by
      have hN2' : (2 : ℝ) ≤ (d : ℝ) ^ η := hN2 d (by omega)
      calc
        2 * (d : ℝ) ^ (-η2) ≤ (d : ℝ) ^ η * (d : ℝ) ^ (-η2) :=
          mul_le_mul_of_nonneg_right hN2' (by positivity)
        _ = (d : ℝ) ^ (-η) := by
          rw [← Real.rpow_add hd_pos]
          congr 1; dsimp only [η]; ring
    have hH_nn : 0 ≤ (H : ℝ) := Nat.cast_nonneg H
    calc
      |shiftedCharSum d M H|
          ≤ (H : ℝ) * (d : ℝ) ^ (-η1) + (H : ℝ) * (d : ℝ) ^ (-(1 / 48 : ℝ)) := htri
      _ ≤ (H : ℝ) * (d : ℝ) ^ (-η2) + (H : ℝ) * (d : ℝ) ^ (-η2) :=
          add_le_add (mul_le_mul_of_nonneg_left hp1 hH_nn) (mul_le_mul_of_nonneg_left hp2 hH_nn)
      _ = (H : ℝ) * (2 * (d : ℝ) ^ (-η2)) := by ring
      _ ≤ (H : ℝ) * (d : ℝ) ^ (-η) := mul_le_mul_of_nonneg_left h2le hH_nn

/-! ### Section 2: Complete Period Sum Vanishes for Odd Squarefree `m > 1` -/

private lemma sum_jacobiSym_prime_eq_zero {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) :
    ∑ x ∈ Finset.range p, (jacobiSym (x : ℤ) p : ℝ) = 0 := by
  have : Fact p.Prime := ⟨hp⟩
  have hchar : ringChar (ZMod p) ≠ 2 := by rw [ZMod.ringChar_zmod_n]; exact hp2
  have hsum_zmod : ∑ x ∈ Finset.range p, (jacobiSym (x : ℤ) p : ℝ) =
      ∑ a : ZMod p, (quadraticChar (ZMod p) a : ℝ) := by
    refine Finset.sum_bij (fun x _ => (x : ZMod p)) (fun _ _ => Finset.mem_univ _) ?_ ?_ ?_
    · intro x hx y hy hxy
      have := congrArg ZMod.val hxy
      rwa [ZMod.val_natCast_of_lt (Finset.mem_range.mp hx),
           ZMod.val_natCast_of_lt (Finset.mem_range.mp hy)] at this
    · intro a _
      exact ⟨a.val, Finset.mem_range.mpr (ZMod.val_lt a), ZMod.natCast_zmod_val a⟩
    · intro x _
      rw [← jacobiSym.legendreSym.to_jacobiSym]
      unfold legendreSym
      simp
  rw [hsum_zmod]
  obtain ⟨u, hu⟩ := FiniteField.exists_nonsquare hchar
  have hu0 : u ≠ 0 := by
    intro h0; rw [h0] at hu; exact hu ⟨0, by simp⟩
  have hchi_u : (quadraticChar (ZMod p) u : ℝ) = -1 := by
    have h1 : quadraticChar (ZMod p) u = -1 := (quadraticChar_neg_one_iff_not_isSquare).mpr hu
    simp [h1]
  have hmul : (quadraticChar (ZMod p) u : ℝ) * ∑ a : ZMod p, (quadraticChar (ZMod p) a : ℝ) =
      ∑ a : ZMod p, (quadraticChar (ZMod p) a : ℝ) := by
    rw [Finset.mul_sum]
    have h1 : ∑ a : ZMod p, (quadraticChar (ZMod p) u : ℝ) * (quadraticChar (ZMod p) a : ℝ) =
        ∑ a : ZMod p, (quadraticChar (ZMod p) (u * a) : ℝ) := by
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [map_mul]; push_cast; rfl
    rw [h1]
    exact Fintype.sum_equiv (Equiv.mulLeft₀ u hu0) _ _ (fun _ => rfl)
  rw [hchi_u] at hmul
  linarith

private lemma sum_jacobiSym_complete_eq_zero {m : ℕ} (hm : Squarefree m) (hodd : Odd m)
    (hm1 : 1 < m) (M : ℤ) :
    ∑ x ∈ Finset.range m, (jacobiSym (M + (x : ℤ)) m : ℝ) = 0 := by
  have hm0 : m ≠ 0 := hm.ne_zero
  have : NeZero m := ⟨hm0⟩
  have hshift : ∑ x ∈ Finset.range m, (jacobiSym (M + (x : ℤ)) m : ℝ) =
      ∑ x : ZMod m, (jacobiSym (x.val : ℤ) m : ℝ) := by
    have h1 : ∑ x ∈ Finset.range m, (jacobiSym (M + (x : ℤ)) m : ℝ) =
        ∑ x : ZMod m, (jacobiSym (M + (x.val : ℤ)) m : ℝ) := by
      refine Finset.sum_bij (fun x _ => (x : ZMod m)) (fun _ _ => Finset.mem_univ _) ?_ ?_ ?_
      · intro x hx y hy hxy
        have := congrArg ZMod.val hxy
        rwa [ZMod.val_natCast_of_lt (Finset.mem_range.mp hx),
             ZMod.val_natCast_of_lt (Finset.mem_range.mp hy)] at this
      · intro a _
        exact ⟨a.val, Finset.mem_range.mpr (ZMod.val_lt a), ZMod.natCast_zmod_val a⟩
      · intro x hx
        simp [ZMod.val_natCast_of_lt (Finset.mem_range.mp hx)]
    rw [h1]
    refine Fintype.sum_equiv (Equiv.addLeft (M : ZMod m)) _ _ fun x => ?_
    have hmod : M + (x.val : ℤ) ≡ (((M : ZMod m) + x).val : ℤ) [ZMOD m] := by
      rw [← ZMod.intCast_eq_intCast_iff]
      simp
    rw [jacobiSym.mod_left' hmod]; rfl
  rw [hshift]
  obtain ⟨p, hp_prime, hpm⟩ := Nat.exists_prime_and_dvd (by omega : m ≠ 1)
  rcases hpm with ⟨m', hm_eq⟩
  have hp2 : p ≠ 2 := by
    intro h2
    have h2m : 2 ∣ m := h2 ▸ ⟨m', hm_eq⟩
    exact (Nat.not_even_iff_odd.mpr hodd) (even_iff_two_dvd.mpr h2m)
  have hcop : Nat.Coprime p m' := by
    refine hp_prime.coprime_iff_not_dvd.mpr fun hpm' => ?_
    have hp2m : p * p ∣ m := by
      rcases hpm' with ⟨k, rfl⟩
      exact ⟨k, by rw [hm_eq]; ring⟩
    exact hp_prime.ne_one (Nat.isUnit_iff.mp (hm p hp2m))
  have hm'0 : m' ≠ 0 := by intro h0; rw [h0, mul_zero] at hm_eq; exact hm0 hm_eq
  have : NeZero p := ⟨hp_prime.ne_zero⟩
  have : NeZero m' := ⟨hm'0⟩
  have hfactor : ∑ x : ZMod (p * m'), (jacobiSym (x.val : ℤ) (p * m') : ℝ) =
      (∑ a : ZMod p, (jacobiSym (a.val : ℤ) p : ℝ)) *
      (∑ b : ZMod m', (jacobiSym (b.val : ℤ) m' : ℝ)) := by
    rw [Finset.sum_mul_sum, ← Fintype.sum_prod_type']
    let e := ZMod.chineseRemainder hcop
    refine Fintype.sum_equiv e _ _ fun x => ?_
    have hxa : (x.val : ℤ) ≡ ((e x).1.val : ℤ) [ZMOD p] := by
      rw [← ZMod.intCast_eq_intCast_iff]
      simp [e, ZMod.chineseRemainder]
    have hxb : (x.val : ℤ) ≡ ((e x).2.val : ℤ) [ZMOD m'] := by
      rw [← ZMod.intCast_eq_intCast_iff]
      simp [e, ZMod.chineseRemainder]
    rw [jacobiSym.mul_right]
    push_cast
    rw [jacobiSym.mod_left' hxa, jacobiSym.mod_left' hxb]
  have hp_zero : ∑ a : ZMod p, (jacobiSym (a.val : ℤ) p : ℝ) = 0 := by
    have h1 : ∑ x ∈ Finset.range p, (jacobiSym (x : ℤ) p : ℝ) =
        ∑ a : ZMod p, (jacobiSym (a.val : ℤ) p : ℝ) := by
      refine Finset.sum_bij (fun x _ => (x : ZMod p)) (fun _ _ => Finset.mem_univ _) ?_ ?_ ?_
      · intro x hx y hy hxy
        have := congrArg ZMod.val hxy
        rwa [ZMod.val_natCast_of_lt (Finset.mem_range.mp hx),
             ZMod.val_natCast_of_lt (Finset.mem_range.mp hy)] at this
      · intro a _
        exact ⟨a.val, Finset.mem_range.mpr (ZMod.val_lt a), ZMod.natCast_zmod_val a⟩
      · intro x hx
        simp [ZMod.val_natCast_of_lt (Finset.mem_range.mp hx)]
    rw [← h1, sum_jacobiSym_prime_eq_zero hp_prime hp2]
  subst hm_eq
  rw [hfactor, hp_zero, zero_mul]

/-- Complete periods cancel for odd squarefree moduli greater than one. -/
lemma abs_shiftedCharSum_le_period {m : ℕ} (hm : Squarefree m) (hodd : Odd m) (hm1 : 1 < m)
    (M : ℤ) (H : ℕ) :
    |shiftedCharSum m M H| ≤ (m : ℝ) := by
  have hm_pos : 0 < m := by omega
  let k := H / m
  let rem := H % m
  have hH : H = k * m + rem := by have := Nat.div_add_mod H m; dsimp only [k, rem]; nlinarith
  have hrem_lt : rem < m := Nat.mod_lt H hm_pos
  have hblock0 : ∀ N : ℤ, shiftedCharSum m N m = 0 := fun N => by
    unfold shiftedCharSum
    have hrew : ∑ x ∈ Finset.Icc 1 m, (jacobiSym (N + (x : ℤ)) m : ℝ) =
        ∑ x ∈ Finset.range m, (jacobiSym ((N + 1) + (x : ℤ)) m : ℝ) := by
      refine Finset.sum_bij (fun x _ => x - 1) ?_ ?_ ?_ ?_
      · intro x hx; rw [Finset.mem_Icc] at hx; rw [Finset.mem_range]; omega
      · intro x1 hx1 x2 hx2 heq; rw [Finset.mem_Icc] at hx1 hx2; omega
      · intro y hy; rw [Finset.mem_range] at hy
        exact ⟨y + 1, Finset.mem_Icc.mpr (by omega), by omega⟩
      · intro x hx; rw [Finset.mem_Icc] at hx; congr 2; omega
    rw [hrew]
    exact sum_jacobiSym_complete_eq_zero hm hodd hm1 (N + 1)
  have hsplit : shiftedCharSum m M H = shiftedCharSum m (M + ((k * m : ℕ) : ℤ)) rem := by
    conv_lhs => rw [hH]
    rw [shiftedCharSum_add, shiftedCharSum_mul_blocks]
    simp [hblock0]
  rw [hsplit]
  unfold shiftedCharSum
  calc
    |∑ x ∈ Finset.Icc 1 rem, (jacobiSym (M + ↑(k * m) + ↑x) m : ℝ)|
        ≤ ∑ x ∈ Finset.Icc 1 rem, |(jacobiSym (M + ↑(k * m) + ↑x) m : ℝ)| :=
          Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _x ∈ Finset.Icc 1 rem, (1 : ℝ) := Finset.sum_le_sum fun _ _ => abs_jacobiSym_le_one _ _
    _ = (rem : ℝ) := by simp [Nat.card_Icc]
    _ ≤ (m : ℝ) := by exact_mod_cast hrem_lt.le

/-! ### Section 3: Hensel Lifting and Chinese Remainder Theorem for Squares -/

private lemma exists_sq_modEq_prime_pow {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) {x : ℤ}
    (hleg : jacobiSym x p = 1) :
    ∀ e : ℕ, ∃ c : ℤ, c ^ 2 ≡ x [ZMOD (p ^ e : ℕ)] := by
  have : Fact p.Prime := ⟨hp⟩
  have hleg' : legendreSym p x = 1 := by
    rwa [← jacobiSym.legendreSym.to_jacobiSym] at hleg
  have hx_ne : (x : ZMod p) ≠ 0 := by
    intro h0
    have h0' : legendreSym p x = 0 := (legendreSym.eq_zero_iff p x).mpr h0
    omega
  have hsq : IsSquare (x : ZMod p) := (legendreSym.eq_one_iff p hx_ne).mp hleg'
  rcases hsq with ⟨r, hr⟩
  have hr_ne : r ≠ 0 := by
    intro h0; rw [h0, mul_zero] at hr; exact hx_ne hr
  intro e
  induction e with
  | zero => exact ⟨0, by simp [Int.ModEq]⟩
  | succ e ih =>
    rcases e with _ | e
    · refine ⟨(r.val : ℤ), ?_⟩
      rw [pow_one, ← ZMod.intCast_eq_intCast_iff]
      push_cast
      rw [ZMod.natCast_zmod_val, sq, ← hr]
    · obtain ⟨c, hc⟩ := ih
      have hc_ne : (c : ZMod p) ≠ 0 := by
        intro hc0
        have hp_dvd_pe : (p : ℤ) ∣ ((p ^ (e + 1) : ℕ) : ℤ) := by
          exact_mod_cast dvd_pow_self p (by omega : e + 1 ≠ 0)
        have hc_mod_p : c ^ 2 ≡ x [ZMOD p] := hc.of_dvd hp_dvd_pe
        have hx0 : (x : ZMod p) = 0 := by
          have := (ZMod.intCast_eq_intCast_iff (c ^ 2) x p).mpr hc_mod_p
          push_cast at this
          rw [hc0, zero_pow (by norm_num)] at this
          exact this.symm
        exact hx_ne hx0
      have h2c_ne : ((2 * c : ℤ) : ZMod p) ≠ 0 := by
        push_cast
        refine mul_ne_zero ?_ hc_ne
        intro h20
        have hdvd : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp (by simpa using h20)
        have hle : p ≤ 2 := Nat.le_of_dvd (by norm_num) hdvd
        have hge : 2 ≤ p := hp.two_le
        omega
      rcases Int.modEq_iff_dvd.mp hc.symm with ⟨k, hk⟩
      -- hk : c^2 - x = (p^(e+1) : ℕ) * k
      let tZ : ZMod p := -((k : ZMod p) * ((2 * c : ℤ) : ZMod p)⁻¹)
      let t : ℤ := (tZ.val : ℤ)
      have ht : ((2 * c * t + k : ℤ) : ZMod p) = 0 := by
        push_cast
        have htval : (t : ZMod p) = tZ := by simp [t]
        rw [htval]
        dsimp only [tZ]
        have h2c_cast : (2 : ZMod p) * (c : ZMod p) ≠ 0 := by simpa using h2c_ne
        have hmul : (2 : ZMod p) * (c : ZMod p) *
            -((k : ZMod p) * ((2 : ZMod p) * (c : ZMod p))⁻¹) =
            -(k : ZMod p) := by
          rw [mul_neg, mul_left_comm, mul_inv_cancel₀ h2c_cast, mul_one]
        push_cast
        rw [hmul, neg_add_cancel]
      have hp_dvd_lin : (p : ℤ) ∣ (2 * c * t + k) :=
        (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp ht
      rcases hp_dvd_lin with ⟨m, hm⟩
      refine ⟨c + t * ((p ^ (e + 1) : ℕ) : ℤ), ?_⟩
      rw [Int.modEq_iff_dvd]
      have hpe_sq : ((p ^ (e + 2) : ℕ) : ℤ) ∣ ((p ^ (e + 1) : ℕ) : ℤ) ^ 2 := by
        have : p ^ (e + 2) ∣ (p ^ (e + 1)) ^ 2 := by
          rw [← pow_mul]
          exact Nat.pow_dvd_pow p (by omega)
        exact_mod_cast this
      rcases hpe_sq with ⟨q2, hq2⟩
      refine ⟨-(m + t ^ 2 * q2), ?_⟩
      have hpe1 : ((p ^ (e + 2) : ℕ) : ℤ) = ((p ^ (e + 1) : ℕ) : ℤ) * (p : ℤ) := by
        push_cast [pow_succ]; ring
      calc
        x - (c + t * ((p ^ (e + 1) : ℕ) : ℤ)) ^ 2
            = -(c ^ 2 - x) - 2 * c * t * ((p ^ (e + 1) : ℕ) : ℤ) -
              t ^ 2 * ((p ^ (e + 1) : ℕ) : ℤ) ^ 2 := by ring
        _ = -(((p ^ (e + 1) : ℕ) : ℤ) * k) - 2 * c * t * ((p ^ (e + 1) : ℕ) : ℤ) -
              t ^ 2 * (((p ^ (e + 2) : ℕ) : ℤ) * q2) := by rw [hk, hq2]
        _ = -(((p ^ (e + 1) : ℕ) : ℤ) * (2 * c * t + k)) -
              ((p ^ (e + 2) : ℕ) : ℤ) * (t ^ 2 * q2) := by ring
        _ = -(((p ^ (e + 1) : ℕ) : ℤ) * ((p : ℤ) * m)) -
              ((p ^ (e + 2) : ℕ) : ℤ) * (t ^ 2 * q2) := by rw [hm]
        _ = ((p ^ (e + 2) : ℕ) : ℤ) * -(m + t ^ 2 * q2) := by rw [hpe1]; ring

private lemma exists_sq_modEq_two_pow {x : ℤ} (hx : x ≡ 1 [ZMOD 8]) :
    ∀ k : ℕ, ∃ c : ℤ, Odd c ∧ c ^ 2 ≡ x [ZMOD (2 ^ k : ℕ)] := by
  intro k
  induction k with
  | zero => exact ⟨1, ⟨0, rfl⟩, by simp [Int.ModEq]⟩
  | succ k ih =>
    by_cases hk : k ≤ 2
    · refine ⟨1, ⟨0, rfl⟩, ?_⟩
      have hdvd : ((2 ^ (k + 1) : ℕ) : ℤ) ∣ (8 : ℤ) := by
        have : 2 ^ (k + 1) ∣ 2 ^ 3 := Nat.pow_dvd_pow 2 (by omega)
        exact_mod_cast this
      simpa [one_pow] using hx.symm.of_dvd hdvd
    · push Not at hk
      obtain ⟨c, hc_odd, hc⟩ := ih
      rcases Int.modEq_iff_dvd.mp hc.symm with ⟨r, hr⟩
      -- hr : c^2 - x = (2^k : ℕ) * r
      let c' : ℤ := c + r * ((2 ^ (k - 1) : ℕ) : ℤ)
      have hc'_odd : Odd c' := by
        rcases hc_odd with ⟨u, rfl⟩
        have h2dvd : (2 : ℤ) ∣ ((2 ^ (k - 1) : ℕ) : ℤ) := by
          exact_mod_cast dvd_pow_self 2 (by omega : k - 1 ≠ 0)
        rcases h2dvd with ⟨v, hv⟩
        exact ⟨u + r * v, by dsimp only [c']; rw [hv]; ring⟩
      refine ⟨c', hc'_odd, ?_⟩
      rw [Int.modEq_iff_dvd]
      rcases hc_odd with ⟨u, rfl⟩
      have h2k : ((2 ^ k : ℕ) : ℤ) = 2 * ((2 ^ (k - 1) : ℕ) : ℤ) := by
        have : 2 ^ k = 2 * 2 ^ (k - 1) := by
          conv_lhs => rw [show k = (k - 1) + 1 by omega, pow_succ, mul_comm]
        exact_mod_cast this
      have h2k1 : ((2 ^ (k + 1) : ℕ) : ℤ) = 2 * ((2 ^ k : ℕ) : ℤ) := by
        push_cast [pow_succ]; ring
      have h2sq : ((2 ^ (k + 1) : ℕ) : ℤ) ∣ ((2 ^ (k - 1) : ℕ) : ℤ) ^ 2 := by
        have : 2 ^ (k + 1) ∣ (2 ^ (k - 1)) ^ 2 := by
          rw [← pow_mul]
          exact Nat.pow_dvd_pow 2 (by omega)
        exact_mod_cast this
      rcases h2sq with ⟨w, hw⟩
      refine ⟨-(r * (u + 1) + r ^ 2 * w), ?_⟩
      dsimp only [c']
      calc
        x - (2 * u + 1 + r * ((2 ^ (k - 1) : ℕ) : ℤ)) ^ 2
            = -((2 * u + 1) ^ 2 - x) - 2 * (2 * u + 1) * r * ((2 ^ (k - 1) : ℕ) : ℤ) -
              r ^ 2 * ((2 ^ (k - 1) : ℕ) : ℤ) ^ 2 := by ring
        _ = -(((2 ^ k : ℕ) : ℤ) * r) - (2 * u + 1) * r * (2 * ((2 ^ (k - 1) : ℕ) : ℤ)) -
              r ^ 2 * (((2 ^ (k + 1) : ℕ) : ℤ) * w) := by rw [hr, hw]; ring
        _ = -(((2 ^ k : ℕ) : ℤ) * r) - (2 * u + 1) * r * ((2 ^ k : ℕ) : ℤ) -
              ((2 ^ (k + 1) : ℕ) : ℤ) * (r ^ 2 * w) := by rw [← h2k]; ring
        _ = -((2 * ((2 ^ k : ℕ) : ℤ)) * (r * (u + 1))) -
              ((2 ^ (k + 1) : ℕ) : ℤ) * (r ^ 2 * w) := by ring
        _ = ((2 ^ (k + 1) : ℕ) : ℤ) * -(r * (u + 1) + r ^ 2 * w) := by rw [h2k1]; ring

private lemma exists_sq_modEq_mul {m1 m2 : ℕ} (hcop : Nat.Coprime m1 m2) {x : ℤ}
    (h1 : ∃ c1 : ℤ, c1 ^ 2 ≡ x [ZMOD m1]) (h2 : ∃ c2 : ℤ, c2 ^ 2 ≡ x [ZMOD m2]) :
    ∃ c : ℤ, c ^ 2 ≡ x [ZMOD ((m1 * m2 : ℕ) : ℤ)] := by
  rcases h1 with ⟨c1, hc1⟩
  rcases h2 with ⟨c2, hc2⟩
  have hbez : (Nat.gcdA m1 m2 : ℤ) * (m1 : ℤ) + (Nat.gcdB m1 m2 : ℤ) * (m2 : ℤ) = 1 := by
    have := Nat.gcd_eq_gcd_ab m1 m2
    rw [hcop.gcd_eq_one] at this
    push_cast at this; linarith
  let c' : ℤ := c1 * ((Nat.gcdB m1 m2 : ℤ) * (m2 : ℤ)) + c2 * ((Nat.gcdA m1 m2 : ℤ) * (m1 : ℤ))
  have hm1 : c' ≡ c1 [ZMOD m1] := by
    rw [Int.modEq_iff_dvd]
    refine ⟨c1 * Nat.gcdA m1 m2 - c2 * Nat.gcdA m1 m2, ?_⟩
    dsimp only [c']
    have : (Nat.gcdB m1 m2 : ℤ) * (m2 : ℤ) = 1 - (Nat.gcdA m1 m2 : ℤ) * (m1 : ℤ) := by linarith
    rw [this]; ring
  have hm2 : c' ≡ c2 [ZMOD m2] := by
    rw [Int.modEq_iff_dvd]
    refine ⟨c2 * Nat.gcdB m1 m2 - c1 * Nat.gcdB m1 m2, ?_⟩
    dsimp only [c']
    have : (Nat.gcdA m1 m2 : ℤ) * (m1 : ℤ) = 1 - (Nat.gcdB m1 m2 : ℤ) * (m2 : ℤ) := by linarith
    rw [this]; ring
  refine ⟨c', ?_⟩
  have hsq1 : c' ^ 2 ≡ x [ZMOD m1] := (hm1.pow 2).trans hc1
  have hsq2 : c' ^ 2 ≡ x [ZMOD m2] := (hm2.pow 2).trans hc2
  exact (Int.modEq_and_modEq_iff_modEq_mul (by simpa using hcop)).mp ⟨hsq1, hsq2⟩

/-- Combine square roots modulo prime powers by the Chinese remainder theorem. -/
lemma exists_sq_modEq_of_all_primes {q : ℕ} (hq : 1 ≤ q) {x : ℤ}
    (h2 : Even q → x ≡ 1 [ZMOD 8])
    (hodd : ∀ p ∈ q.primeFactors, p ≠ 2 → jacobiSym x p = 1) :
    ∃ c : ℤ, c ^ 2 ≡ x [ZMOD q] := by
  have hq0 : q ≠ 0 := by omega
  have hfac : ∏ p ∈ q.primeFactors, p ^ q.factorization p = q := by
    simpa [Finsupp.prod, Nat.support_factorization] using Nat.prod_factorization_pow_eq_self hq0
  have haux : ∀ s : Finset ℕ, (∀ p ∈ s, p ∈ q.primeFactors) →
      ∃ c : ℤ, c ^ 2 ≡ x [ZMOD ((∏ p ∈ s, p ^ q.factorization p : ℕ) : ℤ)] := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      intro _
      exact ⟨0, by simp [Int.ModEq]⟩
    | insert p s hp ih =>
      intro hsub
      have hp_mem : p ∈ q.primeFactors := hsub p (Finset.mem_insert_self p s)
      have hp_prime : p.Prime := Nat.prime_of_mem_primeFactors hp_mem
      have hs_sub : ∀ r ∈ s, r ∈ q.primeFactors := fun r hr => hsub r (Finset.mem_insert_of_mem hr)
      have hcop : Nat.Coprime (p ^ q.factorization p) (∏ r ∈ s, r ^ q.factorization r) := by
        refine Nat.Coprime.prod_right fun r hr => ?_
        have hr_prime : r.Prime := Nat.prime_of_mem_primeFactors (hs_sub r hr)
        have hpr : p ≠ r := fun heq => hp (heq ▸ hr)
        exact ((Nat.coprime_primes hp_prime hr_prime).mpr hpr).pow _ _
      have hp_sol : ∃ c1 : ℤ, c1 ^ 2 ≡ x [ZMOD ((p ^ q.factorization p : ℕ) : ℤ)] := by
        by_cases hp2 : p = 2
        · subst hp2
          have h2q : 2 ∣ q := Nat.dvd_of_mem_primeFactors hp_mem
          obtain ⟨c1, _, hc1⟩ :=
            exists_sq_modEq_two_pow (h2 (even_iff_two_dvd.mpr h2q)) (q.factorization 2)
          exact ⟨c1, hc1⟩
        · exact exists_sq_modEq_prime_pow hp_prime hp2 (hodd p hp_mem hp2) (q.factorization p)
      rw [Finset.prod_insert hp]
      exact exists_sq_modEq_mul hcop hp_sol (ih hs_sub)
  obtain ⟨c, hc⟩ := haux q.primeFactors (fun _ h => h)
  exact ⟨c, hfac ▸ hc⟩

end Zaharescu

end
