module

public import PaperLib.Analysis.SpecialFunctions.Racah

import PaperLib.Analysis.SpecialFunctions.Hypergeometric.Balanced
import PaperLib.Analysis.SpecialFunctions.Hypergeometric.WellPoised
import TauCeti.RingTheory.Polynomial.Pochhammer

/-!
# Liu's Symmetric `₇F₆` to `₄F₃` Transformation

Compact and expanded forms of Liu's symmetric `₇F₆(1)` to `₄F₃(1)` transformation over
characteristic-zero fields `K`, built on `Hypergeometric.terminatingGeneralized_whipple_seven_six`
and `Hypergeometric.terminatingGeneralized_whipple_balanced`:

1. **Polynomial continuation across spurious poles**:
   eliminates intermediate denominator vanishing conditions by clearing denominators in `K[X]` over
   cofinite parameter sets.
2. **Compact and expanded forms**:
   `Hypergeometric.terminatingGeneralized_whipple_seven_six_liu_compact` and
   `Hypergeometric.terminatingGeneralized_whipple_seven_six_liu`.
3. **Concrete `ℚ` benchmark witness**:
   `Hypergeometric.terminatingGeneralized_whipple_seven_six_liu_witness_rat` at
   `(n, m, t, a, b, c) = (2, 1, 2, 4, 5, 6)`.

## Main declarations

* `Hypergeometric.terminatingGeneralized_whipple_seven_six_liu_compact`,
  `Hypergeometric.terminatingGeneralized_whipple_seven_six_liu`.
* `Hypergeometric.terminatingGeneralized_whipple_seven_six_liu_witness_rat`.

## References

* Victor J. W. Guo, Ji-Cai Liu, Michael J. Schlosser, *An extension of a supercongruence of Long
  and Ramakrishna*, arXiv:2012.13672 (2020) (source licensed under CC0 1.0).
-/

public section

namespace Hypergeometric

open Finset Polynomial
open scoped Nat

/-! ### 1. Liu's `₇F₆` to `₄F₃` Transformation -/
section LiuSevenSix

private lemma terminatingGeneralized_eq_of_two_neg_natCast {K : Type*} [Field K] {p q : ℕ}
    {m n : ℕ} {a : Fin p → K} (b : Fin q → K) (z : K) {i₁ i₂ : Fin p}
    (ha₁ : a i₁ = -(m : K)) (ha₂ : a i₂ = -(n : K)) :
    terminatingGeneralized m a b z = terminatingGeneralized n a b z := by
  rcases le_total m n with h | h
  · rw [terminatingGeneralized_eq_sum_range_of_le b z ha₁ h, ← terminatingGeneralized_def]
  · rw [terminatingGeneralized_eq_sum_range_of_le b z ha₂ h, ← terminatingGeneralized_def]

private lemma polynomial_eval_eq_of_cofinite {K : Type*} [Field K] [CharZero K]
    (P Q : K[X]) (S : Finset K) (h : ∀ x : K, x ∉ S → P.eval x = Q.eval x) (x₀ : K) :
    P.eval x₀ = Q.eval x₀ := by
  classical
  have hexists : ∀ T : Finset K, ∃ x : K, x ∉ T := fun T ↦ by
    by_contra hall; push Not at hall
    have hle : (range (T.card + 1)).card ≤ T.card :=
      Finset.card_le_card_of_injOn (Nat.cast : ℕ → K) (fun n _ ↦ hall n)
        (fun _ _ _ _ heq ↦ Nat.cast_injective heq)
    rw [Finset.card_range] at hle; omega
  have hPQ : P = Q := by
    by_contra hne
    obtain ⟨x, hx⟩ := hexists ((P - Q).roots.toFinset ∪ S)
    simp only [mem_union, Multiset.mem_toFinset, Polynomial.mem_roots (sub_ne_zero.mpr hne),
      not_or] at hx
    exact hx.1 (by simp [Polynomial.IsRoot, h x hx.2])
  rw [hPQ]

private lemma ascPochhammer_eval_affine_ne_zero {K : Type*} [Field K] [DecidableEq K]
    (α β t : K) (N : ℕ) (hα : α ≠ 0)
    (ht : t ∉ (range N).image (fun j : ℕ ↦ -(β + (j : K)) / α)) :
    (ascPochhammer K N).eval (α * t + β) ≠ 0 := by
  rw [Ne, ascPochhammer_eval_eq_zero_iff]; rintro ⟨j, hj, heq⟩
  refine ht (mem_image.mpr ⟨j, mem_range.mpr hj, ?_⟩)
  rw [div_eq_iff hα]; linear_combination -heq

private lemma liu_compact_generic {K : Type*} [Field K] [CharZero K]
    (n m : ℕ) (t a b c : K)
    (ht2 : (ascPochhammer K n).eval (t / 2) ≠ 0) (htn : (ascPochhammer K n).eval (1 + t + n) ≠ 0)
    (ha : (ascPochhammer K n).eval (1 + a) ≠ 0) (hb : (ascPochhammer K n).eval (1 + b) ≠ 0)
    (hc : (ascPochhammer K n).eval (1 + c) ≠ 0)
    (h2t : (ascPochhammer K n).eval (2 * t + m - n - a - b - c) ≠ 0)
    (hbc_t : (ascPochhammer K n).eval (1 + b + c - t) ≠ 0)
    (hab : (ascPochhammer K n).eval (a + b + 1 - m - t) ≠ 0)
    (hac : (ascPochhammer K n).eval (a + c + 1 - m - t) ≠ 0)
    (hbc : (ascPochhammer K n).eval (b + c + 1 - m - t) ≠ 0) :
    terminatingGeneralized n
        ![t, 1 + t / 2, -(n : K), t - a, t - b, t - c, 1 - t - m + n + a + b + c]
        ![t / 2, 1 + t + n, 1 + a, 1 + b, 1 + c, 2 * t + m - n - a - b - c] 1 =
      ((ascPochhammer K n).eval (1 + t) * (ascPochhammer K n).eval (a + b + 1 - m - t) *
        (ascPochhammer K n).eval (a + c + 1 - m - t) *
        (ascPochhammer K n).eval (b + c + 1 - m - t)) /
      ((ascPochhammer K n).eval (1 + a) * (ascPochhammer K n).eval (1 + b) *
        (ascPochhammer K n).eval (1 + c) *
        (ascPochhammer K n).eval (a + b + c + 1 - m - 2 * t)) *
      terminatingGeneralized m
        ![-(m : K), -(n : K), a + b + c + 1 - m - 2 * t, a + b + c + 1 + n - m - t]
        ![a + b + 1 - m - t, a + c + 1 - m - t, b + c + 1 - m - t] 1 := by
  let σ7 : Equiv.Perm (Fin 7) :=
    { toFun := ![0, 1, 6, 2, 4, 5, 3], invFun := ![0, 1, 3, 6, 4, 5, 2],
      left_inv := fun i ↦ by fin_cases i <;> rfl, right_inv := fun i ↦ by fin_cases i <;> rfl }
  let τ6 : Equiv.Perm (Fin 6) :=
    { toFun := ![0, 5, 1, 3, 4, 2], invFun := ![0, 2, 5, 3, 4, 1],
      left_inv := fun j ↦ by fin_cases j <;> rfl, right_inv := fun j ↦ by fin_cases j <;> rfl }
  have h7_u : (![t, 1 + t / 2, -(n : K), t - a, t - b, t - c, 1 - t - m + n + a + b + c] :
        Fin 7 → K) =
      ![t, 1 + t / 2, t - a, 1 - t - m + n + a + b + c, t - b, t - c, -(n : K)] ∘ σ7 := by
    funext i; fin_cases i <;> rfl
  have h7_l : (![t / 2, 1 + t + n, 1 + a, 1 + b, 1 + c, 2 * t + m - n - a - b - c] :
        Fin 6 → K) =
      ![t / 2, 1 + t - (t - a), 1 + t - (1 - t - m + n + a + b + c), 1 + t - (t - b),
        1 + t - (t - c), 1 + t + n] ∘ τ6 := by
    funext j; fin_cases j <;> dsimp [τ6] <;> ring
  have hwhip7 := terminatingGeneralized_whipple_seven_six n t (t - a)
    (1 - t - m + n + a + b + c) (t - b) (t - c) ht2
    (by convert ha using 2; ring) (by convert h2t using 2; ring)
    (by convert hb using 2; ring) (by convert hc using 2; ring) htn (by convert hbc_t using 2; ring)
  rw [h7_u, terminatingGeneralized_comp_perm_upper, h7_l, terminatingGeneralized_comp_perm_lower,
    hwhip7]
  have hrefl_2t : (ascPochhammer K n).eval (2 * t + m - n - a - b - c) =
      (-1 : K) ^ n * (ascPochhammer K n).eval (a + b + c + 1 - m - 2 * t) := by
    convert TauCeti.ascPochhammer_eval_neg_sub_add_one (a + b + c + 1 - m - 2 * t) n using 2; ring
  have hA_ne := right_ne_zero_of_mul (hrefl_2t ▸ h2t)
  have hrefl_bc : (ascPochhammer K n).eval (t - b - c - n) =
      (-1 : K) ^ n * (ascPochhammer K n).eval (1 + b + c - t) := by
    convert TauCeti.ascPochhammer_eval_neg_sub_add_one (1 + b + c - t) n using 2; ring
  have hEFAB_ne := hrefl_bc.symm ▸ mul_ne_zero (pow_ne_zero n (by norm_num)) hbc_t
  have hrefl_tmbc : (ascPochhammer K n).eval (t + m - n - b - c) =
      (-1 : K) ^ n * (ascPochhammer K n).eval (b + c + 1 - m - t) := by
    convert TauCeti.ascPochhammer_eval_neg_sub_add_one (b + c + 1 - m - t) n using 2; ring
  have hEFABC_ne := hrefl_tmbc.symm ▸ mul_ne_zero (pow_ne_zero n (by norm_num)) hbc
  have hwhip4 := terminatingGeneralized_whipple_balanced n
    (a + b + c + 1 - m - 2 * t) (a + b + c + 1 + n - m - t) (-(m : K))
    (a + b + 1 - m - t) (a + c + 1 - m - t) hab hac
    (by convert hEFABC_ne using 2; ring) (by convert hEFAB_ne using 2; ring)
    (by convert ha using 2; ring) hA_ne
  have hwhip4' :
      terminatingGeneralized m
          ![-(m : K), -(n : K), a + b + c + 1 - m - 2 * t, a + b + c + 1 + n - m - t]
          ![a + b + 1 - m - t, a + c + 1 - m - t, b + c + 1 - m - t] 1 =
        ((ascPochhammer K n).eval (a + b + c + 1 - m - 2 * t) *
          (ascPochhammer K n).eval (t - b - c - n) * (ascPochhammer K n).eval (1 + a)) /
        ((ascPochhammer K n).eval (a + b + 1 - m - t) *
          (ascPochhammer K n).eval (a + c + 1 - m - t) *
          (ascPochhammer K n).eval (t + m - n - b - c)) *
        terminatingGeneralized n ![1 + t - (t - a) - (1 - t - m + n + a + b + c), t - b, t - c,
            -(n : K)]
          ![(t - b) + (t - c) - t - n, 1 + t - (t - a),
            1 + t - (1 - t - m + n + a + b + c)] 1 := by
    rw [terminatingGeneralized_eq_of_two_neg_natCast (n := n) (i₁ := 0) (i₂ := 1) _ 1 rfl rfl]
    let σ4 : Equiv.Perm (Fin 4) :=
      { toFun := ![2, 3, 0, 1], invFun := ![2, 3, 0, 1],
        left_inv := fun i ↦ by fin_cases i <;> rfl, right_inv := fun i ↦ by fin_cases i <;> rfl }
    let σ4' : Equiv.Perm (Fin 4) :=
      { toFun := ![3, 2, 1, 0], invFun := ![3, 2, 1, 0],
        left_inv := fun i ↦ by fin_cases i <;> rfl, right_inv := fun i ↦ by fin_cases i <;> rfl }
    have h4_u : (![-(m : K), -(n : K), a + b + c + 1 - m - 2 * t,
          a + b + c + 1 + n - m - t] : Fin 4 → K) =
        ![a + b + c + 1 - m - 2 * t, a + b + c + 1 + n - m - t, -(m : K), -(n : K)] ∘ σ4 := by
      funext i; fin_cases i <;> rfl
    have h4_l : (![a + b + 1 - m - t, a + c + 1 - m - t, b + c + 1 - m - t] : Fin 3 → K) =
        ![a + b + 1 - m - t, a + c + 1 - m - t, 1 + (a + b + c + 1 - m - 2 * t) +
          (a + b + c + 1 + n - m - t) + -(m : K) - (a + b + 1 - m - t) -
          (a + c + 1 - m - t) - n] := by funext j; fin_cases j <;> dsimp; ring
    have hmid_u : (![1 + t - (t - a) - (1 - t - m + n + a + b + c), t - b, t - c, -(n : K)] :
          Fin 4 → K) =
        ![-(n : K), (a + b + 1 - m - t) - (a + b + c + 1 - m - 2 * t),
          (a + c + 1 - m - t) - (a + b + c + 1 - m - 2 * t),
          (a + b + 1 - m - t) + (a + c + 1 - m - t) - (a + b + c + 1 - m - 2 * t) -
            (a + b + c + 1 + n - m - t) - -(m : K)] ∘ σ4' := by
      funext i; fin_cases i <;> dsimp [σ4'] <;> ring
    have hmid_l : (![(t - b) + (t - c) - t - n, 1 + t - (t - a),
          1 + t - (1 - t - m + n + a + b + c)] : Fin 3 → K) =
        ![(a + b + 1 - m - t) + (a + c + 1 - m - t) - (a + b + c + 1 - m - 2 * t) -
            (a + b + c + 1 + n - m - t),
          (a + b + 1 - m - t) + (a + c + 1 - m - t) - (a + b + c + 1 - m - 2 * t) - -(m : K),
          1 - (a + b + c + 1 - m - 2 * t) - n] := by funext j; fin_cases j <;> dsimp <;> ring
    rw [h4_u, terminatingGeneralized_comp_perm_upper, h4_l, hwhip4,
      hmid_u, terminatingGeneralized_comp_perm_upper, hmid_l]
    congr 1; congr 1
    · congr 1
      · congr 1; congr 1; ring
      · congr 1; ring
    · congr 1; congr 1; ring
  rw [hwhip4', ← mul_assoc]; congr 1
  rw [show t + 1 = 1 + t by ring, show t - (t - b) - (t - c) + 1 = 1 + b + c - t by ring,
    show t - (t - b) + 1 = 1 + b by ring, show t - (t - c) + 1 = 1 + c by ring,
    hrefl_bc, hrefl_tmbc]
  have hsign : (-1 : K) ^ n ≠ 0 := pow_ne_zero n (by norm_num)
  set pA := (ascPochhammer K n).eval (a + b + c + 1 - m - 2 * t)
  set pa := (ascPochhammer K n).eval (1 + a); set pb := (ascPochhammer K n).eval (1 + b)
  set pc := (ascPochhammer K n).eval (1 + c)
  set pab := (ascPochhammer K n).eval (a + b + 1 - m - t)
  set pac := (ascPochhammer K n).eval (a + c + 1 - m - t)
  set pbc := (ascPochhammer K n).eval (b + c + 1 - m - t)
  set pbc_t := (ascPochhammer K n).eval (1 + b + c - t)
  field_simp [ha, hb, hc, hA_ne, hab, hac, hbc, hbc_t, hsign]

private lemma terminatingGeneralized_mul_prod_lower {K : Type*} [Field K] [CharZero K] {p q : ℕ}
    (N : ℕ) (a : Fin p → K) (b : Fin q → K)
    (hb : ∀ j : Fin q, (ascPochhammer K N).eval (b j) ≠ 0) :
    terminatingGeneralized N a b 1 * (∏ j : Fin q, (ascPochhammer K N).eval (b j)) =
      ∑ k ∈ range (N + 1), (k ! : K)⁻¹ *
        (∏ i : Fin p, (ascPochhammer K k).eval (a i)) *
        (∏ j : Fin q, (ascPochhammer K (N - k)).eval (b j + k)) := by
  rw [terminatingGeneralized_def, sum_mul]
  refine sum_congr rfl fun k hk ↦ ?_
  have hkN : k ≤ N := Nat.lt_succ_iff.mp (mem_range.mp hk)
  have hkf : (k ! : K) ≠ 0 := Nat.cast_ne_zero.mpr k.factorial_ne_zero
  have hbk : (∏ j : Fin q, (ascPochhammer K k).eval (b j)) ≠ 0 :=
    prod_ne_zero_iff.mpr fun j _ ↦ TauCeti.ascPochhammer_eval_ne_zero_of_le hkN (hb j)
  have hsplit : (∏ j : Fin q, (ascPochhammer K N).eval (b j)) =
      (∏ j : Fin q, (ascPochhammer K k).eval (b j)) *
        (∏ j : Fin q, (ascPochhammer K (N - k)).eval (b j + k)) := by
    rw [← prod_mul_distrib]
    exact prod_congr rfl fun j _ ↦ by
      conv_lhs => rw [← Nat.add_sub_of_le hkN, TauCeti.ascPochhammer_add_eval]
  rw [generalizedCoeff_def, one_pow, mul_one, hsplit]; field_simp [hkf, hbk]

private lemma poly_eval_sum {R ι : Type*} [CommSemiring R] (s : Finset ι) (p : ι → R[X]) (x : R) :
    (∑ k ∈ s, p k).eval x = ∑ k ∈ s, (p k).eval x :=
  map_sum (Polynomial.evalRingHom x) p s

private lemma liu_lhs_poly_eval {K : Type*} [Field K] [CharZero K]
    (n m : ℕ) (a b c : K) (ha : (ascPochhammer K n).eval (1 + a) ≠ 0)
    (hb : (ascPochhammer K n).eval (1 + b) ≠ 0) (hc : (ascPochhammer K n).eval (1 + c) ≠ 0) :
    ∃ P : K[X], ∀ x : K, (ascPochhammer K n).eval (x / 2) ≠ 0 →
      (ascPochhammer K n).eval (1 + x + n) ≠ 0 →
      (ascPochhammer K n).eval (2 * x + m - n - a - b - c) ≠ 0 →
      P.eval x =
        terminatingGeneralized n
            ![x, 1 + x / 2, -(n : K), x - a, x - b, x - c, 1 - x - m + n + a + b + c]
            ![x / 2, 1 + x + n, 1 + a, 1 + b, 1 + c, 2 * x + m - n - a - b - c] 1 *
          ((ascPochhammer K n).eval (x / 2) * (ascPochhammer K n).eval (1 + x + n) *
            (ascPochhammer K n).eval (1 + a) * (ascPochhammer K n).eval (1 + b) *
            (ascPochhammer K n).eval (1 + c) *
            (ascPochhammer K n).eval (2 * x + m - n - a - b - c) *
            (ascPochhammer K (min m n)).eval (a + b + 1 - m - x) *
            (ascPochhammer K (min m n)).eval (a + c + 1 - m - x) *
            (ascPochhammer K (min m n)).eval (b + c + 1 - m - x)) := by
  let aL : Fin 7 → K[X] := ![X, 1 + C (2 : K)⁻¹ * X, C (-(n : K)), X - C a, X - C b, X - C c,
    C (1 - (m : K) + n + a + b + c) - X]
  let bL : Fin 6 → K[X] := ![C (2 : K)⁻¹ * X, C (1 + (n : K)) + X, C (1 + a), C (1 + b), C (1 + c),
    C ((m : K) - n - a - b - c) + C (2 : K) * X]
  let bR : Fin 3 → K[X] := ![C (a + b + 1 - m) - X, C (a + c + 1 - m) - X, C (b + c + 1 - m) - X]
  refine ⟨(∏ j : Fin 3, (ascPochhammer K (min m n)).comp (bR j)) *
      ∑ k ∈ range (n + 1), C (k ! : K)⁻¹ * (∏ i : Fin 7, (ascPochhammer K k).comp (aL i)) *
        (∏ j : Fin 6, (ascPochhammer K (n - k)).comp (bL j + C (k : K))),
    fun x hx2 hxn hx2t ↦ ?_⟩
  have hmul := terminatingGeneralized_mul_prod_lower n
    ![x, 1 + x / 2, -(n : K), x - a, x - b, x - c, 1 - x - m + n + a + b + c]
    ![x / 2, 1 + x + n, 1 + a, 1 + b, 1 + c, 2 * x + m - n - a - b - c]
    (fun j ↦ by fin_cases j <;> assumption)
  have haL_ev : ∀ i : Fin 7, (aL i).eval x =
      ![x, 1 + x / 2, -(n : K), x - a, x - b, x - c, 1 - x - m + n + a + b + c] i := fun i ↦ by
    fin_cases i <;> simp [aL, div_eq_inv_mul]; ring
  have hbL_ev : ∀ j : Fin 6, (bL j).eval x =
      ![x / 2, 1 + x + n, 1 + a, 1 + b, 1 + c, 2 * x + m - n - a - b - c] j := fun j ↦ by
    fin_cases j <;> simp [bL, div_eq_inv_mul] <;> ring
  have hbR_ev : ∀ j : Fin 3, (bR j).eval x =
      ![a + b + 1 - m - x, a + c + 1 - m - x, b + c + 1 - m - x] j := fun j ↦ by
    fin_cases j <;> simp [bR]
  rw [Polynomial.eval_mul, Polynomial.eval_prod, poly_eval_sum]
  simp only [Polynomial.eval_mul, Polynomial.eval_prod, Polynomial.eval_comp, Polynomial.eval_add,
    Polynomial.eval_C, haL_ev, hbL_ev, hbR_ev]
  rw [← hmul]
  simp only [Fin.prod_univ_succ, Fin.prod_univ_zero, Matrix.cons_val_zero, Matrix.cons_val_succ,
    mul_one]; ring

private lemma liu_rhs_poly_eval {K : Type*} [Field K] [CharZero K]
    (n m : ℕ) (a b c : K) (ha : (ascPochhammer K n).eval (1 + a) ≠ 0)
    (hb : (ascPochhammer K n).eval (1 + b) ≠ 0) (hc : (ascPochhammer K n).eval (1 + c) ≠ 0) :
    ∃ Q : K[X], ∀ x : K, (ascPochhammer K n).eval (2 * x + m - n - a - b - c) ≠ 0 →
      (ascPochhammer K (min m n)).eval (a + b + 1 - m - x) ≠ 0 →
      (ascPochhammer K (min m n)).eval (a + c + 1 - m - x) ≠ 0 →
      (ascPochhammer K (min m n)).eval (b + c + 1 - m - x) ≠ 0 →
      Q.eval x =
        (((ascPochhammer K n).eval (1 + x) * (ascPochhammer K n).eval (a + b + 1 - m - x) *
          (ascPochhammer K n).eval (a + c + 1 - m - x) *
          (ascPochhammer K n).eval (b + c + 1 - m - x)) /
        ((ascPochhammer K n).eval (1 + a) * (ascPochhammer K n).eval (1 + b) *
          (ascPochhammer K n).eval (1 + c) *
          (ascPochhammer K n).eval (a + b + c + 1 - m - 2 * x)) *
        terminatingGeneralized m
          ![-(m : K), -(n : K), a + b + c + 1 - m - 2 * x, a + b + c + 1 + n - m - x]
          ![a + b + 1 - m - x, a + c + 1 - m - x, b + c + 1 - m - x] 1) *
        ((ascPochhammer K n).eval (x / 2) * (ascPochhammer K n).eval (1 + x + n) *
          (ascPochhammer K n).eval (1 + a) * (ascPochhammer K n).eval (1 + b) *
          (ascPochhammer K n).eval (1 + c) *
          (ascPochhammer K n).eval (2 * x + m - n - a - b - c) *
          (ascPochhammer K (min m n)).eval (a + b + 1 - m - x) *
          (ascPochhammer K (min m n)).eval (a + c + 1 - m - x) *
          (ascPochhammer K (min m n)).eval (b + c + 1 - m - x)) := by
  let aR : Fin 4 → K[X] := ![C (-(m : K)), C (-(n : K)), C (a + b + c + 1 - m) - C (2 : K) * X,
    C (a + b + c + 1 + n - m) - X]
  let bR : Fin 3 → K[X] := ![C (a + b + 1 - m) - X, C (a + c + 1 - m) - X, C (b + c + 1 - m) - X]
  refine ⟨C ((-1 : K) ^ n) * (ascPochhammer K n).comp (C (2 : K)⁻¹ * X) *
      (ascPochhammer K n).comp (C (1 + (n : K)) + X) * (ascPochhammer K n).comp (1 + X) *
      (∏ j : Fin 3, (ascPochhammer K n).comp (bR j)) *
      ∑ k ∈ range (min m n + 1), C (k ! : K)⁻¹ * (∏ i : Fin 4, (ascPochhammer K k).comp (aR i)) *
        (∏ j : Fin 3, (ascPochhammer K (min m n - k)).comp (bR j + C (k : K))),
    fun x hx2t hxab hxac hxbc ↦ ?_⟩
  have hmul := terminatingGeneralized_mul_prod_lower (min m n)
    ![-(m : K), -(n : K), a + b + c + 1 - m - 2 * x, a + b + c + 1 + n - m - x]
    ![a + b + 1 - m - x, a + c + 1 - m - x, b + c + 1 - m - x]
    (fun j ↦ by fin_cases j <;> assumption)
  have hmin_eq : terminatingGeneralized m
        ![-(m : K), -(n : K), a + b + c + 1 - m - 2 * x, a + b + c + 1 + n - m - x]
        ![a + b + 1 - m - x, a + c + 1 - m - x, b + c + 1 - m - x] 1 =
      terminatingGeneralized (min m n)
        ![-(m : K), -(n : K), a + b + c + 1 - m - 2 * x, a + b + c + 1 + n - m - x]
        ![a + b + 1 - m - x, a + c + 1 - m - x, b + c + 1 - m - x] 1 := by
    rcases le_total m n with h | h
    · rw [min_eq_left h]
    · rw [min_eq_right h]
      exact terminatingGeneralized_eq_of_two_neg_natCast (i₁ := 0) (i₂ := 1) _ 1 rfl rfl
  have haR_ev : ∀ i : Fin 4, (aR i).eval x =
      ![-(m : K), -(n : K), a + b + c + 1 - m - 2 * x, a + b + c + 1 + n - m - x] i := fun i ↦ by
    fin_cases i <;> simp [aR]
  have hbR_ev : ∀ j : Fin 3, (bR j).eval x =
      ![a + b + 1 - m - x, a + c + 1 - m - x, b + c + 1 - m - x] j := fun j ↦ by
    fin_cases j <;> simp [bR]
  have hrefl : (ascPochhammer K n).eval (2 * x + m - n - a - b - c) =
      (-1 : K) ^ n * (ascPochhammer K n).eval (a + b + c + 1 - m - 2 * x) := by
    convert TauCeti.ascPochhammer_eval_neg_sub_add_one (a + b + c + 1 - m - 2 * x) n using 2; ring
  have h2x_ne := right_ne_zero_of_mul (hrefl ▸ hx2t)
  rw [Polynomial.eval_mul, poly_eval_sum]
  simp only [Polynomial.eval_mul, Polynomial.eval_prod, Polynomial.eval_comp, Polynomial.eval_add,
    Polynomial.eval_one, Polynomial.eval_X, Polynomial.eval_C, haR_ev, hbR_ev,
    show (2 : K)⁻¹ * x = x / 2 by ring, show (1 : K) + (n : K) + x = 1 + x + n by ring]
  rw [← hmul, ← hmin_eq, hrefl]
  simp only [Fin.prod_univ_succ, Fin.prod_univ_zero, Matrix.cons_val_zero, Matrix.cons_val_succ,
    mul_one]
  set p2x := (ascPochhammer K n).eval (a + b + c + 1 - m - 2 * x)
  set pa := (ascPochhammer K n).eval (1 + a); set pb := (ascPochhammer K n).eval (1 + b)
  set pc := (ascPochhammer K n).eval (1 + c)
  set F4 := terminatingGeneralized m
    ![-(m : K), -(n : K), a + b + c + 1 - m - 2 * x, a + b + c + 1 + n - m - x]
    ![a + b + 1 - m - x, a + c + 1 - m - x, b + c + 1 - m - x] 1
  field_simp [ha, hb, hc, h2x_ne]

/-- **Liu's `₇F₆` to `₄F₃` transformation (compact form)** for
`Hypergeometric.terminatingGeneralized`: over any field `K` of characteristic zero, assuming the
six `₇F₆` lower-parameter Pochhammer symbols at `n` and the three `₄F₃` lower-parameter Pochhammer
symbols at `min m n` are nonzero, the very-well-poised `₇F₆(1)` equals a Pochhammer ratio times a
doubly-terminating balanced `₄F₃(-m, -n, …; …; 1)`. -/
theorem terminatingGeneralized_whipple_seven_six_liu_compact {K : Type*} [Field K] [CharZero K]
    (n m : ℕ) (t a b c : K)
    (ht2 : (ascPochhammer K n).eval (t / 2) ≠ 0) (htn : (ascPochhammer K n).eval (1 + t + n) ≠ 0)
    (ha : (ascPochhammer K n).eval (1 + a) ≠ 0) (hb : (ascPochhammer K n).eval (1 + b) ≠ 0)
    (hc : (ascPochhammer K n).eval (1 + c) ≠ 0)
    (h2t : (ascPochhammer K n).eval (2 * t + m - n - a - b - c) ≠ 0)
    (hab : (ascPochhammer K (min m n)).eval (a + b + 1 - m - t) ≠ 0)
    (hac : (ascPochhammer K (min m n)).eval (a + c + 1 - m - t) ≠ 0)
    (hbc : (ascPochhammer K (min m n)).eval (b + c + 1 - m - t) ≠ 0) :
    terminatingGeneralized n
        ![t, 1 + t / 2, -(n : K), t - a, t - b, t - c, 1 - t - m + n + a + b + c]
        ![t / 2, 1 + t + n, 1 + a, 1 + b, 1 + c, 2 * t + m - n - a - b - c] 1 =
      ((ascPochhammer K n).eval (1 + t) * (ascPochhammer K n).eval (a + b + 1 - m - t) *
        (ascPochhammer K n).eval (a + c + 1 - m - t) *
        (ascPochhammer K n).eval (b + c + 1 - m - t)) /
      ((ascPochhammer K n).eval (1 + a) * (ascPochhammer K n).eval (1 + b) *
        (ascPochhammer K n).eval (1 + c) *
        (ascPochhammer K n).eval (a + b + c + 1 - m - 2 * t)) *
      terminatingGeneralized m
        ![-(m : K), -(n : K), a + b + c + 1 - m - 2 * t, a + b + c + 1 + n - m - t]
        ![a + b + 1 - m - t, a + c + 1 - m - t, b + c + 1 - m - t] 1 := by
  classical
  obtain ⟨P, hP_eval⟩ := liu_lhs_poly_eval n m a b c ha hb hc
  obtain ⟨Q, hQ_eval⟩ := liu_rhs_poly_eval n m a b c ha hb hc
  let bad : K → K → Finset K := fun α β ↦ (range n).image (fun j : ℕ ↦ -(β + (j : K)) / α)
  let S : Finset K :=
    bad (2 : K)⁻¹ 0 ∪ bad 1 (1 + (n : K)) ∪ bad 2 ((m : K) - n - a - b - c) ∪
    bad (-1) (1 + b + c) ∪ bad (-1) (a + b + 1 - m) ∪ bad (-1) (a + c + 1 - m) ∪
    bad (-1) (b + c + 1 - m)
  have hPQ_t : P.eval t = Q.eval t := by
    refine polynomial_eval_eq_of_cofinite P Q S (fun x hx ↦ ?_) t
    simp only [S, mem_union, not_or] at hx
    rcases hx with ⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩
    have hx2 : (ascPochhammer K n).eval (x / 2) ≠ 0 := by
      convert ascPochhammer_eval_affine_ne_zero (2 : K)⁻¹ 0 x n (by norm_num) h1 using 2; ring
    have hxn : (ascPochhammer K n).eval (1 + x + n) ≠ 0 := by
      convert ascPochhammer_eval_affine_ne_zero 1 (1 + (n : K)) x n one_ne_zero h2 using 2; ring
    have hx2t : (ascPochhammer K n).eval (2 * x + m - n - a - b - c) ≠ 0 := by
      convert ascPochhammer_eval_affine_ne_zero 2 ((m : K) - n - a - b - c) x n (by norm_num) h3
        using 2; ring
    have hxbc_t : (ascPochhammer K n).eval (1 + b + c - x) ≠ 0 := by
      convert ascPochhammer_eval_affine_ne_zero (-1) (1 + b + c) x n (by norm_num) h4 using 2; ring
    have hxab : (ascPochhammer K n).eval (a + b + 1 - m - x) ≠ 0 := by
      convert ascPochhammer_eval_affine_ne_zero (-1) (a + b + 1 - m) x n (by norm_num) h5 using 2
      ring
    have hxac : (ascPochhammer K n).eval (a + c + 1 - m - x) ≠ 0 := by
      convert ascPochhammer_eval_affine_ne_zero (-1) (a + c + 1 - m) x n (by norm_num) h6 using 2
      ring
    have hxbc : (ascPochhammer K n).eval (b + c + 1 - m - x) ≠ 0 := by
      convert ascPochhammer_eval_affine_ne_zero (-1) (b + c + 1 - m) x n (by norm_num) h7 using 2
      ring
    rw [hP_eval x hx2 hxn hx2t,
      hQ_eval x hx2t (TauCeti.ascPochhammer_eval_ne_zero_of_le (min_le_right m n) hxab)
        (TauCeti.ascPochhammer_eval_ne_zero_of_le (min_le_right m n) hxac)
        (TauCeti.ascPochhammer_eval_ne_zero_of_le (min_le_right m n) hxbc),
      liu_compact_generic n m x a b c hx2 hxn ha hb hc hx2t hxbc_t hxab hxac hxbc]
  rw [hP_eval t ht2 htn h2t, hQ_eval t h2t hab hac hbc] at hPQ_t
  exact mul_right_cancel₀ (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero
    (mul_ne_zero (mul_ne_zero (mul_ne_zero ht2 htn) ha) hb) hc) h2t) hab) hac) hbc) hPQ_t

/-- **Liu's `₇F₆` to `₄F₃` transformation** for `Hypergeometric.terminatingGeneralized` in expanded
shifted-Pochhammer form. -/
theorem terminatingGeneralized_whipple_seven_six_liu {K : Type*} [Field K] [CharZero K]
    (n m : ℕ) (t a b c : K)
    (ht2 : (ascPochhammer K n).eval (t / 2) ≠ 0) (htn : (ascPochhammer K n).eval (1 + t + n) ≠ 0)
    (ha : (ascPochhammer K n).eval (1 + a) ≠ 0) (hb : (ascPochhammer K n).eval (1 + b) ≠ 0)
    (hc : (ascPochhammer K n).eval (1 + c) ≠ 0)
    (h2t : (ascPochhammer K n).eval (2 * t + m - n - a - b - c) ≠ 0)
    (hab : (ascPochhammer K (min m n)).eval (a + b + 1 - m - t) ≠ 0)
    (hac : (ascPochhammer K (min m n)).eval (a + c + 1 - m - t) ≠ 0)
    (hbc : (ascPochhammer K (min m n)).eval (b + c + 1 - m - t) ≠ 0)
    (habn : a + b + n + 1 - m - t ≠ 0) (hacn : a + c + n + 1 - m - t ≠ 0)
    (hbcn : b + c + n + 1 - m - t ≠ 0) :
    terminatingGeneralized n
        ![t, 1 + t / 2, -(n : K), t - a, t - b, t - c, 1 - t - m + n + a + b + c]
        ![t / 2, 1 + t + n, 1 + a, 1 + b, 1 + c, 2 * t + m - n - a - b - c] 1 =
      ((ascPochhammer K n).eval (1 + t) * (ascPochhammer K n).eval (a + b + 2 - m - t) *
        (ascPochhammer K n).eval (a + c + 2 - m - t) *
        (ascPochhammer K n).eval (b + c + 2 - m - t)) /
      ((ascPochhammer K n).eval (1 + a) * (ascPochhammer K n).eval (1 + b) *
        (ascPochhammer K n).eval (1 + c) *
        (ascPochhammer K n).eval (a + b + c + 1 - m - 2 * t)) *
      (((a + b + 1 - m - t) * (a + c + 1 - m - t) * (b + c + 1 - m - t)) /
        ((a + b + n + 1 - m - t) * (a + c + n + 1 - m - t) * (b + c + n + 1 - m - t))) *
      terminatingGeneralized m
        ![-(m : K), -(n : K), a + b + c + 1 - m - 2 * t, a + b + c + 1 + n - m - t]
        ![a + b + 1 - m - t, a + c + 1 - m - t, b + c + 1 - m - t] 1 := by
  have hshift : ∀ x y z : K, y = x + 1 → z = x + n → z ≠ 0 →
      (ascPochhammer K n).eval x = (ascPochhammer K n).eval y * x / z := by
    rintro x _ _ rfl rfl hz
    rw [eq_div_iff hz, mul_comm _ x, ← TauCeti.ascPochhammer_succ_eval_left,
      ascPochhammer_succ_eval]
  rw [terminatingGeneralized_whipple_seven_six_liu_compact n m t a b c
    ht2 htn ha hb hc h2t hab hac hbc]
  congr 1
  rw [hshift (a + b + 1 - m - t) (a + b + 2 - m - t) (a + b + n + 1 - m - t)
      (by ring) (by ring) habn,
    hshift (a + c + 1 - m - t) (a + c + 2 - m - t) (a + c + n + 1 - m - t)
      (by ring) (by ring) hacn,
    hshift (b + c + 1 - m - t) (b + c + 2 - m - t) (b + c + n + 1 - m - t)
      (by ring) (by ring) hbcn]
  simp only [div_eq_mul_inv, mul_inv]; ring

/-- Concrete `ℚ` witness for `Hypergeometric.terminatingGeneralized_whipple_seven_six_liu` at
`(n, m, t, a, b, c) = (2, 1, 2, 4, 5, 6)`, where every term on both sides is nonzero and both sides
evaluate to `417 / 539`. -/
theorem terminatingGeneralized_whipple_seven_six_liu_witness_rat :
    terminatingGeneralized 2
        ![(2 : ℚ), 1 + 2 / 2, -(2 : ℚ), 2 - 4, 2 - 5, 2 - 6, 1 - 2 - 1 + 2 + 4 + 5 + 6]
        ![(2 : ℚ) / 2, 1 + 2 + 2, 1 + 4, 1 + 5, 1 + 6, 2 * 2 + 1 - 2 - 4 - 5 - 6] 1 =
      417 / 539 ∧
    ((ascPochhammer ℚ 2).eval (1 + 2) * (ascPochhammer ℚ 2).eval (4 + 5 + 2 - 1 - 2) *
        (ascPochhammer ℚ 2).eval (4 + 6 + 2 - 1 - 2) *
        (ascPochhammer ℚ 2).eval (5 + 6 + 2 - 1 - 2)) /
      ((ascPochhammer ℚ 2).eval (1 + 4) * (ascPochhammer ℚ 2).eval (1 + 5) *
        (ascPochhammer ℚ 2).eval (1 + 6) *
        (ascPochhammer ℚ 2).eval (4 + 5 + 6 + 1 - 1 - 2 * 2)) *
      (((4 + 5 + 1 - 1 - 2) * (4 + 6 + 1 - 1 - 2) * (5 + 6 + 1 - 1 - 2)) /
        ((4 + 5 + 2 + 1 - 1 - 2) * (4 + 6 + 2 + 1 - 1 - 2) * (5 + 6 + 2 + 1 - 1 - 2))) *
      terminatingGeneralized 1
        ![-(1 : ℚ), -(2 : ℚ), 4 + 5 + 6 + 1 - 1 - 2 * 2, 4 + 5 + 6 + 1 + 2 - 1 - 2]
        ![4 + 5 + 1 - 1 - 2, 4 + 6 + 1 - 1 - 2, 5 + 6 + 1 - 1 - 2] 1 =
      417 / 539 := by
  have hliu := terminatingGeneralized_whipple_seven_six_liu (K := ℚ) 2 1 2 4 5 6
    (by simp [ascPochhammer_succ_eval]) (by simp [ascPochhammer_succ_eval]; norm_num)
    (by simp [ascPochhammer_succ_eval]; norm_num) (by simp [ascPochhammer_succ_eval]; norm_num)
    (by simp [ascPochhammer_succ_eval]; norm_num) (by simp [ascPochhammer_succ_eval]; norm_num)
    (by simp; norm_num) (by simp; norm_num) (by simp; norm_num)
    (by norm_num) (by norm_num) (by norm_num)
  have hrhs :
      ((ascPochhammer ℚ 2).eval (1 + 2) * (ascPochhammer ℚ 2).eval (4 + 5 + 2 - 1 - 2) *
          (ascPochhammer ℚ 2).eval (4 + 6 + 2 - 1 - 2) *
          (ascPochhammer ℚ 2).eval (5 + 6 + 2 - 1 - 2)) /
        ((ascPochhammer ℚ 2).eval (1 + 4) * (ascPochhammer ℚ 2).eval (1 + 5) *
          (ascPochhammer ℚ 2).eval (1 + 6) *
          (ascPochhammer ℚ 2).eval (4 + 5 + 6 + 1 - 1 - 2 * 2)) *
        (((4 + 5 + 1 - 1 - 2) * (4 + 6 + 1 - 1 - 2) * (5 + 6 + 1 - 1 - 2)) /
          ((4 + 5 + 2 + 1 - 1 - 2) * (4 + 6 + 2 + 1 - 1 - 2) * (5 + 6 + 2 + 1 - 1 - 2))) *
        terminatingGeneralized 1
          ![-(1 : ℚ), -(2 : ℚ), 4 + 5 + 6 + 1 - 1 - 2 * 2, 4 + 5 + 6 + 1 + 2 - 1 - 2]
          ![4 + 5 + 1 - 1 - 2, 4 + 6 + 1 - 1 - 2, 5 + 6 + 1 - 1 - 2] 1 = 417 / 539 := by
    simp [terminatingGeneralized_def, generalizedCoeff_def, Finset.sum_range_succ,
      Fin.prod_univ_four, Fin.prod_univ_three, ascPochhammer_succ_eval]; norm_num
  exact ⟨by rw [← hrhs]; simpa using hliu, hrhs⟩

end LiuSevenSix

end Hypergeometric
