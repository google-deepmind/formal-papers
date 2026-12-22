module

public import Mathlib.Algebra.Polynomial.Degree.Defs
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.ZMod.Basic

import Mathlib.Algebra.Polynomial.Eval.Degree
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Behrend-Type Progression-Free Constructions and Three-Term Progression Counts

This module establishes four results on progression-free sets and three-term arithmetic
progressions:

1. **Carry-free base-`m * d` Behrend sphere construction** (`Finset.exists_behrend_sphere_subset`):
   for every integer multiplier `m ≥ 2`, there exists `C > 0` such that for every `N ≥ 1`, some
   Euclidean sphere slice `S ⊆ {0, ..., d - 1} ^ n` embeds injectively via the base-`m * d`
   encoding `v ↦ 1 + ∑ j, v j * (m * d) ^ j` into `Finset.Icc 1 N` with cardinality at least
   `N * exp (-C * √(log N))`.
2. **Behrend-type subset avoiding nontrivial `x + y + z = 3 * w`**
   (`Finset.exists_three_w_free_subset`): taking `m = 3` yields `A ⊆ Finset.Icc 1 N` of size at
   least `N * exp (-C * √(log N))` with no nonconstant solution to `x + y + z = 3 * w`.
3. **Dense subset avoiding five-term quadratic progressions**
   (`Finset.exists_no_five_quad_prog_subset`): taking `m = 4` yields `A ⊆ Finset.Icc 1 N` of size
   at least `N * exp (-C * √(log N))` containing no five consecutive values `P(0), ..., P(4)` of a
   nonconstant real polynomial `P` of degree at most `2`.
4. **Failure of the random `3`-AP lower bound in `Fin n → ZMod 3`**
   (`ZMod.not_exists_threeAP_lower_bound_fin_zmod_three`): no sequence `ε : ℕ → ℝ` tending to `0`
   guarantees at least `(α ^ 3 - ε n) * 3 ^ (2 * n)` ordered pairs `(x, y)` with
   `x, x + y, x + 2 • y ∈ A` for every subset `A ⊆ Fin n → ZMod 3` of density `α = #A / 3 ^ n`.

## Main declarations

* `Finset.eq_zero_of_sum_mul_pow_eq_zero`: carry-free uniqueness of signed base-`B` expansions.
* `Finset.exists_behrend_sphere_subset`: unified carry-free base-`m * d` Behrend sphere slice.
* `Finset.exists_three_w_free_subset`: dense `x + y + z = 3 * w`-free subset of `Finset.Icc 1 N`.
* `Finset.exists_no_five_quad_prog_subset`: dense subset of `Finset.Icc 1 N` avoiding five-term
  quadratic progressions.
* `ZMod.not_exists_threeAP_lower_bound_fin_zmod_three`: cylinder obstruction in `Fin n → ZMod 3`
  ruling out an `(α ^ 3 - o(1)) * 3 ^ (2 * n)` three-term arithmetic progression lower bound.

## Source correspondence

* `lem:add_behrend_sphere`: `Finset.eq_zero_of_sum_mul_pow_eq_zero`,
  `Finset.exists_behrend_sphere_subset`
* `thm:add_behrend_three_w_free`: `Finset.exists_three_w_free_subset`
* `thm:add_no_five_quad_prog`: `Finset.exists_no_five_quad_prog_subset`
* `thm:add_f3_three_ap_failure`: `ZMod.not_exists_threeAP_lower_bound_fin_zmod_three`

## References

* Lianna Hambardzumyan, Toniann Pitassi, Suhail Sherif, Morgan Shirley, Adi Shraibman, *An
  improved protocol for ExactlyN with more than 3 players*, arXiv:2309.06554 (2023) (source
  licensed under CC BY 4.0).
-/

@[expose] public section

open Finset
open scoped BigOperators

namespace Finset

section BehrendConstructions

/-- Carry-free uniqueness of signed base-`B` expansions: if every digit `c j : ℤ` satisfies
`|c j| < B` and `∑ j : Fin n, c j * (B : ℤ) ^ j.val = 0`, then `c j = 0` for all `j : Fin n`. -/
theorem eq_zero_of_sum_mul_pow_eq_zero :
    ∀ {n B : ℕ} {c : Fin n → ℤ},
      (∀ j : Fin n, |c j| < (B : ℤ)) →
      ∑ j : Fin n, c j * (B : ℤ) ^ j.val = 0 →
      ∀ j : Fin n, c j = 0
  | 0, _, _, _, _, j => j.elim0
  | n + 1, B, c, hc, hsum, j => by
    rw [Fin.sum_univ_succ] at hsum
    have hpull :
        ∑ i : Fin n, c i.succ * (B : ℤ) ^ (i.val + 1) =
          (B : ℤ) * ∑ i : Fin n, c i.succ * (B : ℤ) ^ i.val := by
      rw [Finset.mul_sum]
      refine sum_congr rfl fun i _ ↦ ?_
      rw [pow_succ']
      ring
    simp only [Fin.val_zero, pow_zero, mul_one, Fin.val_succ] at hsum
    rw [hpull] at hsum
    have hc0 : c 0 = 0 := by
      set q : ℤ := -∑ i : Fin n, c i.succ * (B : ℤ) ^ i.val
      have hdiv : c 0 = (B : ℤ) * q := by
        dsimp only [q]
        linarith
      by_contra hne
      have hq_ne : q ≠ 0 := fun hq ↦ hne (by rw [hdiv, hq, mul_zero])
      have hq_abs : (1 : ℤ) ≤ |q| := Int.one_le_abs hq_ne
      have hB_nonneg : (0 : ℤ) ≤ (B : ℤ) := Nat.cast_nonneg B
      have habs : (B : ℤ) ≤ |c 0| := by
        rw [hdiv, abs_mul, abs_of_nonneg hB_nonneg]
        exact le_mul_of_one_le_right hB_nonneg hq_abs
      linarith [hc 0]
    have hB_pos : (0 : ℤ) < (B : ℤ) := lt_of_le_of_lt (abs_nonneg (c 0)) (hc 0)
    have htail : ∑ i : Fin n, c i.succ * (B : ℤ) ^ i.val = 0 := by
      rw [hc0, zero_add] at hsum
      exact (mul_eq_zero.mp hsum).resolve_left hB_pos.ne'
    refine Fin.cases hc0 (fun i ↦ ?_) j
    exact eq_zero_of_sum_mul_pow_eq_zero (fun k ↦ hc k.succ) htail i

/-- Geometric-sum identity in `ℕ`: for `1 ≤ B`, `1 + ∑ j ∈ range n, (B - 1) * B ^ j = B ^ n`. -/
private theorem one_add_sum_sub_one_mul_pow {B : ℕ} (hB : 1 ≤ B) :
    ∀ n : ℕ, 1 + ∑ j ∈ Finset.range n, (B - 1) * B ^ j = B ^ n
  | 0 => by simp
  | n + 1 => by
    rw [Finset.sum_range_succ, ← add_assoc, one_add_sum_sub_one_mul_pow hB n]
    have hB_eq : B = (B - 1) + 1 := (Nat.sub_add_cancel hB).symm
    calc
      B ^ n + (B - 1) * B ^ n = ((B - 1) + 1) * B ^ n := by ring
      _ = B * B ^ n := by rw [← hB_eq]
      _ = B ^ (n + 1) := (pow_succ' B n).symm

/-- Pigeonhole selection of a dense Euclidean sphere inside `[0, d)^n`: for `n ≥ 1` and `d ≥ 1`,
there exists a squared radius `R` whose lattice sphere `S ⊆ [0, d)^n` satisfies
`d ^ n ≤ (n * d ^ 2) * #S`. -/
private theorem exists_behrend_sphere_pigeonhole {n d : ℕ} (hn : 1 ≤ n) (hd : 1 ≤ d) :
    ∃ (R : ℕ) (S : Finset (Fin n → ℕ)),
      (∀ v ∈ S, (∀ j, v j < d) ∧ ∑ j : Fin n, v j ^ 2 = R) ∧
      d ^ n ≤ (n * d ^ 2) * #S := by
  let Q : Finset (Fin n → ℕ) := Fintype.piFinset fun _ : Fin n ↦ Finset.range d
  have hQ_card : #Q = d ^ n := by simp [Q]
  have hmaps : ∀ v ∈ Q, (∑ j : Fin n, v j ^ 2) ∈ Finset.range (n * d ^ 2) := by
    intro v hv
    rw [mem_range]
    have hlt_each : ∀ j : Fin n, v j ^ 2 < d ^ 2 := fun j ↦ by
      have hvj : v j < d := mem_range.mp (Fintype.mem_piFinset.mp hv j)
      exact Nat.pow_lt_pow_left hvj (by decide)
    have hne : (Finset.univ : Finset (Fin n)).Nonempty := ⟨⟨0, by omega⟩, mem_univ _⟩
    calc
      ∑ j : Fin n, v j ^ 2 < ∑ _j : Fin n, d ^ 2 :=
        Finset.sum_lt_sum_of_nonempty hne fun j _ ↦ hlt_each j
      _ = n * d ^ 2 := by simp
  have hpigeon :
      ∃ R ∈ Finset.range (n * d ^ 2),
        d ^ n ≤ (n * d ^ 2) * #(Q.filter fun v ↦ ∑ j : Fin n, v j ^ 2 = R) := by
    by_contra hno
    push Not at hno
    have hne : (Finset.range (n * d ^ 2)).Nonempty :=
      ⟨0, mem_range.mpr (Nat.mul_pos (by omega) (by positivity))⟩
    have hsum_eq :
        #Q = ∑ R ∈ Finset.range (n * d ^ 2),
          #(Q.filter fun v ↦ ∑ j : Fin n, v j ^ 2 = R) :=
      Finset.card_eq_sum_card_fiberwise hmaps
    have hmul_lt : (n * d ^ 2) * #Q < (n * d ^ 2) * d ^ n := by
      calc
        (n * d ^ 2) * #Q
          = ∑ R ∈ Finset.range (n * d ^ 2),
              (n * d ^ 2) * #(Q.filter fun v ↦ ∑ j : Fin n, v j ^ 2 = R) := by
            rw [hsum_eq, Finset.mul_sum]
        _ < ∑ _R ∈ Finset.range (n * d ^ 2), d ^ n :=
            Finset.sum_lt_sum_of_nonempty hne hno
        _ = (n * d ^ 2) * d ^ n := by simp
    rw [hQ_card] at hmul_lt
    exact lt_irrefl _ hmul_lt
  obtain ⟨R, _, hR_card⟩ := hpigeon
  refine ⟨R, Q.filter fun v ↦ ∑ j : Fin n, v j ^ 2 = R, fun v hv ↦ ?_, hR_card⟩
  have hvQ := (mem_filter.mp hv).1
  exact ⟨fun j ↦ mem_range.mp (Fintype.mem_piFinset.mp hvQ j), (mem_filter.mp hv).2⟩

/-- Base-`m * d` encoding maps digits in `[0, d)^n` injectively into `Finset.Icc 1 N` whenever
`(m * d) ^ n ≤ N`. -/
private theorem behrend_encode_mem_Icc_and_injOn {m d n N : ℕ} (hm : 2 ≤ m) (hd : 1 ≤ d)
    (hpow : (m * d) ^ n ≤ N) {S : Finset (Fin n → ℕ)} (hS : ∀ v ∈ S, ∀ j, v j < d) :
    (∀ v ∈ S, 1 + ∑ j : Fin n, v j * (m * d) ^ j.val ∈ Finset.Icc 1 N) ∧
    Set.InjOn (fun v : Fin n → ℕ ↦ 1 + ∑ j : Fin n, v j * (m * d) ^ j.val) S := by
  refine ⟨fun v hv ↦ ?_, fun u hu v hv heq ↦ ?_⟩
  · rw [Finset.mem_Icc]
    refine ⟨Nat.le_add_right _ _, ?_⟩
    have hB_ge : 1 ≤ m * d := Nat.mul_pos (by omega) (by omega)
    have hle_pow : 1 + ∑ j : Fin n, v j * (m * d) ^ j.val ≤ (m * d) ^ n := by
      have hstep :
          ∑ j : Fin n, v j * (m * d) ^ j.val ≤
            ∑ j ∈ Finset.range n, (m * d - 1) * (m * d) ^ j := by
        rw [← Fin.sum_univ_eq_sum_range (fun j ↦ (m * d - 1) * (m * d) ^ j)]
        refine sum_le_sum fun j _ ↦ ?_
        have hvj : v j < d := hS v hv j
        have hcoef : v j ≤ m * d - 1 := by
          have : d ≤ m * d := Nat.le_mul_of_pos_left d (by omega)
          omega
        exact Nat.mul_le_mul_right _ hcoef
      have hgeom := one_add_sum_sub_one_mul_pow hB_ge n
      omega
    exact le_trans hle_pow hpow
  · have hsum_eq :
        ∑ j : Fin n, u j * (m * d) ^ j.val = ∑ j : Fin n, v j * (m * d) ^ j.val :=
      Nat.add_left_cancel heq
    have hsumZ :
        ∑ j : Fin n, ((u j : ℤ) - (v j : ℤ)) * ((m * d : ℕ) : ℤ) ^ j.val = 0 := by
      have h1 :
          ∑ j : Fin n, (u j : ℤ) * ((m * d : ℕ) : ℤ) ^ j.val =
            ∑ j : Fin n, (v j : ℤ) * ((m * d : ℕ) : ℤ) ^ j.val := by
        exact_mod_cast hsum_eq
      simp_rw [sub_mul]
      rw [Finset.sum_sub_distrib, h1, sub_self]
    have hbound : ∀ j : Fin n, |(u j : ℤ) - (v j : ℤ)| < ((m * d : ℕ) : ℤ) := fun j ↦ by
      have huj : u j < d := hS u hu j
      have hvj : v j < d := hS v hv j
      have hdm : d ≤ m * d := Nat.le_mul_of_pos_left d (by omega)
      rw [abs_lt]
      omega
    funext j
    have h0 := eq_zero_of_sum_mul_pow_eq_zero hbound hsumZ j
    omega

/-- Analytic density estimate for the Behrend sphere choice of parameters `(n, d)`. -/
private theorem behrend_density_bound {m d n N cardS : ℕ} {M₀ L : ℝ} (hm : 2 ≤ m)
    (hL_nonneg : 0 ≤ L) (hexpL : Real.exp L = (N : ℝ)) (hM₀_log : Real.log (2 * (m : ℝ)) ≤ M₀)
    (hn_pos : (0 : ℝ) < n) (hn_le : (n : ℝ) ≤ Real.sqrt L)
    (hsqrt_le : Real.sqrt L ≤ 2 * (n : ℝ)) (hd_pos : (0 : ℝ) < d)
    (hd_le : (d : ℝ) ≤ Real.exp (L / (n : ℝ)) / (m : ℝ))
    (hd_ge : Real.exp (L / (n : ℝ)) / (m : ℝ) / 2 ≤ (d : ℝ))
    (hR : d ^ n ≤ (n * d ^ 2) * cardS) :
    (N : ℝ) * Real.exp (-(M₀ + 5) * Real.sqrt L) ≤ (cardS : ℝ) := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := by positivity
  have h2m_pos : (0 : ℝ) < 2 * (m : ℝ) := by positivity
  have hsqrt_nonneg : 0 ≤ Real.sqrt L := Real.sqrt_nonneg L
  have hR_cardR : ((d : ℝ) ^ n) ≤ ((n : ℝ) * (d : ℝ) ^ 2) * (cardS : ℝ) := by
    exact_mod_cast hR
  have hnum : (N : ℝ) * Real.exp (-M₀ * Real.sqrt L) ≤ (d : ℝ) ^ n := by
    have h2m_pow : (2 * (m : ℝ)) ^ n = Real.exp ((n : ℝ) * Real.log (2 * (m : ℝ))) := by
      rw [Real.exp_natCast_mul, Real.exp_log h2m_pos]
    have hexp_ge : -M₀ * Real.sqrt L ≤ -(n : ℝ) * Real.log (2 * (m : ℝ)) := by
      have hlog_nonneg : 0 ≤ Real.log (2 * (m : ℝ)) := by
        have hm2 : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
        exact Real.log_nonneg (by linarith)
      have hprod : (n : ℝ) * Real.log (2 * (m : ℝ)) ≤ M₀ * Real.sqrt L := by
        calc
          (n : ℝ) * Real.log (2 * (m : ℝ)) ≤ Real.sqrt L * M₀ :=
            mul_le_mul hn_le hM₀_log hlog_nonneg hsqrt_nonneg
          _ = M₀ * Real.sqrt L := mul_comm _ _
      linarith
    calc
      (N : ℝ) * Real.exp (-M₀ * Real.sqrt L)
        ≤ (N : ℝ) * Real.exp (-(n : ℝ) * Real.log (2 * (m : ℝ))) := by gcongr
      _ = Real.exp L * (Real.exp ((n : ℝ) * Real.log (2 * (m : ℝ))))⁻¹ := by
          rw [hexpL, neg_mul, Real.exp_neg]
      _ = (Real.exp (L / (n : ℝ))) ^ n / (2 * (m : ℝ)) ^ n := by
          rw [← h2m_pow, ← div_eq_mul_inv, ← Real.exp_natCast_mul, mul_div_cancel₀ _ hn_pos.ne']
      _ = (Real.exp (L / (n : ℝ)) / (2 * (m : ℝ))) ^ n := (div_pow _ _ n).symm
      _ = (Real.exp (L / (n : ℝ)) / (m : ℝ) / 2) ^ n := by rw [div_div, mul_comm (m : ℝ) 2]
      _ ≤ (d : ℝ) ^ n := by gcongr
  have hden : (n : ℝ) * (d : ℝ) ^ 2 ≤ Real.exp (5 * Real.sqrt L) := by
    have hn_exp : (n : ℝ) ≤ Real.exp (Real.sqrt L) := by
      linarith [Real.add_one_le_exp (Real.sqrt L)]
    have hd_le_exp : (d : ℝ) ≤ Real.exp (L / (n : ℝ)) := by
      have hm_ge_one : (1 : ℝ) ≤ (m : ℝ) := by
        have hm2 : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
        linarith
      calc
        (d : ℝ) ≤ Real.exp (L / (n : ℝ)) / (m : ℝ) := hd_le
        _ ≤ Real.exp (L / (n : ℝ)) / 1 := by gcongr
        _ = Real.exp (L / (n : ℝ)) := div_one _
    have h2Ln : 2 * (L / (n : ℝ)) ≤ 4 * Real.sqrt L := by
      rw [mul_div_assoc', div_le_iff₀ hn_pos]
      calc
        2 * L = 2 * (Real.sqrt L * Real.sqrt L) := by rw [Real.mul_self_sqrt hL_nonneg]
        _ = (2 * Real.sqrt L) * Real.sqrt L := by ring
        _ ≤ (2 * Real.sqrt L) * (2 * (n : ℝ)) := by gcongr
        _ = 4 * Real.sqrt L * (n : ℝ) := by ring
    have hd_sq : (d : ℝ) ^ 2 ≤ Real.exp (4 * Real.sqrt L) := by
      calc
        (d : ℝ) ^ 2 ≤ (Real.exp (L / (n : ℝ))) ^ 2 := by gcongr
        _ = Real.exp (2 * (L / (n : ℝ))) := by rw [← Real.exp_natCast_mul]; norm_num
        _ ≤ Real.exp (4 * Real.sqrt L) := Real.exp_le_exp.mpr h2Ln
    calc
      (n : ℝ) * (d : ℝ) ^ 2 ≤ Real.exp (Real.sqrt L) * Real.exp (4 * Real.sqrt L) :=
        mul_le_mul hn_exp hd_sq (sq_nonneg _) (Real.exp_pos _).le
      _ = Real.exp (Real.sqrt L + 4 * Real.sqrt L) := (Real.exp_add _ _).symm
      _ = Real.exp (5 * Real.sqrt L) := by congr 1; ring
  have hden_pos : (0 : ℝ) < (n : ℝ) * (d : ℝ) ^ 2 := by positivity
  calc
    (N : ℝ) * Real.exp (-(M₀ + 5) * Real.sqrt L)
      = (N : ℝ) * Real.exp (-M₀ * Real.sqrt L) * (Real.exp (5 * Real.sqrt L))⁻¹ := by
        rw [← Real.exp_neg, mul_assoc, ← Real.exp_add]
        congr 2
        ring
    _ ≤ (d : ℝ) ^ n * ((n : ℝ) * (d : ℝ) ^ 2)⁻¹ :=
        mul_le_mul hnum (inv_anti₀ hden_pos hden) (inv_nonneg.mpr (Real.exp_pos _).le)
          (by positivity)
    _ ≤ (cardS : ℝ) := by
        rw [← div_eq_mul_inv, div_le_iff₀ hden_pos, mul_comm (cardS : ℝ)]
        exact hR_cardR

/-- **Carry-free base-`m * d` Behrend sphere construction**: for every fixed multiplier `m ≥ 2`,
there exists `C > 0` such that for every `N ≥ 1`, there exist `d ≥ 1`, `n ≥ 1`, a squared
radius `R : ℕ`, and a subset `S : Finset (Fin n → ℕ)` such that:
1. every `v ∈ S` satisfies `∀ j, v j < d` and `∑ j, v j ^ 2 = R`;
2. the shifted base-`m * d` encoding `v ↦ 1 + ∑ j : Fin n, v j * (m * d) ^ j.val` maps `S`
   injectively into `Finset.Icc 1 N`;
3. `N * exp (-C * √(log N)) ≤ #S`. -/
theorem exists_behrend_sphere_subset (m : ℕ) (hm : 2 ≤ m) :
    ∃ C : ℝ, 0 < C ∧ ∀ N : ℕ, 1 ≤ N →
      ∃ (d n R : ℕ) (S : Finset (Fin n → ℕ)),
        1 ≤ d ∧ 1 ≤ n ∧
        (∀ v ∈ S, (∀ j, v j < d) ∧ ∑ j : Fin n, v j ^ 2 = R) ∧
        (∀ v ∈ S, 1 + ∑ j : Fin n, v j * (m * d) ^ j.val ∈ Finset.Icc 1 N) ∧
        Set.InjOn (fun v : Fin n → ℕ ↦ 1 + ∑ j : Fin n, v j * (m * d) ^ j.val) S ∧
        (N : ℝ) * Real.exp (-C * Real.sqrt (Real.log N)) ≤ (#S : ℝ) := by
  let M₀ : ℝ := max 1 (Real.log (2 * (m : ℝ)))
  let C : ℝ := M₀ + 5
  have hM₀_ge_one : (1 : ℝ) ≤ M₀ := le_max_left _ _
  have hM₀_ge_log : Real.log (2 * (m : ℝ)) ≤ M₀ := le_max_right _ _
  have hC_pos : 0 < C := by dsimp only [C]; linarith
  refine ⟨C, hC_pos, fun N hN ↦ ?_⟩
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (by omega))
  have hN_ge_one : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  set L : ℝ := Real.log (N : ℝ)
  have hL_nonneg : 0 ≤ L := Real.log_nonneg hN_ge_one
  have hexpL : Real.exp L = (N : ℝ) := Real.exp_log hN_pos
  by_cases hsmall : Real.sqrt L < M₀
  · refine ⟨1, 1, 0, {fun _ : Fin 1 ↦ 0}, le_rfl, le_rfl, ?_, ?_, ?_, ?_⟩
    · intro v hv
      rw [mem_singleton.mp hv]
      exact ⟨fun _ ↦ Nat.zero_lt_one, by simp⟩
    · intro v hv
      rw [mem_singleton.mp hv]
      simp [Finset.mem_Icc, hN]
    · intro u hu v hv _
      rw [mem_singleton.mp hu, mem_singleton.mp hv]
    · rw [card_singleton, Nat.cast_one]
      have hsq : L ≤ C * Real.sqrt L := by
        have h1 : Real.sqrt L ≤ C := by dsimp only [C]; linarith
        calc
          L = Real.sqrt L * Real.sqrt L := (Real.mul_self_sqrt hL_nonneg).symm
          _ ≤ C * Real.sqrt L := mul_le_mul_of_nonneg_right h1 (Real.sqrt_nonneg L)
      calc
        (N : ℝ) * Real.exp (-C * Real.sqrt L)
          = Real.exp L * Real.exp (-C * Real.sqrt L) := by rw [hexpL]
        _ = Real.exp (L + (-C * Real.sqrt L)) := (Real.exp_add _ _).symm
        _ ≤ Real.exp 0 := Real.exp_le_exp.mpr (by linarith)
        _ = 1 := Real.exp_zero
  · push Not at hsmall
    have hsqrt_ge_one : (1 : ℝ) ≤ Real.sqrt L := le_trans hM₀_ge_one hsmall
    have hsqrt_pos : (0 : ℝ) < Real.sqrt L := lt_of_lt_of_le zero_lt_one hsqrt_ge_one
    have hlog2m_le : Real.log (2 * (m : ℝ)) ≤ Real.sqrt L := le_trans hM₀_ge_log hsmall
    have hm_pos : (0 : ℝ) < (m : ℝ) := by positivity
    have h2m_pos : (0 : ℝ) < 2 * (m : ℝ) := by positivity
    set n : ℕ := ⌊Real.sqrt L⌋₊
    have hn_ge_one : 1 ≤ n := Nat.le_floor (by exact_mod_cast hsqrt_ge_one)
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
    have hn_le_sqrt : (n : ℝ) ≤ Real.sqrt L := Nat.floor_le (Real.sqrt_nonneg L)
    have hsqrt_le_2n : Real.sqrt L ≤ 2 * (n : ℝ) := by
      have : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn_ge_one
      linarith [Nat.lt_floor_add_one (Real.sqrt L)]
    set x : ℝ := Real.exp (L / (n : ℝ)) / (m : ℝ)
    have hLn_ge : Real.sqrt L ≤ L / (n : ℝ) := by
      rw [le_div_iff₀ hn_pos]
      calc
        Real.sqrt L * (n : ℝ) ≤ Real.sqrt L * Real.sqrt L :=
          mul_le_mul_of_nonneg_left hn_le_sqrt hsqrt_pos.le
        _ = L := Real.mul_self_sqrt hL_nonneg
    have hx_ge_two : (2 : ℝ) ≤ x := by
      dsimp only [x]
      rw [le_div_iff₀ hm_pos]
      calc
        2 * (m : ℝ) = Real.exp (Real.log (2 * (m : ℝ))) := (Real.exp_log h2m_pos).symm
        _ ≤ Real.exp (Real.sqrt L) := Real.exp_le_exp.mpr hlog2m_le
        _ ≤ Real.exp (L / (n : ℝ)) := Real.exp_le_exp.mpr hLn_ge
    set d : ℕ := ⌊x⌋₊
    have hd_ge_two : 2 ≤ d := Nat.le_floor (by exact_mod_cast hx_ge_two)
    have hd_ge_one : 1 ≤ d := by omega
    have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (by omega)
    have hd_le_x : (d : ℝ) ≤ x := Nat.floor_le (by linarith)
    have hx_half_le_d : x / 2 ≤ (d : ℝ) := by linarith [Nat.lt_floor_add_one x]
    have hpow_le_N : (m * d) ^ n ≤ N := by
      have hpowR : (((m * d) ^ n : ℕ) : ℝ) ≤ (N : ℝ) := by
        push_cast
        calc
          ((m : ℝ) * (d : ℝ)) ^ n ≤ ((m : ℝ) * x) ^ n := by gcongr
          _ = (Real.exp (L / (n : ℝ))) ^ n := by
            dsimp only [x]; rw [mul_div_cancel₀ _ hm_pos.ne']
          _ = Real.exp ((n : ℝ) * (L / (n : ℝ))) := (Real.exp_natCast_mul n _).symm
          _ = Real.exp L := by rw [mul_div_cancel₀ _ hn_pos.ne']
          _ = (N : ℝ) := hexpL
      exact_mod_cast hpowR
    obtain ⟨R, S, hS, hR_card⟩ := exists_behrend_sphere_pigeonhole hn_ge_one hd_ge_one
    obtain ⟨hIcc, hinj⟩ := behrend_encode_mem_Icc_and_injOn hm hd_ge_one hpow_le_N
      (fun v hv ↦ (hS v hv).1)
    exact ⟨d, n, R, S, hd_ge_one, hn_ge_one, hS, hIcc, hinj,
      behrend_density_bound hm hL_nonneg hexpL hM₀_ge_log hn_pos hn_le_sqrt hsqrt_le_2n
        hd_pos hd_le_x hx_half_le_d hR_card⟩

/-- **Behrend-type construction avoiding nontrivial `x + y + z = 3 * w`**: there exists `C > 0`
such that for every `N ≥ 1`, there exists `A ⊆ Finset.Icc 1 N` with
`#A ≥ N * exp (-C * √(log N))` containing no four elements `x, y, z, w ∈ A`, not all equal,
satisfying `x + y + z = 3 * w`. -/
theorem exists_three_w_free_subset :
    ∃ C : ℝ, 0 < C ∧ ∀ N : ℕ, 1 ≤ N →
      ∃ A : Finset ℕ, A ⊆ Finset.Icc 1 N ∧
        (N : ℝ) * Real.exp (-C * Real.sqrt (Real.log N)) ≤ (#A : ℝ) ∧
        ∀ x ∈ A, ∀ y ∈ A, ∀ z ∈ A, ∀ w ∈ A,
          x + y + z = 3 * w → x = w ∧ y = w ∧ z = w := by
  obtain ⟨C, hC_pos, hbeh⟩ := exists_behrend_sphere_subset 3 (by decide)
  refine ⟨C, hC_pos, fun N hN ↦ ?_⟩
  obtain ⟨d, n, R, S, _, _, hS, hIcc, hinj, hcard⟩ := hbeh N hN
  let Φ : (Fin n → ℕ) → ℕ := fun v ↦ 1 + ∑ j : Fin n, v j * (3 * d) ^ j.val
  refine ⟨S.image Φ, ?_, ?_, ?_⟩
  · intro a ha
    obtain ⟨v, hv, rfl⟩ := mem_image.mp ha
    exact hIcc v hv
  · rwa [Finset.card_image_of_injOn hinj]
  · intro x hx y hy z hz w hw heq
    obtain ⟨u, hu, rfl⟩ := mem_image.mp hx
    obtain ⟨v, hv, rfl⟩ := mem_image.mp hy
    obtain ⟨p, hp, rfl⟩ := mem_image.mp hz
    obtain ⟨t, ht, rfl⟩ := mem_image.mp hw
    have hsum_nat :
        ∑ j : Fin n, u j * (3 * d) ^ j.val +
          ∑ j : Fin n, v j * (3 * d) ^ j.val +
          ∑ j : Fin n, p j * (3 * d) ^ j.val =
        3 * ∑ j : Fin n, t j * (3 * d) ^ j.val := by
      dsimp only [Φ] at heq
      omega
    have hsumZ :
        ∑ j : Fin n, ((u j : ℤ) + (v j : ℤ) + (p j : ℤ) - 3 * (t j : ℤ)) *
          ((3 * d : ℕ) : ℤ) ^ j.val = 0 := by
      have h1 :
          ∑ j : Fin n, (u j : ℤ) * ((3 * d : ℕ) : ℤ) ^ j.val +
            ∑ j : Fin n, (v j : ℤ) * ((3 * d : ℕ) : ℤ) ^ j.val +
            ∑ j : Fin n, (p j : ℤ) * ((3 * d : ℕ) : ℤ) ^ j.val =
          3 * ∑ j : Fin n, (t j : ℤ) * ((3 * d : ℕ) : ℤ) ^ j.val := by
        exact_mod_cast hsum_nat
      have h2 :
          ∑ j : Fin n, ((u j : ℤ) + (v j : ℤ) + (p j : ℤ) - 3 * (t j : ℤ)) *
              ((3 * d : ℕ) : ℤ) ^ j.val =
            (∑ j : Fin n, (u j : ℤ) * ((3 * d : ℕ) : ℤ) ^ j.val +
              ∑ j : Fin n, (v j : ℤ) * ((3 * d : ℕ) : ℤ) ^ j.val +
              ∑ j : Fin n, (p j : ℤ) * ((3 * d : ℕ) : ℤ) ^ j.val) -
            3 * ∑ j : Fin n, (t j : ℤ) * ((3 * d : ℕ) : ℤ) ^ j.val := by
        rw [Finset.mul_sum]
        simp only [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
        refine sum_congr rfl fun j _ ↦ ?_
        ring
      rw [h2, h1, sub_self]
    have hbound :
        ∀ j : Fin n, |(u j : ℤ) + (v j : ℤ) + (p j : ℤ) - 3 * (t j : ℤ)| < ((3 * d : ℕ) : ℤ) := by
      intro j
      have hu_lt := (hS u hu).1 j
      have hv_lt := (hS v hv).1 j
      have hp_lt := (hS p hp).1 j
      have ht_lt := (hS t ht).1 j
      rw [abs_lt]
      omega
    have hcoord : ∀ j : Fin n, (u j : ℤ) + (v j : ℤ) + (p j : ℤ) = 3 * (t j : ℤ) := fun j ↦
      sub_eq_zero.mp (eq_zero_of_sum_mul_pow_eq_zero hbound hsumZ j)
    have hsq_sum :
        ∑ j : Fin n, (((u j : ℤ) - (v j : ℤ)) ^ 2 + ((v j : ℤ) - (p j : ℤ)) ^ 2 +
            ((p j : ℤ) - (u j : ℤ)) ^ 2) = 0 := by
      have hid : ∀ j : Fin n,
          ((u j : ℤ) - (v j : ℤ)) ^ 2 + ((v j : ℤ) - (p j : ℤ)) ^ 2 +
              ((p j : ℤ) - (u j : ℤ)) ^ 2 =
            3 * ((u j : ℤ) ^ 2 + (v j : ℤ) ^ 2 + (p j : ℤ) ^ 2 - 3 * (t j : ℤ) ^ 2) := by
        intro j
        have hc := hcoord j
        linear_combination -((u j : ℤ) + (v j : ℤ) + (p j : ℤ) + 3 * (t j : ℤ)) * hc
      calc
        ∑ j : Fin n, (((u j : ℤ) - (v j : ℤ)) ^ 2 + ((v j : ℤ) - (p j : ℤ)) ^ 2 +
            ((p j : ℤ) - (u j : ℤ)) ^ 2)
          = ∑ j : Fin n,
              3 * ((u j : ℤ) ^ 2 + (v j : ℤ) ^ 2 + (p j : ℤ) ^ 2 - 3 * (t j : ℤ) ^ 2) :=
            sum_congr rfl fun j _ ↦ hid j
        _ = 3 * (∑ j : Fin n, (u j : ℤ) ^ 2 + ∑ j : Fin n, (v j : ℤ) ^ 2 +
              ∑ j : Fin n, (p j : ℤ) ^ 2 - 3 * ∑ j : Fin n, (t j : ℤ) ^ 2) := by
            simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
        _ = 3 * ((R : ℤ) + (R : ℤ) + (R : ℤ) - 3 * (R : ℤ)) := by
            have huR : ∑ j : Fin n, (u j : ℤ) ^ 2 = (R : ℤ) := by exact_mod_cast (hS u hu).2
            have hvR : ∑ j : Fin n, (v j : ℤ) ^ 2 = (R : ℤ) := by exact_mod_cast (hS v hv).2
            have hpR : ∑ j : Fin n, (p j : ℤ) ^ 2 = (R : ℤ) := by exact_mod_cast (hS p hp).2
            have htR : ∑ j : Fin n, (t j : ℤ) ^ 2 = (R : ℤ) := by exact_mod_cast (hS t ht).2
            rw [huR, hvR, hpR, htR]
        _ = 0 := by ring
    have heach :
        ∀ j : Fin n, ((u j : ℤ) - (v j : ℤ)) ^ 2 + ((v j : ℤ) - (p j : ℤ)) ^ 2 +
          ((p j : ℤ) - (u j : ℤ)) ^ 2 = 0 := by
      have h0 := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ ↦ by positivity)).mp hsq_sum
      exact fun j ↦ h0 j (mem_univ j)
    have hall : ∀ j : Fin n, u j = t j ∧ v j = t j ∧ p j = t j := by
      intro j
      have h1 := heach j
      have h2 := hcoord j
      have huv : (u j : ℤ) = (v j : ℤ) := by
        nlinarith [sq_nonneg ((v j : ℤ) - (p j : ℤ)), sq_nonneg ((p j : ℤ) - (u j : ℤ))]
      have hvp : (v j : ℤ) = (p j : ℤ) := by
        nlinarith [sq_nonneg ((u j : ℤ) - (v j : ℤ)), sq_nonneg ((p j : ℤ) - (u j : ℤ))]
      omega
    have hu_eq_t : u = t := funext fun j ↦ (hall j).1
    have hv_eq_t : v = t := funext fun j ↦ (hall j).2.1
    have hp_eq_t : p = t := funext fun j ↦ (hall j).2.2
    exact ⟨congrArg Φ hu_eq_t, congrArg Φ hv_eq_t, congrArg Φ hp_eq_t⟩

/-- Carry-free base-`4 * d` decoding of a vanishing third finite difference
`a₃ - 3 * a₂ + 3 * a₁ - a₀ = 0` for digits in `[0, d)^n`. -/
private theorem third_diff_coord_eq_of_quad_rel {n d : ℕ} {v₀ v₁ v₂ v₃ : Fin n → ℕ}
    (h0 : ∀ k, v₀ k < d) (h1 : ∀ k, v₁ k < d) (h2 : ∀ k, v₂ k < d) (h3 : ∀ k, v₃ k < d)
    (hrel :
      ((1 + ∑ k : Fin n, v₃ k * (4 * d) ^ k.val : ℕ) : ℤ) -
        3 * ((1 + ∑ k : Fin n, v₂ k * (4 * d) ^ k.val : ℕ) : ℤ) +
        3 * ((1 + ∑ k : Fin n, v₁ k * (4 * d) ^ k.val : ℕ) : ℤ) -
        ((1 + ∑ k : Fin n, v₀ k * (4 * d) ^ k.val : ℕ) : ℤ) = 0) :
    ∀ j : Fin n, (v₃ j : ℤ) = 3 * (v₂ j : ℤ) - 3 * (v₁ j : ℤ) + (v₀ j : ℤ) := by
  intro j
  have hsumZ :
      ∑ k : Fin n, ((v₃ k : ℤ) - 3 * (v₂ k : ℤ) + 3 * (v₁ k : ℤ) - (v₀ k : ℤ)) *
        ((4 * d : ℕ) : ℤ) ^ k.val = 0 := by
    push_cast at hrel
    have h3a :
        3 * ∑ k : Fin n, (v₂ k : ℤ) * ((4 * d : ℕ) : ℤ) ^ k.val =
          ∑ k : Fin n, 3 * ((v₂ k : ℤ) * ((4 * d : ℕ) : ℤ) ^ k.val) :=
      Finset.mul_sum _ _ _
    have h3b :
        3 * ∑ k : Fin n, (v₁ k : ℤ) * ((4 * d : ℕ) : ℤ) ^ k.val =
          ∑ k : Fin n, 3 * ((v₁ k : ℤ) * ((4 * d : ℕ) : ℤ) ^ k.val) :=
      Finset.mul_sum _ _ _
    have hcomb :
        ∑ k : Fin n, ((v₃ k : ℤ) - 3 * (v₂ k : ℤ) + 3 * (v₁ k : ℤ) - (v₀ k : ℤ)) *
            ((4 * d : ℕ) : ℤ) ^ k.val =
          (1 + ∑ k : Fin n, (v₃ k : ℤ) * ((4 * d : ℕ) : ℤ) ^ k.val) -
            3 * (1 + ∑ k : Fin n, (v₂ k : ℤ) * ((4 * d : ℕ) : ℤ) ^ k.val) +
            3 * (1 + ∑ k : Fin n, (v₁ k : ℤ) * ((4 * d : ℕ) : ℤ) ^ k.val) -
            (1 + ∑ k : Fin n, (v₀ k : ℤ) * ((4 * d : ℕ) : ℤ) ^ k.val) := by
      have hsimp :
          (1 + ∑ k : Fin n, (v₃ k : ℤ) * ((4 * d : ℕ) : ℤ) ^ k.val) -
            3 * (1 + ∑ k : Fin n, (v₂ k : ℤ) * ((4 * d : ℕ) : ℤ) ^ k.val) +
            3 * (1 + ∑ k : Fin n, (v₁ k : ℤ) * ((4 * d : ℕ) : ℤ) ^ k.val) -
            (1 + ∑ k : Fin n, (v₀ k : ℤ) * ((4 * d : ℕ) : ℤ) ^ k.val) =
          ∑ k : Fin n, (v₃ k : ℤ) * ((4 * d : ℕ) : ℤ) ^ k.val -
            3 * ∑ k : Fin n, (v₂ k : ℤ) * ((4 * d : ℕ) : ℤ) ^ k.val +
            3 * ∑ k : Fin n, (v₁ k : ℤ) * ((4 * d : ℕ) : ℤ) ^ k.val -
            ∑ k : Fin n, (v₀ k : ℤ) * ((4 * d : ℕ) : ℤ) ^ k.val := by ring
      rw [hsimp, h3a, h3b]
      simp only [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
      refine sum_congr rfl fun k _ ↦ ?_
      ring
    rw [hcomb]
    simpa [Nat.cast_mul] using hrel
  have hbound :
      ∀ k : Fin n,
        |(v₃ k : ℤ) - 3 * (v₂ k : ℤ) + 3 * (v₁ k : ℤ) - (v₀ k : ℤ)| < ((4 * d : ℕ) : ℤ) := by
    intro k
    have := h0 k; have := h1 k; have := h2 k; have := h3 k
    rw [abs_lt]
    omega
  have hzero := eq_zero_of_sum_mul_pow_eq_zero hbound hsumZ j
  omega

/-- Five points on a Euclidean sphere in `ℕ^n` satisfying vanishing third finite differences in
every coordinate must be constant on indices `0, 1, 2`. -/
private theorem quad_five_points_const_of_sphere {n R : ℕ} {v : Fin 5 → Fin n → ℕ}
    (hvR : ∀ r : Fin 5, ∑ j : Fin n, (v r j : ℤ) ^ 2 = (R : ℤ))
    (hv3 : ∀ j : Fin n, (v 3 j : ℤ) = 3 * (v 2 j : ℤ) - 3 * (v 1 j : ℤ) + (v 0 j : ℤ))
    (hv4 : ∀ j : Fin n, (v 4 j : ℤ) = 3 * (v 3 j : ℤ) - 3 * (v 2 j : ℤ) + (v 1 j : ℤ)) :
    v 1 = v 0 ∧ v 2 = v 0 := by
  have hsecond_sum : ∑ j : Fin n, ((v 2 j : ℤ) - 2 * (v 1 j : ℤ) + (v 0 j : ℤ)) ^ 2 = 0 := by
    have h6 : 6 * ∑ j : Fin n, ((v 2 j : ℤ) - 2 * (v 1 j : ℤ) + (v 0 j : ℤ)) ^ 2 = 0 := by
      have hident : ∀ j : Fin n,
          6 * ((v 2 j : ℤ) - 2 * (v 1 j : ℤ) + (v 0 j : ℤ)) ^ 2 =
            (v 4 j : ℤ) ^ 2 - 4 * (v 3 j : ℤ) ^ 2 + 6 * (v 2 j : ℤ) ^ 2 -
              4 * (v 1 j : ℤ) ^ 2 + (v 0 j : ℤ) ^ 2 := fun j ↦ by rw [hv4 j, hv3 j]; ring
      calc
        6 * ∑ j : Fin n, ((v 2 j : ℤ) - 2 * (v 1 j : ℤ) + (v 0 j : ℤ)) ^ 2
          = ∑ j : Fin n, 6 * ((v 2 j : ℤ) - 2 * (v 1 j : ℤ) + (v 0 j : ℤ)) ^ 2 :=
            Finset.mul_sum _ _ _
        _ = ∑ j : Fin n, ((v 4 j : ℤ) ^ 2 - 4 * (v 3 j : ℤ) ^ 2 + 6 * (v 2 j : ℤ) ^ 2 -
              4 * (v 1 j : ℤ) ^ 2 + (v 0 j : ℤ) ^ 2) := sum_congr rfl fun j _ ↦ hident j
        _ = ∑ j : Fin n, (v 4 j : ℤ) ^ 2 - 4 * ∑ j : Fin n, (v 3 j : ℤ) ^ 2 +
              6 * ∑ j : Fin n, (v 2 j : ℤ) ^ 2 - 4 * ∑ j : Fin n, (v 1 j : ℤ) ^ 2 +
              ∑ j : Fin n, (v 0 j : ℤ) ^ 2 := by
            simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
        _ = (R : ℤ) - 4 * (R : ℤ) + 6 * (R : ℤ) - 4 * (R : ℤ) + (R : ℤ) := by
            rw [hvR 4, hvR 3, hvR 2, hvR 1, hvR 0]
        _ = 0 := by ring
    omega
  have hv2 : ∀ j : Fin n, (v 2 j : ℤ) = 2 * (v 1 j : ℤ) - (v 0 j : ℤ) := by
    have h0 := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ ↦ sq_nonneg _)).mp hsecond_sum
    intro j
    have hsq := sq_eq_zero_iff.mp (h0 j (mem_univ j))
    omega
  have hfirst_sum : ∑ j : Fin n, ((v 1 j : ℤ) - (v 0 j : ℤ)) ^ 2 = 0 := by
    have h2 : 2 * ∑ j : Fin n, ((v 1 j : ℤ) - (v 0 j : ℤ)) ^ 2 = 0 := by
      have hident : ∀ j : Fin n,
          2 * ((v 1 j : ℤ) - (v 0 j : ℤ)) ^ 2 =
            (v 2 j : ℤ) ^ 2 - 2 * (v 1 j : ℤ) ^ 2 + (v 0 j : ℤ) ^ 2 := fun j ↦ by
        rw [hv2 j]; ring
      calc
        2 * ∑ j : Fin n, ((v 1 j : ℤ) - (v 0 j : ℤ)) ^ 2
          = ∑ j : Fin n, 2 * ((v 1 j : ℤ) - (v 0 j : ℤ)) ^ 2 := Finset.mul_sum _ _ _
        _ = ∑ j : Fin n, ((v 2 j : ℤ) ^ 2 - 2 * (v 1 j : ℤ) ^ 2 + (v 0 j : ℤ) ^ 2) :=
            sum_congr rfl fun j _ ↦ hident j
        _ = ∑ j : Fin n, (v 2 j : ℤ) ^ 2 - 2 * ∑ j : Fin n, (v 1 j : ℤ) ^ 2 +
              ∑ j : Fin n, (v 0 j : ℤ) ^ 2 := by
            simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
        _ = (R : ℤ) - 2 * (R : ℤ) + (R : ℤ) := by rw [hvR 2, hvR 1, hvR 0]
        _ = 0 := by ring
    omega
  have hv10 : v 1 = v 0 := by
    have h0 := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ ↦ sq_nonneg _)).mp hfirst_sum
    funext j
    have hsq := sq_eq_zero_iff.mp (h0 j (mem_univ j))
    omega
  have hv20 : v 2 = v 0 := by
    funext j
    have h1 : v 1 j = v 0 j := congrFun hv10 j
    have h2 := hv2 j
    omega
  exact ⟨hv10, hv20⟩

/-- **Dense subset avoiding five-term quadratic progressions**: there exists `C > 0` such that
for every `N ≥ 1`, there exists `A ⊆ Finset.Icc 1 N` with `#A ≥ N * exp (-C * √(log N))` such
that no nonconstant real polynomial `P : Polynomial ℝ` of degree at most `2` satisfies
`P(0), P(1), P(2), P(3), P(4) ∈ A`. -/
theorem exists_no_five_quad_prog_subset :
    ∃ C : ℝ, 0 < C ∧ ∀ N : ℕ, 1 ≤ N →
      ∃ A : Finset ℕ, A ⊆ Finset.Icc 1 N ∧
        (N : ℝ) * Real.exp (-C * Real.sqrt (Real.log N)) ≤ (#A : ℝ) ∧
        ∀ P : Polynomial ℝ, 1 ≤ P.degree → P.degree ≤ 2 →
          ¬ ∀ r : Fin 5, ∃ a ∈ A, P.eval (r.val : ℝ) = (a : ℝ) := by
  obtain ⟨C, hC_pos, hbeh⟩ := exists_behrend_sphere_subset 4 (by decide)
  refine ⟨C, hC_pos, fun N hN ↦ ?_⟩
  obtain ⟨d, n, R, S, _, _, hS, hIcc, hinj, hcard⟩ := hbeh N hN
  let Φ : (Fin n → ℕ) → ℕ := fun v ↦ 1 + ∑ j : Fin n, v j * (4 * d) ^ j.val
  refine ⟨S.image Φ, ?_, ?_, ?_⟩
  · intro a ha
    obtain ⟨v, hv, rfl⟩ := mem_image.mp ha
    exact hIcc v hv
  · rwa [Finset.card_image_of_injOn hinj]
  · intro P hdeg_lo hdeg_hi hvals
    have hnatdeg : P.natDegree ≤ 2 := Polynomial.natDegree_le_of_degree_le hdeg_hi
    have heval : ∀ t : ℝ, P.eval t = P.coeff 0 + P.coeff 1 * t + P.coeff 2 * t ^ 2 := fun t ↦ by
      rw [Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le hnatdeg)]
      simp [Finset.sum_range_succ]
    choose a ha hPa using hvals
    have hex_v : ∀ r : Fin 5, ∃ v ∈ S, Φ v = a r := fun r ↦ mem_image.mp (ha r)
    choose v hv hΦv using hex_v
    have hdiff1R : (a 3 : ℝ) - 3 * (a 2 : ℝ) + 3 * (a 1 : ℝ) - (a 0 : ℝ) = 0 := by
      rw [← hPa 3, ← hPa 2, ← hPa 1, ← hPa 0, heval, heval, heval, heval]; norm_num; ring
    have hdiff2R : (a 4 : ℝ) - 3 * (a 3 : ℝ) + 3 * (a 2 : ℝ) - (a 1 : ℝ) = 0 := by
      rw [← hPa 4, ← hPa 3, ← hPa 2, ← hPa 1, heval, heval, heval, heval]; norm_num; ring
    have hdiff1Z : (a 3 : ℤ) - 3 * (a 2 : ℤ) + 3 * (a 1 : ℤ) - (a 0 : ℤ) = 0 := by
      exact_mod_cast hdiff1R
    have hdiff2Z : (a 4 : ℤ) - 3 * (a 3 : ℤ) + 3 * (a 2 : ℤ) - (a 1 : ℤ) = 0 := by
      exact_mod_cast hdiff2R
    have hv3 := third_diff_coord_eq_of_quad_rel (hS _ (hv 0)).1 (hS _ (hv 1)).1 (hS _ (hv 2)).1
      (hS _ (hv 3)).1 (by
        change (Φ (v 3) : ℤ) - 3 * (Φ (v 2) : ℤ) + 3 * (Φ (v 1) : ℤ) - (Φ (v 0) : ℤ) = 0
        rwa [hΦv 3, hΦv 2, hΦv 1, hΦv 0])
    have hv4 := third_diff_coord_eq_of_quad_rel (hS _ (hv 1)).1 (hS _ (hv 2)).1 (hS _ (hv 3)).1
      (hS _ (hv 4)).1 (by
        change (Φ (v 4) : ℤ) - 3 * (Φ (v 3) : ℤ) + 3 * (Φ (v 2) : ℤ) - (Φ (v 1) : ℤ) = 0
        rwa [hΦv 4, hΦv 3, hΦv 2, hΦv 1])
    have hvR : ∀ r : Fin 5, ∑ j : Fin n, (v r j : ℤ) ^ 2 = (R : ℤ) := fun r ↦ by
      exact_mod_cast (hS (v r) (hv r)).2
    obtain ⟨hv10, hv20⟩ := quad_five_points_const_of_sphere hvR hv3 hv4
    have ha10 : a 1 = a 0 := by rw [← hΦv 1, ← hΦv 0, hv10]
    have ha20 : a 2 = a 0 := by rw [← hΦv 2, ← hΦv 0, hv20]
    have he01 : P.eval 0 = P.eval 1 := by
      have h0 := hPa 0; have h1 := hPa 1; norm_num at h0 h1; rw [h0, h1, ha10]
    have he02 : P.eval 0 = P.eval 2 := by
      have h0 := hPa 0; have h2 := hPa 2; norm_num at h0 h2; rw [h0, h2, ha20]
    rw [heval 0, heval 1] at he01
    rw [heval 0, heval 2] at he02
    have hc1 : P.coeff 1 = 0 := by linarith
    have hc2 : P.coeff 2 = 0 := by linarith
    have hP_const : P = Polynomial.C (P.coeff 0) := by
      ext k
      by_cases hk0 : k = 0
      · subst hk0; simp
      · by_cases hk1 : k = 1
        · subst hk1; simp [hc1]
        · by_cases hk2 : k = 2
          · subst hk2; simp [hc2]
          · have hgt : P.natDegree < k := by omega
            simp [Polynomial.coeff_eq_zero_of_natDegree_lt hgt, Polynomial.coeff_C, hk0]
    have hdeg0 : P.degree ≤ 0 := by rw [hP_const]; exact Polynomial.degree_C_le
    exact not_lt_of_ge (le_trans hdeg_lo hdeg0) (by decide : (0 : WithBot ℕ) < 1)

end BehrendConstructions

end Finset

namespace ZMod

section ThreeTermProgressionsInF3

/-- **Failure of the random three-term progression lower bound in `Fin n → ZMod 3`**: there does
not exist a sequence `ε : ℕ → ℝ` tending to `0` such that every subset `A ⊆ Fin n → ZMod 3` of
density `α = #A / 3 ^ n` contains at least `(α ^ 3 - ε n) * 3 ^ (2 * n)` ordered pairs `(x, y)`
with `x, x + y, x + 2 • y ∈ A`. -/
theorem not_exists_threeAP_lower_bound_fin_zmod_three :
    ¬ ∃ ε : ℕ → ℝ, Filter.Tendsto ε Filter.atTop (nhds 0) ∧
      ∀ (n : ℕ) (A : Finset (Fin n → ZMod 3)),
        let α : ℝ := (#A : ℝ) / (3 : ℝ) ^ n
        (α ^ 3 - ε n) * (3 : ℝ) ^ (2 * n) ≤
          (#(Finset.univ.filter fun p : (Fin n → ZMod 3) × (Fin n → ZMod 3) ↦
            p.1 ∈ A ∧ p.1 + p.2 ∈ A ∧ p.1 + 2 • p.2 ∈ A) : ℝ) := by
  rintro ⟨ε, hε, hbound⟩
  have hge : ∀ n : ℕ, (2 / 27 : ℝ) ≤ ε (n + 1) := by
    intro n
    let A : Finset (Fin (n + 1) → ZMod 3) := Finset.univ.filter fun x ↦ x 0 ≠ 2
    have hA_card : #A = 2 * 3 ^ n := by
      let S0 : Finset (ZMod 3) := Finset.univ.filter fun a : ZMod 3 ↦ a ≠ 2
      have hS0 : #S0 = 2 := by decide
      have hbij : #A = #(S0 ×ˢ (Finset.univ : Finset (Fin n → ZMod 3))) := by
        refine Finset.card_bij (fun x _ ↦ (x 0, fun i ↦ x i.succ)) ?_ ?_ ?_
        · intro x hx
          exact mem_product.mpr ⟨mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hx).2⟩, mem_univ _⟩
        · intro x₁ _ x₂ _ h
          have h0 : x₁ 0 = x₂ 0 := congrArg Prod.fst h
          have htail : (fun i : Fin n ↦ x₁ i.succ) = fun i : Fin n ↦ x₂ i.succ :=
            congrArg Prod.snd h
          funext i
          refine Fin.cases h0 (fun k ↦ congrFun htail k) i
        · intro p hp
          refine ⟨Fin.cons p.1 p.2, ?_, ?_⟩
          · rw [mem_filter]
            exact ⟨mem_univ _, (mem_filter.mp (mem_product.mp hp).1).2⟩
          · ext
            · simp
            · simp
      rw [hbij, card_product, hS0, card_univ, Fintype.card_fun, Fintype.card_fin, ZMod.card]
    have hAP_card :
        #(Finset.univ.filter fun p : (Fin (n + 1) → ZMod 3) × (Fin (n + 1) → ZMod 3) ↦
            p.1 ∈ A ∧ p.1 + p.2 ∈ A ∧ p.1 + 2 • p.2 ∈ A) = 2 * 3 ^ (2 * n) := by
      have hchar : ∀ a b : ZMod 3,
          (a ≠ 2 ∧ a + b ≠ 2 ∧ a + 2 • b ≠ 2) ↔ (a ≠ 2 ∧ b = 0) := by
        decide
      let S0 : Finset (ZMod 3) := Finset.univ.filter fun a : ZMod 3 ↦ a ≠ 2
      have hS0 : #S0 = 2 := by decide
      let T :=
        S0 ×ˢ ((Finset.univ : Finset (Fin n → ZMod 3)) ×ˢ (Finset.univ : Finset (Fin n → ZMod 3)))
      have hbij :
          #(Finset.univ.filter fun p : (Fin (n + 1) → ZMod 3) × (Fin (n + 1) → ZMod 3) ↦
              p.1 ∈ A ∧ p.1 + p.2 ∈ A ∧ p.1 + 2 • p.2 ∈ A) = #T := by
        refine Finset.card_bij
            (fun p _ ↦ (p.1 0, (fun i ↦ p.1 i.succ, fun i ↦ p.2 i.succ))) ?_ ?_ ?_
        · intro p hp
          have hcond := (mem_filter.mp hp).2
          simp only [A, mem_filter, mem_univ, true_and, Pi.add_apply, Pi.smul_apply] at hcond
          have h0 := (hchar (p.1 0) (p.2 0)).mp hcond
          exact mem_product.mpr ⟨mem_filter.mpr ⟨mem_univ _, h0.1⟩,
            mem_product.mpr ⟨mem_univ _, mem_univ _⟩⟩
        · intro p₁ hp₁ p₂ hp₂ h
          have hc₁ := (mem_filter.mp hp₁).2
          have hc₂ := (mem_filter.mp hp₂).2
          simp only [A, mem_filter, mem_univ, true_and, Pi.add_apply, Pi.smul_apply] at hc₁ hc₂
          have hy1 : p₁.2 0 = 0 := ((hchar (p₁.1 0) (p₁.2 0)).mp hc₁).2
          have hy2 : p₂.2 0 = 0 := ((hchar (p₂.1 0) (p₂.2 0)).mp hc₂).2
          have hx0 : p₁.1 0 = p₂.1 0 := congrArg Prod.fst h
          have hxt : (fun i : Fin n ↦ p₁.1 i.succ) = fun i : Fin n ↦ p₂.1 i.succ :=
            congrArg (fun q ↦ q.2.1) h
          have hyt : (fun i : Fin n ↦ p₁.2 i.succ) = fun i : Fin n ↦ p₂.2 i.succ :=
            congrArg (fun q ↦ q.2.2) h
          ext i
          · exact Fin.cases hx0 (fun k ↦ congrFun hxt k) i
          · exact Fin.cases (hy1.trans hy2.symm) (fun k ↦ congrFun hyt k) i
        · intro q hq
          refine ⟨(Fin.cons q.1 q.2.1, Fin.cons 0 q.2.2), ?_, ?_⟩
          · rw [mem_filter]
            refine ⟨mem_univ _, ?_⟩
            have hq1 : q.1 ≠ 2 := (mem_filter.mp (mem_product.mp hq).1).2
            have htri := (hchar q.1 0).mpr ⟨hq1, rfl⟩
            simp only [A, mem_filter, mem_univ, true_and, Pi.add_apply, Pi.smul_apply,
              Fin.cons_zero]
            exact htri
          · rfl
      rw [hbij]
      dsimp only [T]
      rw [card_product, card_product, hS0, card_univ, Fintype.card_fun, Fintype.card_fin,
        ZMod.card, ← pow_add, ← two_mul]
    have hb := hbound (n + 1) A
    dsimp only at hb
    rw [hA_card, hAP_card] at hb
    have hpow_pos : (0 : ℝ) < (3 : ℝ) ^ (2 * n) := by positivity
    have hα : ((2 * 3 ^ n : ℕ) : ℝ) / (3 : ℝ) ^ (n + 1) = (2 / 3 : ℝ) := by
      push_cast
      rw [pow_succ]
      field_simp
    have hpow2 : (3 : ℝ) ^ (2 * (n + 1)) = 9 * (3 : ℝ) ^ (2 * n) := by
      rw [show 2 * (n + 1) = 2 * n + 2 by omega, pow_add]
      norm_num
      ring
    rw [hα, hpow2] at hb
    have hcast : ((2 * 3 ^ (2 * n) : ℕ) : ℝ) = 2 * (3 : ℝ) ^ (2 * n) := by push_cast; rfl
    rw [hcast] at hb
    nlinarith
  rw [Metric.tendsto_atTop] at hε
  obtain ⟨N, hN⟩ := hε (1 / 27) (by norm_num)
  have h1 := hN (N + 1) (Nat.le_succ N)
  rw [Real.dist_eq, sub_zero, abs_lt] at h1
  linarith [hge N]

end ThreeTermProgressionsInF3

end ZMod
