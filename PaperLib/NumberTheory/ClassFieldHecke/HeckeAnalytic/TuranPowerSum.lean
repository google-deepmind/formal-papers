/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Algebra.Polynomial.BigOperators
public import Mathlib.Algebra.Squarefree.Basic
public import Mathlib.Analysis.Complex.CauchyIntegral
public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.Data.Nat.Choose.Sum
public import Mathlib.NumberTheory.NumberField.Basic
public import Mathlib.RingTheory.DedekindDomain.Factorization
public import Mathlib.RingTheory.Ideal.Norm.AbsNorm

/-!
# Fejér Power-Sum Lemma, Turán's Second Main Theorem, and Ideal Selberg Sieve

1. **Fejér's One-Sided Power-Sum Lemma**: nonnegativity of the Fejér real-part power-sum kernel on
   the closed unit disk and one-sided lower bounds for sums of powers containing `1`.
2. **Turán's Second Main Theorem (Power-Sum Lemma)**: for a nonempty finite family `z : ι → ℂ`
   with `‖z i₀‖ ≥ 1` and `m : ℕ`, there exists `k ∈ [m + 1, m + s.card]` with
   `(s.card / (24 * e * (m + s.card))) ^ s.card ≤ ‖∑ i ∈ s, z i ^ k‖`.
3. **Selberg Upper-Bound Sieve Diagonalization on Ideals of `𝓞 K`**: optimal squarefree ideal
   sieve weights `selbergWeight K z 𝔡`, exact quadratic form diagonalization to `(selbergG K z)⁻¹`,
   uniform bound `|selbergWeight K z 𝔡| ≤ 1`, ideal harmonic-sum comparison, and prime evaluation.
-/

public noncomputable section

open Complex Metric Polynomial IsDedekindDomain _root_.NumberField
open scoped BigOperators NumberField Real

namespace TauCeti.LFunctions

/-! ### Section 1: Fejér's One-Sided Power-Sum Lemma -/

private theorem fejer_partialSum_identity (z : ℂ) (L : ℕ) :
    ‖∑ k ∈ Finset.range (L + 1), z ^ k‖ ^ 2 +
      (1 - ‖z‖ ^ 2) * ∑ j ∈ Finset.range L, ‖∑ k ∈ Finset.range (j + 1), z ^ k‖ ^ 2 =
    (L + 1 : ℝ) + 2 * ∑ m ∈ Finset.Icc 1 L, ((L + 1 - m : ℕ) : ℝ) * (z ^ m).re := by
  let S : ℕ → ℂ := fun n ↦ ∑ k ∈ Finset.range (n + 1), z ^ k
  have hS_succ (n : ℕ) : S (n + 1) = 1 + z * S n := by
    dsimp only [S]; rw [Finset.sum_range_succ', pow_zero, Finset.mul_sum, add_comm]
    congr 1; exact Finset.sum_congr rfl fun k _ ↦ pow_succ' z k
  have hnorm_step (w : ℂ) : ‖1 + w‖ ^ 2 - ‖w‖ ^ 2 = 1 + 2 * w.re := by
    rw [Complex.sq_norm, Complex.sq_norm, Complex.normSq_apply, Complex.normSq_apply]
    simp only [Complex.add_re, Complex.one_re, Complex.add_im, Complex.one_im, zero_add]; ring
  have hre_mul (n : ℕ) : (z * S n).re = ∑ m ∈ Finset.Icc 1 (n + 1), (z ^ m).re := by
    rw [show z * S n = ∑ k ∈ Finset.range (n + 1), z ^ (k + 1) by
      simp only [S, Finset.mul_sum, pow_succ'], Complex.re_sum]
    exact Finset.sum_bij (fun k _ ↦ k + 1)
      (fun k hk ↦ Finset.mem_Icc.mpr ⟨by omega, by rw [Finset.mem_range] at hk; omega⟩)
      (fun _ _ _ _ h ↦ by omega)
      (fun m hm ↦ ⟨m - 1, Finset.mem_range.mpr (by rw [Finset.mem_Icc] at hm; omega),
        by rw [Finset.mem_Icc] at hm; omega⟩) (fun _ _ ↦ rfl)
  change ‖S L‖ ^ 2 + (1 - ‖z‖ ^ 2) * ∑ j ∈ Finset.range L, ‖S j‖ ^ 2 = _
  induction L with
  | zero => simp [S]
  | succ n ih =>
    have hlhs : ‖S (n + 1)‖ ^ 2 + (1 - ‖z‖ ^ 2) * ∑ j ∈ Finset.range (n + 1), ‖S j‖ ^ 2 =
        (‖S n‖ ^ 2 + (1 - ‖z‖ ^ 2) * ∑ j ∈ Finset.range n, ‖S j‖ ^ 2) +
          (1 + 2 * ∑ m ∈ Finset.Icc 1 (n + 1), (z ^ m).re) := by
      rw [Finset.sum_range_succ, mul_add, hS_succ n]
      have hsub := hnorm_step (z * S n); rw [hre_mul n, norm_mul, mul_pow] at hsub; linarith
    have hrhs : ((n + 1 : ℕ) + 1 : ℝ) +
        2 * ∑ m ∈ Finset.Icc 1 (n + 1), ((n + 1 + 1 - m : ℕ) : ℝ) * (z ^ m).re =
        ((n + 1 : ℝ) + 2 * ∑ m ∈ Finset.Icc 1 n, ((n + 1 - m : ℕ) : ℝ) * (z ^ m).re) +
          (1 + 2 * ∑ m ∈ Finset.Icc 1 (n + 1), (z ^ m).re) := by
      rw [Finset.sum_Icc_succ_top (Nat.le_add_left 1 n),
        Finset.sum_Icc_succ_top (Nat.le_add_left 1 n)]
      have hterm : ∑ m ∈ Finset.Icc 1 n, ((n + 1 + 1 - m : ℕ) : ℝ) * (z ^ m).re =
          ∑ m ∈ Finset.Icc 1 n, (((n + 1 - m : ℕ) : ℝ) * (z ^ m).re + (z ^ m).re) :=
        Finset.sum_congr rfl fun m hm ↦ by
          rw [Finset.mem_Icc] at hm
          rw [show n + 1 + 1 - m = (n + 1 - m) + 1 by omega, Nat.cast_add, Nat.cast_one]; ring
      rw [hterm, Finset.sum_add_distrib, show ((n + 1 + 1 - (n + 1) : ℕ) : ℝ) = 1 by norm_num]
      push_cast; ring
    rw [hlhs, ih, ← hrhs]

/-- **Fejér kernel nonnegativity on the closed unit disk**: for any `z : ℂ` with `‖z‖ ≤ 1` and
any `L : ℕ`, `1 + 2 ∑_{m=1}^L (1 - m / (L + 1)) Re(z ^ m) ≥ 0`. -/
theorem fejer_kernel_re_pow_nonneg {z : ℂ} (hz : ‖z‖ ≤ 1) (L : ℕ) :
    0 ≤ 1 + 2 * ∑ m ∈ Finset.Icc 1 L, (1 - (m : ℝ) / (L + 1 : ℝ)) * (z ^ m).re := by
  have hLpos : (0 : ℝ) < (L + 1 : ℝ) := by positivity
  have h1 : 0 ≤ 1 - ‖z‖ ^ 2 := by
    linarith [sq_le_sq' (by linarith [norm_nonneg z] : -(1 : ℝ) ≤ ‖z‖) hz]
  have hdiv : ((L + 1 : ℝ) +
      2 * ∑ m ∈ Finset.Icc 1 L, ((L + 1 - m : ℕ) : ℝ) * (z ^ m).re) / (L + 1 : ℝ) =
      1 + 2 * ∑ m ∈ Finset.Icc 1 L, (1 - (m : ℝ) / (L + 1 : ℝ)) * (z ^ m).re := by
    rw [add_div, div_self hLpos.ne', mul_div_assoc, Finset.sum_div]
    congr 2; refine Finset.sum_congr rfl fun m hm ↦ ?_; rw [Finset.mem_Icc] at hm
    rw [Nat.cast_sub (by omega : m ≤ L + 1), Nat.cast_add, Nat.cast_one]; field_simp [hLpos.ne']
  rw [← hdiv, ← fejer_partialSum_identity z L]
  exact div_nonneg (add_nonneg (sq_nonneg _)
    (mul_nonneg h1 (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _))) hLpos.le

private theorem two_mul_sum_fejer_weights (L : ℕ) :
    2 * ∑ m ∈ Finset.Icc 1 L, (1 - (m : ℝ) / (L + 1 : ℝ)) = (L : ℝ) := by
  have haux (n : ℕ) :
      2 * ∑ m ∈ Finset.Icc 1 n, ((n + 1 - m : ℕ) : ℝ) = (n : ℝ) * ((n : ℝ) + 1) := by
    induction n with
    | zero => simp
    | succ k ih =>
      rw [Finset.sum_Icc_succ_top (Nat.le_add_left 1 k)]
      have hterm : ∑ m ∈ Finset.Icc 1 k, ((k + 1 + 1 - m : ℕ) : ℝ) =
          ∑ m ∈ Finset.Icc 1 k, (((k + 1 - m : ℕ) : ℝ) + 1) :=
        Finset.sum_congr rfl fun m hm ↦ by
          rw [Finset.mem_Icc] at hm
          rw [show k + 1 + 1 - m = (k + 1 - m) + 1 by omega, Nat.cast_add, Nat.cast_one]
      rw [hterm, Finset.sum_add_distrib, Finset.sum_const, Nat.card_Icc,
        show ((k + 1 + 1 - (k + 1) : ℕ) : ℝ) = 1 by norm_num,
        show k + 1 - 1 = k by omega, nsmul_eq_mul, mul_one]; push_cast; linarith
  have hLpos : (0 : ℝ) < (L : ℝ) + 1 := by positivity
  rw [show ∑ m ∈ Finset.Icc 1 L, (1 - (m : ℝ) / (L + 1 : ℝ)) =
        (∑ m ∈ Finset.Icc 1 L, ((L + 1 - m : ℕ) : ℝ)) / ((L : ℝ) + 1) by
      rw [Finset.sum_div]; refine Finset.sum_congr rfl fun m hm ↦ ?_; rw [Finset.mem_Icc] at hm
      rw [Nat.cast_sub (by omega : m ≤ L + 1), Nat.cast_add, Nat.cast_one]; field_simp [hLpos.ne'],
    ← mul_div_assoc, haux L]; field_simp [hLpos.ne']

/-- **Fejér's one-sided power-sum inequality**: for a finite family `z : ι → ℂ` in the closed unit
disk with `z i₀ = 1` (`i₀ ∈ s`), the Fejér-weighted sum of `∑ i ∈ s, Re(z i ^ m)` is at least
`((L + 1) - s.card) / 2`. -/
theorem exists_fejer_re_powerSum_ge {ι : Type*} (s : Finset ι) (z : ι → ℂ)
    (hz : ∀ i ∈ s, ‖z i‖ ≤ 1) {i₀ : ι} (hi₀ : i₀ ∈ s) (hz₀ : z i₀ = 1) (L : ℕ) (_hL : 1 ≤ L) :
    (L + 1 : ℝ) - (s.card : ℝ) ≤
      2 * ∑ m ∈ Finset.Icc 1 L, (1 - (m : ℝ) / (L + 1 : ℝ)) * (∑ i ∈ s, ((z i) ^ m).re) := by
  classical
  rw [show 2 * ∑ m ∈ Finset.Icc 1 L, (1 - (m : ℝ) / (L + 1 : ℝ)) * (∑ i ∈ s, ((z i) ^ m).re) =
      ∑ i ∈ s, (2 * ∑ m ∈ Finset.Icc 1 L, (1 - (m : ℝ) / (L + 1 : ℝ)) * ((z i) ^ m).re) by
        rw [Finset.mul_sum]; simp_rw [Finset.mul_sum]; rw [Finset.sum_comm],
    ← Finset.add_sum_erase _ _ hi₀]
  have hi₀_val : 2 * ∑ m ∈ Finset.Icc 1 L,
      (1 - (m : ℝ) / (L + 1 : ℝ)) * ((z i₀) ^ m).re = (L : ℝ) := by
    simp only [hz₀, one_pow, Complex.one_re, mul_one, two_mul_sum_fejer_weights L]
  have herase : -((s.erase i₀).card : ℝ) ≤ ∑ i ∈ s.erase i₀,
      (2 * ∑ m ∈ Finset.Icc 1 L, (1 - (m : ℝ) / (L + 1 : ℝ)) * ((z i) ^ m).re) :=
    (by simp [Finset.sum_const, nsmul_eq_mul] :
      -((s.erase i₀).card : ℝ) = ∑ _i ∈ s.erase i₀, (-1 : ℝ)).trans_le <|
      Finset.sum_le_sum fun i hi ↦ by
        linarith [fejer_kernel_re_pow_nonneg (hz i (Finset.mem_of_mem_erase hi)) L]
  have hcard : ((s.erase i₀).card : ℝ) = (s.card : ℝ) - 1 := by
    rw [Finset.card_erase_of_mem hi₀, Nat.cast_sub (Finset.card_pos.mpr ⟨i₀, hi₀⟩), Nat.cast_one]
  linarith

/-- Pigeonhole form of Fejér's one-sided power-sum lemma: there exists `m ∈ [1, L]` with
`∑ i ∈ s, Re(z i ^ m) ≥ (L + 1 - s.card) / L`. -/
theorem exists_fejer_re_powerSum_ge_div {ι : Type*} (s : Finset ι) (z : ι → ℂ)
    (hz : ∀ i ∈ s, ‖z i‖ ≤ 1) {i₀ : ι} (hi₀ : i₀ ∈ s) (hz₀ : z i₀ = 1) (L : ℕ) (hL : 1 ≤ L) :
    ∃ m ∈ Finset.Icc 1 L,
      ((L + 1 : ℝ) - (s.card : ℝ)) / (L : ℝ) ≤ ∑ i ∈ s, ((z i) ^ m).re := by
  by_contra hcontra; push Not at hcontra
  have hLpos : (0 : ℝ) < (L : ℝ) := by positivity
  have hL1pos : (0 : ℝ) < (L : ℝ) + 1 := by positivity
  have hstrict :
      2 * ∑ m ∈ Finset.Icc 1 L, (1 - (m : ℝ) / (L + 1 : ℝ)) * (∑ i ∈ s, ((z i) ^ m).re) <
      2 * ∑ m ∈ Finset.Icc 1 L,
        (1 - (m : ℝ) / (L + 1 : ℝ)) * (((L + 1 : ℝ) - (s.card : ℝ)) / (L : ℝ)) :=
    mul_lt_mul_of_pos_left
      (Finset.sum_lt_sum_of_nonempty ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, hL⟩⟩ fun m hm ↦ by
        have hmle : (m : ℝ) ≤ (L : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hm).2
        have hwpos : 0 < 1 - (m : ℝ) / (L + 1 : ℝ) := by rw [sub_pos, div_lt_one hL1pos]; linarith
        exact mul_lt_mul_of_pos_left (hcontra m hm) hwpos) zero_lt_two
  rw [← Finset.sum_mul, ← mul_assoc, two_mul_sum_fejer_weights L,
    mul_div_cancel₀ _ hLpos.ne'] at hstrict
  exact (not_lt_of_ge (exists_fejer_re_powerSum_ge s z hz hi₀ hz₀ L hL)) hstrict

/-- Half-threshold pigeonhole corollary of Fejér's one-sided power-sum lemma: if `2 * s.card ≤ L`,
then there exists `m ∈ [1, L]` with `1 / 2 ≤ ∑ i ∈ s, Re(z i ^ m)`. -/
theorem exists_fejer_re_powerSum_ge_half {ι : Type*} (s : Finset ι) (z : ι → ℂ)
    (hz : ∀ i ∈ s, ‖z i‖ ≤ 1) {i₀ : ι} (hi₀ : i₀ ∈ s) (hz₀ : z i₀ = 1) (L : ℕ)
    (hL : 2 * s.card ≤ L) :
    ∃ m ∈ Finset.Icc 1 L, (1 / 2 : ℝ) ≤ ∑ i ∈ s, ((z i) ^ m).re := by
  have hcard_pos := Finset.card_pos.mpr ⟨i₀, hi₀⟩
  obtain ⟨m, hm, hge⟩ := exists_fejer_re_powerSum_ge_div s z hz hi₀ hz₀ L (by omega)
  refine ⟨m, hm, le_trans ?_ hge⟩
  have hLpos : (0 : ℝ) < (L : ℝ) := by exact_mod_cast (by omega : 0 < L)
  have h2s : 2 * (s.card : ℝ) ≤ (L : ℝ) := by exact_mod_cast hL
  rw [div_le_div_iff₀ zero_lt_two hLpos]; linarith

/-! ### Section 2: Turán's Second Main Theorem (Power-Sum Lemma) -/

private theorem half_shift_prod_ge (p : ℕ) :
    (1 / 2 : ℝ) * (3 / 4 : ℝ) ^ p * (p.factorial : ℝ) ≤
      ∏ i ∈ Finset.range p, ((i : ℝ) + 1 / 2) := by
  induction p with
  | zero => norm_num
  | succ k ih =>
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · norm_num
    · rw [Finset.prod_range_succ, Nat.factorial_succ, pow_succ, Nat.cast_mul]
      have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
      have hstep : (3 / 4 : ℝ) * ((k + 1 : ℕ) : ℝ) ≤ (k : ℝ) + 1 / 2 := by push_cast; linarith
      calc (1 / 2 : ℝ) * ((3 / 4 : ℝ) ^ k * (3 / 4 : ℝ)) * (((k + 1 : ℕ) : ℝ) * (k.factorial : ℝ))
          = ((1 / 2 : ℝ) * (3 / 4 : ℝ) ^ k * (k.factorial : ℝ)) *
              ((3 / 4 : ℝ) * ((k + 1 : ℕ) : ℝ)) := by ring
        _ ≤ _ := mul_le_mul ih hstep (by positivity) (Finset.prod_nonneg fun _ _ ↦ by positivity)

private theorem pow_div_exp_le_factorial (k : ℕ) :
    ((k : ℝ) / Real.exp 1) ^ k ≤ (k.factorial : ℝ) := by
  have hexp := Real.pow_div_factorial_le_exp (k : ℝ) (Nat.cast_nonneg k) k
  rw [div_pow, div_le_iff₀ (pow_pos (Real.exp_pos 1) k)]
  rw [div_le_iff₀ (Nat.cast_pos.mpr (Nat.factorial_pos k))] at hexp
  have hexp' : Real.exp (k : ℝ) = Real.exp 1 ^ k := by rw [← Real.exp_natCast_mul, mul_one]
  linarith [hexp' ▸ hexp]

private theorem orderEmbOfFin_add_le {S : Finset ℕ} {p : ℕ} (hcard : S.card = p)
    {i j : Fin p} (hij : i ≤ j) :
    S.orderEmbOfFin hcard i + (j.val - i.val) ≤ S.orderEmbOfFin hcard j := by
  have hstep : ∀ d : ℕ, ∀ (a b : Fin p), b.val = a.val + d →
      S.orderEmbOfFin hcard a + d ≤ S.orderEmbOfFin hcard b := fun d ↦ by
    induction d with
    | zero => intro a b hab; cases Fin.ext (by omega : a.val = b.val); simp
    | succ d ih =>
      intro a b hab; let c : Fin p := ⟨a.val + d, by omega⟩
      have h1 := ih a c rfl
      have h2 := (S.orderEmbOfFin hcard).strictMono (show c < b from Fin.mk_lt_mk.mpr (by omega))
      omega
  exact hstep (j.val - i.val) i j (by omega)

private theorem prod_grid_onesided_ge (S : Finset ℕ) {h : ℝ} (hh : 0 < h) (f : ℕ → ℝ)
    (hdir : (∀ i : Fin S.card, ((i.val : ℝ) + 1 / 2) * h ≤ f (S.orderEmbOfFin rfl i)) ∨
      (∀ i : Fin S.card,
        (((S.card - 1 - i.val : ℕ) : ℝ) + 1 / 2) * h ≤ f (S.orderEmbOfFin rfl i))) :
    (1 / 2 : ℝ) * (3 / 4 : ℝ) ^ S.card * (S.card.factorial : ℝ) * h ^ S.card ≤ ∏ t ∈ S, f t := by
  let p := S.card; let e := S.orderEmbOfFin (rfl : S.card = p)
  rw [show ∏ t ∈ S, f t = ∏ i : Fin p, f (e i) from
    (Finset.prod_bij (fun (i : Fin p) _ ↦ e i) (fun i _ ↦ Finset.orderEmbOfFin_mem S rfl i)
      (fun _ _ _ _ hij ↦ e.injective hij) (fun t ht ↦ by
        obtain ⟨i, hi⟩ := (Finset.range_orderEmbOfFin S rfl ▸ ht : t ∈ Set.range e)
        exact ⟨i, Finset.mem_univ i, hi⟩) (fun _ _ ↦ rfl)).symm]
  refine (mul_le_mul_of_nonneg_right (half_shift_prod_ge p) (pow_nonneg hh.le p)).trans ?_
  rcases hdir with hinc | hdec
  · rw [show (∏ j ∈ Finset.range p, ((j : ℝ) + 1 / 2)) * h ^ p =
        ∏ i : Fin p, (((i.val : ℝ) + 1 / 2) * h) by
      rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      congr 1; exact (Finset.prod_bij (fun (i : Fin p) _ ↦ i.val)
        (fun i _ ↦ Finset.mem_range.mpr i.isLt) (fun _ _ _ _ hij ↦ Fin.ext hij)
        (fun j hj ↦ ⟨⟨j, Finset.mem_range.mp hj⟩, Finset.mem_univ _, rfl⟩) (fun _ _ ↦ rfl)).symm]
    exact Finset.prod_le_prod₀ (fun _ _ ↦ by positivity) fun i _ ↦ hinc i
  · rw [show (∏ j ∈ Finset.range p, ((j : ℝ) + 1 / 2)) * h ^ p =
        ∏ i : Fin p, ((((p - 1 - i.val : ℕ) : ℝ) + 1 / 2) * h) by
      rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      congr 1; exact (Finset.prod_bij (fun (i : Fin p) _ ↦ p - 1 - i.val)
        (fun i _ ↦ Finset.mem_range.mpr (by omega)) (fun i _ j _ hij ↦ Fin.ext (by omega))
        (fun j hj ↦ ⟨⟨p - 1 - j, by rw [Finset.mem_range] at hj; omega⟩, Finset.mem_univ _,
          by dsimp only; rw [Finset.mem_range] at hj; omega⟩) (fun _ _ ↦ rfl)).symm]
    exact Finset.prod_le_prod₀ (fun _ _ ↦ by positivity) fun i _ ↦ hdec i

private theorem prod_dist_grid_ge {G : Finset ℕ} (hG7 : 7 ≤ G.card) {x₀ h a : ℝ} (hh : 0 < h)
    (hsep : ∀ t ∈ G, h / 2 ≤ |x₀ + ((t : ℝ) + 1 / 2) * h - a|) :
    ((3 / 10 : ℝ) * (G.card : ℝ) * h / Real.exp 1) ^ G.card ≤
      ∏ t ∈ G, |x₀ + ((t : ℝ) + 1 / 2) * h - a| := by
  classical
  let r : ℕ → ℝ := fun t ↦ x₀ + ((t : ℝ) + 1 / 2) * h
  let leftSet : Finset ℕ := G.filter (fun t ↦ r t < a)
  let rightSet : Finset ℕ := G.filter (fun t ↦ ¬ r t < a)
  have hpart :=
    (Finset.prod_filter_mul_prod_filter_not G (fun t ↦ r t < a) (fun t ↦ |r t - a|)).symm
  have hcard_add : leftSet.card + rightSet.card = G.card :=
    Finset.card_filter_add_card_filter_not (s := G) (p := fun t ↦ r t < a)
  have hL : (1 / 2 : ℝ) * (3 / 4 : ℝ) ^ leftSet.card * (leftSet.card.factorial : ℝ) *
      h ^ leftSet.card ≤ ∏ t ∈ leftSet, |r t - a| :=
    prod_grid_onesided_ge leftSet hh (fun t ↦ |r t - a|) (Or.inr fun i ↦ by
      have hi_bound := i.isLt; let last : Fin leftSet.card := ⟨leftSet.card - 1, by omega⟩
      have hlast_mem := Finset.orderEmbOfFin_mem leftSet rfl last
      have hlast_lt := (Finset.mem_filter.mp hlast_mem).2
      have hlast_sep : h / 2 ≤ a - r (leftSet.orderEmbOfFin rfl last) := by
        have hs := hsep _ (Finset.mem_filter.mp hlast_mem).1
        rwa [abs_of_neg (sub_neg.mpr hlast_lt), neg_sub] at hs
      have hi_lt := (Finset.mem_filter.mp (Finset.orderEmbOfFin_mem leftSet rfl i)).2
      rw [abs_of_neg (sub_neg.mpr hi_lt), neg_sub]
      have hmono : (leftSet.orderEmbOfFin rfl i : ℝ) + ((leftSet.card - 1 - i.val : ℕ) : ℝ) ≤
          (leftSet.orderEmbOfFin rfl last : ℝ) := by
        exact_mod_cast orderEmbOfFin_add_le (S := leftSet) rfl (Fin.mk_le_mk.mpr (by omega))
      dsimp only [r] at hlast_sep ⊢; nlinarith)
  have hR : (1 / 2 : ℝ) * (3 / 4 : ℝ) ^ rightSet.card * (rightSet.card.factorial : ℝ) *
      h ^ rightSet.card ≤ ∏ t ∈ rightSet, |r t - a| :=
    prod_grid_onesided_ge rightSet hh (fun t ↦ |r t - a|) (Or.inl fun i ↦ by
      have hi_bound := i.isLt; let first : Fin rightSet.card := ⟨0, by omega⟩
      have hfirst_mem := Finset.orderEmbOfFin_mem rightSet rfl first
      have hfirst_ge := not_lt.mp (Finset.mem_filter.mp hfirst_mem).2
      have hfirst_sep : h / 2 ≤ r (rightSet.orderEmbOfFin rfl first) - a := by
        have hs := hsep _ (Finset.mem_filter.mp hfirst_mem).1
        rwa [abs_of_nonneg (sub_nonneg.mpr hfirst_ge)] at hs
      have hi_ge := not_lt.mp (Finset.mem_filter.mp (Finset.orderEmbOfFin_mem rightSet rfl i)).2
      rw [abs_of_nonneg (sub_nonneg.mpr hi_ge)]
      have hmono_nat : rightSet.orderEmbOfFin rfl first + i.val ≤ rightSet.orderEmbOfFin rfl i := by
        simpa [first] using orderEmbOfFin_add_le (S := rightSet) rfl (i := first) (j := i)
          (Fin.mk_le_mk.mpr (Nat.zero_le i.val))
      have hmono : (rightSet.orderEmbOfFin rfl first : ℝ) + (i.val : ℝ) ≤
          (rightSet.orderEmbOfFin rfl i : ℝ) := by exact_mod_cast hmono_nat
      dsimp only [r] at hfirst_sep ⊢; nlinarith)
  have hchoose : (G.card.factorial : ℝ) ≤
      (2 : ℝ) ^ G.card * ((leftSet.card.factorial : ℝ) * (rightSet.card.factorial : ℝ)) := by
    have h1 := Nat.choose_mul_factorial_mul_factorial (show leftSet.card ≤ G.card by omega)
    rw [show G.card - leftSet.card = rightSet.card by omega] at h1
    have hle : G.card.choose leftSet.card ≤ 2 ^ G.card := by
      rw [← Nat.sum_range_choose G.card]
      exact Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_range.mpr (by omega))
    exact_mod_cast (show G.card.factorial = _ by linarith).trans_le (Nat.mul_le_mul_right _ hle)
  have hquarter : (4 / 5 : ℝ) ^ G.card ≤ 1 / 4 :=
    (pow_le_pow_of_le_one (by norm_num) (by norm_num) hG7).trans (by norm_num)
  have hmul := mul_le_mul hL hR (by positivity) (by positivity); rw [← hpart] at hmul
  have h38 : (3 / 8 : ℝ) ^ G.card * (2 : ℝ) ^ G.card = (3 / 4 : ℝ) ^ G.card := by
    rw [← mul_pow]; norm_num
  have hpow1 : (3 / 4 : ℝ) ^ leftSet.card * (3 / 4 : ℝ) ^ rightSet.card =
      (3 / 4 : ℝ) ^ G.card := by rw [← pow_add, hcard_add]
  have hpow2 : h ^ leftSet.card * h ^ rightSet.card = h ^ G.card := by rw [← pow_add, hcard_add]
  calc ((3 / 10 : ℝ) * (G.card : ℝ) * h / Real.exp 1) ^ G.card
      = (4 / 5 : ℝ) ^ G.card * (3 / 8 : ℝ) ^ G.card *
          ((G.card : ℝ) / Real.exp 1) ^ G.card * h ^ G.card := by
        rw [show (3 / 10 : ℝ) * (G.card : ℝ) * h / Real.exp 1 =
            (4 / 5 : ℝ) * (3 / 8 : ℝ) * ((G.card : ℝ) / Real.exp 1) * h by ring,
          mul_pow, mul_pow, mul_pow]
    _ ≤ (1 / 4 : ℝ) * (3 / 8 : ℝ) ^ G.card * (G.card.factorial : ℝ) * h ^ G.card := by
        have hfac := pow_div_exp_le_factorial G.card; gcongr
    _ ≤ (1 / 4 : ℝ) * (3 / 8 : ℝ) ^ G.card *
          ((2 : ℝ) ^ G.card * ((leftSet.card.factorial : ℝ) * (rightSet.card.factorial : ℝ))) *
          h ^ G.card := by gcongr
    _ = ((1 / 2 : ℝ) * (3 / 4 : ℝ) ^ leftSet.card * (leftSet.card.factorial : ℝ) *
            h ^ leftSet.card) *
          ((1 / 2 : ℝ) * (3 / 4 : ℝ) ^ rightSet.card * (rightSet.card.factorial : ℝ) *
            h ^ rightSet.card) := by
        rw [show (1 / 4 : ℝ) * (3 / 8 : ℝ) ^ G.card * ((2 : ℝ) ^ G.card *
              ((leftSet.card.factorial : ℝ) * (rightSet.card.factorial : ℝ))) * h ^ G.card =
            (1 / 4 : ℝ) * ((3 / 8 : ℝ) ^ G.card * (2 : ℝ) ^ G.card) *
              ((leftSet.card.factorial : ℝ) * (rightSet.card.factorial : ℝ)) * h ^ G.card by ring,
          h38, ← hpow1, ← hpow2]; ring
    _ ≤ ∏ t ∈ G, |r t - a| := hmul

private theorem exists_separating_radius {ι : Type*} (s : Finset ι) (hs : s.Nonempty)
    (a : ι → ℝ) {δ : ℝ} (hδ0 : 0 < δ) :
    ∃ R : ℝ, 1 - δ < R ∧ R < 1 ∧
      ((21 / 80 : ℝ) * δ / Real.exp 1) ^ s.card ≤ ∏ i ∈ s, |R - a i| := by
  classical
  let n := s.card; have hn : 1 ≤ n := Finset.card_pos.mpr hs
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  let h : ℝ := δ / (8 * (n : ℝ)); have hh : 0 < h := by positivity
  let r : ℕ → ℝ := fun t ↦ (1 - δ) + ((t : ℝ) + 1 / 2) * h
  let bad : Finset ℕ := (Finset.range (8 * n)).filter fun t ↦ ∃ i ∈ s, |r t - a i| < h / 2
  have hbad_le : bad.card ≤ n := by
    choose f hf_mem hf_lt using fun (t : ℕ) (ht : t ∈ bad) ↦ (Finset.mem_filter.mp ht).2
    let g : ℕ → ι := fun t ↦ if ht : t ∈ bad then f t ht else hs.choose
    refine Finset.card_le_card_of_injOn g (fun t ht ↦ by
        have ht' := Finset.mem_coe.mp ht
        simp only [g, ht', ↓reduceDIte, Finset.mem_coe]; exact hf_mem t ht')
      fun t₁ ht₁ t₂ ht₂ hg ↦ ?_
    have ht₁' := Finset.mem_coe.mp ht₁; have ht₂' := Finset.mem_coe.mp ht₂
    simp only [g, ht₁', ht₂', ↓reduceDIte] at hg
    have h1 := hf_lt t₁ ht₁'; have h2 := hf_lt t₂ ht₂'; rw [hg] at h1
    have hlt1 : |(t₁ : ℝ) - (t₂ : ℝ)| < 1 := by
      have hdiff : |(t₁ : ℝ) - (t₂ : ℝ)| * h < h := by
        rw [show |(t₁ : ℝ) - (t₂ : ℝ)| * h = |r t₁ - r t₂| by
            rw [show r t₁ - r t₂ = ((t₁ : ℝ) - (t₂ : ℝ)) * h by dsimp only [r]; ring,
              abs_mul, abs_of_pos hh],
          show r t₁ - r t₂ = (r t₁ - a (f t₂ ht₂')) - (r t₂ - a (f t₂ ht₂')) by ring]
        linarith [abs_sub (r t₁ - a (f t₂ ht₂')) (r t₂ - a (f t₂ ht₂'))]
      nlinarith
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have : (t₁ : ℝ) + 1 ≤ (t₂ : ℝ) := by exact_mod_cast (show t₁ + 1 ≤ t₂ by omega)
      rw [abs_of_neg (by linarith)] at hlt1; linarith
    · have : (t₂ : ℝ) + 1 ≤ (t₁ : ℝ) := by exact_mod_cast (show t₂ + 1 ≤ t₁ by omega)
      rw [abs_of_pos (by linarith)] at hlt1; linarith
  let G : Finset ℕ := (Finset.range (8 * n)) \ bad
  have hG_card : 7 * n ≤ G.card := by
    have hsub : bad ⊆ Finset.range (8 * n) := Finset.filter_subset _ _
    have hsdiff := Finset.card_sdiff_add_card_eq_card hsub
    rw [Finset.card_range] at hsdiff; change G.card + bad.card = 8 * n at hsdiff; omega
  have hsep : ∀ i ∈ s, ∀ t ∈ G, h / 2 ≤ |r t - a i| := fun i hi t ht ↦ by
    by_contra hlt; push Not at hlt
    exact (Finset.mem_sdiff.mp ht).2
      (Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp ht).1, i, hi, hlt⟩)
  have hdouble : (((21 / 80 : ℝ) * δ / Real.exp 1) ^ s.card) ^ G.card ≤
      ∏ t ∈ G, ∏ i ∈ s, |r t - a i| := by
    rw [Finset.prod_comm, show (((21 / 80 : ℝ) * δ / Real.exp 1) ^ s.card) ^ G.card =
        ∏ _i ∈ s, ((21 / 80 : ℝ) * δ / Real.exp 1) ^ G.card by
          rw [Finset.prod_const, ← pow_mul, ← pow_mul, mul_comm s.card G.card]]
    refine Finset.prod_le_prod₀ (fun _ _ ↦ by positivity) fun i hi ↦ ?_
    have hGh : (7 / 8 : ℝ) * δ ≤ (G.card : ℝ) * h := by
      have hG_ge : 7 * (n : ℝ) ≤ (G.card : ℝ) := by exact_mod_cast hG_card
      dsimp only [h]
      have h78 : (7 * (n : ℝ)) * (δ / (8 * (n : ℝ))) = (7 / 8 : ℝ) * δ := by
        field_simp [hn_pos.ne']
      nlinarith [mul_le_mul_of_nonneg_right hG_ge hh.le]
    exact (pow_le_pow_left₀ (by positivity)
      (div_le_div_of_nonneg_right (by linarith) (Real.exp_pos 1).le) G.card).trans
      (prod_dist_grid_ge (by omega : 7 ≤ G.card) hh (hsep i hi))
  have hex : ∃ t ∈ G, ((21 / 80 : ℝ) * δ / Real.exp 1) ^ s.card ≤ ∏ i ∈ s, |r t - a i| := by
    by_contra hcontra; push Not at hcontra
    have hlt := Finset.prod_lt_prod_of_nonempty₀
      (fun t ht ↦ Finset.prod_pos fun i hi ↦ lt_of_lt_of_le (by positivity) (hsep i hi t ht))
      hcontra (Finset.card_pos.mp (by omega))
    rw [Finset.prod_const] at hlt; exact (not_lt_of_ge hdouble) hlt
  obtain ⟨t, htG, hprod⟩ := hex
  have ht_le : (t : ℝ) + 1 / 2 < 8 * (n : ℝ) := by
    have h1 : (t : ℝ) + 1 ≤ 8 * (n : ℝ) := by
      exact_mod_cast (Finset.mem_range.mp (Finset.mem_sdiff.mp htG).1)
    linarith
  refine ⟨r t, ?_, ?_, hprod⟩
  · dsimp only [r]
    linarith [show 0 < ((t : ℝ) + 1 / 2) * h by positivity]
  · dsimp only [r, h]
    linarith [show ((t : ℝ) + 1 / 2) * (δ / (8 * (n : ℝ))) < δ by
      rw [mul_div_assoc', div_lt_iff₀ (by positivity)]; nlinarith]

private theorem sum_norm_coeff_prod_X_sub_le {ι : Type*} (t : Finset ι) (z : ι → ℂ)
    (hz : ∀ i ∈ t, ‖z i‖ ≤ 1) :
    ∑ d ∈ Finset.range (t.card + 1), ‖(∏ i ∈ t, (X - C (z i))).coeff d‖ ≤ (2 : ℝ) ^ t.card := by
  classical
  induction t using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    let P : ℂ[X] := ∏ i ∈ s, (X - C (z i))
    have hdegP : P.natDegree ≤ s.card := (Polynomial.natDegree_prod_le _ _).trans (by simp)
    rw [Finset.prod_insert ha, Finset.card_insert_of_notMem ha, pow_succ']
    have hcoeff (d : ℕ) : ((X - C (z a)) * P).coeff d =
        (if 1 ≤ d then P.coeff (d - 1) else 0) - z a * P.coeff d := by
      rw [sub_mul, Polynomial.coeff_sub, Polynomial.coeff_C_mul]
      cases d with | zero => simp | succ k => simp [Polynomial.coeff_X_mul]
    have hle : ∑ d ∈ Finset.range (s.card + 2), ‖((X - C (z a)) * P).coeff d‖ ≤
        (∑ d ∈ Finset.range (s.card + 2), ‖if 1 ≤ d then P.coeff (d - 1) else 0‖) +
          (∑ d ∈ Finset.range (s.card + 2), ‖z a * P.coeff d‖) := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_le_sum fun d _ ↦ by rw [hcoeff d]; exact norm_sub_le _ _
    have hsum1 : ∑ d ∈ Finset.range (s.card + 2), ‖if 1 ≤ d then P.coeff (d - 1) else 0‖ =
        ∑ d ∈ Finset.range (s.card + 1), ‖P.coeff d‖ := by rw [Finset.sum_range_succ']; simp
    have hsum2 : ∑ d ∈ Finset.range (s.card + 2), ‖z a * P.coeff d‖ ≤
        ∑ d ∈ Finset.range (s.card + 1), ‖P.coeff d‖ := by
      rw [Finset.sum_range_succ,
        Polynomial.coeff_eq_zero_of_natDegree_lt (by omega : P.natDegree < s.card + 1),
        mul_zero, norm_zero, add_zero]
      have hza := hz a (Finset.mem_insert_self a s)
      exact Finset.sum_le_sum fun d _ ↦ by
        rw [norm_mul]; exact mul_le_of_le_one_left (norm_nonneg _) hza
    linarith [ih fun i hi ↦ hz i (Finset.mem_insert_of_mem hi)]

private theorem sum_norm_coeff_mul_le (B Q : ℂ[X]) {a b n : ℕ}
    (hb : 0 < b) (hB : B.natDegree ≤ a) (hQ : Q.natDegree ≤ b - 1) :
    ∑ d ∈ Finset.range n, ‖(B * Q).coeff d‖ ≤
      (∑ i ∈ Finset.range (a + 1), ‖B.coeff i‖) * (∑ j ∈ Finset.range b, ‖Q.coeff j‖) := by
  rw [Finset.sum_mul_sum]
  have hstep (d : ℕ) : ‖(B * Q).coeff d‖ ≤
      ∑ i ∈ Finset.range (a + 1), ∑ j ∈ Finset.range b,
        if i + j = d then ‖B.coeff i‖ * ‖Q.coeff j‖ else 0 := by
    rw [Polynomial.coeff_mul]; refine (norm_sum_le _ _).trans ?_
    have hrew : ∑ x ∈ Finset.antidiagonal d, ‖B.coeff x.1 * Q.coeff x.2‖ =
        ∑ x ∈ (Finset.antidiagonal d).filter
          (fun x ↦ x.1 ∈ Finset.range (a + 1) ∧ x.2 ∈ Finset.range b),
          ‖B.coeff x.1‖ * ‖Q.coeff x.2‖ := by
      rw [Finset.sum_filter]; refine Finset.sum_congr rfl fun x _ ↦ ?_
      split_ifs with hx
      · exact norm_mul _ _
      · rw [not_and_or, Finset.mem_range, Finset.mem_range, not_lt, not_lt] at hx
        rcases hx with h1 | h2
        · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega : B.natDegree < x.1),
            zero_mul, norm_zero]
        · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega : Q.natDegree < x.2),
            mul_zero, norm_zero]
    rw [hrew, ← Finset.sum_product', ← Finset.sum_filter]
    exact Finset.sum_le_sum_of_subset_of_nonneg (fun x hx ↦ by
        rw [Finset.mem_filter, Finset.mem_antidiagonal] at hx
        exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr hx.2, hx.1⟩) (fun _ _ _ ↦ by positivity)
  calc ∑ d ∈ Finset.range n, ‖(B * Q).coeff d‖
      ≤ ∑ d ∈ Finset.range n, ∑ i ∈ Finset.range (a + 1), ∑ j ∈ Finset.range b,
          if i + j = d then ‖B.coeff i‖ * ‖Q.coeff j‖ else 0 := Finset.sum_le_sum fun d _ ↦ hstep d
    _ = ∑ i ∈ Finset.range (a + 1), ∑ j ∈ Finset.range b,
          ∑ d ∈ Finset.range n, if i + j = d then ‖B.coeff i‖ * ‖Q.coeff j‖ else 0 := by
        rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
    _ ≤ _ := Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ by
        rw [Finset.sum_ite_eq]; split_ifs
        · exact le_rfl
        · positivity

private theorem poly_sub_eval_factor (A : ℂ[X]) {r : ℕ} (hdeg : A.natDegree ≤ r) (ζ w : ℂ) :
    (ζ - w) * ∑ j ∈ Finset.range r,
      (∑ d ∈ Finset.Ico (j + 1) (r + 1), A.coeff d * ζ ^ (d - 1 - j)) * w ^ j =
      A.eval ζ - A.eval w := by
  have heval (x : ℂ) : A.eval x = ∑ d ∈ Finset.range (r + 1), A.coeff d * x ^ d :=
    Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le hdeg) x
  rw [heval ζ, heval w, ← Finset.sum_sub_distrib, Finset.mul_sum]
  have hrew : ∑ j ∈ Finset.range r,
      (ζ - w) * ((∑ d ∈ Finset.Ico (j + 1) (r + 1), A.coeff d * ζ ^ (d - 1 - j)) * w ^ j) =
      ∑ j ∈ Finset.range r, ∑ d ∈ Finset.range (r + 1),
        if j < d then A.coeff d * ((ζ - w) * (ζ ^ (d - 1 - j) * w ^ j)) else 0 :=
    Finset.sum_congr rfl fun j _ ↦ by
      rw [Finset.sum_mul, Finset.mul_sum, ← Finset.sum_filter,
        show (Finset.range (r + 1)).filter (fun d ↦ j < d) = Finset.Ico (j + 1) (r + 1) by
          ext d; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico]; omega]
      exact Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [hrew, Finset.sum_comm]; refine Finset.sum_congr rfl fun d hd ↦ ?_
  rw [Finset.mem_range] at hd
  rw [← Finset.sum_filter,
    show (Finset.range r).filter (fun j ↦ j < d) = Finset.range d by
      ext j; simp only [Finset.mem_filter, Finset.mem_range]; omega,
    ← Finset.mul_sum, ← Finset.mul_sum,
    show ∑ j ∈ Finset.range d, ζ ^ (d - 1 - j) * w ^ j =
        ∑ i ∈ Finset.range d, ζ ^ i * w ^ (d - 1 - i) from Finset.sum_bij (fun j _ ↦ d - 1 - j)
      (fun j hj ↦ Finset.mem_range.mpr (by rw [Finset.mem_range] at hj; omega))
      (fun j₁ hj₁ j₂ hj₂ hij ↦ by rw [Finset.mem_range] at hj₁ hj₂; omega)
      (fun i hi ↦ ⟨d - 1 - i, Finset.mem_range.mpr (by rw [Finset.mem_range] at hi; omega),
        by rw [Finset.mem_range] at hi; omega⟩)
      (fun j hj ↦ by rw [Finset.mem_range] at hj; rw [show d - 1 - (d - 1 - j) = j by omega]),
    mul_comm (ζ - w), geom_sum₂_mul]; ring

private theorem circleIntegral_inv_change {R : ℝ} (hR : 0 < R) (g : ℂ → ℂ) :
    (∮ ζ in C(0, R), g ζ) = ∮ u in C(0, R⁻¹), u⁻¹ ^ 2 * g u⁻¹ := by
  simp only [circleIntegral, deriv_circleMap, smul_eq_mul]
  have hsub := intervalIntegral.integral_comp_sub_left
    (f := fun θ ↦ circleMap 0 R θ * I * g (circleMap 0 R θ)) (2 * π) (a := 0) (b := 2 * π)
  simp only [sub_zero, sub_self] at hsub; rw [← hsub]
  refine intervalIntegral.integral_congr fun θ _ ↦ ?_
  have hmap : circleMap 0 R (2 * π - θ) = (circleMap 0 R⁻¹ θ)⁻¹ := by
    simp only [circleMap, zero_add, Complex.ofReal_inv, mul_inv, inv_inv, ← Complex.exp_neg]
    congr 1; rw [show ((2 * π - θ : ℝ) : ℂ) * I = -(↑θ * I) + 2 * π * I by push_cast; ring,
      Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]
  rw [hmap]; field_simp [circleMap_ne_center (inv_ne_zero hR.ne')]

private theorem turan_exterior_cauchy_eval {ι : Type*} (sIn : Finset ι) (z : ι → ℂ) (m : ℕ)
    {R : ℝ} (hR : 0 < R) (hIn : ∀ j ∈ sIn, ‖z j‖ < R) {w : ℂ} (hw : R < ‖w‖) :
    -((2 * π * I : ℂ)⁻¹ •
      ∮ ζ in C(0, R), ((ζ - w) * (ζ ^ (m + 1) * ∏ j ∈ sIn, (ζ - z j)))⁻¹) =
      (w ^ (m + 1) * ∏ j ∈ sIn, (w - z j))⁻¹ := by
  have hw0 : w ≠ 0 := fun h0 ↦ by rw [h0, norm_zero] at hw; linarith
  rw [circleIntegral_inv_change hR]
  let h : ℂ → ℂ := fun u ↦ (-w⁻¹) * (u ^ (m + sIn.card) / ∏ j ∈ sIn, (1 - z j * u))
  have hden_ne : ∀ u ∈ Metric.closedBall (0 : ℂ) R⁻¹, (∏ j ∈ sIn, (1 - z j * u)) ≠ 0 := by
    intro u hu; rw [Finset.prod_ne_zero_iff]; intro j hj h0
    rw [Metric.mem_closedBall, dist_zero_right] at hu
    have hlt : ‖z j * u‖ < 1 := by
      rw [norm_mul]
      calc ‖z j‖ * ‖u‖ ≤ ‖z j‖ * R⁻¹ := mul_le_mul_of_nonneg_left hu (norm_nonneg _)
        _ < R * R⁻¹ := mul_lt_mul_of_pos_right (hIn j hj) (inv_pos.mpr hR)
        _ = 1 := mul_inv_cancel₀ hR.ne'
    rw [(sub_eq_zero.mp h0).symm, norm_one] at hlt; exact lt_irrefl 1 hlt
  have hdiff : DifferentiableOn ℂ h (Metric.closedBall (0 : ℂ) R⁻¹) := fun u hu ↦ by
    have hp : DifferentiableAt ℂ (fun u ↦ ∏ j ∈ sIn, (1 - z j * u)) u := by fun_prop
    exact ((differentiableAt_const (-w⁻¹)).mul
      ((differentiableAt_id.pow (m + sIn.card)).div hp (hden_ne u hu))).differentiableWithinAt
  have hcongr : Set.EqOn
      (fun u ↦ u⁻¹ ^ 2 * ((u⁻¹ - w) * (u⁻¹ ^ (m + 1) * ∏ j ∈ sIn, (u⁻¹ - z j)))⁻¹)
      (fun u ↦ (u - w⁻¹)⁻¹ • h u) (Metric.sphere (0 : ℂ) R⁻¹) := fun u hu ↦ by
    have hu_cl := Metric.sphere_subset_closedBall hu
    rw [Metric.mem_sphere, dist_zero_right] at hu
    have hu0 : u ≠ 0 := fun h0 ↦ by rw [h0, norm_zero] at hu; exact (inv_pos.mpr hR).ne' hu.symm
    have hprod_eq : ∏ j ∈ sIn, (u⁻¹ - z j) = u⁻¹ ^ sIn.card * ∏ j ∈ sIn, (1 - z j * u) := by
      rw [← Finset.prod_const, ← Finset.prod_mul_distrib]
      exact Finset.prod_congr rfl fun j _ ↦ by field_simp [hu0]
    have hsub_ne : u - w⁻¹ ≠ 0 := fun h0 ↦ by
      rw [sub_eq_zero.mp h0, norm_inv] at hu; linarith [inv_strictAnti₀ hR hw]
    simp only [smul_eq_mul, h]
    rw [hprod_eq, pow_add u m sIn.card,
      show u⁻¹ - w = (-w) * u⁻¹ * (u - w⁻¹) by field_simp [hu0, hw0]; ring]
    simp only [inv_pow]; rw [pow_succ u m]; field_simp [hu0, hw0, hden_ne u hu_cl, hsub_ne]
  rw [circleIntegral.integral_congr (inv_nonneg.mpr hR.le) hcongr]
  have hmem : w⁻¹ ∈ Metric.ball (0 : ℂ) R⁻¹ := by
    rw [Metric.mem_ball, dist_zero_right, norm_inv]; exact inv_strictAnti₀ hR hw
  have hcl := (hdiff.mono closure_ball_subset_closedBall).diffContOnCl
  rw [hcl.two_pi_i_inv_smul_circleIntegral_sub_inv_smul hmem]; dsimp only [h]
  have hprod_w : ∏ j ∈ sIn, (1 - z j * w⁻¹) = w⁻¹ ^ sIn.card * ∏ j ∈ sIn, (w - z j) := by
    rw [← Finset.prod_const, ← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun j _ ↦ by field_simp [hw0]
  have hden_w : (∏ j ∈ sIn, (w - z j)) ≠ 0 := by
    rw [Finset.prod_ne_zero_iff]; exact fun j hj h0 ↦ by linarith [sub_eq_zero.mp h0 ▸ hIn j hj]
  rw [hprod_w, pow_add]; simp only [inv_pow]; rw [pow_succ w m]; field_simp [hw0, hden_w]

/-- **Turán's Second Main Theorem (Power-Sum Lemma)**: for any nonempty finite family `z : ι → ℂ`
containing an element with `‖z i₀‖ ≥ 1` and any integer `m : ℕ`, there exists
`k ∈ [m + 1, m + s.card]` such that
`(s.card / (24 * e * (m + s.card))) ^ s.card ≤ ‖∑ i ∈ s, z i ^ k‖`. -/
theorem exists_turan_powerSum_ge {ι : Type*} (s : Finset ι) (hs : s.Nonempty) (z : ι → ℂ)
    {i₀ : ι} (hi₀ : i₀ ∈ s) (hz₀ : 1 ≤ ‖z i₀‖) (m : ℕ) :
    ∃ k ∈ Finset.Icc (m + 1) (m + s.card),
      ((s.card : ℝ) / (24 * Real.exp 1 * ((m : ℝ) + (s.card : ℝ)))) ^ s.card ≤
        ‖∑ i ∈ s, z i ^ k‖ := by
  classical
  obtain ⟨iMax, hiMax_mem, hiMax_ge⟩ := Finset.exists_max_image s (fun i ↦ ‖z i‖) hs
  let M : ℝ := ‖z iMax‖; have hM1 : 1 ≤ M := hz₀.trans (hiMax_ge i₀ hi₀)
  have hMpos : 0 < M := lt_of_lt_of_le zero_lt_one hM1
  let w : ι → ℂ := fun i ↦ z i / (M : ℂ)
  have hw_le (i : ι) (hi : i ∈ s) : ‖w i‖ ≤ 1 := by
    simp only [w, norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hMpos]
    exact (div_le_one hMpos).mpr (hiMax_ge i hi)
  have hw_max : ‖w iMax‖ = 1 := by
    simp only [w, norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hMpos]
    exact div_self hMpos.ne'
  suffices hnorm : ∃ k ∈ Finset.Icc (m + 1) (m + s.card),
      ((s.card : ℝ) / (24 * Real.exp 1 * ((m : ℝ) + (s.card : ℝ)))) ^ s.card ≤
        ‖∑ i ∈ s, w i ^ k‖ by
    obtain ⟨k, hk, hle⟩ := hnorm; refine ⟨k, hk, hle.trans ?_⟩
    rw [show (∑ i ∈ s, w i ^ k) = (∑ i ∈ s, z i ^ k) / (M : ℂ) ^ k by
        simp only [w, div_pow, Finset.sum_div],
      norm_div, norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hMpos]
    exact div_le_self (norm_nonneg _) (one_le_pow₀ hM1)
  let n : ℕ := s.card
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Finset.card_pos.mpr hs)
  have hmn_pos : (0 : ℝ) < (m : ℝ) + (n : ℝ) := by positivity
  let δ : ℝ := (n : ℝ) / ((m : ℝ) + (n : ℝ)); have hδ0 : 0 < δ := div_pos hn_pos hmn_pos
  have hδ1 : δ ≤ 1 := (div_le_one hmn_pos).mpr (by linarith)
  obtain ⟨R, hR_gt, hR_lt, hR_prod⟩ := exists_separating_radius s hs (fun i ↦ ‖w i‖) hδ0
  have hR0 : 0 < R := by linarith
  have hR_ne (i : ι) (hi : i ∈ s) : ‖w i‖ ≠ R := fun heq ↦ by
    have h0 : ∏ j ∈ s, |R - ‖w j‖| = 0 := Finset.prod_eq_zero hi (by rw [heq, sub_self, abs_zero])
    have hpos : 0 < ((21 / 80 : ℝ) * δ / Real.exp 1) ^ n := by positivity
    linarith
  let sOut := s.filter (fun i ↦ R < ‖w i‖); let sIn := s.filter (fun i ↦ ¬ R < ‖w i‖)
  let r : ℕ := sOut.card
  have hr_pos : 0 < r := Finset.card_pos.mpr
    ⟨iMax, Finset.mem_filter.mpr ⟨hiMax_mem, by rw [hw_max]; exact hR_lt⟩⟩
  have hcard_split : r + sIn.card = n :=
    Finset.card_filter_add_card_filter_not (s := s) (p := fun i ↦ R < ‖w i‖)
  have hIn_lt : ∀ j ∈ sIn, ‖w j‖ < R := fun j hj ↦ by
    rcases Finset.mem_filter.mp hj with ⟨hjs, hnot⟩
    exact lt_of_le_of_ne (not_lt.mp hnot) (hR_ne j hjs)
  let A : ℂ[X] := ∏ i ∈ sOut, (X - C (w i)); let B : ℂ[X] := ∏ j ∈ sIn, (X - C (w j))
  let F : ℂ[X] := X ^ (m + 1) * B
  have hdegA : A.natDegree ≤ r := (Polynomial.natDegree_prod_le _ _).trans (by simp [r])
  have hdegB : B.natDegree ≤ sIn.card := (Polynomial.natDegree_prod_le _ _).trans (by simp)
  have hFA_eval (ζ : ℂ) : F.eval ζ * A.eval ζ = ζ ^ (m + 1) * ∏ i ∈ s, (ζ - w i) := by
    have hps : (∏ j ∈ sIn, (ζ - w j)) * (∏ i ∈ sOut, (ζ - w i)) = ∏ i ∈ s, (ζ - w i) := by
      rw [mul_comm]
      exact Finset.prod_filter_mul_prod_filter_not s (fun i ↦ R < ‖w i‖) (fun i ↦ ζ - w i)
    simp only [F, A, B, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X,
      Polynomial.eval_prod, Polynomial.eval_sub, Polynomial.eval_C, mul_assoc, hps]
  have hFA_norm (ζ : ℂ) (hζ : ζ ∈ Metric.sphere (0 : ℂ) R) :
      R ^ (m + 1) * ((21 / 80 : ℝ) * δ / Real.exp 1) ^ n ≤ ‖F.eval ζ * A.eval ζ‖ := by
    rw [Metric.mem_sphere, dist_zero_right] at hζ
    rw [hFA_eval ζ, norm_mul, norm_pow, hζ, norm_prod]
    exact mul_le_mul_of_nonneg_left (hR_prod.trans <| Finset.prod_le_prod₀
      (fun _ _ ↦ abs_nonneg _) fun i _ ↦ by rw [← hζ]; exact abs_norm_sub_norm_le ζ (w i))
      (pow_nonneg hR0.le _)
  have hFA_ne (ζ : ℂ) (hζ : ζ ∈ Metric.sphere (0 : ℂ) R) : F.eval ζ * A.eval ζ ≠ 0 := fun h0 ↦ by
    have hle := hFA_norm ζ hζ; rw [h0, norm_zero] at hle
    have hpos : 0 < R ^ (m + 1) * ((21 / 80 : ℝ) * δ / Real.exp 1) ^ n := by positivity
    linarith
  let numj : ℕ → ℂ → ℂ := fun j ζ ↦ ∑ d ∈ Finset.Ico (j + 1) (r + 1), A.coeff d * ζ ^ (d - 1 - j)
  let q : ℕ → ℂ := fun j ↦
    -((2 * π * I : ℂ)⁻¹ • ∮ ζ in C(0, R), numj j ζ / (F.eval ζ * A.eval ζ))
  let Q : ℂ[X] := ∑ j ∈ Finset.range r, C (q j) * X ^ j; let P : ℂ[X] := F * Q
  have hcont_j (j : ℕ) : ContinuousOn (fun ζ ↦ numj j ζ / (F.eval ζ * A.eval ζ))
      (Metric.sphere (0 : ℂ) R) := by
    rw [show (fun ζ ↦ numj j ζ / (F.eval ζ * A.eval ζ)) =
        (fun ζ ↦ numj j ζ / (ζ ^ (m + 1) * ∏ i ∈ s, (ζ - w i))) by funext ζ; rw [hFA_eval ζ]]
    exact ContinuousOn.div (by fun_prop) (by fun_prop) fun ζ hζ ↦ by
      rw [← hFA_eval ζ]; exact hFA_ne ζ hζ
  have hP_sIn (j : ι) (hj : j ∈ sIn) : P.eval (w j) = 0 := by
    simp only [P, F, B, Polynomial.eval_mul, Polynomial.eval_prod, Polynomial.eval_sub,
      Polynomial.eval_X, Polynomial.eval_C]
    rw [Finset.prod_eq_zero hj (sub_self (w j)), mul_zero, zero_mul]
  have hP_sOut (i : ι) (hi : i ∈ sOut) : P.eval (w i) = 1 := by
    have hwi_gt : R < ‖w i‖ := (Finset.mem_filter.mp hi).2
    have hA_zero : A.eval (w i) = 0 := by
      simp only [A, Polynomial.eval_prod, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]
      exact Finset.prod_eq_zero hi (sub_self (w i))
    have hF_ev (ζ : ℂ) : F.eval ζ = ζ ^ (m + 1) * ∏ j ∈ sIn, (ζ - w j) := by
      simp only [F, B, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X,
        Polynomial.eval_prod, Polynomial.eval_sub, Polynomial.eval_C]
    have hQ_eval : Q.eval (w i) =
        -((2 * π * I : ℂ)⁻¹ •
          ∮ ζ in C(0, R), ((ζ - w i) * (ζ ^ (m + 1) * ∏ j ∈ sIn, (ζ - w j)))⁻¹) := by
      have hevQ : Q.eval (w i) = ∑ j ∈ Finset.range r, q j * w i ^ j := by
        change (Polynomial.evalRingHom (w i)) Q = _
        simp only [Q, map_sum, map_mul, map_pow, Polynomial.coe_evalRingHom,
          Polynomial.eval_C, Polynomial.eval_X]
      have hint : ∀ j ∈ Finset.range r,
          CircleIntegrable (fun ζ ↦ numj j ζ * w i ^ j / (F.eval ζ * A.eval ζ)) 0 R :=
        fun j _ ↦ ContinuousOn.circleIntegrable hR0.le <| by
          rw [show (fun ζ ↦ numj j ζ * w i ^ j / (F.eval ζ * A.eval ζ)) =
              (fun ζ ↦ (numj j ζ / (F.eval ζ * A.eval ζ)) * w i ^ j) by funext ζ; ring]
          exact (hcont_j j).mul continuousOn_const
      rw [hevQ, show ∑ j ∈ Finset.range r, q j * w i ^ j =
          -((2 * π * I : ℂ)⁻¹ •
            ∮ ζ in C(0, R), ∑ j ∈ Finset.range r, numj j ζ * w i ^ j / (F.eval ζ * A.eval ζ)) by
          rw [circleIntegral.integral_fun_sum hint, Finset.smul_sum, ← Finset.sum_neg_distrib]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          have hmc : (∮ ζ in C(0, R), numj j ζ * w i ^ j / (F.eval ζ * A.eval ζ)) =
              (∮ ζ in C(0, R), numj j ζ / (F.eval ζ * A.eval ζ)) * w i ^ j := by
            rw [show (fun ζ ↦ numj j ζ * w i ^ j / (F.eval ζ * A.eval ζ)) =
                (fun ζ ↦ (numj j ζ / (F.eval ζ * A.eval ζ)) • w i ^ j) by
                  funext ζ; rw [smul_eq_mul]; ring,
              circleIntegral.integral_smul_const, smul_eq_mul]
          simp only [q, hmc, smul_eq_mul]; ring]
      congr 2; refine circleIntegral.integral_congr hR0.le fun ζ hζ ↦ ?_
      rw [← Finset.sum_div]
      have hfac := poly_sub_eval_factor A hdegA ζ (w i); rw [hA_zero, sub_zero] at hfac
      have hζ_ne : ζ - w i ≠ 0 := fun h0 ↦ by
        rw [Metric.mem_sphere, dist_zero_right, sub_eq_zero.mp h0] at hζ; linarith
      have hnum_eq : ∑ j ∈ Finset.range r, numj j ζ * w i ^ j = A.eval ζ / (ζ - w i) := by
        rw [eq_div_iff hζ_ne, mul_comm]; exact hfac
      rw [hnum_eq, ← hF_ev ζ]
      field_simp [hζ_ne, right_ne_zero_of_mul (hFA_ne ζ hζ), left_ne_zero_of_mul (hFA_ne ζ hζ)]
    rw [Polynomial.eval_mul, hQ_eval, turan_exterior_cauchy_eval sIn w m hR0 hIn_lt hwi_gt,
      ← hF_ev (w i)]
    refine mul_inv_cancel₀ ?_; rw [hF_ev (w i)]
    refine mul_ne_zero (pow_ne_zero _ fun h0 ↦ by rw [h0, norm_zero] at hwi_gt; linarith) ?_
    rw [Finset.prod_ne_zero_iff]; exact fun j hj h0 ↦ by linarith [sub_eq_zero.mp h0 ▸ hIn_lt j hj]
  have hdegQ : Q.natDegree ≤ r - 1 := (Polynomial.natDegree_sum_le _ _).trans <| by
    rw [Finset.fold_max_le]
    exact ⟨Nat.zero_le _, fun j hj ↦
      (Polynomial.natDegree_C_mul_X_pow_le (q j) j).trans (by rw [Finset.mem_range] at hj; omega)⟩
  have hdegBQ : (B * Q).natDegree ≤ n - 1 := Polynomial.natDegree_mul_le.trans (by omega)
  have hPeq : P = X ^ (m + 1) * (B * Q) := by dsimp only [P, F]; ring
  have hP_eval_sum (x : ℂ) : P.eval x = ∑ k ∈ Finset.Icc (m + 1) (m + n), P.coeff k * x ^ k := by
    rw [hPeq, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X,
      Polynomial.eval_eq_sum_range' (show (B * Q).natDegree < n by omega), Finset.mul_sum]
    exact Finset.sum_bij (fun d _ ↦ d + (m + 1))
      (fun d hd ↦ Finset.mem_Icc.mpr ⟨by omega, by rw [Finset.mem_range] at hd; omega⟩)
      (fun _ _ _ _ h ↦ by omega)
      (fun k hk ↦ ⟨k - (m + 1), Finset.mem_range.mpr (by rw [Finset.mem_Icc] at hk; omega),
        by rw [Finset.mem_Icc] at hk; omega⟩)
      (fun d _ ↦ by rw [Polynomial.coeff_X_pow_mul, pow_add]; ring)
  have hsum_id : ∑ k ∈ Finset.Icc (m + 1) (m + n), P.coeff k * (∑ i ∈ s, w i ^ k) = (r : ℂ) := by
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm, Finset.sum_congr rfl fun i _ ↦ (hP_eval_sum (w i)).symm,
      ← Finset.sum_filter_add_sum_filter_not s (fun i ↦ R < ‖w i‖) (fun i ↦ P.eval (w i))]
    change (∑ i ∈ sOut, P.eval (w i)) + (∑ j ∈ sIn, P.eval (w j)) = (r : ℂ)
    rw [Finset.sum_congr rfl fun i hi ↦ hP_sOut i hi, Finset.sum_eq_zero hP_sIn]; simp [r]
  have hR_pow_inv : R⁻¹ ^ m ≤ Real.exp (n : ℝ) := by
    cases m with
    | zero => simp
    | succ m' =>
      have hm_pos : (0 : ℝ) < ((m' + 1 : ℕ) : ℝ) := by positivity
      have h1sub : 1 - δ = ((m' + 1 : ℕ) : ℝ) / (((m' + 1 : ℕ) : ℝ) + (n : ℝ)) := by
        dsimp only [δ]; field_simp [hmn_pos.ne']; ring
      have hR_inv_le : R⁻¹ ≤ Real.exp ((n : ℝ) / ((m' + 1 : ℕ) : ℝ)) := calc
        R⁻¹ ≤ (1 - δ)⁻¹ := inv_anti₀ (by rw [h1sub]; positivity) hR_gt.le
        _ = 1 + (n : ℝ) / ((m' + 1 : ℕ) : ℝ) := by rw [h1sub, inv_div]; field_simp [hm_pos.ne']
        _ ≤ Real.exp ((n : ℝ) / ((m' + 1 : ℕ) : ℝ)) := by
            simpa [add_comm] using Real.add_one_le_exp ((n : ℝ) / ((m' + 1 : ℕ) : ℝ))
      exact (pow_le_pow_left₀ (inv_nonneg.mpr hR0.le) hR_inv_le (m' + 1)).trans_eq
        (by rw [← Real.exp_natCast_mul, mul_div_cancel₀ _ hm_pos.ne'])
  have hA_l1 := sum_norm_coeff_prod_X_sub_le sOut w fun i hi ↦ hw_le i (Finset.mem_filter.mp hi).1
  have hB_l1 := sum_norm_coeff_prod_X_sub_le sIn w fun j hj ↦ hw_le j (Finset.mem_filter.mp hj).1
  have hQ_l1 : ∑ j ∈ Finset.range r, ‖Q.coeff j‖ ≤
      (r : ℝ) * (2 : ℝ) ^ r * (Real.exp 1 * ((80 / 21 : ℝ) * Real.exp 1 / δ)) ^ n := by
    calc ∑ j ∈ Finset.range r, ‖Q.coeff j‖ = ∑ j ∈ Finset.range r, ‖q j‖ :=
          Finset.sum_congr rfl fun j hj ↦ congr_arg norm <| by
            change (Polynomial.lcoeff ℂ j) Q = q j
            simp only [Q, map_sum, Polynomial.lcoeff_apply, Polynomial.coeff_C_mul_X_pow]
            rw [Finset.sum_ite_eq _ j, ite_eq_left hj]
      _ ≤ ∑ _j ∈ Finset.range r,
            (2 : ℝ) ^ r * (Real.exp 1 * ((80 / 21 : ℝ) * Real.exp 1 / δ)) ^ n := by
          refine Finset.sum_le_sum fun j _ ↦ ?_
          let Cbd : ℝ := (2 : ℝ) ^ r / (R ^ (m + 1) * ((21 / 80 : ℝ) * δ / Real.exp 1) ^ n)
          have hnorm_on : ∀ ζ ∈ Metric.sphere (0 : ℂ) R,
              ‖numj j ζ / (F.eval ζ * A.eval ζ)‖ ≤ Cbd := fun ζ hζ ↦ by
            rw [norm_div]; refine div_le_div₀ (by positivity) ?_ (by positivity) (hFA_norm ζ hζ)
            rw [Metric.mem_sphere, dist_zero_right] at hζ
            exact (norm_sum_le _ _).trans <| (Finset.sum_le_sum fun d _ ↦ by
              rw [norm_mul, norm_pow, hζ]
              exact mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ hR0.le hR_lt.le)).trans <|
              (Finset.sum_le_sum_of_subset_of_nonneg
                (fun d hd ↦ Finset.mem_range.mpr (Finset.mem_Ico.mp hd).2)
                (fun _ _ _ ↦ norm_nonneg _)).trans hA_l1
          have hqj_le : ‖q j‖ ≤ R * Cbd := by
            simpa only [q, norm_neg] using
              circleIntegral.norm_two_pi_i_inv_smul_integral_le_of_norm_le_const hR0.le hnorm_on
          rw [show R * Cbd = (2 : ℝ) ^ r * R⁻¹ ^ m * ((80 / 21 : ℝ) * Real.exp 1 / δ) ^ n by
            dsimp only [Cbd]
            rw [pow_succ', inv_pow, div_eq_mul_inv, mul_inv, ← inv_pow,
              show ((21 / 80 : ℝ) * δ / Real.exp 1)⁻¹ = (80 / 21 : ℝ) * Real.exp 1 / δ by
                field_simp [hδ0.ne', (Real.exp_pos 1).ne']]
            field_simp [hR0.ne']] at hqj_le
          exact hqj_le.trans <| (by gcongr : _ ≤ (2 : ℝ) ^ r * Real.exp (n : ℝ) * _).trans_eq
            (by rw [mul_pow, ← Real.exp_natCast_mul, mul_one, mul_assoc])
      _ = _ := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_assoc]
  have hP_l1 : ∑ k ∈ Finset.Icc (m + 1) (m + n), ‖P.coeff k‖ ≤
      (r : ℝ) * (24 * Real.exp 1 * ((m : ℝ) + (n : ℝ)) / (n : ℝ)) ^ n := by
    have hshift : ∑ k ∈ Finset.Icc (m + 1) (m + n), ‖P.coeff k‖ =
        ∑ d ∈ Finset.range n, ‖(B * Q).coeff d‖ :=
      (Finset.sum_bij (fun d _ ↦ d + (m + 1))
        (fun d hd ↦ Finset.mem_Icc.mpr ⟨by omega, by rw [Finset.mem_range] at hd; omega⟩)
        (fun _ _ _ _ h ↦ by omega)
        (fun k hk ↦ ⟨k - (m + 1), Finset.mem_range.mpr (by rw [Finset.mem_Icc] at hk; omega),
          by rw [Finset.mem_Icc] at hk; omega⟩)
        (fun d _ ↦ by rw [hPeq, Polynomial.coeff_X_pow_mul])).symm
    have hconst : (2 : ℝ) * (Real.exp 1 * ((80 / 21 : ℝ) * Real.exp 1 / δ)) ≤
        24 * Real.exp 1 * ((m : ℝ) + (n : ℝ)) / (n : ℝ) := by
      have hnum : 2 * (Real.exp 1 * ((80 / 21 : ℝ) * Real.exp 1)) ≤ 24 * Real.exp 1 := by
        nlinarith [Real.exp_pos 1, Real.exp_one_lt_three]
      rw [div_eq_mul_inv, show δ⁻¹ = ((m : ℝ) + (n : ℝ)) / (n : ℝ) from inv_div _ _,
        show 2 * (Real.exp 1 * ((80 / 21 : ℝ) * Real.exp 1 * (((m : ℝ) + (n : ℝ)) / (n : ℝ)))) =
          (2 * (Real.exp 1 * ((80 / 21 : ℝ) * Real.exp 1))) * (((m : ℝ) + (n : ℝ)) / (n : ℝ)) by
            ring,
        show 24 * Real.exp 1 * ((m : ℝ) + (n : ℝ)) / (n : ℝ) =
          (24 * Real.exp 1) * (((m : ℝ) + (n : ℝ)) / (n : ℝ)) by ring]; gcongr
    have h2pow : (2 : ℝ) ^ sIn.card * (2 : ℝ) ^ r = (2 : ℝ) ^ n := by
      rw [← pow_add, add_comm, hcard_split]
    rw [hshift]
    calc ∑ d ∈ Finset.range n, ‖(B * Q).coeff d‖
        ≤ (2 : ℝ) ^ sIn.card *
            ((r : ℝ) * (2 : ℝ) ^ r * (Real.exp 1 * ((80 / 21 : ℝ) * Real.exp 1 / δ)) ^ n) :=
          (sum_norm_coeff_mul_le B Q hr_pos hdegB hdegQ).trans
            (mul_le_mul hB_l1 hQ_l1 (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _) (by positivity))
      _ = (r : ℝ) * (((2 : ℝ) ^ sIn.card * (2 : ℝ) ^ r) *
            (Real.exp 1 * ((80 / 21 : ℝ) * Real.exp 1 / δ)) ^ n) := by ring
      _ = (r : ℝ) * ((2 : ℝ) * (Real.exp 1 * ((80 / 21 : ℝ) * Real.exp 1 / δ))) ^ n := by
          rw [h2pow, ← mul_pow]
      _ ≤ _ := by gcongr
  by_contra hcontra; push Not at hcontra
  have hr_eq : (r : ℝ) = ‖∑ k ∈ Finset.Icc (m + 1) (m + n), P.coeff k * (∑ i ∈ s, w i ^ k)‖ := by
    rw [hsum_id, Complex.norm_natCast]
  obtain ⟨k₀, hk₀, hk₀_pos⟩ : ∃ k ∈ Finset.Icc (m + 1) (m + n), 0 < ‖P.coeff k‖ := by
    by_contra hall; push Not at hall
    have h0 : ∑ k ∈ Finset.Icc (m + 1) (m + n), P.coeff k * (∑ i ∈ s, w i ^ k) = 0 :=
      Finset.sum_eq_zero fun k hk ↦ by
        rw [norm_eq_zero.mp (le_antisymm (hall k hk) (norm_nonneg _)), zero_mul]
    rw [h0, norm_zero] at hr_eq
    linarith [show (0 : ℝ) < (r : ℝ) from Nat.cast_pos.mpr hr_pos]
  exact lt_irrefl (r : ℝ) <| calc
    (r : ℝ) = ‖∑ k ∈ Finset.Icc (m + 1) (m + n), P.coeff k * (∑ i ∈ s, w i ^ k)‖ := hr_eq
    _ ≤ ∑ k ∈ Finset.Icc (m + 1) (m + n), ‖P.coeff k‖ * ‖∑ i ∈ s, w i ^ k‖ :=
        (norm_sum_le _ _).trans_eq (Finset.sum_congr rfl fun _ _ ↦ norm_mul _ _)
    _ < (∑ k ∈ Finset.Icc (m + 1) (m + n), ‖P.coeff k‖) *
          ((n : ℝ) / (24 * Real.exp 1 * ((m : ℝ) + (n : ℝ)))) ^ n := by
        rw [Finset.sum_mul]
        exact Finset.sum_lt_sum
          (fun k hk ↦ mul_le_mul_of_nonneg_left (hcontra k hk).le (norm_nonneg _))
          ⟨k₀, hk₀, mul_lt_mul_of_pos_left (hcontra k₀ hk₀) hk₀_pos⟩
    _ ≤ ((r : ℝ) * (24 * Real.exp 1 * ((m : ℝ) + (n : ℝ)) / (n : ℝ)) ^ n) *
          ((n : ℝ) / (24 * Real.exp 1 * ((m : ℝ) + (n : ℝ)))) ^ n := by gcongr
    _ = (r : ℝ) := by
        rw [mul_assoc, ← mul_pow, show 24 * Real.exp 1 * ((m : ℝ) + (n : ℝ)) / (n : ℝ) *
          ((n : ℝ) / (24 * Real.exp 1 * ((m : ℝ) + (n : ℝ)))) = 1 by
            field_simp [hn_pos.ne', hmn_pos.ne', (Real.exp_pos 1).ne'], one_pow, mul_one]

/-! ### Section 3: Selberg Upper-Bound Sieve Diagonalization on Ideals of `𝓞 K` -/

section SelbergSieve

open UniqueFactorizationMonoid
attribute [local instance] Classical.propDecidable

private theorem finite_ideal_ne_bot_absNorm_le (K : Type*) [Field K] [NumberField K] (z : ℝ) :
    {I : Ideal (𝓞 K) | I ≠ ⊥ ∧ (Ideal.absNorm I : ℝ) ≤ z}.Finite :=
  (Ring.HasFiniteQuotients.finite_absNorm_le (S := 𝓞 K) ⌊z⌋₊).subset fun _ hI ↦ Nat.le_floor hI.2

/-- Finite set of nonzero ideals of `𝓞 K` with absolute norm at most `z`. -/
def idealNormLeFinset (K : Type*) [Field K] [NumberField K] (z : ℝ) : Finset (Ideal (𝓞 K)) :=
  (finite_ideal_ne_bot_absNorm_le K z).toFinset

/-- Finite set of nonzero squarefree ideals of `𝓞 K` with absolute norm at most `z`. -/
def selbergDivisors (K : Type*) [Field K] [NumberField K] (z : ℝ) : Finset (Ideal (𝓞 K)) :=
  (idealNormLeFinset K z).filter Squarefree

/-- Multiplicative Euler-like function on ideals of `𝓞 K`:
`selbergPhi K 𝔡 = ∏ 𝔭 ∈ (normalizedFactors 𝔡).toFinset, (Ideal.absNorm 𝔭 - 1)`. -/
def selbergPhi (K : Type*) [Field K] [NumberField K] (𝔡 : Ideal (𝓞 K)) : ℝ :=
  ∏ 𝔭 ∈ (normalizedFactors 𝔡).toFinset, ((Ideal.absNorm 𝔭 : ℝ) - 1)

/-- The Selberg sieve sum `G(z) = ∑ 𝔩 ∈ selbergDivisors K z, (selbergPhi K 𝔩)⁻¹`. -/
def selbergG (K : Type*) [Field K] [NumberField K] (z : ℝ) : ℝ :=
  ∑ 𝔩 ∈ selbergDivisors K z, (selbergPhi K 𝔩)⁻¹

/-- Optimal Selberg upper-bound sieve weight on ideals of `𝓞 K`. -/
def selbergWeight (K : Type*) [Field K] [NumberField K] (z : ℝ) (𝔡 : Ideal (𝓞 K)) : ℝ :=
  if 𝔡 ∈ selbergDivisors K z then
    ((-1 : ℝ) ^ (normalizedFactors 𝔡).toFinset.card * (Ideal.absNorm 𝔡 : ℝ) / selbergG K z) *
      ∑ 𝔪 ∈ (selbergDivisors K z).filter (fun 𝔪 ↦ 𝔡 ∣ 𝔪), (selbergPhi K 𝔪)⁻¹
  else 0

variable {K : Type*} [Field K] [NumberField K]

@[simp] theorem mem_idealNormLeFinset {z : ℝ} {𝔞 : Ideal (𝓞 K)} :
    𝔞 ∈ idealNormLeFinset K z ↔ 𝔞 ≠ ⊥ ∧ (Ideal.absNorm 𝔞 : ℝ) ≤ z := Set.Finite.mem_toFinset _

@[simp] theorem mem_selbergDivisors {z : ℝ} {𝔡 : Ideal (𝓞 K)} :
    𝔡 ∈ selbergDivisors K z ↔ 𝔡 ≠ ⊥ ∧ Squarefree 𝔡 ∧ (Ideal.absNorm 𝔡 : ℝ) ≤ z := by
  simp only [selbergDivisors, Finset.mem_filter, mem_idealNormLeFinset]; tauto

theorem selbergPhi_def (𝔡 : Ideal (𝓞 K)) :
    selbergPhi K 𝔡 = ∏ 𝔭 ∈ (normalizedFactors 𝔡).toFinset, ((Ideal.absNorm 𝔭 : ℝ) - 1) := (rfl)

@[simp] theorem selbergPhi_top : selbergPhi K ⊤ = 1 := by simp [selbergPhi, ← Ideal.one_eq_top]

theorem selbergG_def (z : ℝ) :
    selbergG K z = ∑ 𝔩 ∈ selbergDivisors K z, (selbergPhi K 𝔩)⁻¹ := (rfl)

theorem selbergWeight_def (z : ℝ) (𝔡 : Ideal (𝓞 K)) :
    selbergWeight K z 𝔡 = if 𝔡 ∈ selbergDivisors K z then
      ((-1 : ℝ) ^ (normalizedFactors 𝔡).toFinset.card * (Ideal.absNorm 𝔡 : ℝ) / selbergG K z) *
        ∑ 𝔪 ∈ (selbergDivisors K z).filter (fun 𝔪 ↦ 𝔡 ∣ 𝔪), (selbergPhi K 𝔪)⁻¹
    else 0 := (rfl)

@[simp] theorem selbergWeight_bot (z : ℝ) : selbergWeight K z ⊥ = 0 := by simp [selbergWeight]

/-- `selbergWeight K z 𝔡 = 0` outside `selbergDivisors K z`. -/
theorem selbergWeight_eq_zero_of_not_mem {z : ℝ} {𝔡 : Ideal (𝓞 K)} (h : 𝔡 ∉ selbergDivisors K z) :
    selbergWeight K z 𝔡 = 0 := by rw [selbergWeight_def, ite_eq_right h]

private theorem two_le_absNorm_of_prime {𝔭 : Ideal (𝓞 K)} (h𝔭 : Prime 𝔭) :
    2 ≤ Ideal.absNorm 𝔭 := by
  have h0 : Ideal.absNorm 𝔭 ≠ 0 := mt Ideal.absNorm_eq_zero_iff.mp h𝔭.ne_zero
  have h1 : Ideal.absNorm 𝔭 ≠ 1 :=
    mt Ideal.absNorm_eq_one_iff.mp (mt Ideal.isUnit_iff.mpr h𝔭.not_isUnit)
  omega

private theorem prime_of_mem_pf {𝔡 𝔭 : Ideal (𝓞 K)} (h : 𝔭 ∈ (normalizedFactors 𝔡).toFinset) :
    Prime 𝔭 := prime_of_normalized_factor 𝔭 (Multiset.mem_toFinset.mp h)

private theorem selbergPhi_pos (𝔡 : Ideal (𝓞 K)) : 0 < selbergPhi K 𝔡 :=
  lt_of_lt_of_le zero_lt_one <| by
    rw [selbergPhi_def]; refine Finset.one_le_prod₀ fun 𝔭 h𝔭 ↦ ?_
    have h2 : (2 : ℝ) ≤ (Ideal.absNorm 𝔭 : ℝ) := by
      exact_mod_cast two_le_absNorm_of_prime (prime_of_mem_pf h𝔭)
    linarith

private theorem top_mem_selbergDivisors {z : ℝ} (hz : 1 ≤ z) :
    (⊤ : Ideal (𝓞 K)) ∈ selbergDivisors K z := mem_selbergDivisors.mpr
  ⟨top_ne_bot, by rw [← Ideal.one_eq_top]; exact squarefree_one,
    by rw [← Ideal.one_eq_top, map_one, Nat.cast_one]; exact hz⟩

/-- For `1 ≤ z`, the Selberg sum satisfies `1 ≤ selbergG K z`. -/
theorem one_le_selbergG {z : ℝ} (hz : 1 ≤ z) : 1 ≤ selbergG K z := by
  rw [selbergG_def]
  exact (show (1 : ℝ) = (selbergPhi K ⊤)⁻¹ by simp).trans_le <|
    Finset.single_le_sum (fun 𝔩 _ ↦ inv_nonneg.mpr (selbergPhi_pos 𝔩).le)
      (top_mem_selbergDivisors hz)

/-- Normalization `selbergWeight K z ⊤ = 1` for `1 ≤ z`. -/
theorem selbergWeight_top {z : ℝ} (hz : 1 ≤ z) : selbergWeight K z ⊤ = 1 := by
  rw [selbergWeight_def, ite_eq_left (top_mem_selbergDivisors hz),
    show (selbergDivisors K z).filter (fun 𝔪 ↦ (⊤ : Ideal (𝓞 K)) ∣ 𝔪) = selbergDivisors K z from
      Finset.filter_eq_self.mpr fun 𝔪 _ ↦ by rw [← Ideal.one_eq_top]; exact one_dvd 𝔪,
    show normalizedFactors (⊤ : Ideal (𝓞 K)) = 0 by
      rw [← Ideal.one_eq_top]; exact normalizedFactors_one,
    show (Ideal.absNorm (⊤ : Ideal (𝓞 K)) : ℝ) = 1 by
      rw [← Ideal.one_eq_top, map_one, Nat.cast_one], ← selbergG_def]
  simp [(lt_of_lt_of_le zero_lt_one (one_le_selbergG hz)).ne']

private theorem ideal_prod_pf_eq_self {𝔡 : Ideal (𝓞 K)} (h0 : 𝔡 ≠ ⊥) (hsq : Squarefree 𝔡) :
    ∏ 𝔭 ∈ (normalizedFactors 𝔡).toFinset, 𝔭 = 𝔡 := by
  rw [Finset.prod_eq_multiset_prod, Multiset.map_id', Multiset.toFinset_val,
    Multiset.dedup_eq_self.mpr ((squarefree_iff_nodup_normalizedFactors h0).mp hsq)]
  exact Ideal.prod_normalizedFactors_eq_self h0

private theorem nf_prod_primes {T : Finset (Ideal (𝓞 K))} (hT : ∀ 𝔭 ∈ T, Prime 𝔭) :
    normalizedFactors (∏ 𝔭 ∈ T, 𝔭) = T.val := by
  rw [Finset.prod_eq_multiset_prod, Multiset.map_id']
  exact normalizedFactors_prod_of_prime fun 𝔭 h𝔭 ↦ hT 𝔭 h𝔭

omit [NumberField K] in
private theorem prod_primes_ne_bot {T : Finset (Ideal (𝓞 K))} (hT : ∀ 𝔭 ∈ T, Prime 𝔭) :
    ∏ 𝔭 ∈ T, 𝔭 ≠ ⊥ := by
  rw [Finset.prod_eq_multiset_prod, Multiset.map_id', ← Ideal.zero_eq_bot]
  exact Multiset.prod_ne_zero_of_prime T.val fun 𝔭 h𝔭 ↦ hT 𝔭 h𝔭

private theorem squarefree_prod_primes {T : Finset (Ideal (𝓞 K))} (hT : ∀ 𝔭 ∈ T, Prime 𝔭) :
    Squarefree (∏ 𝔭 ∈ T, 𝔭) := by
  rw [squarefree_iff_nodup_normalizedFactors (prod_primes_ne_bot hT), nf_prod_primes hT]
  exact T.nodup

private theorem pf_prod_primes {T : Finset (Ideal (𝓞 K))} (hT : ∀ 𝔭 ∈ T, Prime 𝔭) :
    (normalizedFactors (∏ 𝔭 ∈ T, 𝔭)).toFinset = T := by rw [nf_prod_primes hT]; ext 𝔭; simp

private theorem selbergPhi_prod_primes {T : Finset (Ideal (𝓞 K))} (hT : ∀ 𝔭 ∈ T, Prime 𝔭) :
    selbergPhi K (∏ 𝔭 ∈ T, 𝔭) = ∏ 𝔭 ∈ T, ((Ideal.absNorm 𝔭 : ℝ) - 1) := by
  rw [selbergPhi_def, pf_prod_primes hT]

private theorem dvd_mem_selbergDivisors {z : ℝ} {𝔩 𝔡 : Ideal (𝓞 K)}
    (h𝔡 : 𝔡 ∈ selbergDivisors K z) (h : 𝔩 ∣ 𝔡) : 𝔩 ∈ selbergDivisors K z := by
  rw [mem_selbergDivisors] at h𝔡 ⊢
  have h𝔩0 : 𝔩 ≠ ⊥ := fun hbot ↦ by
    rw [hbot, ← Ideal.zero_eq_bot, zero_dvd_iff, Ideal.zero_eq_bot] at h; exact h𝔡.1 h
  have hle := Nat.le_of_dvd (Nat.pos_of_ne_zero (mt Ideal.absNorm_eq_zero_iff.mp h𝔡.1))
    (map_dvd Ideal.absNorm h)
  exact ⟨h𝔩0, h𝔡.2.1.squarefree_of_dvd h, le_trans (by exact_mod_cast hle) h𝔡.2.2⟩

private theorem dvd_iff_pf_subset {𝔡₁ 𝔡₂ : Ideal (𝓞 K)} (h₁ : 𝔡₁ ≠ ⊥) (hsq₁ : Squarefree 𝔡₁)
    (h₂ : 𝔡₂ ≠ ⊥) :
    𝔡₁ ∣ 𝔡₂ ↔ (normalizedFactors 𝔡₁).toFinset ⊆ (normalizedFactors 𝔡₂).toFinset := by
  have hnd₁ := (squarefree_iff_nodup_normalizedFactors h₁).mp hsq₁
  rw [dvd_iff_normalizedFactors_le_normalizedFactors h₁ h₂, Multiset.le_iff_count]
  refine ⟨fun h 𝔭 h𝔭 ↦ ?_, fun h 𝔭 ↦ ?_⟩
  · rw [Multiset.mem_toFinset] at h𝔭 ⊢
    exact Multiset.count_pos.mp (lt_of_lt_of_le (Multiset.count_pos.mpr h𝔭) (h 𝔭))
  · by_cases h𝔭 : 𝔭 ∈ normalizedFactors 𝔡₁
    · rw [Multiset.count_eq_one_of_mem hnd₁ h𝔭]
      exact Multiset.count_pos.mpr (Multiset.mem_toFinset.mp (h (Multiset.mem_toFinset.mpr h𝔭)))
    · rw [Multiset.count_eq_zero.mpr h𝔭]; exact Nat.zero_le _

private theorem sum_dvd_eq_sum_powerset {z : ℝ} {𝔡 : Ideal (𝓞 K)} (h𝔡 : 𝔡 ∈ selbergDivisors K z)
    (f : Ideal (𝓞 K) → ℝ) :
    ∑ 𝔩 ∈ (selbergDivisors K z).filter (fun 𝔩 ↦ 𝔩 ∣ 𝔡), f 𝔩 =
      ∑ T ∈ (normalizedFactors 𝔡).toFinset.powerset, f (∏ 𝔭 ∈ T, 𝔭) := by
  have ⟨h𝔡0, _, _⟩ := mem_selbergDivisors.mp h𝔡
  refine (Finset.sum_bij (fun T _ ↦ ∏ 𝔭 ∈ T, 𝔭) ?_ ?_ ?_ (fun _ _ ↦ rfl)).symm
  · intro T hT; have hTsub := Finset.mem_powerset.mp hT
    have hTp : ∀ 𝔭 ∈ T, Prime 𝔭 := fun _ h𝔭 ↦ prime_of_mem_pf (hTsub h𝔭)
    have hdvd : (∏ 𝔭 ∈ T, 𝔭) ∣ 𝔡 := by
      rw [dvd_iff_pf_subset (prod_primes_ne_bot hTp) (squarefree_prod_primes hTp) h𝔡0,
        pf_prod_primes hTp]; exact hTsub
    exact Finset.mem_filter.mpr ⟨dvd_mem_selbergDivisors h𝔡 hdvd, hdvd⟩
  · intro T₁ hT₁ T₂ hT₂ heq
    rw [← pf_prod_primes (fun _ h ↦ prime_of_mem_pf (Finset.mem_powerset.mp hT₁ h)),
      ← pf_prod_primes (fun _ h ↦ prime_of_mem_pf (Finset.mem_powerset.mp hT₂ h)), heq]
  · intro 𝔩 h𝔩; rcases Finset.mem_filter.mp h𝔩 with ⟨h𝔩mem, h𝔩dvd⟩
    have ⟨h𝔩0, h𝔩sq, _⟩ := mem_selbergDivisors.mp h𝔩mem
    exact ⟨(normalizedFactors 𝔩).toFinset,
      Finset.mem_powerset.mpr ((dvd_iff_pf_subset h𝔩0 h𝔩sq h𝔡0).mp h𝔩dvd),
      ideal_prod_pf_eq_self h𝔩0 h𝔩sq⟩

private theorem absNorm_eq_sum_dvd_selbergPhi {z : ℝ} {𝔤 : Ideal (𝓞 K)}
    (h𝔤 : 𝔤 ∈ selbergDivisors K z) :
    (Ideal.absNorm 𝔤 : ℝ) =
      ∑ 𝔩 ∈ (selbergDivisors K z).filter (fun 𝔩 ↦ 𝔩 ∣ 𝔤), selbergPhi K 𝔩 := by
  have ⟨h𝔤0, h𝔤sq, _⟩ := mem_selbergDivisors.mp h𝔤
  rw [sum_dvd_eq_sum_powerset h𝔤, show (Ideal.absNorm 𝔤 : ℝ) =
      ∏ 𝔭 ∈ (normalizedFactors 𝔤).toFinset, (1 + ((Ideal.absNorm 𝔭 : ℝ) - 1)) by
        conv_lhs => rw [← ideal_prod_pf_eq_self h𝔤0 h𝔤sq]
        rw [map_prod, Nat.cast_prod]; exact Finset.prod_congr rfl fun _ _ ↦ by ring,
    Finset.prod_one_add]
  exact Finset.sum_congr rfl fun T hT ↦
    (selbergPhi_prod_primes fun _ h𝔭 ↦ prime_of_mem_pf (Finset.mem_powerset.mp hT h𝔭)).symm

private theorem absNorm_div_selbergPhi_eq_sum_inv {z : ℝ} {𝔡 : Ideal (𝓞 K)}
    (h𝔡 : 𝔡 ∈ selbergDivisors K z) :
    (Ideal.absNorm 𝔡 : ℝ) / selbergPhi K 𝔡 =
      ∑ 𝔨 ∈ (selbergDivisors K z).filter (fun 𝔨 ↦ 𝔨 ∣ 𝔡), (selbergPhi K 𝔨)⁻¹ := by
  have ⟨h𝔡0, h𝔡sq, _⟩ := mem_selbergDivisors.mp h𝔡
  rw [sum_dvd_eq_sum_powerset h𝔡, show (Ideal.absNorm 𝔡 : ℝ) / selbergPhi K 𝔡 =
      ∏ 𝔭 ∈ (normalizedFactors 𝔡).toFinset, (1 + ((Ideal.absNorm 𝔭 : ℝ) - 1)⁻¹) by
        have hN : (Ideal.absNorm 𝔡 : ℝ) =
            ∏ 𝔭 ∈ (normalizedFactors 𝔡).toFinset, (Ideal.absNorm 𝔭 : ℝ) := by
          conv_lhs => rw [← ideal_prod_pf_eq_self h𝔡0 h𝔡sq]; rw [map_prod, Nat.cast_prod]
        rw [hN, selbergPhi_def, ← Finset.prod_div_distrib]
        refine Finset.prod_congr rfl fun 𝔭 h𝔭 ↦ ?_
        have h2 : (2 : ℝ) ≤ (Ideal.absNorm 𝔭 : ℝ) := by
          exact_mod_cast two_le_absNorm_of_prime (prime_of_mem_pf h𝔭)
        have hne : (Ideal.absNorm 𝔭 : ℝ) - 1 ≠ 0 := by linarith
        field_simp [hne]; ring,
    Finset.prod_one_add]
  exact Finset.sum_congr rfl fun T hT ↦ by
    rw [selbergPhi_prod_primes fun _ h𝔭 ↦ prime_of_mem_pf (Finset.mem_powerset.mp hT h𝔭),
      Finset.prod_inv_distrib]

private theorem sum_moebius_interval {z : ℝ} {𝔩 𝔪 : Ideal (𝓞 K)}
    (h𝔩 : 𝔩 ∈ selbergDivisors K z) (h𝔪 : 𝔪 ∈ selbergDivisors K z) :
    ∑ 𝔡 ∈ (selbergDivisors K z).filter (fun 𝔡 ↦ 𝔩 ∣ 𝔡 ∧ 𝔡 ∣ 𝔪),
        (-1 : ℝ) ^ (normalizedFactors 𝔡).toFinset.card =
      if 𝔩 = 𝔪 then (-1 : ℝ) ^ (normalizedFactors 𝔩).toFinset.card else 0 := by
  have ⟨h𝔩0, h𝔩sq, _⟩ := mem_selbergDivisors.mp h𝔩
  have ⟨h𝔪0, h𝔪sq, _⟩ := mem_selbergDivisors.mp h𝔪
  by_cases hlm : 𝔩 ∣ 𝔪
  · let L := (normalizedFactors 𝔩).toFinset; let M := (normalizedFactors 𝔪).toFinset
    have hLM : L ⊆ M := (dvd_iff_pf_subset h𝔩0 h𝔩sq h𝔪0).mp hlm
    have hLU_p : ∀ {U}, U ⊆ M \ L → ∀ 𝔭 ∈ L ∪ U, Prime 𝔭 := fun hU _ h ↦
      prime_of_mem_pf (Finset.union_subset hLM (hU.trans Finset.sdiff_subset) h)
    have hbij : ∑ 𝔡 ∈ (selbergDivisors K z).filter (fun 𝔡 ↦ 𝔩 ∣ 𝔡 ∧ 𝔡 ∣ 𝔪),
          (-1 : ℝ) ^ (normalizedFactors 𝔡).toFinset.card =
        ∑ U ∈ (M \ L).powerset, (-1 : ℝ) ^ (L.card + U.card) := by
      refine (Finset.sum_bij (fun U _ ↦ ∏ 𝔭 ∈ (L ∪ U), 𝔭) ?_ ?_ ?_ ?_).symm
      · intro U hU
        have hUs := Finset.mem_powerset.mp hU; have hLUp := hLU_p hUs
        have hdvd_m : (∏ 𝔭 ∈ (L ∪ U), 𝔭) ∣ 𝔪 := by
          rw [dvd_iff_pf_subset (prod_primes_ne_bot hLUp) (squarefree_prod_primes hLUp) h𝔪0,
            pf_prod_primes hLUp]
          exact Finset.union_subset hLM (hUs.trans Finset.sdiff_subset)
        have hdvd_l : 𝔩 ∣ (∏ 𝔭 ∈ (L ∪ U), 𝔭) := by
          rw [dvd_iff_pf_subset h𝔩0 h𝔩sq (prod_primes_ne_bot hLUp), pf_prod_primes hLUp]
          exact Finset.subset_union_left
        exact Finset.mem_filter.mpr ⟨dvd_mem_selbergDivisors h𝔪 hdvd_m, hdvd_l, hdvd_m⟩
      · intro U₁ hU₁ U₂ hU₂ heq
        have h1s := Finset.mem_powerset.mp hU₁; have h2s := Finset.mem_powerset.mp hU₂
        rw [← Finset.union_sdiff_cancel_left (Finset.disjoint_sdiff.mono_right h1s),
          ← Finset.union_sdiff_cancel_left (Finset.disjoint_sdiff.mono_right h2s),
          ← pf_prod_primes (hLU_p h1s), ← pf_prod_primes (hLU_p h2s), heq]
      · intro 𝔡 h𝔡; rcases Finset.mem_filter.mp h𝔡 with ⟨h𝔡mem, hld, hdm⟩
        have ⟨h𝔡0, h𝔡sq, _⟩ := mem_selbergDivisors.mp h𝔡mem
        refine ⟨(normalizedFactors 𝔡).toFinset \ L, Finset.mem_powerset.mpr
          (Finset.sdiff_subset_sdiff ((dvd_iff_pf_subset h𝔡0 h𝔡sq h𝔪0).mp hdm) le_rfl), ?_⟩
        rw [Finset.union_sdiff_of_subset ((dvd_iff_pf_subset h𝔩0 h𝔩sq h𝔡0).mp hld)]
        exact ideal_prod_pf_eq_self h𝔡0 h𝔡sq
      · intro U hU; have hUs := Finset.mem_powerset.mp hU
        rw [pf_prod_primes (hLU_p hUs),
          Finset.card_union_of_disjoint (Finset.disjoint_sdiff.mono_right hUs)]
    have hiff : M \ L = ∅ ↔ 𝔩 = 𝔪 := by
      rw [Finset.sdiff_eq_empty_iff_subset]
      refine ⟨fun hML ↦ ?_, fun heq ↦ by subst heq; exact le_rfl⟩
      rw [← ideal_prod_pf_eq_self h𝔩0 h𝔩sq, ← ideal_prod_pf_eq_self h𝔪0 h𝔪sq]
      exact congr_arg (fun T ↦ ∏ 𝔭 ∈ T, 𝔭) (Finset.Subset.antisymm hLM hML)
    rw [hbij, show ∑ U ∈ (M \ L).powerset, (-1 : ℝ) ^ (L.card + U.card) =
        (-1 : ℝ) ^ L.card * ∑ U ∈ (M \ L).powerset, (-1 : ℝ) ^ U.card by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ pow_add _ _ _,
      show (∑ U ∈ (M \ L).powerset, (-1 : ℝ) ^ U.card) = if M \ L = ∅ then 1 else 0 by
        have hcast := congr_arg (Int.cast (R := ℝ))
          (Finset.sum_powerset_neg_one_pow_card (x := M \ L))
        simp only [Int.cast_sum, Int.cast_pow, Int.cast_neg, Int.cast_one] at hcast
        rw [hcast]; split_ifs <;> simp]
    by_cases heq : 𝔩 = 𝔪
    · rw [ite_eq_left (hiff.mpr heq), ite_eq_left heq, mul_one]
    · rw [ite_eq_right (mt hiff.mp heq), ite_eq_right heq, mul_zero]
  · rw [ite_eq_right (fun (h : 𝔩 = 𝔪) ↦ hlm (h ▸ dvd_rfl))]
    exact Finset.sum_eq_zero fun 𝔡 h𝔡 ↦
      absurd ((Finset.mem_filter.mp h𝔡).2.1.trans (Finset.mem_filter.mp h𝔡).2.2) hlm

/-- Uniform bound `|selbergWeight K z 𝔡| ≤ 1` for all `1 ≤ z` and every ideal `𝔡`. -/
theorem abs_selbergWeight_le_one {z : ℝ} (hz : 1 ≤ z) (𝔡 : Ideal (𝓞 K)) :
    |selbergWeight K z 𝔡| ≤ 1 := by
  by_cases h𝔡 : 𝔡 ∈ selbergDivisors K z
  · have ⟨h𝔡0, h𝔡sq, _⟩ := mem_selbergDivisors.mp h𝔡
    have hGpos : 0 < selbergG K z := lt_of_lt_of_le zero_lt_one (one_le_selbergG hz)
    let D := (normalizedFactors 𝔡).toFinset
    have hsum_nn : 0 ≤ ∑ 𝔪 ∈ (selbergDivisors K z).filter (fun 𝔪 ↦ 𝔡 ∣ 𝔪), (selbergPhi K 𝔪)⁻¹ :=
      Finset.sum_nonneg fun 𝔪 _ ↦ inv_nonneg.mpr (selbergPhi_pos 𝔪).le
    rw [selbergWeight_def, ite_eq_left h𝔡, abs_mul, abs_div, abs_mul, abs_pow, abs_neg, abs_one,
      one_pow, one_mul, abs_of_nonneg (Nat.cast_nonneg _), abs_of_pos hGpos,
      abs_of_nonneg hsum_nn, div_mul_eq_mul_div, div_le_one hGpos]
    let qR : Ideal (𝓞 K) → Ideal (𝓞 K) := fun 𝔪 ↦ ∏ 𝔭 ∈ ((normalizedFactors 𝔪).toFinset \ D), 𝔭
    let Mset := (selbergDivisors K z).filter (fun 𝔪 ↦ 𝔡 ∣ 𝔪)
    let Rset := Mset.image qR; let Kset := (selbergDivisors K z).filter (fun 𝔨 ↦ 𝔨 ∣ 𝔡)
    have hqR_p (𝔪 : Ideal (𝓞 K)) : ∀ 𝔭 ∈ (normalizedFactors 𝔪).toFinset \ D, Prime 𝔭 :=
      fun _ h ↦ prime_of_mem_pf (Finset.mem_sdiff.mp h).1
    have hqR_inj : Set.InjOn qR ↑Mset := fun 𝔪₁ h1 𝔪₂ h2 heq ↦ by
      rcases Finset.mem_filter.mp (Finset.mem_coe.mp h1) with ⟨hm1, hd1⟩
      rcases Finset.mem_filter.mp (Finset.mem_coe.mp h2) with ⟨hm2, hd2⟩
      have ⟨hm10, hm1sq, _⟩ := mem_selbergDivisors.mp hm1
      have ⟨hm20, hm2sq, _⟩ := mem_selbergDivisors.mp hm2
      have hsd : (normalizedFactors 𝔪₁).toFinset \ D = (normalizedFactors 𝔪₂).toFinset \ D := by
        dsimp only [qR] at heq; rw [← pf_prod_primes (hqR_p 𝔪₁), ← pf_prod_primes (hqR_p 𝔪₂), heq]
      rw [← ideal_prod_pf_eq_self hm10 hm1sq, ← ideal_prod_pf_eq_self hm20 hm2sq,
        ← Finset.union_sdiff_of_subset ((dvd_iff_pf_subset h𝔡0 h𝔡sq hm10).mp hd1),
        ← Finset.union_sdiff_of_subset ((dvd_iff_pf_subset h𝔡0 h𝔡sq hm20).mp hd2), hsd]
    have hfac : ∑ 𝔪 ∈ Mset, (selbergPhi K 𝔪)⁻¹ =
        (selbergPhi K 𝔡)⁻¹ * ∑ 𝔯 ∈ Rset, (selbergPhi K 𝔯)⁻¹ := by
      rw [Finset.sum_image (f := fun 𝔯 ↦ (selbergPhi K 𝔯)⁻¹) hqR_inj, Finset.mul_sum]
      refine Finset.sum_congr rfl fun 𝔪 h𝔪 ↦ ?_
      rcases Finset.mem_filter.mp h𝔪 with ⟨hm, hd⟩; have hm0 := (mem_selbergDivisors.mp hm).1
      rw [selbergPhi_def, selbergPhi_def, selbergPhi_prod_primes (hqR_p 𝔪), ← mul_inv]
      congr 1; rw [← Finset.prod_union Finset.disjoint_sdiff,
        Finset.union_sdiff_of_subset ((dvd_iff_pf_subset h𝔡0 h𝔡sq hm0).mp hd)]
    have hR_spec : ∀ 𝔯 ∈ Rset, 𝔯 ≠ ⊥ ∧ Squarefree 𝔯 ∧ Disjoint D (normalizedFactors 𝔯).toFinset ∧
        (Ideal.absNorm 𝔡 : ℝ) * (Ideal.absNorm 𝔯 : ℝ) ≤ z := by
      intro 𝔯 h𝔯; obtain ⟨𝔪, h𝔪, rfl⟩ := Finset.mem_image.mp h𝔯
      rcases Finset.mem_filter.mp h𝔪 with ⟨hm, hd⟩
      have ⟨hm0, hmsq, hmz⟩ := mem_selbergDivisors.mp hm
      refine ⟨prod_primes_ne_bot (hqR_p 𝔪), squarefree_prod_primes (hqR_p 𝔪),
        by rw [pf_prod_primes (hqR_p 𝔪)]; exact Finset.disjoint_sdiff, ?_⟩
      rw [← Nat.cast_mul, ← map_mul, show 𝔡 * qR 𝔪 = 𝔪 by
        conv_lhs => rw [← ideal_prod_pf_eq_self h𝔡0 h𝔡sq]
        rw [← Finset.prod_union Finset.disjoint_sdiff,
          Finset.union_sdiff_of_subset ((dvd_iff_pf_subset h𝔡0 h𝔡sq hm0).mp hd)]
        exact ideal_prod_pf_eq_self hm0 hmsq]; exact hmz
    change (Ideal.absNorm 𝔡 : ℝ) * ∑ 𝔪 ∈ Mset, (selbergPhi K 𝔪)⁻¹ ≤ selbergG K z
    rw [hfac, ← mul_assoc, ← div_eq_mul_inv, absNorm_div_selbergPhi_eq_sum_inv h𝔡,
      Finset.sum_mul_sum, ← Finset.sum_product']
    have hprod_phi : ∀ x ∈ Kset ×ˢ Rset,
        (selbergPhi K x.1)⁻¹ * (selbergPhi K x.2)⁻¹ = (selbergPhi K (x.1 * x.2))⁻¹ := by
      rintro ⟨𝔨, 𝔯⟩ hx; dsimp only; rcases Finset.mem_product.mp hx with ⟨h𝔨, h𝔯⟩
      rcases Finset.mem_filter.mp h𝔨 with ⟨h𝔨mem, h𝔨d⟩
      have ⟨h𝔨0, h𝔨sq, _⟩ := mem_selbergDivisors.mp h𝔨mem; have ⟨h𝔯0, _, hdisj, _⟩ := hR_spec 𝔯 h𝔯
      rw [← mul_inv, selbergPhi_def, selbergPhi_def, selbergPhi_def,
        normalizedFactors_mul h𝔨0 h𝔯0, Multiset.toFinset_add,
        Finset.prod_union (hdisj.mono_left ((dvd_iff_pf_subset h𝔨0 h𝔨sq h𝔡0).mp h𝔨d))]
    have hinj : Set.InjOn (fun x : Ideal (𝓞 K) × Ideal (𝓞 K) ↦ x.1 * x.2) ↑(Kset ×ˢ Rset) := by
      rintro ⟨𝔨₁, 𝔯₁⟩ h1 ⟨𝔨₂, 𝔯₂⟩ h2 heq; dsimp only at heq
      rcases Finset.mem_product.mp (Finset.mem_coe.mp h1) with ⟨hk1, hr1⟩
      rcases Finset.mem_product.mp (Finset.mem_coe.mp h2) with ⟨hk2, hr2⟩
      have ⟨hk10, hk1sq, _⟩ := mem_selbergDivisors.mp (Finset.mem_filter.mp hk1).1
      have ⟨hk20, hk2sq, _⟩ := mem_selbergDivisors.mp (Finset.mem_filter.mp hk2).1
      have ⟨hr10, hr1sq, hdisj1, _⟩ := hR_spec 𝔯₁ hr1
      have ⟨hr20, hr2sq, hdisj2, _⟩ := hR_spec 𝔯₂ hr2
      have hKD1 := (dvd_iff_pf_subset hk10 hk1sq h𝔡0).mp (Finset.mem_filter.mp hk1).2
      have hKD2 := (dvd_iff_pf_subset hk20 hk2sq h𝔡0).mp (Finset.mem_filter.mp hk2).2
      have hpf_eq : (normalizedFactors 𝔨₁).toFinset ∪ (normalizedFactors 𝔯₁).toFinset =
          (normalizedFactors 𝔨₂).toFinset ∪ (normalizedFactors 𝔯₂).toFinset := by
        rw [← Multiset.toFinset_add, ← Multiset.toFinset_add,
          ← normalizedFactors_mul hk10 hr10, ← normalizedFactors_mul hk20 hr20, heq]
      have hk_pf : (normalizedFactors 𝔨₁).toFinset = (normalizedFactors 𝔨₂).toFinset := by
        ext 𝔭; have hm := Finset.ext_iff.mp hpf_eq 𝔭; simp only [Finset.mem_union] at hm
        exact ⟨fun hp ↦ (hm.mp (Or.inl hp)).resolve_right
            (fun h ↦ Finset.disjoint_right.mp hdisj2 h (hKD1 hp)),
          fun hp ↦ (hm.mpr (Or.inl hp)).resolve_right
            (fun h ↦ Finset.disjoint_right.mp hdisj1 h (hKD2 hp))⟩
      ext1
      · rw [← ideal_prod_pf_eq_self hk10 hk1sq, ← ideal_prod_pf_eq_self hk20 hk2sq, hk_pf]
      · rw [← ideal_prod_pf_eq_self hr10 hr1sq, ← ideal_prod_pf_eq_self hr20 hr2sq,
          ← Finset.union_sdiff_cancel_left (hdisj1.mono_left hKD1),
          ← Finset.union_sdiff_cancel_left (hdisj2.mono_left hKD2), hpf_eq, hk_pf]
    rw [Finset.sum_congr rfl hprod_phi,
      ← Finset.sum_image (f := fun 𝔩 ↦ (selbergPhi K 𝔩)⁻¹) hinj, selbergG_def]
    refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun 𝔩 _ _ ↦ inv_nonneg.mpr (selbergPhi_pos 𝔩).le
    intro 𝔩 h𝔩; obtain ⟨⟨𝔨, 𝔯⟩, hkr, rfl⟩ := Finset.mem_image.mp h𝔩
    rcases Finset.mem_product.mp hkr with ⟨h𝔨, h𝔯⟩
    rcases Finset.mem_filter.mp h𝔨 with ⟨h𝔨mem, h𝔨d⟩
    have ⟨h𝔨0, h𝔨sq, _⟩ := mem_selbergDivisors.mp h𝔨mem
    have ⟨h𝔯0, h𝔯sq, hdisj, hnorm_dr⟩ := hR_spec 𝔯 h𝔯
    have hdisjKR := hdisj.mono_left ((dvd_iff_pf_subset h𝔨0 h𝔨sq h𝔡0).mp h𝔨d)
    have hmul0 : 𝔨 * 𝔯 ≠ ⊥ := mul_ne_zero h𝔨0 h𝔯0
    refine mem_selbergDivisors.mpr ⟨hmul0, ?_, ?_⟩
    · rw [squarefree_iff_nodup_normalizedFactors hmul0, normalizedFactors_mul h𝔨0 h𝔯0,
        Multiset.nodup_add]
      exact ⟨(squarefree_iff_nodup_normalizedFactors h𝔨0).mp h𝔨sq,
        (squarefree_iff_nodup_normalizedFactors h𝔯0).mp h𝔯sq,
        Multiset.disjoint_left.mpr fun {𝔭} hp1 hp2 ↦ Finset.disjoint_left.mp hdisjKR
          (Multiset.mem_toFinset.mpr hp1) (Multiset.mem_toFinset.mpr hp2)⟩
    · have hkd_norm : (Ideal.absNorm 𝔨 : ℝ) ≤ (Ideal.absNorm 𝔡 : ℝ) := by
        exact_mod_cast Nat.le_of_dvd
          (Nat.pos_of_ne_zero (mt Ideal.absNorm_eq_zero_iff.mp h𝔡0)) (map_dvd Ideal.absNorm h𝔨d)
      rw [map_mul, Nat.cast_mul]
      exact (mul_le_mul_of_nonneg_right hkd_norm (Nat.cast_nonneg _)).trans hnorm_dr
  · rw [selbergWeight_eq_zero_of_not_mem h𝔡, abs_zero]; exact zero_le_one

/-- **Selberg quadratic-form diagonalization**: for `1 ≤ z`,
`∑ 𝔡₁, 𝔡₂ ∈ selbergDivisors K z, λ(𝔡₁) λ(𝔡₂) / N(𝔡₁ ⊓ 𝔡₂) = (selbergG K z)⁻¹`. -/
theorem sum_selbergWeight_sq_div_absNorm_inf {z : ℝ} (hz : 1 ≤ z) :
    ∑ 𝔡₁ ∈ selbergDivisors K z, ∑ 𝔡₂ ∈ selbergDivisors K z,
        selbergWeight K z 𝔡₁ * selbergWeight K z 𝔡₂ / (Ideal.absNorm (𝔡₁ ⊓ 𝔡₂) : ℝ) =
      (selbergG K z)⁻¹ := by
  have hGpos : 0 < selbergG K z := lt_of_lt_of_le zero_lt_one (one_le_selbergG hz)
  have hNne : ∀ {𝔞 : Ideal (𝓞 K)}, 𝔞 ≠ ⊥ → (Ideal.absNorm 𝔞 : ℝ) ≠ 0 := fun h0 ↦
    Nat.cast_ne_zero.mpr (mt Ideal.absNorm_eq_zero_iff.mp h0)
  have hinner_diag : ∀ 𝔩 ∈ selbergDivisors K z,
      (∑ 𝔡 ∈ (selbergDivisors K z).filter (fun 𝔡 ↦ 𝔩 ∣ 𝔡),
        selbergWeight K z 𝔡 / (Ideal.absNorm 𝔡 : ℝ)) =
      (-1 : ℝ) ^ (normalizedFactors 𝔩).toFinset.card / (selbergG K z * selbergPhi K 𝔩) := by
    intro 𝔩 h𝔩
    have hterm : ∀ 𝔡 ∈ (selbergDivisors K z).filter (fun 𝔡 ↦ 𝔩 ∣ 𝔡),
        selbergWeight K z 𝔡 / (Ideal.absNorm 𝔡 : ℝ) =
          ∑ 𝔪 ∈ selbergDivisors K z, if 𝔩 ∣ 𝔡 ∧ 𝔡 ∣ 𝔪 then
            (-1 : ℝ) ^ (normalizedFactors 𝔡).toFinset.card / (selbergG K z * selbergPhi K 𝔪)
          else 0 := fun 𝔡 h𝔡 ↦ by
      rcases Finset.mem_filter.mp h𝔡 with ⟨h𝔡mem, hld⟩
      rw [selbergWeight_def, ite_eq_left h𝔡mem, mul_div_right_comm, Finset.mul_sum,
        Finset.sum_filter]
      refine Finset.sum_congr rfl fun 𝔪 _ ↦ ?_
      by_cases hdm : 𝔡 ∣ 𝔪
      · rw [ite_eq_left hdm, ite_eq_left ⟨hld, hdm⟩]
        field_simp [hNne (mem_selbergDivisors.mp h𝔡mem).1, hGpos.ne', (selbergPhi_pos 𝔪).ne']
      · simp [hdm]
    rw [Finset.sum_congr rfl hterm, Finset.sum_filter,
      Finset.sum_congr rfl (fun 𝔡 _ ↦ by
        by_cases hld : 𝔩 ∣ 𝔡
        · rw [ite_eq_left hld]
        · rw [ite_eq_right hld, Finset.sum_eq_zero fun 𝔪 _ ↦ ite_eq_right fun h ↦ hld h.1]),
      Finset.sum_comm, Finset.sum_congr rfl fun 𝔪 h𝔪 ↦ by
        rw [← Finset.sum_filter, ← Finset.sum_div, sum_moebius_interval h𝔩 h𝔪]]
    simp only [ite_div, zero_div, Finset.sum_ite_eq, ite_eq_left h𝔩]
  have hpair : ∀ 𝔡₁ ∈ selbergDivisors K z, ∀ 𝔡₂ ∈ selbergDivisors K z,
      selbergWeight K z 𝔡₁ * selbergWeight K z 𝔡₂ / (Ideal.absNorm (𝔡₁ ⊓ 𝔡₂) : ℝ) =
        ∑ 𝔩 ∈ selbergDivisors K z, if 𝔩 ∣ 𝔡₁ ∧ 𝔩 ∣ 𝔡₂ then
          selbergPhi K 𝔩 * (selbergWeight K z 𝔡₁ / (Ideal.absNorm 𝔡₁ : ℝ)) *
            (selbergWeight K z 𝔡₂ / (Ideal.absNorm 𝔡₂ : ℝ)) else 0 := fun 𝔡₁ h1 𝔡₂ h2 ↦ by
    have h10 := (mem_selbergDivisors.mp h1).1; have h20 := (mem_selbergDivisors.mp h2).1
    have hsup_mem := dvd_mem_selbergDivisors h1 (Ideal.dvd_iff_le.mpr (le_sup_left : 𝔡₁ ≤ 𝔡₁ ⊔ 𝔡₂))
    have hinf_ne : 𝔡₁ ⊓ 𝔡₂ ≠ ⊥ := fun hbot ↦ by
      have hmul := Ideal.sup_mul_inf 𝔡₁ 𝔡₂; rw [hbot, Ideal.mul_bot] at hmul
      exact mul_ne_zero h10 h20 hmul.symm
    rw [div_eq_mul_inv, show (Ideal.absNorm (𝔡₁ ⊓ 𝔡₂) : ℝ)⁻¹ =
        (Ideal.absNorm (𝔡₁ ⊔ 𝔡₂) : ℝ) / ((Ideal.absNorm 𝔡₁ : ℝ) * (Ideal.absNorm 𝔡₂ : ℝ)) by
          have hsi : (Ideal.absNorm (𝔡₁ ⊔ 𝔡₂) : ℝ) * (Ideal.absNorm (𝔡₁ ⊓ 𝔡₂) : ℝ) =
              (Ideal.absNorm 𝔡₁ : ℝ) * (Ideal.absNorm 𝔡₂ : ℝ) := by
            rw [← Nat.cast_mul, ← map_mul, Ideal.sup_mul_inf, map_mul, Nat.cast_mul]
          rw [eq_div_iff (mul_ne_zero (hNne h10) (hNne h20)), ← hsi]; field_simp [hNne hinf_ne],
      absNorm_eq_sum_dvd_selbergPhi hsup_mem, Finset.sum_filter, Finset.sum_div, Finset.mul_sum]
    refine Finset.sum_congr rfl fun 𝔩 _ ↦ ?_
    rw [show (𝔩 ∣ 𝔡₁ ⊔ 𝔡₂ ↔ 𝔩 ∣ 𝔡₁ ∧ 𝔩 ∣ 𝔡₂) by simp only [Ideal.dvd_iff_le, sup_le_iff]]
    split_ifs
    · field_simp [hNne h10, hNne h20]
    · simp
  calc ∑ 𝔡₁ ∈ selbergDivisors K z, ∑ 𝔡₂ ∈ selbergDivisors K z,
        selbergWeight K z 𝔡₁ * selbergWeight K z 𝔡₂ / (Ideal.absNorm (𝔡₁ ⊓ 𝔡₂) : ℝ)
      = ∑ 𝔡₁ ∈ selbergDivisors K z, ∑ 𝔡₂ ∈ selbergDivisors K z, ∑ 𝔩 ∈ selbergDivisors K z,
          if 𝔩 ∣ 𝔡₁ ∧ 𝔩 ∣ 𝔡₂ then selbergPhi K 𝔩 *
            (selbergWeight K z 𝔡₁ / (Ideal.absNorm 𝔡₁ : ℝ)) *
            (selbergWeight K z 𝔡₂ / (Ideal.absNorm 𝔡₂ : ℝ)) else 0 :=
        Finset.sum_congr rfl fun 𝔡₁ h1 ↦ Finset.sum_congr rfl fun 𝔡₂ h2 ↦ hpair 𝔡₁ h1 𝔡₂ h2
    _ = ∑ 𝔩 ∈ selbergDivisors K z, selbergPhi K 𝔩 *
          (∑ 𝔡 ∈ (selbergDivisors K z).filter (fun 𝔡 ↦ 𝔩 ∣ 𝔡),
            selbergWeight K z 𝔡 / (Ideal.absNorm 𝔡 : ℝ)) ^ 2 := by
        rw [Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm, Finset.sum_comm]
        refine Finset.sum_congr rfl fun 𝔩 _ ↦ ?_
        rw [sq, Finset.sum_filter, Finset.sum_mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun 𝔡₁ _ ↦ ?_
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun 𝔡₂ _ ↦ ?_
        by_cases h1 : 𝔩 ∣ 𝔡₁ <;> by_cases h2 : 𝔩 ∣ 𝔡₂ <;> simp [h1, h2]; ring
    _ = ∑ 𝔩 ∈ selbergDivisors K z, (selbergPhi K 𝔩)⁻¹ * ((selbergG K z) ^ 2)⁻¹ :=
        Finset.sum_congr rfl fun 𝔩 h𝔩 ↦ by
          rw [hinner_diag 𝔩 h𝔩, div_pow, ← pow_mul, mul_comm _ 2, pow_mul, neg_one_sq, one_pow,
            mul_pow]; field_simp [hGpos.ne', (selbergPhi_pos 𝔩).ne']
    _ = (selbergG K z)⁻¹ := by rw [← Finset.sum_mul, ← selbergG_def]; field_simp [hGpos.ne']

private theorem geom_sum_inv_le {x : ℝ} (hx : 2 ≤ x) (M : ℕ) :
    ∑ j ∈ Finset.range M, (x⁻¹) ^ (j + 1) ≤ (x - 1)⁻¹ := by
  have hx0 : 0 < x := by linarith
  have hx1 : x⁻¹ ≠ 1 := fun h ↦ by linarith [inv_eq_one.mp h]
  rw [show ∑ j ∈ Finset.range M, (x⁻¹) ^ (j + 1) = x⁻¹ * ∑ j ∈ Finset.range M, (x⁻¹) ^ j by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦ pow_succ' x⁻¹ j, geom_sum_eq hx1]
  have hne1 : x⁻¹ - 1 ≠ 0 := sub_ne_zero.mpr hx1
  have hne2 : x - 1 ≠ 0 := by linarith
  have h1x : 1 - x ≠ 0 := by linarith
  rw [show x⁻¹ * (((x⁻¹) ^ M - 1) / (x⁻¹ - 1)) = (1 - (x⁻¹) ^ M) / (x - 1) by
      field_simp [hx0.ne', hne1, hne2, h1x]; ring,
    div_le_iff₀ (by linarith : 0 < x - 1), inv_mul_cancel₀ hne2]
  linarith [pow_nonneg (inv_nonneg.mpr hx0.le) M]

/-- **Ideal harmonic-sum comparison**: for `1 ≤ z`,
`∑_{𝔞 ≠ ⊥, N(𝔞) ≤ z} N(𝔞)⁻¹ ≤ selbergG K z`. -/
theorem sum_inv_absNorm_le_selbergG {z : ℝ} (_hz : 1 ≤ z) :
    ∑ 𝔞 ∈ idealNormLeFinset K z, (Ideal.absNorm 𝔞 : ℝ)⁻¹ ≤ selbergG K z := by
  let rad : Ideal (𝓞 K) → Ideal (𝓞 K) := fun 𝔞 ↦ ∏ 𝔭 ∈ (normalizedFactors 𝔞).toFinset, 𝔭
  have hrad_mem : ∀ 𝔞 ∈ idealNormLeFinset K z, rad 𝔞 ∈ selbergDivisors K z := fun 𝔞 h𝔞 ↦ by
    have ⟨h𝔞0, h𝔞z⟩ := mem_idealNormLeFinset.mp h𝔞
    have hAp : ∀ 𝔭 ∈ (normalizedFactors 𝔞).toFinset, Prime 𝔭 := fun _ h ↦ prime_of_mem_pf h
    have hdvd : rad 𝔞 ∣ 𝔞 := by
      rw [dvd_iff_pf_subset (prod_primes_ne_bot hAp) (squarefree_prod_primes hAp) h𝔞0,
        pf_prod_primes hAp]
    have hle := Nat.le_of_dvd (Nat.pos_of_ne_zero (mt Ideal.absNorm_eq_zero_iff.mp h𝔞0))
      (map_dvd Ideal.absNorm hdvd)
    exact mem_selbergDivisors.mpr
      ⟨prod_primes_ne_bot hAp, squarefree_prod_primes hAp, le_trans (by exact_mod_cast hle) h𝔞z⟩
  rw [← Finset.sum_fiberwise_of_maps_to hrad_mem, selbergG_def]
  refine Finset.sum_le_sum fun 𝔡 _ ↦ ?_
  let S := (normalizedFactors 𝔡).toFinset; let M : ℕ := ⌊z⌋₊ + 1
  let enc : Ideal (𝓞 K) → (S → ℕ) := fun 𝔞 𝔭 ↦ (normalizedFactors 𝔞).count 𝔭.val - 1
  let fib := (idealNormLeFinset K z).filter (fun 𝔞 ↦ rad 𝔞 = 𝔡)
  let term : S → ℕ → ℝ := fun 𝔭 j ↦ ((Ideal.absNorm 𝔭.val : ℝ)⁻¹) ^ (j + 1)
  have hpf_eq : ∀ 𝔞 ∈ fib, (normalizedFactors 𝔞).toFinset = S := fun 𝔞 h𝔞 ↦ by
    have h1 := pf_prod_primes (T := (normalizedFactors 𝔞).toFinset) (fun _ h ↦ prime_of_mem_pf h)
    change (normalizedFactors (rad 𝔞)).toFinset = (normalizedFactors 𝔞).toFinset at h1
    rw [(Finset.mem_filter.mp h𝔞).2] at h1; exact h1.symm
  have ha_prod : ∀ 𝔞 ∈ fib, 𝔞 = ∏ 𝔭 ∈ S, 𝔭 ^ ((normalizedFactors 𝔞).count 𝔭) := fun 𝔞 h𝔞 ↦ by
    rw [← hpf_eq 𝔞 h𝔞, ← Finset.prod_multiset_count]
    exact (Ideal.prod_normalizedFactors_eq_self
      (mem_idealNormLeFinset.mp (Finset.mem_filter.mp h𝔞).1).1).symm
  have hprod_a : ∀ 𝔞 ∈ fib, (Ideal.absNorm 𝔞 : ℝ)⁻¹ = ∏ 𝔭 : S, term 𝔭 (enc 𝔞 𝔭) := fun 𝔞 h𝔞 ↦ by
    have hnorm_a : (Ideal.absNorm 𝔞 : ℝ) = ∏ 𝔭 : S, (Ideal.absNorm 𝔭.val : ℝ) ^ (enc 𝔞 𝔭 + 1) := by
      conv_lhs => rw [ha_prod 𝔞 h𝔞]
      rw [map_prod, Nat.cast_prod, ← Finset.prod_coe_sort S]
      refine Finset.prod_congr rfl fun 𝔭 _ ↦ ?_
      rw [map_pow, Nat.cast_pow]; dsimp only [enc]
      rw [Nat.sub_add_cancel (Multiset.count_pos.mpr
        (Multiset.mem_toFinset.mp (by rw [hpf_eq 𝔞 h𝔞]; exact 𝔭.property)))]
    rw [hnorm_a, ← Finset.prod_inv_distrib]
    exact Finset.prod_congr rfl fun _ _ ↦ (inv_pow _ _).symm
  have hmaps : ∀ 𝔞 ∈ fib, enc 𝔞 ∈ Fintype.piFinset fun _ : S ↦ Finset.range M := fun 𝔞 h𝔞 ↦ by
    have ⟨h𝔞0, h𝔞z⟩ := mem_idealNormLeFinset.mp (Finset.mem_filter.mp h𝔞).1
    rw [Fintype.mem_piFinset]; intro 𝔭; rw [Finset.mem_range]
    have hpow_dvd : 𝔭.val ^ ((normalizedFactors 𝔞).count 𝔭.val) ∣ 𝔞 := by
      conv_rhs => rw [ha_prod 𝔞 h𝔞]
      exact Finset.dvd_prod_of_mem _ 𝔭.property
    have hle1 : Ideal.absNorm 𝔭.val ^ ((normalizedFactors 𝔞).count 𝔭.val) ≤ Ideal.absNorm 𝔞 := by
      rw [← map_pow]
      exact Nat.le_of_dvd (Nat.pos_of_ne_zero (mt Ideal.absNorm_eq_zero_iff.mp h𝔞0))
        (map_dvd Ideal.absNorm hpow_dvd)
    have hle2 := Nat.lt_two_pow_self (n := (normalizedFactors 𝔞).count 𝔭.val)
    have hle3 := Nat.pow_le_pow_left (two_le_absNorm_of_prime (prime_of_mem_pf 𝔭.property))
      ((normalizedFactors 𝔞).count 𝔭.val)
    have hfloor := Nat.le_floor h𝔞z; dsimp only [enc, M]; omega
  have hinj : Set.InjOn enc ↑fib := fun 𝔞₁ h1 𝔞₂ h2 heq ↦ by
    have h1' := Finset.mem_coe.mp h1; have h2' := Finset.mem_coe.mp h2
    have h10 := (mem_idealNormLeFinset.mp (Finset.mem_filter.mp h1').1).1
    have h20 := (mem_idealNormLeFinset.mp (Finset.mem_filter.mp h2').1).1
    have hpf1 := hpf_eq 𝔞₁ h1'; have hpf2 := hpf_eq 𝔞₂ h2'
    have hnf_eq : normalizedFactors 𝔞₁ = normalizedFactors 𝔞₂ := by
      rw [Multiset.ext]; intro q; by_cases hq : q ∈ S
      · have hc1 : 1 ≤ (normalizedFactors 𝔞₁).count q :=
          Multiset.count_pos.mpr (Multiset.mem_toFinset.mp (by rw [hpf1]; exact hq))
        have hc2 : 1 ≤ (normalizedFactors 𝔞₂).count q :=
          Multiset.count_pos.mpr (Multiset.mem_toFinset.mp (by rw [hpf2]; exact hq))
        have hsub : (normalizedFactors 𝔞₁).count q - 1 = (normalizedFactors 𝔞₂).count q - 1 :=
          congr_fun heq ⟨q, hq⟩
        omega
      · rw [Multiset.count_eq_zero.mpr (by rw [← Multiset.mem_toFinset, hpf1]; exact hq),
          Multiset.count_eq_zero.mpr (by rw [← Multiset.mem_toFinset, hpf2]; exact hq)]
    rw [← Ideal.prod_normalizedFactors_eq_self h10, ← Ideal.prod_normalizedFactors_eq_self h20,
      hnf_eq]
  calc ∑ 𝔞 ∈ fib, (Ideal.absNorm 𝔞 : ℝ)⁻¹
      = ∑ e ∈ fib.image enc, ∏ 𝔭 : S, term 𝔭 (e 𝔭) := by
          rw [Finset.sum_congr rfl hprod_a,
            Finset.sum_image (f := fun e ↦ ∏ 𝔭 : S, term 𝔭 (e 𝔭)) hinj]
    _ ≤ ∑ e ∈ Fintype.piFinset (fun _ : S ↦ Finset.range M), ∏ 𝔭 : S, term 𝔭 (e 𝔭) :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.image_subset_iff.mpr hmaps)
            (fun _ _ _ ↦ Finset.prod_nonneg fun _ _ ↦ by positivity)
    _ = ∏ 𝔭 : S, ∑ j ∈ Finset.range M, term 𝔭 j := Finset.sum_prod_piFinset (Finset.range M) term
    _ ≤ ∏ 𝔭 : S, ((Ideal.absNorm 𝔭.val : ℝ) - 1)⁻¹ :=
          Finset.prod_le_prod₀ (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ by positivity) fun 𝔭 _ ↦
            geom_sum_inv_le
              (by exact_mod_cast two_le_absNorm_of_prime (prime_of_mem_pf 𝔭.property)) M
    _ = (selbergPhi K 𝔡)⁻¹ := by
          rw [selbergPhi_def, ← Finset.prod_inv_distrib, ← Finset.prod_coe_sort S]

/-- **Prime-ideal sieve evaluation**: for `1 ≤ z` and any nonzero prime ideal `𝔭` with
`z < Ideal.absNorm 𝔭.asIdeal`, the Selberg divisor sum at `𝔭` equals `1`. -/
theorem selbergSieveWeight_prime_eq_one {z : ℝ} (hz : 1 ≤ z) {𝔭 : HeightOneSpectrum (𝓞 K)}
    (h𝔭 : z < (Ideal.absNorm 𝔭.asIdeal : ℝ)) :
    (∑ 𝔡 ∈ selbergDivisors K z, if 𝔡 ∣ 𝔭.asIdeal then selbergWeight K z 𝔡 else 0) = 1 := by
  rw [Finset.sum_eq_single (⊤ : Ideal (𝓞 K))]
  · rw [ite_eq_left (by rw [← Ideal.one_eq_top]; exact one_dvd _), selbergWeight_top hz]
  · intro 𝔡 h𝔡 hne; rw [ite_eq_right]; rintro ⟨q, hq⟩
    rcases (Ideal.prime_of_isPrime 𝔭.ne_bot 𝔭.isPrime).irreducible.isUnit_or_isUnit hq with hu | hu
    · exact hne (Ideal.isUnit_iff.mp hu)
    · have hdeq : 𝔡 = 𝔭.asIdeal := by rw [hq, Ideal.isUnit_iff.mp hu, ← Ideal.one_eq_top, mul_one]
      linarith [hdeq ▸ (mem_selbergDivisors.mp h𝔡).2.2]
  · exact fun hnot ↦ absurd (top_mem_selbergDivisors (K := K) hz) hnot

end SelbergSieve

end TauCeti.LFunctions
