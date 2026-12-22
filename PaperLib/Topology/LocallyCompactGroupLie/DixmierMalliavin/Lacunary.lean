module

public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Analysis.Normed.Group.Tannery

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.LinearAlgebra.Lagrange

/-!
# Lacunary Infinite Products and Partial-Fraction Bounds

This module develops the elementary algebraic and series bounds for rapidly growing (lacunary)
sequences $(a_n)_{n \ge 0}$ with $a_0 \ge 1$ and $2 a_n \le a_{n+1}$ used in the one-dimensional
Dixmier–Malliavin kernel construction.

## Main declarations

- `TopologicalGroup.pow_mul_exp_neg_le_factorial`, `TopologicalGroup.lacunary_ge_pow`,
  `TopologicalGroup.lacunary_ge_two_pow`, `TopologicalGroup.lacunary_pos`,
  `TopologicalGroup.lacunary_strictMono`: elementary factorial and lacunary growth bounds.
- `TopologicalGroup.symCoeff`: elementary symmetric coefficients of the infinite product
  $P(z) = \prod_{m=0}^\infty (1 + z / a_m^2)$, with convergence (`tendsto_prod_one_add_div_sq`),
  decay (`symCoeff_le_six_div_sq`), and root vanishing (`tsum_symCoeff_neg_sq_eq_zero`).
- `TopologicalGroup.pfCoeffFin`, `TopologicalGroup.pfCoeff`: finite and limiting partial-fraction
  weights for $\prod_{m < N} (1 + x / a_m^2)^{-1}$, established via Lagrange interpolation
  (`prod_inv_one_add_div_sq_eq_sum_pfCoeffFin`) with geometric decay (`abs_pfCoeff_le`) and
  weighted series bounds (`abs_pfCoeff_mul_tsum_le`).
-/

@[expose] public section

open Filter Set Topology
open scoped Nat

namespace TopologicalGroup

section Lacunary

/-! ### Elementary inequalities and lacunary sequences -/

theorem pow_mul_exp_neg_le_factorial {x : ℝ} (hx : 0 ≤ x) (m : ℕ) :
    x ^ m * Real.exp (-x) ≤ (m ! : ℝ) := by
  have hsum : x ^ m / (m ! : ℝ) ≤ Real.exp x := by
    have h := Real.sum_le_exp_of_nonneg hx (m + 1)
    exact (Finset.single_le_sum (fun i _ ↦ by positivity)
      (Finset.mem_range.mpr (Nat.lt_succ_self m))).trans h
  rw [Real.exp_neg, ← div_eq_mul_inv]
  have hpos : (0 : ℝ) < Real.exp x := Real.exp_pos x
  have hfac : (0 : ℝ) < (m ! : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos m)
  rw [div_le_iff₀ hpos]
  calc x ^ m = (x ^ m / (m ! : ℝ)) * (m ! : ℝ) := by field_simp
    _ ≤ Real.exp x * (m ! : ℝ) := mul_le_mul_of_nonneg_right hsum hfac.le
    _ = (m ! : ℝ) * Real.exp x := mul_comm _ _

private lemma one_sub_sum_le_prod_one_sub {ι : Type*} (s : Finset ι) {f : ι → ℝ}
    (hf0 : ∀ i ∈ s, 0 ≤ f i) (hf1 : ∀ i ∈ s, f i ≤ 1) :
    1 - ∑ i ∈ s, f i ≤ ∏ i ∈ s, (1 - f i) := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.prod_insert ha]
    have ha0 : 0 ≤ f a := hf0 a (Finset.mem_insert_self a s)
    have ha1 : f a ≤ 1 := hf1 a (Finset.mem_insert_self a s)
    have hs : 1 - ∑ i ∈ s, f i ≤ ∏ i ∈ s, (1 - f i) :=
      ih (fun i hi ↦ hf0 i (Finset.mem_insert_of_mem hi))
        (fun i hi ↦ hf1 i (Finset.mem_insert_of_mem hi))
    have hsum_nn : 0 ≤ ∑ i ∈ s, f i :=
      Finset.sum_nonneg fun i hi ↦ hf0 i (Finset.mem_insert_of_mem hi)
    calc 1 - (f a + ∑ i ∈ s, f i)
        ≤ (1 - f a) * (1 - ∑ i ∈ s, f i) := by nlinarith
      _ ≤ (1 - f a) * ∏ i ∈ s, (1 - f i) := mul_le_mul_of_nonneg_left hs (by linarith)

private lemma exp_third_le_two : Real.exp (1 / 3 : ℝ) ≤ 2 := by
  have hlt : Real.exp 1 < 2.7182818286 := Real.exp_one_lt_d9
  have hpow : Real.exp (1 / 3 : ℝ) ^ 3 = Real.exp 1 := by
    rw [← Real.exp_natCast_mul]; norm_num
  nlinarith [Real.exp_pos (1 / 3 : ℝ), sq_nonneg (Real.exp (1 / 3 : ℝ) - 2)]

theorem lacunary_ge_pow {a : ℕ → ℝ} (ha2 : ∀ n, 2 * a n ≤ a (n + 1)) :
    ∀ n k, (2 : ℝ) ^ k * a n ≤ a (n + k) := by
  intro n k
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', mul_assoc, ← Nat.add_assoc]
    exact (mul_le_mul_of_nonneg_left ih (by norm_num)).trans (ha2 (n + k))

theorem lacunary_ge_two_pow {a : ℕ → ℝ} (ha0 : 1 ≤ a 0) (ha2 : ∀ n, 2 * a n ≤ a (n + 1))
    (n : ℕ) : (2 : ℝ) ^ n ≤ a n := by
  have h := lacunary_ge_pow ha2 0 n
  rw [zero_add] at h
  have h1 : (2 : ℝ) ^ n * 1 ≤ (2 : ℝ) ^ n * a 0 :=
    mul_le_mul_of_nonneg_left ha0 (by positivity)
  linarith

theorem lacunary_pos {a : ℕ → ℝ} (ha0 : 1 ≤ a 0) (ha2 : ∀ n, 2 * a n ≤ a (n + 1))
    (n : ℕ) : 0 < a n :=
  lt_of_lt_of_le (by positivity) (lacunary_ge_two_pow ha0 ha2 n)

theorem lacunary_strictMono {a : ℕ → ℝ} (ha0 : 1 ≤ a 0) (ha2 : ∀ n, 2 * a n ≤ a (n + 1)) :
    StrictMono a :=
  strictMono_nat_of_lt_succ fun n ↦ by linarith [lacunary_pos ha0 ha2 n, ha2 n]

private lemma lacunary_sq_div_le {a : ℕ → ℝ} (ha0 : 1 ≤ a 0) (ha2 : ∀ n, 2 * a n ≤ a (n + 1))
    {i j : ℕ} (hij : i ≤ j) :
    a i ^ 2 / a j ^ 2 ≤ (1 / 4 : ℝ) ^ (j - i) := by
  have hge := lacunary_ge_pow ha2 i (j - i)
  rw [Nat.add_sub_cancel' hij] at hge
  have hpos_i : 0 < a i := lacunary_pos ha0 ha2 i
  have hpos_j : 0 < a j := lacunary_pos ha0 ha2 j
  have hsq : ((2 : ℝ) ^ (j - i)) ^ 2 * a i ^ 2 ≤ a j ^ 2 := by
    calc ((2 : ℝ) ^ (j - i)) ^ 2 * a i ^ 2
        = ((2 : ℝ) ^ (j - i) * a i) ^ 2 := by ring
      _ ≤ a j ^ 2 := by nlinarith [show (0 : ℝ) ≤ (2 : ℝ) ^ (j - i) * a i by positivity]
  have h4 : (4 : ℝ) ^ (j - i) = ((2 : ℝ) ^ (j - i)) ^ 2 := by
    rw [← pow_mul, mul_comm, pow_mul]; norm_num
  have hpos_j2 : 0 < a j ^ 2 := pow_pos hpos_j 2
  have hpos_4 : (0 : ℝ) < 4 ^ (j - i) := by positivity
  rw [div_le_iff₀ hpos_j2, one_div, inv_pow, mul_comm, ← div_eq_mul_inv, le_div_iff₀ hpos_4,
    mul_comm]
  exact h4 ▸ hsq

private lemma lacunary_sum_Ioo_div_le {a : ℕ → ℝ} (ha0 : 1 ≤ a 0)
    (ha2 : ∀ n, 2 * a n ≤ a (n + 1)) (n N : ℕ) :
    ∑ m ∈ Finset.Ioo n N, a n ^ 2 / a m ^ 2 ≤ 1 / 3 := by
  calc ∑ m ∈ Finset.Ioo n N, a n ^ 2 / a m ^ 2
      ≤ ∑ m ∈ Finset.Ioo n N, (1 / 4 : ℝ) ^ (m - n) :=
        Finset.sum_le_sum fun m hm ↦ lacunary_sq_div_le ha0 ha2 (Finset.mem_Ioo.mp hm).1.le
    _ = ∑ r ∈ Finset.range (N - n - 1), (1 / 4 : ℝ) ^ (r + 1) := by
        refine Finset.sum_bij (fun m _ ↦ m - n - 1) (fun m hm ↦ ?_) (fun m₁ hm₁ m₂ hm₂ h ↦ ?_)
          (fun r hr ↦ ⟨r + n + 1, ?_, by omega⟩) (fun m hm ↦ ?_)
        · simp only [Finset.mem_Ioo] at hm; exact Finset.mem_range.mpr (by omega)
        · simp only [Finset.mem_Ioo] at hm₁ hm₂; omega
        · simp only [Finset.mem_range] at hr; exact Finset.mem_Ioo.mpr ⟨by omega, by omega⟩
        · simp only [Finset.mem_Ioo] at hm; congr 1; omega
    _ = (1 / 4 : ℝ) * ∑ r ∈ Finset.range (N - n - 1), (1 / 4 : ℝ) ^ r := by
        simp_rw [pow_succ', Finset.mul_sum]
    _ ≤ (1 / 4 : ℝ) * ∑' r : ℕ, (1 / 4 : ℝ) ^ r := mul_le_mul_of_nonneg_left
        ((summable_geometric_of_lt_one (by norm_num) (by norm_num)).sum_le_tsum _
          (fun _ _ ↦ by positivity)) (by norm_num)
    _ = 1 / 3 := by
        rw [tsum_geometric_of_lt_one (by norm_num) (by norm_num)]; norm_num

private lemma lacunary_sum_range_div_le {a : ℕ → ℝ} (ha0 : 1 ≤ a 0)
    (ha2 : ∀ n, 2 * a n ≤ a (n + 1)) (n : ℕ) :
    ∑ m ∈ Finset.range n, a m ^ 2 / a n ^ 2 ≤ 1 / 3 := by
  calc ∑ m ∈ Finset.range n, a m ^ 2 / a n ^ 2
      ≤ ∑ m ∈ Finset.range n, (1 / 4 : ℝ) ^ (n - m) :=
        Finset.sum_le_sum fun m hm ↦ lacunary_sq_div_le ha0 ha2 (Finset.mem_range.mp hm).le
    _ = ∑ r ∈ Finset.range n, (1 / 4 : ℝ) ^ (r + 1) := by
        refine Finset.sum_bij (fun m _ ↦ n - 1 - m) (fun m hm ↦ ?_) (fun m₁ hm₁ m₂ hm₂ h ↦ ?_)
          (fun r hr ↦ ⟨n - 1 - r, ?_, by simp at hr; omega⟩) (fun m hm ↦ ?_)
        · simp at hm; exact Finset.mem_range.mpr (by omega)
        · simp at hm₁ hm₂; omega
        · simp at hr; exact Finset.mem_range.mpr (by omega)
        · simp at hm; congr 1; omega
    _ = (1 / 4 : ℝ) * ∑ r ∈ Finset.range n, (1 / 4 : ℝ) ^ r := by
        simp_rw [pow_succ', Finset.mul_sum]
    _ ≤ (1 / 4 : ℝ) * ∑' r : ℕ, (1 / 4 : ℝ) ^ r := mul_le_mul_of_nonneg_left
        ((summable_geometric_of_lt_one (by norm_num) (by norm_num)).sum_le_tsum _
          (fun _ _ ↦ by positivity)) (by norm_num)
    _ = 1 / 3 := by
        rw [tsum_geometric_of_lt_one (by norm_num) (by norm_num)]; norm_num

private lemma lacunary_inv_sq_le {a : ℕ → ℝ} (ha0 : 1 ≤ a 0) (ha2 : ∀ n, 2 * a n ≤ a (n + 1))
    (n : ℕ) : (a n ^ 2)⁻¹ ≤ (1 / 4 : ℝ) ^ n := by
  have h2 : (2 : ℝ) ^ n ≤ a n := lacunary_ge_two_pow ha0 ha2 n
  have hsq : ((2 : ℝ) ^ n) ^ 2 ≤ a n ^ 2 := by
    nlinarith [show (0 : ℝ) ≤ (2 : ℝ) ^ n by positivity]
  have h4 : (4 : ℝ) ^ n = ((2 : ℝ) ^ n) ^ 2 := by rw [← pow_mul, mul_comm, pow_mul]; norm_num
  rw [one_div, inv_pow]
  exact inv_anti₀ (by positivity) (h4 ▸ hsq)

private lemma lacunary_summable_inv_sq {a : ℕ → ℝ} (ha0 : 1 ≤ a 0)
    (ha2 : ∀ n, 2 * a n ≤ a (n + 1)) :
    Summable fun n : ℕ ↦ (a n ^ 2)⁻¹ :=
  (summable_geometric_of_lt_one (by norm_num) (by norm_num : (1 / 4 : ℝ) < 1)).of_nonneg_of_le
    (fun _ ↦ by positivity) (lacunary_inv_sq_le ha0 ha2)

private lemma lacunary_tsum_inv_sq_le {a : ℕ → ℝ} (ha0 : 1 ≤ a 0)
    (ha2 : ∀ n, 2 * a n ≤ a (n + 1)) :
    (∑' n : ℕ, (a n ^ 2)⁻¹) ≤ 4 / 3 := by
  have hgeo : (∑' n : ℕ, (1 / 4 : ℝ) ^ n) = 4 / 3 := by
    rw [tsum_geometric_of_lt_one (by norm_num) (by norm_num)]; norm_num
  rw [← hgeo]
  exact (lacunary_summable_inv_sq ha0 ha2).tsum_le_tsum (lacunary_inv_sq_le ha0 ha2)
    (summable_geometric_of_lt_one (by norm_num) (by norm_num))

private lemma lacunary_prod_one_add_inv_sq_le {a : ℕ → ℝ} (ha0 : 1 ≤ a 0)
    (ha2 : ∀ n, 2 * a n ≤ a (n + 1)) (N : ℕ) :
    (∏ m ∈ Finset.range N, (1 + (a m ^ 2)⁻¹)) ≤ 4 := by
  have h1 : ∏ m ∈ Finset.range N, (1 + (a m ^ 2)⁻¹) ≤
      Real.exp (∑ m ∈ Finset.range N, (a m ^ 2)⁻¹) :=
    Real.prod_one_add_le_exp_sum (Finset.range N) (fun _ ↦ by positivity)
  have hsum : ∑ m ∈ Finset.range N, (a m ^ 2)⁻¹ ≤ 4 / 3 :=
    ((lacunary_summable_inv_sq ha0 ha2).sum_le_tsum (Finset.range N)
      (fun _ _ ↦ by positivity)).trans (lacunary_tsum_inv_sq_le ha0 ha2)
  have hexp : Real.exp (4 / 3 : ℝ) ≤ 4 := by
    have hlt : Real.exp 1 < 2.7182818286 := Real.exp_one_lt_d9
    have hpow : Real.exp (4 / 3 : ℝ) ^ 3 = Real.exp 4 := by
      rw [← Real.exp_natCast_mul]; norm_num
    have h4 : Real.exp 4 = Real.exp 1 ^ 4 := by
      rw [← Real.exp_natCast_mul]; norm_num
    have hlt64 : Real.exp (4 / 3 : ℝ) ^ 3 < 4 ^ 3 := by
      rw [hpow, h4]
      have h1_pos : (0 : ℝ) ≤ Real.exp 1 := (Real.exp_pos 1).le
      have hsq : Real.exp 1 ^ 2 < 2.7182818286 ^ 2 := by nlinarith
      have hq : Real.exp 1 ^ 4 < (2.7182818286 ^ 2) ^ 2 := by nlinarith [sq_nonneg (Real.exp 1)]
      linarith [show (2.7182818286 ^ 2 : ℝ) ^ 2 < 4 ^ 3 by norm_num]
    nlinarith [Real.exp_pos (4 / 3 : ℝ), sq_nonneg (Real.exp (4 / 3 : ℝ) - 4)]
  exact h1.trans ((Real.exp_le_exp.mpr hsum).trans hexp)

/-! ### Elementary symmetric coefficients and infinite product expansion -/

private noncomputable def symCoeffFin (a : ℕ → ℝ) (N k : ℕ) : ℝ :=
  ∑ S ∈ (Finset.range N).powersetCard k, (∏ m ∈ S, a m ^ 2)⁻¹

private lemma symCoeffFin_nonneg (a : ℕ → ℝ) (N k : ℕ) : 0 ≤ symCoeffFin a N k :=
  Finset.sum_nonneg fun _ _ ↦ by positivity

private lemma symCoeffFin_zero (a : ℕ → ℝ) (N : ℕ) : symCoeffFin a N 0 = 1 := by
  simp [symCoeffFin]

private lemma symCoeffFin_mono (a : ℕ → ℝ) (k : ℕ) : Monotone fun N ↦ symCoeffFin a N k := by
  intro N₁ N₂ hN
  refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun _ _ _ ↦ by positivity
  exact Finset.powersetCard_mono (Finset.range_mono hN)

private lemma symCoeffFin_eq_zero_of_lt (a : ℕ → ℝ) {N k : ℕ} (hk : N < k) :
    symCoeffFin a N k = 0 := by
  unfold symCoeffFin
  have hempty : (Finset.range N).powersetCard k = ∅ := by
    rw [Finset.powersetCard_eq_empty]
    simpa using hk
  rw [hempty, Finset.sum_empty]

private lemma prod_one_add_div_sq_eq_sum_symCoeffFin {𝕜 : Type*} [Field 𝕜] [Algebra ℝ 𝕜]
    (a : ℕ → ℝ) (N : ℕ) (z : 𝕜) :
    ∏ m ∈ Finset.range N, (1 + z * algebraMap ℝ 𝕜 ((a m ^ 2)⁻¹)) =
      ∑ k ∈ Finset.range (N + 1), algebraMap ℝ 𝕜 (symCoeffFin a N k) * z ^ k := by
  rw [Finset.prod_one_add]
  have hfib : ∀ S ∈ (Finset.range N).powerset,
      (∏ m ∈ S, z * algebraMap ℝ 𝕜 ((a m ^ 2)⁻¹)) =
        algebraMap ℝ 𝕜 ((∏ m ∈ S, a m ^ 2)⁻¹) * z ^ S.card := by
    intro S _
    rw [Finset.prod_mul_distrib, Finset.prod_const, ← map_prod, ← Finset.prod_inv_distrib,
      mul_comm]
  rw [Finset.sum_congr rfl hfib]
  rw [← Finset.sum_fiberwise_of_maps_to (g := Finset.card) (t := Finset.range (N + 1))
    (fun S hS ↦ Finset.mem_range.mpr (Nat.lt_succ_of_le
      ((Finset.card_le_card (Finset.mem_powerset.mp hS)).trans (by simp))))]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hfilt : {S ∈ (Finset.range N).powerset | S.card = k} =
      (Finset.range N).powersetCard k := by
    ext S; simp [Finset.mem_powersetCard]
  rw [hfilt, symCoeffFin, map_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun S hS ↦ ?_
  rw [(Finset.mem_powersetCard.mp hS).2]

private lemma symCoeffFin_le_six_div_sq {a : ℕ → ℝ} (ha0 : 1 ≤ a 0)
    (ha2 : ∀ n, 2 * a n ≤ a (n + 1)) (N : ℕ) {k : ℕ} (hk : 1 ≤ k) :
    symCoeffFin a N k ≤ 6 / a (k - 1) ^ 2 := by
  classical
  have hpart : symCoeffFin a N k ≤
      ∑ m ∈ Finset.Ico (k - 1) N, (a m ^ 2)⁻¹ * ∏ j ∈ Finset.range m, (1 + (a j ^ 2)⁻¹) := by
    unfold symCoeffFin
    have hmaps : ∀ S ∈ (Finset.range N).powersetCard k,
        (if hne : S.Nonempty then S.max' hne else 0) ∈ Finset.Ico (k - 1) N := by
      intro S hS
      obtain ⟨hSsub, hScard⟩ := Finset.mem_powersetCard.mp hS
      have hne : S.Nonempty := Finset.card_pos.mp (by omega)
      simp only [hne, ↓reduceDIte, Finset.mem_Ico]
      have hmax_lt : S.max' hne < N := Finset.mem_range.mp (hSsub (Finset.max'_mem S hne))
      have hsub_rng : S ⊆ Finset.range (S.max' hne + 1) := fun j hj ↦
        Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.le_max' S j hj))
      have hcard_le : k ≤ S.max' hne + 1 := by
        simpa [hScard] using Finset.card_le_card hsub_rng
      exact ⟨by omega, hmax_lt⟩
    rw [← Finset.sum_fiberwise_of_maps_to hmaps]
    refine Finset.sum_le_sum fun m _ ↦ ?_
    rw [Finset.prod_one_add, Finset.mul_sum]
    let fib : Finset (Finset ℕ) :=
      {S ∈ (Finset.range N).powersetCard k | (if hne : S.Nonempty then S.max' hne else 0) = m}
    let f : Finset ℕ → Finset ℕ := fun S ↦ S.erase m
    have hfinj : Set.InjOn f fib := by
      intro S₁ hS₁ S₂ hS₂ hfeq
      obtain ⟨hS₁p, hS₁m⟩ := Finset.mem_filter.mp (Finset.mem_coe.mp hS₁)
      obtain ⟨hS₂p, hS₂m⟩ := Finset.mem_filter.mp (Finset.mem_coe.mp hS₂)
      have hcard₁ : S₁.card = k := (Finset.mem_powersetCard.mp hS₁p).2
      have hcard₂ : S₂.card = k := (Finset.mem_powersetCard.mp hS₂p).2
      have hne₁ : S₁.Nonempty := Finset.card_pos.mp (by omega)
      have hne₂ : S₂.Nonempty := Finset.card_pos.mp (by omega)
      simp only [hne₁, ↓reduceDIte] at hS₁m
      simp only [hne₂, ↓reduceDIte] at hS₂m
      have hm₁ : m ∈ S₁ := hS₁m ▸ Finset.max'_mem S₁ hne₁
      have hm₂ : m ∈ S₂ := hS₂m ▸ Finset.max'_mem S₂ hne₂
      calc S₁ = insert m (S₁.erase m) := (Finset.insert_erase hm₁).symm
        _ = insert m (S₂.erase m) := congrArg (insert m) hfeq
        _ = S₂ := Finset.insert_erase hm₂
    have hfsub : fib.image f ⊆ (Finset.range m).powerset := by
      intro T hT
      obtain ⟨S, hS, rfl⟩ := Finset.mem_image.mp hT
      obtain ⟨hSp, hSm⟩ := Finset.mem_filter.mp hS
      have hcard : S.card = k := (Finset.mem_powersetCard.mp hSp).2
      have hne : S.Nonempty := Finset.card_pos.mp (by omega)
      simp only [hne, ↓reduceDIte] at hSm
      rw [Finset.mem_powerset]
      intro j hj
      obtain ⟨hjm, hjS⟩ := Finset.mem_erase.mp hj
      exact Finset.mem_range.mpr (lt_of_le_of_ne (hSm ▸ Finset.le_max' S j hjS) hjm)
    have hval : ∀ S ∈ fib, (∏ j ∈ S, a j ^ 2)⁻¹ = (a m ^ 2)⁻¹ * ∏ j ∈ f S, (a j ^ 2)⁻¹ := by
      intro S hS
      obtain ⟨hSp, hSm⟩ := Finset.mem_filter.mp hS
      have hcard : S.card = k := (Finset.mem_powersetCard.mp hSp).2
      have hne : S.Nonempty := Finset.card_pos.mp (by omega)
      simp only [hne, ↓reduceDIte] at hSm
      have hmS : m ∈ S := hSm ▸ Finset.max'_mem S hne
      rw [← Finset.mul_prod_erase S (fun j ↦ a j ^ 2) hmS, mul_inv, Finset.prod_inv_distrib]
    change ∑ S ∈ fib, (∏ j ∈ S, a j ^ 2)⁻¹ ≤ _
    rw [Finset.sum_congr rfl hval,
      ← Finset.sum_image (f := fun T ↦ (a m ^ 2)⁻¹ * ∏ j ∈ T, (a j ^ 2)⁻¹)
        (fun S₁ h₁ S₂ h₂ ↦ hfinj h₁ h₂)]
    exact Finset.sum_le_sum_of_subset_of_nonneg hfsub fun _ _ _ ↦ by positivity
  have hstep2 : ∑ m ∈ Finset.Ico (k - 1) N, (a m ^ 2)⁻¹ * ∏ j ∈ Finset.range m, (1 + (a j ^ 2)⁻¹) ≤
      4 * ∑ m ∈ Finset.Ico (k - 1) N, (a m ^ 2)⁻¹ := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun m _ ↦ ?_
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_right (lacunary_prod_one_add_inv_sq_le ha0 ha2 m) (by positivity)
  have htail : ∑ m ∈ Finset.Ico (k - 1) N, (a m ^ 2)⁻¹ ≤ (4 / 3 : ℝ) / a (k - 1) ^ 2 := by
    have hterm : ∀ m ∈ Finset.Ico (k - 1) N,
        (a m ^ 2)⁻¹ ≤ (a (k - 1) ^ 2)⁻¹ * (1 / 4 : ℝ) ^ (m - (k - 1)) := by
      intro m hm
      have hdiv := lacunary_sq_div_le ha0 ha2 (Finset.mem_Ico.mp hm).1
      have hpos_k : 0 < a (k - 1) ^ 2 := pow_pos (lacunary_pos ha0 ha2 (k - 1)) 2
      have hre : (a m ^ 2)⁻¹ = (a (k - 1) ^ 2)⁻¹ * (a (k - 1) ^ 2 / a m ^ 2) := by
        rw [div_eq_mul_inv, ← mul_assoc, inv_mul_cancel₀ hpos_k.ne', one_mul]
      rw [hre]
      exact mul_le_mul_of_nonneg_left hdiv (by positivity)
    calc ∑ m ∈ Finset.Ico (k - 1) N, (a m ^ 2)⁻¹
        ≤ ∑ m ∈ Finset.Ico (k - 1) N, (a (k - 1) ^ 2)⁻¹ * (1 / 4 : ℝ) ^ (m - (k - 1)) :=
          Finset.sum_le_sum hterm
      _ = (a (k - 1) ^ 2)⁻¹ * ∑ m ∈ Finset.Ico (k - 1) N, (1 / 4 : ℝ) ^ (m - (k - 1)) := by
          rw [Finset.mul_sum]
      _ ≤ (a (k - 1) ^ 2)⁻¹ * ∑' r : ℕ, (1 / 4 : ℝ) ^ r := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          have hsub : ∑ m ∈ Finset.Ico (k - 1) N, (1 / 4 : ℝ) ^ (m - (k - 1)) =
              ∑ r ∈ Finset.range (N - (k - 1)), (1 / 4 : ℝ) ^ r := by
            refine Finset.sum_bij (fun m _ ↦ m - (k - 1)) (fun m hm ↦ ?_)
              (fun m₁ hm₁ m₂ hm₂ h ↦ ?_)
              (fun r hr ↦ ⟨r + (k - 1), ?_, Nat.add_sub_cancel r (k - 1)⟩) (fun _ _ ↦ rfl)
            · simp only [Finset.mem_Ico] at hm; exact Finset.mem_range.mpr (by omega)
            · simp only [Finset.mem_Ico] at hm₁ hm₂; omega
            · simp only [Finset.mem_range] at hr; exact Finset.mem_Ico.mpr ⟨by omega, by omega⟩
          rw [hsub]
          exact (summable_geometric_of_lt_one (by norm_num) (by norm_num)).sum_le_tsum _
            (fun _ _ ↦ by positivity)
      _ = (4 / 3 : ℝ) / a (k - 1) ^ 2 := by
          rw [tsum_geometric_of_lt_one (by norm_num) (by norm_num), div_eq_mul_inv]
          ring
  calc symCoeffFin a N k
      ≤ 4 * ((4 / 3 : ℝ) / a (k - 1) ^ 2) := hpart.trans (hstep2.trans
        (mul_le_mul_of_nonneg_left htail (by norm_num)))
    _ = (4 * (4 / 3 : ℝ)) / a (k - 1) ^ 2 := by ring
    _ ≤ 6 / a (k - 1) ^ 2 := div_le_div_of_nonneg_right (by norm_num) (sq_nonneg _)

/-- Elementary symmetric coefficient
$c_k = \sum_{i_1 < \dots < i_k} a_{i_1}^{-2} \cdots a_{i_k}^{-2}$ of the lacunary infinite product
$\prod_{m=0}^\infty (1 + z / a_m^2)$. -/
noncomputable def symCoeff (a : ℕ → ℝ) (k : ℕ) : ℝ :=
  ⨆ N : ℕ, ∑ S ∈ (Finset.range N).powersetCard k, (∏ m ∈ S, a m ^ 2)⁻¹

private lemma symCoeff_bddAbove {a : ℕ → ℝ} (ha0 : 1 ≤ a 0) (ha2 : ∀ n, 2 * a n ≤ a (n + 1))
    (k : ℕ) : BddAbove (Set.range fun N ↦ symCoeffFin a N k) := by
  by_cases hk : k = 0
  · subst hk; exact ⟨1, by rintro _ ⟨N, rfl⟩; simp [symCoeffFin_zero]⟩
  · exact ⟨6 / a (k - 1) ^ 2, by
      rintro _ ⟨N, rfl⟩
      exact symCoeffFin_le_six_div_sq ha0 ha2 N (Nat.one_le_iff_ne_zero.mpr hk)⟩

private lemma tendsto_symCoeffFin {a : ℕ → ℝ} (ha0 : 1 ≤ a 0) (ha2 : ∀ n, 2 * a n ≤ a (n + 1))
    (k : ℕ) : Tendsto (fun N ↦ symCoeffFin a N k) atTop (𝓝 (symCoeff a k)) :=
  tendsto_atTop_ciSup (symCoeffFin_mono a k) (symCoeff_bddAbove ha0 ha2 k)

private lemma symCoeffFin_le_symCoeff {a : ℕ → ℝ} (ha0 : 1 ≤ a 0)
    (ha2 : ∀ n, 2 * a n ≤ a (n + 1)) (N k : ℕ) : symCoeffFin a N k ≤ symCoeff a k :=
  le_ciSup (symCoeff_bddAbove ha0 ha2 k) N

theorem symCoeff_nonneg {a : ℕ → ℝ} (ha0 : 1 ≤ a 0) (ha2 : ∀ n, 2 * a n ≤ a (n + 1))
    (k : ℕ) : 0 ≤ symCoeff a k :=
  (symCoeffFin_nonneg a 0 k).trans (symCoeffFin_le_symCoeff ha0 ha2 0 k)

@[simp]
theorem symCoeff_zero {a : ℕ → ℝ} (ha0 : 1 ≤ a 0) (ha2 : ∀ n, 2 * a n ≤ a (n + 1)) :
    symCoeff a 0 = 1 :=
  tendsto_nhds_unique (tendsto_symCoeffFin ha0 ha2 0) (by simp [symCoeffFin_zero])

theorem symCoeff_le_six_div_sq {a : ℕ → ℝ} (ha0 : 1 ≤ a 0)
    (ha2 : ∀ n, 2 * a n ≤ a (n + 1)) {k : ℕ} (hk : 1 ≤ k) :
    symCoeff a k ≤ 6 / a (k - 1) ^ 2 :=
  ciSup_le fun N ↦ symCoeffFin_le_six_div_sq ha0 ha2 N hk

theorem summable_symCoeff_mul_pow {a : ℕ → ℝ} (ha0 : 1 ≤ a 0)
    (ha2 : ∀ n, 2 * a n ≤ a (n + 1)) (x : ℝ) :
    Summable fun k : ℕ ↦ symCoeff a k * |x| ^ k := by
  refine summable_of_sum_le (c := Real.exp (|x| * (4 / 3)))
    (fun k ↦ mul_nonneg (symCoeff_nonneg ha0 ha2 k) (by positivity)) fun s ↦ ?_
  have htend : Tendsto (fun N ↦ ∑ k ∈ s, symCoeffFin a N k * |x| ^ k) atTop
      (𝓝 (∑ k ∈ s, symCoeff a k * |x| ^ k)) :=
    tendsto_finsetSum s fun k _ ↦ (tendsto_symCoeffFin ha0 ha2 k).mul tendsto_const_nhds
  refine le_of_tendsto htend (Eventually.of_forall fun N ↦ ?_)
  have hle_fin : ∑ k ∈ s, symCoeffFin a N k * |x| ^ k ≤
      ∑ k ∈ Finset.range (N + 1), symCoeffFin a N k * |x| ^ k := by
    have hsplit : ∑ k ∈ s, symCoeffFin a N k * |x| ^ k =
        ∑ k ∈ s ∩ Finset.range (N + 1), symCoeffFin a N k * |x| ^ k := by
      refine (Finset.sum_subset Finset.inter_subset_left fun k hk hnot ↦ ?_).symm
      have hgt : N < k := by
        by_contra hle
        exact hnot (Finset.mem_inter.mpr ⟨hk, Finset.mem_range.mpr (by omega)⟩)
      rw [symCoeffFin_eq_zero_of_lt a hgt, zero_mul]
    rw [hsplit]
    exact Finset.sum_le_sum_of_subset_of_nonneg Finset.inter_subset_right
      fun k _ _ ↦ mul_nonneg (symCoeffFin_nonneg a N k) (by positivity)
  have hprod := (prod_one_add_div_sq_eq_sum_symCoeffFin (𝕜 := ℝ) a N |x|).symm
  simp only [Algebra.algebraMap_self, RingHom.id_apply] at hprod
  refine hle_fin.trans (hprod ▸ ?_)
  refine (Real.prod_one_add_le_exp_sum (Finset.range N) fun _ ↦ by positivity).trans ?_
  apply Real.exp_le_exp.mpr
  rw [← Finset.mul_sum]
  exact mul_le_mul_of_nonneg_left
    (((lacunary_summable_inv_sq ha0 ha2).sum_le_tsum (Finset.range N)
      (fun _ _ ↦ by positivity)).trans (lacunary_tsum_inv_sq_le ha0 ha2))
    (abs_nonneg x)

theorem tendsto_prod_one_add_div_sq {a : ℕ → ℝ} (ha0 : 1 ≤ a 0)
    (ha2 : ∀ n, 2 * a n ≤ a (n + 1)) (z : ℝ) :
    Tendsto (fun N : ℕ ↦ ∏ m ∈ Finset.range N, (1 + z / a m ^ 2)) atTop
      (𝓝 (∑' k : ℕ, symCoeff a k * z ^ k)) := by
  have heq : ∀ N : ℕ, (∏ m ∈ Finset.range N, (1 + z / a m ^ 2)) =
      ∑' k : ℕ, symCoeffFin a N k * z ^ k := by
    intro N
    have h1 := prod_one_add_div_sq_eq_sum_symCoeffFin (𝕜 := ℝ) a N z
    simp only [Algebra.algebraMap_self, RingHom.id_apply, ← div_eq_mul_inv] at h1
    rw [h1, tsum_eq_sum fun k hk ↦ ?_]
    rw [symCoeffFin_eq_zero_of_lt a (by simp at hk; omega), zero_mul]
  simp_rw [heq]
  refine tendsto_tsum_of_dominated_convergence (summable_symCoeff_mul_pow ha0 ha2 z)
    (fun k ↦ (tendsto_symCoeffFin ha0 ha2 k).mul tendsto_const_nhds)
    (Eventually.of_forall fun N k ↦ ?_)
  rw [Real.norm_eq_abs, abs_mul, abs_pow, abs_of_nonneg (symCoeffFin_nonneg a N k)]
  exact mul_le_mul_of_nonneg_right (symCoeffFin_le_symCoeff ha0 ha2 N k) (by positivity)

theorem tsum_symCoeff_neg_sq_eq_zero {a : ℕ → ℝ} (ha0 : 1 ≤ a 0)
    (ha2 : ∀ n, 2 * a n ≤ a (n + 1)) (n : ℕ) :
    (∑' k : ℕ, symCoeff a k * (-(a n ^ 2)) ^ k) = 0 := by
  have ht := tendsto_prod_one_add_div_sq ha0 ha2 (-(a n ^ 2))
  have hzero : ∀ᶠ N in atTop, (∏ m ∈ Finset.range N, (1 + (-(a n ^ 2)) / a m ^ 2)) = 0 := by
    filter_upwards [eventually_gt_atTop n] with N hN
    refine Finset.prod_eq_zero (Finset.mem_range.mpr hN) ?_
    have hpos : a n ^ 2 ≠ 0 := (pow_pos (lacunary_pos ha0 ha2 n) 2).ne'
    rw [neg_div, div_self hpos, add_neg_cancel]
  exact tendsto_nhds_unique ht (tendsto_const_nhds.congr' (hzero.mono fun _ h ↦ h.symm))

/-! ### Partial-fraction weights and bounds -/

/-- Finite partial-fraction weight $\prod_{m < N,\, m \ne n} (1 - a_n^2 / a_m^2)^{-1}$. -/
noncomputable def pfCoeffFin (a : ℕ → ℝ) (N n : ℕ) : ℝ :=
  ∏ m ∈ (Finset.range N).erase n, (1 - a n ^ 2 / a m ^ 2)⁻¹

private lemma pfCoeffFin_eq_split {a : ℕ → ℝ} (N n : ℕ) (hn : n < N) :
    pfCoeffFin a N n =
      (∏ m ∈ Finset.range n, (1 - a n ^ 2 / a m ^ 2)⁻¹) *
      (∏ m ∈ Finset.Ioo n N, (1 - a n ^ 2 / a m ^ 2)⁻¹) := by
  unfold pfCoeffFin
  have hunion : (Finset.range N).erase n = Finset.range n ∪ Finset.Ioo n N := by
    ext m
    simp only [Finset.mem_erase, Finset.mem_range, Finset.mem_union, Finset.mem_Ioo]
    omega
  have hdisj : Disjoint (Finset.range n) (Finset.Ioo n N) := by
    rw [Finset.disjoint_left]
    intro m hm1 hm2
    simp only [Finset.mem_range, Finset.mem_Ioo] at hm1 hm2
    omega
  rw [hunion, Finset.prod_union hdisj]

private lemma prod_Ioo_one_sub_ge_two_thirds {a : ℕ → ℝ} (ha0 : 1 ≤ a 0)
    (ha2 : ∀ n, 2 * a n ≤ a (n + 1)) (n N : ℕ) :
    (2 / 3 : ℝ) ≤ ∏ m ∈ Finset.Ioo n N, (1 - a n ^ 2 / a m ^ 2) := by
  have h1 := one_sub_sum_le_prod_one_sub (Finset.Ioo n N) (f := fun m ↦ a n ^ 2 / a m ^ 2)
    (fun _ _ ↦ by positivity)
    (fun m hm ↦ (lacunary_sq_div_le ha0 ha2 (Finset.mem_Ioo.mp hm).1.le).trans
      (pow_le_one₀ (by norm_num) (by norm_num)))
  linarith [lacunary_sum_Ioo_div_le ha0 ha2 n N]

theorem abs_pfCoeffFin_le {a : ℕ → ℝ} (ha0 : 1 ≤ a 0) (ha2 : ∀ n, 2 * a n ≤ a (n + 1))
    {N n : ℕ} (hn : n < N) :
    |pfCoeffFin a N n| ≤ (3 / 2 : ℝ) * (1 / 3 : ℝ) ^ n := by
  rw [pfCoeffFin_eq_split N n hn, abs_mul, mul_comm]
  have hleft : |∏ m ∈ Finset.range n, (1 - a n ^ 2 / a m ^ 2)⁻¹| ≤ (1 / 3 : ℝ) ^ n := by
    rw [Finset.abs_prod]
    calc ∏ m ∈ Finset.range n, |(1 - a n ^ 2 / a m ^ 2)⁻¹|
        ≤ ∏ _m ∈ Finset.range n, (1 / 3 : ℝ) := by
          refine Finset.prod_le_prod₀ (fun _ _ ↦ abs_nonneg _) fun m hm ↦ ?_
          have hmn : m < n := Finset.mem_range.mp hm
          have hge := lacunary_ge_pow ha2 m (n - m)
          rw [Nat.add_sub_cancel' hmn.le] at hge
          have h2 : (2 : ℝ) ≤ (2 : ℝ) ^ (n - m) := by
            simpa using pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (show 1 ≤ n - m by omega)
          have hpos_m : 0 < a m := lacunary_pos ha0 ha2 m
          have h2m : 2 * a m ≤ a n := (mul_le_mul_of_nonneg_right h2 hpos_m.le).trans hge
          have hdiv : 4 ≤ a n ^ 2 / a m ^ 2 := by
            rw [le_div_iff₀ (pow_pos hpos_m 2)]
            nlinarith
          rw [abs_inv, abs_of_nonpos (by linarith), one_div]
          exact inv_anti₀ (by norm_num) (by linarith)
      _ = (1 / 3 : ℝ) ^ n := by simp
  have hright : |∏ m ∈ Finset.Ioo n N, (1 - a n ^ 2 / a m ^ 2)⁻¹| ≤ 3 / 2 := by
    rw [Finset.prod_inv_distrib]
    have hge := prod_Ioo_one_sub_ge_two_thirds ha0 ha2 n N
    rw [abs_inv, abs_of_pos (lt_of_lt_of_le (by norm_num) hge)]
    exact (inv_anti₀ (by norm_num) hge).trans (by norm_num)
  exact mul_le_mul hright hleft (abs_nonneg _) (by norm_num)

private lemma pfCoeffFin_tail_mono {a : ℕ → ℝ} (ha0 : 1 ≤ a 0) (ha2 : ∀ n, 2 * a n ≤ a (n + 1))
    (n : ℕ) :
    Monotone fun N ↦ ∏ m ∈ Finset.Ioo n N, (1 - a n ^ 2 / a m ^ 2)⁻¹ := by
  intro N₁ N₂ hN
  dsimp only
  have hsub : Finset.Ioo n N₁ ⊆ Finset.Ioo n N₂ := Finset.Ioo_subset_Ioo_right hN
  have hgt1 : ∀ m ∈ Finset.Ioo n N₂, 1 ≤ (1 - a n ^ 2 / a m ^ 2)⁻¹ := by
    intro m hm
    have hlt : a n < a m := lacunary_strictMono ha0 ha2 (Finset.mem_Ioo.mp hm).1
    have hpos_n : 0 < a n := lacunary_pos ha0 ha2 n
    have hpos_m : 0 < a m := lacunary_pos ha0 ha2 m
    have hdiv_lt : a n ^ 2 / a m ^ 2 < 1 := (div_lt_one (pow_pos hpos_m 2)).mpr (by nlinarith)
    exact (one_le_inv₀ (by linarith)).mpr (by linarith [show 0 ≤ a n ^ 2 / a m ^ 2 by positivity])
  have hpos : ∀ m ∈ Finset.Ioo n N₁, 0 ≤ (1 - a n ^ 2 / a m ^ 2)⁻¹ :=
    fun m hm ↦ (by norm_num : (0 : ℝ) ≤ 1).trans (hgt1 m (hsub hm))
  rw [← Finset.prod_sdiff hsub]
  have hge1 : 1 ≤ ∏ m ∈ Finset.Ioo n N₂ \ Finset.Ioo n N₁, (1 - a n ^ 2 / a m ^ 2)⁻¹ := by
    calc (1 : ℝ) = ∏ _m ∈ Finset.Ioo n N₂ \ Finset.Ioo n N₁, 1 := by simp
      _ ≤ ∏ m ∈ Finset.Ioo n N₂ \ Finset.Ioo n N₁, (1 - a n ^ 2 / a m ^ 2)⁻¹ :=
        Finset.prod_le_prod₀ (fun _ _ ↦ zero_le_one) fun m hm ↦ hgt1 m (Finset.mem_sdiff.mp hm).1
  have hprod_nn : 0 ≤ ∏ m ∈ Finset.Ioo n N₁, (1 - a n ^ 2 / a m ^ 2)⁻¹ :=
    Finset.prod_nonneg hpos
  nlinarith

/-- Limiting partial-fraction weight $\prod_{m \ne n} (1 - a_n^2 / a_m^2)^{-1}$. -/
noncomputable def pfCoeff (a : ℕ → ℝ) (n : ℕ) : ℝ :=
  (∏ m ∈ Finset.range n, (1 - a n ^ 2 / a m ^ 2)⁻¹) *
    ⨆ N : ℕ, ∏ m ∈ Finset.Ioo n N, (1 - a n ^ 2 / a m ^ 2)⁻¹

theorem tendsto_pfCoeffFin {a : ℕ → ℝ} (ha0 : 1 ≤ a 0) (ha2 : ∀ n, 2 * a n ≤ a (n + 1))
    (n : ℕ) : Tendsto (fun N ↦ pfCoeffFin a N n) atTop (𝓝 (pfCoeff a n)) := by
  have hbdd : BddAbove (Set.range fun N ↦ ∏ m ∈ Finset.Ioo n N, (1 - a n ^ 2 / a m ^ 2)⁻¹) := by
    refine ⟨3 / 2, ?_⟩
    rintro _ ⟨N, rfl⟩
    dsimp only
    rw [Finset.prod_inv_distrib]
    exact (inv_anti₀ (by norm_num) (prod_Ioo_one_sub_ge_two_thirds ha0 ha2 n N)).trans
      (by norm_num)
  have htail := tendsto_atTop_ciSup (pfCoeffFin_tail_mono ha0 ha2 n) hbdd
  have hmul : Tendsto (fun N ↦ (∏ m ∈ Finset.range n, (1 - a n ^ 2 / a m ^ 2)⁻¹) *
      (∏ m ∈ Finset.Ioo n N, (1 - a n ^ 2 / a m ^ 2)⁻¹)) atTop (𝓝 (pfCoeff a n)) :=
    tendsto_const_nhds.mul htail
  refine hmul.congr' ?_
  filter_upwards [eventually_gt_atTop n] with N hN
  exact (pfCoeffFin_eq_split N n hN).symm

theorem abs_pfCoeff_le {a : ℕ → ℝ} (ha0 : 1 ≤ a 0) (ha2 : ∀ n, 2 * a n ≤ a (n + 1))
    (n : ℕ) : |pfCoeff a n| ≤ (3 / 2 : ℝ) * (1 / 3 : ℝ) ^ n := by
  refine le_of_tendsto (tendsto_pfCoeffFin ha0 ha2 n).abs ?_
  filter_upwards [eventually_gt_atTop n] with N hN
  exact abs_pfCoeffFin_le ha0 ha2 hN

theorem abs_pfCoeff_mul_tsum_le {a : ℕ → ℝ} (ha0 : 1 ≤ a 0)
    (ha2 : ∀ n, 2 * a n ≤ a (n + 1)) (n : ℕ) :
    |pfCoeff a n| * (∑' k : ℕ, symCoeff a k * (a n ^ 2) ^ k) ≤ 18 := by
  have ht := (tendsto_pfCoeffFin ha0 ha2 n).abs.mul (tendsto_prod_one_add_div_sq ha0 ha2 (a n ^ 2))
  refine le_of_tendsto ht ?_
  filter_upwards [eventually_gt_atTop n] with N hN
  have hprod_split : (∏ m ∈ Finset.range N, (1 + a n ^ 2 / a m ^ 2)) =
      2 * (∏ m ∈ Finset.range n, (1 + a n ^ 2 / a m ^ 2)) *
        (∏ m ∈ Finset.Ioo n N, (1 + a n ^ 2 / a m ^ 2)) := by
    rw [← Finset.mul_prod_erase (Finset.range N) _ (Finset.mem_range.mpr hN)]
    have hself : 1 + a n ^ 2 / a n ^ 2 = 2 := by
      rw [div_self (pow_pos (lacunary_pos ha0 ha2 n) 2).ne']; norm_num
    have hunion : (Finset.range N).erase n = Finset.range n ∪ Finset.Ioo n N := by
      ext m
      simp only [Finset.mem_erase, Finset.mem_range, Finset.mem_union, Finset.mem_Ioo]
      omega
    have hdisj : Disjoint (Finset.range n) (Finset.Ioo n N) := by
      rw [Finset.disjoint_left]; intro m h1 h2; simp at h1 h2; omega
    rw [hself, hunion, Finset.prod_union hdisj, mul_assoc]
  rw [pfCoeffFin_eq_split N n hN, abs_mul, hprod_split]
  have hleft_prod : |∏ m ∈ Finset.range n, (1 - a n ^ 2 / a m ^ 2)⁻¹| *
      (∏ m ∈ Finset.range n, (1 + a n ^ 2 / a m ^ 2)) ≤ 3 := by
    rw [Finset.abs_prod, ← Finset.prod_mul_distrib]
    have hrew : ∀ m ∈ Finset.range n,
        |(1 - a n ^ 2 / a m ^ 2)⁻¹| * (1 + a n ^ 2 / a m ^ 2) =
          (1 + a m ^ 2 / a n ^ 2) * (1 - a m ^ 2 / a n ^ 2)⁻¹ := by
      intro m hm
      have hmn : m < n := Finset.mem_range.mp hm
      have hpos_m : 0 < a m := lacunary_pos ha0 ha2 m
      have hpos_n : 0 < a n := lacunary_pos ha0 ha2 n
      have hlt : a m < a n := lacunary_strictMono ha0 ha2 hmn
      have hdiv_gt : 1 < a n ^ 2 / a m ^ 2 := (one_lt_div (pow_pos hpos_m 2)).mpr (by nlinarith)
      rw [abs_inv, abs_of_nonpos (by linarith)]
      have hdiff1 : a m ^ 2 - a n ^ 2 ≠ 0 := by nlinarith
      have hdiff2 : a n ^ 2 - a m ^ 2 ≠ 0 := by nlinarith
      have hdiff3 : -a m ^ 2 + a n ^ 2 ≠ 0 := by nlinarith
      have hne1 : -(1 - a n ^ 2 / a m ^ 2) ≠ 0 := by linarith
      have hne2 : 1 - a m ^ 2 / a n ^ 2 ≠ 0 := by
        have : a m ^ 2 / a n ^ 2 < 1 := (div_lt_one (pow_pos hpos_n 2)).mpr (by nlinarith)
        linarith
      have ham0 : a m ^ 2 ≠ 0 := (pow_pos hpos_m 2).ne'
      have han0 : a n ^ 2 ≠ 0 := (pow_pos hpos_n 2).ne'
      field_simp
      ring
    rw [Finset.prod_congr rfl hrew, Finset.prod_mul_distrib, Finset.prod_inv_distrib]
    have hnum : ∏ m ∈ Finset.range n, (1 + a m ^ 2 / a n ^ 2) ≤ 2 := by
      have h1 := Real.prod_one_add_le_exp_sum (Finset.range n) (f := fun m ↦ a m ^ 2 / a n ^ 2)
        (fun _ ↦ by positivity)
      exact h1.trans ((Real.exp_le_exp.mpr (lacunary_sum_range_div_le ha0 ha2 n)).trans
        exp_third_le_two)
    have hden : (2 / 3 : ℝ) ≤ ∏ m ∈ Finset.range n, (1 - a m ^ 2 / a n ^ 2) := by
      have h1 := one_sub_sum_le_prod_one_sub (Finset.range n) (f := fun m ↦ a m ^ 2 / a n ^ 2)
        (fun _ _ ↦ by positivity)
        (fun m hm ↦ (lacunary_sq_div_le ha0 ha2 (Finset.mem_range.mp hm).le).trans
          (pow_le_one₀ (by norm_num) (by norm_num)))
      linarith [lacunary_sum_range_div_le ha0 ha2 n]
    have hden_inv : (∏ m ∈ Finset.range n, (1 - a m ^ 2 / a n ^ 2))⁻¹ ≤ 3 / 2 :=
      (inv_anti₀ (by norm_num) hden).trans (by norm_num)
    have hden_nn : 0 ≤ (∏ m ∈ Finset.range n, (1 - a m ^ 2 / a n ^ 2))⁻¹ :=
      inv_nonneg.mpr (lt_of_lt_of_le (by norm_num) hden).le
    calc (∏ m ∈ Finset.range n, (1 + a m ^ 2 / a n ^ 2)) *
          (∏ m ∈ Finset.range n, (1 - a m ^ 2 / a n ^ 2))⁻¹
        ≤ 2 * (3 / 2 : ℝ) := mul_le_mul hnum hden_inv hden_nn (by norm_num)
      _ = 3 := by norm_num
  have hright_prod : |∏ m ∈ Finset.Ioo n N, (1 - a n ^ 2 / a m ^ 2)⁻¹| *
      (∏ m ∈ Finset.Ioo n N, (1 + a n ^ 2 / a m ^ 2)) ≤ 3 := by
    have hden := prod_Ioo_one_sub_ge_two_thirds ha0 ha2 n N
    have hinv : |∏ m ∈ Finset.Ioo n N, (1 - a n ^ 2 / a m ^ 2)⁻¹| ≤ 3 / 2 := by
      rw [Finset.prod_inv_distrib, abs_inv, abs_of_pos (lt_of_lt_of_le (by norm_num) hden)]
      exact (inv_anti₀ (by norm_num) hden).trans (by norm_num)
    have hnum : ∏ m ∈ Finset.Ioo n N, (1 + a n ^ 2 / a m ^ 2) ≤ 2 := by
      have h1 := Real.prod_one_add_le_exp_sum (Finset.Ioo n N) (f := fun m ↦ a n ^ 2 / a m ^ 2)
        (fun _ ↦ by positivity)
      exact h1.trans ((Real.exp_le_exp.mpr (lacunary_sum_Ioo_div_le ha0 ha2 n N)).trans
        exp_third_le_two)
    calc |∏ m ∈ Finset.Ioo n N, (1 - a n ^ 2 / a m ^ 2)⁻¹| *
          (∏ m ∈ Finset.Ioo n N, (1 + a n ^ 2 / a m ^ 2))
        ≤ (3 / 2 : ℝ) * 2 :=
          mul_le_mul hinv hnum (Finset.prod_nonneg fun _ _ ↦ by positivity) (by norm_num)
      _ = 3 := by norm_num
  have hl_nn : 0 ≤ |∏ m ∈ Finset.range n, (1 - a n ^ 2 / a m ^ 2)⁻¹| *
      (∏ m ∈ Finset.range n, (1 + a n ^ 2 / a m ^ 2)) :=
    mul_nonneg (abs_nonneg _) (Finset.prod_nonneg fun _ _ ↦ by positivity)
  have hr_nn : 0 ≤ |∏ m ∈ Finset.Ioo n N, (1 - a n ^ 2 / a m ^ 2)⁻¹| *
      (∏ m ∈ Finset.Ioo n N, (1 + a n ^ 2 / a m ^ 2)) :=
    mul_nonneg (abs_nonneg _) (Finset.prod_nonneg fun _ _ ↦ by positivity)
  have hrearr :
      |∏ m ∈ Finset.range n, (1 - a n ^ 2 / a m ^ 2)⁻¹| *
        |∏ m ∈ Finset.Ioo n N, (1 - a n ^ 2 / a m ^ 2)⁻¹| *
        (2 * (∏ m ∈ Finset.range n, (1 + a n ^ 2 / a m ^ 2)) *
          (∏ m ∈ Finset.Ioo n N, (1 + a n ^ 2 / a m ^ 2))) =
      2 * ((|∏ m ∈ Finset.range n, (1 - a n ^ 2 / a m ^ 2)⁻¹| *
            (∏ m ∈ Finset.range n, (1 + a n ^ 2 / a m ^ 2))) *
          (|∏ m ∈ Finset.Ioo n N, (1 - a n ^ 2 / a m ^ 2)⁻¹| *
            (∏ m ∈ Finset.Ioo n N, (1 + a n ^ 2 / a m ^ 2)))) := by ring
  rw [hrearr]
  nlinarith

/-! ### Partial fractions identity via Lagrange interpolation -/

theorem prod_inv_one_add_div_sq_eq_sum_pfCoeffFin {a : ℕ → ℝ} (ha0 : 1 ≤ a 0)
    (ha2 : ∀ n, 2 * a n ≤ a (n + 1)) {N : ℕ} (hN : 1 ≤ N) {x : ℝ} (hx : 0 ≤ x) :
    (∏ m ∈ Finset.range N, (1 + x / a m ^ 2)⁻¹) =
      ∑ n ∈ Finset.range N, pfCoeffFin a N n * (1 + x / a n ^ 2)⁻¹ := by
  let v : ℕ → ℝ := fun m ↦ -(a m ^ 2)
  have hv_inj : Set.InjOn v (Finset.range N) := by
    intro i _ j _ hij
    have hsq : a i ^ 2 = a j ^ 2 := neg_inj.mp hij
    have hi : 0 < a i := lacunary_pos ha0 ha2 i
    have hj : 0 < a j := lacunary_pos ha0 ha2 j
    have heq : a i = a j := by nlinarith
    exact (lacunary_strictMono ha0 ha2).injective heq
  have hsum := congrArg (Polynomial.eval x)
    (Lagrange.sum_basis hv_inj (Finset.nonempty_range_iff.mpr (by omega)))
  rw [Polynomial.eval_finsetSum, Polynomial.eval_one] at hsum
  have hdiv : (∏ m ∈ Finset.range N, (1 + x / a m ^ 2))⁻¹ =
      (∑ n ∈ Finset.range N, (Lagrange.basis (Finset.range N) v n).eval x) *
        (∏ m ∈ Finset.range N, (1 + x / a m ^ 2))⁻¹ := by
    rw [hsum, one_mul]
  rw [Finset.prod_inv_distrib, hdiv, Finset.sum_mul]
  refine Finset.sum_congr rfl fun n hn ↦ ?_
  rw [Lagrange.basis, Polynomial.eval_prod,
    ← Finset.mul_prod_erase (Finset.range N) (fun m ↦ 1 + x / a m ^ 2) hn,
    mul_inv, mul_left_comm, ← Finset.prod_inv_distrib, mul_comm ((1 + x / a n ^ 2)⁻¹),
    ← Finset.prod_mul_distrib]
  congr 1
  unfold pfCoeffFin
  refine Finset.prod_congr rfl fun m hm ↦ ?_
  have hmn : m ≠ n := (Finset.mem_erase.mp hm).1
  have ham0 : a m ^ 2 ≠ 0 := (pow_pos (lacunary_pos ha0 ha2 m) 2).ne'
  have hdiff : a m ^ 2 - a n ^ 2 ≠ 0 := by
    intro h0
    have heq : a m = a n := by
      have hm0 := lacunary_pos ha0 ha2 m
      have hn0 := lacunary_pos ha0 ha2 n
      nlinarith
    exact hmn ((lacunary_strictMono ha0 ha2).injective heq)
  have h1x : 1 + x / a m ^ 2 ≠ 0 := by have := lacunary_pos ha0 ha2 m; positivity
  have h1a : 1 - a n ^ 2 / a m ^ 2 ≠ 0 := by
    intro h0
    apply hdiff
    have : a n ^ 2 / a m ^ 2 = 1 := by linarith
    rw [div_eq_one_iff_eq ham0] at this
    linarith
  simp only [Lagrange.basisDivisor, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_sub,
    Polynomial.eval_X, v]
  have ham_ne : a m ≠ 0 := (lacunary_pos ha0 ha2 m).ne'
  have hsub0 : -a n ^ 2 - -a m ^ 2 ≠ 0 := fun h ↦ hdiff (by linarith)
  field_simp
  ring

end Lacunary

end TopologicalGroup
