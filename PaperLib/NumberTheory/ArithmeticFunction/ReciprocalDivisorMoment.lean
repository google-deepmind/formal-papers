module

public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.NumberTheory.ArithmeticFunction.Misc

import Mathlib.Analysis.PSeries
import Mathlib.NumberTheory.Harmonic.Bounds

/-!
# Moments of the Reciprocal Divisor Sum

This module defines the reciprocal divisor sum `Nat.reciprocalDivisorSum`
($\sigma_{-1}(n) = \sum_{d \mid n} 1 / d$) for natural numbers $n \in \mathbb{N}$, develops its
basic algebraic and arithmetic API (including its identification with $\sigma_1(n) / n$ for
$n \neq 0$, coprime multiplicativity, and prime/perfect-number evaluations), and proves the
linear-growth bound for all higher moments: for every $k \in \mathbb{N}$, there exists $C > 0$ such
that
\[
  \sum_{n = 1}^{N} \left(\sum_{d \mid n} \frac{1}{d}\right)^k \le C \, N
  \qquad (N \in \mathbb{N}),
\]
together with the real-cutoff version $\sum_{n = 1}^{\lfloor X \rfloor} \sigma_{-1}(n)^k \le C \, X$
for all $X \ge 1$.

## Main declarations

* `Nat.reciprocalDivisorSum`: the reciprocal divisor sum $\sigma_{-1}(n) = \sum_{d \mid n} d^{-1}$
  as a real-valued function on `ℕ`.
* `Nat.reciprocalDivisorSum_def`, `Nat.reciprocalDivisorSum_zero`, `Nat.reciprocalDivisorSum_one`,
  `Nat.reciprocalDivisorSum_nonneg`, `Nat.one_le_reciprocalDivisorSum`,
  `Nat.reciprocalDivisorSum_pos`, `Nat.reciprocalDivisorSum_pos_iff`,
  `Nat.reciprocalDivisorSum_eq_sigma_div`, `Nat.reciprocalDivisorSum_mul_of_coprime`,
  `Nat.reciprocalDivisorSum_prime`, `Nat.reciprocalDivisorSum_six`: basic API, identity with
  $\sigma_1(n) / n$, multiplicativity, and concrete evaluations.
* `Nat.exists_const_sum_reciprocalDivisorSum_pow_le_nat`: for every $k \in \mathbb{N}$, there exists
  $C > 0$ such that $\sum_{n \in \mathrm{Icc}\,1\,N} \sigma_{-1}(n)^k \le C N$ for all
  $N \in \mathbb{N}$.
* `Nat.exists_const_sum_reciprocalDivisorSum_pow_le`: for every $k \in \mathbb{N}$, there exists
  $C > 0$ such that $\sum_{n \in \mathrm{Icc}\,1\,\lfloor X \rfloor} \sigma_{-1}(n)^k \le C X$
  for all $X \ge 1$.
* `Nat.sum_Icc_reciprocalDivisorSum_three`: concrete partial-sum witness at $N = 3$.

## References

* Jonathan Chapman, Akshat Mudgal, *On commuting integer matrices*, arXiv:2504.15839 (2025)
  (source licensed under CC BY 4.0).
-/

@[expose] public section

namespace Nat

/-! ### Reciprocal Divisor Sum and Basic API -/

section Basic

/-- The reciprocal divisor sum $\sigma_{-1}(n) = \sum_{d \mid n} 1 / d$ for $n \in \mathbb{N}$
(taking the value $0$ at $n = 0$, since `Nat.divisors 0 = ∅`). -/
noncomputable def reciprocalDivisorSum (n : ℕ) : ℝ :=
  ∑ d ∈ n.divisors, (d : ℝ)⁻¹

/-- Definitional unfolding of `Nat.reciprocalDivisorSum`. -/
lemma reciprocalDivisorSum_def (n : ℕ) :
    reciprocalDivisorSum n = ∑ d ∈ n.divisors, (d : ℝ)⁻¹ := rfl

@[simp, grind =]
lemma reciprocalDivisorSum_zero : reciprocalDivisorSum 0 = 0 := by
  simp [reciprocalDivisorSum_def]

@[simp, grind =]
lemma reciprocalDivisorSum_one : reciprocalDivisorSum 1 = 1 := by
  simp [reciprocalDivisorSum_def]

/-- The reciprocal divisor sum is always nonnegative. -/
lemma reciprocalDivisorSum_nonneg (n : ℕ) : 0 ≤ reciprocalDivisorSum n :=
  Finset.sum_nonneg fun _ _ ↦ by positivity

/-- For every nonzero natural number `n`, `1 ≤ reciprocalDivisorSum n`. -/
lemma one_le_reciprocalDivisorSum {n : ℕ} (hn : n ≠ 0) : 1 ≤ reciprocalDivisorSum n := by
  rw [reciprocalDivisorSum_def]
  calc (1 : ℝ) = ((1 : ℕ) : ℝ)⁻¹ := by norm_num
    _ ≤ ∑ d ∈ n.divisors, (d : ℝ)⁻¹ :=
      Finset.single_le_sum (f := fun d : ℕ ↦ (d : ℝ)⁻¹)
        (fun _ _ ↦ by positivity) (Nat.one_mem_divisors.mpr hn)

/-- For every nonzero natural number `n`, `0 < reciprocalDivisorSum n`. -/
lemma reciprocalDivisorSum_pos {n : ℕ} (hn : n ≠ 0) : 0 < reciprocalDivisorSum n :=
  zero_lt_one.trans_le (one_le_reciprocalDivisorSum hn)

/-- `reciprocalDivisorSum n` is strictly positive if and only if `n ≠ 0`. -/
@[simp, grind =]
lemma reciprocalDivisorSum_pos_iff (n : ℕ) : 0 < reciprocalDivisorSum n ↔ n ≠ 0 := by
  constructor
  · intro h h0
    subst h0
    simp at h
  · exact reciprocalDivisorSum_pos

/-- For every nonzero natural number `n`, `reciprocalDivisorSum n = σ₁(n) / n`. -/
theorem reciprocalDivisorSum_eq_sigma_div {n : ℕ} (hn : n ≠ 0) :
    reciprocalDivisorSum n = (ArithmeticFunction.sigma 1 n : ℝ) / (n : ℝ) := by
  have hn_real : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn
  rw [eq_div_iff hn_real, reciprocalDivisorSum_def, Finset.sum_mul,
    ArithmeticFunction.sigma_apply]
  have hsum : ∑ d ∈ n.divisors, (d : ℝ)⁻¹ * (n : ℝ) =
      ∑ d ∈ n.divisors, ((n / d : ℕ) : ℝ) := by
    refine Finset.sum_congr rfl fun d hd ↦ ?_
    have hd_dvd : d ∣ n := Nat.dvd_of_mem_divisors hd
    have hd_ne : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.pos_of_mem_divisors hd).ne'
    rw [Nat.cast_div hd_dvd hd_ne, div_eq_inv_mul]
  rw [hsum, ← Nat.cast_sum, Nat.sum_div_divisors n (fun d ↦ d)]
  simp

/-- Coprime multiplicativity of `reciprocalDivisorSum`: if `m.Coprime n`, then
`reciprocalDivisorSum (m * n) = reciprocalDivisorSum m * reciprocalDivisorSum n`. -/
theorem reciprocalDivisorSum_mul_of_coprime {m n : ℕ} (h : m.Coprime n) :
    reciprocalDivisorSum (m * n) = reciprocalDivisorSum m * reciprocalDivisorSum n := by
  rcases eq_or_ne m 0 with rfl | hm
  · simp
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  rw [reciprocalDivisorSum_eq_sigma_div (mul_ne_zero hm hn),
    reciprocalDivisorSum_eq_sigma_div hm, reciprocalDivisorSum_eq_sigma_div hn,
    ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime h,
    Nat.cast_mul, Nat.cast_mul, mul_div_mul_comm]

/-- At any prime `p`, `reciprocalDivisorSum p = 1 + (p : ℝ)⁻¹`. -/
theorem reciprocalDivisorSum_prime {p : ℕ} (hp : p.Prime) :
    reciprocalDivisorSum p = 1 + (p : ℝ)⁻¹ := by
  rw [reciprocalDivisorSum_def, hp.divisors, Finset.sum_pair hp.ne_one.symm]
  simp

end Basic

/-! ### Higher Moments of the Reciprocal Divisor Sum -/

section Moments

private lemma sum_biUnion_le_sum_of_nonneg {ι α : Type*} [DecidableEq α]
    {s : Finset ι} {t : ι → Finset α} {f : α → ℝ} (hf : ∀ x, 0 ≤ f x) :
    ∑ x ∈ s.biUnion t, f x ≤ ∑ i ∈ s, ∑ x ∈ t i, f x := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.biUnion_insert, Finset.sum_insert ha]
    have hunion : ∑ x ∈ t a ∪ s.biUnion t, f x ≤ ∑ x ∈ t a, f x + ∑ x ∈ s.biUnion t, f x := by
      have h := Finset.sum_union_inter (s₁ := t a) (s₂ := s.biUnion t) (f := f)
      have hinter : 0 ≤ ∑ x ∈ t a ∩ s.biUnion t, f x :=
        Finset.sum_nonneg fun x _ ↦ hf x
      linarith
    linarith

private lemma card_filter_Icc_dvd (L N : ℕ) (hL : 0 < L) :
    ((Finset.Icc 1 N).filter fun n ↦ L ∣ n).card = N / L := by
  have hbij : ((Finset.Icc 1 N).filter fun n ↦ L ∣ n).card = (Finset.Icc 1 (N / L)).card := by
    refine Finset.card_bij (fun n _ ↦ n / L) ?_ ?_ ?_
    · intro n hn
      simp only [Finset.mem_filter, Finset.mem_Icc] at hn
      obtain ⟨⟨h1, hN⟩, hdvd⟩ := hn
      refine Finset.mem_Icc.mpr ⟨?_, Nat.div_le_div_right hN⟩
      exact Nat.div_pos (Nat.le_of_dvd (by omega) hdvd) hL
    · intro n₁ hn₁ n₂ hn₂ hdiv
      simp only [Finset.mem_filter] at hn₁ hn₂
      calc n₁ = L * (n₁ / L) := (Nat.mul_div_cancel' hn₁.2).symm
        _ = L * (n₂ / L) := by rw [hdiv]
        _ = n₂ := Nat.mul_div_cancel' hn₂.2
    · intro q hq
      simp only [Finset.mem_Icc] at hq
      refine ⟨L * q, ?_, Nat.mul_div_right q hL⟩
      simp only [Finset.mem_filter, Finset.mem_Icc]
      refine ⟨⟨?_, ?_⟩, dvd_mul_right L q⟩
      · exact Nat.mul_pos hL (by omega)
      · calc L * q ≤ L * (N / L) := Nat.mul_le_mul_left L hq.2
          _ ≤ N := Nat.mul_div_le N L
  rw [hbij, Nat.card_Icc]
  exact Nat.add_sub_cancel (N / L) 1

private lemma lcm_pos_of_forall_pos {k : ℕ} {d : Fin k → ℕ} (hd : ∀ i, 0 < d i) :
    0 < Finset.univ.lcm d := by
  refine Nat.pos_of_ne_zero ?_
  have : ∀ s : Finset (Fin k), s.lcm d ≠ 0 := by
    intro s
    classical
    induction s using Finset.induction with
    | empty => simp
    | @insert a s _ ih =>
      rw [Finset.lcm_insert]
      exact Nat.lcm_ne_zero (hd a).ne' ih
  exact this Finset.univ

private lemma one_add_log_pow_le_mul_rpow_half (m : ℕ) {x : ℝ} (hx : 1 ≤ x) :
    (1 + Real.log x) ^ m ≤ (1 + 2 * (m : ℝ)) ^ m * x ^ (1 / 2 : ℝ) := by
  have hx_pos : 0 < x := zero_lt_one.trans_le hx
  rcases eq_or_ne m 0 with rfl | hm
  · simp only [pow_zero, one_mul]
    exact Real.one_le_rpow hx (by norm_num)
  · have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hm)
    set α : ℝ := 1 / (2 * (m : ℝ)) with hα_def
    have hα_pos : 0 < α := by positivity
    have hlog_le : Real.log x ≤ 2 * (m : ℝ) * x ^ α := by
      have h1 : Real.log (x ^ α) ≤ x ^ α - 1 := Real.log_le_sub_one_of_pos (by positivity)
      rw [Real.log_rpow hx_pos] at h1
      have h2 : α * Real.log x ≤ x ^ α := by linarith
      have h3 : Real.log x ≤ x ^ α / α := (le_div_iff₀' hα_pos).mpr h2
      have h4 : x ^ α / α = 2 * (m : ℝ) * x ^ α := by
        rw [hα_def]
        field_simp [hm_pos.ne']
      rwa [h4] at h3
    have hone_le : (1 : ℝ) ≤ x ^ α := Real.one_le_rpow hx hα_pos.le
    have hbase : 1 + Real.log x ≤ (1 + 2 * (m : ℝ)) * x ^ α := by linarith
    have hnonneg : 0 ≤ 1 + Real.log x := by linarith [Real.log_nonneg hx]
    calc (1 + Real.log x) ^ m
        ≤ ((1 + 2 * (m : ℝ)) * x ^ α) ^ m := pow_le_pow_left₀ hnonneg hbase m
      _ = (1 + 2 * (m : ℝ)) ^ m * (x ^ α) ^ m := mul_pow _ _ m
      _ = (1 + 2 * (m : ℝ)) ^ m * x ^ (1 / 2 : ℝ) := by
          congr 1
          rw [← Real.rpow_natCast, ← Real.rpow_mul hx_pos.le]
          congr 1
          rw [hα_def]
          field_simp [hm_pos.ne']

private lemma sum_Icc_inv_le_one_add_log (r : ℕ) :
    ∑ a ∈ Finset.Icc 1 r, (a : ℝ)⁻¹ ≤ 1 + Real.log (r : ℝ) := by
  have hharm : (∑ a ∈ Finset.Icc 1 r, (a : ℝ)⁻¹) = (harmonic r : ℝ) := by
    rw [harmonic_eq_sum_Icc]
    push_cast
    rfl
  rw [hharm]
  exact harmonic_le_one_add_log r

private lemma sum_Icc_reciprocalDivisorSum_pow_eq_sum_pi (m N : ℕ) :
    ∑ n ∈ Finset.Icc 1 N, reciprocalDivisorSum n ^ (m + 1) =
      ∑ d ∈ Fintype.piFinset (fun _ : Fin (m + 1) ↦ Finset.Icc 1 N),
        (((Finset.Icc 1 N).filter fun n ↦ Finset.univ.lcm d ∣ n).card : ℝ) *
          ∏ i : Fin (m + 1), (d i : ℝ)⁻¹ := by
  let I : Finset (Fin (m + 1) → ℕ) := Fintype.piFinset fun _ ↦ Finset.Icc 1 N
  have hexpand : ∀ n ∈ Finset.Icc 1 N,
      reciprocalDivisorSum n ^ (m + 1) =
        ∑ d ∈ I, if Finset.univ.lcm d ∣ n then ∏ i : Fin (m + 1), (d i : ℝ)⁻¹ else 0 := by
    intro n hn
    obtain ⟨h1, hN⟩ := Finset.mem_Icc.mp hn
    have hn0 : n ≠ 0 := by omega
    rw [reciprocalDivisorSum_def]
    have hpow : (∑ d ∈ n.divisors, (d : ℝ)⁻¹) ^ (m + 1) =
        ∑ d ∈ Fintype.piFinset (fun _ : Fin (m + 1) ↦ n.divisors),
          ∏ i : Fin (m + 1), (d i : ℝ)⁻¹ := by
      rw [← Finset.prod_univ_sum (fun _ : Fin (m + 1) ↦ n.divisors) (fun _ d ↦ (d : ℝ)⁻¹)]
      simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    rw [hpow, ← Finset.sum_filter]
    refine Finset.sum_congr ?_ fun _ _ ↦ rfl
    ext d
    simp only [I, Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_Icc,
      Nat.mem_divisors, Finset.lcm_dvd_iff, Finset.mem_univ, forall_true_left]
    constructor
    · intro hd
      refine ⟨fun i ↦ ?_, fun i ↦ (hd i).1⟩
      exact ⟨Nat.pos_of_dvd_of_pos (hd i).1 (by omega),
        (Nat.le_of_dvd (by omega) (hd i).1).trans hN⟩
    · rintro ⟨_, hdvd⟩ i
      exact ⟨hdvd i, hn0⟩
  calc ∑ n ∈ Finset.Icc 1 N, reciprocalDivisorSum n ^ (m + 1)
      = ∑ n ∈ Finset.Icc 1 N,
          ∑ d ∈ I, if Finset.univ.lcm d ∣ n then ∏ i : Fin (m + 1), (d i : ℝ)⁻¹ else 0 :=
        Finset.sum_congr rfl hexpand
    _ = ∑ d ∈ I, ∑ n ∈ Finset.Icc 1 N,
          if Finset.univ.lcm d ∣ n then ∏ i : Fin (m + 1), (d i : ℝ)⁻¹ else 0 :=
        Finset.sum_comm
    _ = ∑ d ∈ I, (((Finset.Icc 1 N).filter fun n ↦ Finset.univ.lcm d ∣ n).card : ℝ) *
          ∏ i : Fin (m + 1), (d i : ℝ)⁻¹ := by
        refine Finset.sum_congr rfl fun d _ ↦ ?_
        rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]

private lemma sum_pi_sup_inv_mul_prod_inv_le (m N : ℕ) :
    ∑ d ∈ Fintype.piFinset (fun _ : Fin (m + 1) ↦ Finset.Icc 1 N),
        ((Finset.univ.sup' Finset.univ_nonempty d : ℕ) : ℝ)⁻¹ *
          ∏ i : Fin (m + 1), (d i : ℝ)⁻¹ ≤
      ((m + 1 : ℕ) : ℝ) *
        ∑ r ∈ Finset.Icc 1 N,
          ((r : ℝ) ^ 2)⁻¹ * (∑ a ∈ Finset.Icc 1 r, (a : ℝ)⁻¹) ^ m := by
  let I : Finset (Fin (m + 1) → ℕ) := Fintype.piFinset fun _ ↦ Finset.Icc 1 N
  let f : (Fin (m + 1) → ℕ) → ℝ := fun d ↦
    ((Finset.univ.sup' Finset.univ_nonempty d : ℕ) : ℝ)⁻¹ * ∏ i : Fin (m + 1), (d i : ℝ)⁻¹
  let B : Fin (m + 1) → ℕ → Finset (Fin (m + 1) → ℕ) := fun j r ↦
    (Fintype.piFinset fun _ : Fin m ↦ Finset.Icc 1 r).image (j.insertNth r)
  have hf_nonneg : ∀ d, 0 ≤ f d := fun d ↦ by
    dsimp only [f]
    exact mul_nonneg (by positivity) (Finset.prod_nonneg fun _ _ ↦ by positivity)
  have hcover : I ⊆ (Finset.univ : Finset (Fin (m + 1))).biUnion fun j ↦
      (Finset.Icc 1 N).biUnion fun r ↦ B j r := by
    intro d hd
    have hd' : ∀ i, 1 ≤ d i ∧ d i ≤ N := fun i ↦
      Finset.mem_Icc.mp ((Fintype.mem_piFinset.mp hd) i)
    obtain ⟨j, _, hj⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty d
    set r : ℕ := Finset.univ.sup' Finset.univ_nonempty d
    have hr_mem : r ∈ Finset.Icc 1 N := by
      rw [hj]
      exact (Fintype.mem_piFinset.mp hd) j
    refine Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ j,
      Finset.mem_biUnion.mpr ⟨r, hr_mem, Finset.mem_image.mpr ?_⟩⟩
    refine ⟨fun i ↦ d (j.succAbove i), ?_, ?_⟩
    · refine Fintype.mem_piFinset.mpr fun i ↦ Finset.mem_Icc.mpr ⟨(hd' _).1, ?_⟩
      exact Finset.le_sup' d (Finset.mem_univ (j.succAbove i))
    · ext i
      refine j.succAboveCases ?_ ?_ i
      · simp [hj]
      · intro k
        simp
  have hB_bound : ∀ (j : Fin (m + 1)) (r : ℕ), r ∈ Finset.Icc 1 N →
      ∑ d ∈ B j r, f d ≤ ((r : ℝ) ^ 2)⁻¹ * (∑ a ∈ Finset.Icc 1 r, (a : ℝ)⁻¹) ^ m := by
    intro j r _hr
    have hsup_eq : ∀ g ∈ Fintype.piFinset (fun _ : Fin m ↦ Finset.Icc 1 r),
        Finset.univ.sup' Finset.univ_nonempty (j.insertNth r g) = r := by
      intro g hg
      apply le_antisymm
      · refine Finset.sup'_le _ _ fun i _ ↦ ?_
        refine j.succAboveCases ?_ ?_ i
        · simp
        · intro k
          simp only [Fin.insertNth_apply_succAbove]
          exact (Finset.mem_Icc.mp (Fintype.mem_piFinset.mp hg k)).2
      · have hle := Finset.le_sup' (j.insertNth r g) (Finset.mem_univ j)
        rwa [Fin.insertNth_apply_same] at hle
    calc ∑ d ∈ B j r, f d
        ≤ ∑ g ∈ Fintype.piFinset (fun _ : Fin m ↦ Finset.Icc 1 r), f (j.insertNth r g) :=
          Finset.sum_image_le_of_nonneg fun g _ ↦ hf_nonneg _
      _ = ∑ g ∈ Fintype.piFinset (fun _ : Fin m ↦ Finset.Icc 1 r),
            ((r : ℝ) ^ 2)⁻¹ * ∏ i : Fin m, (g i : ℝ)⁻¹ := by
          refine Finset.sum_congr rfl fun g hg ↦ ?_
          dsimp only [f]
          let d : Fin (m + 1) → ℕ := j.insertNth r g
          have hprod := Fin.prod_univ_succAbove (fun i ↦ ((d i : ℕ) : ℝ)⁻¹) j
          rw [hsup_eq g hg]
          change ((r : ℝ)⁻¹) * ∏ i : Fin (m + 1), ((d i : ℕ) : ℝ)⁻¹ = _
          rw [hprod]
          simp only [d, Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove]
          rw [← mul_assoc, ← mul_inv, sq]
      _ = ((r : ℝ) ^ 2)⁻¹ *
            ∑ g ∈ Fintype.piFinset (fun _ : Fin m ↦ Finset.Icc 1 r),
              ∏ i : Fin m, (g i : ℝ)⁻¹ := (Finset.mul_sum _ _ _).symm
      _ = ((r : ℝ) ^ 2)⁻¹ * (∑ a ∈ Finset.Icc 1 r, (a : ℝ)⁻¹) ^ m := by
          congr 1
          rw [← Finset.prod_univ_sum (fun _ : Fin m ↦ Finset.Icc 1 r) (fun _ a ↦ (a : ℝ)⁻¹)]
          simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  calc ∑ d ∈ I, f d
      ≤ ∑ d ∈ (Finset.univ : Finset (Fin (m + 1))).biUnion (fun j ↦
            (Finset.Icc 1 N).biUnion fun r ↦ B j r), f d :=
        Finset.sum_le_sum_of_subset_of_nonneg hcover fun d _ _ ↦ hf_nonneg d
    _ ≤ ∑ j : Fin (m + 1), ∑ d ∈ (Finset.Icc 1 N).biUnion (fun r ↦ B j r), f d :=
        sum_biUnion_le_sum_of_nonneg hf_nonneg
    _ ≤ ∑ j : Fin (m + 1), ∑ r ∈ Finset.Icc 1 N, ∑ d ∈ B j r, f d :=
        Finset.sum_le_sum fun j _ ↦ sum_biUnion_le_sum_of_nonneg hf_nonneg
    _ ≤ ∑ _j : Fin (m + 1), ∑ r ∈ Finset.Icc 1 N,
          ((r : ℝ) ^ 2)⁻¹ * (∑ a ∈ Finset.Icc 1 r, (a : ℝ)⁻¹) ^ m :=
        Finset.sum_le_sum fun j _ ↦ Finset.sum_le_sum fun r hr ↦ hB_bound j r hr
    _ = ((m + 1 : ℕ) : ℝ) * ∑ r ∈ Finset.Icc 1 N,
          ((r : ℝ) ^ 2)⁻¹ * (∑ a ∈ Finset.Icc 1 r, (a : ℝ)⁻¹) ^ m := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]

/-- Linear-growth bound for all moments of `Nat.reciprocalDivisorSum` over `Finset.Icc 1 N`:
for every `k : ℕ`, there exists `C > 0` such that for all `N : ℕ`,
`∑ n ∈ Finset.Icc 1 N, reciprocalDivisorSum n ^ k ≤ C * N`. -/
theorem exists_const_sum_reciprocalDivisorSum_pow_le_nat (k : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ N : ℕ,
      ∑ n ∈ Finset.Icc 1 N, reciprocalDivisorSum n ^ k ≤ C * (N : ℝ) := by
  cases k with
  | zero =>
    refine ⟨1, zero_lt_one, fun N ↦ ?_⟩
    simp only [pow_zero, Finset.sum_const, Nat.card_Icc, one_mul, nsmul_eq_mul, mul_one]
    have hsub : N + 1 - 1 = N := Nat.add_sub_cancel N 1
    rw [hsub]
  | succ m =>
    have hsumm : Summable fun r : ℕ ↦ ((r : ℝ) ^ (3 / 2 : ℝ))⁻¹ :=
      Real.summable_nat_rpow_inv.mpr (by norm_num)
    set S : ℝ := ∑' r : ℕ, ((r : ℝ) ^ (3 / 2 : ℝ))⁻¹ with hS_def
    have hS_pos : 0 < S := by
      have h1 : ((1 : ℕ) : ℝ) ^ (3 / 2 : ℝ) = 1 := by simp
      have hle : (((1 : ℕ) : ℝ) ^ (3 / 2 : ℝ))⁻¹ ≤ S :=
        hsumm.le_tsum 1 fun r _ ↦ by positivity
      rw [h1, inv_one] at hle
      linarith
    set B : ℝ := (1 + 2 * (m : ℝ)) ^ m with hB_def
    have hB_pos : 0 < B := by positivity
    refine ⟨((m + 1 : ℕ) : ℝ) * B * S, by positivity, fun N ↦ ?_⟩
    let I : Finset (Fin (m + 1) → ℕ) := Fintype.piFinset fun _ ↦ Finset.Icc 1 N
    have h1 : ∑ n ∈ Finset.Icc 1 N, reciprocalDivisorSum n ^ (m + 1) ≤
        (N : ℝ) * ∑ d ∈ I,
          ((Finset.univ.sup' Finset.univ_nonempty d : ℕ) : ℝ)⁻¹ *
            ∏ i : Fin (m + 1), (d i : ℝ)⁻¹ := by
      rw [sum_Icc_reciprocalDivisorSum_pow_eq_sum_pi m N, Finset.mul_sum]
      refine Finset.sum_le_sum fun d hd ↦ ?_
      have hd_pos : ∀ i, 0 < d i := fun i ↦
        (Finset.mem_Icc.mp (Fintype.mem_piFinset.mp hd i)).1
      have hlcm_pos : 0 < Finset.univ.lcm d := lcm_pos_of_forall_pos hd_pos
      rw [card_filter_Icc_dvd (Finset.univ.lcm d) N hlcm_pos]
      have hdiv_le : ((N / Finset.univ.lcm d : ℕ) : ℝ) ≤
          (N : ℝ) * ((Finset.univ.lcm d : ℕ) : ℝ)⁻¹ := by
        rw [← div_eq_mul_inv, le_div_iff₀ (Nat.cast_pos.mpr hlcm_pos)]
        exact_mod_cast (mul_comm (N / Finset.univ.lcm d) (Finset.univ.lcm d) ▸
          Nat.mul_div_le N (Finset.univ.lcm d))
      have hsup_le_lcm : Finset.univ.sup' Finset.univ_nonempty d ≤ Finset.univ.lcm d := by
        obtain ⟨j, _, hj⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty d
        rw [hj]
        exact Nat.le_of_dvd hlcm_pos (Finset.dvd_lcm (Finset.mem_univ j))
      have hsup_pos : 0 < Finset.univ.sup' Finset.univ_nonempty d := by
        obtain ⟨j, _, hj⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty d
        rw [hj]
        exact hd_pos j
      have hinv_le : ((Finset.univ.lcm d : ℕ) : ℝ)⁻¹ ≤
          ((Finset.univ.sup' Finset.univ_nonempty d : ℕ) : ℝ)⁻¹ := by
        gcongr
      have hprod_nonneg : 0 ≤ ∏ i : Fin (m + 1), (d i : ℝ)⁻¹ :=
        Finset.prod_nonneg fun _ _ ↦ by positivity
      calc ((N / Finset.univ.lcm d : ℕ) : ℝ) * ∏ i : Fin (m + 1), (d i : ℝ)⁻¹
          ≤ ((N : ℝ) * ((Finset.univ.lcm d : ℕ) : ℝ)⁻¹) * ∏ i : Fin (m + 1), (d i : ℝ)⁻¹ :=
            mul_le_mul_of_nonneg_right hdiv_le hprod_nonneg
        _ ≤ ((N : ℝ) * ((Finset.univ.sup' Finset.univ_nonempty d : ℕ) : ℝ)⁻¹) *
              ∏ i : Fin (m + 1), (d i : ℝ)⁻¹ :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hinv_le (Nat.cast_nonneg N))
              hprod_nonneg
        _ = (N : ℝ) * (((Finset.univ.sup' Finset.univ_nonempty d : ℕ) : ℝ)⁻¹ *
              ∏ i : Fin (m + 1), (d i : ℝ)⁻¹) := mul_assoc _ _ _
    have h2 : ∑ r ∈ Finset.Icc 1 N,
        ((r : ℝ) ^ 2)⁻¹ * (∑ a ∈ Finset.Icc 1 r, (a : ℝ)⁻¹) ^ m ≤ B * S := by
      calc ∑ r ∈ Finset.Icc 1 N, ((r : ℝ) ^ 2)⁻¹ * (∑ a ∈ Finset.Icc 1 r, (a : ℝ)⁻¹) ^ m
          ≤ ∑ r ∈ Finset.Icc 1 N, ((r : ℝ) ^ 2)⁻¹ * (1 + Real.log (r : ℝ)) ^ m := by
            refine Finset.sum_le_sum fun r _ ↦ mul_le_mul_of_nonneg_left ?_ (by positivity)
            exact pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ ↦ by positivity)
              (sum_Icc_inv_le_one_add_log r) m
        _ ≤ ∑ r ∈ Finset.Icc 1 N, ((r : ℝ) ^ 2)⁻¹ * (B * (r : ℝ) ^ (1 / 2 : ℝ)) := by
            refine Finset.sum_le_sum fun r hr ↦ mul_le_mul_of_nonneg_left ?_ (by positivity)
            have hr1 : (1 : ℝ) ≤ (r : ℝ) := by
              exact_mod_cast (Finset.mem_Icc.mp hr).1
            exact one_add_log_pow_le_mul_rpow_half m hr1
        _ = B * ∑ r ∈ Finset.Icc 1 N, ((r : ℝ) ^ (3 / 2 : ℝ))⁻¹ := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun r hr ↦ ?_
            have hr_pos : (0 : ℝ) < (r : ℝ) := by
              exact_mod_cast (Finset.mem_Icc.mp hr).1
            have hrpow : ((r : ℝ) ^ 2)⁻¹ * (r : ℝ) ^ (1 / 2 : ℝ) =
                ((r : ℝ) ^ (3 / 2 : ℝ))⁻¹ := by
              rw [← Real.rpow_natCast (r : ℝ) 2, ← Real.rpow_neg hr_pos.le,
                ← Real.rpow_add hr_pos, ← Real.rpow_neg hr_pos.le]
              norm_num
            calc ((r : ℝ) ^ 2)⁻¹ * (B * (r : ℝ) ^ (1 / 2 : ℝ))
                = B * (((r : ℝ) ^ 2)⁻¹ * (r : ℝ) ^ (1 / 2 : ℝ)) := by ring
              _ = B * ((r : ℝ) ^ (3 / 2 : ℝ))⁻¹ := by rw [hrpow]
        _ ≤ B * S := by
            gcongr
            exact hsumm.sum_le_tsum (Finset.Icc 1 N) fun r _ ↦ by positivity
    calc ∑ n ∈ Finset.Icc 1 N, reciprocalDivisorSum n ^ (m + 1)
        ≤ (N : ℝ) * ∑ d ∈ I,
            ((Finset.univ.sup' Finset.univ_nonempty d : ℕ) : ℝ)⁻¹ *
              ∏ i : Fin (m + 1), (d i : ℝ)⁻¹ := h1
      _ ≤ (N : ℝ) * (((m + 1 : ℕ) : ℝ) *
            ∑ r ∈ Finset.Icc 1 N,
              ((r : ℝ) ^ 2)⁻¹ * (∑ a ∈ Finset.Icc 1 r, (a : ℝ)⁻¹) ^ m) :=
          mul_le_mul_of_nonneg_left (sum_pi_sup_inv_mul_prod_inv_le m N) (Nat.cast_nonneg N)
      _ ≤ (N : ℝ) * (((m + 1 : ℕ) : ℝ) * (B * S)) := by gcongr
      _ = ((m + 1 : ℕ) : ℝ) * B * S * (N : ℝ) := by ring

/-- Real-cutoff linear-growth bound for all moments of `Nat.reciprocalDivisorSum`:
for every `k : ℕ`, there exists `C > 0` such that for all `X : ℝ` with `1 ≤ X`,
`∑ n ∈ Finset.Icc 1 ⌊X⌋₊, reciprocalDivisorSum n ^ k ≤ C * X`. -/
theorem exists_const_sum_reciprocalDivisorSum_pow_le (k : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ X : ℝ, 1 ≤ X →
      ∑ n ∈ Finset.Icc 1 ⌊X⌋₊, reciprocalDivisorSum n ^ k ≤ C * X := by
  obtain ⟨C, hC_pos, hC⟩ := exists_const_sum_reciprocalDivisorSum_pow_le_nat k
  refine ⟨C, hC_pos, fun X hX ↦ ?_⟩
  calc ∑ n ∈ Finset.Icc 1 ⌊X⌋₊, reciprocalDivisorSum n ^ k
      ≤ C * (⌊X⌋₊ : ℝ) := hC ⌊X⌋₊
    _ ≤ C * X := mul_le_mul_of_nonneg_left (Nat.floor_le (zero_le_one.trans hX)) hC_pos.le

end Moments

/-! ### Concrete Witnesses -/

section Witnesses

/-- Evaluation at the first perfect number: `reciprocalDivisorSum 6 = 2`. -/
theorem reciprocalDivisorSum_six : reciprocalDivisorSum 6 = 2 := by
  rw [reciprocalDivisorSum_def]
  have hdiv : (6 : ℕ).divisors = {1, 2, 3, 6} := by decide
  rw [hdiv]
  norm_num

/-- Concrete partial-sum witness for `k = 1` and `N = 3`:
`∑ n ∈ Finset.Icc 1 3, reciprocalDivisorSum n = 23 / 6`. -/
theorem sum_Icc_reciprocalDivisorSum_three :
    ∑ n ∈ Finset.Icc 1 3, reciprocalDivisorSum n = 23 / 6 := by
  have hIcc : Finset.Icc 1 3 = {1, 2, 3} := by decide
  rw [hIcc, Finset.sum_insert (by decide), Finset.sum_pair (by decide),
    reciprocalDivisorSum_one, reciprocalDivisorSum_prime Nat.prime_two,
    reciprocalDivisorSum_prime Nat.prime_three]
  norm_num

end Witnesses

end Nat
