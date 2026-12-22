module

public import PaperLib.Combinatorics.Enumerative.WeightedPartition
public import Mathlib.Analysis.Complex.Basic

import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.SpecialFunctions.Log.Summable

/-!
# Analytic Convergence and Infinite Products for Weighted Partition Generating Functions

Analytic unit-disc convergence ($|q| < 1$ over $\mathbb{R}$, $\lVert q \rVert < 1$ over
$\mathbb{C}$, and uniformly over every complete normed field $\mathbb{k}$) for the
sequence-weighted colored partition generating functions $\sum_{n = 0}^\infty p_\alpha(n) q^n$ of
`PaperLib.Combinatorics.Enumerative.WeightedPartition`.

Under polynomial weight growth (`Combinatorics.HasPolyWeightGrowth α`)—or more generally whenever
$\sum_{k = 0}^\infty \alpha(k + 1) \lVert q \rVert^{k + 1}$ converges—we establish:
1. Absolute summability of $\sum_{n = 0}^\infty p_\alpha(n) q^n$ on $\lVert q \rVert < 1$.
2. Unconditional convergence (`Multipliable`, `HasProd`) and non-vanishing of the Euler infinite
   product $\prod_{k = 0}^\infty ((1 - q^{k + 1})^{\alpha(k + 1)})^{-1}$, and strict positivity
   over $\mathbb{R}$ on $(-1, 1)$.
3. Equality $\sum_{n = 0}^\infty p_\alpha(n) q^n =
   \prod_{k = 0}^\infty ((1 - q^{k + 1})^{\alpha(k + 1)})^{-1}$, positive-index $\mathbb{N}_+$
   forms, and subset-restricted $S \subseteq \mathbb{N}$ forms without `[DecidablePred]`.
4. Exact radius of convergence $1$ (when $\exists m \ge 1,\ \alpha(m) \ge 1$), exponential-weight
   divergence sharpness witness ($\alpha(m) = 2^m$ at $q = 1 / 2$), power-weight specializations,
   Euler's analytic partition identity, and MacMahon's analytic plane-partition identity.

## Main declarations
- Growth predicate: `HasPolyWeightGrowth`, `hasPolyWeightGrowth_def`, `hasPolyWeightGrowth_iff`,
  `hasPolyWeightGrowth_congr`, `HasPolyWeightGrowth.mono`, `hasPolyWeightGrowth_{const,id,pow,
  pow_pred,add,mul,const_mul,indicator,const_one,sq}`, `not_hasPolyWeightGrowth_two_pow`,
  `weightedDivisorSum_le_of_le`, `HasPolyWeightGrowth.summable_{succ_,}mul_pow`.
- Lower bounds: `weightedPartitionCount_single_eq_ite_dvd`, `le_weightedPartitionCount`,
  `one_le_weightedPartitionCount_mul`.
- Complete normed field core (`_of_summable` and `HasPolyWeightGrowth`):
  `summable_norm_weightedPartitionCount_mul_pow*`, `summable_weightedPartitionCount_mul_pow*`,
  `multipliable_inv_one_sub_pow*`, `tprod_inv_one_sub_pow_ne_zero*`,
  `hasProd_weightedPartitionCount*`, `hasSum_weightedPartitionCount_mul_pow_tprod`,
  `tsum_weightedPartitionCount_eq_tprod*`, `one_add_tsum_pnat_weightedPartitionCount_eq_tprod`,
  `tsum_weightedPartitionCountOn_eq_tprod*`, `one_add_tsum_pnat_weightedPartitionCountOn_eq_tprod`.
- Real (`|q| < 1`) & complex (`‖q‖ < 1`) specializations: `summable_norm_real_*`,
  `summable_real_*`, `multipliable_real_*`, `hasProd_real_*`, `hasSum_real_*`,
  `tsum_real_weightedPartitionCount_eq_tprod`, `tsum_real_weightedPartitionCount_pos`,
  `one_add_tsum_pnat_real_*`, `tsum_real_weightedPartitionCountOn_eq_tprod`,
  `summable_norm_complex_*`, `summable_complex_*`, `multipliable_complex_*`,
  `hasProd_complex_*`, `hasSum_complex_*`, `tsum_complex_weightedPartitionCount_eq_tprod`,
  `one_add_tsum_pnat_complex_*`, `tsum_complex_weightedPartitionCountOn_eq_tprod`.
- Euler, MacMahon, sharpness & witnesses:
  `tsum_{real,complex}_weightedPartitionCount_pow_pred_eq_tprod`,
  `tsum_{real,complex}_card_partition_eq_tprod`,
  `tsum_{real,complex}_natCard_planePartition_eq_tprod`,
  `not_summable_real_weightedPartitionCount_of_one_le_abs`,
  `not_summable_complex_weightedPartitionCount_of_one_le_norm`,
  `not_summable_real_weightedPartitionCount_two_pow_half`,
  `tsum_weightedPartitionCount_zero_eval`, `tprod_inv_one_sub_zero_pow`,
  `summable_real_weightedPartitionCount_const_one_half`,
  `one_lt_tsum_real_weightedPartitionCount_const_one_half`,
  `tsum_real_weightedPartitionCount_const_one_half_lt_id_half`.

## References

* Bernhard Heim, Markus Neuhauser, *Log-Concavity of Infinite Product Generating Functions*,
  arXiv:2202.00627 (2022) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Filter
open scoped Topology BigOperators PowerSeries

namespace Combinatorics

/-! ### Polynomial weight growth -/

/-- A weight sequence $\alpha : \mathbb{N} \to \mathbb{N}$ has **polynomial weight growth** if
there exist $C, k \in \mathbb{N}$ such that $\alpha(m) \le C m^k$ for all $m \ge 1$ (`α 0` is
unconstrained, matching `Combinatorics.weightedPartitionCount`). -/
def HasPolyWeightGrowth (α : ℕ → ℕ) : Prop :=
  ∃ C k : ℕ, ∀ m : ℕ, 1 ≤ m → α m ≤ C * m ^ k

/-- Definitional unfolding of `Combinatorics.HasPolyWeightGrowth`. -/
theorem hasPolyWeightGrowth_def (α : ℕ → ℕ) :
    HasPolyWeightGrowth α = (∃ C k : ℕ, ∀ m : ℕ, 1 ≤ m → α m ≤ C * m ^ k) := rfl

@[simp, grind =] theorem hasPolyWeightGrowth_iff (α : ℕ → ℕ) :
    HasPolyWeightGrowth α ↔ ∃ C k : ℕ, ∀ m : ℕ, 1 ≤ m → α m ≤ C * m ^ k := Iff.rfl

/-- Transfer of `HasPolyWeightGrowth` under pointwise domination on positive indices. -/
theorem HasPolyWeightGrowth.mono {α β : ℕ → ℕ} (hβ : HasPolyWeightGrowth β)
    (h : ∀ m : ℕ, 1 ≤ m → α m ≤ β m) : HasPolyWeightGrowth α := by
  obtain ⟨C, k, hC⟩ := hβ; exact ⟨C, k, fun m hm ↦ (h m hm).trans (hC m hm)⟩

/-- Congruence of `HasPolyWeightGrowth` on positive indices (`α 0` is irrelevant). -/
theorem hasPolyWeightGrowth_congr {α β : ℕ → ℕ} (h : ∀ m : ℕ, 1 ≤ m → α m = β m) :
    HasPolyWeightGrowth α ↔ HasPolyWeightGrowth β :=
  ⟨fun hα ↦ hα.mono fun m hm ↦ (h m hm).symm.le, fun hβ ↦ hβ.mono fun m hm ↦ (h m hm).le⟩

/-- Every constant weight sequence has polynomial weight growth. -/
theorem hasPolyWeightGrowth_const (c : ℕ) : HasPolyWeightGrowth (fun _ ↦ c) :=
  ⟨c, 0, fun _ _ ↦ by simp⟩

/-- The identity weight sequence `id` (plane-partition weights) has polynomial weight growth. -/
theorem hasPolyWeightGrowth_id : HasPolyWeightGrowth id := ⟨1, 1, fun _ _ ↦ by simp⟩

/-- Every monomial weight sequence `m ↦ m ^ k` has polynomial weight growth. -/
theorem hasPolyWeightGrowth_pow (k : ℕ) : HasPolyWeightGrowth (fun m ↦ m ^ k) :=
  ⟨1, k, fun _ _ ↦ by simp⟩

/-- Every shifted power-weight sequence `m ↦ m ^ (d - 1)` has polynomial weight growth. -/
theorem hasPolyWeightGrowth_pow_pred (d : ℕ) : HasPolyWeightGrowth (fun m ↦ m ^ (d - 1)) :=
  hasPolyWeightGrowth_pow (d - 1)

/-- Pointwise sums preserve `HasPolyWeightGrowth`. -/
theorem hasPolyWeightGrowth_add {α β : ℕ → ℕ} (hα : HasPolyWeightGrowth α)
    (hβ : HasPolyWeightGrowth β) : HasPolyWeightGrowth (fun m ↦ α m + β m) := by
  obtain ⟨C₁, k₁, h₁⟩ := hα; obtain ⟨C₂, k₂, h₂⟩ := hβ
  refine ⟨C₁ + C₂, max k₁ k₂, fun m hm ↦ ?_⟩
  calc α m + β m
      ≤ C₁ * m ^ k₁ + C₂ * m ^ k₂ := Nat.add_le_add (h₁ m hm) (h₂ m hm)
    _ ≤ C₁ * m ^ max k₁ k₂ + C₂ * m ^ max k₁ k₂ :=
        Nat.add_le_add (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hm (le_max_left k₁ k₂)))
          (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hm (le_max_right k₁ k₂)))
    _ = (C₁ + C₂) * m ^ max k₁ k₂ := (Nat.add_mul C₁ C₂ _).symm

/-- Pointwise products preserve `HasPolyWeightGrowth`. -/
theorem hasPolyWeightGrowth_mul {α β : ℕ → ℕ} (hα : HasPolyWeightGrowth α)
    (hβ : HasPolyWeightGrowth β) : HasPolyWeightGrowth (fun m ↦ α m * β m) := by
  obtain ⟨C₁, k₁, h₁⟩ := hα; obtain ⟨C₂, k₂, h₂⟩ := hβ
  refine ⟨C₁ * C₂, k₁ + k₂, fun m hm ↦ ?_⟩
  calc α m * β m
      ≤ (C₁ * m ^ k₁) * (C₂ * m ^ k₂) := Nat.mul_le_mul (h₁ m hm) (h₂ m hm)
    _ = (C₁ * C₂) * m ^ (k₁ + k₂) := by rw [pow_add]; ring

/-- Scalar multiplication preserves `HasPolyWeightGrowth`. -/
theorem hasPolyWeightGrowth_const_mul (c : ℕ) {α : ℕ → ℕ} (hα : HasPolyWeightGrowth α) :
    HasPolyWeightGrowth (fun m ↦ c * α m) :=
  hasPolyWeightGrowth_mul (hasPolyWeightGrowth_const c) hα

/-- Indicator restriction to any subset `S : Set ℕ` preserves `HasPolyWeightGrowth` (no
`[DecidablePred]` instance required). -/
theorem hasPolyWeightGrowth_indicator (S : Set ℕ) {α : ℕ → ℕ} (hα : HasPolyWeightGrowth α) :
    HasPolyWeightGrowth (S.indicator α) :=
  hα.mono fun m _ ↦ by
    by_cases hm : m ∈ S
    · rw [Set.indicator_of_mem hm]
    · rw [Set.indicator_of_notMem hm]; exact Nat.zero_le _

/-- Elementary divisor-sum polynomial bound: if $\alpha(d) \le C d^k$ for all $1 \le d \le m$,
then $\sigma_\alpha(m) \le C m^{k + 2}$. -/
theorem weightedDivisorSum_le_of_le {α : ℕ → ℕ} {C k m : ℕ}
    (h : ∀ d, 1 ≤ d → d ≤ m → α d ≤ C * d ^ k) :
    weightedDivisorSum α m ≤ C * m ^ (k + 2) := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp
  · rw [weightedDivisorSum_def]
    have hsub : m.divisors ⊆ Finset.Icc 1 m := fun d hd ↦
      Finset.mem_Icc.mpr ⟨Nat.pos_of_mem_divisors hd, Nat.le_of_dvd hm (Nat.dvd_of_mem_divisors hd)⟩
    calc ∑ d ∈ m.divisors, d * α d
        ≤ ∑ d ∈ Finset.Icc 1 m, d * α d := Finset.sum_le_sum_of_subset hsub
      _ ≤ ∑ _d ∈ Finset.Icc 1 m, m * (C * m ^ k) :=
          Finset.sum_le_sum fun d hd ↦ by
            obtain ⟨hd1, hdm⟩ := Finset.mem_Icc.mp hd
            exact Nat.mul_le_mul hdm ((h d hd1 hdm).trans
              (Nat.mul_le_mul_left C (Nat.pow_le_pow_left hdm k)))
      _ = m * (m * (C * m ^ k)) := by rw [Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel]; rfl
      _ = C * m ^ (k + 2) := by rw [pow_add, sq]; ring

/-- Positive non-vacuity witness: constant `1` has polynomial weight growth. -/
theorem hasPolyWeightGrowth_const_one : HasPolyWeightGrowth (fun _ ↦ 1) :=
  hasPolyWeightGrowth_const 1

/-- Positive non-vacuity witness: `m ↦ m ^ 2` has polynomial weight growth. -/
theorem hasPolyWeightGrowth_sq : HasPolyWeightGrowth (fun m ↦ m ^ 2) :=
  hasPolyWeightGrowth_pow 2

/-- Negative non-tautology witness: the exponential sequence `m ↦ 2 ^ m` does **not** have
polynomial weight growth. -/
theorem not_hasPolyWeightGrowth_two_pow : ¬ HasPolyWeightGrowth (fun m ↦ 2 ^ m) := by
  rintro ⟨C, k, hC⟩
  have htend : Tendsto (fun m : ℕ ↦ (C : ℝ) * ((m : ℝ) ^ k * (1 / 2 : ℝ) ^ m)) atTop (𝓝 0) := by
    simpa only [mul_zero] using
      (tendsto_pow_const_mul_const_pow_of_lt_one k (by norm_num : (0 : ℝ) ≤ 1 / 2)
        (by norm_num : (1 / 2 : ℝ) < 1)).const_mul (C : ℝ)
  obtain ⟨N, hN⟩ := eventually_atTop.mp ((tendsto_order.mp htend).2 1 one_pos)
  set m := max N 1
  have hlt : (C : ℝ) * ((m : ℝ) ^ k * ((2 : ℝ) ^ m)⁻¹) < 1 := by
    simpa only [one_div, inv_pow] using hN m (le_max_left N 1)
  have hle : ((2 ^ m : ℕ) : ℝ) ≤ ((C * m ^ k : ℕ) : ℝ) := by exact_mod_cast hC m (le_max_right N 1)
  push_cast at hle
  have hmul : (C : ℝ) * (m : ℝ) ^ k < (2 : ℝ) ^ m := by
    calc (C : ℝ) * (m : ℝ) ^ k
        = ((C : ℝ) * ((m : ℝ) ^ k * ((2 : ℝ) ^ m)⁻¹)) * (2 : ℝ) ^ m := by field_simp
      _ < 1 * (2 : ℝ) ^ m := mul_lt_mul_of_pos_right hlt (by positivity)
      _ = (2 : ℝ) ^ m := one_mul _
  linarith

/-- Under `HasPolyWeightGrowth α`, $\sum_{k = 0}^\infty \alpha(k + 1) r^{k + 1}$ is summable for
every real $r$ with $|r| < 1$. -/
theorem HasPolyWeightGrowth.summable_succ_mul_pow {α : ℕ → ℕ} (hα : HasPolyWeightGrowth α)
    {r : ℝ} (hr : |r| < 1) : Summable (fun k : ℕ ↦ (α (k + 1) : ℝ) * r ^ (k + 1)) := by
  obtain ⟨C, d, hC⟩ := hα
  have hdom : Summable (fun m : ℕ ↦ (C : ℝ) * ((m : ℝ) ^ d * |r| ^ m)) :=
    (summable_pow_mul_geometric_of_norm_lt_one d
      (by rwa [Real.norm_eq_abs, abs_abs] : ‖|r|‖ < 1)).mul_left (C : ℝ)
  refine (hdom.comp_injective Nat.succ_injective).of_norm_bounded fun k ↦ ?_
  dsimp only [Function.comp_apply]
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (Nat.cast_nonneg _), abs_pow, ← mul_assoc]
  have hle : (α (k + 1) : ℝ) ≤ (C : ℝ) * ((k + 1 : ℕ) : ℝ) ^ d := by
    exact_mod_cast hC (k + 1) (Nat.succ_pos k)
  exact mul_le_mul_of_nonneg_right hle (pow_nonneg (abs_nonneg r) _)

/-- Under `HasPolyWeightGrowth α`, $\sum_{m = 0}^\infty \alpha(m) r^m$ is summable for $|r| < 1$. -/
theorem HasPolyWeightGrowth.summable_mul_pow {α : ℕ → ℕ} (hα : HasPolyWeightGrowth α)
    {r : ℝ} (hr : |r| < 1) : Summable (fun m : ℕ ↦ (α m : ℝ) * r ^ m) :=
  (summable_nat_add_iff 1).mp (hα.summable_succ_mul_pow hr)

/-! ### Single-part counts, lower bounds, and finite-cutoff expansions -/

/-- Exact evaluation of `weightedPartitionCount` for a single part size `m ≥ 1` with multiplicity
`1`: equals `1` if `m ∣ n` and `0` otherwise. -/
theorem weightedPartitionCount_single_eq_ite_dvd {m : ℕ} (hm : 1 ≤ m) (n : ℕ) :
    weightedPartitionCount (fun k ↦ if k = m then 1 else 0) n = if m ∣ n then 1 else 0 := by
  have hm0 : m ≠ 0 := by omega
  refine Nat.cast_injective (R := ℤ) ?_
  have hcoeff := PowerSeries.coeff_weightedPartitionSeries_eq_coeff_prod (R := ℤ)
    (fun k ↦ if k = m then 1 else 0) (Nat.le_max_left n m)
  rw [PowerSeries.coeff_weightedPartitionSeries] at hcoeff
  have hprod :
      (∏ k ∈ Finset.range (max n m),
          (((PowerSeries.oneSubXPowUnit ℤ (k + 1) k.succ_ne_zero)⁻¹ ^
            (if k + 1 = m then 1 else 0) : (ℤ⟦X⟧)ˣ) : ℤ⟦X⟧)) =
        (((PowerSeries.oneSubXPowUnit ℤ m hm0)⁻¹ : (ℤ⟦X⟧)ˣ) : ℤ⟦X⟧) := by
    rw [Finset.prod_eq_single (m - 1)]
    · have hsub : m - 1 + 1 = m := Nat.sub_add_cancel hm; simp only [hsub, ↓reduceIte, pow_one]
    · intro k _ hk; rw [ite_eq_right (by omega : k + 1 ≠ m), pow_zero, Units.val_one]
    · intro hnot; exact absurd (Finset.mem_range.mpr (by omega)) hnot
  rw [hcoeff, hprod, PowerSeries.val_inv_oneSubXPowUnit, PowerSeries.coeff_expand]
  by_cases hdvd : m ∣ n <;> simp [hdvd]

/-- Single-part lower bound: for every $n \ge 1$, $\alpha(n) \le p_\alpha(n)$. -/
theorem le_weightedPartitionCount (α : ℕ → ℕ) {n : ℕ} (hn : 1 ≤ n) :
    α n ≤ weightedPartitionCount α n := by
  have h1 : weightedDivisorSum α n * weightedPartitionCount α (n - n) ≤
      n * weightedPartitionCount α n := by
    rw [mul_weightedPartitionCount_eq_sum_Icc]
    exact Finset.single_le_sum
      (f := fun m ↦ weightedDivisorSum α m * weightedPartitionCount α (n - m))
      (fun _ _ ↦ Nat.zero_le _) (Finset.mem_Icc.mpr ⟨hn, le_rfl⟩)
  rw [Nat.sub_self, weightedPartitionCount_zero, mul_one] at h1
  have h2 : n * α n ≤ weightedDivisorSum α n := by
    rw [weightedDivisorSum_def]
    exact Finset.single_le_sum (f := fun d ↦ d * α d) (fun _ _ ↦ Nat.zero_le _)
      (Nat.mem_divisors_self n (by omega))
  exact Nat.le_of_mul_le_mul_left (h2.trans h1) (by omega)

/-- Repeated-part lower bound: if $1 \le m$ and $1 \le \alpha(m)$, then $1 \le p_\alpha(m k)$ for
every $k \in \mathbb{N}$. -/
theorem one_le_weightedPartitionCount_mul {α : ℕ → ℕ} {m : ℕ} (hm : 1 ≤ m)
    (hα : 1 ≤ α m) (k : ℕ) : 1 ≤ weightedPartitionCount α (m * k) := by
  have hle : weightedPartitionCount (fun j ↦ if j = m then 1 else 0) (m * k) ≤
      weightedPartitionCount α (m * k) :=
    weightedPartitionCount_mono fun j _ _ ↦ by
      by_cases hj : j = m
      · subst hj; simpa using hα
      · simp [hj]
  rwa [weightedPartitionCount_single_eq_ite_dvd hm, ite_eq_left (dvd_mul_right m k)] at hle

private def truncWeight (α : ℕ → ℕ) (N k : ℕ) : ℕ := if k ≤ N then α k else 0

private lemma weightedPartitionCount_truncWeight_eq_of_le (α : ℕ → ℕ) {n N : ℕ} (hn : n ≤ N) :
    weightedPartitionCount (truncWeight α N) n = weightedPartitionCount α n :=
  weightedPartitionCount_congr fun _ _ hmn ↦ by simp [truncWeight, hmn.trans hn]

private lemma weightedPartitionCount_truncWeight_le (α : ℕ → ℕ) (N n : ℕ) :
    weightedPartitionCount (truncWeight α N) n ≤ weightedPartitionCount α n :=
  weightedPartitionCount_mono fun _ _ _ ↦ by
    dsimp only [truncWeight]; split_ifs <;> [exact le_rfl; exact Nat.zero_le _]

private lemma norm_natCast_le_self {𝕜 : Type*} [NormedField 𝕜] (n : ℕ) : ‖(n : 𝕜)‖ ≤ (n : ℝ) := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [Nat.cast_succ, Nat.cast_succ]
    exact (norm_add_le (k : 𝕜) 1).trans (by rw [norm_one]; linarith)

private lemma one_sub_norm_le_norm_one_sub_pow {𝕜 : Type*} [NormedField 𝕜] {q : 𝕜}
    (hq : ‖q‖ < 1) {m : ℕ} (hm : 1 ≤ m) : 1 - ‖q‖ ≤ ‖1 - q ^ m‖ := by
  have h1 : ‖q‖ ^ m ≤ ‖q‖ := pow_le_of_le_one (norm_nonneg q) hq.le (by omega)
  have h2 := norm_sub_norm_le (1 : 𝕜) (q ^ m); rw [norm_one, norm_pow] at h2; linarith

private lemma one_sub_pow_ne_zero {𝕜 : Type*} [NormedField 𝕜] {q : 𝕜} (hq : ‖q‖ < 1)
    {m : ℕ} (hm : 1 ≤ m) : (1 : 𝕜) - q ^ m ≠ 0 := fun h ↦ by
  have hle := one_sub_norm_le_norm_one_sub_pow hq hm; rw [h, norm_zero] at hle; linarith

private lemma hasSum_single_field {𝕜 : Type*} [NormedField 𝕜]
    {m : ℕ} (hm : 1 ≤ m) {q : 𝕜} (hq : ‖q‖ < 1) :
    HasSum (fun n : ℕ ↦ (weightedPartitionCount (fun k ↦ if k = m then 1 else 0) n : 𝕜) * q ^ n)
      (1 - q ^ m)⁻¹ := by
  have hlt : ‖q ^ m‖ < 1 := by rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg q) hq (by omega)
  have hgeom : HasSum (fun j : ℕ ↦ (q ^ m) ^ j) (1 - q ^ m)⁻¹ := by
    simpa only [Ring.inverse_eq_inv'] using hasSum_geometric_of_norm_lt_one hlt
  have hinj : Function.Injective (fun j : ℕ ↦ m * j) := mul_right_injective₀ (by omega)
  have hsup : ∀ n : ℕ, n ∉ Set.range (fun j : ℕ ↦ m * j) →
      (weightedPartitionCount (fun k ↦ if k = m then 1 else 0) n : 𝕜) * q ^ n = 0 := fun n hn ↦ by
    have hndvd : ¬ m ∣ n := fun ⟨j, hj⟩ ↦ hn ⟨j, hj.symm⟩
    rw [weightedPartitionCount_single_eq_ite_dvd hm n, ite_eq_right hndvd, Nat.cast_zero, zero_mul]
  rw [← hinj.hasSum_iff hsup]
  refine hgeom.congr_fun fun j ↦ ?_
  rw [Function.comp_apply, weightedPartitionCount_single_eq_ite_dvd hm (m * j),
    ite_eq_left (dvd_mul_right m j), Nat.cast_one, one_mul, pow_mul]

private lemma summable_norm_of_real_summable {𝕜 : Type*} [NormedField 𝕜] {α : ℕ → ℕ} {q : 𝕜}
    (h : Summable (fun n : ℕ ↦ (weightedPartitionCount α n : ℝ) * ‖q‖ ^ n)) :
    Summable (fun n : ℕ ↦ ‖(weightedPartitionCount α n : 𝕜) * q ^ n‖) :=
  h.of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun _ ↦ by
    rw [norm_mul, norm_pow]
    exact mul_le_mul_of_nonneg_right (norm_natCast_le_self _) (pow_nonneg (norm_nonneg q) _)

private lemma summable_norm_real_nonneg {α : ℕ → ℕ} {r : ℝ} (hr0 : 0 ≤ r)
    (h : Summable (fun n : ℕ ↦ (weightedPartitionCount α n : ℝ) * r ^ n)) :
    Summable (fun n : ℕ ↦ ‖(weightedPartitionCount α n : ℝ) * r ^ n‖) :=
  h.congr fun _ ↦ (Real.norm_of_nonneg (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hr0 _))).symm

private lemma hasSum_cauchy_antidiagonal {R : Type*} [NormedRing R] [CompleteSpace R]
    {f g : ℕ → R} {A B : R} (hf : HasSum f A) (hg : HasSum g B)
    (hfn : Summable fun n ↦ ‖f n‖) (hgn : Summable fun n ↦ ‖g n‖) :
    HasSum (fun n ↦ ∑ kl ∈ Finset.antidiagonal n, f kl.1 * g kl.2) (A * B) := by
  have hsum := summable_sum_mul_antidiagonal_of_summable_mul (summable_mul_of_summable_norm hfn hgn)
  have heq : A * B = ∑' n, ∑ kl ∈ Finset.antidiagonal n, f kl.1 * g kl.2 := by
    rw [← hf.tsum_eq, ← hg.tsum_eq]
    exact tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm hfn hgn
  rw [heq]; exact hsum.hasSum

private lemma hasSum_weightedPartitionCount_add {𝕜 : Type*} [NormedField 𝕜] [CompleteSpace 𝕜]
    {α β : ℕ → ℕ} {q A B : 𝕜}
    (hα : HasSum (fun n : ℕ ↦ (weightedPartitionCount α n : 𝕜) * q ^ n) A)
    (hβ : HasSum (fun n : ℕ ↦ (weightedPartitionCount β n : 𝕜) * q ^ n) B)
    (hαn : Summable (fun n : ℕ ↦ ‖(weightedPartitionCount α n : 𝕜) * q ^ n‖))
    (hβn : Summable (fun n : ℕ ↦ ‖(weightedPartitionCount β n : 𝕜) * q ^ n‖)) :
    HasSum (fun n : ℕ ↦ (weightedPartitionCount (fun k ↦ α k + β k) n : 𝕜) * q ^ n) (A * B) := by
  refine (hasSum_cauchy_antidiagonal hα hβ hαn hβn).congr_fun fun n ↦ ?_
  symm; rw [weightedPartitionCount_add, Nat.cast_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun ij hij ↦ ?_
  rw [Nat.cast_mul, ← Finset.mem_antidiagonal.mp hij, pow_add, mul_mul_mul_comm]

private lemma hasSum_zero_weight_mul_pow {𝕜 : Type*} [NormedField 𝕜] (q : 𝕜) :
    HasSum (fun n : ℕ ↦ (weightedPartitionCount (fun _ ↦ 0) n : 𝕜) * q ^ n) 1 := by
  refine (hasSum_ite_eq 0 (1 : 𝕜)).congr_fun fun n ↦ ?_
  by_cases hn : n = 0
  · subst hn; simp
  · simp [hn]

private lemma hasSum_singleton_pow {𝕜 : Type*} [NormedField 𝕜] [CompleteSpace 𝕜]
    {m : ℕ} (hm : 1 ≤ m) (c : ℕ) {q : 𝕜} (hq : ‖q‖ < 1) :
    HasSum (fun n : ℕ ↦
      (weightedPartitionCount (fun k ↦ if k = m then c else 0) n : ℝ) * ‖q‖ ^ n)
      (((1 - ‖q‖ ^ m) ^ c)⁻¹) ∧
    HasSum (fun n : ℕ ↦
      (weightedPartitionCount (fun k ↦ if k = m then c else 0) n : 𝕜) * q ^ n)
      (((1 - q ^ m) ^ c)⁻¹) := by
  have hqn : ‖‖q‖‖ < 1 := by rwa [Real.norm_of_nonneg (norm_nonneg q)]
  induction c with
  | zero =>
    simp only [ite_self, pow_zero, inv_one]
    exact ⟨hasSum_zero_weight_mul_pow ‖q‖, hasSum_zero_weight_mul_pow q⟩
  | succ c ih =>
    have hsingleR := hasSum_single_field (𝕜 := ℝ) hm hqn
    have hstepR := hasSum_weightedPartitionCount_add ih.1 hsingleR
      (summable_norm_real_nonneg (norm_nonneg q) ih.1.summable)
      (summable_norm_real_nonneg (norm_nonneg q) hsingleR.summable)
    have hstepK := hasSum_weightedPartitionCount_add ih.2 (hasSum_single_field (𝕜 := 𝕜) hm hq)
      (summable_norm_of_real_summable ih.1.summable)
      (summable_norm_of_real_summable hsingleR.summable)
    have hfn : (fun k ↦ (if k = m then c else 0) + (if k = m then 1 else 0)) =
        (fun k ↦ if k = m then c + 1 else 0) := by funext k; split_ifs <;> simp
    rw [hfn] at hstepR hstepK
    exact ⟨by convert hstepR using 1; rw [pow_succ, mul_inv],
      by convert hstepK using 1; rw [pow_succ, mul_inv]⟩

private lemma hasSum_truncWeight {𝕜 : Type*} [NormedField 𝕜] [CompleteSpace 𝕜]
    (α : ℕ → ℕ) (N : ℕ) {q : 𝕜} (hq : ‖q‖ < 1) :
    HasSum (fun n : ℕ ↦ (weightedPartitionCount (truncWeight α N) n : ℝ) * ‖q‖ ^ n)
      (∏ k ∈ Finset.range N, ((1 - ‖q‖ ^ (k + 1)) ^ α (k + 1))⁻¹) ∧
    HasSum (fun n : ℕ ↦ (weightedPartitionCount (truncWeight α N) n : 𝕜) * q ^ n)
      (∏ k ∈ Finset.range N, ((1 - q ^ (k + 1)) ^ α (k + 1))⁻¹) := by
  induction N with
  | zero =>
    have hcongr : ∀ n : ℕ, weightedPartitionCount (truncWeight α 0) n =
        weightedPartitionCount (fun _ ↦ 0) n := fun n ↦
      weightedPartitionCount_congr fun m hm _ ↦ by
        dsimp only [truncWeight]; rw [ite_eq_right (by omega : ¬ m ≤ 0)]
    simp only [Finset.prod_range_zero]
    exact ⟨(hasSum_zero_weight_mul_pow ‖q‖).congr_fun fun n ↦ by rw [hcongr n],
      (hasSum_zero_weight_mul_pow q).congr_fun fun n ↦ by rw [hcongr n]⟩
  | succ N ih =>
    have hsingle := hasSum_singleton_pow (𝕜 := 𝕜) (Nat.succ_pos N) (α (N + 1)) hq
    have hstepR := hasSum_weightedPartitionCount_add ih.1 hsingle.1
      (summable_norm_real_nonneg (norm_nonneg q) ih.1.summable)
      (summable_norm_real_nonneg (norm_nonneg q) hsingle.1.summable)
    have hstepK := hasSum_weightedPartitionCount_add ih.2 hsingle.2
      (summable_norm_of_real_summable ih.1.summable)
      (summable_norm_of_real_summable hsingle.1.summable)
    have hcongr : ∀ n : ℕ,
        weightedPartitionCount (fun k ↦ truncWeight α N k + if k = N + 1 then α (N + 1) else 0) n =
          weightedPartitionCount (truncWeight α (N + 1)) n := fun n ↦
      weightedPartitionCount_congr fun m _ _ ↦ by
        dsimp only [truncWeight]
        by_cases h1 : m ≤ N
        · rw [ite_eq_left h1, ite_eq_right (by omega : m ≠ N + 1),
            ite_eq_left (by omega : m ≤ N + 1), add_zero]
        · by_cases h2 : m = N + 1
          · subst h2; rw [ite_eq_right h1, ite_eq_left rfl, ite_eq_left le_rfl, zero_add]
          · rw [ite_eq_right h1, ite_eq_right h2, ite_eq_right (by omega : ¬ m ≤ N + 1), add_zero]
    rw [Finset.prod_range_succ, Finset.prod_range_succ]
    exact ⟨hstepR.congr_fun fun n ↦ by rw [hcongr n], hstepK.congr_fun fun n ↦ by rw [hcongr n]⟩

private lemma prod_range_inv_one_sub_pow_le_exp {α : ℕ → ℕ} {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1)
    (hα : Summable (fun k : ℕ ↦ (α (k + 1) : ℝ) * r ^ (k + 1))) (N : ℕ) :
    (∏ k ∈ Finset.range N, ((1 - r ^ (k + 1)) ^ α (k + 1))⁻¹) ≤
      Real.exp ((∑' k : ℕ, (α (k + 1) : ℝ) * r ^ (k + 1)) / (1 - r)) := by
  have h1r : 0 < 1 - r := sub_pos.mpr hr1
  have hfac : ∀ k : ℕ, ((1 - r ^ (k + 1)) ^ α (k + 1))⁻¹ ≤
      Real.exp ((α (k + 1) : ℝ) * r ^ (k + 1) / (1 - r)) := fun k ↦ by
    have hrk_le : r ^ (k + 1) ≤ r := pow_le_of_le_one hr0 hr1.le (Nat.succ_ne_zero k)
    have hpos : 0 < 1 - r ^ (k + 1) := by linarith
    have hbase : (1 - r ^ (k + 1))⁻¹ ≤ Real.exp (r ^ (k + 1) / (1 - r)) := by
      calc (1 - r ^ (k + 1))⁻¹ = r ^ (k + 1) / (1 - r ^ (k + 1)) + 1 := by field_simp; ring
        _ ≤ r ^ (k + 1) / (1 - r) + 1 := by gcongr
        _ ≤ Real.exp (r ^ (k + 1) / (1 - r)) := Real.add_one_le_exp _
    calc ((1 - r ^ (k + 1)) ^ α (k + 1))⁻¹ = ((1 - r ^ (k + 1))⁻¹) ^ α (k + 1) := by rw [inv_pow]
      _ ≤ (Real.exp (r ^ (k + 1) / (1 - r))) ^ α (k + 1) :=
          pow_le_pow_left₀ (inv_nonneg.mpr hpos.le) hbase _
      _ = Real.exp ((α (k + 1) : ℝ) * r ^ (k + 1) / (1 - r)) := by
          rw [← Real.exp_natCast_mul]; ring_nf
  calc (∏ k ∈ Finset.range N, ((1 - r ^ (k + 1)) ^ α (k + 1))⁻¹)
      ≤ ∏ k ∈ Finset.range N, Real.exp ((α (k + 1) : ℝ) * r ^ (k + 1) / (1 - r)) :=
        Finset.prod_le_prod₀ (fun k _ ↦ inv_nonneg.mpr (pow_nonneg
          (sub_pos.mpr (pow_lt_one₀ hr0 hr1 (Nat.succ_ne_zero k))).le _)) (fun k _ ↦ hfac k)
    _ = Real.exp ((∑ k ∈ Finset.range N, (α (k + 1) : ℝ) * r ^ (k + 1)) / (1 - r)) := by
        rw [← Real.exp_sum, Finset.sum_div]
    _ ≤ Real.exp ((∑' k : ℕ, (α (k + 1) : ℝ) * r ^ (k + 1)) / (1 - r)) :=
        Real.exp_le_exp.mpr (div_le_div_of_nonneg_right
          (hα.sum_le_tsum (Finset.range N) fun _ _ ↦
            mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hr0 _)) h1r.le)

private lemma summable_real_nonneg_weightedPartitionCount_mul_pow {α : ℕ → ℕ} {r : ℝ}
    (hr0 : 0 ≤ r) (hr1 : r < 1)
    (hα : Summable (fun k : ℕ ↦ (α (k + 1) : ℝ) * r ^ (k + 1))) :
    Summable (fun n : ℕ ↦ (weightedPartitionCount α n : ℝ) * r ^ n) := by
  refine summable_of_sum_le
    (c := Real.exp ((∑' k : ℕ, (α (k + 1) : ℝ) * r ^ (k + 1)) / (1 - r)))
    (fun n ↦ mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hr0 n)) fun s ↦ ?_
  let N := s.sup id
  have htrunc := (hasSum_truncWeight (𝕜 := ℝ) α N (by rwa [Real.norm_of_nonneg hr0] : ‖r‖ < 1)).1
  simp only [Real.norm_of_nonneg hr0] at htrunc
  calc ∑ n ∈ s, (weightedPartitionCount α n : ℝ) * r ^ n
      = ∑ n ∈ s, (weightedPartitionCount (truncWeight α N) n : ℝ) * r ^ n :=
        Finset.sum_congr rfl fun n hn ↦ by
          have hle : n ≤ N := Finset.le_sup (f := id) hn
          rw [weightedPartitionCount_truncWeight_eq_of_le α hle]
    _ ≤ ∏ k ∈ Finset.range N, ((1 - r ^ (k + 1)) ^ α (k + 1))⁻¹ := by
        rw [← htrunc.tsum_eq]
        exact htrunc.summable.sum_le_tsum s fun n _ ↦
          mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hr0 n)
    _ ≤ Real.exp ((∑' k : ℕ, (α (k + 1) : ℝ) * r ^ (k + 1)) / (1 - r)) :=
        prod_range_inv_one_sub_pow_le_exp hr0 hr1 hα N

private lemma exp_sub_one_le_two_mul {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1 / 2) :
    Real.exp t - 1 ≤ 2 * t := by
  have hb := Real.exp_bound_div_one_sub_of_interval ht0 (by linarith : t < 1)
  have h2 : 1 / (1 - t) - 1 ≤ 2 * t := by
    rw [sub_le_iff_le_add, one_div, inv_le_iff_one_le_mul₀' (by linarith : 0 < 1 - t)]; nlinarith
  linarith

/-! ### General complete normed field convergence -/

section NormedFieldCore

variable {𝕜 : Type*} [NormedField 𝕜]

/-- Absolute summability of $\sum_{n = 0}^\infty p_\alpha(n) q^n$ over any normed field
$\mathbb{k}$ for $\lVert q \rVert < 1$, assuming
$\sum_{k = 0}^\infty \alpha(k + 1) \lVert q \rVert^{k + 1}$ is summable. -/
theorem summable_norm_weightedPartitionCount_mul_pow_of_summable {α : ℕ → ℕ} {q : 𝕜}
    (hα : Summable (fun k : ℕ ↦ (α (k + 1) : ℝ) * ‖q‖ ^ (k + 1))) (hq : ‖q‖ < 1) :
    Summable (fun n : ℕ ↦ ‖(weightedPartitionCount α n : 𝕜) * q ^ n‖) :=
  summable_norm_of_real_summable
    (summable_real_nonneg_weightedPartitionCount_mul_pow (norm_nonneg q) hq hα)

private lemma HasPolyWeightGrowth.summable_norm_succ {α : ℕ → ℕ} (hα : HasPolyWeightGrowth α)
    {q : 𝕜} (hq : ‖q‖ < 1) :
    Summable (fun k : ℕ ↦ (α (k + 1) : ℝ) * ‖q‖ ^ (k + 1)) :=
  hα.summable_succ_mul_pow (by rwa [abs_of_nonneg (norm_nonneg q)])

/-- Absolute summability of $\sum_{n = 0}^\infty p_\alpha(n) q^n$ over any normed field
$\mathbb{k}$ under `HasPolyWeightGrowth α` and $\lVert q \rVert < 1$. -/
theorem summable_norm_weightedPartitionCount_mul_pow {α : ℕ → ℕ} (hα : HasPolyWeightGrowth α)
    {q : 𝕜} (hq : ‖q‖ < 1) :
    Summable (fun n : ℕ ↦ ‖(weightedPartitionCount α n : 𝕜) * q ^ n‖) :=
  summable_norm_weightedPartitionCount_mul_pow_of_summable (hα.summable_norm_succ hq) hq

private lemma summable_norm_inv_one_sub_pow_sub_one {α : ℕ → ℕ} {q : 𝕜}
    (hα : Summable (fun k : ℕ ↦ (α (k + 1) : ℝ) * ‖q‖ ^ (k + 1))) (hq : ‖q‖ < 1) :
    Summable (fun k : ℕ ↦ ‖((1 - q ^ (k + 1)) ^ α (k + 1))⁻¹ - 1‖) := by
  have h1q : 0 < 1 - ‖q‖ := sub_pos.mpr hq
  let t : ℕ → ℝ := fun k ↦ (α (k + 1) : ℝ) * ‖q‖ ^ (k + 1) / (1 - ‖q‖)
  have ht_sum : Summable t := by simpa only [t, div_eq_mul_inv] using hα.mul_right (1 - ‖q‖)⁻¹
  have ht_ev : ∀ᶠ k : ℕ in atTop, t k ≤ 1 / 2 :=
    ((tendsto_order.mp ht_sum.tendsto_atTop_zero).2 (1 / 2) (by norm_num)).mono fun _ h ↦ h.le
  have hbound : ∀ k : ℕ, ‖((1 - q ^ (k + 1)) ^ α (k + 1))⁻¹ - 1‖ ≤ Real.exp (t k) - 1 := fun k ↦ by
    have hne : (1 : 𝕜) - q ^ (k + 1) ≠ 0 := one_sub_pow_ne_zero hq (Nat.succ_pos k)
    let x : 𝕜 := q ^ (k + 1) / (1 - q ^ (k + 1))
    have h1x : (1 - q ^ (k + 1))⁻¹ = 1 + x := by dsimp only [x]; field_simp; ring
    have hpow : ((1 - q ^ (k + 1)) ^ α (k + 1))⁻¹ = ∏ _ : Fin (α (k + 1)), (1 + x) := by
      rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← h1x, inv_pow]
    rw [hpow]
    have hle := Finset.norm_prod_one_add_sub_one_le (Finset.univ : Finset (Fin (α (k + 1))))
      (fun _ ↦ x)
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hle
    refine hle.trans (sub_le_sub_right (Real.exp_le_exp.mpr ?_) 1)
    have hxn : ‖x‖ ≤ ‖q‖ ^ (k + 1) / (1 - ‖q‖) := by
      dsimp only [x]; rw [norm_div, norm_pow]
      exact div_le_div_of_nonneg_left (pow_nonneg (norm_nonneg q) _) h1q
        (one_sub_norm_le_norm_one_sub_pow hq (Nat.succ_pos k))
    calc (α (k + 1) : ℝ) * ‖x‖
        ≤ (α (k + 1) : ℝ) * (‖q‖ ^ (k + 1) / (1 - ‖q‖)) :=
          mul_le_mul_of_nonneg_left hxn (Nat.cast_nonneg _)
      _ = t k := by dsimp only [t]; ring
  refine Summable.of_norm_bounded_eventually_nat (ht_sum.mul_left 2) ?_
  filter_upwards [ht_ev] with k hk
  rw [Real.norm_of_nonneg (norm_nonneg _)]
  exact (hbound k).trans (exp_sub_one_le_two_mul
    (div_nonneg (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg (norm_nonneg q) _)) h1q.le) hk)

private lemma tprod_subtype_inv_one_sub_pow_eq_tprod_indicator {S : Set ℕ}
    (hS : ∀ k ∈ S, 1 ≤ k) (α : ℕ → ℕ) (q : 𝕜) :
    (∏' k : S, ((1 - q ^ (k : ℕ)) ^ α k)⁻¹) =
      ∏' k : ℕ, ((1 - q ^ (k + 1)) ^ (S.indicator α (k + 1)))⁻¹ := by
  let i : S → ℕ := fun k ↦ (k : ℕ) - 1
  have hi : Function.Injective i := fun a b hab ↦ by
    have ha := hS a.val a.property; have hb := hS b.val b.property
    exact Subtype.ext (by dsimp only [i] at hab; omega)
  have hsupp : Function.mulSupport
      (fun k : ℕ ↦ ((1 - q ^ (k + 1)) ^ (S.indicator α (k + 1)))⁻¹) ⊆ Set.range i := by
    intro k hk; rw [Function.mem_mulSupport] at hk; by_contra hnot
    exact hk (by simp [Set.indicator_of_notMem (fun hm ↦ hnot ⟨⟨k + 1, hm⟩, by simp [i]⟩)])
  rw [← hi.tprod_eq hsupp]
  refine tprod_congr fun k ↦ ?_
  have hk1 : (k : ℕ) - 1 + 1 = (k : ℕ) := Nat.sub_add_cancel (hS k.val k.property)
  dsimp only [i]; rw [hk1, Set.indicator_of_mem k.property]

section Complete

variable [CompleteSpace 𝕜]

/-- Summability of $\sum_{n = 0}^\infty p_\alpha(n) q^n$ over any complete normed field. -/
theorem summable_weightedPartitionCount_mul_pow_of_summable {α : ℕ → ℕ} {q : 𝕜}
    (hα : Summable (fun k : ℕ ↦ (α (k + 1) : ℝ) * ‖q‖ ^ (k + 1))) (hq : ‖q‖ < 1) :
    Summable (fun n : ℕ ↦ (weightedPartitionCount α n : 𝕜) * q ^ n) :=
  (summable_norm_weightedPartitionCount_mul_pow_of_summable hα hq).of_norm

/-- Unconditional convergence (`Multipliable`) of the Euler infinite product over $\mathbb{k}$. -/
theorem multipliable_inv_one_sub_pow_of_summable {α : ℕ → ℕ} {q : 𝕜}
    (hα : Summable (fun k : ℕ ↦ (α (k + 1) : ℝ) * ‖q‖ ^ (k + 1))) (hq : ‖q‖ < 1) :
    Multipliable (fun k : ℕ ↦ ((1 - q ^ (k + 1)) ^ α (k + 1))⁻¹) := by
  simpa only [add_sub_cancel] using
    multipliable_one_add_of_summable (summable_norm_inv_one_sub_pow_sub_one hα hq)

/-- Non-vanishing of the Euler infinite product on $\lVert q \rVert < 1$. -/
theorem tprod_inv_one_sub_pow_ne_zero_of_summable {α : ℕ → ℕ} {q : 𝕜}
    (hα : Summable (fun k : ℕ ↦ (α (k + 1) : ℝ) * ‖q‖ ^ (k + 1))) (hq : ‖q‖ < 1) :
    (∏' k : ℕ, ((1 - q ^ (k + 1)) ^ α (k + 1))⁻¹) ≠ 0 := by
  have hne := tprod_one_add_ne_zero_of_summable
    (f := fun k : ℕ ↦ ((1 - q ^ (k + 1)) ^ α (k + 1))⁻¹ - 1)
    (fun k ↦ by
      rw [add_sub_cancel]
      exact inv_ne_zero (pow_ne_zero _ (one_sub_pow_ne_zero hq (Nat.succ_pos k))))
    (summable_norm_inv_one_sub_pow_sub_one hα hq)
  simpa only [add_sub_cancel] using hne

/-- Unconditional `HasProd` infinite-product identity over any complete normed field. -/
theorem hasProd_weightedPartitionCount_of_summable {α : ℕ → ℕ} {q : 𝕜}
    (hα : Summable (fun k : ℕ ↦ (α (k + 1) : ℝ) * ‖q‖ ^ (k + 1))) (hq : ‖q‖ < 1) :
    HasProd (fun k : ℕ ↦ ((1 - q ^ (k + 1)) ^ α (k + 1))⁻¹)
      (∑' n : ℕ, (weightedPartitionCount α n : 𝕜) * q ^ n) := by
  rw [(multipliable_inv_one_sub_pow_of_summable hα hq).hasProd_iff_tendsto_nat]
  have hbound := summable_real_nonneg_weightedPartitionCount_mul_pow (norm_nonneg q) hq hα
  have htend : Tendsto
      (fun N : ℕ ↦ ∑' n : ℕ, (weightedPartitionCount (truncWeight α N) n : 𝕜) * q ^ n)
      atTop (𝓝 (∑' n : ℕ, (weightedPartitionCount α n : 𝕜) * q ^ n)) := by
    refine tendsto_tsum_of_dominated_convergence hbound (fun n ↦ ?_) (Eventually.of_forall ?_)
    · refine tendsto_const_nhds.congr' ?_
      filter_upwards [eventually_ge_atTop n] with N hN
      rw [weightedPartitionCount_truncWeight_eq_of_le α hN]
    · intro N n; rw [norm_mul, norm_pow]
      have hmono : (weightedPartitionCount (truncWeight α N) n : ℝ) ≤
          (weightedPartitionCount α n : ℝ) := by
        exact_mod_cast weightedPartitionCount_truncWeight_le α N n
      exact mul_le_mul_of_nonneg_right ((norm_natCast_le_self _).trans hmono)
        (pow_nonneg (norm_nonneg q) n)
  exact htend.congr fun N ↦ (hasSum_truncWeight α N hq).2.tsum_eq

/-- Analytic Euler infinite-product identity over any complete normed field for
$\lVert q \rVert < 1$, under summability of
$\sum_{k = 0}^\infty \alpha(k + 1) \lVert q \rVert^{k + 1}$. -/
theorem tsum_weightedPartitionCount_eq_tprod_of_summable {α : ℕ → ℕ} {q : 𝕜}
    (hα : Summable (fun k : ℕ ↦ (α (k + 1) : ℝ) * ‖q‖ ^ (k + 1))) (hq : ‖q‖ < 1) :
    (∑' n : ℕ, (weightedPartitionCount α n : 𝕜) * q ^ n) =
      ∏' k : ℕ, ((1 - q ^ (k + 1)) ^ α (k + 1))⁻¹ :=
  (hasProd_weightedPartitionCount_of_summable hα hq).tprod_eq.symm

/-- Subset-restricted analytic infinite product over $\mathbb{k}$ for
$S \subseteq \mathbb{N}_{\ge 1}$ (no `[DecidablePred]` parameter). -/
theorem tsum_weightedPartitionCountOn_eq_tprod_of_summable {S : Set ℕ} (hS : ∀ k ∈ S, 1 ≤ k)
    {α : ℕ → ℕ} {q : 𝕜}
    (hα : Summable (fun k : ℕ ↦ ((S.indicator α (k + 1) : ℕ) : ℝ) * ‖q‖ ^ (k + 1)))
    (hq : ‖q‖ < 1) :
    (∑' n : ℕ, (weightedPartitionCountOn S α n : 𝕜) * q ^ n) =
      ∏' k : S, ((1 - q ^ (k : ℕ)) ^ α k)⁻¹ := by
  rw [tprod_subtype_inv_one_sub_pow_eq_tprod_indicator hS α q]
  simpa only [weightedPartitionCountOn_def] using
    tsum_weightedPartitionCount_eq_tprod_of_summable (α := S.indicator α) hα hq

/-- Summability over $\mathbb{k}$ under `HasPolyWeightGrowth α` and $\lVert q \rVert < 1$. -/
theorem summable_weightedPartitionCount_mul_pow {α : ℕ → ℕ} (hα : HasPolyWeightGrowth α)
    {q : 𝕜} (hq : ‖q‖ < 1) : Summable (fun n : ℕ ↦ (weightedPartitionCount α n : 𝕜) * q ^ n) :=
  summable_weightedPartitionCount_mul_pow_of_summable (hα.summable_norm_succ hq) hq

/-- Unconditional convergence of the Euler product under `HasPolyWeightGrowth α`. -/
theorem multipliable_inv_one_sub_pow {α : ℕ → ℕ} (hα : HasPolyWeightGrowth α)
    {q : 𝕜} (hq : ‖q‖ < 1) : Multipliable (fun k : ℕ ↦ ((1 - q ^ (k + 1)) ^ α (k + 1))⁻¹) :=
  multipliable_inv_one_sub_pow_of_summable (hα.summable_norm_succ hq) hq

/-- Non-vanishing of the Euler product under `HasPolyWeightGrowth α`. -/
theorem tprod_inv_one_sub_pow_ne_zero {α : ℕ → ℕ} (hα : HasPolyWeightGrowth α)
    {q : 𝕜} (hq : ‖q‖ < 1) : (∏' k : ℕ, ((1 - q ^ (k + 1)) ^ α (k + 1))⁻¹) ≠ 0 :=
  tprod_inv_one_sub_pow_ne_zero_of_summable (hα.summable_norm_succ hq) hq

/-- Unconditional `HasProd` infinite-product identity under `HasPolyWeightGrowth α`. -/
theorem hasProd_weightedPartitionCount {α : ℕ → ℕ} (hα : HasPolyWeightGrowth α)
    {q : 𝕜} (hq : ‖q‖ < 1) :
    HasProd (fun k : ℕ ↦ ((1 - q ^ (k + 1)) ^ α (k + 1))⁻¹)
      (∑' n : ℕ, (weightedPartitionCount α n : 𝕜) * q ^ n) :=
  hasProd_weightedPartitionCount_of_summable (hα.summable_norm_succ hq) hq

/-- `HasSum` identity equating the generating series to the Euler infinite product. -/
theorem hasSum_weightedPartitionCount_mul_pow_tprod {α : ℕ → ℕ} (hα : HasPolyWeightGrowth α)
    {q : 𝕜} (hq : ‖q‖ < 1) :
    HasSum (fun n : ℕ ↦ (weightedPartitionCount α n : 𝕜) * q ^ n)
      (∏' k : ℕ, ((1 - q ^ (k + 1)) ^ α (k + 1))⁻¹) := by
  rw [(hasProd_weightedPartitionCount hα hq).tprod_eq]
  exact (summable_weightedPartitionCount_mul_pow hα hq).hasSum

/-- Analytic Euler infinite product over $\mathbb{k}$ under `HasPolyWeightGrowth α`. -/
theorem tsum_weightedPartitionCount_eq_tprod {α : ℕ → ℕ} (hα : HasPolyWeightGrowth α)
    {q : 𝕜} (hq : ‖q‖ < 1) :
    (∑' n : ℕ, (weightedPartitionCount α n : 𝕜) * q ^ n) =
      ∏' k : ℕ, ((1 - q ^ (k + 1)) ^ α (k + 1))⁻¹ :=
  tsum_weightedPartitionCount_eq_tprod_of_summable (hα.summable_norm_succ hq) hq

/-- Positive-index $\mathbb{N}_+$ Euler infinite product over $\mathbb{k}$. -/
theorem one_add_tsum_pnat_weightedPartitionCount_eq_tprod {α : ℕ → ℕ} (hα : HasPolyWeightGrowth α)
    {q : 𝕜} (hq : ‖q‖ < 1) :
    1 + (∑' n : ℕ+, (weightedPartitionCount α n : 𝕜) * q ^ (n : ℕ)) =
      ∏' n : ℕ+, ((1 - q ^ (n : ℕ)) ^ α n)⁻¹ := by
  have h0 := (summable_weightedPartitionCount_mul_pow hα hq).tsum_eq_zero_add
  rw [weightedPartitionCount_zero, Nat.cast_one, pow_zero, mul_one,
    ← tsum_pnat_eq_tsum_succ (f := fun n : ℕ ↦ (weightedPartitionCount α n : 𝕜) * q ^ n)] at h0
  rw [← h0, tsum_weightedPartitionCount_eq_tprod hα hq,
    tprod_pnat_eq_tprod_succ (f := fun n : ℕ ↦ ((1 - q ^ n) ^ α n)⁻¹)]

/-- Subset-restricted analytic infinite product over $\mathbb{k}$ for
$S \subseteq \mathbb{N}_{\ge 1}$ under `HasPolyWeightGrowth α` (no `[DecidablePred]`). -/
theorem tsum_weightedPartitionCountOn_eq_tprod {S : Set ℕ} (hS : ∀ k ∈ S, 1 ≤ k)
    {α : ℕ → ℕ} (hα : HasPolyWeightGrowth α) {q : 𝕜} (hq : ‖q‖ < 1) :
    (∑' n : ℕ, (weightedPartitionCountOn S α n : 𝕜) * q ^ n) =
      ∏' k : S, ((1 - q ^ (k : ℕ)) ^ α k)⁻¹ :=
  tsum_weightedPartitionCountOn_eq_tprod_of_summable hS
    ((hasPolyWeightGrowth_indicator S hα).summable_norm_succ hq) hq

/-- Positive-index $\mathbb{N}_+$ subset-restricted analytic infinite product over $\mathbb{k}$
(no `[DecidablePred]`). -/
theorem one_add_tsum_pnat_weightedPartitionCountOn_eq_tprod {S : Set ℕ} (hS : ∀ k ∈ S, 1 ≤ k)
    {α : ℕ → ℕ} (hα : HasPolyWeightGrowth α) {q : 𝕜} (hq : ‖q‖ < 1) :
    1 + (∑' n : ℕ+, (weightedPartitionCountOn S α n : 𝕜) * q ^ (n : ℕ)) =
      ∏' k : S, ((1 - q ^ (k : ℕ)) ^ α k)⁻¹ := by
  have hsum : Summable (fun n : ℕ ↦ (weightedPartitionCountOn S α n : 𝕜) * q ^ n) := by
    simpa only [weightedPartitionCountOn_def] using
      summable_weightedPartitionCount_mul_pow (hasPolyWeightGrowth_indicator S hα) hq
  have h0 := hsum.tsum_eq_zero_add
  rw [weightedPartitionCountOn_zero, Nat.cast_one, pow_zero, mul_one,
    ← tsum_pnat_eq_tsum_succ (f := fun n : ℕ ↦ (weightedPartitionCountOn S α n : 𝕜) * q ^ n)] at h0
  rw [← h0, tsum_weightedPartitionCountOn_eq_tprod hS hα hq]

end Complete
end NormedFieldCore

/-! ### Real analytic convergence on `|q| < 1` -/

/-- Real absolute summability of $\sum_{n = 0}^\infty |p_\alpha(n) q^n|$ on $|q| < 1$. -/
theorem summable_norm_real_weightedPartitionCount_mul_pow {α : ℕ → ℕ} (hα : HasPolyWeightGrowth α)
    {q : ℝ} (hq : |q| < 1) : Summable (fun n : ℕ ↦ ‖(weightedPartitionCount α n : ℝ) * q ^ n‖) :=
  summable_norm_weightedPartitionCount_mul_pow hα (by rwa [Real.norm_eq_abs])

/-- Real summability of $\sum_{n = 0}^\infty p_\alpha(n) q^n$ on $|q| < 1$. -/
theorem summable_real_weightedPartitionCount_mul_pow {α : ℕ → ℕ} (hα : HasPolyWeightGrowth α)
    {q : ℝ} (hq : |q| < 1) : Summable (fun n : ℕ ↦ (weightedPartitionCount α n : ℝ) * q ^ n) :=
  summable_weightedPartitionCount_mul_pow hα (by rwa [Real.norm_eq_abs])

/-- Unconditional real convergence (`Multipliable`) of the Euler product on $|q| < 1$. -/
theorem multipliable_real_inv_one_sub_pow {α : ℕ → ℕ} (hα : HasPolyWeightGrowth α)
    {q : ℝ} (hq : |q| < 1) : Multipliable (fun k : ℕ ↦ ((1 - q ^ (k + 1)) ^ α (k + 1))⁻¹) :=
  multipliable_inv_one_sub_pow hα (by rwa [Real.norm_eq_abs])

/-- Real `HasProd` infinite-product identity on $|q| < 1$. -/
theorem hasProd_real_weightedPartitionCount {α : ℕ → ℕ} (hα : HasPolyWeightGrowth α)
    {q : ℝ} (hq : |q| < 1) :
    HasProd (fun k : ℕ ↦ ((1 - q ^ (k + 1)) ^ α (k + 1))⁻¹)
      (∑' n : ℕ, (weightedPartitionCount α n : ℝ) * q ^ n) :=
  hasProd_weightedPartitionCount hα (by rwa [Real.norm_eq_abs])

/-- Real `HasSum` identity equating the generating series to the Euler product on $|q| < 1$. -/
theorem hasSum_real_weightedPartitionCount_mul_pow_tprod {α : ℕ → ℕ} (hα : HasPolyWeightGrowth α)
    {q : ℝ} (hq : |q| < 1) :
    HasSum (fun n : ℕ ↦ (weightedPartitionCount α n : ℝ) * q ^ n)
      (∏' k : ℕ, ((1 - q ^ (k + 1)) ^ α (k + 1))⁻¹) :=
  hasSum_weightedPartitionCount_mul_pow_tprod hα (by rwa [Real.norm_eq_abs])

/-- Real analytic Euler infinite product on $|q| < 1$ under `HasPolyWeightGrowth α`. -/
theorem tsum_real_weightedPartitionCount_eq_tprod {α : ℕ → ℕ} (hα : HasPolyWeightGrowth α)
    {q : ℝ} (hq : |q| < 1) :
    (∑' n : ℕ, (weightedPartitionCount α n : ℝ) * q ^ n) =
      ∏' k : ℕ, ((1 - q ^ (k + 1)) ^ α (k + 1))⁻¹ :=
  tsum_weightedPartitionCount_eq_tprod hα (by rwa [Real.norm_eq_abs])

/-- Strict positivity of $\sum_{n = 0}^\infty p_\alpha(n) q^n$ on the whole open interval
$(-1, 1) \subset \mathbb{R}$ (including negative $q$). -/
theorem tsum_real_weightedPartitionCount_pos {α : ℕ → ℕ} (hα : HasPolyWeightGrowth α)
    {q : ℝ} (hq : |q| < 1) :
    0 < ∑' n : ℕ, (weightedPartitionCount α n : ℝ) * q ^ n := by
  have hne : (∑' n : ℕ, (weightedPartitionCount α n : ℝ) * q ^ n) ≠ 0 := by
    rw [tsum_real_weightedPartitionCount_eq_tprod hα hq]
    exact tprod_inv_one_sub_pow_ne_zero hα (by rwa [Real.norm_eq_abs])
  have hnn : 0 ≤ ∑' n : ℕ, (weightedPartitionCount α n : ℝ) * q ^ n := by
    refine ge_of_tendsto (hasProd_real_weightedPartitionCount hα hq).tendsto_prod_nat
      (Eventually.of_forall fun N ↦ Finset.prod_nonneg fun k _ ↦ ?_)
    have hlt : q ^ (k + 1) < 1 := calc q ^ (k + 1) ≤ |q ^ (k + 1)| := le_abs_self _
      _ = |q| ^ (k + 1) := abs_pow q (k + 1)
      _ < 1 := pow_lt_one₀ (abs_nonneg q) hq (Nat.succ_ne_zero k)
    exact inv_nonneg.mpr (pow_nonneg (sub_pos.mpr hlt).le _)
  exact lt_of_le_of_ne hnn hne.symm

/-- Real positive-index ($\mathbb{N}_+$) analytic infinite product on $|q| < 1$. -/
theorem one_add_tsum_pnat_real_weightedPartitionCount_eq_tprod {α : ℕ → ℕ}
    (hα : HasPolyWeightGrowth α) {q : ℝ} (hq : |q| < 1) :
    1 + (∑' n : ℕ+, (weightedPartitionCount α n : ℝ) * q ^ (n : ℕ)) =
      ∏' n : ℕ+, ((1 - q ^ (n : ℕ)) ^ α n)⁻¹ :=
  one_add_tsum_pnat_weightedPartitionCount_eq_tprod hα (by rwa [Real.norm_eq_abs])

/-- Real subset-restricted analytic infinite product on $|q| < 1$ for
$S \subseteq \mathbb{N}_{\ge 1}$ (no `[DecidablePred]` parameter). -/
theorem tsum_real_weightedPartitionCountOn_eq_tprod {S : Set ℕ} (hS : ∀ k ∈ S, 1 ≤ k)
    {α : ℕ → ℕ} (hα : HasPolyWeightGrowth α) {q : ℝ} (hq : |q| < 1) :
    (∑' n : ℕ, (weightedPartitionCountOn S α n : ℝ) * q ^ n) =
      ∏' k : S, ((1 - q ^ (k : ℕ)) ^ α k)⁻¹ :=
  tsum_weightedPartitionCountOn_eq_tprod hS hα (by rwa [Real.norm_eq_abs])

/-- Real positive-index ($\mathbb{N}_+$) subset-restricted analytic infinite product on $|q| < 1$
for $S \subseteq \mathbb{N}_{\ge 1}$ (no `[DecidablePred]` parameter). -/
theorem one_add_tsum_pnat_real_weightedPartitionCountOn_eq_tprod {S : Set ℕ}
    (hS : ∀ k ∈ S, 1 ≤ k) {α : ℕ → ℕ} (hα : HasPolyWeightGrowth α) {q : ℝ} (hq : |q| < 1) :
    1 + (∑' n : ℕ+, (weightedPartitionCountOn S α n : ℝ) * q ^ (n : ℕ)) =
      ∏' k : S, ((1 - q ^ (k : ℕ)) ^ α k)⁻¹ :=
  one_add_tsum_pnat_weightedPartitionCountOn_eq_tprod hS hα (by rwa [Real.norm_eq_abs])

/-! ### Complex analytic convergence on `‖q‖ < 1` -/

/-- Complex absolute summability of $\sum_{n = 0}^\infty \lVert p_\alpha(n) q^n \rVert$ on
$\lVert q \rVert < 1$. -/
theorem summable_norm_complex_weightedPartitionCount_mul_pow {α : ℕ → ℕ}
    (hα : HasPolyWeightGrowth α) {q : ℂ} (hq : ‖q‖ < 1) :
    Summable (fun n : ℕ ↦ ‖(weightedPartitionCount α n : ℂ) * q ^ n‖) :=
  summable_norm_weightedPartitionCount_mul_pow hα hq

/-- Complex summability of $\sum_{n = 0}^\infty p_\alpha(n) q^n$ on $\lVert q \rVert < 1$. -/
theorem summable_complex_weightedPartitionCount_mul_pow {α : ℕ → ℕ} (hα : HasPolyWeightGrowth α)
    {q : ℂ} (hq : ‖q‖ < 1) : Summable (fun n : ℕ ↦ (weightedPartitionCount α n : ℂ) * q ^ n) :=
  summable_weightedPartitionCount_mul_pow hα hq

/-- Unconditional complex convergence (`Multipliable`) of the Euler product on
$\lVert q \rVert < 1$. -/
theorem multipliable_complex_inv_one_sub_pow {α : ℕ → ℕ} (hα : HasPolyWeightGrowth α)
    {q : ℂ} (hq : ‖q‖ < 1) : Multipliable (fun k : ℕ ↦ ((1 - q ^ (k + 1)) ^ α (k + 1))⁻¹) :=
  multipliable_inv_one_sub_pow hα hq

/-- Complex `HasProd` infinite-product identity on $\lVert q \rVert < 1$. -/
theorem hasProd_complex_weightedPartitionCount {α : ℕ → ℕ} (hα : HasPolyWeightGrowth α)
    {q : ℂ} (hq : ‖q‖ < 1) :
    HasProd (fun k : ℕ ↦ ((1 - q ^ (k + 1)) ^ α (k + 1))⁻¹)
      (∑' n : ℕ, (weightedPartitionCount α n : ℂ) * q ^ n) :=
  hasProd_weightedPartitionCount hα hq

/-- Complex `HasSum` identity equating the generating series to the Euler product. -/
theorem hasSum_complex_weightedPartitionCount_mul_pow_tprod {α : ℕ → ℕ}
    (hα : HasPolyWeightGrowth α) {q : ℂ} (hq : ‖q‖ < 1) :
    HasSum (fun n : ℕ ↦ (weightedPartitionCount α n : ℂ) * q ^ n)
      (∏' k : ℕ, ((1 - q ^ (k + 1)) ^ α (k + 1))⁻¹) :=
  hasSum_weightedPartitionCount_mul_pow_tprod hα hq

/-- Complex analytic Euler infinite product on $\lVert q \rVert < 1$ under
`HasPolyWeightGrowth α`. -/
theorem tsum_complex_weightedPartitionCount_eq_tprod {α : ℕ → ℕ} (hα : HasPolyWeightGrowth α)
    {q : ℂ} (hq : ‖q‖ < 1) :
    (∑' n : ℕ, (weightedPartitionCount α n : ℂ) * q ^ n) =
      ∏' k : ℕ, ((1 - q ^ (k + 1)) ^ α (k + 1))⁻¹ :=
  tsum_weightedPartitionCount_eq_tprod hα hq

/-- Complex positive-index ($\mathbb{N}_+$) analytic infinite product on $\lVert q \rVert < 1$. -/
theorem one_add_tsum_pnat_complex_weightedPartitionCount_eq_tprod {α : ℕ → ℕ}
    (hα : HasPolyWeightGrowth α) {q : ℂ} (hq : ‖q‖ < 1) :
    1 + (∑' n : ℕ+, (weightedPartitionCount α n : ℂ) * q ^ (n : ℕ)) =
      ∏' n : ℕ+, ((1 - q ^ (n : ℕ)) ^ α n)⁻¹ :=
  one_add_tsum_pnat_weightedPartitionCount_eq_tprod hα hq

/-- Complex subset-restricted analytic infinite product on $\lVert q \rVert < 1$ for
$S \subseteq \mathbb{N}_{\ge 1}$ (no `[DecidablePred]` parameter). -/
theorem tsum_complex_weightedPartitionCountOn_eq_tprod {S : Set ℕ} (hS : ∀ k ∈ S, 1 ≤ k)
    {α : ℕ → ℕ} (hα : HasPolyWeightGrowth α) {q : ℂ} (hq : ‖q‖ < 1) :
    (∑' n : ℕ, (weightedPartitionCountOn S α n : ℂ) * q ^ n) =
      ∏' k : S, ((1 - q ^ (k : ℕ)) ^ α k)⁻¹ :=
  tsum_weightedPartitionCountOn_eq_tprod hS hα hq

/-- Complex positive-index ($\mathbb{N}_+$) subset-restricted analytic infinite product on
$\lVert q \rVert < 1$ for $S \subseteq \mathbb{N}_{\ge 1}$ (no `[DecidablePred]` parameter). -/
theorem one_add_tsum_pnat_complex_weightedPartitionCountOn_eq_tprod {S : Set ℕ}
    (hS : ∀ k ∈ S, 1 ≤ k) {α : ℕ → ℕ} (hα : HasPolyWeightGrowth α) {q : ℂ} (hq : ‖q‖ < 1) :
    1 + (∑' n : ℕ+, (weightedPartitionCountOn S α n : ℂ) * q ^ (n : ℕ)) =
      ∏' k : S, ((1 - q ^ (k : ℕ)) ^ α k)⁻¹ :=
  one_add_tsum_pnat_weightedPartitionCountOn_eq_tprod hS hα hq

/-! ### Power weights, Euler's partition identity, and MacMahon's identity -/

/-- Real analytic infinite product for power weights $\alpha(k) = k^{d - 1}$ on $|q| < 1$. -/
theorem tsum_real_weightedPartitionCount_pow_pred_eq_tprod (d : ℕ) {q : ℝ} (hq : |q| < 1) :
    (∑' n : ℕ, (weightedPartitionCount (fun k ↦ k ^ (d - 1)) n : ℝ) * q ^ n) =
      ∏' k : ℕ, ((1 - q ^ (k + 1)) ^ ((k + 1) ^ (d - 1)))⁻¹ :=
  tsum_real_weightedPartitionCount_eq_tprod (hasPolyWeightGrowth_pow_pred d) hq

/-- Complex analytic infinite product for power weights $\alpha(k) = k^{d - 1}$ on
$\lVert q \rVert < 1$. -/
theorem tsum_complex_weightedPartitionCount_pow_pred_eq_tprod (d : ℕ) {q : ℂ} (hq : ‖q‖ < 1) :
    (∑' n : ℕ, (weightedPartitionCount (fun k ↦ k ^ (d - 1)) n : ℂ) * q ^ n) =
      ∏' k : ℕ, ((1 - q ^ (k + 1)) ^ ((k + 1) ^ (d - 1)))⁻¹ :=
  tsum_complex_weightedPartitionCount_eq_tprod (hasPolyWeightGrowth_pow_pred d) hq

/-- **Euler's real analytic infinite-product identity** on $|q| < 1$:
$\sum_{n = 0}^\infty p(n) q^n = \prod_{k = 0}^\infty (1 - q^{k + 1})^{-1}$. -/
theorem tsum_real_card_partition_eq_tprod {q : ℝ} (hq : |q| < 1) :
    (∑' n : ℕ, (Fintype.card n.Partition : ℝ) * q ^ n) = ∏' k : ℕ, (1 - q ^ (k + 1))⁻¹ := by
  simpa only [weightedPartitionCount_const_one, pow_one] using
    tsum_real_weightedPartitionCount_eq_tprod hasPolyWeightGrowth_const_one hq

/-- **Euler's complex analytic infinite-product identity** on $\lVert q \rVert < 1$:
$\sum_{n = 0}^\infty p(n) q^n = \prod_{k = 0}^\infty (1 - q^{k + 1})^{-1}$. -/
theorem tsum_complex_card_partition_eq_tprod {q : ℂ} (hq : ‖q‖ < 1) :
    (∑' n : ℕ, (Fintype.card n.Partition : ℂ) * q ^ n) = ∏' k : ℕ, (1 - q ^ (k + 1))⁻¹ := by
  simpa only [weightedPartitionCount_const_one, pow_one] using
    tsum_complex_weightedPartitionCount_eq_tprod hasPolyWeightGrowth_const_one hq

/-- **MacMahon's real analytic infinite-product identity** on $|q| < 1$:
$\sum_{n = 0}^\infty \mathrm{pp}(n) q^n = \prod_{k = 0}^\infty ((1 - q^{k + 1})^{k + 1})^{-1}$. -/
theorem tsum_real_natCard_planePartition_eq_tprod {q : ℝ} (hq : |q| < 1) :
    (∑' n : ℕ, (Nat.card {π : PlanePartition // π.volume = n} : ℝ) * q ^ n) =
      ∏' k : ℕ, ((1 - q ^ (k + 1)) ^ (k + 1))⁻¹ := by
  simpa only [weightedPartitionCount_id, id_eq] using
    tsum_real_weightedPartitionCount_eq_tprod hasPolyWeightGrowth_id hq

/-- **MacMahon's complex analytic infinite-product identity** on $\lVert q \rVert < 1$:
$\sum_{n = 0}^\infty \mathrm{pp}(n) q^n = \prod_{k = 0}^\infty ((1 - q^{k + 1})^{k + 1})^{-1}$. -/
theorem tsum_complex_natCard_planePartition_eq_tprod {q : ℂ} (hq : ‖q‖ < 1) :
    (∑' n : ℕ, (Nat.card {π : PlanePartition // π.volume = n} : ℂ) * q ^ n) =
      ∏' k : ℕ, ((1 - q ^ (k + 1)) ^ (k + 1))⁻¹ := by
  simpa only [weightedPartitionCount_id, id_eq] using
    tsum_complex_weightedPartitionCount_eq_tprod hasPolyWeightGrowth_id hq

/-! ### Sharpness, radius-of-convergence divergence, and non-vacuity witnesses -/

private lemma not_summable_of_one_le_norm_mul {𝕜 : Type*} [NormedField 𝕜] {f : ℕ → 𝕜} {m : ℕ}
    (hm : 1 ≤ m) (h1 : ∀ k : ℕ, 1 ≤ k → 1 ≤ ‖f (m * k)‖) : ¬ Summable f := by
  intro hf
  have ht : Tendsto (fun n : ℕ ↦ ‖f n‖) atTop (𝓝 0) := by
    simpa only [norm_zero] using hf.tendsto_atTop_zero.norm
  obtain ⟨N, hN⟩ := eventually_atTop.mp ((tendsto_order.mp ht).2 1 one_pos)
  set k := max N 1
  have hle : N ≤ m * k := (le_max_left N 1).trans (Nat.le_mul_of_pos_left k hm)
  linarith [h1 k (le_max_right N 1), hN (m * k) hle]

/-- Real divergence outside the open unit disk: if $\alpha(m) \ge 1$ for some $m \ge 1$ and
$|q| \ge 1$, then $\sum_{n = 0}^\infty p_\alpha(n) q^n$ is not summable. -/
theorem not_summable_real_weightedPartitionCount_of_one_le_abs {α : ℕ → ℕ} {m : ℕ} (hm : 1 ≤ m)
    (hα : 1 ≤ α m) {q : ℝ} (hq : 1 ≤ |q|) :
    ¬ Summable (fun n : ℕ ↦ (weightedPartitionCount α n : ℝ) * q ^ n) :=
  not_summable_of_one_le_norm_mul hm fun k _ ↦ by
    rw [norm_mul, norm_pow, Real.norm_natCast, Real.norm_eq_abs]
    have h1 : (1 : ℝ) ≤ (weightedPartitionCount α (m * k) : ℝ) := by
      exact_mod_cast one_le_weightedPartitionCount_mul hm hα k
    exact one_le_mul_of_one_le_of_one_le h1 (one_le_pow₀ hq)

/-- Complex divergence outside the open unit disk: if $\alpha(m) \ge 1$ for some $m \ge 1$ and
$\lVert q \rVert \ge 1$, then $\sum_{n = 0}^\infty p_\alpha(n) q^n$ is not summable. -/
theorem not_summable_complex_weightedPartitionCount_of_one_le_norm {α : ℕ → ℕ} {m : ℕ}
    (hm : 1 ≤ m) (hα : 1 ≤ α m) {q : ℂ} (hq : 1 ≤ ‖q‖) :
    ¬ Summable (fun n : ℕ ↦ (weightedPartitionCount α n : ℂ) * q ^ n) :=
  not_summable_of_one_le_norm_mul hm fun k _ ↦ by
    rw [norm_mul, norm_pow, Complex.norm_natCast]
    have h1 : (1 : ℝ) ≤ (weightedPartitionCount α (m * k) : ℝ) := by
      exact_mod_cast one_le_weightedPartitionCount_mul hm hα k
    exact one_le_mul_of_one_le_of_one_le h1 (one_le_pow₀ hq)

/-- Growth-hypothesis sharpness counterexample: for $\alpha(m) = 2^m$ (which fails
`HasPolyWeightGrowth`), the generating series diverges at $q = 1 / 2 \in (-1, 1)$. -/
theorem not_summable_real_weightedPartitionCount_two_pow_half :
    ¬ Summable (fun n : ℕ ↦ (weightedPartitionCount (fun m ↦ 2 ^ m) n : ℝ) * (1 / 2 : ℝ) ^ n) :=
  not_summable_of_one_le_norm_mul (m := 1) le_rfl fun k hk ↦ by
    rw [one_mul, Real.norm_of_nonneg (by positivity)]
    have hle : ((2 ^ k : ℕ) : ℝ) ≤ (weightedPartitionCount (fun m ↦ 2 ^ m) k : ℝ) := by
      exact_mod_cast le_weightedPartitionCount (fun m ↦ 2 ^ m) hk
    push_cast at hle
    calc (1 : ℝ) = (2 : ℝ) ^ k * (1 / 2 : ℝ) ^ k := by rw [← mul_pow]; norm_num
      _ ≤ (weightedPartitionCount (fun m ↦ 2 ^ m) k : ℝ) * (1 / 2 : ℝ) ^ k :=
          mul_le_mul_of_nonneg_right hle (by positivity)

/-- Evaluation witness at `q = 0` in any normed field: the generating series evaluates to `1`
unconditionally (without requiring `HasPolyWeightGrowth α`). -/
theorem tsum_weightedPartitionCount_zero_eval {𝕜 : Type*} [NormedField 𝕜] (α : ℕ → ℕ) :
    (∑' n : ℕ, (weightedPartitionCount α n : 𝕜) * (0 : 𝕜) ^ n) = 1 := by
  rw [tsum_eq_single 0]
  · simp
  · intro n hn; simp [zero_pow hn]

/-- Evaluation witness at `q = 0` in any normed field: the Euler infinite product evaluates to
`1` unconditionally. -/
theorem tprod_inv_one_sub_zero_pow {𝕜 : Type*} [NormedField 𝕜] (α : ℕ → ℕ) :
    (∏' k : ℕ, ((1 - (0 : 𝕜) ^ (k + 1)) ^ α (k + 1))⁻¹) = 1 := by
  simp only [zero_pow (Nat.succ_ne_zero _), sub_zero, one_pow, inv_one, tprod_one]

/-- Nontrivial convergence witness: at `q = 1 / 2`, Euler's partition generating series
$\sum_{n = 0}^\infty p(n) (1 / 2)^n$ is summable. -/
theorem summable_real_weightedPartitionCount_const_one_half :
    Summable (fun n : ℕ ↦ (weightedPartitionCount (fun _ ↦ 1) n : ℝ) * (1 / 2 : ℝ) ^ n) :=
  summable_real_weightedPartitionCount_mul_pow hasPolyWeightGrowth_const_one (by norm_num)

/-- Concrete nontrivial lower-bound witness at `q = 1 / 2`: Euler's partition generating series
strictly exceeds `1` (its first two terms already sum to `3 / 2`). -/
theorem one_lt_tsum_real_weightedPartitionCount_const_one_half :
    (1 : ℝ) < ∑' n : ℕ, (weightedPartitionCount (fun _ ↦ 1) n : ℝ) * (1 / 2 : ℝ) ^ n := by
  have hle := summable_real_weightedPartitionCount_const_one_half.sum_le_tsum (Finset.range 2)
    fun _ _ ↦ by positivity
  rw [Finset.sum_range_succ, Finset.sum_range_one] at hle
  simp only [weightedPartitionCount_zero, weightedPartitionCount_one, Nat.cast_one, pow_zero,
    pow_one, mul_one, one_mul] at hle
  linarith

/-- Analytic separation witness at `q = 1 / 2`: Euler's partition series is strictly less than
MacMahon's plane-partition series, reflecting $p(2) = 2 < 3 = \mathrm{pp}(2)$. -/
theorem tsum_real_weightedPartitionCount_const_one_half_lt_id_half :
    (∑' n : ℕ, (weightedPartitionCount (fun _ ↦ 1) n : ℝ) * (1 / 2 : ℝ) ^ n) <
      ∑' n : ℕ, (weightedPartitionCount id n : ℝ) * (1 / 2 : ℝ) ^ n := by
  have hsum2 : Summable (fun n : ℕ ↦ (weightedPartitionCount id n : ℝ) * (1 / 2 : ℝ) ^ n) :=
    summable_real_weightedPartitionCount_mul_pow hasPolyWeightGrowth_id (by norm_num)
  refine summable_real_weightedPartitionCount_const_one_half.tsum_lt_tsum (i := 2) (fun n ↦ ?_)
    ?_ hsum2
  · exact mul_le_mul_of_nonneg_right
      (Nat.cast_le.mpr (weightedPartitionCount_mono fun _ hm _ ↦ hm)) (by positivity)
  · rw [weightedPartitionCount_const_one_two, weightedPartitionCount_id_two]; norm_num

end Combinatorics
