module

public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Topology.Algebra.InfiniteSum.Defs

import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Data.Nat.Log
import Mathlib.MeasureTheory.Constructions.Polish.Basic
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.Lebesgue.Add
import Mathlib.MeasureTheory.Integral.Lebesgue.Markov

/-!
# The Menshov–Rademacher Almost-Everywhere Convergence Theorem

This module establishes the classical Menshov–Rademacher theorem (Rademacher 1922; Menshov 1923)
on almost-everywhere convergence of orthogonal series in $L^2(\Omega, \mu)$: if
$(\varphi_n)_{n \ge 1}$ is an orthonormal sequence of real-valued functions in $L^2(\Omega, \mu)$
on a finite measure space and $(c_n)_{n \in \mathbb{N}}$ is a sequence of real coefficients
satisfying $\sum_{n=1}^\infty c_n^2 (\log n)^2 < \infty$ (equivalently
$\sum_{n=1}^\infty c_n^2 (\log_2 n)^2 < \infty$), then the partial sums
$S_N(x) = \sum_{k=1}^N c_k \varphi_k(x)$ converge for $\mu$-almost every $x \in \Omega$.

## Main declarations

* `MeasureTheory.tendsto_sum_ae_of_summable_sq_mul_log_sq`: almost-everywhere convergence of
  $\sum_{k=1}^N c_k \varphi_k(x)$ under $\sum_n c_n^2 (\log n)^2 < \infty$.
* `MeasureTheory.tendsto_sum_ae_of_summable_sq_mul_logb_two_sq`: base-$2$ logarithmic version
  under $\sum_n c_n^2 (\log_2 n)^2 < \infty$.
* `MeasureTheory.not_summable_sq_mul_log_sq_of_not_tendsto_ae`: contrapositive divergence
  criterion $\sum_n c_n^2 (\log n)^2 = \infty$ whenever almost-everywhere convergence fails.

## References

* L-E. Persson, V. Tsagareishvili, G. Tutberidze, *Properties of sequence of linear functionals
  on $BV$ with applications*, arXiv:2308.04403 (2023) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Filter MeasureTheory

namespace MeasureTheory

/-! ### Coefficient Summability and Logarithmic Weight Estimates -/

private lemma summable_sq_of_summable_sq_mul_log_sq {c : ℕ → ℝ}
    (hc : Summable (fun n : ℕ => c n ^ 2 * (Real.log n) ^ 2)) :
    Summable (fun n : ℕ => c n ^ 2) := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hshift : Summable (fun n : ℕ => c (n + 2) ^ 2) := by
    refine Summable.of_nonneg_of_le (fun _ => sq_nonneg _) (fun n => ?_)
      ((hc.comp_injective (add_left_injective 2)).mul_left ((Real.log 2)⁻¹ ^ 2))
    have hge : (2 : ℝ) ≤ ((n + 2 : ℕ) : ℝ) := by exact_mod_cast (by omega : 2 ≤ n + 2)
    have hsq : (Real.log 2) ^ 2 ≤ (Real.log ((n + 2 : ℕ) : ℝ)) ^ 2 :=
      pow_le_pow_left₀ hlog2.le (Real.log_le_log zero_lt_two hge) 2
    calc
      c (n + 2) ^ 2 = (Real.log 2)⁻¹ ^ 2 * (c (n + 2) ^ 2 * (Real.log 2) ^ 2) := by
        field_simp [hlog2.ne']
      _ ≤ (Real.log 2)⁻¹ ^ 2 * (c (n + 2) ^ 2 * (Real.log ((n + 2 : ℕ) : ℝ)) ^ 2) := by gcongr
  exact (summable_nat_add_iff 2).mp hshift

private lemma nat_log_two_succ_sq_le_mul_log_sq {k : ℕ} (hk : 2 ≤ k) :
    ((Nat.log 2 k + 1 : ℕ) : ℝ) ^ 2 ≤ (2 / Real.log 2) ^ 2 * (Real.log k) ^ 2 := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hpow_le : ((2 : ℝ) ^ Nat.log 2 k) ≤ (k : ℝ) := by
    exact_mod_cast Nat.pow_log_le_self 2 (by omega : k ≠ 0)
  have hlog_pow : ((Nat.log 2 k : ℕ) : ℝ) * Real.log 2 ≤ Real.log k := by
    rw [← Real.log_pow]; exact Real.log_le_log (by positivity) hpow_le
  have h1_le_log : 1 ≤ Nat.log 2 k := Nat.le_log_of_pow_le one_lt_two (by simpa using hk)
  have hsucc : ((Nat.log 2 k + 1 : ℕ) : ℝ) ≤ (2 / Real.log 2) * Real.log k := by
    have hnat : ((Nat.log 2 k + 1 : ℕ) : ℝ) ≤ 2 * (Nat.log 2 k : ℝ) := by
      exact_mod_cast (by omega : Nat.log 2 k + 1 ≤ 2 * Nat.log 2 k)
    calc
      ((Nat.log 2 k + 1 : ℕ) : ℝ) ≤ 2 * (Nat.log 2 k : ℝ) := hnat
      _ = (2 / Real.log 2) * ((Nat.log 2 k : ℝ) * Real.log 2) := by field_simp [hlog2.ne']
      _ ≤ (2 / Real.log 2) * Real.log k := by gcongr
  calc
    ((Nat.log 2 k + 1 : ℕ) : ℝ) ^ 2 ≤ ((2 / Real.log 2) * Real.log k) ^ 2 :=
      pow_le_pow_left₀ (Nat.cast_nonneg _) hsucc 2
    _ = (2 / Real.log 2) ^ 2 * (Real.log k) ^ 2 := by ring

private lemma summable_sq_mul_log_sq_of_logb_two {c : ℕ → ℝ}
    (hc : Summable (fun n : ℕ => c n ^ 2 * (Real.logb 2 n) ^ 2)) :
    Summable (fun n : ℕ => c n ^ 2 * (Real.log n) ^ 2) := by
  have hlog2 : Real.log 2 ≠ 0 := (Real.log_pos one_lt_two).ne'
  have heq : (fun n : ℕ => c n ^ 2 * (Real.log n) ^ 2) =
      fun n : ℕ => (Real.log 2) ^ 2 * (c n ^ 2 * (Real.logb 2 n) ^ 2) := by
    ext n; rw [Real.logb]; field_simp [hlog2]
  rw [heq]; exact hc.mul_left ((Real.log 2) ^ 2)

/-! ### Finite Orthogonal Series in $L^2(\mu)$ -/

private def partialSum {Ω : Type*} (c : ℕ → ℝ) (φ : ℕ → Ω → ℝ) (N : ℕ) (x : Ω) : ℝ :=
  ∑ k ∈ Finset.Icc 1 N, c k * φ k x

private lemma memLp_finset_sum_ortho {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {φ : ℕ → Ω → ℝ} (hφ_mem : ∀ n ≥ 1, MemLp (φ n) 2 μ) (c : ℕ → ℝ) (s : Finset ℕ)
    (hs : ∀ k ∈ s, 1 ≤ k) :
    MemLp (fun x => ∑ k ∈ s, c k * φ k x) 2 μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact ((hφ_mem a (hs a (Finset.mem_insert_self a s))).const_mul (c a)).add
      (ih fun k hk => hs k (Finset.mem_insert_of_mem hk))

private lemma integrable_finset_sum_fn {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {ι : Type*} (s : Finset ι) {f : ι → Ω → ℝ} (hf : ∀ i ∈ s, Integrable (f i) μ) :
    Integrable (fun x => ∑ i ∈ s, f i x) μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

private lemma integral_finset_sum_fn {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {ι : Type*} (s : Finset ι) {f : ι → Ω → ℝ} (hf : ∀ i ∈ s, Integrable (f i) μ) :
    ∫ x, ∑ i ∈ s, f i x ∂μ = ∑ i ∈ s, ∫ x, f i x ∂μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    rw [integral_add (hf a (Finset.mem_insert_self a s))
      (integrable_finset_sum_fn s fun i hi => hf i (Finset.mem_insert_of_mem hi)),
      ih fun i hi => hf i (Finset.mem_insert_of_mem hi)]

private lemma integral_finset_sum_mul_eq {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {φ : ℕ → Ω → ℝ} (hφ_mem : ∀ n ≥ 1, MemLp (φ n) 2 μ)
    (hφ_ortho : ∀ j ≥ 1, ∀ k ≥ 1, ∫ x, φ j x * φ k x ∂μ = if j = k then 1 else 0)
    (c : ℕ → ℝ) {s t : Finset ℕ} (hs : ∀ j ∈ s, 1 ≤ j) (ht : ∀ k ∈ t, 1 ≤ k) :
    ∫ x, (∑ j ∈ s, c j * φ j x) * (∑ k ∈ t, c k * φ k x) ∂μ = ∑ k ∈ s ∩ t, c k ^ 2 := by
  have hint_jk : ∀ j ∈ s, ∀ k ∈ t, Integrable (fun x => (c j * φ j x) * (c k * φ k x)) μ :=
    fun j hj k hk => ((hφ_mem j (hs j hj)).const_mul (c j)).integrable_mul
      ((hφ_mem k (ht k hk)).const_mul (c k))
  have hexpand : (fun x => (∑ j ∈ s, c j * φ j x) * (∑ k ∈ t, c k * φ k x)) =
      fun x => ∑ j ∈ s, ∑ k ∈ t, (c j * φ j x) * (c k * φ k x) := by
    ext x; exact Finset.sum_mul_sum s t (fun j => c j * φ j x) (fun k => c k * φ k x)
  rw [hexpand, integral_finset_sum_fn s (fun j hj => integrable_finset_sum_fn t (hint_jk j hj)),
    Finset.sum_congr rfl fun j hj => integral_finset_sum_fn t (hint_jk j hj)]
  have hterm : ∀ j ∈ s, ∀ k ∈ t,
      ∫ x, (c j * φ j x) * (c k * φ k x) ∂μ = if j = k then c j ^ 2 else 0 := by
    intro j hj k hk
    have hmul : (fun x => (c j * φ j x) * (c k * φ k x)) =
        fun x => (c j * c k) * (φ j x * φ k x) := by ext x; ring
    rw [hmul, integral_const_mul, hφ_ortho j (hs j hj) k (ht k hk)]
    split_ifs with hjk
    · subst hjk; ring
    · ring
  calc
    ∑ j ∈ s, ∑ k ∈ t, ∫ x, (c j * φ j x) * (c k * φ k x) ∂μ
      = ∑ j ∈ s, ∑ k ∈ t, (if j = k then c j ^ 2 else 0) :=
        Finset.sum_congr rfl fun j hj => Finset.sum_congr rfl fun k hk => hterm j hj k hk
    _ = ∑ j ∈ s, (if j ∈ t then c j ^ 2 else 0) :=
        Finset.sum_congr rfl fun j _ => Finset.sum_ite_eq t j (fun _ => c j ^ 2)
    _ = ∑ k ∈ s ∩ t, c k ^ 2 := by rw [← Finset.sum_filter]; rfl

private lemma integral_finset_sum_sq_eq {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {φ : ℕ → Ω → ℝ} (hφ_mem : ∀ n ≥ 1, MemLp (φ n) 2 μ)
    (hφ_ortho : ∀ j ≥ 1, ∀ k ≥ 1, ∫ x, φ j x * φ k x ∂μ = if j = k then 1 else 0)
    (c : ℕ → ℝ) {s : Finset ℕ} (hs : ∀ k ∈ s, 1 ≤ k) :
    ∫ x, (∑ k ∈ s, c k * φ k x) ^ 2 ∂μ = ∑ k ∈ s, c k ^ 2 := by
  have h := integral_finset_sum_mul_eq hφ_mem hφ_ortho c hs hs
  rw [Finset.inter_self] at h
  simpa only [sq] using h

private lemma norm_toLp_sq_eq_integral {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {g : Ω → ℝ} (hg : MemLp g 2 μ) : ‖hg.toLp g‖ ^ 2 = ∫ x, (g x) ^ 2 ∂μ := by
  rw [← real_inner_self_eq_norm_sq, L2.inner_def]
  exact integral_congr_ae (hg.coeFn_toLp.mono fun x hx => by simp [hx, sq])

private lemma norm_lp_sq_eq_integral {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    (f : Lp ℝ 2 μ) : ‖f‖ ^ 2 = ∫ x, (f x) ^ 2 ∂μ := by
  rw [← real_inner_self_eq_norm_sq, L2.inner_def]
  exact integral_congr_ae (Filter.Eventually.of_forall fun x => by simp [sq])

/-! ### Dyadic Subsequence Convergence in $L^2(\mu)$ and Almost Everywhere -/

private lemma ae_tendsto_zero_of_summable_integral {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {g : ℕ → Ω → ℝ}
    (hg_int : ∀ m, Integrable (g m) μ) (hg_nonneg : ∀ m x, 0 ≤ g m x)
    (hg_sum : Summable (fun m => ∫ x, g m x ∂μ)) :
    ∀ᵐ x ∂μ, Tendsto (fun m => g m x) atTop (nhds 0) := by
  have hf_meas : ∀ m, AEMeasurable (fun x => ENNReal.ofReal (g m x)) μ :=
    fun m => (hg_int m).aemeasurable.ennreal_ofReal
  have hterm : ∀ m, ∫⁻ x, ENNReal.ofReal (g m x) ∂μ = ENNReal.ofReal (∫ x, g m x ∂μ) := fun m =>
    (ofReal_integral_eq_lintegral_ofReal (hg_int m)
      (Filter.Eventually.of_forall (hg_nonneg m))).symm
  have hlint : ∫⁻ x, ∑' m, ENNReal.ofReal (g m x) ∂μ =
      ENNReal.ofReal (∑' m, ∫ x, g m x ∂μ) := by
    rw [lintegral_tsum hf_meas, tsum_congr hterm]
    exact (ENNReal.ofReal_tsum_of_nonneg (fun m => integral_nonneg (hg_nonneg m)) hg_sum).symm
  have hlint_ne : ∫⁻ x, ∑' m, ENNReal.ofReal (g m x) ∂μ ≠ ⊤ := by
    rw [hlint]; exact ENNReal.ofReal_lt_top.ne
  refine (ae_lt_top' (AEMeasurable.tsum hf_meas) hlint_ne).mono fun x hx => ?_
  have hnn : Summable (fun m => (ENNReal.ofReal (g m x)).toNNReal) :=
    ENNReal.summable_toNNReal_of_tsum_ne_top hx.ne
  exact ((NNReal.summable_coe.mpr hnn).congr fun m =>
    ENNReal.toReal_ofReal (hg_nonneg m x)).tendsto_atTop_zero

private lemma exists_dyadic_l2_limit {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {φ : ℕ → Ω → ℝ} (hφ_mem : ∀ n ≥ 1, MemLp (φ n) 2 μ)
    (hφ_ortho : ∀ j ≥ 1, ∀ k ≥ 1, ∫ x, φ j x * φ k x ∂μ = if j = k then 1 else 0)
    {c : ℕ → ℝ} (hc2 : Summable (fun n : ℕ => c n ^ 2)) :
    ∃ S_lim : Lp ℝ 2 μ, ∀ m : ℕ,
      ∫ x, (S_lim x - partialSum c φ (2 ^ m) x) ^ 2 ∂μ =
        ∑' k : ℕ, if 2 ^ m < k then c k ^ 2 else 0 := by
  have hS_mem : ∀ N : ℕ, MemLp (partialSum c φ N) 2 μ := fun N =>
    memLp_finset_sum_ortho hφ_mem c (Finset.Icc 1 N) (fun _ hk => (Finset.mem_Icc.mp hk).1)
  let seq : ℕ → Lp ℝ 2 μ := fun m => (hS_mem (2 ^ m)).toLp (partialSum c φ (2 ^ m))
  have hdiff_sq : ∀ {m n : ℕ}, m ≤ n →
      ‖seq n - seq m‖ ^ 2 = ∑ k ∈ Finset.Ioc (2 ^ m) (2 ^ n), c k ^ 2 := by
    intro m n hmn
    have hpow1 : 1 ≤ 2 ^ m := Nat.one_le_two_pow
    have hpow : 2 ^ m ≤ 2 ^ n := Nat.pow_le_pow_right zero_lt_two hmn
    have hsub_mem : MemLp (fun x => partialSum c φ (2 ^ n) x - partialSum c φ (2 ^ m) x) 2 μ :=
      (hS_mem (2 ^ n)).sub (hS_mem (2 ^ m))
    have hsub : seq n - seq m =
        hsub_mem.toLp (fun x => partialSum c φ (2 ^ n) x - partialSum c φ (2 ^ m) x) := by
      refine Lp.ext ?_
      filter_upwards [Lp.coeFn_sub (seq n) (seq m), (hS_mem (2 ^ n)).coeFn_toLp,
        (hS_mem (2 ^ m)).coeFn_toLp, hsub_mem.coeFn_toLp] with y hy1 hy2 hy3 hy4
      rw [hy1, Pi.sub_apply]; dsimp [seq]; rw [hy2, hy3, hy4]
    rw [hsub, norm_toLp_sq_eq_integral]
    have hsdiff : ∀ x, partialSum c φ (2 ^ n) x - partialSum c φ (2 ^ m) x =
        ∑ k ∈ Finset.Ioc (2 ^ m) (2 ^ n), c k * φ k x := by
      intro x
      have hset : Finset.Icc 1 (2 ^ n) \ Finset.Icc 1 (2 ^ m) = Finset.Ioc (2 ^ m) (2 ^ n) := by
        ext k; simp only [Finset.mem_sdiff, Finset.mem_Icc, Finset.mem_Ioc]; omega
      rw [partialSum, partialSum, ← Finset.sum_sdiff_eq_sub (Finset.Icc_subset_Icc_right hpow),
        hset]
    simp_rw [hsdiff]
    exact integral_finset_sum_sq_eq hφ_mem hφ_ortho c
      (fun k hk => by have := (Finset.mem_Ioc.mp hk).1; omega)
  have hcauchy : CauchySeq seq := by
    rw [Metric.cauchySeq_iff]; intro ε hε
    obtain ⟨K, hK⟩ := Metric.cauchySeq_iff.mp hc2.hasSum.tendsto_sum_nat.cauchySeq
      (ε ^ 2 / 2) (by positivity)
    refine ⟨K, fun m hm n hn => ?_⟩
    wlog hmn : m ≤ n generalizing m n
    · rw [dist_comm]; exact this n hn m hm (le_of_not_ge hmn)
    have hk_m : K ≤ 2 ^ m + 1 :=
      le_trans hm (Nat.le_of_lt (Nat.lt_succ_of_lt (@Nat.lt_two_pow_self m)))
    have hk_n : K ≤ 2 ^ n + 1 :=
      le_trans hn (Nat.le_of_lt (Nat.lt_succ_of_lt (@Nat.lt_two_pow_self n)))
    have hpow_le : 2 ^ m + 1 ≤ 2 ^ n + 1 :=
      Nat.add_le_add_right (Nat.pow_le_pow_right zero_lt_two hmn) 1
    have hrange_eq : ∑ k ∈ Finset.Ioc (2 ^ m) (2 ^ n), c k ^ 2 =
        ∑ k ∈ Finset.range (2 ^ n + 1), c k ^ 2 - ∑ k ∈ Finset.range (2 ^ m + 1), c k ^ 2 := by
      rw [← Finset.sum_sdiff_eq_sub (Finset.range_mono hpow_le)]
      congr 1; ext k; simp only [Finset.mem_Ioc, Finset.mem_sdiff, Finset.mem_range]; omega
    have hdist_sq : dist (seq n) (seq m) ^ 2 < ε ^ 2 := by
      rw [dist_eq_norm, hdiff_sq hmn, hrange_eq]
      have hnonneg : 0 ≤ ∑ k ∈ Finset.range (2 ^ n + 1), c k ^ 2 -
          ∑ k ∈ Finset.range (2 ^ m + 1), c k ^ 2 :=
        sub_nonneg.mpr (Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hpow_le)
          (fun _ _ _ => sq_nonneg _))
      have hlt := hK (2 ^ n + 1) hk_n (2 ^ m + 1) hk_m
      rw [Real.dist_eq, abs_of_nonneg hnonneg] at hlt; linarith [sq_pos_of_pos hε]
    rw [dist_comm]; nlinarith [dist_nonneg (x := seq n) (y := seq m)]
  obtain ⟨S_lim, hS_lim⟩ := cauchySeq_tendsto_of_complete hcauchy
  refine ⟨S_lim, fun m => ?_⟩
  have h1 : Tendsto (fun n : ℕ => ‖seq n - seq m‖ ^ 2) atTop (nhds (‖S_lim - seq m‖ ^ 2)) :=
    ((continuous_norm.pow 2).tendsto (S_lim - seq m)).comp (hS_lim.sub tendsto_const_nhds)
  have htail_sum : Summable (fun k : ℕ => if 2 ^ m < k then c k ^ 2 else 0) :=
    Summable.of_nonneg_of_le (fun _ => by split_ifs <;> positivity)
      (fun _ => by split_ifs <;> simp [sq_nonneg]) hc2
  have h2 : Tendsto (fun n : ℕ => ∑ k ∈ Finset.Ioc (2 ^ m) (2 ^ n), c k ^ 2) atTop
      (nhds (∑' k : ℕ, if 2 ^ m < k then c k ^ 2 else 0)) := by
    have hsub_seq : Tendsto (fun n : ℕ => 2 ^ n + 1) atTop atTop :=
      tendsto_atTop_atTop.mpr fun b => ⟨b, fun n hn => by
        have : n < 2 ^ n := @Nat.lt_two_pow_self n; omega⟩
    refine (htail_sum.hasSum.tendsto_sum_nat.comp hsub_seq).congr' ?_
    filter_upwards [eventually_ge_atTop m] with n hmn
    have hpow_le : 2 ^ m ≤ 2 ^ n := Nat.pow_le_pow_right zero_lt_two hmn
    simp only [Function.comp_apply, ← Finset.sum_filter]
    congr 1; ext k; simp only [Finset.mem_Ioc, Finset.mem_filter, Finset.mem_range]; omega
  have h1' : Tendsto (fun n : ℕ => ∑ k ∈ Finset.Ioc (2 ^ m) (2 ^ n), c k ^ 2) atTop
      (nhds (‖S_lim - seq m‖ ^ 2)) :=
    h1.congr' (by filter_upwards [eventually_ge_atTop m] with n hmn using hdiff_sq hmn)
  rw [← tendsto_nhds_unique h1' h2, norm_lp_sq_eq_integral]
  refine integral_congr_ae ?_
  filter_upwards [Lp.coeFn_sub S_lim (seq m), (hS_mem (2 ^ m)).coeFn_toLp] with x hx1 hx2
  rw [hx1, Pi.sub_apply]; dsimp [seq]; rw [hx2]

private lemma ae_tendsto_dyadic_subseq {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsFiniteMeasure μ] {φ : ℕ → Ω → ℝ} (hφ_mem : ∀ n ≥ 1, MemLp (φ n) 2 μ)
    (hφ_ortho : ∀ j ≥ 1, ∀ k ≥ 1, ∫ x, φ j x * φ k x ∂μ = if j = k then 1 else 0)
    {c : ℕ → ℝ} (hc : Summable (fun n : ℕ => c n ^ 2 * (Real.log n) ^ 2)) :
    ∃ S_lim : Lp ℝ 2 μ, ∀ᵐ x ∂μ,
      Tendsto (fun m : ℕ => (S_lim x - partialSum c φ (2 ^ m) x) ^ 2) atTop (nhds 0) := by
  have hc2 : Summable (fun n : ℕ => c n ^ 2) := summable_sq_of_summable_sq_mul_log_sq hc
  obtain ⟨S_lim, hS_eq⟩ := exists_dyadic_l2_limit hφ_mem hφ_ortho hc2
  have hS_lim_int : Integrable S_lim μ := (Lp.memLp S_lim).integrable one_le_two
  have hS_mem : ∀ N : ℕ, MemLp (partialSum c φ N) 2 μ := fun N =>
    memLp_finset_sum_ortho hφ_mem c (Finset.Icc 1 N) (fun _ hk => (Finset.mem_Icc.mp hk).1)
  have hint_g : ∀ m : ℕ, Integrable (fun x => (S_lim x - partialSum c φ (2 ^ m) x) ^ 2) μ := by
    intro m
    have hmem : MemLp (fun x => S_lim x - partialSum c φ (2 ^ m) x) 2 μ :=
      (Lp.memLp S_lim).sub (hS_mem (2 ^ m))
    have hmeas : AEStronglyMeasurable (fun x => (S_lim x - partialSum c φ (2 ^ m) x) ^ 2) μ :=
      (hS_lim_int.aestronglyMeasurable.sub (hS_mem (2 ^ m)).aestronglyMeasurable).pow 2
    exact ⟨hmeas, ((hmem.integrable_mul hmem).congr
      (Filter.Eventually.of_forall fun x => by simp [Pi.mul_apply, sq])).2⟩
  have hsum_int : Summable (fun m : ℕ => ∫ x, (S_lim x - partialSum c φ (2 ^ m) x) ^ 2 ∂μ) := by
    refine summable_of_sum_range_le (fun m => integral_nonneg fun _ => sq_nonneg _)
      (c := (2 / Real.log 2) ^ 2 * ∑' k : ℕ, c k ^ 2 * (Real.log k) ^ 2) fun M => ?_
    simp_rw [hS_eq]
    have htail : ∀ m ∈ Finset.range M, Summable (fun k : ℕ => if 2 ^ m < k then c k ^ 2 else 0) :=
      fun m _ => Summable.of_nonneg_of_le (fun _ => by split_ifs <;> positivity)
        (fun _ => by split_ifs <;> simp [sq_nonneg]) hc2
    rw [← Summable.tsum_finsetSum htail, ← Summable.tsum_mul_left _ hc]
    refine Summable.tsum_le_tsum (fun k => ?_)
      (summable_sum htail) (hc.mul_left ((2 / Real.log 2) ^ 2))
    by_cases hk2 : k < 2
    · have hzero : ∀ m : ℕ, ¬ (2 ^ m < k) := fun m => by
        have : 1 ≤ 2 ^ m := Nat.one_le_two_pow; omega
      simp only [hzero, ↓reduceIte, Finset.sum_const_zero]; positivity
    · push Not at hk2
      have hsub :
          (Finset.range M).filter (fun m => 2 ^ m < k) ⊆ Finset.range (Nat.log 2 k + 1) := by
        intro m hm; simp only [Finset.mem_filter, Finset.mem_range] at hm ⊢
        have hnotlt : ¬ (Nat.log 2 k < m) := by
          rw [Nat.log_lt_iff_lt_pow one_lt_two (by omega : k ≠ 0)]; omega
        omega
      have hsum_le : ∑ m ∈ Finset.range M, (if 2 ^ m < k then c k ^ 2 else 0) ≤
          ((Nat.log 2 k + 1 : ℕ) : ℝ) * c k ^ 2 := by
        rw [← Finset.sum_filter]
        exact (Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => sq_nonneg _)).trans_eq
          (by simp)
      have h1 : ((Nat.log 2 k + 1 : ℕ) : ℝ) ≤ (2 / Real.log 2) ^ 2 * (Real.log k) ^ 2 := by
        have hpos1 : (1 : ℝ) ≤ ((Nat.log 2 k + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega)
        calc
          ((Nat.log 2 k + 1 : ℕ) : ℝ) ≤ ((Nat.log 2 k + 1 : ℕ) : ℝ) ^ 2 := by nlinarith
          _ ≤ (2 / Real.log 2) ^ 2 * (Real.log k) ^ 2 := nat_log_two_succ_sq_le_mul_log_sq hk2
      calc
        ∑ m ∈ Finset.range M, (if 2 ^ m < k then c k ^ 2 else 0)
          ≤ ((Nat.log 2 k + 1 : ℕ) : ℝ) * c k ^ 2 := hsum_le
        _ ≤ ((2 / Real.log 2) ^ 2 * (Real.log k) ^ 2) * c k ^ 2 := by gcongr
        _ = (2 / Real.log 2) ^ 2 * (c k ^ 2 * (Real.log k) ^ 2) := by ring
  exact ⟨S_lim, ae_tendsto_zero_of_summable_integral hint_g (fun _ _ => sq_nonneg _) hsum_int⟩

/-! ### Dyadic Block Decomposition and Maximal $L^2(\mu)$ Bound -/

private def dyadicInterval (m r j : ℕ) : Finset ℕ :=
  Finset.Ioc (2 ^ m + j * 2 ^ (m - r)) (2 ^ m + (j + 1) * 2 ^ (m - r))

private lemma dyadicInterval_succ_left (m r j : ℕ) :
    dyadicInterval (m + 1) (r + 1) j =
      (dyadicInterval m r j).map (addLeftEmbedding (2 ^ m)) := by
  ext x
  simp only [dyadicInterval, Nat.succ_sub_succ_eq_sub, Finset.mem_Ioc, Finset.mem_map,
    addLeftEmbedding_apply]
  have hpow : 2 ^ (m + 1) = 2 ^ m + 2 ^ m := by ring
  constructor
  · rintro ⟨h1, h2⟩; exact ⟨x - 2 ^ m, ⟨by omega, by omega⟩, by omega⟩
  · rintro ⟨y, ⟨h1, h2⟩, rfl⟩; omega

private lemma dyadicInterval_succ_right (m r j : ℕ) (hr : r ≤ m) :
    dyadicInterval (m + 1) (r + 1) (2 ^ r + j) =
      (dyadicInterval m r j).map (addLeftEmbedding (2 ^ (m + 1))) := by
  ext x
  simp only [dyadicInterval, Nat.succ_sub_succ_eq_sub, Finset.mem_Ioc, Finset.mem_map,
    addLeftEmbedding_apply]
  have hpow : 2 ^ (m + 1) = 2 ^ m + 2 ^ m := by ring
  have hm1 : (2 ^ r + j) * 2 ^ (m - r) = 2 ^ m + j * 2 ^ (m - r) := by
    rw [Nat.add_mul, ← Nat.pow_add, Nat.add_sub_of_le hr]
  have hm2 : (2 ^ r + j + 1) * 2 ^ (m - r) = 2 ^ m + (j + 1) * 2 ^ (m - r) := by
    have : 2 ^ r + j + 1 = 2 ^ r + (j + 1) := by ring
    rw [this, Nat.add_mul, ← Nat.pow_add, Nat.add_sub_of_le hr]
  constructor
  · rintro ⟨h1, h2⟩; exact ⟨x - 2 ^ (m + 1), ⟨by omega, by omega⟩, by omega⟩
  · rintro ⟨y, ⟨h1, h2⟩, rfl⟩; omega

private lemma exists_dyadic_partition :
    ∀ (m d : ℕ), d ≤ 2 ^ m →
      ∃ P : Finset (ℕ × ℕ),
        (∀ p ∈ P, p.1 ≤ m ∧ p.2 < 2 ^ p.1) ∧
        P.card ≤ (if d = 2 ^ m then 1 else m) ∧
        (P : Set (ℕ × ℕ)).PairwiseDisjoint (fun p => dyadicInterval m p.1 p.2) ∧
        P.biUnion (fun p => dyadicInterval m p.1 p.2) = Finset.Ioc (2 ^ m) (2 ^ m + d)
  | 0, d, hd => by
    interval_cases d
    · exact ⟨∅, by simp, by simp, by simp, by simp⟩
    · exact ⟨{(0, 0)}, by simp, by simp, by simp, by simp [dyadicInterval]⟩
  | m + 1, d, hd => by
    have hpow : 2 ^ (m + 1) = 2 ^ m + 2 ^ m := by ring
    by_cases hfull : d = 2 ^ (m + 1)
    · refine ⟨{(0, 0)}, by simp, by simp [hfull], by simp, ?_⟩
      subst hfull; simp [dyadicInterval, pow_succ', two_mul]
    · by_cases hhalf : d < 2 ^ m
      · obtain ⟨P', hP'_mem, hP'_card, hP'_disj, hP'_union⟩ :=
          exists_dyadic_partition m d hhalf.le
        refine ⟨P'.image (fun p => (p.1 + 1, p.2)), ?_, ?_, ?_, ?_⟩
        · intro p hp; rcases Finset.mem_image.mp hp with ⟨q, hq, rfl⟩
          exact ⟨Nat.add_le_add_right (hP'_mem q hq).1 1, lt_of_lt_of_le (hP'_mem q hq).2
            (Nat.pow_le_pow_right zero_lt_two (Nat.le_succ _))⟩
        · simp only [hfull, ↓reduceIte, hhalf.ne] at hP'_card ⊢
          exact Finset.card_image_le.trans (hP'_card.trans (Nat.le_succ m))
        · intro p hp q hq hpq
          rcases Finset.mem_image.mp hp with ⟨p', hp', rfl⟩
          rcases Finset.mem_image.mp hq with ⟨q', hq', rfl⟩
          change Disjoint (dyadicInterval (m + 1) (p'.1 + 1) p'.2)
            (dyadicInterval (m + 1) (q'.1 + 1) q'.2)
          rw [dyadicInterval_succ_left, dyadicInterval_succ_left, Finset.disjoint_map]
          exact hP'_disj hp' hq' (fun h => hpq (congrArg (fun u : ℕ × ℕ => (u.1 + 1, u.2)) h))
        · ext x; simp only [Finset.mem_biUnion, Finset.mem_image, Finset.mem_Ioc]
          constructor
          · rintro ⟨_, ⟨q, hq, rfl⟩, hx⟩; dsimp only at hx
            rw [dyadicInterval_succ_left, Finset.mem_map] at hx
            simp only [addLeftEmbedding_apply] at hx
            rcases hx with ⟨y, hy, rfl⟩
            have hy' := Finset.mem_Ioc.mp (hP'_union ▸ Finset.mem_biUnion.mpr ⟨q, hq, hy⟩)
            omega
          · rintro ⟨h1, h2⟩
            have hy' : x - 2 ^ m ∈ P'.biUnion (fun q => dyadicInterval m q.1 q.2) := by
              rw [hP'_union]; simp only [Finset.mem_Ioc]; omega
            rcases Finset.mem_biUnion.mp hy' with ⟨q, hq, hyq⟩
            refine ⟨(q.1 + 1, q.2), ⟨q, hq, rfl⟩, ?_⟩; dsimp only
            rw [dyadicInterval_succ_left, Finset.mem_map]; simp only [addLeftEmbedding_apply]
            exact ⟨x - 2 ^ m, hyq, by omega⟩
      · have hd_ge : 2 ^ m ≤ d := le_of_not_gt hhalf
        obtain ⟨P', hP'_mem, hP'_card, hP'_disj, hP'_union⟩ :=
          exists_dyadic_partition m (d - 2 ^ m) (by omega)
        have hnotmem : (1, 0) ∉ P'.image (fun p => (p.1 + 1, 2 ^ p.1 + p.2)) := by
          simp only [Finset.mem_image, Prod.mk.injEq]
          rintro ⟨q, _, _, hq2⟩; have : 1 ≤ 2 ^ q.1 := Nat.one_le_two_pow; omega
        have hleft_eq :
            dyadicInterval (m + 1) 1 0 = Finset.Ioc (2 ^ (m + 1)) (2 ^ (m + 1) + 2 ^ m) := by
          ext x
          simp only [dyadicInterval, Nat.add_sub_cancel, zero_mul, add_zero, zero_add, one_mul]
        refine ⟨insert (1, 0) (P'.image (fun p => (p.1 + 1, 2 ^ p.1 + p.2))), ?_, ?_, ?_, ?_⟩
        · intro p hp; rcases Finset.mem_insert.mp hp with rfl | hp
          · simp
          · rcases Finset.mem_image.mp hp with ⟨q, hq, rfl⟩
            obtain ⟨hq1, hq2⟩ := hP'_mem q hq
            have : 2 ^ (q.1 + 1) = 2 ^ q.1 + 2 ^ q.1 := by ring
            dsimp only; exact ⟨Nat.add_le_add_right hq1 1, by omega⟩
        · have hd'_ne : d - 2 ^ m ≠ 2 ^ m := by omega
          simp only [hfull, ↓reduceIte, Finset.card_insert_of_notMem hnotmem, hd'_ne]
            at hP'_card ⊢
          exact (Nat.add_le_add_right Finset.card_image_le 1).trans (by omega)
        · rw [Finset.coe_insert, Set.pairwiseDisjoint_insert]
          refine ⟨fun p hp q hq hpq => ?_, fun p hp _ => ?_⟩
          · rcases Finset.mem_image.mp hp with ⟨p', hp', rfl⟩
            rcases Finset.mem_image.mp hq with ⟨q', hq', rfl⟩
            change Disjoint (dyadicInterval (m + 1) (p'.1 + 1) (2 ^ p'.1 + p'.2))
              (dyadicInterval (m + 1) (q'.1 + 1) (2 ^ q'.1 + q'.2))
            rw [dyadicInterval_succ_right m p'.1 p'.2 (hP'_mem p' hp').1,
              dyadicInterval_succ_right m q'.1 q'.2 (hP'_mem q' hq').1, Finset.disjoint_map]
            exact hP'_disj hp' hq'
              (fun h => hpq (congrArg (fun u : ℕ × ℕ => (u.1 + 1, 2 ^ u.1 + u.2)) h))
          · rcases Finset.mem_image.mp hp with ⟨q, hq, rfl⟩
            change Disjoint (dyadicInterval (m + 1) 1 0)
              (dyadicInterval (m + 1) (q.1 + 1) (2 ^ q.1 + q.2))
            rw [hleft_eq, dyadicInterval_succ_right m q.1 q.2 (hP'_mem q hq).1,
              Finset.disjoint_left]
            intro x hx1 hx2
            simp only [Finset.mem_map, addLeftEmbedding_apply, dyadicInterval, Finset.mem_Ioc]
              at hx1 hx2; omega
        · ext x; simp only [Finset.biUnion_insert, Finset.mem_union, hleft_eq, Finset.mem_biUnion,
            Finset.mem_image, Finset.mem_Ioc]
          constructor
          · rintro (hx1 | ⟨_, ⟨q, hq, rfl⟩, hx2⟩)
            · omega
            · dsimp only at hx2
              rw [dyadicInterval_succ_right m q.1 q.2 (hP'_mem q hq).1, Finset.mem_map] at hx2
              simp only [addLeftEmbedding_apply] at hx2
              rcases hx2 with ⟨y, hy, rfl⟩
              have hy' := Finset.mem_Ioc.mp (hP'_union ▸ Finset.mem_biUnion.mpr ⟨q, hq, hy⟩)
              omega
          · rintro ⟨h1, h2⟩
            by_cases hx_mid : x ≤ 2 ^ (m + 1) + 2 ^ m
            · exact Or.inl ⟨h1, hx_mid⟩
            · right
              have hy' : x - 2 ^ (m + 1) ∈ P'.biUnion (fun q => dyadicInterval m q.1 q.2) := by
                rw [hP'_union]; simp only [Finset.mem_Ioc]; omega
              rcases Finset.mem_biUnion.mp hy' with ⟨q, hq, hyq⟩
              refine ⟨(q.1 + 1, 2 ^ q.1 + q.2), ⟨q, hq, rfl⟩, ?_⟩; dsimp only
              rw [dyadicInterval_succ_right m q.1 q.2 (hP'_mem q hq).1, Finset.mem_map]
              simp only [addLeftEmbedding_apply]; exact ⟨x - 2 ^ (m + 1), hyq, by omega⟩

private def dyadicIndexSet (m : ℕ) : Finset (ℕ × ℕ) :=
  (Finset.range (m + 1)).biUnion (fun r => (Finset.range (2 ^ r)).image (fun j => (r, j)))

private def dyadicMajorantSq {Ω : Type*} (c : ℕ → ℝ) (φ : ℕ → Ω → ℝ) (m : ℕ) (x : Ω) : ℝ :=
  (m + 1 : ℝ) * ∑ p ∈ dyadicIndexSet m, (∑ k ∈ dyadicInterval m p.1 p.2, c k * φ k x) ^ 2

private lemma sub_dyadic_sq_le_dyadicMajorantSq {Ω : Type*} (c : ℕ → ℝ) (φ : ℕ → Ω → ℝ)
    {m N : ℕ} (hN1 : 2 ^ m < N) (hN2 : N ≤ 2 ^ (m + 1)) (x : Ω) :
    (partialSum c φ N x - partialSum c φ (2 ^ m) x) ^ 2 ≤ dyadicMajorantSq c φ m x := by
  have hpow : 2 ^ (m + 1) = 2 ^ m + 2 ^ m := by ring
  obtain ⟨P, hP_mem, hP_card, hP_disj, hP_union⟩ :=
    exists_dyadic_partition m (N - 2 ^ m) (by omega)
  have hset : Finset.Icc 1 N \ Finset.Icc 1 (2 ^ m) =
      Finset.Ioc (2 ^ m) (2 ^ m + (N - 2 ^ m)) := by
    ext k; simp only [Finset.mem_sdiff, Finset.mem_Icc, Finset.mem_Ioc]; omega
  have hsub_eq : partialSum c φ N x - partialSum c φ (2 ^ m) x =
      ∑ p ∈ P, ∑ k ∈ dyadicInterval m p.1 p.2, c k * φ k x := by
    calc
      partialSum c φ N x - partialSum c φ (2 ^ m) x
        = ∑ k ∈ Finset.Icc 1 N \ Finset.Icc 1 (2 ^ m), c k * φ k x :=
          (Finset.sum_sdiff_eq_sub (Finset.Icc_subset_Icc_right hN1.le)).symm
      _ = ∑ k ∈ P.biUnion (fun p => dyadicInterval m p.1 p.2), c k * φ k x := by
          rw [hset, hP_union]
      _ = ∑ p ∈ P, ∑ k ∈ dyadicInterval m p.1 p.2, c k * φ k x := Finset.sum_biUnion hP_disj
  have hP_sub : P ⊆ dyadicIndexSet m := by
    intro p hp; simp only [dyadicIndexSet, Finset.mem_biUnion, Finset.mem_range, Finset.mem_image]
    exact ⟨p.1, Nat.lt_succ_of_le (hP_mem p hp).1, p.2, (hP_mem p hp).2, rfl⟩
  have hcard_le : (P.card : ℝ) ≤ (m + 1 : ℝ) := by
    have : P.card ≤ m + 1 := by split_ifs at hP_card <;> omega
    exact_mod_cast this
  rw [hsub_eq]
  calc
    (∑ p ∈ P, ∑ k ∈ dyadicInterval m p.1 p.2, c k * φ k x) ^ 2
      ≤ (P.card : ℝ) * ∑ p ∈ P, (∑ k ∈ dyadicInterval m p.1 p.2, c k * φ k x) ^ 2 :=
        sq_sum_le_card_mul_sum_sq
    _ ≤ (m + 1 : ℝ) * ∑ p ∈ dyadicIndexSet m,
          (∑ k ∈ dyadicInterval m p.1 p.2, c k * φ k x) ^ 2 := by gcongr

private lemma integral_dyadicMajorantSq_eq {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {φ : ℕ → Ω → ℝ} (hφ_mem : ∀ n ≥ 1, MemLp (φ n) 2 μ)
    (hφ_ortho : ∀ j ≥ 1, ∀ k ≥ 1, ∫ x, φ j x * φ k x ∂μ = if j = k then 1 else 0)
    (c : ℕ → ℝ) (m : ℕ) :
    ∫ x, dyadicMajorantSq c φ m x ∂μ =
      ((m + 1 : ℝ) ^ 2) * ∑ k ∈ Finset.Ioc (2 ^ m) (2 ^ (m + 1)), c k ^ 2 := by
  have hint_p : ∀ p : ℕ × ℕ,
      Integrable (fun x => (∑ k ∈ dyadicInterval m p.1 p.2, c k * φ k x) ^ 2) μ := by
    intro p
    have hmem := memLp_finset_sum_ortho hφ_mem c (dyadicInterval m p.1 p.2) fun k hk => by
      simp only [dyadicInterval, Finset.mem_Ioc] at hk
      have : 1 ≤ 2 ^ m := Nat.one_le_two_pow; omega
    exact (hmem.integrable_mul hmem).congr
      (Filter.Eventually.of_forall fun x => by simp [Pi.mul_apply, sq])
  unfold dyadicMajorantSq
  rw [integral_const_mul, integral_finset_sum_fn (dyadicIndexSet m) (fun p _ => hint_p p)]
  have hint_eq : ∀ p ∈ dyadicIndexSet m,
      ∫ x, (∑ k ∈ dyadicInterval m p.1 p.2, c k * φ k x) ^ 2 ∂μ =
        ∑ k ∈ dyadicInterval m p.1 p.2, c k ^ 2 := fun p _ =>
    integral_finset_sum_sq_eq hφ_mem hφ_ortho c fun k hk => by
      simp only [dyadicInterval, Finset.mem_Ioc] at hk
      have : 1 ≤ 2 ^ m := Nat.one_le_two_pow; omega
  rw [Finset.sum_congr rfl hint_eq, dyadicIndexSet, Finset.sum_biUnion]
  · have hrow : ∀ r ∈ Finset.range (m + 1),
        ∑ p ∈ (Finset.range (2 ^ r)).image (fun j => (r, j)),
          ∑ k ∈ dyadicInterval m p.1 p.2, c k ^ 2 =
        ∑ k ∈ Finset.Ioc (2 ^ m) (2 ^ (m + 1)), c k ^ 2 := by
      intro r hr
      have hr_le : r ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
      rw [Finset.sum_image (fun j₁ _ j₂ _ h => (Prod.mk.injEq _ _ _ _ |>.mp h).2)]
      have hdisj_j : (Finset.range (2 ^ r) : Set ℕ).PairwiseDisjoint (dyadicInterval m r) := by
        intro j₁ _ j₂ _ hj12
        change Disjoint (dyadicInterval m r j₁) (dyadicInterval m r j₂)
        rw [Finset.disjoint_left]; intro k hk1 hk2
        simp only [dyadicInterval, Finset.mem_Ioc] at hk1 hk2
        rcases lt_or_gt_of_ne hj12 with hlt | hgt
        · have : (j₁ + 1) * 2 ^ (m - r) ≤ j₂ * 2 ^ (m - r) :=
            Nat.mul_le_mul_right _ (Nat.succ_le_of_lt hlt); omega
        · have : (j₂ + 1) * 2 ^ (m - r) ≤ j₁ * 2 ^ (m - r) :=
            Nat.mul_le_mul_right _ (Nat.succ_le_of_lt hgt); omega
      rw [← Finset.sum_biUnion hdisj_j]
      congr 1; ext k
      simp only [Finset.mem_biUnion, Finset.mem_range, dyadicInterval, Finset.mem_Ioc]
      have htop : 2 ^ m + 2 ^ r * 2 ^ (m - r) = 2 ^ (m + 1) := by
        rw [← Nat.pow_add, Nat.add_sub_of_le hr_le]; ring
      constructor
      · rintro ⟨j, hj, hk1, hk2⟩
        have : (j + 1) * 2 ^ (m - r) ≤ 2 ^ r * 2 ^ (m - r) :=
          Nat.mul_le_mul_right _ (Nat.succ_le_of_lt hj); omega
      · rintro ⟨hk1, hk2⟩
        refine ⟨(k - 2 ^ m - 1) / 2 ^ (m - r), ?_, ?_, ?_⟩
        · rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _)]; omega
        · have := Nat.div_mul_le_self (k - 2 ^ m - 1) (2 ^ (m - r)); omega
        · have hdiv := Nat.lt_mul_div_succ (k - 2 ^ m - 1) (Nat.two_pow_pos (m - r))
          rw [Nat.mul_comm] at hdiv; omega
    rw [Finset.sum_congr rfl hrow, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
      Nat.cast_add, Nat.cast_one]; ring
  · intro r₁ _ r₂ _ hr12
    change Disjoint ((Finset.range (2 ^ r₁)).image (fun j => (r₁, j)))
      ((Finset.range (2 ^ r₂)).image (fun j => (r₂, j)))
    rw [Finset.disjoint_left]; intro p hp1 hp2
    simp only [Finset.mem_image] at hp1 hp2
    rcases hp1 with ⟨_, _, rfl⟩; rcases hp2 with ⟨_, _, h⟩
    exact hr12 (Prod.mk.injEq _ _ _ _ |>.mp h).1.symm

private lemma ae_tendsto_dyadicMajorantSq_zero {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {φ : ℕ → Ω → ℝ} (hφ_mem : ∀ n ≥ 1, MemLp (φ n) 2 μ)
    (hφ_ortho : ∀ j ≥ 1, ∀ k ≥ 1, ∫ x, φ j x * φ k x ∂μ = if j = k then 1 else 0)
    {c : ℕ → ℝ} (hc : Summable (fun n : ℕ => c n ^ 2 * (Real.log n) ^ 2)) :
    ∀ᵐ x ∂μ, Tendsto (fun m : ℕ => dyadicMajorantSq c φ m x) atTop (nhds 0) := by
  have hint_m : ∀ m : ℕ, Integrable (dyadicMajorantSq c φ m) μ := fun m =>
    Integrable.const_mul (integrable_finset_sum_fn (dyadicIndexSet m) fun p _ => by
      have hmem := memLp_finset_sum_ortho hφ_mem c (dyadicInterval m p.1 p.2) fun k hk => by
        simp only [dyadicInterval, Finset.mem_Ioc] at hk
        have : 1 ≤ 2 ^ m := Nat.one_le_two_pow; omega
      exact (hmem.integrable_mul hmem).congr
        (Filter.Eventually.of_forall fun x => by simp [Pi.mul_apply, sq])) _
  have hnonneg_m : ∀ m x, 0 ≤ dyadicMajorantSq c φ m x := fun m x =>
    mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => sq_nonneg _)
  have hsum_int : Summable (fun m : ℕ => ∫ x, dyadicMajorantSq c φ m x ∂μ) := by
    refine summable_of_sum_range_le (fun m => integral_nonneg (hnonneg_m m))
      (c := (2 / Real.log 2) ^ 2 * ∑' k : ℕ, c k ^ 2 * (Real.log k) ^ 2) fun M => ?_
    simp_rw [integral_dyadicMajorantSq_eq hφ_mem hφ_ortho c, Finset.mul_sum]
    have hdisj : (Finset.range M : Set ℕ).PairwiseDisjoint
        (fun m => Finset.Ioc (2 ^ m) (2 ^ (m + 1))) := by
      intro m₁ _ m₂ _ hm12
      change Disjoint (Finset.Ioc (2 ^ m₁) (2 ^ (m₁ + 1))) (Finset.Ioc (2 ^ m₂) (2 ^ (m₂ + 1)))
      rw [Finset.disjoint_left]; intro k hk1 hk2
      simp only [Finset.mem_Ioc] at hk1 hk2
      rcases lt_or_gt_of_ne hm12 with hlt | hgt
      · have : 2 ^ (m₁ + 1) ≤ 2 ^ m₂ :=
          Nat.pow_le_pow_right zero_lt_two (Nat.succ_le_of_lt hlt); omega
      · have : 2 ^ (m₂ + 1) ≤ 2 ^ m₁ :=
          Nat.pow_le_pow_right zero_lt_two (Nat.succ_le_of_lt hgt); omega
    calc
      ∑ m ∈ Finset.range M, ∑ k ∈ Finset.Ioc (2 ^ m) (2 ^ (m + 1)), ((m + 1 : ℝ) ^ 2) * c k ^ 2
        ≤ ∑ m ∈ Finset.range M, ∑ k ∈ Finset.Ioc (2 ^ m) (2 ^ (m + 1)),
            (2 / Real.log 2) ^ 2 * (c k ^ 2 * (Real.log k) ^ 2) := by
          refine Finset.sum_le_sum fun m _ => Finset.sum_le_sum fun k hk => ?_
          simp only [Finset.mem_Ioc] at hk
          have hk2 : 2 ≤ k := by have : 1 ≤ 2 ^ m := Nat.one_le_two_pow; omega
          have hm_le : m ≤ Nat.log 2 k := by
            by_contra hlt; push Not at hlt
            rw [Nat.log_lt_iff_lt_pow one_lt_two (by omega : k ≠ 0)] at hlt; omega
          have hm_sq : ((m + 1 : ℝ) ^ 2) ≤ (2 / Real.log 2) ^ 2 * (Real.log k) ^ 2 := by
            have hcast : (m + 1 : ℝ) ≤ ((Nat.log 2 k + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega)
            exact (pow_le_pow_left₀ (by positivity) hcast 2).trans
              (nat_log_two_succ_sq_le_mul_log_sq hk2)
          calc
            ((m + 1 : ℝ) ^ 2) * c k ^ 2
              ≤ ((2 / Real.log 2) ^ 2 * (Real.log k) ^ 2) * c k ^ 2 := by gcongr
            _ = (2 / Real.log 2) ^ 2 * (c k ^ 2 * (Real.log k) ^ 2) := by ring
      _ = ∑ k ∈ (Finset.range M).biUnion (fun m => Finset.Ioc (2 ^ m) (2 ^ (m + 1))),
            (2 / Real.log 2) ^ 2 * (c k ^ 2 * (Real.log k) ^ 2) :=
          (Finset.sum_biUnion hdisj).symm
      _ ≤ ∑' k : ℕ, (2 / Real.log 2) ^ 2 * (c k ^ 2 * (Real.log k) ^ 2) :=
          (hc.mul_left ((2 / Real.log 2) ^ 2)).sum_le_tsum _ (fun _ _ => by positivity)
      _ = (2 / Real.log 2) ^ 2 * ∑' k : ℕ, c k ^ 2 * (Real.log k) ^ 2 :=
          Summable.tsum_mul_left _ hc
  exact ae_tendsto_zero_of_summable_integral hint_m hnonneg_m hsum_int

/-! ### Main Menshov–Rademacher Convergence Theorems -/

private lemma dist_lt_of_sub_sq_lt {a b δ : ℝ} (hδ : 0 < δ) (h : (a - b) ^ 2 < δ ^ 2) :
    dist a b < δ := by
  rw [Real.dist_eq]
  nlinarith [abs_nonneg (a - b), sq_abs (a - b)]

private lemma tendsto_partialSum_of_dyadic_and_majorant {Ω : Type*} {c : ℕ → ℝ}
    {φ : ℕ → Ω → ℝ} {x : Ω} {s : ℝ}
    (hsub : Tendsto (fun m : ℕ => (s - partialSum c φ (2 ^ m) x) ^ 2) atTop (nhds 0))
    (hmaj : Tendsto (fun m : ℕ => dyadicMajorantSq c φ m x) atTop (nhds 0)) :
    Tendsto (fun N : ℕ => partialSum c φ N x) atTop (nhds s) := by
  rw [Metric.tendsto_atTop] at hsub hmaj ⊢; intro ε hε
  set δ : ℝ := ε / 3 with hδ_def
  have hδ : 0 < δ := by positivity
  obtain ⟨M₁, hM₁⟩ := hsub (δ ^ 2) (sq_pos_of_pos hδ)
  obtain ⟨M₂, hM₂⟩ := hmaj (δ ^ 2) (sq_pos_of_pos hδ)
  refine ⟨2 ^ max M₁ M₂, fun N hN => ?_⟩
  set m : ℕ := Nat.log 2 N
  have hm_ge : max M₁ M₂ ≤ m := Nat.le_log_of_pow_le one_lt_two hN
  have hpow_le : 2 ^ m ≤ N := Nat.pow_log_le_self 2 (by
    have : 1 ≤ 2 ^ max M₁ M₂ := Nat.one_le_two_pow; omega)
  have hpow_gt : N < 2 ^ (m + 1) := Nat.lt_pow_succ_log_self one_lt_two N
  have hdyad_dist : dist (partialSum c φ (2 ^ m) x) s < δ := by
    have h1 := hM₁ m (le_trans (le_max_left M₁ M₂) hm_ge)
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (sq_nonneg _)] at h1
    rw [dist_comm]; exact dist_lt_of_sub_sq_lt hδ h1
  by_cases hNeq : N = 2 ^ m
  · rw [hNeq]; exact lt_trans hdyad_dist (by linarith [hδ_def])
  · have hblock_sq : (partialSum c φ N x - partialSum c φ (2 ^ m) x) ^ 2 < δ ^ 2 := by
      have h2 := hM₂ m (le_trans (le_max_right M₁ M₂) hm_ge)
      rw [Real.dist_eq, sub_zero,
        abs_of_nonneg (mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => sq_nonneg _))] at h2
      exact lt_of_le_of_lt (sub_dyadic_sq_le_dyadicMajorantSq c φ (by omega) hpow_gt.le x) h2
    calc
      dist (partialSum c φ N x) s
        ≤ dist (partialSum c φ N x) (partialSum c φ (2 ^ m) x) +
            dist (partialSum c φ (2 ^ m) x) s := dist_triangle _ _ _
      _ < δ + δ := add_lt_add (dist_lt_of_sub_sq_lt hδ hblock_sq) hdyad_dist
      _ < ε := by linarith [hδ_def]

/-- **Menshov–Rademacher theorem**: if $(\varphi_n)_{n \ge 1}$ is an orthonormal sequence in
$L^2(\Omega, \mu)$ on a finite measure space and $\sum_{n=1}^\infty c_n^2 (\log n)^2 < \infty$,
then the orthogonal series $\sum_{k=1}^N c_k \varphi_k(x)$ converges for $\mu$-almost every
$x \in \Omega$. -/
theorem tendsto_sum_ae_of_summable_sq_mul_log_sq
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsFiniteMeasure μ]
    {φ : ℕ → Ω → ℝ} (hφ_mem : ∀ n ≥ 1, MemLp (φ n) 2 μ)
    (hφ_ortho : ∀ j ≥ 1, ∀ k ≥ 1, ∫ x, φ j x * φ k x ∂μ = if j = k then 1 else 0)
    {c : ℕ → ℝ} (hc : Summable (fun n : ℕ => c n ^ 2 * (Real.log n) ^ 2)) :
    ∀ᵐ x ∂μ, ∃ s : ℝ,
      Filter.Tendsto (fun N : ℕ => ∑ k ∈ Finset.Icc 1 N, c k * φ k x) Filter.atTop (nhds s) := by
  obtain ⟨S_lim, hsub⟩ := ae_tendsto_dyadic_subseq hφ_mem hφ_ortho hc
  have hmaj := ae_tendsto_dyadicMajorantSq_zero hφ_mem hφ_ortho hc
  filter_upwards [hsub, hmaj] with x hx_sub hx_maj
  exact ⟨S_lim x, tendsto_partialSum_of_dyadic_and_majorant hx_sub hx_maj⟩

/-- Base-$2$ logarithmic form of the **Menshov–Rademacher theorem**: if $(\varphi_n)_{n \ge 1}$ is
an orthonormal sequence in $L^2(\Omega, \mu)$ on a finite measure space and
$\sum_{n=1}^\infty c_n^2 (\log_2 n)^2 < \infty$, then $\sum_{k=1}^N c_k \varphi_k(x)$ converges
for $\mu$-almost every $x \in \Omega$. -/
theorem tendsto_sum_ae_of_summable_sq_mul_logb_two_sq
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsFiniteMeasure μ]
    {φ : ℕ → Ω → ℝ} (hφ_mem : ∀ n ≥ 1, MemLp (φ n) 2 μ)
    (hφ_ortho : ∀ j ≥ 1, ∀ k ≥ 1, ∫ x, φ j x * φ k x ∂μ = if j = k then 1 else 0)
    {c : ℕ → ℝ} (hc : Summable (fun n : ℕ => c n ^ 2 * (Real.logb 2 n) ^ 2)) :
    ∀ᵐ x ∂μ, ∃ s : ℝ,
      Filter.Tendsto (fun N : ℕ => ∑ k ∈ Finset.Icc 1 N, c k * φ k x) Filter.atTop (nhds s) :=
  tendsto_sum_ae_of_summable_sq_mul_log_sq μ hφ_mem hφ_ortho
    (summable_sq_mul_log_sq_of_logb_two hc)

/-- Contrapositive divergence criterion for the **Menshov–Rademacher theorem**: if the partial
sums $\sum_{k=1}^N c_k \varphi_k(x)$ fail to converge $\mu$-almost everywhere for an orthonormal
sequence $(\varphi_n)_{n \ge 1}$ in $L^2(\Omega, \mu)$ on a finite measure space, then
$\sum_{n=1}^\infty c_n^2 (\log n)^2$ diverges. -/
theorem not_summable_sq_mul_log_sq_of_not_tendsto_ae
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsFiniteMeasure μ]
    {φ : ℕ → Ω → ℝ} (hφ_mem : ∀ n ≥ 1, MemLp (φ n) 2 μ)
    (hφ_ortho : ∀ j ≥ 1, ∀ k ≥ 1, ∫ x, φ j x * φ k x ∂μ = if j = k then 1 else 0)
    {c : ℕ → ℝ}
    (hdiv : ¬ ∀ᵐ x ∂μ, ∃ s : ℝ,
      Filter.Tendsto (fun N : ℕ => ∑ k ∈ Finset.Icc 1 N, c k * φ k x) Filter.atTop (nhds s)) :
    ¬ Summable (fun n : ℕ => c n ^ 2 * (Real.log n) ^ 2) :=
  fun hc => hdiv (tendsto_sum_ae_of_summable_sq_mul_log_sq μ hφ_mem hφ_ortho hc)

end MeasureTheory
