module

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

import PaperLib.MeasureTheory.Integral.KomlosFiltration
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Probability.Martingale.OptionalStopping

/-!
# Komlós' $L^1$ Cesàro Almost-Everywhere Subsequence Theorem via Filtration Approximation

Proves Komlós' full $L^1(\mu)$ subsequence Cesàro almost-everywhere convergence theorem on finite
measure spaces by combining inductive finite-partition filtration truncation approximations with
Doob's $L^2$ submartingale maximal inequality and Kronecker's lemma, together with illustrative
examples and a counterexample on $[0, 1]$.

## Main declarations

- `MeasureTheory.exists_subseq_cesaro_tendsto_ae`: $L^1(\mu)$ subsequence Cesàro
  almost-everywhere convergence under a uniform Bochner integral bound.
- `MeasureTheory.exists_subseq_cesaro_tendsto_ae_of_eLpNorm_one_le`: $L^1(\mu)$ subsequence Cesàro
  almost-everywhere convergence under a uniform `eLpNorm` bound.
- `MeasureTheory.exists_nonconvergent_cesaro_tendsto_ae_Icc`: concrete $L^1$-bounded trigonometric
  sequence on $[0, 1]$ with no almost-everywhere convergent subsequence but Cesàro convergence along
  a subsequence.
- `MeasureTheory.not_exists_subseq_cesaro_tendsto_ae_unbounded`: counterexample on $[0, 1]$
  showing $L^1$-boundedness is essential.

## References

* Jan Fischer, Jobst Ziebell, *Tikhonov Well-Posedness and Differentiability on Asymmetrically
  Normed Spaces*, arXiv:2504.00675 (2025) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Filter MeasureTheory Set TopologicalSpace
open scoped ENNReal InnerProductSpace NNReal Topology

namespace MeasureTheory

/-! ### 1. Martingale difference concentration and full $L^1$ Komlós theorem -/

section KomlosL1Main

private lemma sum_Ico_two_mul_add_one (m : ℕ) (hm : 1 ≤ m) :
    1 + ∑ s ∈ Finset.Ico 1 m, (2 * (s : ℝ) + 1) = (m : ℝ) ^ 2 := by
  induction m, hm using Nat.le_induction with
  | base => simp
  | succ k hk ih =>
    rw [Finset.sum_Ico_succ_top hk, ← add_assoc, ih]
    push_cast
    ring

private lemma sum_Ico_inv_sq_le {a b : ℕ} (ha : 1 ≤ a) :
    ∑ j ∈ Finset.Ico a b, (((j + 1 : ℝ))⁻¹) ^ 2 ≤ (a : ℝ)⁻¹ := by
  by_cases hab : a ≤ b
  · have hterm : ∀ j ∈ Finset.Ico a b,
        (((j + 1 : ℝ))⁻¹) ^ 2 ≤ (j : ℝ)⁻¹ - (j + 1 : ℝ)⁻¹ := by
      intro j hj
      have hj1 : 1 ≤ j := le_trans ha (Finset.mem_Ico.mp hj).1
      have hj_pos : (0 : ℝ) < (j : ℝ) := by positivity
      have hj1_pos : (0 : ℝ) < (j + 1 : ℝ) := by positivity
      rw [inv_pow, ← one_div, ← one_div, ← one_div,
        div_sub_div _ _ hj_pos.ne' hj1_pos.ne', div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith
    have hteles : ∑ j ∈ Finset.Ico a b, ((j : ℝ)⁻¹ - (j + 1 : ℝ)⁻¹) = (a : ℝ)⁻¹ - (b : ℝ)⁻¹ := by
      clear hterm
      induction b, hab using Nat.le_induction with
      | base => simp
      | succ k hk ih =>
        rw [Finset.sum_Ico_succ_top hk, ih]
        push_cast
        ring
    calc ∑ j ∈ Finset.Ico a b, (((j + 1 : ℝ))⁻¹) ^ 2
        ≤ ∑ j ∈ Finset.Ico a b, ((j : ℝ)⁻¹ - (j + 1 : ℝ)⁻¹) := Finset.sum_le_sum hterm
      _ = (a : ℝ)⁻¹ - (b : ℝ)⁻¹ := hteles
      _ ≤ (a : ℝ)⁻¹ := sub_le_self _ (by positivity)
  · rw [Finset.Ico_eq_empty_of_le (le_of_not_ge hab), Finset.sum_empty]
    positivity

private lemma sum_range_sq_min_div_le (N : ℕ) {y : ℝ} (hy : 0 ≤ y) :
    ∑ j ∈ Finset.range (N + 1), (((j + 1 : ℝ))⁻¹) ^ 2 * (min y (j : ℝ)) ^ 2 ≤ 2 * y := by
  let M₀ : ℕ := Nat.floor y
  let fsum : ℕ → ℝ := fun j ↦ (((j + 1 : ℝ))⁻¹) ^ 2 * (min y (j : ℝ)) ^ 2
  change ∑ j ∈ Finset.range (N + 1), fsum j ≤ 2 * y
  have h0 : fsum 0 = 0 := by simp [fsum, min_eq_right hy]
  have hsplit : Finset.range (N + 1) = insert 0 (Finset.Ico 1 (N + 1)) := by
    ext j
    simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]
    omega
  rw [hsplit, Finset.sum_insert (by simp), h0, zero_add]
  let A := (Finset.Ico 1 (N + 1)).filter (· ≤ M₀)
  let B := (Finset.Ico 1 (N + 1)).filter (fun j ↦ ¬ j ≤ M₀)
  have hpart : ∑ j ∈ Finset.Ico 1 (N + 1), fsum j =
      (∑ j ∈ A, fsum j) + ∑ j ∈ B, fsum j :=
    (Finset.sum_filter_add_sum_filter_not (Finset.Ico 1 (N + 1)) (· ≤ M₀) fsum).symm
  rw [hpart]
  have hA : ∑ j ∈ A, fsum j ≤ y := by
    have hterm : ∀ j ∈ A, fsum j ≤ 1 := by
      intro j _
      have hmin : (min y (j : ℝ)) ^ 2 ≤ (j : ℝ) ^ 2 :=
        pow_le_pow_left₀ (le_min hy (Nat.cast_nonneg j)) (min_le_right _ _) 2
      calc fsum j
          ≤ (((j + 1 : ℝ))⁻¹) ^ 2 * (j : ℝ) ^ 2 :=
            mul_le_mul_of_nonneg_left hmin (sq_nonneg _)
        _ ≤ (((j + 1 : ℝ))⁻¹) ^ 2 * (j + 1 : ℝ) ^ 2 := by
            gcongr; linarith
        _ = 1 := by
            have hj1 : (j + 1 : ℝ) ≠ 0 := by positivity
            field_simp
    have hsub : A ⊆ Finset.Ico 1 (M₀ + 1) := by
      intro j hj
      simp only [A, Finset.mem_filter, Finset.mem_Ico] at hj ⊢
      exact ⟨hj.1.1, Nat.lt_succ_of_le hj.2⟩
    calc ∑ j ∈ A, fsum j
        ≤ ∑ _j ∈ A, (1 : ℝ) := Finset.sum_le_sum hterm
      _ = (A.card : ℝ) := by simp
      _ ≤ ((Finset.Ico 1 (M₀ + 1)).card : ℝ) := by exact_mod_cast Finset.card_le_card hsub
      _ = (M₀ : ℝ) := by rw [Nat.card_Ico, Nat.add_sub_cancel]
      _ ≤ y := Nat.floor_le hy
  have hB : ∑ j ∈ B, fsum j ≤ y := by
    have hsub : B ⊆ Finset.Ico (M₀ + 1) (N + 1) := by
      intro j hj
      simp only [B, Finset.mem_filter, Finset.mem_Ico] at hj ⊢
      exact ⟨by omega, hj.1.2⟩
    have hinv : ∑ j ∈ Finset.Ico (M₀ + 1) (N + 1), (((j + 1 : ℝ))⁻¹) ^ 2 ≤
        ((M₀ + 1 : ℕ) : ℝ)⁻¹ :=
      sum_Ico_inv_sq_le (Nat.succ_pos M₀)
    have hylt : y < (M₀ + 1 : ℝ) := Nat.lt_floor_add_one y
    calc ∑ j ∈ B, fsum j
        ≤ ∑ j ∈ B, (((j + 1 : ℝ))⁻¹) ^ 2 * y ^ 2 := by
          refine Finset.sum_le_sum fun j _ ↦ ?_
          dsimp only [fsum]
          gcongr
          exact min_le_left _ _
      _ ≤ ∑ j ∈ Finset.Ico (M₀ + 1) (N + 1), (((j + 1 : ℝ))⁻¹) ^ 2 * y ^ 2 :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ by positivity
      _ = y ^ 2 * ∑ j ∈ Finset.Ico (M₀ + 1) (N + 1), (((j + 1 : ℝ))⁻¹) ^ 2 := by
          rw [← Finset.sum_mul, mul_comm]
      _ ≤ y ^ 2 * ((M₀ + 1 : ℕ) : ℝ)⁻¹ := by gcongr
      _ ≤ y := by
          rw [Nat.cast_add, Nat.cast_one]
          have hm_pos : (0 : ℝ) < (M₀ : ℝ) + 1 := by positivity
          calc y ^ 2 * ((M₀ : ℝ) + 1)⁻¹
              = y * (y * ((M₀ : ℝ) + 1)⁻¹) := by ring
            _ ≤ y * 1 := by
                gcongr
                exact (mul_inv_le_iff₀ hm_pos).mpr (by linarith)
            _ = y := mul_one y
  linarith

private lemma tendsto_cesaro_of_tendsto {a : ℕ → ℝ} {l : ℝ}
    (ha : Tendsto a atTop (𝓝 l)) :
    Tendsto (fun N : ℕ ↦ ((N + 1 : ℝ))⁻¹ * ∑ k ∈ Finset.range (N + 1), a k) atTop (𝓝 l) := by
  rw [Metric.tendsto_atTop] at ha ⊢
  intro ε hε
  obtain ⟨K, hK⟩ := ha (ε / 2) (half_pos hε)
  let B : ℝ := ∑ k ∈ Finset.range K, |a k - l|
  obtain ⟨M₀, hM₀⟩ := exists_nat_gt (B / (ε / 2))
  refine ⟨max K M₀, fun N hN ↦ ?_⟩
  have hKN : K ≤ N + 1 := Nat.le_succ_of_le (le_trans (le_max_left _ _) hN)
  have hN1_pos : (0 : ℝ) < (N + 1 : ℝ) := by positivity
  have hsum_diff : (∑ k ∈ Finset.range (N + 1), a k) - (N + 1 : ℝ) * l =
      ∑ k ∈ Finset.range (N + 1), (a k - l) := by
    simp [Finset.sum_sub_distrib]
  have hrew : ((N + 1 : ℝ))⁻¹ * (∑ k ∈ Finset.range (N + 1), a k) - l =
      ((N + 1 : ℝ))⁻¹ * ∑ k ∈ Finset.range (N + 1), (a k - l) := by
    have hN1 : (N + 1 : ℝ) ≠ 0 := hN1_pos.ne'
    calc ((N + 1 : ℝ))⁻¹ * (∑ k ∈ Finset.range (N + 1), a k) - l
        = ((N + 1 : ℝ))⁻¹ * ((∑ k ∈ Finset.range (N + 1), a k) - (N + 1 : ℝ) * l) := by
          field_simp
      _ = ((N + 1 : ℝ))⁻¹ * ∑ k ∈ Finset.range (N + 1), (a k - l) := by rw [hsum_diff]
  rw [Real.dist_eq, hrew, abs_mul, abs_of_nonneg (inv_nonneg.mpr hN1_pos.le),
    ← Finset.sum_range_add_sum_Ico (fun k ↦ a k - l) hKN]
  have htail : |∑ k ∈ Finset.Ico K (N + 1), (a k - l)| ≤ ((N + 1 : ℝ)) * (ε / 2) := by
    calc |∑ k ∈ Finset.Ico K (N + 1), (a k - l)|
        ≤ ∑ k ∈ Finset.Ico K (N + 1), |a k - l| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _k ∈ Finset.Ico K (N + 1), (ε / 2) := by
          refine Finset.sum_le_sum fun k hk ↦ ?_
          simpa [Real.dist_eq] using (hK k (Finset.mem_Ico.mp hk).1).le
      _ = ((Finset.Ico K (N + 1)).card : ℝ) * (ε / 2) := by simp
      _ ≤ (N + 1 : ℝ) * (ε / 2) := by
          gcongr
          rw [Nat.card_Ico]
          exact_mod_cast Nat.sub_le (N + 1) K
  have hhead : ((N + 1 : ℝ))⁻¹ * B < ε / 2 := by
    have hM_le : (M₀ : ℝ) < (N + 1 : ℝ) := by
      have : M₀ < N + 1 := Nat.lt_succ_of_le (le_trans (le_max_right _ _) hN)
      exact_mod_cast this
    have hB_lt : B < (N + 1 : ℝ) * (ε / 2) := by
      have h1 : B < (M₀ : ℝ) * (ε / 2) := (div_lt_iff₀ (half_pos hε)).mp hM₀
      nlinarith [half_pos hε]
    rw [inv_mul_lt_iff₀ hN1_pos]
    exact hB_lt
  calc ((N + 1 : ℝ))⁻¹ * |(∑ k ∈ Finset.range K, (a k - l)) +
          ∑ k ∈ Finset.Ico K (N + 1), (a k - l)|
      ≤ ((N + 1 : ℝ))⁻¹ * (B + ((N + 1 : ℝ)) * (ε / 2)) := by
        gcongr
        exact le_trans (abs_add_le _ _) (add_le_add (Finset.abs_sum_le_sum_abs _ _) htail)
    _ = ((N + 1 : ℝ))⁻¹ * B + ε / 2 := by
        have hN1 : (N + 1 : ℝ) ≠ 0 := hN1_pos.ne'
        field_simp
    _ < ε / 2 + ε / 2 := add_lt_add_left hhead _
    _ = ε := add_halves ε

private lemma kronecker_lemma_of_tendsto {x : ℕ → ℝ} {L : ℝ}
    (hx : Tendsto (fun n : ℕ ↦ ∑ k ∈ Finset.range n, x k / (k + 1 : ℝ)) atTop (𝓝 L)) :
    Tendsto (fun N : ℕ ↦ ((N + 1 : ℝ))⁻¹ * ∑ k ∈ Finset.range (N + 1), x k) atTop (𝓝 0) := by
  let S : ℕ → ℝ := fun n ↦ ∑ k ∈ Finset.range n, x k / (k + 1 : ℝ)
  have habel : ∀ N : ℕ, ∑ k ∈ Finset.range (N + 1), x k =
      (N + 1 : ℝ) * S (N + 1) - ∑ k ∈ Finset.range (N + 1), S k := by
    intro N
    induction N with
    | zero =>
      simp [S]
    | succ N ih =>
      rw [Finset.sum_range_succ, ih, Finset.sum_range_succ (f := S) (N + 1),
        Finset.sum_range_succ (f := S) N]
      have hS_diff : S (N + 2) - S (N + 1) = x (N + 1) / ((N + 1 : ℕ) + 1 : ℝ) := by
        simp [S, Finset.sum_range_succ]
      have hne : ((N + 1 : ℕ) + 1 : ℝ) ≠ 0 := by positivity
      have hx_eq : x (N + 1) = ((N + 1 : ℕ) + 1 : ℝ) * (S (N + 2) - S (N + 1)) := by
        rw [hS_diff]; field_simp
      rw [hx_eq]; push_cast; ring
  have hlim_S1 : Tendsto (fun N : ℕ ↦ S (N + 1)) atTop (𝓝 L) :=
    hx.comp (tendsto_add_atTop_nat 1)
  have hlim_ces : Tendsto (fun N : ℕ ↦ ((N + 1 : ℝ))⁻¹ * ∑ k ∈ Finset.range (N + 1), S k)
      atTop (𝓝 L) :=
    tendsto_cesaro_of_tendsto hx
  have heq : (fun N : ℕ ↦ ((N + 1 : ℝ))⁻¹ * ∑ k ∈ Finset.range (N + 1), x k) =
      fun N : ℕ ↦ S (N + 1) - ((N + 1 : ℝ))⁻¹ * ∑ k ∈ Finset.range (N + 1), S k := by
    ext N
    rw [habel N]
    have hN1 : (N + 1 : ℝ) ≠ 0 := by positivity
    field_simp
  rw [heq, ← sub_self L]
  exact hlim_S1.sub hlim_ces

private lemma ae_tendsto_zero_of_summable_integral_abs
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {u : ℕ → Ω → ℝ} (hmeas : ∀ n, AEStronglyMeasurable (u n) μ)
    (hint : ∀ n, Integrable (u n) μ)
    (hsum : Summable (fun n ↦ ∫ ω, |u n ω| ∂μ)) :
    ∀ᵐ ω ∂μ, Tendsto (fun n ↦ u n ω) atTop (𝓝 0) := by
  have hlint : ∫⁻ ω, ∑' n : ℕ, ‖u n ω‖ₑ ∂μ ≠ ∞ := by
    rw [lintegral_tsum fun n ↦ (hmeas n).eNorm]
    have heq : (fun n : ℕ ↦ ∫⁻ ω, ‖u n ω‖ₑ ∂μ) =
        fun n ↦ ENNReal.ofReal (∫ ω, |u n ω| ∂μ) := by
      ext n
      rw [← ofReal_integral_norm_eq_lintegral_eNorm (hint n)]
      rfl
    rw [heq, ← ENNReal.ofReal_tsum_of_nonneg (fun n ↦ integral_nonneg fun _ ↦ abs_nonneg _) hsum]
    exact ENNReal.ofReal_ne_top
  have htsum_aemeas : AEMeasurable (fun ω ↦ ∑' n : ℕ, ‖u n ω‖ₑ) μ := by
    simp_rw [tsum_eq_iSup_sum]
    refine AEMeasurable.iSup fun s ↦ ?_
    have heq : (fun ω ↦ ∑ n ∈ s, ‖u n ω‖ₑ) = ∑ n ∈ s, fun ω ↦ ‖u n ω‖ₑ := by ext ω; simp
    rw [heq]
    exact Finset.aemeasurable_sum s fun a _ ↦ (hmeas a).eNorm
  filter_upwards [ae_lt_top' htsum_aemeas hlint] with ω hω
  have hne : (∑' n : ℕ, ((|u n ω|).toNNReal : ℝ≥0∞)) ≠ ∞ := by
    have hcongr : (∑' n : ℕ, ((|u n ω|).toNNReal : ℝ≥0∞)) = ∑' n : ℕ, ‖u n ω‖ₑ := by
      refine tsum_congr fun n ↦ ?_
      rw [Real.eNorm_eq_ofReal_abs]
      rfl
    rw [hcongr]
    exact hω.ne
  have hsum_abs : Summable (fun n ↦ |u n ω|) := by
    refine (NNReal.summable_coe.mpr (ENNReal.tsum_coe_ne_top_iff_summable.mp hne)).congr fun n ↦ ?_
    exact Real.coe_toNNReal _ (abs_nonneg _)
  simpa using (Summable.of_abs hsum_abs).tendsto_atTop_zero

private lemma stronglyMeasurable_partialSum_shift
    {Ω : Type*} [mΩ : MeasurableSpace Ω] {ℱ : Filtration ℕ mΩ} {X : ℕ → Ω → ℝ}
    (hX_meas : ∀ k, StronglyMeasurable[ℱ k] (X k)) (m n : ℕ) :
    StronglyMeasurable[ℱ (m + n)] (fun ω ↦ ∑ r ∈ Finset.range (n + 1), X (m + r) ω) := by
  have heq : (fun ω ↦ ∑ r ∈ Finset.range (n + 1), X (m + r) ω) =
      ∑ r ∈ Finset.range (n + 1), X (m + r) := by ext ω; simp
  rw [heq]
  refine Finset.stronglyMeasurable_sum _ fun r hr ↦ ?_
  exact (hX_meas (m + r)).mono (ℱ.mono (Nat.add_le_add_left (Nat.lt_succ_iff.mp
    (Finset.mem_range.mp hr)) m))

private lemma memLp_partialSum_shift
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {X : ℕ → Ω → ℝ}
    (hX_mem : ∀ k, MemLp (X k) 2 μ) (m n : ℕ) :
    MemLp (fun ω ↦ ∑ r ∈ Finset.range (n + 1), X (m + r) ω) 2 μ := by
  induction n with
  | zero => simpa using hX_mem m
  | succ n ih =>
    have heq : (fun ω ↦ ∑ r ∈ Finset.range (n + 1 + 1), X (m + r) ω) =
        (fun ω ↦ ∑ r ∈ Finset.range (n + 1), X (m + r) ω) + X (m + (n + 1)) := by
      ext ω; simp [Finset.sum_range_succ]
    rw [heq]
    exact ih.add (hX_mem (m + (n + 1)))

private def shiftFiltration {Ω : Type*} {mΩ : MeasurableSpace Ω}
    (ℱ : Filtration ℕ mΩ) (m : ℕ) : Filtration ℕ mΩ where
  seq n := ℱ (m + n)
  mono' _ _ hij := ℱ.mono (Nat.add_le_add_left hij m)
  le' n := ℱ.le (m + n)

private lemma submartingale_sq_partialSum
    {Ω : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
    {ℱ : Filtration ℕ mΩ} {X : ℕ → Ω → ℝ}
    (hX_meas : ∀ k, StronglyMeasurable[ℱ k] (X k))
    (hX_mem : ∀ k, MemLp (X k) 2 μ)
    (hX_ce : ∀ k, μ[X (k + 1) | ℱ k] =ᵐ[μ] 0) (m : ℕ) :
    Submartingale (fun n ω ↦ (∑ r ∈ Finset.range (n + 1), X (m + r) ω) ^ 2)
      (shiftFiltration ℱ m) μ := by
  let W : ℕ → Ω → ℝ := fun n ω ↦ ∑ r ∈ Finset.range (n + 1), X (m + r) ω
  let Q : ℕ → Ω → ℝ := fun n ω ↦ (W n ω) ^ 2
  have hW_meas : ∀ n, StronglyMeasurable[shiftFiltration ℱ m n] (W n) :=
    stronglyMeasurable_partialSum_shift hX_meas m
  have hW_mem : ∀ n, MemLp (W n) 2 μ := memLp_partialSum_shift hX_mem m
  refine submartingale_of_condExp_sub_nonneg_nat
    (fun n ↦ (hW_meas n).pow 2) (fun n ↦ (hW_mem n).integrable_sq) ?_
  change ∀ n, 0 ≤ᵐ[μ] μ[Q (n + 1) - Q n | ℱ (m + n)]
  intro n
  have hdiff : Q (n + 1) - Q n =ᵐ[μ] ((2 : ℝ) • W n) * X (m + n + 1) + X (m + n + 1) ^ 2 := by
    refine Eventually.of_forall fun ω ↦ ?_
    have hW1 : W (n + 1) ω = W n ω + X (m + n + 1) ω := by
      simp [W, Finset.sum_range_succ, Nat.add_assoc]
    dsimp only [Q, Pi.sub_apply, Pi.add_apply, Pi.mul_apply, Pi.smul_apply, Pi.pow_apply]
    rw [hW1, smul_eq_mul]; ring
  have hX_int : Integrable (X (m + n + 1)) μ :=
    memLp_one_iff_integrable.mp ((hX_mem (m + n + 1)).mono_exponent one_le_two)
  have hprod_int : Integrable (((2 : ℝ) • W n) * X (m + n + 1)) μ :=
    ((hW_mem n).const_smul (2 : ℝ)).integrable_mul (hX_mem (m + n + 1))
  have hce_sum : μ[Q (n + 1) - Q n | ℱ (m + n)] =ᵐ[μ]
      μ[((2 : ℝ) • W n) * X (m + n + 1) | ℱ (m + n)] + μ[X (m + n + 1) ^ 2 | ℱ (m + n)] :=
    (condExp_congr_ae (m := ℱ (m + n)) hdiff).trans
      (condExp_add hprod_int (hX_mem (m + n + 1)).integrable_sq (ℱ (m + n)))
  have hce_pull : μ[((2 : ℝ) • W n) * X (m + n + 1) | ℱ (m + n)] =ᵐ[μ]
      ((2 : ℝ) • W n) * μ[X (m + n + 1) | ℱ (m + n)] :=
    condExp_mul_of_stronglyMeasurable_left ((hW_meas n).const_smul (2 : ℝ)) hprod_int hX_int
  have hce_sq : 0 ≤ᵐ[μ] μ[X (m + n + 1) ^ 2 | ℱ (m + n)] :=
    condExp_nonneg (Eventually.of_forall fun ω ↦ sq_nonneg _)
  filter_upwards [hce_sum, hce_pull, hX_ce (m + n), hce_sq] with ω h1 h2 h3 h4
  rw [h1, Pi.add_apply, h2, Pi.mul_apply, h3, Pi.zero_apply, mul_zero, zero_add]; exact h4

private lemma integral_sq_partialSum_eq
    {Ω : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
    {ℱ : Filtration ℕ mΩ} {X : ℕ → Ω → ℝ}
    (hX_meas : ∀ k, StronglyMeasurable[ℱ k] (X k))
    (hX_mem : ∀ k, MemLp (X k) 2 μ)
    (hX_ce : ∀ k, μ[X (k + 1) | ℱ k] =ᵐ[μ] 0) (m n : ℕ) :
    ∫ ω, (∑ r ∈ Finset.range (n + 1), X (m + r) ω) ^ 2 ∂μ =
      ∑ r ∈ Finset.range (n + 1), ∫ ω, (X (m + r) ω) ^ 2 ∂μ := by
  let W : ℕ → Ω → ℝ := fun k ω ↦ ∑ r ∈ Finset.range (k + 1), X (m + r) ω
  let Q : ℕ → Ω → ℝ := fun k ω ↦ (W k ω) ^ 2
  have hW_meas : ∀ k, StronglyMeasurable[ℱ (m + k)] (W k) :=
    stronglyMeasurable_partialSum_shift hX_meas m
  have hW_mem : ∀ k, MemLp (W k) 2 μ := memLp_partialSum_shift hX_mem m
  have horth : ∀ k, ∫ ω, W k ω * X (m + k + 1) ω ∂μ = 0 := by
    intro k
    change ∫ ω, (W k * X (m + k + 1)) ω ∂μ = 0
    have hX_int : Integrable (X (m + k + 1)) μ :=
      memLp_one_iff_integrable.mp ((hX_mem (m + k + 1)).mono_exponent one_le_two)
    have hprod_int : Integrable (W k * X (m + k + 1)) μ :=
      (hW_mem k).integrable_mul (hX_mem (m + k + 1))
    have hp := condExp_mul_of_stronglyMeasurable_left (hW_meas k) hprod_int hX_int
    rw [← integral_condExp (ℱ.le (m + k)), ← integral_zero (G := ℝ) (μ := μ)]
    refine integral_congr_ae ?_
    filter_upwards [hp, hX_ce (m + k)] with ω h1 h2
    rw [h1, Pi.mul_apply, h2, Pi.zero_apply, mul_zero]
  change ∫ ω, Q n ω ∂μ = ∑ r ∈ Finset.range (n + 1), ∫ ω, (X (m + r) ω) ^ 2 ∂μ
  induction n with
  | zero => simp [Q, W]
  | succ k ih =>
    have hQ1 : ∀ ω, Q (k + 1) ω =
        Q k ω + ((2 : ℝ) * (W k ω * X (m + k + 1) ω) + X (m + k + 1) ω ^ 2) := by
      intro ω
      have hW1 : W (k + 1) ω = W k ω + X (m + k + 1) ω := by
        simp [W, Finset.sum_range_succ, Nat.add_assoc]
      dsimp only [Q]; rw [hW1]; ring
    have hprod_int : Integrable (W k * X (m + k + 1)) μ :=
      (hW_mem k).integrable_mul (hX_mem (m + k + 1))
    rw [integral_congr_ae (Eventually.of_forall hQ1),
      integral_add (f := fun ω ↦ Q k ω)
        (g := fun ω ↦ (2 : ℝ) * (W k ω * X (m + k + 1) ω) + X (m + k + 1) ω ^ 2)
        (hW_mem k).integrable_sq ((hprod_int.const_mul 2).add (hX_mem _).integrable_sq),
      integral_add (f := fun ω ↦ (2 : ℝ) * (W k ω * X (m + k + 1) ω))
        (g := fun ω ↦ X (m + k + 1) ω ^ 2)
        (hprod_int.const_mul 2) (hX_mem _).integrable_sq,
      integral_const_mul, horth k, mul_zero, zero_add, ih,
      Finset.sum_range_succ (n := k + 1)]
    rfl

private lemma ae_tendsto_cesaro_martingale_diff
    {Ω : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
    {𝒢 : Filtration ℕ mΩ} {ψ : ℕ → ℕ} (hψ : StrictMono ψ)
    {Z : ℕ → Ω → ℝ}
    (hZ_meas : ∀ k, StronglyMeasurable[𝒢 (ψ k + 1)] (Z k))
    (hZ_mem : ∀ k, MemLp (Z k) 2 μ)
    (hsum : Summable (fun k : ℕ ↦ (∫ ω, (Z k ω) ^ 2 ∂μ) / (k + 1 : ℝ) ^ 2)) :
    ∀ᵐ ω ∂μ, Tendsto (fun N : ℕ ↦ ((N + 1 : ℝ))⁻¹ *
      ∑ k ∈ Finset.range (N + 1), (Z k ω - μ[Z k | 𝒢 (ψ k)] ω)) atTop (𝓝 0) := by
  let ℱ : Filtration ℕ mΩ :=
    { seq := fun k ↦ 𝒢 (ψ (k + 1))
      mono' := fun i j hij ↦ 𝒢.mono (hψ.monotone (Nat.add_le_add_right hij 1))
      le' := fun k ↦ 𝒢.le (ψ (k + 1)) }
  let M : ℕ → Ω → ℝ := fun k ↦ Z k - μ[Z k | 𝒢 (ψ k)]
  have hZ_int : ∀ k, Integrable (Z k) μ := fun k ↦
    memLp_one_iff_integrable.mp ((hZ_mem k).mono_exponent one_le_two)
  have hM_meas : ∀ k, StronglyMeasurable[ℱ k] (M k) := by
    intro k
    exact ((hZ_meas k).mono (𝒢.mono (hψ (Nat.lt_succ_self k)))).sub
      (stronglyMeasurable_condExp.mono (𝒢.mono (le_of_lt (hψ (Nat.lt_succ_self k)))))
  have hY_mem : ∀ k, MemLp (μ[Z k | 𝒢 (ψ k)]) 2 μ := fun k ↦
    (memLp_iff_eLpNorm_of_ne_zero two_ne_zero).mpr
      ((eLpNorm_condExp_le_eLpNorm (Z k) one_le_two).trans_lt (hZ_mem k).eLpNorm_lt_top)
  have hM_mem : ∀ k, MemLp (M k) 2 μ := fun k ↦ (hZ_mem k).sub (hY_mem k)
  have hM_int : ∀ k, Integrable (M k) μ := fun k ↦ (hZ_int k).sub integrable_condExp
  have hM_condExp_prev : ∀ k, μ[M k | 𝒢 (ψ k)] =ᵐ[μ] 0 := by
    intro k
    have hsub := condExp_sub (hZ_int k) (integrable_condExp (m := 𝒢 (ψ k)) (f := Z k)) (𝒢 (ψ k))
    have hm₂ : 𝒢 (ψ k) ≤ mΩ := 𝒢.le (ψ k)
    have hidem := condExp_condExp_of_le (μ := μ) (f := Z k) (le_rfl : 𝒢 (ψ k) ≤ 𝒢 (ψ k)) hm₂
    filter_upwards [hsub, hidem] with ω h1 h2
    dsimp only [M]
    rw [h1, Pi.sub_apply, h2, sub_self]; rfl
  have hM_sq_le : ∀ k, ∫ ω, (M k ω) ^ 2 ∂μ ≤ ∫ ω, (Z k ω) ^ 2 ∂μ := by
    intro k
    let Y := μ[Z k | 𝒢 (ψ k)]
    have hYM_int : Integrable (Y * M k) μ := (hY_mem k).integrable_mul (hM_mem k)
    have horth : ∫ ω, Y ω * M k ω ∂μ = 0 := by
      have hp : μ[fun ω ↦ Y ω * M k ω | 𝒢 (ψ k)] =ᵐ[μ] Y * μ[M k | 𝒢 (ψ k)] :=
        condExp_mul_of_stronglyMeasurable_left (stronglyMeasurable_condExp (m := 𝒢 (ψ k)))
          hYM_int (hM_int k)
      rw [← integral_condExp (𝒢.le (ψ k)), ← integral_zero (G := ℝ) (μ := μ)]
      refine integral_congr_ae ?_
      filter_upwards [hp, hM_condExp_prev k] with ω h1 h2
      rw [h1, Pi.mul_apply, h2, Pi.zero_apply, mul_zero]
    have hpt : ∀ ω, (M k ω) ^ 2 + 2 * (Y ω * M k ω) ≤ (Z k ω) ^ 2 := by
      intro ω
      have hZ_eq : Z k ω = M k ω + Y ω := (sub_add_cancel (Z k ω) (Y ω)).symm
      rw [hZ_eq]
      nlinarith [sq_nonneg (Y ω)]
    have hadd_eq : ∫ ω, ((M k ω) ^ 2 + 2 * (Y ω * M k ω)) ∂μ =
        ∫ ω, (M k ω) ^ 2 ∂μ + ∫ ω, 2 * (Y ω * M k ω) ∂μ :=
      integral_add (hM_mem k).integrable_sq (hYM_int.const_mul 2)
    calc ∫ ω, (M k ω) ^ 2 ∂μ
        = ∫ ω, (M k ω) ^ 2 ∂μ + 2 * ∫ ω, Y ω * M k ω ∂μ := by rw [horth]; ring
      _ = ∫ ω, ((M k ω) ^ 2 + 2 * (Y ω * M k ω)) ∂μ := by rw [hadd_eq, integral_const_mul]
      _ ≤ ∫ ω, (Z k ω) ^ 2 ∂μ :=
          integral_mono ((hM_mem k).integrable_sq.add (hYM_int.const_mul 2))
            (hZ_mem k).integrable_sq hpt
  let X : ℕ → Ω → ℝ := fun k ω ↦ M k ω / (k + 1 : ℝ)
  have hX_meas : ∀ k, StronglyMeasurable[ℱ k] (X k) := fun k ↦ by
    have heq : X k = fun ω ↦ M k ω * (k + 1 : ℝ)⁻¹ := by ext ω; simp [X, div_eq_mul_inv]
    rw [heq]; exact (hM_meas k).mul_const _
  have hX_mem : ∀ k, MemLp (X k) 2 μ := fun k ↦ by
    have heq : X k = fun ω ↦ M k ω * (k + 1 : ℝ)⁻¹ := by ext ω; simp [X, div_eq_mul_inv]
    rw [heq]; exact (hM_mem k).mul_const _
  have hX_ce : ∀ k, μ[X (k + 1) | ℱ k] =ᵐ[μ] 0 := by
    intro k
    have heq : X (k + 1) = ((k + 1 + 1 : ℝ)⁻¹) • M (k + 1) := by
      ext ω; simp [X, div_eq_mul_inv, mul_comm]
    rw [heq]
    filter_upwards [condExp_smul ((k + 1 + 1 : ℝ)⁻¹) (M (k + 1)) (ℱ k),
      hM_condExp_prev (k + 1)] with ω h1 h2
    rw [h1, Pi.smul_apply, h2, Pi.zero_apply, smul_zero]
  let a : ℕ → ℝ := fun k ↦ (∫ ω, (Z k ω) ^ 2 ∂μ) / (k + 1 : ℝ) ^ 2
  have ha_nonneg : ∀ k, 0 ≤ a k := fun k ↦
    div_nonneg (integral_nonneg fun _ ↦ sq_nonneg _) (sq_nonneg _)
  let tail : ℕ → ℝ := fun m ↦ ∑' r : ℕ, a (m + r)
  have htail_lim : Tendsto tail atTop (𝓝 0) := by
    have heq : tail = fun m ↦ (∑' k : ℕ, a k) - ∑ k ∈ Finset.range m, a k := by
      ext m
      have hcomm : ∑' r : ℕ, a (m + r) = ∑' i : ℕ, a (i + m) :=
        tsum_congr fun r ↦ by dsimp only [a]; rw [Nat.add_comm]
      have hsplit : ∑ i ∈ Finset.range m, a i + ∑' i : ℕ, a (i + m) = ∑' i : ℕ, a i :=
        hsum.sum_add_tsum_nat_add m
      dsimp only [tail]; rw [hcomm]; linarith
    rw [heq, ← sub_self (∑' k : ℕ, a k)]
    exact tendsto_const_nhds.sub hsum.hasSum.tendsto_sum_nat
  have htail_step : ∀ (m : ℕ) (ε : ℝ≥0), 0 < ε →
      (ε ^ 2 : ℝ≥0) * μ (⋃ n : ℕ, {ω | (ε : ℝ) ≤
        (Finset.range (n + 1)).sup' Finset.nonempty_range_add_one fun r ↦
          |∑ j ∈ Finset.range (r + 1), X (m + j) ω|}) ≤
      ENNReal.ofReal (tail m) := by
    intro m ε hε
    have hQ_sub := submartingale_sq_partialSum hX_meas hX_mem hX_ce m
    let W : ℕ → Ω → ℝ := fun n ω ↦ ∑ r ∈ Finset.range (n + 1), X (m + r) ω
    let Q : ℕ → Ω → ℝ := fun n ω ↦ (W n ω) ^ 2
    have hQ_int_le : ∀ n, ∫ ω, Q n ω ∂μ ≤ tail m := by
      intro n
      rw [integral_sq_partialSum_eq hX_meas hX_mem hX_ce m n]
      calc ∑ r ∈ Finset.range (n + 1), ∫ ω, (X (m + r) ω) ^ 2 ∂μ
          ≤ ∑ r ∈ Finset.range (n + 1), a (m + r) := by
            refine Finset.sum_le_sum fun r _ ↦ ?_
            have hdiv_sq : (fun ω ↦ (X (m + r) ω) ^ 2) =
                fun ω ↦ (((m + r : ℕ) + 1 : ℝ) ^ 2)⁻¹ * (M (m + r) ω) ^ 2 := by
              ext ω; dsimp only [X]; rw [div_pow, div_eq_inv_mul]
            rw [hdiv_sq, integral_const_mul]
            dsimp only [a]; rw [div_eq_inv_mul]
            exact mul_le_mul_of_nonneg_left (hM_sq_le (m + r)) (by positivity)
        _ ≤ tail m := hsum.comp_injective (add_right_injective m) |>.sum_le_tsum
            (Finset.range (n + 1)) fun r _ ↦ ha_nonneg _
    let E : ℕ → Set Ω := fun n ↦
      {ω | (ε : ℝ) ≤ (Finset.range (n + 1)).sup' Finset.nonempty_range_add_one fun r ↦ |W r ω|}
    have hE_mono : Monotone E := by
      intro i j hij ω hω
      simp only [E, Set.mem_ofPred_eq, Finset.le_sup'_iff] at hω ⊢
      obtain ⟨r, hr, hle⟩ := hω
      exact ⟨r, Finset.mem_range.mpr (lt_of_lt_of_le (Finset.mem_range.mp hr)
        (Nat.add_le_add_right hij 1)), hle⟩
    have hE_bound : ∀ n : ℕ, (ε ^ 2 : ℝ≥0) * μ (E n) ≤ ENNReal.ofReal (tail m) := by
      intro n
      have hsub : E n ⊆ {ω | ((ε ^ 2 : ℝ≥0) : ℝ) ≤
          (Finset.range (n + 1)).sup' Finset.nonempty_range_add_one fun r ↦ Q r ω} := by
        intro ω hω
        simp only [E, Set.mem_ofPred_eq, Finset.le_sup'_iff] at hω ⊢
        obtain ⟨r, hr, hle⟩ := hω
        refine ⟨r, hr, ?_⟩
        dsimp only [Q]; push_cast
        simpa [sq_abs] using pow_le_pow_left₀ ε.coe_nonneg hle 2
      calc (ε ^ 2 : ℝ≥0) * μ (E n)
          ≤ (ε ^ 2 : ℝ≥0) * μ {ω | ((ε ^ 2 : ℝ≥0) : ℝ) ≤
              (Finset.range (n + 1)).sup' Finset.nonempty_range_add_one fun r ↦ Q r ω} :=
            mul_le_mul_of_nonneg_left (measure_mono hsub) (by positivity)
        _ ≤ ENNReal.ofReal (∫ ω in {ω | ((ε ^ 2 : ℝ≥0) : ℝ) ≤
              (Finset.range (n + 1)).sup' Finset.nonempty_range_add_one fun r ↦ Q r ω},
              Q n ω ∂μ) :=
            maximal_ineq hQ_sub (fun k ω ↦ sq_nonneg (W k ω)) (ε := ε ^ 2) n
        _ ≤ ENNReal.ofReal (∫ ω, Q n ω ∂μ) :=
            ENNReal.ofReal_le_ofReal (setIntegral_le_integral (hQ_sub.integrable n)
              (Eventually.of_forall fun ω ↦ sq_nonneg _))
        _ ≤ ENNReal.ofReal (tail m) := ENNReal.ofReal_le_ofReal (hQ_int_le n)
    rw [hE_mono.measure_iUnion, ENNReal.mul_iSup]
    exact iSup_le hE_bound
  have hex_m : ∀ p : ℕ, ∃ m : ℕ,
      tail m ≤ ((1 : ℝ) / ((p : ℝ) + 1)) ^ 2 * (1 / 2 : ℝ) ^ p := by
    intro p
    have hpos : (0 : ℝ) < ((1 : ℝ) / ((p : ℝ) + 1)) ^ 2 * (1 / 2 : ℝ) ^ p := by positivity
    exact ((htail_lim.eventually (gt_mem_nhds hpos)).exists).imp fun _ h ↦ h.le
  choose m hm using hex_m
  let B : ℕ → Set Ω := fun p ↦
    ⋃ n : ℕ, {ω | ((1 : ℝ) / ((p : ℝ) + 1)) ≤
      (Finset.range (n + 1)).sup' Finset.nonempty_range_add_one fun r ↦
        |∑ j ∈ Finset.range (r + 1), X (m p + j) ω|}
  have hB_sum : ∑' p : ℕ, μ (B p) ≠ ∞ := by
    have hB_le : ∀ p : ℕ, μ (B p) ≤ ENNReal.ofReal ((1 / 2 : ℝ) ^ p) := by
      intro p
      let εp : ℝ≥0 := ⟨(1 : ℝ) / ((p : ℝ) + 1), by positivity⟩
      have hεp_pos : 0 < εp := by change (0 : ℝ) < (1 : ℝ) / ((p : ℝ) + 1); positivity
      have hstep := htail_step (m p) εp hεp_pos
      have hεp_sq_ne : ((εp ^ 2 : ℝ≥0) : ℝ≥0∞) ≠ 0 := by positivity
      rw [mul_comm, ← ENNReal.le_div_iff_mul_le (Or.inl hεp_sq_ne) (Or.inl ENNReal.coe_ne_top)]
        at hstep
      refine le_trans hstep ?_
      have hcoe : ((εp ^ 2 : ℝ≥0) : ℝ≥0∞) =
          ENNReal.ofReal (((1 : ℝ) / ((p : ℝ) + 1)) ^ 2) := by
        rw [← ENNReal.ofReal_coe_nnreal]; congr 1
      rw [hcoe, ← ENNReal.ofReal_div_of_pos
        (by positivity : (0 : ℝ) < ((1 : ℝ) / ((p : ℝ) + 1)) ^ 2)]
      refine ENNReal.ofReal_le_ofReal ?_
      rw [div_le_iff₀ (by positivity)]
      linarith [hm p]
    exact ne_top_of_le_ne_top (summable_geometric_of_lt_one (by positivity)
      (by norm_num)).tsum_ofReal_ne_top (tsum_le_tsum hB_le)
  filter_upwards [ae_eventually_notMem hB_sum] with ω hω
  have hcauchy : CauchySeq (fun n : ℕ ↦ ∑ k ∈ Finset.range n, X k ω) := by
    rw [Metric.cauchySeq_iff]
    intro ε hε
    obtain ⟨p, hp⟩ := exists_nat_gt (4 / ε)
    obtain ⟨P, hP⟩ := eventually_atTop.mp hω
    let q := max p P
    have hnotB : ω ∉ B q := hP q (le_max_right _ _)
    simp only [B, Set.mem_iUnion, Set.mem_ofPred_eq, not_exists, Finset.le_sup'_iff,
      not_and] at hnotB
    have hq_inv : (1 : ℝ) / ((q : ℝ) + 1) < ε / 4 := by
      have hpq : (p : ℝ) ≤ (q : ℝ) := Nat.cast_le.mpr (le_max_left _ _)
      have hgt : 4 / ε < (q : ℝ) + 1 := by linarith
      have h1 : 4 < ε * ((q : ℝ) + 1) := by linarith [(div_lt_iff₀ hε).mp hgt]
      rw [div_lt_div_iff₀ (by positivity) (by norm_num)]
      linarith
    have hblock : ∀ N : ℕ, m q + 1 ≤ N →
        |(∑ k ∈ Finset.range N, X k ω) - ∑ k ∈ Finset.range (m q + 1), X k ω| < ε / 2 := by
      intro N hN
      obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le hN
      have hsplit : (∑ k ∈ Finset.range (m q + 1 + r), X k ω) -
          ∑ k ∈ Finset.range (m q + 1), X k ω =
          ∑ j ∈ Finset.range r, X (m q + 1 + j) ω := by
        rw [Finset.sum_range_add, add_sub_cancel_left]
      rw [hsplit]
      rcases Nat.eq_zero_or_pos r with rfl | hr
      · simp only [Finset.range_zero, Finset.sum_empty, abs_zero]
        exact div_pos hε zero_lt_two
      · obtain ⟨r', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hr.ne'
        have htail_r : ∑ j ∈ Finset.range (r' + 1), X (m q + 1 + j) ω =
            (∑ j ∈ Finset.range (r' + 1 + 1), X (m q + j) ω) - X (m q) ω := by
          have heq : ∑ j ∈ Finset.range (r' + 1 + 1), X (m q + j) ω =
              (∑ j ∈ Finset.range (r' + 1), X (m q + (j + 1)) ω) + X (m q + 0) ω :=
            Finset.sum_range_succ' (fun j ↦ X (m q + j) ω) (r' + 1)
          have h0 : X (m q + 0) ω = X (m q) ω := by simp
          have hshift : ∑ j ∈ Finset.range (r' + 1), X (m q + (j + 1)) ω =
              ∑ j ∈ Finset.range (r' + 1), X (m q + 1 + j) ω :=
            Finset.sum_congr rfl fun j _ ↦ by ring_nf
          linarith
        have hb0 : |X (m q) ω| < (1 : ℝ) / ((q : ℝ) + 1) := by
          have h := not_le.mp (hnotB 0 0 (Finset.mem_range.mpr (Nat.lt_succ_self 0)))
          simpa using h
        have hb1 : |∑ j ∈ Finset.range (r' + 1 + 1), X (m q + j) ω| < (1 : ℝ) / ((q : ℝ) + 1) :=
          not_le.mp (hnotB (r' + 1) (r' + 1) (Finset.mem_range.mpr (Nat.lt_succ_self _)))
        rw [htail_r]
        linarith [abs_sub (∑ j ∈ Finset.range (r' + 1 + 1), X (m q + j) ω) (X (m q) ω),
          hb0, hb1, hq_inv]
    refine ⟨m q + 1, fun i hi j hj ↦ ?_⟩
    rw [Real.dist_eq]
    calc |(∑ k ∈ Finset.range i, X k ω) - ∑ k ∈ Finset.range j, X k ω|
        ≤ |(∑ k ∈ Finset.range i, X k ω) - ∑ k ∈ Finset.range (m q + 1), X k ω| +
            |(∑ k ∈ Finset.range j, X k ω) - ∑ k ∈ Finset.range (m q + 1), X k ω| := by
          have h : (∑ k ∈ Finset.range i, X k ω) - ∑ k ∈ Finset.range j, X k ω =
              ((∑ k ∈ Finset.range i, X k ω) - ∑ k ∈ Finset.range (m q + 1), X k ω) -
              ((∑ k ∈ Finset.range j, X k ω) - ∑ k ∈ Finset.range (m q + 1), X k ω) := by ring
          rw [h]; exact abs_sub _ _
      _ < ε / 2 + ε / 2 := add_lt_add (hblock i hi) (hblock j hj)
      _ = ε := add_halves ε
  obtain ⟨L, hL⟩ := cauchySeq_tendsto_of_complete hcauchy
  exact kronecker_lemma_of_tendsto hL

private lemma integral_abs_le_sqrt_mul_of_eLpNorm_two_le
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsFiniteMeasure μ]
    {h : Ω → ℝ} (hh : MemLp h 2 μ) {r : ℝ} (hr0 : 0 ≤ r)
    (hr : eLpNorm h 2 μ ≤ ENNReal.ofReal r) :
    ∫ ω, |h ω| ∂μ ≤ Real.sqrt (μ.real Set.univ) * r := by
  let u1 : Lp ℝ 2 μ := (memLp_const (1 : ℝ)).toLp (fun _ ↦ (1 : ℝ))
  let u2 : Lp ℝ 2 μ := hh.abs.toLp |h|
  have hinner : ∫ ω, |h ω| ∂μ = ⟪u1, u2⟫_ℝ := by
    rw [L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [(memLp_const (1 : ℝ)).coeFn_toLp, hh.abs.coeFn_toLp] with ω h1 h2
    rw [h1, h2, Pi.abs_apply, Real.inner_apply, one_mul]
  have hu1_norm : ‖u1‖ = Real.sqrt (μ.real Set.univ) := by
    have hsq : ‖u1‖ ^ 2 = μ.real Set.univ := by
      rw [← real_inner_self_eq_norm_sq, L2.inner_def]
      have heq : ∫ ω, ⟪(u1 : Ω → ℝ) ω, (u1 : Ω → ℝ) ω⟫_ℝ ∂μ = ∫ _ω : Ω, (1 : ℝ) ∂μ := by
        refine integral_congr_ae ?_
        filter_upwards [(memLp_const (1 : ℝ)).coeFn_toLp] with ω h1
        rw [h1, Real.inner_apply, mul_one]
      rw [heq, integral_const, smul_eq_mul, mul_one]
    calc ‖u1‖ = Real.sqrt (‖u1‖ ^ 2) := (Real.sqrt_sq (norm_nonneg _)).symm
      _ = Real.sqrt (μ.real Set.univ) := by rw [hsq]
  have hu2_norm : ‖u2‖ ≤ r := by
    dsimp only [u2]
    have hfn : |h| = fun x ↦ ‖h x‖ := funext fun x ↦ (Real.norm_eq_abs _).symm
    rw [Lp.norm_toLp, hfn, eLpNorm_norm (hf := hh.aestronglyMeasurable)]
    have hto : (ENNReal.ofReal r).toReal = r := ENNReal.toReal_ofReal hr0
    rw [← hto]
    exact ENNReal.toReal_mono ENNReal.ofReal_ne_top hr
  calc ∫ ω, |h ω| ∂μ
      = ⟪u1, u2⟫_ℝ := hinner
    _ ≤ |⟪u1, u2⟫_ℝ| := le_abs_self _
    _ ≤ ‖u1‖ * ‖u2‖ := abs_real_inner_le_norm u1 u2
    _ ≤ Real.sqrt (μ.real Set.univ) * r := by
        rw [hu1_norm]
        exact mul_le_mul_of_nonneg_left hu2_norm (Real.sqrt_nonneg _)

private lemma summable_sq_approx_div_sq
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsFiniteMeasure μ]
    {f' : ℕ → Ω → ℝ} (hf'_meas : ∀ n, Measurable (f' n))
    {φ ψ : ℕ → ℕ} (hk_le : ∀ k, k ≤ ψ k)
    {gLp : ℕ → Lp ℝ 2 μ} {gStar : Ω → ℝ} (hgStar_int : Integrable gStar μ)
    (hgStar_nonneg : 0 ≤ gStar)
    (hg_bdd : ∀ s : ℕ, ∀ᵐ ω ∂μ, |(gLp s : Ω → ℝ) ω| ≤ s)
    (hgLp_le_gStar : ∀ᵐ ω ∂μ, ∀ s : ℕ, |(gLp s : Ω → ℝ) ω| ≤ gStar ω)
    {F : ℕ → ℝ} (hF_nonneg : ∀ s, 0 ≤ F s) {M : ℝ} (hF_sum : ∀ K, ∑ s ∈ Finset.Ico 1 K, F s ≤ M)
    {sf : ℕ → ℕ → Ω → ℝ} (hsf_mem : ∀ k s : ℕ, s ≤ k → MemLp (sf k s) 2 μ)
    (htail_meas : ∀ k s : ℕ, s ≤ k → μ.real {ω | (s : ℝ) < |f' (φ k) ω|} ≤ F s + (1 / 2 : ℝ) ^ k)
    (hsf_approx : ∀ k s : ℕ, s ≤ k →
      eLpNorm (fun ω ↦ trunc s (f' (φ k) ω) - (gLp s : Ω → ℝ) ω - sf k s ω) 2 μ ≤
        ENNReal.ofReal ((1 / 2 : ℝ) ^ k)) :
    Summable (fun k : ℕ ↦ (∫ ω, (sf (ψ k) k ω) ^ 2 ∂μ) / (k + 1 : ℝ) ^ 2) := by
  have hpow_le : ∀ k : ℕ, (1 / 2 : ℝ) ^ (ψ k) ≤ (1 / 2 : ℝ) ^ k := fun k ↦
    pow_le_pow_of_le_one (by positivity) (by norm_num) (hk_le k)
  let e3 : ℕ → Ω → ℝ := fun k ω ↦
    trunc k (f' (φ (ψ k)) ω) - (gLp k : Ω → ℝ) ω - sf (ψ k) k ω
  have he3_mem : ∀ k, MemLp (e3 k) 2 μ := fun k ↦
    ((memLp_trunc μ k (hf'_meas (φ (ψ k)))).sub (Lp.memLp (gLp k))).sub
      (hsf_mem (ψ k) k (hk_le k))
  have htrunc_sq : ∀ k : ℕ, ∫ ω, (trunc k (f' (φ (ψ k)) ω)) ^ 2 ∂μ ≤
      (μ.real Set.univ + 1) + (k : ℝ) ^ 2 * (1 / 2 : ℝ) ^ k +
        ∑ s ∈ Finset.Ico 1 k, (2 * (s : ℝ) + 1) * F s := by
    intro k
    have hm : ∀ s : ℕ, MeasurableSet {ω | (s : ℝ) < |f' (φ (ψ k)) ω|} := fun _ ↦
      measurableSet_lt measurable_const (hf'_meas _).norm
    have hind_eq : ∀ s : ℕ, (fun ω ↦ (2 * (s : ℝ) + 1) *
        if (s : ℝ) < |f' (φ (ψ k)) ω| then (1 : ℝ) else 0) =
        fun ω ↦ (2 * (s : ℝ) + 1) *
          {ω | (s : ℝ) < |f' (φ (ψ k)) ω|}.indicator (fun _ ↦ (1 : ℝ)) ω := fun _ ↦ by
      ext ω; simp [Set.indicator]
    have hint_ind : ∀ s : ℕ, Integrable (fun ω ↦ (2 * (s : ℝ) + 1) *
        if (s : ℝ) < |f' (φ (ψ k)) ω| then (1 : ℝ) else 0) μ := fun s ↦ by
      rw [hind_eq s]; exact ((integrable_const (1 : ℝ)).indicator (hm s)).const_mul _
    have hint_fin : Integrable (fun ω ↦ ∑ s ∈ Finset.Ico 1 k, (2 * (s : ℝ) + 1) *
        if (s : ℝ) < |f' (φ (ψ k)) ω| then (1 : ℝ) else 0) μ := by
      convert integrable_finsetSum' (Finset.Ico 1 k) (fun s _ ↦ hint_ind s) using 1
      ext ω; simp
    have hterm_int : ∀ s : ℕ, ∫ ω, (2 * (s : ℝ) + 1) *
        (if (s : ℝ) < |f' (φ (ψ k)) ω| then (1 : ℝ) else 0) ∂μ =
        (2 * (s : ℝ) + 1) * μ.real {ω | (s : ℝ) < |f' (φ (ψ k)) ω|} := fun s ↦ by
      rw [hind_eq s, integral_const_mul, integral_indicator (hm s), setIntegral_const,
        smul_eq_mul, mul_one]
    have h2s_sum : ∑ s ∈ Finset.Ico 1 k, (2 * (s : ℝ) + 1) ≤ (k : ℝ) ^ 2 := by
      rcases Nat.eq_zero_or_pos k with rfl | hk0
      · simp
      · linarith [sum_Ico_two_mul_add_one k hk0]
    calc ∫ ω, (trunc k (f' (φ (ψ k)) ω)) ^ 2 ∂μ
        ≤ ∫ ω, ((if k = 0 then (0 : ℝ) else 1) +
            ∑ s ∈ Finset.Ico 1 k, (2 * (s : ℝ) + 1) *
              if (s : ℝ) < |f' (φ (ψ k)) ω| then (1 : ℝ) else 0) ∂μ :=
          integral_mono (memLp_trunc μ k (hf'_meas _)).integrable_sq
            ((integrable_const _).add hint_fin)
            fun ω ↦ sq_trunc_le_sum_Ico k (f' (φ (ψ k)) ω)
      _ = (if k = 0 then (0 : ℝ) else 1) * μ.real Set.univ +
            ∑ s ∈ Finset.Ico 1 k, (2 * (s : ℝ) + 1) *
              μ.real {ω | (s : ℝ) < |f' (φ (ψ k)) ω|} := by
          rw [integral_add (integrable_const _) hint_fin, integral_const, smul_eq_mul, mul_comm,
            integral_finsetSum (Finset.Ico 1 k) (fun s _ ↦ hint_ind s)]
          congr 1; exact Finset.sum_congr rfl fun s _ ↦ hterm_int s
      _ ≤ μ.real Set.univ + ∑ s ∈ Finset.Ico 1 k, (2 * (s : ℝ) + 1) * (F s + (1 / 2 : ℝ) ^ k) := by
          refine add_le_add ?_ (Finset.sum_le_sum fun s hs ↦ ?_)
          · split_ifs <;> linarith [show (0 : ℝ) ≤ μ.real Set.univ from measureReal_nonneg]
          · have hsk : s ≤ ψ k := le_trans (le_of_lt (Finset.mem_Ico.mp hs).2) (hk_le k)
            exact mul_le_mul_of_nonneg_left
              (le_trans (htail_meas (ψ k) s hsk) (add_le_add_right (hpow_le k) _))
              (by positivity)
      _ = μ.real Set.univ + ∑ s ∈ Finset.Ico 1 k,
            ((2 * (s : ℝ) + 1) * F s + (2 * (s : ℝ) + 1) * (1 / 2 : ℝ) ^ k) := by
          simp_rw [mul_add]
      _ = μ.real Set.univ + (∑ s ∈ Finset.Ico 1 k, (2 * (s : ℝ) + 1)) * (1 / 2 : ℝ) ^ k +
            ∑ s ∈ Finset.Ico 1 k, (2 * (s : ℝ) + 1) * F s := by
          rw [Finset.sum_add_distrib, ← Finset.sum_mul]; ring
      _ ≤ (μ.real Set.univ + 1) + (k : ℝ) ^ 2 * (1 / 2 : ℝ) ^ k +
            ∑ s ∈ Finset.Ico 1 k, (2 * (s : ℝ) + 1) * F s := by
          have hpow0 : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ k := by positivity
          nlinarith
  have he3_sq : ∀ k : ℕ, ∫ ω, (e3 k ω) ^ 2 ∂μ ≤ ((1 / 2 : ℝ) ^ k) ^ 2 := by
    intro k
    have hnorm : ‖(he3_mem k).toLp (e3 k)‖ ≤ (1 / 2 : ℝ) ^ k := by
      rw [Lp.norm_toLp]
      have hto : (ENNReal.ofReal ((1 / 2 : ℝ) ^ k)).toReal = (1 / 2 : ℝ) ^ k :=
        ENNReal.toReal_ofReal (by positivity)
      rw [← hto]
      exact ENNReal.toReal_mono ENNReal.ofReal_ne_top
        (le_trans (hsf_approx (ψ k) k (hk_le k)) (ENNReal.ofReal_le_ofReal (hpow_le k)))
    have hsq : ∫ ω, (e3 k ω) ^ 2 ∂μ = ‖(he3_mem k).toLp (e3 k)‖ ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, L2.inner_def]
      refine integral_congr_ae ?_
      filter_upwards [(he3_mem k).coeFn_toLp] with ω hω
      rw [hω, Real.inner_apply, sq]
    rw [hsq]; exact pow_le_pow_left₀ (norm_nonneg _) hnorm 2
  have hgeom_sum : ∀ N : ℕ, ∑ k ∈ Finset.range N, (1 / 2 : ℝ) ^ k ≤ 2 := by
    intro N
    have hg : Summable (fun k : ℕ ↦ (1 / 2 : ℝ) ^ k) :=
      summable_geometric_of_lt_one (by positivity) (by norm_num)
    calc ∑ k ∈ Finset.range N, (1 / 2 : ℝ) ^ k
        ≤ ∑' k : ℕ, (1 / 2 : ℝ) ^ k := hg.sum_le_tsum (Finset.range N) fun _ _ ↦ by positivity
      _ = 2 := by rw [tsum_geometric_of_lt_one (by positivity) (by norm_num)]; norm_num
  have hinv_sq_sum : ∀ N : ℕ, ∑ k ∈ Finset.range N, (((k + 1 : ℝ))⁻¹) ^ 2 ≤ 2 := by
    intro N
    rcases Nat.eq_zero_or_pos N with rfl | hN
    · simp
    · have hsplit : Finset.range N = insert 0 (Finset.Ico 1 N) := by
        ext k; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]; omega
      rw [hsplit, Finset.sum_insert (by simp)]
      have h0 : (((0 + 1 : ℝ))⁻¹) ^ 2 = 1 := by norm_num
      linarith [h0, sum_Ico_inv_sq_le (a := 1) (b := N) le_rfl]
  refine summable_of_sum_range_le
    (c := 3 * (2 + 2 * (μ.real Set.univ + 1) + 2 + 2 * M + 2 * ∫ ω, gStar ω ∂μ))
    (fun k ↦ div_nonneg (integral_nonneg fun _ ↦ sq_nonneg _) (sq_nonneg _)) fun N ↦ ?_
  have hg_min_sum : ∑ k ∈ Finset.range N,
      (∫ ω, ((gLp k : Ω → ℝ) ω) ^ 2 ∂μ) / (k + 1 : ℝ) ^ 2 ≤ 2 * ∫ ω, gStar ω ∂μ := by
    rcases Nat.eq_zero_or_pos N with rfl | hN
    · rw [Finset.range_zero, Finset.sum_empty]
      exact mul_nonneg zero_le_two (integral_nonneg hgStar_nonneg)
    · obtain ⟨N', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hN.ne'
      have hint_min : ∀ k : ℕ, Integrable
          (fun ω ↦ (((k + 1 : ℝ))⁻¹) ^ 2 * (min (gStar ω) (k : ℝ)) ^ 2) μ := by
        intro k
        refine (hgStar_int.const_mul 2).mono'
          ((((hgStar_int.aestronglyMeasurable.aemeasurable.min
            aemeasurable_const).aestronglyMeasurable).pow 2).const_mul _)
          (Eventually.of_forall fun ω ↦ ?_)
        rw [Real.norm_of_nonneg (by positivity)]
        have hm1 : min (gStar ω) (k : ℝ) ≤ gStar ω := min_le_left _ _
        have hm2 : min (gStar ω) (k : ℝ) ≤ (k : ℝ) := min_le_right _ _
        have hm0 : 0 ≤ min (gStar ω) (k : ℝ) := le_min (hgStar_nonneg ω) (Nat.cast_nonneg k)
        have hinv : (((k + 1 : ℝ))⁻¹) ^ 2 * (k : ℝ) ≤ 1 := by
          have hk1 : (0 : ℝ) < (k + 1 : ℝ) := by positivity
          rw [inv_pow, inv_mul_le_iff₀ (sq_pos_of_pos hk1)]
          nlinarith
        calc (((k + 1 : ℝ))⁻¹) ^ 2 * (min (gStar ω) (k : ℝ)) ^ 2
            = (((k + 1 : ℝ))⁻¹) ^ 2 * (min (gStar ω) (k : ℝ) * min (gStar ω) (k : ℝ)) := by ring
          _ ≤ (((k + 1 : ℝ))⁻¹) ^ 2 * ((k : ℝ) * gStar ω) := by gcongr
          _ = ((((k + 1 : ℝ))⁻¹) ^ 2 * (k : ℝ)) * gStar ω := by ring
          _ ≤ 1 * gStar ω := by gcongr; exact hgStar_nonneg ω
          _ ≤ 2 * gStar ω := by linarith [hgStar_nonneg ω]
      have hterm_le : ∀ k : ℕ, (∫ ω, ((gLp k : Ω → ℝ) ω) ^ 2 ∂μ) / (k + 1 : ℝ) ^ 2 ≤
          ∫ ω, (((k + 1 : ℝ))⁻¹) ^ 2 * (min (gStar ω) (k : ℝ)) ^ 2 ∂μ := by
        intro k
        rw [div_eq_inv_mul, ← inv_pow, ← integral_const_mul]
        refine integral_mono_ae (((Lp.memLp (gLp k)).integrable_sq).const_mul _) (hint_min k) ?_
        filter_upwards [hg_bdd k, hgLp_le_gStar] with ω hb1 hb2
        have hmin : |(gLp k : Ω → ℝ) ω| ≤ min (gStar ω) (k : ℝ) := le_min (hb2 k) hb1
        have hsq : ((gLp k : Ω → ℝ) ω) ^ 2 ≤ (min (gStar ω) (k : ℝ)) ^ 2 := by
          simpa [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) hmin 2
        exact mul_le_mul_of_nonneg_left hsq (sq_nonneg _)
      have hint_sum_min : Integrable (fun ω ↦ ∑ k ∈ Finset.range (N' + 1),
          (((k + 1 : ℝ))⁻¹) ^ 2 * (min (gStar ω) (k : ℝ)) ^ 2) μ := by
        convert integrable_finsetSum' (Finset.range (N' + 1)) (fun k _ ↦ hint_min k) using 1
        ext ω; simp
      calc ∑ k ∈ Finset.range (N' + 1),
            (∫ ω, ((gLp k : Ω → ℝ) ω) ^ 2 ∂μ) / (k + 1 : ℝ) ^ 2
          ≤ ∑ k ∈ Finset.range (N' + 1),
              ∫ ω, (((k + 1 : ℝ))⁻¹) ^ 2 * (min (gStar ω) (k : ℝ)) ^ 2 ∂μ :=
            Finset.sum_le_sum fun k _ ↦ hterm_le k
        _ = ∫ ω, ∑ k ∈ Finset.range (N' + 1),
              (((k + 1 : ℝ))⁻¹) ^ 2 * (min (gStar ω) (k : ℝ)) ^ 2 ∂μ :=
            (integral_finsetSum (Finset.range (N' + 1)) fun k _ ↦ hint_min k).symm
        _ ≤ ∫ ω, 2 * gStar ω ∂μ :=
            integral_mono hint_sum_min (hgStar_int.const_mul 2)
              fun ω ↦ sum_range_sq_min_div_le N' (hgStar_nonneg ω)
        _ = 2 * ∫ ω, gStar ω ∂μ := integral_const_mul _ _
  have hF_double_sum : ∑ k ∈ Finset.range N,
      (∑ s ∈ Finset.Ico 1 k, (2 * (s : ℝ) + 1) * F s) / (k + 1 : ℝ) ^ 2 ≤ 2 * M := by
    have hcomm : ∑ k ∈ Finset.range N,
        (∑ s ∈ Finset.Ico 1 k, (2 * (s : ℝ) + 1) * F s) / (k + 1 : ℝ) ^ 2 =
        ∑ s ∈ Finset.Ico 1 N, (2 * (s : ℝ) + 1) * F s *
          ∑ k ∈ Finset.Ico (s + 1) N, (((k + 1 : ℝ))⁻¹) ^ 2 := by
      have houter : ∑ s ∈ Finset.range N, ∑ k ∈ Finset.range N,
          (if s ∈ Finset.Ico 1 k then
            (((k + 1 : ℝ))⁻¹) ^ 2 * ((2 * (s : ℝ) + 1) * F s) else 0) =
          ∑ s ∈ Finset.Ico 1 N, ∑ k ∈ Finset.Ico (s + 1) N,
            (((k + 1 : ℝ))⁻¹) ^ 2 * ((2 * (s : ℝ) + 1) * F s) := by
        have hsub : Finset.Ico 1 N ⊆ Finset.range N := fun s hs ↦
          Finset.mem_range.mpr (Finset.mem_Ico.mp hs).2
        rw [← Finset.sum_subset hsub]
        · refine Finset.sum_congr rfl fun s hs ↦ ?_
          have hsub_k : Finset.Ico (s + 1) N ⊆ Finset.range N := fun k hk ↦
            Finset.mem_range.mpr (Finset.mem_Ico.mp hk).2
          rw [← Finset.sum_subset hsub_k]
          · refine Finset.sum_congr rfl fun k hk ↦ ?_
            have hsk : s ∈ Finset.Ico 1 k := Finset.mem_Ico.mpr
              ⟨(Finset.mem_Ico.mp hs).1, Nat.lt_of_succ_le (Finset.mem_Ico.mp hk).1⟩
            simp [hsk]
          · intro k hk hnot
            have hsk : ¬ s ∈ Finset.Ico 1 k := by
              simp only [Finset.mem_Ico, Finset.mem_range] at hs hk hnot ⊢; omega
            simp [hsk]
        · intro s hs hnot
          refine Finset.sum_eq_zero fun k hk ↦ ?_
          have hsk : ¬ s ∈ Finset.Ico 1 k := by
            simp only [Finset.mem_Ico, Finset.mem_range] at hs hk hnot ⊢; omega
          simp [hsk]
      calc ∑ k ∈ Finset.range N, (∑ s ∈ Finset.Ico 1 k, (2 * (s : ℝ) + 1) * F s) / (k + 1 : ℝ) ^ 2
          = ∑ k ∈ Finset.range N, ∑ s ∈ Finset.Ico 1 k,
              (((k + 1 : ℝ))⁻¹) ^ 2 * ((2 * (s : ℝ) + 1) * F s) := by
            refine Finset.sum_congr rfl fun k _ ↦ ?_
            rw [div_eq_inv_mul, ← inv_pow, Finset.mul_sum]
        _ = ∑ k ∈ Finset.range N, ∑ s ∈ Finset.range N,
              (if s ∈ Finset.Ico 1 k then
                (((k + 1 : ℝ))⁻¹) ^ 2 * ((2 * (s : ℝ) + 1) * F s) else 0) := by
            refine Finset.sum_congr rfl fun k hk ↦ ?_
            have hsub : Finset.Ico 1 k ⊆ Finset.range N := fun s hs ↦
              Finset.mem_range.mpr (lt_trans (Finset.mem_Ico.mp hs).2 (Finset.mem_range.mp hk))
            rw [← Finset.sum_subset hsub]
            · refine Finset.sum_congr rfl fun s hs ↦ by simp [hs]
            · intro s _ hnot; simp [hnot]
        _ = ∑ s ∈ Finset.range N, ∑ k ∈ Finset.range N,
              (if s ∈ Finset.Ico 1 k then
                (((k + 1 : ℝ))⁻¹) ^ 2 * ((2 * (s : ℝ) + 1) * F s) else 0) :=
            Finset.sum_comm
        _ = ∑ s ∈ Finset.Ico 1 N, ∑ k ∈ Finset.Ico (s + 1) N,
              (((k + 1 : ℝ))⁻¹) ^ 2 * ((2 * (s : ℝ) + 1) * F s) := houter
        _ = ∑ s ∈ Finset.Ico 1 N, (2 * (s : ℝ) + 1) * F s *
              ∑ k ∈ Finset.Ico (s + 1) N, (((k + 1 : ℝ))⁻¹) ^ 2 := by
            refine Finset.sum_congr rfl fun s _ ↦ ?_
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun k _ ↦ by ring
    rw [hcomm]
    calc ∑ s ∈ Finset.Ico 1 N, (2 * (s : ℝ) + 1) * F s *
            ∑ k ∈ Finset.Ico (s + 1) N, (((k + 1 : ℝ))⁻¹) ^ 2
        ≤ ∑ s ∈ Finset.Ico 1 N, (2 * (s : ℝ) + 1) * F s * ((s + 1 : ℕ) : ℝ)⁻¹ := by
          refine Finset.sum_le_sum fun s _ ↦ ?_
          exact mul_le_mul_of_nonneg_left (sum_Ico_inv_sq_le (Nat.succ_pos s))
            (mul_nonneg (by positivity) (hF_nonneg s))
      _ ≤ ∑ s ∈ Finset.Ico 1 N, 2 * F s := by
          refine Finset.sum_le_sum fun s _ ↦ ?_
          have hs1 : (0 : ℝ) < ((s + 1 : ℕ) : ℝ) := by positivity
          have hrat : (2 * (s : ℝ) + 1) * ((s + 1 : ℕ) : ℝ)⁻¹ ≤ 2 := by
            rw [mul_inv_le_iff₀ hs1]; push_cast; linarith
          calc (2 * (s : ℝ) + 1) * F s * ((s + 1 : ℕ) : ℝ)⁻¹
              = ((2 * (s : ℝ) + 1) * ((s + 1 : ℕ) : ℝ)⁻¹) * F s := by ring
            _ ≤ 2 * F s := mul_le_mul_of_nonneg_right hrat (hF_nonneg s)
      _ = 2 * ∑ s ∈ Finset.Ico 1 N, F s := (Finset.mul_sum _ _ _).symm
      _ ≤ 2 * M := mul_le_mul_of_nonneg_left (hF_sum N) zero_le_two
  have hk1_ge1 : ∀ k : ℕ, (1 : ℝ) ≤ (k + 1 : ℝ) ^ 2 := fun k ↦ by
    have : (1 : ℝ) ≤ (k + 1 : ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) k]
    nlinarith
  have hterm_comb : ∀ k : ℕ, (3 * (∫ ω, (e3 k ω) ^ 2 ∂μ +
      ∫ ω, (trunc k (f' (φ (ψ k)) ω)) ^ 2 ∂μ +
      ∫ ω, ((gLp k : Ω → ℝ) ω) ^ 2 ∂μ)) / (k + 1 : ℝ) ^ 2 ≤
      3 * ((1 / 2 : ℝ) ^ k + (μ.real Set.univ + 1) * (((k + 1 : ℝ))⁻¹) ^ 2 + (1 / 2 : ℝ) ^ k +
        (∑ s ∈ Finset.Ico 1 k, (2 * (s : ℝ) + 1) * F s) / (k + 1 : ℝ) ^ 2 +
        (∫ ω, ((gLp k : Ω → ℝ) ω) ^ 2 ∂μ) / (k + 1 : ℝ) ^ 2) := by
    intro k
    have h1 : (∫ ω, (e3 k ω) ^ 2 ∂μ) / (k + 1 : ℝ) ^ 2 ≤ (1 / 2 : ℝ) ^ k := by
      have hpow_le1 : ((1 / 2 : ℝ) ^ k) ^ 2 ≤ (1 / 2 : ℝ) ^ k := by
        have h0 : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ k := by positivity
        have h1' : (1 / 2 : ℝ) ^ k ≤ 1 := pow_le_one₀ (by positivity) (by norm_num)
        nlinarith
      calc (∫ ω, (e3 k ω) ^ 2 ∂μ) / (k + 1 : ℝ) ^ 2
          ≤ (∫ ω, (e3 k ω) ^ 2 ∂μ) / 1 := by gcongr; exact hk1_ge1 k
        _ ≤ (1 / 2 : ℝ) ^ k := by linarith [he3_sq k]
    have h2 : ((k : ℝ) ^ 2 * (1 / 2 : ℝ) ^ k) / (k + 1 : ℝ) ^ 2 ≤ (1 / 2 : ℝ) ^ k := by
      have hk_le1 : (k : ℝ) ^ 2 ≤ (k + 1 : ℝ) ^ 2 := by
        have : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
        nlinarith
      rw [div_le_iff₀ (by positivity)]
      have hpow0 : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ k := by positivity
      nlinarith
    have h3 : (∫ ω, (trunc k (f' (φ (ψ k)) ω)) ^ 2 ∂μ) / (k + 1 : ℝ) ^ 2 ≤
        (μ.real Set.univ + 1) * (((k + 1 : ℝ))⁻¹) ^ 2 + (1 / 2 : ℝ) ^ k +
          (∑ s ∈ Finset.Ico 1 k, (2 * (s : ℝ) + 1) * F s) / (k + 1 : ℝ) ^ 2 := by
      calc (∫ ω, (trunc k (f' (φ (ψ k)) ω)) ^ 2 ∂μ) / (k + 1 : ℝ) ^ 2
          ≤ ((μ.real Set.univ + 1) + (k : ℝ) ^ 2 * (1 / 2 : ℝ) ^ k +
              ∑ s ∈ Finset.Ico 1 k, (2 * (s : ℝ) + 1) * F s) / (k + 1 : ℝ) ^ 2 := by
            gcongr; exact htrunc_sq k
        _ = (μ.real Set.univ + 1) * (((k + 1 : ℝ))⁻¹) ^ 2 +
              ((k : ℝ) ^ 2 * (1 / 2 : ℝ) ^ k) / (k + 1 : ℝ) ^ 2 +
              (∑ s ∈ Finset.Ico 1 k, (2 * (s : ℝ) + 1) * F s) / (k + 1 : ℝ) ^ 2 := by
            simp only [div_eq_mul_inv, inv_pow, add_mul]
        _ ≤ (μ.real Set.univ + 1) * (((k + 1 : ℝ))⁻¹) ^ 2 + (1 / 2 : ℝ) ^ k +
              (∑ s ∈ Finset.Ico 1 k, (2 * (s : ℝ) + 1) * F s) / (k + 1 : ℝ) ^ 2 := by
            gcongr
    calc (3 * (∫ ω, (e3 k ω) ^ 2 ∂μ + ∫ ω, (trunc k (f' (φ (ψ k)) ω)) ^ 2 ∂μ +
          ∫ ω, ((gLp k : Ω → ℝ) ω) ^ 2 ∂μ)) / (k + 1 : ℝ) ^ 2
        = 3 * ((∫ ω, (e3 k ω) ^ 2 ∂μ) / (k + 1 : ℝ) ^ 2 +
            (∫ ω, (trunc k (f' (φ (ψ k)) ω)) ^ 2 ∂μ) / (k + 1 : ℝ) ^ 2 +
            (∫ ω, ((gLp k : Ω → ℝ) ω) ^ 2 ∂μ) / (k + 1 : ℝ) ^ 2) := by
          simp only [mul_div_assoc, add_div]
      _ ≤ 3 * ((1 / 2 : ℝ) ^ k + (μ.real Set.univ + 1) * (((k + 1 : ℝ))⁻¹) ^ 2 +
            (1 / 2 : ℝ) ^ k +
            (∑ s ∈ Finset.Ico 1 k, (2 * (s : ℝ) + 1) * F s) / (k + 1 : ℝ) ^ 2 +
            (∫ ω, ((gLp k : Ω → ℝ) ω) ^ 2 ∂μ) / (k + 1 : ℝ) ^ 2) := by
          linarith
  have hpt_sq : ∀ k ω, (sf (ψ k) k ω) ^ 2 ≤ 3 * ((e3 k ω) ^ 2 +
      (trunc k (f' (φ (ψ k)) ω)) ^ 2 + ((gLp k : Ω → ℝ) ω) ^ 2) := by
    intro k ω
    have hdecomp : sf (ψ k) k ω = (-e3 k ω) + trunc k (f' (φ (ψ k)) ω) + (-(gLp k : Ω → ℝ) ω) := by
      dsimp only [e3]; ring
    rw [hdecomp]
    nlinarith [sq_nonneg (-e3 k ω - trunc k (f' (φ (ψ k)) ω)),
      sq_nonneg (trunc k (f' (φ (ψ k)) ω) - (-(gLp k : Ω → ℝ) ω)),
      sq_nonneg ((-(gLp k : Ω → ℝ) ω) - (-e3 k ω))]
  calc ∑ k ∈ Finset.range N, (∫ ω, (sf (ψ k) k ω) ^ 2 ∂μ) / (k + 1 : ℝ) ^ 2
      ≤ ∑ k ∈ Finset.range N, (3 * (∫ ω, (e3 k ω) ^ 2 ∂μ +
          ∫ ω, (trunc k (f' (φ (ψ k)) ω)) ^ 2 ∂μ +
          ∫ ω, ((gLp k : Ω → ℝ) ω) ^ 2 ∂μ)) / (k + 1 : ℝ) ^ 2 := by
        refine Finset.sum_le_sum fun k _ ↦ ?_
        gcongr
        have hint_rhs : Integrable (fun ω ↦ 3 * ((e3 k ω) ^ 2 +
            (trunc k (f' (φ (ψ k)) ω)) ^ 2 + ((gLp k : Ω → ℝ) ω) ^ 2)) μ :=
          (((he3_mem k).integrable_sq.add (memLp_trunc μ k (hf'_meas _)).integrable_sq).add
            (Lp.memLp (gLp k)).integrable_sq).const_mul 3
        calc ∫ ω, (sf (ψ k) k ω) ^ 2 ∂μ
            ≤ ∫ ω, 3 * ((e3 k ω) ^ 2 + (trunc k (f' (φ (ψ k)) ω)) ^ 2 +
                ((gLp k : Ω → ℝ) ω) ^ 2) ∂μ :=
              integral_mono (hsf_mem (ψ k) k (hk_le k)).integrable_sq hint_rhs (hpt_sq k)
          _ = 3 * (∫ ω, (e3 k ω) ^ 2 ∂μ + ∫ ω, (trunc k (f' (φ (ψ k)) ω)) ^ 2 ∂μ +
                ∫ ω, ((gLp k : Ω → ℝ) ω) ^ 2 ∂μ) := by
              have h_e3_int : Integrable (fun ω ↦ (e3 k ω) ^ 2) μ := (he3_mem k).integrable_sq
              have h_tr_int : Integrable (fun ω ↦ (trunc k (f' (φ (ψ k)) ω)) ^ 2) μ :=
                (memLp_trunc μ k (hf'_meas _)).integrable_sq
              have h_gl_int : Integrable (fun ω ↦ ((gLp k : Ω → ℝ) ω) ^ 2) μ :=
                (Lp.memLp (gLp k)).integrable_sq
              rw [integral_const_mul,
                integral_add (f := fun ω ↦ (e3 k ω) ^ 2 + (trunc k (f' (φ (ψ k)) ω)) ^ 2)
                  (g := fun ω ↦ ((gLp k : Ω → ℝ) ω) ^ 2) (h_e3_int.add h_tr_int) h_gl_int,
                integral_add (f := fun ω ↦ (e3 k ω) ^ 2)
                  (g := fun ω ↦ (trunc k (f' (φ (ψ k)) ω)) ^ 2) h_e3_int h_tr_int]
    _ ≤ 3 * ((∑ k ∈ Finset.range N, (1 / 2 : ℝ) ^ k) +
          (μ.real Set.univ + 1) * (∑ k ∈ Finset.range N, (((k + 1 : ℝ))⁻¹) ^ 2) +
          (∑ k ∈ Finset.range N, (1 / 2 : ℝ) ^ k) +
          (∑ k ∈ Finset.range N,
            (∑ s ∈ Finset.Ico 1 k, (2 * (s : ℝ) + 1) * F s) / (k + 1 : ℝ) ^ 2) +
          (∑ k ∈ Finset.range N, (∫ ω, ((gLp k : Ω → ℝ) ω) ^ 2 ∂μ) / (k + 1 : ℝ) ^ 2)) := by
        calc ∑ k ∈ Finset.range N, (3 * (∫ ω, (e3 k ω) ^ 2 ∂μ +
              ∫ ω, (trunc k (f' (φ (ψ k)) ω)) ^ 2 ∂μ +
              ∫ ω, ((gLp k : Ω → ℝ) ω) ^ 2 ∂μ)) / (k + 1 : ℝ) ^ 2
            ≤ ∑ k ∈ Finset.range N, 3 * ((1 / 2 : ℝ) ^ k +
                (μ.real Set.univ + 1) * (((k + 1 : ℝ))⁻¹) ^ 2 + (1 / 2 : ℝ) ^ k +
                (∑ s ∈ Finset.Ico 1 k, (2 * (s : ℝ) + 1) * F s) / (k + 1 : ℝ) ^ 2 +
                (∫ ω, ((gLp k : Ω → ℝ) ω) ^ 2 ∂μ) / (k + 1 : ℝ) ^ 2) :=
              Finset.sum_le_sum fun k _ ↦ hterm_comb k
          _ = _ := by simp only [← Finset.mul_sum, Finset.sum_add_distrib]
    _ ≤ 3 * (2 + 2 * (μ.real Set.univ + 1) + 2 + 2 * M + 2 * ∫ ω, gStar ω ∂μ) := by
        have hmul : (μ.real Set.univ + 1) * ∑ k ∈ Finset.range N, (((k + 1 : ℝ))⁻¹) ^ 2 ≤
            2 * (μ.real Set.univ + 1) := by
          have := mul_le_mul_of_nonneg_left (hinv_sq_sum N)
            (by positivity : 0 ≤ μ.real Set.univ + 1)
          linarith
        linarith [hgeom_sum N, hmul, hF_double_sum, hg_min_sum]

private lemma ae_tendsto_cesaro_trunc_tail
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsFiniteMeasure μ]
    {f' : ℕ → Ω → ℝ} {φ ψ : ℕ → ℕ} (hk_le : ∀ k, k ≤ ψ k)
    {F : ℕ → ℝ} (hF_summable : Summable F)
    (htail_meas : ∀ k s : ℕ, s ≤ k → μ.real {ω | (s : ℝ) < |f' (φ k) ω|} ≤ F s + (1 / 2 : ℝ) ^ k) :
    ∀ᵐ ω ∂μ, Tendsto (fun N : ℕ ↦ ((N + 1 : ℝ))⁻¹ *
      ∑ k ∈ Finset.range (N + 1), (f' (φ (ψ k)) ω - trunc k (f' (φ (ψ k)) ω))) atTop (𝓝 0) := by
  have hpow_le : ∀ k : ℕ, (1 / 2 : ℝ) ^ (ψ k) ≤ (1 / 2 : ℝ) ^ k := fun k ↦
    pow_le_pow_of_le_one (by positivity) (by norm_num) (hk_le k)
  let A : ℕ → Set Ω := fun k ↦ {ω | (k : ℝ) < |f' (φ (ψ k)) ω|}
  have hA_sum : ∑' k : ℕ, μ (A k) ≠ ∞ := by
    have hA_le : ∀ k : ℕ, μ (A k) ≤ ENNReal.ofReal (F k + (1 / 2 : ℝ) ^ k) := by
      intro k
      rw [← ENNReal.ofReal_toReal (measure_ne_top μ (A k)), ← measureReal_def]
      exact ENNReal.ofReal_le_ofReal
        (le_trans (htail_meas (ψ k) k (hk_le k)) (add_le_add_right (hpow_le k) _))
    have hsum_rhs : Summable (fun k : ℕ ↦ F k + (1 / 2 : ℝ) ^ k) :=
      hF_summable.add (summable_geometric_of_lt_one (by positivity) (by norm_num))
    exact ne_top_of_le_ne_top hsum_rhs.tsum_ofReal_ne_top (tsum_le_tsum hA_le)
  filter_upwards [ae_eventually_notMem hA_sum] with ω hω
  refine tendsto_cesaro_of_tendsto (tendsto_const_nhds.congr' ?_)
  filter_upwards [hω] with k hk
  simp only [A, Set.mem_ofPred_eq, not_lt] at hk
  rw [trunc_eq_of_abs_le hk, sub_self]

private lemma ae_tendsto_cesaro_trunc_limit
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {gLp : ℕ → Lp ℝ 2 μ} {g : Ω → ℝ}
    (hg_tendsto : ∀ᵐ ω ∂μ, Tendsto (fun s ↦ (gLp s : Ω → ℝ) ω) atTop (𝓝 (g ω))) :
    ∀ᵐ ω ∂μ, Tendsto (fun N : ℕ ↦ ((N + 1 : ℝ))⁻¹ *
      ∑ k ∈ Finset.range (N + 1), ((gLp k : Ω → ℝ) ω - g ω)) atTop (𝓝 0) := by
  filter_upwards [hg_tendsto] with ω hω
  refine tendsto_cesaro_of_tendsto ?_
  simpa using hω.sub_const (g ω)

private lemma integral_abs_trunc_sub_simple_le
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsFiniteMeasure μ]
    {f' : ℕ → Ω → ℝ} (hf'_meas : ∀ n, Measurable (f' n))
    {φ ψ : ℕ → ℕ} (hk_le : ∀ k, k ≤ ψ k)
    {gLp : ℕ → Lp ℝ 2 μ} {sf : ℕ → ℕ → Ω → ℝ}
    (hsf_mem : ∀ k s : ℕ, s ≤ k → MemLp (sf k s) 2 μ)
    (hsf_approx : ∀ k s : ℕ, s ≤ k →
      eLpNorm (fun ω ↦ trunc s (f' (φ k) ω) - (gLp s : Ω → ℝ) ω - sf k s ω) 2 μ ≤
        ENNReal.ofReal ((1 / 2 : ℝ) ^ k)) (k : ℕ) :
    ∫ ω, |trunc k (f' (φ (ψ k)) ω) - (gLp k : Ω → ℝ) ω - sf (ψ k) k ω| ∂μ ≤
      Real.sqrt (μ.real Set.univ) * (1 / 2 : ℝ) ^ k := by
  have hpow_le : (1 / 2 : ℝ) ^ (ψ k) ≤ (1 / 2 : ℝ) ^ k :=
    pow_le_pow_of_le_one (by positivity) (by norm_num) (hk_le k)
  have hmem : MemLp (fun ω ↦ trunc k (f' (φ (ψ k)) ω) - (gLp k : Ω → ℝ) ω - sf (ψ k) k ω) 2 μ :=
    ((memLp_trunc μ k (hf'_meas (φ (ψ k)))).sub (Lp.memLp (gLp k))).sub
      (hsf_mem (ψ k) k (hk_le k))
  exact integral_abs_le_sqrt_mul_of_eLpNorm_two_le μ hmem (by positivity)
    (le_trans (hsf_approx (ψ k) k (hk_le k)) (ENNReal.ofReal_le_ofReal hpow_le))

private lemma ae_tendsto_cesaro_simple_approx_err
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsFiniteMeasure μ]
    {f' : ℕ → Ω → ℝ} (hf'_meas : ∀ n, Measurable (f' n))
    {φ ψ : ℕ → ℕ} (hk_le : ∀ k, k ≤ ψ k)
    {gLp : ℕ → Lp ℝ 2 μ} {sf : ℕ → ℕ → Ω → ℝ}
    (hsf_mem : ∀ k s : ℕ, s ≤ k → MemLp (sf k s) 2 μ)
    (hsf_approx : ∀ k s : ℕ, s ≤ k →
      eLpNorm (fun ω ↦ trunc s (f' (φ k) ω) - (gLp s : Ω → ℝ) ω - sf k s ω) 2 μ ≤
        ENNReal.ofReal ((1 / 2 : ℝ) ^ k)) :
    ∀ᵐ ω ∂μ, Tendsto (fun N : ℕ ↦ ((N + 1 : ℝ))⁻¹ *
      ∑ k ∈ Finset.range (N + 1),
        (trunc k (f' (φ (ψ k)) ω) - (gLp k : Ω → ℝ) ω - sf (ψ k) k ω)) atTop (𝓝 0) := by
  have he3_mem : ∀ k, MemLp
      (fun ω ↦ trunc k (f' (φ (ψ k)) ω) - (gLp k : Ω → ℝ) ω - sf (ψ k) k ω) 2 μ := fun k ↦
    ((memLp_trunc μ k (hf'_meas (φ (ψ k)))).sub (Lp.memLp (gLp k))).sub
      (hsf_mem (ψ k) k (hk_le k))
  have hsum3 : Summable (fun k : ℕ ↦
      ∫ ω, |trunc k (f' (φ (ψ k)) ω) - (gLp k : Ω → ℝ) ω - sf (ψ k) k ω| ∂μ) :=
    Summable.of_nonneg_of_le (fun _ ↦ integral_nonneg fun _ ↦ abs_nonneg _)
      (integral_abs_trunc_sub_simple_le μ hf'_meas hk_le hsf_mem hsf_approx)
      ((summable_geometric_of_lt_one (by positivity) (by norm_num)).mul_left _)
  have h0 := ae_tendsto_zero_of_summable_integral_abs
    (u := fun k ω ↦ trunc k (f' (φ (ψ k)) ω) - (gLp k : Ω → ℝ) ω - sf (ψ k) k ω)
    (fun k ↦ (he3_mem k).aestronglyMeasurable)
    (fun k ↦ memLp_one_iff_integrable.mp ((he3_mem k).mono_exponent one_le_two)) hsum3
  filter_upwards [h0] with ω hω
  exact tendsto_cesaro_of_tendsto hω

private lemma integral_abs_condExp_simple_le
    {Ω : Type*} [mΩ : MeasurableSpace Ω] (μ : Measure Ω) [IsFiniteMeasure μ]
    {f' : ℕ → Ω → ℝ} (hf'_meas : ∀ n, Measurable (f' n))
    {φ ψ : ℕ → ℕ} (hk_le : ∀ k, k ≤ ψ k)
    {gLp : ℕ → Lp ℝ 2 μ} {𝒢 : Filtration ℕ mΩ} {sf : ℕ → ℕ → Ω → ℝ}
    (hsf_mem : ∀ k s : ℕ, s ≤ k → MemLp (sf k s) 2 μ)
    (hce_bound : ∀ k s : ℕ, s ≤ k →
      ∫ ω, |μ[fun ω' ↦ trunc s (f' (φ k) ω') - (gLp s : Ω → ℝ) ω' | 𝒢 k] ω| ∂μ ≤
        (1 / 2 : ℝ) ^ k)
    (hsf_approx : ∀ k s : ℕ, s ≤ k →
      eLpNorm (fun ω ↦ trunc s (f' (φ k) ω) - (gLp s : Ω → ℝ) ω - sf k s ω) 2 μ ≤
        ENNReal.ofReal ((1 / 2 : ℝ) ^ k)) (k : ℕ) :
    ∫ ω, |μ[sf (ψ k) k | 𝒢 (ψ k)] ω| ∂μ ≤
      (Real.sqrt (μ.real Set.univ) + 1) * (1 / 2 : ℝ) ^ k := by
  have hpow_le : (1 / 2 : ℝ) ^ (ψ k) ≤ (1 / 2 : ℝ) ^ k :=
    pow_le_pow_of_le_one (by positivity) (by norm_num) (hk_le k)
  let diff : Ω → ℝ := fun ω ↦ trunc k (f' (φ (ψ k)) ω) - (gLp k : Ω → ℝ) ω
  have hdiff_int : Integrable diff μ :=
    memLp_one_iff_integrable.mp (((memLp_trunc μ k (hf'_meas _)).sub
      (Lp.memLp (gLp k))).mono_exponent one_le_two)
  have hsf_int : Integrable (sf (ψ k) k) μ :=
    memLp_one_iff_integrable.mp ((hsf_mem (ψ k) k (hk_le k)).mono_exponent one_le_two)
  have hce_sub := condExp_sub hsf_int hdiff_int (𝒢 (ψ k))
  have hpt : (fun ω ↦ |μ[sf (ψ k) k | 𝒢 (ψ k)] ω|) ≤ᵐ[μ]
      fun ω ↦ |μ[sf (ψ k) k - diff | 𝒢 (ψ k)] ω| + |μ[diff | 𝒢 (ψ k)] ω| := by
    filter_upwards [hce_sub] with ω hω
    have h1 : μ[sf (ψ k) k | 𝒢 (ψ k)] ω =
        μ[sf (ψ k) k - diff | 𝒢 (ψ k)] ω + μ[diff | 𝒢 (ψ k)] ω := by
      have := hω; rw [Pi.sub_apply] at this; linarith
    rw [h1]; exact abs_add_le _ _
  have h1 : ∫ ω, |μ[sf (ψ k) k - diff | 𝒢 (ψ k)] ω| ∂μ ≤
      Real.sqrt (μ.real Set.univ) * (1 / 2 : ℝ) ^ k := by
    calc ∫ ω, |μ[sf (ψ k) k - diff | 𝒢 (ψ k)] ω| ∂μ
        ≤ ∫ ω, |sf (ψ k) k ω - diff ω| ∂μ := by
          simpa [Real.norm_eq_abs] using integral_norm_condExp_le (sf (ψ k) k - diff)
      _ = ∫ ω, |diff ω - sf (ψ k) k ω| ∂μ :=
          integral_congr_ae (Eventually.of_forall fun _ ↦ abs_sub_comm _ _)
      _ ≤ Real.sqrt (μ.real Set.univ) * (1 / 2 : ℝ) ^ k :=
          integral_abs_trunc_sub_simple_le μ hf'_meas hk_le hsf_mem hsf_approx k
  have h2 : ∫ ω, |μ[diff | 𝒢 (ψ k)] ω| ∂μ ≤ (1 / 2 : ℝ) ^ k :=
    le_trans (hce_bound (ψ k) k (hk_le k)) hpow_le
  calc ∫ ω, |μ[sf (ψ k) k | 𝒢 (ψ k)] ω| ∂μ
      ≤ ∫ ω, (|μ[sf (ψ k) k - diff | 𝒢 (ψ k)] ω| + |μ[diff | 𝒢 (ψ k)] ω|) ∂μ :=
        integral_mono_ae integrable_condExp.abs
          (integrable_condExp.abs.add integrable_condExp.abs) hpt
    _ = ∫ ω, |μ[sf (ψ k) k - diff | 𝒢 (ψ k)] ω| ∂μ + ∫ ω, |μ[diff | 𝒢 (ψ k)] ω| ∂μ :=
        integral_add (f := fun ω ↦ |μ[sf (ψ k) k - diff | 𝒢 (ψ k)] ω|)
          (g := fun ω ↦ |μ[diff | 𝒢 (ψ k)] ω|)
          integrable_condExp.abs integrable_condExp.abs
    _ ≤ Real.sqrt (μ.real Set.univ) * (1 / 2 : ℝ) ^ k + (1 / 2 : ℝ) ^ k := add_le_add h1 h2
    _ = (Real.sqrt (μ.real Set.univ) + 1) * (1 / 2 : ℝ) ^ k := by ring

private lemma ae_tendsto_cesaro_condExp_simple
    {Ω : Type*} [mΩ : MeasurableSpace Ω] (μ : Measure Ω) [IsFiniteMeasure μ]
    {f' : ℕ → Ω → ℝ} (hf'_meas : ∀ n, Measurable (f' n))
    {φ ψ : ℕ → ℕ} (hk_le : ∀ k, k ≤ ψ k)
    {gLp : ℕ → Lp ℝ 2 μ} {𝒢 : Filtration ℕ mΩ} {sf : ℕ → ℕ → Ω → ℝ}
    (hsf_mem : ∀ k s : ℕ, s ≤ k → MemLp (sf k s) 2 μ)
    (hce_bound : ∀ k s : ℕ, s ≤ k →
      ∫ ω, |μ[fun ω' ↦ trunc s (f' (φ k) ω') - (gLp s : Ω → ℝ) ω' | 𝒢 k] ω| ∂μ ≤
        (1 / 2 : ℝ) ^ k)
    (hsf_approx : ∀ k s : ℕ, s ≤ k →
      eLpNorm (fun ω ↦ trunc s (f' (φ k) ω) - (gLp s : Ω → ℝ) ω - sf k s ω) 2 μ ≤
        ENNReal.ofReal ((1 / 2 : ℝ) ^ k)) :
    ∀ᵐ ω ∂μ, Tendsto (fun N : ℕ ↦ ((N + 1 : ℝ))⁻¹ *
      ∑ k ∈ Finset.range (N + 1), μ[sf (ψ k) k | 𝒢 (ψ k)] ω) atTop (𝓝 0) := by
  have hsum4 : Summable (fun k : ℕ ↦ ∫ ω, |μ[sf (ψ k) k | 𝒢 (ψ k)] ω| ∂μ) :=
    Summable.of_nonneg_of_le (fun _ ↦ integral_nonneg fun _ ↦ abs_nonneg _)
      (integral_abs_condExp_simple_le μ hf'_meas hk_le hsf_mem hce_bound hsf_approx)
      ((summable_geometric_of_lt_one (by positivity) (by norm_num)).mul_left _)
  have h0 := ae_tendsto_zero_of_summable_integral_abs
    (u := fun k ω ↦ μ[sf (ψ k) k | 𝒢 (ψ k)] ω)
    (fun k ↦ ((stronglyMeasurable_condExp (f := sf (ψ k) k) (m := 𝒢 (ψ k))).mono
      (𝒢.le (ψ k))).aestronglyMeasurable)
    (fun _ ↦ integrable_condExp) hsum4
  filter_upwards [h0] with ω hω
  exact tendsto_cesaro_of_tendsto hω

/-- **Komlós' $L^1(\mu)$ Cesàro almost-everywhere subsequence theorem**: on a finite measure space,
every $L^1(\mu)$-bounded sequence $(f_n)_{n \in \mathbb{N}}$ of integrable real-valued functions
admits an integrable limit $g \colon \Omega \to \mathbb{R}$ and a strictly increasing index
sequence $\varphi \colon \mathbb{N} \to \mathbb{N}$ such that for every strictly increasing
subsequence $\psi \colon \mathbb{N} \to \mathbb{N}$, the Cesàro averages
$(N + 1)^{-1} \sum_{k=0}^N f_{\varphi(\psi(k))}(\omega)$ converge to $g(\omega)$ for
$\mu$-almost every $\omega \in \Omega$. -/
theorem exists_subseq_cesaro_tendsto_ae
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsFiniteMeasure μ]
    {f : ℕ → Ω → ℝ} (hf : ∀ n, Integrable (f n) μ)
    {M : ℝ} (hM : ∀ n, ∫ ω, |f n ω| ∂μ ≤ M) :
    ∃ (g : Ω → ℝ) (φ : ℕ → ℕ), Integrable g μ ∧ StrictMono φ ∧
      ∀ ψ : ℕ → ℕ, StrictMono ψ → ∀ᵐ ω ∂μ,
        Tendsto (fun N : ℕ ↦ ((N + 1 : ℝ))⁻¹ * ∑ k ∈ Finset.range (N + 1), f (φ (ψ k)) ω)
          atTop (𝓝 (g ω)) := by
  let f' : ℕ → Ω → ℝ := fun n ↦ (hf n).aestronglyMeasurable.mk (f n)
  have hf'_meas : ∀ n, Measurable (f' n) := fun n ↦ (hf n).aestronglyMeasurable.measurable_mk
  have hf'_ae : ∀ n, f' n =ᵐ[μ] f n := fun n ↦ (hf n).aestronglyMeasurable.ae_eq_mk.symm
  have hf'_int : ∀ n, Integrable (f' n) μ := fun n ↦ (hf n).congr (hf'_ae n).symm
  have hf'_bound : ∀ n, ∫ ω, |f' n ω| ∂μ ≤ M := by
    intro n
    rw [integral_congr_ae ((hf'_ae n).mono fun ω hω ↦ by rw [hω])]
    exact hM n
  obtain ⟨φ, gLp, g, gStar, F, 𝒢, sf, hφ, hF_nonneg, hF_sum, hg_int, hgStar_int, hgStar_nonneg,
    hg_bdd, hgLp_le_gStar, hg_tendsto, hsf_meas, hsf_mem, htail_meas, hce_bound, hsf_approx⟩ :=
    exists_approx_filtration_subseq μ hf'_meas hf'_int hf'_bound
  have hM0 : 0 ≤ M := le_trans (integral_nonneg fun _ ↦ abs_nonneg _) (hM 0)
  have hF_summable : Summable F := by
    refine summable_of_sum_range_le (c := F 0 + M) hF_nonneg fun N ↦ ?_
    rcases Nat.eq_zero_or_pos N with rfl | hN
    · simp; linarith [hF_nonneg 0]
    · obtain ⟨N', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hN.ne'
      rw [Finset.sum_range_succ']
      have htail : ∑ k ∈ Finset.range N', F (k + 1) ≤ M := by
        have hsum_eq : ∑ k ∈ Finset.range N', F (k + 1) = ∑ s ∈ Finset.Ico 1 (N' + 1), F s := by
          clear hN htail_meas hce_bound hsf_approx hM0
          induction N' with
          | zero => simp
          | succ n ih =>
            rw [Finset.sum_range_succ, Finset.sum_Ico_succ_top (Nat.le_add_left 1 n), ih]
        rw [hsum_eq]; exact hF_sum (N' + 1)
      linarith
  refine ⟨g, φ, hg_int, hφ, fun ψ hψ ↦ ?_⟩
  have hk_le : ∀ k : ℕ, k ≤ ψ k := hψ.id_le
  let e1 : ℕ → Ω → ℝ := fun k ω ↦ f' (φ (ψ k)) ω - trunc k (f' (φ (ψ k)) ω)
  let e2 : ℕ → Ω → ℝ := fun k ω ↦ (gLp k : Ω → ℝ) ω - g ω
  let e3 : ℕ → Ω → ℝ := fun k ω ↦
    trunc k (f' (φ (ψ k)) ω) - (gLp k : Ω → ℝ) ω - sf (ψ k) k ω
  let e4 : ℕ → Ω → ℝ := fun k ω ↦ μ[sf (ψ k) k | 𝒢 (ψ k)] ω
  let e5 : ℕ → Ω → ℝ := fun k ω ↦ sf (ψ k) k ω - μ[sf (ψ k) k | 𝒢 (ψ k)] ω
  have hae1 : ∀ᵐ ω ∂μ, Tendsto (fun N : ℕ ↦ ((N + 1 : ℝ))⁻¹ *
      ∑ k ∈ Finset.range (N + 1), e1 k ω) atTop (𝓝 0) :=
    ae_tendsto_cesaro_trunc_tail μ hk_le hF_summable htail_meas
  have hae2 : ∀ᵐ ω ∂μ, Tendsto (fun N : ℕ ↦ ((N + 1 : ℝ))⁻¹ *
      ∑ k ∈ Finset.range (N + 1), e2 k ω) atTop (𝓝 0) :=
    ae_tendsto_cesaro_trunc_limit hg_tendsto
  have hae3 : ∀ᵐ ω ∂μ, Tendsto (fun N : ℕ ↦ ((N + 1 : ℝ))⁻¹ *
      ∑ k ∈ Finset.range (N + 1), e3 k ω) atTop (𝓝 0) :=
    ae_tendsto_cesaro_simple_approx_err μ hf'_meas hk_le hsf_mem hsf_approx
  have hae4 : ∀ᵐ ω ∂μ, Tendsto (fun N : ℕ ↦ ((N + 1 : ℝ))⁻¹ *
      ∑ k ∈ Finset.range (N + 1), e4 k ω) atTop (𝓝 0) :=
    ae_tendsto_cesaro_condExp_simple μ hf'_meas hk_le hsf_mem hce_bound hsf_approx
  have hZ_sum : Summable (fun k : ℕ ↦ (∫ ω, (sf (ψ k) k ω) ^ 2 ∂μ) / (k + 1 : ℝ) ^ 2) :=
    summable_sq_approx_div_sq μ hf'_meas hk_le hgStar_int hgStar_nonneg hg_bdd hgLp_le_gStar
      hF_nonneg hF_sum hsf_mem htail_meas hsf_approx
  have hae5 : ∀ᵐ ω ∂μ, Tendsto (fun N : ℕ ↦ ((N + 1 : ℝ))⁻¹ *
      ∑ k ∈ Finset.range (N + 1), e5 k ω) atTop (𝓝 0) :=
    ae_tendsto_cesaro_martingale_diff hψ (fun k ↦ hsf_meas (ψ k) k (hk_le k))
      (fun k ↦ hsf_mem (ψ k) k (hk_le k)) hZ_sum
  filter_upwards [ae_all_iff.mpr hf'_ae, hae1, hae2, hae3, hae4, hae5] with ω hωf h1 h2 h3 h4 h5
  have hsum_id : ∀ N : ℕ, ((N + 1 : ℝ))⁻¹ * ∑ k ∈ Finset.range (N + 1), f (φ (ψ k)) ω =
      (((N + 1 : ℝ))⁻¹ * ∑ k ∈ Finset.range (N + 1), e1 k ω) +
      (((N + 1 : ℝ))⁻¹ * ∑ k ∈ Finset.range (N + 1), e2 k ω) +
      (((N + 1 : ℝ))⁻¹ * ∑ k ∈ Finset.range (N + 1), e3 k ω) +
      (((N + 1 : ℝ))⁻¹ * ∑ k ∈ Finset.range (N + 1), e4 k ω) +
      (((N + 1 : ℝ))⁻¹ * ∑ k ∈ Finset.range (N + 1), e5 k ω) + g ω := by
    intro N
    have hterm : ∀ k : ℕ, f (φ (ψ k)) ω =
        e1 k ω + e2 k ω + e3 k ω + e4 k ω + e5 k ω + g ω := fun k ↦ by
      rw [← hωf (φ (ψ k))]; dsimp only [e1, e2, e3, e4, e5]; ring
    have hsum_g : ∑ _k ∈ Finset.range (N + 1), g ω = (N + 1 : ℝ) * g ω := by simp
    have hN1 : (N + 1 : ℝ) ≠ 0 := by positivity
    simp_rw [hterm, Finset.sum_add_distrib, hsum_g]; field_simp
  have hlim : Tendsto (fun N : ℕ ↦
      (((N + 1 : ℝ))⁻¹ * ∑ k ∈ Finset.range (N + 1), e1 k ω) +
      (((N + 1 : ℝ))⁻¹ * ∑ k ∈ Finset.range (N + 1), e2 k ω) +
      (((N + 1 : ℝ))⁻¹ * ∑ k ∈ Finset.range (N + 1), e3 k ω) +
      (((N + 1 : ℝ))⁻¹ * ∑ k ∈ Finset.range (N + 1), e4 k ω) +
      (((N + 1 : ℝ))⁻¹ * ∑ k ∈ Finset.range (N + 1), e5 k ω) + g ω)
      atTop (𝓝 (0 + 0 + 0 + 0 + 0 + g ω)) :=
    ((((h1.add h2).add h3).add h4).add h5).add_const (g ω)
  simp only [add_zero, zero_add] at hlim
  exact hlim.congr fun N ↦ (hsum_id N).symm

/-- **Komlós' $L^1(\mu)$ Cesàro almost-everywhere subsequence theorem (`eLpNorm` form)**: on a
finite measure space, every sequence $(f_n)_{n \in \mathbb{N}}$ with uniformly bounded $L^1(\mu)$
seminorms $\lVert f_n \rVert_{L^1(\mu)} \le M$ admits an integrable limit $g$ and a strictly
increasing subsequence $\varphi$ whose further subsequences converge Cesàro almost everywhere to
$g$. -/
theorem exists_subseq_cesaro_tendsto_ae_of_eLpNorm_one_le
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsFiniteMeasure μ]
    {f : ℕ → Ω → ℝ} {M : ℝ≥0} (hM : ∀ n, eLpNorm (f n) 1 μ ≤ M) :
    ∃ (g : Ω → ℝ) (φ : ℕ → ℕ), Integrable g μ ∧ StrictMono φ ∧
      ∀ ψ : ℕ → ℕ, StrictMono ψ → ∀ᵐ ω ∂μ,
        Tendsto (fun N : ℕ ↦ ((N + 1 : ℝ))⁻¹ * ∑ k ∈ Finset.range (N + 1), f (φ (ψ k)) ω)
          atTop (𝓝 (g ω)) := by
  have hf : ∀ n, Integrable (f n) μ := fun n ↦
    memLp_one_iff_integrable.mp
      ((memLp_iff_eLpNorm_of_ne_zero one_ne_zero).mpr ((hM n).trans_lt ENNReal.coe_lt_top))
  have hM' : ∀ n, ∫ ω, |f n ω| ∂μ ≤ (M : ℝ) := by
    intro n
    have habs_norm : (fun ω ↦ |f n ω|) = fun ω ↦ ‖f n ω‖ := by
      ext ω; exact (Real.norm_eq_abs _).symm
    rw [habs_norm, integral_norm_eq_lintegral_eNorm (hf n).aestronglyMeasurable,
      ← eLpNorm_one_eq_lintegral_eNorm (hf n).aestronglyMeasurable]
    exact ENNReal.toReal_mono ENNReal.coe_ne_top (hM n)
  exact exists_subseq_cesaro_tendsto_ae μ hf hM'

end KomlosL1Main

/-! ### 2. Non-vacuity and sharpness benchmarks on $[0, 1]$ -/

section Benchmarks

private lemma integral_Icc_cos_two_pi_int_mul_eq_zero {r : ℤ} (hr : r ≠ 0) :
    ∫ ω in Set.Icc (0 : ℝ) 1, Real.cos (2 * Real.pi * ((r : ℝ) * ω)) = 0 := by
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le zero_le_one]
  let c : ℝ := 2 * Real.pi * (r : ℝ)
  have hc : c ≠ 0 := mul_ne_zero (mul_ne_zero two_ne_zero Real.pi_ne_zero) (Int.cast_ne_zero.mpr hr)
  let F : ℝ → ℝ := fun ω ↦ Real.sin (c * ω) / c
  have hderiv : ∀ ω ∈ Set.uIcc (0 : ℝ) 1,
      HasDerivAt F (Real.cos (2 * Real.pi * ((r : ℝ) * ω))) ω := by
    intro ω _
    have h2 := ((Real.hasDerivAt_sin (c * ω)).comp ω
      (by simpa using (hasDerivAt_id ω).const_mul c)).div_const c
    have heq : Real.cos (c * ω) * c / c = Real.cos (2 * Real.pi * ((r : ℝ) * ω)) := by
      rw [mul_div_cancel_right₀ _ hc]; dsimp only [c]; ring_nf
    rwa [heq] at h2
  have hint :
      IntervalIntegrable (fun ω ↦ Real.cos (2 * Real.pi * ((r : ℝ) * ω))) volume 0 1 :=
    (Real.continuous_cos.comp
      (continuous_const.mul (continuous_const.mul continuous_id))).intervalIntegrable 0 1
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  have hsin1 : Real.sin (c * 1) = 0 := by
    have heq : c * 1 = ((2 * r : ℤ) : ℝ) * Real.pi := by dsimp only [c]; push_cast; ring
    rw [heq]; exact Real.sin_int_mul_pi (2 * r)
  dsimp only [F]; rw [hsin1]; simp

/-- **Non-vacuity benchmark on $[0, 1]$**: the trigonometric sequence
$f_n(\omega) = \cos(2\pi (n + 1)\omega)$ is $L^1$-bounded on $[0, 1]$ and admits no
almost-everywhere convergent subsequence, yet admits a subsequence whose Cesàro averages (and those
of every further subsequence) converge almost everywhere on $[0, 1]$. -/
theorem exists_nonconvergent_cesaro_tendsto_ae_Icc :
    ∃ f : ℕ → ℝ → ℝ,
      (∀ n, Integrable (f n) (volume.restrict (Set.Icc (0 : ℝ) 1))) ∧
      (∃ M : ℝ, ∀ n, ∫ ω in Set.Icc (0 : ℝ) 1, |f n ω| ≤ M) ∧
      (¬ ∃ (g : ℝ → ℝ) (φ : ℕ → ℕ), Measurable g ∧ StrictMono φ ∧
        ∀ᵐ ω ∂(volume.restrict (Set.Icc (0 : ℝ) 1)),
          Tendsto (fun k ↦ f (φ k) ω) atTop (𝓝 (g ω))) ∧
      (∃ (g : ℝ → ℝ) (φ : ℕ → ℕ),
        Integrable g (volume.restrict (Set.Icc (0 : ℝ) 1)) ∧ StrictMono φ ∧
        ∀ ψ : ℕ → ℕ, StrictMono ψ →
          ∀ᵐ ω ∂(volume.restrict (Set.Icc (0 : ℝ) 1)),
            Tendsto (fun N : ℕ ↦ ((N + 1 : ℝ))⁻¹ * ∑ k ∈ Finset.range (N + 1), f (φ (ψ k)) ω)
              atTop (𝓝 (g ω))) := by
  let μ : Measure ℝ := volume.restrict (Set.Icc (0 : ℝ) 1)
  let f : ℕ → ℝ → ℝ := fun n ω ↦ Real.cos (2 * Real.pi * ((n + 1 : ℝ) * ω))
  have hf_cont : ∀ n, Continuous (f n) := fun n ↦
    Real.continuous_cos.comp (continuous_const.mul (continuous_const.mul continuous_id))
  have hf_int : ∀ n, Integrable (f n) μ := fun n ↦ (hf_cont n).integrableOn_Icc
  have hf_bound : ∀ n, ∫ ω in Set.Icc (0 : ℝ) 1, |f n ω| ≤ 1 := fun n ↦
    le_trans (setIntegral_mono (hf_int n).abs (integrableOn_const (hs := measure_Icc_lt_top.ne))
      fun _ ↦ Real.abs_cos_le_one _) (by simp)
  refine ⟨f, hf_int, ⟨1, hf_bound⟩, ?_, exists_subseq_cesaro_tendsto_ae μ hf_int hf_bound⟩
  rintro ⟨g, φ, hg_meas, hφ, hae⟩
  have horth_diff : ∀ m n : ℕ, m ≠ n → ∫ ω in Set.Icc (0 : ℝ) 1, (f m ω - f n ω) ^ 2 = 1 := by
    intro m n hmn
    let cTerm : ℤ → ℝ → ℝ := fun r ω ↦ Real.cos (2 * Real.pi * ((r : ℝ) * ω))
    have hpt : ∀ ω : ℝ, (f m ω - f n ω) ^ 2 =
        1 + ((1 / 2 : ℝ) * cTerm (2 * (m : ℤ) + 2) ω +
          ((1 / 2 : ℝ) * cTerm (2 * (n : ℤ) + 2) ω -
            (cTerm ((m : ℤ) - (n : ℤ)) ω + cTerm ((m : ℤ) + (n : ℤ) + 2) ω))) := by
      intro ω
      have hsq2 : ∀ k : ℕ, 2 * (f k ω) ^ 2 = 1 + cTerm (2 * (k : ℤ) + 2) ω := by
        intro k
        have h := Real.two_mul_cos_mul_cos (2 * Real.pi * ((k + 1 : ℝ) * ω))
          (2 * Real.pi * ((k + 1 : ℝ) * ω))
        have harg : 2 * Real.pi * ((k + 1 : ℝ) * ω) + 2 * Real.pi * ((k + 1 : ℝ) * ω) =
            2 * Real.pi * (((2 * (k : ℤ) + 2 : ℤ) : ℝ) * ω) := by push_cast; ring
        rw [sub_self, Real.cos_zero, harg] at h
        dsimp only [f, cTerm]; linarith [show (Real.cos (2 * Real.pi * ((k + 1 : ℝ) * ω))) ^ 2 =
          Real.cos (2 * Real.pi * ((k + 1 : ℝ) * ω)) *
            Real.cos (2 * Real.pi * ((k + 1 : ℝ) * ω)) by ring]
      have hmn2 : 2 * (f m ω * f n ω) =
          cTerm ((m : ℤ) - (n : ℤ)) ω + cTerm ((m : ℤ) + (n : ℤ) + 2) ω := by
        have h := Real.two_mul_cos_mul_cos (2 * Real.pi * ((m + 1 : ℝ) * ω))
          (2 * Real.pi * ((n + 1 : ℝ) * ω))
        have harg1 : 2 * Real.pi * ((m + 1 : ℝ) * ω) - 2 * Real.pi * ((n + 1 : ℝ) * ω) =
            2 * Real.pi * ((((m : ℤ) - (n : ℤ) : ℤ) : ℝ) * ω) := by push_cast; ring
        have harg2 : 2 * Real.pi * ((m + 1 : ℝ) * ω) + 2 * Real.pi * ((n + 1 : ℝ) * ω) =
            2 * Real.pi * ((((m : ℤ) + (n : ℤ) + 2 : ℤ) : ℝ) * ω) := by push_cast; ring
        rw [harg1, harg2] at h
        dsimp only [f, cTerm]; rw [← mul_assoc]; exact h
      have hm2 := hsq2 m
      have hn2 := hsq2 n
      linarith [show (f m ω - f n ω) ^ 2 = (f m ω) ^ 2 - 2 * (f m ω * f n ω) + (f n ω) ^ 2 by ring]
    have hc_int : ∀ r : ℤ, IntegrableOn (cTerm r) (Set.Icc (0 : ℝ) 1) volume := fun r ↦
      (Real.continuous_cos.comp (continuous_const.mul
        (continuous_const.mul continuous_id))).integrableOn_Icc
    have h1_int : IntegrableOn (fun _ : ℝ ↦ (1 : ℝ)) (Set.Icc (0 : ℝ) 1) volume :=
      integrableOn_const (hs := measure_Icc_lt_top.ne)
    let t1 : ℝ → ℝ := fun ω ↦ (1 / 2 : ℝ) * cTerm (2 * (m : ℤ) + 2) ω
    let t2 : ℝ → ℝ := fun ω ↦ (1 / 2 : ℝ) * cTerm (2 * (n : ℤ) + 2) ω
    let t3 : ℝ → ℝ := cTerm ((m : ℤ) - (n : ℤ))
    let t4 : ℝ → ℝ := cTerm ((m : ℤ) + (n : ℤ) + 2)
    have ht1 : IntegrableOn t1 (Set.Icc (0 : ℝ) 1) volume := (hc_int _).const_mul _
    have ht2 : IntegrableOn t2 (Set.Icc (0 : ℝ) 1) volume := (hc_int _).const_mul _
    rw [setIntegral_congr_fun measurableSet_Icc fun ω _ ↦ hpt ω,
      integral_add (f := fun _ : ℝ ↦ (1 : ℝ)) (g := fun ω ↦ t1 ω + (t2 ω - (t3 ω + t4 ω)))
        h1_int (ht1.add (ht2.sub ((hc_int _).add (hc_int _)))),
      integral_add (f := t1) (g := fun ω ↦ t2 ω - (t3 ω + t4 ω))
        ht1 (ht2.sub ((hc_int _).add (hc_int _))),
      integral_sub (f := t2) (g := fun ω ↦ t3 ω + t4 ω)
        ht2 ((hc_int _).add (hc_int _)),
      integral_add (f := t3) (g := t4) (hc_int _) (hc_int _)]
    dsimp only [t1, t2, t3, t4]
    rw [integral_const_mul, integral_const_mul,
      integral_Icc_cos_two_pi_int_mul_eq_zero (by omega : (2 * (m : ℤ) + 2 : ℤ) ≠ 0),
      integral_Icc_cos_two_pi_int_mul_eq_zero (by omega : (2 * (n : ℤ) + 2 : ℤ) ≠ 0),
      integral_Icc_cos_two_pi_int_mul_eq_zero (by omega : ((m : ℤ) - (n : ℤ) : ℤ) ≠ 0),
      integral_Icc_cos_two_pi_int_mul_eq_zero (by omega : ((m : ℤ) + (n : ℤ) + 2 : ℤ) ≠ 0)]
    simp
  let h : ℕ → ℝ → ℝ := fun k ω ↦ (f (φ (k + 1)) ω - f (φ k) ω) ^ 2
  have hh_lim : ∀ᵐ ω ∂μ, Tendsto (fun k ↦ h k ω) atTop (𝓝 0) := by
    filter_upwards [hae] with ω hω
    have hsub := (hω.comp (tendsto_add_atTop_nat 1)).sub hω
    rw [sub_self] at hsub
    simpa [h] using hsub.pow 2
  have hdom : Tendsto (fun k ↦ ∫ ω, h k ω ∂μ) atTop (𝓝 (∫ _ω : ℝ, (0 : ℝ) ∂μ)) := by
    refine tendsto_integral_of_dominated_convergence (fun _ ↦ (4 : ℝ))
      (fun k ↦ (((hf_cont (φ (k + 1))).sub (hf_cont (φ k))).pow 2).aestronglyMeasurable)
      (integrable_const (4 : ℝ)) (fun k ↦ Eventually.of_forall fun ω ↦ ?_) hh_lim
    rw [Real.norm_of_nonneg (sq_nonneg _), ← sq_abs]
    have h1 := Real.abs_cos_le_one (2 * Real.pi * ((φ (k + 1) + 1 : ℝ) * ω))
    have h2 := Real.abs_cos_le_one (2 * Real.pi * ((φ k + 1 : ℝ) * ω))
    have habs : |f (φ (k + 1)) ω - f (φ k) ω| ≤ 2 := le_trans (abs_sub _ _) (by linarith)
    exact le_trans (pow_le_pow_left₀ (abs_nonneg _) habs 2) (by norm_num)
  rw [integral_zero] at hdom
  have hconst1 : (fun k ↦ ∫ ω, h k ω ∂μ) = fun _ ↦ (1 : ℝ) := by
    ext k; exact horth_diff (φ (k + 1)) (φ k) (hφ (Nat.lt_succ_self k)).ne'
  rw [hconst1] at hdom
  exact one_ne_zero (tendsto_nhds_unique (tendsto_const_nhds (x := (1 : ℝ))) hdom)

/-- **Sharpness benchmark on $[0, 1]$**: the sequence $f_n(\omega) = n$ is integrable on $[0, 1]$
for each $n \in \mathbb{N}$ but fails to be $L^1$-bounded, and no subsequence admits
almost-everywhere convergent Cesàro averages on $[0, 1]$. -/
theorem not_exists_subseq_cesaro_tendsto_ae_unbounded :
    ∃ f : ℕ → ℝ → ℝ,
      (∀ n, Integrable (f n) (volume.restrict (Set.Icc (0 : ℝ) 1))) ∧
      ¬ ∃ (g : ℝ → ℝ) (φ : ℕ → ℕ),
        Integrable g (volume.restrict (Set.Icc (0 : ℝ) 1)) ∧ StrictMono φ ∧
        ∀ ψ : ℕ → ℕ, StrictMono ψ →
          ∀ᵐ ω ∂(volume.restrict (Set.Icc (0 : ℝ) 1)),
            Tendsto (fun N : ℕ ↦ ((N + 1 : ℝ))⁻¹ * ∑ k ∈ Finset.range (N + 1), f (φ (ψ k)) ω)
              atTop (𝓝 (g ω)) := by
  let μ : Measure ℝ := volume.restrict (Set.Icc (0 : ℝ) 1)
  let f : ℕ → ℝ → ℝ := fun n _ ↦ (n : ℝ)
  refine ⟨f, fun n ↦ integrableOn_const (hs := measure_Icc_lt_top.ne), ?_⟩
  rintro ⟨g, φ, _, hφ, hall⟩
  have hne : μ ≠ 0 := by
    intro h0; have h1 : μ (Set.Icc (0 : ℝ) 1) = 0 := by simp [h0]
    simp [μ, Real.volume_Icc] at h1
  have : NeZero μ := ⟨hne⟩
  obtain ⟨ω, hω⟩ := (hall id strictMono_id).exists
  have hsum_nat : ∀ N : ℕ, 2 * ∑ k ∈ Finset.range (N + 1), (k : ℝ) = (N : ℝ) * (N + 1 : ℝ) := by
    intro N; induction N with
    | zero => simp
    | succ N ih => rw [Finset.sum_range_succ, mul_add, ih]; push_cast; ring
  have hge : ∀ N : ℕ, (N : ℝ) / 2 ≤
      ((N + 1 : ℝ))⁻¹ * ∑ k ∈ Finset.range (N + 1), f (φ k) ω := by
    intro N
    have hN1 : (0 : ℝ) < (N + 1 : ℝ) := by positivity
    have hne1 : (N + 1 : ℝ) ≠ 0 := hN1.ne'
    have hsum_le : ∑ k ∈ Finset.range (N + 1), (k : ℝ) ≤
        ∑ k ∈ Finset.range (N + 1), (φ k : ℝ) :=
      Finset.sum_le_sum fun k _ ↦ Nat.cast_le.mpr (hφ.id_le k)
    have hhalf : (N : ℝ) / 2 = ((N + 1 : ℝ))⁻¹ * ∑ k ∈ Finset.range (N + 1), (k : ℝ) := by
      have hsn := hsum_nat N; field_simp at hsn ⊢; linarith
    rw [hhalf]
    exact mul_le_mul_of_nonneg_left hsum_le (inv_nonneg.mpr hN1.le)
  rw [Metric.tendsto_atTop] at hω
  obtain ⟨N₀, hN₀⟩ := hω 1 zero_lt_one
  obtain ⟨N₁, hN₁⟩ := exists_nat_gt (2 * (|g ω| + 1))
  let N := max N₀ N₁
  have hdist := hN₀ N (le_max_left _ _)
  rw [Real.dist_eq] at hdist
  have hgeN := hge N
  have hN1_lt : (N₁ : ℝ) ≤ (N : ℝ) := Nat.cast_le.mpr (le_max_right _ _)
  have habs_lt := (abs_lt.mp hdist).2
  dsimp only [f] at hgeN habs_lt
  simp only [id_eq] at habs_lt
  linarith [le_abs_self (g ω)]

end Benchmarks

end MeasureTheory
