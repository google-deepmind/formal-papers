module

public import PaperLib.NumberTheory.Equidistribution.PairCorrelation
public import Mathlib.Analysis.Fourier.FourierTransform

import Mathlib.Analysis.Fourier.PoissonSummation
import Mathlib.Analysis.PSeries
import TauCeti.Analysis.Fourier.Decay

/-!
# Periodized Smooth Pair-Correlation Statistics and Poisson Summation

This module develops periodized smooth pair-correlation statistics `Real.smoothPairCorrelation`
for compactly supported test functions `g : ℝ → ℝ`:

- Finite-support summability of periodized dilates (`Real.summable_periodized_dilate`),
  continuity of `α ↦ smoothPairCorrelation (fun n ↦ α * a n) g N`
  (`Real.continuous_smoothPairCorrelation_dilate`), `L²`-integrability on compact intervals
  (`Real.integrableOn_sq_smoothPairCorrelation_dilate_sub`), `ℝ`-linearity
  (`Real.smoothPairCorrelation_add`, `Real.smoothPairCorrelation_smul`), pointwise monotonicity
  (`Real.smoothPairCorrelation_mono`), and odd-function vanishing
  (`Real.smoothPairCorrelation_eq_zero_of_odd`).
- Upper-triangular folding onto `m < n` (`Real.smoothPairCorrelation_eq_two_div_sum_lt_of_even`) and
  positive lags `p.1 + p.2 ≤ N` (`Real.smoothPairCorrelation_eq_two_div_sum_upper_of_even`) for
  even test functions.
- Poisson summation in `ℓ ∈ ℤ` (`Real.smoothPairCorrelation_eq_tsum_fourier`,
  `Real.smoothPairCorrelation_eq_two_div_tsum_fourier_of_even`,
  `Real.smoothPairCorrelation_eq_sub_add_re_tsum_of_even`) and the explicit uniform
  `2 * (∫ |iteratedDeriv 4 g|) / (3 * (2 * π)^4) / N^2` frequency truncation bound at `1 ≤ j ≤ N^2`
  for real-valued even smooth compactly supported test functions
  (`Real.abs_smoothPairCorrelation_sub_re_trunc_le`,
  `Real.exists_abs_smoothPairCorrelation_sub_re_trunc_le`).

## Main declarations

- `Real.smoothPairCorrelation`, `Real.summable_periodized_dilate`,
  `Real.continuous_smoothPairCorrelation_dilate`,
  `Real.integrableOn_sq_smoothPairCorrelation_dilate_sub`: periodized smooth pair-correlation
  statistic, finite-support summability, dilation continuity, and compact-interval integrability.
- `Real.smoothPairCorrelation_add`, `Real.smoothPairCorrelation_sub`,
  `Real.smoothPairCorrelation_neg`, `Real.smoothPairCorrelation_smul`,
  `Real.smoothPairCorrelation_mono`, `Real.smoothPairCorrelation_finset_sum`: `ℝ`-linearity and
  pointwise order-preservation on compactly supported test functions.
- `Real.smoothPairCorrelation_eq_zero_of_odd`,
  `Real.smoothPairCorrelation_eq_two_div_sum_lt_of_even`,
  `Real.smoothPairCorrelation_eq_two_div_sum_upper_of_even`: odd vanishing and even upper-triangular
  folding.
- `Real.summable_norm_smoothPairCorrelation_fourier`,
  `Real.smoothPairCorrelation_eq_tsum_fourier`,
  `Real.smoothPairCorrelation_eq_two_div_tsum_fourier_of_even`,
  `Real.smoothPairCorrelation_eq_sub_add_re_tsum_of_even`,
  `Real.abs_smoothPairCorrelation_sub_re_trunc_le`,
  `Real.exists_abs_smoothPairCorrelation_sub_re_trunc_le`: Poisson summation and explicit
  uniform `O_g(N⁻²)` frequency truncation at `1 ≤ j ≤ N²` for all `N ≥ 1`.

## References

* Bo Tan, Zhen Zhang, Qing-Long Zhou, *Metric Poissonian Pair Correlation Property Part 1: The
  Case \(n+\log n\)*, arXiv:2610.22836 (2026) (source licensed under CC BY 4.0).
-/

@[expose] public section

open scoped ContDiff FourierTransform SchwartzMap

namespace Real

/-! ### Periodized smooth pair-correlation statistic and dilation regularity -/

/-- Periodized smooth pair-correlation statistic
`R_N(g; a) = N⁻¹ ∑_{1 ≤ m ≠ n ≤ N} ∑_{ℓ ∈ ℤ} g (N (a n - a m + ℓ))`. -/
noncomputable def smoothPairCorrelation (a : ℕ → ℝ) (g : ℝ → ℝ) (N : ℕ) : ℝ :=
  (((Finset.Icc 1 N ×ˢ Finset.Icc 1 N).filter fun p ↦ p.1 ≠ p.2).sum fun p ↦
    ∑' ℓ : ℤ, g ((N : ℝ) * (a p.2 - a p.1 + (ℓ : ℝ)))) / (N : ℝ)

/-- Definitional equality for `Real.smoothPairCorrelation`. -/
theorem smoothPairCorrelation_def (a : ℕ → ℝ) (g : ℝ → ℝ) (N : ℕ) :
    smoothPairCorrelation a g N =
      (((Finset.Icc 1 N ×ˢ Finset.Icc 1 N).filter fun p ↦ p.1 ≠ p.2).sum fun p ↦
        ∑' ℓ : ℤ, g ((N : ℝ) * (a p.2 - a p.1 + (ℓ : ℝ)))) / (N : ℝ) :=
  rfl

/-- At window length `N = 0`, `Real.smoothPairCorrelation` vanishes. -/
@[simp, grind =]
theorem smoothPairCorrelation_zero_right (a : ℕ → ℝ) (g : ℝ → ℝ) :
    smoothPairCorrelation a g 0 = 0 := by
  simp [smoothPairCorrelation_def]

/-- At window length `N = 1`, `Real.smoothPairCorrelation` vanishes since no off-diagonal index
pair exists in `{1} × {1}`. -/
@[simp, grind =]
theorem smoothPairCorrelation_one_right (a : ℕ → ℝ) (g : ℝ → ℝ) :
    smoothPairCorrelation a g 1 = 0 := by
  have hempty : ((Finset.Icc 1 1 ×ˢ Finset.Icc 1 1).filter fun p ↦ p.1 ≠ p.2) = ∅ := by
    ext ⟨m, n⟩
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_Icc, Finset.notMem_empty,
      iff_false]
    omega
  rw [smoothPairCorrelation_def, hempty]
  simp

/-- For the identically zero test function, `Real.smoothPairCorrelation` vanishes. -/
@[simp]
theorem smoothPairCorrelation_zero_fun (a : ℕ → ℝ) (N : ℕ) :
    smoothPairCorrelation a 0 N = 0 := by
  simp [smoothPairCorrelation_def]

/-- Nonnegativity of `Real.smoothPairCorrelation` for nonnegative test functions `g ≥ 0`. -/
theorem smoothPairCorrelation_nonneg (a : ℕ → ℝ) {g : ℝ → ℝ} (hg : ∀ x, 0 ≤ g x) (N : ℕ) :
    0 ≤ smoothPairCorrelation a g N :=
  div_nonneg (Finset.sum_nonneg fun _ _ ↦ tsum_nonneg fun _ ↦ hg _) (Nat.cast_nonneg N)

/-- Scalar homogeneity `R_N(c • g; a) = c * R_N(g; a)` for any real test function `g`. -/
theorem smoothPairCorrelation_smul (a : ℕ → ℝ) (c : ℝ) (g : ℝ → ℝ) (N : ℕ) :
    smoothPairCorrelation a (c • g) N = c * smoothPairCorrelation a g N := by
  rw [smoothPairCorrelation_def, smoothPairCorrelation_def]
  simp only [Pi.smul_apply, smul_eq_mul, tsum_mul_left, ← Finset.mul_sum]
  ring

/-- Sign homogeneity `R_N(-g; a) = -R_N(g; a)` for any real test function `g`. -/
theorem smoothPairCorrelation_neg (a : ℕ → ℝ) (g : ℝ → ℝ) (N : ℕ) :
    smoothPairCorrelation a (-g) N = -smoothPairCorrelation a g N := by
  simpa only [neg_one_smul, neg_one_mul] using smoothPairCorrelation_smul a (-1) g N

private lemma exists_nonneg_eq_zero_of_abs_gt {g : ℝ → ℝ} (hg : HasCompactSupport g) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ u : ℝ, K < |u| → g u = 0 := by
  obtain ⟨R, hR⟩ := hg.isCompact.isBounded.subset_closedBall (0 : ℝ)
  refine ⟨max R 0, le_max_right R 0, fun u hu ↦ image_eq_zero_of_notMem_tsupport fun hmem ↦ ?_⟩
  have hle : |u| ≤ R := by simpa [Metric.mem_closedBall, dist_zero_right] using hR hmem
  linarith [le_max_left R 0]

private lemma exists_finset_int_eq_zero_off {g : ℝ → ℝ} (hg : HasCompactSupport g)
    {N : ℕ} (hN : 1 ≤ N) (B : ℝ) :
    ∃ L : Finset ℤ, ∀ x : ℝ, |x| ≤ B → ∀ ℓ : ℤ, ℓ ∉ L →
      g ((N : ℝ) * (x + (ℓ : ℝ))) = 0 := by
  obtain ⟨K, -, hK⟩ := exists_nonneg_eq_zero_of_abs_gt hg
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  let M : ℕ := ⌊B + K / (N : ℝ)⌋₊ + 1
  refine ⟨Finset.Icc (-(M : ℤ)) (M : ℤ), fun x hx ℓ hℓ ↦ hK _ ?_⟩
  rw [Finset.mem_Icc, not_and_or] at hℓ
  have hlt_int : (M : ℤ) ≤ |ℓ| := by
    rcases hℓ with h1 | h2
    · exact le_abs.mpr (Or.inr (by omega))
    · exact le_abs.mpr (Or.inl (by omega))
  have hcast : (M : ℝ) ≤ |(ℓ : ℝ)| := by exact_mod_cast hlt_int
  have hBM : B + K / (N : ℝ) < (M : ℝ) := by
    dsimp [M]
    push_cast
    exact Nat.lt_floor_add_one (B + K / (N : ℝ))
  have hℓ_gt : B + K / (N : ℝ) < |(ℓ : ℝ)| := hBM.trans_le hcast
  have hxℓ : K / (N : ℝ) < |x + (ℓ : ℝ)| := by
    have htri : |(ℓ : ℝ)| ≤ |x + (ℓ : ℝ)| + |x| := by
      simpa only [add_neg_cancel_comm, abs_neg] using abs_add_le (x + (ℓ : ℝ)) (-x)
    linarith
  rw [abs_mul, abs_of_pos hN_pos]
  exact (div_lt_iff₀' hN_pos).mp hxℓ

/-- For compactly supported `g` and `1 ≤ N`, the periodized series `ℓ ↦ g (N * (x + ℓ))` has
finite support in `ℤ` and is therefore summable. -/
theorem summable_periodized_dilate {g : ℝ → ℝ} (hg_supp : HasCompactSupport g)
    {N : ℕ} (hN : 1 ≤ N) (x : ℝ) :
    Summable fun ℓ : ℤ ↦ g ((N : ℝ) * (x + (ℓ : ℝ))) := by
  obtain ⟨L, hL⟩ := exists_finset_int_eq_zero_off hg_supp hN |x|
  exact summable_of_ne_finset_zero fun ℓ hℓ ↦ hL x le_rfl ℓ hℓ

/-- Additivity `R_N(g₁ + g₂; a) = R_N(g₁; a) + R_N(g₂; a)` for compactly supported functions. -/
theorem smoothPairCorrelation_add (a : ℕ → ℝ) {g₁ g₂ : ℝ → ℝ}
    (hg₁ : HasCompactSupport g₁) (hg₂ : HasCompactSupport g₂) (N : ℕ) :
    smoothPairCorrelation a (g₁ + g₂) N =
      smoothPairCorrelation a g₁ N + smoothPairCorrelation a g₂ N := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · simp
  · rw [smoothPairCorrelation_def, smoothPairCorrelation_def, smoothPairCorrelation_def,
      ← add_div, ← Finset.sum_add_distrib]
    congr 1
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    simp only [Pi.add_apply]
    exact (summable_periodized_dilate hg₁ hN (a p.2 - a p.1)).tsum_add
      (summable_periodized_dilate hg₂ hN (a p.2 - a p.1))

/-- Difference identity `R_N(g₁ - g₂; a) = R_N(g₁; a) - R_N(g₂; a)` for compactly supported
functions. -/
theorem smoothPairCorrelation_sub (a : ℕ → ℝ) {g₁ g₂ : ℝ → ℝ}
    (hg₁ : HasCompactSupport g₁) (hg₂ : HasCompactSupport g₂) (N : ℕ) :
    smoothPairCorrelation a (g₁ - g₂) N =
      smoothPairCorrelation a g₁ N - smoothPairCorrelation a g₂ N := by
  rw [sub_eq_add_neg, smoothPairCorrelation_add a hg₁ hg₂.neg, smoothPairCorrelation_neg,
    sub_eq_add_neg]

/-- Finite-sum linearity of `Real.smoothPairCorrelation` for families of compactly supported
functions. -/
theorem smoothPairCorrelation_finset_sum {ι : Type*} (a : ℕ → ℝ) (S : Finset ι)
    (g : ι → ℝ → ℝ) (hg : ∀ i ∈ S, HasCompactSupport (g i)) (N : ℕ) :
    smoothPairCorrelation a (∑ i ∈ S, g i) N =
      ∑ i ∈ S, smoothPairCorrelation a (g i) N := by
  classical
  have hsupp : ∀ T : Finset ι, (∀ i ∈ T, HasCompactSupport (g i)) →
      HasCompactSupport (∑ i ∈ T, g i) := by
    intro T hT
    induction T using Finset.induction_on with
    | empty => simp [HasCompactSupport.zero]
    | @insert i T hi ih =>
      rw [Finset.sum_insert hi]
      exact (hT i (Finset.mem_insert_self i T)).add
        (ih fun j hj ↦ hT j (Finset.mem_insert_of_mem hj))
  induction S using Finset.induction_on with
  | empty => simp
  | @insert i S hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    have hS : ∀ j ∈ S, HasCompactSupport (g j) := fun j hj ↦ hg j (Finset.mem_insert_of_mem hj)
    rw [smoothPairCorrelation_add a (hg i (Finset.mem_insert_self i S)) (hsupp S hS) N, ih hS]

/-- Order-preservation: if `g₁` and `g₂` are compactly supported with `g₁ x ≤ g₂ x` for all
`x : ℝ`, then `R_N(g₁; a) ≤ R_N(g₂; a)`. -/
theorem smoothPairCorrelation_mono (a : ℕ → ℝ) {g₁ g₂ : ℝ → ℝ}
    (hg₁ : HasCompactSupport g₁) (hg₂ : HasCompactSupport g₂)
    (hle : ∀ x : ℝ, g₁ x ≤ g₂ x) (N : ℕ) :
    smoothPairCorrelation a g₁ N ≤ smoothPairCorrelation a g₂ N := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · simp
  · rw [smoothPairCorrelation_def, smoothPairCorrelation_def]
    refine div_le_div_of_nonneg_right (Finset.sum_le_sum fun p _ ↦ ?_) (Nat.cast_nonneg N)
    exact (summable_periodized_dilate hg₁ hN (a p.2 - a p.1)).tsum_le_tsum (fun ℓ ↦ hle _)
      (summable_periodized_dilate hg₂ hN (a p.2 - a p.1))

/-- Continuity of the dilated smooth pair-correlation statistic
`α ↦ smoothPairCorrelation (fun n ↦ α * a n) g N` for compactly supported continuous `g`. -/
theorem continuous_smoothPairCorrelation_dilate (a : ℕ → ℝ) {g : ℝ → ℝ}
    (hg_supp : HasCompactSupport g) (hg_cont : Continuous g) (N : ℕ) :
    Continuous fun α : ℝ ↦ smoothPairCorrelation (fun n ↦ α * a n) g N := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · simpa only [smoothPairCorrelation_zero_right] using continuous_const
  · have hterm_cont : ∀ p : ℕ × ℕ,
        Continuous fun α : ℝ ↦ ∑' ℓ : ℤ, g ((N : ℝ) * (α * a p.2 - α * a p.1 + (ℓ : ℝ))) := by
      intro p
      rw [continuous_iff_continuousAt]
      intro α₀
      let R₀ : ℝ := |α₀| + 1
      let B : ℝ := R₀ * |a p.2 - a p.1|
      obtain ⟨L, hL⟩ := exists_finset_int_eq_zero_off hg_supp hN B
      have hfin_cont : Continuous fun α : ℝ ↦
          ∑ ℓ ∈ L, g ((N : ℝ) * (α * a p.2 - α * a p.1 + (ℓ : ℝ))) := by
        fun_prop
      refine hfin_cont.continuousAt.congr ?_
      have hnhds : {α : ℝ | |α| < R₀} ∈ nhds α₀ :=
        (isOpen_lt continuous_abs continuous_const).mem_nhds (by dsimp [R₀]; linarith)
      filter_upwards [hnhds] with α hα
      symm
      refine tsum_eq_sum fun ℓ hℓ ↦ hL (α * a p.2 - α * a p.1) ?_ ℓ hℓ
      calc |α * a p.2 - α * a p.1|
          = |α| * |a p.2 - a p.1| := by rw [← mul_sub, abs_mul]
        _ ≤ R₀ * |a p.2 - a p.1| :=
            mul_le_mul_of_nonneg_right (le_of_lt hα) (abs_nonneg _)
    simp_rw [smoothPairCorrelation_def]
    fun_prop

/-- On every compact interval `[a₀, b₀]`, the squared centered fluctuation
`α ↦ |smoothPairCorrelation (fun n ↦ α * a n) g N - c| ^ 2` is Lebesgue integrable. -/
theorem integrableOn_sq_smoothPairCorrelation_dilate_sub (a : ℕ → ℝ) {g : ℝ → ℝ}
    (hg_supp : HasCompactSupport g) (hg_cont : Continuous g) (N : ℕ) (c a₀ b₀ : ℝ) :
    MeasureTheory.IntegrableOn
      (fun α : ℝ ↦ |smoothPairCorrelation (fun n ↦ α * a n) g N - c| ^ 2)
      (Set.Icc a₀ b₀) MeasureTheory.volume :=
  (((continuous_smoothPairCorrelation_dilate a hg_supp hg_cont N).sub
    continuous_const).abs.pow 2).integrableOn_Icc

/-! ### Upper-triangular folding, Poisson summation, and frequency truncation -/

private lemma sum_upper_eq_sum_lt {β : Type*} [AddCommMonoid β] (N : ℕ) (F : ℕ × ℕ → β) :
    ∑ q ∈ (Finset.Icc 1 N ×ˢ Finset.Icc 1 N).filter (fun q ↦ q.1 + q.2 ≤ N),
        F (q.1, q.1 + q.2) =
      ∑ p ∈ (Finset.Icc 1 N ×ˢ Finset.Icc 1 N).filter (fun p ↦ p.1 < p.2), F p := by
  refine Finset.sum_bij (fun q _ ↦ (q.1, q.1 + q.2)) ?_ ?_ ?_ (fun _ _ ↦ rfl)
  · intro ⟨m, h⟩ hq
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_Icc] at hq ⊢
    omega
  · intro ⟨m₁, h₁⟩ _ ⟨m₂, h₂⟩ _ heq
    dsimp only at heq
    have e1 : m₁ = m₂ := (Prod.mk.inj heq).1
    have e2 : m₁ + h₁ = m₂ + h₂ := (Prod.mk.inj heq).2
    exact Prod.ext e1 (by omega)
  · intro ⟨m, n⟩ hp
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_Icc] at hp
    refine ⟨(m, n - m), ?_, by ext <;> dsimp; omega⟩
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_Icc]
    omega

private lemma sum_offDiag_eq_sum_upper {β : Type*} [AddCommMonoid β] (N : ℕ) (F : ℕ × ℕ → β) :
    ∑ p ∈ (Finset.Icc 1 N ×ˢ Finset.Icc 1 N).filter (fun p ↦ p.1 ≠ p.2), F p =
      (∑ q ∈ (Finset.Icc 1 N ×ˢ Finset.Icc 1 N).filter (fun q ↦ q.1 + q.2 ≤ N),
        F (q.1, q.1 + q.2)) +
      (∑ q ∈ (Finset.Icc 1 N ×ˢ Finset.Icc 1 N).filter (fun q ↦ q.1 + q.2 ≤ N),
        F (q.1 + q.2, q.1)) := by
  let O := (Finset.Icc 1 N ×ˢ Finset.Icc 1 N).filter fun p ↦ p.1 ≠ p.2
  rw [← Finset.sum_filter_add_sum_filter_not O (fun p ↦ p.1 < p.2) F]
  congr 1
  · have hlt : O.filter (fun p ↦ p.1 < p.2) =
        (Finset.Icc 1 N ×ˢ Finset.Icc 1 N).filter (fun p ↦ p.1 < p.2) := by
      ext ⟨m, n⟩
      simp only [O, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc]
      omega
    rw [hlt, sum_upper_eq_sum_lt]
  · symm
    refine Finset.sum_bij (fun q _ ↦ (q.1 + q.2, q.1)) ?_ ?_ ?_ (fun _ _ ↦ rfl)
    · intro ⟨m, h⟩ hq
      simp only [O, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc] at hq ⊢
      omega
    · intro ⟨m₁, h₁⟩ _ ⟨m₂, h₂⟩ _ heq
      dsimp only at heq
      have e1 : m₁ + h₁ = m₂ + h₂ := (Prod.mk.inj heq).1
      have e2 : m₁ = m₂ := (Prod.mk.inj heq).2
      exact Prod.ext e2 (by omega)
    · intro ⟨m, n⟩ hp
      simp only [O, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc] at hp
      refine ⟨(n, m - n), ?_, by ext <;> dsimp; omega⟩
      simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_Icc]
      omega

private lemma card_upper_mul_two (N : ℕ) :
    2 * (((Finset.Icc 1 N ×ˢ Finset.Icc 1 N).filter fun p ↦ p.1 + p.2 ≤ N).card) =
      N * (N - 1) := by
  have hsum := sum_offDiag_eq_sum_upper N (fun _ ↦ (1 : ℕ))
  simp only [Finset.sum_const, smul_eq_mul, mul_one] at hsum
  have hoff : ((Finset.Icc 1 N ×ˢ Finset.Icc 1 N).filter fun p ↦ p.1 ≠ p.2) =
      (Finset.Icc 1 N).offDiag := by
    ext ⟨m, n⟩
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_Icc, Finset.mem_offDiag]
    tauto
  rw [Nat.two_mul, ← hsum, hoff, Finset.offDiag_card, Nat.card_Icc, Nat.add_sub_cancel,
    Nat.mul_sub_left_distrib, Nat.mul_one]

/-- Odd test-function vanishing: if `g` is odd (`g (-u) = -g u`), then `R_N(g; a) = 0`. -/
theorem smoothPairCorrelation_eq_zero_of_odd (a : ℕ → ℝ) {g : ℝ → ℝ}
    (hg_odd : Function.Odd g) (N : ℕ) :
    smoothPairCorrelation a g N = 0 := by
  rw [smoothPairCorrelation_def, sum_offDiag_eq_sum_upper N]
  have hrev : (∑ q ∈ (Finset.Icc 1 N ×ˢ Finset.Icc 1 N).filter (fun q ↦ q.1 + q.2 ≤ N),
        ∑' ℓ : ℤ, g ((N : ℝ) * (a q.1 - a (q.1 + q.2) + (ℓ : ℝ)))) =
      -(∑ q ∈ (Finset.Icc 1 N ×ˢ Finset.Icc 1 N).filter (fun q ↦ q.1 + q.2 ≤ N),
        ∑' ℓ : ℤ, g ((N : ℝ) * (a (q.1 + q.2) - a q.1 + (ℓ : ℝ)))) := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun q _ ↦ ?_
    rw [← (Equiv.neg ℤ).tsum_eq, ← tsum_neg]
    refine tsum_congr fun ℓ ↦ ?_
    rw [Equiv.neg_apply,
      show (N : ℝ) * (a q.1 - a (q.1 + q.2) + ((-ℓ : ℤ) : ℝ)) =
        -((N : ℝ) * (a (q.1 + q.2) - a q.1 + (ℓ : ℝ))) by push_cast; ring,
      hg_odd _]
  rw [hrev, add_neg_cancel, zero_div]

/-- Upper-triangular folding for even test functions: pairing `(m, n)` (`m < n`) with `(n, m)` and
`ℓ ↦ -ℓ` folds `smoothPairCorrelation` onto positive lags `(m, h)` with `1 ≤ m, h` and
`m + h ≤ N`. -/
theorem smoothPairCorrelation_eq_two_div_sum_upper_of_even (a : ℕ → ℝ) {g : ℝ → ℝ}
    (hg_even : Function.Even g) (N : ℕ) :
    smoothPairCorrelation a g N =
      (2 / (N : ℝ)) *
        ∑ p ∈ ((Finset.Icc 1 N ×ˢ Finset.Icc 1 N).filter fun p ↦ p.1 + p.2 ≤ N),
          ∑' ℓ : ℤ, g ((N : ℝ) * (a (p.1 + p.2) - a p.1 + (ℓ : ℝ))) := by
  rw [smoothPairCorrelation_def, sum_offDiag_eq_sum_upper N]
  have hrev : (∑ q ∈ (Finset.Icc 1 N ×ˢ Finset.Icc 1 N).filter (fun q ↦ q.1 + q.2 ≤ N),
        ∑' ℓ : ℤ, g ((N : ℝ) * (a q.1 - a (q.1 + q.2) + (ℓ : ℝ)))) =
      ∑ q ∈ (Finset.Icc 1 N ×ˢ Finset.Icc 1 N).filter (fun q ↦ q.1 + q.2 ≤ N),
        ∑' ℓ : ℤ, g ((N : ℝ) * (a (q.1 + q.2) - a q.1 + (ℓ : ℝ))) := by
    refine Finset.sum_congr rfl fun q _ ↦ ?_
    rw [← (Equiv.neg ℤ).tsum_eq]
    refine tsum_congr fun ℓ ↦ ?_
    rw [Equiv.neg_apply,
      show (N : ℝ) * (a q.1 - a (q.1 + q.2) + ((-ℓ : ℤ) : ℝ)) =
        -((N : ℝ) * (a (q.1 + q.2) - a q.1 + (ℓ : ℝ))) by push_cast; ring,
      hg_even _]
  rw [hrev]
  ring

/-- Upper-triangular folding for even test functions in `(m, n)` (`1 ≤ m < n ≤ N`) form. -/
theorem smoothPairCorrelation_eq_two_div_sum_lt_of_even (a : ℕ → ℝ) {g : ℝ → ℝ}
    (hg_even : Function.Even g) (N : ℕ) :
    smoothPairCorrelation a g N =
      (2 / (N : ℝ)) *
        ∑ p ∈ ((Finset.Icc 1 N ×ˢ Finset.Icc 1 N).filter fun p ↦ p.1 < p.2),
          ∑' ℓ : ℤ, g ((N : ℝ) * (a p.2 - a p.1 + (ℓ : ℝ))) := by
  rw [smoothPairCorrelation_eq_two_div_sum_upper_of_even a hg_even N,
    ← sum_upper_eq_sum_lt N fun p ↦ ∑' ℓ : ℤ, g ((N : ℝ) * (a p.2 - a p.1 + (ℓ : ℝ)))]

/-- Fourier transform of a real-valued function written as an integral against
`CircleMethod.stdExp (-ξ * u)`. -/
theorem fourier_ofReal_eq_integral_stdExp (g : ℝ → ℝ) (ξ : ℝ) :
    𝓕 (fun u : ℝ ↦ (g u : ℂ)) ξ =
      ∫ u : ℝ, (g u : ℂ) * CircleMethod.stdExp (-ξ * u) := by
  rw [Real.fourier_real_eq_integral_exp_smul]
  congr 1
  funext u
  rw [smul_eq_mul, mul_comm, CircleMethod.stdExp_def]
  congr 2
  push_cast
  ring

private lemma fourier_dilate_eq {g : ℝ → ℝ} {N : ℕ} (hN : 1 ≤ N) (j : ℤ) :
    𝓕 (fun x : ℝ ↦ (g ((N : ℝ) * x) : ℂ)) (j : ℝ) =
      ((1 / (N : ℝ) : ℝ) : ℂ) * 𝓕 (fun u : ℝ ↦ (g u : ℂ)) ((j : ℝ) / (N : ℝ)) := by
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have hN_ne : (N : ℝ) ≠ 0 := hN_pos.ne'
  rw [fourier_ofReal_eq_integral_stdExp, fourier_ofReal_eq_integral_stdExp]
  let h : ℝ → ℂ := fun u ↦ (g u : ℂ) * CircleMethod.stdExp (-(j : ℝ) / (N : ℝ) * u)
  let emb := (Homeomorph.mulLeft₀ (N : ℝ) hN_ne).toMeasurableEquiv
  have hemb_apply : ∀ x : ℝ, emb x = (N : ℝ) * x := fun _ ↦ rfl
  have hchg : (∫ x : ℝ, (g ((N : ℝ) * x) : ℂ) * CircleMethod.stdExp (-(j : ℝ) * x)) =
      ∫ x : ℝ, h (emb x) := by
    congr 1
    funext x
    rw [hemb_apply]
    dsimp only [h]
    congr 2
    field_simp
  rw [hchg, ← emb.measurableEmbedding.integral_map]
  have hmap : MeasureTheory.Measure.map emb MeasureTheory.volume =
      ENNReal.ofReal |(N : ℝ)⁻¹| • MeasureTheory.volume :=
    map_volume_mul_left hN_ne
  rw [hmap, MeasureTheory.integral_smul_measure, ENNReal.toReal_ofReal (abs_nonneg _),
    abs_of_pos (inv_pos.mpr hN_pos), ← Complex.coe_smul, one_div]
  congr 2
  funext u
  dsimp only [h]
  rw [neg_div]

/-- Evenness of the Fourier transform of a real-valued even function. -/
theorem fourier_ofReal_neg_of_even {g : ℝ → ℝ} (hg_even : Function.Even g) (ξ : ℝ) :
    𝓕 (fun u : ℝ ↦ (g u : ℂ)) (-ξ) = 𝓕 (fun u : ℝ ↦ (g u : ℂ)) ξ := by
  rw [fourier_ofReal_eq_integral_stdExp, fourier_ofReal_eq_integral_stdExp,
    ← MeasureTheory.integral_neg_eq_self]
  congr 1
  funext u
  simp only [hg_even u, neg_neg, mul_neg, neg_mul]

/-- Real-valuedness of the Fourier transform of a real-valued even function (`Im 𝓕 g = 0`). -/
theorem im_fourier_ofReal_eq_zero_of_even {g : ℝ → ℝ} (hg_even : Function.Even g) (ξ : ℝ) :
    (𝓕 (fun u : ℝ ↦ (g u : ℂ)) ξ).im = 0 := by
  rw [← Complex.conj_eq_iff_im, starRingEnd_apply]
  change star (𝓕 (fun u : ℝ ↦ (g u : ℂ)) ξ) = 𝓕 (fun u : ℝ ↦ (g u : ℂ)) ξ
  nth_rw 1 [fourier_ofReal_eq_integral_stdExp]
  rw [← starRingEnd_apply, ← integral_conj]
  have hcongr : (∫ u : ℝ, (starRingEnd ℂ) ((g u : ℂ) * CircleMethod.stdExp (-ξ * u))) =
      ∫ u : ℝ, (g u : ℂ) * CircleMethod.stdExp (-(-ξ) * u) := by
    congr 1
    funext u
    rw [map_mul, Complex.conj_ofReal, starRingEnd_apply, CircleMethod.star_stdExp]
    congr 2
    ring
  rw [hcongr, ← fourier_ofReal_eq_integral_stdExp g (-ξ), fourier_ofReal_neg_of_even hg_even]

private lemma poisson_periodized_dilate {g : ℝ → ℝ}
    (hg_smooth : ContDiff ℝ ∞ g) (hg_supp : HasCompactSupport g)
    {N : ℕ} (hN : 1 ≤ N) (y : ℝ) :
    Complex.ofReal (∑' ℓ : ℤ, g ((N : ℝ) * (y + (ℓ : ℝ)))) =
      ((1 / (N : ℝ) : ℝ) : ℂ) *
        ∑' j : ℤ, 𝓕 (fun u : ℝ ↦ (g u : ℂ)) ((j : ℝ) / (N : ℝ)) *
          CircleMethod.stdExp ((j : ℝ) * y) := by
  let f_N : ℝ → ℂ := fun x ↦ (g ((N : ℝ) * x) : ℂ)
  have hf_smooth : ContDiff ℝ ∞ f_N :=
    Complex.ofRealCLM.contDiff.comp (hg_smooth.comp (contDiff_const.mul contDiff_id))
  have hf_supp : HasCompactSupport f_N := by
    obtain ⟨K, -, hK⟩ := exists_nonneg_eq_zero_of_abs_gt hg_supp
    refine HasCompactSupport.of_support_subset_isCompact
      (isCompact_Icc (a := -(K / (N : ℝ))) (b := K / (N : ℝ))) fun x hx ↦ ?_
    rw [Function.mem_support] at hx
    rw [Set.mem_Icc, ← abs_le]
    by_contra! hgt
    have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
    have hzero : g ((N : ℝ) * x) = 0 := hK _ (by
      rw [abs_mul, abs_of_pos hN_pos]
      exact (div_lt_iff₀' hN_pos).mp hgt)
    exact hx (by simp [f_N, hzero])
  let S_N : 𝓢(ℝ, ℂ) := hf_supp.toSchwartzMap hf_smooth
  have hps := SchwartzMap.tsum_eq_tsum_fourier S_N y
  have hS_coe : (S_N : ℝ → ℂ) = f_N := funext (hf_supp.toSchwartzMap_toFun hf_smooth)
  have hlhs : Complex.ofReal (∑' ℓ : ℤ, g ((N : ℝ) * (y + (ℓ : ℝ)))) =
      ∑' ℓ : ℤ, S_N (y + (ℓ : ℝ)) := by
    rw [Complex.ofReal_tsum]
    exact tsum_congr fun ℓ ↦ (congrFun hS_coe (y + (ℓ : ℝ))).symm
  rw [hlhs, hps, ← tsum_mul_left]
  refine tsum_congr fun j ↦ ?_
  rw [SchwartzMap.fourier_coe, hS_coe, fourier_dilate_eq hN j, mul_assoc]
  congr 2
  rw [AddCircle.fourier_coe_apply, CircleMethod.stdExp_def]
  congr 1
  push_cast
  ring

/-- Summability of `j ↦ ‖𝓕 (fun u ↦ (g u : ℂ)) (j / N)‖` over `j : ℤ` for `g ∈ C_c^∞(ℝ)` and
`1 ≤ N`. -/
theorem summable_norm_fourier_div_nat {g : ℝ → ℝ}
    (hg_smooth : ContDiff ℝ ∞ g) (hg_supp : HasCompactSupport g)
    {N : ℕ} (hN : 1 ≤ N) :
    Summable fun j : ℤ ↦ ‖𝓕 (fun u : ℝ ↦ (g u : ℂ)) ((j : ℝ) / (N : ℝ))‖ := by
  let g_ℂ : ℝ → ℂ := fun u ↦ (g u : ℂ)
  have hg_ℂ_smooth : ContDiff ℝ ∞ g_ℂ := Complex.ofRealCLM.contDiff.comp hg_smooth
  have hg_ℂ_supp : HasCompactSupport g_ℂ := hg_supp.comp_left Complex.ofReal_zero
  obtain ⟨C₂, -, hC₂⟩ := TauCeti.exists_norm_pow_mul_norm_fourier_le hg_ℂ_smooth hg_ℂ_supp 2
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have hN_ne : (N : ℝ) ≠ 0 := hN_pos.ne'
  refine Summable.of_norm_bounded_eventually
    ((Real.summable_abs_int_rpow one_lt_two).mul_left (C₂ * (N : ℝ) ^ 2)) ?_
  filter_upwards [Filter.eventually_cofinite_ne (0 : ℤ)] with j hj0
  rw [Real.norm_of_nonneg (norm_nonneg _)]
  have hj_abs_pos : (0 : ℝ) < |(j : ℝ)| := abs_pos.mpr (Int.cast_ne_zero.mpr hj0)
  have hbnd := hC₂ ((j : ℝ) / (N : ℝ))
  rw [Real.norm_eq_abs, abs_div, abs_of_pos hN_pos, div_pow] at hbnd
  have hmul : |(j : ℝ)| ^ 2 * ‖𝓕 g_ℂ ((j : ℝ) / (N : ℝ))‖ ≤ C₂ * (N : ℝ) ^ 2 := by
    have := mul_le_mul_of_nonneg_right hbnd (sq_nonneg (N : ℝ))
    rwa [div_mul_eq_mul_div, div_mul_cancel₀ _ (pow_ne_zero 2 hN_ne)] at this
  rw [show |(j : ℝ)| ^ (-2 : ℝ) = (|(j : ℝ)| ^ 2)⁻¹ by
    rw [show (-2 : ℝ) = -((2 : ℕ) : ℝ) by norm_num, Real.rpow_neg (abs_nonneg _),
      Real.rpow_natCast]]
  rw [← div_eq_mul_inv, le_div_iff₀' (pow_pos hj_abs_pos 2)]
  exact hmul

/-- Absolute convergence of the Poisson frequency series for `R_N(g; a)` when `g ∈ C_c^∞(ℝ)` and
`1 ≤ N`. -/
theorem summable_norm_smoothPairCorrelation_fourier (a : ℕ → ℝ) {g : ℝ → ℝ}
    (hg_smooth : ContDiff ℝ ∞ g) (hg_supp : HasCompactSupport g)
    {N : ℕ} (hN : 1 ≤ N) :
    Summable fun j : ℤ ↦
      ‖𝓕 (fun u : ℝ ↦ (g u : ℂ)) ((j : ℝ) / (N : ℝ)) *
        ∑ p ∈ ((Finset.Icc 1 N ×ˢ Finset.Icc 1 N).filter fun p ↦ p.1 ≠ p.2),
          CircleMethod.stdExp ((j : ℝ) * (a p.2 - a p.1))‖ := by
  let O := (Finset.Icc 1 N ×ˢ Finset.Icc 1 N).filter fun p ↦ p.1 ≠ p.2
  refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun j ↦ ?_)
    ((summable_norm_fourier_div_nat hg_smooth hg_supp hN).mul_right (O.card : ℝ))
  rw [norm_mul]
  refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
  exact (norm_sum_le O _).trans (by simp [CircleMethod.norm_stdExp])

/-- Poisson summation identity for `Real.smoothPairCorrelation`: for any `g ∈ C_c^∞(ℝ)` and
`1 ≤ N`, `R_N(g; a) = N⁻² ∑_{j : ℤ} 𝓕 g(j / N) ∑_{1 ≤ m ≠ n ≤ N} e(j (a_n - a_m))`. -/
theorem smoothPairCorrelation_eq_tsum_fourier (a : ℕ → ℝ) {g : ℝ → ℝ}
    (hg_smooth : ContDiff ℝ ∞ g) (hg_supp : HasCompactSupport g)
    {N : ℕ} (hN : 1 ≤ N) :
    (smoothPairCorrelation a g N : ℂ) =
      ((1 / ((N : ℝ) ^ 2) : ℝ) : ℂ) *
        ∑' j : ℤ, 𝓕 (fun u : ℝ ↦ (g u : ℂ)) ((j : ℝ) / (N : ℝ)) *
          ∑ p ∈ ((Finset.Icc 1 N ×ˢ Finset.Icc 1 N).filter fun p ↦ p.1 ≠ p.2),
            CircleMethod.stdExp ((j : ℝ) * (a p.2 - a p.1)) := by
  let O := (Finset.Icc 1 N ×ˢ Finset.Icc 1 N).filter fun p ↦ p.1 ≠ p.2
  have hF_summable : Summable fun j : ℤ ↦ ‖𝓕 (fun u : ℝ ↦ (g u : ℂ)) ((j : ℝ) / (N : ℝ))‖ :=
    summable_norm_fourier_div_nat hg_smooth hg_supp hN
  rw [smoothPairCorrelation_def, Complex.ofReal_div, Complex.ofReal_sum]
  have hsum_eq : (∑ p ∈ O, Complex.ofReal (∑' ℓ : ℤ, g ((N : ℝ) * (a p.2 - a p.1 + (ℓ : ℝ))))) =
      ((1 / (N : ℝ) : ℝ) : ℂ) *
        ∑' j : ℤ, 𝓕 (fun u : ℝ ↦ (g u : ℂ)) ((j : ℝ) / (N : ℝ)) *
          ∑ p ∈ O, CircleMethod.stdExp ((j : ℝ) * (a p.2 - a p.1)) := by
    simp_rw [poisson_periodized_dilate hg_smooth hg_supp hN]
    rw [← Finset.mul_sum]
    congr 1
    have hEach : ∀ p ∈ O, Summable fun j : ℤ ↦
        𝓕 (fun u : ℝ ↦ (g u : ℂ)) ((j : ℝ) / (N : ℝ)) *
          CircleMethod.stdExp ((j : ℝ) * (a p.2 - a p.1)) :=
      fun _ _ ↦ Summable.of_norm_bounded hF_summable fun _ ↦ by
        rw [norm_mul, CircleMethod.norm_stdExp, mul_one]
    rw [← Summable.tsum_finsetSum hEach]
    exact tsum_congr fun _ ↦ by simp only [Finset.mul_sum]
  rw [hsum_eq, div_eq_mul_inv, mul_right_comm]
  congr 1
  push_cast
  ring

/-- Upper-triangular Poisson summation identity for real-valued even `g ∈ C_c^∞(ℝ)` and `1 ≤ N`. -/
theorem smoothPairCorrelation_eq_two_div_tsum_fourier_of_even (a : ℕ → ℝ) {g : ℝ → ℝ}
    (hg_smooth : ContDiff ℝ ∞ g) (hg_supp : HasCompactSupport g) (hg_even : Function.Even g)
    {N : ℕ} (hN : 1 ≤ N) :
    (smoothPairCorrelation a g N : ℂ) =
      ((2 / ((N : ℝ) ^ 2) : ℝ) : ℂ) *
        ∑' j : ℤ, 𝓕 (fun u : ℝ ↦ (g u : ℂ)) ((j : ℝ) / (N : ℝ)) *
          ∑ p ∈ ((Finset.Icc 1 N ×ˢ Finset.Icc 1 N).filter fun p ↦ p.1 + p.2 ≤ N),
            CircleMethod.stdExp ((j : ℝ) * (a (p.1 + p.2) - a p.1)) := by
  let U := (Finset.Icc 1 N ×ˢ Finset.Icc 1 N).filter fun p ↦ p.1 + p.2 ≤ N
  have hF_summable : Summable fun j : ℤ ↦ ‖𝓕 (fun u : ℝ ↦ (g u : ℂ)) ((j : ℝ) / (N : ℝ))‖ :=
    summable_norm_fourier_div_nat hg_smooth hg_supp hN
  rw [smoothPairCorrelation_eq_two_div_sum_upper_of_even a hg_even N, Complex.ofReal_mul,
    Complex.ofReal_sum]
  have hsum_eq : (∑ p ∈ U,
        Complex.ofReal (∑' ℓ : ℤ, g ((N : ℝ) * (a (p.1 + p.2) - a p.1 + (ℓ : ℝ))))) =
      ((1 / (N : ℝ) : ℝ) : ℂ) *
        ∑' j : ℤ, 𝓕 (fun u : ℝ ↦ (g u : ℂ)) ((j : ℝ) / (N : ℝ)) *
          ∑ p ∈ U, CircleMethod.stdExp ((j : ℝ) * (a (p.1 + p.2) - a p.1)) := by
    simp_rw [poisson_periodized_dilate hg_smooth hg_supp hN]
    rw [← Finset.mul_sum]
    congr 1
    have hEach : ∀ p ∈ U, Summable fun j : ℤ ↦
        𝓕 (fun u : ℝ ↦ (g u : ℂ)) ((j : ℝ) / (N : ℝ)) *
          CircleMethod.stdExp ((j : ℝ) * (a (p.1 + p.2) - a p.1)) :=
      fun _ _ ↦ Summable.of_norm_bounded hF_summable fun _ ↦ by
        rw [norm_mul, CircleMethod.norm_stdExp, mul_one]
    rw [← Summable.tsum_finsetSum hEach]
    exact tsum_congr fun _ ↦ by simp only [Finset.mul_sum]
  rw [hsum_eq, ← mul_assoc]
  congr 1
  push_cast
  ring

/-- Centered positive-frequency Poisson summation expansion for real-valued even `g ∈ C_c^∞(ℝ)`
and `1 ≤ N`. -/
theorem smoothPairCorrelation_eq_sub_add_re_tsum_of_even (a : ℕ → ℝ) {g : ℝ → ℝ}
    (hg_smooth : ContDiff ℝ ∞ g) (hg_supp : HasCompactSupport g) (hg_even : Function.Even g)
    {N : ℕ} (hN : 1 ≤ N) :
    smoothPairCorrelation a g N =
      (1 - 1 / (N : ℝ)) * (∫ u : ℝ, g u) +
        (4 / ((N : ℝ) ^ 2)) *
          (∑' k : ℕ, 𝓕 (fun u : ℝ ↦ (g u : ℂ)) (((k + 1 : ℕ) : ℝ) / (N : ℝ)) *
            ∑ p ∈ ((Finset.Icc 1 N ×ˢ Finset.Icc 1 N).filter fun p ↦ p.1 + p.2 ≤ N),
              CircleMethod.stdExp (((k + 1 : ℕ) : ℝ) * (a (p.1 + p.2) - a p.1))).re := by
  let U := (Finset.Icc 1 N ×ˢ Finset.Icc 1 N).filter fun p ↦ p.1 + p.2 ≤ N
  let S_U : ℤ → ℂ := fun j ↦ ∑ p ∈ U, CircleMethod.stdExp ((j : ℝ) * (a (p.1 + p.2) - a p.1))
  let T : ℤ → ℂ := fun j ↦ 𝓕 (fun u : ℝ ↦ (g u : ℂ)) ((j : ℝ) / (N : ℝ)) * S_U j
  have hF_summable := summable_norm_fourier_div_nat hg_smooth hg_supp hN
  have hS_U_le : ∀ j : ℤ, ‖S_U j‖ ≤ (U.card : ℝ) := fun j ↦
    (norm_sum_le U _).trans (by simp [CircleMethod.norm_stdExp])
  have hT_norm_summable : Summable fun j : ℤ ↦ ‖T j‖ :=
    Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _)
      (fun j ↦ (norm_mul _ _).le.trans (mul_le_mul_of_nonneg_left (hS_U_le j) (norm_nonneg _)))
      (hF_summable.mul_right (U.card : ℝ))
  have hT_summable : Summable T := hT_norm_summable.of_norm
  have hTre_summable : Summable fun j : ℤ ↦ (T j).re := Complex.reCLM.summable hT_summable
  have hspc_eq : smoothPairCorrelation a g N = (2 / ((N : ℝ) ^ 2)) * ∑' j : ℤ, (T j).re := by
    have hre := congrArg Complex.re
      (smoothPairCorrelation_eq_two_div_tsum_fourier_of_even a hg_smooth hg_supp hg_even hN)
    rw [Complex.ofReal_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul,
      sub_zero] at hre
    have hmap : (∑' j : ℤ, T j).re = ∑' j : ℤ, (T j).re :=
      Complex.reCLM.map_tsum hT_summable
    rw [hre, ← hmap]
  have hT_conj : ∀ j : ℤ, (T (-j)).re = (T j).re := fun j ↦ by
    have heven_F := fourier_ofReal_neg_of_even hg_even ((j : ℝ) / (N : ℝ))
    have hconj_F : star (𝓕 (fun u : ℝ ↦ (g u : ℂ)) ((j : ℝ) / (N : ℝ))) =
        𝓕 (fun u : ℝ ↦ (g u : ℂ)) ((j : ℝ) / (N : ℝ)) := by
      rw [← starRingEnd_apply, Complex.conj_eq_iff_im]
      exact im_fourier_ofReal_eq_zero_of_even hg_even ((j : ℝ) / (N : ℝ))
    have hSU_conj : S_U (-j) = star (S_U j) := by
      simp only [S_U, star_sum, CircleMethod.star_stdExp, Int.cast_neg, neg_mul]
    have hTj : T (-j) = star (T j) := by
      dsimp only [T]
      rw [Int.cast_neg, neg_div, heven_F, hSU_conj, star_mul', hconj_F]
    rw [hTj, Complex.star_def, Complex.conj_re]
  have hT0_eq : (2 / ((N : ℝ) ^ 2)) * (T 0).re = (1 - 1 / (N : ℝ)) * (∫ u : ℝ, g u) := by
    have hF0 : 𝓕 (fun u : ℝ ↦ (g u : ℂ)) 0 = Complex.ofReal (∫ u : ℝ, g u) := by
      rw [fourier_ofReal_eq_integral_stdExp]
      simp only [neg_zero, zero_mul, CircleMethod.stdExp_zero, mul_one]
      exact integral_ofReal
    have hSU0 : S_U 0 = Complex.ofReal (U.card : ℝ) := by simp [S_U]
    have hT0 : (T 0).re = (U.card : ℝ) * ∫ u : ℝ, g u := by
      dsimp only [T]
      rw [Int.cast_zero, zero_div, hF0, hSU0, ← Complex.ofReal_mul, Complex.ofReal_re, mul_comm]
    have h2U : 2 * (U.card : ℝ) = (N : ℝ) * ((N : ℝ) - 1) := by
      have hcast : ((2 * U.card : ℕ) : ℝ) = ((N * (N - 1) : ℕ) : ℝ) :=
        congrArg Nat.cast (card_upper_mul_two N)
      rwa [Nat.cast_mul, Nat.cast_ofNat, Nat.cast_mul, Nat.cast_sub hN, Nat.cast_one] at hcast
    have hN_ne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    calc (2 / ((N : ℝ) ^ 2)) * (T 0).re
        = (2 * (U.card : ℝ)) / ((N : ℝ) ^ 2) * ∫ u : ℝ, g u := by rw [hT0]; ring
      _ = ((N : ℝ) * ((N : ℝ) - 1)) / ((N : ℝ) ^ 2) * ∫ u : ℝ, g u := by rw [h2U]
      _ = (1 - 1 / (N : ℝ)) * ∫ u : ℝ, g u := by field_simp
  have hpos_summable : Summable fun k : ℕ ↦ T ((k + 1 : ℕ) : ℤ) :=
    hT_summable.comp_injective fun _ _ h ↦ by omega
  have hneg_re_summable : Summable fun k : ℕ ↦ (T (-((k : ℤ) + 1))).re :=
    hTre_summable.comp_injective fun _ _ h ↦ by omega
  have hpos_re_summable : Summable fun k : ℕ ↦ (T ((k : ℤ) + 1)).re :=
    hTre_summable.comp_injective fun _ _ h ↦ by omega
  have htsum_split : (∑' j : ℤ, (T j).re) = (T 0).re + 2 * ∑' k : ℕ, (T ((k + 1 : ℕ) : ℤ)).re := by
    have hsum := tsum_of_add_one_of_neg_add_one (f := fun j : ℤ ↦ (T j).re)
      hpos_re_summable hneg_re_summable
    have hpos_eq : (∑' k : ℕ, (T ((k : ℤ) + 1)).re) = ∑' k : ℕ, (T ((k + 1 : ℕ) : ℤ)).re :=
      tsum_congr fun k ↦ by rw [show ((k : ℤ) + 1) = ((k + 1 : ℕ) : ℤ) by push_cast; rfl]
    have hneg_eq : (∑' k : ℕ, (T (-((k : ℤ) + 1))).re) = ∑' k : ℕ, (T ((k + 1 : ℕ) : ℤ)).re :=
      tsum_congr fun k ↦ by
        rw [show -((k : ℤ) + 1) = -((k + 1 : ℕ) : ℤ) by push_cast; ring]
        exact hT_conj ((k + 1 : ℕ) : ℤ)
    rw [hsum, hpos_eq, hneg_eq]
    ring
  have hre_pos : ∑' k : ℕ, (T ((k + 1 : ℕ) : ℤ)).re =
      (∑' k : ℕ, 𝓕 (fun u : ℝ ↦ (g u : ℂ)) (((k + 1 : ℕ) : ℝ) / (N : ℝ)) *
        ∑ p ∈ U, CircleMethod.stdExp (((k + 1 : ℕ) : ℝ) * (a (p.1 + p.2) - a p.1))).re := by
    have h1 := (Complex.reCLM.map_tsum hpos_summable).symm
    simp only [Complex.reCLM_apply] at h1
    refine h1.trans (congrArg Complex.re (tsum_congr fun k ↦ ?_))
    simp only [T, S_U, Int.cast_natCast]
  rw [hspc_eq, htsum_split, mul_add, hT0_eq, hre_pos]
  ring

private lemma pow_four_mul_norm_fourier_le_integral_iteratedDeriv {g : ℝ → ℝ}
    (hg_smooth : ContDiff ℝ ∞ g) (hg_supp : HasCompactSupport g) (v : ℝ) :
    ‖v‖ ^ 4 * ‖𝓕 (fun u : ℝ ↦ (g u : ℂ)) v‖ ≤
      (∫ u : ℝ, |iteratedDeriv 4 g u|) / (2 * Real.pi) ^ 4 := by
  let g_ℂ : ℝ → ℂ := fun u ↦ (g u : ℂ)
  have hg_ℂ_smooth : ContDiff ℝ ∞ g_ℂ := Complex.ofRealCLM.contDiff.comp hg_smooth
  have hg_ℂ_supp : HasCompactSupport g_ℂ := hg_supp.comp_left Complex.ofReal_zero
  have hint : ∀ n ≤ (4 : ℕ), MeasureTheory.Integrable (iteratedFDeriv ℝ n g_ℂ) := fun n _ ↦
    (hg_ℂ_smooth.continuous_iteratedFDeriv (by simp)).integrable_of_hasCompactSupport
      (hg_ℂ_supp.iteratedFDeriv n)
  have hpow := TauCeti.pow_mul_norm_fourier_le_integral_norm_iteratedFDeriv (N := 4)
    (fun n hn ↦ (contDiff_infty.mp hg_ℂ_smooth 4).differentiable_iteratedFDeriv
      (by exact_mod_cast hn)) hint v
  have hnorm_eq : ∀ u : ℝ, ‖iteratedFDeriv ℝ 4 g_ℂ u‖ = |iteratedDeriv 4 g u| := fun u ↦ by
    have hcomp : g_ℂ = Complex.ofRealLI ∘ g := rfl
    rw [hcomp, Complex.ofRealLI.norm_iteratedFDeriv_comp_left (hg_smooth.contDiffAt (x := u))
      (by simp), norm_iteratedFDeriv_eq_norm_iteratedDeriv, Real.norm_eq_abs]
  simp_rw [hnorm_eq] at hpow
  rw [mul_pow, mul_assoc] at hpow
  exact (le_div_iff₀' (by positivity)).mpr hpow

private lemma hasSum_one_third_cube_telescope {M : ℕ} (hM : 1 ≤ M) :
    HasSum (fun k : ℕ ↦
        (1 / 3 : ℝ) * (1 / ((k + M : ℕ) : ℝ) ^ 3 - 1 / ((k + 1 + M : ℕ) : ℝ) ^ 3))
      (1 / (3 * (M : ℝ) ^ 3)) := by
  have hbase : HasSum (fun k : ℕ ↦ 1 / ((k + M : ℕ) : ℝ) ^ 3 - 1 / ((k + 1 + M : ℕ) : ℝ) ^ 3)
      (1 / (M : ℝ) ^ 3) := by
    have hnonneg : ∀ k : ℕ,
        0 ≤ 1 / ((k + M : ℕ) : ℝ) ^ 3 - 1 / ((k + 1 + M : ℕ) : ℝ) ^ 3 := by
      intro k
      have hkM_pos : (0 : ℝ) < ((k + M : ℕ) : ℝ) ^ 3 := pow_pos (Nat.cast_pos.mpr (by omega)) 3
      have hle : ((k + M : ℕ) : ℝ) ^ 3 ≤ ((k + 1 + M : ℕ) : ℝ) ^ 3 :=
        pow_le_pow_left₀ (Nat.cast_nonneg _) (by exact_mod_cast (by omega : k + M ≤ k + 1 + M)) 3
      exact sub_nonneg.mpr (one_div_le_one_div_of_le hkM_pos hle)
    rw [hasSum_iff_tendsto_nat_of_nonneg hnonneg]
    have htel : ∀ L : ℕ,
        (∑ k ∈ Finset.range L,
          (1 / ((k + M : ℕ) : ℝ) ^ 3 - 1 / ((k + 1 + M : ℕ) : ℝ) ^ 3)) =
          1 / (M : ℝ) ^ 3 - 1 / ((L + M : ℕ) : ℝ) ^ 3 := by
      intro L
      simpa only [Nat.zero_add] using
        Finset.sum_range_sub' (fun k : ℕ ↦ 1 / ((k + M : ℕ) : ℝ) ^ 3) L
    simp_rw [htel]
    have hpow_top : Filter.Tendsto (fun L : ℕ ↦ ((L + M : ℕ) : ℝ) ^ 3) Filter.atTop Filter.atTop :=
      (Filter.tendsto_pow_atTop (by norm_num : 3 ≠ 0)).comp
        (tendsto_natCast_atTop_atTop.comp (Filter.tendsto_add_atTop_nat M))
    have hzero : Filter.Tendsto (fun L : ℕ ↦ 1 / ((L + M : ℕ) : ℝ) ^ 3)
        Filter.atTop (nhds 0) :=
      tendsto_const_nhds.div_atTop hpow_top
    simpa only [sub_zero] using tendsto_const_nhds.sub hzero
  simpa only [one_div_mul_one_div, mul_comm (3 : ℝ) ((M : ℝ) ^ 3)] using hbase.mul_left (1 / 3 : ℝ)

private lemma abs_tsum_fourier_tail_le {g : ℝ → ℝ} {C₄ : ℝ} (hC₄_nn : 0 ≤ C₄)
    (hC₄ : ∀ v : ℝ, ‖v‖ ^ 4 * ‖𝓕 (fun u : ℝ ↦ (g u : ℂ)) v‖ ≤ C₄)
    {N : ℕ} (hN1 : 1 ≤ N) (a : ℕ → ℝ)
    (htail_norm : Summable fun k : ℕ ↦
      |(𝓕 (fun u : ℝ ↦ (g u : ℂ)) ((((k + N ^ 2 : ℕ) + 1 : ℤ) : ℝ) / (N : ℝ)) *
        ∑ p ∈ (Finset.Icc 1 N ×ˢ Finset.Icc 1 N).filter (fun p ↦ p.1 + p.2 ≤ N),
          CircleMethod.stdExp
            ((((k + N ^ 2 : ℕ) + 1 : ℤ) : ℝ) * (a (p.1 + p.2) - a p.1))).re|) :
    (4 / ((N : ℝ) ^ 2)) *
      |∑' k : ℕ,
        (𝓕 (fun u : ℝ ↦ (g u : ℂ)) ((((k + N ^ 2 : ℕ) + 1 : ℤ) : ℝ) / (N : ℝ)) *
          ∑ p ∈ (Finset.Icc 1 N ×ˢ Finset.Icc 1 N).filter (fun p ↦ p.1 + p.2 ≤ N),
            CircleMethod.stdExp
              ((((k + N ^ 2 : ℕ) + 1 : ℤ) : ℝ) * (a (p.1 + p.2) - a p.1))).re| ≤
      (2 * C₄) / (3 * (N : ℝ) ^ 2) := by
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN1
  have hN_ne : (N : ℝ) ≠ 0 := hN_pos.ne'
  let U := (Finset.Icc 1 N ×ˢ Finset.Icc 1 N).filter fun p ↦ p.1 + p.2 ≤ N
  let S_U : ℤ → ℂ := fun j ↦ ∑ p ∈ U, CircleMethod.stdExp ((j : ℝ) * (a (p.1 + p.2) - a p.1))
  let T : ℤ → ℂ := fun j ↦ 𝓕 (fun u : ℝ ↦ (g u : ℂ)) ((j : ℝ) / (N : ℝ)) * S_U j
  have hS_U_le : ∀ j : ℤ, ‖S_U j‖ ≤ (U.card : ℝ) := fun j ↦
    (norm_sum_le U _).trans (by simp [CircleMethod.norm_stdExp])
  have hU_le_half : (U.card : ℝ) ≤ (N : ℝ) ^ 2 / 2 := by
    have hle_nat : 2 * U.card ≤ N ^ 2 := by
      rw [card_upper_mul_two N, pow_two]
      exact Nat.mul_le_mul_left N (Nat.sub_le N 1)
    have hcast : (2 : ℝ) * (U.card : ℝ) ≤ (N : ℝ) ^ 2 := by exact_mod_cast hle_nat
    linarith
  have hterm_le : ∀ k : ℕ, |(T ((k + N ^ 2 : ℕ) + 1)).re| ≤
      ((N : ℝ) ^ 2 / 2) * (C₄ * (N : ℝ) ^ 4) *
        ((1 / 3 : ℝ) * (1 / ((k + N ^ 2 : ℕ) : ℝ) ^ 3 - 1 / ((k + 1 + N ^ 2 : ℕ) : ℝ) ^ 3)) := by
    intro k
    let m : ℕ := k + N ^ 2
    let j : ℕ := m + 1
    have hj_pos : (0 : ℝ) < (j : ℝ) := Nat.cast_pos.mpr (by positivity)
    have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by
      have : 1 ≤ N ^ 2 := Nat.one_le_pow 2 N hN1
      dsimp [m]; omega)
    have hFM_le : ‖𝓕 (fun u : ℝ ↦ (g u : ℂ)) ((j : ℝ) / (N : ℝ))‖ ≤
        C₄ * (N : ℝ) ^ 4 / ((j : ℝ) ^ 4) := by
      have hbnd := hC₄ ((j : ℝ) / (N : ℝ))
      rw [Real.norm_eq_abs, abs_div, abs_of_pos hj_pos, abs_of_pos hN_pos, div_pow] at hbnd
      rw [le_div_iff₀' (pow_pos hj_pos 4)]
      have := mul_le_mul_of_nonneg_right hbnd (pow_nonneg hN_pos.le 4)
      rwa [div_mul_eq_mul_div, div_mul_cancel₀ _ (pow_ne_zero 4 hN_ne)] at this
    have hk1M_eq : ((k + 1 + N ^ 2 : ℕ) : ℝ) = (j : ℝ) := by dsimp [j, m]; push_cast; ring
    have hj_eq : (j : ℝ) = (m : ℝ) + 1 := by dsimp [j]; push_cast; ring
    have hpoly : 3 * (m : ℝ) ^ 3 ≤ ((j : ℝ) ^ 3 - (m : ℝ) ^ 3) * (j : ℝ) := by
      rw [hj_eq]
      nlinarith [sq_nonneg (m : ℝ)]
    have hfrac_le : (1 : ℝ) / ((j : ℝ) ^ 4) ≤
        (1 / 3 : ℝ) * (1 / ((m : ℝ) ^ 3) - 1 / ((j : ℝ) ^ 3)) := by
      have hsub : (1 / 3 : ℝ) * (1 / ((m : ℝ) ^ 3) - 1 / ((j : ℝ) ^ 3)) =
          ((j : ℝ) ^ 3 - (m : ℝ) ^ 3) / (3 * (m : ℝ) ^ 3 * (j : ℝ) ^ 3) := by
        field_simp
      rw [hsub, div_le_div_iff₀ (pow_pos hj_pos 4) (by positivity)]
      calc 1 * (3 * (m : ℝ) ^ 3 * (j : ℝ) ^ 3)
          = (3 * (m : ℝ) ^ 3) * (j : ℝ) ^ 3 := by ring
        _ ≤ (((j : ℝ) ^ 3 - (m : ℝ) ^ 3) * (j : ℝ)) * (j : ℝ) ^ 3 :=
            mul_le_mul_of_nonneg_right hpoly (by positivity)
        _ = ((j : ℝ) ^ 3 - (m : ℝ) ^ 3) * (j : ℝ) ^ 4 := by ring
    have hTj_eq : T ((k + N ^ 2 : ℕ) + 1) = T (j : ℤ) := by dsimp [j, m]
    calc |(T ((k + N ^ 2 : ℕ) + 1)).re|
        = |(T j).re| := by rw [hTj_eq]
      _ ≤ ‖T j‖ := Complex.abs_re_le_norm (T j)
      _ = ‖𝓕 (fun u : ℝ ↦ (g u : ℂ)) ((j : ℝ) / (N : ℝ))‖ * ‖S_U j‖ := norm_mul _ _
      _ ≤ (C₄ * (N : ℝ) ^ 4 / ((j : ℝ) ^ 4)) * ((N : ℝ) ^ 2 / 2) :=
          mul_le_mul hFM_le ((hS_U_le j).trans hU_le_half) (norm_nonneg _) (by positivity)
      _ = ((N : ℝ) ^ 2 / 2) * (C₄ * (N : ℝ) ^ 4) * (1 / ((j : ℝ) ^ 4)) := by ring
      _ ≤ ((N : ℝ) ^ 2 / 2) * (C₄ * (N : ℝ) ^ 4) *
            ((1 / 3 : ℝ) * (1 / ((m : ℝ) ^ 3) - 1 / ((j : ℝ) ^ 3))) :=
          mul_le_mul_of_nonneg_left hfrac_le (by positivity)
      _ = ((N : ℝ) ^ 2 / 2) * (C₄ * (N : ℝ) ^ 4) *
            ((1 / 3 : ℝ) *
              (1 / ((k + N ^ 2 : ℕ) : ℝ) ^ 3 - 1 / ((k + 1 + N ^ 2 : ℕ) : ℝ) ^ 3)) := by
          rw [hk1M_eq]
  have hM1 : 1 ≤ N ^ 2 := Nat.one_le_pow 2 N hN1
  have htel_hasSum :=
    (hasSum_one_third_cube_telescope hM1).mul_left (((N : ℝ) ^ 2 / 2) * (C₄ * (N : ℝ) ^ 4))
  have habs_tsum : |∑' k : ℕ, (T ((k + N ^ 2 : ℕ) + 1)).re| ≤
      (((N : ℝ) ^ 2 / 2) * (C₄ * (N : ℝ) ^ 4)) * (1 / (3 * ((N ^ 2 : ℕ) : ℝ) ^ 3)) :=
    calc |∑' k : ℕ, (T ((k + N ^ 2 : ℕ) + 1)).re|
        ≤ ∑' k : ℕ, |(T ((k + N ^ 2 : ℕ) + 1)).re| :=
          Real.norm_eq_abs _ ▸ norm_tsum_le_tsum_norm htail_norm
      _ ≤ ∑' k : ℕ, ((N : ℝ) ^ 2 / 2) * (C₄ * (N : ℝ) ^ 4) *
            ((1 / 3 : ℝ) *
              (1 / ((k + N ^ 2 : ℕ) : ℝ) ^ 3 - 1 / ((k + 1 + N ^ 2 : ℕ) : ℝ) ^ 3)) :=
          htail_norm.tsum_le_tsum hterm_le htel_hasSum.summable
      _ = (((N : ℝ) ^ 2 / 2) * (C₄ * (N : ℝ) ^ 4)) * (1 / (3 * ((N ^ 2 : ℕ) : ℝ) ^ 3)) :=
          htel_hasSum.tsum_eq
  calc (4 / ((N : ℝ) ^ 2)) * |∑' k : ℕ, (T ((k + N ^ 2 : ℕ) + 1)).re|
      ≤ (4 / ((N : ℝ) ^ 2)) *
          ((((N : ℝ) ^ 2 / 2) * (C₄ * (N : ℝ) ^ 4)) * (1 / (3 * ((N ^ 2 : ℕ) : ℝ) ^ 3))) :=
        mul_le_mul_of_nonneg_left habs_tsum (by positivity)
    _ = (2 * C₄) / (3 * (N : ℝ) ^ 2) := by push_cast; field_simp; ring

/-- Explicit Poisson summation and centered frequency truncation bound for real-valued even smooth
compactly supported test functions: uniformly over all sequences `a : ℕ → ℝ` and all `N ≥ 1`,
the frequency tail `j > N²` is bounded by `2 * (∫ |g⁽⁴⁾|) / (3 * (2 * π)^4) / N²`. -/
theorem abs_smoothPairCorrelation_sub_re_trunc_le {g : ℝ → ℝ}
    (hg_smooth : ContDiff ℝ ∞ g) (hg_supp : HasCompactSupport g)
    (hg_even : Function.Even g) {N : ℕ} (hN : 1 ≤ N) (a : ℕ → ℝ) :
    |smoothPairCorrelation a g N - (∫ u : ℝ, g u) -
      (((4 / ((N : ℝ) ^ 2) : ℂ) *
        ∑ j ∈ Finset.Icc 1 (N ^ 2),
          𝓕 (fun u : ℝ ↦ (g u : ℂ)) ((j : ℝ) / (N : ℝ)) *
            ∑ p ∈ ((Finset.Icc 1 N ×ˢ Finset.Icc 1 N).filter fun p ↦ p.1 + p.2 ≤ N),
              CircleMethod.stdExp ((j : ℝ) * (a (p.1 + p.2) - a p.1))).re -
        (∫ u : ℝ, g u) / (N : ℝ))| ≤
      (2 * ∫ u : ℝ, |iteratedDeriv 4 g u|) / (3 * (2 * Real.pi) ^ 4) / ((N : ℝ) ^ 2) := by
  let U := (Finset.Icc 1 N ×ˢ Finset.Icc 1 N).filter fun p ↦ p.1 + p.2 ≤ N
  let S_U : ℤ → ℂ := fun j ↦ ∑ p ∈ U, CircleMethod.stdExp ((j : ℝ) * (a (p.1 + p.2) - a p.1))
  let T : ℤ → ℂ := fun j ↦ 𝓕 (fun u : ℝ ↦ (g u : ℂ)) ((j : ℝ) / (N : ℝ)) * S_U j
  have hF_summable := summable_norm_fourier_div_nat hg_smooth hg_supp hN
  have hS_U_le : ∀ j : ℤ, ‖S_U j‖ ≤ (U.card : ℝ) := fun j ↦
    (norm_sum_le U _).trans (by simp [CircleMethod.norm_stdExp])
  have hT_norm_summable : Summable fun j : ℤ ↦ ‖T j‖ :=
    Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _)
      (fun j ↦ (norm_mul _ _).le.trans (mul_le_mul_of_nonneg_left (hS_U_le j) (norm_nonneg _)))
      (hF_summable.mul_right (U.card : ℝ))
  have hT_summable : Summable T := hT_norm_summable.of_norm
  have hTre_summable : Summable fun j : ℤ ↦ (T j).re := Complex.reCLM.summable hT_summable
  have hpos_summable : Summable fun k : ℕ ↦ (T ((k + 1 : ℕ) : ℤ)).re :=
    hTre_summable.comp_injective fun _ _ h ↦ by omega
  have hpos_norm_summable : Summable fun k : ℕ ↦ |(T ((k + 1 : ℕ) : ℤ)).re| :=
    (hT_norm_summable.comp_injective fun _ _ h ↦ by omega).of_nonneg_of_le
      (fun _ ↦ abs_nonneg _) (fun k ↦ Complex.abs_re_le_norm (T ((k + 1 : ℕ) : ℤ)))
  have hrange_split := hpos_summable.sum_add_tsum_nat_add (N ^ 2)
  have hsum_Icc : ∑ k ∈ Finset.range (N ^ 2), (T ((k + 1 : ℕ) : ℤ)).re =
      ∑ j ∈ Finset.Icc 1 (N ^ 2), (T (j : ℤ)).re := by
    refine Finset.sum_bij (fun k _ ↦ k + 1) ?_ (fun _ _ _ _ h ↦ by omega) ?_ (fun _ _ ↦ by simp)
    · intro k hk; rw [Finset.mem_range] at hk; rw [Finset.mem_Icc]; omega
    · intro j hj; rw [Finset.mem_Icc] at hj
      exact ⟨j - 1, Finset.mem_range.mpr (by omega), by omega⟩
  have htsum_re_eq : (∑' k : ℕ, T (((k + 1 : ℕ) : ℤ))).re = ∑' k : ℕ, (T ((k + 1 : ℕ) : ℤ)).re :=
    Complex.reCLM.map_tsum (hT_summable.comp_injective fun _ _ h ↦ by omega)
  have htrunc_re : (((4 / ((N : ℝ) ^ 2) : ℂ) *
      ∑ j ∈ Finset.Icc 1 (N ^ 2),
        𝓕 (fun u : ℝ ↦ (g u : ℂ)) ((j : ℝ) / (N : ℝ)) * S_U (j : ℤ)).re) =
      (4 / ((N : ℝ) ^ 2)) * ∑ j ∈ Finset.Icc 1 (N ^ 2), (T (j : ℤ)).re := by
    have hcoe : (4 / ((N : ℝ) ^ 2) : ℂ) = Complex.ofReal (4 / ((N : ℝ) ^ 2)) := by push_cast; rfl
    rw [hcoe, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
      Complex.re_sum]
    rfl
  have htail_eq : (∑' i : ℕ, (T (((i + N ^ 2) + 1 : ℕ) : ℤ)).re) =
      ∑' k : ℕ, (T ((k + N ^ 2 : ℕ) + 1)).re :=
    tsum_congr fun k ↦ by congr 2
  have hrem_eq : smoothPairCorrelation a g N - (∫ u : ℝ, g u) -
      ((((4 / ((N : ℝ) ^ 2) : ℂ) *
        ∑ j ∈ Finset.Icc 1 (N ^ 2),
          𝓕 (fun u : ℝ ↦ (g u : ℂ)) ((j : ℝ) / (N : ℝ)) *
            ∑ p ∈ ((Finset.Icc 1 N ×ˢ Finset.Icc 1 N).filter fun p ↦ p.1 + p.2 ≤ N),
              CircleMethod.stdExp ((j : ℝ) * (a (p.1 + p.2) - a p.1))).re) -
        (∫ u : ℝ, g u) / (N : ℝ)) =
      (4 / ((N : ℝ) ^ 2)) * ∑' k : ℕ, (T ((k + N ^ 2 : ℕ) + 1)).re := by
    change smoothPairCorrelation a g N - (∫ u : ℝ, g u) -
      ((((4 / ((N : ℝ) ^ 2) : ℂ) *
        ∑ j ∈ Finset.Icc 1 (N ^ 2),
          𝓕 (fun u : ℝ ↦ (g u : ℂ)) ((j : ℝ) / (N : ℝ)) * S_U (j : ℤ)).re) -
        (∫ u : ℝ, g u) / (N : ℝ)) = _
    rw [htrunc_re, smoothPairCorrelation_eq_sub_add_re_tsum_of_even a hg_smooth hg_supp hg_even hN]
    have hre_tsum_eq : (∑' k : ℕ, 𝓕 (fun u : ℝ ↦ (g u : ℂ)) (((k + 1 : ℕ) : ℝ) / (N : ℝ)) *
        ∑ p ∈ U, CircleMethod.stdExp (((k + 1 : ℕ) : ℝ) * (a (p.1 + p.2) - a p.1))).re =
        ∑' k : ℕ, (T ((k + 1 : ℕ) : ℤ)).re := by
      simpa only [T, S_U, Int.cast_natCast] using htsum_re_eq
    rw [hre_tsum_eq, ← hrange_split, hsum_Icc, htail_eq]
    ring
  rw [hrem_eq, abs_mul, abs_of_pos (by positivity)]
  let C₄ : ℝ := (∫ u : ℝ, |iteratedDeriv 4 g u|) / (2 * Real.pi) ^ 4
  have hC₄_nn : 0 ≤ C₄ :=
    div_nonneg (MeasureTheory.integral_nonneg fun _ ↦ abs_nonneg _) (by positivity)
  have hC₄ : ∀ v : ℝ, ‖v‖ ^ 4 * ‖𝓕 (fun u : ℝ ↦ (g u : ℂ)) v‖ ≤ C₄ :=
    pow_four_mul_norm_fourier_le_integral_iteratedDeriv hg_smooth hg_supp
  have hbnd := abs_tsum_fourier_tail_le hC₄_nn hC₄ hN a
    (hpos_norm_summable.comp_injective fun _ _ h ↦ by omega)
  refine hbnd.trans_eq ?_
  dsimp only [C₄]
  ring

/-- Existential `O_g(N⁻²)` Poisson summation and centered frequency truncation bound for
real-valued even smooth compactly supported test functions and all `N ≥ 1`. -/
theorem exists_abs_smoothPairCorrelation_sub_re_trunc_le {g : ℝ → ℝ}
    (hg_smooth : ContDiff ℝ ∞ g) (hg_supp : HasCompactSupport g)
    (hg_even : Function.Even g) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (N : ℕ), 1 ≤ N → ∀ (a : ℕ → ℝ),
      |smoothPairCorrelation a g N - (∫ u : ℝ, g u) -
        (((4 / ((N : ℝ) ^ 2) : ℂ) *
          ∑ j ∈ Finset.Icc 1 (N ^ 2),
            (∫ u : ℝ, (g u : ℂ) * CircleMethod.stdExp (-(j : ℝ) / (N : ℝ) * u)) *
              ∑ p ∈ ((Finset.Icc 1 N ×ˢ Finset.Icc 1 N).filter fun p ↦ p.1 + p.2 ≤ N),
                CircleMethod.stdExp ((j : ℝ) * (a (p.1 + p.2) - a p.1))).re -
          (∫ u : ℝ, g u) / (N : ℝ))| ≤ C / ((N : ℝ) ^ 2) := by
  let C : ℝ := (2 * ∫ u : ℝ, |iteratedDeriv 4 g u|) / (3 * (2 * Real.pi) ^ 4)
  have hC_nn : 0 ≤ C :=
    div_nonneg (mul_nonneg (by norm_num) (MeasureTheory.integral_nonneg fun _ ↦ abs_nonneg _))
      (by positivity)
  refine ⟨C, hC_nn, fun N hN a ↦ ?_⟩
  have h := abs_smoothPairCorrelation_sub_re_trunc_le hg_smooth hg_supp hg_even hN a
  have hF_eq : ∀ j : ℕ,
      (∫ u : ℝ, (g u : ℂ) * CircleMethod.stdExp (-(j : ℝ) / (N : ℝ) * u)) =
        𝓕 (fun u : ℝ ↦ (g u : ℂ)) ((j : ℝ) / (N : ℝ)) := fun j ↦ by
    rw [fourier_ofReal_eq_integral_stdExp]
    congr 1; funext u; rw [neg_div]
  simpa only [hF_eq] using h

end Real
