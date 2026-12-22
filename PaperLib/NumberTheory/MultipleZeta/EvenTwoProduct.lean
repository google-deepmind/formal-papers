module

public import PaperLib.NumberTheory.MultipleZeta.EulerSum

import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Cotangent
import Mathlib.Analysis.SpecialFunctions.Trigonometric.EulerSineProd
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series

/-!
# Generating Product Identities for Even-Two Multiple Harmonic Star Blocks

This module proves finite interval and infinite tail generating product identities for multiple
harmonic star sums and multiple zeta star values evaluated on blocks of twos $\{2\}^l$, their
specialization via Euler's sine product formula to $\frac{\pi z}{\sin(\pi z)}$, sharp power-of-tail
and strict $1 / n^l$ bounds on shifted $\{2\}^l$ star sums, and the classical evaluations
$\zeta(\{2\}^m) = \frac{\pi^{2m}}{(2m+1)!}$ and $\zeta^\star(\{2\}^m) = -2\,\zeta(\overline{2m})$.

## Main declarations

- `MultipleZeta.summable_norm_unsignedHarmonicStarIcc_replicate_two`,
  `MultipleZeta.hasSum_unsignedHarmonicStarIcc_replicate_two`: finite interval product generating
  identity $\sum_{l=0}^\infty H_{n, m}^\star(\{2\}^l)\,z^{2l} = \prod_{k=m}^n (1 - z^2/k^2)^{-1}$
- `MultipleZeta.multipliable_one_sub_div_sq`, `MultipleZeta.tprod_one_sub_div_sq_ne_zero`,
  `MultipleZeta.hasSum_unsignedZetaStarFrom_replicate_two`,
  `MultipleZeta.hasSum_multipleZetaStar_replicate_two`: infinite tail product convergence,
  nonvanishing, and generating series identity
- `MultipleZeta.tprod_one_sub_div_sq_one_inv_eq_pi_mul_div_sin`,
  `MultipleZeta.hasSum_multipleZetaStar_replicate_two_sin`,
  `MultipleZeta.tprod_inv_one_sub_div_sq_real`,
  `MultipleZeta.hasSum_multipleZetaStar_replicate_two_real_sin`: complex and real Euler sine
  generating series at $m = 1$
- `MultipleZeta.unsignedZetaStarFrom_succ_replicate_two_le`,
  `MultipleZeta.tsum_one_div_nat_add_sq_lt`,
  `MultipleZeta.unsignedZetaStarFrom_succ_replicate_two_lt`: power-of-tail and strict $1 / n^l$
  tail bounds
- `MultipleZeta.multipleZeta_replicate_two`,
  `MultipleZeta.multipleZetaStar_replicate_two_eq_neg_two_mul_eulerSum`: explicit evaluations
  $\zeta(\{2\}^m) = \frac{\pi^{2m}}{(2m+1)!}$ and $\zeta^\star(\{2\}^m) = -2\,\zeta(\overline{2m})$
-/

@[expose] public section

namespace MultipleZeta

section GeneratingProducts

open Filter Finset
open scoped Topology

private lemma one_le_mem_replicate_two (l : ℕ) : ∀ c ∈ List.replicate l 2, 1 ≤ c := by
  intro c hc
  rw [List.eq_of_mem_replicate hc]
  omega

private lemma two_le_head_replicate_two (l : ℕ) (hne : List.replicate l 2 ≠ []) :
    2 ≤ (List.replicate l 2).head hne := by
  cases l with
  | zero => exact (hne rfl).elim
  | succ _ => simp

private lemma norm_sq_div_succ_sq_lt_one {m n : ℕ} (hle : m ≤ n + 1) {z : ℂ} (hz : ‖z‖ < m) :
    ‖z ^ 2 / ((n + 1 : ℕ) : ℂ) ^ 2‖ < 1 := by
  rw [norm_div, norm_pow, norm_pow, Complex.norm_natCast]
  have hz_lt : ‖z‖ < ((n + 1 : ℕ) : ℝ) := hz.trans_le (by exact_mod_cast hle)
  exact (div_lt_one (by positivity)).mpr (pow_lt_pow_left₀ hz_lt (norm_nonneg z) (by decide))

private lemma unsignedHarmonicStarIcc_replicate_two_mul_pow {m n : ℕ} (hm : 1 ≤ m)
    (hle : m ≤ n + 1) (z : ℂ) (l : ℕ) :
    (unsignedHarmonicStarIcc m (n + 1) (List.replicate l 2) : ℂ) * z ^ (2 * l) =
      ∑ k ∈ Finset.range (l + 1),
        ((unsignedHarmonicStarIcc m n (List.replicate k 2) : ℂ) * z ^ (2 * k)) *
          (z ^ 2 / ((n + 1 : ℕ) : ℂ) ^ 2) ^ (l - k) := by
  rw [unsignedHarmonicStarIcc_replicate_two hm hle l, Nat.add_sub_cancel, Complex.ofReal_sum,
    Finset.sum_mul]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hexp : 2 * k + 2 * (l - k) = 2 * l := by
    have := Finset.mem_range.mp hk
    omega
  rw [div_pow, ← pow_mul, ← pow_mul, Complex.ofReal_mul, Complex.ofReal_div, Complex.ofReal_one,
    Complex.ofReal_pow, Complex.ofReal_natCast, ← hexp, pow_add, div_eq_mul_inv, div_eq_mul_inv]
  ring

/-- Absolute summability of the finite interval generating series
$\sum_{l=0}^\infty H_{n, m}^\star(\{2\}^l) z^{2l}$ when $m \ge 1$ and $\|z\| < m$. -/
theorem summable_norm_unsignedHarmonicStarIcc_replicate_two {m : ℕ} (hm : 1 ≤ m) (n : ℕ)
    {z : ℂ} (hz : ‖z‖ < m) :
    Summable (fun l : ℕ ↦
      ‖(unsignedHarmonicStarIcc m n (List.replicate l 2) : ℂ) * z ^ (2 * l)‖) := by
  have hlt_case : ∀ k : ℕ, k < m → Summable (fun l : ℕ ↦
      ‖(unsignedHarmonicStarIcc m k (List.replicate l 2) : ℂ) * z ^ (2 * l)‖) := by
    intro k hkm
    refine (hasSum_ite_eq 0 (1 : ℝ)).summable.congr fun l ↦ ?_
    rcases eq_or_ne l 0 with rfl | hl
    · simp
    · have hne : List.replicate l 2 ≠ [] := by simp [hl]
      simp [hl, unsignedHarmonicStarIcc_of_lt_of_ne_nil hkm hne]
  induction n with
  | zero => exact hlt_case 0 (by omega)
  | succ n ih =>
    by_cases hlt : n + 1 < m
    · exact hlt_case (n + 1) hlt
    · have hle : m ≤ n + 1 := Nat.not_lt.mp hlt
      have hg : Summable (fun j : ℕ ↦ ‖(z ^ 2 / ((n + 1 : ℕ) : ℂ) ^ 2) ^ j‖) :=
        (summable_geometric_of_lt_one (norm_nonneg _)
          (norm_sq_div_succ_sq_lt_one hle hz)).congr fun j ↦ (norm_pow _ j).symm
      refine (summable_norm_sum_mul_range_of_summable_norm ih hg).congr fun l ↦ ?_
      rw [← unsignedHarmonicStarIcc_replicate_two_mul_pow hm hle z l]

/-- Finite interval product generating identity for blocks of twos ($m \ge 1$, $\|z\| < m$):
$\sum_{l=0}^\infty H_{n, m}^\star(\{2\}^l)\,z^{2l} = \prod_{k=m}^n (1 - z^2 / k^2)^{-1}.$ -/
theorem hasSum_unsignedHarmonicStarIcc_replicate_two {m : ℕ} (hm : 1 ≤ m) (n : ℕ)
    {z : ℂ} (hz : ‖z‖ < m) :
    HasSum
      (fun l : ℕ ↦ (unsignedHarmonicStarIcc m n (List.replicate l 2) : ℂ) * z ^ (2 * l))
      (∏ k ∈ Finset.Icc m n, (1 - z ^ 2 / (k : ℂ) ^ 2)⁻¹) := by
  have hlt_case : ∀ k : ℕ, k < m → HasSum
      (fun l : ℕ ↦ (unsignedHarmonicStarIcc m k (List.replicate l 2) : ℂ) * z ^ (2 * l))
      (∏ j ∈ Finset.Icc m k, (1 - z ^ 2 / (j : ℂ) ^ 2)⁻¹) := by
    intro k hkm
    rw [Finset.Icc_eq_empty_of_lt hkm, Finset.prod_empty]
    refine (hasSum_ite_eq 0 (1 : ℂ)).congr_fun fun l ↦ ?_
    rcases eq_or_ne l 0 with rfl | hl
    · simp
    · have hne : List.replicate l 2 ≠ [] := by simp [hl]
      simp [hl, unsignedHarmonicStarIcc_of_lt_of_ne_nil hkm hne]
  induction n with
  | zero => exact hlt_case 0 (by omega)
  | succ n ih =>
    by_cases hlt : n + 1 < m
    · exact hlt_case (n + 1) hlt
    · have hle : m ≤ n + 1 := Nat.not_lt.mp hlt
      have hnorm := norm_sq_div_succ_sq_lt_one hle hz
      have hf_norm := summable_norm_unsignedHarmonicStarIcc_replicate_two hm n hz
      have hg_norm : Summable (fun j : ℕ ↦ ‖(z ^ 2 / ((n + 1 : ℕ) : ℂ) ^ 2) ^ j‖) :=
        (summable_geometric_of_lt_one (norm_nonneg _) hnorm).congr fun j ↦ (norm_pow _ j).symm
      have hcauchy := hasSum_sum_range_mul_of_summable_norm hf_norm hg_norm
      rw [ih.tsum_eq, (hasSum_geometric_of_norm_lt_one hnorm).tsum_eq,
        ← Finset.prod_Icc_succ_top hle (fun k : ℕ ↦ (1 - z ^ 2 / (k : ℂ) ^ 2)⁻¹)] at hcauchy
      exact hcauchy.congr_fun fun l ↦
        unsignedHarmonicStarIcc_replicate_two_mul_pow hm hle z l

/-- Convergence of the infinite tail product $\prod_{k=0}^\infty (1 - z^2 / (k + m)^2)$ for
$m \ge 1$ and $z \in \mathbb{C}$. -/
theorem multipliable_one_sub_div_sq {m : ℕ} (hm : 1 ≤ m) (z : ℂ) :
    Multipliable (fun k : ℕ ↦ 1 - z ^ 2 / ((k + m : ℕ) : ℂ) ^ 2) := by
  refine multipliable_one_sub_of_summable ?_
  have hp : Summable (fun k : ℕ ↦ ‖z‖ ^ 2 * (1 / ((k + 1 : ℕ) : ℝ) ^ 2)) :=
    (((summable_nat_add_iff 1).mpr (Real.summable_nat_pow_inv.mpr one_lt_two)).mul_left
      (‖z‖ ^ 2)).congr fun k ↦ by simp [one_div]
  refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun k ↦ ?_) hp
  rw [norm_div, norm_pow, norm_pow, Complex.norm_natCast, div_eq_mul_inv, ← one_div]
  refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg ‖z‖)
  have hle : ((k + 1 : ℕ) : ℝ) ≤ ((k + m : ℕ) : ℝ) := by exact_mod_cast Nat.add_le_add_left hm k
  exact one_div_le_one_div_of_le (by positivity) (pow_le_pow_left₀ (by positivity) hle 2)

/-- Nonvanishing of $\prod_{k=0}^\infty (1 - z^2 / (k + m)^2)$ when $m \ge 1$ and $\|z\| < m$. -/
theorem tprod_one_sub_div_sq_ne_zero {m : ℕ} (hm : 1 ≤ m) {z : ℂ} (hz : ‖z‖ < m) :
    ∏' k : ℕ, (1 - z ^ 2 / ((k + m : ℕ) : ℂ) ^ 2) ≠ 0 := by
  have heq : (fun k : ℕ ↦ 1 - z ^ 2 / ((k + m : ℕ) : ℂ) ^ 2) =
      fun k : ℕ ↦ 1 + (-(z ^ 2 / ((k + m : ℕ) : ℂ) ^ 2)) := by
    ext k; ring
  rw [heq]
  refine tprod_one_add_ne_zero_of_summable (fun k ↦ ?_) ?_
  · intro h0
    have h1 : z ^ 2 / ((k + m : ℕ) : ℂ) ^ 2 = 1 := by linear_combination -h0
    have hn : ‖z ^ 2 / ((k + m : ℕ) : ℂ) ^ 2‖ = 1 := by rw [h1, norm_one]
    rw [norm_div, norm_pow, norm_pow, Complex.norm_natCast] at hn
    have hkm_pos : (0 : ℝ) < ((k + m : ℕ) : ℝ) := by
      exact_mod_cast lt_of_lt_of_le hm (Nat.le_add_left m k)
    have hlt : ‖z‖ < ((k + m : ℕ) : ℝ) := hz.trans_le (by exact_mod_cast Nat.le_add_left m k)
    have hdiv : ‖z‖ ^ 2 / ((k + m : ℕ) : ℝ) ^ 2 < 1 :=
      (div_lt_one (pow_pos hkm_pos 2)).mpr (pow_lt_pow_left₀ hlt (norm_nonneg z) (by decide))
    linarith
  · have hp : Summable (fun k : ℕ ↦ ‖z‖ ^ 2 * (((k + m : ℕ) : ℝ) ^ 2)⁻¹) :=
      ((summable_nat_add_iff m).mpr (Real.summable_nat_pow_inv.mpr one_lt_two)).mul_left (‖z‖ ^ 2)
    refine hp.congr fun k ↦ ?_
    rw [norm_neg, norm_div, norm_pow, norm_pow, Complex.norm_natCast, div_eq_mul_inv]

/-- Infinite tail product generating identity for blocks of twos ($m \ge 1$, $\|z\| < m$):
$\sum_{l=0}^\infty H_{\infty, m}^\star(\{2\}^l)\,z^{2l}
  = \left(\prod_{k=0}^\infty \left(1 - \frac{z^2}{(k+m)^2}\right)\right)^{-1}.$ -/
theorem hasSum_unsignedZetaStarFrom_replicate_two {m : ℕ} (hm : 1 ≤ m) {z : ℂ} (hz : ‖z‖ < m) :
    HasSum
      (fun l : ℕ ↦ (unsignedZetaStarFrom m (List.replicate l 2) : ℂ) * z ^ (2 * l))
      ((∏' k : ℕ, (1 - z ^ 2 / ((k + m : ℕ) : ℂ) ^ 2))⁻¹) := by
  have hprod_tendsto : ∀ w : ℂ, ‖w‖ < m →
      Tendsto (fun n : ℕ ↦ ∏ k ∈ Finset.Icc m n, (1 - w ^ 2 / (k : ℂ) ^ 2)⁻¹) atTop
        (𝓝 ((∏' k : ℕ, (1 - w ^ 2 / ((k + m : ℕ) : ℂ) ^ 2))⁻¹)) := by
    intro w hw
    have hinv := ((multipliable_one_sub_div_sq hm w).hasProd.inv₀
      (tprod_one_sub_div_sq_ne_zero hm hw)).tendsto_prod_nat
    have hidx : Tendsto (fun n : ℕ ↦ n + 1 - m) atTop atTop :=
      tendsto_atTop.mpr fun N ↦ eventually_atTop.mpr ⟨N + m, fun n hn ↦ by omega⟩
    refine (hinv.comp hidx).congr' ?_
    filter_upwards [eventually_ge_atTop m] with n hn
    dsimp only [Function.comp_apply]
    rw [← Finset.Ico_add_one_right_eq_Icc, Finset.prod_Ico_eq_prod_range]
    exact Finset.prod_congr rfl fun k _ ↦ by rw [add_comm m k]
  let bound : ℕ → ℝ := fun l ↦ unsignedZetaStarFrom m (List.replicate l 2) * ‖z‖ ^ (2 * l)
  have hbound_nonneg : ∀ l : ℕ, 0 ≤ bound l := fun l ↦
    mul_nonneg (unsignedZetaStarFrom_nonneg m _) (by positivity)
  have hcast_prod : ∀ n : ℕ, (∏ k ∈ Finset.Icc m n, (1 - (‖z‖ : ℂ) ^ 2 / (k : ℂ) ^ 2)⁻¹) =
      ((∏ k ∈ Finset.Icc m n, (1 - ‖z‖ ^ 2 / (k : ℝ) ^ 2)⁻¹ : ℝ) : ℂ) := by
    intro n; push_cast; rfl
  have hbound_sum : Summable bound := by
    have hw_lt : ‖(‖z‖ : ℂ)‖ < m := by simpa using hz
    have hreal_lim : Tendsto
        (fun n : ℕ ↦ ∏ k ∈ Finset.Icc m n, (1 - ‖z‖ ^ 2 / (k : ℝ) ^ 2)⁻¹) atTop
        (𝓝 (Complex.re ((∏' k : ℕ, (1 - (‖z‖ : ℂ) ^ 2 / ((k + m : ℕ) : ℂ) ^ 2))⁻¹))) := by
      refine ((Complex.continuous_re.tendsto _).comp (hprod_tendsto (‖z‖ : ℂ) hw_lt)).congr
        fun n ↦ ?_
      dsimp only [Function.comp_apply]
      rw [hcast_prod n, Complex.ofReal_re]
    refine summable_of_sum_range_le hbound_nonneg
      (c := Complex.re ((∏' k : ℕ, (1 - (‖z‖ : ℂ) ^ 2 / ((k + m : ℕ) : ℂ) ^ 2))⁻¹)) fun N ↦ ?_
    have hpt : Tendsto
        (fun n : ℕ ↦ ∑ l ∈ Finset.range N,
          unsignedHarmonicStarIcc m n (List.replicate l 2) * ‖z‖ ^ (2 * l))
        atTop (𝓝 (∑ l ∈ Finset.range N, bound l)) :=
      tendsto_finsetSum _ fun l _ ↦
        (tendsto_unsignedHarmonicStarIcc hm (one_le_mem_replicate_two l)
          (two_le_head_replicate_two l)).mul_const _
    refine le_of_tendsto_of_tendsto hpt hreal_lim ?_
    filter_upwards with n
    have hhs : HasSum
        (fun l : ℕ ↦ unsignedHarmonicStarIcc m n (List.replicate l 2) * ‖z‖ ^ (2 * l))
        (∏ k ∈ Finset.Icc m n, (1 - ‖z‖ ^ 2 / (k : ℝ) ^ 2)⁻¹) := by
      have hc := Complex.hasSum_re (hasSum_unsignedHarmonicStarIcc_replicate_two hm n hw_lt)
      rw [hcast_prod n, Complex.ofReal_re] at hc
      refine hc.congr_fun fun l ↦ ?_
      have hcast : ((unsignedHarmonicStarIcc m n (List.replicate l 2) : ℂ) * (‖z‖ : ℂ) ^ (2 * l)) =
          ((unsignedHarmonicStarIcc m n (List.replicate l 2) * ‖z‖ ^ (2 * l) : ℝ) : ℂ) := by
        push_cast; rfl
      rw [hcast, Complex.ofReal_re]
    rw [← hhs.tsum_eq]
    exact hhs.summable.sum_le_tsum (Finset.range N) fun l _ ↦
      mul_nonneg (unsignedHarmonicStarIcc_nonneg m n _) (by positivity)
  have htannery : Tendsto
      (fun n : ℕ ↦ ∑' l : ℕ,
        (unsignedHarmonicStarIcc m n (List.replicate l 2) : ℂ) * z ^ (2 * l))
      atTop
      (𝓝 (∑' l : ℕ, (unsignedZetaStarFrom m (List.replicate l 2) : ℂ) * z ^ (2 * l))) := by
    refine tendsto_tsum_of_dominated_convergence hbound_sum (fun l ↦ ?_) ?_
    · exact ((Complex.continuous_ofReal.tendsto _).comp
        (tendsto_unsignedHarmonicStarIcc hm (one_le_mem_replicate_two l)
          (two_le_head_replicate_two l))).mul_const _
    · filter_upwards with n l
      rw [norm_mul, Complex.norm_of_nonneg (unsignedHarmonicStarIcc_nonneg m n _), norm_pow]
      exact mul_le_mul_of_nonneg_right
        (unsignedHarmonicStarIcc_le_unsignedZetaStarFrom hm (one_le_mem_replicate_two l)
          (two_le_head_replicate_two l) n) (by positivity)
  have htannery' := htannery.congr fun n ↦
    (hasSum_unsignedHarmonicStarIcc_replicate_two hm n hz).tsum_eq
  have htsum_eq := tendsto_nhds_unique htannery' (hprod_tendsto z hz)
  have hsum_g : Summable
      (fun l : ℕ ↦ (unsignedZetaStarFrom m (List.replicate l 2) : ℂ) * z ^ (2 * l)) := by
    refine hbound_sum.of_norm_bounded fun l ↦ ?_
    rw [norm_mul, Complex.norm_of_nonneg (unsignedZetaStarFrom_nonneg m _), norm_pow]
  exact htsum_eq ▸ hsum_g.hasSum

/-- Generating series of `MultipleZeta.multipleZetaStar` at blocks of twos for $\|z\| < 1$:
$\sum_{l=0}^\infty \zeta^\star(\{2\}^l)\,z^{2l}
  = \left(\prod_{k=0}^\infty \left(1 - \frac{z^2}{(k+1)^2}\right)\right)^{-1}.$ -/
theorem hasSum_multipleZetaStar_replicate_two {z : ℂ} (hz : ‖z‖ < 1) :
    HasSum
      (fun l : ℕ ↦ (multipleZetaStar (List.replicate l 2) : ℂ) * z ^ (2 * l))
      ((∏' k : ℕ, (1 - z ^ 2 / ((k + 1 : ℕ) : ℂ) ^ 2))⁻¹) := by
  simpa [unsignedZetaStarFrom_one] using
    hasSum_unsignedZetaStarFrom_replicate_two le_rfl (by simpa using hz)

/-- Euler sine formula for the inverse infinite product at $m = 1$ when $z \ne 0$ and $\|z\| < 1$:
$\left(\prod_{k=0}^\infty \left(1 - \frac{z^2}{(k+1)^2}\right)\right)^{-1}
  = \frac{\pi z}{\sin(\pi z)}.$ -/
theorem tprod_one_sub_div_sq_one_inv_eq_pi_mul_div_sin {z : ℂ} (hz0 : z ≠ 0) (hz1 : ‖z‖ < 1) :
    (∏' k : ℕ, (1 - z ^ 2 / ((k + 1 : ℕ) : ℂ) ^ 2))⁻¹ =
      (Real.pi * z) / Complex.sin (Real.pi * z) := by
  have hp_ne : ∏' k : ℕ, (1 - z ^ 2 / ((k + 1 : ℕ) : ℂ) ^ 2) ≠ 0 :=
    tprod_one_sub_div_sq_ne_zero le_rfl (by simpa using hz1)
  have hp_eq : (∏' k : ℕ, (1 - z ^ 2 / ((k + 1 : ℕ) : ℂ) ^ 2)) =
      Complex.sin (Real.pi * z) / (Real.pi * z) := by
    refine (tprod_congr fun i ↦ ?_).trans (euler_sineTerm_tprod hz0)
    simp [sineTerm, sub_eq_add_neg, neg_div]
  have hsin_ne : Complex.sin (Real.pi * z) ≠ 0 := by
    rw [hp_eq] at hp_ne
    exact left_ne_zero_of_mul hp_ne
  refine (eq_div_iff hsin_ne).mpr ?_
  have hpi_ne : (Real.pi : ℂ) * z ≠ 0 :=
    mul_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero) hz0
  have hmul : (∏' k : ℕ, (1 - z ^ 2 / ((k + 1 : ℕ) : ℂ) ^ 2)) * (Real.pi * z) =
      Complex.sin (Real.pi * z) := (div_eq_iff hpi_ne).mp hp_eq.symm |>.symm
  calc
    (∏' k : ℕ, (1 - z ^ 2 / ((k + 1 : ℕ) : ℂ) ^ 2))⁻¹ * Complex.sin (Real.pi * z) =
        (∏' k : ℕ, (1 - z ^ 2 / ((k + 1 : ℕ) : ℂ) ^ 2))⁻¹ *
          ((∏' k : ℕ, (1 - z ^ 2 / ((k + 1 : ℕ) : ℂ) ^ 2)) * (Real.pi * z)) := by rw [hmul]
    _ = Real.pi * z := inv_mul_cancel_left₀ hp_ne (Real.pi * z)

/-- Generating series of $\zeta^\star(\{2\}^l)$ via the complex sine function for $0 < \|z\| < 1$:
$\sum_{l=0}^\infty \zeta^\star(\{2\}^l)\,z^{2l} = \frac{\pi z}{\sin(\pi z)}.$ -/
theorem hasSum_multipleZetaStar_replicate_two_sin {z : ℂ} (hz0 : z ≠ 0) (hz1 : ‖z‖ < 1) :
    HasSum
      (fun l : ℕ ↦ (multipleZetaStar (List.replicate l 2) : ℂ) * z ^ (2 * l))
      ((Real.pi * z) / Complex.sin (Real.pi * z)) := by
  rw [← tprod_one_sub_div_sq_one_inv_eq_pi_mul_div_sin hz0 hz1]
  exact hasSum_multipleZetaStar_replicate_two hz1

/-- Real Euler sine product identity for $0 < q < 1$:
$\prod_{k=0}^\infty \left(1 - \frac{q^2}{(k+1)^2}\right)^{-1} = \frac{\pi q}{\sin(\pi q)}.$ -/
theorem tprod_inv_one_sub_div_sq_real {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) :
    ∏' k : ℕ, (1 - q ^ 2 / ((k + 1 : ℕ) : ℝ) ^ 2)⁻¹ =
      (Real.pi * q) / Real.sin (Real.pi * q) := by
  let f : ℕ → ℝ := fun k ↦ 1 - q ^ 2 / ((k + 1 : ℕ) : ℝ) ^ 2
  have hf_mul : Multipliable f := by
    refine multipliable_one_sub_of_summable ?_
    have hp : Summable (fun k : ℕ ↦ q ^ 2 * (((k + 1 : ℕ) : ℝ) ^ 2)⁻¹) :=
      ((summable_nat_add_iff 1).mpr (Real.summable_nat_pow_inv.mpr one_lt_two)).mul_left (q ^ 2)
    refine hp.congr fun k ↦ ?_
    rw [Real.norm_of_nonneg (by positivity), div_eq_mul_inv]
  have heuler : Tendsto (fun n : ℕ ↦ Real.pi * q * ∏ k ∈ Finset.range n, f k)
      atTop (𝓝 (Real.sin (Real.pi * q))) :=
    (Real.tendsto_euler_sin_prod q).congr fun n ↦ by
      congr 1
      refine Finset.prod_congr rfl fun k _ ↦ ?_
      dsimp only [f]; push_cast; rfl
  have hprod_lim : Tendsto (fun n : ℕ ↦ Real.pi * q * ∏ k ∈ Finset.range n, f k)
      atTop (𝓝 (Real.pi * q * ∏' k, f k)) :=
    hf_mul.hasProd.tendsto_prod_nat.const_mul (Real.pi * q)
  have hsin_eq : Real.pi * q * (∏' k, f k) = Real.sin (Real.pi * q) :=
    tendsto_nhds_unique hprod_lim heuler
  have hsin_pos : 0 < Real.sin (Real.pi * q) :=
    Real.sin_pos_of_pos_of_lt_pi (mul_pos Real.pi_pos hq0) (by nlinarith [Real.pi_pos])
  have hf_ne : (∏' k, f k) ≠ 0 := fun h0 ↦ by
    rw [h0, mul_zero] at hsin_eq; exact hsin_pos.ne hsin_eq
  rw [hf_mul.tprod_inv₀ hf_ne, ← hsin_eq]
  have hpiq : Real.pi * q ≠ 0 := mul_ne_zero Real.pi_ne_zero hq0.ne'
  field_simp

/-- Real generating series of $\zeta^\star(\{2\}^l)$ for $0 < q < 1$:
$\sum_{l=0}^\infty \zeta^\star(\{2\}^l)\,q^{2l} = \frac{\pi q}{\sin(\pi q)}.$ -/
theorem hasSum_multipleZetaStar_replicate_two_real_sin {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) :
    HasSum
      (fun l : ℕ ↦ multipleZetaStar (List.replicate l 2) * q ^ (2 * l))
      ((Real.pi * q) / Real.sin (Real.pi * q)) := by
  have hq_norm : ‖(q : ℂ)‖ < 1 := by rw [Complex.norm_of_nonneg hq0.le]; exact hq1
  have hq_ne : (q : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hq0.ne'
  have hc := Complex.hasSum_re (hasSum_multipleZetaStar_replicate_two_sin hq_ne hq_norm)
  have hcast_rhs : ((Real.pi * (q : ℂ)) / Complex.sin (Real.pi * (q : ℂ))) =
      (((Real.pi * q) / Real.sin (Real.pi * q) : ℝ) : ℂ) := by push_cast; rfl
  rw [hcast_rhs, Complex.ofReal_re] at hc
  refine hc.congr_fun fun l ↦ ?_
  have hcast : ((multipleZetaStar (List.replicate l 2) : ℂ) * (q : ℂ) ^ (2 * l)) =
      ((multipleZetaStar (List.replicate l 2) * q ^ (2 * l) : ℝ) : ℂ) := by push_cast; rfl
  rw [hcast, Complex.ofReal_re]

/-- Power-of-tail upper bound on `MultipleZeta.unsignedZetaStarFrom` at $\{2\}^l$:
$H_{\infty, n+1}^\star(\{2\}^l) \le \left(\sum_{k=0}^\infty \frac{1}{(k + n + 1)^2}\right)^l.$ -/
theorem unsignedZetaStarFrom_succ_replicate_two_le (n l : ℕ) :
    unsignedZetaStarFrom (n + 1) (List.replicate l 2) ≤
      (∑' k : ℕ, 1 / ((k + n + 1 : ℕ) : ℝ) ^ 2) ^ l := by
  have hfin : ∀ N : ℕ, unsignedHarmonicStarIcc (n + 1) N (List.replicate l 2) ≤
      (∑ j ∈ Finset.Icc (n + 1) N, 1 / (j : ℝ) ^ 2) ^ l := by
    intro N
    rw [unsignedHarmonicStarIcc_def]
    have hlen : (List.replicate l 2).length = l := List.length_replicate
    let emb : {k : Fin (List.replicate l 2).length → Finset.Icc (n + 1) N // Antitone k} ↪
        (Fin l → Finset.Icc (n + 1) N) :=
      ⟨fun k i ↦ k.val (i.cast hlen.symm),
        fun k₁ k₂ h ↦ Subtype.ext (funext fun i ↦ by simpa using congrFun h (i.cast hlen))⟩
    have hle_sum :
        (∑ k : {k : Fin (List.replicate l 2).length → Finset.Icc (n + 1) N // Antitone k},
          ∏ i : Fin (List.replicate l 2).length,
            1 / (((k.val i : ℕ) : ℝ) ^ (List.replicate l 2)[i])) ≤
        ∑ f : Fin l → Finset.Icc (n + 1) N,
          ∏ i : Fin l, 1 / (((f i : ℕ) : ℝ) ^ 2) := by
      have hmap :
          (∑ k : {k : Fin (List.replicate l 2).length → Finset.Icc (n + 1) N // Antitone k},
            ∏ i : Fin (List.replicate l 2).length,
              1 / (((k.val i : ℕ) : ℝ) ^ (List.replicate l 2)[i])) =
          ∑ f ∈ Finset.univ.map emb, ∏ i : Fin l, 1 / (((f i : ℕ) : ℝ) ^ 2) := by
        rw [Finset.sum_map]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [← (finCongr hlen).prod_comp]
        refine Finset.prod_congr rfl fun i _ ↦ ?_
        change 1 / (((k.val i : ℕ) : ℝ) ^ (List.replicate l 2)[i]) =
          1 / (((k.val i : ℕ) : ℝ) ^ 2)
        rw [Fin.getElem_fin, List.getElem_replicate]
      rw [hmap]
      exact Finset.sum_le_univ_sum_of_nonneg fun _ ↦ Finset.prod_nonneg fun _ _ ↦ by positivity
    refine hle_sum.trans (le_of_eq ?_)
    refine (Fintype.prod_sum
      (Function.const (Fin l) fun j : Finset.Icc (n + 1) N ↦ 1 / ((j : ℕ) : ℝ) ^ 2)).symm.trans ?_
    dsimp only [Function.const_apply]
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    congr 1
    exact Finset.sum_attach (Finset.Icc (n + 1) N) fun j : ℕ ↦ 1 / (j : ℝ) ^ 2
  have hsum_tail : Summable (fun k : ℕ ↦ 1 / ((k + n + 1 : ℕ) : ℝ) ^ 2) := by
    have hp := (summable_nat_add_iff (n + 1)).mpr (Real.summable_nat_pow_inv.mpr one_lt_two)
    exact hp.congr fun k ↦ by simp [one_div, Nat.add_assoc]
  have hrhs_tendsto : Tendsto (fun N : ℕ ↦ (∑ j ∈ Finset.Icc (n + 1) N, 1 / (j : ℝ) ^ 2) ^ l)
      atTop (𝓝 ((∑' k : ℕ, 1 / ((k + n + 1 : ℕ) : ℝ) ^ 2) ^ l)) := by
    refine Tendsto.pow ?_ l
    have hidx : Tendsto (fun N : ℕ ↦ N + 1 - (n + 1)) atTop atTop :=
      tendsto_atTop.mpr fun M ↦ eventually_atTop.mpr ⟨M + n + 1, fun N hN ↦ by omega⟩
    refine (hsum_tail.hasSum.tendsto_sum_nat.comp hidx).congr' ?_
    filter_upwards [eventually_ge_atTop (n + 1)] with N hN
    dsimp only [Function.comp_apply]
    rw [← Finset.Ico_add_one_right_eq_Icc, Finset.sum_Ico_eq_sum_range]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hk : n + 1 + k = k + n + 1 := by omega
    rw [hk]
  exact le_of_tendsto_of_tendsto
    (tendsto_unsignedHarmonicStarIcc (Nat.le_add_left 1 n) (one_le_mem_replicate_two l)
      (two_le_head_replicate_two l))
    hrhs_tendsto (Eventually.of_forall hfin)

/-- Strict telescoping tail bound $\sum_{k=0}^\infty \frac{1}{(k + n + 1)^2} < \frac{1}{n}$ for
$n \ge 1$. -/
theorem tsum_one_div_nat_add_sq_lt {n : ℕ} (hn : 1 ≤ n) :
    ∑' k : ℕ, 1 / ((k + n + 1 : ℕ) : ℝ) ^ 2 < 1 / (n : ℝ) := by
  let g : ℕ → ℝ := fun k ↦ 1 / ((k + n : ℕ) : ℝ) - 1 / ((k + 1 + n : ℕ) : ℝ)
  have hg_nonneg : ∀ k : ℕ, 0 ≤ g k := by
    intro k
    dsimp only [g]
    refine sub_nonneg.mpr (one_div_le_one_div_of_le ?_ ?_)
    · exact_mod_cast (by omega : 0 < k + n)
    · exact_mod_cast (by omega : k + n ≤ k + 1 + n)
  have hg_hasSum : HasSum g (1 / (n : ℝ)) := by
    rw [hasSum_iff_tendsto_nat_of_nonneg hg_nonneg]
    have htel : ∀ N : ℕ, ∑ k ∈ Finset.range N, g k =
        1 / (n : ℝ) - 1 / ((N + n : ℕ) : ℝ) := fun N ↦ by
      simpa [g, Nat.zero_add] using
        Finset.sum_range_sub' (fun k : ℕ ↦ 1 / ((k + n : ℕ) : ℝ)) N
    simp_rw [htel]
    have hzero : Tendsto (fun N : ℕ ↦ (1 : ℝ) / ((N + n : ℕ) : ℝ)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.comp
        (tendsto_atTop.mpr fun M ↦ eventually_atTop.mpr ⟨M, fun N hN ↦ by omega⟩))
    have hsub := (tendsto_const_nhds (x := 1 / (n : ℝ))).sub hzero
    rwa [sub_zero] at hsub
  rw [← hg_hasSum.tsum_eq]
  refine Summable.tsum_lt_tsum_of_nonneg (i := 0) (fun _ ↦ by positivity) (fun k ↦ ?_) ?_
    hg_hasSum.summable
  · dsimp only [g]
    set a : ℝ := ((k + n : ℕ) : ℝ)
    have ha_pos : 0 < a := by dsimp only [a]; exact_mod_cast (by omega : 0 < k + n)
    have hkn1 : ((k + 1 + n : ℕ) : ℝ) = a + 1 := by dsimp only [a]; push_cast; ring
    have hkn1' : ((k + n + 1 : ℕ) : ℝ) = a + 1 := by dsimp only [a]; push_cast; ring
    rw [hkn1, hkn1']
    have hdiff : 1 / a - 1 / (a + 1) = 1 / (a * (a + 1)) := by field_simp; ring
    rw [hdiff]
    exact one_div_le_one_div_of_le (by positivity) (by nlinarith)
  · dsimp only [g]
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
    have h0n : ((0 + n : ℕ) : ℝ) = (n : ℝ) := by push_cast; ring
    have h1n : ((0 + 1 + n : ℕ) : ℝ) = (n : ℝ) + 1 := by push_cast; ring
    have hn1 : ((0 + n + 1 : ℕ) : ℝ) = (n : ℝ) + 1 := by push_cast; ring
    rw [h0n, h1n, hn1]
    have hdiff : 1 / (n : ℝ) - 1 / ((n : ℝ) + 1) = 1 / ((n : ℝ) * ((n : ℝ) + 1)) := by
      field_simp; ring
    rw [hdiff]
    exact one_div_lt_one_div_of_lt (by positivity) (by nlinarith)

/-- Strict $1 / n^l$ tail bound on `MultipleZeta.unsignedZetaStarFrom` at $\{2\}^l$ for $n \ge 1$
and $l \ge 1$: $H_{\infty, n+1}^\star(\{2\}^l) < \frac{1}{n^l}$. -/
theorem unsignedZetaStarFrom_succ_replicate_two_lt {n l : ℕ} (hn : 1 ≤ n) (hl : 1 ≤ l) :
    unsignedZetaStarFrom (n + 1) (List.replicate l 2) < 1 / (n : ℝ) ^ l := by
  have hpow : (∑' k : ℕ, 1 / ((k + n + 1 : ℕ) : ℝ) ^ 2) ^ l < (1 / (n : ℝ)) ^ l :=
    pow_lt_pow_left₀ (tsum_one_div_nat_add_sq_lt hn)
      (tsum_nonneg fun _ ↦ by positivity) (by omega)
  rw [one_div_pow] at hpow
  exact (unsignedZetaStarFrom_succ_replicate_two_le n l).trans_lt hpow

end GeneratingProducts

section BlockOfTwosEvaluations

open Filter Finset
open scoped Topology

/-- Uniqueness of coefficients for real even power series $\sum_{m=0}^\infty a_m q^{2m}$ converging
to a common sum function $g(q)$ on $(0, 1)$. -/
theorem eq_of_hasSum_mul_pow_two_mul {a b : ℕ → ℝ} {g : ℝ → ℝ}
    (ha : ∀ {q : ℝ}, 0 < q → q < 1 → HasSum (fun m : ℕ ↦ a m * q ^ (2 * m)) (g q))
    (hb : ∀ {q : ℝ}, 0 < q → q < 1 → HasSum (fun m : ℕ ↦ b m * q ^ (2 * m)) (g q))
    (m : ℕ) : a m = b m := by
  let c : ℕ → ℝ := fun k ↦ a k - b k
  have hc : ∀ {q : ℝ}, 0 < q → q < 1 → HasSum (fun k : ℕ ↦ c k * q ^ (2 * k)) 0 :=
    fun hq0 hq1 ↦ by simpa [c, sub_mul] using (ha hq0 hq1).sub (hb hq0 hq1)
  have hhalf_sum : Summable (fun k : ℕ ↦ ‖c k * (1 / 2 : ℝ) ^ (2 * k)‖) :=
    summable_norm_iff.mpr (hc (by norm_num) (by norm_num)).summable
  suffices hzero : ∀ k : ℕ, c k = 0 by exact sub_eq_zero.mp (hzero m)
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    have htail_zero : ∀ {q : ℝ}, 0 < q → q < 1 →
        (∑' j : ℕ, c (j + k) * q ^ (2 * j)) = 0 := by
      intro q hq0 hq1
      have hsplit := Summable.sum_add_tsum_nat_add k (hc hq0 hq1).summable
      rw [(hc hq0 hq1).tsum_eq,
        Finset.sum_eq_zero (fun i hi ↦ by simp [ih i (Finset.mem_range.mp hi)]), zero_add] at hsplit
      have hfactor : (∑' j : ℕ, c (j + k) * q ^ (2 * (j + k))) =
          q ^ (2 * k) * ∑' j : ℕ, c (j + k) * q ^ (2 * j) := by
        rw [← tsum_mul_left]
        refine tsum_congr fun j ↦ ?_
        have hexp : 2 * (j + k) = 2 * k + 2 * j := by omega
        rw [hexp, pow_add]; ring
      rw [hfactor] at hsplit
      exact (mul_eq_zero.mp hsplit).resolve_left (pow_ne_zero (2 * k) hq0.ne')
    let qSeq : ℕ → ℝ := fun N ↦ 1 / (2 * ((N : ℝ) + 1))
    have hq_pos : ∀ N : ℕ, 0 < qSeq N := fun N ↦ by dsimp only [qSeq]; positivity
    have hq_le : ∀ N : ℕ, qSeq N ≤ 1 / 2 := fun N ↦ by
      dsimp only [qSeq]
      exact one_div_le_one_div_of_le (by norm_num) (by linarith [Nat.cast_nonneg (α := ℝ) N])
    have hq_lt : ∀ N : ℕ, qSeq N < 1 := fun N ↦ (hq_le N).trans_lt (by norm_num)
    have hq_tendsto : Tendsto qSeq atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (Tendsto.const_mul_atTop (by norm_num : (0 : ℝ) < 2)
        (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds))
    have hdom : Summable (fun j : ℕ ↦ (2 : ℝ) ^ (2 * k) *
        ‖c (j + k) * (1 / 2 : ℝ) ^ (2 * (j + k))‖) :=
      (((summable_nat_add_iff k).mpr hhalf_sum)).mul_left ((2 : ℝ) ^ (2 * k))
    have htannery : Tendsto (fun N : ℕ ↦ ∑' j : ℕ, c (j + k) * (qSeq N) ^ (2 * j))
        atTop (𝓝 (∑' j : ℕ, c (j + k) * (0 : ℝ) ^ (2 * j))) := by
      refine tendsto_tsum_of_dominated_convergence hdom
        (fun j ↦ (hq_tendsto.pow (2 * j)).const_mul (c (j + k))) ?_
      filter_upwards with N j
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos (pow_pos (hq_pos N) _),
        Real.norm_eq_abs, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < (1 / 2 : ℝ) ^ _)]
      have hpow_le : (qSeq N) ^ (2 * j) ≤ (1 / 2 : ℝ) ^ (2 * j) :=
        pow_le_pow_left₀ (hq_pos N).le (hq_le N) (2 * j)
      have hpow_eq : (2 : ℝ) ^ (2 * k) * (|c (j + k)| * (1 / 2 : ℝ) ^ (2 * (j + k))) =
          |c (j + k)| * (1 / 2 : ℝ) ^ (2 * j) := by
        have hexp : 2 * (j + k) = 2 * k + 2 * j := by omega
        have hcancel : (2 : ℝ) ^ (2 * k) * (1 / 2 : ℝ) ^ (2 * k) = 1 := by
          rw [← mul_pow]; norm_num
        rw [hexp, pow_add]
        calc
          (2 : ℝ) ^ (2 * k) * (|c (j + k)| * ((1 / 2 : ℝ) ^ (2 * k) * (1 / 2 : ℝ) ^ (2 * j))) =
              ((2 : ℝ) ^ (2 * k) * (1 / 2 : ℝ) ^ (2 * k)) *
                (|c (j + k)| * (1 / 2 : ℝ) ^ (2 * j)) := by ring
          _ = |c (j + k)| * (1 / 2 : ℝ) ^ (2 * j) := by rw [hcancel, one_mul]
      rw [hpow_eq]
      exact mul_le_mul_of_nonneg_left hpow_le (abs_nonneg _)
    have hconst : Tendsto (fun N : ℕ ↦ ∑' j : ℕ, c (j + k) * (qSeq N) ^ (2 * j)) atTop (𝓝 0) := by
      simp_rw [fun N ↦ htail_zero (hq_pos N) (hq_lt N)]
      exact tendsto_const_nhds
    have hlim_eq := tendsto_nhds_unique htannery hconst
    have htsum_zero : (∑' j : ℕ, c (j + k) * (0 : ℝ) ^ (2 * j)) = c k := by
      rw [tsum_eq_single 0]
      · simp
      · intro j hj
        have h2j : 2 * j ≠ 0 := by omega
        simp [zero_pow h2j]
    linarith

/-- Finite polynomial generating identity for strict multiple harmonic sums on blocks of positive
weight $2$:
$\sum_{m=0}^n (-1)^m H_n(\{2\}^m)\,q^{2m}
  = \prod_{k=0}^{n-1} \left(1 - \frac{q^2}{(k + 1)^2}\right).$ -/
theorem sum_neg_one_pow_mul_multipleHarmonic_replicate_pos_two (n : ℕ) (q : ℝ) :
    (∑ m ∈ Finset.range (n + 1),
      ((-1 : ℝ) ^ m * multipleHarmonic n (List.replicate m (SignedIndex.pos 2))) * q ^ (2 * m)) =
    ∏ k ∈ Finset.range n, (1 - q ^ 2 / ((k + 1 : ℕ) : ℝ) ^ 2) := by
  set x₂ : SignedIndex := SignedIndex.pos 2
  have hstep : ∀ (n m : ℕ),
      multipleHarmonic (n + 1) (List.replicate (m + 1) x₂) =
        multipleHarmonic n (List.replicate (m + 1) x₂) +
          (1 / ((n + 1 : ℕ) : ℝ) ^ 2) * multipleHarmonic n (List.replicate m x₂) := by
    intro n m
    rw [multipleHarmonic_def, multipleHarmonic_def, multipleHarmonic_def]
    dsimp only [List.replicate_succ, List.length_cons]
    let e : ({k : Fin ((List.replicate m x₂).length + 1) → Fin n // StrictAnti k} ⊕
        {k : Fin (List.replicate m x₂).length → Fin n // StrictAnti k}) ≃
        {k : Fin ((List.replicate m x₂).length + 1) → Fin (n + 1) // StrictAnti k} :=
      { toFun := fun s ↦ match s with
          | Sum.inl k =>
            ⟨fun i ↦ Fin.castSucc (k.val i),
              fun _ _ hij ↦ Fin.castSucc_lt_castSucc_iff.mpr (k.property hij)⟩
          | Sum.inr k =>
            ⟨Fin.cons (Fin.last n) (fun i ↦ Fin.castSucc (k.val i)), by
              intro i₁ i₂
              refine Fin.cases ?_ (fun i₁' ↦ ?_) i₁ <;>
                refine Fin.cases ?_ (fun i₂' ↦ ?_) i₂ <;> intro hij
              · exact (lt_irrefl _ hij).elim
              · rw [Fin.cons_zero, Fin.cons_succ]
                exact Fin.castSucc_lt_last (k.val i₂')
              · exact (not_lt_of_gt (Fin.succ_pos i₁') hij).elim
              · rw [Fin.cons_succ, Fin.cons_succ]
                exact Fin.castSucc_lt_castSucc_iff.mpr (k.property (Fin.succ_lt_succ_iff.mp hij))⟩
        invFun := fun k ↦
          if h : (k.val 0 : ℕ) < n then
            Sum.inl ⟨fun i ↦ ⟨(k.val i : ℕ), lt_of_le_of_lt (k.property.antitone
                (Fin.zero_le i)) h⟩,
              fun _ _ hij ↦ k.property hij⟩
          else
            Sum.inr ⟨fun i ↦ ⟨(k.val i.succ : ℕ),
                lt_of_lt_of_le (k.property (Fin.succ_pos i)) (Nat.lt_succ_iff.mp (k.val 0).isLt)⟩,
              fun _ _ hij ↦ k.property (Fin.succ_lt_succ_iff.mpr hij)⟩
        left_inv := fun s ↦ by
          rcases s with k | k
          · have h : (k.val 0 : ℕ) < n := (k.val 0).isLt
            simp [h]
          · simp
        right_inv := fun k ↦ by
          by_cases h : (k.val 0 : ℕ) < n
          · simp [h]
          · simp only [h, ↓reduceDIte]
            have h0 : k.val 0 = Fin.last n := by
              have hle : (k.val 0 : ℕ) ≤ n := Nat.lt_succ_iff.mp (k.val 0).isLt
              exact Fin.ext (by rw [Fin.val_last]; omega)
            refine Subtype.ext (funext fun i ↦ ?_)
            refine Fin.cases ?_ (fun _ ↦ rfl) i
            exact h0.symm }
    rw [← e.sum_comp, Fintype.sum_sum_type]
    congr 1
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Fin.prod_univ_succ]
    simp [e, x₂]
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.prod_range_succ, ← ih, Finset.sum_range_succ' _ (n + 1)]
    simp only [List.replicate_zero, multipleHarmonic_nil, pow_zero, mul_one, one_mul]
    have hsum_step :
        (∑ m ∈ Finset.range (n + 1),
          ((-1 : ℝ) ^ (m + 1) * multipleHarmonic (n + 1) (List.replicate (m + 1) x₂)) *
            q ^ (2 * (m + 1))) =
        (∑ m ∈ Finset.range (n + 1),
          ((-1 : ℝ) ^ (m + 1) * multipleHarmonic n (List.replicate (m + 1) x₂)) *
            q ^ (2 * (m + 1))) -
        (q ^ 2 / ((n + 1 : ℕ) : ℝ) ^ 2) *
          ∑ m ∈ Finset.range (n + 1),
            ((-1 : ℝ) ^ m * multipleHarmonic n (List.replicate m x₂)) * q ^ (2 * m) := by
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      rw [hstep n m]
      have hexp : 2 * (m + 1) = 2 * m + 2 := by omega
      rw [hexp, pow_add, pow_succ (-1 : ℝ)]
      ring
    rw [hsum_step]
    have hvanish : multipleHarmonic n (List.replicate (n + 1) x₂) = 0 :=
      multipleHarmonic_of_lt_length (by simp)
    have htrim :
        (∑ m ∈ Finset.range (n + 1),
          ((-1 : ℝ) ^ (m + 1) * multipleHarmonic n (List.replicate (m + 1) x₂)) *
            q ^ (2 * (m + 1))) + 1 =
        ∑ m ∈ Finset.range (n + 1),
          ((-1 : ℝ) ^ m * multipleHarmonic n (List.replicate m x₂)) * q ^ (2 * m) := by
      rw [Finset.sum_range_succ, hvanish, mul_zero, zero_mul, add_zero]
      symm
      rw [Finset.sum_range_succ' _ n]
      simp [add_comm]
    linarith

/-- Real Euler sine generating series for `MultipleZeta.multipleZeta` on blocks of twos $\{2\}^m$
for $0 < q < 1$:
$\sum_{m=0}^\infty (-1)^m\,\zeta(\{2\}^m)\,q^{2m} = \frac{\sin(\pi q)}{\pi q}.$ -/
theorem hasSum_neg_one_pow_mul_multipleZeta_replicate_two_real_sin
    {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) :
    HasSum
      (fun m : ℕ ↦ ((-1 : ℝ) ^ m * multipleZeta (List.replicate m 2)) * q ^ (2 * m))
      (Real.sin (Real.pi * q) / (Real.pi * q)) := by
  let x₂ : SignedIndex := SignedIndex.pos 2
  have hle_star : ∀ (n m : ℕ),
      0 ≤ multipleHarmonic n (List.replicate m x₂) ∧
        multipleHarmonic n (List.replicate m x₂) ≤ multipleZetaStar (List.replicate m 2) := by
    intro n m
    have hnonneg : 0 ≤ multipleHarmonic n (List.replicate m x₂) := by
      rw [multipleHarmonic_def]
      exact Finset.sum_nonneg fun _ _ ↦ Finset.prod_nonneg fun _ _ ↦ by
        simp only [Fin.getElem_fin, List.getElem_replicate, x₂, SignedIndex.pos_sgn]
        positivity
    refine ⟨hnonneg, le_trans ?_
      (unsignedHarmonicStar_le_multipleZetaStar (one_le_mem_replicate_two m)
        (two_le_head_replicate_two m) n)⟩
    rw [multipleHarmonic_def, unsignedHarmonicStar_def]
    have hlen : (List.replicate m x₂).length = (List.replicate m 2).length := by simp
    let emb : {k : Fin (List.replicate m x₂).length → Fin n // StrictAnti k} ↪
        {k : Fin (List.replicate m 2).length → Fin n // Antitone k} :=
      ⟨fun k ↦ ⟨fun i ↦ k.val (i.cast hlen.symm), fun _ _ hij ↦ k.property.antitone hij⟩,
        fun k₁ k₂ h ↦ Subtype.ext (funext fun i ↦ by
          simpa using congrFun (Subtype.mk.inj h) (i.cast hlen))⟩
    have hmap :
        (∑ k : {k : Fin (List.replicate m x₂).length → Fin n // StrictAnti k},
          ∏ i : Fin (List.replicate m x₂).length,
            (List.replicate m x₂)[i].sgn ^ ((k.val i : ℕ) + 1) /
              (((k.val i : ℕ) + 1 : ℝ) ^ (List.replicate m x₂)[i].abs)) =
        ∑ k ∈ Finset.univ.map emb,
          ∏ i : Fin (List.replicate m 2).length,
            1 / (((k.val i : ℕ) + 1 : ℝ) ^ (List.replicate m 2)[i]) := by
      rw [Finset.sum_map]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [← (finCongr hlen).prod_comp]
      refine Finset.prod_congr rfl fun i _ ↦ ?_
      change (List.replicate m x₂)[i].sgn ^ ((k.val i : ℕ) + 1) /
          (((k.val i : ℕ) + 1 : ℝ) ^ (List.replicate m x₂)[i].abs) =
        1 / (((k.val i : ℕ) + 1 : ℝ) ^ (List.replicate m 2)[(finCongr hlen) i])
      simp [x₂]
    rw [hmap]
    exact Finset.sum_le_univ_sum_of_nonneg fun _ ↦ Finset.prod_nonneg fun _ _ ↦ by positivity
  have hpt_lim : ∀ m : ℕ,
      Tendsto (fun n : ℕ ↦ multipleHarmonic n (List.replicate m x₂))
        atTop (𝓝 (multipleZeta (List.replicate m 2))) := by
    intro m
    have hhead : ∀ hne : List.replicate m x₂ ≠ [], 2 ≤ ((List.replicate m x₂).head hne).abs := by
      cases m with
      | zero => intro hne; exact (hne rfl).elim
      | succ _ => intro _; simp [x₂]
    have hmap_pos : List.replicate m x₂ = (List.replicate m (2 : ℕ+)).map SignedIndex.pos := by
      simp [x₂]
    have hmap_val : (List.replicate m (2 : ℕ+)).map PNat.val = List.replicate m 2 := by simp
    have hhead_pnat : ∀ hne : List.replicate m (2 : ℕ+) ≠ [],
        2 ≤ ((List.replicate m (2 : ℕ+)).head hne : ℕ) := by
      cases m with
      | zero => intro hne; exact (hne rfl).elim
      | succ _ => intro _; simp
    have heq_zeta : (∑' k, eulerSumTerm (List.replicate m x₂) k) =
        multipleZeta (List.replicate m 2) := by
      rw [← eulerSum_eq_tsum hhead, hmap_pos, eulerSum_map_pos_eq_multipleZeta hhead_pnat, hmap_val]
    rw [← heq_zeta]
    exact tendsto_multipleHarmonic hhead
  have hdom_sum : Summable (fun m : ℕ ↦ multipleZetaStar (List.replicate m 2) * q ^ (2 * m)) :=
    (hasSum_multipleZetaStar_replicate_two_real_sin hq0 hq1).summable
  have htannery : Tendsto
      (fun n : ℕ ↦ ∑' m : ℕ,
        ((-1 : ℝ) ^ m * multipleHarmonic n (List.replicate m x₂)) * q ^ (2 * m))
      atTop
      (𝓝 (∑' m : ℕ, ((-1 : ℝ) ^ m * multipleZeta (List.replicate m 2)) * q ^ (2 * m))) := by
    refine tendsto_tsum_of_dominated_convergence hdom_sum
      (fun m ↦ ((hpt_lim m).const_mul ((-1 : ℝ) ^ m)).mul_const (q ^ (2 * m))) ?_
    filter_upwards with n m
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
      abs_of_nonneg (hle_star n m).1, abs_of_pos (pow_pos hq0 (2 * m))]
    exact mul_le_mul_of_nonneg_right (hle_star n m).2 (pow_nonneg hq0.le (2 * m))
  have htsum_fin : ∀ n : ℕ,
      (∑' m : ℕ, ((-1 : ℝ) ^ m * multipleHarmonic n (List.replicate m x₂)) * q ^ (2 * m)) =
        ∏ k ∈ Finset.range n, (1 - q ^ 2 / ((k + 1 : ℕ) : ℝ) ^ 2) := by
    intro n
    rw [tsum_eq_sum (s := Finset.range (n + 1))]
    · exact sum_neg_one_pow_mul_multipleHarmonic_replicate_pos_two n q
    · intro m hm
      have hgt : n < m := Nat.lt_of_not_ge fun hle ↦ hm (Finset.mem_range.mpr (by omega))
      simp [multipleHarmonic_of_lt_length (by simpa using hgt : n < (List.replicate m x₂).length)]
  have hprod_sin : Tendsto
      (fun n : ℕ ↦ ∏ k ∈ Finset.range n, (1 - q ^ 2 / ((k + 1 : ℕ) : ℝ) ^ 2))
      atTop (𝓝 (Real.sin (Real.pi * q) / (Real.pi * q))) := by
    have hpiq : Real.pi * q ≠ 0 := mul_ne_zero Real.pi_ne_zero hq0.ne'
    refine ((Real.tendsto_euler_sin_prod q).div_const (Real.pi * q)).congr fun n ↦ ?_
    rw [mul_div_cancel_left₀ _ hpiq]
    refine Finset.prod_congr rfl fun k _ ↦ ?_
    push_cast; rfl
  simp_rw [htsum_fin] at htannery
  have hval := tendsto_nhds_unique htannery hprod_sin
  have hsum_zeta : Summable
      (fun m : ℕ ↦ ((-1 : ℝ) ^ m * multipleZeta (List.replicate m 2)) * q ^ (2 * m)) := by
    refine hdom_sum.of_norm_bounded fun m ↦ ?_
    have hnonneg_zeta : 0 ≤ multipleZeta (List.replicate m 2) :=
      ge_of_tendsto' (hpt_lim m) fun n ↦ (hle_star n m).1
    have hle_zeta : multipleZeta (List.replicate m 2) ≤ multipleZetaStar (List.replicate m 2) :=
      le_of_tendsto' (hpt_lim m) fun n ↦ (hle_star n m).2
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
      abs_of_nonneg hnonneg_zeta, abs_of_pos (pow_pos hq0 (2 * m))]
    exact mul_le_mul_of_nonneg_right hle_zeta (pow_nonneg hq0.le (2 * m))
  exact hval ▸ hsum_zeta.hasSum

/-- Classical evaluation of the multiple zeta value on a block of twos $\{2\}^m$ for all
$m \in \mathbb{N}$: $\zeta(\{2\}^m) = \frac{\pi^{2m}}{(2m + 1)!}$. -/
theorem multipleZeta_replicate_two (m : ℕ) :
    multipleZeta (List.replicate m 2) = Real.pi ^ (2 * m) / (2 * m + 1).factorial := by
  have hsin_series : ∀ {q : ℝ}, 0 < q → q < 1 →
      HasSum
        (fun k : ℕ ↦ ((-1 : ℝ) ^ k * (Real.pi ^ (2 * k) / (2 * k + 1).factorial)) * q ^ (2 * k))
        (Real.sin (Real.pi * q) / (Real.pi * q)) := by
    intro q hq0 _
    have hpiq : Real.pi * q ≠ 0 := mul_ne_zero Real.pi_ne_zero hq0.ne'
    refine ((Real.hasSum_sin (Real.pi * q)).div_const (Real.pi * q)).congr_fun fun k ↦ ?_
    rw [pow_succ, mul_pow]
    field_simp [hpiq]
  have heq := eq_of_hasSum_mul_pow_two_mul
    (fun hq0 hq1 ↦ hasSum_neg_one_pow_mul_multipleZeta_replicate_two_real_sin hq0 hq1)
    (fun hq0 hq1 ↦ hsin_series hq0 hq1) m
  exact mul_left_cancel₀ (pow_ne_zero m (by norm_num : (-1 : ℝ) ≠ 0)) heq

/-- Real Euler cotangent power-series expansion in terms of even zeta values $\zeta(2k + 2)$
for $0 < q < 1$:
$\sum_{k=0}^\infty \bigl(-2\,\zeta(2k + 2)\bigr)\,q^{2k + 2}
  = \frac{\pi q \cos(\pi q)}{\sin(\pi q)} - 1.$ -/
theorem hasSum_multipleZeta_two_mul_succ_cot {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) :
    HasSum
      (fun k : ℕ ↦ (-2 * multipleZeta [2 * (k + 1)]) * q ^ (2 * (k + 1)))
      (Real.pi * q * Real.cos (Real.pi * q) / Real.sin (Real.pi * q) - 1) := by
  have hcompl : (q : ℂ) ∈ Complex.integerComplement := by
    rintro ⟨n, hn⟩
    have hqn : q = (n : ℝ) := by exact_mod_cast hn.symm
    rcases le_or_gt n 0 with hn0 | hn0
    · have hle0 : (n : ℝ) ≤ 0 := by exact_mod_cast hn0
      linarith
    · have hge1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn0
      linarith
  have hcot_c := cot_series_rep' hcompl
  have hterm : ∀ n : ℕ, 1 / ((q : ℂ) - (n + 1)) + 1 / ((q : ℂ) + (n + 1)) =
      ((2 * q / (q ^ 2 - ((n + 1 : ℕ) : ℝ) ^ 2) : ℝ) : ℂ) := by
    intro n
    have hid := cotTerm_identity hcompl n
    dsimp only [cotTerm] at hid
    rw [hid]
    have hden : ((q : ℂ) + ((n : ℂ) + 1)) * ((q : ℂ) - ((n : ℂ) + 1)) =
        ((q ^ 2 - ((n + 1 : ℕ) : ℝ) ^ 2 : ℝ) : ℂ) := by push_cast; ring
    rw [hden]; push_cast; ring
  simp_rw [hterm, ← Complex.ofReal_tsum] at hcot_c
  have hcot_re := congrArg Complex.re hcot_c
  have hlhs_re : Complex.re (↑Real.pi * Complex.cot (↑Real.pi * (q : ℂ)) - 1 / (q : ℂ)) =
      Real.pi * (Real.cos (Real.pi * q) / Real.sin (Real.pi * q)) - 1 / q := by
    have hc : (↑Real.pi * Complex.cot (↑Real.pi * (q : ℂ)) - 1 / (q : ℂ)) =
        ((Real.pi * (Real.cos (Real.pi * q) / Real.sin (Real.pi * q)) - 1 / q : ℝ) : ℂ) := by
      rw [Complex.cot]; push_cast; rfl
    rw [hc, Complex.ofReal_re]
  rw [hlhs_re, Complex.ofReal_re] at hcot_re
  let F : ℕ → ℕ → ℝ := fun n k ↦ (q ^ 2 / ((n + 1 : ℕ) : ℝ) ^ 2) ^ (k + 1)
  have hF_nonneg : ∀ p : ℕ × ℕ, 0 ≤ F p.1 p.2 := fun _ ↦ by dsimp only [F]; positivity
  have hrow_hasSum : ∀ n : ℕ,
      HasSum (F n) ((q ^ 2 / ((n + 1 : ℕ) : ℝ) ^ 2) / (1 - q ^ 2 / ((n + 1 : ℕ) : ℝ) ^ 2)) := by
    intro n
    have hr0 : 0 ≤ q ^ 2 / ((n + 1 : ℕ) : ℝ) ^ 2 := by positivity
    have hr1 : q ^ 2 / ((n + 1 : ℕ) : ℝ) ^ 2 < 1 := by
      have hlt : q < ((n + 1 : ℕ) : ℝ) := hq1.trans_le (by exact_mod_cast Nat.le_add_left 1 n)
      exact (div_lt_one (by positivity)).mpr (pow_lt_pow_left₀ hlt hq0.le (by decide))
    rw [div_eq_mul_inv (q ^ 2 / ((n + 1 : ℕ) : ℝ) ^ 2)]
    refine ((hasSum_geometric_of_lt_one hr0 hr1).mul_left
      (q ^ 2 / ((n + 1 : ℕ) : ℝ) ^ 2)).congr_fun fun k ↦ ?_
    dsimp only [F]; rw [pow_succ']
  have hrow_sum : Summable (fun n : ℕ ↦
      (q ^ 2 / ((n + 1 : ℕ) : ℝ) ^ 2) / (1 - q ^ 2 / ((n + 1 : ℕ) : ℝ) ^ 2)) := by
    have hq2_lt : q ^ 2 < 1 := by nlinarith
    have hp : Summable (fun n : ℕ ↦ (q ^ 2 / (1 - q ^ 2)) * (1 / ((n + 1 : ℕ) : ℝ) ^ 2)) :=
      (((summable_nat_add_iff 1).mpr (Real.summable_nat_pow_inv.mpr one_lt_two)).mul_left
        (q ^ 2 / (1 - q ^ 2))).congr fun n ↦ by simp [one_div]
    refine Summable.of_nonneg_of_le (fun n ↦ ?_) (fun n ↦ ?_) hp
    · have hr1 : q ^ 2 / ((n + 1 : ℕ) : ℝ) ^ 2 < 1 := by
        have hlt : q < ((n + 1 : ℕ) : ℝ) := hq1.trans_le (by exact_mod_cast Nat.le_add_left 1 n)
        exact (div_lt_one (by positivity)).mpr (pow_lt_pow_left₀ hlt hq0.le (by decide))
      exact div_nonneg (by positivity) (by linarith)
    · have hge1 : (1 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) ^ 2 :=
        one_le_pow₀ (by exact_mod_cast Nat.le_add_left 1 n)
      have hr_le : q ^ 2 / ((n + 1 : ℕ) : ℝ) ^ 2 ≤ q ^ 2 := div_le_self (by positivity) hge1
      have hden_le : 1 - q ^ 2 ≤ 1 - q ^ 2 / ((n + 1 : ℕ) : ℝ) ^ 2 := by linarith
      exact (div_le_div_of_nonneg_left
        (by positivity : 0 ≤ q ^ 2 / ((n + 1 : ℕ) : ℝ) ^ 2) (by linarith) hden_le).trans_eq
        (by ring)
  have hF_uncurry : Summable (Function.uncurry F) :=
    (summable_prod_of_nonneg hF_nonneg).mpr ⟨fun n ↦ (hrow_hasSum n).summable,
      hrow_sum.congr fun n ↦ ((hrow_hasSum n).tsum_eq).symm⟩
  have hcol_hasSum : ∀ k : ℕ,
      HasSum (fun n : ℕ ↦ F n k) (multipleZeta [2 * (k + 1)] * q ^ (2 * (k + 1))) := by
    intro k
    have hp : Summable (fun n : ℕ ↦ 1 / ((n + 1 : ℝ) ^ (2 * (k + 1)))) :=
      ((summable_nat_add_iff 1).mpr
        (Real.summable_nat_pow_inv.mpr (by omega : 1 < 2 * (k + 1)))).congr
        fun n ↦ by simp [one_div]
    rw [multipleZeta_singleton]
    refine (hp.hasSum.mul_right (q ^ (2 * (k + 1)))).congr_fun fun n ↦ ?_
    dsimp only [F]; rw [div_pow, ← pow_mul, ← pow_mul]; push_cast; ring
  have hF_swap : Summable (fun p : ℕ × ℕ ↦ F p.2 p.1) :=
    (Equiv.prodComm ℕ ℕ).summable_iff.mpr hF_uncurry
  have hzeta_sum : Summable (fun k : ℕ ↦ multipleZeta [2 * (k + 1)] * q ^ (2 * (k + 1))) := by
    have hnn_swap : (0 : ℕ × ℕ → ℝ) ≤ (fun p : ℕ × ℕ ↦ F p.2 p.1) :=
      fun _ ↦ by dsimp only [F]; positivity
    exact (((summable_prod_of_nonneg hnn_swap).mp hF_swap).2).congr fun k ↦
      (hcol_hasSum k).tsum_eq
  have hcomm := Summable.tsum_comm' hF_uncurry (fun n ↦ (hrow_hasSum n).summable)
    (fun k ↦ (hcol_hasSum k).summable)
  simp_rw [(hcol_hasSum _).tsum_eq, (hrow_hasSum _).tsum_eq] at hcomm
  have hcot_val : -2 * (∑' k : ℕ, multipleZeta [2 * (k + 1)] * q ^ (2 * (k + 1))) =
      Real.pi * q * Real.cos (Real.pi * q) / Real.sin (Real.pi * q) - 1 := by
    rw [hcomm, ← tsum_mul_left]
    have hcongr : (∑' n : ℕ, -2 *
          ((q ^ 2 / ((n + 1 : ℕ) : ℝ) ^ 2) / (1 - q ^ 2 / ((n + 1 : ℕ) : ℝ) ^ 2))) =
        q * ∑' n : ℕ, 2 * q / (q ^ 2 - ((n + 1 : ℕ) : ℝ) ^ 2) := by
      rw [← tsum_mul_left]
      refine tsum_congr fun n ↦ ?_
      set a : ℝ := ((n + 1 : ℕ) : ℝ) ^ 2
      have ha_ne : a ≠ 0 := by dsimp only [a]; positivity
      have hqa_ne : q ^ 2 - a ≠ 0 := by
        have hlt : q < ((n + 1 : ℕ) : ℝ) := hq1.trans_le (by exact_mod_cast Nat.le_add_left 1 n)
        have hsq : q ^ 2 < a := pow_lt_pow_left₀ hlt hq0.le (by decide)
        linarith
      have h1_ne : 1 - q ^ 2 / a ≠ 0 := fun h0 ↦ hqa_ne (by field_simp [ha_ne] at h0; linarith)
      have haq_ne : -q ^ 2 + a ≠ 0 := fun h0 ↦ hqa_ne (by linarith)
      field_simp [ha_ne, hqa_ne, h1_ne]
      linear_combination mul_inv_cancel₀ haq_ne
    rw [hcongr, ← hcot_re]
    have hq_ne : q ≠ 0 := hq0.ne'
    field_simp [hq_ne]
  rw [← hcot_val]
  exact (hzeta_sum.hasSum.mul_left (-2)).congr_fun fun _ ↦ by ring

/-- Classical evaluation of the multiple zeta star value on a block of twos $\{2\}^m$ in terms of
depth-$1$ alternating Euler sums for $m \ge 1$:
$\zeta^\star(\{2\}^m) = -2\,\zeta(\overline{2m})$. -/
theorem multipleZetaStar_replicate_two_eq_neg_two_mul_eulerSum {m : ℕ} (hm : 1 ≤ m) :
    multipleZetaStar (List.replicate m 2) =
      -2 * eulerSum [SignedIndex.ofNeg (le_trans hm (Nat.le_mul_of_pos_left m zero_lt_two))] := by
  let b : ℕ → ℝ := fun k ↦
    if hk : 1 ≤ k then
      -2 * eulerSum [SignedIndex.ofNeg (le_trans hk (Nat.le_mul_of_pos_left k zero_lt_two))]
    else 1
  have hb_series : ∀ {q : ℝ}, 0 < q → q < 1 →
      HasSum (fun k : ℕ ↦ b k * q ^ (2 * k)) ((Real.pi * q) / Real.sin (Real.pi * q)) := by
    intro q hq0 hq1
    rw [← hasSum_nat_add_iff' 1]
    have hb0 : (∑ i ∈ Finset.range 1, b i * q ^ (2 * i)) = 1 := by simp [b]
    rw [hb0]
    have htrig : 2 * (Real.pi * (q / 2) * Real.cos (Real.pi * (q / 2)) /
          Real.sin (Real.pi * (q / 2)) - 1) -
        (Real.pi * q * Real.cos (Real.pi * q) / Real.sin (Real.pi * q) - 1) =
        (Real.pi * q) / Real.sin (Real.pi * q) - 1 := by
      set α : ℝ := Real.pi * (q / 2)
      have hα_pos : 0 < α := mul_pos Real.pi_pos (half_pos hq0)
      have hα_lt : α < Real.pi / 2 := by dsimp only [α]; nlinarith [Real.pi_pos]
      have hsin_ne : Real.sin α ≠ 0 :=
        (Real.sin_pos_of_pos_of_lt_pi hα_pos (by linarith [Real.pi_pos])).ne'
      have hcos_ne : Real.cos α ≠ 0 :=
        (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], hα_lt⟩).ne'
      have h2α : Real.pi * q = 2 * α := by dsimp only [α]; ring
      rw [h2α, Real.sin_two_mul, Real.cos_two_mul]
      field_simp [hsin_ne, hcos_ne]
      ring
    rw [← htrig]
    have h1 := (hasSum_multipleZeta_two_mul_succ_cot (half_pos hq0) (by linarith)).mul_left 2
    have h2 := hasSum_multipleZeta_two_mul_succ_cot hq0 hq1
    refine (h1.sub h2).congr_fun fun k ↦ ?_
    have hb_succ : b (k + 1) =
        -2 * eulerSum [SignedIndex.ofNeg (by omega : 1 ≤ 2 * (k + 1))] := by simp [b]
    rw [hb_succ, eulerSum_neg_of_two_le (by omega : 2 ≤ 2 * (k + 1)), div_pow]
    have hzpow : (2 : ℝ) ^ (1 - ((2 * (k + 1) : ℕ) : ℤ)) =
        2 / (2 : ℝ) ^ (2 * (k + 1)) := by rw [zpow_sub₀ two_ne_zero, zpow_one, zpow_natCast]
    rw [hzpow]
    have h2pow_ne : (2 : ℝ) ^ (2 * (k + 1)) ≠ 0 := by positivity
    field_simp [h2pow_ne]
    ring
  have heq := eq_of_hasSum_mul_pow_two_mul
    (fun hq0 hq1 ↦ hasSum_multipleZetaStar_replicate_two_real_sin hq0 hq1)
    (fun hq0 hq1 ↦ hb_series hq0 hq1) m
  simpa [b, hm] using heq

end BlockOfTwosEvaluations

end MultipleZeta
