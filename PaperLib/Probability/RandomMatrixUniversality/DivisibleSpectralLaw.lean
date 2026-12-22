module

public import PaperLib.Probability.RandomMatrixUniversality.BrezinHikamiCurve
public import PaperLib.Probability.RandomMatrixUniversality.BulkPoissonLimit
public import PaperLib.Probability.RandomMatrixUniversality.DivisibleWigner

import PaperLib.Probability.RandomMatrixUniversality.BulkLocalLaw
import PaperLib.Probability.RandomMatrixUniversality.LocalSemicircleLaw
import Mathlib.Data.Finset.Sort
import TauCeti.Analysis.Matrix.Eigenvalues.Continuous
import TauCeti.Probability.Distributions.Semicircle.ResolventTransform

/-!
# Divisible Base Spectral Local Law, Combinatorial Moment Bound, and Outer Resolvent Tail

Provides the spectral local-law transfer for `divisibleBase` together with the combinatorial
moment-expansion bound, smooth bulk cutoff `bulkCutoff`, inner/outer resolvent splitting, and
uniform outer resolvent moment bound for `divisibleWigner`:

* `norm_resolventTransform_semicircleReal_sub_bulk_le`: exact bulk Lipschitz stability of the
  standard semicircle Stieltjes transform around `E ∈ (-2, 2)`.
* `divisibleBase_good_spectral_event`: uniform high-probability spectral radius and Biane-band
  empirical Stieltjes approximation for `divisibleBase H P`.
* `pow_sum_le_sum_embedding_prod`: combinatorial expansion bounding `(∑ w j) ^ k` by sums over
  injective tuples `Fin m ↪ Fin N`.
* `bulkCutoff` and its API (`bulkCutoff_def`, `bulkCutoff_nonneg`, `bulkCutoff_le_one`,
  `continuous_bulkCutoff`, `bulkCutoff_eq_one`, `bulkCutoff_eq_zero`,
  `integral_bulkCutoff_div_sq_add_one_le`).
* `im_resolventTransform_bulkScaledZ_le_in_add_out`: deterministic decomposition of
  `Im m_M(E + i / (N ρ))` into a compactly supported inner cutoff sum and an outer resolvent at
  height `L / (N ρ)`.
* `divisibleWigner_outer_resolvent_moment_bound`: uniform `k`-th moment bound for the outer
  resolvent of `divisibleWigner H P` at scale `L = N^(1/16)`.
-/

public section
noncomputable section

open Complex Filter Function MeasureTheory ProbabilityTheory Set TauCeti.Probability
open scoped BigOperators ENNReal Matrix NNReal Topology

namespace ProbabilityTheory

/-! ### Section 1: Exact bulk stability of `m_sc(z)` -/

section BulkSemicircleStability

private lemma pi_mul_stdSemicircleDensity_sq {E : ℝ} (hE : E ∈ Set.Ioo (-2 : ℝ) 2) :
    (Real.pi * stdSemicircleDensity E) ^ 2 = (4 - E ^ 2) / 4 := by
  have hpi : Real.pi * stdSemicircleDensity E = Real.sqrt (4 - E ^ 2) / 2 := by
    rw [stdSemicircleDensity_def]
    field_simp [Real.pi_ne_zero]
  have h4 : 0 ≤ 4 - E ^ 2 := by nlinarith [hE.1, hE.2]
  rw [hpi, div_pow, Real.sq_sqrt h4]
  norm_num

private lemma bulkSemicircleLimit_quad {E : ℝ} (hE : E ∈ Set.Ioo (-2 : ℝ) 2) :
    let m₀ : ℂ := ⟨-E / 2, Real.pi * stdSemicircleDensity E⟩
    m₀ * m₀ + (E : ℂ) * m₀ + 1 = 0 := by
  intro m₀
  have hsq := pi_mul_stdSemicircleDensity_sq hE
  apply Complex.ext
  · simp only [m₀, add_re, mul_re, ofReal_re, ofReal_im, one_re, zero_re]
    nlinarith [hsq]
  · simp only [m₀, add_im, mul_im, ofReal_re, ofReal_im, one_im, zero_im]
    ring

private lemma norm_bulkSemicircleLimit {E : ℝ} (hE : E ∈ Set.Ioo (-2 : ℝ) 2) :
    ‖(⟨-E / 2, Real.pi * stdSemicircleDensity E⟩ : ℂ)‖ = 1 := by
  have hsq := pi_mul_stdSemicircleDensity_sq hE
  have hnsq : Complex.normSq (⟨-E / 2, Real.pi * stdSemicircleDensity E⟩ : ℂ) = 1 := by
    rw [Complex.normSq_apply]
    dsimp only
    nlinarith [hsq]
  rw [Complex.normSq_eq_norm_sq] at hnsq
  nlinarith [norm_nonneg (⟨-E / 2, Real.pi * stdSemicircleDensity E⟩ : ℂ)]

/-- Exact stability of the standard semicircle Stieltjes transform around a bulk energy
`E ∈ (-2, 2)`: `‖m_sc(z) - (-E/2 + i π ρ_sc(E))‖ ≤ ‖z - E‖ / (π ρ_sc(E))`. -/
theorem norm_resolventTransform_semicircleReal_sub_bulk_le
    {E : ℝ} (hE : E ∈ Set.Ioo (-2 : ℝ) 2) {z : ℂ} (hz : 0 < z.im) :
    ‖resolventTransform (semicircleReal 0 1) z -
        (⟨-E / 2, Real.pi * stdSemicircleDensity E⟩ : ℂ)‖ ≤
      ‖z - (E : ℂ)‖ / (Real.pi * stdSemicircleDensity E) := by
  set m := resolventTransform (semicircleReal 0 1) z
  set m₀ : ℂ := ⟨-E / 2, Real.pi * stdSemicircleDensity E⟩
  have hρ_pos : 0 < stdSemicircleDensity E := stdSemicircleDensity_pos_iff.mpr hE
  have hρ₀_pos : 0 < Real.pi * stdSemicircleDensity E := mul_pos Real.pi_pos hρ_pos
  have hm_im : 0 < m.im := im_resolventTransform_pos (IsProbabilityMeasure.ne_zero _) hz
  have hm_norm : ‖m‖ ≤ 1 := norm_resolventTransform_semicircleReal_zero_one_le_one hz
  have hquad_m : m * m + z * m + 1 = 0 := by
    simpa [m] using resolventTransform_semicircleReal_quadratic_eq_zero (a := 0) (v := 1) (z := z)
      (by rintro ⟨x, -, rfl⟩; exact hz.ne' (by simp))
  have hquad_m₀ : m₀ * m₀ + (E : ℂ) * m₀ + 1 = 0 := bulkSemicircleLimit_quad hE
  have hfac : (m - m₀) * (m + m₀ + (E : ℂ)) = -(z - (E : ℂ)) * m := by
    linear_combination hquad_m - hquad_m₀
  have hden : Real.pi * stdSemicircleDensity E ≤ ‖m + m₀ + (E : ℂ)‖ := by
    have him : Real.pi * stdSemicircleDensity E ≤ (m + m₀ + (E : ℂ)).im := by
      simp only [add_im, ofReal_im, add_zero, m₀]
      linarith
    exact him.trans ((le_abs_self _).trans (Complex.abs_im_le_norm _))
  have hmul : ‖m - m₀‖ * (Real.pi * stdSemicircleDensity E) ≤ ‖z - (E : ℂ)‖ := by
    calc ‖m - m₀‖ * (Real.pi * stdSemicircleDensity E)
        ≤ ‖m - m₀‖ * ‖m + m₀ + (E : ℂ)‖ :=
          mul_le_mul_of_nonneg_left hden (norm_nonneg _)
      _ = ‖(m - m₀) * (m + m₀ + (E : ℂ))‖ := (norm_mul _ _).symm
      _ = ‖-(z - (E : ℂ)) * m‖ := by rw [hfac]
      _ = ‖z - (E : ℂ)‖ * ‖m‖ := by rw [norm_mul, norm_neg]
      _ ≤ ‖z - (E : ℂ)‖ * 1 := mul_le_mul_of_nonneg_left hm_norm (norm_nonneg _)
      _ = ‖z - (E : ℂ)‖ := mul_one _
  exact (le_div_iff₀ hρ₀_pos).mpr hmul

end BulkSemicircleStability

/-! ### Section 2: Spectral local-law transfer for `divisibleBase` -/

section DivisibleBaseSpectralLaw

private lemma eventually_nat_rpow_neg_le {α c : ℝ} (hα : 0 < α) (hc : 0 < c) :
    ∀ᶠ N : ℕ in atTop, (N : ℝ) ^ (-α) ≤ c := by
  have h : Tendsto (fun N : ℕ ↦ (N : ℝ) ^ (-α)) atTop (nhds 0) :=
    (tendsto_rpow_neg_atTop hα).comp tendsto_natCast_atTop_atTop
  exact ((tendsto_order.mp h).2 c hc).mono fun _ hlt ↦ hlt.le

private lemma inv_sqrt_one_sub_bounds {t : ℝ} (ht0 : 0 < t) (ht4 : t ≤ 1 / 4) :
    1 ≤ (Real.sqrt (1 - t))⁻¹ ∧ (Real.sqrt (1 - t))⁻¹ ≤ 1 + t := by
  have h1t_pos : 0 < 1 - t := by linarith
  have hsq_pos : 0 < Real.sqrt (1 - t) := Real.sqrt_pos.mpr h1t_pos
  constructor
  · exact (one_le_inv₀ hsq_pos).mpr (Real.sqrt_le_one.mpr (by linarith))
  · rw [inv_le_iff_one_le_mul₀' hsq_pos]
    have hsq_ge : 1 ≤ ((1 + t) * Real.sqrt (1 - t)) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt h1t_pos.le]
      have hpoly : 0 ≤ t * (1 - t - t ^ 2) := mul_nonneg ht0.le (by nlinarith)
      nlinarith
    nlinarith [mul_nonneg (by linarith : 0 ≤ 1 + t) hsq_pos.le]

private lemma abs_eigenvalues₀_le_card_mul_entry_bound {N : ℕ} {A : Matrix (Fin N) (Fin N) ℂ}
    (hA : A.IsHermitian) {M : ℝ} (hM : ∀ i j : Fin N, ‖A i j‖ ≤ M) (j : Fin N) :
    |hA.eigenvalues₀ (j.cast (Fintype.card_fin N).symm)| ≤ (N : ℝ) * M := by
  let e : Fin (Fintype.card (Fin N)) ≃ Fin N :=
    Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin N)))
  let k : Fin N := e (j.cast (Fintype.card_fin N).symm)
  have heq : hA.eigenvalues k = hA.eigenvalues₀ (j.cast (Fintype.card_fin N).symm) := by
    simp only [Matrix.IsHermitian.eigenvalues, k, e, Equiv.symm_apply_apply]
  rw [← heq]
  exact abs_eigenvalue_le_card_mul_entry_bound hA hM k

private lemma norm_resolventTransform_sub_semicircle_of_entrywise {N : ℕ} [NeZero N]
    {A : Matrix (Fin N) (Fin N) ℂ} (hA : A.IsHermitian) {w : ℂ} (hw : 0 < w.im) {ε : ℝ}
    (hε : ∀ i : Fin N,
      ‖(A - w • 1)⁻¹ i i - resolventTransform (semicircleReal 0 1) w‖ ≤ ε) :
    ‖resolventTransform (A.spectralMeasure hA : Measure ℝ) w -
        resolventTransform (semicircleReal 0 1) w‖ ≤ ε := by
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (NeZero.pos N)
  have hN_neC : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  set m := resolventTransform (semicircleReal 0 1) w
  rw [Matrix.resolventTransform_spectralMeasure A hA (hA.notMem_spectrum_of_im_ne_zero hw.ne'),
    Matrix.normalizedResolventTrace_def, Fintype.card_fin]
  have hdiff : ((N : ℂ)⁻¹ * (A - w • 1)⁻¹.trace) - m =
      (N : ℂ)⁻¹ * ∑ i : Fin N, ((A - w • 1)⁻¹ i i - m) := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, mul_sub, ← mul_assoc, inv_mul_cancel₀ hN_neC, one_mul]
    rfl
  rw [hdiff, norm_mul, norm_inv, Complex.norm_natCast]
  calc (N : ℝ)⁻¹ * ‖∑ i : Fin N, ((A - w • 1)⁻¹ i i - m)‖
      ≤ (N : ℝ)⁻¹ * ∑ i : Fin N, ‖(A - w • 1)⁻¹ i i - m‖ :=
        mul_le_mul_of_nonneg_left (norm_sum_le _ _) (inv_nonneg.mpr hN_pos.le)
    _ ≤ (N : ℝ)⁻¹ * ∑ _i : Fin N, ε :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ hε i) (inv_nonneg.mpr hN_pos.le)
    _ = ε := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
          inv_mul_cancel_left₀ hN_pos.ne']

/-- Uniform high-probability spectral-radius and Biane-band empirical Stieltjes event for
`divisibleBase H P`, transferred from the rescaled asymptotic Wigner ensemble
`(√(1 - divisibleTime N))⁻¹ • divisibleBase H P`. -/
theorem divisibleBase_good_spectral_event
    {c₁ c₂ c₃ ϑ B E D : ℝ}
    (hc₁ : 0 < c₁) (hc₁₂ : c₁ ≤ c₂) (hc₃ : 0 ≤ c₃) (hϑ : 0 < ϑ) (hB : 0 < B)
    (hE : E ∈ Set.Ioo (-2 : ℝ) 2) (hD : 0 < D) :
    let ρ := stdSemicircleDensity E
    let ρ₀ := Real.pi * ρ
    let ρ_lo := (7 / 8) * ρ₀
    let ρ_hi := (9 / 8) * ρ₀
    let η₀ := min ((2 - |E|) / 8) (min 1 (ρ₀ ^ 2 / 64))
    ∃ N₀ : ℕ, 0 < N₀ ∧ ∀ {N : ℕ}, N₀ ≤ N →
      ∀ {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
      {H : Ω → Matrix (Fin N) (Fin N) ℂ}
      (hW : IsAsymptoticWignerMatrix H P c₁ c₂ c₃),
      (∀ i j : Fin N, HasSubexpTail (fun ω ↦ ((Real.sqrt N : ℝ) : ℂ) * H ω i j) P ϑ B) →
      ∃ E_bad : Set Ω, MeasurableSet E_bad ∧ P.real E_bad ≤ (N : ℝ) ^ (-D) ∧
        ∀ ω, ω ∉ E_bad →
          (∀ j : Fin N,
            |(isHermitian_divisibleBase hW.isHermitian P ω).eigenvalues₀
              (j.cast (Fintype.card_fin N).symm)| ≤ (N : ℝ)) ∧
          (∀ x ∈ Set.Icc (E - η₀) (E + η₀),
           ∀ y ∈ Set.Icc ((ρ_lo / 2) * divisibleTime N) (4 * ρ_hi * divisibleTime N),
            ‖empStieltjes (fun j : Fin N ↦
              (isHermitian_divisibleBase hW.isHermitian P ω).eigenvalues₀
                (j.cast (Fintype.card_fin N).symm)) ⟨x, y⟩ -
              (⟨-E / 2, ρ₀⟩ : ℂ)‖ ≤ ρ₀ / 16) ∧
          (∀ x ∈ Set.Icc (E - 2 * divisibleTime N) (E + 2 * divisibleTime N),
           ∀ y ∈ Set.Icc ((ρ_lo / 2) * divisibleTime N) (4 * ρ_hi * divisibleTime N),
            ‖empStieltjes (fun j : Fin N ↦
              (isHermitian_divisibleBase hW.isHermitian P ω).eigenvalues₀
                (j.cast (Fintype.card_fin N).symm)) ⟨x, y⟩ -
              (⟨-E / 2, ρ₀⟩ : ℂ)‖ ≤ (N : ℝ) ^ (-(1 / 16 : ℝ))) := by
  intro ρ ρ₀ ρ_lo ρ_hi η₀
  have hE_abs : |E| < 2 := abs_lt.mpr ⟨hE.1, hE.2⟩
  have hρ_pos : 0 < ρ := stdSemicircleDensity_pos_iff.mpr hE
  have hρ₀_pos : 0 < ρ₀ := mul_pos Real.pi_pos hρ_pos
  have hρ₀_le1 : ρ₀ ≤ 1 := by
    calc ρ₀ = Real.pi * stdSemicircleDensity E := rfl
      _ ≤ Real.pi * Real.pi⁻¹ := mul_le_mul_of_nonneg_left (stdSemicircleDensity_le_inv_pi E)
          Real.pi_pos.le
      _ = 1 := mul_inv_cancel₀ Real.pi_ne_zero
  have hρlo_pos : 0 < ρ_lo := by positivity
  have hρhi_pos : 0 < ρ_hi := by positivity
  have hρhi_le : ρ_hi ≤ 9 / 8 := by dsimp only [ρ_hi]; linarith
  have hη₀_pos : 0 < η₀ :=
    lt_min (by linarith) (lt_min zero_lt_one (by positivity))
  have hη₀_edge : η₀ ≤ (2 - |E|) / 8 := min_le_left _ _
  have hη₀_sq : η₀ ≤ ρ₀ ^ 2 / 64 := (min_le_right _ _).trans (min_le_right _ _)
  obtain ⟨N₁, hN₁_pos, hlaw⟩ := bulk_entrywise_local_semicircle_law_uniform
    (c₁ := c₁ / 2) (c₂ := 2 * c₂) (c₃ := 2 * (c₃ + 1)) (ϑ := ϑ / 2)
    (B := max B (Real.exp (2 ^ ϑ))) (E := E) (δ₀ := 1 / 8) (δ := 1 / 32) (D := D)
    (by positivity) (by linarith) (by linarith) (by positivity)
    (lt_of_lt_of_le hB (le_max_left _ _)) hE (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) hD
  let K_err : ℝ := (3 / 2 : ℝ) * (Real.sqrt (ρ_lo / 2))⁻¹
  let K_t1 : ℝ := (3 / 2 : ℝ) * (9 / ρ₀) + 1
  let K_t2 : ℝ := (3 / 2 : ℝ) * (11 / ρ₀) + 1
  have hKerr_pos : 0 < K_err := by positivity
  have hKt1_pos : 0 < K_t1 := by positivity
  have hKt2_pos : 0 < K_t2 := by positivity
  have hev_all : ∀ᶠ N : ℕ in atTop,
      divisibleTime N ≤ min (c₁ / 2) (1 / 4) ∧
      2 * divisibleTime N ≤ (2 - |E|) / 8 ∧
      2 * divisibleTime N ≤ η₀ ∧
      (N : ℝ) ^ (-(1 : ℝ) / 8) ≤ ρ_lo / 2 ∧
      6 * ρ_hi * divisibleTime N ≤ 2 ∧
      K_err * (N : ℝ) ^ (-(3 : ℝ) / 32) ≤ (5 / 256) * ρ₀ ∧
      K_t1 * divisibleTime N ≤ (5 / 256) * ρ₀ ∧
      K_err * (N : ℝ) ^ (-(1 : ℝ) / 32) ≤ 1 / 2 ∧
      K_t2 * (N : ℝ) ^ (-(11 : ℝ) / 16) ≤ 1 / 2 := by
    have ht1 : ∀ᶠ N : ℕ in atTop, divisibleTime N ≤ min (c₁ / 2) (1 / 4) :=
      ((tendsto_order.mp tendsto_divisibleTime).2 _ (lt_min (by positivity) (by norm_num))).mono
        fun _ h ↦ h.le
    have ht2 : ∀ᶠ N : ℕ in atTop, 2 * divisibleTime N ≤ (2 - |E|) / 8 :=
      ((tendsto_order.mp tendsto_divisibleTime).2 ((2 - |E|) / 16) (by linarith)).mono
        fun _ h ↦ by linarith
    have ht3 : ∀ᶠ N : ℕ in atTop, 2 * divisibleTime N ≤ η₀ :=
      ((tendsto_order.mp tendsto_divisibleTime).2 (η₀ / 2) (by positivity)).mono
        fun _ h ↦ by linarith
    have ht4 : ∀ᶠ N : ℕ in atTop, (N : ℝ) ^ (-(1 : ℝ) / 8) ≤ ρ_lo / 2 := by
      simpa only [neg_div] using eventually_nat_rpow_neg_le (α := (1 : ℝ) / 8)
        (by norm_num) (by positivity : 0 < ρ_lo / 2)
    have ht5 : ∀ᶠ N : ℕ in atTop, 6 * ρ_hi * divisibleTime N ≤ 2 :=
      ((tendsto_order.mp tendsto_divisibleTime).2 (2 / (6 * ρ_hi)) (by positivity)).mono
        fun _ h ↦ by
          have h1 := mul_le_mul_of_nonneg_left h.le (by positivity : (0 : ℝ) ≤ 6 * ρ_hi)
          rwa [mul_div_cancel₀ _ (by positivity : (6 * ρ_hi : ℝ) ≠ 0)] at h1
    have ht6 : ∀ᶠ N : ℕ in atTop, K_err * (N : ℝ) ^ (-(3 : ℝ) / 32) ≤ (5 / 256) * ρ₀ := by
      refine (eventually_nat_rpow_neg_le (α := (3 : ℝ) / 32) (by norm_num)
        (by positivity : 0 < ((5 / 256) * ρ₀) / K_err)).mono fun N h ↦ ?_
      rw [← neg_div] at h
      exact (le_div_iff₀' hKerr_pos).mp h
    have ht7 : ∀ᶠ N : ℕ in atTop, K_t1 * divisibleTime N ≤ (5 / 256) * ρ₀ :=
      ((tendsto_order.mp tendsto_divisibleTime).2 (((5 / 256) * ρ₀) / K_t1) (by positivity)).mono
        fun _ h ↦ (le_div_iff₀' hKt1_pos).mp h.le
    have ht8 : ∀ᶠ N : ℕ in atTop, K_err * (N : ℝ) ^ (-(1 : ℝ) / 32) ≤ 1 / 2 := by
      refine (eventually_nat_rpow_neg_le (α := (1 : ℝ) / 32) (by norm_num)
        (by positivity : 0 < (1 / 2 : ℝ) / K_err)).mono fun N h ↦ ?_
      rw [← neg_div] at h
      exact (le_div_iff₀' hKerr_pos).mp h
    have ht9 : ∀ᶠ N : ℕ in atTop, K_t2 * (N : ℝ) ^ (-(11 : ℝ) / 16) ≤ 1 / 2 := by
      refine (eventually_nat_rpow_neg_le (α := (11 : ℝ) / 16) (by norm_num)
        (by positivity : 0 < (1 / 2 : ℝ) / K_t2)).mono fun N h ↦ ?_
      rw [← neg_div] at h
      exact (le_div_iff₀' hKt2_pos).mp h
    filter_upwards [ht1, ht2, ht3, ht4, ht5, ht6, ht7, ht8, ht9] with N h1 h2 h3 h4 h5 h6 h7 h8 h9
    exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩
  obtain ⟨N₂, hN₂⟩ := eventually_atTop.mp hev_all
  refine ⟨max N₁ (max 1 N₂), lt_of_lt_of_le hN₁_pos (le_max_left _ _), ?_⟩
  intro N hN Ω _ P _ H hW hT
  have hN_ge_N₁ : N₁ ≤ N := (le_max_left _ _).trans hN
  have hN_pos_nat : 0 < N := lt_of_lt_of_le hN₁_pos hN_ge_N₁
  have hN_ge_N₂ : N₂ ≤ N := ((le_max_right 1 N₂).trans (le_max_right N₁ _)).trans hN
  have : NeZero N := ⟨hN_pos_nat.ne'⟩
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN_pos_nat
  obtain ⟨ht_min, ht_edge, ht_η₀, hN_im_lo, hN_im_hi, hN_err1, hN_t1, hN_err2, hN_t2⟩ :=
    hN₂ N hN_ge_N₂
  have ht_pos : 0 < divisibleTime N := divisibleTime_pos hN_pos_nat
  have ht_le4 : divisibleTime N ≤ 1 / 4 := ht_min.trans (min_le_right _ _)
  have ht_le2 : divisibleTime N ≤ 1 / 2 := ht_le4.trans (by norm_num)
  have ht_min2 : divisibleTime N ≤ min (c₁ / 2) (1 / 2) :=
    le_min (ht_min.trans (min_le_left _ _)) ht_le2
  set s : ℝ := (Real.sqrt (1 - divisibleTime N))⁻¹
  obtain ⟨hs_ge1, hs_le_add⟩ := inv_sqrt_one_sub_bounds ht_pos ht_le4
  have hs_pos : 0 < s := lt_of_lt_of_le zero_lt_one hs_ge1
  have hs_le : s ≤ 3 / 2 := by linarith
  let B_mat : Ω → Matrix (Fin N) (Fin N) ℂ := fun ω ↦ ((s : ℝ) : ℂ) • divisibleBase H P ω
  have hBW : IsAsymptoticWignerMatrix B_mat P (c₁ / 2) (2 * c₂) (2 * (c₃ + 1)) :=
    isAsymptoticWignerMatrix_rescaled_divisibleBase hN_pos_nat hW ht_min2
  have hBT : ∀ i j : Fin N,
      HasSubexpTail (fun ω ↦ ((Real.sqrt N : ℝ) : ℂ) * B_mat ω i j) P
        (ϑ / 2) (max B (Real.exp (2 ^ ϑ))) :=
    fun i j ↦ hasSubexpTail_rescaled_divisibleBase ht_le2 hT i j
  obtain ⟨E_bad, hE_meas, hE_prob, hgood⟩ := hlaw hN_ge_N₁ hBW hBT
  refine ⟨E_bad, hE_meas, hE_prob, fun ω hω ↦ ?_⟩
  obtain ⟨hB_entry, hB_loc⟩ := hgood ω hω
  let A := divisibleBase H P ω
  let hA := isHermitian_divisibleBase hW.isHermitian P ω
  let hB_mat := hA.smul (Complex.conj_ofReal s)
  have hA_entry : ∀ i j : Fin N, ‖A i j‖ ≤ 1 := fun i j ↦ by
    have h1 := hB_entry i j
    simp only [B_mat, Matrix.smul_apply, smul_eq_mul, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg hs_pos.le] at h1
    nlinarith [norm_nonneg (A i j)]
  have heig : ∀ j : Fin N, |hA.eigenvalues₀ (j.cast (Fintype.card_fin N).symm)| ≤ (N : ℝ) := by
    intro j
    simpa only [mul_one] using abs_eigenvalues₀_le_card_mul_entry_bound hA hA_entry j
  set m₀ : ℂ := ⟨-E / 2, ρ₀⟩
  have hm₀_norm : ‖m₀‖ = 1 := norm_bulkSemicircleLimit hE
  -- Common master bound on `‖empStieltjes a ⟨x, y⟩ - m₀‖` throughout `[E - η₀, E + η₀] × band`
  have hmaster : ∀ x ∈ Set.Icc (E - η₀) (E + η₀),
      ∀ y ∈ Set.Icc ((ρ_lo / 2) * divisibleTime N) (4 * ρ_hi * divisibleTime N),
        ‖empStieltjes (fun j : Fin N ↦ hA.eigenvalues₀ (j.cast (Fintype.card_fin N).symm))
            ⟨x, y⟩ - m₀‖ ≤
          K_err * (N : ℝ) ^ (-(3 : ℝ) / 32) +
            (3 / 2 : ℝ) * ((|x - E| + 9 * divisibleTime N) / ρ₀) + divisibleTime N := by
    intro x hx y hy
    have hx_dist : |x - E| ≤ η₀ := abs_le.mpr ⟨by linarith [hx.1], by linarith [hx.2]⟩
    have hx_abs : |x| ≤ 2 := by
      have h1 := abs_sub_abs_le_abs_sub x E
      linarith [hη₀_edge, hx_dist]
    have hy_pos : 0 < y := lt_of_lt_of_le (by positivity) hy.1
    set z : ℂ := ⟨x, y⟩
    set w : ℂ := (s : ℂ) * z
    have hw_re : w.re = s * x := by simp [w, z]
    have hw_im : w.im = s * y := by simp [w, z]
    have hw_pos : 0 < w.im := hw_im ▸ mul_pos hs_pos hy_pos
    have hw_mem : w ∈ bulkDomain E N (1 / 8) := by
      rw [mem_bulkDomain]
      refine ⟨?_, ?_, ?_⟩
      · rw [hw_re, show s * x - E = (x - E) + (s - 1) * x by ring]
        calc |(x - E) + (s - 1) * x| ≤ |x - E| + |(s - 1) * x| := abs_add_le _ _
          _ = |x - E| + (s - 1) * |x| := by
              rw [abs_mul (s - 1) x, abs_of_nonneg (show 0 ≤ s - 1 by linarith)]
          _ ≤ η₀ + divisibleTime N * 2 := add_le_add hx_dist
              (mul_le_mul (by linarith) hx_abs (abs_nonneg x) ht_pos.le)
          _ ≤ (2 - |E|) / 2 := by linarith [hη₀_edge, ht_edge]
      · calc (N : ℝ) ^ (-(1 : ℝ) + 1 / 8)
            = (N : ℝ) ^ (-(1 : ℝ) / 8) * divisibleTime N := by
              rw [divisibleTime_def, ← Real.rpow_add hN_pos]
              congr 1; ring
          _ ≤ (ρ_lo / 2) * divisibleTime N :=
              mul_le_mul_of_nonneg_right hN_im_lo ht_pos.le
          _ ≤ y := hy.1
          _ ≤ s * y := le_mul_of_one_le_left hy_pos.le hs_ge1
          _ = w.im := hw_im.symm
      · calc w.im = s * y := hw_im
          _ ≤ (3 / 2) * (4 * ρ_hi * divisibleTime N) :=
              mul_le_mul hs_le hy.2 hy_pos.le (by norm_num)
          _ = 6 * ρ_hi * divisibleTime N := by ring
          _ ≤ 2 := hN_im_hi
    set m_B := resolventTransform ((B_mat ω).spectralMeasure hB_mat : Measure ℝ) w
    set m_sc := resolventTransform (semicircleReal 0 1) w
    have hscale : empStieltjes (fun j : Fin N ↦ hA.eigenvalues₀ (j.cast (Fintype.card_fin N).symm))
        z = (s : ℂ) * m_B := by
      rw [empStieltjes_eigenvalues₀_cast_eq_resolventTransform hA z]
      have h1 := hA.resolventTransform_spectralMeasure_smul hs_pos hw_pos.ne'
      have hsw : (s : ℂ)⁻¹ * w = z := by
        dsimp only [w]
        rw [← mul_assoc, inv_mul_cancel₀ (Complex.ofReal_ne_zero.mpr hs_pos.ne'), one_mul]
      rw [hsw] at h1
      calc resolventTransform (A.spectralMeasure hA : Measure ℝ) z
          = (s : ℂ) * ((s : ℂ)⁻¹ * resolventTransform (A.spectralMeasure hA : Measure ℝ) z) := by
            rw [← mul_assoc, mul_inv_cancel₀ (Complex.ofReal_ne_zero.mpr hs_pos.ne'), one_mul]
        _ = (s : ℂ) * m_B := by rw [← h1]
    have hmB_err : ‖m_B - m_sc‖ ≤ (Real.sqrt (ρ_lo / 2))⁻¹ * (N : ℝ) ^ (-(3 : ℝ) / 32) := by
      have h1 := norm_resolventTransform_sub_semicircle_of_entrywise hB_mat hw_pos
        (fun i ↦ by simpa only [↓reduceIte, B_mat] using hB_loc w hw_mem i i)
      refine h1.trans ?_
      have hNw_ge : (ρ_lo / 2) * (N : ℝ) ^ ((1 : ℝ) / 4) ≤ (N : ℝ) * w.im := by
        calc (ρ_lo / 2) * (N : ℝ) ^ ((1 : ℝ) / 4)
            = (N : ℝ) * ((ρ_lo / 2) * divisibleTime N) := by
              rw [divisibleTime_def, mul_left_comm (N : ℝ)]
              congr 1
              conv_rhs => arg 1; rw [← Real.rpow_one (N : ℝ)]
              rw [← Real.rpow_add hN_pos]
              congr 1; ring
          _ ≤ (N : ℝ) * y := mul_le_mul_of_nonneg_left hy.1 hN_pos.le
          _ ≤ (N : ℝ) * (s * y) :=
              mul_le_mul_of_nonneg_left (le_mul_of_one_le_left hy_pos.le hs_ge1) hN_pos.le
          _ = (N : ℝ) * w.im := by rw [hw_im]
      have hsq_ge : Real.sqrt (ρ_lo / 2) * (N : ℝ) ^ ((1 : ℝ) / 8) ≤
          Real.sqrt ((N : ℝ) * w.im) := by
        calc Real.sqrt (ρ_lo / 2) * (N : ℝ) ^ ((1 : ℝ) / 8)
            = Real.sqrt (ρ_lo / 2) * Real.sqrt ((N : ℝ) ^ ((1 : ℝ) / 4)) := by
              congr 1
              rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hN_pos.le]
              congr 1; ring
          _ = Real.sqrt ((ρ_lo / 2) * (N : ℝ) ^ ((1 : ℝ) / 4)) :=
              (Real.sqrt_mul (by positivity) _).symm
          _ ≤ Real.sqrt ((N : ℝ) * w.im) := Real.sqrt_le_sqrt hNw_ge
      calc (N : ℝ) ^ ((1 : ℝ) / 32) / Real.sqrt ((N : ℝ) * w.im)
          ≤ (N : ℝ) ^ ((1 : ℝ) / 32) / (Real.sqrt (ρ_lo / 2) * (N : ℝ) ^ ((1 : ℝ) / 8)) :=
            div_le_div_of_nonneg_left (Real.rpow_nonneg hN_pos.le _) (by positivity) hsq_ge
        _ = (Real.sqrt (ρ_lo / 2))⁻¹ * ((N : ℝ) ^ ((1 : ℝ) / 32) / (N : ℝ) ^ ((1 : ℝ) / 8)) := by
            ring
        _ = (Real.sqrt (ρ_lo / 2))⁻¹ * (N : ℝ) ^ (-(3 : ℝ) / 32) := by
            rw [← Real.rpow_sub hN_pos]
            congr 2; ring
    have hw_dist : ‖w - (E : ℂ)‖ ≤ |x - E| + 9 * divisibleTime N := by
      have hre_d : |w.re - E| ≤ |x - E| + 2 * divisibleTime N := by
        rw [hw_re, show s * x - E = (x - E) + (s - 1) * x by ring]
        calc |(x - E) + (s - 1) * x| ≤ |x - E| + |(s - 1) * x| := abs_add_le _ _
          _ = |x - E| + (s - 1) * |x| := by
              rw [abs_mul (s - 1) x, abs_of_nonneg (show 0 ≤ s - 1 by linarith)]
          _ ≤ |x - E| + divisibleTime N * 2 := add_le_add le_rfl
              (mul_le_mul (by linarith) hx_abs (abs_nonneg x) ht_pos.le)
          _ = |x - E| + 2 * divisibleTime N := by ring
      have him_d : |w.im| ≤ 7 * divisibleTime N := by
        rw [abs_of_pos hw_pos, hw_im]
        calc s * y ≤ (3 / 2) * (4 * ρ_hi * divisibleTime N) :=
              mul_le_mul hs_le hy.2 hy_pos.le (by norm_num)
          _ ≤ (3 / 2) * (4 * (9 / 8) * divisibleTime N) := by gcongr
          _ ≤ 7 * divisibleTime N := by linarith
      calc ‖w - (E : ℂ)‖
          = ‖((w - (E : ℂ)).re : ℂ) + ((w - (E : ℂ)).im : ℂ) * Complex.I‖ := by
            rw [Complex.re_add_im]
        _ ≤ |(w - (E : ℂ)).re| + |(w - (E : ℂ)).im| := (norm_add_le _ _).trans_eq (by
            rw [Complex.norm_real, norm_mul, Complex.norm_real, Complex.norm_I, mul_one,
              Real.norm_eq_abs, Real.norm_eq_abs])
        _ = |w.re - E| + |w.im| := by simp
        _ ≤ |x - E| + 9 * divisibleTime N := by linarith
    have hmsc_err : ‖m_sc - m₀‖ ≤ (|x - E| + 9 * divisibleTime N) / ρ₀ :=
      (norm_resolventTransform_semicircleReal_sub_bulk_le hE hw_pos).trans
        (div_le_div_of_nonneg_right hw_dist hρ₀_pos.le)
    have hsplit : (s : ℂ) * m_B - m₀ =
        (s : ℂ) * (m_B - m_sc) + (s : ℂ) * (m_sc - m₀) + ((s - 1 : ℝ) : ℂ) * m₀ := by
      push_cast; ring
    rw [hscale, hsplit]
    have htri : ‖(s : ℂ) * (m_B - m_sc) + (s : ℂ) * (m_sc - m₀) + ((s - 1 : ℝ) : ℂ) * m₀‖ ≤
        s * ‖m_B - m_sc‖ + s * ‖m_sc - m₀‖ + (s - 1) * ‖m₀‖ := by
      have h1 := norm_add_le ((s : ℂ) * (m_B - m_sc) + (s : ℂ) * (m_sc - m₀))
        (((s - 1 : ℝ) : ℂ) * m₀)
      have h2 := norm_add_le ((s : ℂ) * (m_B - m_sc)) ((s : ℂ) * (m_sc - m₀))
      simp only [norm_mul, Complex.norm_real, Real.norm_of_nonneg hs_pos.le,
        Real.norm_of_nonneg (show 0 ≤ s - 1 by linarith)] at h1 h2
      linarith
    refine htri.trans ?_
    rw [hm₀_norm, mul_one]
    have hterm1 : s * ‖m_B - m_sc‖ ≤ K_err * (N : ℝ) ^ (-(3 : ℝ) / 32) := by
      calc s * ‖m_B - m_sc‖
          ≤ (3 / 2) * ((Real.sqrt (ρ_lo / 2))⁻¹ * (N : ℝ) ^ (-(3 : ℝ) / 32)) :=
            mul_le_mul hs_le hmB_err (norm_nonneg _) (by norm_num)
        _ = K_err * (N : ℝ) ^ (-(3 : ℝ) / 32) := by dsimp only [K_err]; ring
    have hterm2 : s * ‖m_sc - m₀‖ ≤ (3 / 2 : ℝ) * ((|x - E| + 9 * divisibleTime N) / ρ₀) :=
      mul_le_mul hs_le hmsc_err (norm_nonneg _) (by norm_num)
    linarith
  refine ⟨heig, ?_, ?_⟩
  · intro x hx y hy
    have hx_dist : |x - E| ≤ η₀ := abs_le.mpr ⟨by linarith [hx.1], by linarith [hx.2]⟩
    have hx_div : (3 / 2 : ℝ) * (|x - E| / ρ₀) ≤ (3 / 128) * ρ₀ := by
      calc (3 / 2 : ℝ) * (|x - E| / ρ₀)
          ≤ (3 / 2 : ℝ) * ((ρ₀ ^ 2 / 64) / ρ₀) := by
            gcongr; exact hx_dist.trans hη₀_sq
        _ = (3 / 128) * ρ₀ := by field_simp [hρ₀_pos.ne']; ring
    have hrew : (3 / 2 : ℝ) * ((|x - E| + 9 * divisibleTime N) / ρ₀) + divisibleTime N =
        (3 / 2 : ℝ) * (|x - E| / ρ₀) + K_t1 * divisibleTime N := by
      dsimp only [K_t1]; ring
    linarith [hmaster x hx y hy]
  · intro x hx y hy
    have hx_mem : x ∈ Set.Icc (E - η₀) (E + η₀) := ⟨by linarith [hx.1], by linarith [hx.2]⟩
    have hx_dist : |x - E| ≤ 2 * divisibleTime N :=
      abs_le.mpr ⟨by linarith [hx.1], by linarith [hx.2]⟩
    have hbound1 := hmaster x hx_mem y hy
    have hbound2 :
        (3 / 2 : ℝ) * ((|x - E| + 9 * divisibleTime N) / ρ₀) + divisibleTime N ≤
          K_t2 * divisibleTime N := by
      have h1 : (|x - E| + 9 * divisibleTime N) / ρ₀ ≤ (11 * divisibleTime N) / ρ₀ :=
        div_le_div_of_nonneg_right (by linarith) hρ₀_pos.le
      calc (3 / 2 : ℝ) * ((|x - E| + 9 * divisibleTime N) / ρ₀) + divisibleTime N
          ≤ (3 / 2 : ℝ) * ((11 * divisibleTime N) / ρ₀) + divisibleTime N := by gcongr
        _ = K_t2 * divisibleTime N := by dsimp only [K_t2]; ring
    have hfac1 : (N : ℝ) ^ (-(3 : ℝ) / 32) =
        (N : ℝ) ^ (-(1 / 16 : ℝ)) * (N : ℝ) ^ (-(1 : ℝ) / 32) := by
      rw [← Real.rpow_add hN_pos]; congr 1; ring
    have hfac2 : divisibleTime N =
        (N : ℝ) ^ (-(1 / 16 : ℝ)) * (N : ℝ) ^ (-(11 : ℝ) / 16) := by
      rw [divisibleTime_def, ← Real.rpow_add hN_pos]; congr 1; ring
    calc ‖empStieltjes (fun j : Fin N ↦ hA.eigenvalues₀ (j.cast (Fintype.card_fin N).symm))
            ⟨x, y⟩ - m₀‖
        ≤ K_err * (N : ℝ) ^ (-(3 : ℝ) / 32) + K_t2 * divisibleTime N := by linarith
      _ = (N : ℝ) ^ (-(1 / 16 : ℝ)) *
            (K_err * (N : ℝ) ^ (-(1 : ℝ) / 32) + K_t2 * (N : ℝ) ^ (-(11 : ℝ) / 16)) := by
          rw [hfac1, hfac2]; ring
      _ ≤ (N : ℝ) ^ (-(1 / 16 : ℝ)) * 1 :=
          mul_le_mul_of_nonneg_left (by linarith) (Real.rpow_nonneg hN_pos.le _)
      _ = (N : ℝ) ^ (-(1 / 16 : ℝ)) := mul_one _

end DivisibleBaseSpectralLaw

/-! ### Section 3: Combinatorial moment-expansion bound -/

section CombinatorialMomentBound

private lemma prod_comp_le_prod_image {N k : ℕ} (f : Fin k → Fin N) (w : Fin N → ℝ)
    (hw0 : ∀ j, 0 ≤ w j) (hw1 : ∀ j, w j ≤ 1) :
    ∏ i : Fin k, w (f i) ≤ ∏ j ∈ Finset.univ.image f, w j := by
  rw [← Finset.prod_fiberwise_of_maps_to (g := f) (t := Finset.univ.image f)
    (fun i _ ↦ Finset.mem_image_of_mem f (Finset.mem_univ i))]
  refine Finset.prod_le_prod₀ (fun j _ ↦ Finset.prod_nonneg fun _ _ ↦ hw0 _) fun j hj ↦ ?_
  obtain ⟨i₀, _, hi₀⟩ := Finset.mem_image.mp hj
  have hcard : 1 ≤ (Finset.univ.filter fun i : Fin k ↦ f i = j).card :=
    Finset.card_pos.mpr ⟨i₀, Finset.mem_filter.mpr ⟨Finset.mem_univ i₀, hi₀⟩⟩
  have heq : ∏ i ∈ Finset.univ.filter (fun i : Fin k ↦ f i = j), w (f i) =
      w j ^ (Finset.univ.filter fun i : Fin k ↦ f i = j).card := by
    calc ∏ i ∈ Finset.univ.filter (fun i : Fin k ↦ f i = j), w (f i)
        = ∏ _i ∈ Finset.univ.filter (fun i : Fin k ↦ f i = j), w j :=
          Finset.prod_congr rfl fun i hi ↦ by rw [(Finset.mem_filter.mp hi).2]
      _ = w j ^ (Finset.univ.filter fun i : Fin k ↦ f i = j).card := Finset.prod_const _
  rw [heq]
  exact pow_le_of_le_one (hw0 j) (hw1 j) (by omega)

private lemma sum_powersetCard_prod_le_sum_embedding {N m : ℕ} (w : Fin N → ℝ)
    (hw0 : ∀ j, 0 ≤ w j) :
    ∑ S ∈ Finset.powersetCard m (Finset.univ : Finset (Fin N)), ∏ j ∈ S, w j ≤
      ∑ e : Fin m ↪ Fin N, ∏ r : Fin m, w (e r) := by
  let P := Finset.powersetCard m (Finset.univ : Finset (Fin N))
  let φ : {S : Finset (Fin N) // S ∈ P} → (Fin m ↪ Fin N) := fun S ↦
    (S.val.orderEmbOfFin (Finset.mem_powersetCard.mp S.property).2).toEmbedding
  have hφ_image : ∀ S : {S : Finset (Fin N) // S ∈ P},
      Finset.univ.image (φ S) = S.val := fun S ↦ by
    ext j
    simp only [Finset.mem_image, Finset.mem_univ, true_and, φ, RelEmbedding.coe_toEmbedding]
    exact ⟨fun ⟨r, hr⟩ ↦ hr ▸ Finset.orderEmbOfFin_mem S.val _ r, fun hj ↦ by
      have hmem : j ∈ Set.range (S.val.orderEmbOfFin
          (Finset.mem_powersetCard.mp S.property).2) := by
        rw [Finset.range_orderEmbOfFin]; exact hj
      exact hmem⟩
  have hφ_inj : Function.Injective φ := fun S₁ S₂ h ↦ Subtype.ext <| by
    rw [← hφ_image S₁, ← hφ_image S₂, h]
  have hprod_eq : ∀ S : {S : Finset (Fin N) // S ∈ P},
      ∏ j ∈ S.val, w j = ∏ r : Fin m, w (φ S r) := fun S ↦ by
    rw [← hφ_image S, Finset.prod_image fun a _ b _ hab ↦ (φ S).injective hab]
  calc ∑ S ∈ P, ∏ j ∈ S, w j
      = ∑ S ∈ P.attach, ∏ j ∈ S.val, w j := (Finset.sum_attach P _).symm
    _ = ∑ S ∈ P.attach, ∏ r : Fin m, w (φ S r) :=
        Finset.sum_congr rfl fun S _ ↦ hprod_eq S
    _ = ∑ e ∈ P.attach.image φ, ∏ r : Fin m, w (e r) :=
        (Finset.sum_image (f := fun e : Fin m ↪ Fin N ↦ ∏ r : Fin m, w (e r))
          fun a _ b _ h ↦ hφ_inj h).symm
    _ ≤ ∑ e : Fin m ↪ Fin N, ∏ r : Fin m, w (e r) :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun e _ _ ↦
          Finset.prod_nonneg fun r _ ↦ hw0 (e r)

/-- Combinatorial expansion bounding `(∑ j, w j) ^ k` for `w : Fin N → [0, 1]` by sums over
injective `m`-tuples `Fin m ↪ Fin N` for `1 ≤ m ≤ min k N`. -/
theorem pow_sum_le_sum_embedding_prod {N k : ℕ} (hk : 1 ≤ k) (w : Fin N → ℝ)
    (hw0 : ∀ j, 0 ≤ w j) (hw1 : ∀ j, w j ≤ 1) :
    (∑ j : Fin N, w j) ^ k ≤
      ∑ m ∈ Finset.Icc 1 (min k N),
        (k : ℝ) ^ k * ∑ e : Fin m ↪ Fin N, ∏ r : Fin m, w (e r) := by
  have hexpand : (∑ j : Fin N, w j) ^ k = ∑ f : Fin k → Fin N, ∏ i : Fin k, w (f i) := by
    rw [Finset.sum_pow']
    simp
  have hmaps_card : ∀ f ∈ (Finset.univ : Finset (Fin k → Fin N)),
      (Finset.univ.image f).card ∈ Finset.Icc 1 (min k N) := fun f _ ↦ by
    rw [Finset.mem_Icc]
    refine ⟨Finset.card_pos.mpr ⟨f ⟨0, hk⟩, Finset.mem_image_of_mem f (Finset.mem_univ _)⟩,
      le_min ?_ ?_⟩
    · exact Finset.card_image_le.trans_eq (by simp)
    · exact (Finset.card_le_univ _).trans_eq (Fintype.card_fin N)
  rw [hexpand]
  calc ∑ f : Fin k → Fin N, ∏ i : Fin k, w (f i)
      ≤ ∑ f : Fin k → Fin N, ∏ j ∈ Finset.univ.image f, w j :=
        Finset.sum_le_sum fun f _ ↦ prod_comp_le_prod_image f w hw0 hw1
    _ = ∑ m ∈ Finset.Icc 1 (min k N),
          ∑ f ∈ Finset.univ.filter (fun f : Fin k → Fin N ↦ (Finset.univ.image f).card = m),
            ∏ j ∈ Finset.univ.image f, w j :=
        (Finset.sum_fiberwise_of_maps_to hmaps_card _).symm
    _ ≤ ∑ m ∈ Finset.Icc 1 (min k N),
          (k : ℝ) ^ k * ∑ e : Fin m ↪ Fin N, ∏ r : Fin m, w (e r) := by
        refine Finset.sum_le_sum fun m hm ↦ ?_
        have hm_le_k : m ≤ k := (Finset.mem_Icc.mp hm).2.trans (min_le_left k N)
        let F_m := Finset.univ.filter (fun f : Fin k → Fin N ↦ (Finset.univ.image f).card = m)
        let P_m := Finset.powersetCard m (Finset.univ : Finset (Fin N))
        have hmaps_S : ∀ f ∈ F_m, Finset.univ.image f ∈ P_m := fun f hf ↦
          Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, (Finset.mem_filter.mp hf).2⟩
        rw [← Finset.sum_fiberwise_of_maps_to hmaps_S]
        have hstep1 : ∑ S ∈ P_m, ∑ f ∈ F_m.filter (fun f ↦ Finset.univ.image f = S),
              ∏ j ∈ Finset.univ.image f, w j ≤
            (k : ℝ) ^ k * ∑ S ∈ P_m, ∏ j ∈ S, w j := by
          rw [Finset.mul_sum]
          refine Finset.sum_le_sum fun S hS ↦ ?_
          have hS_card : S.card = m := (Finset.mem_powersetCard.mp hS).2
          have hcongr : ∑ f ∈ F_m.filter (fun f ↦ Finset.univ.image f = S),
                ∏ j ∈ Finset.univ.image f, w j =
              ((F_m.filter (fun f ↦ Finset.univ.image f = S)).card : ℝ) * ∏ j ∈ S, w j := by
            calc ∑ f ∈ F_m.filter (fun f ↦ Finset.univ.image f = S),
                    ∏ j ∈ Finset.univ.image f, w j
                = ∑ _f ∈ F_m.filter (fun f ↦ Finset.univ.image f = S), ∏ j ∈ S, w j :=
                  Finset.sum_congr rfl fun f hf ↦ by rw [(Finset.mem_filter.mp hf).2]
              _ = ((F_m.filter (fun f ↦ Finset.univ.image f = S)).card : ℝ) * ∏ j ∈ S, w j := by
                  rw [Finset.sum_const, nsmul_eq_mul]
          rw [hcongr]
          refine mul_le_mul_of_nonneg_right ?_ (Finset.prod_nonneg fun j _ ↦ hw0 j)
          have hsub : F_m.filter (fun f ↦ Finset.univ.image f = S) ⊆
              Fintype.piFinset (fun _ : Fin k ↦ S) := fun f hf ↦ by
            rw [Fintype.mem_piFinset]
            intro i
            rw [← (Finset.mem_filter.mp hf).2]
            exact Finset.mem_image_of_mem f (Finset.mem_univ i)
          have hcard_nat : (F_m.filter (fun f ↦ Finset.univ.image f = S)).card ≤ k ^ k := by
            calc (F_m.filter (fun f ↦ Finset.univ.image f = S)).card
                ≤ (Fintype.piFinset (fun _ : Fin k ↦ S)).card := Finset.card_le_card hsub
              _ = S.card ^ k := by rw [Fintype.card_piFinset, Finset.prod_const, Finset.card_fin]
              _ = m ^ k := by rw [hS_card]
              _ ≤ k ^ k := Nat.pow_le_pow_left hm_le_k k
          exact_mod_cast hcard_nat
        exact hstep1.trans
          (mul_le_mul_of_nonneg_left (sum_powersetCard_prod_le_sum_embedding w hw0) (by positivity))

end CombinatorialMomentBound

/-! ### Section 4: Smooth bulk cutoff and inner/outer resolvent splitting -/

section BulkCutoffAndSplit

/-- Continuous piecewise-linear cutoff equal to `1` on `[-L, L]` and `0` outside `[-(L+1), L+1]`.
-/
def bulkCutoff (L u : ℝ) : ℝ := max 0 (min 1 (L + 1 - |u|))

/-- Definitional expansion of `ProbabilityTheory.bulkCutoff`. -/
theorem bulkCutoff_def (L u : ℝ) : bulkCutoff L u = max 0 (min 1 (L + 1 - |u|)) := (rfl)

/-- `bulkCutoff L u` is everywhere nonnegative. -/
theorem bulkCutoff_nonneg (L u : ℝ) : 0 ≤ bulkCutoff L u := le_max_left _ _

/-- `bulkCutoff L u` is everywhere at most `1`. -/
theorem bulkCutoff_le_one (L u : ℝ) : bulkCutoff L u ≤ 1 := max_le zero_le_one (min_le_left _ _)

/-- For every `L : ℝ`, `bulkCutoff L` is continuous on `ℝ`. -/
@[fun_prop] theorem continuous_bulkCutoff (L : ℝ) : Continuous (bulkCutoff L) := by
  have heq : bulkCutoff L = fun u ↦ max 0 (min 1 (L + 1 - |u|)) := funext (bulkCutoff_def L)
  rw [heq]
  exact continuous_const.max (continuous_const.min (continuous_const.sub continuous_abs))

/-- `bulkCutoff L u = 1` whenever `|u| ≤ L`. -/
theorem bulkCutoff_eq_one {L u : ℝ} (h : |u| ≤ L) : bulkCutoff L u = 1 := by
  rw [bulkCutoff_def, min_eq_left (by linarith), max_eq_right zero_le_one]

/-- `bulkCutoff L u = 0` whenever `L + 1 ≤ |u|`. -/
theorem bulkCutoff_eq_zero {L u : ℝ} (h : L + 1 ≤ |u|) : bulkCutoff L u = 0 := by
  rw [bulkCutoff_def, min_eq_right (by linarith), max_eq_left (by linarith)]

/-- Cauchy-weighted integral bound `∫ u, bulkCutoff L u / (u² + 1) ≤ π`. -/
theorem integral_bulkCutoff_div_sq_add_one_le (L : ℝ) :
    ∫ u : ℝ, bulkCutoff L u / (u ^ 2 + 1) ≤ Real.pi := by
  have hdom_eq : (fun u : ℝ ↦ 1 / (u ^ 2 + 1)) = fun u ↦ Real.pi * poissonKernel 1 u := by
    ext u
    rw [poissonKernel_def]
    field_simp [Real.pi_ne_zero]
  have hdom_int : Integrable (fun u : ℝ ↦ 1 / (u ^ 2 + 1)) volume :=
    hdom_eq ▸ (integrable_poissonKernel zero_lt_one).const_mul Real.pi
  have hf_cont : Continuous (fun u : ℝ ↦ bulkCutoff L u / (u ^ 2 + 1)) :=
    (continuous_bulkCutoff L).div ((continuous_pow 2).add continuous_const) fun u ↦ by positivity
  have hf_int : Integrable (fun u : ℝ ↦ bulkCutoff L u / (u ^ 2 + 1)) volume :=
    hdom_int.mono' hf_cont.aestronglyMeasurable (.of_forall fun u ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg (bulkCutoff_nonneg L u) (by positivity))]
      exact div_le_div_of_nonneg_right (bulkCutoff_le_one L u) (by positivity))
  calc ∫ u : ℝ, bulkCutoff L u / (u ^ 2 + 1)
      ≤ ∫ u : ℝ, 1 / (u ^ 2 + 1) :=
        integral_mono hf_int hdom_int fun u ↦
          div_le_div_of_nonneg_right (bulkCutoff_le_one L u) (by positivity)
    _ = Real.pi * ∫ u : ℝ, poissonKernel 1 u := by rw [hdom_eq, integral_const_mul]
    _ = Real.pi := by rw [integral_poissonKernel_eq_one zero_lt_one, mul_one]

/-- Deterministic inner/outer decomposition of `Im m_M(E + i / (N ρ))` using `bulkCutoff L`. -/
theorem im_resolventTransform_bulkScaledZ_le_in_add_out
    {N : ℕ} [NeZero N] {M : Matrix (Fin N) (Fin N) ℂ} (hM : M.IsHermitian)
    {E L : ℝ} (hE : E ∈ Set.Ioo (-2 : ℝ) 2) (hL : 1 ≤ L) :
    (resolventTransform (M.spectralMeasure hM : Measure ℝ) (bulkScaledZ E N 0 1)).im ≤
      stdSemicircleDensity E *
        (∑ j : Fin N,
          let u := (N : ℝ) * stdSemicircleDensity E *
            (hM.eigenvalues₀ (j.cast (Fintype.card_fin N).symm) - E)
          bulkCutoff L u / (u ^ 2 + 1)) +
      (2 / L) *
        (resolventTransform (M.spectralMeasure hM : Measure ℝ)
          (⟨E, L / ((N : ℝ) * stdSemicircleDensity E)⟩ : ℂ)).im := by
  have hρ : 0 < stdSemicircleDensity E := stdSemicircleDensity_pos_iff.mpr hE
  have hL_pos : 0 < L := lt_of_lt_of_le zero_lt_one hL
  let u : Fin N → ℝ := fun j ↦
    (N : ℝ) * stdSemicircleDensity E * (hM.eigenvalues₀ (j.cast (Fintype.card_fin N).symm) - E)
  have hlhs : (resolventTransform (M.spectralMeasure hM : Measure ℝ) (bulkScaledZ E N 0 1)).im =
      stdSemicircleDensity E * ∑ j : Fin N, 1 / (u j ^ 2 + 1) := by
    rw [bulkScaledZ_def, im_resolventTransform_spectralMeasure_eq_sum M hM E hρ 0 zero_lt_one]
    congr 1
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    dsimp only [u]; ring
  have hrhs_out : (2 / L) * (resolventTransform (M.spectralMeasure hM : Measure ℝ)
        (⟨E, L / ((N : ℝ) * stdSemicircleDensity E)⟩ : ℂ)).im =
      stdSemicircleDensity E * ∑ j : Fin N, 2 / (u j ^ 2 + L ^ 2) := by
    have hz_eq : (⟨E, L / ((N : ℝ) * stdSemicircleDensity E)⟩ : ℂ) =
        ⟨E + 0 / ((N : ℝ) * stdSemicircleDensity E), L / ((N : ℝ) * stdSemicircleDensity E)⟩ := by
      simp
    rw [hz_eq, im_resolventTransform_spectralMeasure_eq_sum M hM E hρ 0 hL_pos,
      mul_left_comm (2 / L), Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    dsimp only [u]
    have hden : (0 - u j) ^ 2 + L ^ 2 ≠ 0 := by positivity
    have hden' : u j ^ 2 + L ^ 2 ≠ 0 := by positivity
    field_simp [hL_pos.ne', hden, hden']
    ring
  rw [hlhs, hrhs_out, ← mul_add, ← Finset.sum_add_distrib]
  refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ ↦ ?_) hρ.le
  change 1 / (u j ^ 2 + 1) ≤ bulkCutoff L (u j) / (u j ^ 2 + 1) + 2 / (u j ^ 2 + L ^ 2)
  by_cases hle : |u j| ≤ L
  · rw [bulkCutoff_eq_one hle]
    linarith [show 0 ≤ 2 / (u j ^ 2 + L ^ 2) by positivity]
  · push Not at hle
    have hsq : L ^ 2 < u j ^ 2 := by
      rw [← sq_abs (u j)]
      exact pow_lt_pow_left₀ hle hL_pos.le two_ne_zero
    have h1 : 1 / (u j ^ 2 + 1) ≤ 2 / (u j ^ 2 + L ^ 2) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith
    have h2 : 0 ≤ bulkCutoff L (u j) / (u j ^ 2 + 1) :=
      div_nonneg (bulkCutoff_nonneg L (u j)) (by positivity)
    linarith

end BulkCutoffAndSplit

/-! ### Section 5: Uniform outer resolvent moment bound for `divisibleWigner` -/

section DivisibleWignerOuterMoment

private lemma measurable_im_resolventTransform_at
    {Ω : Type*} [MeasurableSpace Ω] {N : ℕ} [NeZero N]
    {M : Ω → Matrix (Fin N) (Fin N) ℂ} (hM : ∀ ω, (M ω).IsHermitian)
    (hM_meas : ∀ i j : Fin N, Measurable fun ω ↦ M ω i j)
    {E L : ℝ} (hE : E ∈ Set.Ioo (-2 : ℝ) 2) (hL : 0 < L) :
    Measurable fun ω ↦
      (resolventTransform ((M ω).spectralMeasure (hM ω) : Measure ℝ)
        (⟨E, L / ((N : ℝ) * stdSemicircleDensity E)⟩ : ℂ)).im := by
  have hρ : 0 < stdSemicircleDensity E := stdSemicircleDensity_pos_iff.mpr hE
  have hsub : Measurable
      (fun ω ↦ (⟨M ω, hM ω⟩ : {A : Matrix (Fin N) (Fin N) ℂ // A.IsHermitian})) :=
    (Matrix.measurable_iff.mpr hM_meas).subtype_mk
  have hcont : Continuous
      (fun A : {A : Matrix (Fin N) (Fin N) ℂ // A.IsHermitian} ↦
        stdSemicircleDensity E * ∑ j : Fin N,
          L / ((0 - (N : ℝ) * stdSemicircleDensity E *
            (A.property.eigenvalues₀ (j.cast (Fintype.card_fin N).symm) - E)) ^ 2 + L ^ 2)) := by
    refine continuous_const.mul (continuous_finsetSum Finset.univ fun j _ ↦ ?_)
    refine continuous_const.div ?_ fun _ ↦ by positivity
    refine ((continuous_const.sub (continuous_const.mul ?_)).pow 2).add continuous_const
    exact ((continuous_apply _).comp Matrix.continuous_eigenvalues₀).sub continuous_const
  have heq : (fun ω ↦ (resolventTransform ((M ω).spectralMeasure (hM ω) : Measure ℝ)
        (⟨E, L / ((N : ℝ) * stdSemicircleDensity E)⟩ : ℂ)).im) =
      (fun A : {A : Matrix (Fin N) (Fin N) ℂ // A.IsHermitian} ↦
        stdSemicircleDensity E * ∑ j : Fin N,
          L / ((0 - (N : ℝ) * stdSemicircleDensity E *
            (A.property.eigenvalues₀ (j.cast (Fintype.card_fin N).symm) - E)) ^ 2 + L ^ 2)) ∘
        fun ω ↦ ⟨M ω, hM ω⟩ := by
    ext ω
    have hz : (⟨E, L / ((N : ℝ) * stdSemicircleDensity E)⟩ : ℂ) =
        ⟨E + 0 / ((N : ℝ) * stdSemicircleDensity E), L / ((N : ℝ) * stdSemicircleDensity E)⟩ := by
      simp
    rw [hz]
    exact im_resolventTransform_spectralMeasure_eq_sum (M ω) (hM ω) E hρ 0 hL
  rw [heq]
  exact hcont.measurable.comp hsub

/-- Uniform `k`-th moment bound for the outer resolvent of `divisibleWigner (H N) (P N)` at
height `L / (N ρ)` with `L = N^(1/16)`. -/
theorem divisibleWigner_outer_resolvent_moment_bound
    {Ω : ℕ → Type*} [∀ N, MeasurableSpace (Ω N)]
    {P : ∀ N, Measure (Ω N)} [∀ N, IsProbabilityMeasure (P N)]
    {H : ∀ N, Ω N → Matrix (Fin N) (Fin N) ℂ} {c₁ c₂ c₃ ϑ B : ℝ}
    (hW : ∀ N, 0 < N → IsAsymptoticWignerMatrix (H N) (P N) c₁ c₂ c₃)
    (hT : ∀ N, 0 < N → ∀ i j : Fin N,
      HasSubexpTail (fun ω ↦ ((Real.sqrt N : ℝ) : ℂ) * H N ω i j) (P N) ϑ B)
    {E : ℝ} (hE : E ∈ Set.Ioo (-2 : ℝ) 2) {k : ℕ} (hk : 1 ≤ k) :
    ∃ C > (0 : ℝ), ∀ᶠ n : ℕ in Filter.atTop,
      let N := n + 1
      let L : ℝ := (N : ℝ) ^ ((1 : ℝ) / 16)
      ∫ ωg, ((2 / L) *
        (resolventTransform
          ((divisibleWigner (H N) (P N) ωg).spectralMeasure
            (isHermitian_divisibleWigner (hW N (Nat.succ_pos n)).isHermitian (P N) ωg) : Measure ℝ)
          (⟨E, L / ((N : ℝ) * stdSemicircleDensity E)⟩ : ℂ)).im) ^ k
        ∂((P N).prod (gaussianMatrixMeasure N)) ≤ C := by
  obtain ⟨hc₁, hc₁₂, hc₃, _, _, _, _, _, _, _, _⟩ :=
    (isAsymptoticWignerMatrix_def (H 1) (P 1) c₁ c₂ c₃).mp (hW 1 zero_lt_one)
  obtain ⟨hϑ, hB, _⟩ := (hasSubexpTail_def _ (P 1) ϑ B).mp (hT 1 zero_lt_one 0 0)
  set ρ : ℝ := stdSemicircleDensity E
  have hρ : 0 < ρ := stdSemicircleDensity_pos_iff.mpr hE
  have hE_abs : |E| < 2 := abs_lt.mpr ⟨hE.1, hE.2⟩
  set ϑ' : ℝ := min ϑ 1 / 2
  set B' : ℝ := max (B + 4 * Real.exp (1 / 2)) (Real.exp (4 ^ (min ϑ 1 / 2)))
  have hϑ' : 0 < ϑ' := by positivity
  have hB' : 0 < B' := lt_of_lt_of_le (by positivity) (le_max_left _ _)
  have hD : 0 < (k : ℝ) + 1 := by
    have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
    linarith
  obtain ⟨N₁, _, hlaw⟩ := bulk_entrywise_local_semicircle_law_uniform
    (c₁ := c₁) (c₂ := c₂ + 1) (c₃ := c₃ + 1) (ϑ := ϑ') (B := B') (E := E)
    (δ₀ := 1 / 32) (δ := 1 / 128) (D := (k : ℝ) + 1)
    hc₁ (by linarith) (by linarith) hϑ' hB' hE (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) hD
  refine ⟨(4 : ℝ) ^ k + (2 * ρ) ^ k, by positivity, ?_⟩
  have ht_small : ∀ᶠ n : ℕ in atTop, divisibleTime (n + 1) ≤ min (c₁ / 2) 1 := by
    have hcomp := tendsto_divisibleTime.comp (tendsto_add_atTop_nat 1)
    exact ((tendsto_order.mp hcomp).2 _ (lt_min (by positivity) zero_lt_one)).mono fun _ h ↦ h.le
  have h_im_lo : ∀ᶠ n : ℕ in atTop, ((n + 1 : ℕ) : ℝ) ^ (-(1 : ℝ) / 32) ≤ ρ⁻¹ := by
    have h := (tendsto_add_atTop_nat 1).eventually
      (eventually_nat_rpow_neg_le (α := (1 : ℝ) / 32) (by norm_num) (inv_pos.mpr hρ))
    refine h.mono fun n hn ↦ ?_
    rwa [← neg_div] at hn
  have h_im_hi : ∀ᶠ n : ℕ in atTop, ρ⁻¹ * ((n + 1 : ℕ) : ℝ) ^ (-(15 : ℝ) / 16) ≤ 2 := by
    have h := (tendsto_add_atTop_nat 1).eventually
      (eventually_nat_rpow_neg_le (α := (15 : ℝ) / 16) (by norm_num)
        (by positivity : 0 < 2 * ρ))
    refine h.mono fun n hn ↦ ?_
    rw [← neg_div] at hn
    calc ρ⁻¹ * ((n + 1 : ℕ) : ℝ) ^ (-(15 : ℝ) / 16)
        ≤ ρ⁻¹ * (2 * ρ) := mul_le_mul_of_nonneg_left hn (inv_nonneg.mpr hρ.le)
      _ = 2 := by field_simp [hρ.ne']
  have h_err : ∀ᶠ n : ℕ in atTop, Real.sqrt ρ * ((n + 1 : ℕ) : ℝ) ^ (-(3 : ℝ) / 128) ≤ 1 := by
    have hsq_pos : 0 < Real.sqrt ρ := Real.sqrt_pos.mpr hρ
    have h := (tendsto_add_atTop_nat 1).eventually
      (eventually_nat_rpow_neg_le (α := (3 : ℝ) / 128) (by norm_num) (inv_pos.mpr hsq_pos))
    refine h.mono fun n hn ↦ ?_
    rw [← neg_div] at hn
    calc Real.sqrt ρ * ((n + 1 : ℕ) : ℝ) ^ (-(3 : ℝ) / 128)
        ≤ Real.sqrt ρ * (Real.sqrt ρ)⁻¹ := mul_le_mul_of_nonneg_left hn hsq_pos.le
      _ = 1 := mul_inv_cancel₀ hsq_pos.ne'
  filter_upwards [eventually_ge_atTop N₁, ht_small, h_im_lo, h_im_hi, h_err] with
      n hn_ge htn him_lo him_hi herr
  intro N L
  have hN_pos_nat : 0 < N := Nat.succ_pos n
  have : NeZero N := ⟨hN_pos_nat.ne'⟩
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN_pos_nat
  have hN_ge1 : (1 : ℝ) ≤ (N : ℝ) := Nat.one_le_cast.mpr hN_pos_nat
  have hN_ge_N₁ : N₁ ≤ N := hn_ge.trans (Nat.le_succ n)
  have hL_ge1 : 1 ≤ L := Real.one_le_rpow hN_ge1 (by norm_num)
  have hL_pos : 0 < L := lt_of_lt_of_le zero_lt_one hL_ge1
  set μ := (P N).prod (gaussianMatrixMeasure N)
  set z : ℂ := ⟨E, L / ((N : ℝ) * ρ)⟩
  have hz_im_eq : z.im = ρ⁻¹ * (N : ℝ) ^ (-(15 : ℝ) / 16) := by
    change L / ((N : ℝ) * ρ) = _
    dsimp only [L]
    calc (N : ℝ) ^ ((1 : ℝ) / 16) / ((N : ℝ) * ρ)
        = ρ⁻¹ * ((N : ℝ) ^ ((1 : ℝ) / 16) / (N : ℝ) ^ (1 : ℝ)) := by
          rw [Real.rpow_one]; ring
      _ = ρ⁻¹ * (N : ℝ) ^ (-(15 : ℝ) / 16) := by
          rw [← Real.rpow_sub hN_pos]; congr 2; ring
  have hz_pos : 0 < z.im := by
    change 0 < L / ((N : ℝ) * ρ); positivity
  have hz_mem : z ∈ bulkDomain E N (1 / 32) := by
    rw [mem_bulkDomain]
    refine ⟨by simp [z]; linarith, ?_, ?_⟩
    · rw [hz_im_eq]
      calc (N : ℝ) ^ (-(1 : ℝ) + 1 / 32)
          = (N : ℝ) ^ (-(1 : ℝ) / 32) * (N : ℝ) ^ (-(15 : ℝ) / 16) := by
            rw [← Real.rpow_add hN_pos]; congr 1; ring
        _ ≤ ρ⁻¹ * (N : ℝ) ^ (-(15 : ℝ) / 16) :=
            mul_le_mul_of_nonneg_right him_lo (Real.rpow_nonneg hN_pos.le _)
    · rw [hz_im_eq]; exact him_hi
  have hDW := isAsymptoticWignerMatrix_divisibleWigner hN_pos_nat (hW N hN_pos_nat) htn
  have hDT := fun i j ↦ hasSubexpTail_divisibleWigner hN_pos_nat (hT N hN_pos_nat) i j
  obtain ⟨E_bad, hE_meas, hE_prob, hgood⟩ := hlaw hN_ge_N₁ hDW hDT
  let hM := fun ωg ↦ isHermitian_divisibleWigner (hW N hN_pos_nat).isHermitian (P N) ωg
  let f : Ω N × (Fin N × Fin N → ℝ) → ℝ := fun ωg ↦
    (2 / L) * (resolventTransform ((divisibleWigner (H N) (P N) ωg).spectralMeasure (hM ωg) :
      Measure ℝ) z).im
  have hf_meas : Measurable f :=
    measurable_const.mul (measurable_im_resolventTransform_at hM
      (measurable_divisibleWigner_apply hN_pos_nat
        ((isAsymptoticWignerMatrix_def _ _ _ _ _).mp (hW N hN_pos_nat)).2.2.2.2.1 (P N))
      hE hL_pos)
  have hf_bounds : ∀ ωg, 0 ≤ f ωg ∧ f ωg ≤ 2 * ρ * (N : ℝ) := fun ωg ↦ by
    have hz_eq : z = ⟨E + 0 / ((N : ℝ) * ρ), L / ((N : ℝ) * ρ)⟩ := by simp [z]
    have him := im_resolventTransform_spectralMeasure_eq_sum
      (divisibleWigner (H N) (P N) ωg) (hM ωg) E hρ 0 hL_pos
    rw [← hz_eq] at him
    have him_nn : 0 ≤ (resolventTransform
        ((divisibleWigner (H N) (P N) ωg).spectralMeasure (hM ωg) : Measure ℝ) z).im := by
      rw [him]; exact mul_nonneg hρ.le (Finset.sum_nonneg fun _ _ ↦ by positivity)
    have him_le : (resolventTransform
        ((divisibleWigner (H N) (P N) ωg).spectralMeasure (hM ωg) : Measure ℝ) z).im ≤
        ρ * (N : ℝ) / L := by
      rw [him]
      calc ρ * ∑ j : Fin N, L / ((0 - (N : ℝ) * ρ *
              ((hM ωg).eigenvalues₀ (j.cast (Fintype.card_fin N).symm) - E)) ^ 2 + L ^ 2)
          ≤ ρ * ∑ _j : Fin N, L / L ^ 2 := by
            refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ ↦ ?_) hρ.le
            exact div_le_div_of_nonneg_left hL_pos.le (by positivity) (by nlinarith)
        _ = ρ * (N : ℝ) / L := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
            field_simp [hL_pos.ne']
    refine ⟨mul_nonneg (by positivity) him_nn, ?_⟩
    calc f ωg ≤ (2 / L) * (ρ * (N : ℝ) / L) :=
          mul_le_mul_of_nonneg_left him_le (by positivity)
      _ = 2 * ρ * (N : ℝ) / L ^ 2 := by ring
      _ ≤ 2 * ρ * (N : ℝ) := by
          refine div_le_self (by positivity) ?_
          nlinarith
  have hf_int : Integrable (fun ωg ↦ f ωg ^ k) μ :=
    Integrable.of_bound (hf_meas.pow_const k).aestronglyMeasurable ((2 * ρ * (N : ℝ)) ^ k)
      (.of_forall fun ωg ↦ by
        obtain ⟨h0, hle⟩ := hf_bounds ωg
        rw [Real.norm_eq_abs, abs_of_nonneg (pow_nonneg h0 k)]
        exact pow_le_pow_left₀ h0 hle k)
  have hf_good : ∀ ωg, ωg ∉ E_bad → f ωg ≤ 4 := fun ωg hωg ↦ by
    have hloc := norm_resolventTransform_sub_semicircle_of_entrywise (hM ωg) hz_pos
      (fun i ↦ by simpa only [↓reduceIte] using (hgood ωg hωg).2 z hz_mem i i)
    have hNw_eq : (N : ℝ) * z.im = ρ⁻¹ * (N : ℝ) ^ ((1 : ℝ) / 16) := by
      change (N : ℝ) * (L / ((N : ℝ) * ρ)) = _
      dsimp only [L]
      field_simp [hN_pos.ne', hρ.ne']
    have hloc1 : ‖resolventTransform
        ((divisibleWigner (H N) (P N) ωg).spectralMeasure (hM ωg) : Measure ℝ) z -
        resolventTransform (semicircleReal 0 1) z‖ ≤ 1 := by
      refine hloc.trans ?_
      have hsq_eq : Real.sqrt ((N : ℝ) * z.im) =
          (Real.sqrt ρ)⁻¹ * (N : ℝ) ^ ((1 : ℝ) / 32) := by
        rw [hNw_eq, Real.sqrt_mul (inv_nonneg.mpr hρ.le), Real.sqrt_inv,
          Real.sqrt_eq_rpow ((N : ℝ) ^ ((1 : ℝ) / 16)), ← Real.rpow_mul hN_pos.le]
        congr 2; norm_num
      rw [hsq_eq]
      calc (N : ℝ) ^ ((1 : ℝ) / 128) / ((Real.sqrt ρ)⁻¹ * (N : ℝ) ^ ((1 : ℝ) / 32))
          = Real.sqrt ρ * ((N : ℝ) ^ ((1 : ℝ) / 128) / (N : ℝ) ^ ((1 : ℝ) / 32)) := by
            rw [div_mul_eq_div_div, div_inv_eq_mul, mul_comm _ (Real.sqrt ρ), mul_div_assoc]
        _ = Real.sqrt ρ * (N : ℝ) ^ (-(3 : ℝ) / 128) := by
            rw [← Real.rpow_sub hN_pos]; congr 2; norm_num
        _ ≤ 1 := herr
    have hmsc_le : (resolventTransform (semicircleReal 0 1) z).im ≤ 1 :=
      im_resolventTransform_semicircleReal_zero_one_le_one hz_pos
    have him_le2 : (resolventTransform
        ((divisibleWigner (H N) (P N) ωg).spectralMeasure (hM ωg) : Measure ℝ) z).im ≤ 2 := by
      have h1 := ((le_abs_self _).trans (Complex.abs_im_le_norm _)).trans hloc1
      rw [Complex.sub_im] at h1
      linarith
    have h2L : 2 / L ≤ 2 := div_le_self (by norm_num) hL_ge1
    calc f ωg ≤ 2 * 2 :=
          mul_le_mul h2L him_le2
            (by
              have h0 := (hf_bounds ωg).1
              exact nonneg_of_mul_nonneg_right h0 (by positivity))
            zero_le_two
      _ = 4 := by norm_num
  have hind_int : Integrable (E_bad.indicator fun _ ↦ (2 * ρ * (N : ℝ)) ^ k) μ :=
    (integrable_indicator_iff hE_meas).mpr integrableOn_const
  have hdom : ∀ ωg,
      f ωg ^ k ≤ (4 : ℝ) ^ k + E_bad.indicator (fun _ ↦ (2 * ρ * (N : ℝ)) ^ k) ωg := by
    intro ωg
    by_cases hωg : ωg ∈ E_bad
    · rw [Set.indicator_of_mem hωg]
      have hle := pow_le_pow_left₀ (hf_bounds ωg).1 (hf_bounds ωg).2 k
      linarith [show (0 : ℝ) ≤ (4 : ℝ) ^ k by positivity]
    · rw [Set.indicator_of_notMem hωg, add_zero]
      exact pow_le_pow_left₀ (hf_bounds ωg).1 (hf_good ωg hωg) k
  change ∫ ωg, f ωg ^ k ∂μ ≤ (4 : ℝ) ^ k + (2 * ρ) ^ k
  calc ∫ ωg, f ωg ^ k ∂μ
      ≤ ∫ ωg, ((4 : ℝ) ^ k + E_bad.indicator (fun _ ↦ (2 * ρ * (N : ℝ)) ^ k) ωg) ∂μ :=
        integral_mono hf_int ((integrable_const _).add hind_int) hdom
    _ = (4 : ℝ) ^ k + μ.real E_bad * (2 * ρ * (N : ℝ)) ^ k := by
        rw [integral_add (integrable_const _) hind_int, integral_const,
          integral_indicator_const _ hE_meas, probReal_univ, one_smul, smul_eq_mul]
    _ ≤ (4 : ℝ) ^ k + (N : ℝ) ^ (-((k : ℝ) + 1)) * (2 * ρ * (N : ℝ)) ^ k := by
        gcongr
    _ = (4 : ℝ) ^ k + (2 * ρ) ^ k * (N : ℝ)⁻¹ := by
        congr 1
        rw [mul_pow, ← Real.rpow_natCast (N : ℝ) k, mul_comm ((2 * ρ) ^ k), ← mul_assoc,
          ← Real.rpow_add hN_pos, show -((k : ℝ) + 1) + (k : ℝ) = -(1 : ℝ) by ring,
          Real.rpow_neg_one, mul_comm]
    _ ≤ (4 : ℝ) ^ k + (2 * ρ) ^ k := by
        have hinv : (N : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hN_ge1
        have hmul : (2 * ρ) ^ k * (N : ℝ)⁻¹ ≤ (2 * ρ) ^ k * 1 :=
          mul_le_mul_of_nonneg_left hinv (by positivity)
        linarith

end DivisibleWignerOuterMoment

end ProbabilityTheory

end
