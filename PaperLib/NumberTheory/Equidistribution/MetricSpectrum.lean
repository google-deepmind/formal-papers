module

public import PaperLib.NumberTheory.Equidistribution.Polynomial

import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Asymptotic Perturbation, Metric Weyl Criteria, and the Mendès France Spectrum

This module develops asymptotic modulo-$\mathbb{Z}$ perturbation stability of equidistribution
modulo one, the Davenport–Erdős–LeVeque second-moment metric criterion, Koksma's almost-everywhere
equidistribution theorem for exponential sequences $\zeta \alpha^n$ ($\alpha > 1$), and the
invariance, Lebesgue nullity, and generic emptiness on exponential sequences of the Mendès France
spectrum:

- Asymptotic nearest-integer perturbation stability
  (`Real.IsEquidistributedModOne.of_tendsto_distInt_sub_zero`,
  `Real.isEquidistributedModOne_congr_tendsto_distInt_zero`,
  `Real.IsEquidistributedModOne.of_tendsto_sub_zero`).
- The Davenport–Erdős–LeVeque metric exponential-sum criterion
  (`Real.tendsto_stdExp_avg_zero_ae_of_summable`, `Real.isEquidistributedModOne_ae_of_summable`)
  and Koksma's exponential equidistribution theorem (`Real.ae_isEquidistributedModOne_mul_pow`).
- The Mendès France spectrum `Real.mendesFranceSpectrum`, its structural invariances and
  constant/integer/linear benchmarks, universal Lebesgue nullity
  (`Real.volume_mendesFranceSpectrum_eq_zero`), and almost-everywhere emptiness along $\xi \alpha^n$
  for $\alpha > 1$ (`Real.ae_mendesFranceSpectrum_mul_pow_eq_empty`).

## Main declarations

- `Real.IsEquidistributedModOne.of_tendsto_distInt_sub_zero`,
  `Real.isEquidistributedModOne_congr_tendsto_distInt_zero`,
  `Real.IsEquidistributedModOne.of_tendsto_sub_zero`: stability of equidistribution modulo one
  under perturbations with $\|t_n - s_n\| \to 0$ or $t_n - s_n \to 0$.
- `Real.tendsto_stdExp_avg_zero_ae_of_summable`, `Real.isEquidistributedModOne_ae_of_summable`:
  Davenport–Erdős–LeVeque almost-everywhere Weyl criterion on finite measure spaces.
- `Real.ae_isEquidistributedModOne_mul_pow`: Koksma's theorem that $n \mapsto \zeta \alpha^n$ is
  equidistributed modulo one for Lebesgue-almost every $\zeta \in \mathbb{R}$ when $\alpha > 1$.
- `Real.mendesFranceSpectrum`: the Mendès France spectrum $\mathrm{sp}(s)$ of irrational
  frequencies $\theta \in (0, 1)$ for which $n \mapsto s_n - n\theta$ fails to be equidistributed
  modulo $1$.
- `Real.mendesFranceSpectrum_const_eq_empty`, `Real.mendesFranceSpectrum_intCast_eq_empty`,
  `Real.mem_mendesFranceSpectrum_nat_mul`, `Real.mendesFranceSpectrum_add_const`,
  `Real.mendesFranceSpectrum_add_int`, `Real.mendesFranceSpectrum_shift`,
  `Real.mendesFranceSpectrum_congr_tendsto_distInt_zero`: benchmarks and structural invariances of
  the Mendès France spectrum.
- `Real.volume_mendesFranceSpectrum_eq_zero`, `Real.ae_mendesFranceSpectrum_mul_pow_eq_empty`:
  Lebesgue nullity of $\mathrm{sp}(s)$ for every sequence $s$ and almost-everywhere emptiness of
  $\mathrm{sp}((\xi \alpha^n)_{n \ge 1})$ for $\alpha > 1$.

## References

* Hikmet Burak Özcan, *The spectrum of $(ξα^n)$ can be uncountable*, arXiv:2609.07714 (2026)
  (source licensed under CC BY 4.0).
-/

@[expose] public section

namespace Real

/-! ### Asymptotic nearest-integer perturbation stability -/

private lemma distInt_nat_mul_le (h : ℕ) (x : ℝ) :
    distInt ((h : ℝ) * x) ≤ (h : ℝ) * distInt x := by
  induction h with
  | zero => simp
  | succ h ih =>
    rw [Nat.cast_succ, add_mul, one_mul]
    exact (distInt_add_le ((h : ℝ) * x) x).trans (by linarith)

private lemma tendsto_cesaro_Icc_zero_of_tendsto_zero {u : ℕ → ℂ}
    (hu : Filter.Tendsto u Filter.atTop (nhds 0)) :
    Filter.Tendsto (fun N : ℕ ↦ (N : ℂ)⁻¹ * ∑ n ∈ Finset.Icc 1 N, u n)
      Filter.atTop (nhds 0) := by
  rw [Metric.tendsto_atTop] at hu ⊢
  intro ε hε
  obtain ⟨N₀, hN₀⟩ := hu (ε / 2) (half_pos hε)
  set C : ℝ := ∑ n ∈ Finset.Icc 1 N₀, ‖u n‖
  obtain ⟨N₁, hN₁⟩ := exists_nat_gt (2 * C / ε)
  refine ⟨max (max N₀ N₁) 1, fun N hN ↦ ?_⟩
  have hNN₀ : N₀ ≤ N := le_trans (le_max_left N₀ N₁) (le_of_max_le_left hN)
  have hNN₁ : N₁ ≤ N := le_trans (le_max_right N₀ N₁) (le_of_max_le_left hN)
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (le_of_max_le_right hN)
  rw [dist_zero_right, norm_mul, norm_inv, Complex.norm_natCast]
  have hunion : Finset.Icc 1 N = Finset.Icc 1 N₀ ∪ Finset.Icc (N₀ + 1) N := by
    ext n; simp only [Finset.mem_Icc, Finset.mem_union]; omega
  have hdisj : Disjoint (Finset.Icc 1 N₀) (Finset.Icc (N₀ + 1) N) :=
    Finset.disjoint_left.mpr fun n hn1 hn2 ↦ by rw [Finset.mem_Icc] at hn1 hn2; omega
  have hsum_le : ‖∑ n ∈ Finset.Icc 1 N, u n‖ ≤ C + ((N - N₀ : ℕ) : ℝ) * (ε / 2) := by
    rw [hunion, Finset.sum_union hdisj]
    refine (norm_add_le _ _).trans (add_le_add (norm_sum_le _ _) ((norm_sum_le _ _).trans ?_))
    refine (Finset.sum_le_sum (g := fun _ ↦ ε / 2) fun n hn ↦ ?_).trans ?_
    · rw [Finset.mem_Icc] at hn
      simpa only [dist_zero_right] using (hN₀ n (by omega)).le
    · rw [Finset.sum_const, Nat.card_Icc, nsmul_eq_mul, show N + 1 - (N₀ + 1) = N - N₀ by omega]
  have htail_le : ((N - N₀ : ℕ) : ℝ) ≤ (N : ℝ) := Nat.cast_le.mpr (Nat.sub_le N N₀)
  have hC_div : C / (N : ℝ) < ε / 2 := by
    rw [div_lt_iff₀ hNpos]
    linarith [(div_lt_iff₀ hε).mp (hN₁.trans_le (Nat.cast_le.mpr hNN₁))]
  calc (N : ℝ)⁻¹ * ‖∑ n ∈ Finset.Icc 1 N, u n‖
    _ ≤ (N : ℝ)⁻¹ * (C + (N : ℝ) * (ε / 2)) := by gcongr; exact hsum_le.trans (by gcongr)
    _ = C / (N : ℝ) + ε / 2 := by field_simp
    _ < ε := by linarith

/-- If $s$ is equidistributed modulo $1$ and $\lim_{n \to \infty} \|t_n - s_n\| = 0$, then $t$ is
equidistributed modulo $1$ (Kuipers–Niederreiter, Chapter 1, Theorem 1.2). -/
theorem IsEquidistributedModOne.of_tendsto_distInt_sub_zero {s t : ℕ → ℝ}
    (hs : IsEquidistributedModOne s)
    (h : Filter.Tendsto (fun n ↦ distInt (t n - s n)) Filter.atTop (nhds 0)) :
    IsEquidistributedModOne t := by
  refine isEquidistributedModOne_of_tendsto_stdExp fun k hk ↦ ?_
  have hterm : Filter.Tendsto
      (fun n : ℕ ↦ CircleMethod.stdExp ((k : ℝ) * t n) - CircleMethod.stdExp ((k : ℝ) * s n))
      Filter.atTop (nhds 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have hrhs : Filter.Tendsto (fun n : ℕ ↦ (2 * Real.pi * (k : ℝ)) * distInt (t n - s n))
        Filter.atTop (nhds 0) := by simpa only [mul_zero] using h.const_mul (2 * Real.pi * (k : ℝ))
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hrhs
      (fun _ ↦ norm_nonneg _) fun n ↦ ?_
    calc ‖CircleMethod.stdExp ((k : ℝ) * t n) - CircleMethod.stdExp ((k : ℝ) * s n)‖
      _ ≤ 2 * Real.pi * distInt ((k : ℝ) * t n - (k : ℝ) * s n) :=
        CircleMethod.norm_stdExp_sub_stdExp_le_two_pi_mul_distInt _ _
      _ = 2 * Real.pi * distInt ((k : ℝ) * (t n - s n)) := by rw [← mul_sub]
      _ ≤ 2 * Real.pi * ((k : ℝ) * distInt (t n - s n)) := by
        gcongr; exact distInt_nat_mul_le k (t n - s n)
      _ = (2 * Real.pi * (k : ℝ)) * distInt (t n - s n) := by ring
  have hsum := (hs.tendsto_stdExp hk).add (tendsto_cesaro_Icc_zero_of_tendsto_zero hterm)
  rw [add_zero] at hsum
  refine hsum.congr fun N ↦ ?_
  rw [← mul_add, ← Finset.sum_add_distrib]
  exact congrArg _ (Finset.sum_congr rfl fun _ _ ↦ by abel)

/-- Asymptotic modulo-$\mathbb{Z}$ congruence invariance: if
$\lim_{n \to \infty} \|t_n - s_n\| = 0$, then $s$ is equidistributed modulo $1$ if and only if $t$
is equidistributed modulo $1$. -/
theorem isEquidistributedModOne_congr_tendsto_distInt_zero {s t : ℕ → ℝ}
    (h : Filter.Tendsto (fun n ↦ distInt (t n - s n)) Filter.atTop (nhds 0)) :
    IsEquidistributedModOne s ↔ IsEquidistributedModOne t :=
  ⟨fun hs ↦ hs.of_tendsto_distInt_sub_zero h,
    fun ht ↦ ht.of_tendsto_distInt_sub_zero (by simpa only [distInt_sub_comm] using h)⟩

/-- If $s$ is equidistributed modulo $1$ and $\lim_{n \to \infty} (t_n - s_n) = 0$, then $t$ is
equidistributed modulo $1$. -/
theorem IsEquidistributedModOne.of_tendsto_sub_zero {s t : ℕ → ℝ}
    (hs : IsEquidistributedModOne s)
    (h : Filter.Tendsto (fun n ↦ t n - s n) Filter.atTop (nhds 0)) :
    IsEquidistributedModOne t :=
  hs.of_tendsto_distInt_sub_zero <| tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (by simpa only [abs_zero] using h.abs) (fun _ ↦ distInt_nonneg _) (fun _ ↦ distInt_le_abs _)

/-! ### Davenport–Erdős–LeVeque criterion -/

private noncomputable def stdExpCesaro {Ω : Type*} (f : Ω → ℕ → ℝ) (N : ℕ) (ω : Ω) : ℂ :=
  (N : ℂ)⁻¹ * ∑ n ∈ Finset.Icc 1 N, CircleMethod.stdExp (f ω n)

private lemma measurable_stdExpCesaro {Ω : Type*} [MeasurableSpace Ω] {f : Ω → ℕ → ℝ}
    (hf : ∀ n, Measurable fun ω ↦ f ω n) (N : ℕ) :
    Measurable (stdExpCesaro f N) := by
  unfold stdExpCesaro
  exact (Finset.measurable_sum _ fun n _ ↦
    CircleMethod.continuous_stdExp.measurable.comp (hf n)).const_mul _

private lemma norm_stdExpCesaro_le_one {Ω : Type*} (f : Ω → ℕ → ℝ) (N : ℕ) (ω : Ω) :
    ‖stdExpCesaro f N ω‖ ≤ 1 := by
  simpa only [stdExpCesaro, one_mul, Nat.add_zero] using norm_stdExp_avg_le_one (f ω) 1 N 0

private lemma integrable_norm_stdExpCesaro_sq {Ω : Type*} [MeasurableSpace Ω]
    (μ : MeasureTheory.Measure Ω) [MeasureTheory.IsFiniteMeasure μ] {f : Ω → ℕ → ℝ}
    (hf : ∀ n, Measurable fun ω ↦ f ω n) (N : ℕ) :
    MeasureTheory.Integrable (fun ω ↦ ‖stdExpCesaro f N ω‖ ^ 2) μ := by
  refine MeasureTheory.Integrable.of_bound
    (((measurable_stdExpCesaro hf N).norm.pow_const 2).aestronglyMeasurable) 1 ?_
  filter_upwards with ω
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
  nlinarith [norm_stdExpCesaro_le_one f N ω, norm_nonneg (stdExpCesaro f N ω)]

private lemma norm_stdExpCesaro_sub_le {Ω : Type*} (f : Ω → ℕ → ℝ) {A B : ℕ}
    (hA : 1 ≤ A) (hAB : A ≤ B) (ω : Ω) :
    ‖stdExpCesaro f B ω - stdExpCesaro f A ω‖ ≤ 2 * ((B - A : ℕ) : ℝ) / (A : ℝ) := by
  have hApos : (0 : ℝ) < (A : ℝ) := Nat.cast_pos.mpr hA
  have hBpos : (0 : ℝ) < (B : ℝ) := Nat.cast_pos.mpr (le_trans hA hAB)
  have hB0 : (B : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hA0 : (A : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  set SA : ℂ := ∑ n ∈ Finset.Icc 1 A, CircleMethod.stdExp (f ω n)
  set SB : ℂ := ∑ n ∈ Finset.Icc 1 B, CircleMethod.stdExp (f ω n)
  have hunion : Finset.Icc 1 B = Finset.Icc 1 A ∪ Finset.Icc (A + 1) B := by
    ext n; simp only [Finset.mem_Icc, Finset.mem_union]; omega
  have hdisj : Disjoint (Finset.Icc 1 A) (Finset.Icc (A + 1) B) :=
    Finset.disjoint_left.mpr fun n hn1 hn2 ↦ by rw [Finset.mem_Icc] at hn1 hn2; omega
  have hnorm_diff : ‖SB - SA‖ ≤ ((B - A : ℕ) : ℝ) := by
    have hSB_sub : SB - SA = ∑ n ∈ Finset.Icc (A + 1) B, CircleMethod.stdExp (f ω n) := by
      dsimp only [SA, SB]; rw [hunion, Finset.sum_union hdisj, add_sub_cancel_left]
    rw [hSB_sub]
    refine (norm_sum_le _ _).trans ?_
    simp only [CircleMethod.norm_stdExp, Finset.sum_const, Nat.card_Icc, nsmul_eq_mul, mul_one]
    exact_mod_cast (by omega : B + 1 - (A + 1) ≤ B - A)
  have hSA_le : ‖SA‖ ≤ (A : ℝ) := norm_sum_stdExp_Icc_le (f ω) A
  have hid : stdExpCesaro f B ω - stdExpCesaro f A ω =
      (B : ℂ)⁻¹ * (SB - SA) + ((B : ℂ)⁻¹ - (A : ℂ)⁻¹) * SA := by
    dsimp only [stdExpCesaro, SA, SB]; ring
  have hinv_diff : ‖(B : ℂ)⁻¹ - (A : ℂ)⁻¹‖ * ‖SA‖ ≤ ((B - A : ℕ) : ℝ) / (B : ℝ) := by
    have h1 : (B : ℂ)⁻¹ - (A : ℂ)⁻¹ = -(((B : ℂ) - (A : ℂ)) / ((B : ℂ) * (A : ℂ))) := by
      field_simp; ring
    have hBA_cast : (B : ℂ) - (A : ℂ) = ((B - A : ℕ) : ℂ) := by
      exact_mod_cast (Nat.cast_sub hAB : ((B - A : ℕ) : ℝ) = (B : ℝ) - (A : ℝ)).symm
    rw [h1, hBA_cast, norm_neg, norm_div, norm_mul, Complex.norm_natCast, Complex.norm_natCast,
      Complex.norm_natCast]
    calc ((B - A : ℕ) : ℝ) / ((B : ℝ) * (A : ℝ)) * ‖SA‖
      _ ≤ ((B - A : ℕ) : ℝ) / ((B : ℝ) * (A : ℝ)) * (A : ℝ) := by gcongr
      _ = ((B - A : ℕ) : ℝ) / (B : ℝ) := by field_simp
  calc ‖stdExpCesaro f B ω - stdExpCesaro f A ω‖
    _ ≤ ‖(B : ℂ)⁻¹ * (SB - SA)‖ + ‖((B : ℂ)⁻¹ - (A : ℂ)⁻¹) * SA‖ := hid ▸ norm_add_le _ _
    _ = ((B : ℝ)⁻¹ * ‖SB - SA‖) + ‖(B : ℂ)⁻¹ - (A : ℂ)⁻¹‖ * ‖SA‖ := by
      rw [norm_mul, norm_inv, Complex.norm_natCast, norm_mul]
    _ ≤ (B : ℝ)⁻¹ * ((B - A : ℕ) : ℝ) + ((B - A : ℕ) : ℝ) / (B : ℝ) := by gcongr
    _ = 2 * ((B - A : ℕ) : ℝ) / (B : ℝ) := by ring
    _ ≤ 2 * ((B - A : ℕ) : ℝ) / (A : ℝ) := by gcongr

private noncomputable def geomBlockRatio (M : ℕ) : ℝ :=
  ((M : ℝ) + 1) / (M : ℝ)

private noncomputable def geomBlockFloor (M k : ℕ) : ℕ :=
  ⌊geomBlockRatio M ^ k⌋₊

private lemma one_add_mul_le_pow {x : ℝ} (hx : 0 ≤ x) (k : ℕ) :
    1 + (k : ℝ) * x ≤ (1 + x) ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, Nat.cast_succ]
    nlinarith [mul_le_mul_of_nonneg_right ih (by linarith : 0 ≤ 1 + x),
      mul_nonneg (Nat.cast_nonneg k) (sq_nonneg x)]

private lemma geomBlockFloor_props {M k : ℕ} (hM : 2 ≤ M)
    (hk : 2 * (M : ℝ) ≤ geomBlockRatio M ^ k) :
    3 ≤ geomBlockFloor M k ∧
      geomBlockFloor M k < geomBlockFloor M (k + 1) ∧
      ((geomBlockFloor M (k + 1) - geomBlockFloor M k : ℕ) : ℝ) ≤
        2 * (geomBlockFloor M k : ℝ) / (M : ℝ) ∧
      1 / (4 * (M : ℝ)) ≤
        ∑ N ∈ Finset.Ico (geomBlockFloor M k) (geomBlockFloor M (k + 1)), (N : ℝ)⁻¹ := by
  have hMpos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr (by omega)
  have hM2 : (2 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM
  set r := geomBlockRatio M
  have hr_eq : r = 1 + 1 / (M : ℝ) := by dsimp [r, geomBlockRatio]; field_simp
  have hr_pos : 0 < r := by rw [hr_eq]; positivity
  have hr_le : r ≤ 3 / 2 := by
    rw [hr_eq]; linarith [one_div_le_one_div_of_le zero_lt_two hM2]
  set B₀ := geomBlockFloor M k
  set B₁ := geomBlockFloor M (k + 1)
  have hB₀_le : (B₀ : ℝ) ≤ r ^ k := Nat.floor_le (pow_nonneg hr_pos.le k)
  have hlt_B₀ : r ^ k - 1 < (B₀ : ℝ) := by
    have := Nat.lt_floor_add_one (r ^ k); dsimp [B₀, geomBlockFloor] at *; linarith
  have hB₁_le : (B₁ : ℝ) ≤ r ^ (k + 1) := Nat.floor_le (pow_nonneg hr_pos.le (k + 1))
  have hlt_B₁ : r ^ (k + 1) - 1 < (B₁ : ℝ) := by
    have := Nat.lt_floor_add_one (r ^ (k + 1)); dsimp [B₁, geomBlockFloor] at *; linarith
  have hrk_step : r ^ (k + 1) = r ^ k + r ^ k / (M : ℝ) := by rw [pow_succ, hr_eq]; ring
  have hB₀_ge3 : 3 ≤ B₀ := by
    have hnat : 3 < B₀ + 1 := by exact_mod_cast (show (3 : ℝ) < (B₀ : ℝ) + 1 by linarith)
    omega
  have hB₀_lt_B₁ : B₀ < B₁ := by
    have hdiv : 2 ≤ r ^ k / (M : ℝ) := by rw [le_div_iff₀ hMpos]; linarith
    exact_mod_cast (show (B₀ : ℝ) < (B₁ : ℝ) by linarith)
  have hdiff_upper : ((B₁ - B₀ : ℕ) : ℝ) ≤ 2 * (B₀ : ℝ) / (M : ℝ) := by
    rw [Nat.cast_sub hB₀_lt_B₁.le]
    have h2 : r ^ k ≤ (B₀ : ℝ) + 1 := by linarith
    have h3 : (M : ℝ) + 1 ≤ (B₀ : ℝ) := by
      have hnat : M < B₀ := by exact_mod_cast (show (M : ℝ) < (B₀ : ℝ) by linarith)
      exact_mod_cast (by omega : M + 1 ≤ B₀)
    have h4 : r ^ k / (M : ℝ) + 1 ≤ ((B₀ : ℝ) + 1 + (M : ℝ)) / (M : ℝ) := by
      have hdiv_le := div_le_div_of_nonneg_right h2 hMpos.le
      have heq_rhs : ((B₀ : ℝ) + 1) / (M : ℝ) + 1 = ((B₀ : ℝ) + 1 + (M : ℝ)) / (M : ℝ) := by
        field_simp
      linarith
    have h5 : ((B₀ : ℝ) + 1 + (M : ℝ)) / (M : ℝ) ≤ 2 * (B₀ : ℝ) / (M : ℝ) :=
      div_le_div_of_nonneg_right (by linarith) hMpos.le
    linarith
  have hsum_lower : 1 / (4 * (M : ℝ)) ≤ ∑ N ∈ Finset.Ico B₀ B₁, (N : ℝ)⁻¹ := by
    have hB₁_pos : (0 : ℝ) < (B₁ : ℝ) := Nat.cast_pos.mpr (by omega)
    have hB₁_le_two : (B₁ : ℝ) ≤ 2 * (B₀ : ℝ) := by
      have h1 : r ^ (k + 1) ≤ (3 / 2 : ℝ) * ((B₀ : ℝ) + 1) := by
        rw [pow_succ, mul_comm]
        exact (mul_le_mul_of_nonneg_right hr_le (pow_nonneg hr_pos.le k)).trans
          (by gcongr; linarith)
      have hB₀3 : (3 : ℝ) ≤ (B₀ : ℝ) := by exact_mod_cast hB₀_ge3
      linarith
    have hdiff_lower : (B₀ : ℝ) / (2 * (M : ℝ)) ≤ ((B₁ - B₀ : ℕ) : ℝ) := by
      rw [Nat.cast_sub hB₀_lt_B₁.le]
      have hdiv2 : 1 ≤ r ^ k / (2 * (M : ℝ)) := by rw [one_le_div (by positivity)]; linarith
      have h2 : (B₀ : ℝ) / (2 * (M : ℝ)) ≤ r ^ k / (2 * (M : ℝ)) := by gcongr
      linarith [show r ^ k / (M : ℝ) = 2 * (r ^ k / (2 * (M : ℝ))) by ring]
    calc 1 / (4 * (M : ℝ))
      _ = ((B₀ : ℝ) / (2 * (M : ℝ))) * (2 * (B₀ : ℝ))⁻¹ := by
        have : (B₀ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
        field_simp; ring
      _ ≤ ((B₁ - B₀ : ℕ) : ℝ) * (B₁ : ℝ)⁻¹ :=
        mul_le_mul hdiff_lower (inv_anti₀ hB₁_pos hB₁_le_two) (by positivity) (Nat.cast_nonneg _)
      _ = ∑ _ ∈ Finset.Ico B₀ B₁, (B₁ : ℝ)⁻¹ := by
        rw [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul]
      _ ≤ ∑ N ∈ Finset.Ico B₀ B₁, (N : ℝ)⁻¹ := Finset.sum_le_sum fun N hN ↦ by
        rw [Finset.mem_Ico] at hN
        exact inv_anti₀ (Nat.cast_pos.mpr (by omega)) (Nat.cast_le.mpr hN.2.le)
  exact ⟨hB₀_ge3, hB₀_lt_B₁, hdiff_upper, hsum_lower⟩

private lemma exists_geomBlockFloor_threshold {M : ℕ} (hM : 2 ≤ M) :
    ∃ k₀ : ℕ, ∀ k : ℕ, k₀ ≤ k → 2 * (M : ℝ) ≤ geomBlockRatio M ^ k := by
  have hMpos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr (by omega)
  obtain ⟨k₀, hk₀⟩ := exists_nat_gt (2 * (M : ℝ) ^ 2)
  refine ⟨k₀, fun k hk ↦ ?_⟩
  have h1 : 1 + (k : ℝ) * (1 / (M : ℝ)) ≤ geomBlockRatio M ^ k := by
    rw [show geomBlockRatio M = 1 + 1 / (M : ℝ) by dsimp [geomBlockRatio]; field_simp]
    exact one_add_mul_le_pow (by positivity) k
  have h2 : 2 * (M : ℝ) ≤ (k : ℝ) * (1 / (M : ℝ)) := by
    rw [mul_one_div, le_div_iff₀ hMpos]
    nlinarith [hk₀.le.trans (Nat.cast_le.mpr hk)]
  linarith

private lemma eventually_le_of_geomBlock {Ω : Type*} [MeasurableSpace Ω]
    (μ : MeasureTheory.Measure Ω) [MeasureTheory.IsFiniteMeasure μ] {f : Ω → ℕ → ℝ}
    (hf : ∀ n, Measurable fun ω ↦ f ω n)
    (hsum : Summable fun N : ℕ ↦ (N : ℝ)⁻¹ * ∫ ω, ‖stdExpCesaro f N ω‖ ^ 2 ∂μ)
    {M : ℕ} (hM : 2 ≤ M) :
    ∀ᵐ ω ∂μ, ∀ᶠ N : ℕ in Filter.atTop, ‖stdExpCesaro f N ω‖ ≤ 9 / (M : ℝ) := by
  classical
  have hMpos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr (by omega)
  set I : ℕ → ℝ := fun N ↦ ∫ ω, ‖stdExpCesaro f N ω‖ ^ 2 ∂μ
  have hI_nonneg : ∀ N, 0 ≤ I N := fun _ ↦ MeasureTheory.integral_nonneg fun _ ↦ sq_nonneg _
  obtain ⟨k₀, hk₀⟩ := exists_geomBlockFloor_threshold hM
  set B : ℕ → ℕ := fun j ↦ geomBlockFloor M (k₀ + j)
  have hB_props : ∀ j : ℕ,
      3 ≤ B j ∧ B j < B (j + 1) ∧
      ((B (j + 1) - B j : ℕ) : ℝ) ≤ 2 * (B j : ℝ) / (M : ℝ) ∧
      1 / (4 * (M : ℝ)) ≤ ∑ N ∈ Finset.Ico (B j) (B (j + 1)), (N : ℝ)⁻¹ := fun j ↦ by
    simpa only [B, Nat.add_assoc] using
      geomBlockFloor_props hM (hk₀ (k₀ + j) (Nat.le_add_right _ _))
  have hB_strictMono : StrictMono B := strictMono_nat_of_lt_succ fun j ↦ (hB_props j).2.1
  let J : ℕ → Finset ℕ := fun j ↦ Finset.Ico (B j) (B (j + 1))
  choose Nsel hNsel_mem hNsel_min using fun j ↦
    Finset.exists_min_image (J j) I (Finset.nonempty_Ico.mpr (hB_props j).2.1)
  have hblock_le : ∀ j, I (Nsel j) ≤ 4 * (M : ℝ) * ∑ N ∈ J j, (N : ℝ)⁻¹ * I N := fun j ↦ by
    have h1 : (1 / (4 * (M : ℝ))) * I (Nsel j) ≤ ∑ N ∈ J j, (N : ℝ)⁻¹ * I N :=
      calc (1 / (4 * (M : ℝ))) * I (Nsel j)
        _ ≤ (∑ N ∈ J j, (N : ℝ)⁻¹) * I (Nsel j) :=
          mul_le_mul_of_nonneg_right (hB_props j).2.2.2 (hI_nonneg _)
        _ = ∑ N ∈ J j, (N : ℝ)⁻¹ * I (Nsel j) := Finset.sum_mul _ _ _
        _ ≤ ∑ N ∈ J j, (N : ℝ)⁻¹ * I N := Finset.sum_le_sum fun N hN ↦
          mul_le_mul_of_nonneg_left (hNsel_min j N hN) (by positivity)
    calc I (Nsel j)
      _ = (4 * (M : ℝ)) * ((1 / (4 * (M : ℝ))) * I (Nsel j)) := by field_simp
      _ ≤ 4 * (M : ℝ) * ∑ N ∈ J j, (N : ℝ)⁻¹ * I N :=
        mul_le_mul_of_nonneg_left h1 (by positivity)
  have hI_sel_sum : Summable fun j : ℕ ↦ I (Nsel j) := by
    refine summable_of_sum_range_le (fun j ↦ hI_nonneg (Nsel j))
      (c := 4 * (M : ℝ) * ∑' N : ℕ, (N : ℝ)⁻¹ * I N) fun K ↦ ?_
    have hdisj : (Finset.range K : Set ℕ).PairwiseDisjoint J := by
      intro i _ j _ hij
      rcases lt_or_gt_of_ne hij with hlt | hgt
      · refine Finset.disjoint_left.mpr fun n hni hnj ↦ ?_
        rw [Finset.mem_Ico] at hni hnj
        have : B (i + 1) ≤ B j := hB_strictMono.monotone hlt; omega
      · refine Finset.disjoint_left.mpr fun n hni hnj ↦ ?_
        rw [Finset.mem_Ico] at hni hnj
        have : B (j + 1) ≤ B i := hB_strictMono.monotone hgt; omega
    calc ∑ j ∈ Finset.range K, I (Nsel j)
      _ ≤ ∑ j ∈ Finset.range K, 4 * (M : ℝ) * ∑ N ∈ J j, (N : ℝ)⁻¹ * I N :=
        Finset.sum_le_sum fun j _ ↦ hblock_le j
      _ = 4 * (M : ℝ) * ∑ N ∈ (Finset.range K).biUnion J, (N : ℝ)⁻¹ * I N := by
        rw [← Finset.mul_sum, Finset.sum_biUnion hdisj]
      _ ≤ 4 * (M : ℝ) * ∑' N : ℕ, (N : ℝ)⁻¹ * I N := by
        gcongr; exact hsum.sum_le_tsum _ fun N _ ↦ mul_nonneg (by positivity) (hI_nonneg N)
  have hlint_lt_top :
      (∫⁻ ω, ∑' j : ℕ, ENNReal.ofReal (‖stdExpCesaro f (Nsel j) ω‖ ^ 2) ∂μ) < ⊤ := by
    rw [MeasureTheory.lintegral_tsum fun j ↦
      (((measurable_stdExpCesaro hf (Nsel j)).norm.pow_const 2).ennreal_ofReal).aemeasurable]
    have heq : ∀ j : ℕ,
        (∫⁻ ω, ENNReal.ofReal (‖stdExpCesaro f (Nsel j) ω‖ ^ 2) ∂μ) =
          ENNReal.ofReal (I (Nsel j)) := fun j ↦
      (MeasureTheory.ofReal_integral_eq_lintegral_ofReal
        (integrable_norm_stdExpCesaro_sq μ hf (Nsel j))
        (Filter.Eventually.of_forall fun _ ↦ sq_nonneg _)).symm
    simp_rw [heq]; exact hI_sel_sum.tsum_ofReal_lt_top
  have hae_fin : ∀ᵐ ω ∂μ,
      (∑' j : ℕ, ENNReal.ofReal (‖stdExpCesaro f (Nsel j) ω‖ ^ 2)) < ⊤ :=
    MeasureTheory.ae_lt_top
      (Measurable.tsum fun j ↦
        ((measurable_stdExpCesaro hf (Nsel j)).norm.pow_const 2).ennreal_ofReal)
      hlint_lt_top.ne
  filter_upwards [hae_fin] with ω hω
  have hsum_ω : Summable fun j : ℕ ↦ ‖stdExpCesaro f (Nsel j) ω‖ ^ 2 :=
    (ENNReal.summable_toReal hω.ne).congr fun _ ↦ ENNReal.toReal_ofReal (sq_nonneg _)
  obtain ⟨j₀, hj₀⟩ := Metric.tendsto_atTop.mp hsum_ω.tendsto_atTop_zero
    ((1 / (M : ℝ)) ^ 2) (by positivity)
  rw [Filter.eventually_atTop]
  refine ⟨B j₀, fun N hN ↦ ?_⟩
  have hex_j : ∃ j : ℕ, j₀ ≤ j ∧ N ∈ J j := by
    have hcov : ∀ K : ℕ, N < B (j₀ + K) → ∃ j : ℕ, j₀ ≤ j ∧ N ∈ J j := by
      intro K; induction K with
      | zero => intro hlt; rw [Nat.add_zero] at hlt; omega
      | succ K ih =>
        intro hlt
        by_cases hlt' : N < B (j₀ + K)
        · exact ih hlt'
        · exact ⟨j₀ + K, Nat.le_add_right j₀ K,
            Finset.mem_Ico.mpr ⟨by omega, by simpa only [Nat.add_assoc] using hlt⟩⟩
    have hid : j₀ + (N + 1) ≤ B (j₀ + (N + 1)) := hB_strictMono.id_le (j₀ + (N + 1))
    exact hcov (N + 1) (by omega)
  obtain ⟨j, hj_ge, hN_mem⟩ := hex_j
  have hnorm_sel : ‖stdExpCesaro f (Nsel j) ω‖ ≤ 1 / (M : ℝ) := by
    have hdist := hj₀ j hj_ge
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (sq_nonneg _)] at hdist
    nlinarith [norm_nonneg (stdExpCesaro f (Nsel j) ω), show (0 : ℝ) ≤ 1 / (M : ℝ) by positivity]
  have hB1 : 1 ≤ B j := by have := (hB_props j).1; omega
  rw [Finset.mem_Ico] at hN_mem
  have hsel_Ico := Finset.mem_Ico.mp (hNsel_mem j)
  have hstep_bound : 2 * ((B (j + 1) - B j : ℕ) : ℝ) / (B j : ℝ) ≤ 4 / (M : ℝ) := by
    have hBj_pos : (0 : ℝ) < (B j : ℝ) := Nat.cast_pos.mpr hB1
    calc 2 * ((B (j + 1) - B j : ℕ) : ℝ) / (B j : ℝ)
      _ ≤ 2 * (2 * (B j : ℝ) / (M : ℝ)) / (B j : ℝ) := by gcongr; exact (hB_props j).2.2.1
      _ = 4 / (M : ℝ) := by field_simp; ring
  have hdiff1 : ‖stdExpCesaro f N ω - stdExpCesaro f (B j) ω‖ ≤ 4 / (M : ℝ) :=
    ((norm_stdExpCesaro_sub_le f hB1 hN_mem.1 ω).trans (by gcongr; omega)).trans hstep_bound
  have hdiff2 : ‖stdExpCesaro f (Nsel j) ω - stdExpCesaro f (B j) ω‖ ≤ 4 / (M : ℝ) :=
    ((norm_stdExpCesaro_sub_le f hB1 hsel_Ico.1 ω).trans (by gcongr; omega)).trans hstep_bound
  have htri : ‖stdExpCesaro f N ω‖ ≤
      ‖stdExpCesaro f N ω - stdExpCesaro f (B j) ω‖ +
        ‖stdExpCesaro f (Nsel j) ω - stdExpCesaro f (B j) ω‖ +
        ‖stdExpCesaro f (Nsel j) ω‖ := by
    have h2 : stdExpCesaro f N ω =
        (stdExpCesaro f N ω - stdExpCesaro f (B j) ω) -
          (stdExpCesaro f (Nsel j) ω - stdExpCesaro f (B j) ω) +
          stdExpCesaro f (Nsel j) ω := by abel
    conv_lhs => rw [h2]
    refine (norm_add_le _ _).trans ?_
    gcongr
    exact norm_sub_le _ _
  calc ‖stdExpCesaro f N ω‖
    _ ≤ 4 / (M : ℝ) + 4 / (M : ℝ) + 1 / (M : ℝ) :=
      htri.trans (add_le_add (add_le_add hdiff1 hdiff2) hnorm_sel)
    _ = 9 / (M : ℝ) := by ring

/-- Davenport–Erdős–LeVeque second-moment lemma for a single harmonic sequence: on a finite measure
space $(\Omega, \mu)$, if
$\sum_{N=1}^\infty N^{-1} \int_\Omega |N^{-1} \sum_{n=1}^N e(f_n(\omega))|^2\,d\mu < \infty$,
then $N^{-1} \sum_{n=1}^N e(f_n(\omega)) \to 0$ for $\mu$-almost every $\omega \in \Omega$. -/
theorem tendsto_stdExp_avg_zero_ae_of_summable {Ω : Type*} [MeasurableSpace Ω]
    (μ : MeasureTheory.Measure Ω) [MeasureTheory.IsFiniteMeasure μ] {f : Ω → ℕ → ℝ}
    (hf : ∀ n, Measurable fun ω ↦ f ω n)
    (hsum : Summable fun N : ℕ ↦
      (N : ℝ)⁻¹ *
        ∫ ω, ‖(N : ℂ)⁻¹ * ∑ n ∈ Finset.Icc 1 N, CircleMethod.stdExp (f ω n)‖ ^ 2 ∂μ) :
    ∀ᵐ ω ∂μ, Filter.Tendsto
      (fun N : ℕ ↦ (N : ℂ)⁻¹ * ∑ n ∈ Finset.Icc 1 N, CircleMethod.stdExp (f ω n))
      Filter.atTop (nhds 0) := by
  have hall : ∀ᵐ ω ∂μ, ∀ k : ℕ, ∀ᶠ N : ℕ in Filter.atTop,
      ‖stdExpCesaro f N ω‖ ≤ 9 / ((k + 2 : ℕ) : ℝ) :=
    MeasureTheory.ae_all_iff.mpr fun k ↦
      eventually_le_of_geomBlock μ hf hsum (by omega : 2 ≤ k + 2)
  filter_upwards [hall] with ω hω
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨k, hk⟩ := exists_nat_gt (9 / ε)
  have hlt : 9 / ((k + 2 : ℕ) : ℝ) < ε := by
    rw [div_lt_iff₀ (Nat.cast_pos.mpr (by omega : 0 < k + 2))]
    have h2 : (k : ℝ) < ((k + 2 : ℕ) : ℝ) := by exact_mod_cast (by omega : k < k + 2)
    nlinarith [(div_lt_iff₀ hε).mp hk]
  obtain ⟨N₀, hN₀⟩ := Filter.eventually_atTop.mp (hω k)
  exact ⟨N₀, fun N hN ↦ by rw [dist_zero_right]; exact (hN₀ N hN).trans_lt hlt⟩

/-- Davenport–Erdős–LeVeque metric Weyl criterion: on a finite measure space $(\Omega, \mu)$, if
$\sum_{N=1}^\infty N^{-1} \int_\Omega |N^{-1} \sum_{n=1}^N e(h x_n(\omega))|^2\,d\mu < \infty$ for
every integer $h \ge 1$, then $n \mapsto x_n(\omega)$ is equidistributed modulo $1$ for
$\mu$-almost every $\omega \in \Omega$. -/
theorem isEquidistributedModOne_ae_of_summable {Ω : Type*} [MeasurableSpace Ω]
    (μ : MeasureTheory.Measure Ω) [MeasureTheory.IsFiniteMeasure μ] {x : Ω → ℕ → ℝ}
    (hx : ∀ n, Measurable fun ω ↦ x ω n)
    (hsum : ∀ h : ℕ, 1 ≤ h → Summable fun N : ℕ ↦
      (N : ℝ)⁻¹ *
        ∫ ω, ‖(N : ℂ)⁻¹ * ∑ n ∈ Finset.Icc 1 N, CircleMethod.stdExp ((h : ℝ) * x ω n)‖ ^ 2 ∂μ) :
    ∀ᵐ ω ∂μ, IsEquidistributedModOne (x ω) := by
  have hall : ∀ᵐ ω ∂μ, ∀ h : {h : ℕ // 1 ≤ h}, Filter.Tendsto
      (fun N : ℕ ↦ (N : ℂ)⁻¹ * ∑ n ∈ Finset.Icc 1 N, CircleMethod.stdExp ((h.val : ℝ) * x ω n))
      Filter.atTop (nhds 0) :=
    MeasureTheory.ae_all_iff.mpr fun ⟨h, hh⟩ ↦
      tendsto_stdExp_avg_zero_ae_of_summable μ (fun n ↦ (hx n).const_mul (h : ℝ)) (hsum h hh)
  filter_upwards [hall] with ω hω
  exact isEquidistributedModOne_of_tendsto_stdExp fun h hh ↦ hω ⟨h, hh⟩

/-! ### Koksma's exponential equidistribution theorem -/

private lemma re_stdExp (x : ℝ) : (CircleMethod.stdExp x).re = Real.cos (2 * Real.pi * x) := by
  rw [CircleMethod.stdExp_def,
    show (2 * Real.pi * Complex.I * (x : ℂ)) = ((2 * Real.pi * x : ℝ) : ℂ) * Complex.I by
      push_cast; ring,
    Complex.exp_ofReal_mul_I]
  simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, mul_zero,
    Complex.ofReal_im, Complex.I_im, mul_one, sub_self, add_zero]

private lemma norm_sq_sum_stdExp_eq_diag_add_cos (a : ℕ → ℝ) (N : ℕ) :
    ‖∑ n ∈ Finset.Icc 1 N, CircleMethod.stdExp (a n)‖ ^ 2 =
      (N : ℝ) + 2 * ∑ n ∈ Finset.Icc 2 N, ∑ m ∈ Finset.Icc 1 (n - 1),
        Real.cos (2 * Real.pi * (a n - a m)) := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Finset.sum_Icc_succ_top (Nat.le_add_left 1 N)]
    set S : ℂ := ∑ n ∈ Finset.Icc 1 N, CircleMethod.stdExp (a n)
    set z : ℂ := CircleMethod.stdExp (a (N + 1))
    have hnorm : ‖S + z‖ ^ 2 = ‖S‖ ^ 2 + 1 + 2 * (z * star S).re := by
      have hw : ∀ w : ℂ, ‖w‖ ^ 2 = (w * star w).re := fun w ↦ by
        rw [← Complex.normSq_eq_norm_sq, Complex.star_def, Complex.mul_conj, Complex.ofReal_re]
      have hz2 : ‖z‖ ^ 2 = 1 := by simp [z]
      have hsym : (S * star z).re = (z * star S).re := by
        rw [show S * star z = star (z * star S) by rw [star_mul, star_star, mul_comm],
          Complex.star_def, Complex.conj_re]
      rw [hw (S + z), star_add, add_mul, mul_add, mul_add, Complex.add_re, Complex.add_re,
        Complex.add_re, ← hw S, ← hw z, hz2, hsym]; ring
    have hre_sum : (z * star S).re =
        ∑ m ∈ Finset.Icc 1 N, Real.cos (2 * Real.pi * (a (N + 1) - a m)) := by
      dsimp only [S, z]
      rw [star_sum, Finset.mul_sum, Complex.re_sum]
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      rw [CircleMethod.star_stdExp, ← CircleMethod.stdExp_add, ← sub_eq_add_neg, re_stdExp]
    rw [hnorm, ih, hre_sum]
    rcases Nat.eq_zero_or_pos N with rfl | hN
    · simp
    · rw [Finset.sum_Icc_succ_top (by omega : 2 ≤ N + 1)]
      simp only [Nat.add_sub_cancel]; push_cast; ring

private lemma abs_integral_Icc_cos_mul_le {ω K : ℝ} (hω : 0 < ω) (hK : 0 ≤ K) :
    |∫ ζ in Set.Icc (-K) K, Real.cos (ω * ζ)| ≤ 2 / ω := by
  have hle : -K ≤ K := by linarith
  rw [MeasureTheory.integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hle,
    intervalIntegral.integral_comp_mul_left _ hω.ne', integral_cos,
    smul_eq_mul, abs_mul, abs_inv, abs_of_pos hω]
  have hsin : |Real.sin (ω * K) - Real.sin (ω * -K)| ≤ 2 := by
    linarith [abs_sub (Real.sin (ω * K)) (Real.sin (ω * -K)),
      Real.abs_sin_le_one (ω * K), Real.abs_sin_le_one (ω * -K)]
  calc ω⁻¹ * |Real.sin (ω * K) - Real.sin (ω * -K)|
    _ ≤ ω⁻¹ * 2 := by gcongr
    _ = 2 / ω := by ring

private lemma ae_restrict_Icc_isEquidistributedModOne_mul_pow {α : ℝ} (hα : 1 < α)
    {K : ℕ} (hK : 1 ≤ K) :
    ∀ᵐ ζ : ℝ ∂MeasureTheory.volume.restrict (Set.Icc (-(K : ℝ)) (K : ℝ)),
      IsEquidistributedModOne (fun n : ℕ ↦ ζ * α ^ n) := by
  set μK := MeasureTheory.volume.restrict (Set.Icc (-(K : ℝ)) (K : ℝ))
  refine isEquidistributedModOne_ae_of_summable μK (fun n ↦ by fun_prop) fun h hh ↦ ?_
  have hα_pos : 0 < α := zero_lt_one.trans hα
  have hα_sub_pos : 0 < α - 1 := sub_pos.mpr hα
  have hh_pos : (0 : ℝ) < (h : ℝ) := Nat.cast_pos.mpr hh
  have hK_pos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr hK
  have hinv_lt : ‖α⁻¹‖ < 1 := by
    rw [Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hα_pos)]; exact inv_lt_one_of_one_lt₀ hα
  have hgeom_sum : Summable (fun j : ℕ ↦ (j : ℝ) * (α⁻¹) ^ j) :=
    (hasSum_coe_mul_geometric_of_norm_lt_one hinv_lt).summable
  set S_inf : ℝ := ∑' j : ℕ, (j : ℝ) * (α⁻¹) ^ j
  have hS_inf_nn : 0 ≤ S_inf := tsum_nonneg fun j ↦ by positivity
  set C : ℝ := 2 * (K : ℝ) + 2 / (Real.pi * (α - 1)) * S_inf
  have hint_bound : ∀ N : ℕ, 1 ≤ N →
      (∫ ζ, ‖(N : ℂ)⁻¹ * ∑ n ∈ Finset.Icc 1 N,
        CircleMethod.stdExp ((h : ℝ) * (ζ * α ^ n))‖ ^ 2 ∂μK) ≤ C / (N : ℝ) := by
    intro N hN
    have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
    have hpull : (∫ ζ, ‖(N : ℂ)⁻¹ * ∑ n ∈ Finset.Icc 1 N,
          CircleMethod.stdExp ((h : ℝ) * (ζ * α ^ n))‖ ^ 2 ∂μK) =
        ((N : ℝ) ^ 2)⁻¹ * ∫ ζ, ‖∑ n ∈ Finset.Icc 1 N,
          CircleMethod.stdExp ((h : ℝ) * (ζ * α ^ n))‖ ^ 2 ∂μK := by
      simp_rw [norm_mul, norm_inv, Complex.norm_natCast, mul_pow, inv_pow]
      exact MeasureTheory.integral_const_mul _ _
    rw [hpull]
    have hexpand : ∀ ζ : ℝ,
        ‖∑ n ∈ Finset.Icc 1 N, CircleMethod.stdExp ((h : ℝ) * (ζ * α ^ n))‖ ^ 2 =
          (N : ℝ) + 2 * ∑ n ∈ Finset.Icc 2 N, ∑ m ∈ Finset.Icc 1 (n - 1),
            Real.cos ((2 * Real.pi * (h : ℝ) * (α ^ n - α ^ m)) * ζ) := fun ζ ↦ by
      rw [norm_sq_sum_stdExp_eq_diag_add_cos (fun n ↦ (h : ℝ) * (ζ * α ^ n)) N]
      congr 2; refine Finset.sum_congr rfl fun n _ ↦ Finset.sum_congr rfl fun m _ ↦ ?_
      congr 1; ring
    simp_rw [hexpand]
    have hint_cos : ∀ n m : ℕ,
        MeasureTheory.Integrable
          (fun ζ : ℝ ↦ Real.cos ((2 * Real.pi * (h : ℝ) * (α ^ n - α ^ m)) * ζ)) μK :=
      fun _ _ ↦ MeasureTheory.Integrable.of_bound
        ((Real.continuous_cos.comp (continuous_const.mul continuous_id)).aestronglyMeasurable) 1
        (Filter.Eventually.of_forall fun _ ↦ by
          rw [Real.norm_eq_abs]; exact Real.abs_cos_le_one _)
    have hint_outer : MeasureTheory.Integrable
        (fun ζ : ℝ ↦ 2 * ∑ n ∈ Finset.Icc 2 N, ∑ m ∈ Finset.Icc 1 (n - 1),
          Real.cos ((2 * Real.pi * (h : ℝ) * (α ^ n - α ^ m)) * ζ)) μK :=
      (MeasureTheory.integrable_finsetSum _ fun n _ ↦
        MeasureTheory.integrable_finsetSum _ fun m _ ↦ hint_cos n m).const_mul 2
    rw [MeasureTheory.integral_add (MeasureTheory.integrable_const _) hint_outer,
      MeasureTheory.integral_const, MeasureTheory.integral_const_mul,
      MeasureTheory.integral_finsetSum _ (fun n _ ↦
        MeasureTheory.integrable_finsetSum _ fun m _ ↦ hint_cos n m)]
    have hmeas_μK : μK.real Set.univ = 2 * (K : ℝ) := by
      dsimp only [μK]
      rw [MeasureTheory.Measure.real_def, MeasureTheory.Measure.restrict_apply_univ,
        Real.volume_Icc, ENNReal.toReal_ofReal (by linarith)]; ring
    rw [hmeas_μK, smul_eq_mul]
    have hinner_bound : ∀ n ∈ Finset.Icc 2 N,
        (∫ ζ, (∑ m ∈ Finset.Icc 1 (n - 1),
          Real.cos ((2 * Real.pi * (h : ℝ) * (α ^ n - α ^ m)) * ζ)) ∂μK) ≤
          (((n - 1 : ℕ) : ℝ) * (α⁻¹) ^ (n - 1)) / (Real.pi * (α - 1)) := by
      intro n hn
      rw [Finset.mem_Icc] at hn
      rw [MeasureTheory.integral_finsetSum _ fun m _ ↦ hint_cos n m]
      have hm_bound : ∀ m ∈ Finset.Icc 1 (n - 1),
          (∫ ζ, Real.cos ((2 * Real.pi * (h : ℝ) * (α ^ n - α ^ m)) * ζ) ∂μK) ≤
            (α⁻¹) ^ (n - 1) / (Real.pi * (α - 1)) := by
        intro m hm
        rw [Finset.mem_Icc] at hm
        have hpow_le : α ^ m ≤ α ^ (n - 1) := pow_le_pow_right₀ hα.le hm.2
        have hdiff_ge : (α - 1) * α ^ (n - 1) ≤ α ^ n - α ^ m := by
          have hn_eq : α ^ n = α * α ^ (n - 1) := by
            conv_lhs => rw [show n = (n - 1) + 1 by omega, pow_succ']
          linarith
        have hdiff_pos : 0 < α ^ n - α ^ m := lt_of_lt_of_le (by positivity) hdiff_ge
        set ω := 2 * Real.pi * (h : ℝ) * (α ^ n - α ^ m)
        have hω_pos : 0 < ω := by dsimp [ω]; positivity
        have h1le_h : (1 : ℝ) ≤ (h : ℝ) := by exact_mod_cast hh
        have hω_ge : 2 * Real.pi * (α - 1) * α ^ (n - 1) ≤ ω := by
          dsimp [ω]
          calc 2 * Real.pi * (α - 1) * α ^ (n - 1)
            _ = 2 * Real.pi * 1 * ((α - 1) * α ^ (n - 1)) := by ring
            _ ≤ 2 * Real.pi * (h : ℝ) * (α ^ n - α ^ m) := by gcongr
        calc (∫ ζ, Real.cos (ω * ζ) ∂μK)
          _ ≤ |∫ ζ, Real.cos (ω * ζ) ∂μK| := le_abs_self _
          _ ≤ 2 / ω := abs_integral_Icc_cos_mul_le hω_pos hK_pos.le
          _ ≤ 2 / (2 * Real.pi * (α - 1) * α ^ (n - 1)) :=
            div_le_div_of_nonneg_left zero_le_two (by positivity) hω_ge
          _ = (α⁻¹) ^ (n - 1) / (Real.pi * (α - 1)) := by rw [inv_pow]; field_simp
      calc ∑ m ∈ Finset.Icc 1 (n - 1), ∫ ζ, Real.cos
            ((2 * Real.pi * (h : ℝ) * (α ^ n - α ^ m)) * ζ) ∂μK
        _ ≤ ∑ _ ∈ Finset.Icc 1 (n - 1), (α⁻¹) ^ (n - 1) / (Real.pi * (α - 1)) :=
          Finset.sum_le_sum hm_bound
        _ = (((n - 1 : ℕ) : ℝ) * (α⁻¹) ^ (n - 1)) / (Real.pi * (α - 1)) := by
          rw [Finset.sum_const, Nat.card_Icc, show n - 1 + 1 - 1 = n - 1 by omega, nsmul_eq_mul]
          ring
    have hsum_Icc_le : (∑ n ∈ Finset.Icc 2 N,
          (((n - 1 : ℕ) : ℝ) * (α⁻¹) ^ (n - 1)) / (Real.pi * (α - 1))) ≤
        S_inf / (Real.pi * (α - 1)) := by
      rw [← Finset.sum_div]
      refine div_le_div_of_nonneg_right ?_ (by positivity)
      have hbij : (∑ n ∈ Finset.Icc 2 N, ((n - 1 : ℕ) : ℝ) * (α⁻¹) ^ (n - 1)) =
          ∑ j ∈ Finset.Icc 1 (N - 1), (j : ℝ) * (α⁻¹) ^ j := by
        refine Finset.sum_bij (fun n _ ↦ n - 1) ?_ ?_ ?_ (fun _ _ ↦ rfl)
        · intro n hn; rw [Finset.mem_Icc] at hn ⊢; omega
        · intro n₁ hn₁ n₂ hn₂ h; rw [Finset.mem_Icc] at hn₁ hn₂; omega
        · intro j hj; rw [Finset.mem_Icc] at hj
          exact ⟨j + 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
      rw [hbij]; exact hgeom_sum.sum_le_tsum _ fun _ _ ↦ by positivity
    have htotal : 2 * (K : ℝ) * (N : ℝ) + 2 * (∑ n ∈ Finset.Icc 2 N,
          ∫ ζ, (∑ m ∈ Finset.Icc 1 (n - 1),
            Real.cos ((2 * Real.pi * (h : ℝ) * (α ^ n - α ^ m)) * ζ)) ∂μK) ≤
        C * (N : ℝ) := by
      have h1 := Finset.sum_le_sum hinner_bound
      have h1N : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
      have h2 : 2 * (S_inf / (Real.pi * (α - 1))) ≤
          (2 / (Real.pi * (α - 1)) * S_inf) * (N : ℝ) := by
        calc 2 * (S_inf / (Real.pi * (α - 1)))
          _ = (2 / (Real.pi * (α - 1)) * S_inf) * 1 := by ring
          _ ≤ (2 / (Real.pi * (α - 1)) * S_inf) * (N : ℝ) :=
            mul_le_mul_of_nonneg_left h1N (by positivity)
      dsimp only [C]; linarith
    calc ((N : ℝ) ^ 2)⁻¹ * (2 * (K : ℝ) * (N : ℝ) + 2 * ∑ n ∈ Finset.Icc 2 N,
          ∫ ζ, (∑ m ∈ Finset.Icc 1 (n - 1),
            Real.cos ((2 * Real.pi * (h : ℝ) * (α ^ n - α ^ m)) * ζ)) ∂μK)
      _ ≤ ((N : ℝ) ^ 2)⁻¹ * (C * (N : ℝ)) := by gcongr
      _ = C / (N : ℝ) := by field_simp
  have hp2 : Summable (fun N : ℕ ↦ C * ((N : ℝ) ^ 2)⁻¹) :=
    (Real.summable_nat_pow_inv.mpr (by norm_num : 1 < 2)).mul_left C
  refine Summable.of_nonneg_of_le (fun _ ↦ mul_nonneg (by positivity)
    (MeasureTheory.integral_nonneg fun _ ↦ sq_nonneg _)) (fun N ↦ ?_) hp2
  rcases Nat.eq_zero_or_pos N with rfl | hNpos
  · simp
  · exact (mul_le_mul_of_nonneg_left (hint_bound N hNpos) (by positivity)).trans_eq (by ring)

/-- Koksma's exponential equidistribution theorem (1935): for every real $\alpha > 1$, the
exponential sequence $n \mapsto \zeta \alpha^n$ is equidistributed modulo $1$ for Lebesgue-almost
every $\zeta \in \mathbb{R}$. -/
theorem ae_isEquidistributedModOne_mul_pow {α : ℝ} (hα : 1 < α) :
    ∀ᵐ ζ : ℝ ∂MeasureTheory.volume, IsEquidistributedModOne (fun n : ℕ ↦ ζ * α ^ n) := by
  have hall : ∀ᵐ ζ : ℝ ∂MeasureTheory.volume, ∀ k : ℕ,
      ζ ∈ Set.Icc (-((k + 1 : ℕ) : ℝ)) ((k + 1 : ℕ) : ℝ) →
        IsEquidistributedModOne (fun n : ℕ ↦ ζ * α ^ n) :=
    MeasureTheory.ae_all_iff.mpr fun k ↦
      (MeasureTheory.ae_restrict_iff' measurableSet_Icc).mp
        (ae_restrict_Icc_isEquidistributedModOne_mul_pow hα (Nat.le_add_left 1 k))
  filter_upwards [hall] with ζ hζ
  obtain ⟨k, hk⟩ := exists_nat_gt |ζ|
  exact hζ k (abs_le.mp (hk.le.trans (Nat.cast_le.mpr (Nat.le_succ k))))

/-! ### The Mendès France spectrum -/

/-- The Mendès France spectrum $\mathrm{sp}(s)$ of a sequence $s : \mathbb{N} \to \mathbb{R}$,
consisting of all irrational frequencies $\theta \in (0, 1)$ for which the linear twist
$n \mapsto s_n - n\theta$ fails to be equidistributed modulo $1$. -/
def mendesFranceSpectrum (s : ℕ → ℝ) : Set ℝ :=
  {θ : ℝ | θ ∈ Set.Ioo 0 1 ∧ Irrational θ ∧
    ¬ IsEquidistributedModOne (fun n : ℕ ↦ s n - (n : ℝ) * θ)}

/-- Definitional equality for `Real.mendesFranceSpectrum`. -/
theorem mendesFranceSpectrum_def (s : ℕ → ℝ) :
    mendesFranceSpectrum s =
      {θ : ℝ | θ ∈ Set.Ioo 0 1 ∧ Irrational θ ∧
        ¬ IsEquidistributedModOne (fun n : ℕ ↦ s n - (n : ℝ) * θ)} :=
  rfl

@[simp, grind =]
theorem mem_mendesFranceSpectrum_iff {s : ℕ → ℝ} {θ : ℝ} :
    θ ∈ mendesFranceSpectrum s ↔
      θ ∈ Set.Ioo 0 1 ∧ Irrational θ ∧
        ¬ IsEquidistributedModOne (fun n : ℕ ↦ s n - (n : ℝ) * θ) :=
  Iff.rfl

/-- Every element of `Real.mendesFranceSpectrum s` lies in the open unit interval $(0, 1)$. -/
theorem mendesFranceSpectrum_subset_Ioo (s : ℕ → ℝ) : mendesFranceSpectrum s ⊆ Set.Ioo 0 1 :=
  fun _ hθ ↦ hθ.1

/-- Every element of `Real.mendesFranceSpectrum s` is irrational. -/
theorem irrational_of_mem_mendesFranceSpectrum {s : ℕ → ℝ} {θ : ℝ}
    (hθ : θ ∈ mendesFranceSpectrum s) : Irrational θ := hθ.2.1

/-- Every constant sequence $n \mapsto c$ has empty Mendès France spectrum. -/
theorem mendesFranceSpectrum_const_eq_empty (c : ℝ) : mendesFranceSpectrum (fun _ ↦ c) = ∅ := by
  ext θ
  simp only [mem_mendesFranceSpectrum_iff, Set.mem_empty_iff_false, iff_false, not_and,
    Classical.not_not]
  intro _ hθ_irr
  rw [show (fun n : ℕ ↦ c - (n : ℝ) * θ) = fun n : ℕ ↦ (n : ℝ) * (-θ) + c by ext; ring,
    isEquidistributedModOne_nat_mul_add_iff]
  exact hθ_irr.neg

/-- Constant translation invariance $\mathrm{sp}(s + c) = \mathrm{sp}(s)$ of the Mendès France
spectrum. -/
theorem mendesFranceSpectrum_add_const (s : ℕ → ℝ) (c : ℝ) :
    mendesFranceSpectrum (fun n ↦ s n + c) = mendesFranceSpectrum s := by
  ext θ; simp only [mem_mendesFranceSpectrum_iff]
  rw [show (fun n : ℕ ↦ s n + c - (n : ℝ) * θ) = fun n : ℕ ↦ (s n - (n : ℝ) * θ) + c by
    ext; ring, isEquidistributedModOne_add_const_iff]

/-- Integer-sequence perturbation invariance $\mathrm{sp}(s + a) = \mathrm{sp}(s)$ of the Mendès
France spectrum. -/
theorem mendesFranceSpectrum_add_int (s : ℕ → ℝ) (a : ℕ → ℤ) :
    mendesFranceSpectrum (fun n ↦ s n + (a n : ℝ)) = mendesFranceSpectrum s := by
  ext θ; simp only [mem_mendesFranceSpectrum_iff]
  rw [show (fun n : ℕ ↦ s n + (a n : ℝ) - (n : ℝ) * θ) =
    fun n : ℕ ↦ (s n - (n : ℝ) * θ) + (a n : ℝ) by ext; ring, isEquidistributedModOne_add_int_iff]

/-- Every integer-valued sequence $n \mapsto a_n$ ($a_n \in \mathbb{Z}$) has empty Mendès France
spectrum. -/
theorem mendesFranceSpectrum_intCast_eq_empty (a : ℕ → ℤ) :
    mendesFranceSpectrum (fun n ↦ (a n : ℝ)) = ∅ := by
  rw [show (fun n : ℕ ↦ (a n : ℝ)) = fun n : ℕ ↦ (0 : ℝ) + (a n : ℝ) by ext; simp,
    mendesFranceSpectrum_add_int, mendesFranceSpectrum_const_eq_empty]

/-- Non-emptiness benchmark: for every irrational $\theta \in (0, 1)$, the linear sequence
$n \mapsto n\theta$ has $\theta$ in its Mendès France spectrum. -/
theorem mem_mendesFranceSpectrum_nat_mul {θ : ℝ} (hθ_mem : θ ∈ Set.Ioo 0 1)
    (hθ_irr : Irrational θ) : θ ∈ mendesFranceSpectrum (fun n : ℕ ↦ (n : ℝ) * θ) := by
  rw [mem_mendesFranceSpectrum_iff]
  simpa only [sub_self] using And.intro hθ_mem ⟨hθ_irr, not_isEquidistributedModOne_const 0⟩

/-- Index-shift invariance $\mathrm{sp}((s_{n+k})_{n \ge 1}) = \mathrm{sp}(s)$ of the Mendès France
spectrum. -/
theorem mendesFranceSpectrum_shift (s : ℕ → ℝ) (k : ℕ) :
    mendesFranceSpectrum (fun n ↦ s (n + k)) = mendesFranceSpectrum s := by
  ext θ; simp only [mem_mendesFranceSpectrum_iff]
  rw [show (fun n : ℕ ↦ s (n + k) - (n : ℝ) * θ) =
    fun n : ℕ ↦ (s (n + k) - ((n + k : ℕ) : ℝ) * θ) + (k : ℝ) * θ by ext; push_cast; ring,
    isEquidistributedModOne_add_const_iff,
    isEquidistributedModOne_shift_iff (s := fun n : ℕ ↦ s n - (n : ℝ) * θ) k]

/-- Asymptotic nearest-integer perturbation invariance of the Mendès France spectrum: if
$\lim_{n \to \infty} \|t_n - s_n\| = 0$, then $\mathrm{sp}(s) = \mathrm{sp}(t)$. -/
theorem mendesFranceSpectrum_congr_tendsto_distInt_zero {s t : ℕ → ℝ}
    (h : Filter.Tendsto (fun n ↦ distInt (t n - s n)) Filter.atTop (nhds 0)) :
    mendesFranceSpectrum s = mendesFranceSpectrum t := by
  ext θ; simp only [mem_mendesFranceSpectrum_iff]
  rw [isEquidistributedModOne_congr_tendsto_distInt_zero
    (by simpa only [sub_sub_sub_cancel_right] using h :
      Filter.Tendsto (fun n : ℕ ↦ distInt ((t n - (n : ℝ) * θ) - (s n - (n : ℝ) * θ)))
        Filter.atTop (nhds 0))]

/-! ### Lebesgue nullity and exponential emptiness of the Mendès France spectrum -/

private lemma integral_Icc_zero_one_stdExp_int_mul (m : ℤ) :
    (∫ θ in Set.Icc (0 : ℝ) 1, CircleMethod.stdExp ((m : ℝ) * θ)) =
      if m = 0 then 1 else 0 := by
  rw [MeasureTheory.integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le (zero_le_one' ℝ)]
  rcases eq_or_ne m 0 with rfl | hm
  · simp
  · have hc : (2 * Real.pi * Complex.I * (m : ℝ) : ℂ) ≠ 0 :=
      mul_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero
        (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)) Complex.I_ne_zero)
        (Complex.ofReal_ne_zero.mpr (Int.cast_ne_zero.mpr hm))
    have hderiv : ∀ θ ∈ Set.uIcc (0 : ℝ) 1,
        HasDerivAt (fun t : ℝ ↦ CircleMethod.stdExp ((m : ℝ) * t) /
            (2 * Real.pi * Complex.I * (m : ℝ)))
          (CircleMethod.stdExp ((m : ℝ) * θ)) θ := fun θ _ ↦ by
      have h1 : HasDerivAt (fun t : ℝ ↦ (m : ℝ) * t) ((m : ℝ) * 1) θ :=
        (hasDerivAt_id' θ).const_mul (m : ℝ)
      refine ((HasDerivAt.scomp θ (CircleMethod.hasDerivAt_stdExp ((m : ℝ) * θ)) h1).div_const
        (2 * Real.pi * Complex.I * (m : ℝ))).congr_deriv ?_
      rw [mul_one, Complex.real_smul,
        show ((m : ℝ) : ℂ) * (2 * Real.pi * Complex.I * CircleMethod.stdExp ((m : ℝ) * θ)) =
          (2 * Real.pi * Complex.I * (m : ℝ)) * CircleMethod.stdExp ((m : ℝ) * θ) by ring,
        mul_div_cancel_left₀ _ hc]
    have hint : IntervalIntegrable (fun θ : ℝ ↦ CircleMethod.stdExp ((m : ℝ) * θ))
        MeasureTheory.volume 0 1 :=
      (CircleMethod.continuous_stdExp.comp (continuous_const.mul continuous_id)).intervalIntegrable
        0 1
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
    simp [hm]

private lemma integral_Icc_zero_one_norm_sq_sum_stdExp_twist (s : ℕ → ℝ) (h N : ℕ) (hh : 1 ≤ h) :
    (∫ θ in Set.Icc (0 : ℝ) 1,
      ‖∑ n ∈ Finset.Icc 1 N, CircleMethod.stdExp ((h : ℝ) * (s n - (n : ℝ) * θ))‖ ^ 2) =
      (N : ℝ) := by
  set μ01 := MeasureTheory.volume.restrict (Set.Icc (0 : ℝ) 1)
  let k : ℕ → ℕ → ℤ := fun n m ↦ -((h : ℤ) * ((n : ℤ) - (m : ℤ)))
  have hexpand : ∀ θ : ℝ,
      ‖∑ n ∈ Finset.Icc 1 N, CircleMethod.stdExp ((h : ℝ) * (s n - (n : ℝ) * θ))‖ ^ 2 =
        ∑ n ∈ Finset.Icc 1 N, ∑ m ∈ Finset.Icc 1 N,
          (CircleMethod.stdExp ((h : ℝ) * (s n - s m)) *
            CircleMethod.stdExp ((k n m : ℝ) * θ)).re := fun θ ↦ by
    have hw : ∀ w : ℂ, ‖w‖ ^ 2 = (w * star w).re := fun w ↦ by
      rw [← Complex.normSq_eq_norm_sq, Complex.star_def, Complex.mul_conj, Complex.ofReal_re]
    rw [hw, star_sum, Finset.sum_mul]
    simp_rw [Finset.mul_sum, Complex.re_sum]
    refine Finset.sum_congr rfl fun n _ ↦ Finset.sum_congr rfl fun m _ ↦ ?_
    congr 1
    rw [CircleMethod.star_stdExp, ← CircleMethod.stdExp_add, ← CircleMethod.stdExp_add]
    congr 1; dsimp [k]; push_cast; ring
  simp_rw [hexpand]
  have hint_c : ∀ n m : ℕ, MeasureTheory.Integrable (fun θ : ℝ ↦
      CircleMethod.stdExp ((h : ℝ) * (s n - s m)) *
        CircleMethod.stdExp ((k n m : ℝ) * θ)) μ01 :=
    fun _ _ ↦ MeasureTheory.Integrable.of_bound
      ((continuous_const.mul (CircleMethod.continuous_stdExp.comp
        (continuous_const.mul continuous_id))).aestronglyMeasurable) 1
      (Filter.Eventually.of_forall fun _ ↦ by
        rw [norm_mul, CircleMethod.norm_stdExp, CircleMethod.norm_stdExp, mul_one])
  have hint_pair : ∀ n m : ℕ, MeasureTheory.Integrable (fun θ : ℝ ↦
      (CircleMethod.stdExp ((h : ℝ) * (s n - s m)) *
        CircleMethod.stdExp ((k n m : ℝ) * θ)).re) μ01 :=
    fun n m ↦ Complex.reCLM.integrable_comp (hint_c n m)
  rw [MeasureTheory.integral_finsetSum _ (fun n _ ↦
    MeasureTheory.integrable_finsetSum _ fun m _ ↦ hint_pair n m)]
  have hrow : ∀ n ∈ Finset.Icc 1 N,
      (∫ θ, (∑ m ∈ Finset.Icc 1 N,
        (CircleMethod.stdExp ((h : ℝ) * (s n - s m)) *
          CircleMethod.stdExp ((k n m : ℝ) * θ)).re) ∂μ01) = 1 := by
    intro n hn
    rw [MeasureTheory.integral_finsetSum _ fun m _ ↦ hint_pair n m]
    have hcol : ∀ m ∈ Finset.Icc 1 N,
        (∫ θ, (CircleMethod.stdExp ((h : ℝ) * (s n - s m)) *
          CircleMethod.stdExp ((k n m : ℝ) * θ)).re ∂μ01) = if m = n then 1 else 0 := by
      intro m _
      have hre_int : (∫ θ, (CircleMethod.stdExp ((h : ℝ) * (s n - s m)) *
            CircleMethod.stdExp ((k n m : ℝ) * θ)).re ∂μ01) =
          (∫ θ, CircleMethod.stdExp ((h : ℝ) * (s n - s m)) *
            CircleMethod.stdExp ((k n m : ℝ) * θ) ∂μ01).re :=
        Complex.reCLM.integral_comp_comm (hint_c n m)
      rw [hre_int, MeasureTheory.integral_const_mul, integral_Icc_zero_one_stdExp_int_mul (k n m)]
      by_cases hmn : m = n
      · subst hmn
        have hk0 : k m m = 0 := by dsimp [k]; ring
        simp [hk0]
      · have hkne : k n m ≠ 0 :=
          neg_ne_zero.mpr (mul_ne_zero (by omega) (sub_ne_zero.mpr (by omega)))
        simp [hkne, hmn]
    rw [Finset.sum_congr rfl hcol, Finset.sum_ite_eq' (Finset.Icc 1 N) n]
    simp [hn]
  rw [Finset.sum_congr rfl hrow, Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel,
    nsmul_eq_mul, mul_one]

/-- Mendès France's nullity theorem (1973): for every sequence $s : \mathbb{N} \to \mathbb{R}$, its
Mendès France spectrum $\mathrm{sp}(s)$ has Lebesgue measure zero. -/
theorem volume_mendesFranceSpectrum_eq_zero (s : ℕ → ℝ) :
    MeasureTheory.volume (mendesFranceSpectrum s) = 0 := by
  set μ01 := MeasureTheory.volume.restrict (Set.Icc (0 : ℝ) 1)
  have hae_01 : ∀ᵐ θ : ℝ ∂μ01, IsEquidistributedModOne (fun n : ℕ ↦ s n - (n : ℝ) * θ) := by
    refine isEquidistributedModOne_ae_of_summable μ01 (fun n ↦ by fun_prop) fun h hh ↦ ?_
    refine (Real.summable_nat_pow_inv.mpr (by norm_num : 1 < 2)).congr fun N ↦ ?_
    rcases Nat.eq_zero_or_pos N with rfl | hNpos
    · simp
    · have hNne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hNpos.ne'
      have hpull : (∫ θ, ‖(N : ℂ)⁻¹ * ∑ n ∈ Finset.Icc 1 N,
            CircleMethod.stdExp ((h : ℝ) * (s n - (n : ℝ) * θ))‖ ^ 2 ∂μ01) =
          ((N : ℝ) ^ 2)⁻¹ * ∫ θ, ‖∑ n ∈ Finset.Icc 1 N,
            CircleMethod.stdExp ((h : ℝ) * (s n - (n : ℝ) * θ))‖ ^ 2 ∂μ01 := by
        simp_rw [norm_mul, norm_inv, Complex.norm_natCast, mul_pow, inv_pow]
        exact MeasureTheory.integral_const_mul _ _
      rw [hpull, integral_Icc_zero_one_norm_sq_sum_stdExp_twist s h N hh]
      field_simp
  have hae_vol : ∀ᵐ θ : ℝ ∂MeasureTheory.volume,
      θ ∈ Set.Icc (0 : ℝ) 1 → IsEquidistributedModOne (fun n : ℕ ↦ s n - (n : ℝ) * θ) :=
    (MeasureTheory.ae_restrict_iff' measurableSet_Icc).mp hae_01
  rw [MeasureTheory.ae_iff] at hae_vol
  refine MeasureTheory.measure_mono_null (fun θ hθ ↦ ?_) hae_vol
  rw [mem_mendesFranceSpectrum_iff] at hθ
  simp only [Set.mem_ofPred_eq, not_imp]
  exact ⟨⟨hθ.1.1.le, hθ.1.2.le⟩, hθ.2.2⟩

/-- For every real $\alpha > 1$, the Mendès France spectrum of $n \mapsto \xi \alpha^n$ is empty
for Lebesgue-almost every $\xi \in \mathbb{R}$. -/
theorem ae_mendesFranceSpectrum_mul_pow_eq_empty {α : ℝ} (hα : 1 < α) :
    ∀ᵐ ξ : ℝ ∂MeasureTheory.volume, mendesFranceSpectrum (fun n : ℕ ↦ ξ * α ^ n) = ∅ := by
  have hall : ∀ᵐ ξ : ℝ ∂MeasureTheory.volume, ∀ d : {d : ℕ // 1 ≤ d},
      IsEquidistributedModOne (fun n : ℕ ↦ (ξ * (α ^ d.val - 1)) * α ^ n) := by
    refine MeasureTheory.ae_all_iff.mpr fun ⟨d, hd⟩ ↦ ?_
    have hscale_ne : α ^ d - 1 ≠ 0 := sub_ne_zero.mpr (one_lt_pow₀ hα (by omega)).ne'
    have hqmp := MeasureTheory.Measure.quasiMeasurePreserving_smul
      (MeasureTheory.volume : MeasureTheory.Measure ℝ) hscale_ne
    filter_upwards [hqmp.ae (ae_isEquidistributedModOne_mul_pow hα)] with ξ hξ
    simpa only [smul_eq_mul, mul_comm (α ^ d - 1) ξ] using hξ
  filter_upwards [hall] with ξ hξ
  ext θ
  simp only [mem_mendesFranceSpectrum_iff, Set.mem_empty_iff_false, iff_false, not_and,
    Classical.not_not]
  intro _ _
  refine isEquidistributedModOne_of_sub_shift fun d hd ↦ ?_
  rw [show (fun n : ℕ ↦ (ξ * α ^ (n + d) - ((n + d : ℕ) : ℝ) * θ) -
      (ξ * α ^ n - (n : ℝ) * θ)) =
    fun n : ℕ ↦ (ξ * (α ^ d - 1)) * α ^ n + (-(d : ℝ) * θ) by ext; rw [pow_add]; push_cast; ring]
  exact (hξ ⟨d, hd⟩).add_const (-(d : ℝ) * θ)

end Real
