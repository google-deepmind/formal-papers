module

public import Mathlib.Data.Int.Log
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

import Mathlib.MeasureTheory.Integral.Bochner.Set

/-!
# Quantitative Multi-Parameter Dyadic Borel–Cantelli Bounds

This module develops quantitative first Borel–Cantelli bounds upgrading $L^1$ or lower-integral
averages $\int_\Omega \lVert \Phi(\omega, p)\rVert\,\mathrm{d}\mu \le \Psi(p)$ across countable
weighted parameter sets and multi-parameter dyadic lattices $(2^{\mathbb{Z}})^k$ into uniform
almost-everywhere bounds $\lVert \Phi(\omega, p)\rVert \le C(\omega, \varepsilon)\,
w(p)^{\varepsilon}\,\Psi(p)$:

- Single-exponent ($\varepsilon \in \mathbb{R}$) and simultaneous all-$\varepsilon > 0$
  quantitative Borel–Cantelli theorems over any countable subset $S \subseteq \iota$ with positive
  weight $w : \iota \to (0, \infty)$ on arbitrary measure spaces $(\Omega, \mathcal{F}, \mu)$, in
  lower-integral and normed-group / real Bochner-integral forms, via countable null unions on
  $\{\Psi = 0\}$ and two-sided rational interpolation $0 < q_1 < \varepsilon < q_2$.
- Canonical dyadic lattice tuples `MeasureTheory.dyadicTuple`, explicit base-$2$ integer-logarithm
  equivalence `MeasureTheory.dyadicTupleEquiv`, and leading-coordinate dyadic Borel–Cantelli laws.
- Summability theorems (`MeasureTheory.summable_dyadicTuple_poly_box`,
  `MeasureTheory.summable_dyadicTuple_rpow_box`,
  `MeasureTheory.summable_dyadicTuple_scale_time_freq_box`,
  `MeasureTheory.summable_dyadicTuple_single_ge_one`,
  `MeasureTheory.summable_dyadicTuple_pair_rpow_box`) for affine-exponent and power-constrained
  dyadic boxes, plus a typewriter sharpness counterexample on $[0, 1]$.

## Main declarations

- `MeasureTheory.ae_exists_forall_mem_le_ofReal_mul_rpow_of_lintegral_le`,
  `MeasureTheory.ae_forall_pos_exists_forall_mem_le_ofReal_mul_rpow_of_lintegral_le`,
  `MeasureTheory.ae_exists_forall_mem_norm_le_of_integral_norm_le`,
  `MeasureTheory.ae_forall_pos_exists_forall_mem_norm_le_of_integral_norm_le`,
  `MeasureTheory.ae_forall_pos_exists_forall_mem_abs_le_of_integral_abs_le`,
  `MeasureTheory.ae_forall_pos_exists_forall_mem_le_of_integral_abs_le`.
- `MeasureTheory.dyadicTuple`, `MeasureTheory.dyadicTupleEquiv`,
  `MeasureTheory.ae_forall_pos_exists_forall_mem_dyadicTuple_norm_le`,
  `MeasureTheory.ae_forall_pos_exists_forall_mem_dyadicTuple_le`.
- `MeasureTheory.summable_dyadicTuple_poly_box`, `MeasureTheory.summable_dyadicTuple_rpow_box`,
  `MeasureTheory.summable_dyadicTuple_scale_time_freq_box`,
  `MeasureTheory.exists_dyadicTuple_not_summable_counterexample`.

## References

* Pierre Germain, Simon L. Rydin Myerson, *Bounds for spectral projectors on generic tori*,
  arXiv:2207.02967 (2022) (source licensed under CC BY 4.0).
-/

public section

open Filter Finset MeasureTheory Set
open scoped ENNReal Topology

namespace MeasureTheory

/-! ### 1. Countable-parameter quantitative Borel–Cantelli bounds -/

section CountableParameter

variable {Ω ι : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

/-- Single-exponent (`ε ∈ ℝ`) lower-integral quantitative Borel–Cantelli theorem over a countable
parameter subset `S ⊆ ι` on an arbitrary measure space `(Ω, μ)`. -/
theorem ae_exists_forall_mem_le_ofReal_mul_rpow_of_lintegral_le {S : Set ι} (hS : S.Countable)
    {w : ι → ℝ} {Ψ : ι → ℝ≥0∞} {Φ : Ω → ι → ℝ≥0∞} {ε : ℝ}
    (hw : ∀ p ∈ S, 0 < w p) (hsum : Summable (fun p : S ↦ (w p.val) ^ (-ε)))
    (hmeas : ∀ p ∈ S, AEMeasurable (fun ω ↦ Φ ω p) μ)
    (hint : ∀ p ∈ S, (∫⁻ ω, Φ ω p ∂μ) ≤ Ψ p) :
    ∀ᵐ ω ∂μ, ∃ C : ℝ, 0 < C ∧ ∀ p ∈ S,
      Φ ω p ≤ ENNReal.ofReal C * ENNReal.ofReal ((w p) ^ ε) * Ψ p := by
  classical
  have : Countable S := hS.to_subtype
  have hae_zero : ∀ᵐ ω ∂μ, ∀ p : S, Ψ p.val = 0 → Φ ω p.val = 0 := by
    rw [eventually_countable_forall]; intro p
    by_cases hΨ0 : Ψ p.val = 0
    · have h0 : (∫⁻ ω, Φ ω p.val ∂μ) = 0 :=
      nonpos_iff_eq_zero.mp ((hint p.val p.property).trans_eq hΨ0)
      filter_upwards [(lintegral_eq_zero_iff' (hmeas p.val p.property)).mp h0] with ω hω _ using hω
    · exact Eventually.of_forall fun _ h ↦ (hΨ0 h).elim
  have hae_fin : ∀ᵐ ω ∂μ, ∀ p : S, Ψ p.val ≠ 0 → Ψ p.val ≠ ∞ → Φ ω p.val < ∞ := by
    rw [eventually_countable_forall]; intro p
    by_cases hΨ : Ψ p.val ≠ 0 ∧ Ψ p.val ≠ ∞
    · have hlt : (∫⁻ ω, Φ ω p.val ∂μ) ≠ ∞ :=
        ((hint p.val p.property).trans_lt (lt_top_iff_ne_top.mpr hΨ.2)).ne
      filter_upwards [ae_lt_top' (hmeas p.val p.property) hlt] with ω hω _ _ using hω
    · exact Eventually.of_forall fun _ h1 h2 ↦ (hΨ ⟨h1, h2⟩).elim
  let E : S → Set Ω := fun p ↦
    if Ψ p.val ≠ 0 ∧
      Ψ p.val ≠ ∞ then {ω | ENNReal.ofReal ((w p.val) ^ ε) * Ψ p.val < Φ ω p.val} else ∅
  have hE_le : ∀ p : S, μ (E p) ≤ ENNReal.ofReal ((w p.val) ^ (-ε)) := fun p ↦ by
    dsimp only [E]; split_ifs with hΨ
    · have hwp : 0 < w p.val := hw p.val p.property
      set a : ℝ≥0∞ := ENNReal.ofReal ((w p.val) ^ ε)
      set b : ℝ≥0∞ := ENNReal.ofReal ((w p.val) ^ (-ε))
      have hba : b * a = 1 := by
        rw [← ENNReal.ofReal_mul (Real.rpow_nonneg hwp.le _), ← Real.rpow_add hwp,
          neg_add_cancel, Real.rpow_zero, ENNReal.ofReal_one]
      have hsub : {ω | a * Ψ p.val < Φ ω p.val} ⊆ {ω | a * Ψ p.val ≤ Φ ω p.val} :=
        fun _ (hlt : a * Ψ p.val < Φ _ p.val) ↦ hlt.le
      have hmarkov : (a * Ψ p.val) * μ {ω | a * Ψ p.val < Φ ω p.val} ≤ Ψ p.val :=
        (mul_le_mul_right (measure_mono hsub) _).trans
          ((mul_meas_ge_le_lintegral₀ (hmeas p.val p.property)
            (a * Ψ p.val)).trans (hint p.val p.property))
      have hmul : Ψ p.val * μ {ω | a * Ψ p.val < Φ ω p.val} ≤ Ψ p.val * b := by
        calc Ψ p.val * μ {ω | a * Ψ p.val < Φ ω p.val}
            = b * ((a * Ψ p.val) * μ {ω | a * Ψ p.val < Φ ω p.val}) := by
              rw [← mul_assoc, ← mul_assoc, hba, one_mul]
          _ ≤ b * Ψ p.val := mul_le_mul_right hmarkov b
          _ = Ψ p.val * b := mul_comm b (Ψ p.val)
      calc μ {ω | a * Ψ p.val < Φ ω p.val}
          = (Ψ p.val)⁻¹ * (Ψ p.val * μ {ω | a * Ψ p.val < Φ ω p.val}) := by
            rw [← mul_assoc, ENNReal.inv_mul_cancel hΨ.1 hΨ.2, one_mul]
        _ ≤ (Ψ p.val)⁻¹ * (Ψ p.val * b) := by gcongr
        _ = b := by rw [← mul_assoc, ENNReal.inv_mul_cancel hΨ.1 hΨ.2, one_mul]
    · simp
  have htsum_ne_top : (∑' p : S, μ (E p)) ≠ ∞ :=
    ((tsum_le_tsum hE_le).trans_lt hsum.tsum_ofReal_lt_top).ne
  filter_upwards [hae_zero, hae_fin, ae_finite_setOfPred_mem (μ := μ) htsum_ne_top]
    with ω h0 hfin hfinE
  let F : Finset S := hfinE.toFinset
  let C : ℝ := 1 + ∑ p ∈ F, (Φ ω p.val).toReal / ((w p.val) ^ ε * (Ψ p.val).toReal)
  have hsum_nn : 0 ≤ ∑ p ∈ F, (Φ ω p.val).toReal / ((w p.val) ^ ε * (Ψ p.val).toReal) :=
    Finset.sum_nonneg fun p _ ↦ div_nonneg ENNReal.toReal_nonneg
      (mul_nonneg (Real.rpow_nonneg (hw p.val p.property).le _) ENNReal.toReal_nonneg)
  have hC1 : 1 ≤ C := by dsimp [C]; linarith
  have hC_pos : 0 < C := lt_of_lt_of_le zero_lt_one hC1
  refine ⟨C, hC_pos, fun p hp ↦ ?_⟩
  let ps : S := ⟨p, hp⟩
  have hwε_pos : 0 < (w p) ^ ε := Real.rpow_pos_of_pos (hw p hp) ε
  by_cases hΨ0 : Ψ p = 0
  · rw [h0 ps hΨ0]; exact zero_le
  · by_cases hΨtop : Ψ p = ∞
    · have ha_ne : ENNReal.ofReal C * ENNReal.ofReal ((w p) ^ ε) ≠ 0 :=
        mul_ne_zero (ENNReal.ofReal_pos.mpr hC_pos).ne' (ENNReal.ofReal_pos.mpr hwε_pos).ne'
      rw [hΨtop, ENNReal.mul_top ha_ne]; exact le_top
    · by_cases hmem : ω ∈ E ps
      · have hden_pos : 0 < (w p) ^ ε * (Ψ p).toReal :=
          mul_pos hwε_pos (ENNReal.toReal_pos hΨ0 hΨtop)
        have hle_sum := Finset.single_le_sum (f := fun q : S ↦
          (Φ ω q.val).toReal / ((w q.val) ^ ε * (Ψ q.val).toReal))
          (fun q _ ↦ div_nonneg ENNReal.toReal_nonneg
            (mul_nonneg (Real.rpow_nonneg (hw q.val q.property).le _) ENNReal.toReal_nonneg))
          (hfinE.mem_toFinset.mpr hmem)
        have hreal_le : (Φ ω p).toReal ≤ C * (w p) ^ ε * (Ψ p).toReal := by
          rw [mul_assoc]; exact (div_le_iff₀ hden_pos).mp (by dsimp [C]; linarith)
        calc Φ ω p
            = ENNReal.ofReal (Φ ω p).toReal :=
              (ENNReal.ofReal_toReal (hfin ps hΨ0 hΨtop).ne).symm
          _ ≤ ENNReal.ofReal (C * (w p) ^ ε * (Ψ p).toReal) := ENNReal.ofReal_le_ofReal hreal_le
          _ = ENNReal.ofReal C * ENNReal.ofReal ((w p) ^ ε) * Ψ p := by
              rw [ENNReal.ofReal_mul (mul_nonneg hC_pos.le hwε_pos.le),
                ENNReal.ofReal_mul hC_pos.le, ENNReal.ofReal_toReal hΨtop]
      · have hnot : ¬ (ENNReal.ofReal ((w p) ^ ε) * Ψ p < Φ ω p) := by
          simpa [E, ps, hΨ0, hΨtop] using hmem
        calc Φ ω p
            ≤ 1 * (ENNReal.ofReal ((w p) ^ ε) * Ψ p) := by rw [one_mul]; exact not_lt.mp hnot
          _ ≤ ENNReal.ofReal C * (ENNReal.ofReal ((w p) ^ ε) * Ψ p) := by
              gcongr; rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal hC1
          _ = ENNReal.ofReal C * ENNReal.ofReal ((w p) ^ ε) * Ψ p := (mul_assoc _ _ _).symm

/-- Simultaneous all-`ε > 0` lower-integral quantitative Borel–Cantelli theorem over a countable
parameter set `S ⊆ ι` on a single `μ`-full-measure set independent of `ε`. -/
theorem ae_forall_pos_exists_forall_mem_le_ofReal_mul_rpow_of_lintegral_le {S : Set ι}
    (hS : S.Countable) {w : ι → ℝ} {Ψ : ι → ℝ≥0∞} {Φ : Ω → ι → ℝ≥0∞}
    (hw : ∀ p ∈ S, 0 < w p)
    (hsum : ∀ ε : ℝ, 0 < ε → Summable (fun p : S ↦ (w p.val) ^ (-ε)))
    (hmeas : ∀ p ∈ S, AEMeasurable (fun ω ↦ Φ ω p) μ)
    (hint : ∀ p ∈ S, (∫⁻ ω, Φ ω p ∂μ) ≤ Ψ p) :
    ∀ᵐ ω ∂μ, ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧ ∀ p ∈ S,
      Φ ω p ≤ ENNReal.ofReal C * ENNReal.ofReal ((w p) ^ ε) * Ψ p := by
  have hae_rat : ∀ᵐ ω ∂μ, ∀ q : {q : ℚ // 0 < q}, ∃ C : ℝ, 0 < C ∧ ∀ p ∈ S,
      Φ ω p ≤ ENNReal.ofReal C * ENNReal.ofReal ((w p) ^ (q.val : ℝ)) * Ψ p :=
    eventually_countable_forall.mpr fun q ↦
      ae_exists_forall_mem_le_ofReal_mul_rpow_of_lintegral_le hS hw
        (hsum (q.val : ℝ) (Rat.cast_pos.mpr q.property)) hmeas hint
  filter_upwards [hae_rat] with ω hω ε hε
  obtain ⟨q₁, hq₁_pos, hq₁_lt⟩ := exists_rat_btwn hε
  obtain ⟨q₂, hq₂_gt, _⟩ := exists_rat_btwn (lt_add_one ε)
  obtain ⟨C₁, hC₁_pos, hC₁⟩ := hω ⟨q₁, by exact_mod_cast hq₁_pos⟩
  obtain ⟨C₂, _, hC₂⟩ := hω ⟨q₂, by exact_mod_cast (hε.trans hq₂_gt)⟩
  refine ⟨max C₁ C₂, lt_of_lt_of_le hC₁_pos (le_max_left C₁ C₂), fun p hp ↦ ?_⟩
  rcases le_or_gt 1 (w p) with hw1 | hw1
  · refine (hC₁ p hp).trans ?_
    have hc : C₁ ≤ max C₁ C₂ := le_max_left C₁ C₂
    have hr : (w p) ^ (q₁ : ℝ) ≤ (w p) ^ ε := Real.rpow_le_rpow_of_exponent_le hw1 hq₁_lt.le
    gcongr
  · refine (hC₂ p hp).trans ?_
    have hc : C₂ ≤ max C₁ C₂ := le_max_right C₁ C₂
    have hr : (w p) ^ (q₂ : ℝ) ≤ (w p) ^ ε :=
      Real.rpow_le_rpow_of_exponent_ge (hw p hp) hw1.le hq₂_gt.le
    gcongr

section NormedGroup

variable {E : Type*} [NormedAddCommGroup E]

/-- Single-exponent (`ε ∈ ℝ`) Bochner-integral quantitative Borel–Cantelli theorem for
normed-group-valued families `Φ : Ω → ι → E` over a countable parameter subset `S ⊆ ι`. -/
theorem ae_exists_forall_mem_norm_le_of_integral_norm_le {S : Set ι} (hS : S.Countable)
    {w : ι → ℝ} {Ψ : ι → ℝ} {Φ : Ω → ι → E} {ε : ℝ}
    (hw : ∀ p ∈ S, 0 < w p) (hsum : Summable (fun p : S ↦ (w p.val) ^ (-ε)))
    (hint_mem : ∀ p ∈ S, Integrable (fun ω ↦ ‖Φ ω p‖) μ)
    (hint_le : ∀ p ∈ S, (∫ ω, ‖Φ ω p‖ ∂μ) ≤ Ψ p) :
    ∀ᵐ ω ∂μ, ∃ C : ℝ, 0 < C ∧ ∀ p ∈ S, ‖Φ ω p‖ ≤ C * (w p) ^ ε * Ψ p := by
  have hΨ_nn : ∀ p ∈ S, 0 ≤ Ψ p := fun p hp ↦
    (integral_nonneg fun ω ↦ norm_nonneg (Φ ω p)).trans (hint_le p hp)
  have hlint : ∀ p ∈ S, (∫⁻ ω, ENNReal.ofReal ‖Φ ω p‖ ∂μ) ≤ ENNReal.ofReal (Ψ p) := fun p hp ↦ by
    rw [← ofReal_integral_eq_lintegral_ofReal (hint_mem p hp)
      (Eventually.of_forall fun ω ↦ norm_nonneg (Φ ω p))]
    exact ENNReal.ofReal_le_ofReal (hint_le p hp)
  filter_upwards [ae_exists_forall_mem_le_ofReal_mul_rpow_of_lintegral_le hS hw hsum
    (fun p hp ↦ (hint_mem p hp).aemeasurable.ennreal_ofReal) hlint] with ω ⟨C, hC_pos, hC⟩
  refine ⟨C, hC_pos, fun p hp ↦ ?_⟩
  have h := hC p hp
  rw [← ENNReal.ofReal_mul hC_pos.le,
    ← ENNReal.ofReal_mul (mul_nonneg hC_pos.le (Real.rpow_nonneg (hw p hp).le ε))] at h
  exact (ENNReal.ofReal_le_ofReal_iff
    (mul_nonneg (mul_nonneg hC_pos.le (Real.rpow_nonneg (hw p hp).le ε)) (hΨ_nn p hp))).mp h

/-- Single-exponent (`ε ∈ ℝ`) Bochner-integral quantitative Borel–Cantelli theorem indexed by an
entire countable type `ι`. -/
theorem ae_exists_forall_norm_le_of_integral_norm_le [Countable ι]
    {w : ι → ℝ} {Ψ : ι → ℝ} {Φ : Ω → ι → E} {ε : ℝ}
    (hw : ∀ p : ι, 0 < w p) (hsum : Summable (fun p : ι ↦ (w p) ^ (-ε)))
    (hint_mem : ∀ p : ι, Integrable (fun ω ↦ ‖Φ ω p‖) μ)
    (hint_le : ∀ p : ι, (∫ ω, ‖Φ ω p‖ ∂μ) ≤ Ψ p) :
    ∀ᵐ ω ∂μ, ∃ C : ℝ, 0 < C ∧ ∀ p : ι, ‖Φ ω p‖ ≤ C * (w p) ^ ε * Ψ p := by
  filter_upwards [ae_exists_forall_mem_norm_le_of_integral_norm_le (Set.to_countable Set.univ)
    (fun p _ ↦ hw p) ((Equiv.Set.univ ι).summable_iff.mpr hsum) (fun p _ ↦ hint_mem p)
    (fun p _ ↦ hint_le p)] with ω ⟨C, hC_pos, hC⟩
  exact ⟨C, hC_pos, fun p ↦ hC p (mem_univ p)⟩

/-- Simultaneous all-`ε > 0` Bochner-integral quantitative Borel–Cantelli theorem for
normed-group-valued families `Φ : Ω → ι → E` over a countable parameter subset `S ⊆ ι`, on a
single `μ`-full-measure set independent of `ε` and without requiring `1 ≤ w p`. -/
theorem ae_forall_pos_exists_forall_mem_norm_le_of_integral_norm_le {S : Set ι}
    (hS : S.Countable) {w : ι → ℝ} {Ψ : ι → ℝ} {Φ : Ω → ι → E}
    (hw : ∀ p ∈ S, 0 < w p)
    (hsum : ∀ ε : ℝ, 0 < ε → Summable (fun p : S ↦ (w p.val) ^ (-ε)))
    (hint_mem : ∀ p ∈ S, Integrable (fun ω ↦ ‖Φ ω p‖) μ)
    (hint_le : ∀ p ∈ S, (∫ ω, ‖Φ ω p‖ ∂μ) ≤ Ψ p) :
    ∀ᵐ ω ∂μ, ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧ ∀ p ∈ S,
      ‖Φ ω p‖ ≤ C * (w p) ^ ε * Ψ p := by
  have hΨ_nn : ∀ p ∈ S, 0 ≤ Ψ p := fun p hp ↦
    (integral_nonneg fun ω ↦ norm_nonneg (Φ ω p)).trans (hint_le p hp)
  have hlint : ∀ p ∈ S, (∫⁻ ω, ENNReal.ofReal ‖Φ ω p‖ ∂μ) ≤ ENNReal.ofReal (Ψ p) := fun p hp ↦ by
    rw [← ofReal_integral_eq_lintegral_ofReal (hint_mem p hp)
      (Eventually.of_forall fun ω ↦ norm_nonneg (Φ ω p))]
    exact ENNReal.ofReal_le_ofReal (hint_le p hp)
  filter_upwards [ae_forall_pos_exists_forall_mem_le_ofReal_mul_rpow_of_lintegral_le hS hw hsum
    (fun p hp ↦ (hint_mem p hp).aemeasurable.ennreal_ofReal) hlint] with ω hω ε hε
  obtain ⟨C, hC_pos, hC⟩ := hω ε hε
  refine ⟨C, hC_pos, fun p hp ↦ ?_⟩
  have h := hC p hp
  rw [← ENNReal.ofReal_mul hC_pos.le,
    ← ENNReal.ofReal_mul (mul_nonneg hC_pos.le (Real.rpow_nonneg (hw p hp).le ε))] at h
  exact (ENNReal.ofReal_le_ofReal_iff
    (mul_nonneg (mul_nonneg hC_pos.le (Real.rpow_nonneg (hw p hp).le ε)) (hΨ_nn p hp))).mp h

/-- Simultaneous all-`ε > 0` Bochner-integral quantitative Borel–Cantelli theorem indexed by an
entire countable type `ι`. -/
theorem ae_forall_pos_exists_forall_norm_le_of_integral_norm_le [Countable ι]
    {w : ι → ℝ} {Ψ : ι → ℝ} {Φ : Ω → ι → E}
    (hw : ∀ p : ι, 0 < w p)
    (hsum : ∀ ε : ℝ, 0 < ε → Summable (fun p : ι ↦ (w p) ^ (-ε)))
    (hint_mem : ∀ p : ι, Integrable (fun ω ↦ ‖Φ ω p‖) μ)
    (hint_le : ∀ p : ι, (∫ ω, ‖Φ ω p‖ ∂μ) ≤ Ψ p) :
    ∀ᵐ ω ∂μ, ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧ ∀ p : ι,
      ‖Φ ω p‖ ≤ C * (w p) ^ ε * Ψ p := by
  filter_upwards [ae_forall_pos_exists_forall_mem_norm_le_of_integral_norm_le
    (Set.to_countable Set.univ) (fun p _ ↦ hw p)
    (fun ε hε ↦ (Equiv.Set.univ ι).summable_iff.mpr (hsum ε hε))
    (fun p _ ↦ hint_mem p) (fun p _ ↦ hint_le p)] with ω hω ε hε
  obtain ⟨C, hC_pos, hC⟩ := hω ε hε
  exact ⟨C, hC_pos, fun p ↦ hC p (mem_univ p)⟩

/-- Per-`ε` (`∀ ε > 0, ∀ᵐ ω ∂μ, ...`) corollary of the normed-group countable-parameter
Borel–Cantelli theorem. -/
theorem forall_pos_ae_exists_forall_mem_norm_le_of_integral_norm_le {S : Set ι}
    (hS : S.Countable) {w : ι → ℝ} {Ψ : ι → ℝ} {Φ : Ω → ι → E}
    (hw : ∀ p ∈ S, 0 < w p)
    (hsum : ∀ ε : ℝ, 0 < ε → Summable (fun p : S ↦ (w p.val) ^ (-ε)))
    (hint_mem : ∀ p ∈ S, Integrable (fun ω ↦ ‖Φ ω p‖) μ)
    (hint_le : ∀ p ∈ S, (∫ ω, ‖Φ ω p‖ ∂μ) ≤ Ψ p) :
    ∀ ε : ℝ, 0 < ε → ∀ᵐ ω ∂μ, ∃ C : ℝ, 0 < C ∧ ∀ p ∈ S,
      ‖Φ ω p‖ ≤ C * (w p) ^ ε * Ψ p :=
  fun ε hε ↦ ae_exists_forall_mem_norm_le_of_integral_norm_le hS hw (hsum ε hε) hint_mem hint_le

end NormedGroup

/-- Single-exponent (`ε ∈ ℝ`) real-valued modulus Borel–Cantelli theorem over a countable subset
`S ⊆ ι`. -/
theorem ae_exists_forall_mem_abs_le_of_integral_abs_le {S : Set ι} (hS : S.Countable)
    {w : ι → ℝ} {Ψ : ι → ℝ} {Φ : Ω → ι → ℝ} {ε : ℝ}
    (hw : ∀ p ∈ S, 0 < w p) (hsum : Summable (fun p : S ↦ (w p.val) ^ (-ε)))
    (hint_mem : ∀ p ∈ S, Integrable (fun ω ↦ |Φ ω p|) μ)
    (hint_le : ∀ p ∈ S, (∫ ω, |Φ ω p| ∂μ) ≤ Ψ p) :
    ∀ᵐ ω ∂μ, ∃ C : ℝ, 0 < C ∧ ∀ p ∈ S, |Φ ω p| ≤ C * (w p) ^ ε * Ψ p := by
  simpa only [Real.norm_eq_abs] using
    ae_exists_forall_mem_norm_le_of_integral_norm_le (E := ℝ) hS hw hsum hint_mem hint_le

/-- Simultaneous all-`ε > 0` real-valued modulus Borel–Cantelli theorem over a countable subset
`S ⊆ ι`. -/
theorem ae_forall_pos_exists_forall_mem_abs_le_of_integral_abs_le {S : Set ι}
    (hS : S.Countable) {w : ι → ℝ} {Ψ : ι → ℝ} {Φ : Ω → ι → ℝ}
    (hw : ∀ p ∈ S, 0 < w p)
    (hsum : ∀ ε : ℝ, 0 < ε → Summable (fun p : S ↦ (w p.val) ^ (-ε)))
    (hint_mem : ∀ p ∈ S, Integrable (fun ω ↦ |Φ ω p|) μ)
    (hint_le : ∀ p ∈ S, (∫ ω, |Φ ω p| ∂μ) ≤ Ψ p) :
    ∀ᵐ ω ∂μ, ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧ ∀ p ∈ S,
      |Φ ω p| ≤ C * (w p) ^ ε * Ψ p := by
  simpa only [Real.norm_eq_abs] using
    ae_forall_pos_exists_forall_mem_norm_le_of_integral_norm_le (E := ℝ) hS hw hsum hint_mem hint_le

/-- Simultaneous all-`ε > 0` signed real-valued Borel–Cantelli bound over a countable subset
`S ⊆ ι` from an `L^1` modulus bound `∫ ω, |Φ ω p| ∂μ ≤ Ψ p`. -/
theorem ae_forall_pos_exists_forall_mem_le_of_integral_abs_le {S : Set ι}
    (hS : S.Countable) {w : ι → ℝ} {Ψ : ι → ℝ} {Φ : Ω → ι → ℝ}
    (hw : ∀ p ∈ S, 0 < w p)
    (hsum : ∀ ε : ℝ, 0 < ε → Summable (fun p : S ↦ (w p.val) ^ (-ε)))
    (hint_mem : ∀ p ∈ S, Integrable (fun ω ↦ |Φ ω p|) μ)
    (hint_le : ∀ p ∈ S, (∫ ω, |Φ ω p| ∂μ) ≤ Ψ p) :
    ∀ᵐ ω ∂μ, ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧ ∀ p ∈ S,
      Φ ω p ≤ C * (w p) ^ ε * Ψ p := by
  filter_upwards [ae_forall_pos_exists_forall_mem_abs_le_of_integral_abs_le hS hw hsum hint_mem
    hint_le] with ω hω ε hε
  obtain ⟨C, hC_pos, hC⟩ := hω ε hε
  exact ⟨C, hC_pos, fun p hp ↦ (le_abs_self (Φ ω p)).trans (hC p hp)⟩

end CountableParameter

/-! ### 2. Multi-parameter dyadic lattice tuples `(2 ^ ℤ) ^ k` and dyadic Borel–Cantelli -/

section DyadicTuple

private lemma intLog_two_zpow (m : ℤ) : Int.log 2 ((2 : ℝ) ^ m) = m := by
  simpa using Int.log_zpow (R := ℝ) Nat.one_lt_two m

/-- The multi-parameter dyadic lattice `(2 ^ ℤ) ^ k` inside `Fin k → ℝ`, consisting of all
`k`-tuples whose coordinates are integer powers of `2`. -/
@[expose] noncomputable def dyadicTuple (k : ℕ) : Set (Fin k → ℝ) :=
  Set.range (fun n : Fin k → ℤ ↦ fun i ↦ (2 : ℝ) ^ (n i))

/-- Definitional expansion of `MeasureTheory.dyadicTuple` as the range of coordinatewise powers of
`2`. -/
theorem dyadicTuple_def (k : ℕ) :
    dyadicTuple k = Set.range (fun n : Fin k → ℤ ↦ fun i ↦ (2 : ℝ) ^ (n i)) := rfl

/-- Characterization of membership in `MeasureTheory.dyadicTuple k`: every coordinate is an integer
power of `2`. -/
theorem mem_dyadicTuple_iff {k : ℕ} {P : Fin k → ℝ} :
    P ∈ dyadicTuple k ↔ ∀ i : Fin k, ∃ m : ℤ, P i = (2 : ℝ) ^ m := by
  rw [dyadicTuple_def, Set.mem_range]
  refine ⟨fun ⟨n, hn⟩ i ↦ ⟨n i, (congr_fun hn i).symm⟩, fun h ↦ ⟨fun i ↦ Int.log 2 (P i), ?_⟩⟩
  funext i; obtain ⟨m, hm⟩ := h i; dsimp only; rw [hm, intLog_two_zpow m]

/-- Every coordinatewise integer power `(fun i ↦ (2 : ℝ) ^ (n i))` belongs to `dyadicTuple k`. -/
theorem zpow_mem_dyadicTuple {k : ℕ} (n : Fin k → ℤ) :
    (fun i ↦ (2 : ℝ) ^ (n i)) ∈ dyadicTuple k := ⟨n, rfl⟩

/-- Every coordinate of `P ∈ dyadicTuple k` is strictly positive. -/
theorem apply_pos_of_mem_dyadicTuple {k : ℕ} {P : Fin k → ℝ} (hP : P ∈ dyadicTuple k)
    (i : Fin k) : 0 < P i := by
  obtain ⟨m, hm⟩ := mem_dyadicTuple_iff.mp hP i; rw [hm]; positivity

/-- Exact base-`2` logarithm reconstruction `(2 : ℝ) ^ Int.log 2 (P i) = P i` on `dyadicTuple k`. -/
theorem zpow_intLog_of_mem_dyadicTuple {k : ℕ} {P : Fin k → ℝ} (hP : P ∈ dyadicTuple k)
    (i : Fin k) : (2 : ℝ) ^ Int.log 2 (P i) = P i := by
  obtain ⟨m, hm⟩ := mem_dyadicTuple_iff.mp hP i; rw [hm, intLog_two_zpow m]

/-- Explicit equivalence between `Fin k → ℤ` and `dyadicTuple k` via `(2 : ℝ) ^ ·` and `Int.log 2`.
-/
@[expose] noncomputable def dyadicTupleEquiv (k : ℕ) : (Fin k → ℤ) ≃ dyadicTuple k where
  toFun n := ⟨fun i ↦ (2 : ℝ) ^ (n i), zpow_mem_dyadicTuple n⟩
  invFun P i := Int.log 2 (P.val i)
  left_inv n := by funext i; simpa using Int.log_zpow (R := ℝ) Nat.one_lt_two (n i)
  right_inv P := Subtype.ext (funext fun i ↦ zpow_intLog_of_mem_dyadicTuple P.property i)

/-- Coordinate evaluation of `MeasureTheory.dyadicTupleEquiv k`. -/
@[simp, grind =]
theorem dyadicTupleEquiv_apply_coe (k : ℕ) (n : Fin k → ℤ) (i : Fin k) :
    ((dyadicTupleEquiv k n : dyadicTuple k) : Fin k → ℝ) i = (2 : ℝ) ^ (n i) := rfl

/-- Coordinate evaluation of `(MeasureTheory.dyadicTupleEquiv k).symm` via `Int.log 2`. -/
@[simp, grind =]
theorem dyadicTupleEquiv_symm_apply (k : ℕ) (P : dyadicTuple k) (i : Fin k) :
    (dyadicTupleEquiv k).symm P i = Int.log 2 (P.val i) := rfl

/-- `dyadicTuple k` is countable via `dyadicTupleEquiv k`. -/
instance instCountableDyadicTuple (k : ℕ) : Countable (dyadicTuple k) :=
  (dyadicTupleEquiv k).symm.injective.countable

/-- `dyadicTuple k` is a countable subset of `Fin k → ℝ`. -/
theorem countable_dyadicTuple (k : ℕ) : (dyadicTuple k).Countable :=
  Set.to_countable (dyadicTuple k)

/-- The dyadic lattice `dyadicTuple k` is nonempty for every `k : ℕ`. -/
theorem nonempty_dyadicTuple (k : ℕ) : (dyadicTuple k).Nonempty :=
  ⟨fun _ ↦ 1, ⟨fun _ ↦ 0, funext fun _ ↦ zpow_zero 2⟩⟩

/-- The dyadic lattice `dyadicTuple (k + 1)` is nonempty. -/
theorem exists_mem_dyadicTuple (k : ℕ) : ∃ P : Fin (k + 1) → ℝ, P ∈ dyadicTuple (k + 1) :=
  ⟨fun _ ↦ 2, ⟨fun _ ↦ 1, funext fun _ ↦ zpow_one 2⟩⟩

/-- There exists a strictly positive tuple in `Fin (k + 1) → ℝ` outside `dyadicTuple (k + 1)`. -/
theorem exists_notMem_dyadicTuple (k : ℕ) :
    ∃ P : Fin (k + 1) → ℝ, (∀ i, 0 < P i) ∧ P ∉ dyadicTuple (k + 1) := by
  refine ⟨fun _ ↦ 3, fun _ ↦ by norm_num, ?_⟩
  rw [mem_dyadicTuple_iff]; push Not; refine ⟨0, fun m hm ↦ ?_⟩
  rcases le_or_gt m 1 with hm1 | hm1
  · linarith [zpow_le_zpow_right₀ (a := (2 : ℝ)) (by norm_num) hm1, zpow_one (2 : ℝ)]
  · have hge : (2 : ℝ) ^ (2 : ℤ) ≤ (2 : ℝ) ^ m :=
      zpow_le_zpow_right₀ (by norm_num) (Int.add_one_le_iff.mpr hm1)
    norm_num at hge; linarith

section DyadicBorelCantelli

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

section NormedGroup

variable {E : Type*} [NormedAddCommGroup E]

/-- Single-exponent (`ε ∈ ℝ`) multi-parameter dyadic Borel–Cantelli theorem for `S ⊆ dyadicTuple
(k + 1)` weighted by the leading coordinate `P 0`. -/
theorem ae_exists_forall_mem_dyadicTuple_norm_le {k : ℕ} {S : Set (Fin (k + 1) → ℝ)}
    (hS : S ⊆ dyadicTuple (k + 1)) {Ψ : (Fin (k + 1) → ℝ) → ℝ}
    {Φ : Ω → (Fin (k + 1) → ℝ) → E} {ε : ℝ}
    (hsum : Summable (fun p : S ↦ (p.val 0) ^ (-ε)))
    (hint_mem : ∀ P ∈ S, Integrable (fun ω ↦ ‖Φ ω P‖) μ)
    (hint_le : ∀ P ∈ S, (∫ ω, ‖Φ ω P‖ ∂μ) ≤ Ψ P) :
    ∀ᵐ ω ∂μ, ∃ C : ℝ, 0 < C ∧ ∀ P ∈ S, ‖Φ ω P‖ ≤ C * (P 0) ^ ε * Ψ P :=
  ae_exists_forall_mem_norm_le_of_integral_norm_le ((countable_dyadicTuple (k + 1)).mono hS)
    (fun _ hP ↦ apply_pos_of_mem_dyadicTuple (hS hP) 0) hsum hint_mem hint_le

/-- Simultaneous all-`ε > 0` multi-parameter dyadic Borel–Cantelli theorem (normed-group form) for
`S ⊆ dyadicTuple (k + 1)` weighted by `P 0`. -/
theorem ae_forall_pos_exists_forall_mem_dyadicTuple_norm_le {k : ℕ} {S : Set (Fin (k + 1) → ℝ)}
    (hS : S ⊆ dyadicTuple (k + 1)) {Ψ : (Fin (k + 1) → ℝ) → ℝ}
    {Φ : Ω → (Fin (k + 1) → ℝ) → E}
    (hsum : ∀ ε : ℝ, 0 < ε → Summable (fun p : S ↦ (p.val 0) ^ (-ε)))
    (hint_mem : ∀ P ∈ S, Integrable (fun ω ↦ ‖Φ ω P‖) μ)
    (hint_le : ∀ P ∈ S, (∫ ω, ‖Φ ω P‖ ∂μ) ≤ Ψ P) :
    ∀ᵐ ω ∂μ, ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧ ∀ P ∈ S,
      ‖Φ ω P‖ ≤ C * (P 0) ^ ε * Ψ P :=
  ae_forall_pos_exists_forall_mem_norm_le_of_integral_norm_le
    ((countable_dyadicTuple (k + 1)).mono hS)
    (fun _ hP ↦ apply_pos_of_mem_dyadicTuple (hS hP) 0) hsum hint_mem hint_le

/-- Per-`ε` (`∀ ε > 0, ∀ᵐ ω ∂μ, ...`) multi-parameter dyadic Borel–Cantelli corollary. -/
theorem forall_pos_ae_exists_forall_mem_dyadicTuple_norm_le {k : ℕ} {S : Set (Fin (k + 1) → ℝ)}
    (hS : S ⊆ dyadicTuple (k + 1)) {Ψ : (Fin (k + 1) → ℝ) → ℝ}
    {Φ : Ω → (Fin (k + 1) → ℝ) → E}
    (hsum : ∀ ε : ℝ, 0 < ε → Summable (fun p : S ↦ (p.val 0) ^ (-ε)))
    (hint_mem : ∀ P ∈ S, Integrable (fun ω ↦ ‖Φ ω P‖) μ)
    (hint_le : ∀ P ∈ S, (∫ ω, ‖Φ ω P‖ ∂μ) ≤ Ψ P) :
    ∀ ε : ℝ, 0 < ε → ∀ᵐ ω ∂μ, ∃ C : ℝ, 0 < C ∧ ∀ P ∈ S,
      ‖Φ ω P‖ ≤ C * (P 0) ^ ε * Ψ P :=
  fun ε hε ↦ ae_exists_forall_mem_dyadicTuple_norm_le hS (hsum ε hε) hint_mem hint_le

end NormedGroup

/-- Simultaneous all-`ε > 0` real modulus multi-parameter dyadic Borel–Cantelli theorem. -/
theorem ae_forall_pos_exists_forall_mem_dyadicTuple_abs_le {k : ℕ} {S : Set (Fin (k + 1) → ℝ)}
    (hS : S ⊆ dyadicTuple (k + 1)) {Ψ : (Fin (k + 1) → ℝ) → ℝ}
    {Φ : Ω → (Fin (k + 1) → ℝ) → ℝ}
    (hsum : ∀ ε : ℝ, 0 < ε → Summable (fun p : S ↦ (p.val 0) ^ (-ε)))
    (hint_mem : ∀ P ∈ S, Integrable (fun ω ↦ |Φ ω P|) μ)
    (hint_le : ∀ P ∈ S, (∫ ω, |Φ ω P| ∂μ) ≤ Ψ P) :
    ∀ᵐ ω ∂μ, ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧ ∀ P ∈ S,
      |Φ ω P| ≤ C * (P 0) ^ ε * Ψ P := by
  simpa only [Real.norm_eq_abs] using
    ae_forall_pos_exists_forall_mem_dyadicTuple_norm_le (E := ℝ) hS hsum hint_mem hint_le

/-- Simultaneous all-`ε > 0` signed real multi-parameter dyadic Borel–Cantelli theorem from
`∫ ω, |Φ ω P| ∂μ ≤ Ψ P`. -/
theorem ae_forall_pos_exists_forall_mem_dyadicTuple_le {k : ℕ} {S : Set (Fin (k + 1) → ℝ)}
    (hS : S ⊆ dyadicTuple (k + 1)) {Ψ : (Fin (k + 1) → ℝ) → ℝ}
    {Φ : Ω → (Fin (k + 1) → ℝ) → ℝ}
    (hsum : ∀ ε : ℝ, 0 < ε → Summable (fun p : S ↦ (p.val 0) ^ (-ε)))
    (hint_mem : ∀ P ∈ S, Integrable (fun ω ↦ |Φ ω P|) μ)
    (hint_le : ∀ P ∈ S, (∫ ω, |Φ ω P| ∂μ) ≤ Ψ P) :
    ∀ᵐ ω ∂μ, ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧ ∀ P ∈ S,
      Φ ω P ≤ C * (P 0) ^ ε * Ψ P := by
  filter_upwards [ae_forall_pos_exists_forall_mem_dyadicTuple_abs_le hS hsum hint_mem hint_le]
    with ω hω ε hε
  obtain ⟨C, hC_pos, hC⟩ := hω ε hε
  exact ⟨C, hC_pos, fun P hP ↦ (le_abs_self (Φ ω P)).trans (hC P hP)⟩

end DyadicBorelCantelli

end DyadicTuple

/-! ### 3. Summability for polynomially constrained dyadic parameter boxes -/

section DyadicBoxSummability

/-- Summability of `p ↦ (p.1 0) ^ (-ε)` (`ε > 0`) over `S ⊆ dyadicTuple (k + 1)` with `2 ^ n₀ ≤ P 0`
and affine-exponent bounds `2 ^ (A i * Int.log 2 (P 0) - B i) ≤ P i.succ ≤
2 ^ (C i * Int.log 2 (P 0) + D i)`. -/
theorem summable_dyadicTuple_poly_box {k : ℕ} {S : Set (Fin (k + 1) → ℝ)}
    (hS : S ⊆ dyadicTuple (k + 1)) {n₀ : ℤ} {A B C D : Fin k → ℝ} {ε : ℝ}
    (hn₀ : ∀ P ∈ S, (2 : ℝ) ^ n₀ ≤ P 0)
    (hlo : ∀ P ∈ S, ∀ i : Fin k, (2 : ℝ) ^ (A i * (Int.log 2 (P 0) : ℝ) - B i) ≤ P i.succ)
    (hhi : ∀ P ∈ S, ∀ i : Fin k, P i.succ ≤ (2 : ℝ) ^ (C i * (Int.log 2 (P 0) : ℝ) + D i))
    (hε : 0 < ε) :
    Summable (fun p : S ↦ (p.val 0) ^ (-ε)) := by
  let L : ℕ → Fin k → ℤ := fun j i ↦ ⌈A i * ((n₀ + (j : ℤ) : ℤ) : ℝ) - B i⌉
  let U : ℕ → Fin k → ℤ := fun j i ↦ ⌊C i * ((n₀ + (j : ℤ) : ℤ) : ℝ) + D i⌋
  let β : ℕ → Type := fun j ↦ ∀ i : Fin k, ↥(Finset.Icc (L j i) (U j i))
  let g : (Σ j : ℕ, β j) → ℝ := fun x ↦ ((2 : ℝ) ^ (n₀ + (x.1 : ℤ))) ^ (-ε)
  have hg_nn : ∀ x : Σ j : ℕ, β j, 0 ≤ g x := fun _ ↦ by dsimp [g]; positivity
  let term : Fin k → ℝ := fun i ↦ |C i - A i| * |(n₀ : ℝ)| + |D i + B i| + |C i - A i| + 1
  let M : ℝ := 1 + ∑ i : Fin k, term i
  have hM_nn : 0 ≤ M :=
    add_nonneg zero_le_one (Finset.sum_nonneg fun _ _ ↦ by dsimp [term]; positivity)
  have hcard_le : ∀ (j : ℕ) (i : Fin k),
      ((Finset.Icc (L j i) (U j i)).card : ℝ) ≤ M * ((j : ℝ) + 1) := fun j i ↦ by
    rw [Int.card_Icc]
    have htoNat : (((U j i + 1 - L j i).toNat : ℕ) : ℝ) ≤
        max 0 ((U j i : ℝ) + 1 - (L j i : ℝ)) := by
      rcases le_or_gt 0 (U j i + 1 - L j i) with h0 | h0
      · have hz := congr_arg (Int.cast : ℤ → ℝ) (Int.toNat_of_nonneg h0)
        push_cast at hz; rw [show (((U j i + 1 - L j i).toNat : ℕ) : ℝ) = _ from hz]
        exact le_max_right 0 _
      · rw [Int.toNat_of_nonpos h0.le]; simp
    have hU : (U j i : ℝ) ≤ C i * ((n₀ : ℝ) + (j : ℝ)) + D i := by
      simpa [U] using Int.floor_le (C i * ((n₀ + (j : ℤ) : ℤ) : ℝ) + D i)
    have hL : A i * ((n₀ : ℝ) + (j : ℝ)) - B i ≤ (L j i : ℝ) := by
      simpa [L] using Int.le_ceil (A i * ((n₀ + (j : ℤ) : ℤ) : ℝ) - B i)
    have hdiff : (U j i : ℝ) + 1 - (L j i : ℝ) ≤ term i * ((j : ℝ) + 1) := by
      have h1 : (C i - A i) * (n₀ : ℝ) ≤ |C i - A i| * |(n₀ : ℝ)| := by
        rw [← abs_mul]; exact le_abs_self _
      have h3 : (C i - A i) * (j : ℝ) ≤ |C i - A i| * (j : ℝ) :=
        mul_le_mul_of_nonneg_right (le_abs_self _) (Nat.cast_nonneg j)
      have h4 : 0 ≤ (|C i - A i| * |(n₀ : ℝ)| + |D i + B i| + 1) * (j : ℝ) := by positivity
      have hexp : term i * ((j : ℝ) + 1) =
          (|C i - A i| * |(n₀ : ℝ)| + |D i + B i| + 1) * (j : ℝ) + |C i - A i| * (j : ℝ) +
            |C i - A i| * |(n₀ : ℝ)| + |D i + B i| + |C i - A i| + 1 := by dsimp [term]; ring
      linarith [le_abs_self (D i + B i), abs_nonneg (C i - A i)]
    have hmem := Finset.single_le_sum (f := term)
      (fun _ _ ↦ by dsimp [term]; positivity) (Finset.mem_univ i)
    refine htoNat.trans (max_le (mul_nonneg hM_nn (by positivity))
      (hdiff.trans (mul_le_mul_of_nonneg_right (by dsimp [M]; linarith) (by positivity))))
  have hβ_card : ∀ j : ℕ, (Fintype.card (β j) : ℝ) ≤ (M * ((j : ℝ) + 1)) ^ k := fun j ↦ by
    have hpi : (Fintype.card (β j) : ℝ) =
        ∏ i : Fin k, ((Finset.Icc (L j i) (U j i)).card : ℝ) := by simp [β, Fintype.card_pi]
    rw [hpi]
    refine (?_ : ∏ i : Fin k, ((Finset.Icc (L j i) (U j i)).card : ℝ) ≤
        ∏ _i : Fin k, (M * ((j : ℝ) + 1))).trans_eq (by simp)
    gcongr with i _; exact hcard_le j i
  have hg_sum : Summable g := by
    rw [summable_sigma_of_nonneg hg_nn]
    refine ⟨fun _ ↦ (hasSum_fintype _).summable, ?_⟩
    set r : ℝ := (2 : ℝ) ^ (-ε)
    have hr_pos : 0 < r := by positivity
    have hr_norm : ‖r‖ < 1 := by
      rw [Real.norm_of_nonneg hr_pos.le]
      exact Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (neg_lt_zero.mpr hε)
    have hgeom_shift : Summable (fun j : ℕ ↦ ((j + 1 : ℕ) : ℝ) ^ k * r ^ (j + 1)) :=
      (summable_nat_add_iff (f := fun n : ℕ ↦ (n : ℝ) ^ k * r ^ n) 1).mpr
        (summable_pow_mul_geometric_of_norm_lt_one k hr_norm)
    let C_scale : ℝ := M ^ k * ((2 : ℝ) ^ n₀) ^ (-ε) * r⁻¹
    refine (hgeom_shift.mul_left C_scale).of_nonneg_of_le
      (fun j ↦ tsum_nonneg fun y ↦ hg_nn ⟨j, y⟩) fun j ↦ ?_
    have hzpow_split : ((2 : ℝ) ^ (n₀ + (j : ℤ))) ^ (-ε) = ((2 : ℝ) ^ n₀) ^ (-ε) * r ^ j := by
      rw [zpow_add₀ two_ne_zero, Real.mul_rpow (by positivity) (by positivity), zpow_natCast,
        ← Real.rpow_natCast, ← Real.rpow_mul zero_le_two, mul_comm (j : ℝ),
        Real.rpow_mul zero_le_two, Real.rpow_natCast]
    rw [show (∑' y : β j, g ⟨j, y⟩) =
        (Fintype.card (β j) : ℝ) * ((2 : ℝ) ^ (n₀ + (j : ℤ))) ^ (-ε) by simp [g], hzpow_split]
    calc (Fintype.card (β j) : ℝ) * (((2 : ℝ) ^ n₀) ^ (-ε) * r ^ j)
        ≤ (M * ((j : ℝ) + 1)) ^ k * (((2 : ℝ) ^ n₀) ^ (-ε) * r ^ j) := by gcongr; exact hβ_card j
      _ = C_scale * (((j + 1 : ℕ) : ℝ) ^ k * r ^ (j + 1)) := by
          dsimp [C_scale]; rw [mul_pow, Nat.cast_add, Nat.cast_one, pow_succ]
          field_simp [hr_pos.ne']
  have hmem_box : ∀ p : S,
      let j : ℕ := (Int.log 2 (p.val 0) - n₀).toNat
      (n₀ + (j : ℤ) = Int.log 2 (p.val 0)) ∧
        ∀ i : Fin k, Int.log 2 (p.val i.succ) ∈ Finset.Icc (L j i) (U j i) := fun p ↦ by
    have hp_dyad : p.val ∈ dyadicTuple (k + 1) := hS p.property
    have hn₀_le : n₀ ≤ Int.log 2 (p.val 0) :=
      (zpow_le_zpow_iff_right₀ (a := (2 : ℝ)) one_lt_two).mp
        (by rw [zpow_intLog_of_mem_dyadicTuple hp_dyad 0]; exact hn₀ p.val p.property)
    have hj_eq : n₀ + ((Int.log 2 (p.val 0) - n₀).toNat : ℤ) = Int.log 2 (p.val 0) := by
      rw [Int.toNat_of_nonneg (sub_nonneg.mpr hn₀_le)]; ring
    refine ⟨hj_eq, fun i ↦ Finset.mem_Icc.mpr ⟨?_, ?_⟩⟩
    · have hpi : (2 : ℝ) ^ (Int.log 2 (p.val i.succ) : ℝ) = p.val i.succ := by
        rw [Real.rpow_intCast]; exact zpow_intLog_of_mem_dyadicTuple hp_dyad i.succ
      have h1 : (2 : ℝ) ^ (A i * (Int.log 2 (p.val 0) : ℝ) - B i) ≤
          (2 : ℝ) ^ (Int.log 2 (p.val i.succ) : ℝ) := by rw [hpi]; exact hlo p.val p.property i
      exact Int.ceil_le.mpr (by rw [hj_eq]; exact (Real.rpow_le_rpow_left_iff one_lt_two).mp h1)
    · have hpi : (2 : ℝ) ^ (Int.log 2 (p.val i.succ) : ℝ) = p.val i.succ := by
        rw [Real.rpow_intCast]; exact zpow_intLog_of_mem_dyadicTuple hp_dyad i.succ
      have h1 : (2 : ℝ) ^ (Int.log 2 (p.val i.succ) : ℝ) ≤
          (2 : ℝ) ^ (C i * (Int.log 2 (p.val 0) : ℝ) + D i) := by
            rw [hpi]; exact hhi p.val p.property i
      exact Int.le_floor.mpr (by rw [hj_eq]; exact (Real.rpow_le_rpow_left_iff one_lt_two).mp h1)
  let φ : S → Σ j : ℕ, β j := fun p ↦
    ⟨(Int.log 2 (p.val 0) - n₀).toNat, fun i ↦ ⟨Int.log 2 (p.val i.succ), (hmem_box p).2 i⟩⟩
  let proj : (Σ j : ℕ, β j) → Fin k → ℤ := fun x i ↦ (x.2 i).val
  have hφ_inj : Function.Injective φ := fun p q hpq ↦ Subtype.ext <| funext <|
    Fin.cases
      (by rw [← zpow_intLog_of_mem_dyadicTuple (hS p.property) 0,
            ← zpow_intLog_of_mem_dyadicTuple (hS q.property) 0, ← (hmem_box p).1, ← (hmem_box q).1]
          exact congr_arg (fun j : ℕ ↦ (2 : ℝ) ^ (n₀ + (j : ℤ))) (congr_arg Sigma.fst hpq))
      (fun i ↦ by
        have hi_eq : Int.log 2 (p.val i.succ) = Int.log 2 (q.val i.succ) :=
          congr_fun (congr_arg proj hpq) i
        rw [← zpow_intLog_of_mem_dyadicTuple (hS p.property) i.succ,
          ← zpow_intLog_of_mem_dyadicTuple (hS q.property) i.succ, hi_eq])
  exact (hg_sum.comp_injective hφ_inj).congr fun p ↦ by
    dsimp [g, φ]; rw [(hmem_box p).1, zpow_intLog_of_mem_dyadicTuple (hS p.property) 0]

/-- Multiplicative power-box summability for `dyadicTuple (k + 1)`: if `0 < c₀ ≤ P 0` and each
remaining dyadic coordinate satisfies `c₁ i * (P 0) ^ (α i) ≤ P i.succ ≤ c₂ i * (P 0) ^ (β i)`
(`0 < c₁ i`), then `p ↦ (p.1 0) ^ (-ε)` is summable on `S` for every `ε > 0`. -/
theorem summable_dyadicTuple_rpow_box {k : ℕ} {S : Set (Fin (k + 1) → ℝ)}
    (hS : S ⊆ dyadicTuple (k + 1)) {c₀ : ℝ} (hc₀ : 0 < c₀)
    {c₁ c₂ α β : Fin k → ℝ} (hc₁ : ∀ i, 0 < c₁ i)
    (hP0 : ∀ P ∈ S, c₀ ≤ P 0)
    (hlo : ∀ P ∈ S, ∀ i : Fin k, c₁ i * (P 0) ^ (α i) ≤ P i.succ)
    (hhi : ∀ P ∈ S, ∀ i : Fin k, P i.succ ≤ c₂ i * (P 0) ^ (β i))
    {ε : ℝ} (hε : 0 < ε) :
    Summable (fun p : S ↦ (p.val 0) ^ (-ε)) := by
  refine summable_dyadicTuple_poly_box hS (n₀ := Int.log 2 c₀) (A := α)
    (B := fun i ↦ -(Int.log 2 (c₁ i) : ℝ)) (C := β) (D := fun i ↦ (Int.log 2 (c₂ i) : ℝ) + 1)
    (fun P hP ↦ (Int.zpow_log_le_self Nat.one_lt_two hc₀).trans (hP0 P hP))
    (fun P hP i ↦ ?_) (fun P hP i ↦ ?_) hε
  · have hP0_eq : (2 : ℝ) ^ (Int.log 2 (P 0) : ℝ) = P 0 := by
      rw [Real.rpow_intCast]; exact zpow_intLog_of_mem_dyadicTuple (hS hP) 0
    have hc₁_le : (2 : ℝ) ^ (Int.log 2 (c₁ i) : ℝ) ≤ c₁ i := by
      rw [Real.rpow_intCast]; exact Int.zpow_log_le_self Nat.one_lt_two (hc₁ i)
    calc (2 : ℝ) ^ (α i * (Int.log 2 (P 0) : ℝ) - -(Int.log 2 (c₁ i) : ℝ))
        = (2 : ℝ) ^ (Int.log 2 (c₁ i) : ℝ) * ((2 : ℝ) ^ (Int.log 2 (P 0) : ℝ)) ^ (α i) := by
          rw [sub_neg_eq_add, add_comm, Real.rpow_add two_pos, ← Real.rpow_mul zero_le_two,
            mul_comm (Int.log 2 (P 0) : ℝ)]
      _ ≤ c₁ i * (P 0) ^ (α i) := by
          rw [hP0_eq]
          exact mul_le_mul_of_nonneg_right hc₁_le
            (Real.rpow_nonneg (apply_pos_of_mem_dyadicTuple (hS hP) 0).le _)
      _ ≤ P i.succ := hlo P hP i
  · have hP0_eq : (2 : ℝ) ^ (Int.log 2 (P 0) : ℝ) = P 0 := by
      rw [Real.rpow_intCast]; exact zpow_intLog_of_mem_dyadicTuple (hS hP) 0
    have hc₂_le : c₂ i ≤ (2 : ℝ) ^ ((Int.log 2 (c₂ i) : ℝ) + 1) := by
      have hlt := Int.lt_zpow_succ_log_self Nat.one_lt_two (c₂ i)
      rw [← Real.rpow_intCast, Int.cast_add, Int.cast_one] at hlt; exact hlt.le
    calc P i.succ ≤ c₂ i * (P 0) ^ (β i) := hhi P hP i
      _ ≤ (2 : ℝ) ^ ((Int.log 2 (c₂ i) : ℝ) + 1) *
            ((2 : ℝ) ^ (Int.log 2 (P 0) : ℝ)) ^ (β i) := by
          rw [hP0_eq]
          exact mul_le_mul_of_nonneg_right hc₂_le
            (Real.rpow_nonneg (apply_pos_of_mem_dyadicTuple (hS hP) 0).le _)
      _ = (2 : ℝ) ^ (β i * (Int.log 2 (P 0) : ℝ) + ((Int.log 2 (c₂ i) : ℝ) + 1)) := by
          rw [← Real.rpow_mul zero_le_two, mul_comm (Int.log 2 (P 0) : ℝ),
            ← Real.rpow_add two_pos, add_comm]

/-- Summability of `p ↦ (p.1 0) ^ (-ε)` (`ε > 0`) over multi-frequency scale-time dyadic boxes
`(N, T, Q_1, ..., Q_d) ∈ dyadicTuple (d + 2)` with `1 ≤ N`, `1 / (4 * N) ≤ T ≤ N ^ κ`, and
`1 ≤ Q_j ≤ N`. -/
theorem summable_dyadicTuple_scale_time_freq_box {d : ℕ} {S : Set (Fin (d + 2) → ℝ)}
    (hS : S ⊆ dyadicTuple (d + 2)) {κ : ℝ}
    (hN : ∀ P ∈ S, 1 ≤ P 0) (hT_lo : ∀ P ∈ S, 1 / (4 * P 0) ≤ P 1)
    (hT_hi : ∀ P ∈ S, P 1 ≤ (P 0) ^ κ) (hQ_lo : ∀ P ∈ S, ∀ j : Fin d, 1 ≤ P j.succ.succ)
    (hQ_hi : ∀ P ∈ S, ∀ j : Fin d, P j.succ.succ ≤ P 0) {ε : ℝ} (hε : 0 < ε) :
    Summable (fun p : S ↦ (p.val 0) ^ (-ε)) := by
  refine summable_dyadicTuple_rpow_box (k := d + 1) hS zero_lt_one
    (c₁ := Fin.cases (1 / 4) (fun _ ↦ 1)) (c₂ := fun _ ↦ 1)
    (α := Fin.cases (-1) (fun _ ↦ 0)) (β := Fin.cases κ (fun _ ↦ 1))
    (Fin.cases (by norm_num) (fun _ ↦ zero_lt_one)) hN
    (fun P hP ↦ Fin.cases ?_ (fun j ↦ by simpa using hQ_lo P hP j))
    (fun P hP ↦ Fin.cases (by simpa using hT_hi P hP) (fun j ↦ by simpa using hQ_hi P hP j)) hε
  have hP0_pos : 0 < P 0 := apply_pos_of_mem_dyadicTuple (hS hP) 0
  have heq : (1 / 4 : ℝ) * (P 0) ^ (-1 : ℝ) = 1 / (4 * P 0) := by
    rw [Real.rpow_neg_one]; field_simp [hP0_pos.ne']
  change (1 / 4 : ℝ) * (P 0) ^ (-1 : ℝ) ≤ P 1; rw [heq]; exact hT_lo P hP

/-- Single dyadic scale summability (`S ⊆ dyadicTuple 1`, `1 ≤ P 0`). -/
theorem summable_dyadicTuple_single_ge_one {S : Set (Fin 1 → ℝ)}
    (hS : S ⊆ dyadicTuple 1) (hP0 : ∀ P ∈ S, 1 ≤ P 0) {ε : ℝ} (hε : 0 < ε) :
    Summable (fun p : S ↦ (p.val 0) ^ (-ε)) :=
  summable_dyadicTuple_rpow_box (k := 0) hS zero_lt_one
    (c₁ := Fin.elim0) (c₂ := Fin.elim0) (α := Fin.elim0) (β := Fin.elim0)
    (fun i ↦ Fin.elim0 i) hP0 (fun _ _ i ↦ Fin.elim0 i) (fun _ _ i ↦ Fin.elim0 i) hε

/-- Two-parameter dyadic scale summability (`S ⊆ dyadicTuple 2`, `1 ≤ P 0`,
`c₁ * (P 0) ^ α ≤ P 1 ≤ c₂ * (P 0) ^ β`). -/
theorem summable_dyadicTuple_pair_rpow_box {S : Set (Fin 2 → ℝ)}
    (hS : S ⊆ dyadicTuple 2) {c₁ c₂ α β : ℝ} (hc₁ : 0 < c₁) (hP0 : ∀ P ∈ S, 1 ≤ P 0)
    (hlo : ∀ P ∈ S, c₁ * (P 0) ^ α ≤ P 1) (hhi : ∀ P ∈ S, P 1 ≤ c₂ * (P 0) ^ β)
    {ε : ℝ} (hε : 0 < ε) :
    Summable (fun p : S ↦ (p.val 0) ^ (-ε)) :=
  summable_dyadicTuple_rpow_box (k := 1) hS zero_lt_one
    (c₁ := fun _ ↦ c₁) (c₂ := fun _ ↦ c₂) (α := fun _ ↦ α) (β := fun _ ↦ β) (fun _ ↦ hc₁) hP0
    (fun P hP i ↦ by fin_cases i; exact hlo P hP) (fun P hP i ↦ by fin_cases i; exact hhi P hP) hε

/-- Combined simultaneous all-`ε > 0` Borel–Cantelli theorem for multiplicative power-constrained
dyadic boxes `S ⊆ dyadicTuple (k + 1)`. -/
theorem ae_forall_pos_exists_forall_mem_dyadicTuple_rpow_box_norm_le
    {Ω E : Type*} [MeasurableSpace Ω] [NormedAddCommGroup E] {μ : Measure Ω}
    {k : ℕ} {S : Set (Fin (k + 1) → ℝ)} (hS : S ⊆ dyadicTuple (k + 1))
    {c₀ : ℝ} (hc₀ : 0 < c₀) {c₁ c₂ α β : Fin k → ℝ} (hc₁ : ∀ i, 0 < c₁ i)
    (hP0 : ∀ P ∈ S, c₀ ≤ P 0)
    (hlo : ∀ P ∈ S, ∀ i : Fin k, c₁ i * (P 0) ^ (α i) ≤ P i.succ)
    (hhi : ∀ P ∈ S, ∀ i : Fin k, P i.succ ≤ c₂ i * (P 0) ^ (β i))
    {Ψ : (Fin (k + 1) → ℝ) → ℝ} {Φ : Ω → (Fin (k + 1) → ℝ) → E}
    (hint_mem : ∀ P ∈ S, Integrable (fun ω ↦ ‖Φ ω P‖) μ)
    (hint_le : ∀ P ∈ S, (∫ ω, ‖Φ ω P‖ ∂μ) ≤ Ψ P) :
    ∀ᵐ ω ∂μ, ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧ ∀ P ∈ S,
      ‖Φ ω P‖ ≤ C * (P 0) ^ ε * Ψ P :=
  ae_forall_pos_exists_forall_mem_dyadicTuple_norm_le hS
    (fun _ hε ↦ summable_dyadicTuple_rpow_box hS hc₀ hc₁ hP0 hlo hhi hε) hint_mem hint_le

end DyadicBoxSummability

/-! ### 4. Typewriter sharpness counterexample on `[0, 1]` -/

section UnitIntervalCounterexample

private lemma integrable_and_integral_indicator_unitIcc {a b v : ℝ} (hab : a ≤ b)
    (hsub : Set.Icc a b ⊆ Set.Icc (0 : ℝ) 1) (hv : 0 ≤ v) :
    let μ : Measure ℝ := volume.restrict (Set.Icc (0 : ℝ) 1)
    Integrable (fun ω ↦ |(Set.Icc a b).indicator (fun _ ↦ v) ω|) μ ∧
      (∫ ω, |(Set.Icc a b).indicator (fun _ ↦ v) ω| ∂μ) = (b - a) * v := by
  dsimp only
  have habs : (fun ω ↦ |(Set.Icc a b).indicator (fun _ ↦ v) ω|) =
      (Set.Icc a b).indicator (fun _ ↦ v) := by
    ext ω; by_cases hω : ω ∈ Set.Icc a b
    · rw [Set.indicator_of_mem hω, abs_of_nonneg hv]
    · rw [Set.indicator_of_notMem hω, abs_zero]
  have : Fact (volume (Set.Icc (0 : ℝ) 1) < ∞) := ⟨by simp⟩
  rw [habs]; refine ⟨(integrable_const v).indicator measurableSet_Icc, ?_⟩
  rw [integral_indicator measurableSet_Icc, setIntegral_const, smul_eq_mul, Measure.real,
    Measure.restrict_apply measurableSet_Icc, Set.inter_eq_self_of_subset_left hsub,
    Real.volume_Icc, ENNReal.toReal_ofReal (sub_nonneg.mpr hab)]

private noncomputable def typewriterSubinterval (m : ℕ) : Set ℝ :=
  Set.Icc (((m - 2 ^ Nat.log 2 m : ℕ) : ℝ) / (2 : ℝ) ^ Nat.log 2 m)
    ((((m - 2 ^ Nat.log 2 m : ℕ) : ℝ) + 1) / (2 : ℝ) ^ Nat.log 2 m)

private lemma typewriterSubinterval_subset_unitIcc {m : ℕ} :
    typewriterSubinterval m ⊆ Set.Icc (0 : ℝ) 1 := by
  let k := Nat.log 2 m
  have hlt : m < 2 ^ (k + 1) := Nat.lt_pow_succ_log_self Nat.one_lt_two m
  have hr1_le : ((m - 2 ^ k : ℕ) : ℝ) + 1 ≤ (2 : ℝ) ^ k :=
    by exact_mod_cast (show (m - 2 ^ k) + 1 ≤ 2 ^ k by rw [pow_succ] at hlt; omega)
  exact fun _ ⟨hω0, hω1⟩ ↦
    ⟨le_trans (by positivity) hω0, hω1.trans (div_le_one_of_le₀ hr1_le (by positivity))⟩

private lemma exists_mem_typewriterSubinterval {ω : ℝ} (hω : ω ∈ Set.Icc (0 : ℝ) 1) (k : ℕ) :
    ∃ m : ℕ, 1 ≤ m ∧ Nat.log 2 m = k ∧ ω ∈ typewriterSubinterval m := by
  have hpow_pos : 1 ≤ 2 ^ k := Nat.one_le_pow k 2 (by omega)
  let r : ℕ := min (2 ^ k - 1) ⌊ω * (2 : ℝ) ^ k⌋₊
  have hr_lt : r < 2 ^ k := lt_of_le_of_lt (min_le_left _ _) (by omega)
  let m : ℕ := 2 ^ k + r
  have hk_eq : Nat.log 2 m = k := by
    rw [Nat.log_eq_iff (Or.inr ⟨Nat.one_lt_two, by dsimp [m]; omega⟩)]
    dsimp [m]; rw [pow_succ]; omega
  refine ⟨m, by dsimp [m]; omega, hk_eq, ?_⟩
  dsimp [typewriterSubinterval]; rw [hk_eq, show m - 2 ^ k = r by dsimp [m]; omega]
  refine ⟨(div_le_iff₀ (by positivity)).mpr ?_, (le_div_iff₀ (by positivity)).mpr ?_⟩
  · exact (Nat.cast_le.mpr (min_le_right _ _)).trans
      (Nat.floor_le (mul_nonneg hω.1 (by positivity)))
  · rcases min_cases (2 ^ k - 1) ⌊ω * (2 : ℝ) ^ k⌋₊ with ⟨heq, _⟩ | ⟨heq, _⟩
    · have hcast : (r : ℝ) + 1 = (2 : ℝ) ^ k :=
        by exact_mod_cast (show r + 1 = 2 ^ k by omega)
      rw [hcast]; exact mul_le_of_le_one_left (by positivity) hω.2
    · dsimp [r]; rw [heq]; exact (Nat.lt_floor_add_one (ω * (2 : ℝ) ^ k)).le

/-- Sharpness of the summability hypothesis `∑_{P ∈ S} (P 0) ^ (-ε) < ∞` in the multi-parameter
dyadic Borel–Cantelli theorem via dyadic typewriter subintervals on `[0, 1]`. -/
theorem exists_dyadicTuple_not_summable_counterexample :
    let μ : Measure ℝ := volume.restrict (Set.Icc (0 : ℝ) 1)
    ∃ (S : Set (Fin 2 → ℝ)) (Φ : ℝ → (Fin 2 → ℝ) → ℝ) (Ψ : (Fin 2 → ℝ) → ℝ),
      S ⊆ dyadicTuple 2 ∧
      (∀ P ∈ S, Integrable (fun ω ↦ |Φ ω P|) μ ∧ (∫ ω, |Φ ω P| ∂μ) ≤ Ψ P) ∧
      (∀ ε : ℝ, 0 < ε → ¬ Summable (fun p : S ↦ (p.val 0) ^ (-ε))) ∧
      (∀ ω ∈ Set.Icc (0 : ℝ) 1, ∀ (ε C : ℝ), ∃ P ∈ S, C * (P 0) ^ ε * Ψ P < Φ ω P) ∧
      (∀ ε : ℝ, ¬ ∀ᵐ ω ∂μ, ∃ C : ℝ, 0 < C ∧ ∀ P ∈ S, Φ ω P ≤ C * (P 0) ^ ε * Ψ P) := by
  dsimp only
  let μ : Measure ℝ := volume.restrict (Set.Icc (0 : ℝ) 1)
  let seqP : ℕ → Fin 2 → ℝ := fun m i ↦ if i = 0 then 1 else (2 : ℝ) ^ ((m + 1 : ℕ) : ℤ)
  let S : Set (Fin 2 → ℝ) := Set.range seqP
  let Φ : ℝ → (Fin 2 → ℝ) → ℝ := fun ω P ↦
    let m : ℕ := (Int.log 2 (P 1)).toNat
    if 1 ≤ m then (typewriterSubinterval m).indicator (fun _ ↦ (2 : ℝ) ^ Nat.log 2 m) ω else 0
  let Ψ : (Fin 2 → ℝ) → ℝ := fun _ ↦ 1
  have hS_sub : S ⊆ dyadicTuple 2 := by
    rintro _ ⟨m, rfl⟩
    refine ⟨fun i ↦ if i = 0 then 0 else ((m + 1 : ℕ) : ℤ), funext fun i ↦ ?_⟩
    fin_cases i <;> simp [seqP]
  have htwo_ne : (2 : ℝ) ≠ 1 := by norm_num
  have hseqP_inj : Function.Injective seqP := fun a b hab ↦ by
    have hz := (zpow_right_injective₀ two_pos htwo_ne) (congr_fun hab 1); omega
  have h_int : ∀ P ∈ S, Integrable (fun ω ↦ |Φ ω P|) μ ∧ (∫ ω, |Φ ω P| ∂μ) ≤ Ψ P := by
    rintro _ ⟨m, rfl⟩
    have hlog : Int.log 2 (seqP m 1) = ((m + 1 : ℕ) : ℤ) := intLog_two_zpow ((m + 1 : ℕ) : ℤ)
    let k := Nat.log 2 (m + 1)
    let r := m + 1 - 2 ^ k
    have hab : ((r : ℝ) / (2 : ℝ) ^ k) ≤ (((r : ℝ) + 1) / (2 : ℝ) ^ k) := by gcongr; linarith
    have hIcc := integrable_and_integral_indicator_unitIcc hab
      typewriterSubinterval_subset_unitIcc (v := (2 : ℝ) ^ k) (by positivity)
    have hfun : (fun ω ↦ |Φ ω (seqP m)|) =
        fun ω ↦ |(typewriterSubinterval (m + 1)).indicator (fun _ ↦ (2 : ℝ) ^ k) ω| := by
      ext ω; simp [Φ, hlog, k]
    rw [hfun]; refine ⟨hIcc.1, (hIcc.2.trans ?_).le⟩
    dsimp [Ψ]; field_simp [pow_ne_zero k two_ne_zero]; ring
  have h_not_sum : ∀ ε : ℝ, 0 < ε → ¬ Summable (fun p : S ↦ (p.val 0) ^ (-ε)) := fun ε _ hsum ↦ by
    have hemb_inj : Function.Injective (fun m : ℕ ↦ (⟨seqP m, ⟨m, rfl⟩⟩ : S)) :=
      fun a b hab ↦ hseqP_inj (congr_arg Subtype.val hab)
    have hconst : Summable (fun _ : ℕ ↦ (1 : ℝ)) :=
      (hsum.comp_injective hemb_inj).congr fun m ↦ by simp [seqP]
    exact absurd hconst.tendsto_atTop_zero (by norm_num)
  have h_unbdd : ∀ ω ∈ Set.Icc (0 : ℝ) 1, ∀ (ε C : ℝ),
      ∃ P ∈ S, C * (P 0) ^ ε * Ψ P < Φ ω P := fun ω hω ε C ↦ by
    let k : ℕ := ⌊max 0 C⌋₊ + 1
    obtain ⟨m, hm1, hk_eq, hω_mem⟩ := exists_mem_typewriterSubinterval hω k
    let P : Fin 2 → ℝ := seqP (m - 1)
    have hlog : Int.log 2 (P 1) = (m : ℤ) := by
      change Int.log 2 ((2 : ℝ) ^ ((m - 1 + 1 : ℕ) : ℤ)) = (m : ℤ)
      rw [Nat.sub_add_cancel hm1]; exact intLog_two_zpow (m : ℤ)
    have h2 : max 0 C < (k : ℝ) := by dsimp [k]; push_cast; exact Nat.lt_floor_add_one (max 0 C)
    have hC_lt : C < (2 : ℝ) ^ k :=
      ((le_max_right 0 C).trans_lt h2).trans_le
        (by exact_mod_cast (Nat.lt_two_pow_self (n := k)).le)
    refine ⟨P, ⟨m - 1, rfl⟩, ?_⟩
    rw [show C * (P 0) ^ ε * Ψ P = C by simp [P, seqP, Ψ],
      show Φ ω P = (2 : ℝ) ^ k by simp [Φ, hlog, hm1, hω_mem, hk_eq]]
    exact hC_lt
  have h_not_ae : ∀ ε : ℝ, ¬ ∀ᵐ ω ∂μ, ∃ C : ℝ, 0 < C ∧ ∀ P ∈ S,
      Φ ω P ≤ C * (P 0) ^ ε * Ψ P := fun ε hae ↦ by
    have : NeZero μ := ⟨fun h0 ↦ zero_ne_one (by
      have h1 : μ Set.univ = 1 := by simp [μ, Real.volume_Icc]
      rwa [h0, FunLike.coe_zero, Pi.zero_apply] at h1)⟩
    obtain ⟨ω, hω_Icc, C, _, hC⟩ := ((ae_restrict_mem measurableSet_Icc).and hae).exists
    obtain ⟨P, hP_S, hgt⟩ := h_unbdd ω hω_Icc ε C
    exact (hgt.trans_le (hC P hP_S)).false
  exact ⟨S, Φ, Ψ, hS_sub, h_int, h_not_sum, h_unbdd, h_not_ae⟩

end UnitIntervalCounterexample

end MeasureTheory
