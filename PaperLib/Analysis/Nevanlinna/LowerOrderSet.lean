module

public import PaperLib.Analysis.Nevanlinna.Defs

import Mathlib.Analysis.Complex.ValueDistribution.Cartan
import Mathlib.Analysis.PSeries

/-!
# Infinite-Logarithmic-Measure Radial Sets for Lower Order and Lower Type

This module constructs radial sets `E ⊆ Set.Ioi 1` of infinite logarithmic measure along which a
monotone function realizes its lower order or lower type, specializes the construction to the
maximum modulus of entire functions and the Nevanlinna characteristic of meromorphic functions, and
verifies sharpness of the `r ^ μ(f)` normalization in the lower-type radial limit.

## Main declarations

* `Real.exists_not_hasFiniteLogMeasure_of_liminf_posLog_div_log_lt_top`,
  `Real.exists_not_hasFiniteLogMeasure_of_liminf_div_rpow_lt_top`: unified harmonic-block
  constructions yielding infinite-logarithmic-measure radial sets for monotone non-negative
  functions on `[1, ∞)`.
* `Complex.exists_not_hasFiniteLogMeasure_maxMod_lt_exp`,
  `Complex.exists_not_hasFiniteLogMeasure_maxMod_lt_exp_log`: Hu--Zheng lower-order radial-set
  theorems for entire functions (`posLog ∘ posLog ∘ maxMod` and `log ∘ log ∘ maxMod`).
* `Complex.exists_not_hasFiniteLogMeasure_maxMod_lt_exp_type`: Wu--Zheng lower-type radial-set
  theorem for entire functions.
* `ValueDistribution.exists_not_hasFiniteLogMeasure_characteristic_lt_rpow`,
  `ValueDistribution.exists_not_hasFiniteLogMeasure_characteristic_lt_type_mul`: Zheng--Tu and
  Luo--Zheng lower-order and lower-type radial-set theorems for meromorphic functions.
* `Complex.maxModLowerOrder_cexp`, `Complex.maxModLowerType_cexp`,
  `Complex.tendsto_log_maxMod_cexp_div_log_atTop`,
  `Complex.not_exists_unbounded_tendsto_log_maxMod_cexp_div_log_eq`: exponential sharpness witness
  showing that `r ^ μ(f)` cannot be replaced by `Real.log r` in the lower-type radial limit.

## References

* Rachid Bellaama, Benharrat Belaïdi, *Lower Bound Estimates of the Order of Meromorphic
  Solutions to Non-Homogeneous Linear Differential-Difference Equations*, arXiv:2106.00101
  (2021) (source licensed under CC BY 4.0).
-/

public section

open Filter MeasureTheory Set Topology
open scoped ENNReal NNReal

namespace Real

/-! ### Private Harmonic-Block and `liminf` Helpers -/

private lemma half_le_log_one_add {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    x / 2 ≤ Real.log (1 + x) := by
  have h1 := Real.one_sub_inv_le_log_of_pos (by linarith : (0 : ℝ) < 1 + x)
  have h2 : x / 2 ≤ 1 - (1 + x)⁻¹ := by
    rw [inv_eq_one_div, one_sub_div (by linarith : 1 + x ≠ 0), add_sub_cancel_left]
    exact div_le_div_of_nonneg_left hx0 (by linarith) (by linarith)
  exact h2.trans h1

private lemma not_summable_log_one_add_harmonic (K₀ : ℕ) :
    ¬ Summable (fun k : ℕ ↦ Real.log (1 + 1 / ((k + K₀ : ℕ) + 2 : ℝ))) := by
  intro hs
  have hhalf : Summable (fun k : ℕ ↦ (1 / 2 : ℝ) * (1 / ((k + (K₀ + 2) : ℕ) : ℝ))) := by
    refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun k ↦ ?_) hs
    have hk0 : (0 : ℝ) ≤ 1 / ((k + K₀ : ℕ) + 2 : ℝ) := by positivity
    have hk1 : 1 / ((k + K₀ : ℕ) + 2 : ℝ) ≤ 1 :=
      div_le_one_of_le₀ (by exact_mod_cast (by omega : 1 ≤ (k + K₀) + 2)) (by positivity)
    have hle := half_le_log_one_add hk0 hk1
    have heq : (1 / 2 : ℝ) * (1 / ((k + (K₀ + 2) : ℕ) : ℝ)) =
        (1 / ((k + K₀ : ℕ) + 2 : ℝ)) / 2 := by
      push_cast; ring
    exact heq ▸ hle
  have hshift : Summable (fun k : ℕ ↦ (1 : ℝ) / ((k + (K₀ + 2) : ℕ) : ℝ)) := by
    simpa [mul_assoc] using hhalf.mul_left 2
  exact Real.not_summable_one_div_natCast ((summable_nat_add_iff (K₀ + 2)).mp hshift)

private lemma harmonic_block_iUnion_properties (K₀ : ℕ) {r : ℕ → ℝ}
    (hr0 : 4 ≤ r 0) (hstep : ∀ k, 2 * r k ≤ r (k + 1)) :
    (∀ k, 2 ≤ r k / (1 + 1 / ((k + K₀ : ℕ) + 2 : ℝ))) ∧
    (∀ k, r k / (1 + 1 / ((k + K₀ : ℕ) + 2 : ℝ)) ≤ r k) ∧
    (∀ k, r k ≤ r (k + 1) / (1 + 1 / (((k + 1) + K₀ : ℕ) + 2 : ℝ))) ∧
    (⋃ k : ℕ, Set.Ico (r k / (1 + 1 / ((k + K₀ : ℕ) + 2 : ℝ))) (r k)) ⊆ Set.Ioi 1 ∧
    ¬ MeasureTheory.HasFiniteLogMeasure
      (⋃ k : ℕ, Set.Ico (r k / (1 + 1 / ((k + K₀ : ℕ) + 2 : ℝ))) (r k)) ∧
    (∀ N : ℕ, ∀ x ∈ ⋃ k : ℕ, Set.Ico (r k / (1 + 1 / ((k + K₀ : ℕ) + 2 : ℝ))) (r k),
      r N ≤ x → ∃ k ≥ N, x ∈ Set.Ico (r k / (1 + 1 / ((k + K₀ : ℕ) + 2 : ℝ))) (r k)) := by
  have hr_ge4 : ∀ k : ℕ, 4 ≤ r k := fun k ↦ by
    induction k with
    | zero => exact hr0
    | succ m ih => linarith [hstep m]
  have hr_mono : Monotone r := monotone_nat_of_le_succ fun m ↦ by linarith [hr_ge4 m, hstep m]
  have hη_pos : ∀ k : ℕ, (0 : ℝ) < 1 / ((k + K₀ : ℕ) + 2 : ℝ) := fun _ ↦ by positivity
  have hη_le : ∀ k : ℕ, (1 : ℝ) / ((k + K₀ : ℕ) + 2 : ℝ) ≤ 1 / 2 := fun k ↦
    one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast (by omega : 2 ≤ (k + K₀) + 2))
  have ha : ∀ k : ℕ, 2 ≤ r k / (1 + 1 / ((k + K₀ : ℕ) + 2 : ℝ)) := fun k ↦ by
    rw [le_div_iff₀ (by linarith [hη_pos k])]
    linarith [hr_ge4 k, hη_le k]
  have hab : ∀ k : ℕ, r k / (1 + 1 / ((k + K₀ : ℕ) + 2 : ℝ)) ≤ r k := fun k ↦
    div_le_self (by linarith [hr_ge4 k]) (by linarith [hη_pos k])
  have hnext : ∀ k : ℕ, r k ≤ r (k + 1) / (1 + 1 / (((k + 1) + K₀ : ℕ) + 2 : ℝ)) := fun k ↦ by
    rw [le_div_iff₀ (by linarith [hη_pos (k + 1)])]
    nlinarith [hr_ge4 k, hstep k, hη_le (k + 1)]
  have hsub : (⋃ k : ℕ, Set.Ico (r k / (1 + 1 / ((k + K₀ : ℕ) + 2 : ℝ))) (r k)) ⊆ Set.Ioi 1 := by
    intro x hx
    rw [Set.mem_iUnion] at hx
    obtain ⟨k, hxk⟩ := hx
    exact Set.mem_Ioi.mpr (by linarith [ha k, hxk.1])
  have hnotfin : ¬ MeasureTheory.HasFiniteLogMeasure
      (⋃ k : ℕ, Set.Ico (r k / (1 + 1 / ((k + K₀ : ℕ) + 2 : ℝ))) (r k)) := by
    refine MeasureTheory.not_hasFiniteLogMeasure_iUnion_Ico ha hab hnext ?_
    have hdiv_eq : (fun k : ℕ ↦
        Real.log (r k / (r k / (1 + 1 / ((k + K₀ : ℕ) + 2 : ℝ))))) =
        fun k : ℕ ↦ Real.log (1 + 1 / ((k + K₀ : ℕ) + 2 : ℝ)) := by
      ext k
      have hr_ne : r k ≠ 0 := by linarith [hr_ge4 k]
      have hd_ne : (1 : ℝ) + 1 / ((k + K₀ : ℕ) + 2 : ℝ) ≠ 0 := by linarith [hη_pos k]
      rw [div_div_eq_mul_div, mul_div_cancel_left₀ _ hr_ne]
    rw [hdiv_eq]
    exact not_summable_log_one_add_harmonic K₀
  have htail : ∀ N : ℕ, ∀ x ∈ ⋃ k : ℕ, Set.Ico (r k / (1 + 1 / ((k + K₀ : ℕ) + 2 : ℝ))) (r k),
      r N ≤ x → ∃ k ≥ N, x ∈ Set.Ico (r k / (1 + 1 / ((k + K₀ : ℕ) + 2 : ℝ))) (r k) := by
    intro N x hx hNx
    rw [Set.mem_iUnion] at hx
    obtain ⟨k, hxk⟩ := hx
    refine ⟨k, ?_, hxk⟩
    by_contra! hkN
    have hle : r k ≤ r N := hr_mono hkN.le
    linarith [hxk.2]
  exact ⟨ha, hab, hnext, hsub, hnotfin, htail⟩

private lemma lt_of_ofReal_lt_ofReal {x y : ℝ}
    (h : ENNReal.ofReal x < ENNReal.ofReal y) : x < y := by
  by_contra! hle
  exact not_le.mpr h (ENNReal.ofReal_le_ofReal hle)

private lemma lt_exp_of_posLog_lt {x y : ℝ} (hy : 0 < y) (h : Real.posLog x < y) :
    x < Real.exp y := by
  rcases le_or_gt x 1 with hle | hgt
  · exact hle.trans_lt (Real.one_lt_exp_iff.mpr hy)
  · rw [Real.posLog_eq_log (hgt.le.trans (le_abs_self x))] at h
    rw [← Real.exp_log (zero_lt_one.trans hgt)]
    exact Real.exp_lt_exp.mpr h

private lemma exists_seq_of_liminf_ofReal {u : ℝ → ℝ} {L : ℝ≥0∞}
    (hL : L = liminf (fun r : ℝ ↦ ENNReal.ofReal (u r)) atTop) (hfin : L < ⊤)
    (R U : ℕ → ℝ) (hU : ∀ k, L.toReal < U k) :
    ∃ r : ℕ → ℝ, 4 ≤ r 0 ∧ (∀ k, 2 * r k ≤ r (k + 1)) ∧ (∀ k, R k ≤ r k) ∧
      (∀ k, u (r k) < U k) := by
  lift L to ℝ≥0 using hfin.ne with m hm
  have hstep : ∀ k : ℕ, ∀ B : ℝ, ∃ r ≥ max (R k) B, u r < U k := by
    intro k B
    have hUk : (m : ℝ) < U k := by simpa [← hm] using hU k
    have hm_lt : liminf (fun r : ℝ ↦ ENNReal.ofReal (u r)) atTop < ENNReal.ofReal (U k) := by
      rw [← hL, ← ENNReal.ofReal_coe_nnreal (p := m)]
      exact (ENNReal.ofReal_lt_ofReal_iff (lt_of_le_of_lt m.coe_nonneg hUk)).mpr hUk
    have hfreq : ∃ᶠ r : ℝ in atTop, ENNReal.ofReal (u r) < ENNReal.ofReal (U k) :=
      frequently_lt_of_liminf_lt (by isBoundedDefault) hm_lt
    obtain ⟨r, hrB, hru⟩ := Filter.frequently_atTop.mp hfreq (max (R k) B)
    exact ⟨r, hrB, lt_of_ofReal_lt_ofReal hru⟩
  let pick : ℕ → ℝ → ℝ := fun k B ↦ Classical.choose (hstep k B)
  have hpick_ge : ∀ k B, max (R k) B ≤ pick k B := fun k B ↦
    (Classical.choose_spec (hstep k B)).1
  have hpick_lt : ∀ k B, u (pick k B) < U k := fun k B ↦
    (Classical.choose_spec (hstep k B)).2
  let r : ℕ → ℝ := Nat.rec (pick 0 4) (fun k prev ↦ pick (k + 1) (2 * prev))
  refine ⟨r, ?_, ?_, ?_, ?_⟩
  · exact le_trans (le_max_right _ _) (hpick_ge 0 4)
  · intro k
    exact le_trans (le_max_right _ _) (hpick_ge (k + 1) (2 * r k))
  · intro k
    cases k with
    | zero => exact le_trans (le_max_left _ _) (hpick_ge 0 4)
    | succ m => exact le_trans (le_max_left _ _) (hpick_ge (m + 1) (2 * r m))
  · intro k
    cases k with
    | zero => exact hpick_lt 0 4
    | succ m => exact hpick_lt (m + 1) (2 * r m)

private lemma tendsto_inf_principal_of_liminf_ofReal {u : ℝ → ℝ} {L : ℝ≥0∞}
    (hL : L = liminf (fun r : ℝ ↦ ENNReal.ofReal (u r)) atTop) (hfin : L < ⊤)
    (hu_nonneg : ∀ᶠ r : ℝ in atTop, 0 ≤ u r) {E : Set ℝ}
    (hupper : ∀ δ > (0 : ℝ), ∀ᶠ r : ℝ in atTop ⊓ Filter.principal E, u r < L.toReal + δ) :
    Filter.Tendsto u (Filter.atTop ⊓ Filter.principal E) (𝓝 L.toReal) := by
  lift L to ℝ≥0 using hfin.ne with m hm
  rw [ENNReal.coe_toReal] at hupper ⊢
  rw [Metric.tendsto_nhds]
  intro δ hδ
  have hlow : ∀ᶠ r : ℝ in atTop, (m : ℝ) - δ < u r := by
    by_cases hm0 : m = 0
    · subst hm0
      exact hu_nonneg.mono fun r hr ↦ by simp only [NNReal.coe_zero, zero_sub]; linarith
    · have hm_pos : (0 : ℝ) < (m : ℝ) := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hm0)
      let δ' : ℝ := min δ ((m : ℝ) / 2)
      have hδ'_pos : 0 < δ' := lt_min hδ (half_pos hm_pos)
      have hlt : ENNReal.ofReal ((m : ℝ) - δ') < liminf (fun r ↦ ENNReal.ofReal (u r)) atTop := by
        rw [← hL, ← ENNReal.ofReal_coe_nnreal (p := m)]
        exact (ENNReal.ofReal_lt_ofReal_iff hm_pos).mpr (by linarith)
      exact (eventually_lt_of_lt_liminf hlt).mono fun r hr ↦ by
        have hlt_r := lt_of_ofReal_lt_ofReal hr
        linarith [min_le_left δ ((m : ℝ) / 2)]
  filter_upwards [hlow.filter_mono inf_le_left, hupper δ hδ] with r hr_lo hr_hi
  rw [Real.dist_eq, abs_sub_lt_iff]
  exact ⟨by linarith, by linarith⟩

/-! ### Unified Monotone Harmonic-Block Theorems -/

/-- For a non-decreasing non-negative function `Φ` on `[1, ∞)` with finite lower order `μ`,
there exists a set `E ⊆ Set.Ioi 1` of infinite logarithmic measure on which `Φ r < r ^ (μ + ε)`
everywhere and `Real.posLog (Φ r) / Real.log r → μ` along `E`. -/
theorem exists_not_hasFiniteLogMeasure_of_liminf_posLog_div_log_lt_top
    {Φ : ℝ → ℝ} (hmono : MonotoneOn Φ (Set.Ici 1)) (hnn : ∀ r ≥ 1, 0 ≤ Φ r)
    {μ : ℝ≥0∞}
    (hμ : μ = liminf (fun r : ℝ ↦ ENNReal.ofReal (Real.posLog (Φ r) / Real.log r)) atTop)
    (hfin : μ < ⊤) {ε : ℝ} (hε : 0 < ε) :
    ∃ E : Set ℝ, E ⊆ Set.Ioi 1 ∧ ¬ MeasureTheory.HasFiniteLogMeasure E ∧
      (∀ r ∈ E, Φ r < r ^ (μ.toReal + ε)) ∧
      Filter.Tendsto (fun r : ℝ ↦ Real.posLog (Φ r) / Real.log r)
        (Filter.atTop ⊓ Filter.principal E) (𝓝 μ.toReal) := by
  let η : ℕ → ℝ := fun k ↦ 1 / ((k + 0 : ℕ) + 2 : ℝ)
  let εk : ℕ → ℝ := fun k ↦ ε / ((k : ℝ) + 1)
  have hεk_pos : ∀ k : ℕ, 0 < εk k := fun k ↦ div_pos hε (by positivity)
  have hεk_le : ∀ k : ℕ, εk k ≤ ε := fun k ↦
    div_le_self hε.le (by linarith [Nat.cast_nonneg (α := ℝ) k])
  have hη_pos : ∀ k : ℕ, 0 < η k := fun k ↦ by dsimp [η]; positivity
  have hη_le : ∀ k : ℕ, η k ≤ 1 / 2 := fun k ↦ by
    dsimp [η]
    exact one_div_le_one_div_of_le (by norm_num) (by linarith [Nat.cast_nonneg (α := ℝ) k])
  have hthresh : ∀ k : ℕ, ∃ R : ℝ, 4 ≤ R ∧ ∀ r ≥ R,
      (μ.toReal + εk k / 2) * (Real.log r / (Real.log r - Real.log (1 + η k))) <
        μ.toReal + εk k := by
    intro k
    have hlog_div : Tendsto (fun r : ℝ ↦ Real.log (1 + η k) / Real.log r) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop Real.tendsto_log_atTop
    have hden : Tendsto (fun r : ℝ ↦ 1 - Real.log (1 + η k) / Real.log r) atTop (𝓝 1) := by
      simpa using tendsto_const_nhds.sub hlog_div
    have hden_inv : Tendsto (fun r : ℝ ↦ (1 - Real.log (1 + η k) / Real.log r)⁻¹) atTop (𝓝 1) := by
      simpa using hden.inv₀ one_ne_zero
    have hrat : Tendsto (fun r : ℝ ↦ Real.log r / (Real.log r - Real.log (1 + η k)))
        atTop (𝓝 1) := by
      refine hden_inv.congr' ((eventually_gt_atTop (1 : ℝ)).mono fun r hr1 ↦ ?_)
      have hlr : Real.log r ≠ 0 := (Real.log_pos hr1).ne'
      field_simp [hlr]
    have hprod : Tendsto (fun r : ℝ ↦ (μ.toReal + εk k / 2) *
        (Real.log r / (Real.log r - Real.log (1 + η k)))) atTop (𝓝 (μ.toReal + εk k / 2)) := by
      simpa using tendsto_const_nhds.mul hrat
    obtain ⟨R₀, hR₀⟩ := eventually_atTop.mp
      (hprod.eventually (Iio_mem_nhds (by linarith [hεk_pos k] :
        μ.toReal + εk k / 2 < μ.toReal + εk k)))
    exact ⟨max 4 R₀, le_max_left _ _, fun r hr ↦ hR₀ r ((le_max_right 4 R₀).trans hr)⟩
  let R : ℕ → ℝ := fun k ↦ Classical.choose (hthresh k)
  have hR_ge4 : ∀ k, 4 ≤ R k := fun k ↦ (Classical.choose_spec (hthresh k)).1
  have hR_prop : ∀ k r, R k ≤ r →
      (μ.toReal + εk k / 2) * (Real.log r / (Real.log r - Real.log (1 + η k))) <
        μ.toReal + εk k := fun k ↦ (Classical.choose_spec (hthresh k)).2
  obtain ⟨r, hr0, hstep, hrR, hru⟩ := exists_seq_of_liminf_ofReal hμ hfin R
    (fun k ↦ μ.toReal + εk k / 2) (fun k ↦ by linarith [hεk_pos k])
  obtain ⟨ha, _, _, hsub, hnotfin, htail⟩ := harmonic_block_iUnion_properties 0 hr0 hstep
  let E : Set ℝ := ⋃ k : ℕ, Set.Ico (r k / (1 + η k)) (r k)
  have hr_ge4 : ∀ k : ℕ, 4 ≤ r k := fun k ↦ (hR_ge4 k).trans (hrR k)
  have hblock_lt : ∀ k : ℕ, ∀ x ∈ Set.Ico (r k / (1 + η k)) (r k),
      Real.posLog (Φ x) / Real.log x < μ.toReal + εk k := by
    intro k x hxk
    have hx_gt1 : 1 < x := by linarith [ha k, hxk.1]
    have hxk_le : x ≤ r k := hxk.2.le
    have h1η_gt1 : 1 < 1 + η k := by linarith [hη_pos k]
    have h1η_lt4 : 1 + η k < r k := by linarith [hη_le k, hr_ge4 k]
    have hlog_rk : 0 < Real.log (r k) := Real.log_pos (by linarith [hr_ge4 k])
    have hlog_diff_pos : 0 < Real.log (r k) - Real.log (1 + η k) :=
      sub_pos.mpr (Real.log_lt_log (by linarith) h1η_lt4)
    have hlog_x_ge : Real.log (r k) - Real.log (1 + η k) ≤ Real.log x := by
      rw [← Real.log_div (by linarith [hr_ge4 k]) (by linarith)]
      exact Real.log_le_log (div_pos (by linarith [hr_ge4 k]) (by linarith)) hxk.1
    have hΦ_le : Real.posLog (Φ x) ≤ Real.posLog (Φ (r k)) :=
      Real.posLog_le_posLog (by linarith [hnn x hx_gt1.le])
        (hmono (Set.mem_Ici.mpr hx_gt1.le) (Set.mem_Ici.mpr (by linarith [hr_ge4 k])) hxk_le)
    have hdiv_le : Real.posLog (Φ x) / Real.log x ≤
        (Real.posLog (Φ (r k)) / Real.log (r k)) *
          (Real.log (r k) / (Real.log (r k) - Real.log (1 + η k))) := by
      calc Real.posLog (Φ x) / Real.log x
          ≤ Real.posLog (Φ (r k)) / (Real.log (r k) - Real.log (1 + η k)) :=
            div_le_div₀ Real.posLog_nonneg hΦ_le hlog_diff_pos hlog_x_ge
        _ = (Real.posLog (Φ (r k)) / Real.log (r k)) *
              (Real.log (r k) / (Real.log (r k) - Real.log (1 + η k))) := by
            field_simp [hlog_rk.ne', hlog_diff_pos.ne']
    have hmul_lt : (Real.posLog (Φ (r k)) / Real.log (r k)) *
        (Real.log (r k) / (Real.log (r k) - Real.log (1 + η k))) <
        (μ.toReal + εk k / 2) *
          (Real.log (r k) / (Real.log (r k) - Real.log (1 + η k))) :=
      mul_lt_mul_of_pos_right (hru k) (div_pos hlog_rk hlog_diff_pos)
    exact (hdiv_le.trans_lt hmul_lt).trans (hR_prop k (r k) (hrR k))
  refine ⟨E, hsub, hnotfin, ?_, ?_⟩
  · intro x hxE
    obtain ⟨k, hxk⟩ := Set.mem_iUnion.mp hxE
    have hx_gt1 : 1 < x := hsub hxE
    have hlog_x : 0 < Real.log x := Real.log_pos hx_gt1
    have hpl_lt : Real.posLog (Φ x) < (μ.toReal + ε) * Real.log x :=
      (div_lt_iff₀ hlog_x).mp ((hblock_lt k x hxk).trans_le (add_le_add_right (hεk_le k) _))
    have hmul_pos : 0 < (μ.toReal + ε) * Real.log x :=
      mul_pos (add_pos_of_nonneg_of_pos ENNReal.toReal_nonneg hε) hlog_x
    have hexp_lt := lt_exp_of_posLog_lt hmul_pos hpl_lt
    rwa [mul_comm, ← Real.rpow_def_of_pos (zero_lt_one.trans hx_gt1)] at hexp_lt
  · refine tendsto_inf_principal_of_liminf_ofReal hμ hfin ?_ ?_
    · filter_upwards [eventually_gt_atTop (1 : ℝ)] with x hx
      exact div_nonneg Real.posLog_nonneg (Real.log_pos hx).le
    · intro δ hδ
      obtain ⟨N, hN⟩ := exists_nat_one_div_lt (div_pos hδ hε)
      have hN_lt : εk N < δ := by
        dsimp [εk]
        rw [div_eq_mul_inv, mul_comm]
        simpa [one_div] using (lt_div_iff₀ hε).mp hN
      rw [Filter.eventually_inf_principal]
      filter_upwards [eventually_ge_atTop (r N)] with x hNx hxE
      obtain ⟨k, hkN, hxk⟩ := htail N x hxE hNx
      have hεk_N : εk k ≤ εk N := div_le_div_of_nonneg_left hε.le
        (by positivity : (0 : ℝ) < (N : ℝ) + 1) (by exact_mod_cast Nat.add_le_add_right hkN 1)
      exact (hblock_lt k x hxk).trans (by linarith)

/-- For a non-decreasing non-negative function `Φ` on `[1, ∞)` with positive finite lower order
`μ` and finite lower type `τ`, there exists a set `E ⊆ Set.Ioi 1` of infinite logarithmic measure
on which `Φ r < (τ + ε) * r ^ μ` everywhere and `Φ r / r ^ μ → τ` along `E`. -/
theorem exists_not_hasFiniteLogMeasure_of_liminf_div_rpow_lt_top
    {Φ : ℝ → ℝ} (hmono : MonotoneOn Φ (Set.Ici 1)) (hnn : ∀ r ≥ 1, 0 ≤ Φ r)
    {μ : ℝ} (hμ : 0 < μ) {τ : ℝ≥0∞}
    (hτ : τ = liminf (fun r : ℝ ↦ ENNReal.ofReal (Φ r / r ^ μ)) atTop)
    (hfin : τ < ⊤) {ε : ℝ} (hε : 0 < ε) :
    ∃ E : Set ℝ, E ⊆ Set.Ioi 1 ∧ ¬ MeasureTheory.HasFiniteLogMeasure E ∧
      (∀ r ∈ E, Φ r < (τ.toReal + ε) * r ^ μ) ∧
      Filter.Tendsto (fun r : ℝ ↦ Φ r / r ^ μ)
        (Filter.atTop ⊓ Filter.principal E) (𝓝 τ.toReal) := by
  have hpow_lim : Tendsto (fun k : ℕ ↦ (1 + 1 / ((k : ℝ) + 2)) ^ μ) atTop (𝓝 1) := by
    have hbase : Tendsto (fun k : ℕ ↦ (1 : ℝ) + 1 / ((k : ℝ) + 2)) atTop (𝓝 (1 + 0)) :=
      tendsto_const_nhds.add (tendsto_const_nhds.div_atTop
        (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds))
    simpa using (hbase.rpow_const (Or.inl (by norm_num : (1 + 0 : ℝ) ≠ 0)))
  have hprod_lim : Tendsto (fun k : ℕ ↦ (1 + 1 / ((k : ℝ) + 2)) ^ μ * (τ.toReal + ε / 2))
      atTop (𝓝 (τ.toReal + ε / 2)) := by
    simpa using hpow_lim.mul tendsto_const_nhds
  obtain ⟨K₀, hK₀⟩ := eventually_atTop.mp
    (hprod_lim.eventually (Iio_mem_nhds (by linarith : τ.toReal + ε / 2 < τ.toReal + ε)))
  let η : ℕ → ℝ := fun k ↦ 1 / ((k + K₀ : ℕ) + 2 : ℝ)
  let δk : ℕ → ℝ := fun k ↦ min (ε / ((k : ℝ) + 1)) (ε / 2)
  have hδk_pos : ∀ k : ℕ, 0 < δk k := fun k ↦ lt_min (div_pos hε (by positivity)) (half_pos hε)
  have hδk_le : ∀ k : ℕ, δk k ≤ ε / 2 := fun k ↦ min_le_right _ _
  have hδk_lim : Tendsto δk atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (tendsto_const_nhds.div_atTop
        (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds))
      (fun k ↦ (hδk_pos k).le) (fun k ↦ min_le_left _ _)
  obtain ⟨r, hr0, hstep, hr4, hru⟩ := exists_seq_of_liminf_ofReal hτ hfin
    (fun _ ↦ 4) (fun k ↦ τ.toReal + δk k) (fun k ↦ by linarith [hδk_pos k])
  obtain ⟨ha, _, _, hsub, hnotfin, htail⟩ := harmonic_block_iUnion_properties K₀ hr0 hstep
  let E : Set ℝ := ⋃ k : ℕ, Set.Ico (r k / (1 + η k)) (r k)
  have hη_pos : ∀ k : ℕ, 0 < η k := fun k ↦ by dsimp [η]; positivity
  have hblock_lt : ∀ k : ℕ, ∀ x ∈ Set.Ico (r k / (1 + η k)) (r k),
      Φ x / x ^ μ < (1 + η k) ^ μ * (τ.toReal + δk k) := by
    intro k x hxk
    have hx_gt1 : 1 < x := by linarith [ha k, hxk.1]
    have hx_pos : 0 < x := zero_lt_one.trans hx_gt1
    have h1η_pos : 0 < 1 + η k := by linarith [hη_pos k]
    have hrk_pos : 0 < r k := by linarith [hr4 k]
    have hrk_le : r k ≤ (1 + η k) * x := (div_le_iff₀ h1η_pos).mp hxk.1 |>.trans_eq (mul_comm _ _)
    have hpow_le : (r k) ^ μ ≤ (1 + η k) ^ μ * x ^ μ := by
      rw [← Real.mul_rpow h1η_pos.le hx_pos.le]
      exact Real.rpow_le_rpow hrk_pos.le hrk_le hμ.le
    have hpow_x_pos : 0 < x ^ μ := Real.rpow_pos_of_pos hx_pos μ
    have hpow_rk_pos : 0 < (r k) ^ μ := Real.rpow_pos_of_pos hrk_pos μ
    have hpow_1η_pos : 0 < (1 + η k) ^ μ := Real.rpow_pos_of_pos h1η_pos μ
    have hΦ_le : Φ x ≤ Φ (r k) :=
      hmono (Set.mem_Ici.mpr hx_gt1.le) (Set.mem_Ici.mpr (by linarith [hr4 k])) hxk.2.le
    have hdiv_le : Φ x / x ^ μ ≤ (1 + η k) ^ μ * (Φ (r k) / (r k) ^ μ) := by
      calc Φ x / x ^ μ
          ≤ Φ (r k) / x ^ μ := div_le_div_of_nonneg_right hΦ_le hpow_x_pos.le
        _ ≤ Φ (r k) / ((r k) ^ μ / (1 + η k) ^ μ) := by
            refine div_le_div_of_nonneg_left (hnn (r k) (by linarith [hr4 k]))
              (div_pos hpow_rk_pos hpow_1η_pos) ?_
            exact (div_le_iff₀ hpow_1η_pos).mpr (hpow_le.trans_eq (mul_comm _ _))
        _ = (1 + η k) ^ μ * (Φ (r k) / (r k) ^ μ) := by
            field_simp [hpow_rk_pos.ne', hpow_1η_pos.ne']
    exact hdiv_le.trans_lt (mul_lt_mul_of_pos_left (hru k) hpow_1η_pos)
  have hK₀_lt : ∀ k : ℕ, (1 + η k) ^ μ * (τ.toReal + δk k) < τ.toReal + ε := fun k ↦ by
    have h1 : (1 + η k) ^ μ * (τ.toReal + δk k) ≤ (1 + η k) ^ μ * (τ.toReal + ε / 2) :=
      mul_le_mul_of_nonneg_left (add_le_add_right (hδk_le k) _)
        (Real.rpow_nonneg (by linarith [hη_pos k]) μ)
    have h2 : (1 + η k) ^ μ * (τ.toReal + ε / 2) < τ.toReal + ε := by
      simpa [η, Nat.cast_add] using hK₀ (k + K₀) (by omega)
    exact h1.trans_lt h2
  refine ⟨E, hsub, hnotfin, ?_, ?_⟩
  · intro x hxE
    obtain ⟨k, hxk⟩ := Set.mem_iUnion.mp hxE
    have hx_pos : 0 < x := zero_lt_one.trans (hsub hxE)
    exact (div_lt_iff₀ (Real.rpow_pos_of_pos hx_pos μ)).mp
      ((hblock_lt k x hxk).trans (hK₀_lt k))
  · refine tendsto_inf_principal_of_liminf_ofReal hτ hfin ?_ ?_
    · filter_upwards [eventually_ge_atTop (1 : ℝ)] with x hx
      exact div_nonneg (hnn x hx) (Real.rpow_nonneg (by linarith) μ)
    · intro γ hγ
      have hη_lim : Tendsto (fun k : ℕ ↦ (1 + η k) ^ μ) atTop (𝓝 1) :=
        (hpow_lim.comp (tendsto_add_atTop_nat K₀)).congr fun k ↦ by simp [η, Nat.cast_add]
      have hbound_lim : Tendsto (fun k : ℕ ↦ (1 + η k) ^ μ * (τ.toReal + δk k))
          atTop (𝓝 τ.toReal) := by
        simpa using hη_lim.mul (tendsto_const_nhds.add hδk_lim)
      obtain ⟨N, hN⟩ := eventually_atTop.mp
        (hbound_lim.eventually (Iio_mem_nhds (by linarith : τ.toReal < τ.toReal + γ)))
      rw [Filter.eventually_inf_principal]
      filter_upwards [eventually_ge_atTop (r N)] with x hNx hxE
      obtain ⟨k, hkN, hxk⟩ := htail N x hxE hNx
      exact (hblock_lt k x hxk).trans (hN k hkN)

end Real

/-! ### Classical Radial-Set Specializations and Exponential Sharpness Witness -/

namespace Complex

private lemma eventually_exp_one_le_maxMod {f : ℂ → ℂ} (hf : Differentiable ℂ f)
    (hpos : 0 < ValueDistribution.lowerOrder f) (hfin : ValueDistribution.lowerOrder f < ⊤) :
    ∀ᶠ r : ℝ in atTop, Real.exp 1 ≤ maxMod f r := by
  have hpos_m : 0 < maxModLowerOrder f := by rwa [maxModLowerOrder_eq_lowerOrder hf]
  have hfin_m : maxModLowerOrder f < ⊤ := by rwa [maxModLowerOrder_eq_lowerOrder hf]
  have hμ_pos : 0 < (maxModLowerOrder f).toReal := ENNReal.toReal_pos hpos_m.ne' hfin_m.ne
  have hrpow : Tendsto (fun r : ℝ ↦ r ^ ((maxModLowerOrder f).toReal -
      (maxModLowerOrder f).toReal / 2)) atTop atTop :=
    tendsto_rpow_atTop (by linarith)
  filter_upwards [eventually_exp_rpow_le_maxMod hpos_m hfin_m (half_pos hμ_pos),
    hrpow.eventually (eventually_ge_atTop (1 : ℝ))] with r hr_le hr1
  exact (Real.exp_le_exp.mpr hr1).trans hr_le

/-- **Hu--Zheng lower-order radial set**: for an entire function `f : ℂ → ℂ` of finite lower order,
there exists `E ⊆ Set.Ioi 1` of infinite logarithmic measure such that
`maxMod f r < Real.exp (r ^ ((ValueDistribution.lowerOrder f).toReal + ε))` on `E` and
`Real.posLog (Real.posLog (maxMod f r)) / Real.log r → (ValueDistribution.lowerOrder f).toReal`
along `E`. -/
theorem exists_not_hasFiniteLogMeasure_maxMod_lt_exp
    {f : ℂ → ℂ} (hf : Differentiable ℂ f) (hfin : ValueDistribution.lowerOrder f < ⊤)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ E : Set ℝ, E ⊆ Set.Ioi 1 ∧ ¬ MeasureTheory.HasFiniteLogMeasure E ∧
      (∀ r ∈ E, maxMod f r < Real.exp (r ^ ((ValueDistribution.lowerOrder f).toReal + ε))) ∧
      Filter.Tendsto (fun r : ℝ ↦ Real.posLog (Real.posLog (maxMod f r)) / Real.log r)
        (Filter.atTop ⊓ Filter.principal E) (𝓝 (ValueDistribution.lowerOrder f).toReal) := by
  have hmono : MonotoneOn (fun r ↦ Real.posLog (maxMod f r)) (Set.Ici 1) :=
    fun r₁ hr₁ r₂ hr₂ h₁₂ ↦ Real.posLog_le_posLog (by linarith [maxMod_nonneg f r₁])
      (maxMod_monoOn hf (zero_le_one.trans (Set.mem_Ici.mp hr₁))
        (zero_le_one.trans (Set.mem_Ici.mp hr₂)) h₁₂)
  have hμ : ValueDistribution.lowerOrder f =
      liminf (fun r : ℝ ↦ ENNReal.ofReal (Real.posLog (Real.posLog (maxMod f r)) / Real.log r))
        atTop := by
    rw [← maxModLowerOrder_eq_lowerOrder hf, maxModLowerOrder_def f]
  obtain ⟨E, hsub, hnotfin, hlt, hlim⟩ :=
    Real.exists_not_hasFiniteLogMeasure_of_liminf_posLog_div_log_lt_top
      hmono (fun _ _ ↦ Real.posLog_nonneg) hμ hfin hε
  refine ⟨E, hsub, hnotfin, fun r hr ↦ ?_, hlim⟩
  have hr_pos : 0 < r := zero_lt_one.trans (hsub hr)
  have hpow_pos : 0 < r ^ ((ValueDistribution.lowerOrder f).toReal + ε) :=
    Real.rpow_pos_of_pos hr_pos _
  rcases le_or_gt (maxMod f r) 1 with hle | hgt
  · exact hle.trans_lt (Real.one_lt_exp_iff.mpr hpow_pos)
  · have hpl := hlt r hr
    rw [Real.posLog_eq_log (hgt.le.trans (le_abs_self _))] at hpl
    rw [← Real.exp_log (zero_lt_one.trans hgt)]
    exact Real.exp_lt_exp.mpr hpl

/-- **Hu--Zheng lower-order radial set (iterated `Real.log` limit)**: when
`0 < ValueDistribution.lowerOrder f < ⊤`, the limit along `E` in
`Complex.exists_not_hasFiniteLogMeasure_maxMod_lt_exp` holds with
`Real.log (Real.log (maxMod f r))`. -/
theorem exists_not_hasFiniteLogMeasure_maxMod_lt_exp_log
    {f : ℂ → ℂ} (hf : Differentiable ℂ f) (hpos : 0 < ValueDistribution.lowerOrder f)
    (hfin : ValueDistribution.lowerOrder f < ⊤) {ε : ℝ} (hε : 0 < ε) :
    ∃ E : Set ℝ, E ⊆ Set.Ioi 1 ∧ ¬ MeasureTheory.HasFiniteLogMeasure E ∧
      (∀ r ∈ E, maxMod f r < Real.exp (r ^ ((ValueDistribution.lowerOrder f).toReal + ε))) ∧
      Filter.Tendsto (fun r : ℝ ↦ Real.log (Real.log (maxMod f r)) / Real.log r)
        (Filter.atTop ⊓ Filter.principal E) (𝓝 (ValueDistribution.lowerOrder f).toReal) := by
  obtain ⟨E, hsub, hnotfin, hlt, hlim⟩ :=
    exists_not_hasFiniteLogMeasure_maxMod_lt_exp hf hfin hε
  refine ⟨E, hsub, hnotfin, hlt, hlim.congr' ?_⟩
  filter_upwards [(eventually_exp_one_le_maxMod hf hpos hfin).filter_mono inf_le_left] with r hr
  have h1 : 1 ≤ maxMod f r := (Real.one_le_exp zero_le_one).trans hr
  have hlog1 : 1 ≤ Real.log (maxMod f r) := by
    simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos 1) hr
  rw [Real.posLog_eq_log (h1.trans (le_abs_self _)),
    Real.posLog_eq_log (hlog1.trans (le_abs_self _))]

/-- **Wu--Zheng lower-type radial set**: for an entire function `f : ℂ → ℂ` with
`0 < ValueDistribution.lowerOrder f < ⊤` and `maxModLowerType f < ⊤`, there exists `E ⊆ Set.Ioi 1`
of infinite logarithmic measure such that
`maxMod f r < Real.exp (((maxModLowerType f).toReal + ε) * r ^ ρ)` (where
`ρ = (ValueDistribution.lowerOrder f).toReal`) on `E` and
`Real.log (maxMod f r) / r ^ (ValueDistribution.lowerOrder f).toReal → (maxModLowerType f).toReal`
along `E`. -/
theorem exists_not_hasFiniteLogMeasure_maxMod_lt_exp_type
    {f : ℂ → ℂ} (hf : Differentiable ℂ f) (hpos : 0 < ValueDistribution.lowerOrder f)
    (hfin : ValueDistribution.lowerOrder f < ⊤) (htau : maxModLowerType f < ⊤)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ E : Set ℝ, E ⊆ Set.Ioi 1 ∧ ¬ MeasureTheory.HasFiniteLogMeasure E ∧
      (∀ r ∈ E, maxMod f r <
        Real.exp (((maxModLowerType f).toReal + ε) *
          r ^ (ValueDistribution.lowerOrder f).toReal)) ∧
      Filter.Tendsto
        (fun r : ℝ ↦ Real.log (maxMod f r) / r ^ (ValueDistribution.lowerOrder f).toReal)
        (Filter.atTop ⊓ Filter.principal E) (𝓝 (maxModLowerType f).toReal) := by
  have hmono : MonotoneOn (fun r ↦ Real.posLog (maxMod f r)) (Set.Ici 1) :=
    fun r₁ hr₁ r₂ hr₂ h₁₂ ↦ Real.posLog_le_posLog (by linarith [maxMod_nonneg f r₁])
      (maxMod_monoOn hf (zero_le_one.trans (Set.mem_Ici.mp hr₁))
        (zero_le_one.trans (Set.mem_Ici.mp hr₂)) h₁₂)
  have hμ : 0 < (ValueDistribution.lowerOrder f).toReal := ENNReal.toReal_pos hpos.ne' hfin.ne
  have hτ : maxModLowerType f = liminf (fun r : ℝ ↦ ENNReal.ofReal
      (Real.posLog (maxMod f r) / r ^ (ValueDistribution.lowerOrder f).toReal)) atTop := by
    rw [maxModLowerType_eq_of_pos_of_lt_top
        (maxModLowerOrder_eq_lowerOrder hf ▸ hpos) (maxModLowerOrder_eq_lowerOrder hf ▸ hfin),
      maxModLowerOrder_eq_lowerOrder hf]
  obtain ⟨E, hsub, hnotfin, hlt, hlim⟩ :=
    Real.exists_not_hasFiniteLogMeasure_of_liminf_div_rpow_lt_top
      hmono (fun _ _ ↦ Real.posLog_nonneg) hμ hτ htau hε
  refine ⟨E, hsub, hnotfin, fun r hr ↦ ?_, ?_⟩
  · have hr_pos : 0 < r := zero_lt_one.trans (hsub hr)
    have hbound_pos : 0 < ((maxModLowerType f).toReal + ε) *
        r ^ (ValueDistribution.lowerOrder f).toReal :=
      mul_pos (add_pos_of_nonneg_of_pos ENNReal.toReal_nonneg hε) (Real.rpow_pos_of_pos hr_pos _)
    rcases le_or_gt (maxMod f r) 1 with hle | hgt
    · exact hle.trans_lt (Real.one_lt_exp_iff.mpr hbound_pos)
    · have hpl := hlt r hr
      rw [Real.posLog_eq_log (hgt.le.trans (le_abs_self _))] at hpl
      rw [← Real.exp_log (zero_lt_one.trans hgt)]
      exact Real.exp_lt_exp.mpr hpl
  · refine hlim.congr' ?_
    filter_upwards [(eventually_exp_one_le_maxMod hf hpos hfin).filter_mono inf_le_left] with r hr
    have h1 : 1 ≤ maxMod f r := (Real.one_le_exp zero_le_one).trans hr
    rw [Real.posLog_eq_log (h1.trans (le_abs_self _))]

/-- The complex exponential `Complex.exp` has maximum-modulus lower order `1`. -/
@[simp]
theorem maxModLowerOrder_cexp : maxModLowerOrder Complex.exp = 1 := by
  simpa using maxModLowerOrder_cexp_mul_pow (a := 1) one_ne_zero (k := 1) le_rfl

/-- The complex exponential `Complex.exp` has maximum-modulus lower type `1`. -/
@[simp]
theorem maxModLowerType_cexp : maxModLowerType Complex.exp = 1 := by
  simpa using maxModLowerType_cexp_mul_pow (a := 1) one_ne_zero (k := 1) le_rfl

/-- Along `Filter.atTop`, `Real.log (maxMod Complex.exp r) / Real.log r → ⊤`. -/
theorem tendsto_log_maxMod_cexp_div_log_atTop :
    Filter.Tendsto (fun r : ℝ ↦ Real.log (maxMod Complex.exp r) / Real.log r)
      Filter.atTop Filter.atTop := by
  have hlog_div : Tendsto (fun r : ℝ ↦ Real.log r / r) atTop (𝓝 0) := by
    simpa [Real.rpow_one] using (isLittleO_log_rpow_atTop zero_lt_one).tendsto_div_nhds_zero
  have hlog_nhdsGT : Tendsto (fun r : ℝ ↦ Real.log r / r) atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨hlog_div, (eventually_gt_atTop (1 : ℝ)).mono fun r hr ↦
      div_pos (Real.log_pos hr) (zero_lt_one.trans hr)⟩
  have hinv : Tendsto (fun r : ℝ ↦ (Real.log r / r)⁻¹) atTop atTop :=
    tendsto_inv_nhdsGT_zero.comp hlog_nhdsGT
  refine hinv.congr' ((eventually_gt_atTop (1 : ℝ)).mono fun r hr1 ↦ ?_)
  have hmax : maxMod Complex.exp r = Real.exp r := by
    simpa using maxMod_cexp_mul_pow (1 : ℂ) (k := 1) le_rfl (zero_lt_one.trans hr1).le
  dsimp only
  rw [hmax, Real.log_exp, inv_div]

/-- Sharpness of the `r ^ μ(f)` normalization in the lower-type radial limit: there exists no
unbounded-above set `E : Set ℝ` along which
`Real.log (maxMod Complex.exp r) / Real.log r → (maxModLowerType Complex.exp).toReal`. -/
theorem not_exists_unbounded_tendsto_log_maxMod_cexp_div_log_eq :
    ¬ ∃ E : Set ℝ, (∀ R : ℝ, ∃ r ∈ E, R < r) ∧
      Filter.Tendsto (fun r : ℝ ↦ Real.log (maxMod Complex.exp r) / Real.log r)
        (Filter.atTop ⊓ Filter.principal E) (𝓝 (maxModLowerType Complex.exp).toReal) := by
  rintro ⟨E, hE_unb, hlim⟩
  set c : ℝ := (maxModLowerType Complex.exp).toReal
  obtain ⟨R₁, hR₁⟩ := eventually_atTop.mp
    (tendsto_log_maxMod_cexp_div_log_atTop.eventually (eventually_ge_atTop (c + 1)))
  have hmem : {r : ℝ | Real.log (maxMod Complex.exp r) / Real.log r < c + 1} ∈
      Filter.atTop ⊓ Filter.principal E :=
    hlim.eventually (Iio_mem_nhds (by linarith : c < c + 1))
  rw [Filter.mem_inf_principal] at hmem
  obtain ⟨R₂, hR₂⟩ := eventually_atTop.mp hmem
  obtain ⟨r, hrE, hRr⟩ := hE_unb (max R₁ R₂)
  have hr1 : c + 1 ≤ Real.log (maxMod Complex.exp r) / Real.log r :=
    hR₁ r ((le_max_left R₁ R₂).trans hRr.le)
  have hr2 : Real.log (maxMod Complex.exp r) / Real.log r < c + 1 :=
    hR₂ r ((le_max_right R₁ R₂).trans hRr.le) hrE
  linarith

end Complex

namespace ValueDistribution

/-- **Zheng--Tu lower-order radial set**: for a meromorphic function `f : ℂ → ℂ` of finite lower
order, there exists `E ⊆ Set.Ioi 1` of infinite logarithmic measure such that
`characteristic f ⊤ r < r ^ ((lowerOrder f).toReal + ε)` on `E` and
`Real.posLog (characteristic f ⊤ r) / Real.log r → (lowerOrder f).toReal` along `E`. -/
theorem exists_not_hasFiniteLogMeasure_characteristic_lt_rpow
    {f : ℂ → ℂ} (hf : Meromorphic f) (hfin : lowerOrder f < ⊤) {ε : ℝ} (hε : 0 < ε) :
    ∃ E : Set ℝ, E ⊆ Set.Ioi 1 ∧ ¬ MeasureTheory.HasFiniteLogMeasure E ∧
      (∀ r ∈ E, characteristic f ⊤ r < r ^ ((lowerOrder f).toReal + ε)) ∧
      Filter.Tendsto (fun r : ℝ ↦ Real.posLog (characteristic f ⊤ r) / Real.log r)
        (Filter.atTop ⊓ Filter.principal E) (𝓝 (lowerOrder f).toReal) :=
  Real.exists_not_hasFiniteLogMeasure_of_liminf_posLog_div_log_lt_top
    ((characteristic_monotoneOn hf).mono fun _ hr ↦ zero_lt_one.trans_le hr)
    (fun _ hr ↦ characteristic_nonneg hr) (lowerOrder_def f) hfin hε

/-- **Luo--Zheng lower-type radial set**: for a meromorphic function `f : ℂ → ℂ` with
`0 < lowerOrder f < ⊤` and `lowerType f < ⊤`, there exists `E ⊆ Set.Ioi 1` of infinite logarithmic
measure such that
`characteristic f ⊤ r < ((lowerType f).toReal + ε) * r ^ (lowerOrder f).toReal` on `E` and
`characteristic f ⊤ r / r ^ (lowerOrder f).toReal → (lowerType f).toReal` along `E`. -/
theorem exists_not_hasFiniteLogMeasure_characteristic_lt_type_mul
    {f : ℂ → ℂ} (hf : Meromorphic f) (hpos : 0 < lowerOrder f) (hfin : lowerOrder f < ⊤)
    (htau : lowerType f < ⊤) {ε : ℝ} (hε : 0 < ε) :
    ∃ E : Set ℝ, E ⊆ Set.Ioi 1 ∧ ¬ MeasureTheory.HasFiniteLogMeasure E ∧
      (∀ r ∈ E, characteristic f ⊤ r < ((lowerType f).toReal + ε) * r ^ (lowerOrder f).toReal) ∧
      Filter.Tendsto (fun r : ℝ ↦ characteristic f ⊤ r / r ^ (lowerOrder f).toReal)
        (Filter.atTop ⊓ Filter.principal E) (𝓝 (lowerType f).toReal) :=
  Real.exists_not_hasFiniteLogMeasure_of_liminf_div_rpow_lt_top
    ((characteristic_monotoneOn hf).mono fun _ hr ↦ zero_lt_one.trans_le hr)
    (fun _ hr ↦ characteristic_nonneg hr) (ENNReal.toReal_pos hpos.ne' hfin.ne)
    (lowerType_eq_of_pos_of_lt_top hpos hfin) htau hε

end ValueDistribution
