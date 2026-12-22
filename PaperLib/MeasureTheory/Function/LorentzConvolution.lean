module

public import PaperLib.MeasureTheory.Function.CalderonNormability
public import TauCeti.Analysis.Convolution.Young

import PaperLib.MeasureTheory.Function.Basic
import TauCeti.Analysis.SpecialFunctions.Pow.Integral

/-!
# O'Neil's Rearrangement and Lorentz Convolution Inequalities

Calderón maximal normability across the full quasi-Banach secondary exponent range `0 < q ≤ ∞`,
O'Neil's pointwise maximal-rearrangement convolution inequality on invariant measurable abelian
groups, O'Neil's convolution inequality in `L^{p,q}` Lorentz spaces (for both Lebesgue-integral
convolution `⋆ₗ[μ]` and Bochner convolution `⋆[L, μ]`) including the `L^{q,∞} ⋆ L¹ → L^{q,∞}`
endpoint, and explicit positive and quantitative sharpness witnesses on `(ℝ, volume)` showing that
O'Neil's `3 r` bound on `f**` fails on the `f*`-Lorentz functional `eLorentzNorm`.

## Main declarations

* `MeasureTheory.eMaximalLorentzNorm_le_const_mul_eLorentzNorm_of_lt_one`,
  `MeasureTheory.exists_eMaximalLorentzNorm_le_const_mul_eLorentzNorm`.
* `MeasureTheory.maximalRearrangement_lconvolution_le`.
* `MeasureTheory.exists_eLorentzNorm_lconvolution_le`,
  `MeasureTheory.eLorentzNorm_lconvolution_top_right_le`.
* `MeasureTheory.exists_eLorentzNorm_convolution_le`,
  `MeasureTheory.eLorentzNorm_convolution_top_right_le`,
  `MeasureTheory.memLorentz_convolution_of_memLorentz`,
  `MeasureTheory.memLorentz_convolution_top_right_of_memLp_one`.
* `MeasureTheory.unitTruncPower`, `MeasureTheory.unitTruncPower_def`,
  `MeasureTheory.memLorentz_indicator_convolution_witness`,
  `MeasureTheory.exists_three_mul_r_lt_eLorentzNorm_lconvolution`,
  `MeasureTheory.exists_three_mul_r_lt_eLorentzNorm_convolution`.

## References

* Ana Čolović, Xinyu Gao, *Boundedness of Bilinear Bessel Potentials*, arXiv:2603.15962 (2026)
  (source licensed under CC BY 4.0).
-/

public noncomputable section

open Filter Set Topology
open scoped ENNReal

namespace MeasureTheory

section Helpers

private lemma tsum_rpow_le_tsum_of_le_one (a : ℕ → ℝ≥0∞) {r : ℝ} (hr0 : 0 < r) (hr1 : r ≤ 1) :
    (∑' k : ℕ, a k) ^ r ≤ ∑' k : ℕ, a k ^ r := by
  have hfin : ∀ N : ℕ, (∑ k ∈ Finset.range N, a k) ^ r ≤ ∑ k ∈ Finset.range N, a k ^ r := fun N ↦ by
    induction N with
    | zero => simp [hr0]
    | succ n ih =>
      rw [Finset.sum_range_succ, Finset.sum_range_succ]
      exact (ENNReal.rpow_add_le_add_rpow _ _ hr0.le hr1).trans (add_le_add ih le_rfl)
  have hsum : ∑' k : ℕ, a k ≤ (∑' k : ℕ, a k ^ r) ^ (1 / r) := by
    rw [ENNReal.tsum_eq_iSup_nat]
    exact iSup_le fun N ↦ by
      have h1 := (hfin N).trans (sum_le_tsum (Finset.range N))
      rwa [one_div, ENNReal.le_rpow_inv_iff hr0]
  simpa [one_div, ← ENNReal.rpow_mul, inv_mul_cancel₀ hr0.ne'] using
    ENNReal.rpow_le_rpow hsum hr0.le

private lemma lintegral_tsum_rpow_le_of_one_le {ν : Measure ℝ} {ψ : ℕ → ℝ → ℝ≥0∞}
    (hψ : ∀ k, Measurable (ψ k)) {s : ℝ} (hs : 1 ≤ s) :
    (∫⁻ t, (∑' k : ℕ, ψ k t) ^ s ∂ν) ^ (1 / s) ≤
      ∑' k : ℕ, (∫⁻ t, ψ k t ^ s ∂ν) ^ (1 / s) := by
  have hs0 : 0 < s := zero_lt_one.trans_le hs
  have hfin : ∀ N : ℕ, (∫⁻ t, (∑ k ∈ Finset.range N, ψ k t) ^ s ∂ν) ^ (1 / s) ≤
      ∑ k ∈ Finset.range N, (∫⁻ t, ψ k t ^ s ∂ν) ^ (1 / s) := fun N ↦ by
    induction N with
    | zero => simp [hs0]
    | succ n ih =>
      have heq : ∀ t, ∑ k ∈ Finset.range (n + 1), ψ k t =
          (∑ k ∈ Finset.range n, ψ k t) + ψ n t := fun t ↦ Finset.sum_range_succ _ n
      simp_rw [heq, Finset.sum_range_succ]
      exact (ENNReal.lintegral_Lp_add_le
        (Finset.measurable_sum _ fun k _ ↦ hψ k).aemeasurable (hψ n).aemeasurable hs).trans
        (add_le_add ih le_rfl)
  have hle_pow : ∀ N : ℕ, ∫⁻ t, (∑ k ∈ Finset.range N, ψ k t) ^ s ∂ν ≤
      (∑' k : ℕ, (∫⁻ t, ψ k t ^ s ∂ν) ^ (1 / s)) ^ s := fun N ↦ by
    have hN := (hfin N).trans (sum_le_tsum (Finset.range N))
    rw [one_div, ENNReal.rpow_inv_le_iff hs0] at hN; simpa [one_div] using hN
  have hsup : (fun t ↦ (∑' k : ℕ, ψ k t) ^ s) =
      fun t ↦ ⨆ N : ℕ, (∑ k ∈ Finset.range N, ψ k t) ^ s := by
    ext t; rw [ENNReal.tsum_eq_iSup_nat, ENNReal.iSup_rpow_of_pos hs0]
  rw [one_div, ENNReal.rpow_inv_le_iff hs0, hsup,
    lintegral_iSup (fun N ↦ (Finset.measurable_sum _ fun k _ ↦ hψ k).pow_const s)
      fun m n hmn t ↦ ENNReal.rpow_le_rpow (Finset.sum_le_sum_of_subset (Finset.range_mono hmn))
        hs0.le]
  simpa [one_div] using iSup_le hle_pow

private lemma pairwise_disjoint_dyadic_down {t : ℝ} (ht : 0 < t) :
    Pairwise (Function.onFun Disjoint fun k : ℕ ↦
      Ioc ((2⁻¹ : ℝ) ^ (k + 1) * t) ((2⁻¹ : ℝ) ^ k * t)) := by
  have hhalf : ∀ {j k : ℕ}, j < k →
      Disjoint (Ioc ((2⁻¹ : ℝ) ^ (j + 1) * t) ((2⁻¹ : ℝ) ^ j * t))
        (Ioc ((2⁻¹ : ℝ) ^ (k + 1) * t) ((2⁻¹ : ℝ) ^ k * t)) := fun {j k} hjk ↦
    Set.disjoint_left.2 fun s hsj hsk ↦ by
      have hpow : (2⁻¹ : ℝ) ^ k ≤ (2⁻¹ : ℝ) ^ (j + 1) :=
        pow_le_pow_of_le_one (by positivity) (by norm_num) hjk
      exact not_lt_of_ge (hsk.2.trans (mul_le_mul_of_nonneg_right hpow ht.le)) hsj.1
  intro j k hjk; rcases hjk.lt_or_gt with h | h; exacts [hhalf h, (hhalf h).symm]

private lemma iUnion_dyadic_down {t : ℝ} (ht : 0 < t) :
    (⋃ k : ℕ, Ioc ((2⁻¹ : ℝ) ^ (k + 1) * t) ((2⁻¹ : ℝ) ^ k * t)) = Ioc 0 t := by
  ext s; simp only [mem_iUnion, mem_Ioc]; constructor
  · rintro ⟨k, hsk1, hsk2⟩
    exact ⟨lt_of_le_of_lt (by positivity) hsk1,
      hsk2.trans (mul_le_of_le_one_left ht.le (pow_le_one₀ (by positivity) (by norm_num)))⟩
  · rintro ⟨hs0, hst⟩
    have htend : Tendsto (fun n : ℕ ↦ (2⁻¹ : ℝ) ^ n * t) atTop (𝓝 (0 * t)) :=
      (tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) (by norm_num)).mul_const t
    rw [zero_mul] at htend
    obtain ⟨n, hn⟩ := ((tendsto_order.1 htend).2 s hs0).exists
    classical
    have hex : ∃ m : ℕ, (2⁻¹ : ℝ) ^ m * t < s := ⟨n, hn⟩
    have hm : (2⁻¹ : ℝ) ^ Nat.find hex * t < s := Nat.find_spec hex
    have hm0 : Nat.find hex ≠ 0 := by
      intro h0; have hm' := hm; rw [h0, pow_zero, one_mul] at hm'; exact hm'.not_ge hst
    obtain ⟨k, hk_eq⟩ := Nat.exists_eq_succ_of_ne_zero hm0
    have hk : ¬ (2⁻¹ : ℝ) ^ k * t < s :=
      Nat.find_min hex (by rw [hk_eq]; exact Nat.lt_succ_self k)
    rw [hk_eq] at hm; exact ⟨k, hm, not_lt.1 hk⟩

private lemma pairwise_disjoint_dyadic_up {t : ℝ} (ht : 0 < t) :
    Pairwise (Function.onFun Disjoint fun k : ℕ ↦
      Ioc ((2 : ℝ) ^ k * t) ((2 : ℝ) ^ (k + 1) * t)) := by
  have hhalf : ∀ {j k : ℕ}, j < k →
      Disjoint (Ioc ((2 : ℝ) ^ j * t) ((2 : ℝ) ^ (j + 1) * t))
        (Ioc ((2 : ℝ) ^ k * t) ((2 : ℝ) ^ (k + 1) * t)) := fun {j k} hjk ↦
    Set.disjoint_left.2 fun s hsj hsk ↦ not_lt_of_ge (hsj.2.trans
      (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ one_le_two hjk) ht.le)) hsk.1
  intro j k hjk; rcases hjk.lt_or_gt with h | h; exacts [hhalf h, (hhalf h).symm]

private lemma iUnion_dyadic_up {t : ℝ} (ht : 0 < t) :
    (⋃ k : ℕ, Ioc ((2 : ℝ) ^ k * t) ((2 : ℝ) ^ (k + 1) * t)) = Ioi t := by
  ext u; simp only [mem_iUnion, mem_Ioc, mem_Ioi]; constructor
  · rintro ⟨k, huk1, _⟩
    exact lt_of_le_of_lt (le_mul_of_one_le_left ht.le (one_le_pow₀ (by norm_num))) huk1
  · intro htu
    obtain ⟨n, hn⟩ := (tendsto_atTop.1
      ((tendsto_pow_atTop_atTop_of_one_lt one_lt_two).atTop_mul_const ht) u).exists
    classical
    have hex : ∃ m : ℕ, u ≤ (2 : ℝ) ^ m * t := ⟨n, hn⟩
    have hm : u ≤ (2 : ℝ) ^ Nat.find hex * t := Nat.find_spec hex
    have hm0 : Nat.find hex ≠ 0 := by
      intro h0; have hm' := hm; rw [h0, pow_zero, one_mul] at hm'; exact htu.not_ge hm'
    obtain ⟨k, hk_eq⟩ := Nat.exists_eq_succ_of_ne_zero hm0
    have hk : ¬ u ≤ (2 : ℝ) ^ k * t :=
      Nat.find_min hex (by rw [hk_eq]; exact Nat.lt_succ_self k)
    rw [hk_eq] at hm; exact ⟨k, lt_of_not_ge hk, hm⟩

end Helpers

section CalderonNormabilityFull

variable {α : Type*} [MeasurableSpace α]

/-- **Calderón maximal normability for `0 < q ≤ 1`.** For `1 < p ≤ ∞`, `0 < q ≤ 1`, and every
function `f : α → E` into a space with an extended norm (without measurability or `σ`-finiteness
assumptions), `eMaximalLorentzNorm f p q μ ≤ C(p, q) * eLorentzNorm f p q μ` where
`C(p, q) = (2 ^ ((1 - (p⁻¹).toReal) * q.toReal) - 1) ^ (-(q⁻¹).toReal)`. -/
theorem eMaximalLorentzNorm_le_const_mul_eLorentzNorm_of_lt_one {E : Type*} [ENorm E]
    {p q : ℝ≥0∞} (hp1 : 1 < p) (hq0 : q ≠ 0) (hq1 : q ≤ 1) (f : α → E) (μ : Measure α) :
    eMaximalLorentzNorm f p q μ ≤
      ENNReal.ofReal ((2 ^ ((1 - (p⁻¹).toReal) * q.toReal) - 1) ^ (-(q⁻¹).toReal)) *
        eLorentzNorm f p q μ := by
  have hp0 : p ≠ 0 := (zero_lt_one.trans hp1).ne'
  have hqtop : q ≠ ∞ := ne_top_of_le_ne_top ENNReal.one_ne_top hq1
  have hq_pos : 0 < q.toReal := ENNReal.toReal_pos hq0 hqtop
  have hq_le : q.toReal ≤ 1 := ENNReal.toReal_one ▸ ENNReal.toReal_mono ENNReal.one_ne_top hq1
  have hqinv_nonneg : 0 ≤ (q⁻¹).toReal := ENNReal.toReal_nonneg
  have hpinv_lt : (p⁻¹).toReal < 1 := by
    rw [← ENNReal.toReal_one]
    exact (ENNReal.toReal_lt_toReal (ENNReal.inv_ne_top.2 hp0) ENNReal.one_ne_top).2
      (ENNReal.inv_lt_one.2 hp1)
  have hθ : 0 < (1 - (p⁻¹).toReal) * q.toReal := mul_pos (sub_pos.2 hpinv_lt) hq_pos
  set θ : ℝ := (1 - (p⁻¹).toReal) * q.toReal
  set fstar : ℝ → ℝ≥0∞ := μ.decreasingRearrangement (‖f ·‖ₑ)
  have hfstar_meas : Measurable fstar := μ.measurable_decreasingRearrangement _
  have hdyadic : ∀ t : ℝ, 0 < t → μ.maximalRearrangement (‖f ·‖ₑ) t ≤
      ∑' k : ℕ, ENNReal.ofReal ((2⁻¹ : ℝ) ^ (k + 1)) * fstar ((2⁻¹ : ℝ) ^ (k + 1) * t) := by
    intro t ht; rw [μ.maximalRearrangement_of_pos _ ht]
    have hint_le : ∫⁻ s in Ioc 0 t, fstar s ≤ ∑' k : ℕ,
        ENNReal.ofReal ((2⁻¹ : ℝ) ^ (k + 1) * t) * fstar ((2⁻¹ : ℝ) ^ (k + 1) * t) := by
      rw [← iUnion_dyadic_down ht,
        lintegral_iUnion (fun _ ↦ measurableSet_Ioc) (pairwise_disjoint_dyadic_down ht)]
      refine tsum_le_tsum fun k ↦ (setLIntegral_mono' measurableSet_Ioc fun s hs ↦
        μ.antitone_decreasingRearrangement _ hs.1.le).trans_eq ?_
      rw [setLIntegral_const, Real.volume_Ioc, mul_comm]; congr 2; ring
    refine (mul_le_mul_right hint_le _).trans_eq ?_
    rw [← ENNReal.tsum_mul_left]
    refine tsum_congr fun k ↦ ?_
    rw [← mul_assoc, ← ENNReal.ofReal_inv_of_pos ht,
      ← ENNReal.ofReal_mul (inv_nonneg.2 ht.le), inv_mul_eq_div, mul_div_cancel_right₀ _ ht.ne']
  have hpoint : ∀ t : ℝ, 0 < t →
      (ENNReal.ofReal t ^ (p⁻¹).toReal * μ.maximalRearrangement (‖f ·‖ₑ) t) ^ q.toReal ≤
        ∑' k : ℕ, ENNReal.ofReal (2 ^ (-θ)) ^ (k + 1) *
          (ENNReal.ofReal ((2⁻¹ : ℝ) ^ (k + 1) * t) ^ (p⁻¹).toReal *
            fstar ((2⁻¹ : ℝ) ^ (k + 1) * t)) ^ q.toReal := by
    intro t ht
    have hmul_le : ENNReal.ofReal t ^ (p⁻¹).toReal * μ.maximalRearrangement (‖f ·‖ₑ) t ≤
        ∑' k : ℕ, ENNReal.ofReal ((2⁻¹ : ℝ) ^ (k + 1) * (2⁻¹ : ℝ) ^ (-(p⁻¹).toReal * (k + 1))) *
          (ENNReal.ofReal ((2⁻¹ : ℝ) ^ (k + 1) * t) ^ (p⁻¹).toReal *
            fstar ((2⁻¹ : ℝ) ^ (k + 1) * t)) := by
      refine (mul_le_mul_right (hdyadic t ht) _).trans_eq ?_
      rw [← ENNReal.tsum_mul_left]; refine tsum_congr fun k ↦ ?_
      set c : ℝ := (2⁻¹ : ℝ) ^ (k + 1)
      have hc : 0 < c := by positivity
      have hscale : ENNReal.ofReal t ^ (p⁻¹).toReal * ENNReal.ofReal c =
          ENNReal.ofReal (c * (2⁻¹ : ℝ) ^ (-(p⁻¹).toReal * (k + 1))) *
            ENNReal.ofReal (c * t) ^ (p⁻¹).toReal := by
        rw [ENNReal.ofReal_rpow_of_pos ht, ENNReal.ofReal_rpow_of_pos (mul_pos hc ht),
          ← ENNReal.ofReal_mul (Real.rpow_nonneg ht.le _), ← ENNReal.ofReal_mul (by positivity)]
        congr 1
        have hcpow : c ^ (p⁻¹).toReal * (2⁻¹ : ℝ) ^ (-(p⁻¹).toReal * (k + 1)) = 1 := by
          dsimp [c]
          rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity), ← Real.rpow_add (by positivity)]
          simp [mul_comm]
        calc t ^ (p⁻¹).toReal * c
            = c * ((c ^ (p⁻¹).toReal * (2⁻¹ : ℝ) ^ (-(p⁻¹).toReal * (k + 1))) *
                t ^ (p⁻¹).toReal) := by rw [hcpow, one_mul, mul_comm]
          _ = c * (2⁻¹ : ℝ) ^ (-(p⁻¹).toReal * (k + 1)) * (c * t) ^ (p⁻¹).toReal := by
              rw [Real.mul_rpow hc.le ht.le]; ring
      rw [← mul_assoc, hscale, mul_assoc]
    refine (ENNReal.rpow_le_rpow hmul_le hq_pos.le).trans ?_
    refine (tsum_rpow_le_tsum_of_le_one _ hq_pos hq_le).trans_eq (tsum_congr fun k ↦ ?_)
    rw [ENNReal.mul_rpow_of_nonneg _ _ hq_pos.le]; congr 1
    have hc_eq : ((2⁻¹ : ℝ) ^ (k + 1) * (2⁻¹ : ℝ) ^ (-(p⁻¹).toReal * (k + 1))) ^ q.toReal =
        (2 ^ (-θ)) ^ (k + 1) := by
      have h1 : (2⁻¹ : ℝ) ^ (k + 1) = (2 : ℝ) ^ (-((k + 1 : ℕ) : ℝ)) := by
        rw [inv_pow, ← Real.rpow_natCast, Real.rpow_neg two_pos.le]
      have h2 : (2⁻¹ : ℝ) ^ (-(p⁻¹).toReal * (k + 1)) =
          (2 : ℝ) ^ ((p⁻¹).toReal * ((k + 1 : ℕ) : ℝ)) := by
        rw [Real.inv_rpow two_pos.le, ← Real.rpow_neg two_pos.le, neg_mul, neg_neg]
        push_cast; ring_nf
      rw [h1, h2, ← Real.rpow_add two_pos, ← Real.rpow_mul two_pos.le, ← Real.rpow_natCast,
        ← Real.rpow_mul two_pos.le]
      congr 1; dsimp [θ]; push_cast; ring
    rw [ENNReal.ofReal_rpow_of_pos (by positivity), hc_eq,
      ENNReal.ofReal_pow (Real.rpow_nonneg two_pos.le _)]
  rw [eMaximalLorentzNorm_eq_lintegral_rpow f hp0 hq0 hqtop μ,
    eLorentzNorm_eq_lintegral_rpow f hp0 hq0 hqtop μ]
  set F : ℝ → ℝ≥0∞ := fun s ↦ (ENNReal.ofReal s ^ (p⁻¹).toReal * fstar s) ^ q.toReal
  have hF_meas : Measurable F :=
    ((ENNReal.measurable_ofReal.pow_const _).mul hfstar_meas).pow_const _
  have hint_le : ∫⁻ t in Ioi (0 : ℝ),
      (ENNReal.ofReal t ^ (p⁻¹).toReal * μ.maximalRearrangement (‖f ·‖ₑ) t) ^ q.toReal *
        (ENNReal.ofReal t)⁻¹ ≤
      ENNReal.ofReal ((2 ^ θ - 1)⁻¹) * ∫⁻ s in Ioi (0 : ℝ), F s * (ENNReal.ofReal s)⁻¹ := by
    have hterm_meas : ∀ k : ℕ, Measurable fun t : ℝ ↦ ENNReal.ofReal (2 ^ (-θ)) ^ (k + 1) *
        (F ((2⁻¹ : ℝ) ^ (k + 1) * t) * (ENNReal.ofReal t)⁻¹) := fun k ↦
      measurable_const.mul
        ((hF_meas.comp (measurable_id.const_mul _)).mul ENNReal.measurable_ofReal.fun_inv)
    have hsum_le : ∫⁻ t in Ioi (0 : ℝ),
        (ENNReal.ofReal t ^ (p⁻¹).toReal * μ.maximalRearrangement (‖f ·‖ₑ) t) ^ q.toReal *
          (ENNReal.ofReal t)⁻¹ ≤
        ∫⁻ t in Ioi (0 : ℝ), ∑' k : ℕ, ENNReal.ofReal (2 ^ (-θ)) ^ (k + 1) *
          (F ((2⁻¹ : ℝ) ^ (k + 1) * t) * (ENNReal.ofReal t)⁻¹) :=
      setLIntegral_mono' measurableSet_Ioi fun t ht ↦
        (mul_le_mul' (hpoint t ht) le_rfl).trans_eq
          (by rw [← ENNReal.tsum_mul_right]; exact tsum_congr fun k ↦ mul_assoc _ _ _)
    refine hsum_le.trans_eq ?_
    rw [lintegral_tsum fun k ↦ (hterm_meas k).aemeasurable]
    have hterm_eq : ∀ k : ℕ, ∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal (2 ^ (-θ)) ^ (k + 1) *
          (F ((2⁻¹ : ℝ) ^ (k + 1) * t) * (ENNReal.ofReal t)⁻¹) =
        ENNReal.ofReal (2 ^ (-θ)) ^ (k + 1) * ∫⁻ s in Ioi (0 : ℝ), F s * (ENNReal.ofReal s)⁻¹ :=
      fun k ↦ by
        have h1 : ∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal (2 ^ (-θ)) ^ (k + 1) *
              (F ((2⁻¹ : ℝ) ^ (k + 1) * t) * (ENNReal.ofReal t)⁻¹) =
            ENNReal.ofReal (2 ^ (-θ)) ^ (k + 1) *
              ∫⁻ t in Ioi (0 : ℝ), F ((2⁻¹ : ℝ) ^ (k + 1) * t) * (ENNReal.ofReal t)⁻¹ :=
          lintegral_const_mul'' (μ := volume.restrict (Ioi (0 : ℝ)))
            (ENNReal.ofReal (2 ^ (-θ)) ^ (k + 1))
            ((hF_meas.comp (measurable_id.const_mul ((2⁻¹ : ℝ) ^ (k + 1)))).mul
              ENNReal.measurable_ofReal.fun_inv).aemeasurable
        rw [h1, setLIntegral_Ioi_comp_mul_left_mul_inv F (by positivity)]
    simp_rw [hterm_eq, ENNReal.tsum_mul_right, ENNReal.tsum_geometric_add_one]
    congr 1
    have h2lt : (2 : ℝ) ^ (-θ) < 1 :=
      Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (neg_lt_zero.2 hθ)
    rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_sub _ (Real.rpow_nonneg two_pos.le _),
      ← ENNReal.ofReal_inv_of_pos (sub_pos.2 h2lt),
      ← ENNReal.ofReal_mul (Real.rpow_nonneg two_pos.le _)]
    congr 1; rw [Real.rpow_neg two_pos.le, ← mul_inv, inv_inj]
    have hne : (2 : ℝ) ^ θ ≠ 0 := (Real.rpow_pos_of_pos two_pos _).ne'
    calc (2 : ℝ) ^ θ * (1 - ((2 : ℝ) ^ θ)⁻¹)
        = (2 : ℝ) ^ θ - (2 : ℝ) ^ θ * ((2 : ℝ) ^ θ)⁻¹ := by ring
      _ = (2 : ℝ) ^ θ - 1 := by rw [mul_inv_cancel₀ hne]
  have h2θ : 0 < (2 : ℝ) ^ θ - 1 := sub_pos.2 (Real.one_lt_rpow one_lt_two hθ)
  refine (ENNReal.rpow_le_rpow hint_le hqinv_nonneg).trans_eq ?_
  rw [ENNReal.mul_rpow_of_nonneg _ _ hqinv_nonneg, ENNReal.ofReal_rpow_of_pos (inv_pos.2 h2θ),
    Real.inv_rpow h2θ.le, ← Real.rpow_neg h2θ.le]

/-- **Unified Calderón maximal normability (`1 < p ≤ ∞`, `0 < q ≤ ∞`).** There exists a finite
constant `C : ℝ≥0∞` (depending only on `p` and `q`) such that
`eMaximalLorentzNorm f p q μ ≤ C * eLorentzNorm f p q μ` for all functions `f : α → E`. -/
theorem exists_eMaximalLorentzNorm_le_const_mul_eLorentzNorm {E : Type*} [ENorm E]
    {p q : ℝ≥0∞} (hp1 : 1 < p) (hq0 : q ≠ 0) (μ : Measure α) :
    ∃ C : ℝ≥0∞, C ≠ ∞ ∧ ∀ f : α → E, eMaximalLorentzNorm f p q μ ≤ C * eLorentzNorm f p q μ := by
  rcases le_or_gt 1 q with hq1 | hq1
  · refine ⟨if p = ∞ then 1 else ENNReal.ofReal (p.toReal / (p.toReal - 1)), ?_,
      fun f ↦ eMaximalLorentzNorm_le_const_mul_eLorentzNorm hp1 hq1 f μ⟩
    split_ifs <;> simp
  · refine ⟨ENNReal.ofReal ((2 ^ ((1 - (p⁻¹).toReal) * q.toReal) - 1) ^ (-(q⁻¹).toReal)),
      ENNReal.ofReal_ne_top,
      fun f ↦ eMaximalLorentzNorm_le_const_mul_eLorentzNorm_of_lt_one hp1 hq0 hq1.le f μ⟩

end CalderonNormabilityFull

section ONeilRearrangement

private lemma decreasingRearrangement_min_const {α : Type*} [MeasurableSpace α] (μ : Measure α)
    (f : α → ℝ≥0∞) (a : ℝ≥0∞) (s : ℝ) :
    μ.decreasingRearrangement (fun y ↦ min (f y) a) s = min (μ.decreasingRearrangement f s) a := by
  refine eq_of_forall_lt_iff fun c ↦ ?_
  rw [μ.lt_decreasingRearrangement_iff, lt_min_iff, μ.lt_decreasingRearrangement_iff]
  by_cases hca : c < a
  · have hset : {y | c < min (f y) a} = {y | c < f y} := by ext y; simp [lt_min_iff, hca]
    rw [hset, and_iff_left hca]
  · have hset : {y | c < min (f y) a} = ∅ := by ext y; simp [lt_min_iff, hca]
    rw [hset, measure_empty]; simp [hca]

/-- **O'Neil's rearrangement convolution inequality.** On an additive commutative group `G`
equipped with a left-invariant, negation-invariant, `s`-finite measure `μ`, the maximal
rearrangement of the Lebesgue convolution `f ⋆ₗ[μ] g` at any `t > 0` satisfies
`μ.maximalRearrangement (f ⋆ₗ[μ] g) t ≤`
`ENNReal.ofReal t * f**(t) * g**(t) + ∫⁻ u in Ioi t, f*(u) * g*(u)`. -/
theorem maximalRearrangement_lconvolution_le {G : Type*} [AddCommGroup G] [MeasurableSpace G]
    [MeasurableAdd₂ G] [MeasurableNeg G] {μ : Measure G} [SFinite μ]
    [μ.IsAddLeftInvariant] [μ.IsNegInvariant] {f g : G → ℝ≥0∞}
    (hf : AEMeasurable f μ) (hg : AEMeasurable g μ) {t : ℝ} (ht : 0 < t) :
    μ.maximalRearrangement (f ⋆ₗ[μ] g) t ≤
      ENNReal.ofReal t * μ.maximalRearrangement f t * μ.maximalRearrangement g t +
        ∫⁻ u in Ioi t, μ.decreasingRearrangement f u * μ.decreasingRearrangement g u := by
  set a : ℝ≥0∞ := μ.decreasingRearrangement f t
  set b : ℝ≥0∞ := μ.decreasingRearrangement g t
  set f₁ : G → ℝ≥0∞ := fun y ↦ min (f y) a
  set f₂ : G → ℝ≥0∞ := fun y ↦ f y - a
  set g₁ : G → ℝ≥0∞ := fun y ↦ min (g y) b
  set g₂ : G → ℝ≥0∞ := fun y ↦ g y - b
  have hf₁ : AEMeasurable f₁ μ := hf.min aemeasurable_const
  have hf₂ : AEMeasurable f₂ μ := hf.sub_const a
  have hg₁ : AEMeasurable g₁ μ := hg.min aemeasurable_const
  have hg₂ : AEMeasurable g₂ μ := hg.sub_const b
  have hsub_meas : ∀ {u : G → ℝ≥0∞} (hu : AEMeasurable u μ) (x : G),
      AEMeasurable (fun y ↦ u (-y + x)) μ := fun hu x ↦ by
    simp_rw [neg_add_eq_sub]
    exact hu.comp_quasiMeasurePreserving
      (Measure.measurePreserving_sub_left μ x).quasiMeasurePreserving
  have hsplit_fg : f ⋆ₗ[μ] g = (f₁ ⋆ₗ[μ] g₁ + f₁ ⋆ₗ[μ] g₂) + (f₂ ⋆ₗ[μ] g₁ + f₂ ⋆ₗ[μ] g₂) := by
    ext x; simp only [Pi.add_apply, lconvolution_def]
    have hsplit_id : ∀ u c : ℝ≥0∞, u = min u c + (u - c) := fun u c ↦ by
      rcases le_total u c with h | h
      · rw [min_eq_left h, tsub_eq_zero_of_le h, add_zero]
      · rw [min_eq_right h, add_tsub_cancel_of_le h]
    have hm11 : AEMeasurable (fun y ↦ f₁ y * g₁ (-y + x)) μ := hf₁.mul (hsub_meas hg₁ x)
    have hm12 : AEMeasurable (fun y ↦ f₁ y * g₂ (-y + x)) μ := hf₁.mul (hsub_meas hg₂ x)
    have hm21 : AEMeasurable (fun y ↦ f₂ y * g₁ (-y + x)) μ := hf₂.mul (hsub_meas hg₁ x)
    have hm22 : AEMeasurable (fun y ↦ f₂ y * g₂ (-y + x)) μ := hf₂.mul (hsub_meas hg₂ x)
    have hpt : (fun y ↦ f y * g (-y + x)) =
        (fun y ↦ f₁ y * g₁ (-y + x) + f₁ y * g₂ (-y + x)) +
          (fun y ↦ f₂ y * g₁ (-y + x) + f₂ y * g₂ (-y + x)) := by
      ext y; simp only [Pi.add_apply]
      calc f y * g (-y + x)
          = (f₁ y + f₂ y) * (g₁ (-y + x) + g₂ (-y + x)) := by
            congr 1 <;> exact hsplit_id _ _
        _ = _ := by ring
    have hsplit1 : ∫⁻ y, ((fun y ↦ f₁ y * g₁ (-y + x) + f₁ y * g₂ (-y + x)) +
          fun y ↦ f₂ y * g₁ (-y + x) + f₂ y * g₂ (-y + x)) y ∂μ =
        ∫⁻ y, (f₁ y * g₁ (-y + x) + f₁ y * g₂ (-y + x)) ∂μ +
          ∫⁻ y, (f₂ y * g₁ (-y + x) + f₂ y * g₂ (-y + x)) ∂μ :=
      lintegral_add_left' (hm11.add hm12) _
    have hsplit2 : ∫⁻ y, (f₁ y * g₁ (-y + x) + f₁ y * g₂ (-y + x)) ∂μ =
        ∫⁻ y, f₁ y * g₁ (-y + x) ∂μ + ∫⁻ y, f₁ y * g₂ (-y + x) ∂μ :=
      lintegral_add_left' hm11 _
    have hsplit3 : ∫⁻ y, (f₂ y * g₁ (-y + x) + f₂ y * g₂ (-y + x)) ∂μ =
        ∫⁻ y, f₂ y * g₁ (-y + x) ∂μ + ∫⁻ y, f₂ y * g₂ (-y + x) ∂μ :=
      lintegral_add_left' hm21 _
    rw [hpt, hsplit1, hsplit2, hsplit3]
  have h11 : μ.maximalRearrangement (f₁ ⋆ₗ[μ] g₁) t ≤
      ENNReal.ofReal t * a * b +
        ∫⁻ u in Ioi t, μ.decreasingRearrangement f u * μ.decreasingRearrangement g u := by
    refine (μ.maximalRearrangement_le_essSup _ t).trans
      (essSup_le_of_ae_le _ (ae_of_all _ fun x ↦ ?_))
    have hg₁x_eq : μ.decreasingRearrangement (fun y ↦ g₁ (-y + x)) =
        μ.decreasingRearrangement g₁ := by
      have hmp : MeasurePreserving (fun y ↦ -y + x) μ μ := by
        simpa [neg_add_eq_sub] using Measure.measurePreserving_sub_left μ x
      exact (hmp.equimeasurable_comp hg₁).decreasingRearrangement_eq
    calc (f₁ ⋆ₗ[μ] g₁) x
        ≤ ∫⁻ s in Ioi 0, μ.decreasingRearrangement f₁ s *
            μ.decreasingRearrangement (fun y ↦ g₁ (-y + x)) s :=
          lintegral_mul_le_lintegral_decreasingRearrangement_mul hf₁ (hsub_meas hg₁ x)
      _ = (∫⁻ u in Ioc 0 t, μ.decreasingRearrangement f₁ u * μ.decreasingRearrangement g₁ u) +
            ∫⁻ u in Ioi t, μ.decreasingRearrangement f₁ u * μ.decreasingRearrangement g₁ u := by
          simp_rw [hg₁x_eq]
          rw [← Ioc_union_Ioi_eq_Ioi ht.le,
            lintegral_union measurableSet_Ioi (Ioc_disjoint_Ioi le_rfl)]
      _ = ENNReal.ofReal t * a * b +
            ∫⁻ u in Ioi t, μ.decreasingRearrangement f u * μ.decreasingRearrangement g u := by
          congr 1
          · have hconst : ∫⁻ u in Ioc 0 t,
                μ.decreasingRearrangement f₁ u * μ.decreasingRearrangement g₁ u =
                ∫⁻ _ in Ioc 0 t, a * b :=
              setLIntegral_congr_fun measurableSet_Ioc fun u hu ↦ by
                rw [decreasingRearrangement_min_const, decreasingRearrangement_min_const,
                  min_eq_right (μ.antitone_decreasingRearrangement f hu.2),
                  min_eq_right (μ.antitone_decreasingRearrangement g hu.2)]
            rw [hconst, setLIntegral_const, Real.volume_Ioc, sub_zero, mul_comm, mul_assoc]
          · exact setLIntegral_congr_fun measurableSet_Ioi fun u (hu : t < u) ↦ by
              rw [decreasingRearrangement_min_const, decreasingRearrangement_min_const,
                min_eq_left (μ.antitone_decreasingRearrangement f hu.le),
                min_eq_left (μ.antitone_decreasingRearrangement g hu.le)]
  have h12 : μ.maximalRearrangement (f₁ ⋆ₗ[μ] g₂) t ≤ a * ∫⁻ z, g₂ z ∂μ :=
    (μ.maximalRearrangement_le_essSup _ t).trans (essSup_le_of_ae_le _ (ae_of_all _ fun x ↦
      (lintegral_mono fun y ↦ mul_le_mul' (min_le_right _ _) le_rfl).trans_eq
        (by rw [lintegral_const_mul'' a (hsub_meas hg₂ x)]; simp_rw [neg_add_eq_sub,
          lintegral_sub_left_eq_self g₂ x])))
  have h21 : μ.maximalRearrangement (f₂ ⋆ₗ[μ] g₁) t ≤ b * ∫⁻ y, f₂ y ∂μ :=
    (μ.maximalRearrangement_le_essSup _ t).trans (essSup_le_of_ae_le _ (ae_of_all _ fun x ↦
      (lintegral_mono fun y ↦ mul_le_mul' le_rfl (min_le_right _ _)).trans_eq
        (by rw [lintegral_mul_const'' b hf₂, mul_comm])))
  have h22 : μ.maximalRearrangement (f₂ ⋆ₗ[μ] g₂) t ≤
      (ENNReal.ofReal t)⁻¹ * (∫⁻ y, f₂ y ∂μ) * (∫⁻ z, g₂ z ∂μ) := by
    rw [μ.maximalRearrangement_of_pos _ ht]
    have hprod_meas : AEMeasurable (Function.uncurry fun x y ↦ f₂ y * g₂ (-y + x))
        (μ.prod μ) := by
      simp_rw [neg_add_eq_sub]
      exact hf₂.comp_snd.mul (hg₂.comp_quasiMeasurePreserving (quasiMeasurePreserving_sub μ μ))
    have hsub : ∫⁻ s in Ioc 0 t, μ.decreasingRearrangement (f₂ ⋆ₗ[μ] g₂) s ≤
        (∫⁻ y, f₂ y ∂μ) * (∫⁻ z, g₂ z ∂μ) := by
      refine (lintegral_mono_set Ioc_subset_Ioi_self).trans_eq ?_
      rw [μ.lintegral_decreasingRearrangement (aemeasurable_lconvolution hf₂ hg₂)]
      calc ∫⁻ x, (f₂ ⋆ₗ[μ] g₂) x ∂μ
          = ∫⁻ y, ∫⁻ x, f₂ y * g₂ (-y + x) ∂μ ∂μ := lintegral_lintegral_swap hprod_meas
        _ = ∫⁻ y, f₂ y * ∫⁻ z, g₂ z ∂μ ∂μ := lintegral_congr fun y ↦ by
            have hmy : AEMeasurable (fun x ↦ g₂ (-y + x)) μ := hg₂.comp_quasiMeasurePreserving
              (measurePreserving_add_left μ (-y)).quasiMeasurePreserving
            have hadd : ∫⁻ x, g₂ (-y + x) ∂μ = ∫⁻ z, g₂ z ∂μ := by
              simpa only [add_comm (-y)] using lintegral_add_left_eq_self g₂ (-y)
            rw [lintegral_const_mul'' (f₂ y) hmy, hadd]
        _ = (∫⁻ y, f₂ y ∂μ) * (∫⁻ z, g₂ z ∂μ) := lintegral_mul_const'' _ hf₂
    exact (mul_le_mul_right hsub _).trans_eq (mul_assoc _ _ _).symm
  have hsubadd : μ.maximalRearrangement (f ⋆ₗ[μ] g) t ≤
      ((μ.maximalRearrangement (f₁ ⋆ₗ[μ] g₁) t + μ.maximalRearrangement (f₁ ⋆ₗ[μ] g₂) t) +
        (μ.maximalRearrangement (f₂ ⋆ₗ[μ] g₁) t + μ.maximalRearrangement (f₂ ⋆ₗ[μ] g₂) t)) := by
    rw [hsplit_fg]
    refine (μ.maximalRearrangement_add_le
      ((aemeasurable_lconvolution hf₁ hg₁).add (aemeasurable_lconvolution hf₁ hg₂))
      ((aemeasurable_lconvolution hf₂ hg₁).add (aemeasurable_lconvolution hf₂ hg₂)) t).trans ?_
    exact add_le_add
      (μ.maximalRearrangement_add_le
        (aemeasurable_lconvolution hf₁ hg₁) (aemeasurable_lconvolution hf₁ hg₂) t)
      (μ.maximalRearrangement_add_le
        (aemeasurable_lconvolution hf₂ hg₁) (aemeasurable_lconvolution hf₂ hg₂) t)
  set T : ℝ≥0∞ := ENNReal.ofReal t
  set If : ℝ≥0∞ := ∫⁻ y, f₂ y ∂μ
  set Ig : ℝ≥0∞ := ∫⁻ z, g₂ z ∂μ
  have hT_inv : T⁻¹ * T = 1 :=
    ENNReal.inv_mul_cancel (ENNReal.ofReal_pos.2 ht).ne' ENNReal.ofReal_ne_top
  have hf_id : If + T * a = T * μ.maximalRearrangement f t := by
    rw [μ.ofReal_mul_maximalRearrangement f t,
      ← μ.integratedDecreasingRearrangement_apply f t,
      μ.integratedDecreasingRearrangement_eq_lintegral_sub hf t]
  have hg_id : Ig + T * b = T * μ.maximalRearrangement g t := by
    rw [μ.ofReal_mul_maximalRearrangement g t,
      ← μ.integratedDecreasingRearrangement_apply g t,
      μ.integratedDecreasingRearrangement_eq_lintegral_sub hg t]
  have hcomb := hsubadd.trans (add_le_add (add_le_add h11 h12) (add_le_add h21 h22))
  refine hcomb.trans_eq ?_
  have hp1 : T * a * b + a * Ig = a * (Ig + T * b) := by ring
  have hp2 : b * If + T⁻¹ * If * Ig = T⁻¹ * If * (Ig + T * b) := by
    rw [mul_add, mul_comm T⁻¹ If, mul_assoc If T⁻¹ (T * b), ← mul_assoc T⁻¹ T b,
      hT_inv, one_mul]; ring
  calc ((T * a * b + ∫⁻ u in Ioi t, μ.decreasingRearrangement f u * μ.decreasingRearrangement g u) +
          a * Ig) + (b * If + T⁻¹ * If * Ig)
      = (a * (Ig + T * b) + T⁻¹ * If * (Ig + T * b)) +
          ∫⁻ u in Ioi t, μ.decreasingRearrangement f u * μ.decreasingRearrangement g u := by
        rw [← hp1, ← hp2]; ring
    _ = (If + T * a) * μ.maximalRearrangement g t +
          ∫⁻ u in Ioi t, μ.decreasingRearrangement f u * μ.decreasingRearrangement g u := by
        rw [hg_id]; congr 1
        rw [mul_comm T⁻¹ If, mul_assoc If T⁻¹ (T * μ.maximalRearrangement g t),
          ← mul_assoc T⁻¹ T (μ.maximalRearrangement g t), hT_inv, one_mul]; ring
    _ = T * μ.maximalRearrangement f t * μ.maximalRearrangement g t +
          ∫⁻ u in Ioi t, μ.decreasingRearrangement f u * μ.decreasingRearrangement g u := by
        rw [hf_id, mul_assoc]

end ONeilRearrangement

section ONeilLorentzConvolution

private lemma eMaximalLorentzNorm_lconvolution_pointwise_le {G : Type*} [AddCommGroup G]
    [MeasurableSpace G] [MeasurableAdd₂ G] [MeasurableNeg G] {μ : Measure G} [SFinite μ]
    [μ.IsAddLeftInvariant] [μ.IsNegInvariant] {p q r : ℝ≥0∞}
    (hp1 : 1 < p) (hq1 : 1 < q) (hr1 : 1 < r)
    (hpqr : p⁻¹ + q⁻¹ = r⁻¹ + 1) {f g : G → ℝ≥0∞} (hf : AEMeasurable f μ)
    (hg : AEMeasurable g μ) {t : ℝ} (ht : 0 < t) :
    ENNReal.ofReal t ^ (r⁻¹).toReal * μ.maximalRearrangement (f ⋆ₗ[μ] g) t ≤
      2 * ∑' k : ℕ, ENNReal.ofReal (2 ^ (-(r⁻¹).toReal)) ^ k *
        ((ENNReal.ofReal ((2 : ℝ) ^ k * t) ^ (p⁻¹).toReal *
            μ.maximalRearrangement f ((2 : ℝ) ^ k * t)) *
          (ENNReal.ofReal ((2 : ℝ) ^ k * t) ^ (q⁻¹).toReal *
            μ.maximalRearrangement g ((2 : ℝ) ^ k * t))) := by
  have hp0 : p ≠ 0 := (zero_lt_one.trans hp1).ne'
  have hq0 : q ≠ 0 := (zero_lt_one.trans hq1).ne'
  have hr0 : r ≠ 0 := (zero_lt_one.trans hr1).ne'
  have hpqr_real : (p⁻¹).toReal + (q⁻¹).toReal = (r⁻¹).toReal + 1 := by
    have h := congrArg ENNReal.toReal hpqr
    rwa [ENNReal.toReal_add (ENNReal.inv_ne_top.2 hp0) (ENNReal.inv_ne_top.2 hq0),
      ENNReal.toReal_add (ENNReal.inv_ne_top.2 hr0) ENNReal.one_ne_top, ENNReal.toReal_one] at h
  set F : ℝ → ℝ≥0∞ := fun u ↦ ENNReal.ofReal u ^ (p⁻¹).toReal * μ.maximalRearrangement f u
  set Gf : ℝ → ℝ≥0∞ := fun u ↦ ENNReal.ofReal u ^ (q⁻¹).toReal * μ.maximalRearrangement g u
  set Φ : ℝ → ℝ≥0∞ := fun u ↦ F u * Gf u
  set w : ℝ≥0∞ := ENNReal.ofReal (2 ^ (-(r⁻¹).toReal))
  have htail_le : ∫⁻ u in Ioi t, μ.decreasingRearrangement f u * μ.decreasingRearrangement g u ≤
      ∑' k : ℕ, ENNReal.ofReal ((2 : ℝ) ^ k * t) * μ.maximalRearrangement f ((2 : ℝ) ^ k * t) *
        μ.maximalRearrangement g ((2 : ℝ) ^ k * t) := by
    calc ∫⁻ u in Ioi t, μ.decreasingRearrangement f u * μ.decreasingRearrangement g u
        ≤ ∫⁻ u in Ioi t, μ.maximalRearrangement f u * μ.maximalRearrangement g u :=
          setLIntegral_mono' measurableSet_Ioi fun u _ ↦ mul_le_mul'
            (μ.decreasingRearrangement_le_maximalRearrangement f u)
            (μ.decreasingRearrangement_le_maximalRearrangement g u)
      _ = ∑' k : ℕ, ∫⁻ u in Ioc ((2 : ℝ) ^ k * t) ((2 : ℝ) ^ (k + 1) * t),
            μ.maximalRearrangement f u * μ.maximalRearrangement g u := by
          rw [← iUnion_dyadic_up ht,
            lintegral_iUnion (fun _ ↦ measurableSet_Ioc) (pairwise_disjoint_dyadic_up ht)]
      _ ≤ ∑' k : ℕ, ENNReal.ofReal ((2 : ℝ) ^ k * t) * μ.maximalRearrangement f ((2 : ℝ) ^ k * t) *
            μ.maximalRearrangement g ((2 : ℝ) ^ k * t) := by
          refine tsum_le_tsum fun k ↦ (setLIntegral_mono' measurableSet_Ioc fun u hu ↦ mul_le_mul'
            (μ.antitone_maximalRearrangement f hu.1.le)
            (μ.antitone_maximalRearrangement g hu.1.le)).trans_eq ?_
          rw [setLIntegral_const, Real.volume_Ioc, mul_comm, mul_assoc]; congr 2; ring
  have hhead_eq : ENNReal.ofReal t ^ (r⁻¹).toReal *
      (ENNReal.ofReal t * μ.maximalRearrangement f t * μ.maximalRearrangement g t) = Φ t := by
    have ht0 : ENNReal.ofReal t ≠ 0 := (ENNReal.ofReal_pos.2 ht).ne'
    have hpow : ENNReal.ofReal t ^ (r⁻¹).toReal * ENNReal.ofReal t =
        ENNReal.ofReal t ^ (p⁻¹).toReal * ENNReal.ofReal t ^ (q⁻¹).toReal := by
      calc ENNReal.ofReal t ^ (r⁻¹).toReal * ENNReal.ofReal t
          = ENNReal.ofReal t ^ (r⁻¹).toReal * ENNReal.ofReal t ^ (1 : ℝ) := by rw [ENNReal.rpow_one]
        _ = ENNReal.ofReal t ^ ((r⁻¹).toReal + 1) :=
            (ENNReal.rpow_add _ _ ht0 ENNReal.ofReal_ne_top).symm
        _ = ENNReal.ofReal t ^ ((p⁻¹).toReal + (q⁻¹).toReal) := by rw [hpqr_real]
        _ = ENNReal.ofReal t ^ (p⁻¹).toReal * ENNReal.ofReal t ^ (q⁻¹).toReal :=
            ENNReal.rpow_add _ _ ht0 ENNReal.ofReal_ne_top
    dsimp [Φ, F, Gf]
    calc ENNReal.ofReal t ^ (r⁻¹).toReal *
            (ENNReal.ofReal t * μ.maximalRearrangement f t * μ.maximalRearrangement g t)
        = (ENNReal.ofReal t ^ (r⁻¹).toReal * ENNReal.ofReal t) *
            μ.maximalRearrangement f t * μ.maximalRearrangement g t := by ring
      _ = _ := by rw [hpow]; ring
  have htail_scale : ENNReal.ofReal t ^ (r⁻¹).toReal *
      ∑' k : ℕ, ENNReal.ofReal ((2 : ℝ) ^ k * t) * μ.maximalRearrangement f ((2 : ℝ) ^ k * t) *
        μ.maximalRearrangement g ((2 : ℝ) ^ k * t) =
      ∑' k : ℕ, w ^ k * Φ ((2 : ℝ) ^ k * t) := by
    rw [← ENNReal.tsum_mul_left]; refine tsum_congr fun k ↦ ?_
    set u : ℝ := (2 : ℝ) ^ k * t
    have hu : 0 < u := by positivity
    have hpow_u : ENNReal.ofReal t ^ (r⁻¹).toReal * ENNReal.ofReal u =
        w ^ k * (ENNReal.ofReal u ^ (p⁻¹).toReal * ENNReal.ofReal u ^ (q⁻¹).toReal) := by
      rw [ENNReal.ofReal_rpow_of_pos ht, ENNReal.ofReal_rpow_of_pos hu,
        ENNReal.ofReal_rpow_of_pos hu, ← ENNReal.ofReal_pow (Real.rpow_nonneg two_pos.le _),
        ← ENNReal.ofReal_mul (Real.rpow_nonneg ht.le _),
        ← ENNReal.ofReal_mul (Real.rpow_nonneg hu.le _),
        ← ENNReal.ofReal_mul (pow_nonneg (Real.rpow_nonneg two_pos.le _) _)]
      congr 1
      have hreal_pow : u ^ (p⁻¹).toReal * u ^ (q⁻¹).toReal = u ^ ((r⁻¹).toReal + 1) := by
        rw [← Real.rpow_add hu, hpqr_real]
      have h2k : ((2 : ℝ) ^ (-(r⁻¹).toReal)) ^ k * ((2 : ℝ) ^ k) ^ (r⁻¹).toReal = 1 := by
        rw [← Real.rpow_natCast ((2 : ℝ) ^ (-(r⁻¹).toReal)) k, ← Real.rpow_mul two_pos.le,
          ← Real.rpow_natCast (2 : ℝ) k, ← Real.rpow_mul two_pos.le, ← Real.rpow_add two_pos,
          neg_mul, mul_comm (k : ℝ), neg_add_cancel, Real.rpow_zero]
      calc t ^ (r⁻¹).toReal * u
          = ((2 : ℝ) ^ (-(r⁻¹).toReal)) ^ k * (((2 : ℝ) ^ k) ^ (r⁻¹).toReal * t ^ (r⁻¹).toReal) *
              u := by rw [← mul_assoc (((2 : ℝ) ^ (-(r⁻¹).toReal)) ^ k), h2k, one_mul]
        _ = ((2 : ℝ) ^ (-(r⁻¹).toReal)) ^ k * (u ^ (r⁻¹).toReal * u) := by
            rw [← Real.mul_rpow (by positivity) ht.le]; ring
        _ = ((2 : ℝ) ^ (-(r⁻¹).toReal)) ^ k * u ^ ((r⁻¹).toReal + 1) := by
            congr 1; conv_lhs => rhs; rw [← Real.rpow_one u]
            rw [← Real.rpow_add hu]
        _ = _ := by rw [hreal_pow]
    dsimp [Φ, F, Gf]
    calc ENNReal.ofReal t ^ (r⁻¹).toReal *
            (ENNReal.ofReal u * μ.maximalRearrangement f u * μ.maximalRearrangement g u)
        = (ENNReal.ofReal t ^ (r⁻¹).toReal * ENNReal.ofReal u) *
            μ.maximalRearrangement f u * μ.maximalRearrangement g u := by ring
      _ = _ := by rw [hpow_u]; ring
  have hle_sum : ENNReal.ofReal t ^ (r⁻¹).toReal * μ.maximalRearrangement (f ⋆ₗ[μ] g) t ≤
      Φ t + ∑' k : ℕ, w ^ k * Φ ((2 : ℝ) ^ k * t) := by
    calc ENNReal.ofReal t ^ (r⁻¹).toReal * μ.maximalRearrangement (f ⋆ₗ[μ] g) t
        ≤ ENNReal.ofReal t ^ (r⁻¹).toReal *
            (ENNReal.ofReal t * μ.maximalRearrangement f t * μ.maximalRearrangement g t +
              ∫⁻ u in Ioi t, μ.decreasingRearrangement f u * μ.decreasingRearrangement g u) :=
          mul_le_mul' le_rfl (maximalRearrangement_lconvolution_le hf hg ht)
      _ ≤ Φ t + ∑' k : ℕ, w ^ k * Φ ((2 : ℝ) ^ k * t) := by
          rw [mul_add, hhead_eq, ← htail_scale]
          exact add_le_add le_rfl (mul_le_mul' le_rfl htail_le)
  have h0_le : Φ t ≤ ∑' k : ℕ, w ^ k * Φ ((2 : ℝ) ^ k * t) := by
    simpa [pow_zero, one_mul] using le_tsum (fun k : ℕ ↦ w ^ k * Φ ((2 : ℝ) ^ k * t)) 0
  exact hle_sum.trans ((add_le_add h0_le le_rfl).trans_eq (two_mul _).symm)

private lemma eMaximalLorentzNorm_mul_le_of_inv_eq {α : Type*} [MeasurableSpace α]
    {μ : Measure α} {p q α₁ α₂ α_out : ℝ≥0∞}
    (hp0 : p ≠ 0) (hq0 : q ≠ 0) (hα₁0 : α₁ ≠ 0) (hα₂0 : α₂ ≠ 0)
    (hα0 : α_out ≠ 0) (hαtop : α_out ≠ ∞) (hα : α_out⁻¹ = α₁⁻¹ + α₂⁻¹) (f g : α → ℝ≥0∞) :
    (∫⁻ u, ((ENNReal.ofReal u ^ (p⁻¹).toReal * μ.maximalRearrangement f u) *
        (ENNReal.ofReal u ^ (q⁻¹).toReal * μ.maximalRearrangement g u)) ^ α_out.toReal
        ∂TauCeti.multHaar) ^ (1 / α_out.toReal) ≤
      eMaximalLorentzNorm f p α₁ μ * eMaximalLorentzNorm g q α₂ μ := by
  set s : ℝ := α_out.toReal
  have hs : 0 < s := ENNReal.toReal_pos hα0 hαtop
  set F : ℝ → ℝ≥0∞ := fun u ↦ ENNReal.ofReal u ^ (p⁻¹).toReal * μ.maximalRearrangement f u
  set Gf : ℝ → ℝ≥0∞ := fun u ↦ ENNReal.ofReal u ^ (q⁻¹).toReal * μ.maximalRearrangement g u
  have hF_meas : Measurable F :=
    (ENNReal.measurable_ofReal.pow_const _).mul (μ.measurable_maximalRearrangement f)
  have hG_meas : Measurable Gf :=
    (ENNReal.measurable_ofReal.pow_const _).mul (μ.measurable_maximalRearrangement g)
  have hmul_eq : (fun u ↦ ((ENNReal.ofReal u ^ (p⁻¹).toReal * μ.maximalRearrangement f u) *
        (ENNReal.ofReal u ^ (q⁻¹).toReal * μ.maximalRearrangement g u)) ^ s) =
      fun u ↦ F u ^ s * Gf u ^ s := funext fun u ↦ ENNReal.mul_rpow_of_nonneg _ _ hs.le
  rw [hmul_eq]
  rcases eq_or_ne α₁ ∞ with rfl | hα₁top
  · have hα₂_eq : α₂ = α_out := by
      rw [ENNReal.inv_top, zero_add] at hα; exact inv_inj.1 hα.symm
    subst hα₂_eq
    rw [eMaximalLorentzNorm_top_right f hp0 μ,
      eMaximalLorentzNorm_eq_lintegral_rpow g hq0 hα0 hαtop μ]
    simp only [eNorm_eq_self]
    rw [← lintegral_multHaar_eq _ (hG_meas.pow_const _)]
    have hint : ∫⁻ u, F u ^ s * Gf u ^ s ∂TauCeti.multHaar ≤
        (⨆ u ∈ Ioi (0 : ℝ), F u) ^ s * ∫⁻ u, Gf u ^ s ∂TauCeti.multHaar := by
      rw [← lintegral_const_mul'' _ (hG_meas.pow_const _).aemeasurable]
      refine lintegral_mono_ae (TauCeti.ae_pos_multHaar.mono fun u (hu : u ∈ Ioi 0) ↦ ?_)
      exact mul_le_mul' (ENNReal.rpow_le_rpow (le_iSup₂_of_le u hu le_rfl) hs.le) le_rfl
    refine (ENNReal.rpow_le_rpow hint (one_div_nonneg.2 hs.le)).trans_eq ?_
    rw [ENNReal.mul_rpow_of_nonneg _ _ (one_div_nonneg.2 hs.le), ← ENNReal.rpow_mul,
      mul_one_div_cancel hs.ne', ENNReal.rpow_one, one_div]
    dsimp only [F, Gf, s]; rw [← ENNReal.toReal_inv α₂]
  rcases eq_or_ne α₂ ∞ with rfl | hα₂top
  · have hα₁_eq : α₁ = α_out := by
      rw [ENNReal.inv_top, add_zero] at hα; exact inv_inj.1 hα.symm
    subst hα₁_eq
    rw [eMaximalLorentzNorm_eq_lintegral_rpow f hp0 hα0 hαtop μ,
      eMaximalLorentzNorm_top_right g hq0 μ]
    simp only [eNorm_eq_self]
    rw [← lintegral_multHaar_eq _ (hF_meas.pow_const _)]
    have hint : ∫⁻ u, F u ^ s * Gf u ^ s ∂TauCeti.multHaar ≤
        (∫⁻ u, F u ^ s ∂TauCeti.multHaar) * (⨆ u ∈ Ioi (0 : ℝ), Gf u) ^ s := by
      rw [← lintegral_mul_const'' _ (hF_meas.pow_const _).aemeasurable]
      refine lintegral_mono_ae (TauCeti.ae_pos_multHaar.mono fun u (hu : u ∈ Ioi 0) ↦ ?_)
      exact mul_le_mul' le_rfl (ENNReal.rpow_le_rpow (le_iSup₂_of_le u hu le_rfl) hs.le)
    refine (ENNReal.rpow_le_rpow hint (one_div_nonneg.2 hs.le)).trans_eq ?_
    rw [ENNReal.mul_rpow_of_nonneg _ _ (one_div_nonneg.2 hs.le), ← ENNReal.rpow_mul,
      mul_one_div_cancel hs.ne', ENNReal.rpow_one, one_div]
    dsimp only [F, Gf, s]; rw [← ENNReal.toReal_inv α₁]
  · have hα₁_pos : 0 < α₁.toReal := ENNReal.toReal_pos hα₁0 hα₁top
    have hα₂_pos : 0 < α₂.toReal := ENNReal.toReal_pos hα₂0 hα₂top
    have hinv_real : s⁻¹ = α₁.toReal⁻¹ + α₂.toReal⁻¹ := by
      have h := congrArg ENNReal.toReal hα
      rwa [ENNReal.toReal_add (ENNReal.inv_ne_top.2 hα₁0) (ENNReal.inv_ne_top.2 hα₂0),
        ENNReal.toReal_inv, ENNReal.toReal_inv, ENNReal.toReal_inv] at h
    set s₁ : ℝ := α₁.toReal / s
    set s₂ : ℝ := α₂.toReal / s
    have hs_conj : s₁.HolderConjugate s₂ := by
      rw [Real.holderConjugate_iff]
      refine ⟨(one_lt_div hs).2 ((inv_lt_inv₀ hα₁_pos hs).1 (by linarith [inv_pos.2 hα₂_pos])), ?_⟩
      dsimp [s₁, s₂]; rw [inv_div, inv_div]
      calc s / α₁.toReal + s / α₂.toReal
          = s * (α₁.toReal⁻¹ + α₂.toReal⁻¹) := by simp_rw [div_eq_mul_inv]; ring
        _ = s * s⁻¹ := by rw [← hinv_real]
        _ = 1 := mul_inv_cancel₀ hs.ne'
    have hholder := ENNReal.lintegral_mul_le_Lp_mul_Lq TauCeti.multHaar hs_conj
      (hF_meas.pow_const s).aemeasurable (hG_meas.pow_const s).aemeasurable
    have hpow := ENNReal.rpow_le_rpow hholder (one_div_nonneg.2 hs.le)
    rw [Pi.mul_def] at hpow
    refine hpow.trans_eq ?_
    rw [eMaximalLorentzNorm_eq_lintegral_rpow f hp0 hα₁0 hα₁top μ,
      eMaximalLorentzNorm_eq_lintegral_rpow g hq0 hα₂0 hα₂top μ]
    simp only [eNorm_eq_self]
    rw [← lintegral_multHaar_eq _ (hF_meas.pow_const _),
      ← lintegral_multHaar_eq _ (hG_meas.pow_const _),
      ENNReal.mul_rpow_of_nonneg _ _ (one_div_nonneg.2 hs.le),
      ← ENNReal.rpow_mul, ← ENNReal.rpow_mul,
      ENNReal.toReal_inv α₁, ENNReal.toReal_inv α₂, ← one_div, ← one_div]
    simp_rw [← ENNReal.rpow_mul, show s * s₁ = α₁.toReal by dsimp [s₁]; field_simp,
      show s * s₂ = α₂.toReal by dsimp [s₂]; field_simp,
      show (1 / s₁) * (1 / s) = 1 / α₁.toReal by dsimp [s₁]; field_simp,
      show (1 / s₂) * (1 / s) = 1 / α₂.toReal by dsimp [s₂]; field_simp]

private lemma eMaximalLorentzNorm_lconvolution_le_of_inv_eq {G : Type*} [AddCommGroup G]
    [MeasurableSpace G] [MeasurableAdd₂ G] [MeasurableNeg G] {μ : Measure G} [SFinite μ]
    [μ.IsAddLeftInvariant] [μ.IsNegInvariant] {p q r α₁ α₂ α : ℝ≥0∞}
    (hp1 : 1 < p) (hq1 : 1 < q) (hr1 : 1 < r) (hrtop : r ≠ ∞)
    (hpqr : p⁻¹ + q⁻¹ = r⁻¹ + 1) (hα₁0 : α₁ ≠ 0) (hα₂0 : α₂ ≠ 0) (hα0 : α ≠ 0)
    (hα : α⁻¹ = α₁⁻¹ + α₂⁻¹) :
    ∃ C : ℝ≥0∞, C ≠ ∞ ∧ ∀ f g : G → ℝ≥0∞, AEMeasurable f μ → AEMeasurable g μ →
      eMaximalLorentzNorm (f ⋆ₗ[μ] g) r α μ ≤
        C * eMaximalLorentzNorm f p α₁ μ * eMaximalLorentzNorm g q α₂ μ := by
  have hp0 : p ≠ 0 := (zero_lt_one.trans hp1).ne'
  have hq0 : q ≠ 0 := (zero_lt_one.trans hq1).ne'
  have hr0 : r ≠ 0 := (zero_lt_one.trans hr1).ne'
  have hrinv_pos : 0 < (r⁻¹).toReal :=
    ENNReal.toReal_pos (ENNReal.inv_ne_zero.2 hrtop) (ENNReal.inv_ne_top.2 hr0)
  set w : ℝ≥0∞ := ENNReal.ofReal (2 ^ (-(r⁻¹).toReal))
  have hw_lt : w < 1 := by
    rw [← ENNReal.ofReal_one, ENNReal.ofReal_lt_ofReal_iff one_pos]
    exact Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (neg_lt_zero.2 hrinv_pos)
  have hgeom_ne_top : (1 - w)⁻¹ ≠ ∞ := ENNReal.inv_ne_top.2 (tsub_pos_of_lt hw_lt).ne'
  rcases eq_or_ne α ∞ with rfl | hαtop
  · obtain ⟨hα₁inv0, hα₂inv0⟩ := add_eq_zero.1 (by simpa using hα.symm : α₁⁻¹ + α₂⁻¹ = 0)
    have hα₁top : α₁ = ∞ := ENNReal.inv_eq_zero.1 hα₁inv0
    have hα₂top : α₂ = ∞ := ENNReal.inv_eq_zero.1 hα₂inv0
    subst hα₁top; subst hα₂top
    refine ⟨2 * (1 - w)⁻¹, ENNReal.mul_ne_top ENNReal.ofNat_ne_top hgeom_ne_top,
      fun f g hf hg ↦ ?_⟩
    rw [eMaximalLorentzNorm_top_right _ hr0 μ]; refine iSup₂_le fun t (ht : 0 < t) ↦ ?_
    have hpt := eMaximalLorentzNorm_lconvolution_pointwise_le hp1 hq1 hr1 hpqr hf hg ht
    have hM : ∀ k : ℕ,
        (ENNReal.ofReal ((2 : ℝ) ^ k * t) ^ (p⁻¹).toReal *
            μ.maximalRearrangement f ((2 : ℝ) ^ k * t)) *
          (ENNReal.ofReal ((2 : ℝ) ^ k * t) ^ (q⁻¹).toReal *
            μ.maximalRearrangement g ((2 : ℝ) ^ k * t)) ≤
          eMaximalLorentzNorm f p ∞ μ * eMaximalLorentzNorm g q ∞ μ := fun k ↦ by
      have hkt : (2 : ℝ) ^ k * t ∈ Ioi (0 : ℝ) := mul_pos (by positivity) ht
      rw [eMaximalLorentzNorm_top_right f hp0 μ, eMaximalLorentzNorm_top_right g hq0 μ]
      exact mul_le_mul' (le_iSup₂_of_le _ hkt le_rfl) (le_iSup₂_of_le _ hkt le_rfl)
    calc ENNReal.ofReal t ^ (r⁻¹).toReal * μ.maximalRearrangement (‖(f ⋆ₗ[μ] g) ·‖ₑ) t
        = ENNReal.ofReal t ^ (r⁻¹).toReal * μ.maximalRearrangement (f ⋆ₗ[μ] g) t := by
          simp only [eNorm_eq_self]
      _ ≤ 2 * ∑' k : ℕ, w ^ k *
            (eMaximalLorentzNorm f p ∞ μ * eMaximalLorentzNorm g q ∞ μ) :=
          hpt.trans (mul_le_mul' le_rfl (tsum_le_tsum fun k ↦ mul_le_mul' le_rfl (hM k)))
      _ = 2 * (1 - w)⁻¹ * eMaximalLorentzNorm f p ∞ μ * eMaximalLorentzNorm g q ∞ μ := by
          rw [ENNReal.tsum_mul_right, ENNReal.tsum_geometric]; ring
  · set s : ℝ := α.toReal
    have hs : 0 < s := ENNReal.toReal_pos hα0 hαtop
    have hdil_ha : ∀ (Φ : ℝ → ℝ≥0∞) (hΦ : Measurable Φ) (k : ℕ) (c : ℝ≥0∞),
        ∫⁻ t, c * Φ ((2 : ℝ) ^ k * t) ^ s ∂TauCeti.multHaar =
          c * ∫⁻ u, Φ u ^ s ∂TauCeti.multHaar := fun Φ hΦ k c ↦ by
      have h1 : ∫⁻ t, c * Φ ((2 : ℝ) ^ k * t) ^ s ∂TauCeti.multHaar =
          c * ∫⁻ t, Φ ((2 : ℝ) ^ k * t) ^ s ∂TauCeti.multHaar :=
        lintegral_const_mul'' (μ := TauCeti.multHaar) c
          ((hΦ.comp (measurable_id.const_mul ((2 : ℝ) ^ k))).pow_const s).aemeasurable
      have h2 := setLIntegral_Ioi_comp_mul_left_mul_inv (fun u ↦ Φ u ^ s)
        (by positivity : 0 < (2 : ℝ) ^ k)
      have h3 : ∫⁻ t, Φ ((2 : ℝ) ^ k * t) ^ s ∂TauCeti.multHaar =
          ∫⁻ t in Ioi (0 : ℝ), Φ ((2 : ℝ) ^ k * t) ^ s * (ENNReal.ofReal t)⁻¹ :=
        lintegral_multHaar_eq _ ((hΦ.comp (measurable_id.const_mul ((2 : ℝ) ^ k))).pow_const s)
      have h4 : ∫⁻ u, Φ u ^ s ∂TauCeti.multHaar =
          ∫⁻ u in Ioi (0 : ℝ), Φ u ^ s * (ENNReal.ofReal u)⁻¹ :=
        lintegral_multHaar_eq _ (hΦ.pow_const s)
      rw [h1, h3, h4, h2]
    set Φ_fn : (G → ℝ≥0∞) → (G → ℝ≥0∞) → ℝ → ℝ≥0∞ := fun f g u ↦
      (ENNReal.ofReal u ^ (p⁻¹).toReal * μ.maximalRearrangement f u) *
        (ENNReal.ofReal u ^ (q⁻¹).toReal * μ.maximalRearrangement g u)
    have hΦ_meas : ∀ f g, Measurable (Φ_fn f g) := fun f g ↦
      ((ENNReal.measurable_ofReal.pow_const _).mul (μ.measurable_maximalRearrangement f)).mul
        ((ENNReal.measurable_ofReal.pow_const _).mul (μ.measurable_maximalRearrangement g))
    have hfin : ∀ (C₀ : ℝ≥0∞) (f g : G → ℝ≥0∞),
        (∫⁻ t, (ENNReal.ofReal t ^ (r⁻¹).toReal * μ.maximalRearrangement (f ⋆ₗ[μ] g) t) ^ s
            ∂TauCeti.multHaar) ^ (1 / s) ≤
          C₀ * (∫⁻ u, Φ_fn f g u ^ s ∂TauCeti.multHaar) ^ (1 / s) →
        eMaximalLorentzNorm (f ⋆ₗ[μ] g) r α μ ≤
          C₀ * eMaximalLorentzNorm f p α₁ μ * eMaximalLorentzNorm g q α₂ μ := fun C₀ f g hle ↦ by
      have hr_meas : Measurable fun t : ℝ ↦
          (ENNReal.ofReal t ^ (r⁻¹).toReal * μ.maximalRearrangement (‖(f ⋆ₗ[μ] g) ·‖ₑ) t) ^ s :=
        ((ENNReal.measurable_ofReal.pow_const _).mul
          (μ.measurable_maximalRearrangement _)).pow_const _
      rw [eMaximalLorentzNorm_eq_lintegral_rpow _ hr0 hα0 hαtop μ,
        ← lintegral_multHaar_eq _ hr_meas]
      simp only [eNorm_eq_self]
      have hmul_b := mul_le_mul' (le_rfl : C₀ ≤ C₀)
        (eMaximalLorentzNorm_mul_le_of_inv_eq (μ := μ) hp0 hq0 hα₁0 hα₂0 hα0 hαtop hα f g)
      have h1 : (∫⁻ t, (ENNReal.ofReal t ^ (r⁻¹).toReal *
              μ.maximalRearrangement (f ⋆ₗ[μ] g) t) ^ s ∂TauCeti.multHaar) ^ (1 / s) ≤
            C₀ * eMaximalLorentzNorm f p α₁ μ * eMaximalLorentzNorm g q α₂ μ :=
        hle.trans (hmul_b.trans_eq (mul_assoc C₀ _ _).symm)
      simpa only [one_div, ENNReal.toReal_inv] using h1
    have hpow_cancel : ∀ (X Y : ℝ≥0∞), (X ^ s * Y) ^ (1 / s) = X * Y ^ (1 / s) := fun X Y ↦ by
      rw [ENNReal.mul_rpow_of_nonneg _ _ (one_div_nonneg.2 hs.le), ← ENNReal.rpow_mul,
        mul_one_div_cancel hs.ne', ENNReal.rpow_one]
    rcases le_or_gt 1 s with hs1 | hs1
    · refine ⟨2 * (1 - w)⁻¹, ENNReal.mul_ne_top ENNReal.ofNat_ne_top hgeom_ne_top,
        fun f g hf hg ↦ hfin _ f g ?_⟩
      set ψ : ℕ → ℝ → ℝ≥0∞ := fun k t ↦ w ^ k * Φ_fn f g ((2 : ℝ) ^ k * t)
      have hψ_meas : ∀ k, Measurable (ψ k) :=
        fun k ↦ measurable_const.mul ((hΦ_meas f g).comp (measurable_id.const_mul _))
      have hlint : ∫⁻ t, (ENNReal.ofReal t ^ (r⁻¹).toReal *
            μ.maximalRearrangement (f ⋆ₗ[μ] g) t) ^ s ∂TauCeti.multHaar ≤
          2 ^ s * ∫⁻ t, (∑' k : ℕ, ψ k t) ^ s ∂TauCeti.multHaar := by
        rw [← lintegral_const_mul _ ((Measurable.tsum hψ_meas).pow_const s)]
        refine lintegral_mono_ae (TauCeti.ae_pos_multHaar.mono fun t ht ↦ ?_)
        rw [← ENNReal.mul_rpow_of_nonneg _ _ hs.le]
        exact ENNReal.rpow_le_rpow
          (eMaximalLorentzNorm_lconvolution_pointwise_le hp1 hq1 hr1 hpqr hf hg ht) hs.le
      have hdil : ∀ k : ℕ, (∫⁻ t, ψ k t ^ s ∂TauCeti.multHaar) ^ (1 / s) =
          w ^ k * (∫⁻ u, Φ_fn f g u ^ s ∂TauCeti.multHaar) ^ (1 / s) := fun k ↦ by
        have hmul : (fun t ↦ ψ k t ^ s) =
            fun t ↦ (w ^ k) ^ s * Φ_fn f g ((2 : ℝ) ^ k * t) ^ s := funext fun t ↦
          ENNReal.mul_rpow_of_nonneg _ _ hs.le
        rw [hmul, hdil_ha (Φ_fn f g) (hΦ_meas f g) k ((w ^ k) ^ s), hpow_cancel]
      calc (∫⁻ t, (ENNReal.ofReal t ^ (r⁻¹).toReal *
              μ.maximalRearrangement (f ⋆ₗ[μ] g) t) ^ s ∂TauCeti.multHaar) ^ (1 / s)
          ≤ 2 * (∫⁻ t, (∑' k : ℕ, ψ k t) ^ s ∂TauCeti.multHaar) ^ (1 / s) :=
            (ENNReal.rpow_le_rpow hlint (one_div_nonneg.2 hs.le)).trans_eq (hpow_cancel _ _)
        _ ≤ 2 * ∑' k : ℕ, (∫⁻ t, ψ k t ^ s ∂TauCeti.multHaar) ^ (1 / s) :=
            mul_le_mul' le_rfl (lintegral_tsum_rpow_le_of_one_le hψ_meas hs1)
        _ = 2 * (1 - w)⁻¹ * (∫⁻ u, Φ_fn f g u ^ s ∂TauCeti.multHaar) ^ (1 / s) := by
            simp_rw [hdil, ENNReal.tsum_mul_right, ENNReal.tsum_geometric]; ring
    · have hws_lt : w ^ s < 1 := by
        rw [show w ^ s = ENNReal.ofReal (2 ^ (-(r⁻¹).toReal * s)) by
          rw [ENNReal.ofReal_rpow_of_pos (Real.rpow_pos_of_pos two_pos _),
            ← Real.rpow_mul two_pos.le]]
        rw [← ENNReal.ofReal_one, ENNReal.ofReal_lt_ofReal_iff one_pos]
        exact Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (by nlinarith)
      have hws_ne_top : ((1 - w ^ s)⁻¹) ^ (1 / s) ≠ ∞ :=
        ENNReal.rpow_ne_top_of_nonneg (one_div_nonneg.2 hs.le)
          (ENNReal.inv_ne_top.2 (tsub_pos_of_lt hws_lt).ne')
      refine ⟨2 * ((1 - w ^ s)⁻¹) ^ (1 / s), ENNReal.mul_ne_top ENNReal.ofNat_ne_top hws_ne_top,
        fun f g hf hg ↦ hfin _ f g ?_⟩
      have hterm_meas : ∀ k : ℕ,
          Measurable fun t : ℝ ↦ (w ^ s) ^ k * Φ_fn f g ((2 : ℝ) ^ k * t) ^ s :=
        fun k ↦ measurable_const.mul (((hΦ_meas f g).comp (measurable_id.const_mul _)).pow_const s)
      have hlint : ∫⁻ t, (ENNReal.ofReal t ^ (r⁻¹).toReal *
            μ.maximalRearrangement (f ⋆ₗ[μ] g) t) ^ s ∂TauCeti.multHaar ≤
          2 ^ s * (1 - w ^ s)⁻¹ * ∫⁻ u, Φ_fn f g u ^ s ∂TauCeti.multHaar := by
        have hsum_le : ∫⁻ t, (ENNReal.ofReal t ^ (r⁻¹).toReal *
              μ.maximalRearrangement (f ⋆ₗ[μ] g) t) ^ s ∂TauCeti.multHaar ≤
            ∫⁻ t, 2 ^ s * ∑' k : ℕ, (w ^ s) ^ k * Φ_fn f g ((2 : ℝ) ^ k * t) ^ s
              ∂TauCeti.multHaar := by
          refine lintegral_mono_ae (TauCeti.ae_pos_multHaar.mono fun t ht ↦ ?_)
          have hpt := eMaximalLorentzNorm_lconvolution_pointwise_le hp1 hq1 hr1 hpqr hf hg ht
          refine ((ENNReal.rpow_le_rpow hpt hs.le).trans_eq
            (ENNReal.mul_rpow_of_nonneg _ _ hs.le)).trans (mul_le_mul' le_rfl ?_)
          refine (tsum_rpow_le_tsum_of_le_one _ hs hs1.le).trans_eq (tsum_congr fun k ↦ ?_)
          rw [ENNReal.mul_rpow_of_nonneg _ _ hs.le, ← ENNReal.rpow_natCast w k,
            ← ENNReal.rpow_mul, mul_comm (k : ℝ) s, ENNReal.rpow_mul, ENNReal.rpow_natCast]
        refine hsum_le.trans_eq ?_
        rw [lintegral_const_mul _ (Measurable.tsum hterm_meas),
          lintegral_tsum fun k ↦ (hterm_meas k).aemeasurable]
        simp_rw [hdil_ha (Φ_fn f g) (hΦ_meas f g) _ _,
          ENNReal.tsum_mul_right, ENNReal.tsum_geometric, mul_assoc]
      refine (ENNReal.rpow_le_rpow hlint (one_div_nonneg.2 hs.le)).trans_eq ?_
      rw [ENNReal.mul_rpow_of_nonneg _ _ (one_div_nonneg.2 hs.le), hpow_cancel]

/-- **O'Neil's Lorentz convolution inequality for Lebesgue convolution.** For `1 < p, q, r < ∞`
with `p⁻¹ + q⁻¹ = r⁻¹ + 1` and `0 < α₁, α₂, α ≤ ∞` with `α⁻¹ ≤ α₁⁻¹ + α₂⁻¹` (automatically
giving `p, q < ∞` and `α ≠ 0`), there exists `C ≠ ∞` (depending only on the exponents) such that
`eLorentzNorm (f ⋆ₗ[μ] g) r α μ ≤ C * eLorentzNorm f p α₁ μ * eLorentzNorm g q α₂ μ`
for all `μ`-almost everywhere measurable `f, g : G → ℝ≥0∞`. -/
theorem exists_eLorentzNorm_lconvolution_le {G : Type*} [AddCommGroup G] [MeasurableSpace G]
    [MeasurableAdd₂ G] [MeasurableNeg G] {μ : Measure G} [SFinite μ]
    [μ.IsAddLeftInvariant] [μ.IsNegInvariant] {p q r α₁ α₂ α : ℝ≥0∞}
    (hp1 : 1 < p) (hq1 : 1 < q) (hr1 : 1 < r) (hrtop : r ≠ ∞) (hpqr : p⁻¹ + q⁻¹ = r⁻¹ + 1)
    (hα₁0 : α₁ ≠ 0) (hα₂0 : α₂ ≠ 0) (hα : α⁻¹ ≤ α₁⁻¹ + α₂⁻¹) :
    ∃ C : ℝ≥0∞, C ≠ ∞ ∧ ∀ f g : G → ℝ≥0∞, AEMeasurable f μ → AEMeasurable g μ →
      eLorentzNorm (f ⋆ₗ[μ] g) r α μ ≤
        C * eLorentzNorm f p α₁ μ * eLorentzNorm g q α₂ μ := by
  have hr0 : r ≠ 0 := (zero_lt_one.trans hr1).ne'
  set α₀ : ℝ≥0∞ := (α₁⁻¹ + α₂⁻¹)⁻¹
  have hα₀0 : α₀ ≠ 0 := ENNReal.inv_ne_zero.2
    (ENNReal.add_ne_top.2 ⟨ENNReal.inv_ne_top.2 hα₁0, ENNReal.inv_ne_top.2 hα₂0⟩)
  obtain ⟨C₀, hC₀_top, hconv⟩ := eMaximalLorentzNorm_lconvolution_le_of_inv_eq (G := G) (μ := μ)
    hp1 hq1 hr1 hrtop hpqr hα₁0 hα₂0 hα₀0 (inv_inv _)
  obtain ⟨C₁, hC₁_top, hcal₁⟩ :=
    exists_eMaximalLorentzNorm_le_const_mul_eLorentzNorm (E := ℝ≥0∞) hp1 hα₁0 μ
  obtain ⟨C₂, hC₂_top, hcal₂⟩ :=
    exists_eMaximalLorentzNorm_le_const_mul_eLorentzNorm (E := ℝ≥0∞) hq1 hα₂0 μ
  refine ⟨ENNReal.ofReal ((α₀.toReal / r.toReal) ^ ((α₀⁻¹).toReal - (α⁻¹).toReal)) *
      C₀ * C₁ * C₂,
    ENNReal.mul_ne_top (ENNReal.mul_ne_top (ENNReal.mul_ne_top
      ENNReal.ofReal_ne_top hC₀_top) hC₁_top) hC₂_top, fun f g hf hg ↦ ?_⟩
  have hstair := eLorentzNorm_le_of_exponent_le (f ⋆ₗ[μ] g) hr0 hrtop hα₀0
    (by simpa [α₀] using ENNReal.inv_le_inv.2 hα) μ
  have h1 := (hstair.trans (mul_le_mul' le_rfl
    (eLorentzNorm_le_eMaximalLorentzNorm _ r α₀ μ))).trans (mul_le_mul' le_rfl (hconv f g hf hg))
  exact (h1.trans (mul_le_mul' le_rfl
    (mul_le_mul' (mul_le_mul' le_rfl (hcal₁ f)) (hcal₂ g)))).trans_eq (by ring)

/-- **Endpoint O'Neil inequality `L^{q, ∞} ⋆ L¹ → L^{q, ∞}` for Lebesgue convolution.** For
`1 < q < ∞` and `μ`-almost everywhere measurable `f, g : G → ℝ≥0∞`,
`eLorentzNorm (f ⋆ₗ[μ] g) q ∞ μ ≤`
`ENNReal.ofReal (2 * q.toReal / (q.toReal - 1)) * eLorentzNorm f q ∞ μ * eLpNorm g 1 μ`. -/
theorem eLorentzNorm_lconvolution_top_right_le {G : Type*} [AddCommGroup G] [MeasurableSpace G]
    [MeasurableAdd₂ G] [MeasurableNeg G] {μ : Measure G} [SFinite μ]
    [μ.IsAddLeftInvariant] [μ.IsNegInvariant] {q : ℝ≥0∞} (hq1 : 1 < q) (hqtop : q ≠ ∞)
    {f g : G → ℝ≥0∞} (hf : AEMeasurable f μ) (hg : AEMeasurable g μ) :
    eLorentzNorm (f ⋆ₗ[μ] g) q ∞ μ ≤
      ENNReal.ofReal (2 * q.toReal / (q.toReal - 1)) * eLorentzNorm f q ∞ μ * eLpNorm g 1 μ := by
  have hq0 : q ≠ 0 := (zero_lt_one.trans hq1).ne'
  have hq_real : 1 < q.toReal :=
    ENNReal.toReal_one ▸ (ENNReal.toReal_lt_toReal ENNReal.one_ne_top hqtop).2 hq1
  have hq_sub : 0 < q.toReal - 1 := sub_pos.2 hq_real
  have hg1 : ∫⁻ s in Ioi 0, μ.decreasingRearrangement g s = eLpNorm g 1 μ := by
    rw [μ.lintegral_decreasingRearrangement hg,
      eLpNorm_one_eq_lintegral_eNorm hg.aestronglyMeasurable]
    simp only [eNorm_eq_self]
  have hcal := eMaximalLorentzNorm_le_const_mul_eLorentzNorm hq1 (le_top : (1 : ℝ≥0∞) ≤ ∞) f μ
  rw [ite_eq_right_iff.2 fun h ↦ (hqtop h).elim] at hcal
  refine (eLorentzNorm_le_eMaximalLorentzNorm (f ⋆ₗ[μ] g) q ∞ μ).trans ?_
  rw [eMaximalLorentzNorm_top_right _ hq0 μ]
  refine iSup₂_le fun t (ht : 0 < t) ↦ ?_
  have hpt : ENNReal.ofReal t ^ (q⁻¹).toReal * μ.maximalRearrangement (f ⋆ₗ[μ] g) t ≤
      (ENNReal.ofReal t ^ (q⁻¹).toReal * μ.maximalRearrangement f t) *
        (ENNReal.ofReal t * μ.maximalRearrangement g t) +
      ENNReal.ofReal t ^ (q⁻¹).toReal *
        ∫⁻ u in Ioi t, μ.decreasingRearrangement f u * μ.decreasingRearrangement g u := by
    have h1 := mul_le_mul' (le_rfl : ENNReal.ofReal t ^ (q⁻¹).toReal ≤ _)
      (maximalRearrangement_lconvolution_le hf hg ht)
    rw [mul_add] at h1
    refine h1.trans_eq ?_
    ring
  have hg_head : ENNReal.ofReal t * μ.maximalRearrangement g t ≤ eLpNorm g 1 μ := by
    rw [μ.ofReal_mul_maximalRearrangement g t, ← hg1]; exact lintegral_mono_set Ioc_subset_Ioi_self
  have hf_head : ENNReal.ofReal t ^ (q⁻¹).toReal * μ.maximalRearrangement f t ≤
      ENNReal.ofReal (q.toReal / (q.toReal - 1)) * eLorentzNorm f q ∞ μ := by
    have hle : ENNReal.ofReal t ^ (q⁻¹).toReal * μ.maximalRearrangement (‖f ·‖ₑ) t ≤
        eMaximalLorentzNorm f q ∞ μ := by
      rw [eMaximalLorentzNorm_top_right f hq0 μ]
      exact le_iSup₂_of_le t (mem_Ioi.2 ht) le_rfl
    exact hle.trans hcal
  have htail : ENNReal.ofReal t ^ (q⁻¹).toReal *
      ∫⁻ u in Ioi t, μ.decreasingRearrangement f u * μ.decreasingRearrangement g u ≤
      eLorentzNorm f q ∞ μ * eLpNorm g 1 μ := by
    have hanti : ∫⁻ u in Ioi t, μ.decreasingRearrangement f u * μ.decreasingRearrangement g u ≤
        μ.decreasingRearrangement f t * eLpNorm g 1 μ := by
      have h1 : ∫⁻ u in Ioi t, μ.decreasingRearrangement f u * μ.decreasingRearrangement g u ≤
          ∫⁻ u in Ioi t, μ.decreasingRearrangement f t * μ.decreasingRearrangement g u :=
        setLIntegral_mono' measurableSet_Ioi fun u (hu : t < u) ↦
          mul_le_mul' (μ.antitone_decreasingRearrangement f hu.le) le_rfl
      have h2 : ∫⁻ u in Ioi t, μ.decreasingRearrangement f t * μ.decreasingRearrangement g u =
          μ.decreasingRearrangement f t * ∫⁻ u in Ioi t, μ.decreasingRearrangement g u :=
        lintegral_const_mul'' (μ := volume.restrict (Ioi t)) (μ.decreasingRearrangement f t)
          (μ.measurable_decreasingRearrangement g).aemeasurable.restrict
      exact (h1.trans_eq h2).trans
        (mul_le_mul' le_rfl (hg1 ▸ lintegral_mono_set (Ioi_subset_Ioi ht.le)))
    have hf_t : ENNReal.ofReal t ^ (q⁻¹).toReal * μ.decreasingRearrangement f t ≤
        eLorentzNorm f q ∞ μ := by
      rw [eLorentzNorm_top_right f hq0 μ]
      simpa only [eNorm_eq_self] using
        le_iSup₂_of_le t (mem_Ioi.2 ht)
          (le_rfl : ENNReal.ofReal t ^ (q⁻¹).toReal * μ.decreasingRearrangement f t ≤ _)
    exact ((mul_le_mul' le_rfl hanti).trans_eq (mul_assoc _ _ _).symm).trans
      (mul_le_mul' hf_t le_rfl)
  have hconst : ENNReal.ofReal (q.toReal / (q.toReal - 1)) + 1 ≤
      ENNReal.ofReal (2 * q.toReal / (q.toReal - 1)) := by
    rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_add (by positivity) zero_le_one]
    refine ENNReal.ofReal_le_ofReal ?_
    have h1_le : 1 ≤ q.toReal / (q.toReal - 1) := (one_le_div hq_sub).2 (by linarith)
    linarith [show 2 * q.toReal / (q.toReal - 1) =
      q.toReal / (q.toReal - 1) + q.toReal / (q.toReal - 1) by ring]
  calc ENNReal.ofReal t ^ (q⁻¹).toReal * μ.maximalRearrangement (‖(f ⋆ₗ[μ] g) ·‖ₑ) t
      = ENNReal.ofReal t ^ (q⁻¹).toReal * μ.maximalRearrangement (f ⋆ₗ[μ] g) t := by
        simp only [eNorm_eq_self]
    _ ≤ (ENNReal.ofReal (q.toReal / (q.toReal - 1)) + 1) *
          eLorentzNorm f q ∞ μ * eLpNorm g 1 μ := by
        have hsum := hpt.trans (add_le_add (mul_le_mul' hf_head hg_head) htail)
        exact hsum.trans_eq (by ring)
    _ ≤ ENNReal.ofReal (2 * q.toReal / (q.toReal - 1)) *
          eLorentzNorm f q ∞ μ * eLpNorm g 1 μ :=
        mul_le_mul' (mul_le_mul' hconst le_rfl) le_rfl

end ONeilLorentzConvolution

section BochnerConvolution

open scoped Convolution

private lemma eLorentzNorm_enorm_self {α E : Type*} [MeasurableSpace α] [ENorm E]
    (f : α → E) (p q : ℝ≥0∞) (μ : Measure α) :
    eLorentzNorm (fun x ↦ ‖f x‖ₑ) p q μ = eLorentzNorm f p q μ :=
  (equimeasurableENorm_iff.2 fun _ ↦ by simp only [eNorm_eq_self]).eLorentzNorm_eq p q

private lemma eLorentzNorm_convolution_le_enorm_lconvolution
    {𝕜 G E₁ E₂ F : Type*} [NontriviallyNormedField 𝕜]
    [NormedAddCommGroup E₁] [NormedSpace 𝕜 E₁] [NormedAddCommGroup E₂] [NormedSpace 𝕜 E₂]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedSpace 𝕜 F]
    [AddCommGroup G] [MeasurableSpace G] (L : E₁ →L[𝕜] E₂ →L[𝕜] F) (μ : Measure G)
    (f : G → E₁) (g : G → E₂) (r α : ℝ≥0∞) :
    eLorentzNorm (f ⋆[L, μ] g) r α μ ≤
      ‖L‖ₑ * eLorentzNorm ((fun t ↦ ‖f t‖ₑ) ⋆ₗ[μ] fun t ↦ ‖g t‖ₑ) r α μ := by
  have hpt : ∀ x, ‖(f ⋆[L, μ] g) x‖ₑ ≤ ‖L‖ₑ * ((fun t ↦ ‖f t‖ₑ) ⋆ₗ[μ] fun t ↦ ‖g t‖ₑ) x :=
    fun x ↦ by
      rw [lconvolution_def]
      refine (enorm_convolution_le_lintegral L μ x).trans_eq ?_
      congr 1; exact lintegral_congr fun t ↦ by rw [neg_add_eq_sub]
  rw [eLorentzNorm_def, eLorentzNorm_def, ← lorentzRearrFunctional_def,
    ← lorentzRearrFunctional_def]
  refine (lorentzRearrFunctional_mono (fun s ↦ μ.decreasingRearrangement_mono hpt s) r α).trans_eq
    ?_
  simp only [eNorm_eq_self]
  rw [show μ.decreasingRearrangement
        (fun x ↦ ‖L‖ₑ * ((fun t ↦ ‖f t‖ₑ) ⋆ₗ[μ] fun t ↦ ‖g t‖ₑ) x) =
      fun s ↦ ‖L‖ₑ * μ.decreasingRearrangement ((fun t ↦ ‖f t‖ₑ) ⋆ₗ[μ] fun t ↦ ‖g t‖ₑ) s from
        funext fun s ↦ μ.decreasingRearrangement_const_mul _ _ s,
    lorentzRearrFunctional_const_mul (μ.measurable_decreasingRearrangement _)]

/-- **O'Neil's Lorentz convolution inequality for Bochner convolution.** For a continuous bilinear
map `L : E₁ →L[𝕜] E₂ →L[𝕜] F`, a `σ`-finite translation- and negation-invariant measure `μ` on an
additive commutative group `G`, `1 < p, q, r < ∞` with `p⁻¹ + q⁻¹ = r⁻¹ + 1`, and
`0 < α₁, α₂, α ≤ ∞` with `α⁻¹ ≤ α₁⁻¹ + α₂⁻¹`, there exists a finite constant `C : ℝ≥0∞`
(depending only on the exponents) such that
`eLorentzNorm (f ⋆[L, μ] g) r α μ ≤ C * ‖L‖ₑ * eLorentzNorm f p α₁ μ * eLorentzNorm g q α₂ μ`
for all `μ`-almost everywhere strongly measurable `f : G → E₁` and `g : G → E₂`. -/
theorem exists_eLorentzNorm_convolution_le
    {𝕜 G E₁ E₂ F : Type*} [NontriviallyNormedField 𝕜]
    [NormedAddCommGroup E₁] [NormedSpace 𝕜 E₁] [NormedAddCommGroup E₂] [NormedSpace 𝕜 E₂]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedSpace 𝕜 F]
    [AddCommGroup G] [MeasurableSpace G] [MeasurableAdd₂ G] [MeasurableNeg G]
    {μ : Measure G} [SigmaFinite μ] [μ.IsAddLeftInvariant] [μ.IsNegInvariant]
    (L : E₁ →L[𝕜] E₂ →L[𝕜] F) {p q r α₁ α₂ α : ℝ≥0∞}
    (hp1 : 1 < p) (hq1 : 1 < q) (hr1 : 1 < r) (hrtop : r ≠ ∞) (hpqr : p⁻¹ + q⁻¹ = r⁻¹ + 1)
    (hα₁0 : α₁ ≠ 0) (hα₂0 : α₂ ≠ 0) (hα : α⁻¹ ≤ α₁⁻¹ + α₂⁻¹) :
    ∃ C : ℝ≥0∞, C ≠ ∞ ∧ ∀ f : G → E₁, ∀ g : G → E₂,
      AEStronglyMeasurable f μ → AEStronglyMeasurable g μ →
        eLorentzNorm (f ⋆[L, μ] g) r α μ ≤
          C * ‖L‖ₑ * eLorentzNorm f p α₁ μ * eLorentzNorm g q α₂ μ := by
  obtain ⟨C, hC_top, hconv⟩ := exists_eLorentzNorm_lconvolution_le (μ := μ)
    hp1 hq1 hr1 hrtop hpqr hα₁0 hα₂0 hα
  refine ⟨C, hC_top, fun f g hf hg ↦ ?_⟩
  have h1 := eLorentzNorm_convolution_le_enorm_lconvolution L μ f g r α
  have h2 := hconv (fun t ↦ ‖f t‖ₑ) (fun t ↦ ‖g t‖ₑ) hf.eNorm hg.eNorm
  rw [eLorentzNorm_enorm_self, eLorentzNorm_enorm_self] at h2
  exact (h1.trans (mul_le_mul' le_rfl h2)).trans_eq (by ring)

/-- **Endpoint O'Neil inequality `L^{q, ∞} ⋆ L¹ → L^{q, ∞}` for Bochner convolution.** For
`1 < q < ∞` and `μ`-almost everywhere strongly measurable `f : G → E₁` and `g : G → E₂`,
`eLorentzNorm (f ⋆[L, μ] g) q ∞ μ ≤`
`ENNReal.ofReal (2 * q.toReal / (q.toReal - 1)) * ‖L‖ₑ * eLorentzNorm f q ∞ μ * eLpNorm g 1 μ`. -/
theorem eLorentzNorm_convolution_top_right_le
    {𝕜 G E₁ E₂ F : Type*} [NontriviallyNormedField 𝕜]
    [NormedAddCommGroup E₁] [NormedSpace 𝕜 E₁] [NormedAddCommGroup E₂] [NormedSpace 𝕜 E₂]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedSpace 𝕜 F]
    [AddCommGroup G] [MeasurableSpace G] [MeasurableAdd₂ G] [MeasurableNeg G]
    {μ : Measure G} [SigmaFinite μ] [μ.IsAddLeftInvariant] [μ.IsNegInvariant]
    (L : E₁ →L[𝕜] E₂ →L[𝕜] F) {q : ℝ≥0∞} (hq1 : 1 < q) (hqtop : q ≠ ∞)
    {f : G → E₁} {g : G → E₂} (hf : AEStronglyMeasurable f μ) (hg : AEStronglyMeasurable g μ) :
    eLorentzNorm (f ⋆[L, μ] g) q ∞ μ ≤
      ENNReal.ofReal (2 * q.toReal / (q.toReal - 1)) * ‖L‖ₑ *
        eLorentzNorm f q ∞ μ * eLpNorm g 1 μ := by
  have h1 := eLorentzNorm_convolution_le_enorm_lconvolution L μ f g q ∞
  have h2 := eLorentzNorm_lconvolution_top_right_le (μ := μ) hq1 hqtop hf.eNorm hg.eNorm
  rw [eLorentzNorm_enorm_self, eLpNorm_eNorm g hg] at h2
  exact (h1.trans (mul_le_mul' le_rfl h2)).trans_eq (by ring)

/-- **Lorentz-space closure under Bochner convolution.** If `f ∈ L^{p, α₁}(μ)` and
`g ∈ L^{q, α₂}(μ)` with `1 < p, q, r < ∞`, `p⁻¹ + q⁻¹ = r⁻¹ + 1`, and `α⁻¹ ≤ α₁⁻¹ + α₂⁻¹`,
then `f ⋆[L, μ] g ∈ L^{r, α}(μ)`. -/
theorem memLorentz_convolution_of_memLorentz
    {𝕜 G E₁ E₂ F : Type*} [NontriviallyNormedField 𝕜]
    [NormedAddCommGroup E₁] [NormedSpace 𝕜 E₁] [NormedAddCommGroup E₂] [NormedSpace 𝕜 E₂]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedSpace 𝕜 F]
    [AddCommGroup G] [MeasurableSpace G] [MeasurableAdd₂ G] [MeasurableNeg G]
    {μ : Measure G} [SigmaFinite μ] [μ.IsAddLeftInvariant] [μ.IsNegInvariant]
    (L : E₁ →L[𝕜] E₂ →L[𝕜] F) {p q r α₁ α₂ α : ℝ≥0∞}
    (hp1 : 1 < p) (hq1 : 1 < q) (hr1 : 1 < r) (hrtop : r ≠ ∞) (hpqr : p⁻¹ + q⁻¹ = r⁻¹ + 1)
    (hα₁0 : α₁ ≠ 0) (hα₂0 : α₂ ≠ 0) (hα : α⁻¹ ≤ α₁⁻¹ + α₂⁻¹)
    {f : G → E₁} {g : G → E₂} (hf : MemLorentz f p α₁ μ) (hg : MemLorentz g q α₂ μ) :
    MemLorentz (f ⋆[L, μ] g) r α μ := by
  obtain ⟨C, hC_top, hconv⟩ := exists_eLorentzNorm_convolution_le (μ := μ)
    L hp1 hq1 hr1 hrtop hpqr hα₁0 hα₂0 hα
  rcases memLorentz_iff.1 hf with ⟨hfm, hfn⟩
  rcases memLorentz_iff.1 hg with ⟨hgm, hgn⟩
  refine memLorentz_iff.2 ⟨hfm.convolution L hgm, (hconv f g hfm hgm).trans_lt ?_⟩
  exact ENNReal.mul_lt_top
    (ENNReal.mul_lt_top (ENNReal.mul_lt_top hC_top.lt_top eNorm_lt_top) hfn) hgn

/-- **Weak-`L^q` closure under Bochner convolution with `L¹`.** If `1 < q < ∞`, `f ∈ L^{q, ∞}(μ)`,
and `g ∈ L¹(μ)`, then `f ⋆[L, μ] g ∈ L^{q, ∞}(μ)`. -/
theorem memLorentz_convolution_top_right_of_memLp_one
    {𝕜 G E₁ E₂ F : Type*} [NontriviallyNormedField 𝕜]
    [NormedAddCommGroup E₁] [NormedSpace 𝕜 E₁] [NormedAddCommGroup E₂] [NormedSpace 𝕜 E₂]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedSpace 𝕜 F]
    [AddCommGroup G] [MeasurableSpace G] [MeasurableAdd₂ G] [MeasurableNeg G]
    {μ : Measure G} [SigmaFinite μ] [μ.IsAddLeftInvariant] [μ.IsNegInvariant]
    (L : E₁ →L[𝕜] E₂ →L[𝕜] F) {q : ℝ≥0∞} (hq1 : 1 < q) (hqtop : q ≠ ∞)
    {f : G → E₁} {g : G → E₂} (hf : MemLorentz f q ∞ μ) (hg : MemLp g 1 μ) :
    MemLorentz (f ⋆[L, μ] g) q ∞ μ := by
  rcases memLorentz_iff.1 hf with ⟨hfm, hfn⟩
  refine memLorentz_iff.2 ⟨hfm.convolution L hg.aestronglyMeasurable,
    (eLorentzNorm_convolution_top_right_le L hq1 hqtop hfm hg.aestronglyMeasurable).trans_lt ?_⟩
  exact ENNReal.mul_lt_top
    (ENNReal.mul_lt_top (ENNReal.mul_lt_top ENNReal.ofReal_lt_top eNorm_lt_top) hfn)
    hg.eLpNorm_lt_top

end BochnerConvolution

section Witnesses

open scoped Convolution

/-- The truncated weak-`L^p` power profile `x ↦ x ^ (-(p⁻¹).toReal)` on `Set.Ioo 0 1` (extended
by `0` outside `(0, 1)`), used for quantitative sharpness witnesses on `(ℝ, volume)`. -/
def unitTruncPower (p : ℝ≥0∞) (x : ℝ) : ℝ :=
  (Ioo (0 : ℝ) 1).indicator (fun y ↦ y ^ (-(p⁻¹).toReal)) x

/-- Definitional unfolding of `MeasureTheory.unitTruncPower`. -/
theorem unitTruncPower_def (p : ℝ≥0∞) (x : ℝ) :
    unitTruncPower p x = (Ioo (0 : ℝ) 1).indicator (fun y ↦ y ^ (-(p⁻¹).toReal)) x := (rfl)

/-- Evaluation of `MeasureTheory.unitTruncPower` inside `(0, 1)`. -/
@[simp, grind =]
theorem unitTruncPower_of_mem (p : ℝ≥0∞) {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) :
    unitTruncPower p x = x ^ (-(p⁻¹).toReal) := indicator_of_mem hx _

/-- Evaluation of `MeasureTheory.unitTruncPower` outside `(0, 1)`. -/
@[simp, grind =]
theorem unitTruncPower_of_notMem (p : ℝ≥0∞) {x : ℝ} (hx : x ∉ Ioo (0 : ℝ) 1) :
    unitTruncPower p x = 0 := indicator_of_notMem hx _

/-- `MeasureTheory.unitTruncPower p` is everywhere nonnegative. -/
theorem unitTruncPower_nonneg (p : ℝ≥0∞) (x : ℝ) : 0 ≤ unitTruncPower p x := by
  by_cases hx : x ∈ Ioo (0 : ℝ) 1
  · rw [unitTruncPower_of_mem p hx]; exact Real.rpow_nonneg hx.1.le _
  · rw [unitTruncPower_of_notMem p hx]

/-- `MeasureTheory.unitTruncPower p` is Borel measurable on `ℝ`. -/
@[fun_prop]
theorem measurable_unitTruncPower (p : ℝ≥0∞) : Measurable (unitTruncPower p) :=
  (measurable_id.pow_const _).indicator measurableSet_Ioo

private lemma eLorentzNorm_unitTruncPower_top_eq_one {p : ℝ≥0∞} (hp0 : p ≠ 0) (hptop : p ≠ ∞) :
    eLorentzNorm (unitTruncPower p) p ∞ volume = 1 := by
  have hp : 0 < p.toReal := ENNReal.toReal_pos hp0 hptop
  have hpinv : 0 < (p⁻¹).toReal := ENNReal.toReal_inv p ▸ inv_pos.2 hp
  rw [eLorentzNorm_top_right_eq_iSup_meas_lt _ hp0 hptop volume]
  have hrpow_swap : ∀ {x y : ℝ}, 0 < x → 0 < y →
      (x < y ^ (-(p⁻¹).toReal) ↔ y < x ^ (-p.toReal)) := fun {x y} hx hy ↦ by
    constructor <;> intro h
    · have h1 := Real.rpow_lt_rpow hx.le h hp
      rw [← Real.rpow_mul hy.le, ENNReal.toReal_inv p, neg_mul, inv_mul_cancel₀ hp.ne',
        Real.rpow_neg_one] at h1
      exact (Real.rpow_neg hx.le p.toReal).symm ▸
        (lt_inv_comm₀ (Real.rpow_pos_of_pos hx _) hy).1 h1
    · have h1 := Real.rpow_lt_rpow hy.le h hpinv
      rw [← Real.rpow_mul hx.le, ENNReal.toReal_inv p, neg_mul, mul_inv_cancel₀ hp.ne',
        Real.rpow_neg_one] at h1
      rw [ENNReal.toReal_inv p]
      exact (Real.rpow_neg hy.le p.toReal⁻¹).symm ▸
        (lt_inv_comm₀ (Real.rpow_pos_of_pos hy _) hx).1 h1
  have hnorm_eq : ∀ {t : ℝ}, 0 < t →
      ENNReal.ofReal t * ENNReal.ofReal (t ^ (-p.toReal)) ^ (p⁻¹).toReal = 1 := fun {t} ht ↦ by
    rw [ENNReal.ofReal_rpow_of_pos (Real.rpow_pos_of_pos ht _), ← ENNReal.ofReal_mul ht.le,
      ← Real.rpow_mul ht.le, ENNReal.toReal_inv p, neg_mul, mul_inv_cancel₀ hp.ne',
      Real.rpow_neg_one, mul_inv_cancel₀ ht.ne', ENNReal.ofReal_one]
  refine le_antisymm (iSup₂_le fun lam (hlam : 0 < lam) ↦ ?_) ?_
  · have hsub : {x : ℝ | ENNReal.ofReal lam < ‖unitTruncPower p x‖ₑ} ⊆
        Ioo (0 : ℝ) (lam ^ (-p.toReal)) := fun x hx ↦ by
      rw [mem_ofPred_eq] at hx
      by_cases hx_mem : x ∈ Ioo (0 : ℝ) 1
      · rw [unitTruncPower_of_mem p hx_mem, ← ofReal_norm, Real.norm_eq_abs,
          abs_of_pos (Real.rpow_pos_of_pos hx_mem.1 _),
          ENNReal.ofReal_lt_ofReal_iff (Real.rpow_pos_of_pos hx_mem.1 _)] at hx
        exact ⟨hx_mem.1, (hrpow_swap hlam hx_mem.1).1 hx⟩
      · rw [unitTruncPower_of_notMem p hx_mem] at hx; simp at hx
    have hmeas_le := (measure_mono hsub).trans_eq (by rw [Real.volume_Ioo, sub_zero])
    exact (mul_le_mul' le_rfl (ENNReal.rpow_le_rpow hmeas_le hpinv.le)).trans_eq (hnorm_eq hlam)
  · have h2pow_lt : (2 : ℝ) ^ (-p.toReal) < 1 :=
      Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (neg_lt_zero.2 hp)
    have hsub2 : Ioo (0 : ℝ) ((2 : ℝ) ^ (-p.toReal)) ⊆
        {x : ℝ | ENNReal.ofReal 2 < ‖unitTruncPower p x‖ₑ} := fun x hx ↦ by
      rw [mem_ofPred_eq, unitTruncPower_of_mem p ⟨hx.1, hx.2.trans h2pow_lt⟩,
        ← ofReal_norm, Real.norm_eq_abs, abs_of_pos (Real.rpow_pos_of_pos hx.1 _),
        ENNReal.ofReal_lt_ofReal_iff (Real.rpow_pos_of_pos hx.1 _)]
      exact (hrpow_swap two_pos hx.1).2 hx.2
    have hmeas_ge : ENNReal.ofReal ((2 : ℝ) ^ (-p.toReal)) ≤
        volume {x : ℝ | ENNReal.ofReal 2 < ‖unitTruncPower p x‖ₑ} :=
      (by rw [Real.volume_Ioo, sub_zero] :
        volume (Ioo (0 : ℝ) ((2 : ℝ) ^ (-p.toReal))) = ENNReal.ofReal ((2 : ℝ) ^ (-p.toReal))) ▸
        measure_mono hsub2
    exact (hnorm_eq two_pos).symm.le.trans
      ((mul_le_mul' le_rfl (ENNReal.rpow_le_rpow hmeas_ge hpinv.le)).trans
        (le_iSup₂_of_le (2 : ℝ) (mem_Ioi.2 two_pos) le_rfl))

/-- **Positive convolution witness on `ℝ`.** The indicator `f = (Icc 0 1).indicator 1` belongs to
`L^{3/2, 2}(ℝ)`, its self-convolution `f ⋆[lsmul ℝ ℝ, volume] f` belongs to `L^{3, 1}(ℝ)`, and
`(f ⋆[lsmul ℝ ℝ, volume] f) 1 = 1`. -/
theorem memLorentz_indicator_convolution_witness :
    let f : ℝ → ℝ := (Icc (0 : ℝ) 1).indicator (fun _ ↦ 1)
    MemLorentz f (3 / 2) 2 volume ∧
      MemLorentz (f ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] f) 3 1 volume ∧
      (f ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] f) 1 = 1 := by
  intro f
  have h2_ne_top : (2 : ℝ≥0∞) ≠ ∞ := by norm_num
  have h2_ne_zero : (2 : ℝ≥0∞) ≠ 0 := by norm_num
  have hp32_gt : (1 : ℝ≥0∞) < 3 / 2 := by
    rw [ENNReal.lt_div_iff_mul_lt (Or.inl h2_ne_zero) (Or.inl h2_ne_top), one_mul]; norm_num
  have hp32_top : (3 / 2 : ℝ≥0∞) ≠ ∞ := ENNReal.div_ne_top (by norm_num) h2_ne_zero
  have hf_mem : MemLorentz f (3 / 2) 2 volume := by
    refine memLorentz_iff.2
      ⟨(measurable_const.indicator measurableSet_Icc).aestronglyMeasurable, ?_⟩
    rw [eLorentzNorm_indicator (Icc (0 : ℝ) 1) (1 : ℝ) (zero_lt_one.trans hp32_gt).ne' hp32_top
      h2_ne_zero h2_ne_top volume]
    exact ENNReal.mul_lt_top (ENNReal.mul_lt_top
      (ENNReal.rpow_lt_top_of_nonneg ENNReal.toReal_nonneg ENNReal.ofReal_ne_top)
      (ENNReal.rpow_lt_top_of_nonneg ENNReal.toReal_nonneg (by simp))) eNorm_lt_top
  have hpqr : (3 / 2 : ℝ≥0∞)⁻¹ + (3 / 2 : ℝ≥0∞)⁻¹ = (3 : ℝ≥0∞)⁻¹ + 1 := by
    rw [ENNReal.inv_div (Or.inl h2_ne_top) (Or.inl h2_ne_zero)]
    have h1 : (2 : ℝ≥0∞) / 3 + 2 / 3 = (2 + 2) / 3 := by simp_rw [ENNReal.div_eq_inv_mul]; ring
    rw [h1, show (2 : ℝ≥0∞) + 2 = 1 + 3 by norm_num, ENNReal.add_div,
      ENNReal.div_self (by norm_num) (by norm_num)]
    simp [one_div]
  have hconv_mem := memLorentz_convolution_of_memLorentz (ContinuousLinearMap.lsmul ℝ ℝ)
    hp32_gt hp32_gt (by norm_num) (by simp) hpqr h2_ne_zero h2_ne_zero
    (by rw [inv_one, ENNReal.inv_two_add_inv_two]) hf_mem hf_mem
  have hval : (f ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] f) 1 = 1 := by
    rw [convolution_lsmul]
    have heq : (fun t : ℝ ↦ f t • f (1 - t)) = f := by
      ext t; simp only [smul_eq_mul, f, indicator_apply, mem_Icc]
      by_cases ht : 0 ≤ t ∧ t ≤ 1
      · simp [ht, show 0 ≤ 1 - t ∧ 1 - t ≤ 1 by constructor <;> linarith]
      · simp [ht]
    rw [heq, integral_indicator measurableSet_Icc, setIntegral_const, smul_eq_mul, mul_one,
      Real.volume_real_Icc_of_le zero_le_one]; norm_num
  exact ⟨hf_mem, hconv_mem, hval⟩

private lemma lconvolution_unitTruncPower_gt_fifty {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) (1 / 2)) :
    ENNReal.ofReal 50 <
      ((fun t ↦ ENNReal.ofReal (unitTruncPower (101 / 100) t)) ⋆ₗ[volume]
        (fun t ↦ ENNReal.ofReal (unitTruncPower 2 t))) x := by
  set p : ℝ≥0∞ := 101 / 100
  set q : ℝ≥0∞ := 2
  have hp_inv : (p⁻¹).toReal = 100 / 101 := by
    rw [ENNReal.toReal_inv, ENNReal.toReal_div]; norm_num
  have hq_inv : (q⁻¹).toReal = 1 / 2 := by rw [ENNReal.toReal_inv]; norm_num
  have hx1 : x < 1 := hx.2.trans (by norm_num)
  have hx2 : 0 < x / 2 := half_pos hx.1
  have hsub_ge : ∀ t ∈ Ioo (0 : ℝ) (x / 2),
      ENNReal.ofReal (t ^ (-100 / 101 : ℝ)) * ENNReal.ofReal (x ^ (-1 / 2 : ℝ)) ≤
        ENNReal.ofReal (unitTruncPower p t) * ENNReal.ofReal (unitTruncPower q (x - t)) := by
    intro t ht
    have ht1 : t ∈ Ioo (0 : ℝ) 1 := ⟨ht.1, ht.2.trans (lt_trans (half_lt_self hx.1) hx1)⟩
    have hxt1 : x - t ∈ Ioo (0 : ℝ) 1 :=
      ⟨sub_pos.2 (ht.2.trans (half_lt_self hx.1)), (sub_lt_self x ht.1).trans hx1⟩
    rw [unitTruncPower_of_mem p ht1, unitTruncPower_of_mem q hxt1, hp_inv, hq_inv]
    refine mul_le_mul' (by rw [neg_div]) (ENNReal.ofReal_le_ofReal ?_)
    rw [show -(1 / 2 : ℝ) = -1 / 2 by ring]
    exact Real.rpow_le_rpow_of_nonpos hxt1.1 (sub_le_self x ht.1.le) (by norm_num)
  have hlow : ENNReal.ofReal (101 * 2 ^ (-1 / 101 : ℝ) * x ^ (-99 / 202 : ℝ)) ≤
      ((fun t ↦ ENNReal.ofReal (unitTruncPower p t)) ⋆ₗ[volume]
        (fun t ↦ ENNReal.ofReal (unitTruncPower q t))) x := by
    rw [lconvolution_def]
    calc ENNReal.ofReal (101 * 2 ^ (-1 / 101 : ℝ) * x ^ (-99 / 202 : ℝ))
        = ENNReal.ofReal (x ^ (-1 / 2 : ℝ)) *
            ENNReal.ofReal ((x / 2) ^ (1 / 101 : ℝ) / (1 / 101)) := by
          rw [← ENNReal.ofReal_mul (Real.rpow_nonneg hx.1.le _),
            Real.div_rpow hx.1.le zero_le_two, show (-1 / 101 : ℝ) = -(1 / 101) by ring,
            Real.rpow_neg zero_le_two]
          have hxp : x ^ (1 / 101 : ℝ) * x ^ (-1 / 2 : ℝ) = x ^ (-99 / 202 : ℝ) := by
            rw [← Real.rpow_add hx.1]; norm_num
          congr 1; rw [← hxp]; ring
      _ = ENNReal.ofReal (x ^ (-1 / 2 : ℝ)) *
            ∫⁻ t in Ioo (0 : ℝ) (x / 2), ENNReal.ofReal (t ^ (-100 / 101 : ℝ)) := by
          rw [TauCeti.lintegral_ofReal_rpow_Ioo (by norm_num) hx2.le]; norm_num
      _ = ∫⁻ t in Ioo (0 : ℝ) (x / 2),
            ENNReal.ofReal (t ^ (-100 / 101 : ℝ)) * ENNReal.ofReal (x ^ (-1 / 2 : ℝ)) := by
          rw [← lintegral_const_mul _ (by fun_prop)]
          exact setLIntegral_congr_fun measurableSet_Ioo fun _ _ ↦ mul_comm _ _
      _ ≤ ∫⁻ t in Ioo (0 : ℝ) (x / 2),
            ENNReal.ofReal (unitTruncPower p t) * ENNReal.ofReal (unitTruncPower q (-t + x)) :=
          setLIntegral_mono' measurableSet_Ioo fun t ht ↦ by
            simpa only [neg_add_eq_sub] using hsub_ge t ht
      _ ≤ _ := setLIntegral_le_lintegral _ _
  have h50 : 50 < 101 * 2 ^ (-1 / 101 : ℝ) * x ^ (-99 / 202 : ℝ) := by
    have h2pow : (1 / 2 : ℝ) < (2 : ℝ) ^ (-1 / 101 : ℝ) := by
      have h := Real.rpow_lt_rpow_of_exponent_lt one_lt_two (by norm_num : (-1 : ℝ) < -1 / 101)
      rwa [Real.rpow_neg_one, inv_eq_one_div] at h
    have hxp : 1 < x ^ (-99 / 202 : ℝ) := by
      simpa using Real.rpow_lt_rpow_of_exponent_gt hx.1 hx1 (by norm_num : (-99 / 202 : ℝ) < 0)
    nlinarith
  exact (ENNReal.ofReal_lt_ofReal_iff (by positivity)).2 h50 |>.trans_le hlow

private lemma integrable_unitTruncPower_mul_sub {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) (1 / 2)) :
    Integrable (fun t ↦ unitTruncPower (101 / 100) t * unitTruncPower 2 (x - t)) volume := by
  set p : ℝ≥0∞ := 101 / 100
  set q : ℝ≥0∞ := 2
  have hp_inv : (p⁻¹).toReal = 100 / 101 := by
    rw [ENNReal.toReal_inv, ENNReal.toReal_div]; norm_num
  have hq_inv : (q⁻¹).toReal = 1 / 2 := by rw [ENNReal.toReal_inv]; norm_num
  set h : ℝ → ℝ := fun t ↦ unitTruncPower p t * unitTruncPower q (x - t)
  have hh_meas : Measurable h :=
    (measurable_unitTruncPower p).mul
      ((measurable_unitTruncPower q).comp (measurable_const.sub measurable_id))
  have hsupp : Function.support h ⊆ Ioo 0 x := fun t ht ↦ by
    by_contra hnot; apply ht
    by_cases ht1 : t ∈ Ioo (0 : ℝ) 1
    · simp [h, unitTruncPower_of_notMem q (fun hxt ↦ hnot ⟨ht1.1, sub_pos.1 hxt.1⟩)]
    · simp [h, unitTruncPower_of_notMem p ht1]
  rw [← integrableOn_iff_integrable_of_support_subset hsupp]
  have hunion : Ioo 0 (x / 2) ∪ Ico (x / 2) x = Ioo 0 x := by
    ext t; simp only [mem_union, mem_Ioo, mem_Ico]
    exact ⟨fun ht ↦ ht.elim (fun ⟨h1, h2⟩ ↦ ⟨h1, h2.trans (half_lt_self hx.1)⟩)
        (fun ⟨h1, h2⟩ ↦ ⟨(half_pos hx.1).trans_le h1, h2⟩),
      fun ⟨h1, h2⟩ ↦ (lt_or_ge t (x / 2)).imp (fun hlt ↦ ⟨h1, hlt⟩) (fun hge ↦ ⟨hge, h2⟩)⟩
  rw [← hunion, integrableOn_union]
  constructor
  · have hdom : IntegrableOn (fun t : ℝ ↦ (x / 2) ^ (-1 / 2 : ℝ) * t ^ (-100 / 101 : ℝ))
        (Ioo 0 (x / 2)) :=
      ((intervalIntegral.integrableOn_Ioo_rpow_iff (half_pos hx.1)).2 (by norm_num)).const_mul _
    refine hdom.mono' hh_meas.aestronglyMeasurable.restrict ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    have ht1 : t ∈ Ioo (0 : ℝ) 1 :=
      ⟨ht.1, ht.2.trans ((half_lt_self hx.1).trans (hx.2.trans (by norm_num)))⟩
    have hxt1 : x - t ∈ Ioo (0 : ℝ) 1 :=
      ⟨sub_pos.2 (ht.2.trans (half_lt_self hx.1)),
        (sub_lt_self x ht.1).trans (hx.2.trans (by norm_num))⟩
    rw [Real.norm_of_nonneg (mul_nonneg (unitTruncPower_nonneg p t)
      (unitTruncPower_nonneg q (x - t)))]
    change unitTruncPower p t * unitTruncPower q (x - t) ≤ _
    rw [unitTruncPower_of_mem p ht1, unitTruncPower_of_mem q hxt1, hp_inv, hq_inv,
      show -(100 / 101 : ℝ) = -100 / 101 by ring, show -(1 / 2 : ℝ) = -1 / 2 by ring, mul_comm]
    exact mul_le_mul_of_nonneg_right
      (Real.rpow_le_rpow_of_nonpos (half_pos hx.1) (by linarith [ht.2]) (by norm_num))
      (Real.rpow_nonneg ht.1.le _)
  · have hint_u : Integrable ((Ioc 0 (x / 2)).indicator fun u : ℝ ↦ u ^ (-1 / 2 : ℝ)) volume := by
      rw [integrable_indicator_iff measurableSet_Ioc]
      exact (intervalIntegral.intervalIntegrable_rpow' (a := 0) (b := x / 2) (by norm_num)).1
    have hint_sub : IntegrableOn (fun t : ℝ ↦ (x / 2) ^ (-100 / 101 : ℝ) * (x - t) ^ (-1 / 2 : ℝ))
        (Ico (x / 2) x) := by
      refine ((hint_u.comp_sub_left x).const_mul
        ((x / 2) ^ (-100 / 101 : ℝ))).integrableOn.congr_fun (fun t ht ↦ ?_) measurableSet_Ico
      have hxt_mem : x - t ∈ Ioc 0 (x / 2) := ⟨sub_pos.2 ht.2, by linarith [ht.1]⟩
      dsimp only
      rw [indicator_of_mem hxt_mem]
    refine hint_sub.mono' hh_meas.aestronglyMeasurable.restrict ?_
    filter_upwards [ae_restrict_mem measurableSet_Ico] with t ht
    have ht1 : t ∈ Ioo (0 : ℝ) 1 :=
      ⟨(half_pos hx.1).trans_le ht.1, ht.2.trans (hx.2.trans (by norm_num))⟩
    have hxt1 : x - t ∈ Ioo (0 : ℝ) 1 :=
      ⟨sub_pos.2 ht.2, (sub_lt_self x ((half_pos hx.1).trans_le ht.1)).trans
        (hx.2.trans (by norm_num))⟩
    rw [Real.norm_of_nonneg (mul_nonneg (unitTruncPower_nonneg p t)
      (unitTruncPower_nonneg q (x - t)))]
    change unitTruncPower p t * unitTruncPower q (x - t) ≤ _
    rw [unitTruncPower_of_mem p ht1, unitTruncPower_of_mem q hxt1, hp_inv, hq_inv,
      show -(100 / 101 : ℝ) = -100 / 101 by ring, show -(1 / 2 : ℝ) = -1 / 2 by ring]
    exact mul_le_mul_of_nonneg_right
      (Real.rpow_le_rpow_of_nonpos (half_pos hx.1) ht.1 (by norm_num))
      (Real.rpow_nonneg hxt1.1.le _)

private lemma three_mul_r_lt_eLorentzNorm_of_fifty_on_Ioo
    {r : ℝ≥0∞} (hr_eq : r = 202 / 99) {h : ℝ → ℝ≥0∞}
    (hgt : ∀ x ∈ Ioo (0 : ℝ) (1 / 2), ENNReal.ofReal 50 < ‖h x‖ₑ) :
    ENNReal.ofReal (3 * r.toReal) < eLorentzNorm h r ∞ volume := by
  subst hr_eq
  have hr0 : (202 / 99 : ℝ≥0∞) ≠ 0 := ENNReal.div_ne_zero.2 ⟨by norm_num, by norm_num⟩
  have hrtop : (202 / 99 : ℝ≥0∞) ≠ ∞ := ENNReal.div_ne_top (by norm_num) (by norm_num)
  have hr_real : ((202 / 99 : ℝ≥0∞)).toReal = 202 / 99 := by rw [ENNReal.toReal_div]; norm_num
  have hr_inv : ((202 / 99 : ℝ≥0∞)⁻¹).toReal = 99 / 202 := by
    rw [ENNReal.toReal_inv, hr_real]; norm_num
  have hmeas : ENNReal.ofReal (1 / 2) ≤ volume {x : ℝ | ENNReal.ofReal 50 < ‖h x‖ₑ} :=
    (by rw [Real.volume_Ioo, sub_zero] :
      volume (Ioo (0 : ℝ) (1 / 2)) = ENNReal.ofReal (1 / 2)) ▸ measure_mono hgt
  have hlower : ENNReal.ofReal 50 * ENNReal.ofReal (1 / 2) ^ (99 / 202 : ℝ) ≤
      eLorentzNorm h (202 / 99) ∞ volume := by
    rw [eLorentzNorm_top_right_eq_iSup_meas_lt h hr0 hrtop volume]
    refine (mul_le_mul' le_rfl (ENNReal.rpow_le_rpow hmeas (by positivity))).trans ?_
    simpa only [hr_inv] using le_iSup₂_of_le (50 : ℝ) (mem_Ioi.2 (by norm_num : (0 : ℝ) < 50))
      (le_rfl : ENNReal.ofReal 50 * volume {x | ENNReal.ofReal 50 < ‖h x‖ₑ} ^ (99 / 202 : ℝ) ≤ _)
  have hnum : 3 * ((202 / 99 : ℝ≥0∞)).toReal < 50 * (1 / 2 : ℝ) ^ (99 / 202 : ℝ) := by
    rw [hr_real]
    have hpow : (1 / 2 : ℝ) < (1 / 2 : ℝ) ^ (99 / 202 : ℝ) := by
      simpa using Real.rpow_lt_rpow_of_exponent_gt (by norm_num : (0 : ℝ) < 1 / 2)
        (by norm_num : (1 / 2 : ℝ) < 1) (by norm_num : (99 / 202 : ℝ) < 1)
    linarith
  refine ((ENNReal.ofReal_lt_ofReal_iff (by positivity)).2 hnum).trans_le ?_
  rw [ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_rpow_of_pos (by norm_num)]
  exact hlower

private lemma unitTruncPower_eq_one_witnesses :
    let p : ℝ≥0∞ := 101 / 100
    let q : ℝ≥0∞ := 2
    eLorentzNorm (fun x ↦ ENNReal.ofReal (unitTruncPower p x)) p ∞ volume = 1 ∧
      eLorentzNorm (fun x ↦ ENNReal.ofReal (unitTruncPower q x)) q ∞ volume = 1 ∧
      eLorentzNorm (unitTruncPower p) p ∞ volume = 1 ∧
      eLorentzNorm (unitTruncPower q) q ∞ volume = 1 := by
  intro p q
  have hp0 : p ≠ 0 := ENNReal.div_ne_zero.2 ⟨by norm_num, by norm_num⟩
  have hptop : p ≠ ∞ := ENNReal.div_ne_top (by norm_num) (by norm_num)
  have hnorm : ∀ (s : ℝ≥0∞), s ≠ 0 → s ≠ ∞ →
      eLorentzNorm (fun x ↦ ENNReal.ofReal (unitTruncPower s x)) s ∞ volume = 1 :=
    fun s hs0 hstop ↦ by
      have heq : EquimeasurableENorm (fun x ↦ ENNReal.ofReal (unitTruncPower s x)) volume
          (unitTruncPower s) volume :=
        equimeasurableENorm_iff.2 fun c ↦ by
          congr 1; ext x
          change (c < ‖ENNReal.ofReal (unitTruncPower s x)‖ₑ) ↔ (c < ‖unitTruncPower s x‖ₑ)
          rw [eNorm_eq_self, Real.eNorm_eq_ofReal_abs, abs_of_nonneg (unitTruncPower_nonneg s x)]
      rw [heq.eLorentzNorm_eq]; exact eLorentzNorm_unitTruncPower_top_eq_one hs0 hstop
  exact ⟨hnorm p hp0 hptop, hnorm q two_ne_zero (by norm_num),
    eLorentzNorm_unitTruncPower_top_eq_one hp0 hptop,
    eLorentzNorm_unitTruncPower_top_eq_one two_ne_zero (by norm_num)⟩

/-- **Sharpness witness refuting the fixed constant `3 r` for Lebesgue convolution.** On
`(ℝ, volume)` at `p = 101 / 100`, `q = 2`, `r = 202 / 99` (`p⁻¹ + q⁻¹ = r⁻¹ + 1`), the truncated
power profiles belong to `L^{p, ∞}` and `L^{q, ∞}` with norm `1`, yet
`ENNReal.ofReal (3 * r.toReal) * eLorentzNorm f p ∞ volume * eLorentzNorm g q ∞ volume <`
`eLorentzNorm (f ⋆ₗ[volume] g) r ∞ volume`. -/
theorem exists_three_mul_r_lt_eLorentzNorm_lconvolution :
    let p : ℝ≥0∞ := 101 / 100
    let q : ℝ≥0∞ := 2
    let r : ℝ≥0∞ := 202 / 99
    ∃ f g : ℝ → ℝ≥0∞,
      MemLorentz f p ∞ volume ∧ MemLorentz g q ∞ volume ∧
        ENNReal.ofReal (3 * r.toReal) * eLorentzNorm f p ∞ volume * eLorentzNorm g q ∞ volume <
          eLorentzNorm (f ⋆ₗ[volume] g) r ∞ volume := by
  intro p q r
  obtain ⟨hf_eq, hg_eq, _, _⟩ := unitTruncPower_eq_one_witnesses
  refine ⟨fun x ↦ ENNReal.ofReal (unitTruncPower p x),
    fun x ↦ ENNReal.ofReal (unitTruncPower q x),
    memLorentz_iff.2 ⟨(measurable_unitTruncPower p).ennreal_ofReal.aestronglyMeasurable,
      by rw [hf_eq]; exact ENNReal.one_lt_top⟩,
    memLorentz_iff.2 ⟨(measurable_unitTruncPower q).ennreal_ofReal.aestronglyMeasurable,
      by rw [hg_eq]; exact ENNReal.one_lt_top⟩, ?_⟩
  rw [hf_eq, hg_eq, mul_one, mul_one]
  exact three_mul_r_lt_eLorentzNorm_of_fifty_on_Ioo rfl fun x hx ↦ by
    simpa only [eNorm_eq_self] using lconvolution_unitTruncPower_gt_fifty hx

/-- **Sharpness witness refuting the fixed constant `3 r` for Bochner convolution.** On
`(ℝ, volume)` at `p = 101 / 100`, `q = 2`, `r = 202 / 99`, the real-valued truncated power profiles
satisfy `MemLorentz f p ∞ volume`, `MemLorentz g q ∞ volume`, and
`ENNReal.ofReal (3 * r.toReal) * eLorentzNorm f p ∞ volume * eLorentzNorm g q ∞ volume <`
`eLorentzNorm (f ⋆[lsmul ℝ ℝ, volume] g) r ∞ volume`. -/
theorem exists_three_mul_r_lt_eLorentzNorm_convolution :
    let p : ℝ≥0∞ := 101 / 100
    let q : ℝ≥0∞ := 2
    let r : ℝ≥0∞ := 202 / 99
    ∃ f g : ℝ → ℝ,
      MemLorentz f p ∞ volume ∧ MemLorentz g q ∞ volume ∧
        ENNReal.ofReal (3 * r.toReal) * eLorentzNorm f p ∞ volume * eLorentzNorm g q ∞ volume <
          eLorentzNorm (f ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] g) r ∞ volume := by
  intro p q r
  let L : ℝ →L[ℝ] ℝ →L[ℝ] ℝ := ContinuousLinearMap.lsmul ℝ ℝ
  obtain ⟨_, _, hf_eq, hg_eq⟩ := unitTruncPower_eq_one_witnesses
  refine ⟨unitTruncPower p, unitTruncPower q,
    memLorentz_iff.2 ⟨(measurable_unitTruncPower p).aestronglyMeasurable,
      by rw [hf_eq]; exact ENNReal.one_lt_top⟩,
    memLorentz_iff.2 ⟨(measurable_unitTruncPower q).aestronglyMeasurable,
      by rw [hg_eq]; exact ENNReal.one_lt_top⟩, ?_⟩
  rw [hf_eq, hg_eq, mul_one, mul_one]
  have hpt : ∀ x ∈ Ioo (0 : ℝ) (1 / 2),
      ENNReal.ofReal 50 < ‖(unitTruncPower p ⋆[L, volume] unitTruncPower q) x‖ₑ := fun x hx ↦ by
    have hint := integrable_unitTruncPower_mul_sub hx
    have hnn : 0 ≤ᵐ[volume] fun t ↦ unitTruncPower p t * unitTruncPower q (x - t) :=
      ae_of_all _ fun t ↦ mul_nonneg (unitTruncPower_nonneg p t) (unitTruncPower_nonneg q (x - t))
    have heq_conv : ENNReal.ofReal ((unitTruncPower p ⋆[L, volume] unitTruncPower q) x) =
        ((fun t ↦ ENNReal.ofReal (unitTruncPower p t)) ⋆ₗ[volume]
          fun t ↦ ENNReal.ofReal (unitTruncPower q t)) x := by
      rw [convolution_lsmul]; simp_rw [smul_eq_mul]
      rw [ofReal_integral_eq_lintegral_ofReal hint hnn, lconvolution_def]
      exact lintegral_congr fun t ↦ by
        rw [neg_add_eq_sub, ENNReal.ofReal_mul (unitTruncPower_nonneg p t)]
    have hnn_conv : 0 ≤ (unitTruncPower p ⋆[L, volume] unitTruncPower q) x := by
      rw [convolution_lsmul]; exact integral_nonneg fun t ↦
        mul_nonneg (unitTruncPower_nonneg p t) (unitTruncPower_nonneg q (x - t))
    rw [← ofReal_norm, Real.norm_of_nonneg hnn_conv, heq_conv]
    exact lconvolution_unitTruncPower_gt_fifty hx
  simpa only [eLorentzNorm_enorm_self] using three_mul_r_lt_eLorentzNorm_of_fifty_on_Ioo (r := r)
    rfl (h := fun x ↦ ‖(unitTruncPower p ⋆[L, volume] unitTruncPower q) x‖ₑ)
    (fun x hx ↦ by simpa only [eNorm_eq_self] using hpt x hx)

end Witnesses

end MeasureTheory
