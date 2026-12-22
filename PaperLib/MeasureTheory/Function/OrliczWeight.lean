module

public import PaperLib.MeasureTheory.Function.OrliczSpace
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-!
# Asymptotic `Δ₂` Conditions, Kołodziej Weights, and Sinnamon Majorants

Extending `PaperLib.MeasureTheory.Function.OrliczSpace`, this module develops finite-measure
asymptotic `Δ₂` Orlicz theory together with Kołodziej's Condition `(K)`, the Sinnamon weaker-weight
construction, auxiliary density multipliers, and Condition `(I)`.

## Main declarations

* `MeasureTheory.ofRealYoung`, `MeasureTheory.isYoungFunction_ofRealYoung`,
  `MeasureTheory.SatisfiesAsympDelta2`, `MeasureTheory.SatisfiesDelta2.satisfiesAsympDelta2`,
  `MeasureTheory.eLuxemburgNorm_le_max_one_of_orliczModular_le`,
  `MeasureTheory.orliczModular_le_of_eLuxemburgNorm_le`,
  `MeasureTheory.tendsto_eLuxemburgNorm_zero_of_tendsto_orliczModular_zero`,
  `MeasureTheory.tendsto_eLuxemburgNorm_indicator_zero`,
  `MeasureTheory.tendsto_eLuxemburgNorm_indicator_tail_zero`,
  `MeasureTheory.tendsto_eLuxemburgNorm_smul_zero_of_tendstoInMeasure`,
  `MeasureTheory.tendsto_eLuxemburgNorm_smul_zero_of_tendsto_ae`.
* `MeasureTheory.AsympEquivPos`, `MeasureTheory.orliczProfile`, `MeasureTheory.youngOfProfile`,
  `MeasureTheory.IsKolodziejWeight`, `MeasureTheory.exists_shift_of_satisfiesAsympDelta2`,
  `MeasureTheory.exists_general_shift_of_log_two_shift`,
  `MeasureTheory.isKolodziejWeight_youngOfProfile`,
  `MeasureTheory.exists_weaker_kolodziej_profile`, `MeasureTheory.IsKolodziejWeight.exists_weaker`.
* `MeasureTheory.exists_weak_density_multiplier`, `MeasureTheory.SatisfiesConditionI`.

## References

* Gerhard Schindl, *On Orlicz classes defined in terms of associated weight functions*,
  arXiv:2301.11594 (2023) (source licensed under CC BY 4.0).
-/

public noncomputable section

open Filter Set Topology
open scoped ENNReal NNReal

namespace MeasureTheory

section RealYoungAndAsympDelta2

/-- Lift a real-valued profile `w : ℝ → ℝ` on `[0, ∞)` to `ℝ≥0 → ℝ≥0∞` via `ENNReal.ofReal`. -/
def ofRealYoung (w : ℝ → ℝ) (t : ℝ≥0) : ℝ≥0∞ := ENNReal.ofReal (w (t : ℝ))

/-- Definitional unfolding of `MeasureTheory.ofRealYoung`. -/
theorem ofRealYoung_def (w : ℝ → ℝ) : ofRealYoung w = fun t : ℝ≥0 ↦ ENNReal.ofReal (w (t : ℝ)) :=
  (rfl)

/-- Pointwise evaluation of `MeasureTheory.ofRealYoung`. -/
@[simp, grind =]
theorem ofRealYoung_apply (w : ℝ → ℝ) (t : ℝ≥0) : ofRealYoung w t = ENNReal.ofReal (w (t : ℝ)) :=
  (rfl)

/-- Every value of `ofRealYoung w` is finite (`< ∞`). -/
theorem ofRealYoung_lt_top (w : ℝ → ℝ) (t : ℝ≥0) : ofRealYoung w t < ∞ := ENNReal.ofReal_lt_top

/-- A convex continuous nonnegative `w` on `[0, ∞)` with `w 0 = 0` and some `w t > 0` lifts to a
Young function `ofRealYoung w`. -/
theorem isYoungFunction_ofRealYoung {w : ℝ → ℝ} (h0 : w 0 = 0) (hconv : ConvexOn ℝ (Ici 0) w)
    (hcont : ContinuousOn w (Ici 0)) (hnn : ∀ t ≥ 0, 0 ≤ w t) (hpos : ∃ t > 0, 0 < w t) :
    IsYoungFunction (ofRealYoung w) := by
  rw [isYoungFunction_iff]
  refine ⟨by simp [h0], fun a b t₁ t₂ ht ↦ ?_, fun _ ↦ (ENNReal.continuous_ofReal.comp
    (hcont.comp_continuous NNReal.continuous_coe fun y ↦ y.coe_nonneg)).continuousWithinAt,
    ⟨⟨1, zero_lt_one, ENNReal.ofReal_lt_top⟩,
      let ⟨t, ht, hwt⟩ := hpos; ⟨⟨t, ht.le⟩, ENNReal.ofReal_pos.2 hwt⟩⟩⟩
  have hc := hconv.2 (mem_Ici.2 a.coe_nonneg) (mem_Ici.2 b.coe_nonneg)
    t₁.coe_nonneg t₂.coe_nonneg (by exact_mod_cast ht)
  simp only [smul_eq_mul] at hc; simp only [ofRealYoung_apply, NNReal.coe_add, NNReal.coe_mul]
  exact (ENNReal.ofReal_le_ofReal hc).trans_eq (by
    rw [ENNReal.ofReal_add (mul_nonneg t₁.coe_nonneg (hnn a a.coe_nonneg))
        (mul_nonneg t₂.coe_nonneg (hnn b b.coe_nonneg)),
      ENNReal.ofReal_mul t₁.coe_nonneg, ENNReal.ofReal_mul t₂.coe_nonneg,
      ENNReal.ofReal_coe_nnreal, ENNReal.ofReal_coe_nnreal])

/-- A superlinear convex continuous nonnegative `w` on `[0, ∞)` with `w 0 = 0` lifts to a Young
function. -/
theorem isYoungFunction_ofRealYoung_of_superlinear {w : ℝ → ℝ} (h0 : w 0 = 0)
    (hconv : ConvexOn ℝ (Ici 0) w) (hcont : ContinuousOn w (Ici 0)) (hnn : ∀ t ≥ 0, 0 ≤ w t)
    (hsup : Tendsto (fun t ↦ w t / t) atTop atTop) : IsYoungFunction (ofRealYoung w) :=
  let ⟨t, ht1, htpos⟩ := ((hsup.eventually (eventually_gt_atTop 0)).and
    (eventually_gt_atTop (0 : ℝ))).exists
  isYoungFunction_ofRealYoung h0 hconv hcont hnn ⟨t, htpos, (div_pos_iff_of_pos_right htpos).1 ht1⟩

/-- If `ofRealYoung w` is a Young function and `w ≥ 0` on `[0, ∞)`, then `w` is monotone on
`[0, ∞)`. -/
theorem monotoneOn_of_isYoungFunction_ofRealYoung {w : ℝ → ℝ}
    (hw : IsYoungFunction (ofRealYoung w)) (hnn : ∀ t ≥ 0, 0 ≤ w t) : MonotoneOn w (Ici 0) :=
  fun a ha b hb hab ↦ (ENNReal.ofReal_le_ofReal_iff (hnn b hb)).1
    (hw.monotone (show (⟨a, ha⟩ : ℝ≥0) ≤ ⟨b, hb⟩ from hab))

/-- A profile `Φ : ℝ≥0 → ℝ≥0∞` satisfies the *asymptotic `Δ₂` condition* if `Φ (2 * t) ≤ K * Φ t`
for all `t ≥ t₀`. -/
def SatisfiesAsympDelta2 (Φ : ℝ≥0 → ℝ≥0∞) : Prop :=
  ∃ (K t₀ : ℝ≥0), ∀ t : ℝ≥0, t₀ ≤ t → Φ (2 * t) ≤ (K : ℝ≥0∞) * Φ t

/-- Simp/grind equivalence characterization of `MeasureTheory.SatisfiesAsympDelta2`. -/
@[simp, grind =]
theorem satisfiesAsympDelta2_iff {Φ : ℝ≥0 → ℝ≥0∞} :
    SatisfiesAsympDelta2 Φ ↔
      ∃ (K t₀ : ℝ≥0), ∀ t : ℝ≥0, t₀ ≤ t → Φ (2 * t) ≤ (K : ℝ≥0∞) * Φ t := Iff.rfl

/-- Every profile satisfying the global `Δ₂` condition satisfies the asymptotic `Δ₂` condition. -/
theorem SatisfiesDelta2.satisfiesAsympDelta2 {Φ : ℝ≥0 → ℝ≥0∞} (hΔ : SatisfiesDelta2 Φ) :
    SatisfiesAsympDelta2 Φ :=
  let ⟨K, hK⟩ := satisfiesDelta2_iff.1 hΔ; ⟨K, 0, fun t _ ↦ hK t⟩

private lemma asympDelta2_pow_two_mul {Φ : ℝ≥0 → ℝ≥0∞} {K t₀ : ℝ≥0}
    (hK : ∀ t : ℝ≥0, t₀ ≤ t → Φ (2 * t) ≤ (K : ℝ≥0∞) * Φ t) (m : ℕ) {t : ℝ≥0} (ht : t₀ ≤ t) :
    Φ (2 ^ m * t) ≤ ((K ^ m : ℝ≥0) : ℝ≥0∞) * Φ t := by
  induction m generalizing t with
  | zero => simp
  | succ m ih =>
    rw [pow_succ, mul_assoc, pow_succ, ENNReal.coe_mul, mul_assoc]
    exact (ih (ht.trans (le_mul_of_one_le_left zero_le one_le_two))).trans
      (mul_le_mul_of_nonneg_left (hK t ht) zero_le)

/-- Under asymptotic `Δ₂`, every `c : ℝ≥0` obeys `Φ (c * t) ≤ A * Φ t` for all `t ≥ t₀`. -/
theorem SatisfiesAsympDelta2.exists_mul_le {Φ : ℝ≥0 → ℝ≥0∞} (hΦ : IsYoungFunction Φ)
    (hΔ : SatisfiesAsympDelta2 Φ) :
    ∃ t₀ : ℝ≥0, ∀ c : ℝ≥0, ∃ A : ℝ≥0, ∀ t : ℝ≥0, t₀ ≤ t → Φ (c * t) ≤ (A : ℝ≥0∞) * Φ t := by
  obtain ⟨K, t₀, hK⟩ := hΔ; refine ⟨t₀, fun c ↦ ?_⟩
  obtain ⟨m, hm⟩ := exists_nat_ge c
  have hc2 : c ≤ 2 ^ m := hm.trans (by exact_mod_cast Nat.le_of_lt (Nat.lt_two_pow_self (n := m)))
  exact ⟨K ^ m, fun t ht ↦
    (hΦ.monotone (mul_le_mul_of_nonneg_right hc2 zero_le)).trans (asympDelta2_pow_two_mul hK m ht)⟩

/-- For a finite-valued asymptotic-`Δ₂` Young function, every `c : ℝ≥0` obeys
`Φ (c * t) ≤ A * Φ t + B`. -/
theorem SatisfiesAsympDelta2.exists_mul_add_le {Φ : ℝ≥0 → ℝ≥0∞} (hΦ : IsYoungFunction Φ)
    (hΔ : SatisfiesAsympDelta2 Φ) (hfin : ∀ t : ℝ≥0, Φ t < ∞) (c : ℝ≥0) :
    ∃ A B : ℝ≥0, ∀ t : ℝ≥0, Φ (c * t) ≤ (A : ℝ≥0∞) * Φ t + (B : ℝ≥0∞) := by
  obtain ⟨t₀, hmul⟩ := hΔ.exists_mul_le hΦ; obtain ⟨A, hA⟩ := hmul c
  refine ⟨A, (Φ (c * t₀)).toNNReal, fun t ↦ ?_⟩
  rcases le_total t₀ t with ht | ht
  · exact (hA t ht).trans le_self_add
  · exact (hΦ.monotone (mul_le_mul_of_nonneg_left ht zero_le)).trans
      ((ENNReal.coe_toNNReal (hfin (c * t₀)).ne).symm ▸ le_add_self)

variable {α 𝕜 E : Type*} [MeasurableSpace α] [SeminormedAddCommGroup E]

/-- **Modular bound implies Luxemburg norm bound**: `orliczModular Φ f μ ≤ C` implies
`eLuxemburgNorm Φ f μ ≤ max 1 C`. -/
theorem eLuxemburgNorm_le_max_one_of_orliczModular_le {Φ : ℝ≥0 → ℝ≥0∞} (hΦ : IsYoungFunction Φ)
    {f : α → E} {μ : Measure α} {C : ℝ≥0} (hmod : orliczModular Φ f μ ≤ (C : ℝ≥0∞)) :
    eLuxemburgNorm Φ f μ ≤ ((max 1 C : ℝ≥0) : ℝ≥0∞) := by
  let c : ℝ≥0 := max 1 C; have hc0 : 0 < c := zero_lt_one.trans_le (le_max_left 1 C)
  have hpt : ∀ x, Φ (‖f x‖₊ / c) ≤ ((c⁻¹ : ℝ≥0) : ℝ≥0∞) * Φ ‖f x‖₊ := fun x ↦
    div_eq_inv_mul ‖f x‖₊ c ▸ hΦ.map_mul_le (inv_le_one_of_one_le₀ (le_max_left 1 C)) ‖f x‖₊
  have hint : ∫⁻ x, Φ (‖f x‖₊ / c) ∂μ ≤ 1 := by
    refine (lintegral_mono hpt).trans ?_
    rw [lintegral_const_mul' _ _ ENNReal.coe_ne_top, ← orliczModular_def]
    refine (mul_le_mul_of_nonneg_left hmod zero_le).trans ?_
    rw [← ENNReal.coe_mul]
    exact ENNReal.coe_le_one_iff.2 ((inv_mul_le_iff₀ hc0).2 (by simp [c]))
  rw [eLuxemburgNorm_def]; exact iInf₂_le_of_le c hc0 (iInf_le _ hint)

/-- **Uniform Luxemburg-to-modular bound on finite measure spaces under asymptotic `Δ₂`**. -/
theorem orliczModular_le_of_eLuxemburgNorm_le {Φ : ℝ≥0 → ℝ≥0∞} (hΦ : IsYoungFunction Φ)
    (hΔ : SatisfiesAsympDelta2 Φ) (hfin : ∀ t : ℝ≥0, Φ t < ∞) (μ : Measure α) [IsFiniteMeasure μ]
    (C : ℝ≥0) :
    ∃ C' : ℝ≥0, ∀ (f : α → E), AEStronglyMeasurable f μ →
      eLuxemburgNorm Φ f μ ≤ (C : ℝ≥0∞) → orliczModular Φ f μ ≤ (C' : ℝ≥0∞) := by
  let c : ℝ≥0 := max 1 C; have hc0 : 0 < c := zero_lt_one.trans_le (le_max_left 1 C)
  obtain ⟨A, B, hAB⟩ := hΔ.exists_mul_add_le hΦ hfin c
  refine ⟨A + B * (μ univ).toNNReal, fun f hf hnorm ↦ ?_⟩
  have hint := (eLuxemburgNorm_le_coe_iff hΦ hf hc0).1
    (hnorm.trans (ENNReal.coe_le_coe.2 (le_max_right 1 C)))
  rw [orliczModular_def]
  refine (lintegral_mono fun x ↦ mul_div_cancel₀ ‖f x‖₊ hc0.ne' ▸ hAB (‖f x‖₊ / c)).trans ?_
  rw [lintegral_add_right _ measurable_const, lintegral_const_mul' _ _ ENNReal.coe_ne_top,
    lintegral_const, ← ENNReal.coe_toNNReal (measure_ne_top μ univ),
    ENNReal.coe_add, ENNReal.coe_mul]
  exact add_le_add ((mul_le_mul_of_nonneg_left hint zero_le).trans_eq (mul_one _)) le_rfl

/-- On a finite measure space with a finite-valued asymptotic `Δ₂` Young function, `MemOrlicz Φ f μ`
implies `∫⁻ x, Φ (‖f x‖₊ / c) ∂μ < ∞` for all `c : ℝ≥0`. -/
theorem lintegral_div_lt_top_of_memOrlicz {Φ : ℝ≥0 → ℝ≥0∞} (hΦ : IsYoungFunction Φ)
    (hΔ : SatisfiesAsympDelta2 Φ) (hfin : ∀ t : ℝ≥0, Φ t < ∞) {f : α → E} {μ : Measure α}
    [IsFiniteMeasure μ] (hf : MemOrlicz Φ f μ) (c : ℝ≥0) :
    ∫⁻ x, Φ (‖f x‖₊ / c) ∂μ < ∞ := by
  lift eLuxemburgNorm Φ f μ to ℝ≥0 using hf.eLuxemburgNorm_lt_top.ne with r hr
  let d : ℝ≥0 := max 1 r; have hd0 : 0 < d := zero_lt_one.trans_le (le_max_left 1 r)
  have hint := (eLuxemburgNorm_le_coe_iff hΦ hf.aestronglyMeasurable hd0).1
    (hr.symm.le.trans (ENNReal.coe_le_coe.2 (le_max_right 1 r)))
  obtain ⟨A, B, hAB⟩ := hΔ.exists_mul_add_le hΦ hfin (d / c)
  have hpt : ∀ x, Φ (‖f x‖₊ / c) ≤ (A : ℝ≥0∞) * Φ (‖f x‖₊ / d) + (B : ℝ≥0∞) := fun x ↦
    (show ‖f x‖₊ / c = (d / c) * (‖f x‖₊ / d) by
      rw [div_mul_div_comm, mul_comm d, mul_div_mul_right _ _ hd0.ne']) ▸ hAB (‖f x‖₊ / d)
  refine (lintegral_mono hpt).trans_lt ?_
  rw [lintegral_add_right _ measurable_const, lintegral_const_mul' _ _ ENNReal.coe_ne_top,
    lintegral_const]
  exact ENNReal.add_lt_top.2 ⟨(mul_le_mul_of_nonneg_left hint zero_le).trans_lt (by simp),
    ENNReal.mul_lt_top ENNReal.coe_lt_top (measure_lt_top μ univ)⟩

private lemma exists_nnreal_pos_mul_le {M : ℝ≥0∞} (hM : M < ∞) {r : ℝ≥0∞} (hr : 0 < r) :
    ∃ δ : ℝ≥0, 0 < δ ∧ δ ≤ 1 ∧ (δ : ℝ≥0∞) * M ≤ r / 2 := by
  have hr2 : r / 2 ≠ 0 := (ENNReal.half_pos hr.ne').ne'
  lift M to ℝ≥0 using hM.ne with I
  rcases eq_or_ne (r / 2) ∞ with htop | hrfin
  · exact ⟨1, zero_lt_one, le_rfl, htop ▸ le_top⟩
  · lift r / 2 to ℝ≥0 using hrfin with r'
    refine ⟨min 1 (r' / (I + 1)),
      lt_min zero_lt_one (div_pos (ENNReal.coe_pos.1 (pos_iff_ne_zero.2 hr2)) (by positivity)),
      min_le_left _ _, ?_⟩
    rw [← ENNReal.coe_mul, ENNReal.coe_le_coe]
    exact (mul_le_mul_of_nonneg_right (min_le_right _ _) zero_le).trans
      ((mul_le_mul_of_nonneg_left (le_add_right le_rfl) zero_le).trans
        (div_mul_cancel₀ r' (by positivity)).le)

/-- General criterion for convergence to `0` in Luxemburg seminorm: if `∫⁻ x, Φ (‖g j x‖₊ / ε) ∂μ`
tends to `0` for every `ε > 0`, then `eLuxemburgNorm Φ (g j) μ → 0`. -/
theorem tendsto_eLuxemburgNorm_zero_of_forall_tendsto_lintegral_div_zero {ι : Type*}
    {Φ : ℝ≥0 → ℝ≥0∞} {g : ι → α → E} {μ : Measure α} {l : Filter ι}
    (h : ∀ ε : ℝ≥0, 0 < ε → Tendsto (fun j ↦ ∫⁻ x, Φ (‖g j x‖₊ / ε) ∂μ) l (𝓝 0)) :
    Tendsto (fun j ↦ eLuxemburgNorm Φ (g j) μ) l (𝓝 0) := by
  rw [ENNReal.tendsto_nhds_zero]; intro ε hε
  obtain ⟨δ, hδ0, hδle⟩ : ∃ δ : ℝ≥0, 0 < δ ∧ (δ : ℝ≥0∞) ≤ ε := by
    rcases eq_or_ne ε ∞ with rfl | hne
    · exact ⟨1, zero_lt_one, le_top⟩
    · exact ⟨ε.toNNReal, ENNReal.toNNReal_pos hε.ne' hne, (ENNReal.coe_toNNReal hne).le⟩
  filter_upwards [(ENNReal.tendsto_nhds_zero.1 (h δ hδ0)) 1 zero_lt_one] with j hj
  rw [eLuxemburgNorm_def]; exact (iInf₂_le_of_le δ hδ0 (iInf_le _ hj)).trans hδle

/-- **Modular convergence to zero implies Luxemburg seminorm convergence to zero** on finite
measure spaces under asymptotic `Δ₂` whenever `Φ` is finite-valued and positive on `(0, ∞)`. -/
theorem tendsto_eLuxemburgNorm_zero_of_tendsto_orliczModular_zero {ι : Type*} {Φ : ℝ≥0 → ℝ≥0∞}
    (hΦ : IsYoungFunction Φ) (hΔ : SatisfiesAsympDelta2 Φ) (hfin : ∀ t : ℝ≥0, Φ t < ∞)
    (hpos : ∀ t : ℝ≥0, 0 < t → 0 < Φ t) {g : ι → α → E} {μ : Measure α} [IsFiniteMeasure μ]
    {l : Filter ι} (hmod : Tendsto (fun j ↦ orliczModular Φ (g j) μ) l (𝓝 0)) :
    Tendsto (fun j ↦ eLuxemburgNorm Φ (g j) μ) l (𝓝 0) := by
  obtain ⟨t₀, hmul⟩ := hΔ.exists_mul_le hΦ
  refine tendsto_eLuxemburgNorm_zero_of_forall_tendsto_lintegral_div_zero fun ε hε ↦ ?_
  obtain ⟨A, hA⟩ := hmul ε⁻¹
  rw [ENNReal.tendsto_nhds_zero]; intro r hr
  obtain ⟨δ, hδ0, hδ1, hδ_b⟩ :=
    exists_nnreal_pos_mul_le (ENNReal.mul_lt_top (hfin 1) (measure_lt_top μ univ)) hr
  have hφ_le : Φ δ ≤ (δ : ℝ≥0∞) * Φ 1 := by simpa only [mul_one] using hΦ.map_mul_le hδ1 1
  have hδ_small : Φ δ * μ univ ≤ r / 2 :=
    ((mul_le_mul_of_nonneg_right hφ_le zero_le).trans_eq (mul_assoc _ _ _)).trans hδ_b
  have hPhi_pos : 0 < (Φ (ε * δ)).toNNReal :=
    ENNReal.toNNReal_pos (hpos _ (mul_pos hε hδ0)).ne' (hfin _).ne
  let B : ℝ≥0 := A + (Φ (t₀ / ε)).toNNReal / (Φ (ε * δ)).toNNReal
  have hpt : ∀ t : ℝ≥0, Φ (t / ε) ≤ Φ δ + (B : ℝ≥0∞) * Φ t := fun t ↦ by
    rcases le_or_gt t (ε * δ) with hle | hgt
    · exact (hΦ.monotone ((div_le_iff₀' hε).2 hle)).trans le_self_add
    · rcases le_total t₀ t with ht0 | ht0
      · exact ((by simpa [div_eq_inv_mul] using hA t ht0 : Φ (t / ε) ≤ (A : ℝ≥0∞) * Φ t).trans
          (mul_le_mul_of_nonneg_right (ENNReal.coe_le_coe.2 le_self_add) zero_le)).trans le_add_self
      · have hc := ENNReal.coe_le_coe.2 ((div_mul_cancel₀ (Φ (t₀ / ε)).toNNReal hPhi_pos.ne').ge)
        rw [ENNReal.coe_mul, ENNReal.coe_toNNReal (hfin _).ne,
          ENNReal.coe_toNNReal (hfin _).ne] at hc
        exact (((hΦ.monotone (div_le_div_of_nonneg_right ht0 zero_le)).trans
          (hc.trans (mul_le_mul_of_nonneg_left (hΦ.monotone hgt.le) zero_le))).trans
          (mul_le_mul_of_nonneg_right (ENNReal.coe_le_coe.2 le_add_self) zero_le)).trans le_add_self
  have hmod_lim : Tendsto (fun j ↦ (B : ℝ≥0∞) * orliczModular Φ (g j) μ) l (𝓝 0) := by
    simpa [mul_zero] using ENNReal.Tendsto.const_mul hmod (Or.inr ENNReal.coe_ne_top)
  filter_upwards [(ENNReal.tendsto_nhds_zero.1 hmod_lim) (r / 2) (ENNReal.half_pos hr.ne')]
    with j hj
  refine (lintegral_mono fun x ↦ hpt ‖g j x‖₊).trans ?_
  rw [lintegral_add_left measurable_const, lintegral_const,
    lintegral_const_mul' _ _ ENNReal.coe_ne_top, ← orliczModular_def]
  exact (add_le_add hδ_small hj).trans_eq (ENNReal.add_halves r)

/-- **Absolute continuity of the Luxemburg seminorm under asymptotic `Δ₂`**: if `MemOrlicz Φ f μ`
and `μ (s j) → 0` on a finite measure space, then `eLuxemburgNorm Φ ((s j).indicator f) μ → 0`. -/
theorem tendsto_eLuxemburgNorm_indicator_zero {ι : Type*} {Φ : ℝ≥0 → ℝ≥0∞}
    (hΦ : IsYoungFunction Φ) (hΔ : SatisfiesAsympDelta2 Φ) (hfin : ∀ t : ℝ≥0, Φ t < ∞)
    {f : α → E} {μ : Measure α} [IsFiniteMeasure μ] (hf : MemOrlicz Φ f μ)
    {s : ι → Set α} {l : Filter ι} (hs : Tendsto (fun j ↦ μ (s j)) l (𝓝 0)) :
    Tendsto (fun j ↦ eLuxemburgNorm Φ ((s j).indicator f) μ) l (𝓝 0) := by
  refine tendsto_eLuxemburgNorm_zero_of_forall_tendsto_lintegral_div_zero fun ε _ ↦ ?_
  have hset := tendsto_setLIntegral_zero (lintegral_div_lt_top_of_memOrlicz hΦ hΔ hfin hf ε).ne hs
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hset (fun _ ↦ zero_le)
    fun j ↦ (lintegral_mono (g := (toMeasurable μ (s j)).indicator fun y ↦ Φ (‖f y‖₊ / ε))
      fun x ↦ by
        by_cases hx : x ∈ s j
        · simp [hx, indicator_of_mem (subset_toMeasurable μ (s j) hx)]
        · simp [hx, hΦ.map_zero]).trans_eq (by
          rw [lintegral_indicator (measurableSet_toMeasurable μ (s j)),
            Measure.restrict_toMeasurable (measure_ne_top μ (s j))])

/-- **Tail truncation convergence in Luxemburg seminorm**: on a finite measure space under
asymptotic `Δ₂`, `eLuxemburgNorm Φ ({x | B < ‖f x‖}.indicator f) μ → 0` as `B → ∞`. -/
theorem tendsto_eLuxemburgNorm_indicator_tail_zero {Φ : ℝ≥0 → ℝ≥0∞} (hΦ : IsYoungFunction Φ)
    (hΔ : SatisfiesAsympDelta2 Φ) (hfin : ∀ t : ℝ≥0, Φ t < ∞) {f : α → E} {μ : Measure α}
    [IsFiniteMeasure μ] (hf : MemOrlicz Φ f μ) :
    Tendsto (fun B : ℝ ↦ eLuxemburgNorm Φ ({x | B < ‖f x‖}.indicator f) μ) atTop (𝓝 0) := by
  refine tendsto_eLuxemburgNorm_indicator_zero hΦ hΔ hfin hf ?_
  let g := hf.aestronglyMeasurable.mk f
  have hmeas_eq : ∀ B : ℝ, μ {x | B < ‖f x‖} = μ {x | B < ‖g x‖} := fun B ↦
    measure_congr (hf.aestronglyMeasurable.ae_eq_mk.mono fun _ hx ↦ by
      dsimp only [mem_ofPred_eq]; rw [hx])
  have hInter : ⋂ n : ℕ, {x | (n : ℝ) < ‖g x‖} = ∅ := by
    ext x; simp only [mem_iInter, mem_ofPred_eq, mem_empty_iff_false, iff_false, not_forall, not_lt]
    exact exists_nat_ge ‖g x‖
  have hnat : Tendsto (fun n : ℕ ↦ μ {x | (n : ℝ) < ‖g x‖}) atTop (𝓝 0) := by
    have hconv := tendsto_measure_iInter_atTop
      (fun n : ℕ ↦ (measurableSet_lt measurable_const
        hf.aestronglyMeasurable.stronglyMeasurable_mk.norm.measurable).nullMeasurableSet)
      (fun m n hmn x (hx : (n : ℝ) < ‖g x‖) ↦ (Nat.cast_le.2 hmn).trans_lt hx)
      ⟨0, measure_ne_top μ _⟩
    rwa [hInter, measure_empty] at hconv
  rw [ENNReal.tendsto_nhds_zero] at hnat ⊢; intro ε hε
  obtain ⟨N, hN⟩ := eventually_atTop.1 (hnat ε hε)
  filter_upwards [eventually_ge_atTop (N : ℝ)] with B hB
  rw [hmeas_eq]
  have hsub : {x | B < ‖g x‖} ⊆ {x | (N : ℝ) < ‖g x‖} := fun _ (hx : B < ‖g _‖) ↦ hB.trans_lt hx
  exact (measure_mono hsub).trans (hN N le_rfl)

/-- **Dominated convergence in Luxemburg seminorm under convergence in measure**. -/
theorem tendsto_eLuxemburgNorm_smul_zero_of_tendstoInMeasure [NormedField 𝕜] [NormedSpace 𝕜 E]
    {ι : Type*} {Φ : ℝ≥0 → ℝ≥0∞} (hΦ : IsYoungFunction Φ) (hΔ : SatisfiesAsympDelta2 Φ)
    (hfin : ∀ t : ℝ≥0, Φ t < ∞) {f : α → E} {μ : Measure α} [IsFiniteMeasure μ]
    (hf : MemOrlicz Φ f μ) {g : ι → α → 𝕜} {l : Filter ι} {M : ℝ≥0}
    (hM : ∀ᶠ j in l, ∀ᵐ x ∂μ, ‖g j x‖₊ ≤ M) (hg : TendstoInMeasure μ g l 0) :
    Tendsto (fun j ↦ eLuxemburgNorm Φ (fun x ↦ g j x • f x) μ) l (𝓝 0) := by
  refine tendsto_eLuxemburgNorm_zero_of_forall_tendsto_lintegral_div_zero fun ε hε ↦ ?_
  rw [ENNReal.tendsto_nhds_zero]; intro r hr
  obtain ⟨δ, hδ0, hδ1, hδ_bound⟩ :=
    exists_nnreal_pos_mul_le (lintegral_div_lt_top_of_memOrlicz hΦ hΔ hfin hf ε) hr
  have hI_M_fin : ∫⁻ x, Φ (M * ‖f x‖₊ / ε) ∂μ ≠ ∞ := by
    rcases eq_or_ne M 0 with rfl | hM0
    · simp [hΦ.map_zero]
    · exact (show (fun x ↦ Φ (M * ‖f x‖₊ / ε)) = fun x ↦ Φ (‖f x‖₊ / (ε / M)) by
        ext x; congr 1; field_simp [hM0, hε.ne']) ▸
        (lintegral_div_lt_top_of_memOrlicz hΦ hΔ hfin hf (ε / M)).ne
  have hmeas_zero : Tendsto (fun j ↦ μ {x | (δ : ℝ) < ‖g j x‖}) l (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (hg (δ : ℝ≥0∞) (ENNReal.coe_pos.2 hδ0)) (fun _ ↦ zero_le) fun j ↦
      measure_mono fun x (hx : (δ : ℝ) < ‖g j x‖) ↦ by
        change (δ : ℝ≥0∞) ≤ edist (g j x) (0 : 𝕜)
        rw [eDist_eq_eNorm_sub, sub_zero, eNorm_eq_nnNorm, ENNReal.coe_le_coe]; exact_mod_cast hx.le
  have hset_zero := tendsto_setLIntegral_zero hI_M_fin hmeas_zero
  filter_upwards [hM, (ENNReal.tendsto_nhds_zero.1 hset_zero) (r / 2)
    (ENNReal.half_pos hr.ne')] with j hMj hsetj
  set A := toMeasurable μ {x | (δ : ℝ) < ‖g j x‖}
  have hpt : ∀ᵐ x ∂μ, Φ (‖g j x • f x‖₊ / ε) ≤
      (δ : ℝ≥0∞) * Φ (‖f x‖₊ / ε) + A.indicator (fun y ↦ Φ (M * ‖f y‖₊ / ε)) x := by
    filter_upwards [hMj] with x hx; rw [nnNorm_smul]
    by_cases hgx : (δ : ℝ) < ‖g j x‖
    · rw [indicator_of_mem (subset_toMeasurable μ {y | (δ : ℝ) < ‖g j y‖} hgx)]
      exact (hΦ.monotone (div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_right hx zero_le) zero_le)).trans le_add_self
    · have hle : ‖g j x‖₊ ≤ δ := by rw [not_lt] at hgx; exact_mod_cast hgx
      exact ((hΦ.monotone (mul_div_assoc ‖g j x‖₊ ‖f x‖₊ ε ▸
        mul_le_mul_of_nonneg_right hle zero_le)).trans (hΦ.map_mul_le hδ1 _)).trans le_self_add
  have hae_left : AEMeasurable (fun x ↦ (δ : ℝ≥0∞) * Φ (‖f x‖₊ / ε)) μ :=
    (hΦ.measurable.comp_aemeasurable
      (hf.aestronglyMeasurable.nnNorm.aemeasurable.div_const ε)).const_mul _
  refine (lintegral_mono_ae hpt).trans ?_
  rw [lintegral_add_left' hae_left, lintegral_const_mul' _ _ ENNReal.coe_ne_top,
    lintegral_indicator (measurableSet_toMeasurable μ _),
    Measure.restrict_toMeasurable (measure_ne_top μ _)]
  exact (add_le_add hδ_bound hsetj).trans_eq (ENNReal.add_halves r)

/-- **Dominated convergence in Luxemburg seminorm under almost-everywhere convergence**. -/
theorem tendsto_eLuxemburgNorm_smul_zero_of_tendsto_ae [NormedField 𝕜] [NormedSpace 𝕜 E]
    {Φ : ℝ≥0 → ℝ≥0∞} (hΦ : IsYoungFunction Φ) (hΔ : SatisfiesAsympDelta2 Φ)
    (hfin : ∀ t : ℝ≥0, Φ t < ∞) {f : α → E} {μ : Measure α} [IsFiniteMeasure μ]
    (hf : MemOrlicz Φ f μ) {g : ℕ → α → 𝕜} {M : ℝ≥0}
    (hg_meas : ∀ j, AEStronglyMeasurable (g j) μ) (hM : ∀ᶠ j in atTop, ∀ᵐ x ∂μ, ‖g j x‖₊ ≤ M)
    (hg : ∀ᵐ x ∂μ, Tendsto (fun j ↦ g j x) atTop (𝓝 0)) :
    Tendsto (fun j ↦ eLuxemburgNorm Φ (fun x ↦ g j x • f x) μ) atTop (𝓝 0) :=
  tendsto_eLuxemburgNorm_smul_zero_of_tendstoInMeasure hΦ hΔ hfin hf hM
    (tendstoInMeasure_of_tendsto_ae hg_meas hg)

end RealYoungAndAsympDelta2

section KolodziejWeightsAndSinnamon

/-- Asymptotic two-sided positive equivalence `u ≍_{+∞} v` of real-valued profiles. -/
def AsympEquivPos (u v : ℝ → ℝ) : Prop :=
  ∃ (c₁ c₂ T : ℝ), 0 < c₁ ∧ 0 < c₂ ∧ ∀ t ≥ T, c₁ * v t ≤ u t ∧ u t ≤ c₂ * v t

/-- Simp/grind equivalence characterization of `MeasureTheory.AsympEquivPos`. -/
@[simp, grind =]
theorem asympEquivPos_iff {u v : ℝ → ℝ} :
    AsympEquivPos u v ↔
      ∃ (c₁ c₂ T : ℝ), 0 < c₁ ∧ 0 < c₂ ∧ ∀ t ≥ T, c₁ * v t ≤ u t ∧ u t ≤ c₂ * v t := Iff.rfl

/-- Reflexivity of `MeasureTheory.AsympEquivPos`. -/
theorem AsympEquivPos.refl (u : ℝ → ℝ) : AsympEquivPos u u :=
  ⟨1, 1, 0, zero_lt_one, zero_lt_one, fun _ _ ↦ ⟨by rw [one_mul], by rw [one_mul]⟩⟩

/-- Symmetry of `MeasureTheory.AsympEquivPos`. -/
theorem AsympEquivPos.symm {u v : ℝ → ℝ} (h : AsympEquivPos u v) : AsympEquivPos v u :=
  let ⟨c₁, c₂, T, hc₁, hc₂, hT⟩ := h
  ⟨c₂⁻¹, c₁⁻¹, T, inv_pos.2 hc₂, inv_pos.2 hc₁, fun t ht ↦
    ⟨(inv_mul_le_iff₀ hc₂).2 (hT t ht).2, (le_inv_mul_iff₀ hc₁).2 (hT t ht).1⟩⟩

/-- Transitivity of `MeasureTheory.AsympEquivPos`. -/
theorem AsympEquivPos.trans {u v w : ℝ → ℝ} (huv : AsympEquivPos u v) (hvw : AsympEquivPos v w) :
    AsympEquivPos u w := by
  obtain ⟨c₁, c₂, T₁, hc₁, hc₂, hT₁⟩ := huv; obtain ⟨d₁, d₂, T₂, hd₁, hd₂, hT₂⟩ := hvw
  refine ⟨c₁ * d₁, c₂ * d₂, max T₁ T₂, mul_pos hc₁ hd₁, mul_pos hc₂ hd₂, fun t ht ↦ ?_⟩
  obtain ⟨hu1, hu2⟩ := hT₁ t ((le_max_left _ _).trans ht)
  obtain ⟨hv1, hv2⟩ := hT₂ t ((le_max_right _ _).trans ht)
  exact ⟨by rw [mul_assoc]; exact (mul_le_mul_of_nonneg_left hv1 hc₁.le).trans hu1,
    (hu2.trans (mul_le_mul_of_nonneg_left hv2 hc₂.le)).trans_eq (mul_assoc _ _ _).symm⟩

/-- The canonical logarithmic Orlicz profile `orliczProfile h t = t * h (log (e + t))`. -/
def orliczProfile (h : ℝ → ℝ) (t : ℝ) : ℝ := t * h (Real.log (Real.exp 1 + t))

/-- Definitional unfolding of `MeasureTheory.orliczProfile`. -/
theorem orliczProfile_def (h : ℝ → ℝ) :
    orliczProfile h = fun t : ℝ ↦ t * h (Real.log (Real.exp 1 + t)) := (rfl)

/-- Pointwise evaluation of `MeasureTheory.orliczProfile`. -/
@[simp, grind =]
theorem orliczProfile_apply (h : ℝ → ℝ) (t : ℝ) :
    orliczProfile h t = t * h (Real.log (Real.exp 1 + t)) := (rfl)

/-- Canonical convex Young weight `youngOfProfile h t = ∫ s in 0..t, h (log (e + max 0 s))`. -/
def youngOfProfile (h : ℝ → ℝ) (t : ℝ) : ℝ :=
  ∫ s in (0 : ℝ)..t, h (Real.log (Real.exp 1 + max 0 s))

/-- Definitional unfolding of `MeasureTheory.youngOfProfile`. -/
theorem youngOfProfile_def (h : ℝ → ℝ) :
    youngOfProfile h = fun t : ℝ ↦ ∫ s in (0 : ℝ)..t, h (Real.log (Real.exp 1 + max 0 s)) := (rfl)

/-- Pointwise evaluation of `MeasureTheory.youngOfProfile`. -/
@[simp, grind =]
theorem youngOfProfile_apply (h : ℝ → ℝ) (t : ℝ) :
    youngOfProfile h t = ∫ s in (0 : ℝ)..t, h (Real.log (Real.exp 1 + max 0 s)) := (rfl)

/-- **Kołodziej's Condition `(K)`** for real-valued Orlicz weights on `[0, ∞)`. -/
def IsKolodziejWeight (n : ℕ) (w : ℝ → ℝ) : Prop :=
  IsYoungFunction (ofRealYoung w) ∧ SatisfiesAsympDelta2 (ofRealYoung w) ∧
    (∀ t ≥ 0, 0 ≤ w t) ∧ Tendsto (fun t ↦ w t / t) atTop atTop ∧
    ∃ h : ℝ → ℝ, MonotoneOn h (Ici 1) ∧ (∀ t ≥ 1, 1 < h t) ∧
      IntegrableOn (fun t ↦ (h t) ^ (-(1 : ℝ) / (n : ℝ))) (Ioi 1) ∧
      AsympEquivPos w (orliczProfile h)

/-- Simp/grind equivalence characterization of `MeasureTheory.IsKolodziejWeight`. -/
@[simp, grind =]
theorem isKolodziejWeight_iff {n : ℕ} {w : ℝ → ℝ} :
    IsKolodziejWeight n w ↔
      IsYoungFunction (ofRealYoung w) ∧ SatisfiesAsympDelta2 (ofRealYoung w) ∧
        (∀ t ≥ 0, 0 ≤ w t) ∧ Tendsto (fun t ↦ w t / t) atTop atTop ∧
        ∃ h : ℝ → ℝ, MonotoneOn h (Ici 1) ∧ (∀ t ≥ 1, 1 < h t) ∧
          IntegrableOn (fun t ↦ (h t) ^ (-(1 : ℝ) / (n : ℝ))) (Ioi 1) ∧
          AsympEquivPos w (orliczProfile h) := Iff.rfl

private lemma log_exp_one_add_ge_one {t : ℝ} (ht : 0 ≤ t) : 1 ≤ Real.log (Real.exp 1 + t) :=
  (Real.log_exp 1).symm.trans_le (Real.log_le_log (Real.exp_pos 1) (le_add_of_nonneg_right ht))

private lemma log_exp_one_add_ge_of_exp_le {u t : ℝ} (hut : Real.exp u ≤ t) :
    u ≤ Real.log (Real.exp 1 + t) :=
  (Real.log_exp u).symm.trans_le
    (Real.log_le_log (Real.exp_pos u) (by linarith [Real.exp_pos (1 : ℝ)]))

private lemma ofRealYoung_le_mul_of_real {w : ℝ → ℝ} {K : ℝ} (hK : 0 ≤ K) {t : ℝ≥0}
    (h : w (2 * (t : ℝ)) ≤ K * w (t : ℝ)) :
    ofRealYoung w (2 * t) ≤ (Real.toNNReal K : ℝ≥0∞) * ofRealYoung w t := by
  rw [ofRealYoung_apply, ofRealYoung_apply, NNReal.coe_mul, NNReal.coe_ofNat,
    ← ENNReal.ofReal_coe_nnreal, Real.coe_toNNReal K hK, ← ENNReal.ofReal_mul hK]
  exact ENNReal.ofReal_le_ofReal h

/-- If `h : ℝ → ℝ` is monotone and positive on `[1, ∞)` with `∫_{1}^{∞} h(t)^{-1/n} dt < ∞`
(`1 ≤ n`), then `h t → ∞` as `t → ∞`. -/
theorem tendsto_atTop_of_monotoneOn_of_integrableOn_rpow_neg_inv {n : ℕ} (hn : 1 ≤ n)
    {h : ℝ → ℝ} (hmono : MonotoneOn h (Ici 1)) (hpos : ∀ t ≥ 1, 0 < h t)
    (hint : IntegrableOn (fun t ↦ (h t) ^ (-(1 : ℝ) / (n : ℝ))) (Ioi 1)) :
    Tendsto h atTop atTop := by
  have hn0 : (0 : ℝ) < n := Nat.cast_pos.2 hn
  rw [tendsto_atTop_atTop]; intro B; by_contra! hbdd
  set M := max 1 B
  have hc_pos : 0 < M ^ (-(1 : ℝ) / (n : ℝ)) :=
    Real.rpow_pos_of_pos (lt_of_lt_of_le zero_lt_one (le_max_left 1 B)) _
  have hconst_int : IntegrableOn (fun _ : ℝ ↦ M ^ (-(1 : ℝ) / (n : ℝ))) (Ioi (1 : ℝ)) := by
    refine hint.mono' aestronglyMeasurable_const ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    obtain ⟨s, hsgt, hsB⟩ := hbdd (max t 1)
    rw [Real.norm_of_nonneg hc_pos.le]
    exact Real.rpow_le_rpow_of_nonpos (hpos t ht.le)
      ((hmono ht.le ((le_max_right t 1).trans hsgt) ((le_max_left t 1).trans hsgt)).trans
        (hsB.le.trans (le_max_right 1 B)))
      (div_nonpos_of_nonpos_of_nonneg (by norm_num) hn0.le)
  have hvol := (integrableOn_const_iff).1 hconst_int |>.resolve_left (eNorm_ne_zero.2 hc_pos.ne')
  simp at hvol

/-- **Asymptotic `Δ₂` implies the logarithmic `log 2`-shift inequality**. -/
theorem exists_shift_of_satisfiesAsympDelta2 {w h : ℝ → ℝ} (hnn : ∀ t ≥ 0, 0 ≤ w t)
    (hΔ : SatisfiesAsympDelta2 (ofRealYoung w)) (hpos : ∀ u ≥ 1, 0 < h u)
    (hmono : MonotoneOn h (Ici 1)) (heq : AsympEquivPos w (orliczProfile h)) :
    ∃ C > 0, ∃ T ≥ 1, ∀ u ≥ T, h (u + Real.log 2) ≤ C * h u := by
  obtain ⟨K, t₀, hK⟩ := satisfiesAsympDelta2_iff.1 hΔ
  obtain ⟨c₁, c₂, T_eq, hc₁, hc₂, hTeq⟩ := asympEquivPos_iff.1 heq
  set K' : ℝ := max 1 (K : ℝ); have hK'0 : 0 < K' := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  set U : ℝ := max 2 (Real.log (Real.exp 1 + max 1 (max (t₀ : ℝ) T_eq)) + 1)
  refine ⟨K' * K' * c₂ / c₁, div_pos (mul_pos (mul_pos hK'0 hK'0) hc₂) hc₁, U,
    (by norm_num : (1 : ℝ) ≤ 2).trans (le_max_left _ _), fun u hu ↦ ?_⟩
  set s : ℝ := Real.exp u - Real.exp 1
  have hs_ge_max : max 1 (max (t₀ : ℝ) T_eq) ≤ s := by
    have := (Real.log_lt_iff_lt_exp (by positivity)).1 (by linarith [(le_max_right _ _).trans hu] :
      Real.log (Real.exp 1 + max 1 (max (t₀ : ℝ) T_eq)) < u)
    dsimp [s]; linarith
  have hs_pos : 0 < s := zero_lt_one.trans_le ((le_max_left _ _).trans hs_ge_max)
  have hs0 : (t₀ : ℝ) ≤ s := ((le_max_left _ _).trans (le_max_right _ _)).trans hs_ge_max
  have hsT : T_eq ≤ s := ((le_max_right _ _).trans (le_max_right _ _)).trans hs_ge_max
  have hlog_4s : u + Real.log 2 ≤ Real.log (Real.exp 1 + 4 * s) := by
    rw [← Real.log_exp u, ← Real.log_mul (Real.exp_pos u).ne' two_ne_zero]
    refine Real.log_le_log (by positivity) ?_
    have he2 : Real.exp 1 * 2 ≤ Real.exp u :=
      (by rw [show (2 : ℝ) = 1 + 1 by norm_num, Real.exp_add]; nlinarith [Real.add_one_le_exp 1,
        Real.exp_pos 1] : Real.exp 1 * 2 ≤ Real.exp 2).trans
        (Real.exp_le_exp.2 ((le_max_left _ _).trans hu))
    dsimp [s]; linarith
  have hw_step : ∀ r : ℝ, (t₀ : ℝ) ≤ r → 0 ≤ r → w (2 * r) ≤ K' * w r := fun r hr0 hr_nn ↦ by
    have hr_coe : (Real.toNNReal r : ℝ) = r := Real.coe_toNNReal r hr_nn
    have hle : ENNReal.ofReal (w (2 * r)) ≤ (K : ℝ≥0∞) * ENNReal.ofReal (w r) := by
      simpa [ofRealYoung_apply, hr_coe] using
        hK (Real.toNNReal r) (by exact_mod_cast (hr0.trans_eq hr_coe.symm))
    rw [← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_mul (NNReal.coe_nonneg K),
      ENNReal.ofReal_le_ofReal_iff (mul_nonneg (NNReal.coe_nonneg K) (hnn r hr_nn))] at hle
    exact hle.trans (mul_le_mul_of_nonneg_right (le_max_right 1 (K : ℝ)) (hnn r hr_nn))
  have hw_4s : w (4 * s) ≤ K' * K' * w s := by
    rw [show 4 * s = 2 * (2 * s) by ring, mul_assoc]
    exact (hw_step (2 * s) (by linarith) (by positivity)).trans
      (mul_le_mul_of_nonneg_left (hw_step s hs0 hs_pos.le) hK'0.le)
  have hlow := (hTeq (4 * s) (by linarith)).1; have hhigh := (hTeq s hsT).2
  rw [orliczProfile_apply] at hlow hhigh
  rw [show Real.log (Real.exp 1 + s) = u by
    rw [show Real.exp 1 + s = Real.exp u by dsimp [s]; ring, Real.log_exp]] at hhigh
  have hu_log2_ge1 : (1 : ℝ) ≤ u + Real.log 2 := by
    linarith [Real.log_nonneg one_le_two, (le_max_left _ _).trans hu]
  have hmono_step := hmono (mem_Ici.2 hu_log2_ge1) (mem_Ici.2 (hu_log2_ge1.trans hlog_4s)) hlog_4s
  have chain : c₁ * (4 * s * h (u + Real.log 2)) ≤ K' * K' * (c₂ * (s * h u)) :=
    ((by gcongr : c₁ * (4 * s * h (u + Real.log 2)) ≤
      c₁ * (4 * s * h (Real.log (Real.exp 1 + 4 * s)))).trans (hlow.trans hw_4s)).trans (by gcongr)
  rw [div_mul_eq_mul_div, le_div_iff₀ hc₁]
  refine le_of_mul_le_mul_left (a := s) ?_ hs_pos
  have h1 : 4 * (s * (h (u + Real.log 2) * c₁)) = c₁ * (4 * s * h (u + Real.log 2)) := by ring
  have h2 : K' * K' * (c₂ * (s * h u)) = s * (K' * K' * c₂ * h u) := by ring
  linarith [mul_nonneg hs_pos.le (mul_nonneg (hpos _ hu_log2_ge1).le hc₁.le)]

/-- **Iterating the `log 2`-shift gives the general exponential shift inequality**. -/
theorem exists_general_shift_of_log_two_shift {h : ℝ → ℝ} (hmono : MonotoneOn h (Ici 1))
    (hpos : ∀ u ≥ 1, 0 < h u) {C₁ T₁ : ℝ} (hT₁ : 1 ≤ T₁)
    (hshift : ∀ u ≥ T₁, h (u + Real.log 2) ≤ C₁ * h u) :
    ∃ C₂ > 0, ∃ β > 0, ∀ u ≥ T₁, ∀ r ≥ 0, h (u + r) ≤ C₂ * Real.exp (β * r) * h u := by
  set C := max 2 C₁; have hC0 : 0 < C := lt_of_lt_of_le two_pos (le_max_left 2 C₁)
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hiter : ∀ (m : ℕ) {u : ℝ}, T₁ ≤ u → h (u + (m : ℝ) * Real.log 2) ≤ C ^ m * h u := by
    intro m; induction m with
    | zero => intro u _; simp
    | succ m ih =>
      intro u hu; push_cast
      rw [show u + ((m : ℝ) + 1) * Real.log 2 = (u + (m : ℝ) * Real.log 2) + Real.log 2 by ring,
        pow_succ', mul_assoc]
      have hu_m : T₁ ≤ u + (m : ℝ) * Real.log 2 :=
        hu.trans (le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg m) hlog2.le))
      exact ((hshift _ hu_m).trans (mul_le_mul_of_nonneg_right (le_max_right 2 C₁)
        (hpos _ (hT₁.trans hu_m)).le)).trans (mul_le_mul_of_nonneg_left (ih hu) hC0.le)
  set β : ℝ := Real.log C / Real.log 2
  have hlogC : 0 < Real.log C := Real.log_pos (lt_of_lt_of_le one_lt_two (le_max_left 2 C₁))
  refine ⟨C, hC0, β, div_pos hlogC hlog2, fun u hu r hr ↦ ?_⟩
  let k : ℕ := ⌊r / Real.log 2⌋₊ + 1
  have hr_le : r ≤ (k : ℝ) * Real.log 2 :=
    (div_le_iff₀ hlog2).1 (by dsimp [k]; push_cast; exact (Nat.lt_floor_add_one _).le)
  have hk_upper : ((k : ℝ) - 1) * Real.log 2 ≤ r := by
    dsimp [k]; push_cast; rw [add_sub_cancel_right]
    exact (le_div_iff₀ hlog2).1 (Nat.floor_le (div_nonneg hr hlog2.le))
  have hur1 : 1 ≤ u + r := by linarith
  have hpow_le : C ^ k ≤ C * Real.exp (β * r) := by
    rw [← Real.rpow_natCast C k, Real.rpow_def_of_pos hC0, ← Real.exp_log hC0, ← Real.exp_add,
      Real.log_exp]
    refine Real.exp_le_exp.2 ?_
    have hβ_eq : Real.log C * ((k : ℝ) - 1) ≤ β * r := by
      rw [show β * r = (Real.log C / Real.log 2) * r from rfl, div_mul_eq_mul_div,
        le_div_iff₀ hlog2, mul_assoc]
      exact mul_le_mul_of_nonneg_left hk_upper hlogC.le
    linarith
  exact ((hmono (mem_Ici.2 hur1) (mem_Ici.2 (hur1.trans (add_le_add_right hr_le u)))
    (add_le_add_right hr_le u)).trans (hiter k hu)).trans
    (mul_le_mul_of_nonneg_right hpow_le (hpos u (hT₁.trans hu)).le)

/-- **Canonical Young-weight realization (`youngOfProfile`)** satisfying Condition `(K)` and
`AsympEquivPos (youngOfProfile h) (orliczProfile h)`. -/
theorem isKolodziejWeight_youngOfProfile {n : ℕ} (hn : 1 ≤ n) {h : ℝ → ℝ}
    (hmono : MonotoneOn h (Ici 1)) (hgt1 : ∀ u ≥ 1, 1 < h u)
    (hint : IntegrableOn (fun u ↦ (h u) ^ (-(1 : ℝ) / (n : ℝ))) (Ioi 1))
    {C₁ T₁ : ℝ} (hT₁ : 1 ≤ T₁) (hshift : ∀ u ≥ T₁, h (u + Real.log 2) ≤ C₁ * h u) :
    ConvexOn ℝ (Ici 0) (youngOfProfile h) ∧ Continuous (youngOfProfile h) ∧
      IsKolodziejWeight n (youngOfProfile h) ∧
      AsympEquivPos (youngOfProfile h) (orliczProfile h) := by
  let φ : ℝ → ℝ := fun s ↦ h (Real.log (Real.exp 1 + max 0 s))
  have hφ_mono : Monotone φ := fun a b hab ↦ hmono (log_exp_one_add_ge_one (le_max_left 0 a))
    (log_exp_one_add_ge_one (le_max_left 0 b))
    (Real.log_le_log (by positivity) (add_le_add_right (max_le_max_left 0 hab) _))
  have hφ_pos : ∀ s, 0 < φ s := fun s ↦
    zero_lt_one.trans (hgt1 _ (log_exp_one_add_ge_one (le_max_left 0 s)))
  have hφ_int : ∀ a b : ℝ, IntervalIntegrable φ volume a b :=
    fun a b ↦ (hφ_mono.monotoneOn _).intervalIntegrable
  have hcont : Continuous (youngOfProfile h) := by
    rw [youngOfProfile_def]; exact intervalIntegral.continuous_primitive hφ_int 0
  have hconv : ConvexOn ℝ (Ici 0) (youngOfProfile h) := by
    rw [convexOn_iff_slope_mono_adjacent]; refine ⟨convex_Ici 0, fun x y z _ _ hxy hyz ↦ ?_⟩
    have hsub : ∀ a b, youngOfProfile h b - youngOfProfile h a = ∫ s in a..b, φ s := fun a b ↦ by
      simp only [youngOfProfile_apply]
      rw [← intervalIntegral.integral_add_adjacent_intervals (hφ_int 0 a) (hφ_int a b),
        add_sub_cancel_left]
    have hupper := (intervalIntegral.integral_mono_on hxy.le (hφ_int x y) intervalIntegrable_const
      fun s hs ↦ hφ_mono hs.2).trans_eq (by simp : ∫ _ in x..y, φ y = (y - x) * φ y)
    have hlower := (by simp : (z - y) * φ y = ∫ _ in y..z, φ y).trans_le
      (intervalIntegral.integral_mono_on hyz.le intervalIntegrable_const (hφ_int y z)
        fun s hs ↦ hφ_mono hs.1)
    rw [hsub x y, hsub y z, div_le_iff₀ (sub_pos.2 hxy), div_mul_eq_mul_div,
      le_div_iff₀ (sub_pos.2 hyz)]; nlinarith
  have hnn : ∀ t ≥ 0, 0 ≤ youngOfProfile h t := fun t ht ↦
    intervalIntegral.integral_nonneg ht fun s _ ↦ (hφ_pos s).le
  have hbounds : ∀ t ≥ 0, (t / 2) * h (Real.log (Real.exp 1 + t / 2)) ≤ youngOfProfile h t ∧
      youngOfProfile h t ≤ t * h (Real.log (Real.exp 1 + t)) := fun t ht ↦ by
    refine ⟨?_, (intervalIntegral.integral_mono_on ht (hφ_int 0 t) intervalIntegrable_const
      fun s hs ↦ hφ_mono hs.2).trans_eq (by simp [φ, max_eq_right ht])⟩
    have hsplit : youngOfProfile h t = (∫ s in (0 : ℝ)..(t / 2), φ s) + ∫ s in (t / 2)..t, φ s := by
      rw [youngOfProfile_apply,
        ← intervalIntegral.integral_add_adjacent_intervals (hφ_int 0 (t / 2)) (hφ_int (t / 2) t)]
    have h1 : 0 ≤ ∫ s in (0 : ℝ)..(t / 2), φ s :=
      intervalIntegral.integral_nonneg (by positivity) fun s _ ↦ (hφ_pos s).le
    have h2 : (t / 2) * φ (t / 2) ≤ ∫ s in (t / 2)..t, φ s :=
      (by rw [intervalIntegral.integral_const, smul_eq_mul]; ring :
        (t / 2) * φ (t / 2) = ∫ _ in (t / 2)..t, φ (t / 2)).trans_le
        (intervalIntegral.integral_mono_on (by linarith) intervalIntegrable_const
          (hφ_int (t / 2) t) fun s hs ↦ hφ_mono hs.1)
    have hφ_half : φ (t / 2) = h (Real.log (Real.exp 1 + t / 2)) := by
      dsimp [φ]; rw [max_eq_right (by positivity)]
    rw [hφ_half] at h2; linarith
  have hsup : Tendsto (fun t ↦ youngOfProfile h t / t) atTop atTop := by
    have htend_h := tendsto_atTop_of_monotoneOn_of_integrableOn_rpow_neg_inv hn hmono
      (fun u hu ↦ zero_lt_one.trans (hgt1 u hu)) hint
    rw [tendsto_atTop_atTop] at htend_h ⊢; intro B; obtain ⟨U, hU⟩ := htend_h (2 * max 1 B)
    refine ⟨max 1 (2 * Real.exp U), fun t ht ↦ ?_⟩
    have ht0 : 0 < t := zero_lt_one.trans_le ((le_max_left _ _).trans ht)
    have htU := log_exp_one_add_ge_of_exp_le (u := U) (t := t / 2)
      (by linarith [(le_max_right 1 (2 * Real.exp U)).trans ht])
    rw [le_div_iff₀ ht0]; nlinarith [(hbounds t ht0.le).1, hU _ htU, le_max_right 1 B]
  have hyoung := isYoungFunction_ofRealYoung_of_superlinear
    (by simp [youngOfProfile_apply]) hconv hcont.continuousOn hnn hsup
  set T_asymp : ℝ := max 1 (2 * Real.exp T₁)
  have hh_double : ∀ r : ℝ, T₁ ≤ Real.log (Real.exp 1 + r) → 0 ≤ r →
      h (Real.log (Real.exp 1 + 2 * r)) ≤ max 1 C₁ * h (Real.log (Real.exp 1 + r)) :=
    fun r hrT hr0 ↦ by
      have hlog : Real.log (Real.exp 1 + 2 * r) ≤ Real.log (Real.exp 1 + r) + Real.log 2 := by
        rw [← Real.log_mul (by positivity) two_ne_zero]
        exact Real.log_le_log (by positivity) (by linarith [Real.exp_pos (1 : ℝ)])
      exact (hmono (mem_Ici.2 (log_exp_one_add_ge_one (by positivity)))
        (mem_Ici.2 ((log_exp_one_add_ge_one (by positivity)).trans hlog)) hlog).trans
        ((hshift _ hrT).trans (mul_le_mul_of_nonneg_right (le_max_right 1 C₁)
          (zero_lt_one.trans (hgt1 _ (hT₁.trans hrT))).le))
  have hlow_prof : ∀ t ≥ T_asymp,
      (2 * max 1 C₁)⁻¹ * orliczProfile h t ≤ youngOfProfile h t := fun t ht ↦ by
    have ht0 : 0 ≤ t := zero_le_one.trans ((le_max_left _ _).trans ht)
    have hu_ge := log_exp_one_add_ge_of_exp_le (u := T₁) (t := t / 2)
      (by linarith [(le_max_right 1 (2 * Real.exp T₁)).trans ht])
    have hC1pos : (0 : ℝ) < 2 * max 1 C₁ := by positivity
    rw [inv_mul_le_iff₀ hC1pos, orliczProfile_apply]
    have hh_up := hh_double (t / 2) hu_ge (by positivity)
    rw [show 2 * (t / 2) = t by ring] at hh_up
    nlinarith [mul_le_mul_of_nonneg_left hh_up ht0,
      mul_le_mul_of_nonneg_left (hbounds t ht0).1 hC1pos.le]
  have hasymp : AsympEquivPos (youngOfProfile h) (orliczProfile h) :=
    ⟨(2 * max 1 C₁)⁻¹, 1, T_asymp, by positivity, zero_lt_one, fun t ht ↦
      ⟨hlow_prof t ht, by
        simpa [orliczProfile_apply] using
          (hbounds t (zero_le_one.trans ((le_max_left _ _).trans ht))).2⟩⟩
  have hΔ2 : SatisfiesAsympDelta2 (ofRealYoung (youngOfProfile h)) := by
    refine ⟨Real.toNNReal (4 * max 1 C₁ * max 1 C₁), Real.toNNReal T_asymp, fun t ht ↦ ?_⟩
    have ht_real : T_asymp ≤ (t : ℝ) :=
      (Real.coe_toNNReal T_asymp (by positivity)) ▸ NNReal.coe_le_coe.2 ht
    have hu_ge := log_exp_one_add_ge_of_exp_le (u := T₁) (t := (t : ℝ))
      (by linarith [(le_max_right 1 (2 * Real.exp T₁)).trans ht_real, Real.exp_pos T₁])
    have hC1pos : (0 : ℝ) < 2 * max 1 C₁ := by positivity
    have hprof_le : (t : ℝ) * h (Real.log (Real.exp 1 + (t : ℝ))) ≤
        (2 * max 1 C₁) * youngOfProfile h (t : ℝ) := by
      simpa [orliczProfile_apply] using (inv_mul_le_iff₀ hC1pos).1 (hlow_prof (t : ℝ) ht_real)
    exact ofRealYoung_le_mul_of_real (by positivity) (by
      nlinarith [(hbounds (2 * (t : ℝ)) (by positivity)).2,
        mul_le_mul_of_nonneg_left (hh_double (t : ℝ) hu_ge t.coe_nonneg)
          (by positivity : (0 : ℝ) ≤ 2 * (t : ℝ)),
        mul_le_mul_of_nonneg_left hprof_le hC1pos.le])
  exact ⟨hconv, hcont, ⟨hyoung, hΔ2, hnn, hsup, ⟨h, hmono, hgt1, hint, hasymp⟩⟩, hasymp⟩

private lemma exists_slowly_growing_multiplier_on_Ioi {f : ℝ → ℝ}
    (hf_nn : ∀ t ≥ 1, 0 ≤ f t) (hf_int : IntegrableOn f (Ioi 1)) :
    ∃ g : ℝ → ℝ, MonotoneOn g (Ici 1) ∧ (∀ t ≥ 1, 1 ≤ g t) ∧ Tendsto g atTop atTop ∧
      IntegrableOn (fun t ↦ f t * g t) (Ioi 1) := by
  have htend_tail : Tendsto (fun T : ℝ ↦ ∫ t in Ioi T, f t) atTop (𝓝 0) :=
    tendsto_integral_Ioi_zero tendsto_id
  have hex_T : ∀ m : ℕ, ∃ T : ℝ, 1 ≤ T ∧ ∫ t in Ioi T, f t ≤ (1 / 2 : ℝ) ^ m := fun m ↦ by
    obtain ⟨T, hTm, hT1⟩ := ((Metric.tendsto_nhds.1 htend_tail _
      (by positivity : (0 : ℝ) < (1 / 2 : ℝ) ^ m)).and (eventually_ge_atTop (1 : ℝ))).exists
    rw [Real.dist_eq, sub_zero, abs_of_nonneg
      (setIntegral_nonneg measurableSet_Ioi fun t (ht : T < t) ↦ hf_nn t (hT1.trans ht.le))] at hTm
    exact ⟨T, hT1, hTm.le⟩
  choose T_raw hT_raw_ge1 hT_raw_int using hex_T
  let T : ℕ → ℝ := fun m ↦ Nat.rec (max 1 (T_raw 0)) (fun k prev ↦ max (prev + 1) (T_raw (k + 1))) m
  have hT_ge1 : ∀ m, 1 ≤ T m := fun m ↦ by
    induction m with
    | zero => exact le_max_left 1 _
    | succ k ih => exact ih.trans ((le_add_of_nonneg_right zero_le_one).trans (le_max_left _ _))
  have hT_step : ∀ m, T m + 1 ≤ T (m + 1) := fun _ ↦ le_max_left _ _
  have hT_mono : Monotone T := monotone_nat_of_le_succ fun m ↦
    (le_add_of_nonneg_right zero_le_one).trans (hT_step m)
  have hT_int : ∀ m, ∫ t in Ioi (T m), f t ≤ (1 / 2 : ℝ) ^ m := fun m ↦
    (setIntegral_mono_set (hf_int.mono_set (Ioi_subset_Ioi (hT_raw_ge1 m)))
      ((ae_restrict_mem measurableSet_Ioi).mono fun t (ht : T_raw m < t) ↦
        hf_nn t ((hT_raw_ge1 m).trans ht.le))
      (Eventually.of_forall fun t (ht : T m < t) ↦
        (by cases m <;> exact le_max_right _ _ : T_raw m ≤ T m).trans_lt ht)).trans (hT_raw_int m)
  have hT_nat_le : ∀ m : ℕ, (m : ℝ) ≤ T m := fun m ↦ by
    induction m with
    | zero => simp [(zero_le_one : (0 : ℝ) ≤ 1).trans (hT_ge1 0)]
    | succ k ih => push_cast; linarith [hT_step k]
  let idx : ℝ → ℕ := fun t ↦ sInf {m : ℕ | t ≤ T m}
  have hidx_spec : ∀ t : ℝ, t ≤ T (idx t) := fun t ↦
    Nat.sInf_mem (s := {m : ℕ | t ≤ T m})
      (let ⟨m, hm⟩ := exists_nat_ge t; ⟨m, hm.trans (hT_nat_le m)⟩)
  have hidx_min : ∀ (t : ℝ) (m : ℕ), t ≤ T m → idx t ≤ m :=
    fun _ _ hm ↦ Nat.sInf_le (s := {n : ℕ | _ ≤ T n}) hm
  let g : ℝ → ℝ := fun t ↦ (idx t : ℝ) + 1
  have hg_mono : Monotone g := fun a b hab ↦
    add_le_add_left (Nat.cast_le.2 (hidx_min a (idx b) (hab.trans (hidx_spec b)))) 1
  have hg_atTop : Tendsto g atTop atTop := by
    rw [tendsto_atTop_atTop]; intro B; obtain ⟨M, hM⟩ := exists_nat_ge B
    refine ⟨T (M + 1) + 1, fun t ht ↦ ?_⟩
    have hfind_ge : M + 1 ≤ idx t := by by_contra! hlt; linarith [hidx_spec t, hT_mono hlt.le]
    dsimp only [g]; linarith [show (M : ℝ) + 1 ≤ (idx t : ℝ) by exact_mod_cast hfind_ge]
  let S : ℕ → Set ℝ := fun m ↦ match m with | 0 => Ioc 1 (T 0) | k + 1 => Ioc (T k) (T (k + 1))
  have hUnion : (⋃ m : ℕ, S m) = Ioi (1 : ℝ) := by
    ext x; simp only [mem_iUnion, mem_Ioi]; constructor
    · rintro ⟨m, hm⟩; cases m with | zero => exact hm.1 | succ k => exact (hT_ge1 k).trans_lt hm.1
    · intro hx1; rcases le_or_gt x (T 0) with hx0 | hx0_lt
      · exact ⟨(0 : ℕ), hx1, hx0⟩
      · obtain ⟨j, hj⟩ := Nat.exists_eq_add_one.2
          (Nat.pos_of_ne_zero fun h0 ↦ hx0_lt.not_ge (h0 ▸ hidx_spec x))
        exact ⟨j + 1, by by_contra hnot; have := hidx_min x j (not_lt.1 hnot); omega,
          hj ▸ hidx_spec x⟩
  have hSm_sub : ∀ m, S m ⊆ Ioi (1 : ℝ) := fun m _ hx ↦ hUnion ▸ mem_iUnion.2 ⟨m, hx⟩
  have hSm_val : ∀ m, ∀ x ∈ S m, g x = (m : ℝ) + 1 := fun m x hx ↦ by
    cases m with
    | zero => dsimp only [g]; rw [Nat.eq_zero_of_le_zero (hidx_min x 0 hx.2)]
    | succ k =>
      have hfind_eq : idx x = k + 1 := le_antisymm (hidx_min x (k + 1) hx.2) (by
        by_contra! hlt; exact hx.1.not_ge ((hidx_spec x).trans (hT_mono (Nat.lt_succ_iff.1 hlt))))
      dsimp only [g]; rw [hfind_eq]
  have hSm_int : ∀ m, IntegrableOn (fun t ↦ f t * g t) (S m) := fun m ↦
    IntegrableOn.congr_fun ((hf_int.mono_set (hSm_sub m)).mul_const ((m : ℝ) + 1))
      (fun t ht ↦ by change f t * ((m : ℝ) + 1) = f t * g t; rw [hSm_val m t ht])
      (by cases m <;> exact measurableSet_Ioc)
  have hSk_bound : ∀ k : ℕ,
      ∫ t in S (k + 1), ‖f t * g t‖ ≤ ((k : ℝ) + 2) * (1 / 2 : ℝ) ^ k := fun k ↦ by
    rw [show ∫ t in S (k + 1), ‖f t * g t‖ = ((k : ℝ) + 2) * ∫ t in S (k + 1), f t by
      rw [← integral_const_mul]; refine setIntegral_congr_fun measurableSet_Ioc fun t ht ↦ ?_
      have hgv := hSm_val (k + 1) t ht; push_cast at hgv
      rw [hgv, show (k : ℝ) + 1 + 1 = (k : ℝ) + 2 by ring,
        Real.norm_of_nonneg (mul_nonneg (hf_nn t (hSm_sub (k + 1) ht).le) (by positivity)),
        mul_comm]]
    exact mul_le_mul_of_nonneg_left
      ((setIntegral_mono_set (hf_int.mono_set (Ioi_subset_Ioi (hT_ge1 k)))
        ((ae_restrict_mem measurableSet_Ioi).mono fun t (ht : T k < t) ↦
          hf_nn t ((hT_ge1 k).trans ht.le))
        (Eventually.of_forall fun t (ht : t ∈ Ioc (T k) (T (k + 1))) ↦ ht.1)).trans (hT_int k))
      (by positivity)
  have hpow_le : ∀ k : ℕ, (k : ℝ) + 2 ≤ 2 * (3 / 2 : ℝ) ^ k := fun k ↦ by
    induction k with
    | zero => norm_num
    | succ j ih =>
      push_cast; rw [pow_succ]
      linarith [Nat.cast_nonneg (α := ℝ) j, one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 3 / 2) (n := j)]
  have hsum_tail : Summable (fun k : ℕ ↦ ∫ t in S (k + 1), ‖f t * g t‖) :=
    Summable.of_nonneg_of_le
      (fun _ ↦ setIntegral_nonneg measurableSet_Ioc fun _ _ ↦ norm_nonneg _)
      (fun k ↦ (hSk_bound k).trans ((mul_le_mul_of_nonneg_right (hpow_le k)
        (by positivity)).trans_eq (by rw [mul_assoc, ← mul_pow]; ring_nf)))
      ((summable_geometric_of_lt_one (r := (3 / 4 : ℝ)) (by norm_num) (by norm_num)).mul_left 2)
  exact ⟨g, hg_mono.monotoneOn _, fun _ _ ↦ le_add_of_nonneg_left (Nat.cast_nonneg _), hg_atTop,
    hUnion ▸ integrableOn_iUnion_of_summable_integral_norm hSm_int
      ((summable_nat_add_iff 1).1 hsum_tail)⟩

private def monotoneEnvelope (h₀ : ℝ → ℝ) (u : ℝ) : ℝ :=
  if 1 ≤ u then max 2 (sSup (h₀ '' Icc 1 u)) else 2

private lemma monotone_envelope_on_Ici_one {h₀ : ℝ → ℝ}
    (hbdd : ∀ u ≥ 1, BddAbove (h₀ '' Icc 1 u)) :
    (∀ u, 1 ≤ u → monotoneEnvelope h₀ u = max 2 (sSup (h₀ '' Icc 1 u))) ∧
      (∀ u, 2 ≤ monotoneEnvelope h₀ u) ∧ Monotone (monotoneEnvelope h₀) ∧
      (∀ u ≥ 1, h₀ u ≤ monotoneEnvelope h₀ u) := by
  have hge1 : ∀ u, 1 ≤ u → monotoneEnvelope h₀ u = max 2 (sSup (h₀ '' Icc 1 u)) :=
    fun _ hu ↦ ite_eq_left_iff.2 fun h ↦ (h hu).elim
  have hlt1 : ∀ u, ¬ 1 ≤ u → monotoneEnvelope h₀ u = 2 :=
    fun _ hu ↦ ite_eq_right_iff.2 fun h ↦ (hu h).elim
  have hge2 : ∀ u : ℝ, 2 ≤ monotoneEnvelope h₀ u := fun u ↦ by
    by_cases hu : 1 ≤ u
    · rw [hge1 u hu]; exact le_max_left 2 _
    · rw [hlt1 u hu]
  refine ⟨hge1, hge2, fun a b hab ↦ ?_, fun u hu ↦ hge1 u hu ▸
    (le_csSup (hbdd u hu) ⟨u, ⟨hu, le_rfl⟩, rfl⟩).trans (le_max_right 2 _)⟩
  by_cases ha : 1 ≤ a
  · rw [hge1 a ha, hge1 b (ha.trans hab)]
    exact max_le_max_left 2 (csSup_le_csSup (hbdd b (ha.trans hab))
      ⟨h₀ 1, ⟨1, ⟨le_rfl, ha⟩, rfl⟩⟩ (image_mono (Icc_subset_Icc_right hab)))
  · rw [hlt1 a ha]; exact hge2 b

/-- **Sinnamon weaker Kołodziej profile construction**. -/
theorem exists_weaker_kolodziej_profile {n : ℕ} (hn : 1 ≤ n) {h : ℝ → ℝ}
    (hmono : MonotoneOn h (Ici 1)) (hpos : ∀ u ≥ 1, 0 < h u)
    (hint : IntegrableOn (fun u ↦ (h u) ^ (-(1 : ℝ) / (n : ℝ))) (Ioi 1))
    {C T : ℝ} (hC : 0 < C) (hT : 1 ≤ T) (hshift : ∀ u ≥ T, h (u + Real.log 2) ≤ C * h u) :
    ∃ h_tilde : ℝ → ℝ,
      Monotone h_tilde ∧ (∀ u : ℝ, 1 < h_tilde u) ∧
      Tendsto (fun u ↦ h_tilde u / h u) atTop (𝓝 0) ∧
      IntegrableOn (fun u ↦ (h_tilde u) ^ (-(1 : ℝ) / (n : ℝ))) (Ioi 1) ∧
      (∃ C₁ > 0, ∃ T₁ ≥ 1, ∀ u ≥ T₁, h_tilde (u + Real.log 2) ≤ C₁ * h_tilde u) ∧
      (∃ C₂ > 0, ∃ β > 0, ∃ T₂ ≥ 1, ∀ u ≥ T₂, ∀ r ≥ 0,
        h_tilde (u + r) ≤ C₂ * Real.exp (β * r) * h_tilde u) ∧
      IsKolodziejWeight n (youngOfProfile h_tilde) ∧
      AsympEquivPos (youngOfProfile h_tilde) (orliczProfile h_tilde) := by
  classical
  have hn0 : (0 : ℝ) < n := Nat.cast_pos.2 hn
  obtain ⟨g, hg_mono, hg_ge1, hg_atTop, hg_int⟩ :=
    exists_slowly_growing_multiplier_on_Ioi (fun u hu ↦ Real.rpow_nonneg (hpos u hu).le _) hint
  let h₀ : ℝ → ℝ := fun u ↦ h u / (g u) ^ n
  have hh₀_pos : ∀ u ≥ 1, 0 < h₀ u := fun u hu ↦
    div_pos (hpos u hu) (pow_pos (zero_lt_one.trans_le (hg_ge1 u hu)) n)
  have hh₀_bdd : ∀ u ≥ 1, BddAbove (h₀ '' Icc 1 u) := fun u hu ↦ ⟨h u, by
    rintro _ ⟨s, ⟨hs1, hsu⟩, rfl⟩
    exact (div_le_self (hpos s hs1).le (one_le_pow₀ (hg_ge1 s hs1))).trans (hmono hs1 hu hsu)⟩
  let h_tilde : ℝ → ℝ := monotoneEnvelope h₀
  obtain ⟨htilde_ge1, hge2, hmono_tilde, hge_h₀⟩ := monotone_envelope_on_Ici_one hh₀_bdd
  have hgt1 : ∀ u : ℝ, 1 < h_tilde u := fun u ↦ one_lt_two.trans_le (hge2 u)
  have hint_tilde : IntegrableOn (fun u ↦ (h_tilde u) ^ (-(1 : ℝ) / (n : ℝ))) (Ioi 1) := by
    refine hg_int.mono' (hmono_tilde.measurable.pow_const _).aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with u (hu : 1 < u)
    rw [Real.norm_of_nonneg (Real.rpow_nonneg (zero_lt_one.trans (hgt1 u)).le _)]
    refine (Real.rpow_le_rpow_of_nonpos (hh₀_pos u hu.le) (hge_h₀ u hu.le)
      (div_nonpos_of_nonpos_of_nonneg (by norm_num) hn0.le)).trans_eq ?_
    have hgu0 : 0 < g u := zero_lt_one.trans_le (hg_ge1 u hu.le)
    rw [show h₀ u = h u / (g u) ^ n from rfl,
      Real.div_rpow (hpos u hu.le).le (pow_nonneg hgu0.le n), ← Real.rpow_natCast (g u) n,
      ← Real.rpow_mul hgu0.le, show (n : ℝ) * (-(1 : ℝ) / (n : ℝ)) = -1 by field_simp [hn0.ne'],
      Real.rpow_neg_one, div_inv_eq_mul]
  have htend_h := tendsto_atTop_of_monotoneOn_of_integrableOn_rpow_neg_inv hn hmono hpos hint
  have hratio : Tendsto (fun u ↦ h_tilde u / h u) atTop (𝓝 0) := by
    rw [Metric.tendsto_nhds]; intro ε hε
    obtain ⟨U₁, hU₁⟩ := eventually_atTop.1
      ((((tendsto_pow_atTop (Nat.ne_of_gt hn)).comp hg_atTop).eventually
        (eventually_ge_atTop (2 / ε))).and (eventually_ge_atTop (1 : ℝ)))
    have hU₁_ge1 : 1 ≤ U₁ := (hU₁ U₁ le_rfl).2
    set M₁ : ℝ := max 2 (sSup (h₀ '' Icc 1 U₁))
    obtain ⟨U₂, hU₂⟩ := eventually_atTop.1
      ((htend_h.eventually (eventually_ge_atTop (2 * M₁ / ε))).and (eventually_ge_atTop U₁))
    filter_upwards [eventually_ge_atTop U₂] with u hu
    obtain ⟨hu_large, hu_ge_U₁⟩ := hU₂ u hu
    have hu1 : 1 ≤ u := hU₁_ge1.trans hu_ge_U₁; have hhu_pos : 0 < h u := hpos u hu1
    have hsup_le : h_tilde u ≤ max M₁ (ε / 2 * h u) := by
      dsimp only [h_tilde]; rw [htilde_ge1 u hu1]
      refine max_le ((le_max_left 2 _).trans (le_max_left M₁ _))
        (csSup_le ⟨h₀ 1, ⟨1, ⟨le_rfl, hu1⟩, rfl⟩⟩ ?_)
      rintro _ ⟨s, ⟨hs1, hsu⟩, rfl⟩
      rcases le_or_gt s U₁ with hsU₁ | hsU₁
      · exact ((le_csSup (hh₀_bdd U₁ hU₁_ge1) ⟨s, ⟨hs1, hsU₁⟩, rfl⟩).trans
          (le_max_right 2 _)).trans (le_max_left M₁ _)
      · have hgs_ge : 2 / ε ≤ (g s) ^ n := (hU₁ s hsU₁.le).1
        exact (((div_le_div_of_nonneg_right (hmono hs1 hu1 hsu)
          (lt_of_lt_of_le (by positivity) hgs_ge).le).trans
          (div_le_div_of_nonneg_left hhu_pos.le (by positivity) hgs_ge)).trans_eq
          (by field_simp : h u / (2 / ε) = ε / 2 * h u)).trans (le_max_right M₁ _)
    have htilde_le : h_tilde u ≤ ε / 2 * h u :=
      hsup_le.trans (max_le (by linarith [(div_le_iff₀ hε).1 hu_large]) le_rfl)
    rw [Real.dist_eq, sub_zero,
      abs_of_nonneg (div_nonneg (zero_lt_one.trans (hgt1 u)).le hhu_pos.le)]
    linarith [(div_le_iff₀ hhu_pos).2 htilde_le]
  have hh₀_shift : ∀ u ≥ T, h₀ (u + Real.log 2) ≤ C * h₀ u := fun u hu ↦ by
    have hu1 : 1 ≤ u := hT.trans hu
    have hul1 : 1 ≤ u + Real.log 2 := by linarith [Real.log_pos one_lt_two]
    have hg_pos : 0 < (g u) ^ n := pow_pos (zero_lt_one.trans_le (hg_ge1 u hu1)) n
    have hg_le : (g u) ^ n ≤ (g (u + Real.log 2)) ^ n :=
      pow_le_pow_left₀ (zero_le_one.trans (hg_ge1 u hu1))
        (hg_mono (mem_Ici.2 hu1) (mem_Ici.2 hul1) (by linarith [Real.log_pos one_lt_two])) n
    exact ((div_le_div_of_nonneg_left (hpos _ hul1).le hg_pos hg_le).trans
      (div_le_div_of_nonneg_right (hshift u hu) hg_pos.le)).trans_eq (mul_div_assoc C (h u) _)
  set M_T : ℝ := sSup (h₀ '' Icc 1 (T + Real.log 2)); set C₁ : ℝ := max 1 (max C (M_T / 2))
  have hC₁_pos : 0 < C₁ := lt_of_lt_of_le zero_lt_one (le_max_left 1 _)
  have hshift_tilde : ∀ u ≥ T, h_tilde (u + Real.log 2) ≤ C₁ * h_tilde u := fun u hu ↦ by
    have hul1 : 1 ≤ u + Real.log 2 := by linarith [Real.log_nonneg one_le_two]
    have htu_pos : 0 < h_tilde u := zero_lt_one.trans (hgt1 u)
    dsimp only [h_tilde]; rw [htilde_ge1 (u + Real.log 2) hul1]
    refine max_le ((one_mul (2 : ℝ)).symm.trans_le
      (mul_le_mul (le_max_left 1 _) (hge2 u) (by norm_num) hC₁_pos.le))
      (csSup_le ⟨h₀ 1, ⟨1, ⟨le_rfl, hul1⟩, rfl⟩⟩ ?_)
    rintro _ ⟨s, ⟨hs1, hs_le⟩, rfl⟩
    rcases le_or_gt s (T + Real.log 2) with hsT | hsT
    · have hs_le_M : h₀ s ≤ M_T := le_csSup
        (hh₀_bdd (T + Real.log 2) (by linarith [Real.log_nonneg one_le_two])) ⟨s, ⟨hs1, hsT⟩, rfl⟩
      have hM_nn : 0 ≤ M_T := (hh₀_pos s hs1).le.trans hs_le_M
      exact ((by linarith : h₀ s ≤ (M_T / 2) * 2).trans
        (mul_le_mul_of_nonneg_left (hge2 u) (by positivity))).trans
        (mul_le_mul_of_nonneg_right ((le_max_right C _).trans (le_max_right 1 _)) htu_pos.le)
    · set s' : ℝ := s - Real.log 2; have hs'_ge_T : T ≤ s' := by dsimp [s']; linarith
      rw [show s = s' + Real.log 2 by dsimp [s']; ring]
      exact ((hh₀_shift s' hs'_ge_T).trans (mul_le_mul_of_nonneg_left
        ((hge_h₀ s' (hT.trans hs'_ge_T)).trans (hmono_tilde (by dsimp [s']; linarith)))
          hC.le)).trans
        (mul_le_mul_of_nonneg_right ((le_max_left C _).trans (le_max_right 1 _)) htu_pos.le)
  obtain ⟨C₂, hC₂, β, hβ, hgen_shift⟩ :=
    exists_general_shift_of_log_two_shift (hmono_tilde.monotoneOn _)
      (fun u _ ↦ zero_lt_one.trans (hgt1 u)) hT hshift_tilde
  obtain ⟨_, _, hkol, hasymp⟩ :=
    isKolodziejWeight_youngOfProfile hn (hmono_tilde.monotoneOn _) (fun u _ ↦ hgt1 u)
      hint_tilde hT hshift_tilde
  exact ⟨h_tilde, hmono_tilde, hgt1, hratio, hint_tilde,
    ⟨C₁, hC₁_pos, T, hT, hshift_tilde⟩, ⟨C₂, hC₂, β, hβ, T, hT, hgen_shift⟩, hkol, hasymp⟩

/-- If `w ≍_{+∞} orliczProfile h` and `w̃ ≍_{+∞} orliczProfile h̃` with `h̃` obeying the general
shift inequality and `h̃(u) / h(u) → 0`, then `w̃(t / ε) / w(t) → 0` for every `ε > 0`. -/
theorem tendsto_div_zero_of_tendsto_profile_div_zero {w w_tilde h h_tilde : ℝ → ℝ}
    (hpos : ∀ u ≥ 1, 0 < h u) (hmono_tilde : Monotone h_tilde) (hpos_tilde : ∀ u, 0 < h_tilde u)
    (hratio : Tendsto (fun u ↦ h_tilde u / h u) atTop (𝓝 0))
    {C₂ β T₂ : ℝ} (hC₂ : 0 < C₂) (hT₂ : 1 ≤ T₂)
    (hgen_shift : ∀ u ≥ T₂, ∀ r ≥ 0, h_tilde (u + r) ≤ C₂ * Real.exp (β * r) * h_tilde u)
    (heq : AsympEquivPos w (orliczProfile h))
    (heq_tilde : AsympEquivPos w_tilde (orliczProfile h_tilde)) {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun t ↦ w_tilde (t / ε) / w t) atTop (𝓝 0) := by
  obtain ⟨c₁, _, T_w, hc₁, _, hTw⟩ := asympEquivPos_iff.1 heq
  obtain ⟨d₁, d₂, T_wt, hd₁, hd₂, hTwt⟩ := asympEquivPos_iff.1 heq_tilde
  set R_sh : ℝ := Real.log (max 1 (1 / ε))
  set A : ℝ := (d₂ / (c₁ * ε)) * (C₂ * Real.exp (β * R_sh))
  have hA_pos : 0 < A := by positivity
  have hcomp_zero : Tendsto (fun t : ℝ ↦ A * (h_tilde (Real.log (Real.exp 1 + t)) /
      h (Real.log (Real.exp 1 + t)))) atTop (𝓝 0) := by
    simpa [mul_zero] using (hratio.comp (Real.tendsto_log_atTop.comp
      (tendsto_atTop_add_const_left _ (Real.exp 1) tendsto_id))).const_mul A
  rw [Metric.tendsto_nhds] at hcomp_zero ⊢; intro δ hδ
  filter_upwards [(hcomp_zero δ hδ).and
    (eventually_ge_atTop (max 1 (max T_w (max (ε * max 1 T_wt) (Real.exp T₂)))))]
    with t ⟨ht_small, ht_large⟩
  have ht0 : 0 < t := zero_lt_one.trans_le ((le_max_left _ _).trans ht_large)
  have ht_Tw : T_w ≤ t := ((le_max_left _ _).trans (le_max_right _ _)).trans ht_large
  have ht_Twt : T_wt ≤ t / ε := (le_div_iff₀ hε).2
    ((mul_comm T_wt ε).trans_le ((mul_le_mul_of_nonneg_left (le_max_right 1 T_wt) hε.le).trans
      (((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))).trans ht_large)))
  have hu_ge_T₂ := log_exp_one_add_ge_of_exp_le
    (((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))).trans ht_large)
  have hlog_div : Real.log (Real.exp 1 + t / ε) ≤ Real.log (Real.exp 1 + t) + R_sh := by
    dsimp [R_sh]; rw [← Real.log_mul (by positivity) (by positivity)]
    refine Real.log_le_log (by positivity) ?_
    have hte : t / ε ≤ t * max 1 (1 / ε) := by
      rw [div_eq_mul_inv, ← one_div]; exact mul_le_mul_of_nonneg_left (le_max_right 1 _) ht0.le
    nlinarith [le_max_left 1 (1 / ε), Real.exp_pos (1 : ℝ)]
  have hht_bound := (hmono_tilde hlog_div).trans
    (hgen_shift _ hu_ge_T₂ R_sh (Real.log_nonneg (le_max_left 1 _)))
  have hwt_low : d₁ * (t / ε * h_tilde (Real.log (Real.exp 1 + t / ε))) ≤ w_tilde (t / ε) := by
    simpa [orliczProfile_apply] using (hTwt (t / ε) ht_Twt).1
  have hwt_up : w_tilde (t / ε) ≤ d₂ * (t / ε * h_tilde (Real.log (Real.exp 1 + t / ε))) := by
    simpa [orliczProfile_apply] using (hTwt (t / ε) ht_Twt).2
  have hw_low : c₁ * (t * h (Real.log (Real.exp 1 + t))) ≤ w t := by
    simpa [orliczProfile_apply] using (hTw t ht_Tw).1
  have hhu_pos : 0 < h (Real.log (Real.exp 1 + t)) := hpos _ (hT₂.trans hu_ge_T₂)
  have hhtu_pos : 0 < h_tilde (Real.log (Real.exp 1 + t)) := hpos_tilde _
  have hhtu_div_pos : 0 < h_tilde (Real.log (Real.exp 1 + t / ε)) := hpos_tilde _
  have hwt_pos : 0 < w_tilde (t / ε) :=
    lt_of_lt_of_le (mul_pos hd₁ (mul_pos (div_pos ht0 hε) hhtu_div_pos)) hwt_low
  have hw_pos : 0 < w t := lt_of_lt_of_le (mul_pos hc₁ (mul_pos ht0 hhu_pos)) hw_low
  have hquot_le : w_tilde (t / ε) / w t ≤
      A * (h_tilde (Real.log (Real.exp 1 + t)) / h (Real.log (Real.exp 1 + t))) :=
    ((div_le_div₀ (by positivity) hwt_up (by positivity) hw_low).trans
      (div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hht_bound (div_pos ht0 hε).le) hd₂.le)
        (by positivity))).trans_eq
      (by dsimp [A]; field_simp [ht0.ne', hε.ne', hc₁.ne', hhu_pos.ne'])
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (div_nonneg hwt_pos.le hw_pos.le)]
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at ht_small
  exact hquot_le.trans_lt ht_small

/-- **Complete weaker Kołodziej weight theorem**: for every Kołodziej weight `w` (`1 ≤ n`), there
exists a strictly weaker Kołodziej weight `w̃ = youngOfProfile h̃` with
`w̃(t / ε) / w(t) → 0` for all `ε > 0`. -/
theorem IsKolodziejWeight.exists_weaker {n : ℕ} {w : ℝ → ℝ} (hw : IsKolodziejWeight n w)
    (hn : 1 ≤ n) :
    ∃ (w_tilde h_tilde : ℝ → ℝ),
      IsKolodziejWeight n w_tilde ∧ Monotone h_tilde ∧ (∀ u : ℝ, 1 < h_tilde u) ∧
      IntegrableOn (fun u ↦ (h_tilde u) ^ (-(1 : ℝ) / (n : ℝ))) (Ioi 1) ∧
      AsympEquivPos w_tilde (orliczProfile h_tilde) ∧
      ∀ ε > 0, Tendsto (fun t ↦ w_tilde (t / ε) / w t) atTop (𝓝 0) := by
  obtain ⟨_, hΔ, hnn, _, h, hmono, hgt1, hint, heq⟩ := isKolodziejWeight_iff.1 hw
  have hpos : ∀ u ≥ 1, 0 < h u := fun u hu ↦ zero_lt_one.trans (hgt1 u hu)
  obtain ⟨C, hC, T, hT, hshift⟩ := exists_shift_of_satisfiesAsympDelta2 hnn hΔ hpos hmono heq
  obtain ⟨h_tilde, hm_t, hgt1_t, hratio, hint_t, _, ⟨C₂, hC₂, β, _, T₂, hT₂, hgen⟩, hkol, heq_t⟩ :=
    exists_weaker_kolodziej_profile hn hmono hpos hint hC hT hshift
  exact ⟨youngOfProfile h_tilde, h_tilde, hkol, hm_t, hgt1_t, hint_t, heq_t,
    fun ε hε ↦ tendsto_div_zero_of_tendsto_profile_div_zero hpos hm_t
      (fun u ↦ zero_lt_one.trans (hgt1_t u)) hratio hC₂ hT₂ hgen heq heq_t hε⟩

end KolodziejWeightsAndSinnamon

section DensityMultiplierAndConditionI

private lemma exists_affine_rpow_bound_of_general_shift {w_tilde h_tilde : ℝ → ℝ}
    (hw_mono : MonotoneOn w_tilde (Ici 0)) (hw_nn : ∀ r ≥ 0, 0 ≤ w_tilde r)
    (hpos_tilde : ∀ u ≥ 1, 0 < h_tilde u) {C₂ β T₂ : ℝ} (hC₂ : 0 < C₂) (hβ : 0 < β) (hT₂ : 1 ≤ T₂)
    (hgen_shift : ∀ u ≥ T₂, ∀ s ≥ 0, h_tilde (u + s) ≤ C₂ * Real.exp (β * s) * h_tilde u)
    (heq_tilde : AsympEquivPos w_tilde (orliczProfile h_tilde)) :
    ∃ A_p > 0, ∀ r ≥ 0, w_tilde r ≤ A_p * (1 + r ^ (1 + β)) := by
  obtain ⟨_, d₂, T_wt, _, hd₂, hTwt⟩ := asympEquivPos_iff.1 heq_tilde
  set R₀ : ℝ := max 1 (max T_wt (Real.exp T₂)); have hR₀_ge1 : 1 ≤ R₀ := le_max_left 1 _
  have hR₀_pos : 0 < R₀ := zero_lt_one.trans_le hR₀_ge1; set U₀ : ℝ := Real.log (Real.exp 1 + R₀)
  have hU₀_ge_T₂ : T₂ ≤ U₀ :=
    log_exp_one_add_ge_of_exp_le ((le_max_right _ _).trans (le_max_right _ _))
  have hhU₀_pos : 0 < h_tilde U₀ := hpos_tilde U₀ (hT₂.trans hU₀_ge_T₂)
  set A_large : ℝ := d₂ * C₂ * h_tilde U₀ * (1 + Real.exp 1) ^ β
  set A_p : ℝ := max (w_tilde R₀ + 1) A_large
  have hAp_pos : 0 < A_p := lt_of_lt_of_le (by linarith [hw_nn R₀ hR₀_pos.le]) (le_max_left _ _)
  refine ⟨A_p, hAp_pos, fun r hr ↦ ?_⟩
  have hrpow_nn : 0 ≤ r ^ (1 + β) := Real.rpow_nonneg hr _
  rcases le_or_gt r R₀ with hr_le | hr_gt
  · exact (hw_mono (mem_Ici.2 hr) (mem_Ici.2 hR₀_pos.le) hr_le).trans
      ((by linarith [le_max_left (w_tilde R₀ + 1) A_large] : w_tilde R₀ ≤ A_p * 1).trans
        (mul_le_mul_of_nonneg_left (by linarith) hAp_pos.le))
  · have hr_pos : 0 < r := zero_lt_one.trans_le (hR₀_ge1.trans hr_gt.le)
    have hr_Twt : T_wt ≤ r := ((le_max_left _ _).trans (le_max_right _ _)).trans hr_gt.le
    set δ : ℝ := Real.log (Real.exp 1 + r) - U₀
    have hexp_δ : Real.exp (β * δ) ≤ (1 + Real.exp 1) ^ β * r ^ β := by
      have hexp1 : Real.exp δ ≤ (1 + Real.exp 1) * r := by
        rw [show Real.exp δ = (Real.exp 1 + r) / (Real.exp 1 + R₀) by
          dsimp [δ, U₀]; rw [Real.exp_sub, Real.exp_log (by positivity),
            Real.exp_log (by positivity)]]
        exact (div_le_div_of_nonneg_left (by positivity) zero_lt_one
          (by linarith [Real.exp_pos (1 : ℝ)])).trans
          (by rw [div_one]; nlinarith [Real.exp_pos (1 : ℝ)])
      rw [mul_comm β δ, Real.exp_mul, ← Real.mul_rpow (by positivity) hr_pos.le]
      exact Real.rpow_le_rpow (Real.exp_pos δ).le hexp1 hβ.le
    have hht_le : h_tilde (Real.log (Real.exp 1 + r)) ≤
        C₂ * ((1 + Real.exp 1) ^ β * r ^ β) * h_tilde U₀ := by
      rw [show Real.log (Real.exp 1 + r) = U₀ + δ by dsimp [δ]; ring]
      exact (hgen_shift U₀ hU₀_ge_T₂ δ
        (sub_nonneg.2 (Real.log_le_log (by positivity) (by linarith)))).trans
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hexp_δ hC₂.le) hhU₀_pos.le)
    have hwt_up : w_tilde r ≤ d₂ * (r * h_tilde (Real.log (Real.exp 1 + r))) := by
      simpa [orliczProfile_apply] using (hTwt r hr_Twt).2
    exact (hwt_up.trans (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left hht_le hr_pos.le) hd₂.le)).trans
      ((by rw [Real.rpow_add hr_pos, Real.rpow_one]; dsimp [A_large]; ring :
        d₂ * (r * (C₂ * ((1 + Real.exp 1) ^ β * r ^ β) * h_tilde U₀)) =
          A_large * r ^ (1 + β)).trans_le
        ((mul_le_mul_of_nonneg_right (le_max_right _ _) hrpow_nn).trans
          (mul_le_mul_of_nonneg_left (by linarith) hAp_pos.le)))

private lemma exists_monotone_ge_one_le_of_tendsto_atTop {R : ℝ → ℝ} (hR : Tendsto R atTop atTop)
    {T : ℝ} :
    ∃ (R_star : ℝ → ℝ) (U : ℝ), T ≤ U ∧ (∀ u ≥ U, 1 ≤ R u) ∧ Monotone R_star ∧
      (∀ u, 1 ≤ R_star u) ∧ (∀ u ≥ U, R_star u ≤ R u) ∧ Tendsto R_star atTop atTop := by
  classical
  obtain ⟨U, hU⟩ := eventually_atTop.1
    ((hR.eventually (eventually_ge_atTop (1 : ℝ))).and (eventually_ge_atTop T))
  have hR_ge1 : ∀ u ≥ U, 1 ≤ R u := fun u hu ↦ (hU u hu).1
  have hR_bdd : ∀ u ≥ U, BddBelow (R '' Ici u) := fun u hu ↦
    ⟨1, by rintro _ ⟨v, hv, rfl⟩; exact hR_ge1 v (hu.trans hv)⟩
  let R_star : ℝ → ℝ := fun u ↦ if U ≤ u then sInf (R '' Ici u) else 1
  have hRs_eq : ∀ u ≥ U, R_star u = sInf (R '' Ici u) :=
    fun _ hu ↦ ite_eq_left_iff.2 fun h ↦ (h hu).elim
  have hRs_lt : ∀ u, ¬ U ≤ u → R_star u = 1 := fun _ hu ↦ ite_eq_right_iff.2 fun h ↦ (hu h).elim
  have hRs_ge1 : ∀ u : ℝ, 1 ≤ R_star u := fun u ↦ by
    by_cases hu : U ≤ u
    · rw [hRs_eq u hu]; refine le_csInf ⟨R u, ⟨u, mem_Ici.2 le_rfl, rfl⟩⟩ ?_
      rintro _ ⟨v, hv, rfl⟩; exact hR_ge1 v (hu.trans hv)
    · rw [hRs_lt u hu]
  have hRs_mono : Monotone R_star := fun u₁ u₂ hu ↦ by
    by_cases h1 : U ≤ u₁
    · rw [hRs_eq u₁ h1, hRs_eq u₂ (h1.trans hu)]
      exact csInf_le_csInf (hR_bdd u₁ h1) ⟨R u₂, ⟨u₂, mem_Ici.2 le_rfl, rfl⟩⟩
        (image_mono (Ici_subset_Ici.2 hu))
    · rw [hRs_lt u₁ h1]; exact hRs_ge1 u₂
  have hRs_atTop : Tendsto R_star atTop atTop := by
    rw [tendsto_atTop_atTop] at hR ⊢; intro B; obtain ⟨V, hV⟩ := hR (max 1 B)
    refine ⟨max U V, fun u hu ↦ ?_⟩
    rw [hRs_eq u ((le_max_left _ _).trans hu)]
    refine (le_max_right 1 B).trans (le_csInf ⟨R u, ⟨u, mem_Ici.2 le_rfl, rfl⟩⟩ ?_)
    rintro _ ⟨v, hv, rfl⟩; exact hV v (((le_max_right _ _).trans hu).trans hv)
  exact ⟨R_star, U, (hU U le_rfl).2, hR_ge1, hRs_mono, hRs_ge1,
    fun u hu ↦ hRs_eq u hu ▸ csInf_le (hR_bdd u hu) ⟨u, mem_Ici.2 le_rfl, rfl⟩, hRs_atTop⟩

/-- **Auxiliary density multiplier theorem**. -/
theorem exists_weak_density_multiplier {w w_tilde h h_tilde : ℝ → ℝ}
    (hw_nn : ∀ t ≥ 0, 0 ≤ w t) (hwt_mono : MonotoneOn w_tilde (Ici 0))
    (hwt_nn : ∀ t ≥ 0, 0 ≤ w_tilde t) (hpos : ∀ u ≥ 1, 0 < h u)
    (hmono_tilde : MonotoneOn h_tilde (Ici 1)) (hpos_tilde : ∀ u ≥ 1, 0 < h_tilde u)
    (hratio : Tendsto (fun u ↦ h_tilde u / h u) atTop (𝓝 0))
    {C₂ β T₂ : ℝ} (hC₂ : 0 < C₂) (hβ : 0 < β) (hT₂ : 1 ≤ T₂)
    (hgen_shift : ∀ u ≥ T₂, ∀ r ≥ 0, h_tilde (u + r) ≤ C₂ * Real.exp (β * r) * h_tilde u)
    (heq : AsympEquivPos w (orliczProfile h))
    (heq_tilde : AsympEquivPos w_tilde (orliczProfile h_tilde)) {a : ℝ} (ha : 0 < a) :
    ∃ (k : ℝ → ℝ) (C_a : ℝ),
      MonotoneOn k (Ici 1) ∧ (∀ s ≥ 1, 0 < k s) ∧ Tendsto k atTop atTop ∧ 0 < C_a ∧
      ∀ t ≥ 0, ∀ s ≥ 2, w_tilde (t * k s) ≤ C_a * (1 + w t + Real.exp (a * s)) := by
  obtain ⟨A_p, hAp_pos, hpoly⟩ := exists_affine_rpow_bound_of_general_shift
    hwt_mono hwt_nn hpos_tilde hC₂ hβ hT₂ hgen_shift heq_tilde
  obtain ⟨c₁, _, T_w, hc₁, _, hTw⟩ := asympEquivPos_iff.1 heq
  obtain ⟨_, d₂, T_wt, _, hd₂, hTwt⟩ := asympEquivPos_iff.1 heq_tilde
  let R : ℝ → ℝ := fun u ↦ h u / h_tilde u
  have hR_atTop : Tendsto R atTop atTop := by
    rw [tendsto_atTop_atTop]; intro B; set B' := max 1 B
    have hB'0 : 0 < B' := lt_of_lt_of_le zero_lt_one (le_max_left 1 B)
    obtain ⟨U, hU⟩ := eventually_atTop.1
      ((Metric.tendsto_nhds.1 hratio (1 / B') (by positivity)).and (eventually_ge_atTop (1 : ℝ)))
    refine ⟨U, fun u hu ↦ ?_⟩; obtain ⟨hdist, hu1⟩ := hU u hu
    have hhu0 : 0 < h u := hpos u hu1; have hhtu0 : 0 < h_tilde u := hpos_tilde u hu1
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (div_nonneg hhtu0.le hhu0.le)] at hdist
    have h2 := mul_lt_mul_of_pos_left ((div_lt_iff₀ hhu0).1 hdist) hB'0
    rw [show B' * (1 / B' * h u) = h u by field_simp [hB'0.ne']] at h2
    exact (le_max_right 1 B).trans ((le_div_iff₀ hhtu0).2 h2.le)
  obtain ⟨R_star, U_R, hUR_ge_T₂, hR_ge1, hRs_mono, hRs_ge1, hRs_le_R, hRs_atTop⟩ :=
    exists_monotone_ge_one_le_of_tendsto_atTop hR_atTop (T := T₂)
  set η : ℝ := 1 / (2 * (1 + β)); have hη_pos : 0 < η := by positivity
  have hη_lt1 : (1 + β) * η < 1 := by
    rw [show (1 + β) * η = 1 / 2 by dsimp [η]; field_simp]; norm_num
  set K : ℝ := max 2 (2 * (1 + β) / a + 1)
  have hK_pos : 0 < K := lt_of_lt_of_le two_pos (le_max_left 2 _)
  have hK_a : (1 + β) / K ≤ a / 2 := by
    rw [div_le_iff₀ hK_pos]
    linarith [(div_lt_iff₀ ha).1 ((lt_add_one _).trans_le (le_max_right 2 _) : 2 * (1 + β) / a < K)]
  let k : ℝ → ℝ := fun s ↦ min ((R_star (s / K)) ^ η) (Real.exp (Real.sqrt (max 0 s)))
  have hk_ge1 : ∀ s : ℝ, 1 ≤ k s := fun s ↦
    le_min (Real.one_le_rpow (hRs_ge1 _) hη_pos.le) (Real.one_le_exp (Real.sqrt_nonneg _))
  have hk_mono : Monotone k := fun s₁ s₂ hs ↦ min_le_min
    (Real.rpow_le_rpow (zero_le_one.trans (hRs_ge1 _))
      (hRs_mono (div_le_div_of_nonneg_right hs hK_pos.le)) hη_pos.le)
    (Real.exp_le_exp.2 (Real.sqrt_le_sqrt (max_le_max_left 0 hs)))
  have hk_atTop : Tendsto k atTop atTop :=
    let h1 := (tendsto_rpow_atTop hη_pos).comp (hRs_atTop.comp (tendsto_id.atTop_div_const hK_pos))
    let h2 := Real.tendsto_exp_atTop.comp (Real.tendsto_sqrt_atTop.comp
      (tendsto_atTop_mono (fun s ↦ le_max_right 0 s) tendsto_id))
    tendsto_atTop.2 fun B ↦
      ((tendsto_atTop.1 h1 B).and (tendsto_atTop.1 h2 B)).mono fun _ hs ↦ le_min hs.1 hs.2
  have hk_R : ∀ u ≥ U_R, k (K * u) ≤ (R u) ^ η := fun u hu ↦
    (min_le_left _ _).trans ((by rw [mul_div_cancel_left₀ u hK_pos.ne'] :
      (R_star (K * u / K)) ^ η = (R_star u) ^ η).trans_le
      (Real.rpow_le_rpow (zero_le_one.trans (hRs_ge1 u)) (hRs_le_R u hu) hη_pos.le))
  set T_0 : ℝ := max 1 (max T_w (max T_wt (Real.exp U_R)))
  set C_case1 : ℝ := d₂ * C₂ * Real.exp (β * Real.log 2) / c₁
  set M_small : ℝ := w_tilde (T_0 * k (K * Real.log (Real.exp 1 + T_0)))
  have hMs_nn : 0 ≤ M_small :=
    hwt_nn _ (mul_nonneg (zero_le_one.trans (le_max_left 1 _)) (zero_le_one.trans (hk_ge1 _)))
  set C_case2 : ℝ := A_p * (1 + Real.exp ((1 + β) ^ 2 / (2 * a)))
  set C_a : ℝ := max (M_small + 1) (max C_case1 C_case2)
  have hCa_pos : 0 < C_a := lt_of_lt_of_le (by linarith) (le_max_left _ _)
  refine ⟨k, C_a, hk_mono.monotoneOn _, fun s _ ↦ zero_lt_one.trans_le (hk_ge1 s), hk_atTop,
    hCa_pos, fun t ht s hs ↦ ?_⟩
  have hs0 : 0 ≤ s := by linarith
  have hwt_t_nn : 0 ≤ w t := hw_nn t ht; have hexp_as_pos : 0 < Real.exp (a * s) := Real.exp_pos _
  set L : ℝ := Real.log (Real.exp 1 + t)
  have hL_ge1 : 1 ≤ L := log_exp_one_add_ge_one ht
  rcases le_or_gt s (K * L) with hs_le | hs_gt
  · rcases le_or_gt t T_0 with ht_small | ht_big
    · have hs_le_max : s ≤ K * Real.log (Real.exp 1 + T_0) := hs_le.trans
        (mul_le_mul_of_nonneg_left
          (Real.log_le_log (add_pos_of_pos_of_nonneg (Real.exp_pos 1) ht) (by linarith)) hK_pos.le)
      have hw_le_M : w_tilde (t * k s) ≤ M_small :=
        hwt_mono (mem_Ici.2 (mul_nonneg ht (zero_le_one.trans (hk_ge1 s))))
          (mem_Ici.2 (mul_nonneg (zero_le_one.trans (le_max_left 1 _))
            (zero_le_one.trans (hk_ge1 _))))
          (mul_le_mul ht_small (hk_mono hs_le_max) (zero_le_one.trans (hk_ge1 s))
            (zero_le_one.trans (le_max_left 1 _)))
      have hM_le_Ca : M_small ≤ C_a := (le_add_of_nonneg_right zero_le_one).trans (le_max_left _ _)
      exact (by linarith : w_tilde (t * k s) ≤ C_a * 1).trans
        (mul_le_mul_of_nonneg_left (by linarith) hCa_pos.le)
    · have ht_Tw : T_w ≤ t := ((le_max_left _ _).trans (le_max_right _ _)).trans ht_big.le
      have ht_Twt : T_wt ≤ t * k s :=
        (((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))).trans
          ht_big.le).trans (le_mul_of_one_le_right ht (hk_ge1 s))
      have hL_UR : U_R ≤ L := log_exp_one_add_ge_of_exp_le
        (((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))).trans ht_big.le)
      have hks_le : k s ≤ (R L) ^ η := (hk_mono hs_le).trans (hk_R L hL_UR)
      have hRL_ge1 : 1 ≤ R L := hR_ge1 L hL_UR
      have hRL_pos : 0 < R L := zero_lt_one.trans_le hRL_ge1
      have hlog_tk : Real.log (Real.exp 1 + t * k s) ≤ L + (η * Real.log (R L) + Real.log 2) := by
        have harg : Real.exp 1 + t * k s ≤ 2 * Real.exp L * (R L) ^ η := by
          have hexpL : Real.exp L = Real.exp 1 + t := Real.exp_log (by positivity)
          nlinarith [mul_le_mul_of_nonneg_left hks_le ht, Real.exp_pos (1 : ℝ),
            le_mul_of_one_le_right (Real.exp_pos 1).le (Real.one_le_rpow hRL_ge1 hη_pos.le)]
        refine (Real.log_le_log (add_pos_of_pos_of_nonneg (Real.exp_pos 1)
          (mul_nonneg ht (zero_le_one.trans (hk_ge1 s)))) harg).trans_eq ?_
        rw [Real.log_mul (by positivity) (Real.rpow_pos_of_pos hRL_pos η).ne',
          Real.log_mul two_ne_zero (Real.exp_pos L).ne', Real.log_exp, Real.log_rpow hRL_pos]; ring
      have hshift_arg_nn : 0 ≤ η * Real.log (R L) + Real.log 2 :=
        add_nonneg (mul_nonneg hη_pos.le (Real.log_nonneg hRL_ge1)) (Real.log_nonneg one_le_two)
      have hht_tk : h_tilde (Real.log (Real.exp 1 + t * k s)) ≤
          C₂ * Real.exp (β * Real.log 2) * (R L) ^ (β * η) * h_tilde L := by
        have h1 := hmono_tilde
          (mem_Ici.2 (log_exp_one_add_ge_one (mul_nonneg ht (zero_le_one.trans (hk_ge1 s)))))
          (mem_Ici.2 (hL_ge1.trans (le_add_of_nonneg_right hshift_arg_nn))) hlog_tk
        have hexp_split : Real.exp (β * (η * Real.log (R L) + Real.log 2)) =
            Real.exp (β * Real.log 2) * (R L) ^ (β * η) := by
          rw [mul_add, Real.exp_add, mul_comm (Real.exp (β * Real.log 2)),
            Real.rpow_def_of_pos hRL_pos]; congr 2; ring
        exact (h1.trans (hgen_shift L (hUR_ge_T₂.trans hL_UR) _ hshift_arg_nn)).trans_eq
          (by rw [hexp_split]; ring)
      have hwt_up : w_tilde (t * k s) ≤
          d₂ * (t * k s * h_tilde (Real.log (Real.exp 1 + t * k s))) := by
        simpa [orliczProfile_apply] using (hTwt (t * k s) ht_Twt).2
      have hR_pow_le : (R L) ^ η * (R L) ^ (β * η) ≤ R L := by
        rw [← Real.rpow_add hRL_pos, show η + β * η = (1 + β) * η by ring]
        conv_rhs => rw [← Real.rpow_one (R L)]
        exact Real.rpow_le_rpow_of_exponent_le hRL_ge1 hη_lt1.le
      have hR_cancel : R L * h_tilde L = h L := div_mul_cancel₀ (h L) (hpos_tilde L hL_ge1).ne'
      have hw_low : c₁ * (t * h L) ≤ w t := by simpa [orliczProfile_apply, L] using (hTw t ht_Tw).1
      have step1 : t * k s * h_tilde (Real.log (Real.exp 1 + t * k s)) ≤
          C₂ * Real.exp (β * Real.log 2) * (t * h L) := by
        have hht_nn : 0 ≤ h_tilde (Real.log (Real.exp 1 + t * k s)) :=
          (hpos_tilde _ (log_exp_one_add_ge_one (mul_nonneg ht (zero_le_one.trans (hk_ge1 s))))).le
        exact (((mul_le_mul (mul_le_mul_of_nonneg_left hks_le ht) hht_tk hht_nn
          (mul_nonneg ht (Real.rpow_nonneg hRL_pos.le _))).trans_eq (by ring :
          t * (R L) ^ η * (C₂ * Real.exp (β * Real.log 2) * (R L) ^ (β * η) * h_tilde L) =
            C₂ * Real.exp (β * Real.log 2) * t * ((R L) ^ η * (R L) ^ (β * η)) * h_tilde L)).trans
          (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hR_pow_le (by positivity))
            (hpos_tilde L hL_ge1).le)).trans_eq (by rw [← hR_cancel]; ring)
      have hth_le : t * h L ≤ w t / c₁ := (le_div_iff₀ hc₁).2 (by linarith)
      have hcase1_bound : w_tilde (t * k s) ≤ C_case1 * w t :=
        (hwt_up.trans (mul_le_mul_of_nonneg_left step1 hd₂.le)).trans
          ((mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hth_le (by positivity))
            hd₂.le).trans_eq (by dsimp [C_case1]; ring))
      exact (hcase1_bound.trans
        (mul_le_mul_of_nonneg_right ((le_max_left _ _).trans (le_max_right _ _)) hwt_t_nn)).trans
        (mul_le_mul_of_nonneg_left (by linarith) hCa_pos.le)
  · have ht_lt_exp : t < Real.exp (s / K) := by
      have hexpL : Real.exp L = Real.exp 1 + t := Real.exp_log (by positivity)
      linarith [Real.exp_lt_exp.2 ((lt_div_iff₀ hK_pos).2 (by linarith) : L < s / K),
        Real.exp_pos (1 : ℝ)]
    have htk_nn : 0 ≤ t * k s := mul_nonneg ht (zero_le_one.trans (hk_ge1 s))
    have htk_le : t * k s ≤ Real.exp (s / K + Real.sqrt s) := by
      rw [Real.exp_add]
      exact mul_le_mul ht_lt_exp.le (by simp [k, max_eq_right hs0])
        (zero_le_one.trans (hk_ge1 s)) (Real.exp_pos _).le
    have hquad : (1 + β) * (s / K + Real.sqrt s) ≤ a * s + (1 + β) ^ 2 / (2 * a) := by
      have hsK : (1 + β) * (s / K) ≤ (a / 2) * s := by
        rw [show (1 + β) * (s / K) = ((1 + β) / K) * s by ring]
        exact mul_le_mul_of_nonneg_right hK_a hs0
      have hsq : 0 ≤ (Real.sqrt a * Real.sqrt s - (1 + β) / Real.sqrt a) ^ 2 := sq_nonneg _
      have hexpand : (Real.sqrt a * Real.sqrt s - (1 + β) / Real.sqrt a) ^ 2 =
          a * s - 2 * ((1 + β) * Real.sqrt s) + 2 * ((1 + β) ^ 2 / (2 * a)) := by
        rw [sub_sq, mul_pow, Real.sq_sqrt ha.le, Real.sq_sqrt hs0, div_pow, Real.sq_sqrt ha.le]
        field_simp [ha.ne', (Real.sqrt_pos.2 ha).ne']
      linarith
    have hrpow_le : (t * k s) ^ (1 + β) ≤
        Real.exp ((1 + β) ^ 2 / (2 * a)) * Real.exp (a * s) :=
      ((Real.rpow_le_rpow htk_nn htk_le (by positivity)).trans_eq
        (by rw [← Real.exp_mul, mul_comm])).trans
        ((Real.exp_le_exp.2 hquad).trans_eq (by rw [Real.exp_add, mul_comm]))
    exact ((hpoly _ htk_nn).trans
      (mul_le_mul_of_nonneg_left (by linarith) hAp_pos.le)).trans
      ((by dsimp [C_case2]; nlinarith [Real.exp_pos ((1 + β) ^ 2 / (2 * a)), hexp_as_pos] :
        A_p * (1 + Real.exp ((1 + β) ^ 2 / (2 * a)) * Real.exp (a * s)) ≤
          C_case2 * (1 + Real.exp (a * s))).trans
        ((mul_le_mul_of_nonneg_right ((le_max_right _ _).trans (le_max_right _ _))
          (by positivity)).trans (mul_le_mul_of_nonneg_left (by linarith) hCa_pos.le)))

/-- **Condition `(I)` for Kołodziej weights**. -/
def SatisfiesConditionI (n : ℕ) (w : ℝ → ℝ) : Prop :=
  IsKolodziejWeight n w ∧
    ∃ w_tilde : ℝ → ℝ, IsKolodziejWeight n w_tilde ∧
      ∀ a > 0, ∃ (k : ℝ → ℝ) (C_a : ℝ),
        MonotoneOn k (Ici 1) ∧ (∀ s ≥ 1, 0 < k s) ∧
        IntegrableOn (fun s ↦ (k s) ^ (-(1 : ℝ) / (n : ℝ))) (Ioi 1) ∧ 0 < C_a ∧
        ∀ t ≥ 0, ∀ s ≥ 2, w_tilde (t * k s) ≤ C_a * (1 + w t + Real.exp (a * s))

/-- Simp/grind equivalence characterization of `MeasureTheory.SatisfiesConditionI`. -/
@[simp, grind =]
theorem satisfiesConditionI_iff {n : ℕ} {w : ℝ → ℝ} :
    SatisfiesConditionI n w ↔
      IsKolodziejWeight n w ∧
        ∃ w_tilde : ℝ → ℝ, IsKolodziejWeight n w_tilde ∧
          ∀ a > 0, ∃ (k : ℝ → ℝ) (C_a : ℝ),
            MonotoneOn k (Ici 1) ∧ (∀ s ≥ 1, 0 < k s) ∧
            IntegrableOn (fun s ↦ (k s) ^ (-(1 : ℝ) / (n : ℝ))) (Ioi 1) ∧ 0 < C_a ∧
            ∀ t ≥ 0, ∀ s ≥ 2, w_tilde (t * k s) ≤ C_a * (1 + w t + Real.exp (a * s)) := Iff.rfl

end DensityMultiplierAndConditionI

end MeasureTheory
