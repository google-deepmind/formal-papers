module

public import PaperLib.MeasureTheory.Function.LorentzSpace
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

import PaperLib.MeasureTheory.Function.Basic
import TauCeti.Analysis.SpecialFunctions.Pow.Integral

/-!
# Marcinkiewicz Weak-`L^r` Decomposition, Scaling, and Fatou Lower Semicontinuity

Weak-`L^r` / Lorentz analysis infrastructure built on
`PaperLib.MeasureTheory.Function.LorentzSpace`: level-set tail bounds
(`meas_enorm_gt_le_eLorentzNorm_top`, `meas_enorm_gt_le_div_eLorentzNorm_top`), amplitude
truncations (`truncBelow`, `truncAbove`) with layer-cake `L^s`/`L^t` bounds and the homogeneous
Marcinkiewicz weak-`L^r` splitting (`exists_add_memLp_of_memLorentz_top`), translation/dilation
and critical Navier–Stokes scaling on finite-dimensional real normed spaces, Fatou lower
semicontinuity for weak `L^p` (`eLorentzNorm_top_right_le_liminf`), and a sharpness witness on
`(ℝ, volume)`.

## Main declarations

* `MeasureTheory.meas_enorm_gt_le_eLorentzNorm_top`,
  `MeasureTheory.meas_enorm_gt_le_div_eLorentzNorm_top`,
  `MeasureTheory.ae_enorm_eq_zero_of_eLorentzNorm_top_right_eq_zero`.
* `MeasureTheory.truncBelow`, `MeasureTheory.truncAbove`, `MeasureTheory.truncBelow_add_truncAbove`,
  `MeasureTheory.AEStronglyMeasurable.truncBelow`, `MeasureTheory.AEStronglyMeasurable.truncAbove`,
  `MeasureTheory.eLpNorm_truncBelow_top_le`, `MeasureTheory.eLpNorm_truncBelow_le`,
  `MeasureTheory.memLp_truncBelow_of_memLorentz_top`, `MeasureTheory.eLpNorm_truncAbove_le`,
  `MeasureTheory.memLp_truncAbove_of_memLorentz_top`.
* `MeasureTheory.weakLpSplitHighConst`, `MeasureTheory.weakLpSplitLowConst`,
  `MeasureTheory.exists_add_memLp_of_memLorentz_top`.
* `MeasureTheory.eLorentzNorm_comp_add_right`, `MeasureTheory.eLorentzNorm_comp_smul`,
  `MeasureTheory.eLorentzNorm_top_right_comp_smul`,
  `MeasureTheory.eLorentzNorm_top_right_smul_comp_smul`,
  `MeasureTheory.eLorentzNorm_top_right_smul_comp_smul_euclidean3`.
* `MeasureTheory.eLorentzNorm_top_right_le_liminf`,
  `MeasureTheory.eLorentzNorm_top_right_le_of_tendsto_ae`,
  `MeasureTheory.exists_memLorentz_top_three_trunc_witness`.
-/

public noncomputable section

open Filter Set Topology
open scoped ENNReal

namespace MeasureTheory

/-! ### Weak-`L^r` Level-Set Tail Bounds -/

section LevelSet

variable {α : Type*} [MeasurableSpace α] {μ : Measure α}

/-- **Weak-`L^r` level-set bound.** For `0 < r < ∞`, `lam > 0`, and any `f : α → E`,
`ENNReal.ofReal lam * μ {x | ENNReal.ofReal lam < ‖f x‖ₑ} ^ (r⁻¹).toReal ≤ eLorentzNorm f r ∞ μ`. -/
theorem meas_enorm_gt_le_eLorentzNorm_top {E : Type*} [ENorm E] (f : α → E)
    {r : ℝ≥0∞} (hr0 : r ≠ 0) (hrtop : r ≠ ∞) {lam : ℝ} (hlam : 0 < lam) (μ : Measure α) :
    ENNReal.ofReal lam * μ {x | ENNReal.ofReal lam < ‖f x‖ₑ} ^ (r⁻¹).toReal ≤
      eLorentzNorm f r ∞ μ := by
  rw [eLorentzNorm_top_right_eq_iSup_meas_lt f hr0 hrtop μ]
  exact le_iSup₂_of_le lam (mem_Ioi.2 hlam) le_rfl

/-- **Weak-`L^r` tail measure bound.** For `0 < r < ∞`, `lam > 0`, and any `f : α → E`,
`μ {x | ENNReal.ofReal lam < ‖f x‖ₑ} ≤ (eLorentzNorm f r ∞ μ / ENNReal.ofReal lam) ^ r.toReal`. -/
theorem meas_enorm_gt_le_div_eLorentzNorm_top {E : Type*} [ENorm E] (f : α → E)
    {r : ℝ≥0∞} (hr0 : r ≠ 0) (hrtop : r ≠ ∞) {lam : ℝ} (hlam : 0 < lam) (μ : Measure α) :
    μ {x | ENNReal.ofReal lam < ‖f x‖ₑ} ≤
      (eLorentzNorm f r ∞ μ / ENNReal.ofReal lam) ^ r.toReal := by
  have hr : 0 < r.toReal := ENNReal.toReal_pos hr0 hrtop
  have h1 := meas_enorm_gt_le_eLorentzNorm_top f hr0 hrtop hlam μ
  have hdiv : μ {x | ENNReal.ofReal lam < ‖f x‖ₑ} ^ (r⁻¹).toReal ≤
      eLorentzNorm f r ∞ μ / ENNReal.ofReal lam :=
    (ENNReal.le_div_iff_mul_le (Or.inl (ENNReal.ofReal_pos.2 hlam).ne')
      (Or.inl ENNReal.ofReal_ne_top)).2 (by rwa [mul_comm])
  have hpow := ENNReal.rpow_le_rpow hdiv hr.le
  rwa [← ENNReal.rpow_mul, ENNReal.toReal_inv, inv_mul_cancel₀ hr.ne', ENNReal.rpow_one] at hpow

/-- If `eLorentzNorm f r ∞ μ = 0` for `0 < r < ∞`, then `‖f x‖ₑ = 0` for `μ`-almost every `x`. -/
theorem ae_enorm_eq_zero_of_eLorentzNorm_top_right_eq_zero {E : Type*} [ENorm E]
    {f : α → E} {r : ℝ≥0∞} (hr0 : r ≠ 0) (hrtop : r ≠ ∞)
    (hf0 : eLorentzNorm f r ∞ μ = 0) : ∀ᵐ x ∂μ, ‖f x‖ₑ = 0 := by
  rw [ae_iff]
  have hsub : {x | ¬ ‖f x‖ₑ = 0} ⊆ ⋃ n : ℕ, {x | ENNReal.ofReal ((n + 1 : ℝ)⁻¹) < ‖f x‖ₑ} := by
    intro x hx
    obtain ⟨n, hn⟩ := ENNReal.exists_inv_nat_lt hx
    refine mem_iUnion.2 ⟨n, lt_of_le_of_lt ?_ hn⟩
    rw [ENNReal.ofReal_inv_of_pos (by positivity),
      ENNReal.ofReal_add (Nat.cast_nonneg n) zero_le_one,
      ENNReal.ofReal_natCast, ENNReal.ofReal_one]
    exact ENNReal.inv_le_inv' le_self_add
  refine measure_mono_null hsub (measure_iUnion_null fun n ↦ ?_)
  have hr : 0 < r.toReal := ENNReal.toReal_pos hr0 hrtop
  have hbound := meas_enorm_gt_le_div_eLorentzNorm_top f hr0 hrtop
    (inv_pos.2 (by positivity : (0 : ℝ) < (n : ℝ) + 1)) μ
  rw [hf0, ENNReal.zero_div, ENNReal.zero_rpow_of_pos hr] at hbound
  exact nonpos_iff_eq_zero.1 hbound

end LevelSet

/-! ### Amplitude Truncations and Homogeneous Marcinkiewicz Splitting -/

section Truncations

variable {α E : Type*} [SeminormedAddCommGroup E]

/-- Lower amplitude truncation of `f : α → E` at threshold `lam : ℝ`: retains `f x` where
`‖f x‖ ≤ lam` and sets it to `0` otherwise. -/
def truncBelow (lam : ℝ) (f : α → E) : α → E := {x | ‖f x‖ ≤ lam}.indicator f

/-- Upper amplitude truncation of `f : α → E` at threshold `lam : ℝ`: retains `f x` where
`lam < ‖f x‖` and sets it to `0` otherwise. -/
def truncAbove (lam : ℝ) (f : α → E) : α → E := {x | lam < ‖f x‖}.indicator f

/-- Definitional unfolding of `MeasureTheory.truncBelow`. -/
theorem truncBelow_def (lam : ℝ) (f : α → E) :
    truncBelow lam f = {x | ‖f x‖ ≤ lam}.indicator f := (rfl)

/-- Definitional unfolding of `MeasureTheory.truncAbove`. -/
theorem truncAbove_def (lam : ℝ) (f : α → E) :
    truncAbove lam f = {x | lam < ‖f x‖}.indicator f := (rfl)

@[simp, grind =]
theorem truncBelow_apply (lam : ℝ) (f : α → E) (x : α) :
    truncBelow lam f x = if ‖f x‖ ≤ lam then f x else 0 := (rfl)

@[simp, grind =]
theorem truncAbove_apply (lam : ℝ) (f : α → E) (x : α) :
    truncAbove lam f x = if lam < ‖f x‖ then f x else 0 := (rfl)

/-- Pointwise decomposition of `f` into its lower and upper amplitude truncations at `lam`. -/
@[simp, grind =]
theorem truncBelow_add_truncAbove (lam : ℝ) (f : α → E) :
    truncBelow lam f + truncAbove lam f = f := by
  ext x; simp only [Pi.add_apply, truncBelow_apply, truncAbove_apply]
  by_cases h : ‖f x‖ ≤ lam <;> simp [h, not_lt.2, lt_of_not_ge]

end Truncations

section MarcinkiewiczSplitting

variable {α : Type*} [MeasurableSpace α] {μ : Measure α}

/-- `truncBelow` preserves almost-everywhere strong measurability. -/
theorem AEStronglyMeasurable.truncBelow {E : Type*} [SeminormedAddCommGroup E] {f : α → E}
    (hf : AEStronglyMeasurable f μ) (lam : ℝ) : AEStronglyMeasurable (truncBelow lam f) μ :=
  hf.indicator₀ (nullMeasurableSet_le hf.norm aestronglyMeasurable_const)

/-- `truncAbove` preserves almost-everywhere strong measurability. -/
theorem AEStronglyMeasurable.truncAbove {E : Type*} [SeminormedAddCommGroup E] {f : α → E}
    (hf : AEStronglyMeasurable f μ) (lam : ℝ) : AEStronglyMeasurable (truncAbove lam f) μ :=
  hf.indicator₀ (nullMeasurableSet_lt aestronglyMeasurable_const hf.norm)

/-- **`L^∞` bound on the lower amplitude truncation.** For every `lam : ℝ` and
`AEStronglyMeasurable f μ`, `eLpNorm (truncBelow lam f) ∞ μ ≤ ENNReal.ofReal lam`. -/
theorem eLpNorm_truncBelow_top_le {E : Type*} [SeminormedAddCommGroup E] {f : α → E}
    (hf : AEStronglyMeasurable f μ) (lam : ℝ) :
    eLpNorm (truncBelow lam f) ∞ μ ≤ ENNReal.ofReal lam := by
  rw [eLpNorm_exponent_top (hf.truncBelow lam)]
  refine eLpNormEssSup_le_of_ae_eNorm_bound (Eventually.of_forall fun x ↦ ?_)
  rw [truncBelow_apply]
  split_ifs with h
  · rw [← ofReal_norm]; exact ENNReal.ofReal_le_ofReal h
  · simp

private lemma tail_bound_mul_rpow {E : Type*} [ENorm E] (f : α → E)
    {r : ℝ≥0∞} (hr0 : r ≠ 0) (hrtop : r ≠ ∞) {u : ℝ} (hu : 0 < u) (μ : Measure α) :
    μ {x | ENNReal.ofReal u < ‖f x‖ₑ} ≤
      eLorentzNorm f r ∞ μ ^ r.toReal * ENNReal.ofReal (u ^ (-r.toReal)) := by
  have hr : 0 < r.toReal := ENNReal.toReal_pos hr0 hrtop
  refine (meas_enorm_gt_le_div_eLorentzNorm_top f hr0 hrtop hu μ).trans_eq ?_
  rw [div_eq_mul_inv, ENNReal.mul_rpow_of_nonneg _ _ hr.le, ← ENNReal.ofReal_inv_of_pos hu,
    ENNReal.ofReal_rpow_of_pos (inv_pos.2 hu), Real.inv_rpow hu.le, ← Real.rpow_neg hu.le]

private lemma rpow_ofReal_mul_pow_eq {C lam a r : ℝ} {M : ℝ≥0∞}
    (hC : 0 < C) (hlam : 0 < lam) (ha : 0 < a) :
    (ENNReal.ofReal (C * lam ^ (a - r)) * M ^ r) ^ (1 / a) =
      ENNReal.ofReal (C ^ (1 / a) * lam ^ (1 - r / a)) * M ^ (r / a) := by
  rw [ENNReal.mul_rpow_of_nonneg _ _ (by positivity), ← ENNReal.rpow_mul,
    ENNReal.ofReal_rpow_of_pos (by positivity),
    Real.mul_rpow hC.le (Real.rpow_nonneg hlam.le _), ← Real.rpow_mul hlam.le]
  congr 2
  · congr 2; field_simp
  · ring

/-- **`L^s` bound on the lower amplitude truncation (`r < s < ∞`).** For `0 < r < s < ∞`,
`lam > 0`, and `AEStronglyMeasurable f μ`, the layer-cake estimate bounds
`eLpNorm (truncBelow lam f) s μ` in terms of `lam` and `eLorentzNorm f r ∞ μ`. -/
theorem eLpNorm_truncBelow_le {E : Type*} [SeminormedAddCommGroup E] {f : α → E}
    (hf : AEStronglyMeasurable f μ) {r s : ℝ≥0∞} (hr0 : r ≠ 0) (hrs : r < s) (hstop : s ≠ ∞)
    {lam : ℝ} (hlam : 0 < lam) :
    eLpNorm (truncBelow lam f) s μ ≤
      ENNReal.ofReal ((s.toReal / (s.toReal - r.toReal)) ^ (1 / s.toReal) *
        lam ^ (1 - r.toReal / s.toReal)) * eLorentzNorm f r ∞ μ ^ (r.toReal / s.toReal) := by
  have hrtop : r ≠ ∞ := ne_top_of_lt hrs
  have hs0 : s ≠ 0 := (pos_iff_ne_zero.2 hr0 |>.trans hrs).ne'
  have hs : 0 < s.toReal := ENNReal.toReal_pos hs0 hstop
  have hdiff : 0 < s.toReal - r.toReal := sub_pos.2 (ENNReal.toReal_strict_mono hstop hrs)
  have hmeas_g : AEStronglyMeasurable (truncBelow lam f) μ := hf.truncBelow lam
  have hset_empty : ∀ u : ℝ, lam ≤ u → {x | ENNReal.ofReal u < ‖truncBelow lam f x‖ₑ} = ∅ := by
    intro u hu; ext x
    simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false, not_lt, truncBelow_apply]
    split_ifs with hx
    · rw [← ofReal_norm]; exact ENNReal.ofReal_le_ofReal (hx.trans hu)
    · simp
  have hset_sub : ∀ u : ℝ,
      {x | ENNReal.ofReal u < ‖truncBelow lam f x‖ₑ} ⊆ {x | ENNReal.ofReal u < ‖f x‖ₑ} := by
    intro u x hx; simp only [mem_ofPred_eq, truncBelow_apply] at hx ⊢
    split_ifs at hx with h
    · exact hx
    · simp at hx
  have hint_eq : ∫⁻ u in Ioi (0 : ℝ), μ {x | ENNReal.ofReal u < ‖truncBelow lam f x‖ₑ} *
      ENNReal.ofReal (u ^ (s.toReal - 1)) =
      ∫⁻ u in Ioo (0 : ℝ) lam, μ {x | ENNReal.ofReal u < ‖truncBelow lam f x‖ₑ} *
        ENNReal.ofReal (u ^ (s.toReal - 1)) := by
    have hunion : Ioi (0 : ℝ) = Ioo 0 lam ∪ Ici lam := by
      ext u; simp only [mem_Ioi, mem_union, mem_Ioo, mem_Ici]
      exact ⟨fun hu ↦ (lt_or_ge u lam).imp (fun h ↦ ⟨hu, h⟩) id,
        fun h ↦ h.elim And.left hlam.trans_le⟩
    have hzero : ∫⁻ u in Ici lam, μ {x | ENNReal.ofReal u < ‖truncBelow lam f x‖ₑ} *
        ENNReal.ofReal (u ^ (s.toReal - 1)) = 0 := by
      rw [setLIntegral_congr_fun measurableSet_Ici (g := fun _ ↦ 0)
        fun u (hu : lam ≤ u) ↦ by rw [hset_empty u hu, measure_empty, zero_mul], lintegral_zero]
    rw [hunion, lintegral_union measurableSet_Ici
      (disjoint_left.2 fun _ (h1 : _ ∈ Ioo _ _) (h2 : _ ∈ Ici _) ↦ h1.2.not_ge h2), hzero, add_zero]
  have hint_le : ∫⁻ x, ‖truncBelow lam f x‖ₑ ^ s.toReal ∂μ ≤
      ENNReal.ofReal (s.toReal / (s.toReal - r.toReal) * lam ^ (s.toReal - r.toReal)) *
        eLorentzNorm f r ∞ μ ^ r.toReal := by
    rw [TauCeti.lintegral_rpow_eq_lintegral_meas_ofReal_lt_mul μ hmeas_g.eNorm hs, hint_eq]
    calc ENNReal.ofReal s.toReal * ∫⁻ u in Ioo (0 : ℝ) lam,
            μ {x | ENNReal.ofReal u < ‖truncBelow lam f x‖ₑ} * ENNReal.ofReal (u ^ (s.toReal - 1))
        ≤ ENNReal.ofReal s.toReal * ∫⁻ u in Ioo (0 : ℝ) lam,
            eLorentzNorm f r ∞ μ ^ r.toReal * ENNReal.ofReal (u ^ (s.toReal - r.toReal - 1)) := by
          refine mul_le_mul_right (setLIntegral_mono' measurableSet_Ioo fun u hu ↦ ?_) _
          have htail := (measure_mono (hset_sub u)).trans (tail_bound_mul_rpow f hr0 hrtop hu.1 μ)
          refine (mul_le_mul_left htail _).trans_eq ?_
          rw [mul_assoc, ← ENNReal.ofReal_mul (Real.rpow_nonneg hu.1.le _), ← Real.rpow_add hu.1]
          congr 3; ring
      _ = ENNReal.ofReal s.toReal * (eLorentzNorm f r ∞ μ ^ r.toReal *
            ENNReal.ofReal (lam ^ (s.toReal - r.toReal) / (s.toReal - r.toReal))) := by
          rw [lintegral_const_mul _ (by fun_prop),
            TauCeti.lintegral_ofReal_rpow_Ioo (by linarith) hlam.le, sub_add_cancel]
      _ = ENNReal.ofReal (s.toReal / (s.toReal - r.toReal) * lam ^ (s.toReal - r.toReal)) *
            eLorentzNorm f r ∞ μ ^ r.toReal := by
          rw [mul_comm (eLorentzNorm f r ∞ μ ^ r.toReal), ← mul_assoc,
            ← ENNReal.ofReal_mul hs.le]; congr 2; ring
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hs0 hstop hmeas_g]
  exact (ENNReal.rpow_le_rpow hint_le (by positivity : (0 : ℝ) ≤ 1 / s.toReal)).trans_eq
    (rpow_ofReal_mul_pow_eq (by positivity) hlam hs)

/-- If `f ∈ L^{r,∞}(μ)` with `0 < r < s ≤ ∞` and `lam > 0`, then `truncBelow lam f ∈ L^s(μ)`. -/
theorem memLp_truncBelow_of_memLorentz_top {E : Type*} [SeminormedAddCommGroup E] {f : α → E}
    {r s : ℝ≥0∞} (hr0 : r ≠ 0) (hrs : r < s) {lam : ℝ} (hlam : 0 < lam)
    (hf : MemLorentz f r ∞ μ) : MemLp (truncBelow lam f) s μ := by
  rcases memLorentz_iff.1 hf with ⟨hfm, hfn⟩
  have hs0 : s ≠ 0 := ((pos_iff_ne_zero.2 hr0).trans hrs).ne'
  rw [memLp_iff_eLpNorm_of_ne_zero hs0]
  rcases eq_or_ne s ∞ with rfl | hstop
  · exact (eLpNorm_truncBelow_top_le hfm lam).trans_lt ENNReal.ofReal_lt_top
  · exact (eLpNorm_truncBelow_le hfm hr0 hrs hstop hlam).trans_lt
      (ENNReal.mul_lt_top ENNReal.ofReal_lt_top
        (ENNReal.rpow_lt_top_of_nonneg (by positivity) hfn.ne))

/-- **`L^t` bound on the upper amplitude truncation (`0 < t < r < ∞`).** For `0 < t < r < ∞`,
`lam > 0`, and `AEStronglyMeasurable f μ`, the layer-cake estimate bounds
`eLpNorm (truncAbove lam f) t μ` in terms of `lam` and `eLorentzNorm f r ∞ μ`. -/
theorem eLpNorm_truncAbove_le {E : Type*} [SeminormedAddCommGroup E] {f : α → E}
    (hf : AEStronglyMeasurable f μ) {t r : ℝ≥0∞} (ht0 : t ≠ 0) (htr : t < r) (hrtop : r ≠ ∞)
    {lam : ℝ} (hlam : 0 < lam) :
    eLpNorm (truncAbove lam f) t μ ≤
      ENNReal.ofReal ((r.toReal / (r.toReal - t.toReal)) ^ (1 / t.toReal) *
        lam ^ (1 - r.toReal / t.toReal)) * eLorentzNorm f r ∞ μ ^ (r.toReal / t.toReal) := by
  have httop : t ≠ ∞ := ne_top_of_lt htr
  have hr0 : r ≠ 0 := (pos_iff_ne_zero.2 ht0 |>.trans htr).ne'
  have ht : 0 < t.toReal := ENNReal.toReal_pos ht0 httop
  have hr : 0 < r.toReal := ENNReal.toReal_pos hr0 hrtop
  have hdiff : 0 < r.toReal - t.toReal := sub_pos.2 (ENNReal.toReal_strict_mono hrtop htr)
  have hdiff' : t.toReal - r.toReal ≠ 0 := by linarith
  have hmeas_h : AEStronglyMeasurable (truncAbove lam f) μ := hf.truncAbove lam
  have hset_le : ∀ u : ℝ, u ≤ lam →
      {x | ENNReal.ofReal u < ‖truncAbove lam f x‖ₑ} = {x | ENNReal.ofReal lam < ‖f x‖ₑ} := by
    intro u hul; ext x; simp only [mem_ofPred_eq, truncAbove_apply]
    split_ifs with hx
    · rw [← ofReal_norm, ENNReal.ofReal_lt_ofReal_iff (hlam.trans hx),
        ENNReal.ofReal_lt_ofReal_iff (hlam.trans hx)]
      exact ⟨fun _ ↦ hx, fun _ ↦ hul.trans_lt hx⟩
    · rw [eNorm_zero, ← ofReal_norm]
      exact ⟨fun h ↦ (not_lt_zero h).elim,
        fun h ↦ (hx ((ENNReal.ofReal_lt_ofReal_iff_of_nonneg hlam.le).1 h)).elim⟩
  have hset_gt : ∀ u : ℝ, lam < u →
      {x | ENNReal.ofReal u < ‖truncAbove lam f x‖ₑ} = {x | ENNReal.ofReal u < ‖f x‖ₑ} := by
    intro u hlu; ext x; simp only [mem_ofPred_eq, truncAbove_apply]
    split_ifs with hx
    · rfl
    · rw [eNorm_zero, ← ofReal_norm]
      exact ⟨fun h ↦ (not_lt_zero h).elim, fun h ↦
        (hx (hlu.trans ((ENNReal.ofReal_lt_ofReal_iff_of_nonneg (hlam.trans hlu).le).1 h))).elim⟩
  have hpart1 : ENNReal.ofReal t.toReal * ∫⁻ u in Ioc (0 : ℝ) lam,
      μ {x | ENNReal.ofReal u < ‖truncAbove lam f x‖ₑ} * ENNReal.ofReal (u ^ (t.toReal - 1)) ≤
      ENNReal.ofReal (lam ^ (t.toReal - r.toReal)) * eLorentzNorm f r ∞ μ ^ r.toReal := by
    rw [← setLIntegral_congr Ioo_ae_eq_Ioc]
    calc ENNReal.ofReal t.toReal * ∫⁻ u in Ioo (0 : ℝ) lam,
            μ {x | ENNReal.ofReal u < ‖truncAbove lam f x‖ₑ} * ENNReal.ofReal (u ^ (t.toReal - 1))
        ≤ ENNReal.ofReal t.toReal * ∫⁻ u in Ioo (0 : ℝ) lam,
            (eLorentzNorm f r ∞ μ ^ r.toReal * ENNReal.ofReal (lam ^ (-r.toReal))) *
              ENNReal.ofReal (u ^ (t.toReal - 1)) := by
          refine mul_le_mul_right (setLIntegral_mono' measurableSet_Ioo fun u hu ↦ ?_) _
          rw [hset_le u hu.2.le]
          exact mul_le_mul_left (tail_bound_mul_rpow f hr0 hrtop hlam μ) _
      _ = ENNReal.ofReal t.toReal *
            ((eLorentzNorm f r ∞ μ ^ r.toReal * ENNReal.ofReal (lam ^ (-r.toReal))) *
              ENNReal.ofReal (lam ^ t.toReal / t.toReal)) := by
          rw [lintegral_const_mul _ (by fun_prop),
            TauCeti.lintegral_ofReal_rpow_Ioo (by linarith) hlam.le, sub_add_cancel]
      _ = ENNReal.ofReal (lam ^ (t.toReal - r.toReal)) * eLorentzNorm f r ∞ μ ^ r.toReal := by
          rw [mul_assoc (eLorentzNorm f r ∞ μ ^ r.toReal),
            ← ENNReal.ofReal_mul (Real.rpow_nonneg hlam.le _),
            mul_comm (eLorentzNorm f r ∞ μ ^ r.toReal), ← mul_assoc, ← ENNReal.ofReal_mul ht.le]
          congr 2; rw [← mul_assoc, mul_comm t.toReal, mul_assoc, mul_div_cancel₀ _ ht.ne',
            mul_comm, ← Real.rpow_add hlam, sub_eq_add_neg]
  have hpart2 : ENNReal.ofReal t.toReal * ∫⁻ u in Ioi lam,
      μ {x | ENNReal.ofReal u < ‖truncAbove lam f x‖ₑ} * ENNReal.ofReal (u ^ (t.toReal - 1)) ≤
      ENNReal.ofReal (t.toReal / (r.toReal - t.toReal) * lam ^ (t.toReal - r.toReal)) *
        eLorentzNorm f r ∞ μ ^ r.toReal := by
    calc ENNReal.ofReal t.toReal * ∫⁻ u in Ioi lam,
            μ {x | ENNReal.ofReal u < ‖truncAbove lam f x‖ₑ} * ENNReal.ofReal (u ^ (t.toReal - 1))
        ≤ ENNReal.ofReal t.toReal * ∫⁻ u in Ioi lam,
            eLorentzNorm f r ∞ μ ^ r.toReal * ENNReal.ofReal (u ^ (t.toReal - r.toReal - 1)) := by
          refine mul_le_mul_right (setLIntegral_mono' measurableSet_Ioi fun u (hu : lam < u) ↦ ?_) _
          rw [hset_gt u hu]
          refine (mul_le_mul_left (tail_bound_mul_rpow f hr0 hrtop (hlam.trans hu) μ) _).trans_eq ?_
          rw [mul_assoc, ← ENNReal.ofReal_mul (Real.rpow_nonneg (hlam.trans hu).le _),
            ← Real.rpow_add (hlam.trans hu)]; congr 3; ring
      _ = ENNReal.ofReal t.toReal * (eLorentzNorm f r ∞ μ ^ r.toReal *
            ENNReal.ofReal (-lam ^ (t.toReal - r.toReal) / (t.toReal - r.toReal))) := by
          rw [lintegral_const_mul _ (by fun_prop),
            TauCeti.lintegral_ofReal_rpow_Ioi_of_lt (by linarith) hlam, sub_add_cancel]
      _ = ENNReal.ofReal (t.toReal / (r.toReal - t.toReal) * lam ^ (t.toReal - r.toReal)) *
            eLorentzNorm f r ∞ μ ^ r.toReal := by
          rw [mul_comm (eLorentzNorm f r ∞ μ ^ r.toReal), ← mul_assoc, ← ENNReal.ofReal_mul ht.le]
          congr 2; field_simp [hdiff', hdiff.ne']; ring
  have hint_le : ∫⁻ x, ‖truncAbove lam f x‖ₑ ^ t.toReal ∂μ ≤
      ENNReal.ofReal (r.toReal / (r.toReal - t.toReal) * lam ^ (t.toReal - r.toReal)) *
        eLorentzNorm f r ∞ μ ^ r.toReal := by
    rw [TauCeti.lintegral_rpow_eq_lintegral_meas_ofReal_lt_mul μ hmeas_h.eNorm ht,
      ← Ioc_union_Ioi_eq_Ioi hlam.le, lintegral_union measurableSet_Ioi Ioc_disjoint_Ioi_same,
      mul_add]
    refine (add_le_add hpart1 hpart2).trans_eq ?_
    rw [← add_mul, ← ENNReal.ofReal_add (Real.rpow_nonneg hlam.le _) (by positivity)]
    congr 2; field_simp; ring
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal ht0 httop hmeas_h]
  exact (ENNReal.rpow_le_rpow hint_le (by positivity : (0 : ℝ) ≤ 1 / t.toReal)).trans_eq
    (rpow_ofReal_mul_pow_eq (by positivity) hlam ht)

/-- If `f ∈ L^{r,∞}(μ)` with `0 < t < r < ∞` and `lam > 0`, then `truncAbove lam f ∈ L^t(μ)`. -/
theorem memLp_truncAbove_of_memLorentz_top {E : Type*} [SeminormedAddCommGroup E] {f : α → E}
    {t r : ℝ≥0∞} (ht0 : t ≠ 0) (htr : t < r) (hrtop : r ≠ ∞) {lam : ℝ} (hlam : 0 < lam)
    (hf : MemLorentz f r ∞ μ) : MemLp (truncAbove lam f) t μ := by
  rcases memLorentz_iff.1 hf with ⟨hfm, hfn⟩
  exact (memLp_iff_eLpNorm_of_ne_zero ht0).2
    ((eLpNorm_truncAbove_le hfm ht0 htr hrtop hlam).trans_lt
      (ENNReal.mul_lt_top ENNReal.ofReal_lt_top
        (ENNReal.rpow_lt_top_of_nonneg (by positivity) hfn.ne)))

/-- Homogeneous high-exponent constant for the Marcinkiewicz weak-`L^r` decomposition into
`L^s + L^t` (`r < s ≤ ∞`): `1` at `s = ∞`, `(s / (s - r)) ^ (1 / s)` for `r < s < ∞`, and `0`
otherwise. -/
def weakLpSplitHighConst (r s : ℝ≥0∞) : ℝ≥0∞ :=
  if s = ∞ then 1
  else if r < s then ENNReal.ofReal ((s.toReal / (s.toReal - r.toReal)) ^ (1 / s.toReal))
  else 0

/-- Homogeneous low-exponent constant for the Marcinkiewicz weak-`L^r` decomposition into
`L^s + L^t` (`0 < t < r < ∞`): `(r / (r - t)) ^ (1 / t)` for `0 < t < r < ∞`, and `0` otherwise. -/
def weakLpSplitLowConst (r t : ℝ≥0∞) : ℝ≥0∞ :=
  if 0 < t ∧ t < r ∧ r < ∞ then
    ENNReal.ofReal ((r.toReal / (r.toReal - t.toReal)) ^ (1 / t.toReal))
  else 0

/-- Definitional unfolding of `MeasureTheory.weakLpSplitHighConst`. -/
theorem weakLpSplitHighConst_def (r s : ℝ≥0∞) :
    weakLpSplitHighConst r s =
      if s = ∞ then 1
      else if r < s then ENNReal.ofReal ((s.toReal / (s.toReal - r.toReal)) ^ (1 / s.toReal))
      else 0 := (rfl)

/-- Definitional unfolding of `MeasureTheory.weakLpSplitLowConst`. -/
theorem weakLpSplitLowConst_def (r t : ℝ≥0∞) :
    weakLpSplitLowConst r t =
      if 0 < t ∧ t < r ∧ r < ∞ then
        ENNReal.ofReal ((r.toReal / (r.toReal - t.toReal)) ^ (1 / t.toReal))
      else 0 := (rfl)

@[simp, grind =]
theorem weakLpSplitHighConst_top (r : ℝ≥0∞) : weakLpSplitHighConst r ∞ = 1 := by
  simp [weakLpSplitHighConst]

/-- Evaluation of `weakLpSplitHighConst r s` for `r < s < ∞`. -/
theorem weakLpSplitHighConst_of_lt {r s : ℝ≥0∞} (hrs : r < s) (hstop : s ≠ ∞) :
    weakLpSplitHighConst r s =
      ENNReal.ofReal ((s.toReal / (s.toReal - r.toReal)) ^ (1 / s.toReal)) := by
  simp [weakLpSplitHighConst, hstop, hrs]

/-- Evaluation of `weakLpSplitLowConst r t` for `0 < t < r < ∞`. -/
theorem weakLpSplitLowConst_of_lt {r t : ℝ≥0∞} (ht0 : t ≠ 0) (htr : t < r) (hrtop : r ≠ ∞) :
    weakLpSplitLowConst r t =
      ENNReal.ofReal ((r.toReal / (r.toReal - t.toReal)) ^ (1 / t.toReal)) := by
  simp [weakLpSplitLowConst, pos_iff_ne_zero.2 ht0, htr, lt_top_iff_ne_top.2 hrtop]

/-- `weakLpSplitHighConst r s` is strictly positive whenever `r < s`. -/
theorem weakLpSplitHighConst_pos {r s : ℝ≥0∞} (hrs : r < s) : 0 < weakLpSplitHighConst r s := by
  rcases eq_or_ne s ∞ with rfl | hstop
  · simp
  · rw [weakLpSplitHighConst_of_lt hrs hstop, ENNReal.ofReal_pos]
    have hs : 0 < s.toReal := ENNReal.toReal_pos (zero_le.trans_lt hrs).ne' hstop
    have hdiff : 0 < s.toReal - r.toReal := sub_pos.2 (ENNReal.toReal_strict_mono hstop hrs)
    positivity

/-- `weakLpSplitHighConst r s` is always finite. -/
theorem weakLpSplitHighConst_lt_top (r s : ℝ≥0∞) : weakLpSplitHighConst r s < ∞ := by
  rw [weakLpSplitHighConst_def]; split_ifs <;> simp

/-- `weakLpSplitLowConst r t` is strictly positive whenever `0 < t < r < ∞`. -/
theorem weakLpSplitLowConst_pos {r t : ℝ≥0∞} (ht0 : t ≠ 0) (htr : t < r) (hrtop : r ≠ ∞) :
    0 < weakLpSplitLowConst r t := by
  rw [weakLpSplitLowConst_of_lt ht0 htr hrtop, ENNReal.ofReal_pos]
  have hr : 0 < r.toReal := ENNReal.toReal_pos ((pos_iff_ne_zero.2 ht0).trans htr).ne' hrtop
  have hdiff : 0 < r.toReal - t.toReal := sub_pos.2 (ENNReal.toReal_strict_mono hrtop htr)
  positivity

/-- `weakLpSplitLowConst r t` is always finite. -/
theorem weakLpSplitLowConst_lt_top (r t : ℝ≥0∞) : weakLpSplitLowConst r t < ∞ := by
  rw [weakLpSplitLowConst_def]; split_ifs <;> simp

/-- **Homogeneous Marcinkiewicz weak-`L^r` decomposition.** For `0 < t < r < s ≤ ∞` and
`f ∈ L^{r,∞}(μ)`, there exist `f₁ ∈ L^s(μ)` and `f₂ ∈ L^t(μ)` with `f = f₁ + f₂` pointwise and
homogeneous norm bounds `eLpNorm f₁ s μ ≤ weakLpSplitHighConst r s * eLorentzNorm f r ∞ μ` and
`eLpNorm f₂ t μ ≤ weakLpSplitLowConst r t * eLorentzNorm f r ∞ μ`. -/
theorem exists_add_memLp_of_memLorentz_top {E : Type*} [SeminormedAddCommGroup E]
    {f : α → E} {t r s : ℝ≥0∞} (ht0 : t ≠ 0) (htr : t < r) (hrs : r < s)
    (hf : MemLorentz f r ∞ μ) :
    ∃ f₁ f₂ : α → E, f = f₁ + f₂ ∧
      MemLp f₁ s μ ∧ eLpNorm f₁ s μ ≤ weakLpSplitHighConst r s * eLorentzNorm f r ∞ μ ∧
      MemLp f₂ t μ ∧ eLpNorm f₂ t μ ≤ weakLpSplitLowConst r t * eLorentzNorm f r ∞ μ := by
  rcases memLorentz_iff.1 hf with ⟨hfm, hfn⟩
  have hr0 : r ≠ 0 := ((pos_iff_ne_zero.2 ht0).trans htr).ne'
  have hrtop : r ≠ ∞ := ne_top_of_lt hrs
  rcases eq_or_ne (eLorentzNorm f r ∞ μ) 0 with hM0 | hM0
  · have hae := ae_enorm_eq_zero_of_eLorentzNorm_top_right_eq_zero hr0 hrtop hM0
    have hf_zero : eLpNorm f s μ = 0 := le_antisymm (by
      simpa using eLpNorm_mono_eNorm_ae (g := (0 : α → E)) hfm (hae.mono fun _ hx ↦ by simp [hx]))
      zero_le
    have hs0 : s ≠ 0 := ((pos_iff_ne_zero.2 hr0).trans hrs).ne'
    refine ⟨f, 0, (add_zero f).symm, (memLp_iff_eLpNorm_of_ne_zero hs0).2 (by simp [hf_zero]),
      by simp [hf_zero], MemLp.zero, by simp⟩
  · set lam : ℝ := (eLorentzNorm f r ∞ μ).toReal
    have hlam : 0 < lam := ENNReal.toReal_pos hM0 hfn.ne
    have hM_eq : eLorentzNorm f r ∞ μ = ENNReal.ofReal lam := (ENNReal.ofReal_toReal hfn.ne).symm
    refine ⟨truncBelow lam f, truncAbove lam f, (truncBelow_add_truncAbove lam f).symm,
      memLp_truncBelow_of_memLorentz_top hr0 hrs hlam hf, ?_,
      memLp_truncAbove_of_memLorentz_top ht0 htr hrtop hlam hf, ?_⟩
    · rcases eq_or_ne s ∞ with rfl | hstop
      · rw [weakLpSplitHighConst_top, one_mul, hM_eq]
        exact eLpNorm_truncBelow_top_le hfm lam
      · refine (eLpNorm_truncBelow_le hfm hr0 hrs hstop hlam).trans_eq ?_
        have hs : 0 < s.toReal := ENNReal.toReal_pos ((pos_iff_ne_zero.2 hr0).trans hrs).ne' hstop
        have hdiff : 0 < s.toReal - r.toReal := sub_pos.2 (ENNReal.toReal_strict_mono hstop hrs)
        rw [weakLpSplitHighConst_of_lt hrs hstop, ENNReal.ofReal_mul (by positivity), mul_assoc,
          hM_eq, ENNReal.ofReal_rpow_of_pos hlam,
          ← ENNReal.ofReal_mul (Real.rpow_nonneg hlam.le _), ← Real.rpow_add hlam,
          sub_add_cancel, Real.rpow_one]
    · refine (eLpNorm_truncAbove_le hfm ht0 htr hrtop hlam).trans_eq ?_
      have hr : 0 < r.toReal := ENNReal.toReal_pos hr0 hrtop
      have hdiff : 0 < r.toReal - t.toReal := sub_pos.2 (ENNReal.toReal_strict_mono hrtop htr)
      rw [weakLpSplitLowConst_of_lt ht0 htr hrtop, ENNReal.ofReal_mul (by positivity), mul_assoc,
        hM_eq, ENNReal.ofReal_rpow_of_pos hlam,
        ← ENNReal.ofReal_mul (Real.rpow_nonneg hlam.le _), ← Real.rpow_add hlam,
        sub_add_cancel, Real.rpow_one]

end MarcinkiewiczSplitting

/-! ### Translation and Dilation Scaling on Finite-Dimensional Real Normed Spaces -/

section Scaling

/-- **Translation invariance of `eLorentzNorm`.** For any right-invariant measure `μ` on a
measurable additive group `V` and any `a : V`, `f : V → E`, and `p, q : ℝ≥0∞`,
`eLorentzNorm (fun x ↦ f (x + a)) p q μ = eLorentzNorm f p q μ`. -/
theorem eLorentzNorm_comp_add_right {V E : Type*} [AddGroup V] [MeasurableSpace V]
    [MeasurableAdd V] (μ : Measure V) [μ.IsAddRightInvariant] [ENorm E]
    (f : V → E) (a : V) (p q : ℝ≥0∞) :
    eLorentzNorm (fun x ↦ f (x + a)) p q μ = eLorentzNorm f p q μ :=
  EquimeasurableENorm.eLorentzNorm_eq (equimeasurableENorm_iff.2 fun c ↦
    measure_preimage_add_right μ a {y | c < ‖f y‖ₑ}) p q

/-- **Dilation scaling of `eLorentzNorm` for all `(p, q)`.** On a finite-dimensional real normed
space `V` with additive Haar measure `μ`, for `c ≠ 0` and all `p, q : ℝ≥0∞`,
`eLorentzNorm (fun x ↦ f (c • x)) p q μ` equals
`ENNReal.ofReal (|c| ^ (-(finrank ℝ V : ℝ) * (p⁻¹).toReal)) * eLorentzNorm f p q μ`. -/
theorem eLorentzNorm_comp_smul {V E : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [MeasurableSpace V] [BorelSpace V] [FiniteDimensional ℝ V]
    (μ : Measure V) [μ.IsAddHaarMeasure] [ENorm E]
    (f : V → E) {c : ℝ} (hc : c ≠ 0) (p q : ℝ≥0∞) :
    eLorentzNorm (fun x ↦ f (c • x)) p q μ =
      ENNReal.ofReal (|c| ^ (-(Module.finrank ℝ V : ℝ) * (p⁻¹).toReal)) *
        eLorentzNorm f p q μ := by
  by_cases hpq : p = 0 ∨ q = 0
  · rcases hpq with rfl | rfl <;> simp
  push Not at hpq; rcases hpq with ⟨hp0, hq0⟩
  set a : ℝ := |c| ^ (-(Module.finrank ℝ V : ℝ))
  have hc_abs : 0 < |c| := abs_pos.2 hc
  have ha : 0 < a := Real.rpow_pos_of_pos hc_abs _
  have hmeas_pre : ∀ t : ℝ≥0∞, μ {x | t < ‖f (c • x)‖ₑ} = ENNReal.ofReal a * μ {y | t < ‖f y‖ₑ} :=
    fun t ↦ by
      have h := Measure.addHaar_preimage_smul μ hc {y | t < ‖f y‖ₑ}
      have hconst : abs (c ^ Module.finrank ℝ V)⁻¹ = a := by
        rw [abs_inv, abs_pow, ← Real.rpow_natCast, ← Real.rpow_neg hc_abs.le]
      rw [hconst, preimage_ofPred_eq] at h; exact h
  have hrearr : ∀ s : ℝ, μ.decreasingRearrangement (fun x ↦ ‖f (c • x)‖ₑ) s =
      μ.decreasingRearrangement (‖f ·‖ₑ) (a⁻¹ * s) := fun s ↦ eq_of_forall_lt_iff fun t ↦ by
    rw [Measure.lt_decreasingRearrangement_iff, Measure.lt_decreasingRearrangement_iff, hmeas_pre t]
    rcases le_or_gt s 0 with hs | hs
    · rw [ENNReal.ofReal_of_nonpos hs,
        ENNReal.ofReal_of_nonpos (mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.2 ha.le) hs)]
      simp [ha]
    · conv_lhs => rw [show ENNReal.ofReal s = ENNReal.ofReal a * ENNReal.ofReal (a⁻¹ * s) by
        rw [← ENNReal.ofReal_mul ha.le, mul_inv_cancel_left₀ ha.ne']]
      exact ENNReal.mul_lt_mul_iff_right (ENNReal.ofReal_pos.2 ha).ne' ENNReal.ofReal_ne_top
  have ha_pow : ENNReal.ofReal a ^ (p⁻¹).toReal =
      ENNReal.ofReal (|c| ^ (-(Module.finrank ℝ V : ℝ) * (p⁻¹).toReal)) := by
    rw [ENNReal.ofReal_rpow_of_pos ha, ← Real.rpow_mul hc_abs.le]
  rcases eq_or_ne q ∞ with rfl | hqtop
  · rw [eLorentzNorm_top_right _ hp0 μ, eLorentzNorm_top_right _ hp0 μ, ← ha_pow]
    simp_rw [ENNReal.mul_iSup]
    refine le_antisymm (iSup₂_le fun s (hs : 0 < s) ↦ ?_) (iSup₂_le fun u (hu : 0 < u) ↦ ?_)
    · refine le_iSup₂_of_le (a⁻¹ * s) (mul_pos (inv_pos.2 ha) hs) ?_
      rw [hrearr s, ← mul_assoc, ← ENNReal.mul_rpow_of_nonneg _ _ ENNReal.toReal_nonneg,
        ← ENNReal.ofReal_mul ha.le, mul_inv_cancel_left₀ ha.ne']
    · refine le_iSup₂_of_le (a * u) (mul_pos ha hu) ?_
      rw [hrearr (a * u), inv_mul_cancel_left₀ ha.ne', ← mul_assoc,
        ← ENNReal.mul_rpow_of_nonneg _ _ ENNReal.toReal_nonneg, ← ENNReal.ofReal_mul ha.le]
  · have hq : 0 < q.toReal := ENNReal.toReal_pos hq0 hqtop
    rw [eLorentzNorm_eq_lintegral_rpow _ hp0 hq0 hqtop μ,
      eLorentzNorm_eq_lintegral_rpow _ hp0 hq0 hqtop μ, ← ha_pow]
    have hcomp : Measurable fun s : ℝ ↦
        (ENNReal.ofReal (a⁻¹ * s) ^ (p⁻¹).toReal *
          μ.decreasingRearrangement (‖f ·‖ₑ) (a⁻¹ * s)) ^ q.toReal * (ENNReal.ofReal s)⁻¹ :=
      (((ENNReal.measurable_ofReal.comp (measurable_id.const_mul a⁻¹)).pow_const _ |>.mul
        ((μ.measurable_decreasingRearrangement _).comp (measurable_id.const_mul a⁻¹))).pow_const
          _).mul ENNReal.measurable_ofReal.fun_inv
    have hcongr : ∫⁻ s in Ioi (0 : ℝ),
        (ENNReal.ofReal s ^ (p⁻¹).toReal * μ.decreasingRearrangement (fun x ↦ ‖f (c • x)‖ₑ) s) ^
          q.toReal * (ENNReal.ofReal s)⁻¹ =
      (ENNReal.ofReal a ^ (p⁻¹).toReal) ^ q.toReal * ∫⁻ u in Ioi (0 : ℝ),
          (ENNReal.ofReal u ^ (p⁻¹).toReal * μ.decreasingRearrangement (‖f ·‖ₑ) u) ^ q.toReal *
            (ENNReal.ofReal u)⁻¹ := by
      rw [← setLIntegral_Ioi_comp_mul_left_mul_inv (fun u ↦
        (ENNReal.ofReal u ^ (p⁻¹).toReal * μ.decreasingRearrangement (‖f ·‖ₑ) u) ^ q.toReal)
        (inv_pos.2 ha), ← lintegral_const_mul _ hcomp]
      exact setLIntegral_congr_fun measurableSet_Ioi fun s _ ↦ by
        have hs_eq : ENNReal.ofReal s ^ (p⁻¹).toReal =
            ENNReal.ofReal a ^ (p⁻¹).toReal * ENNReal.ofReal (a⁻¹ * s) ^ (p⁻¹).toReal := by
          rw [← ENNReal.mul_rpow_of_nonneg _ _ ENNReal.toReal_nonneg,
            ← ENNReal.ofReal_mul ha.le, mul_inv_cancel_left₀ ha.ne']
        rw [hrearr s, hs_eq, mul_assoc, ENNReal.mul_rpow_of_nonneg _ _ hq.le, mul_assoc]
    rw [hcongr, ENNReal.mul_rpow_of_nonneg _ _ ENNReal.toReal_nonneg, ← ENNReal.rpow_mul,
      ENNReal.toReal_inv q, mul_inv_cancel₀ hq.ne', ENNReal.rpow_one]

/-- **Dilation scaling of weak `L^p` (`0 < p < ∞`).** On a finite-dimensional real normed space `V`
with additive Haar measure `μ`, for `c ≠ 0` and `0 < p < ∞`,
`eLorentzNorm (fun x ↦ f (c • x)) p ∞ μ` equals
`ENNReal.ofReal (|c| ^ (-(finrank ℝ V : ℝ) / p.toReal)) * eLorentzNorm f p ∞ μ`. -/
theorem eLorentzNorm_top_right_comp_smul {V E : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [MeasurableSpace V] [BorelSpace V] [FiniteDimensional ℝ V]
    (μ : Measure V) [μ.IsAddHaarMeasure] [ENorm E]
    (f : V → E) {c : ℝ} (hc : c ≠ 0) {p : ℝ≥0∞} (hp0 : p ≠ 0) (hptop : p ≠ ∞) :
    eLorentzNorm (fun x ↦ f (c • x)) p ∞ μ =
      ENNReal.ofReal (|c| ^ (-(Module.finrank ℝ V : ℝ) / p.toReal)) *
        eLorentzNorm f p ∞ μ := by
  have hc_abs : 0 < |c| := abs_pos.2 hc
  rw [eLorentzNorm_top_right_eq_iSup_meas_lt _ hp0 hptop μ,
    eLorentzNorm_top_right_eq_iSup_meas_lt _ hp0 hptop μ]
  simp_rw [ENNReal.mul_iSup]
  refine iSup_congr fun t ↦ iSup_congr fun _ ↦ ?_
  have h := Measure.addHaar_preimage_smul μ hc {y | ENNReal.ofReal t < ‖f y‖ₑ}
  rw [preimage_ofPred_eq, abs_inv, abs_pow, ← Real.rpow_natCast, ← Real.rpow_neg hc_abs.le] at h
  rw [h, ENNReal.mul_rpow_of_nonneg _ _ ENNReal.toReal_nonneg,
    ENNReal.ofReal_rpow_of_pos (Real.rpow_pos_of_pos hc_abs _), ← Real.rpow_mul hc_abs.le,
    ENNReal.toReal_inv, mul_left_comm, ← div_eq_mul_inv]

/-- **Critical Navier–Stokes scaling invariance in `L^{d,∞}`.** On a finite-dimensional real
normed space `V` of dimension `d = Module.finrank ℝ V > 0`, for any `lam > 0` and `f : V → E`,
`eLorentzNorm (fun x ↦ lam • f (lam • x)) d ∞ μ = eLorentzNorm f d ∞ μ`. -/
theorem eLorentzNorm_top_right_smul_comp_smul {V E : Type*} [NormedAddCommGroup V]
    [NormedSpace ℝ V] [MeasurableSpace V] [BorelSpace V] [FiniteDimensional ℝ V]
    (μ : Measure V) [μ.IsAddHaarMeasure] (hd : 0 < Module.finrank ℝ V)
    [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    (f : V → E) {lam : ℝ} (hlam : 0 < lam) :
    eLorentzNorm (fun x ↦ lam • f (lam • x)) (Module.finrank ℝ V) ∞ μ =
      eLorentzNorm f (Module.finrank ℝ V) ∞ μ := by
  have hd0 : (Module.finrank ℝ V : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.2 hd.ne'
  have hd_real : (Module.finrank ℝ V : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hd.ne'
  change eLorentzNorm (lam • fun x ↦ f (lam • x)) _ _ _ = _
  rw [eLorentzNorm_const_smul, eLorentzNorm_top_right_comp_smul μ f hlam.ne' hd0
      (ENNReal.natCast_ne_top _), ← mul_assoc, ENNReal.toReal_natCast, neg_div, div_self hd_real,
    abs_of_pos hlam, Real.rpow_neg_one, ← ofReal_norm, Real.norm_eq_abs, abs_of_pos hlam,
    ← ENNReal.ofReal_mul hlam.le, mul_inv_cancel₀ hlam.ne', ENNReal.ofReal_one, one_mul]

/-- **Critical 3D Navier–Stokes scaling invariance in `L^{3,∞}(ℝ³)`.** For any `lam > 0` and
`f : EuclideanSpace ℝ (Fin 3) → E`,
`eLorentzNorm (fun x ↦ lam • f (lam • x)) 3 ∞ volume = eLorentzNorm f 3 ∞ volume`. -/
theorem eLorentzNorm_top_right_smul_comp_smul_euclidean3 {E : Type*} [SeminormedAddCommGroup E]
    [NormedSpace ℝ E] (f : EuclideanSpace ℝ (Fin 3) → E) {lam : ℝ} (hlam : 0 < lam) :
    eLorentzNorm (fun x ↦ lam • f (lam • x)) 3 ∞ volume = eLorentzNorm f 3 ∞ volume := by
  simpa using eLorentzNorm_top_right_smul_comp_smul (V := EuclideanSpace ℝ (Fin 3)) volume
    (by simp) f hlam

end Scaling

/-! ### Fatou Lower Semicontinuity for Weak `L^p` -/

section LowerSemicontinuity

variable {α : Type*} [MeasurableSpace α] {μ : Measure α}

/-- **Fatou lower semicontinuity for weak `L^p`.** For `0 < p < ∞` and any sequence `f : ℕ → α → E`
converging `μ`-almost everywhere to `g : α → E`,
`eLorentzNorm g p ∞ μ ≤ Filter.liminf (fun n ↦ eLorentzNorm (f n) p ∞ μ) atTop`.
No measurability hypothesis on `f` or `g` is required. -/
theorem eLorentzNorm_top_right_le_liminf {E : Type*} [TopologicalSpace E] [ContinuousENorm E]
    {f : ℕ → α → E} {g : α → E} {p : ℝ≥0∞} (hp0 : p ≠ 0) (hptop : p ≠ ∞)
    (hlim : ∀ᵐ x ∂μ, Tendsto (fun n ↦ f n x) atTop (𝓝 (g x))) :
    eLorentzNorm g p ∞ μ ≤ Filter.liminf (fun n ↦ eLorentzNorm (f n) p ∞ μ) atTop := by
  have hp : 0 < p.toReal := ENNReal.toReal_pos hp0 hptop
  have hpinv : 0 < (p⁻¹).toReal := ENNReal.toReal_inv p ▸ inv_pos.2 hp
  rw [eLorentzNorm_top_right_eq_iSup_meas_lt g hp0 hptop μ, Filter.liminf_eq_iSup_iInf_of_nat]
  refine iSup₂_le fun t (ht : 0 < t) ↦ ?_
  set E_seq : ℕ → Set α := fun N ↦ ⋂ n ≥ N, {x | ENNReal.ofReal t < ‖f n x‖ₑ}
  have hmono : Monotone E_seq := fun _ _ hN ↦
    subset_iInter₂ fun n hn ↦ iInter₂_subset n (hN.trans hn)
  have hsub_ae : ∀ᵐ x ∂μ, x ∈ {x | ENNReal.ofReal t < ‖g x‖ₑ} → x ∈ ⋃ N, E_seq N := by
    filter_upwards [hlim] with x hx hgx
    have hnorm := (continuous_eNorm.tendsto (g x)).comp hx
    obtain ⟨N, hN⟩ := eventually_atTop.1 (hnorm.eventually (isOpen_Ioi.mem_nhds hgx))
    exact mem_iUnion.2 ⟨N, mem_iInter₂.2 hN⟩
  have hmeas_le : μ {x | ENNReal.ofReal t < ‖g x‖ₑ} ≤ ⨆ N, μ (E_seq N) :=
    hmono.measure_iUnion ▸ measure_mono_ae hsub_ae
  have hpow_le : (⨆ N, μ (E_seq N)) ^ (p⁻¹).toReal ≤ ⨆ N, μ (E_seq N) ^ (p⁻¹).toReal := by
    refine (ENNReal.rpow_le_rpow_iff hp).1 ?_
    rw [← ENNReal.rpow_mul, ENNReal.toReal_inv, inv_mul_cancel₀ hp.ne', ENNReal.rpow_one]
    refine iSup_le fun N ↦ ?_
    have h2 := ENNReal.rpow_le_rpow (le_iSup (fun N ↦ μ (E_seq N) ^ (p⁻¹).toReal) N) hp.le
    rwa [← ENNReal.rpow_mul, ENNReal.toReal_inv, inv_mul_cancel₀ hp.ne', ENNReal.rpow_one] at h2
  calc ENNReal.ofReal t * μ {x | ENNReal.ofReal t < ‖g x‖ₑ} ^ (p⁻¹).toReal
      ≤ ENNReal.ofReal t * (⨆ N, μ (E_seq N)) ^ (p⁻¹).toReal :=
        mul_le_mul_right (ENNReal.rpow_le_rpow hmeas_le hpinv.le) _
    _ ≤ ENNReal.ofReal t * ⨆ N, μ (E_seq N) ^ (p⁻¹).toReal := mul_le_mul_right hpow_le _
    _ = ⨆ N, ENNReal.ofReal t * μ (E_seq N) ^ (p⁻¹).toReal := ENNReal.mul_iSup _ _
    _ ≤ ⨆ N, ⨅ n ≥ N, eLorentzNorm (f n) p ∞ μ := iSup_mono fun N ↦ le_iInf₂ fun n hn ↦
        (mul_le_mul_right (ENNReal.rpow_le_rpow (measure_mono (iInter₂_subset n hn))
          hpinv.le) _).trans (meas_enorm_gt_le_eLorentzNorm_top (f n) hp0 hptop ht μ)

/-- **Uniform bound persistence under a.e. limits in weak `L^p`.** For `0 < p < ∞`, if `f n → g`
`μ`-almost everywhere and `eLorentzNorm (f n) p ∞ μ ≤ M` for all `n`, then
`eLorentzNorm g p ∞ μ ≤ M`. -/
theorem eLorentzNorm_top_right_le_of_tendsto_ae {E : Type*} [TopologicalSpace E]
    [ContinuousENorm E] {f : ℕ → α → E} {g : α → E} {p M : ℝ≥0∞}
    (hp0 : p ≠ 0) (hptop : p ≠ ∞)
    (hlim : ∀ᵐ x ∂μ, Tendsto (fun n ↦ f n x) atTop (𝓝 (g x)))
    (hbdd : ∀ n, eLorentzNorm (f n) p ∞ μ ≤ M) :
    eLorentzNorm g p ∞ μ ≤ M := by
  refine (eLorentzNorm_top_right_le_liminf hp0 hptop hlim).trans ?_
  rw [Filter.liminf_eq_iSup_iInf_of_nat]
  exact iSup_le fun N ↦ iInf₂_le_of_le N le_rfl (hbdd N)

end LowerSemicontinuity

/-! ### Non-Vacuity and Sharpness Witness on `(ℝ, volume)` -/

section Witnesses

private lemma equimeasurableENorm_weakLpPowerProfile_volume (p : ℝ≥0∞) :
    EquimeasurableENorm (weakLpPowerProfile p) volume
      (weakLpPowerProfile p) (volume.restrict (Ioi 0)) := by
  rw [equimeasurableENorm_iff]; intro c
  rw [Measure.restrict_apply' measurableSet_Ioi]
  congr 1; ext x; simp only [mem_ofPred_eq, mem_inter_iff, mem_Ioi]
  refine ⟨fun hx ↦ ⟨hx, ?_⟩, And.left⟩
  by_contra hle
  rw [weakLpPowerProfile_of_nonpos p (not_lt.1 hle), eNorm_zero] at hx
  exact not_lt_zero hx

/-- **Non-vacuity and sharpness witness on `(ℝ, volume)`.** The canonical profile
`weakLpPowerProfile 3` lies in `L^{3,∞}(ℝ)` with weak-`L^3` norm `1` and fails to lie in `L^3(ℝ)`,
while its lower and upper amplitude truncations at height `1` yield nontrivial nonzero elements of
`L^4(ℝ)` and `L^2(ℝ)` respectively. -/
theorem exists_memLorentz_top_three_trunc_witness :
    ∃ f : ℝ → ℝ, eLorentzNorm f 3 ∞ volume = 1 ∧ MemLorentz f 3 ∞ volume ∧ ¬ MemLp f 3 volume ∧
      MemLp (truncBelow 1 f) 4 volume ∧ 0 < eLpNorm (truncBelow 1 f) 4 volume ∧
      MemLp (truncAbove 1 f) 2 volume ∧ 0 < eLpNorm (truncAbove 1 f) 2 volume := by
  have heq := equimeasurableENorm_weakLpPowerProfile_volume 3
  have hmeas : AEStronglyMeasurable (weakLpPowerProfile 3) volume :=
    (measurable_weakLpPowerProfile 3).aestronglyMeasurable
  have hnorm : eLorentzNorm (weakLpPowerProfile 3) 3 ∞ volume = 1 :=
    (heq.eLorentzNorm_eq 3 ∞).trans
      (eLorentzNorm_weakLpPowerProfile_top (by norm_num) (by norm_num))
  have hmem : MemLorentz (weakLpPowerProfile 3) 3 ∞ volume :=
    memLorentz_iff.2 ⟨hmeas, by rw [hnorm]; exact ENNReal.one_lt_top⟩
  have hnot : ¬ MemLp (weakLpPowerProfile 3) 3 volume := by
    rw [← memLorentz_same_iff_memLp (weakLpPowerProfile 3) (by norm_num)]
    intro h3
    exact not_memLorentz_weakLpPowerProfile (p := 3) (q := 3) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) ((heq.memLorentz_iff hmeas hmeas.restrict).1 h3)
  have hbelow_pos : 0 < eLpNorm (truncBelow 1 (weakLpPowerProfile 3)) 4 volume := by
    refine pos_iff_ne_zero.2 fun h0 ↦ ?_
    have hae := (eLpNorm_eq_zero_iff (by norm_num)).1 h0
    have hzero : volume (Ioo (1 : ℝ) 2) = 0 := by
      refine measure_mono_null (fun x ⟨hx1, _⟩ ↦ ?_) (ae_iff.1 hae)
      have hx0 : 0 < x := zero_lt_one.trans hx1
      have hpow_pos : 0 < x ^ (-((3 : ℝ≥0∞)⁻¹).toReal) := Real.rpow_pos_of_pos hx0 _
      have hle : ‖weakLpPowerProfile 3 x‖ ≤ 1 := by
        rw [weakLpPowerProfile_of_pos 3 hx0, Real.norm_eq_abs, abs_of_pos hpow_pos]
        exact Real.rpow_le_one_of_one_le_of_nonpos hx1.le (neg_nonpos.2 ENNReal.toReal_nonneg)
      rw [mem_ofPred_eq, Pi.zero_apply, truncBelow_apply, ite_eq_left_iff.2 fun h ↦ (h hle).elim,
        weakLpPowerProfile_of_pos 3 hx0]
      exact hpow_pos.ne'
    rw [Real.volume_Ioo] at hzero; norm_num at hzero
  have habove_pos : 0 < eLpNorm (truncAbove 1 (weakLpPowerProfile 3)) 2 volume := by
    refine pos_iff_ne_zero.2 fun h0 ↦ ?_
    have hae := (eLpNorm_eq_zero_iff (by norm_num)).1 h0
    have hzero : volume (Ioo (0 : ℝ) 1) = 0 := by
      refine measure_mono_null (fun x ⟨hx0, hx1⟩ ↦ ?_) (ae_iff.1 hae)
      have hpow_gt : 1 < x ^ (-((3 : ℝ≥0∞)⁻¹).toReal) :=
        Real.one_lt_rpow_of_pos_of_lt_one_of_neg hx0 hx1
          (by rw [neg_lt_zero, ENNReal.toReal_inv]; norm_num)
      have hgt : 1 < ‖weakLpPowerProfile 3 x‖ := by
        rw [weakLpPowerProfile_of_pos 3 hx0, Real.norm_eq_abs,
          abs_of_pos (zero_lt_one.trans hpow_gt)]
        exact hpow_gt
      rw [mem_ofPred_eq, Pi.zero_apply, truncAbove_apply, ite_eq_left_iff.2 fun h ↦ (h hgt).elim,
        weakLpPowerProfile_of_pos 3 hx0]
      exact (zero_lt_one.trans hpow_gt).ne'
    rw [Real.volume_Ioo] at hzero; norm_num at hzero
  exact ⟨weakLpPowerProfile 3, hnorm, hmem, hnot,
    memLp_truncBelow_of_memLorentz_top (by norm_num) (by norm_num) one_pos hmem, hbelow_pos,
    memLp_truncAbove_of_memLorentz_top (by norm_num) (by norm_num) (by norm_num) one_pos hmem,
    habove_pos⟩

end Witnesses

end MeasureTheory
