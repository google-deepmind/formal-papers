module

public import PaperLib.Analysis.Gabor.ZakTransform
public import Mathlib.Analysis.Distribution.SchwartzSpace.Basic

import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Topology.Order.IntermediateValue

/-!
# Wiener Amalgam Space `W(ℝ)` and Zak's Zero Lemma

Formalizes the literal `essSup` Wiener amalgam space `W(ℝ) = W(L^∞, ℓ¹)`, its continuous subspace
`W₀(ℝ)`, equivalence of `W₀(ℝ)` with continuous functions in `MemWienerShiftSpace`, time-frequency
shift invariance, strict inclusions `𝓢(ℝ, ℂ) ⊊ W₀(ℝ) ⊊ C(ℝ) ∩ L¹(ℝ) ∩ L²(ℝ)`, and Zak's Zero
Lemma under standard Lean axioms.

## Main declarations

- Wiener amalgam (`Gabor`): `wienerAmalgamNorm`, `MemWienerAmalgam`, `MemWienerAmalgamCont`,
  `memWienerAmalgam_of_memWienerShiftSpace`, `memWienerAmalgamCont_iff_memWienerShiftSpace`.
- Embeddings & closure (`Gabor`): `MemWienerAmalgam.integrable`, `MemWienerAmalgam.memLp_two`, and
  closure under `0`, `add`, `const_mul`, `translateFun`, `modulateFun`, `timeFreqShiftFun`.
- Schwartz & Zak's Zero Lemma (`Gabor`): `memWienerShiftSpace_schwartz`,
  `memWienerAmalgamCont_schwartz`, `exists_memWienerAmalgamCont_not_schwartz`,
  `exists_continuous_integrable_memLp_two_not_memWienerAmalgamCont`,
  `exists_mem_Icc_eq_zero_of_quasiPeriodic`, `exists_mem_Ico_eq_zero_of_quasiPeriodic`,
  `MemWienerAmalgamCont.exists_zakTransform_eq_zero_mem_Ico`,
  `exists_memWienerAmalgam_forall_mem_Ico_zakTransform_ne_zero`.

## References

* Kasso A. Okoudjou, Vignon Oussa, *The HRT conjecture for two classes of special
  configurations*, arXiv:2110.04053 (2021) (source licensed under CC BY 4.0).
-/

public section
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal SchwartzMap

namespace Gabor

/-! ### Wiener amalgam norm, membership predicates, and shift-space equivalence -/

/-- Extended-nonnegative Wiener amalgam norm `∑' n : ℤ, essSup_{x ∈ [0, 1]} ‖f (x + n)‖ₑ`. -/
def wienerAmalgamNorm (f : ℝ → ℂ) : ℝ≥0∞ :=
  ∑' n : ℤ, essSup (fun x : ℝ ↦ ‖f (x + n)‖ₑ) (volume.restrict (Set.Icc (0 : ℝ) 1))

theorem wienerAmalgamNorm_def (f : ℝ → ℂ) : wienerAmalgamNorm f =
    ∑' n : ℤ, essSup (fun x : ℝ ↦ ‖f (x + n)‖ₑ) (volume.restrict (Set.Icc (0 : ℝ) 1)) := by rfl

@[simp, grind =] theorem wienerAmalgamNorm_zero : wienerAmalgamNorm 0 = 0 := by
  rw [wienerAmalgamNorm_def]; simp_rw [show ∀ n : ℤ, essSup (fun x : ℝ ↦ ‖(0 : ℝ → ℂ) (x + n)‖ₑ)
      (volume.restrict (Set.Icc (0 : ℝ) 1)) = 0 from fun _ ↦ nonpos_iff_eq_zero.mp
    (essSup_le_of_ae_le (0 : ℝ≥0∞) (Filter.Eventually.of_forall fun _ ↦ by simp)), tsum_zero]

/-- Membership in the literal `essSup` Wiener amalgam space `W(ℝ) = W(L^∞, ℓ¹)`. -/
def MemWienerAmalgam (f : ℝ → ℂ) : Prop := AEStronglyMeasurable f volume ∧ wienerAmalgamNorm f < ⊤

theorem memWienerAmalgam_def (f : ℝ → ℂ) :
    MemWienerAmalgam f = (AEStronglyMeasurable f volume ∧ wienerAmalgamNorm f < ⊤) := by rfl

@[simp, grind =] theorem memWienerAmalgam_iff {f : ℝ → ℂ} :
    MemWienerAmalgam f ↔ AEStronglyMeasurable f volume ∧ wienerAmalgamNorm f < ⊤ := by rfl

/-- Functions in `W(ℝ)` are almost everywhere strongly measurable. -/
theorem MemWienerAmalgam.aestronglyMeasurable {f} (hf : MemWienerAmalgam f) :
    AEStronglyMeasurable f volume := hf.1

/-- Functions in `W(ℝ)` have finite Wiener amalgam norm. -/
theorem MemWienerAmalgam.wienerAmalgamNorm_lt_top {f} (hf : MemWienerAmalgam f) :
    wienerAmalgamNorm f < ⊤ := hf.2

/-- Membership in the continuous Wiener amalgam subspace `W₀(ℝ) = C(ℝ) ∩ W(ℝ)`. -/
def MemWienerAmalgamCont (f : ℝ → ℂ) : Prop := Continuous f ∧ MemWienerAmalgam f

theorem memWienerAmalgamCont_def (f : ℝ → ℂ) :
    MemWienerAmalgamCont f = (Continuous f ∧ MemWienerAmalgam f) := by rfl

@[simp, grind =] theorem memWienerAmalgamCont_iff {f : ℝ → ℂ} :
    MemWienerAmalgamCont f ↔ Continuous f ∧ MemWienerAmalgam f := by rfl

/-- Functions in `W₀(ℝ)` are continuous on `ℝ`. -/
theorem MemWienerAmalgamCont.continuous {f} (hf : MemWienerAmalgamCont f) : Continuous f := hf.1

/-- Every function in `W₀(ℝ)` belongs to `W(ℝ)`. -/
theorem MemWienerAmalgamCont.memWienerAmalgam {f} (hf : MemWienerAmalgamCont f) :
    MemWienerAmalgam f := hf.2

/-- Pointwise summable shift bounds (`MemWienerShiftSpace`) imply `MemWienerAmalgam`. -/
theorem memWienerAmalgam_of_memWienerShiftSpace {f} (hf : MemWienerShiftSpace f) :
    MemWienerAmalgam f := by
  obtain ⟨hmeas, w, hw0, hwsum, hbound⟩ := memWienerShiftSpace_iff.mp hf
  refine ⟨hmeas, (tsum_le_tsum fun n : ℤ ↦ ?_).trans_lt
    (ENNReal.ofReal_tsum_of_nonneg hw0 hwsum ▸ ENNReal.ofReal_lt_top)⟩
  rw [Measure.restrict_congr_set Ico_ae_eq_Icc.symm]; refine essSup_le_of_ae_le _ ?_
  filter_upwards [ae_restrict_mem measurableSet_Ico] with x hx
  exact ofReal_norm (f (x + n)) ▸ ENNReal.ofReal_le_ofReal (hbound n x hx)

/-- A function belongs to `W₀(ℝ)` iff it is continuous and lies in `MemWienerShiftSpace`. -/
theorem memWienerAmalgamCont_iff_memWienerShiftSpace {f : ℝ → ℂ} :
    MemWienerAmalgamCont f ↔ Continuous f ∧ MemWienerShiftSpace f := by
  refine ⟨?_, fun ⟨hcont, hf⟩ ↦ ⟨hcont, memWienerAmalgam_of_memWienerShiftSpace hf⟩⟩
  rintro ⟨hcont, _, hnorm⟩; refine ⟨hcont, memWienerShiftSpace_iff.mpr
    ⟨hcont.aestronglyMeasurable, ?_⟩⟩
  let a : ℤ → ℝ≥0∞ := fun n ↦ essSup (fun x : ℝ ↦ ‖f (x + n)‖ₑ) (volume.restrict (Set.Icc 0 1))
  have ha_ne_top : ∀ n : ℤ, a n ≠ ⊤ := fun n ↦ ((le_tsum a n).trans_lt hnorm).ne
  refine ⟨fun n ↦ (a n).toReal, fun _ ↦ ENNReal.toReal_nonneg, ENNReal.summable_toReal hnorm.ne,
    fun n x₀ hx₀ ↦ ?_⟩
  by_contra! hgt; obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp
    (isOpen_lt continuous_const (hcont.comp (continuous_id.add continuous_const)).norm) x₀ hgt
  let v : ℝ := min 1 (x₀ + δ / 2); have hxv : x₀ < v := lt_min hx₀.2 (by linarith)
  have hsub : Set.Icc x₀ v ⊆ {y : ℝ | ¬ ‖f (y + n)‖ₑ ≤ a n} ∩ Set.Icc (0 : ℝ) 1 := fun y hy ↦ by
    refine ⟨not_le.mpr ?_, hx₀.1.trans hy.1, hy.2.trans (min_le_left _ _)⟩
    have hy_gt : (a n).toReal < ‖f (y + n)‖ := hball (Metric.mem_ball.mpr <| by
      rw [Real.dist_eq, abs_lt]
      exact ⟨by linarith [hy.1], by linarith [hy.2, min_le_right 1 (x₀ + δ / 2)]⟩)
    rw [← ENNReal.ofReal_toReal (ha_ne_top n), ← ofReal_norm]
    exact (ENNReal.ofReal_lt_ofReal_iff (ENNReal.toReal_nonneg.trans_lt hy_gt)).mpr hy_gt
  have hvol := measure_mono_null hsub ((Measure.restrict_apply' measurableSet_Icc).symm.trans
    (ENNReal.ae_le_essSup (fun x : ℝ ↦ ‖f (x + n)‖ₑ)))
  rw [Real.volume_Icc] at hvol; linarith [ENNReal.ofReal_eq_zero.mp hvol]

/-- Continuous functions in `W₀(ℝ)` belong to `MemWienerShiftSpace`. -/
theorem MemWienerAmalgamCont.memWienerShiftSpace {f} (hf : MemWienerAmalgamCont f) :
    MemWienerShiftSpace f := (memWienerAmalgamCont_iff_memWienerShiftSpace.mp hf).2

/-! ### `L¹ ∩ L²` embeddings and time-frequency shift closure -/

private lemma lintegral_eq_tsum_Icc_int (g : ℝ → ℝ≥0∞) :
    ∫⁻ x : ℝ, g x ∂volume = ∑' n : ℤ, ∫⁻ x in Set.Icc (0 : ℝ) 1, g (x + n) ∂volume := by
  have hiU : (⋃ n : ℤ, Set.Ico (n : ℝ) ((n : ℝ) + 1)) = Set.univ := Set.ext fun x ↦
    ⟨fun _ ↦ trivial, fun _ ↦ mem_iUnion.mpr ⟨⌊x⌋, Int.floor_le x, Int.lt_floor_add_one x⟩⟩
  have hd : Pairwise (Function.onFun Disjoint fun n : ℤ ↦ Set.Ico (n : ℝ) ((n : ℝ) + 1)) :=
    fun j k _ ↦ Set.disjoint_left.mpr fun x ⟨hj1, hj2⟩ ⟨hk1, hk2⟩ ↦ by
      have : j < k + 1 := by exact_mod_cast hj1.trans_lt hk2
      have : k < j + 1 := by exact_mod_cast hk1.trans_lt hj2
      omega
  rw [← setLIntegral_univ, ← hiU, lintegral_iUnion (fun _ ↦ measurableSet_Ico) hd]
  refine tsum_congr fun n : ℤ ↦ ?_
  have hp : (fun x : ℝ ↦ x + (n : ℝ)) ⁻¹' Set.Ico (n : ℝ) ((n : ℝ) + 1) = Set.Ico (0 : ℝ) 1 := by
    ext x; simp only [mem_preimage, mem_Ico]; constructor <;> intro ⟨_, _⟩ <;>
      exact ⟨by linarith, by linarith⟩
  rw [Measure.restrict_congr_set Ico_ae_eq_Icc.symm, ← hp,
    ← (measurePreserving_add_right volume (n : ℝ)).setLIntegral_comp_preimage_emb
      (measurableEmbedding_addRight (n : ℝ)) g]

/-- Every function in `W(ℝ)` is Lebesgue integrable on `ℝ`. -/
theorem MemWienerAmalgam.integrable {f} (hf : MemWienerAmalgam f) : Integrable f volume := by
  refine ⟨hf.aestronglyMeasurable, ?_⟩; rw [hasFiniteIntegral_def, lintegral_eq_tsum_Icc_int]
  refine (tsum_le_tsum fun n : ℤ ↦ ?_).trans_lt hf.wienerAmalgamNorm_lt_top
  exact (lintegral_mono_ae (ENNReal.ae_le_essSup _)).trans_eq (by
    rw [lintegral_const, Measure.restrict_apply_univ, Real.volume_Icc, sub_zero,
      ENNReal.ofReal_one, mul_one])

/-- Every function in `W(ℝ)` belongs to `L²(ℝ, ℂ)`. -/
theorem MemWienerAmalgam.memLp_two {f} (hf : MemWienerAmalgam f) : MemLp f 2 volume := by
  rw [memLp_iff_lintegral_rpow_eNorm_lt_top two_ne_zero ENNReal.ofNat_ne_top
    hf.aestronglyMeasurable, ENNReal.toReal_ofNat, lintegral_eq_tsum_Icc_int]
  let a : ℤ → ℝ≥0∞ := fun n ↦ essSup (fun x : ℝ ↦ ‖f (x + n)‖ₑ) (volume.restrict (Set.Icc 0 1))
  have hle : (fun n : ℤ ↦ ∫⁻ x in Set.Icc (0 : ℝ) 1, ‖f (x + n)‖ₑ ^ (2 : ℝ) ∂volume) ≤
      fun n : ℤ ↦ wienerAmalgamNorm f * a n := fun n ↦ by
    refine (lintegral_mono_ae ?_).trans_eq (by rw [lintegral_const, Measure.restrict_apply_univ,
      Real.volume_Icc, sub_zero, ENNReal.ofReal_one, mul_one])
    filter_upwards [ENNReal.ae_le_essSup (fun x : ℝ ↦ ‖f (x + n)‖ₑ)] with x hx
    rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, ENNReal.rpow_natCast, sq]
    exact mul_le_mul' (hx.trans (le_tsum a n)) hx
  exact (tsum_le_tsum hle).trans_lt (ENNReal.tsum_mul_left ▸
    ENNReal.mul_lt_top hf.wienerAmalgamNorm_lt_top hf.wienerAmalgamNorm_lt_top)

/-- Every function in `W₀(ℝ)` is Lebesgue integrable on `ℝ`. -/
theorem MemWienerAmalgamCont.integrable {f} (hf : MemWienerAmalgamCont f) : Integrable f volume :=
  hf.memWienerAmalgam.integrable

/-- Every function in `W₀(ℝ)` belongs to `L²(ℝ, ℂ)`. -/
theorem MemWienerAmalgamCont.memLp_two {f} (hf : MemWienerAmalgamCont f) : MemLp f 2 volume :=
  hf.memWienerAmalgam.memLp_two

private lemma norm_modulateFun_eq (b : ℝ) (f : ℝ → ℂ) (x : ℝ) : ‖modulateFun b f x‖ = ‖f x‖ := by
  rw [modulateFun_apply, norm_mul, show 2 * (Real.pi : ℂ) * Complex.I * (b : ℂ) * (x : ℂ) =
    ((2 * Real.pi * b * x : ℝ) : ℂ) * Complex.I by push_cast; ring,
    Complex.norm_exp_ofReal_mul_I, one_mul]

private lemma aestronglyMeasurable_translateFun {f} (hf : AEStronglyMeasurable f volume) (a : ℝ) :
    AEStronglyMeasurable (translateFun a f) volume := by
  rw [translateFun_def]; exact hf.comp_measurePreserving (measurePreserving_sub_right volume a)

private lemma aestronglyMeasurable_modulateFun {f} (hf : AEStronglyMeasurable f volume) (b : ℝ) :
    AEStronglyMeasurable (modulateFun b f) volume := by
  rw [modulateFun_def]; exact (Complex.continuous_exp.comp
    (continuous_const.mul Complex.continuous_ofReal)).aestronglyMeasurable.mul hf

/-- The zero function belongs to `MemWienerShiftSpace`. -/
theorem memWienerShiftSpace_zero : MemWienerShiftSpace 0 := memWienerShiftSpace_iff.mpr
  ⟨aestronglyMeasurable_zero, fun _ ↦ 0, fun _ ↦ le_rfl, summable_zero, fun _ _ _ ↦ by simp⟩

/-- `MemWienerShiftSpace` is closed under arbitrary spatial translation `translateFun a`. -/
theorem MemWienerShiftSpace.translateFun {f} (hf : MemWienerShiftSpace f) (a : ℝ) :
    MemWienerShiftSpace (Gabor.translateFun a f) := by
  obtain ⟨hmeas, w, hw0, hwsum, hbound⟩ := memWienerShiftSpace_iff.mp hf
  let d : ℤ := ⌊-a⌋; let s : ℝ := -a - d
  have hs : 0 ≤ s ∧ s < 1 :=
    ⟨sub_nonneg.mpr (Int.floor_le (-a)), sub_lt_iff_lt_add'.mpr (Int.lt_floor_add_one (-a))⟩
  refine memWienerShiftSpace_iff.mpr ⟨aestronglyMeasurable_translateFun hmeas a,
    fun n ↦ w (n + d) + w (n + (d + 1)), fun _ ↦ add_nonneg (hw0 _) (hw0 _),
    ((Equiv.addRight d).summable_iff.mpr hwsum).add
      ((Equiv.addRight (d + 1)).summable_iff.mpr hwsum), fun n x hx ↦ ?_⟩
  rw [translateFun_apply]; by_cases hxs : x + s < 1
  · rw [show x + (n : ℝ) - a = (x + s) + ((n + d : ℤ) : ℝ) by simp only [s]; push_cast; ring]
    exact (hbound (n + d) (x + s) ⟨by linarith [hx.1, hs.1], hxs⟩).trans
      (le_add_of_nonneg_right (hw0 _))
  · rw [show x + (n : ℝ) - a = (x + s - 1) + ((n + (d + 1) : ℤ) : ℝ) by
      simp only [s]; push_cast; ring]
    exact (hbound (n + (d + 1)) (x + s - 1) ⟨by linarith, by linarith [hx.2, hs.2]⟩).trans
      (le_add_of_nonneg_left (hw0 _))

/-- `MemWienerShiftSpace` is closed under arbitrary frequency modulation `modulateFun b`. -/
theorem MemWienerShiftSpace.modulateFun {f} (hf : MemWienerShiftSpace f) (b : ℝ) :
    MemWienerShiftSpace (Gabor.modulateFun b f) := by
  obtain ⟨hmeas, w, hw0, hwsum, hbound⟩ := memWienerShiftSpace_iff.mp hf
  exact memWienerShiftSpace_iff.mpr ⟨aestronglyMeasurable_modulateFun hmeas b, w, hw0, hwsum,
    fun k x hx ↦ (norm_modulateFun_eq b f (x + k)).trans_le (hbound k x hx)⟩

/-- `MemWienerShiftSpace` is closed under time-frequency shifts `timeFreqShiftFun a b`. -/
theorem MemWienerShiftSpace.timeFreqShiftFun {f} (hf : MemWienerShiftSpace f) (a b : ℝ) :
    MemWienerShiftSpace (Gabor.timeFreqShiftFun a b f) := by
  rw [timeFreqShiftFun_def]; exact (hf.translateFun a).modulateFun b

private lemma wienerAmalgamNorm_add_le (f g : ℝ → ℂ) :
    wienerAmalgamNorm (fun x ↦ f x + g x) ≤ wienerAmalgamNorm f + wienerAmalgamNorm g := by
  rw [wienerAmalgamNorm_def, wienerAmalgamNorm_def, wienerAmalgamNorm_def, ← tsum_add]
  refine tsum_le_tsum fun n : ℤ ↦ essSup_le_of_ae_le _ ?_
  filter_upwards [ENNReal.ae_le_essSup (fun x : ℝ ↦ ‖f (x + n)‖ₑ),
    ENNReal.ae_le_essSup (fun x : ℝ ↦ ‖g (x + n)‖ₑ)] with x hxf hxg
  exact (eNorm_add_le _ _).trans (add_le_add hxf hxg)

private lemma wienerAmalgamNorm_const_mul_le (c : ℂ) (f : ℝ → ℂ) :
    wienerAmalgamNorm (fun x ↦ c * f x) ≤ ‖c‖ₑ * wienerAmalgamNorm f := by
  rw [wienerAmalgamNorm_def, wienerAmalgamNorm_def, ← ENNReal.tsum_mul_left]
  refine tsum_le_tsum fun n : ℤ ↦ essSup_le_of_ae_le _ ?_
  filter_upwards [ENNReal.ae_le_essSup (fun x : ℝ ↦ ‖f (x + n)‖ₑ)] with x hx
  exact eNorm_mul c (f (x + n)) ▸ mul_le_mul_right hx ‖c‖ₑ

private lemma wienerAmalgamNorm_translateFun_le (a : ℝ) (f : ℝ → ℂ) :
    wienerAmalgamNorm (translateFun a f) ≤ 2 * wienerAmalgamNorm f := by
  let μ₀ : Measure ℝ := volume.restrict (Set.Icc (0 : ℝ) 1)
  let c : ℤ → ℝ≥0∞ := fun k ↦ essSup (fun y : ℝ ↦ ‖f (y + k)‖ₑ) μ₀
  let d : ℤ := ⌊-a⌋; let s : ℝ := -a - d
  have hs : 0 ≤ s ∧ s < 1 :=
    ⟨sub_nonneg.mpr (Int.floor_le (-a)), sub_lt_iff_lt_add'.mpr (Int.lt_floor_add_one (-a))⟩
  have hterm : (fun n : ℤ ↦ essSup (fun x : ℝ ↦ ‖translateFun a f (x + n)‖ₑ) μ₀) ≤
      fun n : ℤ ↦ c (n + d) + c (n + (d + 1)) := fun n ↦ by
    refine essSup_le_of_ae_le (c (n + d) + c (n + (d + 1))) ?_
    change μ₀ {x : ℝ | ¬ ‖translateFun a f (x + n)‖ₑ ≤ c (n + d) + c (n + (d + 1))} = 0
    rw [Measure.restrict_apply' measurableSet_Icc]
    let B : ℤ → Set ℝ := fun k ↦ {y : ℝ | ¬ ‖f (y + k)‖ₑ ≤ c k} ∩ Set.Icc (0 : ℝ) 1
    have hB : ∀ k : ℤ, volume (B k) = 0 := fun k ↦ (Measure.restrict_apply' measurableSet_Icc
      ).symm.trans (ENNReal.ae_le_essSup (fun y : ℝ ↦ ‖f (y + k)‖ₑ))
    refine measure_mono_null (fun x ⟨hnot, hx0, hx1⟩ ↦ ?_) (measure_union_null
      ((measure_preimage_add_right volume s (B (n + d))).trans (hB _))
      ((measure_preimage_add_right volume (s - 1) (B (n + (d + 1)))).trans (hB _)))
    change ¬ ‖translateFun a f (x + n)‖ₑ ≤ c (n + d) + c (n + (d + 1)) at hnot
    rw [translateFun_apply] at hnot; by_cases hxs : x + s ≤ 1
    · refine Or.inl ⟨fun hle ↦ hnot ?_, by linarith [hs.1], hxs⟩
      rw [show x + (n : ℝ) - a = (x + s) + ((n + d : ℤ) : ℝ) by simp only [s]; push_cast; ring]
      exact hle.trans le_self_add
    · refine Or.inr ⟨fun hle ↦ hnot ?_, by linarith, by linarith [hs.2]⟩
      rw [show x + (n : ℝ) - a = (x + (s - 1)) + ((n + (d + 1) : ℤ) : ℝ) by
        simp only [s]; push_cast; ring]
      exact hle.trans le_add_self
  have hsh : ∀ k : ℤ, (∑' n : ℤ, c (n + k)) = wienerAmalgamNorm f := fun k ↦ by
    simpa only [wienerAmalgamNorm_def, Equiv.coe_addRight] using (Equiv.addRight k).tsum_eq c
  rw [wienerAmalgamNorm_def]; exact (tsum_le_tsum hterm).trans_eq
    (tsum_add.trans ((congrArg₂ (· + ·) (hsh d) (hsh (d + 1))).trans (two_mul _).symm))

/-- The zero function belongs to `W(ℝ)`. -/
theorem memWienerAmalgam_zero : MemWienerAmalgam 0 := ⟨aestronglyMeasurable_zero, by simp⟩

/-- `W(ℝ)` is closed under addition. -/
theorem MemWienerAmalgam.add {f g} (hf : MemWienerAmalgam f) (hg : MemWienerAmalgam g) :
    MemWienerAmalgam (fun x ↦ f x + g x) :=
  ⟨hf.aestronglyMeasurable.add hg.aestronglyMeasurable, (wienerAmalgamNorm_add_le f g).trans_lt
    (ENNReal.add_lt_top.mpr ⟨hf.wienerAmalgamNorm_lt_top, hg.wienerAmalgamNorm_lt_top⟩)⟩

/-- `W(ℝ)` is closed under scalar multiplication. -/
theorem MemWienerAmalgam.const_mul {f} (hf : MemWienerAmalgam f) (c : ℂ) :
    MemWienerAmalgam (fun x ↦ c * f x) :=
  ⟨hf.aestronglyMeasurable.const_mul c, (wienerAmalgamNorm_const_mul_le c f).trans_lt
    (ENNReal.mul_lt_top eNorm_lt_top hf.wienerAmalgamNorm_lt_top)⟩

/-- `W(ℝ)` is closed under arbitrary spatial translation `translateFun a`. -/
theorem MemWienerAmalgam.translateFun {f} (hf : MemWienerAmalgam f) (a : ℝ) :
    MemWienerAmalgam (Gabor.translateFun a f) :=
  ⟨aestronglyMeasurable_translateFun hf.aestronglyMeasurable a,
    (wienerAmalgamNorm_translateFun_le a f).trans_lt
      (ENNReal.mul_lt_top ENNReal.ofNat_lt_top hf.wienerAmalgamNorm_lt_top)⟩

/-- `W(ℝ)` is closed under arbitrary frequency modulation `modulateFun b`. -/
theorem MemWienerAmalgam.modulateFun {f} (hf : MemWienerAmalgam f) (b : ℝ) :
    MemWienerAmalgam (Gabor.modulateFun b f) := by
  refine ⟨aestronglyMeasurable_modulateFun hf.aestronglyMeasurable b, ?_⟩
  simpa only [wienerAmalgamNorm_def, ← ofReal_norm, norm_modulateFun_eq] using
    hf.wienerAmalgamNorm_lt_top

/-- `W(ℝ)` is closed under arbitrary time-frequency shifts `timeFreqShiftFun a b`. -/
theorem MemWienerAmalgam.timeFreqShiftFun {f} (hf : MemWienerAmalgam f) (a b : ℝ) :
    MemWienerAmalgam (Gabor.timeFreqShiftFun a b f) := by
  rw [timeFreqShiftFun_def]; exact (hf.translateFun a).modulateFun b

/-- The zero function belongs to `W₀(ℝ)`. -/
theorem memWienerAmalgamCont_zero : MemWienerAmalgamCont 0 :=
  ⟨continuous_zero, memWienerAmalgam_zero⟩

/-- `W₀(ℝ)` is closed under addition. -/
theorem MemWienerAmalgamCont.add {f g} (hf : MemWienerAmalgamCont f)
    (hg : MemWienerAmalgamCont g) : MemWienerAmalgamCont (fun x ↦ f x + g x) :=
  ⟨hf.continuous.add hg.continuous, hf.memWienerAmalgam.add hg.memWienerAmalgam⟩

/-- `W₀(ℝ)` is closed under scalar multiplication. -/
theorem MemWienerAmalgamCont.const_mul {f} (hf : MemWienerAmalgamCont f) (c : ℂ) :
    MemWienerAmalgamCont (fun x ↦ c * f x) :=
  ⟨continuous_const.mul hf.continuous, hf.memWienerAmalgam.const_mul c⟩

/-- `W₀(ℝ)` is closed under arbitrary spatial translation `translateFun a`. -/
theorem MemWienerAmalgamCont.translateFun {f} (hf : MemWienerAmalgamCont f) (a : ℝ) :
    MemWienerAmalgamCont (Gabor.translateFun a f) :=
  ⟨by rw [translateFun_def]; exact hf.continuous.comp (continuous_id.sub continuous_const),
    hf.memWienerAmalgam.translateFun a⟩

/-- `W₀(ℝ)` is closed under arbitrary frequency modulation `modulateFun b`. -/
theorem MemWienerAmalgamCont.modulateFun {f} (hf : MemWienerAmalgamCont f) (b : ℝ) :
    MemWienerAmalgamCont (Gabor.modulateFun b f) :=
  ⟨by rw [modulateFun_def]
      exact (Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)).mul
        hf.continuous, hf.memWienerAmalgam.modulateFun b⟩

/-- `W₀(ℝ)` is closed under arbitrary time-frequency shifts `timeFreqShiftFun a b`. -/
theorem MemWienerAmalgamCont.timeFreqShiftFun {f} (hf : MemWienerAmalgamCont f) (a b : ℝ) :
    MemWienerAmalgamCont (Gabor.timeFreqShiftFun a b f) := by
  rw [timeFreqShiftFun_def]; exact (hf.translateFun a).modulateFun b

/-! ### Schwartz space inclusion and strictness witnesses -/

/-- Every Schwartz function `φ ∈ 𝓢(ℝ, ℂ)` belongs to `MemWienerShiftSpace`. -/
theorem memWienerShiftSpace_schwartz (φ : 𝓢(ℝ, ℂ)) : MemWienerShiftSpace φ := by
  obtain ⟨C₀, _, h0⟩ := SchwartzMap.decay φ 0 0; obtain ⟨C₂, _, h2⟩ := SchwartzMap.decay φ 2 0
  have hx0 : ∀ x : ℝ, ‖φ x‖ ≤ C₀ := fun x ↦ by simpa [norm_iteratedFDeriv_zero] using h0 x
  have hC : 0 ≤ C₀ + C₂ := by
    linarith [hx0 0, norm_nonneg (φ 0), h2 0, norm_nonneg (iteratedFDeriv ℝ 0 φ 0)]
  refine memWienerShiftSpace_of_inv_one_add_sq φ.continuous.aestronglyMeasurable hC fun x ↦ ?_
  have hx2 : x ^ 2 * ‖φ x‖ ≤ C₂ := by
    simpa [Real.norm_eq_abs, sq_abs, norm_iteratedFDeriv_zero] using h2 x
  rw [le_div_iff₀ (by positivity)]; linarith [hx0 x]

/-- Every Schwartz function `φ ∈ 𝓢(ℝ, ℂ)` belongs to `W₀(ℝ)`. -/
theorem memWienerAmalgamCont_schwartz (φ : 𝓢(ℝ, ℂ)) : MemWienerAmalgamCont φ :=
  memWienerAmalgamCont_iff_memWienerShiftSpace.mpr ⟨φ.continuous, memWienerShiftSpace_schwartz φ⟩

/-- Strictness of `𝓢(ℝ, ℂ) ⊊ W₀(ℝ)`: `x ↦ exp (-|x|)` lies in `W₀(ℝ)` yet is not in `𝓢(ℝ, ℂ)`. -/
theorem exists_memWienerAmalgamCont_not_schwartz :
    ∃ f : ℝ → ℂ, MemWienerAmalgamCont f ∧ ¬ ∃ φ : 𝓢(ℝ, ℂ), f = φ := by
  let f : ℝ → ℂ := fun x ↦ (Real.exp (-|x|) : ℂ)
  have hcont : Continuous f :=
    Complex.continuous_ofReal.comp (Real.continuous_exp.comp continuous_abs.neg)
  have hfW : MemWienerShiftSpace f := memWienerShiftSpace_of_exp_decay
    hcont.aestronglyMeasurable zero_lt_one zero_le_one fun x ↦ by
      dsimp only [f]; rw [Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]; ring_nf
      exact le_rfl
  refine ⟨f, memWienerAmalgamCont_iff_memWienerShiftSpace.mpr ⟨hcont, hfW⟩, fun ⟨φ, hφ⟩ ↦ ?_⟩
  let r : ℝ → ℝ := fun x ↦ Real.exp (-|x|)
  have hd := (Complex.reCLM.differentiableAt.comp (0 : ℝ)
    (by rw [hφ]; exact φ.differentiableAt : DifferentiableAt ℝ f 0)).hasDerivAt
  have hright : HasDerivWithinAt r (-1) (Set.Ici 0) 0 :=
    ((by simpa using ((hasDerivAt_neg (0 : ℝ)).exp).hasDerivWithinAt :
      HasDerivWithinAt (fun x : ℝ ↦ Real.exp (-x)) (-1) (Set.Ici 0) 0)).congr
        (fun x (hx : 0 ≤ x) ↦ by simp [r, abs_of_nonneg hx]) (by simp [r])
  have hleft : HasDerivWithinAt r 1 (Set.Iic 0) 0 :=
    ((by simpa using (Real.hasDerivAt_exp 0).hasDerivWithinAt :
      HasDerivWithinAt Real.exp 1 (Set.Iic 0) 0)).congr
        (fun x (hx : x ≤ 0) ↦ by simp [r, abs_of_nonpos hx]) (by simp [r])
  linarith [UniqueDiffWithinAt.eq_deriv _ (uniqueDiffWithinAt_Ici 0) hd.hasDerivWithinAt hright,
    UniqueDiffWithinAt.eq_deriv _ (uniqueDiffWithinAt_Iic 0) hd.hasDerivWithinAt hleft]

private def narrowTent (n : ℕ) (x : ℝ) : ℝ := max 0 (1 - ((n : ℝ) + 2) ^ 2 * |x - ((n : ℝ) + 2)|)

private lemma narrowTent_bounds (n : ℕ) (x : ℝ) : 0 ≤ narrowTent n x ∧ narrowTent n x ≤ 1 :=
  ⟨le_max_left _ _, max_le zero_le_one (by
    have : 0 ≤ ((n : ℝ) + 2) ^ 2 * |x - ((n : ℝ) + 2)| := by positivity
    linarith)⟩

private lemma narrowTent_continuous (n : ℕ) : Continuous (narrowTent n) :=
  continuous_const.max (continuous_const.sub
    (continuous_const.mul (continuous_id.sub continuous_const).abs))

private lemma narrowTent_eq_zero_of_le_abs {n : ℕ} {x : ℝ}
    (hx : 1 / ((n : ℝ) + 2) ^ 2 ≤ |x - ((n : ℝ) + 2)|) : narrowTent n x = 0 := by
  have hpos : 0 < ((n : ℝ) + 2) ^ 2 := by positivity
  have h1 : (1 : ℝ) ≤ ((n : ℝ) + 2) ^ 2 * |x - ((n : ℝ) + 2)| :=
    (by field_simp [hpos.ne'] : (1 : ℝ) = ((n : ℝ) + 2) ^ 2 * (1 / ((n : ℝ) + 2) ^ 2)).trans_le
      (mul_le_mul_of_nonneg_left hx hpos.le)
  exact max_eq_left (by linarith)

private lemma narrowTent_eq_zero_of_ge_quarter {n : ℕ} {x : ℝ}
    (hx : (1 : ℝ) / 4 ≤ |x - ((n : ℝ) + 2)|) : narrowTent n x = 0 :=
  narrowTent_eq_zero_of_le_abs ((one_div_le_one_div_of_le (by norm_num) (by
    have : (2 : ℝ) ≤ (n : ℝ) + 2 := by linarith [Nat.cast_nonneg (α := ℝ) n]
    nlinarith)).trans hx)

private lemma narrowTent_disjoint {m n : ℕ} {x : ℝ} (hmn : m ≠ n) (hm : narrowTent m x ≠ 0) :
    narrowTent n x = 0 := by
  have hlt_m : |x - ((m : ℝ) + 2)| < 1 / 4 := by
    by_contra! hge; exact hm (narrowTent_eq_zero_of_ge_quarter hge)
  have hsep : (1 : ℝ) ≤ |((m : ℝ) + 2) - ((n : ℝ) + 2)| := by
    rw [show ((m : ℝ) + 2) - ((n : ℝ) + 2) = (((m : ℤ) - n : ℤ) : ℝ) by push_cast; ring]
    exact_mod_cast Int.one_le_abs (sub_ne_zero.mpr (Nat.cast_injective.ne hmn))
  have htri : |((m : ℝ) + 2) - ((n : ℝ) + 2)| ≤ |x - ((m : ℝ) + 2)| + |x - ((n : ℝ) + 2)| := by
    have := abs_add_le (((m : ℝ) + 2) - x) (x - ((n : ℝ) + 2))
    rwa [sub_add_sub_cancel, abs_sub_comm (((m : ℝ) + 2)) x] at this
  exact narrowTent_eq_zero_of_ge_quarter (by linarith)

/-- Strictness of `W₀(ℝ) ⊊ C(ℝ) ∩ L¹(ℝ) ∩ L²(ℝ)`: a sum of disjoint narrow continuous tents at
`n + 2` of width `2 / (n + 2)²` lies in `C(ℝ) ∩ L¹(ℝ) ∩ L²(ℝ)` yet not in `W₀(ℝ)`. -/
theorem exists_continuous_integrable_memLp_two_not_memWienerAmalgamCont :
    ∃ f : ℝ → ℂ, Continuous f ∧ Integrable f volume ∧ MemLp f 2 volume ∧
      ¬ MemWienerAmalgamCont f := by
  let fR : ℝ → ℝ := fun x ↦ ∑' n : ℕ, narrowTent n x; let f : ℝ → ℂ := fun x ↦ (fR x : ℂ)
  have hfR : ∀ x : ℝ, (0 ≤ fR x ∧ fR x ≤ 1) ∧
      ENNReal.ofReal (fR x) ≤ ∑' n : ℕ, ENNReal.ofReal (narrowTent n x) := fun x ↦ by
    by_cases hex : ∃ n : ℕ, narrowTent n x ≠ 0
    · obtain ⟨n₀, hn₀⟩ := hex; rw [show fR x = narrowTent n₀ x from
        tsum_eq_single n₀ fun m hm ↦ narrowTent_disjoint hm.symm hn₀]
      exact ⟨narrowTent_bounds n₀ x, le_tsum (fun n : ℕ ↦ ENNReal.ofReal (narrowTent n x)) n₀⟩
    · push Not at hex; simp [fR, hex]
  have hcontR : Continuous fR := continuous_iff_continuousAt.mpr fun x₀ ↦ by
    let M : ℕ := ⌊|x₀|⌋₊ + 2
    refine ((continuous_finsetSum (Finset.range M) fun n _ ↦ narrowTent_continuous n).continuousAt
      ).congr (Filter.eventually_of_mem (Ioo_mem_nhds (by linarith : x₀ - 1 / 4 < x₀)
        (by linarith : x₀ < x₀ + 1 / 4)) fun x hx ↦
          (tsum_eq_sum (L := SummationFilter.unconditional ℕ) fun n hn ↦ ?_).symm)
    rw [Finset.mem_range, not_lt] at hn
    have hM : |x₀| < (M : ℝ) - 1 := by
      simp only [M]; push_cast; linarith [Nat.lt_floor_add_one |x₀|]
    have hx_le : x < |x₀| + 1 / 4 := hx.2.trans_le (by linarith [le_abs_self x₀])
    have hn_ge : (M : ℝ) ≤ n := by exact_mod_cast hn
    exact narrowTent_eq_zero_of_ge_quarter (by rw [abs_of_neg (by linarith)]; linarith)
  have hcont : Continuous f := Complex.continuous_ofReal.comp hcontR
  have hInt : Integrable f volume := by
    refine ⟨hcont.aestronglyMeasurable, ?_⟩; rw [hasFiniteIntegral_def]
    have henorm : ∀ x : ℝ, ‖f x‖ₑ ≤ ∑' n : ℕ, ENNReal.ofReal (narrowTent n x) := fun x ↦ by
      rw [← ofReal_norm]; simp only [f, Complex.norm_real, Real.norm_of_nonneg (hfR x).1.1]
      exact (hfR x).2
    refine (lintegral_mono henorm).trans_lt ?_
    rw [lintegral_tsum fun n ↦ (narrowTent_continuous n).measurable.ennreal_ofReal.aemeasurable]
    have hterm_le : (fun n : ℕ ↦ ∫⁻ x : ℝ, ENNReal.ofReal (narrowTent n x) ∂volume) ≤
        fun n : ℕ ↦ ENNReal.ofReal (2 / ((n : ℝ) + 2) ^ 2) := fun n ↦ by
      let r : ℝ := 1 / ((n : ℝ) + 2) ^ 2
      let I : Set ℝ := Set.Icc ((n : ℝ) + 2 - r) ((n : ℝ) + 2 + r)
      have hpt : ∀ x : ℝ, ENNReal.ofReal (narrowTent n x) ≤ I.indicator (fun _ ↦ 1) x := fun x ↦ by
        by_cases hxI : x ∈ I
        · rw [Set.indicator_of_mem hxI, ← ENNReal.ofReal_one]
          exact ENNReal.ofReal_le_ofReal (narrowTent_bounds n x).2
        · rw [Set.indicator_of_notMem hxI]
          have hout : r ≤ |x - ((n : ℝ) + 2)| := by
            by_contra! hlt; rw [abs_lt] at hlt; exact hxI ⟨by linarith, by linarith⟩
          simp [narrowTent_eq_zero_of_le_abs hout]
      exact (lintegral_mono hpt).trans_eq (by
        rw [lintegral_indicator measurableSet_Icc, setLIntegral_one, Real.volume_Icc]
        exact congrArg ENNReal.ofReal (by simp only [r]; ring))
    have hsum_r : Summable (fun n : ℕ ↦ 2 / ((n : ℝ) + 2) ^ 2) := by
      have hp := (summable_nat_add_iff 2).mpr (Real.summable_one_div_nat_pow.mpr one_lt_two)
      simpa [div_eq_mul_inv, mul_comm (2 : ℝ)] using hp.mul_left 2
    exact (tsum_le_tsum hterm_le).trans_lt
      (ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ by positivity) hsum_r ▸ ENNReal.ofReal_lt_top)
  have hL2 : MemLp f 2 volume := by
    rw [memLp_iff_lintegral_rpow_eNorm_lt_top two_ne_zero ENNReal.ofNat_ne_top
      hcont.aestronglyMeasurable, ENNReal.toReal_ofNat]
    refine (lintegral_mono fun x ↦ ?_).trans_lt hInt.2
    rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, ENNReal.rpow_natCast, sq]
    refine mul_le_of_le_one_left' ?_; rw [← ofReal_norm, ← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal
      (by simpa [f, Complex.norm_real, Real.norm_of_nonneg (hfR x).1.1] using (hfR x).1.2)
  refine ⟨f, hcont, hInt, hL2, fun hfW ↦ ?_⟩
  obtain ⟨_, w, _, hwsum, hbound⟩ := memWienerShiftSpace_iff.mp hfW.memWienerShiftSpace
  have hw1 : ∀ n : ℕ, 1 ≤ w ((n : ℤ) + 2) := fun n ↦ by
    have hpeak : narrowTent n ((n : ℝ) + 2) = 1 := by simp [narrowTent]
    have hfpeak : fR ((n : ℝ) + 2) = 1 :=
      (tsum_eq_single n fun m hm ↦ narrowTent_disjoint hm.symm (by simp [hpeak])).trans hpeak
    simpa [f, zero_add, Int.cast_add, Int.cast_natCast, Int.cast_ofNat, hfpeak] using
      hbound ((n : ℤ) + 2) 0 ⟨le_rfl, zero_lt_one⟩
  have hsub : Summable (fun n : ℕ ↦ w ((n : ℤ) + 2)) :=
    hwsum.comp_injective fun _ _ hmn ↦ by omega
  obtain ⟨n, hn⟩ := (hsub.tendsto_atTop_zero.eventually_lt_const zero_lt_one).exists
  exact absurd (hw1 n) hn.not_ge

/-! ### Zak's Zero Lemma and sharpness -/

private lemma prod_range_div_ne_zero (h : ℕ → ℂ) {N : ℕ} (hne : ∀ k ≤ N, h k ≠ 0) :
    (∏ m ∈ Finset.range N, h (m + 1) / h m) = h N / h 0 := by
  induction N with
  | zero => simp [div_self (hne 0 le_rfl)]
  | succ n ih =>
    rw [Finset.prod_range_succ, ih fun k hk ↦ hne k (Nat.le_succ_of_le hk)]
    field_simp [hne n (Nat.le_succ n), hne 0 (Nat.zero_le _)]

/-- **Zak's Zero Lemma** on `[0, 1] × [0, 1]`: every continuous `F : ℝ × ℝ → ℂ` satisfying
`F (t, ω + 1) = F (t, ω)` and `F (t + 1, ω) = exp (2π i ω) * F (t, ω)` vanishes at some point of
`[0, 1] × [0, 1]`. -/
theorem exists_mem_Icc_eq_zero_of_quasiPeriodic {F : ℝ × ℝ → ℂ} (hcont : Continuous F)
    (hper : ∀ t ω : ℝ, F (t, ω + 1) = F (t, ω))
    (hquasi : ∀ t ω : ℝ, F (t + 1, ω) = Complex.exp (2 * Real.pi * Complex.I * ω) * F (t, ω)) :
    ∃ z ∈ Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1, F z = 0 := by
  let K : Set (ℝ × ℝ) := Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1; by_contra! hne
  let u : ℝ × ℝ → ℂ := fun z ↦ F z / ‖F z‖
  have hu_cont : ContinuousOn u K := hcont.continuousOn.div
    (Complex.continuous_ofReal.comp hcont.norm).continuousOn
    fun z hz ↦ Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr (hne z hz))
  have hu_norm : ∀ z ∈ K, ‖u z‖ = 1 := fun z hz ↦ by
    simp [u, Complex.norm_real, div_self (norm_ne_zero_iff.mpr (hne z hz))]
  have hu_ne : ∀ z ∈ K, u z ≠ 0 := fun z hz ↦ norm_ne_zero_iff.mp (by rw [hu_norm z hz]; norm_num)
  have hu_per : ∀ t ∈ Set.Icc (0 : ℝ) 1, u (t, 1) = u (t, 0) := fun t _ ↦ by
    simp [u, show F (t, 1) = F (t, 0) by simpa using hper t 0]
  have hu_quasi : ∀ ω : ℝ, u (1, ω) = Complex.exp (2 * Real.pi * Complex.I * ω) * u (0, ω) :=
    fun ω ↦ by
      have hexp : ‖Complex.exp (2 * Real.pi * Complex.I * ω)‖ = 1 := by
        rw [show 2 * (Real.pi : ℂ) * Complex.I * (ω : ℂ) =
          ((2 * Real.pi * ω : ℝ) : ℂ) * Complex.I by push_cast; ring]
        exact Complex.norm_exp_ofReal_mul_I _
      simp only [u, show F (1, ω) = Complex.exp (2 * Real.pi * Complex.I * ω) * F (0, ω) by
        simpa using hquasi 0 ω, norm_mul, hexp, one_mul, mul_div_assoc]
  obtain ⟨δ, hδ, hdist_u⟩ := Metric.uniformContinuousOn_iff.mp
    ((isCompact_Icc.prod isCompact_Icc).uniformContinuousOn_of_continuous hu_cont) (1 / 2)
    (by norm_num)
  let N : ℕ := max 8 (⌊1 / δ⌋₊ + 1)
  have hN8 : 8 ≤ N := le_max_left _ _; have hNpos : (0 : ℝ) < N := by positivity
  have hNδ : (1 : ℝ) / N < δ := by
    have h1 : 1 / δ < (⌊1 / δ⌋₊ + 1 : ℕ) := by push_cast; exact Nat.lt_floor_add_one (1 / δ)
    have h2 : ((⌊1 / δ⌋₊ + 1 : ℕ) : ℝ) ≤ N := by exact_mod_cast le_max_right 8 (⌊1 / δ⌋₊ + 1)
    rw [div_lt_iff₀ hNpos]; linarith [(div_lt_iff₀ hδ).mp (h1.trans_le h2)]
  let ωPt : ℕ → ℝ := fun k ↦ (k : ℝ) / N
  have hω_mem : ∀ k ≤ N, ωPt k ∈ Set.Icc (0 : ℝ) 1 := fun k hk ↦
    ⟨by positivity, (div_le_one hNpos).mpr (by exact_mod_cast hk)⟩
  let q : Fin N → ℝ → ℂ := fun m t ↦ u (t, ωPt (m + 1)) / u (t, ωPt m)
  have hq_re : ∀ (m : Fin N) {t : ℝ}, t ∈ Set.Icc (0 : ℝ) 1 → (1 : ℝ) / 2 < (q m t).re := by
    intro m t ht; have hK1 : (t, ωPt (m + 1)) ∈ K := ⟨ht, hω_mem _ m.isLt⟩
    have hK0 : (t, ωPt m) ∈ K := ⟨ht, hω_mem _ (Nat.le_of_lt m.isLt)⟩
    have hd_pts : dist (t, ωPt (m + 1)) (t, ωPt m) < δ := by
      rw [Prod.dist_eq, dist_self, max_eq_right dist_nonneg, Real.dist_eq,
        show ωPt (m + 1) - ωPt m = 1 / N by simp only [ωPt]; push_cast; ring,
        abs_of_pos (by positivity)]
      exact hNδ
    have hqm1 : ‖q m t - 1‖ < 1 / 2 := by
      rw [show q m t - 1 = (u (t, ωPt (m + 1)) - u (t, ωPt m)) / u (t, ωPt m) from
        div_sub_one (hu_ne _ hK0), norm_div, hu_norm _ hK0, div_one]
      simpa [dist_eq_norm] using hdist_u (t, ωPt (m + 1)) hK1 (t, ωPt m) hK0 hd_pts
    linarith [(by simp : 1 - (q m t).re = -(q m t - 1).re).trans_le
      ((neg_le_abs _).trans (Complex.abs_re_le_norm _))]
  have hq_slit : ∀ (m : Fin N) {t : ℝ}, t ∈ Set.Icc (0 : ℝ) 1 → q m t ∈ Complex.slitPlane :=
    fun m _ ht ↦ Complex.mem_slitPlane_iff.mpr (Or.inl (by linarith [hq_re m ht]))
  have hq_cont : ∀ m : Fin N, ContinuousOn (q m) (Set.Icc (0 : ℝ) 1) := fun m ↦
    (hu_cont.comp (continuousOn_id.prodMk continuousOn_const)
      fun t ht ↦ ⟨ht, hω_mem _ m.isLt⟩).div
      (hu_cont.comp (continuousOn_id.prodMk continuousOn_const)
        fun t ht ↦ ⟨ht, hω_mem _ (Nat.le_of_lt m.isLt)⟩)
      fun t ht ↦ hu_ne _ ⟨ht, hω_mem _ (Nat.le_of_lt m.isLt)⟩
  let W : ℝ → ℂ := fun t ↦ ∑ m : Fin N, Complex.log (q m t)
  have hW_cont : ContinuousOn W (Set.Icc (0 : ℝ) 1) := continuousOn_finsetSum _ fun m _ t ht ↦
    (Complex.differentiableAt_log (hq_slit m ht)).continuousAt.comp_continuousWithinAt
      (hq_cont m t ht)
  have hexp_W : ∀ t ∈ Set.Icc (0 : ℝ) 1, Complex.exp (W t) = 1 := fun t ht ↦ by
    rw [show W t = ∑ m : Fin N, Complex.log (q m t) from rfl, Complex.exp_sum]
    simp_rw [show ∀ m : Fin N, Complex.exp (Complex.log (q m t)) = q m t from fun m ↦
      Complex.exp_log (Complex.slitPlane_ne_zero (hq_slit m ht))]
    rw [Fin.prod_univ_eq_prod_range (fun k ↦ u (t, ωPt (k + 1)) / u (t, ωPt k)) N,
      prod_range_div_ne_zero (fun k ↦ u (t, ωPt k)) (fun k hk ↦ hu_ne _ ⟨ht, hω_mem k hk⟩),
      show ωPt N = 1 from div_self hNpos.ne', show ωPt 0 = 0 by simp [ωPt],
      hu_per t ht, div_self (hu_ne (t, 0) ⟨ht, left_mem_Icc.mpr zero_le_one⟩)]
  let c₀ : ℂ := 2 * Real.pi * Complex.I; let g : ℝ → ℝ := fun t ↦ (W t / c₀).re
  have hc₀_ne : c₀ ≠ 0 := mul_ne_zero
    (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)) Complex.I_ne_zero
  have hg_cont : ContinuousOn g (Set.Icc (0 : ℝ) 1) :=
    Complex.continuous_re.comp_continuousOn (hW_cont.div_const c₀)
  have hg_int : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∃ k : ℤ, g t = k ∧ W t = (g t : ℂ) * c₀ := fun t ht ↦ by
    obtain ⟨k, hk⟩ := Complex.exp_eq_one_iff.mp (hexp_W t ht)
    have hdiv : W t / c₀ = k := by rw [hk, mul_div_cancel_right₀ _ hc₀_ne]
    exact ⟨k, by simp [g, hdiv], by simp [g, hk, c₀]⟩
  have h0_mem : (0 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := left_mem_Icc.mpr zero_le_one
  have hW_eq : W 1 = W 0 := by
    obtain ⟨k₀, hk₀, hW0⟩ := hg_int 0 h0_mem
    obtain ⟨k₁, hk₁, hW1⟩ := hg_int 1 (right_mem_Icc.mpr zero_le_one)
    have hk_eq : k₀ = k₁ := by
      by_contra hne_k; let m₀ : ℤ := min k₀ k₁
      have hy : (m₀ : ℝ) + 1 / 2 ∈ Set.uIcc (g 0) (g 1) := by
        have : (m₀ : ℝ) + 1 ≤ (max k₀ k₁ : ℤ) := by
          exact_mod_cast Int.add_one_le_iff.mpr (min_lt_max.mpr hne_k)
        rw [Set.uIcc, hk₀, hk₁, ← Int.cast_min, ← Int.cast_max]; exact ⟨by linarith, by linarith⟩
      obtain ⟨t, ht, hgt_y⟩ := intermediate_value_uIcc
        (by rwa [uIcc_of_le zero_le_one] : ContinuousOn g (Set.uIcc 0 1)) hy
      rw [uIcc_of_le zero_le_one] at ht; obtain ⟨k, hk, _⟩ := hg_int t ht
      have : (2 * k : ℤ) = 2 * m₀ + 1 := by
        exact_mod_cast (by linarith [hgt_y, hk] : (2 : ℝ) * k = 2 * m₀ + 1)
      omega
    rw [hW1, hW0, hk₁, hk₀, hk_eq]
  have hlog_step : ∀ m : Fin N, Complex.log (q m 1) = c₀ / N + Complex.log (q m 0) := fun m ↦ by
    have hq1 : q m 1 = Complex.exp (c₀ / N + Complex.log (q m 0)) := by
      have hexp_split : Complex.exp (2 * Real.pi * Complex.I * ωPt (m + 1)) =
          Complex.exp (c₀ / N) * Complex.exp (2 * Real.pi * Complex.I * ωPt m) := by
        rw [← Complex.exp_add]; congr 1
        simp only [c₀, ωPt]; push_cast; field_simp [hNpos.ne']; ring
      have hu0_ne : u (0, ωPt m) ≠ 0 := hu_ne _ ⟨h0_mem, hω_mem _ (Nat.le_of_lt m.isLt)⟩
      have hq1_mul : q m 1 = Complex.exp (c₀ / N) * q m 0 := by
        simp only [q, hu_quasi, hexp_split]; field_simp [hu0_ne, Complex.exp_ne_zero _]
      rw [Complex.exp_add, Complex.exp_log (Complex.slitPlane_ne_zero (hq_slit m h0_mem)),
        hq1_mul]
    have him_c : (c₀ / (N : ℂ)).im = 2 * Real.pi / N := by
      rw [← Complex.ofReal_natCast, Complex.div_ofReal_im]; simp [c₀]
    have harg : |(q m 0).arg| < Real.pi / 2 :=
      Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl (by linarith [hq_re m h0_mem]))
    have hpos_step : 0 < 2 * Real.pi / (N : ℝ) := by positivity
    have h8 : (8 : ℝ) ≤ N := by exact_mod_cast hN8
    have hle_step : 2 * Real.pi / (N : ℝ) ≤ Real.pi / 4 := by
      rw [div_le_iff₀ hNpos]; nlinarith [Real.pi_pos]
    rw [hq1]; exact Complex.log_exp
      (by rw [Complex.add_im, him_c, Complex.log_im]; linarith [abs_lt.mp harg, Real.pi_pos])
      (by rw [Complex.add_im, him_c, Complex.log_im]; linarith [(abs_lt.mp harg).2, Real.pi_pos])
  have hW_shift : W 1 = c₀ + W 0 := by
    simp only [W, hlog_step, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul]
    rw [mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr (by omega))]
  exact hc₀_ne (by linear_combination hW_eq - hW_shift)

/-- **Zak's Zero Lemma** on the half-open fundamental square `[0, 1) × [0, 1)`. -/
theorem exists_mem_Ico_eq_zero_of_quasiPeriodic {F : ℝ × ℝ → ℂ} (hcont : Continuous F)
    (hper : ∀ t ω : ℝ, F (t, ω + 1) = F (t, ω))
    (hquasi : ∀ t ω : ℝ, F (t + 1, ω) = Complex.exp (2 * Real.pi * Complex.I * ω) * F (t, ω)) :
    ∃ z ∈ Set.Ico (0 : ℝ) 1 ×ˢ Set.Ico (0 : ℝ) 1, F z = 0 := by
  obtain ⟨⟨t, ω⟩, ⟨ht, hω⟩, hF0⟩ := exists_mem_Icc_eq_zero_of_quasiPeriodic hcont hper hquasi
  obtain ⟨t', ht', hFt'⟩ : ∃ t' ∈ Set.Ico (0 : ℝ) 1, F (t', ω) = 0 := by
    by_cases ht1 : t = 1
    · refine ⟨0, ⟨le_rfl, zero_lt_one⟩, ?_⟩
      rw [ht1, show F (1, ω) = Complex.exp (2 * Real.pi * Complex.I * ω) * F (0, ω) by
        simpa using hquasi 0 ω] at hF0
      exact (mul_eq_zero.mp hF0).resolve_left (Complex.exp_ne_zero _)
    · exact ⟨t, ⟨ht.1, lt_of_le_of_ne ht.2 ht1⟩, hF0⟩
  by_cases hω1 : ω = 1
  · refine ⟨(t', 0), ⟨ht', le_rfl, zero_lt_one⟩, ?_⟩
    rwa [← show F (t', 1) = F (t', 0) by simpa using hper t' 0, ← hω1]
  · exact ⟨(t', ω), ⟨ht', hω.1, lt_of_le_of_ne hω.2 hω1⟩, hFt'⟩

/-- Every continuous `g ∈ MemWienerShiftSpace` has a Zak zero in `[0, 1] × [0, 1]`. -/
theorem MemWienerShiftSpace.exists_zakTransform_eq_zero_mem_Icc {g} (hcont : Continuous g)
    (hg : MemWienerShiftSpace g) :
    ∃ z ∈ Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1, zakTransform g z.1 z.2 = 0 :=
  exists_mem_Icc_eq_zero_of_quasiPeriodic (hg.continuous_zakTransform hcont)
    (fun t ω ↦ by simpa using zakTransform_add_int_right g t ω 1)
    (fun t ω ↦ by simpa using zakTransform_add_int_left g t ω 1)

/-- Every continuous `g ∈ MemWienerShiftSpace` has a Zak zero in `[0, 1) × [0, 1)`. -/
theorem MemWienerShiftSpace.exists_zakTransform_eq_zero_mem_Ico {g} (hcont : Continuous g)
    (hg : MemWienerShiftSpace g) :
    ∃ z ∈ Set.Ico (0 : ℝ) 1 ×ˢ Set.Ico (0 : ℝ) 1, zakTransform g z.1 z.2 = 0 :=
  exists_mem_Ico_eq_zero_of_quasiPeriodic (hg.continuous_zakTransform hcont)
    (fun t ω ↦ by simpa using zakTransform_add_int_right g t ω 1)
    (fun t ω ↦ by simpa using zakTransform_add_int_left g t ω 1)

/-- Every `g ∈ W₀(ℝ)` has a Zak zero in `[0, 1] × [0, 1]`. -/
theorem MemWienerAmalgamCont.exists_zakTransform_eq_zero_mem_Icc {g}
    (hg : MemWienerAmalgamCont g) :
    ∃ z ∈ Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1, zakTransform g z.1 z.2 = 0 :=
  hg.memWienerShiftSpace.exists_zakTransform_eq_zero_mem_Icc hg.continuous

/-- Every `g ∈ W₀(ℝ)` has a Zak zero in `[0, 1) × [0, 1)`. -/
theorem MemWienerAmalgamCont.exists_zakTransform_eq_zero_mem_Ico {g}
    (hg : MemWienerAmalgamCont g) :
    ∃ z ∈ Set.Ico (0 : ℝ) 1 ×ˢ Set.Ico (0 : ℝ) 1, zakTransform g z.1 z.2 = 0 :=
  hg.memWienerShiftSpace.exists_zakTransform_eq_zero_mem_Ico hg.continuous

/-- Continuity in Zak's Zero Lemma cannot be dropped: `1_{[0, 1)} ∈ W(ℝ)` has Zak transform
identically `1 ≠ 0` on `[0, 1) × [0, 1)`. -/
theorem exists_memWienerAmalgam_forall_mem_Ico_zakTransform_ne_zero :
    ∃ g : ℝ → ℂ, MemWienerAmalgam g ∧
      ∀ z ∈ Set.Ico (0 : ℝ) 1 ×ˢ Set.Ico (0 : ℝ) 1, zakTransform g z.1 z.2 ≠ 0 :=
  ⟨Set.indicator (Set.Ico (0 : ℝ) 1) (fun _ ↦ (1 : ℂ)),
    memWienerAmalgam_of_memWienerShiftSpace memWienerShiftSpace_indicator_Ico,
    fun z hz ↦ (zakTransform_indicator_Ico hz.1 z.2).trans_ne one_ne_zero⟩

end Gabor
