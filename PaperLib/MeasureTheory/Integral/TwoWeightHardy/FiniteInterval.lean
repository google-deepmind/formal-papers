module

public import PaperLib.MeasureTheory.Integral.TwoWeightHardy.Bradley
public import Mathlib.Analysis.Calculus.ContDiff.Defs

import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Finite-Interval Two-Weight Hardy Inequalities and First-Order `C¹` Specializations

Finite-interval Bradley two-weight constants on `(0, b)`, truncated-weight reduction to the
half-line `(0, ∞)`, Bradley's `(L^p(ω), L^q(h))` characterization on `(0, b)` for `1 < p ≤ q < ∞`,
sharp `p = q = 2` quadratic specializations with factor `4`, first-order `C¹` derivative Hardy
inequalities under `f 0 = 0` together with smooth-test necessity, and unweighted unit-interval
versus half-line witnesses.

## Main declarations

- Finite-interval operators, truncated weights, and Bradley constants:
  `eConjHardyOpIoo`, `conjHardyOpIoo`, `truncWeightIoo`, `hardyBradleyConstIoo`,
  `conjHardyBradleyConstIoo`, `hardyBradleyConstIoo_mono_right`,
  `conjHardyBradleyConstIoo_mono_right`, `hardyBradleyConstIoo_le_hardyBradleyConst`,
  `conjHardyBradleyConstIoo_le_conjHardyBradleyConst`,
  `iSup_hardyBradleyConstIoo_eq_hardyBradleyConst`,
  `iSup_conjHardyBradleyConstIoo_eq_conjHardyBradleyConst`,
  `hardyBradleyConst_indicator_truncWeightIoo`,
  `conjHardyBradleyConst_indicator_truncWeightIoo`
- Finite-interval Bradley theorem (`1 < p ≤ q < ∞`):
  `lintegral_eHardyOp_rpow_mul_le_Ioo`, `lintegral_eConjHardyOp_rpow_mul_le_Ioo`,
  `hardyBradleyConstIoo_le_of_eHardyOp_bound`,
  `conjHardyBradleyConstIoo_le_of_eConjHardyOp_bound`,
  `exists_eHardyOp_bound_Ioo_iff_hardyBradleyConstIoo_lt_top`,
  `exists_eConjHardyOp_bound_Ioo_iff_conjHardyBradleyConstIoo_lt_top`
- Sharp `p = q = 2` quadratic specializations:
  `two_rpow_half_mul_two_div_sub_one_rpow_half`, `lintegral_eHardyOp_sq_mul_le`,
  `hardyBradleyConst_two_sq_le_of_eHardyOp_sq_bound`, `lintegral_eConjHardyOp_sq_mul_le`,
  `conjHardyBradleyConst_two_sq_le_of_eConjHardyOp_sq_bound`, `lintegral_eHardyOp_sq_mul_le_Ioo`,
  `hardyBradleyConstIoo_two_sq_le_of_eHardyOp_sq_bound`,
  `lintegral_eConjHardyOp_sq_mul_le_Ioo`,
  `conjHardyBradleyConstIoo_two_sq_le_of_eConjHardyOp_sq_bound`
- First-order `C¹` derivative Hardy inequalities and smooth-test necessity:
  `eq_hardyOp_deriv_of_contDiffOn_Ici`, `enorm_le_eHardyOp_enorm_deriv_of_contDiffOn_Ici`,
  `lintegral_enorm_sq_mul_le_of_contDiffOn_Ici`, `integrableOn_mul_sq_of_contDiffOn_Ici`,
  `integral_mul_sq_le_of_contDiffOn_Ici`, `eq_hardyOp_deriv_of_contDiffOn_Icc`,
  `eq_hardyOp_derivWithin_of_contDiffOn_Icc`, `enorm_le_eHardyOp_enorm_deriv_of_contDiffOn_Icc`,
  `enorm_le_eHardyOp_enorm_derivWithin_of_contDiffOn_Icc`,
  `lintegral_enorm_sq_mul_le_of_contDiffOn_Icc`,
  `lintegral_enorm_sq_mul_le_derivWithin_of_contDiffOn_Icc`,
  `integrableOn_mul_sq_of_contDiffOn_Icc`, `integral_mul_sq_le_of_contDiffOn_Icc`,
  `integral_Icc_mul_sq_le_derivWithin_of_contDiffOn_Icc`,
  `hardyBradleyConst_two_sq_le_of_contDiffOn_Ici_bound`,
  `hardyBradleyConstIoo_two_sq_le_of_contDiffOn_Icc_bound`,
  `hardyBradleyConstIoo_two_sq_le_of_contDiffOn_Icc_derivWithin_bound`
- Concrete witnesses:
  `hardyBradleyConstIoo_two_two_one_one_one`, `conjHardyBradleyConstIoo_two_two_one_one_one`,
  `hardyBradleyConst_two_two_one_one`, `conjHardyBradleyConst_two_two_one_one`

## References

* Mohamed Ghattassi, Xiaokai Huo, Nader Masmoudi, *Stability of the nonlinear Milne Problem for
  radiative heat transfer system*, arXiv:2207.10769 (2022) (source licensed under CC BY 4.0).
-/

public section
namespace MeasureTheory
open Filter Set
open scoped ENNReal Topology

/-! ### Section 1: Finite-Interval Operators, Bradley Constants, and Truncated Weights -/

/-- Extended-nonnegative conjugate Hardy operator `(H*_b f)(t) = ∫⁻ s in (t, b), f s`
on `(0, b)`. -/
noncomputable def eConjHardyOpIoo (b : ℝ) (f : ℝ → ℝ≥0∞) (t : ℝ) : ℝ≥0∞ :=
  ∫⁻ s in Ioo t b, f s

/-- Real-valued conjugate Hardy operator `(H*_b f)(t) = ∫ s in (t, b), f s` on `(0, b)`. -/
noncomputable def conjHardyOpIoo (b : ℝ) (f : ℝ → ℝ) (t : ℝ) : ℝ :=
  ∫ s in Ioo t b, f s

/-- Extension of an inner weight `ω : ℝ → ℝ≥0∞` from `(0, b)` to `ℝ` by `⊤` outside `(0, b)`,
so that its dual power weight `ω(s)^(-1/(p - 1))` vanishes outside `(0, b)` for `1 < p`. -/
noncomputable def truncWeightIoo (b : ℝ) (ω : ℝ → ℝ≥0∞) : ℝ → ℝ≥0∞ :=
  (Ioo (0 : ℝ) b).piecewise ω (fun _ ↦ ⊤)

/-- Bradley's two-weight constant on a finite open interval `(0, b)` for the forward Hardy
operator. -/
noncomputable def hardyBradleyConstIoo (p q b : ℝ) (h ω : ℝ → ℝ≥0∞) : ℝ≥0∞ :=
  ⨆ t : Ioo (0 : ℝ) b, (∫⁻ s in Ioo (t : ℝ) b, h s) ^ (1 / q) *
    (∫⁻ s in Ioo 0 (t : ℝ), (ω s) ^ (-(1 / (p - 1)))) ^ (1 - 1 / p)

/-- Bradley's two-weight constant on a finite open interval `(0, b)` for the conjugate Hardy
operator. -/
noncomputable def conjHardyBradleyConstIoo (p q b : ℝ) (h ω : ℝ → ℝ≥0∞) : ℝ≥0∞ :=
  ⨆ t : Ioo (0 : ℝ) b, (∫⁻ s in Ioo 0 (t : ℝ), h s) ^ (1 / q) *
    (∫⁻ s in Ioo (t : ℝ) b, (ω s) ^ (-(1 / (p - 1)))) ^ (1 - 1 / p)

theorem eConjHardyOpIoo_def (b : ℝ) (f : ℝ → ℝ≥0∞) (t : ℝ) :
    eConjHardyOpIoo b f t = ∫⁻ s in Ioo t b, f s := by rfl

theorem conjHardyOpIoo_def (b : ℝ) (f : ℝ → ℝ) (t : ℝ) :
    conjHardyOpIoo b f t = ∫ s in Ioo t b, f s := by rfl

theorem truncWeightIoo_def (b : ℝ) (ω : ℝ → ℝ≥0∞) :
    truncWeightIoo b ω = (Ioo (0 : ℝ) b).piecewise ω (fun _ ↦ ⊤) := by rfl

theorem hardyBradleyConstIoo_def (p q b : ℝ) (h ω : ℝ → ℝ≥0∞) :
    hardyBradleyConstIoo p q b h ω = ⨆ t : Ioo (0 : ℝ) b,
      (∫⁻ s in Ioo (t : ℝ) b, h s) ^ (1 / q) *
        (∫⁻ s in Ioo 0 (t : ℝ), (ω s) ^ (-(1 / (p - 1)))) ^ (1 - 1 / p) := by rfl

theorem conjHardyBradleyConstIoo_def (p q b : ℝ) (h ω : ℝ → ℝ≥0∞) :
    conjHardyBradleyConstIoo p q b h ω = ⨆ t : Ioo (0 : ℝ) b,
      (∫⁻ s in Ioo 0 (t : ℝ), h s) ^ (1 / q) *
        (∫⁻ s in Ioo (t : ℝ) b, (ω s) ^ (-(1 / (p - 1)))) ^ (1 - 1 / p) := by rfl

@[simp, grind =] theorem eConjHardyOpIoo_of_ge (b : ℝ) (f : ℝ → ℝ≥0∞) {t : ℝ} (ht : b ≤ t) :
    eConjHardyOpIoo b f t = 0 := by
  simp [eConjHardyOpIoo_def, Ioo_eq_empty_of_le ht]

@[simp, grind =] theorem eConjHardyOpIoo_zero (b : ℝ) (t : ℝ) :
    eConjHardyOpIoo b 0 t = 0 := by
  simp [eConjHardyOpIoo_def]

@[simp, grind =] theorem conjHardyOpIoo_of_ge (b : ℝ) (f : ℝ → ℝ) {t : ℝ} (ht : b ≤ t) :
    conjHardyOpIoo b f t = 0 := by
  simp [conjHardyOpIoo_def, Ioo_eq_empty_of_le ht]

@[simp, grind =] theorem conjHardyOpIoo_zero (b : ℝ) (t : ℝ) :
    conjHardyOpIoo b 0 t = 0 := by
  simp [conjHardyOpIoo_def]

@[simp, grind =] theorem truncWeightIoo_of_mem {b s : ℝ} (hs : s ∈ Ioo (0 : ℝ) b)
    (ω : ℝ → ℝ≥0∞) : truncWeightIoo b ω s = ω s := by
  simp [truncWeightIoo_def, piecewise_eq_of_mem _ _ _ hs]

@[simp, grind =] theorem truncWeightIoo_of_notMem {b s : ℝ} (hs : s ∉ Ioo (0 : ℝ) b)
    (ω : ℝ → ℝ≥0∞) : truncWeightIoo b ω s = ⊤ := by
  simp [truncWeightIoo_def, piecewise_eq_of_notMem _ _ _ hs]

@[simp, grind =] theorem hardyBradleyConstIoo_of_nonpos (p q : ℝ) {b : ℝ} (hb : b ≤ 0)
    (h ω : ℝ → ℝ≥0∞) : hardyBradleyConstIoo p q b h ω = 0 := by
  have : IsEmpty (Ioo (0 : ℝ) b) := ⟨fun ⟨_, ht⟩ ↦ (ht.1.trans ht.2).not_ge hb⟩
  simp [hardyBradleyConstIoo_def]

@[simp, grind =] theorem conjHardyBradleyConstIoo_of_nonpos (p q : ℝ) {b : ℝ} (hb : b ≤ 0)
    (h ω : ℝ → ℝ≥0∞) : conjHardyBradleyConstIoo p q b h ω = 0 := by
  have : IsEmpty (Ioo (0 : ℝ) b) := ⟨fun ⟨_, ht⟩ ↦ (ht.1.trans ht.2).not_ge hb⟩
  simp [conjHardyBradleyConstIoo_def]

@[simp] theorem hardyBradleyConstIoo_zero_left {p q : ℝ} (hq : 0 < q) (b : ℝ) (ω : ℝ → ℝ≥0∞) :
    hardyBradleyConstIoo p q b 0 ω = 0 := by
  simp [hardyBradleyConstIoo_def, hq]

@[simp] theorem conjHardyBradleyConstIoo_zero_left {p q : ℝ} (hq : 0 < q) (b : ℝ)
    (ω : ℝ → ℝ≥0∞) : conjHardyBradleyConstIoo p q b 0 ω = 0 := by
  simp [conjHardyBradleyConstIoo_def, hq]

section FiniteIntervalAPI
variable {p q b : ℝ} {h ω f g : ℝ → ℝ≥0∞}

private lemma Ioo_zero_inter_Ioi_eq_Ioo {b t : ℝ} (ht : 0 ≤ t) :
    Ioo 0 b ∩ Ioi t = Ioo t b := by
  ext s; simp only [mem_inter_iff, mem_Ioo, mem_Ioi]
  exact ⟨fun ⟨⟨_, hsb⟩, hts⟩ ↦ ⟨hts, hsb⟩, fun ⟨hts, hsb⟩ ↦ ⟨⟨ht.trans_lt hts, hsb⟩, hts⟩⟩

private lemma setLIntegral_Ioi_indicator_Ioo_eq_of_ge {b t : ℝ} (hbt : b ≤ t) (g : ℝ → ℝ≥0∞) :
    ∫⁻ s in Ioi t, (Ioo 0 b).indicator g s = 0 := by
  rw [lintegral_indicator measurableSet_Ioo, Measure.restrict_restrict measurableSet_Ioo,
    show Ioo 0 b ∩ Ioi t = ∅ by
      ext s; simp only [mem_inter_iff, mem_Ioo, mem_Ioi, mem_empty_iff_false, iff_false]
      exact fun ⟨⟨_, hsb⟩, hts⟩ ↦ (hts.trans hsb).not_ge hbt,
    setLIntegral_empty]

private lemma setLIntegral_Ioi_indicator_Ioo_eq_of_nonneg {b t : ℝ} (ht0 : 0 ≤ t) (g : ℝ → ℝ≥0∞) :
    ∫⁻ s in Ioi t, (Ioo 0 b).indicator g s = ∫⁻ s in Ioo t b, g s := by
  rw [lintegral_indicator measurableSet_Ioo, Measure.restrict_restrict measurableSet_Ioo,
    Ioo_zero_inter_Ioi_eq_Ioo ht0]

/-- On `[0, ∞)`, `eConjHardyOpIoo b f` agrees with the half-line conjugate Hardy operator applied
to `(Ioo 0 b).indicator f`. -/
theorem eConjHardyOpIoo_eq_eConjHardyOp_indicator (f : ℝ → ℝ≥0∞) {t : ℝ} (ht : 0 ≤ t) :
    eConjHardyOpIoo b f t = eConjHardyOp ((Ioo 0 b).indicator f) t := by
  rw [eConjHardyOpIoo_def, eConjHardyOp_def, setLIntegral_Ioi_indicator_Ioo_eq_of_nonneg ht]

theorem eConjHardyOpIoo_mono (hfg : f ≤ g) (t : ℝ) :
    eConjHardyOpIoo b f t ≤ eConjHardyOpIoo b g t :=
  lintegral_mono hfg

theorem antitone_eConjHardyOpIoo (b : ℝ) (f : ℝ → ℝ≥0∞) : Antitone (eConjHardyOpIoo b f) :=
  fun _ _ hab ↦ lintegral_mono_set (Ioo_subset_Ioo_left hab)

theorem measurable_eConjHardyOpIoo (b : ℝ) (f : ℝ → ℝ≥0∞) : Measurable (eConjHardyOpIoo b f) :=
  (antitone_eConjHardyOpIoo b f).measurable

theorem enorm_conjHardyOpIoo_le_eConjHardyOpIoo_enorm (u : ℝ → ℝ) (t : ℝ) :
    ‖conjHardyOpIoo b u t‖ₑ ≤ eConjHardyOpIoo b (fun s ↦ ‖u s‖ₑ) t :=
  eNorm_integral_le_lintegral_eNorm u

theorem mul_le_hardyBradleyConstIoo {t : ℝ} (ht0 : 0 < t) (htb : t < b) :
    (∫⁻ s in Ioo t b, h s) ^ (1 / q) *
      (∫⁻ s in Ioo 0 t, dualPowerWeightENNReal p ω s) ^ (1 - 1 / p) ≤
      hardyBradleyConstIoo p q b h ω := by
  rw [hardyBradleyConstIoo_def, show (fun s ↦ dualPowerWeightENNReal p ω s) =
    fun s ↦ (ω s) ^ (-(1 / (p - 1))) from funext (dualPowerWeightENNReal_def p ω)]
  exact le_iSup_of_le ⟨t, ht0, htb⟩ le_rfl

theorem hardyBradleyConstIoo_le_iff {C : ℝ≥0∞} :
    hardyBradleyConstIoo p q b h ω ≤ C ↔ ∀ t : ℝ, 0 < t → t < b →
      (∫⁻ s in Ioo t b, h s) ^ (1 / q) *
        (∫⁻ s in Ioo 0 t, dualPowerWeightENNReal p ω s) ^ (1 - 1 / p) ≤ C := by
  rw [hardyBradleyConstIoo_def, iSup_le_iff, Subtype.forall]
  simp only [mem_Ioo, and_imp, dualPowerWeightENNReal_def]

theorem mul_le_conjHardyBradleyConstIoo {t : ℝ} (ht0 : 0 < t) (htb : t < b) :
    (∫⁻ s in Ioo 0 t, h s) ^ (1 / q) *
      (∫⁻ s in Ioo t b, dualPowerWeightENNReal p ω s) ^ (1 - 1 / p) ≤
      conjHardyBradleyConstIoo p q b h ω := by
  rw [conjHardyBradleyConstIoo_def, show (fun s ↦ dualPowerWeightENNReal p ω s) =
    fun s ↦ (ω s) ^ (-(1 / (p - 1))) from funext (dualPowerWeightENNReal_def p ω)]
  exact le_iSup_of_le ⟨t, ht0, htb⟩ le_rfl

theorem conjHardyBradleyConstIoo_le_iff {C : ℝ≥0∞} :
    conjHardyBradleyConstIoo p q b h ω ≤ C ↔ ∀ t : ℝ, 0 < t → t < b →
      (∫⁻ s in Ioo 0 t, h s) ^ (1 / q) *
        (∫⁻ s in Ioo t b, dualPowerWeightENNReal p ω s) ^ (1 - 1 / p) ≤ C := by
  rw [conjHardyBradleyConstIoo_def, iSup_le_iff, Subtype.forall]
  simp only [mem_Ioo, and_imp, dualPowerWeightENNReal_def]

/-- Monotonicity of `hardyBradleyConstIoo` with respect to the right endpoint `b` (`0 ≤ q`). -/
theorem hardyBradleyConstIoo_mono_right {b₁ b₂ : ℝ} (hq : 0 ≤ q) (hb : b₁ ≤ b₂)
    (h ω : ℝ → ℝ≥0∞) :
    hardyBradleyConstIoo p q b₁ h ω ≤ hardyBradleyConstIoo p q b₂ h ω := by
  rw [hardyBradleyConstIoo_le_iff]
  intro t ht0 htb₁
  refine le_trans ?_ (mul_le_hardyBradleyConstIoo ht0 (htb₁.trans_le hb))
  have hq0 : 0 ≤ 1 / q := one_div_nonneg.mpr hq
  gcongr

/-- Monotonicity of `conjHardyBradleyConstIoo` with respect to the right endpoint `b` (`1 ≤ p`). -/
theorem conjHardyBradleyConstIoo_mono_right {b₁ b₂ : ℝ} (hp : 1 ≤ p) (hb : b₁ ≤ b₂)
    (h ω : ℝ → ℝ≥0∞) :
    conjHardyBradleyConstIoo p q b₁ h ω ≤ conjHardyBradleyConstIoo p q b₂ h ω := by
  rw [conjHardyBradleyConstIoo_le_iff]
  intro t ht0 htb₁
  refine le_trans ?_ (mul_le_conjHardyBradleyConstIoo ht0 (htb₁.trans_le hb))
  have hp0 : 0 ≤ 1 - 1 / p := sub_nonneg.mpr ((div_le_one (zero_lt_one.trans_le hp)).mpr hp)
  gcongr

/-- Every finite-interval forward Bradley constant is bounded above by the half-line Bradley
constant when `0 ≤ q`. -/
theorem hardyBradleyConstIoo_le_hardyBradleyConst (hq : 0 ≤ q) (b : ℝ) (h ω : ℝ → ℝ≥0∞) :
    hardyBradleyConstIoo p q b h ω ≤ hardyBradleyConst p q h ω := by
  rw [hardyBradleyConstIoo_le_iff]
  intro t ht0 _
  refine le_trans ?_ (mul_le_hardyBradleyConst ht0)
  have hq0 : 0 ≤ 1 / q := one_div_nonneg.mpr hq
  gcongr
  exact Ioo_subset_Ioi_self

/-- Every finite-interval conjugate Bradley constant is bounded above by the half-line conjugate
Bradley constant when `1 ≤ p`. -/
theorem conjHardyBradleyConstIoo_le_conjHardyBradleyConst (hp : 1 ≤ p) (b : ℝ)
    (h ω : ℝ → ℝ≥0∞) :
    conjHardyBradleyConstIoo p q b h ω ≤ conjHardyBradleyConst p q h ω := by
  rw [conjHardyBradleyConstIoo_le_iff]
  intro t ht0 _
  refine le_trans ?_ (mul_le_conjHardyBradleyConst ht0)
  have hp0 : 0 ≤ 1 - 1 / p := sub_nonneg.mpr ((div_le_one (zero_lt_one.trans_le hp)).mpr hp)
  gcongr
  exact Ioo_subset_Ioi_self

private lemma iSup_setLIntegral_Ioo_nat_eq_Ioi (g : ℝ → ℝ≥0∞) (t : ℝ) :
    ⨆ n : ℕ, ∫⁻ s in Ioo t (t + (n : ℝ) + 1), g s = ∫⁻ s in Ioi t, g s := by
  have hmono : Monotone fun n : ℕ ↦ Ioo t (t + (n : ℝ) + 1) :=
    fun _ _ hmn ↦ Ioo_subset_Ioo_right (by gcongr)
  have hunion : ⋃ n : ℕ, Ioo t (t + (n : ℝ) + 1) = Ioi t := by
    ext s; simp only [mem_iUnion, mem_Ioo, mem_Ioi]
    refine ⟨fun ⟨_, ht, _⟩ ↦ ht, fun hs ↦ ?_⟩
    obtain ⟨n, hn⟩ := exists_nat_gt (s - t)
    exact ⟨n, hs, by linarith⟩
  rw [← hunion, setLIntegral_iUnion_of_directed g hmono.directed_le]

/-- Supremum recovery of the half-line forward Bradley constant from finite intervals `(0, b)`
for `0 < q`. -/
theorem iSup_hardyBradleyConstIoo_eq_hardyBradleyConst (hq : 0 < q) (h ω : ℝ → ℝ≥0∞) :
    ⨆ b : Ioi (0 : ℝ), hardyBradleyConstIoo p q (b : ℝ) h ω = hardyBradleyConst p q h ω := by
  refine le_antisymm (iSup_le fun b ↦ hardyBradleyConstIoo_le_hardyBradleyConst hq.le b.val h ω) ?_
  rw [hardyBradleyConst_le_iff]
  intro t ht0
  rw [← iSup_setLIntegral_Ioo_nat_eq_Ioi h t, ENNReal.iSup_rpow_of_pos (one_div_pos.mpr hq),
    ENNReal.iSup_mul]
  refine iSup_le fun n ↦ ?_
  have hb0 : 0 < t + (n : ℝ) + 1 := by positivity
  exact le_iSup_of_le ⟨t + (n : ℝ) + 1, hb0⟩ (mul_le_hardyBradleyConstIoo ht0 (by linarith))

/-- Supremum recovery of the half-line conjugate Bradley constant from finite intervals `(0, b)`
for `1 < p`. -/
theorem iSup_conjHardyBradleyConstIoo_eq_conjHardyBradleyConst (hp : 1 < p)
    (h ω : ℝ → ℝ≥0∞) :
    ⨆ b : Ioi (0 : ℝ), conjHardyBradleyConstIoo p q (b : ℝ) h ω =
      conjHardyBradleyConst p q h ω := by
  have h1p : 0 < 1 - 1 / p := sub_pos.mpr ((div_lt_one (zero_lt_one.trans hp)).mpr hp)
  refine le_antisymm
    (iSup_le fun b ↦ conjHardyBradleyConstIoo_le_conjHardyBradleyConst hp.le b.val h ω) ?_
  rw [conjHardyBradleyConst_le_iff]
  intro t ht0
  rw [← iSup_setLIntegral_Ioo_nat_eq_Ioi (dualPowerWeightENNReal p ω) t,
    ENNReal.iSup_rpow_of_pos h1p, ENNReal.mul_iSup]
  refine iSup_le fun n ↦ ?_
  have hb0 : 0 < t + (n : ℝ) + 1 := by positivity
  exact le_iSup_of_le ⟨t + (n : ℝ) + 1, hb0⟩ (mul_le_conjHardyBradleyConstIoo ht0 (by linarith))

/-- For `1 < p`, the dual power weight of `truncWeightIoo b ω` coincides everywhere with the
indicator of `dualPowerWeightENNReal p ω` on `(0, b)`. -/
theorem dualPowerWeightENNReal_truncWeightIoo (hp : 1 < p) (b : ℝ) (ω : ℝ → ℝ≥0∞) (s : ℝ) :
    dualPowerWeightENNReal p (truncWeightIoo b ω) s =
      (Ioo (0 : ℝ) b).indicator (dualPowerWeightENNReal p ω) s := by
  by_cases hs : s ∈ Ioo (0 : ℝ) b
  · simp [dualPowerWeightENNReal_def, hs]
  · simp [dualPowerWeightENNReal_def, hs, hp]

/-- Extending an a.e. measurable weight on `(0, b)` by `⊤` outside `(0, b)` produces a globally
a.e. measurable weight on `ℝ`. -/
theorem aemeasurable_truncWeightIoo (hω : AEMeasurable ω (volume.restrict (Ioo 0 b))) :
    AEMeasurable (truncWeightIoo b ω) volume := by
  let g : ℝ → ℝ≥0∞ := (Ioo (0 : ℝ) b).piecewise (hω.mk ω) (fun _ ↦ ⊤)
  have hg : Measurable g :=
    Measurable.piecewise measurableSet_Ioo hω.measurable_mk measurable_const
  refine hg.aemeasurable.congr ?_
  filter_upwards [(ae_restrict_iff' measurableSet_Ioo).mp hω.ae_eq_mk.symm] with s hs
  by_cases hm : s ∈ Ioo (0 : ℝ) b
  · simp [g, truncWeightIoo_of_mem hm, piecewise_eq_of_mem _ _ _ hm, hs hm]
  · simp [g, truncWeightIoo_of_notMem hm, piecewise_eq_of_notMem _ _ _ hm]

/-- **Truncated-weight reduction (`hardyBradleyConst`)**: for `1 < p` and `0 < q`, the half-line
Bradley constant of `((Ioo 0 b).indicator h, truncWeightIoo b ω)` equals
`hardyBradleyConstIoo p q b h ω`. -/
theorem hardyBradleyConst_indicator_truncWeightIoo (hp : 1 < p) (hq : 0 < q) (b : ℝ)
    (h ω : ℝ → ℝ≥0∞) :
    hardyBradleyConst p q ((Ioo 0 b).indicator h) (truncWeightIoo b ω) =
      hardyBradleyConstIoo p q b h ω := by
  rcases le_or_gt b 0 with hb | hb
  · rw [hardyBradleyConstIoo_of_nonpos p q hb, Ioo_eq_empty_of_le hb, indicator_empty]
    refine nonpos_iff_eq_zero.mp (hardyBradleyConst_le_iff.mpr fun t _ ↦ ?_)
    simp [hq]
  apply le_antisymm
  · rw [hardyBradleyConst_le_iff]
    intro t ht0
    rcases lt_or_ge t b with htb | hbt
    · rw [setLIntegral_Ioi_indicator_Ioo_eq_of_nonneg ht0.le,
        setLIntegral_congr_fun (f := dualPowerWeightENNReal p (truncWeightIoo b ω))
          (g := dualPowerWeightENNReal p ω) measurableSet_Ioo fun s hs ↦ by
            rw [dualPowerWeightENNReal_truncWeightIoo hp,
              indicator_of_mem (s := Ioo 0 b) ⟨hs.1, hs.2.trans htb⟩]]
      exact mul_le_hardyBradleyConstIoo ht0 htb
    · rw [setLIntegral_Ioi_indicator_Ioo_eq_of_ge hbt,
        ENNReal.zero_rpow_of_pos (one_div_pos.mpr hq), zero_mul]
      exact bot_le
  · rw [hardyBradleyConstIoo_le_iff]
    intro t ht0 htb
    refine le_trans ?_ (mul_le_hardyBradleyConst (h := (Ioo 0 b).indicator h)
      (ω := truncWeightIoo b ω) ht0)
    rw [setLIntegral_Ioi_indicator_Ioo_eq_of_nonneg ht0.le,
      setLIntegral_congr_fun (f := dualPowerWeightENNReal p ω)
        (g := dualPowerWeightENNReal p (truncWeightIoo b ω)) measurableSet_Ioo fun s hs ↦ by
          rw [dualPowerWeightENNReal_truncWeightIoo hp,
            indicator_of_mem (s := Ioo 0 b) ⟨hs.1, hs.2.trans htb⟩]]

/-- **Truncated-weight reduction (`conjHardyBradleyConst`)**: for `1 < p`, the half-line conjugate
Bradley constant of `((Ioo 0 b).indicator h, truncWeightIoo b ω)` equals
`conjHardyBradleyConstIoo p q b h ω`. -/
theorem conjHardyBradleyConst_indicator_truncWeightIoo (hp : 1 < p) (b : ℝ) (h ω : ℝ → ℝ≥0∞) :
    conjHardyBradleyConst p q ((Ioo 0 b).indicator h) (truncWeightIoo b ω) =
      conjHardyBradleyConstIoo p q b h ω := by
  have h1p : 0 < 1 - 1 / p := sub_pos.mpr ((div_lt_one (zero_lt_one.trans hp)).mpr hp)
  rcases le_or_gt b 0 with hb | hb
  · rw [conjHardyBradleyConstIoo_of_nonpos p q hb]
    refine nonpos_iff_eq_zero.mp (conjHardyBradleyConst_le_iff.mpr fun t _ ↦ ?_)
    rw [setLIntegral_congr_fun (f := dualPowerWeightENNReal p (truncWeightIoo b ω))
      (g := fun _ ↦ 0) measurableSet_Ioi fun s _ ↦ by
        rw [dualPowerWeightENNReal_truncWeightIoo hp, Ioo_eq_empty_of_le hb, indicator_empty],
      lintegral_zero, ENNReal.zero_rpow_of_pos h1p, mul_zero]
  apply le_antisymm
  · rw [conjHardyBradleyConst_le_iff]
    intro t ht0
    rw [setLIntegral_congr_fun (f := dualPowerWeightENNReal p (truncWeightIoo b ω))
      measurableSet_Ioi fun s _ ↦ dualPowerWeightENNReal_truncWeightIoo hp b ω s]
    rcases lt_or_ge t b with htb | hbt
    · rw [lintegral_indicator measurableSet_Ioo, Measure.restrict_restrict measurableSet_Ioo,
        inter_eq_right.mpr (Ioo_subset_Ioo_right htb.le),
        setLIntegral_Ioi_indicator_Ioo_eq_of_nonneg ht0.le]
      exact mul_le_conjHardyBradleyConstIoo ht0 htb
    · rw [setLIntegral_Ioi_indicator_Ioo_eq_of_ge hbt, ENNReal.zero_rpow_of_pos h1p, mul_zero]
      exact bot_le
  · rw [conjHardyBradleyConstIoo_le_iff]
    intro t ht0 htb
    refine le_trans ?_ (mul_le_conjHardyBradleyConst (h := (Ioo 0 b).indicator h)
      (ω := truncWeightIoo b ω) ht0)
    rw [lintegral_indicator measurableSet_Ioo, Measure.restrict_restrict measurableSet_Ioo,
      inter_eq_right.mpr (Ioo_subset_Ioo_right htb.le),
      setLIntegral_congr_fun (f := dualPowerWeightENNReal p (truncWeightIoo b ω))
        measurableSet_Ioi fun s _ ↦ dualPowerWeightENNReal_truncWeightIoo hp b ω s,
      setLIntegral_Ioi_indicator_Ioo_eq_of_nonneg ht0.le]

end FiniteIntervalAPI

/-! ### Section 2: Finite-Interval Bradley Characterization (`1 < p ≤ q < ∞`) -/

section FiniteIntervalBradley
variable {p q b : ℝ} {h ω f : ℝ → ℝ≥0∞}

private lemma lintegral_Ioi_indicator_rpow_mul_truncWeightIoo (hp0 : 0 < p) (b : ℝ)
    (ω f : ℝ → ℝ≥0∞) :
    ∫⁻ s in Ioi (0 : ℝ), ((Ioo 0 b).indicator f s) ^ p * truncWeightIoo b ω s =
      ∫⁻ t in Ioo 0 b, ω t * f t ^ p := by
  rw [setLIntegral_congr_fun measurableSet_Ioi
    (g := (Ioo 0 b).indicator (fun s ↦ ω s * f s ^ p)) fun s _ ↦ by
      by_cases hs : s ∈ Ioo (0 : ℝ) b
      · simp [hs, mul_comm]
      · simp [hs, ENNReal.zero_rpow_of_pos hp0],
    lintegral_indicator measurableSet_Ioo, Measure.restrict_restrict measurableSet_Ioo,
    inter_eq_left.mpr Ioo_subset_Ioi_self]

private lemma lintegral_Ioo_eHardyOp_rpow_mul_le_root (hp : 1 < p) (hpq : p ≤ q)
    (hh : AEMeasurable h (volume.restrict (Ioo 0 b)))
    (hω : AEMeasurable ω (volume.restrict (Ioo 0 b)))
    (hf : AEMeasurable f (volume.restrict (Ioo 0 b)))
    (hB : hardyBradleyConstIoo p q b h ω < ⊤)
    (hf_fin : ∫⁻ t in Ioo 0 b, ω t * f t ^ p < ⊤) :
    (∫⁻ t in Ioo 0 b, h t * (eHardyOp f t) ^ q) ^ (1 / q) ≤
      ENNReal.ofReal (p ^ (1 / q) * (p / (p - 1)) ^ (1 - 1 / p)) *
        hardyBradleyConstIoo p q b h ω *
        (∫⁻ t in Ioo 0 b, ω t * f t ^ p) ^ (1 / p) := by
  have hp0 := zero_lt_one.trans hp
  have hq0 := hp0.trans_le hpq
  let h_b := (Ioo 0 b).indicator h
  let ω_b := truncWeightIoo b ω
  let f_b := (Ioo 0 b).indicator f
  have hh_b : AEMeasurable h_b (volume.restrict (Ioi 0)) :=
    ((aemeasurable_indicator_iff measurableSet_Ioo).mpr hh).mono_measure Measure.restrict_le_self
  have hf_b : AEMeasurable f_b (volume.restrict (Ioi 0)) :=
    ((aemeasurable_indicator_iff measurableSet_Ioo).mpr hf).mono_measure Measure.restrict_le_self
  have hω_b : AEMeasurable ω_b (volume.restrict (Ioi 0)) :=
    (aemeasurable_truncWeightIoo hω).mono_measure Measure.restrict_le_self
  have hF_eq := lintegral_Ioi_indicator_rpow_mul_truncWeightIoo hp0 b ω f
  have hH_eq : ∫⁻ t in Ioi (0 : ℝ), (eHardyOp f_b t) ^ q * h_b t =
      ∫⁻ t in Ioo 0 b, h t * (eHardyOp f t) ^ q := by
    rw [setLIntegral_congr_fun measurableSet_Ioi
      (g := (Ioo 0 b).indicator (fun t ↦ h t * (eHardyOp f t) ^ q)) fun t _ ↦ by
        by_cases ht : t ∈ Ioo (0 : ℝ) b
        · have heq : eHardyOp f_b t = eHardyOp f t := by
            rw [eHardyOp_def, eHardyOp_def]
            exact setLIntegral_congr_fun measurableSet_Ioo fun s hs ↦
              indicator_of_mem (s := Ioo 0 b) ⟨hs.1, hs.2.trans ht.2⟩ f
          simp [h_b, ht, heq, mul_comm]
        · simp [h_b, ht],
      lintegral_indicator measurableSet_Ioo, Measure.restrict_restrict measurableSet_Ioo,
      inter_eq_left.mpr Ioo_subset_Ioi_self]
  have hmain := lintegral_eHardyOp_rpow_mul_le hp hpq hh_b hω_b hf_b
    (by rwa [hardyBradleyConst_indicator_truncWeightIoo hp hq0 b h ω])
    (by rwa [hF_eq])
  rwa [hH_eq, hardyBradleyConst_indicator_truncWeightIoo hp hq0 b h ω, hF_eq] at hmain

private lemma lintegral_Ioo_eConjHardyOp_rpow_mul_le_root (hp : 1 < p) (hpq : p ≤ q)
    (hh : AEMeasurable h (volume.restrict (Ioo 0 b)))
    (hω : AEMeasurable ω (volume.restrict (Ioo 0 b)))
    (hf : AEMeasurable f (volume.restrict (Ioo 0 b)))
    (hB : conjHardyBradleyConstIoo p q b h ω < ⊤)
    (hf_fin : ∫⁻ t in Ioo 0 b, ω t * f t ^ p < ⊤) :
    (∫⁻ t in Ioo 0 b, h t * (eConjHardyOpIoo b f t) ^ q) ^ (1 / q) ≤
      ENNReal.ofReal (p ^ (1 / q) * (p / (p - 1)) ^ (1 - 1 / p)) *
        conjHardyBradleyConstIoo p q b h ω *
        (∫⁻ t in Ioo 0 b, ω t * f t ^ p) ^ (1 / p) := by
  have hp0 := zero_lt_one.trans hp
  let h_b := (Ioo 0 b).indicator h
  let ω_b := truncWeightIoo b ω
  let f_b := (Ioo 0 b).indicator f
  have hh_b : AEMeasurable h_b (volume.restrict (Ioi 0)) :=
    ((aemeasurable_indicator_iff measurableSet_Ioo).mpr hh).mono_measure Measure.restrict_le_self
  have hf_b : AEMeasurable f_b (volume.restrict (Ioi 0)) :=
    ((aemeasurable_indicator_iff measurableSet_Ioo).mpr hf).mono_measure Measure.restrict_le_self
  have hω_b : AEMeasurable ω_b (volume.restrict (Ioi 0)) :=
    (aemeasurable_truncWeightIoo hω).mono_measure Measure.restrict_le_self
  have hF_eq := lintegral_Ioi_indicator_rpow_mul_truncWeightIoo hp0 b ω f
  have hH_eq : ∫⁻ t in Ioi (0 : ℝ), (eConjHardyOp f_b t) ^ q * h_b t =
      ∫⁻ t in Ioo 0 b, h t * (eConjHardyOpIoo b f t) ^ q := by
    rw [setLIntegral_congr_fun measurableSet_Ioi
      (g := (Ioo 0 b).indicator (fun t ↦ h t * (eConjHardyOpIoo b f t) ^ q)) fun t ht0 ↦ by
        by_cases ht : t ∈ Ioo (0 : ℝ) b
        · simp [h_b, f_b, ht, ← eConjHardyOpIoo_eq_eConjHardyOp_indicator f ht0.le, mul_comm]
        · simp [h_b, ht],
      lintegral_indicator measurableSet_Ioo, Measure.restrict_restrict measurableSet_Ioo,
      inter_eq_left.mpr Ioo_subset_Ioi_self]
  have hmain := lintegral_eConjHardyOp_rpow_mul_le hp hpq hh_b hω_b hf_b
    (by rwa [conjHardyBradleyConst_indicator_truncWeightIoo hp b h ω])
    (by rwa [hF_eq])
  rwa [hH_eq, conjHardyBradleyConst_indicator_truncWeightIoo hp b h ω, hF_eq] at hmain

/-- **Finite-interval Bradley Theorem, sufficiency (`eHardyOp`)** on `(0, b)` for
`1 < p ≤ q < ∞`. -/
theorem lintegral_eHardyOp_rpow_mul_le_Ioo (hp : 1 < p) (hpq : p ≤ q)
    (hh : AEMeasurable h (volume.restrict (Ioo 0 b)))
    (hω : AEMeasurable ω (volume.restrict (Ioo 0 b)))
    (hf : AEMeasurable f (volume.restrict (Ioo 0 b)))
    (hB : hardyBradleyConstIoo p q b h ω < ⊤)
    (hf_fin : ∫⁻ t in Ioo 0 b, ω t * f t ^ p < ⊤) :
    ∫⁻ t in Ioo 0 b, h t * (eHardyOp f t) ^ q ≤
      (ENNReal.ofReal (p ^ (1 / q) * (p / (p - 1)) ^ (1 - 1 / p)) *
        hardyBradleyConstIoo p q b h ω) ^ q *
        (∫⁻ t in Ioo 0 b, ω t * f t ^ p) ^ (q / p) := by
  have hp0 := zero_lt_one.trans hp
  have hq0 := hp0.trans_le hpq
  have hroot := lintegral_Ioo_eHardyOp_rpow_mul_le_root hp hpq hh hω hf hB hf_fin
  have hpow := ENNReal.rpow_le_rpow hroot hq0.le
  rwa [← ENNReal.rpow_mul, one_div_mul_cancel hq0.ne', ENNReal.rpow_one,
    ENNReal.mul_rpow_of_nonneg _ _ hq0.le, ← ENNReal.rpow_mul, one_div_mul_eq_div] at hpow

/-- **Finite-interval Bradley Theorem, sufficiency (`eConjHardyOpIoo`)** on `(0, b)` for
`1 < p ≤ q < ∞`. -/
theorem lintegral_eConjHardyOp_rpow_mul_le_Ioo (hp : 1 < p) (hpq : p ≤ q)
    (hh : AEMeasurable h (volume.restrict (Ioo 0 b)))
    (hω : AEMeasurable ω (volume.restrict (Ioo 0 b)))
    (hf : AEMeasurable f (volume.restrict (Ioo 0 b)))
    (hB : conjHardyBradleyConstIoo p q b h ω < ⊤)
    (hf_fin : ∫⁻ t in Ioo 0 b, ω t * f t ^ p < ⊤) :
    ∫⁻ t in Ioo 0 b, h t * (eConjHardyOpIoo b f t) ^ q ≤
      (ENNReal.ofReal (p ^ (1 / q) * (p / (p - 1)) ^ (1 - 1 / p)) *
        conjHardyBradleyConstIoo p q b h ω) ^ q *
        (∫⁻ t in Ioo 0 b, ω t * f t ^ p) ^ (q / p) := by
  have hp0 := zero_lt_one.trans hp
  have hq0 := hp0.trans_le hpq
  have hroot := lintegral_Ioo_eConjHardyOp_rpow_mul_le_root hp hpq hh hω hf hB hf_fin
  have hpow := ENNReal.rpow_le_rpow hroot hq0.le
  rwa [← ENNReal.rpow_mul, one_div_mul_cancel hq0.ne', ENNReal.rpow_one,
    ENNReal.mul_rpow_of_nonneg _ _ hq0.le, ← ENNReal.rpow_mul, one_div_mul_eq_div] at hpow

private lemma setLIntegral_Ioo_mul_rpow_le_Ioi_truncWeightIoo (b : ℝ) (ω f : ℝ → ℝ≥0∞) :
    ∫⁻ s in Ioo 0 b, ω s * f s ^ p ≤ ∫⁻ s in Ioi (0 : ℝ), f s ^ p * truncWeightIoo b ω s :=
  (setLIntegral_congr_fun (f := fun s ↦ ω s * f s ^ p)
    (g := fun s ↦ f s ^ p * truncWeightIoo b ω s) measurableSet_Ioo fun s hs ↦ by
      simp [hs, mul_comm]).le.trans (lintegral_mono_set Ioo_subset_Ioi_self)

/-- **Finite-interval Bradley Theorem, necessity (`eHardyOp`)**: if the weighted `(L^p(ω), L^q(h))`
Hardy inequality holds on `(0, b)` with constant `C`, then `hardyBradleyConstIoo p q b h ω ≤ C`. -/
theorem hardyBradleyConstIoo_le_of_eHardyOp_bound (hp : 1 < p) (hq : 0 < q)
    (hω : AEMeasurable ω (volume.restrict (Ioo 0 b))) {C : ℝ≥0∞}
    (hC : ∀ f : ℝ → ℝ≥0∞, Measurable f →
      (∫⁻ t in Ioo 0 b, h t * (eHardyOp f t) ^ q) ^ (1 / q) ≤
        C * (∫⁻ s in Ioo 0 b, ω s * f s ^ p) ^ (1 / p)) :
    hardyBradleyConstIoo p q b h ω ≤ C := by
  have hp0 := zero_lt_one.trans hp
  rw [← hardyBradleyConst_indicator_truncWeightIoo hp hq b h ω]
  refine hardyBradleyConst_le_of_eHardyOp_bound hp hq
    ((aemeasurable_truncWeightIoo hω).mono_measure Measure.restrict_le_self) fun f hf ↦ ?_
  rw [show ∫⁻ t in Ioi (0 : ℝ), (eHardyOp f t) ^ q * (Ioo 0 b).indicator h t =
      ∫⁻ t in Ioo 0 b, h t * (eHardyOp f t) ^ q by
    rw [setLIntegral_congr_fun measurableSet_Ioi
      (g := (Ioo 0 b).indicator (fun t ↦ h t * (eHardyOp f t) ^ q)) fun t _ ↦ by
        by_cases ht : t ∈ Ioo (0 : ℝ) b <;> simp [ht, mul_comm],
      lintegral_indicator measurableSet_Ioo, Measure.restrict_restrict measurableSet_Ioo,
      inter_eq_left.mpr Ioo_subset_Ioi_self]]
  exact (hC f hf).trans (mul_le_mul_right (ENNReal.rpow_le_rpow
    (setLIntegral_Ioo_mul_rpow_le_Ioi_truncWeightIoo b ω f) (one_div_pos.mpr hp0).le) C)

/-- **Finite-interval Bradley Theorem, necessity (`eConjHardyOpIoo`)**: if the weighted
`(L^p(ω), L^q(h))` conjugate Hardy inequality holds on `(0, b)` with constant `C`, then
`conjHardyBradleyConstIoo p q b h ω ≤ C`. -/
theorem conjHardyBradleyConstIoo_le_of_eConjHardyOp_bound (hp : 1 < p) (hq : 0 < q)
    (hω : AEMeasurable ω (volume.restrict (Ioo 0 b))) {C : ℝ≥0∞}
    (hC : ∀ f : ℝ → ℝ≥0∞, Measurable f →
      (∫⁻ t in Ioo 0 b, h t * (eConjHardyOpIoo b f t) ^ q) ^ (1 / q) ≤
        C * (∫⁻ s in Ioo 0 b, ω s * f s ^ p) ^ (1 / p)) :
    conjHardyBradleyConstIoo p q b h ω ≤ C := by
  have hp0 := zero_lt_one.trans hp
  rcases eq_or_ne C 0 with rfl | hC0
  · rw [conjHardyBradleyConstIoo_le_iff]
    intro t ht0 htb
    have h1 := hC 1 measurable_const
    rw [zero_mul, nonpos_iff_eq_zero,
      ENNReal.rpow_eq_zero_iff_of_pos (one_div_pos.mpr hq)] at h1
    have hlow : (∫⁻ s in Ioo 0 t, h s) * (ENNReal.ofReal (b - t)) ^ q ≤
        ∫⁻ r in Ioo 0 b, h r * (eConjHardyOpIoo b 1 r) ^ q := by
      rw [← lintegral_mul_const' _ _
        (ENNReal.rpow_lt_top_of_nonneg hq.le ENNReal.ofReal_ne_top).ne]
      refine (setLIntegral_mono_ae' measurableSet_Ioo (ae_of_all _ fun r hr ↦ ?_)).trans
        (lintegral_mono_set (Ioo_subset_Ioo_right htb.le))
      gcongr
      rw [eConjHardyOpIoo_def]
      simpa [Real.volume_Ioo] using ENNReal.ofReal_le_ofReal (by linarith [hr.2] : b - t ≤ b - r)
    rw [h1, nonpos_iff_eq_zero] at hlow
    have hh0 : ∫⁻ s in Ioo 0 t, h s = 0 := (mul_eq_zero.mp hlow).resolve_right
      (ENNReal.rpow_pos (ENNReal.ofReal_pos.mpr (sub_pos.mpr htb)) ENNReal.ofReal_ne_top).ne'
    rw [hh0, ENNReal.zero_rpow_of_pos (one_div_pos.mpr hq), zero_mul]
  · rw [← conjHardyBradleyConst_indicator_truncWeightIoo hp b h ω]
    refine conjHardyBradleyConst_le_of_eConjHardyOp_bound hp hq
      ((aemeasurable_truncWeightIoo hω).mono_measure Measure.restrict_le_self) fun f hf ↦ ?_
    rcases eq_or_ne (∫⁻ s in Ioi (0 : ℝ) \ Ioo 0 b, f s ^ p) 0 with hout0 | hout_pos
    · have hf_ae : ∀ᵐ s ∂volume.restrict (Ioi (0 : ℝ) \ Ioo 0 b), f s = 0 := by
        filter_upwards [(lintegral_eq_zero_iff (hf.pow_const p)).mp hout0] with s hs
        exact (ENNReal.rpow_eq_zero_iff_of_pos hp0).mp hs
      have hconj_eq : ∀ t ∈ Ioo (0 : ℝ) b, eConjHardyOp f t = eConjHardyOpIoo b f t := by
        intro t ht
        rw [eConjHardyOp_def, eConjHardyOpIoo_eq_eConjHardyOp_indicator f ht.1.le,
          eConjHardyOp_def]
        refine lintegral_congr_ae ?_
        have hsub : Ioi t \ Ioo 0 b ⊆ Ioi (0 : ℝ) \ Ioo 0 b :=
          sdiff_le_sdiff (Ioi_subset_Ioi ht.1.le) Subset.rfl
        have h1 := ae_restrict_of_ae_restrict_of_subset hsub hf_ae
        rw [ae_restrict_iff' (measurableSet_Ioi.diff measurableSet_Ioo)] at h1
        filter_upwards [ae_restrict_of_ae h1, ae_restrict_mem measurableSet_Ioi] with s hs hst
        by_cases hsb : s ∈ Ioo (0 : ℝ) b
        · simp [hsb]
        · simp [hsb, hs ⟨hst, hsb⟩]
      rw [show ∫⁻ t in Ioi (0 : ℝ), (eConjHardyOp f t) ^ q * (Ioo 0 b).indicator h t =
          ∫⁻ t in Ioo 0 b, h t * (eConjHardyOpIoo b f t) ^ q by
        rw [setLIntegral_congr_fun measurableSet_Ioi
          (g := (Ioo 0 b).indicator (fun t ↦ h t * (eConjHardyOpIoo b f t) ^ q)) fun t _ ↦ by
            by_cases ht : t ∈ Ioo (0 : ℝ) b
            · simp [ht, hconj_eq t ht, mul_comm]
            · simp [ht],
          lintegral_indicator measurableSet_Ioo, Measure.restrict_restrict measurableSet_Ioo,
          inter_eq_left.mpr Ioo_subset_Ioi_self]]
      exact (hC f hf).trans (mul_le_mul_right (ENNReal.rpow_le_rpow
        (setLIntegral_Ioo_mul_rpow_le_Ioi_truncWeightIoo b ω f) (one_div_pos.mpr hp0).le) C)
    · have htop : ∫⁻ s in Ioi (0 : ℝ), f s ^ p * truncWeightIoo b ω s = ⊤ := by
        refine top_unique <| le_trans ?_ (lintegral_mono_set (s := Ioi (0 : ℝ) \ Ioo 0 b)
          sdiff_subset)
        rw [setLIntegral_congr_fun (measurableSet_Ioi.diff measurableSet_Ioo)
          (g := fun s ↦ f s ^ p * ⊤) fun s hs ↦ by rw [truncWeightIoo_of_notMem hs.2],
          lintegral_mul_const _ (hf.pow_const p), ENNReal.mul_top hout_pos]
      rw [htop, ENNReal.top_rpow_of_pos (one_div_pos.mpr hp0), ENNReal.mul_top hC0]
      exact le_top

/-- **Finite-interval Bradley Theorem, exact characterization (`eHardyOp`)** on `(0, b)` for
`1 < p ≤ q < ∞`. -/
theorem exists_eHardyOp_bound_Ioo_iff_hardyBradleyConstIoo_lt_top (hp : 1 < p) (hpq : p ≤ q)
    (hh : AEMeasurable h (volume.restrict (Ioo 0 b)))
    (hω : AEMeasurable ω (volume.restrict (Ioo 0 b))) :
    (∃ C : ℝ≥0∞, C < ⊤ ∧ ∀ f : ℝ → ℝ≥0∞, AEMeasurable f (volume.restrict (Ioo 0 b)) →
      (∫⁻ t in Ioo 0 b, h t * (eHardyOp f t) ^ q) ^ (1 / q) ≤
        C * (∫⁻ s in Ioo 0 b, ω s * f s ^ p) ^ (1 / p)) ↔
      hardyBradleyConstIoo p q b h ω < ⊤ := by
  have hp0 := zero_lt_one.trans hp
  refine ⟨fun ⟨_, hCtop, hC⟩ ↦
      (hardyBradleyConstIoo_le_of_eHardyOp_bound hp (hp0.trans_le hpq) hω
        fun f hf ↦ hC f hf.aemeasurable).trans_lt hCtop,
    fun hB ↦ ⟨max (ENNReal.ofReal (p ^ (1 / q) * (p / (p - 1)) ^ (1 - 1 / p)) *
        hardyBradleyConstIoo p q b h ω) 1,
      max_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hB) ENNReal.one_lt_top,
      fun f hf ↦ ?_⟩⟩
  rcases eq_or_ne (∫⁻ s in Ioo 0 b, ω s * f s ^ p) ⊤ with htop | hfin
  · rw [htop, ENNReal.top_rpow_of_pos (one_div_pos.mpr hp0),
      ENNReal.mul_top (pos_iff_ne_zero.mp (lt_of_lt_of_le zero_lt_one (le_max_right _ _)))]
    exact le_top
  · exact (lintegral_Ioo_eHardyOp_rpow_mul_le_root hp hpq hh hω hf hB
      (lt_top_iff_ne_top.mpr hfin)).trans (mul_le_mul_left (le_max_left _ _) _)

/-- **Finite-interval Bradley Theorem, exact characterization (`eConjHardyOpIoo`)** on `(0, b)`
for `1 < p ≤ q < ∞`. -/
theorem exists_eConjHardyOp_bound_Ioo_iff_conjHardyBradleyConstIoo_lt_top (hp : 1 < p)
    (hpq : p ≤ q) (hh : AEMeasurable h (volume.restrict (Ioo 0 b)))
    (hω : AEMeasurable ω (volume.restrict (Ioo 0 b))) :
    (∃ C : ℝ≥0∞, C < ⊤ ∧ ∀ f : ℝ → ℝ≥0∞, AEMeasurable f (volume.restrict (Ioo 0 b)) →
      (∫⁻ t in Ioo 0 b, h t * (eConjHardyOpIoo b f t) ^ q) ^ (1 / q) ≤
        C * (∫⁻ s in Ioo 0 b, ω s * f s ^ p) ^ (1 / p)) ↔
      conjHardyBradleyConstIoo p q b h ω < ⊤ := by
  have hp0 := zero_lt_one.trans hp
  refine ⟨fun ⟨_, hCtop, hC⟩ ↦
      (conjHardyBradleyConstIoo_le_of_eConjHardyOp_bound hp (hp0.trans_le hpq) hω
        fun f hf ↦ hC f hf.aemeasurable).trans_lt hCtop,
    fun hB ↦ ⟨max (ENNReal.ofReal (p ^ (1 / q) * (p / (p - 1)) ^ (1 - 1 / p)) *
        conjHardyBradleyConstIoo p q b h ω) 1,
      max_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hB) ENNReal.one_lt_top,
      fun f hf ↦ ?_⟩⟩
  rcases eq_or_ne (∫⁻ s in Ioo 0 b, ω s * f s ^ p) ⊤ with htop | hfin
  · rw [htop, ENNReal.top_rpow_of_pos (one_div_pos.mpr hp0),
      ENNReal.mul_top (pos_iff_ne_zero.mp (lt_of_lt_of_le zero_lt_one (le_max_right _ _)))]
    exact le_top
  · exact (lintegral_Ioo_eConjHardyOp_rpow_mul_le_root hp hpq hh hω hf hB
      (lt_top_iff_ne_top.mpr hfin)).trans (mul_le_mul_left (le_max_left _ _) _)

end FiniteIntervalBradley

/-! ### Section 3: Sharp `p = q = 2` Quadratic Specializations -/

/-- Evaluation of the Bradley prefactor `2^(1/2) * (2 / (2 - 1))^(1 - 1/2) = 2` at `p = q = 2`. -/
theorem two_rpow_half_mul_two_div_sub_one_rpow_half :
    (2 : ℝ≥0∞) ^ (1 / (2 : ℝ)) * ((2 : ℝ≥0∞) / (2 - 1)) ^ (1 - 1 / (2 : ℝ)) = 2 := by
  have hsub : (2 : ℝ≥0∞) - 1 = 1 := by
    rw [show (2 : ℝ≥0∞) = 1 + 1 by norm_num, ENNReal.add_sub_cancel_right ENNReal.one_ne_top]
  rw [hsub, div_one, show (1 - 1 / (2 : ℝ)) = 1 / (2 : ℝ) by norm_num,
    ← ENNReal.rpow_add _ _ two_ne_zero ENNReal.ofNat_ne_top,
    show (1 / (2 : ℝ)) + 1 / (2 : ℝ) = 1 by norm_num, ENNReal.rpow_one]

private lemma ofReal_bradley_prefactor_two_two :
    ENNReal.ofReal ((2 : ℝ) ^ (1 / (2 : ℝ)) * ((2 : ℝ) / (2 - 1)) ^ (1 - 1 / (2 : ℝ))) = 2 := by
  rw [show (2 : ℝ) / (2 - 1) = 2 by norm_num,
    show (1 - 1 / (2 : ℝ)) = 1 / (2 : ℝ) by norm_num,
    ← Real.rpow_add two_pos, show (1 / (2 : ℝ)) + 1 / (2 : ℝ) = 1 by norm_num, Real.rpow_one,
    ENNReal.ofReal_ofNat]

section QuadraticBradley
variable {b : ℝ} {h ω f : ℝ → ℝ≥0∞}

/-- **Quadratic half-line Bradley inequality (`p = q = 2`, `eHardyOp`)** with sharp factor `4`. -/
theorem lintegral_eHardyOp_sq_mul_le
    (hh : AEMeasurable h (volume.restrict (Ioi 0)))
    (hω : AEMeasurable ω (volume.restrict (Ioi 0)))
    (hf : AEMeasurable f (volume.restrict (Ioi 0)))
    (hB : hardyBradleyConst 2 2 h ω < ⊤)
    (hf_fin : ∫⁻ t in Ioi (0 : ℝ), ω t * f t ^ 2 < ⊤) :
    ∫⁻ t in Ioi (0 : ℝ), h t * eHardyOp f t ^ 2 ≤
      4 * hardyBradleyConst 2 2 h ω ^ 2 * ∫⁻ t in Ioi (0 : ℝ), ω t * f t ^ 2 := by
  have hF : ∫⁻ s in Ioi (0 : ℝ), f s ^ (2 : ℝ) * ω s = ∫⁻ t in Ioi (0 : ℝ), ω t * f t ^ 2 :=
    lintegral_congr fun s ↦ by rw [ENNReal.rpow_two, mul_comm]
  have hH : ∫⁻ t in Ioi (0 : ℝ), (eHardyOp f t) ^ (2 : ℝ) * h t =
      ∫⁻ t in Ioi (0 : ℝ), h t * eHardyOp f t ^ 2 :=
    lintegral_congr fun t ↦ by rw [ENNReal.rpow_two, mul_comm]
  have hroot := lintegral_eHardyOp_rpow_mul_le one_lt_two le_rfl hh hω hf hB (hF.symm ▸ hf_fin)
  rw [hH, hF, ofReal_bradley_prefactor_two_two] at hroot
  have hpow := ENNReal.rpow_le_rpow hroot zero_le_two
  rwa [← ENNReal.rpow_mul, show (1 / (2 : ℝ)) * 2 = 1 by norm_num, ENNReal.rpow_one,
    ENNReal.mul_rpow_of_nonneg _ _ zero_le_two, ENNReal.mul_rpow_of_nonneg _ _ zero_le_two,
    ← ENNReal.rpow_mul, show (1 / (2 : ℝ)) * 2 = 1 by norm_num, ENNReal.rpow_one,
    ENNReal.rpow_two, ENNReal.rpow_two, show (2 : ℝ≥0∞) ^ 2 = 4 by norm_num] at hpow

private lemma sq_le_of_le_rpow_half {B M : ℝ≥0∞} (hle : B ≤ M ^ (1 / (2 : ℝ))) : B ^ 2 ≤ M := by
  have hsq := ENNReal.rpow_le_rpow hle zero_le_two
  rwa [ENNReal.rpow_two, ← ENNReal.rpow_mul, show (1 / (2 : ℝ)) * 2 = 1 by norm_num,
    ENNReal.rpow_one] at hsq

/-- **Quadratic half-line Bradley necessity (`p = q = 2`, `eHardyOp`)**: if the squared Hardy
inequality holds with constant `M`, then `hardyBradleyConst 2 2 h ω ^ 2 ≤ M`. -/
theorem hardyBradleyConst_two_sq_le_of_eHardyOp_sq_bound
    (hω : AEMeasurable ω (volume.restrict (Ioi 0))) {M : ℝ≥0∞}
    (hM : ∀ f : ℝ → ℝ≥0∞, AEMeasurable f (volume.restrict (Ioi 0)) →
      ∫⁻ t in Ioi (0 : ℝ), h t * eHardyOp f t ^ 2 ≤
        M * ∫⁻ t in Ioi (0 : ℝ), ω t * f t ^ 2) :
    hardyBradleyConst 2 2 h ω ^ 2 ≤ M := by
  refine sq_le_of_le_rpow_half
    (hardyBradleyConst_le_of_eHardyOp_bound one_lt_two two_pos hω fun f hf ↦ ?_)
  simpa only [ENNReal.rpow_two, mul_comm (h _), mul_comm (ω _),
    ENNReal.mul_rpow_of_nonneg _ _ (by positivity : (0 : ℝ) ≤ 1 / 2)] using
    ENNReal.rpow_le_rpow (hM f hf.aemeasurable) (by positivity : (0 : ℝ) ≤ 1 / 2)

/-- **Quadratic half-line conjugate Bradley inequality (`p = q = 2`, `eConjHardyOp`)** with sharp
factor `4`. -/
theorem lintegral_eConjHardyOp_sq_mul_le
    (hh : AEMeasurable h (volume.restrict (Ioi 0)))
    (hω : AEMeasurable ω (volume.restrict (Ioi 0)))
    (hf : AEMeasurable f (volume.restrict (Ioi 0)))
    (hB : conjHardyBradleyConst 2 2 h ω < ⊤)
    (hf_fin : ∫⁻ t in Ioi (0 : ℝ), ω t * f t ^ 2 < ⊤) :
    ∫⁻ t in Ioi (0 : ℝ), h t * eConjHardyOp f t ^ 2 ≤
      4 * conjHardyBradleyConst 2 2 h ω ^ 2 * ∫⁻ t in Ioi (0 : ℝ), ω t * f t ^ 2 := by
  have hF : ∫⁻ s in Ioi (0 : ℝ), f s ^ (2 : ℝ) * ω s = ∫⁻ t in Ioi (0 : ℝ), ω t * f t ^ 2 :=
    lintegral_congr fun s ↦ by rw [ENNReal.rpow_two, mul_comm]
  have hH : ∫⁻ t in Ioi (0 : ℝ), (eConjHardyOp f t) ^ (2 : ℝ) * h t =
      ∫⁻ t in Ioi (0 : ℝ), h t * eConjHardyOp f t ^ 2 :=
    lintegral_congr fun t ↦ by rw [ENNReal.rpow_two, mul_comm]
  have hroot := lintegral_eConjHardyOp_rpow_mul_le one_lt_two le_rfl hh hω hf hB (hF.symm ▸ hf_fin)
  rw [hH, hF, ofReal_bradley_prefactor_two_two] at hroot
  have hpow := ENNReal.rpow_le_rpow hroot zero_le_two
  rwa [← ENNReal.rpow_mul, show (1 / (2 : ℝ)) * 2 = 1 by norm_num, ENNReal.rpow_one,
    ENNReal.mul_rpow_of_nonneg _ _ zero_le_two, ENNReal.mul_rpow_of_nonneg _ _ zero_le_two,
    ← ENNReal.rpow_mul, show (1 / (2 : ℝ)) * 2 = 1 by norm_num, ENNReal.rpow_one,
    ENNReal.rpow_two, ENNReal.rpow_two, show (2 : ℝ≥0∞) ^ 2 = 4 by norm_num] at hpow

/-- **Quadratic half-line conjugate Bradley necessity (`p = q = 2`, `eConjHardyOp`)**. -/
theorem conjHardyBradleyConst_two_sq_le_of_eConjHardyOp_sq_bound
    (hω : AEMeasurable ω (volume.restrict (Ioi 0))) {M : ℝ≥0∞}
    (hM : ∀ f : ℝ → ℝ≥0∞, AEMeasurable f (volume.restrict (Ioi 0)) →
      ∫⁻ t in Ioi (0 : ℝ), h t * eConjHardyOp f t ^ 2 ≤
        M * ∫⁻ t in Ioi (0 : ℝ), ω t * f t ^ 2) :
    conjHardyBradleyConst 2 2 h ω ^ 2 ≤ M := by
  refine sq_le_of_le_rpow_half
    (conjHardyBradleyConst_le_of_eConjHardyOp_bound one_lt_two two_pos hω fun f hf ↦ ?_)
  simpa only [ENNReal.rpow_two, mul_comm (h _), mul_comm (ω _),
    ENNReal.mul_rpow_of_nonneg _ _ (by positivity : (0 : ℝ) ≤ 1 / 2)] using
    ENNReal.rpow_le_rpow (hM f hf.aemeasurable) (by positivity : (0 : ℝ) ≤ 1 / 2)

/-- **Quadratic finite-interval Bradley inequality (`p = q = 2`, `eHardyOp`)** on `(0, b)` with
sharp factor `4`. -/
theorem lintegral_eHardyOp_sq_mul_le_Ioo
    (hh : AEMeasurable h (volume.restrict (Ioo 0 b)))
    (hω : AEMeasurable ω (volume.restrict (Ioo 0 b)))
    (hf : AEMeasurable f (volume.restrict (Ioo 0 b)))
    (hB : hardyBradleyConstIoo 2 2 b h ω < ⊤)
    (hf_fin : ∫⁻ t in Ioo 0 b, ω t * f t ^ 2 < ⊤) :
    ∫⁻ t in Ioo 0 b, h t * eHardyOp f t ^ 2 ≤
      4 * hardyBradleyConstIoo 2 2 b h ω ^ 2 * ∫⁻ t in Ioo 0 b, ω t * f t ^ 2 := by
  have hF : ∫⁻ t in Ioo 0 b, ω t * f t ^ (2 : ℝ) = ∫⁻ t in Ioo 0 b, ω t * f t ^ 2 :=
    lintegral_congr fun s ↦ by rw [ENNReal.rpow_two]
  have hH : ∫⁻ t in Ioo 0 b, h t * (eHardyOp f t) ^ (2 : ℝ) =
      ∫⁻ t in Ioo 0 b, h t * eHardyOp f t ^ 2 :=
    lintegral_congr fun t ↦ by rw [ENNReal.rpow_two]
  have h1 := lintegral_eHardyOp_rpow_mul_le_Ioo one_lt_two le_rfl hh hω hf hB (hF.symm ▸ hf_fin)
  rwa [hH, hF, ofReal_bradley_prefactor_two_two, show (2 : ℝ) / 2 = 1 by norm_num,
    ENNReal.rpow_one, ENNReal.rpow_two, mul_pow, show (2 : ℝ≥0∞) ^ 2 = 4 by norm_num] at h1

/-- **Quadratic finite-interval Bradley necessity (`p = q = 2`, `eHardyOp`)** on `(0, b)`. -/
theorem hardyBradleyConstIoo_two_sq_le_of_eHardyOp_sq_bound
    (hω : AEMeasurable ω (volume.restrict (Ioo 0 b))) {M : ℝ≥0∞}
    (hM : ∀ f : ℝ → ℝ≥0∞, AEMeasurable f (volume.restrict (Ioo 0 b)) →
      ∫⁻ t in Ioo 0 b, h t * eHardyOp f t ^ 2 ≤
        M * ∫⁻ t in Ioo 0 b, ω t * f t ^ 2) :
    hardyBradleyConstIoo 2 2 b h ω ^ 2 ≤ M := by
  refine sq_le_of_le_rpow_half
    (hardyBradleyConstIoo_le_of_eHardyOp_bound one_lt_two two_pos hω fun f hf ↦ ?_)
  simpa only [ENNReal.rpow_two,
    ENNReal.mul_rpow_of_nonneg _ _ (by positivity : (0 : ℝ) ≤ 1 / 2)] using
    ENNReal.rpow_le_rpow (hM f hf.aemeasurable) (by positivity : (0 : ℝ) ≤ 1 / 2)

/-- **Quadratic finite-interval conjugate Bradley inequality (`p = q = 2`, `eConjHardyOpIoo`)** on
`(0, b)` with sharp factor `4`. -/
theorem lintegral_eConjHardyOp_sq_mul_le_Ioo
    (hh : AEMeasurable h (volume.restrict (Ioo 0 b)))
    (hω : AEMeasurable ω (volume.restrict (Ioo 0 b)))
    (hf : AEMeasurable f (volume.restrict (Ioo 0 b)))
    (hB : conjHardyBradleyConstIoo 2 2 b h ω < ⊤)
    (hf_fin : ∫⁻ t in Ioo 0 b, ω t * f t ^ 2 < ⊤) :
    ∫⁻ t in Ioo 0 b, h t * eConjHardyOpIoo b f t ^ 2 ≤
      4 * conjHardyBradleyConstIoo 2 2 b h ω ^ 2 * ∫⁻ t in Ioo 0 b, ω t * f t ^ 2 := by
  have hF : ∫⁻ t in Ioo 0 b, ω t * f t ^ (2 : ℝ) = ∫⁻ t in Ioo 0 b, ω t * f t ^ 2 :=
    lintegral_congr fun s ↦ by rw [ENNReal.rpow_two]
  have hH : ∫⁻ t in Ioo 0 b, h t * (eConjHardyOpIoo b f t) ^ (2 : ℝ) =
      ∫⁻ t in Ioo 0 b, h t * eConjHardyOpIoo b f t ^ 2 :=
    lintegral_congr fun t ↦ by rw [ENNReal.rpow_two]
  have h1 := lintegral_eConjHardyOp_rpow_mul_le_Ioo one_lt_two le_rfl hh hω hf hB
    (hF.symm ▸ hf_fin)
  rwa [hH, hF, ofReal_bradley_prefactor_two_two, show (2 : ℝ) / 2 = 1 by norm_num,
    ENNReal.rpow_one, ENNReal.rpow_two, mul_pow, show (2 : ℝ≥0∞) ^ 2 = 4 by norm_num] at h1

/-- **Quadratic finite-interval conjugate Bradley necessity (`p = q = 2`, `eConjHardyOpIoo`)** on
`(0, b)`. -/
theorem conjHardyBradleyConstIoo_two_sq_le_of_eConjHardyOp_sq_bound
    (hω : AEMeasurable ω (volume.restrict (Ioo 0 b))) {M : ℝ≥0∞}
    (hM : ∀ f : ℝ → ℝ≥0∞, AEMeasurable f (volume.restrict (Ioo 0 b)) →
      ∫⁻ t in Ioo 0 b, h t * eConjHardyOpIoo b f t ^ 2 ≤
        M * ∫⁻ t in Ioo 0 b, ω t * f t ^ 2) :
    conjHardyBradleyConstIoo 2 2 b h ω ^ 2 ≤ M := by
  refine sq_le_of_le_rpow_half
    (conjHardyBradleyConstIoo_le_of_eConjHardyOp_bound one_lt_two two_pos hω fun f hf ↦ ?_)
  simpa only [ENNReal.rpow_two,
    ENNReal.mul_rpow_of_nonneg _ _ (by positivity : (0 : ℝ) ≤ 1 / 2)] using
    ENNReal.rpow_le_rpow (hM f hf.aemeasurable) (by positivity : (0 : ℝ) ≤ 1 / 2)

end QuadraticBradley

/-! ### Section 4: First-Order `C¹` Derivative Hardy Inequalities and Smooth-Test Necessity -/

section ContDiffHardy

private lemma continuousOn_deriv_Ioi_of_contDiffOn_Ici {f : ℝ → ℝ}
    (hf : ContDiffOn ℝ 1 f (Ici 0)) : ContinuousOn (deriv f) (Ioi 0) :=
  ((hf.continuousOn_derivWithin (uniqueDiffOn_Ici 0) le_rfl).mono Ioi_subset_Ici_self).congr
    fun _ hs ↦ (derivWithin_of_mem_nhds (Ici_mem_nhds hs)).symm

private lemma continuousOn_deriv_Ioo_of_contDiffOn_Icc {b : ℝ} (hb : 0 < b) {f : ℝ → ℝ}
    (hf : ContDiffOn ℝ 1 f (Icc 0 b)) : ContinuousOn (deriv f) (Ioo 0 b) :=
  ((hf.continuousOn_derivWithin (uniqueDiffOn_Icc hb) le_rfl).mono Ioo_subset_Icc_self).congr
    fun _ hs ↦ (derivWithin_of_mem_nhds (Icc_mem_nhds hs.1 hs.2)).symm

private lemma eq_hardyOp_deriv_of_contDiffOn_aux {S : Set ℝ} (hU : UniqueDiffOn ℝ S)
    {f : ℝ → ℝ} (hf : ContDiffOn ℝ 1 f S) (hf0 : f 0 = 0) {t : ℝ} (ht : 0 ≤ t)
    (hIcc : Icc 0 t ⊆ S) (hnhds : ∀ s ∈ Ioo 0 t, S ∈ 𝓝 s) :
    f t = hardyOp (deriv f) t := by
  rcases eq_or_lt_of_le ht with rfl | _
  · simp [hf0]
  have hd_cont : ContinuousOn (derivWithin f S) (Icc 0 t) :=
    (hf.continuousOn_derivWithin hU le_rfl).mono hIcc
  have hint_Ioc : IntegrableOn (deriv f) (Ioc 0 t) := by
    rw [← integrableOn_congr_set_ae Ioo_ae_eq_Ioc]
    exact (hd_cont.integrableOn_Icc.mono_set Ioo_subset_Icc_self).congr_fun
      (fun s hs ↦ derivWithin_of_mem_nhds (hnhds s hs)) measurableSet_Ioo
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht
    (hf.continuousOn.mono hIcc)
    (fun s hs ↦ ((hf.contDiffAt (hnhds s hs)).differentiableAt one_ne_zero).hasDerivAt)
    ((intervalIntegrable_iff_integrableOn_Ioc_of_le ht).mpr hint_Ioc)
  rw [hf0, sub_zero, intervalIntegral.integral_of_le ht, integral_Ioc_eq_integral_Ioo,
    ← hardyOp_def] at hftc
  exact hftc.symm

/-- Fundamental-theorem-of-calculus identity `f t = hardyOp (deriv f) t` for `f ∈ C¹([0, ∞))`
with `f 0 = 0` and `0 ≤ t`. -/
theorem eq_hardyOp_deriv_of_contDiffOn_Ici {f : ℝ → ℝ} (hf : ContDiffOn ℝ 1 f (Ici 0))
    (hf0 : f 0 = 0) {t : ℝ} (ht : 0 ≤ t) :
    f t = hardyOp (deriv f) t :=
  eq_hardyOp_deriv_of_contDiffOn_aux (uniqueDiffOn_Ici 0) hf hf0 ht Icc_subset_Ici_self
    fun _ hs ↦ Ici_mem_nhds hs.1

/-- Pointwise extended-norm bound `‖f t‖ₑ ≤ eHardyOp (fun s ↦ ‖deriv f s‖ₑ) t` for
`f ∈ C¹([0, ∞))` with `f 0 = 0` and `0 ≤ t`. -/
theorem enorm_le_eHardyOp_enorm_deriv_of_contDiffOn_Ici {f : ℝ → ℝ}
    (hf : ContDiffOn ℝ 1 f (Ici 0)) (hf0 : f 0 = 0) {t : ℝ} (ht : 0 ≤ t) :
    ‖f t‖ₑ ≤ eHardyOp (fun s ↦ ‖deriv f s‖ₑ) t := by
  rw [eq_hardyOp_deriv_of_contDiffOn_Ici hf hf0 ht]
  exact enorm_hardyOp_le_eHardyOp_enorm (deriv f) t

/-- **First-order `C¹` derivative Hardy inequality on `(0, ∞)` (`lintegral` form)** with sharp
factor `4`. -/
theorem lintegral_enorm_sq_mul_le_of_contDiffOn_Ici {h ω : ℝ → ℝ≥0∞} {f : ℝ → ℝ}
    (hf : ContDiffOn ℝ 1 f (Ici 0)) (hf0 : f 0 = 0)
    (hh : AEMeasurable h (volume.restrict (Ioi 0)))
    (hω : AEMeasurable ω (volume.restrict (Ioi 0)))
    (hB : hardyBradleyConst 2 2 h ω < ⊤)
    (hf_fin : ∫⁻ t in Ioi (0 : ℝ), ω t * ‖deriv f t‖ₑ ^ 2 < ⊤) :
    ∫⁻ t in Ioi (0 : ℝ), h t * ‖f t‖ₑ ^ 2 ≤
      4 * hardyBradleyConst 2 2 h ω ^ 2 * ∫⁻ t in Ioi (0 : ℝ), ω t * ‖deriv f t‖ₑ ^ 2 := by
  refine le_trans ?_ (lintegral_eHardyOp_sq_mul_le hh hω
    ((continuousOn_deriv_Ioi_of_contDiffOn_Ici hf).aemeasurable measurableSet_Ioi).eNorm hB hf_fin)
  refine setLIntegral_mono_ae' measurableSet_Ioi (ae_of_all _ fun t ht ↦ ?_)
  gcongr
  exact enorm_le_eHardyOp_enorm_deriv_of_contDiffOn_Ici hf hf0 ht.le

private lemma lintegral_ofReal_mul_enorm_sq_eq {s : Set ℝ}
    {v g : ℝ → ℝ} (hv0 : ∀ᵐ t ∂volume.restrict s, 0 ≤ v t)
    (hint : IntegrableOn (fun t ↦ v t * (g t) ^ 2) s) :
    ∫⁻ t in s, ENNReal.ofReal (v t) * ‖g t‖ₑ ^ 2 =
      ENNReal.ofReal (∫ t in s, v t * (g t) ^ 2) := by
  rw [ofReal_integral_eq_lintegral_ofReal hint (hv0.mono fun _ ht ↦ mul_nonneg ht (sq_nonneg _))]
  exact lintegral_congr_ae (hv0.mono fun t ht ↦ by
    dsimp only
    rw [ENNReal.ofReal_mul ht, Real.eNorm_eq_ofReal_abs, ← ENNReal.ofReal_pow (abs_nonneg _),
      sq_abs])

private lemma integrableOn_mul_sq_of_lintegral_le {s : Set ℝ} (hs : MeasurableSet s)
    {u v f g : ℝ → ℝ} {B : ℝ≥0∞}
    (hu : AEMeasurable u (volume.restrict s)) (hu0 : ∀ᵐ t ∂volume.restrict s, 0 ≤ u t)
    (hv0 : ∀ᵐ t ∂volume.restrict s, 0 ≤ v t)
    (hf : AEMeasurable f (volume.restrict s))
    (hfin : IntegrableOn (fun t ↦ v t * (g t) ^ 2) s) (hB : B < ⊤)
    (hmain : ∫⁻ t in s, ENNReal.ofReal (u t) * ‖f t‖ₑ ^ 2 ≤
      4 * B ^ 2 * ∫⁻ t in s, ENNReal.ofReal (v t) * ‖g t‖ₑ ^ 2) :
    IntegrableOn (fun t ↦ u t * (f t) ^ 2) s ∧
      ∫ t in s, u t * (f t) ^ 2 ≤ 4 * B.toReal ^ 2 * ∫ t in s, v t * (g t) ^ 2 := by
  have hRHS_eq := lintegral_ofReal_mul_enorm_sq_eq hv0 hfin
  have hint : IntegrableOn (fun t ↦ u t * (f t) ^ 2) s := by
    refine ⟨(hu.mul (hf.pow_const 2)).aestronglyMeasurable, ?_⟩
    rw [HasFiniteIntegral, show ∫⁻ t in s, ‖u t * (f t) ^ 2‖ₑ =
        ∫⁻ t in s, ENNReal.ofReal (u t) * ‖f t‖ₑ ^ 2 from
      lintegral_congr_ae (hu0.mono fun t ht ↦ by
        dsimp only
        rw [Real.eNorm_eq_ofReal (mul_nonneg ht (sq_nonneg _)), ENNReal.ofReal_mul ht,
          Real.eNorm_eq_ofReal_abs, ← ENNReal.ofReal_pow (abs_nonneg _), sq_abs])]
    refine hmain.trans_lt ?_
    rw [hRHS_eq]
    exact ENNReal.mul_lt_top (ENNReal.mul_lt_top (by norm_num) (ENNReal.pow_lt_top hB))
      ENNReal.ofReal_lt_top
  refine ⟨hint, ?_⟩
  have hLHS_eq := lintegral_ofReal_mul_enorm_sq_eq hu0 hint
  have hV_nn : 0 ≤ ∫ t in s, v t * (g t) ^ 2 :=
    setIntegral_nonneg_ae hs ((ae_restrict_iff' hs).mp (hv0.mono fun _ ht ↦
      mul_nonneg ht (sq_nonneg _)))
  rw [hLHS_eq, hRHS_eq, ← ENNReal.ofReal_toReal hB.ne, ← ENNReal.ofReal_pow ENNReal.toReal_nonneg,
    show (4 : ℝ≥0∞) = ENNReal.ofReal 4 by norm_num,
    ← ENNReal.ofReal_mul (by positivity : (0 : ℝ) ≤ 4),
    ← ENNReal.ofReal_mul (by positivity : (0 : ℝ) ≤ 4 * B.toReal ^ 2)] at hmain
  exact (ENNReal.ofReal_le_ofReal_iff (mul_nonneg (by positivity) hV_nn)).mp hmain

/-- Integrability of `t ↦ u t * (f t) ^ 2` on `(0, ∞)` under the first-order `C¹` Bradley
hypotheses. -/
theorem integrableOn_mul_sq_of_contDiffOn_Ici {u v f : ℝ → ℝ}
    (hf : ContDiffOn ℝ 1 f (Ici 0)) (hf0 : f 0 = 0)
    (hu : AEMeasurable u (volume.restrict (Ioi 0))) (hu0 : ∀ᵐ t ∂volume.restrict (Ioi 0), 0 ≤ u t)
    (hv : AEMeasurable v (volume.restrict (Ioi 0))) (hv0 : ∀ᵐ t ∂volume.restrict (Ioi 0), 0 ≤ v t)
    (hfin : IntegrableOn (fun t ↦ v t * (deriv f t) ^ 2) (Ioi 0))
    (hB : hardyBradleyConst 2 2 (ENNReal.ofReal ∘ u) (ENNReal.ofReal ∘ v) < ⊤) :
    IntegrableOn (fun t ↦ u t * (f t) ^ 2) (Ioi 0) :=
  (integrableOn_mul_sq_of_lintegral_le measurableSet_Ioi hu hu0 hv0
    ((hf.continuousOn.mono Ioi_subset_Ici_self).aemeasurable measurableSet_Ioi) hfin hB
    (lintegral_enorm_sq_mul_le_of_contDiffOn_Ici hf hf0 hu.ennreal_ofReal hv.ennreal_ofReal hB
      ((lintegral_ofReal_mul_enorm_sq_eq hv0 hfin).symm ▸ ENNReal.ofReal_lt_top))).1

/-- **Real Bochner first-order `C¹` derivative Hardy inequality on `(0, ∞)`** with sharp factor
`4`. -/
theorem integral_mul_sq_le_of_contDiffOn_Ici {u v f : ℝ → ℝ}
    (hf : ContDiffOn ℝ 1 f (Ici 0)) (hf0 : f 0 = 0)
    (hu : AEMeasurable u (volume.restrict (Ioi 0))) (hu0 : ∀ᵐ t ∂volume.restrict (Ioi 0), 0 ≤ u t)
    (hv : AEMeasurable v (volume.restrict (Ioi 0))) (hv0 : ∀ᵐ t ∂volume.restrict (Ioi 0), 0 ≤ v t)
    (hfin : IntegrableOn (fun t ↦ v t * (deriv f t) ^ 2) (Ioi 0))
    (hB : hardyBradleyConst 2 2 (ENNReal.ofReal ∘ u) (ENNReal.ofReal ∘ v) < ⊤) :
    ∫ t in Ioi (0 : ℝ), u t * (f t) ^ 2 ≤
      4 * (hardyBradleyConst 2 2 (ENNReal.ofReal ∘ u) (ENNReal.ofReal ∘ v)).toReal ^ 2 *
        ∫ t in Ioi (0 : ℝ), v t * (deriv f t) ^ 2 :=
  (integrableOn_mul_sq_of_lintegral_le measurableSet_Ioi hu hu0 hv0
    ((hf.continuousOn.mono Ioi_subset_Ici_self).aemeasurable measurableSet_Ioi) hfin hB
    (lintegral_enorm_sq_mul_le_of_contDiffOn_Ici hf hf0 hu.ennreal_ofReal hv.ennreal_ofReal hB
      ((lintegral_ofReal_mul_enorm_sq_eq hv0 hfin).symm ▸ ENNReal.ofReal_lt_top))).2

/-- Fundamental-theorem-of-calculus identity `f t = hardyOp (deriv f) t` for `f ∈ C¹([0, b])`
(`0 < b`) with `f 0 = 0` and `t ∈ [0, b]`. -/
theorem eq_hardyOp_deriv_of_contDiffOn_Icc {b : ℝ} (hb : 0 < b) {f : ℝ → ℝ}
    (hf : ContDiffOn ℝ 1 f (Icc 0 b)) (hf0 : f 0 = 0) {t : ℝ} (ht : t ∈ Icc 0 b) :
    f t = hardyOp (deriv f) t :=
  eq_hardyOp_deriv_of_contDiffOn_aux (uniqueDiffOn_Icc hb) hf hf0 ht.1
    (Icc_subset_Icc_right ht.2) fun _ hs ↦ Icc_mem_nhds hs.1 (hs.2.trans_le ht.2)

/-- Fundamental-theorem-of-calculus identity `f t = hardyOp (derivWithin f (Icc 0 b)) t` for
`f ∈ C¹([0, b])` (`0 < b`) with `f 0 = 0` and `t ∈ [0, b]`. -/
theorem eq_hardyOp_derivWithin_of_contDiffOn_Icc {b : ℝ} (hb : 0 < b) {f : ℝ → ℝ}
    (hf : ContDiffOn ℝ 1 f (Icc 0 b)) (hf0 : f 0 = 0) {t : ℝ} (ht : t ∈ Icc 0 b) :
    f t = hardyOp (derivWithin f (Icc 0 b)) t := by
  rw [eq_hardyOp_deriv_of_contDiffOn_Icc hb hf hf0 ht, hardyOp_def, hardyOp_def]
  exact setIntegral_congr_fun measurableSet_Ioo fun s hs ↦
    (derivWithin_of_mem_nhds (Icc_mem_nhds hs.1 (hs.2.trans_le ht.2))).symm

/-- Pointwise extended-norm bound `‖f t‖ₑ ≤ eHardyOp (fun s ↦ ‖deriv f s‖ₑ) t` on `[0, b]`
(`0 < b`) for `f ∈ C¹([0, b])` with `f 0 = 0`. -/
theorem enorm_le_eHardyOp_enorm_deriv_of_contDiffOn_Icc {b : ℝ} (hb : 0 < b) {f : ℝ → ℝ}
    (hf : ContDiffOn ℝ 1 f (Icc 0 b)) (hf0 : f 0 = 0) {t : ℝ} (ht : t ∈ Icc 0 b) :
    ‖f t‖ₑ ≤ eHardyOp (fun s ↦ ‖deriv f s‖ₑ) t := by
  rw [eq_hardyOp_deriv_of_contDiffOn_Icc hb hf hf0 ht]
  exact enorm_hardyOp_le_eHardyOp_enorm (deriv f) t

/-- Pointwise extended-norm bound
`‖f t‖ₑ ≤ eHardyOp (fun s ↦ ‖derivWithin f (Icc 0 b) s‖ₑ) t` on `[0, b]` (`0 < b`) for
`f ∈ C¹([0, b])` with `f 0 = 0`. -/
theorem enorm_le_eHardyOp_enorm_derivWithin_of_contDiffOn_Icc {b : ℝ} (hb : 0 < b) {f : ℝ → ℝ}
    (hf : ContDiffOn ℝ 1 f (Icc 0 b)) (hf0 : f 0 = 0) {t : ℝ} (ht : t ∈ Icc 0 b) :
    ‖f t‖ₑ ≤ eHardyOp (fun s ↦ ‖derivWithin f (Icc 0 b) s‖ₑ) t := by
  rw [eq_hardyOp_derivWithin_of_contDiffOn_Icc hb hf hf0 ht]
  exact enorm_hardyOp_le_eHardyOp_enorm (derivWithin f (Icc 0 b)) t

/-- **First-order `C¹` derivative Hardy inequality on `(0, b)` (`lintegral` form, `deriv`)**
with sharp factor `4`. -/
theorem lintegral_enorm_sq_mul_le_of_contDiffOn_Icc {b : ℝ} (hb : 0 < b) {h ω : ℝ → ℝ≥0∞}
    {f : ℝ → ℝ} (hf : ContDiffOn ℝ 1 f (Icc 0 b)) (hf0 : f 0 = 0)
    (hh : AEMeasurable h (volume.restrict (Ioo 0 b)))
    (hω : AEMeasurable ω (volume.restrict (Ioo 0 b)))
    (hB : hardyBradleyConstIoo 2 2 b h ω < ⊤)
    (hf_fin : ∫⁻ t in Ioo 0 b, ω t * ‖deriv f t‖ₑ ^ 2 < ⊤) :
    ∫⁻ t in Ioo 0 b, h t * ‖f t‖ₑ ^ 2 ≤
      4 * hardyBradleyConstIoo 2 2 b h ω ^ 2 *
        ∫⁻ t in Ioo 0 b, ω t * ‖deriv f t‖ₑ ^ 2 := by
  refine le_trans ?_ (lintegral_eHardyOp_sq_mul_le_Ioo hh hω
    ((continuousOn_deriv_Ioo_of_contDiffOn_Icc hb hf).aemeasurable measurableSet_Ioo).eNorm
    hB hf_fin)
  refine setLIntegral_mono_ae' measurableSet_Ioo (ae_of_all _ fun t ht ↦ ?_)
  gcongr
  exact enorm_le_eHardyOp_enorm_deriv_of_contDiffOn_Icc hb hf hf0 (Ioo_subset_Icc_self ht)

/-- **First-order `C¹` derivative Hardy inequality on `(0, b)` (`lintegral` form,
`derivWithin f (Icc 0 b)`)** with sharp factor `4`. -/
theorem lintegral_enorm_sq_mul_le_derivWithin_of_contDiffOn_Icc {b : ℝ} (hb : 0 < b)
    {h ω : ℝ → ℝ≥0∞} {f : ℝ → ℝ} (hf : ContDiffOn ℝ 1 f (Icc 0 b)) (hf0 : f 0 = 0)
    (hh : AEMeasurable h (volume.restrict (Ioo 0 b)))
    (hω : AEMeasurable ω (volume.restrict (Ioo 0 b)))
    (hB : hardyBradleyConstIoo 2 2 b h ω < ⊤)
    (hf_fin : ∫⁻ t in Ioo 0 b, ω t * ‖derivWithin f (Icc 0 b) t‖ₑ ^ 2 < ⊤) :
    ∫⁻ t in Ioo 0 b, h t * ‖f t‖ₑ ^ 2 ≤
      4 * hardyBradleyConstIoo 2 2 b h ω ^ 2 *
        ∫⁻ t in Ioo 0 b, ω t * ‖derivWithin f (Icc 0 b) t‖ₑ ^ 2 := by
  have heq : ∫⁻ t in Ioo 0 b, ω t * ‖deriv f t‖ₑ ^ 2 =
      ∫⁻ t in Ioo 0 b, ω t * ‖derivWithin f (Icc 0 b) t‖ₑ ^ 2 :=
    setLIntegral_congr_fun measurableSet_Ioo fun t ht ↦ by
      rw [derivWithin_of_mem_nhds (Icc_mem_nhds ht.1 ht.2)]
  rw [← heq]
  exact lintegral_enorm_sq_mul_le_of_contDiffOn_Icc hb hf hf0 hh hω hB (heq ▸ hf_fin)

/-- Integrability of `t ↦ u t * (f t) ^ 2` on `(0, b)` under the compact-interval `C¹` Bradley
hypotheses. -/
theorem integrableOn_mul_sq_of_contDiffOn_Icc {b : ℝ} (hb : 0 < b) {u v f : ℝ → ℝ}
    (hf : ContDiffOn ℝ 1 f (Icc 0 b)) (hf0 : f 0 = 0)
    (hu : AEMeasurable u (volume.restrict (Ioo 0 b)))
    (hu0 : ∀ᵐ t ∂volume.restrict (Ioo 0 b), 0 ≤ u t)
    (hv : AEMeasurable v (volume.restrict (Ioo 0 b)))
    (hv0 : ∀ᵐ t ∂volume.restrict (Ioo 0 b), 0 ≤ v t)
    (hfin : IntegrableOn (fun t ↦ v t * (deriv f t) ^ 2) (Ioo 0 b))
    (hB : hardyBradleyConstIoo 2 2 b (ENNReal.ofReal ∘ u) (ENNReal.ofReal ∘ v) < ⊤) :
    IntegrableOn (fun t ↦ u t * (f t) ^ 2) (Ioo 0 b) :=
  (integrableOn_mul_sq_of_lintegral_le measurableSet_Ioo hu hu0 hv0
    ((hf.continuousOn.mono Ioo_subset_Icc_self).aemeasurable measurableSet_Ioo) hfin hB
    (lintegral_enorm_sq_mul_le_of_contDiffOn_Icc hb hf hf0 hu.ennreal_ofReal hv.ennreal_ofReal hB
      ((lintegral_ofReal_mul_enorm_sq_eq hv0 hfin).symm ▸ ENNReal.ofReal_lt_top))).1

/-- **Real Bochner first-order `C¹` derivative Hardy inequality on `(0, b)`** (`0 < b`) with sharp
factor `4`. -/
theorem integral_mul_sq_le_of_contDiffOn_Icc {b : ℝ} (hb : 0 < b) {u v f : ℝ → ℝ}
    (hf : ContDiffOn ℝ 1 f (Icc 0 b)) (hf0 : f 0 = 0)
    (hu : AEMeasurable u (volume.restrict (Ioo 0 b)))
    (hu0 : ∀ᵐ t ∂volume.restrict (Ioo 0 b), 0 ≤ u t)
    (hv : AEMeasurable v (volume.restrict (Ioo 0 b)))
    (hv0 : ∀ᵐ t ∂volume.restrict (Ioo 0 b), 0 ≤ v t)
    (hfin : IntegrableOn (fun t ↦ v t * (deriv f t) ^ 2) (Ioo 0 b))
    (hB : hardyBradleyConstIoo 2 2 b (ENNReal.ofReal ∘ u) (ENNReal.ofReal ∘ v) < ⊤) :
    ∫ t in Ioo 0 b, u t * (f t) ^ 2 ≤
      4 * (hardyBradleyConstIoo 2 2 b (ENNReal.ofReal ∘ u) (ENNReal.ofReal ∘ v)).toReal ^ 2 *
        ∫ t in Ioo 0 b, v t * (deriv f t) ^ 2 :=
  (integrableOn_mul_sq_of_lintegral_le measurableSet_Ioo hu hu0 hv0
    ((hf.continuousOn.mono Ioo_subset_Icc_self).aemeasurable measurableSet_Ioo) hfin hB
    (lintegral_enorm_sq_mul_le_of_contDiffOn_Icc hb hf hf0 hu.ennreal_ofReal hv.ennreal_ofReal hB
      ((lintegral_ofReal_mul_enorm_sq_eq hv0 hfin).symm ▸ ENNReal.ofReal_lt_top))).2

/-- **Real Bochner first-order `C¹` derivative Hardy inequality on `[0, b]` (`derivWithin`)**
(`0 < b`) with sharp factor `4`. -/
theorem integral_Icc_mul_sq_le_derivWithin_of_contDiffOn_Icc {b : ℝ} (hb : 0 < b) {u v f : ℝ → ℝ}
    (hf : ContDiffOn ℝ 1 f (Icc 0 b)) (hf0 : f 0 = 0)
    (hu : AEMeasurable u (volume.restrict (Icc 0 b)))
    (hu0 : ∀ᵐ t ∂volume.restrict (Icc 0 b), 0 ≤ u t)
    (hv : AEMeasurable v (volume.restrict (Icc 0 b)))
    (hv0 : ∀ᵐ t ∂volume.restrict (Icc 0 b), 0 ≤ v t)
    (hfin : IntegrableOn (fun t ↦ v t * (derivWithin f (Icc 0 b) t) ^ 2) (Icc 0 b))
    (hB : hardyBradleyConstIoo 2 2 b (ENNReal.ofReal ∘ u) (ENNReal.ofReal ∘ v) < ⊤) :
    ∫ t in Icc 0 b, u t * (f t) ^ 2 ≤
      4 * (hardyBradleyConstIoo 2 2 b (ENNReal.ofReal ∘ u) (ENNReal.ofReal ∘ v)).toReal ^ 2 *
        ∫ t in Icc 0 b, v t * (derivWithin f (Icc 0 b) t) ^ 2 := by
  have hsub : volume.restrict (Ioo 0 b) ≤ volume.restrict (Icc 0 b) :=
    Measure.restrict_mono Ioo_subset_Icc_self le_rfl
  have hderiv_eq : ∀ s ∈ Ioo (0 : ℝ) b, v s * (deriv f s) ^ 2 =
      v s * (derivWithin f (Icc 0 b) s) ^ 2 :=
    fun s hs ↦ by rw [derivWithin_of_mem_nhds (Icc_mem_nhds hs.1 hs.2)]
  have hfin_Ioo : IntegrableOn (fun t ↦ v t * (deriv f t) ^ 2) (Ioo 0 b) :=
    (hfin.mono_set Ioo_subset_Icc_self).congr_fun (fun s hs ↦ (hderiv_eq s hs).symm)
      measurableSet_Ioo
  rw [← setIntegral_congr_set Ioo_ae_eq_Icc,
    ← setIntegral_congr_set (f := fun t ↦ v t * (derivWithin f (Icc 0 b) t) ^ 2) Ioo_ae_eq_Icc,
    ← setIntegral_congr_fun measurableSet_Ioo hderiv_eq]
  exact integral_mul_sq_le_of_contDiffOn_Icc hb hf hf0 (hu.mono_measure hsub)
    (ae_restrict_of_ae_restrict_of_subset Ioo_subset_Icc_self hu0) (hv.mono_measure hsub)
    (ae_restrict_of_ae_restrict_of_subset Ioo_subset_Icc_self hv0) hfin_Ioo hB

private lemma c1_cutoff_primitive_spec {w : ℝ → ℝ} (hw_cont : Continuous w)
    (hw_pos : ∀ s, 0 < w s) {r ε : ℝ} (hr : 0 < r) (hε : 0 < ε) :
    ∃ f : ℝ → ℝ, ContDiff ℝ 1 f ∧ f 0 = 0 ∧
      (∀ t ≥ r, ENNReal.ofReal (∫ s in (0 : ℝ)..r, (w s)⁻¹) ^ 2 ≤ ‖f t‖ₑ ^ 2) ∧
      (∀ s > 0, ENNReal.ofReal (w s) * ‖deriv f s‖ₑ ^ 2 ≤
        (Ioo 0 (r + ε)).indicator (fun u ↦ ENNReal.ofReal ((w u)⁻¹)) s) := by
  let φ : ℝ → ℝ := fun s ↦ max 0 (min 1 ((r + ε - s) / ε))
  let g : ℝ → ℝ := fun s ↦ (w s)⁻¹ * φ s
  have hg_cont : Continuous g :=
    (hw_cont.inv₀ fun s ↦ (hw_pos s).ne').mul
      (continuous_const.max (continuous_const.min
        ((continuous_const.sub continuous_id).div_const ε)))
  let f : ℝ → ℝ := fun t ↦ ∫ s in (0 : ℝ)..t, g s
  have hderiv : deriv f = g := funext fun t ↦ Continuous.deriv_integral g hg_cont 0 t
  have hf_c1 : ContDiff ℝ 1 f := contDiff_one_iff_deriv.mpr
    ⟨fun t ↦ (hg_cont.integral_hasStrictDerivAt 0 t).hasDerivAt.differentiableAt,
      hderiv ▸ hg_cont⟩
  have hg_nn : ∀ s, 0 ≤ g s := fun s ↦ mul_nonneg (inv_nonneg.mpr (hw_pos s).le) (le_max_left 0 _)
  refine ⟨f, hf_c1, intervalIntegral.integral_same, fun t htr ↦ ?_, fun s hs0 ↦ ?_⟩
  · have hI_nn : 0 ≤ ∫ s in (0 : ℝ)..r, (w s)⁻¹ :=
      intervalIntegral.integral_nonneg hr.le fun s _ ↦ inv_nonneg.mpr (hw_pos s).le
    have hle : ∫ s in (0 : ℝ)..r, (w s)⁻¹ ≤ f t := by
      have heq : ∫ s in (0 : ℝ)..r, (w s)⁻¹ = ∫ s in (0 : ℝ)..r, g s :=
        intervalIntegral.integral_congr fun s hs ↦ by
          rw [uIcc_of_le hr.le] at hs
          have h1 : 1 ≤ (r + ε - s) / ε := (le_div_iff₀ hε).mpr (by linarith [hs.2])
          simp [g, φ, min_eq_left h1]
      rw [heq]
      exact intervalIntegral.integral_mono_interval le_rfl hr.le htr (ae_of_all _ hg_nn)
        (hg_cont.intervalIntegrable 0 t)
    have hf_nn : 0 ≤ f t := hI_nn.trans hle
    rw [Real.eNorm_eq_ofReal hf_nn]
    exact pow_le_pow_left (ENNReal.ofReal_le_ofReal hle) 2
  · rw [hderiv]
    by_cases hs : s ∈ Ioo 0 (r + ε)
    · rw [indicator_of_mem hs]
      have hφ1 : φ s ≤ 1 := max_le zero_le_one (min_le_left 1 _)
      have hgs_le : g s ≤ (w s)⁻¹ :=
        mul_le_of_le_one_right (inv_nonneg.mpr (hw_pos s).le) hφ1
      rw [Real.eNorm_eq_ofReal (hg_nn s), ← ENNReal.ofReal_pow (hg_nn s),
        ← ENNReal.ofReal_mul (hw_pos s).le]
      refine ENNReal.ofReal_le_ofReal ?_
      calc w s * (g s) ^ 2
          ≤ w s * ((w s)⁻¹) ^ 2 :=
            mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (hg_nn s) hgs_le 2) (hw_pos s).le
        _ = (w s)⁻¹ := by field_simp [(hw_pos s).ne']
    · have hge : r + ε ≤ s := not_lt.mp fun hlt ↦ hs ⟨hs0, hlt⟩
      have hφ0 : φ s = 0 := max_eq_left (le_trans (min_le_right 1 _)
        (div_nonpos_of_nonpos_of_nonneg (by linarith) hε.le))
      simp [hs, g, hφ0]

private lemma ofReal_intervalIntegral_inv_eq_setLIntegral_dual {w : ℝ → ℝ}
    (hw_cont : Continuous w) (hw_pos : ∀ s, 0 < w s) {x : ℝ} (hx : 0 ≤ x) :
    ENNReal.ofReal (∫ s in (0 : ℝ)..x, (w s)⁻¹) =
      ∫⁻ s in Ioo 0 x, dualPowerWeightENNReal 2 (ENNReal.ofReal ∘ w) s := by
  have hinv_cont : Continuous fun s ↦ (w s)⁻¹ := hw_cont.inv₀ fun s ↦ (hw_pos s).ne'
  rw [intervalIntegral.integral_of_le hx,
    ofReal_integral_eq_lintegral_ofReal hinv_cont.integrableOn_Ioc
      (ae_of_all _ fun s ↦ inv_nonneg.mpr (hw_pos s).le),
    setLIntegral_congr Ioo_ae_eq_Ioc.symm]
  refine setLIntegral_congr_fun measurableSet_Ioo fun s _ ↦ ?_
  rw [dualPowerWeightENNReal_def, Function.comp_apply,
    show -((1 : ℝ) / (2 - 1)) = (-1 : ℝ) by norm_num, ENNReal.rpow_neg_one,
    ENNReal.ofReal_inv_of_pos (hw_pos s)]

private lemma setLIntegral_mul_W_le_of_c1_bound {w : ℝ → ℝ} {h : ℝ → ℝ≥0∞} {M : ℝ≥0∞}
    (hw_cont : Continuous w) (hw_pos : ∀ s, 0 < w s) (S : Set ℝ)
    {r : ℝ} (hr : 0 < r) (hM : M ≠ ⊤)
    (hbd : ∀ ε : ℝ, 0 < ε → ε ≤ 1 →
      (∫⁻ t in S, h t) * ENNReal.ofReal (∫ s in (0 : ℝ)..r, (w s)⁻¹) ^ 2 ≤
        M * ENNReal.ofReal (∫ s in (0 : ℝ)..(r + ε), (w s)⁻¹)) :
    (∫⁻ t in S, h t) * ∫⁻ s in Ioo 0 r, dualPowerWeightENNReal 2 (ENNReal.ofReal ∘ w) s ≤ M := by
  have hinv_cont : Continuous fun s ↦ (w s)⁻¹ := hw_cont.inv₀ fun s ↦ (hw_pos s).ne'
  set Ir := ∫ s in (0 : ℝ)..r, (w s)⁻¹
  have hIr_pos : 0 < Ir := intervalIntegral.integral_pos hr hinv_cont.continuousOn
    (fun s _ ↦ inv_nonneg.mpr (hw_pos s).le) ⟨0, left_mem_Icc.mpr hr.le, inv_pos.mpr (hw_pos 0)⟩
  set Wr := ENNReal.ofReal Ir
  have hWr_pos : 0 < Wr := ENNReal.ofReal_pos.mpr hIr_pos
  have hWr_top : Wr ≠ ⊤ := ENNReal.ofReal_ne_top
  let ε : ℕ → ℝ := fun n ↦ (n + 1 : ℝ)⁻¹
  have hε_lim : Tendsto (fun n : ℕ ↦ r + ε n) atTop (𝓝 r) := by
    simpa only [ε, add_zero, one_div] using
      tendsto_const_nhds.add (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
  have hint_cont : Continuous fun x : ℝ ↦ ∫ s in (0 : ℝ)..x, (w s)⁻¹ :=
    continuous_iff_continuousAt.mpr fun x ↦
      (hinv_cont.integral_hasStrictDerivAt 0 x).hasDerivAt.continuousAt
  have hlim : Tendsto (fun n : ℕ ↦ M * ENNReal.ofReal (∫ s in (0 : ℝ)..(r + ε n), (w s)⁻¹))
      atTop (𝓝 (M * Wr)) :=
    ENNReal.Tendsto.const_mul
      ((ENNReal.continuous_ofReal.tendsto Ir).comp ((hint_cont.tendsto r).comp hε_lim))
      (Or.inr hM)
  have hsq : (∫⁻ t in S, h t) * Wr ^ 2 ≤ M * Wr :=
    ge_of_tendsto' hlim fun n ↦ hbd (ε n) (by positivity)
      (inv_le_one_of_one_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) n]))
  have h1 : (∫⁻ t in S, h t) * Wr ≤ M :=
    (ENNReal.mul_le_mul_iff_left hWr_pos.ne' hWr_top).mp
      (by simpa only [sq, mul_assoc, mul_comm Wr] using hsq)
  dsimp only [Wr, Ir] at h1
  rwa [ofReal_intervalIntegral_inv_eq_setLIntegral_dual hw_cont hw_pos hr.le] at h1

/-- **`C¹` smooth-test necessity on `[0, ∞)` (`p = q = 2`)**: if `ω_real` is continuous and
strictly positive on `[0, ∞)` and the weighted `L²` derivative Hardy inequality holds for all
`f ∈ C¹([0, ∞))` vanishing at `0`, then
`hardyBradleyConst 2 2 h (ENNReal.ofReal ∘ ω_real) ^ 2 ≤ M`. -/
theorem hardyBradleyConst_two_sq_le_of_contDiffOn_Ici_bound {h : ℝ → ℝ≥0∞} {ω_real : ℝ → ℝ}
    {M : ℝ≥0∞} (hω_cont : ContinuousOn ω_real (Ici 0)) (hω_pos : ∀ t ≥ 0, 0 < ω_real t)
    (hM : ∀ f : ℝ → ℝ, ContDiffOn ℝ 1 f (Ici 0) → f 0 = 0 →
      ∫⁻ t in Ioi (0 : ℝ), h t * ‖f t‖ₑ ^ 2 ≤
        M * ∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal (ω_real t) * ‖deriv f t‖ₑ ^ 2) :
    hardyBradleyConst 2 2 h (ENNReal.ofReal ∘ ω_real) ^ 2 ≤ M := by
  rcases eq_or_ne M ⊤ with rfl | hMtop
  · exact le_top
  let w : ℝ → ℝ := fun s ↦ ω_real (max s 0)
  have hw_cont : Continuous w :=
    hω_cont.comp_continuous (continuous_id.max continuous_const) fun s ↦ le_max_right s 0
  have hw_pos : ∀ s, 0 < w s := fun s ↦ hω_pos (max s 0) (le_max_right s 0)
  have hle : hardyBradleyConst 2 2 h (ENNReal.ofReal ∘ ω_real) ≤ M ^ (1 / (2 : ℝ)) := by
    rw [hardyBradleyConst_le_iff]
    intro r hr
    have hprod : (∫⁻ t in Ioi r, h t) *
        ∫⁻ s in Ioo 0 r, dualPowerWeightENNReal 2 (ENNReal.ofReal ∘ ω_real) s ≤ M := by
      rw [setLIntegral_congr_fun (f := dualPowerWeightENNReal 2 (ENNReal.ofReal ∘ ω_real))
        (g := dualPowerWeightENNReal 2 (ENNReal.ofReal ∘ w)) measurableSet_Ioo fun s hs ↦ by
          simp [w, dualPowerWeightENNReal_def, max_eq_left hs.1.le]]
      refine setLIntegral_mul_W_le_of_c1_bound hw_cont hw_pos (Ioi r) hr hMtop fun ε hε _ ↦ ?_
      obtain ⟨f, hf_c1, hf0, hlow, hupp⟩ := c1_cutoff_primitive_spec hw_cont hw_pos hr hε
      calc (∫⁻ t in Ioi r, h t) * ENNReal.ofReal (∫ s in (0 : ℝ)..r, (w s)⁻¹) ^ 2
          = ∫⁻ t in Ioi r, h t * ENNReal.ofReal (∫ s in (0 : ℝ)..r, (w s)⁻¹) ^ 2 :=
            (lintegral_mul_const' _ _ (ENNReal.pow_lt_top ENNReal.ofReal_lt_top).ne).symm
        _ ≤ ∫⁻ t in Ioi r, h t * ‖f t‖ₑ ^ 2 :=
            setLIntegral_mono_ae' measurableSet_Ioi (ae_of_all _ fun t ht ↦
              mul_le_mul_right (hlow t ht.le) (h t))
        _ ≤ ∫⁻ t in Ioi (0 : ℝ), h t * ‖f t‖ₑ ^ 2 :=
            lintegral_mono_set (Ioi_subset_Ioi hr.le)
        _ ≤ M * ∫⁻ s in Ioi (0 : ℝ), ENNReal.ofReal (ω_real s) * ‖deriv f s‖ₑ ^ 2 :=
            hM f hf_c1.contDiffOn hf0
        _ ≤ M * ENNReal.ofReal (∫ s in (0 : ℝ)..(r + ε), (w s)⁻¹) := by
            refine mul_le_mul_right ?_ M
            refine (setLIntegral_mono_ae'
              (g := (Ioo 0 (r + ε)).indicator (fun u ↦ ENNReal.ofReal ((w u)⁻¹)))
              measurableSet_Ioi (ae_of_all _ fun s hs ↦ ?_)).trans ?_
            · simpa [w, max_eq_left hs.le] using hupp s hs
            · rw [lintegral_indicator measurableSet_Ioo,
                Measure.restrict_restrict measurableSet_Ioo, inter_eq_left.mpr Ioo_subset_Ioi_self,
                ofReal_intervalIntegral_inv_eq_setLIntegral_dual hw_cont hw_pos (by positivity)]
              exact setLIntegral_mono_ae' measurableSet_Ioo (ae_of_all _ fun s _ ↦ by
                rw [dualPowerWeightENNReal_def, Function.comp_apply,
                  show -((1 : ℝ) / (2 - 1)) = (-1 : ℝ) by norm_num, ENNReal.rpow_neg_one,
                  ENNReal.ofReal_inv_of_pos (hw_pos s)])
    have hsqrt := ENNReal.rpow_le_rpow hprod (by positivity : (0 : ℝ) ≤ 1 / 2)
    rw [ENNReal.mul_rpow_of_nonneg _ _ (by positivity : (0 : ℝ) ≤ 1 / 2)] at hsqrt
    rw [show (1 - 1 / (2 : ℝ)) = 1 / (2 : ℝ) by norm_num]
    exact hsqrt
  have hsq := ENNReal.rpow_le_rpow hle zero_le_two
  rwa [ENNReal.rpow_two, ← ENNReal.rpow_mul, show (1 / (2 : ℝ)) * 2 = 1 by norm_num,
    ENNReal.rpow_one] at hsq

/-- **`C¹` smooth-test necessity on `[0, b]` (`p = q = 2`, `deriv`)**: if `0 < b`, `ω_real` is
continuous and strictly positive on `[0, b]`, and the weighted `L²` derivative Hardy inequality on
`(0, b)` holds for all `f ∈ C¹([0, b])` vanishing at `0`, then
`hardyBradleyConstIoo 2 2 b h (ENNReal.ofReal ∘ ω_real) ^ 2 ≤ M`. -/
theorem hardyBradleyConstIoo_two_sq_le_of_contDiffOn_Icc_bound {b : ℝ} (hb : 0 < b)
    {h : ℝ → ℝ≥0∞} {ω_real : ℝ → ℝ} {M : ℝ≥0∞}
    (hω_cont : ContinuousOn ω_real (Icc 0 b)) (hω_pos : ∀ t ∈ Icc 0 b, 0 < ω_real t)
    (hM : ∀ f : ℝ → ℝ, ContDiffOn ℝ 1 f (Icc 0 b) → f 0 = 0 →
      ∫⁻ t in Ioo 0 b, h t * ‖f t‖ₑ ^ 2 ≤
        M * ∫⁻ t in Ioo 0 b, ENNReal.ofReal (ω_real t) * ‖deriv f t‖ₑ ^ 2) :
    hardyBradleyConstIoo 2 2 b h (ENNReal.ofReal ∘ ω_real) ^ 2 ≤ M := by
  rcases eq_or_ne M ⊤ with rfl | hMtop
  · exact le_top
  let w : ℝ → ℝ := fun s ↦ ω_real (min (max s 0) b)
  have hw_mem : ∀ s, min (max s 0) b ∈ Icc 0 b :=
    fun s ↦ ⟨le_min (le_max_right s 0) hb.le, min_le_right _ _⟩
  have hw_cont : Continuous w :=
    hω_cont.comp_continuous ((continuous_id.max continuous_const).min continuous_const) hw_mem
  have hw_pos : ∀ s, 0 < w s := fun s ↦ hω_pos _ (hw_mem s)
  have hle : hardyBradleyConstIoo 2 2 b h (ENNReal.ofReal ∘ ω_real) ≤ M ^ (1 / (2 : ℝ)) := by
    rw [hardyBradleyConstIoo_le_iff]
    intro r hr hrb
    have hprod : (∫⁻ t in Ioo r b, h t) *
        ∫⁻ s in Ioo 0 r, dualPowerWeightENNReal 2 (ENNReal.ofReal ∘ ω_real) s ≤ M := by
      rw [setLIntegral_congr_fun (f := dualPowerWeightENNReal 2 (ENNReal.ofReal ∘ ω_real))
        (g := dualPowerWeightENNReal 2 (ENNReal.ofReal ∘ w)) measurableSet_Ioo fun s hs ↦ by
          simp [w, dualPowerWeightENNReal_def, max_eq_left hs.1.le,
            min_eq_left (hs.2.trans hrb).le]]
      let δ := min 1 (b - r)
      have hδ : 0 < δ := lt_min one_pos (sub_pos.mpr hrb)
      refine setLIntegral_mul_W_le_of_c1_bound hw_cont hw_pos (Ioo r b) hr hMtop
        fun ε hε hε1 ↦ ?_
      let ε' := ε * δ
      have hε'0 : 0 < ε' := mul_pos hε hδ
      have hε'b : r + ε' ≤ b := by
        have : ε' ≤ b - r := (mul_le_of_le_one_left hδ.le hε1).trans (min_le_right 1 (b - r))
        linarith
      have hε'_le : r + ε' ≤ r + ε := by
        have : ε' ≤ ε := mul_le_of_le_one_right hε.le (min_le_left 1 (b - r))
        linarith
      obtain ⟨f, hf_c1, hf0, hlow, hupp⟩ := c1_cutoff_primitive_spec hw_cont hw_pos hr hε'0
      calc (∫⁻ t in Ioo r b, h t) * ENNReal.ofReal (∫ s in (0 : ℝ)..r, (w s)⁻¹) ^ 2
          = ∫⁻ t in Ioo r b, h t * ENNReal.ofReal (∫ s in (0 : ℝ)..r, (w s)⁻¹) ^ 2 :=
            (lintegral_mul_const' _ _ (ENNReal.pow_lt_top ENNReal.ofReal_lt_top).ne).symm
        _ ≤ ∫⁻ t in Ioo r b, h t * ‖f t‖ₑ ^ 2 :=
            setLIntegral_mono_ae' measurableSet_Ioo (ae_of_all _ fun t ht ↦
              mul_le_mul_right (hlow t ht.1.le) (h t))
        _ ≤ ∫⁻ t in Ioo 0 b, h t * ‖f t‖ₑ ^ 2 :=
            lintegral_mono_set (Ioo_subset_Ioo_left hr.le)
        _ ≤ M * ∫⁻ s in Ioo 0 b, ENNReal.ofReal (ω_real s) * ‖deriv f s‖ₑ ^ 2 :=
            hM f hf_c1.contDiffOn hf0
        _ ≤ M * ENNReal.ofReal (∫ s in (0 : ℝ)..(r + ε), (w s)⁻¹) := by
            refine mul_le_mul_right ?_ M
            refine (setLIntegral_mono_ae'
              (g := (Ioo 0 (r + ε')).indicator (fun u ↦ ENNReal.ofReal ((w u)⁻¹)))
              measurableSet_Ioo (ae_of_all _ fun s hs ↦ ?_)).trans ?_
            · simpa [w, max_eq_left hs.1.le, min_eq_left hs.2.le] using hupp s hs.1
            · rw [lintegral_indicator measurableSet_Ioo,
                Measure.restrict_restrict measurableSet_Ioo,
                inter_eq_left.mpr (Ioo_subset_Ioo_right hε'b),
                ofReal_intervalIntegral_inv_eq_setLIntegral_dual hw_cont hw_pos (by positivity)]
              exact (lintegral_mono_set (Ioo_subset_Ioo_right hε'_le)).trans_eq
                (setLIntegral_congr_fun measurableSet_Ioo fun s _ ↦ by
                  rw [dualPowerWeightENNReal_def, Function.comp_apply,
                    show -((1 : ℝ) / (2 - 1)) = (-1 : ℝ) by norm_num, ENNReal.rpow_neg_one,
                    ENNReal.ofReal_inv_of_pos (hw_pos s)])
    have hsqrt := ENNReal.rpow_le_rpow hprod (by positivity : (0 : ℝ) ≤ 1 / 2)
    rw [ENNReal.mul_rpow_of_nonneg _ _ (by positivity : (0 : ℝ) ≤ 1 / 2)] at hsqrt
    rw [show (1 - 1 / (2 : ℝ)) = 1 / (2 : ℝ) by norm_num]
    exact hsqrt
  have hsq := ENNReal.rpow_le_rpow hle zero_le_two
  rwa [ENNReal.rpow_two, ← ENNReal.rpow_mul, show (1 / (2 : ℝ)) * 2 = 1 by norm_num,
    ENNReal.rpow_one] at hsq

/-- **`C¹` smooth-test necessity on `[0, b]` (`p = q = 2`, `derivWithin f (Icc 0 b)`)**. -/
theorem hardyBradleyConstIoo_two_sq_le_of_contDiffOn_Icc_derivWithin_bound {b : ℝ} (hb : 0 < b)
    {h : ℝ → ℝ≥0∞} {ω_real : ℝ → ℝ} {M : ℝ≥0∞}
    (hω_cont : ContinuousOn ω_real (Icc 0 b)) (hω_pos : ∀ t ∈ Icc 0 b, 0 < ω_real t)
    (hM : ∀ f : ℝ → ℝ, ContDiffOn ℝ 1 f (Icc 0 b) → f 0 = 0 →
      ∫⁻ t in Ioo 0 b, h t * ‖f t‖ₑ ^ 2 ≤
        M * ∫⁻ t in Ioo 0 b, ENNReal.ofReal (ω_real t) * ‖derivWithin f (Icc 0 b) t‖ₑ ^ 2) :
    hardyBradleyConstIoo 2 2 b h (ENNReal.ofReal ∘ ω_real) ^ 2 ≤ M := by
  refine hardyBradleyConstIoo_two_sq_le_of_contDiffOn_Icc_bound hb hω_cont hω_pos fun f hf hf0 ↦ ?_
  refine (hM f hf hf0).trans_eq ?_
  congr 1
  exact setLIntegral_congr_fun measurableSet_Ioo fun s hs ↦ by
    rw [derivWithin_of_mem_nhds (Icc_mem_nhds hs.1 hs.2)]

end ContDiffHardy

/-! ### Section 5: Concrete Unit-Interval and Half-Line Witnesses -/

/-- On `(0, 1)` with unweighted `h = 1` and `ω = 1`, `hardyBradleyConstIoo 2 2 1 1 1 = 1 / 2`. -/
theorem hardyBradleyConstIoo_two_two_one_one_one :
    hardyBradleyConstIoo 2 2 1 1 1 = 1 / 2 := by
  apply le_antisymm
  · rw [hardyBradleyConstIoo_le_iff]
    intro t ht0 ht1
    have hsub : 0 ≤ 1 - t := sub_nonneg.mpr ht1.le
    have hprod : (1 - t) * t ≤ (1 / 2 : ℝ) ^ 2 := by
      have hsq : 0 ≤ (t - 1 / 2) ^ 2 := sq_nonneg _
      nlinarith
    rw [show ∫⁻ s in Ioo t 1, (1 : ℝ → ℝ≥0∞) s = ENNReal.ofReal (1 - t) by
        simp [Real.volume_Ioo],
      show ∫⁻ s in Ioo 0 t, dualPowerWeightENNReal 2 1 s = ENNReal.ofReal t by
        simp [dualPowerWeightENNReal_def, Real.volume_Ioo],
      show (1 - 1 / (2 : ℝ)) = 1 / (2 : ℝ) by norm_num,
      ← ENNReal.mul_rpow_of_nonneg _ _ (by positivity : (0 : ℝ) ≤ 1 / 2),
      ← ENNReal.ofReal_mul hsub,
      ENNReal.ofReal_rpow_of_nonneg (mul_nonneg hsub ht0.le) (by positivity : (0 : ℝ) ≤ 1 / 2)]
    refine (ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow (mul_nonneg hsub ht0.le) hprod
      (by positivity : (0 : ℝ) ≤ 1 / 2))).trans_eq ?_
    rw [← Real.rpow_two, ← Real.rpow_mul (by positivity : (0 : ℝ) ≤ 1 / 2),
      show (2 : ℝ) * (1 / 2) = 1 by norm_num, Real.rpow_one,
      ENNReal.ofReal_div_of_pos two_pos, ENNReal.ofReal_one, ENNReal.ofReal_ofNat]
  · refine le_trans ?_ (mul_le_hardyBradleyConstIoo (p := 2) (q := 2) (b := 1) (h := 1) (ω := 1)
      (t := 1 / 2) (by norm_num) (by norm_num))
    have hhalf : ENNReal.ofReal (1 / 2 : ℝ) ≠ 0 := (ENNReal.ofReal_pos.mpr (by positivity)).ne'
    rw [show ∫⁻ s in Ioo (1 / 2 : ℝ) 1, (1 : ℝ → ℝ≥0∞) s = ENNReal.ofReal (1 / 2) by
        simp only [Pi.one_apply, setLIntegral_const, one_mul, Real.volume_Ioo]; norm_num,
      show ∫⁻ s in Ioo 0 (1 / 2 : ℝ), dualPowerWeightENNReal 2 1 s = ENNReal.ofReal (1 / 2) by
        rw [setLIntegral_congr_fun measurableSet_Ioo (g := fun _ ↦ 1) fun s _ ↦ by
            simp [dualPowerWeightENNReal_def],
          setLIntegral_const, one_mul, Real.volume_Ioo, sub_zero],
      show (1 - 1 / (2 : ℝ)) = 1 / (2 : ℝ) by norm_num,
      ← ENNReal.rpow_add _ _ hhalf ENNReal.ofReal_ne_top,
      show (1 / (2 : ℝ)) + 1 / (2 : ℝ) = 1 by norm_num, ENNReal.rpow_one,
      ENNReal.ofReal_div_of_pos two_pos, ENNReal.ofReal_one, ENNReal.ofReal_ofNat]

/-- On `(0, 1)` with unweighted `h = 1` and `ω = 1`,
`conjHardyBradleyConstIoo 2 2 1 1 1 = 1 / 2`. -/
theorem conjHardyBradleyConstIoo_two_two_one_one_one :
    conjHardyBradleyConstIoo 2 2 1 1 1 = 1 / 2 := by
  apply le_antisymm
  · rw [conjHardyBradleyConstIoo_le_iff]
    intro t ht0 ht1
    have hsub : 0 ≤ 1 - t := sub_nonneg.mpr ht1.le
    have hprod : t * (1 - t) ≤ (1 / 2 : ℝ) ^ 2 := by
      have hsq : 0 ≤ (t - 1 / 2) ^ 2 := sq_nonneg _
      nlinarith
    rw [show ∫⁻ s in Ioo 0 t, (1 : ℝ → ℝ≥0∞) s = ENNReal.ofReal t by simp [Real.volume_Ioo],
      show ∫⁻ s in Ioo t 1, dualPowerWeightENNReal 2 1 s = ENNReal.ofReal (1 - t) by
        simp [dualPowerWeightENNReal_def, Real.volume_Ioo],
      show (1 - 1 / (2 : ℝ)) = 1 / (2 : ℝ) by norm_num,
      ← ENNReal.mul_rpow_of_nonneg _ _ (by positivity : (0 : ℝ) ≤ 1 / 2),
      ← ENNReal.ofReal_mul ht0.le,
      ENNReal.ofReal_rpow_of_nonneg (mul_nonneg ht0.le hsub) (by positivity : (0 : ℝ) ≤ 1 / 2)]
    refine (ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow (mul_nonneg ht0.le hsub) hprod
      (by positivity : (0 : ℝ) ≤ 1 / 2))).trans_eq ?_
    rw [← Real.rpow_two, ← Real.rpow_mul (by positivity : (0 : ℝ) ≤ 1 / 2),
      show (2 : ℝ) * (1 / 2) = 1 by norm_num, Real.rpow_one,
      ENNReal.ofReal_div_of_pos two_pos, ENNReal.ofReal_one, ENNReal.ofReal_ofNat]
  · refine le_trans ?_ (mul_le_conjHardyBradleyConstIoo (p := 2) (q := 2) (b := 1) (h := 1) (ω := 1)
      (t := 1 / 2) (by norm_num) (by norm_num))
    have hhalf : ENNReal.ofReal (1 / 2 : ℝ) ≠ 0 := (ENNReal.ofReal_pos.mpr (by positivity)).ne'
    rw [show ∫⁻ s in Ioo 0 (1 / 2 : ℝ), (1 : ℝ → ℝ≥0∞) s = ENNReal.ofReal (1 / 2) by
        simp only [Pi.one_apply, setLIntegral_const, one_mul, Real.volume_Ioo, sub_zero],
      show ∫⁻ s in Ioo (1 / 2 : ℝ) 1, dualPowerWeightENNReal 2 1 s = ENNReal.ofReal (1 / 2) by
        rw [setLIntegral_congr_fun measurableSet_Ioo (g := fun _ ↦ 1) fun s _ ↦ by
            simp [dualPowerWeightENNReal_def],
          setLIntegral_const, one_mul, Real.volume_Ioo]; norm_num,
      show (1 - 1 / (2 : ℝ)) = 1 / (2 : ℝ) by norm_num,
      ← ENNReal.rpow_add _ _ hhalf ENNReal.ofReal_ne_top,
      show (1 / (2 : ℝ)) + 1 / (2 : ℝ) = 1 by norm_num, ENNReal.rpow_one,
      ENNReal.ofReal_div_of_pos two_pos, ENNReal.ofReal_one, ENNReal.ofReal_ofNat]

/-- On `(0, ∞)` with unweighted `h = 1` and `ω = 1`, `hardyBradleyConst 2 2 1 1 = ⊤` (in contrast
to `hardyBradleyConstIoo 2 2 1 1 1 = 1 / 2`). -/
theorem hardyBradleyConst_two_two_one_one :
    hardyBradleyConst 2 2 1 1 = ⊤ := by
  refine top_unique <| le_trans ?_ (mul_le_hardyBradleyConst (p := 2) (q := 2) (h := 1) (ω := 1)
    (t := 1) one_pos)
  rw [show ∫⁻ _ in Ioi (1 : ℝ), (1 : ℝ → ℝ≥0∞) _ = ⊤ by simp,
    ENNReal.top_rpow_of_pos (by positivity : (0 : ℝ) < 1 / 2),
    show ∫⁻ s in Ioo 0 (1 : ℝ), dualPowerWeightENNReal 2 1 s = 1 by
      simp [dualPowerWeightENNReal_def, Real.volume_Ioo],
    ENNReal.one_rpow, mul_one]

/-- On `(0, ∞)` with unweighted `h = 1` and `ω = 1`, `conjHardyBradleyConst 2 2 1 1 = ⊤`. -/
theorem conjHardyBradleyConst_two_two_one_one :
    conjHardyBradleyConst 2 2 1 1 = ⊤ := by
  refine top_unique <| le_trans ?_ (mul_le_conjHardyBradleyConst (p := 2) (q := 2) (h := 1) (ω := 1)
    (t := 1) one_pos)
  rw [show ∫⁻ _ in Ioo 0 (1 : ℝ), (1 : ℝ → ℝ≥0∞) _ = 1 by simp [Real.volume_Ioo],
    ENNReal.one_rpow, one_mul,
    show ∫⁻ s in Ioi (1 : ℝ), dualPowerWeightENNReal 2 1 s = ⊤ by
      simp [dualPowerWeightENNReal_def],
    ENNReal.top_rpow_of_pos (by norm_num : (0 : ℝ) < 1 - 1 / 2)]

end MeasureTheory
