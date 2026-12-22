module

public import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Integral.IntervalIntegral.LebesgueDifferentiationThm
import Mathlib.MeasureTheory.Integral.MeanInequalities
import TauCeti.MeasureTheory.Function.AbsolutelyContinuous.Comp
import TauCeti.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
import TauCeti.MeasureTheory.Integral.MinkowskiIntegral

/-!
# Bradley's Two-Weight Hardy Inequality (`1 < p ≤ q < ∞`)

Half-line Hardy and conjugate Hardy operators, Bradley's two-weight constants, the reciprocal
involution `s ↦ s⁻¹` on `(0, ∞)`, 1D monotone-integral power inequalities, and Bradley's (1978)
characterization of two-weight `(L^p(ω), L^q(h))` boundedness for `1 < p ≤ q < ∞`.

## Main declarations

- Operators & constants: `eHardyOp`, `eConjHardyOp`, `hardyOp`, `conjHardyOp`,
  `dualPowerWeightENNReal`, `hardyBradleyConst`, `conjHardyBradleyConst`
- Involution & 1D power bounds: `lintegral_Ioi_zero_inv_comp`, `lintegral_Ioo_inv_comp`,
  `lintegral_Ioi_inv_comp`, `hardyBradleyConst_inv_weights`, `aemeasurable_comp_inv_Ioi`,
  `lintegral_Ioo_mul_setLIntegral_Ioo_rpow_neg_le`,
  `lintegral_Ioi_mul_setLIntegral_Ioi_rpow_neg_le`
- Local integrability & weight support: `setLIntegral_Ioi_sdiff_dualPowerWeight_lt_top_eq_zero`,
  `ae_pos_of_setLIntegral_Ioo_dualPowerWeight_lt_top`,
  `ae_eq_top_of_setLIntegral_Ioo_dualPowerWeight_eq_zero`,
  `ae_eq_zero_of_lintegral_rpow_mul_lt_top`
- Bradley's theorem (`eHardyOp` & `eConjHardyOp`): `lintegral_eHardyOp_rpow_mul_le`,
  `hardyBradleyConst_le_of_eHardyOp_bound`, `exists_eHardyOp_bound_iff_hardyBradleyConst_lt_top`,
  `lintegral_eConjHardyOp_rpow_mul_le`, `conjHardyBradleyConst_le_of_eConjHardyOp_bound`,
  `exists_eConjHardyOp_bound_iff_conjHardyBradleyConst_lt_top`
- Bochner corollaries & witnesses: `lintegral_enorm_hardyOp_rpow_mul_le`,
  `lintegral_enorm_conjHardyOp_rpow_mul_le`, `integral_abs_hardyOp_rpow_mul_le`,
  `integral_abs_conjHardyOp_rpow_mul_le`, `conjHardyBradleyConst_two_two_one_sq_apply`,
  `conjHardyBradleyConst_two_two_one_sq`, `hardyBradleyConst_two_two_inv_sq_one`
-/

public section
namespace MeasureTheory
open Filter Set
open scoped ENNReal Topology

/-! ### Section 1: Half-Line Hardy Operators and Bradley Constants -/

/-- Extended-nonnegative half-line Hardy operator `(Hf)(t) = ∫⁻ s in (0, t), f s`. -/
noncomputable def eHardyOp (f : ℝ → ℝ≥0∞) (t : ℝ) : ℝ≥0∞ := ∫⁻ s in Ioo 0 t, f s

/-- Extended-nonnegative half-line conjugate Hardy operator `(H* f)(t) = ∫⁻ s in (t, ∞), f s`. -/
noncomputable def eConjHardyOp (f : ℝ → ℝ≥0∞) (t : ℝ) : ℝ≥0∞ := ∫⁻ s in Ioi t, f s

/-- Real-valued half-line Hardy operator `(Hf)(t) = ∫ s in (0, t), f s`. -/
noncomputable def hardyOp (f : ℝ → ℝ) (t : ℝ) : ℝ := ∫ s in Ioo 0 t, f s

/-- Real-valued half-line conjugate Hardy operator `(H* f)(t) = ∫ s in (t, ∞), f s`. -/
noncomputable def conjHardyOp (f : ℝ → ℝ) (t : ℝ) : ℝ := ∫ s in Ioi t, f s

/-- Dual power weight `ω(t)^(-1/(p - 1))` appearing in two-weight Hardy inequalities. -/
noncomputable def dualPowerWeightENNReal (p : ℝ) (ω : ℝ → ℝ≥0∞) (t : ℝ) : ℝ≥0∞ :=
  (ω t) ^ (-(1 / (p - 1)))

/-- Bradley's two-weight constant for the forward Hardy operator on `(0, ∞)`. -/
noncomputable def hardyBradleyConst (p q : ℝ) (h ω : ℝ → ℝ≥0∞) : ℝ≥0∞ :=
  ⨆ t : Ioi (0 : ℝ), (∫⁻ s in Ioi (t : ℝ), h s) ^ (1 / q) *
    (∫⁻ s in Ioo 0 (t : ℝ), (ω s) ^ (-(1 / (p - 1)))) ^ (1 - 1 / p)

/-- Bradley's two-weight constant for the conjugate Hardy operator on `(0, ∞)`. -/
noncomputable def conjHardyBradleyConst (p q : ℝ) (h ω : ℝ → ℝ≥0∞) : ℝ≥0∞ :=
  ⨆ t : Ioi (0 : ℝ), (∫⁻ s in Ioo 0 (t : ℝ), h s) ^ (1 / q) *
    (∫⁻ s in Ioi (t : ℝ), (ω s) ^ (-(1 / (p - 1)))) ^ (1 - 1 / p)

theorem eHardyOp_def (f : ℝ → ℝ≥0∞) (t : ℝ) : eHardyOp f t = ∫⁻ s in Ioo 0 t, f s := by rfl

theorem eConjHardyOp_def (f : ℝ → ℝ≥0∞) (t : ℝ) : eConjHardyOp f t = ∫⁻ s in Ioi t, f s := by rfl

theorem hardyOp_def (f : ℝ → ℝ) (t : ℝ) : hardyOp f t = ∫ s in Ioo 0 t, f s := by rfl

theorem conjHardyOp_def (f : ℝ → ℝ) (t : ℝ) : conjHardyOp f t = ∫ s in Ioi t, f s := by rfl

theorem dualPowerWeightENNReal_def (p : ℝ) (ω : ℝ → ℝ≥0∞) (t : ℝ) :
    dualPowerWeightENNReal p ω t = (ω t) ^ (-(1 / (p - 1))) := by rfl

theorem hardyBradleyConst_def (p q : ℝ) (h ω : ℝ → ℝ≥0∞) :
    hardyBradleyConst p q h ω = ⨆ t : Ioi (0 : ℝ), (∫⁻ s in Ioi (t : ℝ), h s) ^ (1 / q) *
      (∫⁻ s in Ioo 0 (t : ℝ), (ω s) ^ (-(1 / (p - 1)))) ^ (1 - 1 / p) := by rfl

theorem conjHardyBradleyConst_def (p q : ℝ) (h ω : ℝ → ℝ≥0∞) :
    conjHardyBradleyConst p q h ω = ⨆ t : Ioi (0 : ℝ), (∫⁻ s in Ioo 0 (t : ℝ), h s) ^ (1 / q) *
      (∫⁻ s in Ioi (t : ℝ), (ω s) ^ (-(1 / (p - 1)))) ^ (1 - 1 / p) := by rfl

@[simp] theorem eHardyOp_of_nonpos (f : ℝ → ℝ≥0∞) {t : ℝ} (ht : t ≤ 0) :
    eHardyOp f t = 0 := by simp [eHardyOp_def, Ioo_eq_empty_of_le ht]

@[simp] theorem eHardyOp_zero (t : ℝ) : eHardyOp 0 t = 0 := by simp [eHardyOp_def]

@[simp] theorem eConjHardyOp_zero (t : ℝ) : eConjHardyOp 0 t = 0 := by simp [eConjHardyOp_def]

@[simp] theorem hardyOp_of_nonpos (f : ℝ → ℝ) {t : ℝ} (ht : t ≤ 0) :
    hardyOp f t = 0 := by simp [hardyOp_def, Ioo_eq_empty_of_le ht]

@[simp] theorem hardyOp_zero (t : ℝ) : hardyOp 0 t = 0 := by simp [hardyOp_def]

@[simp] theorem conjHardyOp_zero (t : ℝ) : conjHardyOp 0 t = 0 := by simp [conjHardyOp_def]

section OperatorAPI
variable {f g : ℝ → ℝ≥0∞}
theorem eHardyOp_mono (hfg : f ≤ g) (t : ℝ) : eHardyOp f t ≤ eHardyOp g t := lintegral_mono hfg

theorem eConjHardyOp_mono (hfg : f ≤ g) (t : ℝ) : eConjHardyOp f t ≤ eConjHardyOp g t :=
  lintegral_mono hfg

theorem eHardyOp_mono_ae (hfg : ∀ᵐ s ∂volume.restrict (Ioi 0), f s ≤ g s) (t : ℝ) :
    eHardyOp f t ≤ eHardyOp g t :=
  lintegral_mono_ae (ae_restrict_of_ae_restrict_of_subset Ioo_subset_Ioi_self hfg)

theorem eHardyOp_congr_ae (hfg : ∀ᵐ s ∂volume.restrict (Ioi 0), f s = g s) (t : ℝ) :
    eHardyOp f t = eHardyOp g t :=
  lintegral_congr_ae (ae_restrict_of_ae_restrict_of_subset Ioo_subset_Ioi_self hfg)

theorem eConjHardyOp_mono_ae (hfg : ∀ᵐ s ∂volume.restrict (Ioi 0), f s ≤ g s) {t : ℝ} (ht : 0 ≤ t) :
    eConjHardyOp f t ≤ eConjHardyOp g t :=
  lintegral_mono_ae (ae_restrict_of_ae_restrict_of_subset (Ioi_subset_Ioi ht) hfg)

theorem eConjHardyOp_congr_ae (hfg : ∀ᵐ s ∂volume.restrict (Ioi 0), f s = g s) {t : ℝ}
    (ht : 0 ≤ t) : eConjHardyOp f t = eConjHardyOp g t :=
  lintegral_congr_ae (ae_restrict_of_ae_restrict_of_subset (Ioi_subset_Ioi ht) hfg)

theorem monotone_eHardyOp (f : ℝ → ℝ≥0∞) : Monotone (eHardyOp f) :=
  fun _ _ hab ↦ lintegral_mono_set (Ioo_subset_Ioo_right hab)

theorem antitone_eConjHardyOp (f : ℝ → ℝ≥0∞) : Antitone (eConjHardyOp f) :=
  fun _ _ hab ↦ lintegral_mono_set (Ioi_subset_Ioi hab)

theorem measurable_eHardyOp (f : ℝ → ℝ≥0∞) : Measurable (eHardyOp f) :=
  (monotone_eHardyOp f).measurable

theorem measurable_eConjHardyOp (f : ℝ → ℝ≥0∞) : Measurable (eConjHardyOp f) :=
  (antitone_eConjHardyOp f).measurable

theorem eHardyOp_const_mul (c : ℝ≥0∞) (hf : AEMeasurable f (volume.restrict (Ioi 0))) (t : ℝ) :
    eHardyOp (fun s ↦ c * f s) t = c * eHardyOp f t :=
  lintegral_const_mul'' c (hf.mono_measure (Measure.restrict_mono Ioo_subset_Ioi_self le_rfl))

theorem eHardyOp_add (hf : AEMeasurable f (volume.restrict (Ioi 0))) (t : ℝ) :
    eHardyOp (fun s ↦ f s + g s) t = eHardyOp f t + eHardyOp g t :=
  lintegral_add_left' (hf.mono_measure (Measure.restrict_mono Ioo_subset_Ioi_self le_rfl)) g

theorem eConjHardyOp_const_mul (c : ℝ≥0∞) (hf : AEMeasurable f (volume.restrict (Ioi 0))) {t : ℝ}
    (ht : 0 ≤ t) : eConjHardyOp (fun s ↦ c * f s) t = c * eConjHardyOp f t :=
  lintegral_const_mul'' c (hf.mono_measure (Measure.restrict_mono (Ioi_subset_Ioi ht) le_rfl))

theorem eConjHardyOp_add (hf : AEMeasurable f (volume.restrict (Ioi 0))) {t : ℝ} (ht : 0 ≤ t) :
    eConjHardyOp (fun s ↦ f s + g s) t = eConjHardyOp f t + eConjHardyOp g t :=
  lintegral_add_left' (hf.mono_measure (Measure.restrict_mono (Ioi_subset_Ioi ht) le_rfl)) g

theorem hardyOp_const_mul (c : ℝ) (u : ℝ → ℝ) (t : ℝ) :
    hardyOp (fun s ↦ c * u s) t = c * hardyOp u t := integral_const_mul c u

theorem conjHardyOp_const_mul (c : ℝ) (u : ℝ → ℝ) (t : ℝ) :
    conjHardyOp (fun s ↦ c * u s) t = c * conjHardyOp u t := integral_const_mul c u

theorem enorm_hardyOp_le_eHardyOp_enorm (u : ℝ → ℝ) (t : ℝ) :
    ‖hardyOp u t‖ₑ ≤ eHardyOp (fun s ↦ ‖u s‖ₑ) t := eNorm_integral_le_lintegral_eNorm u

theorem enorm_conjHardyOp_le_eConjHardyOp_enorm (u : ℝ → ℝ) (t : ℝ) :
    ‖conjHardyOp u t‖ₑ ≤ eConjHardyOp (fun s ↦ ‖u s‖ₑ) t := eNorm_integral_le_lintegral_eNorm u

theorem aemeasurable_dualPowerWeightENNReal {p : ℝ} {ω : ℝ → ℝ≥0∞} {μ : Measure ℝ}
    (hω : AEMeasurable ω μ) : AEMeasurable (dualPowerWeightENNReal p ω) μ := hω.pow_const _
end OperatorAPI

section BradleyConst
variable {p q : ℝ} {h ω : ℝ → ℝ≥0∞}
theorem mul_le_hardyBradleyConst {t : ℝ} (ht : 0 < t) :
    (∫⁻ s in Ioi t, h s) ^ (1 / q) * (∫⁻ s in Ioo 0 t, dualPowerWeightENNReal p ω s) ^ (1 - 1 / p) ≤
      hardyBradleyConst p q h ω := by rw [hardyBradleyConst_def]; exact le_iSup_of_le ⟨t, ht⟩ le_rfl

theorem hardyBradleyConst_le_iff {C : ℝ≥0∞} :
    hardyBradleyConst p q h ω ≤ C ↔ ∀ t : ℝ, 0 < t → (∫⁻ s in Ioi t, h s) ^ (1 / q) *
      (∫⁻ s in Ioo 0 t, dualPowerWeightENNReal p ω s) ^ (1 - 1 / p) ≤ C := by
  rw [hardyBradleyConst_def, iSup_le_iff]; exact Subtype.forall

theorem mul_le_conjHardyBradleyConst {t : ℝ} (ht : 0 < t) :
    (∫⁻ s in Ioo 0 t, h s) ^ (1 / q) * (∫⁻ s in Ioi t, dualPowerWeightENNReal p ω s) ^ (1 - 1 / p) ≤
      conjHardyBradleyConst p q h ω := by
  rw [conjHardyBradleyConst_def]; exact le_iSup_of_le ⟨t, ht⟩ le_rfl

theorem conjHardyBradleyConst_le_iff {C : ℝ≥0∞} :
    conjHardyBradleyConst p q h ω ≤ C ↔ ∀ t : ℝ, 0 < t → (∫⁻ s in Ioo 0 t, h s) ^ (1 / q) *
      (∫⁻ s in Ioi t, dualPowerWeightENNReal p ω s) ^ (1 - 1 / p) ≤ C := by
  rw [conjHardyBradleyConst_def, iSup_le_iff]; exact Subtype.forall
end BradleyConst

/-! ### Section 2: Reciprocal Involution `s ↦ s⁻¹` on `(0, ∞)` -/

private lemma lintegral_image_inv_eq {s : Set ℝ} (hs : MeasurableSet s) (hs0 : s ⊆ Ioi (0 : ℝ))
    (g : ℝ → ℝ≥0∞) : ∫⁻ u in (·⁻¹) '' s, g u = ∫⁻ t in s, g t⁻¹ * ENNReal.ofReal (t⁻¹ ^ 2) := by
  rw [lintegral_image_eq_lintegral_abs_deriv_mul hs
    (fun _ hx ↦ (hasDerivAt_inv (hs0 hx).ne').hasDerivWithinAt) inv_injective.injOn g]
  exact setLIntegral_congr_fun hs fun _ hx ↦ by
    rw [abs_neg, abs_of_pos (inv_pos.mpr (sq_pos_of_pos (hs0 hx))), inv_pow, mul_comm]

private lemma ae_restrict_inv_of_ae {s : Set ℝ} (hs : MeasurableSet s)
    (hs_img : MeasurableSet ((·⁻¹) '' s)) (hs0 : s ⊆ Ioi (0 : ℝ)) {P : ℝ → Prop}
    (hP : ∀ᵐ u ∂volume.restrict ((·⁻¹) '' s), P u) : ∀ᵐ t ∂volume.restrict s, P t⁻¹ := by
  obtain ⟨N, hsub, hN, hN0⟩ := exists_measurable_superset_of_null
    (by rwa [ae_iff, Measure.restrict_apply' hs_img] at hP)
  have hz : ∫⁻ t in s, N.indicator (fun _ ↦ (1 : ℝ≥0∞)) t⁻¹ * ENNReal.ofReal (t⁻¹ ^ 2) = 0 := by
    rw [← lintegral_image_inv_eq hs hs0]
    exact le_antisymm ((setLIntegral_le_lintegral _ _).trans_eq (by simp [hN, hN0])) bot_le
  filter_upwards [(lintegral_eq_zero_iff (((measurable_const.indicator hN).comp measurable_inv).mul
    (ENNReal.measurable_ofReal.comp (measurable_inv.pow_const 2)))).mp hz,
    ae_restrict_mem hs] with t ht hts
  have h1 := (mul_eq_zero.mp ht).resolve_right
    (ENNReal.ofReal_pos.mpr (sq_pos_of_pos (inv_pos.mpr (hs0 hts)))).ne'
  by_contra hnot; simp [indicator_of_mem (hsub ⟨hnot, mem_image_of_mem _ hts⟩)] at h1

private lemma inv_image_Ioi_zero : (fun t : ℝ ↦ t⁻¹) '' Ioi (0 : ℝ) = Ioi (0 : ℝ) :=
  Set.ext fun u ↦ ⟨fun ⟨_, ht, h⟩ ↦ h ▸ inv_pos.mpr ht, fun hu ↦ ⟨u⁻¹, inv_pos.mpr hu, inv_inv u⟩⟩

private lemma inv_image_Ioo {t : ℝ} (ht : 0 < t) : (fun s : ℝ ↦ s⁻¹) '' Ioo (0 : ℝ) t = Ioi t⁻¹ :=
  Set.ext fun u ↦ ⟨fun ⟨_, ⟨h0, h1⟩, h⟩ ↦ h ▸ (inv_lt_inv₀ ht h0).mpr h1,
    fun hu ↦ ⟨u⁻¹, ⟨inv_pos.mpr ((inv_pos.mpr ht).trans hu), inv_lt_of_inv_lt₀ ht hu⟩, inv_inv u⟩⟩

private lemma inv_image_Ioi {t : ℝ} (ht : 0 < t) : (fun s : ℝ ↦ s⁻¹) '' Ioi t = Ioo (0 : ℝ) t⁻¹ :=
  Set.ext fun u ↦ ⟨fun ⟨_, h1, h⟩ ↦ h ▸ ⟨inv_pos.mpr (ht.trans h1),
    (inv_lt_inv₀ (ht.trans h1) ht).mpr h1⟩,
    fun ⟨h0, h1⟩ ↦ ⟨u⁻¹, lt_inv_of_lt_inv₀ h0 h1, inv_inv u⟩⟩

private lemma ae_inv_Ioi_of_ae {P : ℝ → Prop} (hP : ∀ᵐ u ∂volume.restrict (Ioi 0), P u) :
    ∀ᵐ t ∂volume.restrict (Ioi 0), P t⁻¹ :=
  ae_restrict_inv_of_ae measurableSet_Ioi (by rw [inv_image_Ioi_zero]; exact measurableSet_Ioi)
    Subset.rfl (by rwa [inv_image_Ioi_zero])

private lemma aemeasurable_comp_inv {s : Set ℝ} (hs : MeasurableSet s)
    (hs_img : MeasurableSet ((·⁻¹) '' s)) (hs0 : s ⊆ Ioi (0 : ℝ)) {f : ℝ → ℝ≥0∞}
    (hf : AEMeasurable f (volume.restrict ((·⁻¹) '' s))) :
    AEMeasurable (fun t ↦ f t⁻¹) (volume.restrict s) :=
  (hf.measurable_mk.comp measurable_inv).aemeasurable.congr
    (ae_restrict_inv_of_ae hs hs_img hs0 hf.ae_eq_mk.symm)

/-- Reciprocal involution preserves a.e. measurability on `(0, ∞)`. -/
theorem aemeasurable_comp_inv_Ioi {f : ℝ → ℝ≥0∞}
    (hf : AEMeasurable f (volume.restrict (Ioi 0))) :
    AEMeasurable (fun t ↦ f t⁻¹) (volume.restrict (Ioi 0)) :=
  (hf.measurable_mk.comp measurable_inv).aemeasurable.congr (ae_inv_Ioi_of_ae hf.ae_eq_mk.symm)

private lemma aemeasurable_inv_mul_sq {f : ℝ → ℝ≥0∞}
    (hf : AEMeasurable f (volume.restrict (Ioi 0))) :
    AEMeasurable (fun s ↦ f s⁻¹ * ENNReal.ofReal (s⁻¹ ^ 2)) (volume.restrict (Ioi 0)) :=
  (aemeasurable_comp_inv_Ioi hf).mul
    (ENNReal.measurable_ofReal.comp (measurable_inv.pow_const 2)).aemeasurable

/-- Reciprocal change of variables on `(0, ∞)`. -/
theorem lintegral_Ioi_zero_inv_comp (g : ℝ → ℝ≥0∞) :
    ∫⁻ t in Ioi (0 : ℝ), g t⁻¹ * ENNReal.ofReal (t⁻¹ ^ 2) = ∫⁻ s in Ioi (0 : ℝ), g s := by
  simpa only [inv_image_Ioi_zero] using
    (lintegral_image_inv_eq (s := Ioi (0 : ℝ)) measurableSet_Ioi Subset.rfl g).symm

/-- Reciprocal change of variables exchanging `(0, t)` and `(t⁻¹, ∞)` for `t > 0`. -/
theorem lintegral_Ioo_inv_comp {t : ℝ} (ht : 0 < t) (g : ℝ → ℝ≥0∞) :
    ∫⁻ s in Ioo 0 t, g s⁻¹ * ENNReal.ofReal (s⁻¹ ^ 2) = ∫⁻ u in Ioi t⁻¹, g u := by
  simpa only [inv_image_Ioo ht] using
    (lintegral_image_inv_eq (s := Ioo 0 t) measurableSet_Ioo Ioo_subset_Ioi_self g).symm

/-- Reciprocal change of variables exchanging `(t, ∞)` and `(0, t⁻¹)` for `t > 0`. -/
theorem lintegral_Ioi_inv_comp {t : ℝ} (ht : 0 < t) (g : ℝ → ℝ≥0∞) :
    ∫⁻ s in Ioi t, g s⁻¹ * ENNReal.ofReal (s⁻¹ ^ 2) = ∫⁻ u in Ioo 0 t⁻¹, g u := by
  simpa only [inv_image_Ioi ht] using
    (lintegral_image_inv_eq (s := Ioi t) measurableSet_Ioi (Ioi_subset_Ioi ht.le) g).symm

/-- The reciprocal involution intertwines `eHardyOp` and `eConjHardyOp`. -/
theorem eHardyOp_inv_mul_sq (f : ℝ → ℝ≥0∞) {t : ℝ} (ht : 0 < t) :
    eHardyOp (fun s ↦ f s⁻¹ * ENNReal.ofReal (s⁻¹ ^ 2)) t = eConjHardyOp f t⁻¹ :=
  lintegral_Ioo_inv_comp ht f

/-- The reciprocal involution intertwines `eConjHardyOp` and `eHardyOp`. -/
theorem eConjHardyOp_inv_mul_sq (f : ℝ → ℝ≥0∞) {t : ℝ} (ht : 0 < t) :
    eConjHardyOp (fun s ↦ f s⁻¹ * ENNReal.ofReal (s⁻¹ ^ 2)) t = eHardyOp f t⁻¹ :=
  lintegral_Ioi_inv_comp ht f

/-- The reciprocal involution preserves the weighted `L^p` integral. -/
theorem lintegral_Ioi_rpow_mul_inv_weight {p : ℝ} (hp : 1 < p) (f ω : ℝ → ℝ≥0∞) :
    ∫⁻ s in Ioi (0 : ℝ), (f s⁻¹ * ENNReal.ofReal (s⁻¹ ^ 2)) ^ p *
      (ω s⁻¹ * ENNReal.ofReal (s ^ (2 * (p - 1)))) = ∫⁻ u in Ioi (0 : ℝ), f u ^ p * ω u := by
  rw [← lintegral_Ioi_zero_inv_comp (fun u ↦ f u ^ p * ω u)]
  refine setLIntegral_congr_fun measurableSet_Ioi fun s (hs0 : 0 < s) ↦ ?_
  rw [ENNReal.mul_rpow_of_nonneg _ _ (zero_lt_one.trans hp).le,
    ENNReal.ofReal_rpow_of_pos (sq_pos_of_pos (inv_pos.mpr hs0)), mul_mul_mul_comm,
    ← ENNReal.ofReal_mul (Real.rpow_nonneg (sq_nonneg _) _), inv_pow, ← Real.rpow_two s,
    ← Real.rpow_neg hs0.le, ← Real.rpow_mul hs0.le, ← Real.rpow_add hs0,
    show -(2 : ℝ) * p + 2 * (p - 1) = -(2 : ℝ) by ring, Real.rpow_neg hs0.le, Real.rpow_two]

/-- Transforming `(h, ω)` under `s ↦ s⁻¹` maps `hardyBradleyConst` to `conjHardyBradleyConst`. -/
theorem hardyBradleyConst_inv_weights {p q : ℝ} (hp : 1 < p) (h ω : ℝ → ℝ≥0∞) :
    hardyBradleyConst p q (fun t ↦ h t⁻¹ * ENNReal.ofReal (t⁻¹ ^ 2))
      (fun t ↦ ω t⁻¹ * ENNReal.ofReal (t ^ (2 * (p - 1)))) = conjHardyBradleyConst p q h ω := by
  have hp1 := sub_pos.mpr hp
  let e : Ioi (0 : ℝ) ≃ Ioi (0 : ℝ) := ⟨fun t ↦ ⟨t.val⁻¹, inv_pos.mpr t.property⟩,
    fun t ↦ ⟨t.val⁻¹, inv_pos.mpr t.property⟩, fun _ ↦ Subtype.ext (inv_inv _),
    fun _ ↦ Subtype.ext (inv_inv _)⟩
  rw [hardyBradleyConst_def, conjHardyBradleyConst_def, ← e.iSup_comp]
  refine iSup_congr fun ⟨t, ht⟩ ↦ ?_; have ht' := inv_pos.mpr ht
  change (∫⁻ s in Ioi t⁻¹, h s⁻¹ * ENNReal.ofReal (s⁻¹ ^ 2)) ^ (1 / q) *
      (∫⁻ s in Ioo 0 t⁻¹, (ω s⁻¹ * ENNReal.ofReal (s ^ (2 * (p - 1)))) ^ (-(1 / (p - 1)))) ^
        (1 - 1 / p) = _
  rw [lintegral_Ioi_inv_comp ht' h, inv_inv, setLIntegral_congr_fun
    (f := fun s ↦ (ω s⁻¹ * ENNReal.ofReal (s ^ (2 * (p - 1)))) ^ (-(1 / (p - 1))))
    (g := fun s ↦ (ω s⁻¹) ^ (-(1 / (p - 1))) * ENNReal.ofReal (s⁻¹ ^ 2)) measurableSet_Ioo
    fun s hs ↦ by
      have hpos : 0 < s ^ (2 * (p - 1)) := Real.rpow_pos_of_pos hs.1 _
      dsimp only
      rw [ENNReal.rpow_neg, ENNReal.mul_rpow_of_nonneg _ _ (one_div_pos.mpr hp1).le,
        ENNReal.mul_inv (Or.inr (ENNReal.rpow_lt_top_of_nonneg (one_div_pos.mpr hp1).le
          ENNReal.ofReal_ne_top).ne)
          (Or.inr (ENNReal.rpow_pos (ENNReal.ofReal_pos.mpr hpos) ENNReal.ofReal_ne_top).ne'),
        ← ENNReal.rpow_neg, ← ENNReal.rpow_neg, ENNReal.ofReal_rpow_of_pos hpos,
        ← Real.rpow_mul hs.1.le, show 2 * (p - 1) * -(1 / (p - 1)) = -(2 : ℝ) by
          field_simp [hp1.ne'], Real.rpow_neg hs.1.le, Real.rpow_two, inv_pow],
    lintegral_Ioo_inv_comp ht' (fun u ↦ (ω u) ^ (-(1 / (p - 1)))), inv_inv]

/-! ### Section 3: One-Dimensional Monotone-Integral Power Inequalities -/

private lemma lintegral_Ioo_mul_add_rpow_neg_le_of_bounded {σ : ℝ → ℝ≥0∞} {T β ε : ℝ} {M : ℕ}
    (hσ : Measurable σ) (hM : ∀ s, σ s ≤ M) (hT : 0 < T) (hβ1 : β < 1) (hε : 0 < ε) :
    ∫⁻ s in Ioo 0 T, σ s * (ENNReal.ofReal ε + ∫⁻ r in Ioo 0 s, σ r) ^ (-β) ≤
      ENNReal.ofReal (1 / (1 - β)) * (ENNReal.ofReal ε + ∫⁻ s in Ioo 0 T, σ s) ^ (1 - β) := by
  let g := fun s ↦ (σ s).toReal
  have hg_of (s : ℝ) : ENNReal.ofReal (g s) = σ s :=
    ENNReal.ofReal_toReal (ne_top_of_le_ne_top (ENNReal.natCast_ne_top M) (hM s))
  have hI_nn {s : ℝ} (hs : 0 ≤ s) : 0 ≤ ∫ r in (0 : ℝ)..s, g r :=
    intervalIntegral.integral_nonneg hs fun _ _ ↦ ENNReal.toReal_nonneg
  have hg_int : IntegrableOn g (Ioc 0 T) := ⟨hσ.ennreal_toReal.aestronglyMeasurable, by
    rw [HasFiniteIntegral, lintegral_congr fun s ↦ by
      rw [Real.eNorm_eq_ofReal ENNReal.toReal_nonneg, hg_of]]
    exact (lintegral_mono hM).trans_lt <| by
      simpa using ENNReal.mul_lt_top (ENNReal.natCast_lt_top M) ENNReal.ofReal_lt_top⟩
  have hgI := (intervalIntegrable_iff_integrableOn_Ioc_of_le hT.le).mpr hg_int
  let W : ℝ → ℝ := fun t ↦ ε + ∫ r in (0 : ℝ)..t, g r
  let φ : ℝ → ℝ := fun y ↦ y ^ (1 - β) / (1 - β)
  have hW_ac : AbsolutelyContinuousOnInterval W 0 T :=
    ((LipschitzWith.const ε).lipschitzOnWith.absolutelyContinuousOnInterval).add
      (hgI.absolutelyContinuousOnInterval_intervalIntegral (by simp [hT.le]))
  have hW_pos {t : ℝ} (ht : t ∈ uIcc 0 T) : 0 < W t := by
    rw [uIcc_of_le hT.le] at ht; linarith [hI_nn ht.1]
  have hW_eq {s : ℝ} (hs : s ∈ Icc (0 : ℝ) T) :
      ENNReal.ofReal (∫ r in (0 : ℝ)..s, g r) = ∫⁻ r in Ioo 0 s, σ r := by
    rw [intervalIntegral.integral_of_le hs.1,
      ofReal_integral_eq_lintegral_ofReal (hg_int.mono_set (Ioc_subset_Ioc_right hs.2))
        (ae_of_all _ fun _ ↦ ENNReal.toReal_nonneg),
      setLIntegral_congr Ioo_ae_eq_Ioc.symm, lintegral_congr hg_of]
  rw [show ∫⁻ s in Ioo 0 T, σ s * (ENNReal.ofReal ε + ∫⁻ r in Ioo 0 s, σ r) ^ (-β) =
      ENNReal.ofReal (∫ s in (0 : ℝ)..T, g s * (W s) ^ (-β)) by
    have hcont : ContinuousOn (fun s ↦ (W s) ^ (-β)) (Icc 0 T) :=
      (by simpa [uIcc_of_le hT.le] using hW_ac.continuousOn : ContinuousOn W (Icc 0 T)).rpow_const
        fun s hs ↦ Or.inl (hW_pos (by rwa [uIcc_of_le hT.le])).ne'
    rw [intervalIntegral.integral_of_le hT.le, ofReal_integral_eq_lintegral_ofReal
      (hg_int.mul_continuousOn_of_subset hcont measurableSet_Ioc isCompact_Icc Ioc_subset_Icc_self)
      (ae_restrict_of_forall_mem measurableSet_Ioc fun _ hs ↦
        mul_nonneg ENNReal.toReal_nonneg (Real.rpow_nonneg (by linarith [hI_nn hs.1.le]) _)),
      setLIntegral_congr Ioo_ae_eq_Ioc]
    exact setLIntegral_congr_fun measurableSet_Ioc fun s hs ↦ by
      rw [ENNReal.ofReal_mul ENNReal.toReal_nonneg, hg_of,
        ← ENNReal.ofReal_rpow_of_pos (by linarith [hI_nn hs.1.le]),
        ENNReal.ofReal_add hε.le (hI_nn hs.1.le), hW_eq ⟨hs.1.le, hs.2⟩],
    ← hW_eq ⟨hT.le, le_rfl⟩, ← ENNReal.ofReal_add hε.le (hI_nn hT.le),
    ENNReal.ofReal_rpow_of_pos (by linarith [hI_nn hT.le]),
    ← ENNReal.ofReal_mul (div_nonneg zero_le_one (sub_pos.mpr hβ1).le)]
  refine ENNReal.ofReal_le_ofReal ?_
  have hcomp_ac : AbsolutelyContinuousOnInterval (φ ∘ W) 0 T :=
    hW_ac.comp_of_contDiffAt fun _ ⟨t, ht, hEq⟩ ↦ hEq ▸
      (Real.contDiffAt_rpow_const (p := 1 - β) (n := 1) (Or.inl (hW_pos ht).ne')).div_const _
  rw [hcomp_ac.integral_eq_sub_of_ae_hasDerivAt (by
    filter_upwards [hgI.ae_hasDerivAt_integral] with t ht hmem
    have hφ' : HasDerivAt φ ((W t) ^ (-β)) (W t) := by
      convert (Real.hasDerivAt_rpow_const (p := 1 - β)
        (Or.inl (hW_pos (uIoc_subset_uIcc hmem)).ne')).div_const (1 - β) using 1
      field_simp [(sub_pos.mpr hβ1).ne']; ring_nf
    simpa [Function.comp_apply, mul_comm] using
      hφ'.comp t ((ht (uIoc_subset_uIcc hmem) 0 left_mem_uIcc).const_add ε))]
  refine (sub_le_self _ ?_).trans_eq (by simp [W, φ, div_eq_mul_inv, mul_comm])
  simpa [W, φ] using div_nonneg (Real.rpow_nonneg hε.le (1 - β)) (sub_pos.mpr hβ1).le

/-- **1D monotone-integral power inequality on `(0, T)`** for `0 < T` and `0 < β < 1`. -/
theorem lintegral_Ioo_mul_setLIntegral_Ioo_rpow_neg_le {σ : ℝ → ℝ≥0∞} {T β : ℝ}
    (hσ : AEMeasurable σ (volume.restrict (Ioo 0 T))) (hT : 0 < T) (hβ0 : 0 < β) (hβ1 : β < 1) :
    ∫⁻ s in Ioo 0 T, σ s * (∫⁻ r in Ioo 0 s, σ r) ^ (-β) ≤
      ENNReal.ofReal (1 / (1 - β)) * (∫⁻ s in Ioo 0 T, σ s) ^ (1 - β) := by
  let σ' := hσ.mk σ
  have hW_eq (s : ℝ) (hs : s ≤ T) : ∫⁻ r in Ioo 0 s, σ r = ∫⁻ r in Ioo 0 s, σ' r :=
    lintegral_congr_ae (ae_restrict_of_ae_restrict_of_subset (Ioo_subset_Ioo_right hs) hσ.ae_eq_mk)
  rw [show ∫⁻ s in Ioo 0 T, σ s * (∫⁻ r in Ioo 0 s, σ r) ^ (-β) =
      ∫⁻ s in Ioo 0 T, σ' s * (∫⁻ r in Ioo 0 s, σ' r) ^ (-β) from lintegral_congr_ae (by
        filter_upwards [hσ.ae_eq_mk, ae_restrict_mem measurableSet_Ioo] with s hs hm
        rw [hs, hW_eq s hm.2.le]), hW_eq T le_rfl]
  let σn : ℕ → ℝ → ℝ≥0∞ := fun n s ↦ min (σ' s) n; let ε : ℕ → ℝ := fun n ↦ (n + 1 : ℝ)⁻¹
  have hσn_m (n : ℕ) : Measurable (σn n) := hσ.measurable_mk.min measurable_const
  have hσn_mono : Monotone σn := fun _ _ h _ ↦ min_le_min_left _ (Nat.cast_le.mpr h)
  have hσn_sup (s : ℝ) : ⨆ n : ℕ, σn n s = σ' s := by
    rw [← inf_iSup_eq, ENNReal.iSup_natCast, inf_top_eq]
  have hε_lim : Tendsto (fun n : ℕ ↦ ENNReal.ofReal (ε n)) atTop (𝓝 0) := by
    simpa only [ε, Function.comp_def, ENNReal.ofReal_zero, one_div] using
      (ENNReal.continuous_ofReal.tendsto 0).comp tendsto_one_div_add_atTop_nhds_zero_nat
  have hR_lim : Tendsto (fun n ↦ ENNReal.ofReal (1 / (1 - β)) *
      (ENNReal.ofReal (ε n) + ∫⁻ s in Ioo 0 T, σ' s) ^ (1 - β)) atTop
      (𝓝 (ENNReal.ofReal (1 / (1 - β)) * (∫⁻ s in Ioo 0 T, σ' s) ^ (1 - β))) :=
    ENNReal.Tendsto.const_mul ((ENNReal.continuous_rpow_const.tendsto _).comp <| by
      simpa only [zero_add] using hε_lim.add tendsto_const_nhds) (Or.inr ENNReal.ofReal_ne_top)
  have hle_liminf (s : ℝ) :
      σ' s * (∫⁻ r in Ioo 0 s, σ' r) ^ (-β) ≤
        liminf (fun n ↦ σn n s * (ENNReal.ofReal (ε n) + ∫⁻ r in Ioo 0 s, σn n r) ^ (-β))
          atTop := by
    set W := ∫⁻ r in Ioo 0 s, σ' r with hWdef
    rcases eq_or_ne (σ' s) 0 with h0 | h0; · simp [h0]
    rcases eq_or_ne W ⊤ with htop | htop
    · simp [htop, ENNReal.top_rpow_of_neg (neg_lt_zero.mpr hβ0)]
    have hW_lim : Tendsto (fun n ↦ ENNReal.ofReal (ε n) + ∫⁻ r in Ioo 0 s, σn n r)
        atTop (𝓝 W) := by
      have hsup : ⨆ n : ℕ, ∫⁻ r in Ioo 0 s, σn n r = W := by
        rw [hWdef, ← lintegral_iSup hσn_m hσn_mono, lintegral_congr hσn_sup]
      simpa only [zero_add] using
        hε_lim.add (hsup ▸ tendsto_atTop_iSup fun _ _ h ↦ lintegral_mono (hσn_mono h))
    have hlim : Tendsto (fun n ↦ σn n s * (ENNReal.ofReal (ε n) + ∫⁻ r in Ioo 0 s, σn n r) ^ (-β))
        atTop (𝓝 (σ' s * W ^ (-β))) :=
      ENNReal.Tendsto.mul (hσn_sup s ▸ tendsto_atTop_iSup fun _ _ h ↦ hσn_mono h s) (Or.inl h0)
        ((ENNReal.continuous_rpow_const.tendsto W).comp hW_lim) (Or.inl <|
          ENNReal.rpow_eq_zero_iff.not.mpr (by simp [htop, (neg_lt_zero.mpr hβ0).not_gt]))
    exact hlim.liminf_eq.ge
  calc ∫⁻ s in Ioo 0 T, σ' s * (∫⁻ r in Ioo 0 s, σ' r) ^ (-β)
      ≤ ∫⁻ s in Ioo 0 T,
          liminf (fun n ↦ σn n s * (ENNReal.ofReal (ε n) + ∫⁻ r in Ioo 0 s, σn n r) ^ (-β))
            atTop :=
        lintegral_mono hle_liminf
    _ ≤ liminf (fun n ↦ ∫⁻ s in Ioo 0 T,
          σn n s * (ENNReal.ofReal (ε n) + ∫⁻ r in Ioo 0 s, σn n r) ^ (-β)) atTop :=
        lintegral_liminf_le fun n ↦
          (hσn_m n).mul ((measurable_const.add (measurable_eHardyOp (σn n))).pow_const _)
    _ ≤ liminf (fun n ↦ ENNReal.ofReal (1 / (1 - β)) *
          (ENNReal.ofReal (ε n) + ∫⁻ s in Ioo 0 T, σ' s) ^ (1 - β)) atTop :=
        liminf_le_liminf (Eventually.of_forall fun n ↦
          (lintegral_Ioo_mul_add_rpow_neg_le_of_bounded (hσn_m n) (fun _ ↦ min_le_right _ _)
            hT hβ1 (by positivity)).trans (by gcongr with s; exact min_le_left _ _))
    _ = ENNReal.ofReal (1 / (1 - β)) * (∫⁻ s in Ioo 0 T, σ' s) ^ (1 - β) :=
        hR_lim.liminf_eq

/-- **Dual tail monotone-integral power inequality on `(s, ∞)`**. -/
theorem lintegral_Ioi_mul_setLIntegral_Ioi_rpow_neg_le {h : ℝ → ℝ≥0∞} {s β : ℝ}
    (hh : AEMeasurable h (volume.restrict (Ioi s))) (hs : 0 < s) (hβ0 : 0 < β) (hβ1 : β < 1) :
    ∫⁻ t in Ioi s, h t * (∫⁻ r in Ioi t, h r) ^ (-β) ≤
      ENNReal.ofReal (1 / (1 - β)) * (∫⁻ t in Ioi s, h t) ^ (1 - β) := by
  let σ : ℝ → ℝ≥0∞ := fun u ↦ h u⁻¹ * ENNReal.ofReal (u⁻¹ ^ 2); have hs' := inv_pos.mpr hs
  have hσ_m : AEMeasurable σ (volume.restrict (Ioo 0 s⁻¹)) :=
    (aemeasurable_comp_inv measurableSet_Ioo (by rw [inv_image_Ioo hs', inv_inv]; exact
      measurableSet_Ioi) Ioo_subset_Ioi_self (by rwa [inv_image_Ioo hs', inv_inv])).mul
      (ENNReal.measurable_ofReal.comp (measurable_inv.pow_const 2)).aemeasurable
  rw [show ∫⁻ t in Ioi s, h t * (∫⁻ r in Ioi t, h r) ^ (-β) =
      ∫⁻ u in Ioo 0 s⁻¹, σ u * (∫⁻ r in Ioo 0 u, σ r) ^ (-β) by
    have h1 := lintegral_Ioo_inv_comp hs' (fun t ↦ h t * (∫⁻ r in Ioi t, h r) ^ (-β))
    rw [inv_inv] at h1; rw [← h1]
    exact setLIntegral_congr_fun measurableSet_Ioo fun u hu ↦ by
      rw [lintegral_Ioo_inv_comp hu.1 h]; simp only [σ, mul_assoc, mul_comm, mul_left_comm],
    show ∫⁻ t in Ioi s, h t = ∫⁻ u in Ioo 0 s⁻¹, σ u by
      simpa only [inv_inv] using (lintegral_Ioo_inv_comp hs' h).symm]
  exact lintegral_Ioo_mul_setLIntegral_Ioo_rpow_neg_le hσ_m hs' hβ0 hβ1

/-! ### Section 4: Local Integrability Consequences of Finite Bradley Constants -/

private lemma lt_top_of_rpow_mul_rpow_lt_top {a b C : ℝ≥0∞} {r s : ℝ}
    (hr : 0 < r) (hs : 0 < s) (ha : 0 < a) (hC : C < ⊤) (hle : a ^ r * b ^ s ≤ C) : b < ⊤ := by
  by_contra hb; rw [not_lt_top_iff] at hb
  exact hC.ne (top_unique ((by rw [hb, ENNReal.top_rpow_of_pos hs, ENNReal.mul_top
    ((ENNReal.rpow_eq_zero_iff_of_pos hr).not.mpr ha.ne')] : a ^ r * b ^ s = ⊤) ▸ hle))

private lemma setLIntegral_pos_of_ae_pos {s : Set ℝ} (hs : 0 < volume s) {g : ℝ → ℝ≥0∞}
    (hg : AEMeasurable g (volume.restrict s)) (hpos : ∀ᵐ x ∂volume.restrict s, 0 < g x) :
    0 < ∫⁻ x in s, g x := pos_iff_ne_zero.mpr fun h0 ↦ hs.ne' <| by
  have hbot : ∀ᵐ x ∂volume.restrict s, False :=
    (hpos.and ((lintegral_eq_zero_iff' hg).mp h0)).mono fun _ ⟨h1, h2⟩ ↦ h1.ne' h2
  simpa [ae_iff] using hbot

private lemma Ioi_eq_iUnion_add (a : ℝ) : Ioi a = ⋃ n : ℕ, Ioi (a + (n + 1 : ℝ)⁻¹) :=
  Set.ext fun x ↦ by
    simp only [mem_Ioi, mem_iUnion]
    exact ⟨fun hx ↦ let ⟨n, hn⟩ := exists_nat_one_div_lt (sub_pos.mpr hx)
      ⟨n, by simp only [one_div] at hn; linarith⟩,
      fun ⟨_, hn⟩ ↦ lt_trans (lt_add_of_pos_right a (by positivity)) hn⟩

private lemma exists_setLIntegral_Ioi_pos {h : ℝ → ℝ≥0∞}
    (hh_pos : 0 < ∫⁻ t in Ioi (0 : ℝ), h t) : ∃ t > 0, 0 < ∫⁻ s in Ioi t, h s := by
  by_contra hnone; push Not at hnone
  have hn0 (n : ℕ) : ∫⁻ s in Ioi ((n + 1 : ℝ)⁻¹), h s = 0 :=
    nonpos_iff_eq_zero.mp (hnone _ (by positivity))
  exact hh_pos.ne'
    (le_antisymm (Ioi_eq_iUnion_add 0 ▸ (lintegral_iUnion_le _ _).trans_eq (by simp [hn0])) bot_le)

section LocalIntegrability
variable {p q : ℝ} {h ω : ℝ → ℝ≥0∞}
/-- Local integrability of `ω^(-1/(p-1))` on `(0, t)` when `hardyBradleyConst < ⊤`. -/
theorem setLIntegral_Ioo_dualPowerWeight_lt_top_of_hardyBradleyConst_lt_top (hp : 1 < p)
    (hq : 0 < q) (hB : hardyBradleyConst p q h ω < ⊤) {t : ℝ} (ht : 0 < t)
    (hh_pos : 0 < ∫⁻ s in Ioi t, h s) : ∫⁻ s in Ioo 0 t, dualPowerWeightENNReal p ω s < ⊤ :=
  lt_top_of_rpow_mul_rpow_lt_top (one_div_pos.mpr hq)
    (sub_pos.mpr ((div_lt_one (zero_lt_one.trans hp)).mpr hp)) hh_pos hB
    (mul_le_hardyBradleyConst ht)

/-- Integrability of `h` on `(t, ∞)` when `hardyBradleyConst < ⊤` & `∫_(0,t) ω^(-1/(p-1)) > 0`. -/
theorem setLIntegral_Ioi_lt_top_of_hardyBradleyConst_lt_top (hp : 1 < p) (hq : 0 < q)
    (hB : hardyBradleyConst p q h ω < ⊤) {t : ℝ} (ht : 0 < t)
    (hW_pos : 0 < ∫⁻ s in Ioo 0 t, dualPowerWeightENNReal p ω s) : ∫⁻ s in Ioi t, h s < ⊤ :=
  lt_top_of_rpow_mul_rpow_lt_top (sub_pos.mpr ((div_lt_one (zero_lt_one.trans hp)).mpr hp))
    (one_div_pos.mpr hq) hW_pos hB (by rw [mul_comm]; exact mul_le_hardyBradleyConst ht)

/-- Existence of `t > 0` with `∫_(0,t) ω^(-1/(p-1)) < ⊤` when `hardyBradleyConst < ⊤`. -/
theorem exists_setLIntegral_Ioo_dualPowerWeight_lt_top_of_hardyBradleyConst_lt_top (hp : 1 < p)
    (hq : 0 < q) (hB : hardyBradleyConst p q h ω < ⊤) (hh_pos : 0 < ∫⁻ t in Ioi (0 : ℝ), h t) :
    ∃ t > 0, ∫⁻ s in Ioo 0 t, dualPowerWeightENNReal p ω s < ⊤ :=
  let ⟨t, ht, hp'⟩ := exists_setLIntegral_Ioi_pos hh_pos
  ⟨t, ht, setLIntegral_Ioo_dualPowerWeight_lt_top_of_hardyBradleyConst_lt_top hp hq hB ht hp'⟩

/-- If `hardyBradleyConst < ⊤` and `h > 0` a.e., then `ω^(-1/(p-1))` is integrable on `(0, t)`. -/
theorem setLIntegral_Ioo_dualPowerWeight_lt_top_forall_of_ae_pos (hp : 1 < p) (hq : 0 < q)
    (hh : AEMeasurable h (volume.restrict (Ioi 0)))
    (hh_pos : ∀ᵐ t ∂volume.restrict (Ioi 0), 0 < h t)
    (hB : hardyBradleyConst p q h ω < ⊤) {t : ℝ} (ht : 0 < t) :
    ∫⁻ s in Ioo 0 t, dualPowerWeightENNReal p ω s < ⊤ :=
  setLIntegral_Ioo_dualPowerWeight_lt_top_of_hardyBradleyConst_lt_top hp hq hB ht
    (setLIntegral_pos_of_ae_pos (by simp)
      (hh.mono_measure (Measure.restrict_mono (Ioi_subset_Ioi ht.le) le_rfl))
      (ae_restrict_of_ae_restrict_of_subset (Ioi_subset_Ioi ht.le) hh_pos))

/-- If `hardyBradleyConst < ⊤` and `ω < ⊤` a.e., then `h` is integrable on `(t, ∞)`. -/
theorem setLIntegral_Ioi_lt_top_forall_of_ae_lt_top (hp : 1 < p) (hq : 0 < q)
    (hω : AEMeasurable ω (volume.restrict (Ioi 0)))
    (hω_lt : ∀ᵐ t ∂volume.restrict (Ioi 0), ω t < ⊤)
    (hB : hardyBradleyConst p q h ω < ⊤) {t : ℝ} (ht : 0 < t) : ∫⁻ s in Ioi t, h s < ⊤ :=
  setLIntegral_Ioi_lt_top_of_hardyBradleyConst_lt_top hp hq hB ht
    (setLIntegral_pos_of_ae_pos (by simp [ht])
      ((aemeasurable_dualPowerWeightENNReal (p := p) hω).mono_measure
        (Measure.restrict_mono Ioo_subset_Ioi_self le_rfl))
      ((ae_restrict_of_ae_restrict_of_subset Ioo_subset_Ioi_self hω_lt).mono fun _ hlt ↦ by
        rw [dualPowerWeightENNReal_def, ENNReal.rpow_neg]
        exact ENNReal.inv_pos.mpr
          (ENNReal.rpow_lt_top_of_nonneg (one_div_pos.mpr (sub_pos.mpr hp)).le hlt.ne).ne))

/-- Tail integrability of `ω^(-1/(p-1))` on `(t, ∞)` when `conjHardyBradleyConst < ⊤`. -/
theorem setLIntegral_Ioi_dualPowerWeight_lt_top_of_conjHardyBradleyConst_lt_top (hp : 1 < p)
    (hq : 0 < q) (hB : conjHardyBradleyConst p q h ω < ⊤) {t : ℝ} (ht : 0 < t)
    (hh_pos : 0 < ∫⁻ s in Ioo 0 t, h s) : ∫⁻ s in Ioi t, dualPowerWeightENNReal p ω s < ⊤ :=
  lt_top_of_rpow_mul_rpow_lt_top (one_div_pos.mpr hq)
    (sub_pos.mpr ((div_lt_one (zero_lt_one.trans hp)).mpr hp)) hh_pos hB
    (mul_le_conjHardyBradleyConst ht)

/-- Local integrability of `h` on `(0, t)` when `conjHardyBradleyConst < ⊤`. -/
theorem setLIntegral_Ioo_lt_top_of_conjHardyBradleyConst_lt_top (hp : 1 < p) (hq : 0 < q)
    (hB : conjHardyBradleyConst p q h ω < ⊤) {t : ℝ} (ht : 0 < t)
    (hW_pos : 0 < ∫⁻ s in Ioi t, dualPowerWeightENNReal p ω s) : ∫⁻ s in Ioo 0 t, h s < ⊤ :=
  lt_top_of_rpow_mul_rpow_lt_top (sub_pos.mpr ((div_lt_one (zero_lt_one.trans hp)).mpr hp))
    (one_div_pos.mpr hq) hW_pos hB (by rw [mul_comm]; exact mul_le_conjHardyBradleyConst ht)

/-- Existence of `t > 0` with `∫_(t,∞) ω^(-1/(p-1)) < ⊤` when `conjHardyBradleyConst < ⊤`. -/
theorem exists_setLIntegral_Ioi_dualPowerWeight_lt_top_of_conjHardyBradleyConst_lt_top (hp : 1 < p)
    (hq : 0 < q) (hB : conjHardyBradleyConst p q h ω < ⊤) (hh_pos : 0 < ∫⁻ t in Ioi (0 : ℝ), h t) :
    ∃ t > 0, ∫⁻ s in Ioi t, dualPowerWeightENNReal p ω s < ⊤ := by
  rw [← lintegral_Ioi_zero_inv_comp h] at hh_pos
  obtain ⟨u, hu, hpos⟩ := exists_setLIntegral_Ioi_pos hh_pos
  rw [lintegral_Ioi_inv_comp hu h] at hpos
  exact ⟨u⁻¹, inv_pos.mpr hu,
    setLIntegral_Ioi_dualPowerWeight_lt_top_of_conjHardyBradleyConst_lt_top hp hq hB
      (inv_pos.mpr hu) hpos⟩
end LocalIntegrability

/-! ### Section 5: Bradley's Theorem (1978) for the Forward Hardy Operator (`1 < p ≤ q < ∞`) -/

section BradleyForward
variable {p q : ℝ} {h ω : ℝ → ℝ≥0∞}

private lemma ae_of_downward_closed {D : Set ℝ} (hDm : MeasurableSet D) (hDsub : D ⊆ Ioi (0 : ℝ))
    (hDdown : ∀ t ∈ D, Ioo 0 t ⊆ D) {P : ℝ → Prop}
    (hP : ∀ t ∈ D, ∀ᵐ s ∂volume.restrict (Ioo 0 t), P s) :
    ∀ᵐ s ∂volume.restrict D, P s := by
  rw [ae_iff, Measure.restrict_apply' hDm]
  let M : Set ℝ := {s ∈ D | ∀ t ∈ D, t ≤ s}
  refine measure_mono_null (t := M ∪ ⋃ r : {r : ℚ // (r : ℝ) ∈ D}, {s | ¬ P s} ∩ Ioo 0 (r.val : ℝ))
    (fun s ⟨hsP, hsD⟩ ↦ by
      by_cases hmax : ∀ t ∈ D, t ≤ s
      · exact Or.inl ⟨hsD, hmax⟩
      · push Not at hmax; obtain ⟨t, htD, hst⟩ := hmax
        obtain ⟨r, hsr, hrt⟩ := exists_rat_btwn hst
        exact Or.inr (mem_iUnion.mpr ⟨⟨r, hDdown t htD ⟨(hDsub hsD).trans hsr, hrt⟩⟩,
          hsP, hDsub hsD, hsr⟩))
    (measure_union_null ((Set.Subsingleton.countable fun _ (hx : _ ∈ M) _ (hy : _ ∈ M) ↦
      le_antisymm (hy.2 _ hx.1) (hx.2 _ hy.1)).measure_zero _)
      (measure_iUnion_null fun r ↦ by
        have := hP r.val r.property; rwa [ae_iff,
          Measure.restrict_apply' measurableSet_Ioo] at this))

/-- When `hardyBradleyConst p q h ω < ⊤`, the outer weight `h` vanishes a.e. outside
`{t > 0 | ∫⁻ s in (0, t), ω(s)^(-1/(p - 1)) < ⊤}`. -/
theorem setLIntegral_Ioi_sdiff_dualPowerWeight_lt_top_eq_zero (hp : 1 < p) (hq : 0 < q)
    (hB : hardyBradleyConst p q h ω < ⊤) :
    ∫⁻ t in Ioi (0 : ℝ) \ {t ∈ Ioi (0 : ℝ) | ∫⁻ s in Ioo 0 t, dualPowerWeightENNReal p ω s < ⊤},
      h t = 0 := by
  set S : Set ℝ := {t ∈ Ioi (0 : ℝ) | ∫⁻ s in Ioo 0 t, dualPowerWeightENNReal p ω s < ⊤}
  by_cases hne : (Ioi (0 : ℝ) \ S).Nonempty
  · have hbdd : BddBelow (Ioi (0 : ℝ) \ S) := ⟨0, fun _ hx ↦ le_of_lt hx.1⟩
    set a := sInf (Ioi (0 : ℝ) \ S)
    have hH_gt (t : ℝ) (ht : a < t) : ∫⁻ s in Ioi t, h s = 0 := by
      obtain ⟨u, hu, hut⟩ := (csInf_lt_iff hbdd hne).mp ht; by_contra hHne
      exact (setLIntegral_Ioo_dualPowerWeight_lt_top_of_hardyBradleyConst_lt_top hp hq hB
        (lt_of_le_of_lt (le_csInf hne fun _ hx ↦ le_of_lt hx.1) ht)
        (pos_iff_ne_zero.mpr hHne)).ne (top_unique ((by_contra fun hlt ↦ hu.2
          ⟨hu.1, lt_top_iff_ne_top.mpr hlt⟩ : ∫⁻ s in Ioo 0 u, _ = ⊤) ▸ monotone_eHardyOp _ hut.le))
    have hn0 (n : ℕ) : ∫⁻ t in Ioi (a + (n + 1 : ℝ)⁻¹), h t = 0 :=
      hH_gt _ (lt_add_of_pos_right a (by positivity))
    exact le_antisymm ((lintegral_mono_set fun _ hx ↦ csInf_le hbdd hx).trans
      ((setLIntegral_congr Ioi_ae_eq_Ici.symm).trans_le
        ((Ioi_eq_iUnion_add a ▸ lintegral_iUnion_le _ _).trans_eq (by simp [hn0])))) bot_le
  · rw [not_nonempty_iff_eq_empty.mp hne, setLIntegral_empty]

/-- On `{t > 0 | ∫⁻ s in (0, t), ω(s)^(-1/(p - 1)) < ⊤}`, the weight `ω` is strictly positive
almost everywhere. -/
theorem ae_pos_of_setLIntegral_Ioo_dualPowerWeight_lt_top (hp : 1 < p)
    (hω : AEMeasurable ω (volume.restrict (Ioi 0))) :
    ∀ᵐ s ∂volume.restrict {t ∈ Ioi (0 : ℝ) | ∫⁻ r in Ioo 0 t, dualPowerWeightENNReal p ω r < ⊤},
      0 < ω s := by
  have hSm : MeasurableSet {t ∈ Ioi (0 : ℝ) | ∫⁻ r in Ioo 0 t, dualPowerWeightENNReal p ω r < ⊤} :=
    measurableSet_Ioi.inter
      (measurableSet_lt (measurable_eHardyOp (dualPowerWeightENNReal p ω)) measurable_const)
  refine ae_of_downward_closed hSm (fun _ ht ↦ ht.1)
    (fun _ ht _ hs ↦ ⟨hs.1, (monotone_eHardyOp _ hs.2.le).trans_lt ht.2⟩) fun t ht ↦ ?_
  have hlt := ae_lt_top' ((aemeasurable_dualPowerWeightENNReal (p := p) hω).mono_measure
    (Measure.restrict_mono Ioo_subset_Ioi_self le_rfl)) ht.2.ne
  refine hlt.mono fun s hs ↦ pos_iff_ne_zero.mpr fun h0 ↦ hs.ne ?_
  simp only [dualPowerWeightENNReal_def, h0]
  exact ENNReal.zero_rpow_of_neg (neg_lt_zero.mpr (one_div_pos.mpr (sub_pos.mpr hp)))

/-- On `{t > 0 | ∫⁻ s in (0, t), ω(s)^(-1/(p - 1)) = 0}`, the weight `ω` equals `⊤` almost
everywhere. -/
theorem ae_eq_top_of_setLIntegral_Ioo_dualPowerWeight_eq_zero (hp : 1 < p)
    (hω : AEMeasurable ω (volume.restrict (Ioi 0))) :
    ∀ᵐ s ∂volume.restrict {t ∈ Ioi (0 : ℝ) | ∫⁻ r in Ioo 0 t, dualPowerWeightENNReal p ω r = 0},
      ω s = ⊤ := by
  have hQm : MeasurableSet {t ∈ Ioi (0 : ℝ) | ∫⁻ r in Ioo 0 t, dualPowerWeightENNReal p ω r = 0} :=
    measurableSet_Ioi.inter
      (measurableSet_eq_fun (measurable_eHardyOp (dualPowerWeightENNReal p ω)) measurable_const)
  refine ae_of_downward_closed hQm (fun _ ht ↦ ht.1)
    (fun _ ht _ hs ↦ ⟨hs.1, le_antisymm ((monotone_eHardyOp _ hs.2.le).trans_eq ht.2) bot_le⟩)
    fun t ht ↦ ?_
  have h0 := (lintegral_eq_zero_iff' ((aemeasurable_dualPowerWeightENNReal (p := p) hω).mono_measure
    (Measure.restrict_mono Ioo_subset_Ioi_self le_rfl))).mp ht.2
  refine h0.mono fun s hs ↦ ?_
  simp only [dualPowerWeightENNReal_def, Pi.zero_apply] at hs
  rw [ENNReal.rpow_eq_zero_iff] at hs
  rcases hs with ⟨_, hlt⟩ | ⟨htop, _⟩
  · exact absurd hlt (neg_lt_zero.mpr (one_div_pos.mpr (sub_pos.mpr hp))).not_gt
  · exact htop

/-- If `∫⁻ s in (0, ∞), f(s)^p * ω(s) < ⊤` (`p > 0`), then `f(s) = 0` a.e. on `{s | ω(s) = ⊤}`. -/
theorem ae_eq_zero_of_lintegral_rpow_mul_lt_top {f : ℝ → ℝ≥0∞} (hp0 : 0 < p)
    (hω : AEMeasurable ω (volume.restrict (Ioi 0))) (hf : AEMeasurable f (volume.restrict (Ioi 0)))
    (hf_fin : ∫⁻ s in Ioi (0 : ℝ), f s ^ p * ω s < ⊤) :
    ∀ᵐ s ∂volume.restrict (Ioi 0), ω s = ⊤ → f s = 0 :=
  (ae_lt_top' ((hf.pow_const p).mul hω) hf_fin.ne).mono fun s hs htop ↦ by
    by_contra hf0
    have hfp : f s ^ p ≠ 0 := (ENNReal.rpow_eq_zero_iff_of_pos hp0).not.mpr hf0
    exact hs.ne (show f s ^ p * ω s = ⊤ by rw [htop, ENNReal.mul_top hfp])

private lemma setLIntegral_Ioi_W_pos_eq_zero_of_B_eq_zero (hp : 1 < p) (hq : 0 < q)
    (hB0 : hardyBradleyConst p q h ω = 0) :
    ∫⁻ t in {t ∈ Ioi (0 : ℝ) | 0 < ∫⁻ s in Ioo 0 t, dualPowerWeightENNReal p ω s}, h t = 0 := by
  set P : Set ℝ := {t ∈ Ioi (0 : ℝ) | 0 < ∫⁻ s in Ioo 0 t, dualPowerWeightENNReal p ω s}
  have hp0 := zero_lt_one.trans hp; have h1p := sub_pos.mpr ((div_lt_one hp0).mpr hp)
  by_cases hne : P.Nonempty
  · have hbdd : BddBelow P := ⟨0, fun _ hx ↦ le_of_lt hx.1⟩; set a := sInf P
    have hH_gt (t : ℝ) (ht : a < t) : ∫⁻ s in Ioi t, h s = 0 := by
      obtain ⟨u, hu, hut⟩ := (csInf_lt_iff hbdd hne).mp ht
      have h0 := (mul_eq_zero.mp (le_antisymm ((mul_le_hardyBradleyConst hu.1).trans_eq hB0)
        bot_le)).resolve_right ((ENNReal.rpow_eq_zero_iff_of_pos h1p).not.mpr hu.2.ne')
      exact le_antisymm ((lintegral_mono_set (Ioi_subset_Ioi hut.le)).trans_eq
        ((ENNReal.rpow_eq_zero_iff_of_pos (one_div_pos.mpr hq)).mp h0)) bot_le
    have hn0 (n : ℕ) : ∫⁻ t in Ioi (a + (n + 1 : ℝ)⁻¹), h t = 0 :=
      hH_gt _ (lt_add_of_pos_right a (by positivity))
    exact le_antisymm ((lintegral_mono_set fun _ hx ↦ csInf_le hbdd hx).trans
      ((setLIntegral_congr Ioi_ae_eq_Ici.symm).trans_le
        ((Ioi_eq_iUnion_add a ▸ lintegral_iUnion_le _ _).trans_eq (by simp [hn0])))) bot_le
  · rw [not_nonempty_iff_eq_empty.mp hne, setLIntegral_empty]

private lemma eHardyOp_le_holder_power (hp : 1 < p) {f : ℝ → ℝ≥0∞}
    (hω : AEMeasurable ω (volume.restrict (Ioi 0)))
    (hf : AEMeasurable f (volume.restrict (Ioi 0)))
    (hfω : ∀ᵐ s ∂volume.restrict (Ioi 0), f s = 0 ∨ (0 < ω s ∧ ω s < ⊤ ∧
      0 < ∫⁻ r in Ioo 0 s, dualPowerWeightENNReal p ω r ∧
      ∫⁻ r in Ioo 0 s, dualPowerWeightENNReal p ω r < ⊤))
    {t : ℝ} (ht0 : 0 < t) :
    eHardyOp f t ≤ (ENNReal.ofReal (p / (p - 1))) ^ (1 - 1 / p) *
      (∫⁻ s in Ioo 0 t, dualPowerWeightENNReal p ω s) ^ ((1 - 1 / p) * (1 - 1 / p)) *
      (∫⁻ s in Ioo 0 t, f s ^ p * ω s *
        (∫⁻ r in Ioo 0 s, dualPowerWeightENNReal p ω r) ^ (1 - 1 / p)) ^ (1 / p) := by
  have hp0 := zero_lt_one.trans hp; have hp1 := sub_pos.mpr hp
  set p' := p / (p - 1); have hc : p.HolderConjugate p' := .conjExponent hp
  have hp'0 := hc.symm.pos
  have h1p' : 1 - 1 / p = 1 / p' := by simp only [p']; field_simp [hp0.ne', hp1.ne']
  set σ := dualPowerWeightENNReal p ω; set W : ℝ → ℝ≥0∞ := fun s ↦ ∫⁻ r in Ioo 0 s, σ r
  set α := 1 / (p * p')
  have hsub : volume.restrict (Ioo 0 t) ≤ volume.restrict (Ioi 0) :=
    Measure.restrict_mono Ioo_subset_Ioi_self le_rfl
  let u : ℝ → ℝ≥0∞ := fun s ↦ f s * ω s ^ (1 / p) * W s ^ α
  let v : ℝ → ℝ≥0∞ := fun s ↦ ω s ^ (-(1 / p)) * W s ^ (-α)
  have hf_eq : ∀ᵐ s ∂volume.restrict (Ioo 0 t), f s = u s * v s := by
    filter_upwards [ae_restrict_of_ae_restrict_of_subset Ioo_subset_Ioi_self hfω] with s hs
    rcases hs with hf0 | ⟨h0, ht, hW0, hWt⟩
    · simp [u, hf0]
    · calc f s = f s * ((ω s ^ (1 / p) * ω s ^ (-(1 / p))) * (W s ^ α * W s ^ (-α))) := by
            rw [← ENNReal.rpow_add _ _ h0.ne' ht.ne, ← ENNReal.rpow_add _ _ hW0.ne' hWt.ne,
              add_neg_cancel, add_neg_cancel, ENNReal.rpow_zero, ENNReal.rpow_zero, mul_one,
              mul_one]
        _ = u s * v s := by dsimp only [u, v]; ring
  have hHold := ENNReal.lintegral_mul_le_Lp_mul_Lq (volume.restrict (Ioo 0 t)) hc (f := u) (g := v)
    (((hf.mono_measure hsub).mul ((hω.mono_measure hsub).pow_const _)).mul
      ((measurable_eHardyOp σ).pow_const _).aemeasurable)
    (((hω.mono_measure hsub).pow_const _).mul ((measurable_eHardyOp σ).pow_const _).aemeasurable)
  rw [eHardyOp_def, lintegral_congr_ae hf_eq]
  refine hHold.trans <| (?_ : _ ≤ (∫⁻ s in Ioo 0 t, f s ^ p * ω s * W s ^ (1 - 1 / p)) ^ (1 / p) *
      (ENNReal.ofReal p' * W t ^ (1 / p')) ^ (1 / p')).trans_eq ?_
  · rw [show ∫⁻ s in Ioo 0 t, u s ^ p = ∫⁻ s in Ioo 0 t, f s ^ p * ω s * W s ^ (1 - 1 / p) from
        lintegral_congr fun _ ↦ by simp only [u, α, h1p', ENNReal.mul_rpow_of_nonneg _ _ hp0.le,
          ← ENNReal.rpow_mul, one_div_mul_cancel hp0.ne', ENNReal.rpow_one,
          show 1 / (p * p') * p = 1 / p' by field_simp [hp0.ne', hp'0.ne']],
      show ∫⁻ s in Ioo 0 t, v s ^ p' = ∫⁻ s in Ioo 0 t, σ s * W s ^ (-(1 / p)) from
        lintegral_congr fun _ ↦ by simp only [v, σ, dualPowerWeightENNReal_def, α, p',
          ENNReal.mul_rpow_of_nonneg _ _ hp'0.le, ← ENNReal.rpow_mul,
          show -(1 / p) * (p / (p - 1)) = -(1 / (p - 1)) by field_simp [hp0.ne', hp1.ne'],
          show -(1 / (p * (p / (p - 1)))) * (p / (p - 1)) = -(1 / p) by
            field_simp [hp0.ne', hp1.ne']]]
    gcongr; simpa only [h1p', one_div_one_div] using lintegral_Ioo_mul_setLIntegral_Ioo_rpow_neg_le
      ((aemeasurable_dualPowerWeightENNReal (p := p) hω).mono_measure hsub) ht0
      (one_div_pos.mpr hp0) ((div_lt_one hp0).mpr hp)
  · rw [ENNReal.mul_rpow_of_nonneg _ _ (one_div_pos.mpr hp'0).le, ← ENNReal.rpow_mul, ← h1p',
      mul_comm]

private lemma setLIntegral_Ioi_rpow_inner_le (hp : 1 < p) (hpq : p ≤ q)
    (hh : AEMeasurable h (volume.restrict (Ioi 0))) (hB0 : hardyBradleyConst p q h ω ≠ 0)
    (hBtop : hardyBradleyConst p q h ω ≠ ⊤) {s : ℝ} (hs : 0 < s)
    (hWs_pos : 0 < ∫⁻ r in Ioo 0 s, dualPowerWeightENNReal p ω r) :
    (∫⁻ t in Ioi s, h t *
      (∫⁻ r in Ioo 0 t, dualPowerWeightENNReal p ω r) ^ (q / ((p / (p - 1)) * (p / (p - 1))))) ^
        (p / q) ≤ (ENNReal.ofReal p) ^ (p / q) * hardyBradleyConst p q h ω ^ (p / (p / (p - 1))) *
        (∫⁻ r in Ioi s, h r) ^ (1 / q) := by
  have hp0 := zero_lt_one.trans hp; have hq0 := zero_lt_one.trans (hp.trans_le hpq)
  set p' := p / (p - 1); have hc : p.HolderConjugate p' := .conjExponent hp
  have hp'0 := hc.symm.pos
  have h1p' : 1 - 1 / p = 1 / p' := by linarith [hc.inv_add_inv_eq_one, one_div p, one_div p']
  set B := hardyBradleyConst p q h ω; set H : ℝ → ℝ≥0∞ := fun t ↦ ∫⁻ r in Ioi t, h r
  set W : ℝ → ℝ≥0∞ := fun t ↦ ∫⁻ r in Ioo 0 t, dualPowerWeightENNReal p ω r
  have hW_bd (t : ℝ) (ht : s < t) : W t ^ (q / (p' * p')) ≤ B ^ (q / p') * H t ^ (-(1 / p')) := by
    rcases eq_or_ne (H t) 0 with h0 | h0
    · rw [h0, ENNReal.zero_rpow_of_neg (neg_lt_zero.mpr (one_div_pos.mpr hp'0)),
        ENNReal.mul_top (ENNReal.rpow_pos (pos_iff_ne_zero.mpr hB0) hBtop).ne']; exact le_top
    · have hHtop := (setLIntegral_Ioi_lt_top_of_hardyBradleyConst_lt_top hp hq0
        (lt_top_iff_ne_top.mpr hBtop) (hs.trans ht)
        (hWs_pos.trans_le (monotone_eHardyOp _ ht.le))).ne
      have hmul : H t ^ (1 / p') * W t ^ (q / (p' * p')) ≤ B ^ (q / p') := by
        have h1 : (H t ^ (1 / q) * W t ^ (1 / p')) ^ (q / p') ≤ B ^ (q / p') := by
          gcongr; rw [← h1p']; exact mul_le_hardyBradleyConst (hs.trans ht)
        rwa [ENNReal.mul_rpow_of_nonneg _ _ (div_pos hq0 hp'0).le, ← ENNReal.rpow_mul,
          ← ENNReal.rpow_mul, show (1 / q) * (q / p') = 1 / p' by field_simp [hq0.ne', hp'0.ne'],
          show (1 / p') * (q / p') = q / (p' * p') by ring] at h1
      calc W t ^ (q / (p' * p')) = (H t ^ (1 / p') * W t ^ (q / (p' * p'))) * H t ^ (-(1 / p')) :=
            by rw [mul_right_comm, ← ENNReal.rpow_add _ _ h0 hHtop, add_neg_cancel,
              ENNReal.rpow_zero, one_mul]
        _ ≤ B ^ (q / p') * H t ^ (-(1 / p')) := by gcongr
  have h1 : ∫⁻ t in Ioi s, h t * W t ^ (q / (p' * p')) ≤
      B ^ (q / p') * ENNReal.ofReal p * H s ^ (1 / p) :=
    calc ∫⁻ t in Ioi s, h t * W t ^ (q / (p' * p'))
        ≤ ∫⁻ t in Ioi s, h t * (B ^ (q / p') * H t ^ (-(1 / p'))) :=
          setLIntegral_mono_ae' measurableSet_Ioi (ae_of_all _ fun t ht ↦ by
            gcongr; exact hW_bd t ht)
      _ = B ^ (q / p') * ∫⁻ t in Ioi s, h t * H t ^ (-(1 / p')) := by
          rw [lintegral_congr fun t ↦ mul_left_comm (h t) _ _,
            lintegral_const_mul' _ _ (ENNReal.rpow_lt_top_of_nonneg (div_pos hq0 hp'0).le hBtop).ne]
      _ ≤ B ^ (q / p') * (ENNReal.ofReal p * H s ^ (1 / p)) := by
          gcongr; simpa only [show 1 - 1 / p' = 1 / p by linarith [h1p'], one_div_one_div] using
            lintegral_Ioi_mul_setLIntegral_Ioi_rpow_neg_le (hh.mono_measure (Measure.restrict_mono
              (Ioi_subset_Ioi hs.le) le_rfl)) hs (one_div_pos.mpr hp'0)
              ((div_lt_one hp'0).mpr hc.symm.lt)
      _ = _ := by ring
  refine (ENNReal.rpow_le_rpow h1 (div_pos hp0 hq0).le).trans_eq ?_
  rw [ENNReal.mul_rpow_of_nonneg _ _ (div_pos hp0 hq0).le,
    ENNReal.mul_rpow_of_nonneg _ _ (div_pos hp0 hq0).le, ← ENNReal.rpow_mul, ← ENNReal.rpow_mul,
    show (q / p') * (p / q) = p / p' by field_simp [hq0.ne', hp'0.ne'],
    show (1 / p) * (p / q) = 1 / q by field_simp [hp0.ne', hq0.ne']]; ring

private lemma lintegral_eHardyOp_rpow_mul_le_main (hp : 1 < p) (hpq : p ≤ q) {f : ℝ → ℝ≥0∞}
    (hh : AEMeasurable h (volume.restrict (Ioi 0))) (hω : AEMeasurable ω (volume.restrict (Ioi 0)))
    (hf : AEMeasurable f (volume.restrict (Ioi 0)))
    (hfω : ∀ᵐ s ∂volume.restrict (Ioi 0), f s = 0 ∨ (0 < ω s ∧ ω s < ⊤ ∧
      0 < ∫⁻ r in Ioo 0 s, dualPowerWeightENNReal p ω r ∧
      ∫⁻ r in Ioo 0 s, dualPowerWeightENNReal p ω r < ⊤))
    (hB0 : hardyBradleyConst p q h ω ≠ 0) (hBtop : hardyBradleyConst p q h ω ≠ ⊤) :
    (∫⁻ t in Ioi (0 : ℝ), (eHardyOp f t) ^ q * h t) ^ (1 / q) ≤
      ENNReal.ofReal (p ^ (1 / q) * (p / (p - 1)) ^ (1 - 1 / p)) * hardyBradleyConst p q h ω *
        (∫⁻ s in Ioi (0 : ℝ), f s ^ p * ω s) ^ (1 / p) := by
  have hp0 := zero_lt_one.trans hp; have hq0 := zero_lt_one.trans (hp.trans_le hpq)
  set p' := p / (p - 1); have hc : p.HolderConjugate p' := .conjExponent hp
  have hp'0 := hc.symm.pos
  have h1p' : 1 - 1 / p = 1 / p' := by linarith [hc.inv_add_inv_eq_one, one_div p, one_div p']
  set B := hardyBradleyConst p q h ω; set F := ∫⁻ s in Ioi (0 : ℝ), f s ^ p * ω s
  set σ := dualPowerWeightENNReal p ω; set W : ℝ → ℝ≥0∞ := fun t ↦ ∫⁻ s in Ioo 0 t, σ s
  set S : Set ℝ := {t ∈ Ioi (0 : ℝ) | W t < ⊤}
  have hS_m : MeasurableSet S :=
    measurableSet_Ioi.inter (measurableSet_lt (measurable_eHardyOp σ) measurable_const)
  have hS_sub : S ⊆ Ioi (0 : ℝ) := fun _ ht ↦ ht.1
  have houter_eq : ∫⁻ t in Ioi (0 : ℝ), (eHardyOp f t) ^ q * h t =
      ∫⁻ t in S, (eHardyOp f t) ^ q * h t := by
    conv_lhs => rw [← union_sdiff_cancel hS_sub]
    rw [lintegral_union (measurableSet_Ioi.diff hS_m) disjoint_sdiff_self_right,
      lintegral_congr_ae (((lintegral_eq_zero_iff' (hh.mono_measure (Measure.restrict_mono
        sdiff_subset le_rfl))).mp (setLIntegral_Ioi_sdiff_dualPowerWeight_lt_top_eq_zero hp hq0
          (lt_top_iff_ne_top.mpr hBtop))).mono fun t ht ↦ by rw [show h t = 0 from ht, mul_zero]),
      lintegral_zero, add_zero]
  set r := q / p; have hr1 : 1 ≤ r := (one_le_div hp0).mpr hpq; have hr0 := zero_lt_one.trans_le hr1
  set g : ℝ → ℝ≥0∞ := fun s ↦ f s ^ p * ω s * W s ^ (1 / p')
  set w : ℝ → ℝ≥0∞ := fun t ↦ h t * W t ^ (q / (p' * p'))
  have hMink := TauCeti.lintegral_mul_setLIntegral_rpow_le (ν := volume.restrict S)
    (μ := volume.restrict (Ioi (0 : ℝ))) (R := fun t s ↦ s < t) (w := w) (g := g)
    (measurableSet_lt measurable_snd measurable_fst)
    ((hh.mono_measure (Measure.restrict_mono hS_sub le_rfl)).mul
      ((measurable_eHardyOp σ).pow_const _).aemeasurable)
    (((hf.pow_const p).mul hω).mul ((measurable_eHardyOp σ).pow_const _).aemeasurable) hr1
  have hstep2 : ∫⁻ t in S, (eHardyOp f t) ^ q * h t ≤ (ENNReal.ofReal p') ^ (q / p') *
      (∫⁻ s in Ioi (0 : ℝ), g s * (∫⁻ t in S, {t | s < t}.indicator w t) ^ r⁻¹) ^ r := by
    refine (?_ : ∫⁻ t in S, (eHardyOp f t) ^ q * h t ≤ (ENNReal.ofReal p') ^ (q / p') *
      ∫⁻ t in S, w t * (∫⁻ s in {s | s < t}, g s ∂volume.restrict (Ioi 0)) ^ r).trans (by gcongr)
    rw [← lintegral_const_mul' _ _
      (ENNReal.rpow_lt_top_of_nonneg (div_pos hq0 hp'0).le ENNReal.ofReal_ne_top).ne]
    refine setLIntegral_mono_ae' hS_m (ae_of_all _ fun t ht ↦ ?_)
    rw [show ∫⁻ s in {s | s < t}, g s ∂volume.restrict (Ioi 0) = ∫⁻ s in Ioo 0 t, g s by
      change ∫⁻ s in Iio t, g s ∂volume.restrict (Ioi 0) = _
      rw [Measure.restrict_restrict measurableSet_Iio, show Iio t ∩ Ioi (0 : ℝ) = Ioo 0 t by
        ext s; simp only [mem_inter_iff, mem_Iio, mem_Ioi, mem_Ioo, and_comm]]]
    have hhold : eHardyOp f t ≤ (ENNReal.ofReal p') ^ (1 - 1 / p) *
        W t ^ ((1 - 1 / p) * (1 - 1 / p)) * (∫⁻ s in Ioo 0 t, g s) ^ (1 / p) := by
      simpa only [g, h1p'] using eHardyOp_le_holder_power hp hω hf hfω ht.1
    refine (mul_le_mul_left (ENNReal.rpow_le_rpow hhold hq0.le) (h t)).trans_eq ?_
    simp only [w, r, h1p', ENNReal.mul_rpow_of_nonneg _ _ hq0.le, ← ENNReal.rpow_mul,
      show 1 / p' * q = q / p' by ring, show 1 / p' * (1 / p') * q = q / (p' * p') by ring,
      show 1 / p * q = q / p by ring]; ring
  have hstep3 : ∫⁻ s in Ioi (0 : ℝ), g s * (∫⁻ t in S, {t | s < t}.indicator w t) ^ r⁻¹ ≤
      (ENNReal.ofReal p) ^ (p / q) * B ^ p * F := by
    refine (lintegral_mono_ae ?_).trans_eq (lintegral_const_mul'' _ ((hf.pow_const p).mul hω))
    filter_upwards [hfω, ae_restrict_mem measurableSet_Ioi] with s hs_case hs
    rcases hs_case with hf0 | ⟨_, _, hWs_pos, _⟩
    · simp [g, hf0, ENNReal.zero_rpow_of_pos hp0]
    have hBp : B ^ (p / p') * B = B ^ p := by
      nth_rw 2 [← ENNReal.rpow_one B]
      rw [← ENNReal.rpow_add _ _ hB0 hBtop, show p / p' + 1 = p by
        have := hc.inv_add_inv_eq_one; field_simp [hp0.ne', hp'0.ne'] at this ⊢; linarith]
    have hsub : ∫⁻ t in S, {t | s < t}.indicator w t ≤ ∫⁻ t in Ioi s, w t := by
      change ∫⁻ t in S, (Ioi s).indicator w t ≤ _
      rw [lintegral_indicator measurableSet_Ioi, Measure.restrict_restrict measurableSet_Ioi]
      exact lintegral_mono_set inter_subset_left
    calc g s * (∫⁻ t in S, {t | s < t}.indicator w t) ^ r⁻¹
        ≤ g s * (∫⁻ t in Ioi s, w t) ^ (p / q) := by rw [show r⁻¹ = p / q by simp [r]]; gcongr
      _ ≤ g s * ((ENNReal.ofReal p) ^ (p / q) * B ^ (p / p') * (∫⁻ r in Ioi s, h r) ^ (1 / q)) :=
          by gcongr; exact setLIntegral_Ioi_rpow_inner_le hp hpq hh hB0 hBtop hs hWs_pos
      _ = (ENNReal.ofReal p) ^ (p / q) * B ^ (p / p') *
            ((∫⁻ r in Ioi s, h r) ^ (1 / q) * W s ^ (1 / p')) * (f s ^ p * ω s) := by
          simp only [g]; ring
      _ ≤ (ENNReal.ofReal p) ^ (p / q) * B ^ (p / p') * B * (f s ^ p * ω s) := by
          gcongr; rw [← h1p']; exact mul_le_hardyBradleyConst hs
      _ = _ := by rw [mul_assoc ((ENNReal.ofReal p) ^ (p / q)), hBp]
  rw [one_div, ENNReal.rpow_inv_le_iff hq0, houter_eq]
  refine (hstep2.trans (by gcongr : _ ≤ (ENNReal.ofReal p') ^ (q / p') *
    ((ENNReal.ofReal p) ^ (p / q) * B ^ p * F) ^ r)).trans_eq ?_
  simp only [r, ENNReal.ofReal_mul (Real.rpow_nonneg hp0.le _), ← ENNReal.ofReal_rpow_of_pos hp0,
    ← ENNReal.ofReal_rpow_of_pos hp'0, h1p', ENNReal.mul_rpow_of_nonneg _ _ hr0.le,
    ENNReal.mul_rpow_of_nonneg _ _ hq0.le, ← ENNReal.rpow_mul,
    show (p / q) * (q / p) = 1 by field_simp [hp0.ne', hq0.ne'],
    show p * (q / p) = q by field_simp [hp0.ne'], inv_mul_cancel₀ hq0.ne',
    show (1 / p') * q = q / p' by ring, show (1 / p) * q = q / p by ring]; ring

/-- **Bradley's Theorem (1978), sufficiency (`eHardyOp`)** for arbitrary a.e. measurable weights
`h, ω : ℝ → ℝ≥0∞` and `1 < p ≤ q < ∞`. -/
theorem lintegral_eHardyOp_rpow_mul_le (hp : 1 < p) (hpq : p ≤ q) {f : ℝ → ℝ≥0∞}
    (hh : AEMeasurable h (volume.restrict (Ioi 0))) (hω : AEMeasurable ω (volume.restrict (Ioi 0)))
    (hf : AEMeasurable f (volume.restrict (Ioi 0)))
    (hB : hardyBradleyConst p q h ω < ⊤)
    (hf_fin : ∫⁻ s in Ioi (0 : ℝ), f s ^ p * ω s < ⊤) :
    (∫⁻ t in Ioi (0 : ℝ), (eHardyOp f t) ^ q * h t) ^ (1 / q) ≤
      ENNReal.ofReal (p ^ (1 / q) * (p / (p - 1)) ^ (1 - 1 / p)) * hardyBradleyConst p q h ω *
        (∫⁻ s in Ioi (0 : ℝ), f s ^ p * ω s) ^ (1 / p) := by
  have hp0 := zero_lt_one.trans hp; have hq0 := zero_lt_one.trans (hp.trans_le hpq)
  set σ := dualPowerWeightENNReal p ω; set W : ℝ → ℝ≥0∞ := fun t ↦ ∫⁻ s in Ioo 0 t, σ s
  set S : Set ℝ := {t ∈ Ioi (0 : ℝ) | W t < ⊤}
  set P : Set ℝ := {t ∈ Ioi (0 : ℝ) | 0 < W t}
  set Q : Set ℝ := {t ∈ Ioi (0 : ℝ) | W t = 0}
  have hSm : MeasurableSet S :=
    measurableSet_Ioi.inter (measurableSet_lt (measurable_eHardyOp σ) measurable_const)
  have hPm : MeasurableSet P :=
    measurableSet_Ioi.inter (measurableSet_lt measurable_const (measurable_eHardyOp σ))
  have hQ_eq : Ioi (0 : ℝ) \ P = Q := Set.ext fun t ↦ by
    simp only [Set.mem_sdiff, mem_ofPred_eq, P, Q, pos_iff_ne_zero]; tauto
  have hf_zero_top := ae_eq_zero_of_lintegral_rpow_mul_lt_top hp0 hω hf hf_fin
  have hf_zero_Q : ∀ᵐ s ∂volume.restrict Q, f s = 0 := by
    filter_upwards [ae_eq_top_of_setLIntegral_Ioo_dualPowerWeight_eq_zero hp hω,
      ae_restrict_of_ae_restrict_of_subset (fun _ ht ↦ ht.1) hf_zero_top] with s htop h0
    exact h0 htop
  have hH_zero_Q {t : ℝ} (ht : t ∈ Q) : eHardyOp f t = 0 := by
    rw [eHardyOp_def]
    refine (lintegral_congr_ae (ae_restrict_of_ae_restrict_of_subset (s := Ioo 0 t) (t := Q)
      (fun s hs ↦ ⟨hs.1, le_antisymm ((monotone_eHardyOp σ hs.2.le).trans_eq ht.2) bot_le⟩)
      hf_zero_Q)).trans lintegral_zero
  rcases eq_or_ne (hardyBradleyConst p q h ω) 0 with hB0 | hB0
  · suffices ∫⁻ t in Ioi (0 : ℝ), (eHardyOp f t) ^ q * h t = 0 by
      rw [this, ENNReal.zero_rpow_of_pos (one_div_pos.mpr hq0)]; exact bot_le
    conv_lhs => rw [← union_sdiff_cancel (fun _ (ht : _ ∈ P) ↦ ht.1)]
    rw [lintegral_union (measurableSet_Ioi.diff hPm) disjoint_sdiff_self_right, hQ_eq,
      lintegral_congr_ae (g := fun _ ↦ 0) (((lintegral_eq_zero_iff' (hh.mono_measure
        (Measure.restrict_mono (fun _ (ht : _ ∈ P) ↦ ht.1) le_rfl))).mp
        (setLIntegral_Ioi_W_pos_eq_zero_of_B_eq_zero hp hq0 hB0)).mono fun t ht ↦ by
        change eHardyOp f t ^ q * h t = 0; rw [show h t = 0 from ht, mul_zero]),
      lintegral_zero, zero_add,
      setLIntegral_congr_fun (hQ_eq ▸ measurableSet_Ioi.diff hPm) (g := fun _ ↦ 0) fun t ht ↦ by
        change eHardyOp f t ^ q * h t = 0; rw [hH_zero_Q ht, ENNReal.zero_rpow_of_pos hq0,
          zero_mul], lintegral_zero]
  let f₀ : ℝ → ℝ≥0∞ := (S ∩ P).indicator f
  have hf₀_m : AEMeasurable f₀ (volume.restrict (Ioi 0)) := hf.indicator (hSm.inter hPm)
  have hf₀_ω : ∀ᵐ s ∂volume.restrict (Ioi 0),
      f₀ s = 0 ∨ (0 < ω s ∧ ω s < ⊤ ∧ 0 < W s ∧ W s < ⊤) := by
    have hω_pos_S : ∀ᵐ s ∂volume.restrict (Ioi 0), s ∈ S → 0 < ω s := by
      have h1 := ae_pos_of_setLIntegral_Ioo_dualPowerWeight_lt_top hp hω
      rw [ae_restrict_iff' hSm] at h1
      exact ae_restrict_of_ae h1
    filter_upwards [hω_pos_S, hf_zero_top] with s hpos htop
    by_cases hmem : s ∈ S ∩ P
    · rcases eq_or_ne (ω s) ⊤ with hωt | hωt
      · exact Or.inl (by simp [f₀, hmem, htop hωt])
      · exact Or.inr ⟨hpos hmem.1, lt_top_iff_ne_top.mpr hωt, hmem.2.2, hmem.1.2⟩
    · exact Or.inl (indicator_of_notMem hmem _)
  have hLHS_le : ∫⁻ t in Ioi (0 : ℝ), (eHardyOp f t) ^ q * h t ≤
      ∫⁻ t in Ioi (0 : ℝ), (eHardyOp f₀ t) ^ q * h t := by
    conv_lhs => rw [← union_sdiff_cancel (fun _ (ht : _ ∈ S) ↦ ht.1)]
    rw [lintegral_union (measurableSet_Ioi.diff hSm) disjoint_sdiff_self_right,
      lintegral_congr_ae (((lintegral_eq_zero_iff' (hh.mono_measure (Measure.restrict_mono
        sdiff_subset le_rfl))).mp
        (setLIntegral_Ioi_sdiff_dualPowerWeight_lt_top_eq_zero hp hq0 hB)).mono fun t ht ↦ by
        rw [show h t = 0 from ht, mul_zero]), lintegral_zero, add_zero]
    refine (setLIntegral_congr_fun hSm fun t ht ↦ ?_).le.trans
      (lintegral_mono_set fun _ hx ↦ hx.1)
    congr 2; rw [eHardyOp_def, eHardyOp_def]
    refine lintegral_congr_ae ?_
    have hQ_ae : ∀ᵐ s ∂volume.restrict (Ioo 0 t), s ∈ Q → f s = 0 := by
      have h1 := hf_zero_Q; rw [ae_restrict_iff' (hQ_eq ▸ measurableSet_Ioi.diff hPm)] at h1
      exact ae_restrict_of_ae h1
    filter_upwards [hQ_ae, ae_restrict_mem measurableSet_Ioo] with s hsQ hsIoo
    by_cases hsP : s ∈ P
    · rw [show f₀ s = f s from indicator_of_mem (s := S ∩ P)
        ⟨⟨hsIoo.1, (monotone_eHardyOp σ hsIoo.2.le).trans_lt ht.2⟩, hsP⟩ f]
    · have hmemQ : s ∈ Q := by rw [← hQ_eq]; exact ⟨hsIoo.1, hsP⟩
      rw [hsQ hmemQ, show f₀ s = 0 from indicator_of_notMem (s := S ∩ P) (fun h ↦ hsP h.2) f]
  refine ((ENNReal.rpow_le_rpow hLHS_le (one_div_pos.mpr hq0).le).trans
    (lintegral_eHardyOp_rpow_mul_le_main hp hpq hh hω hf₀_m hf₀_ω hB0 hB.ne)).trans ?_
  gcongr with s; exact indicator_le_self _ _ _

/-- **Bradley's Theorem (1978), necessity (`eHardyOp`)**: `hardyBradleyConst p q h ω ≤ C`. -/
theorem hardyBradleyConst_le_of_eHardyOp_bound (hp : 1 < p) (hq : 0 < q)
    (hω : AEMeasurable ω (volume.restrict (Ioi 0))) {C : ℝ≥0∞}
    (hC : ∀ f : ℝ → ℝ≥0∞, Measurable f →
      (∫⁻ t in Ioi (0 : ℝ), (eHardyOp f t) ^ q * h t) ^ (1 / q) ≤
        C * (∫⁻ s in Ioi (0 : ℝ), f s ^ p * ω s) ^ (1 / p)) : hardyBradleyConst p q h ω ≤ C := by
  have hp0 := zero_lt_one.trans hp; have hp1 := sub_pos.mpr hp
  have h1p := sub_pos.mpr ((div_lt_one hp0).mpr hp)
  let ω' := hω.mk ω; have hω'_m := hω.measurable_mk
  let σ' := dualPowerWeightENNReal p ω'; have hσ'_m : Measurable σ' := hω'_m.pow_const _
  rw [hardyBradleyConst_le_iff]; intro t ht
  have hlow (f : ℝ → ℝ≥0∞) (hf_lt : ∫⁻ s in Ioo 0 t, f s < ⊤) :
      (∫⁻ s in Ioo 0 t, f s) * (∫⁻ r in Ioi t, h r) ^ (1 / q) ≤
        (∫⁻ r in Ioi (0 : ℝ), (eHardyOp f r) ^ q * h r) ^ (1 / q) := by
    rw [one_div, ENNReal.le_rpow_inv_iff hq, ENNReal.mul_rpow_of_nonneg _ _ hq.le,
      ← ENNReal.rpow_mul, inv_mul_cancel₀ hq.ne', ENNReal.rpow_one,
      ← lintegral_const_mul' _ _ (ENNReal.rpow_lt_top_of_nonneg hq.le hf_lt.ne).ne]
    exact (setLIntegral_mono_ae' measurableSet_Ioi (ae_of_all _ fun r hr ↦ by
      gcongr; exact lintegral_mono_set (Ioo_subset_Ioo_right hr.le))).trans
      (lintegral_mono_set (Ioi_subset_Ioi ht.le))
  rw [show ∫⁻ s in Ioo 0 t, dualPowerWeightENNReal p ω s = ∫⁻ s in Ioo 0 t, σ' s from
    lintegral_congr_ae ((ae_restrict_of_ae_restrict_of_subset Ioo_subset_Ioi_self hω.ae_eq_mk).mono
      fun _ hs ↦ by simp only [σ', ω', dualPowerWeightENNReal_def, hs])]
  set Z : Set ℝ := Ioo 0 t ∩ {s | ω' s = 0}
  have hZ_m : MeasurableSet Z := measurableSet_Ioo.inter (hω'_m (measurableSet_singleton 0))
  by_cases hZ0 : volume Z = 0
  · let E : ℕ → Set ℝ := fun n ↦
      Ioo 0 t ∩ {s | (((n + 1 : ℕ) : ℝ≥0∞)⁻¹ ≤ ω' s) ∧ ω' s ≤ ((n + 1 : ℕ) : ℝ≥0∞)}
    have hE_m (n : ℕ) : MeasurableSet (E n) := measurableSet_Ioo.inter <|
      (measurableSet_le measurable_const hω'_m).inter (measurableSet_le hω'_m measurable_const)
    have hsup : ⨆ n : ℕ, ∫⁻ s in E n, σ' s = ∫⁻ s in Ioo 0 t, σ' s := by
      have hE_mono : Monotone E := fun _ _ _ _ ⟨h1, h2, h3⟩ ↦
        ⟨h1, le_trans (by gcongr) h2, h3.trans (by gcongr)⟩
      calc ⨆ n : ℕ, ∫⁻ s in E n, σ' s = ⨆ n : ℕ, ∫⁻ s in Ioo 0 t, (E n).indicator σ' s := by
            congr 1; ext n; rw [lintegral_indicator (hE_m n), Measure.restrict_restrict (hE_m n),
              inter_eq_left.mpr inter_subset_left]
        _ = ∫⁻ s in Ioo 0 t, ⨆ n : ℕ, (E n).indicator σ' s := (lintegral_iSup
              (fun n ↦ hσ'_m.indicator (hE_m n)) (fun _ _ h _ ↦
                indicator_le_indicator_of_subset (hE_mono h) (fun _ ↦ bot_le) _)).symm
        _ = ∫⁻ s in Ioo 0 t, σ' s := lintegral_congr_ae <| by
            have hZae : ∀ᵐ s ∂volume.restrict (Ioo 0 t), ω' s ≠ 0 := by
              rw [ae_iff, Measure.restrict_apply' measurableSet_Ioo]; simpa [inter_comm] using hZ0
            filter_upwards [hZae, ae_restrict_mem measurableSet_Ioo] with s hs0 hsIoo
            rcases eq_or_ne (ω' s) ⊤ with htop | htop
            · simp [show σ' s = 0 by simp only [σ', dualPowerWeightENNReal_def, htop]; rw [
                ENNReal.top_rpow_of_neg (neg_lt_zero.mpr (one_div_pos.mpr hp1))]]
            · obtain ⟨n₁, hn₁⟩ := ENNReal.exists_nat_gt htop
              obtain ⟨n₂, hn₂⟩ := ENNReal.exists_nat_gt (ENNReal.inv_ne_top.mpr hs0)
              refine le_antisymm (iSup_le fun _ ↦ indicator_le_self _ _ _)
                (le_iSup_of_le (max n₁ n₂) ?_)
              rw [indicator_of_mem (show s ∈ E (max n₁ n₂) from ⟨hsIoo,
                ENNReal.inv_le_iff_inv_le.mpr (hn₂.le.trans (Nat.cast_le.mpr
                  ((le_max_right _ _).trans (Nat.le_succ _)))),
                hn₁.le.trans (Nat.cast_le.mpr ((le_max_left _ _).trans (Nat.le_succ _)))⟩)]
    rw [← hsup, ENNReal.iSup_rpow_of_pos h1p, ENNReal.mul_iSup]; refine iSup_le fun n ↦ ?_
    let f := (E n).indicator σ'; set I := ∫⁻ s in E n, σ' s
    have hI_eq : ∫⁻ s in Ioo 0 t, f s = I := by
      rw [lintegral_indicator (hE_m n), Measure.restrict_restrict (hE_m n),
        inter_eq_left.mpr inter_subset_left]
    have hI_lt : I < ⊤ :=
      (setLIntegral_mono_ae' (hE_m n) (ae_of_all _ fun s hs ↦ by
        simp only [σ', dualPowerWeightENNReal_def, ENNReal.rpow_neg, ← ENNReal.inv_rpow]
        exact ENNReal.rpow_le_rpow (by simpa using ENNReal.inv_le_inv.mpr hs.2.1)
          (one_div_pos.mpr hp1).le)).trans_lt <| (lintegral_mono_set inter_subset_left).trans_lt
        (by rw [setLIntegral_const, Real.volume_Ioo, sub_zero]
            exact ENNReal.mul_lt_top (ENNReal.rpow_lt_top_of_nonneg (one_div_pos.mpr hp1).le
              (by simp)) ENNReal.ofReal_lt_top)
    have hRHS_eq : ∫⁻ s in Ioi (0 : ℝ), f s ^ p * ω s = I :=
      calc ∫⁻ s in Ioi (0 : ℝ), f s ^ p * ω s = ∫⁻ s in Ioi (0 : ℝ), f s ^ p * ω' s :=
            lintegral_congr_ae (hω.ae_eq_mk.mono fun _ hs ↦ by dsimp only; rw [hs])
        _ = ∫⁻ s in Ioi (0 : ℝ), (E n).indicator σ' s := setLIntegral_congr_fun measurableSet_Ioi
            fun s _ ↦ by
              by_cases hs : s ∈ E n
              · have h0 := (lt_of_lt_of_le (ENNReal.inv_pos.mpr (ENNReal.natCast_ne_top _))
                  hs.2.1).ne'
                have ht' := ne_top_of_le_ne_top (ENNReal.natCast_ne_top _) hs.2.2
                simp only [f, indicator_of_mem hs, σ', dualPowerWeightENNReal_def]
                rw [← ENNReal.rpow_mul]; nth_rw 2 [← ENNReal.rpow_one (ω' s)]
                rw [← ENNReal.rpow_add _ _ h0 ht']; congr 1; field_simp [hp1.ne']; ring
              · simp [f, indicator_of_notMem hs, ENNReal.zero_rpow_of_pos hp0]
        _ = I := by rw [lintegral_indicator (hE_m n), Measure.restrict_restrict (hE_m n),
            inter_eq_left.mpr (inter_subset_left.trans Ioo_subset_Ioi_self)]
    have hbd := (hI_eq ▸ hlow f (hI_eq ▸ hI_lt)).trans
      ((hC f (hσ'_m.indicator (hE_m n))).trans_eq (by rw [hRHS_eq]))
    rcases eq_or_ne I 0 with hI0 | hI0
    · rw [hI0, ENNReal.zero_rpow_of_pos h1p, mul_zero]; exact bot_le
    · nth_rw 1 [show I = I ^ (1 - 1 / p) * I ^ (1 / p) by
        rw [← ENNReal.rpow_add _ _ hI0 hI_lt.ne, sub_add_cancel, ENNReal.rpow_one]] at hbd
      exact (ENNReal.mul_le_mul_iff_left (ENNReal.rpow_pos (pos_iff_ne_zero.mpr hI0) hI_lt.ne).ne'
        (ENNReal.rpow_lt_top_of_nonneg (one_div_pos.mpr hp0).le hI_lt.ne).ne).mp
        (by rwa [mul_right_comm, mul_comm (I ^ (1 - 1 / p))] at hbd)
  · let f : ℝ → ℝ≥0∞ := Z.indicator 1
    have hRHS0 : ∫⁻ s in Ioi (0 : ℝ), f s ^ p * ω s = 0 := by
      have hz : ∀ᵐ s ∂volume.restrict (Ioi 0), f s ^ p * ω s = 0 := hω.ae_eq_mk.mono fun s hs ↦ by
        rw [show ω s = ω' s from hs]; by_cases hmem : s ∈ Z
        · rw [show ω' s = 0 from hmem.2, mul_zero]
        · simp [f, indicator_of_notMem hmem, ENNReal.zero_rpow_of_pos hp0]
      rw [lintegral_congr_ae hz, lintegral_zero]
    have hvol_eq : ∫⁻ s in Ioo 0 t, f s = volume Z := by
      rw [lintegral_indicator hZ_m, Measure.restrict_restrict hZ_m,
        inter_eq_left.mpr inter_subset_left]; simp [Z]
    have hbd := (hvol_eq ▸ hlow f (hvol_eq ▸
      (measure_mono (inter_subset_left : Z ⊆ Ioo 0 t)).trans_lt (by simp))).trans
      (hC f (measurable_const.indicator hZ_m))
    rw [hRHS0, ENNReal.zero_rpow_of_pos (one_div_pos.mpr hp0), mul_zero] at hbd
    rw [(mul_eq_zero.mp (le_antisymm hbd bot_le)).resolve_left hZ0, zero_mul]; exact bot_le

/-- **Bradley's Theorem (1978), exact characterization (`eHardyOp`)** for arbitrary a.e. measurable
weights `h, ω : ℝ → ℝ≥0∞` and `1 < p ≤ q < ∞`. -/
theorem exists_eHardyOp_bound_iff_hardyBradleyConst_lt_top (hp : 1 < p) (hpq : p ≤ q)
    (hh : AEMeasurable h (volume.restrict (Ioi 0)))
    (hω : AEMeasurable ω (volume.restrict (Ioi 0))) :
    (∃ C : ℝ≥0∞, C < ⊤ ∧ ∀ f : ℝ → ℝ≥0∞, AEMeasurable f (volume.restrict (Ioi 0)) →
      (∫⁻ t in Ioi (0 : ℝ), (eHardyOp f t) ^ q * h t) ^ (1 / q) ≤
        C * (∫⁻ s in Ioi (0 : ℝ), f s ^ p * ω s) ^ (1 / p)) ↔ hardyBradleyConst p q h ω < ⊤ :=
  ⟨fun ⟨_, hCtop, hC⟩ ↦ (hardyBradleyConst_le_of_eHardyOp_bound hp
      (zero_lt_one.trans (hp.trans_le hpq)) hω fun f hf ↦ hC f hf.aemeasurable).trans_lt hCtop,
    fun hB ↦ ⟨max (ENNReal.ofReal (p ^ (1 / q) * (p / (p - 1)) ^ (1 - 1 / p)) *
        hardyBradleyConst p q h ω) 1,
      max_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hB) ENNReal.one_lt_top,
      fun f hf ↦ by
        rcases eq_or_ne (∫⁻ s in Ioi (0 : ℝ), f s ^ p * ω s) ⊤ with htop | hfin
        · rw [htop, ENNReal.top_rpow_of_pos (one_div_pos.mpr (zero_lt_one.trans hp)),
            ENNReal.mul_top (pos_iff_ne_zero.mp (lt_of_lt_of_le zero_lt_one (le_max_right _ _)))]
          exact le_top
        · exact (lintegral_eHardyOp_rpow_mul_le hp hpq hh hω hf hB
            (lt_top_iff_ne_top.mpr hfin)).trans (mul_le_mul_left (le_max_left _ _) _)⟩⟩
end BradleyForward

/-! ### Section 6: Conjugate Bradley Theorem (1978) (`eConjHardyOp`) -/

section BradleyConj
variable {p q : ℝ} {h ω : ℝ → ℝ≥0∞}
/-- **Conjugate Bradley Theorem (1978), sufficiency (`eConjHardyOp`)** for arbitrary a.e. measurable
weights `h, ω : ℝ → ℝ≥0∞` and `1 < p ≤ q < ∞`. -/
theorem lintegral_eConjHardyOp_rpow_mul_le (hp : 1 < p) (hpq : p ≤ q) {f : ℝ → ℝ≥0∞}
    (hh : AEMeasurable h (volume.restrict (Ioi 0))) (hω : AEMeasurable ω (volume.restrict (Ioi 0)))
    (hf : AEMeasurable f (volume.restrict (Ioi 0)))
    (hB : conjHardyBradleyConst p q h ω < ⊤)
    (hf_fin : ∫⁻ s in Ioi (0 : ℝ), f s ^ p * ω s < ⊤) :
    (∫⁻ t in Ioi (0 : ℝ), (eConjHardyOp f t) ^ q * h t) ^ (1 / q) ≤
      ENNReal.ofReal (p ^ (1 / q) * (p / (p - 1)) ^ (1 - 1 / p)) *
        conjHardyBradleyConst p q h ω * (∫⁻ s in Ioi (0 : ℝ), f s ^ p * ω s) ^ (1 / p) := by
  let h' := fun t ↦ h t⁻¹ * ENNReal.ofReal (t⁻¹ ^ 2)
  let ω' := fun t ↦ ω t⁻¹ * ENNReal.ofReal (t ^ (2 * (p - 1)))
  let f' := fun s ↦ f s⁻¹ * ENNReal.ofReal (s⁻¹ ^ 2)
  rw [show ∫⁻ t in Ioi (0 : ℝ), (eConjHardyOp f t) ^ q * h t =
      ∫⁻ t in Ioi (0 : ℝ), (eHardyOp f' t) ^ q * h' t by
    rw [← lintegral_Ioi_zero_inv_comp (fun u ↦ (eConjHardyOp f u) ^ q * h u)]
    exact setLIntegral_congr_fun measurableSet_Ioi fun t ht ↦ by
      rw [eHardyOp_inv_mul_sq f ht]; simp only [h', mul_assoc],
    ← hardyBradleyConst_inv_weights hp h ω, ← lintegral_Ioi_rpow_mul_inv_weight hp f ω]
  exact lintegral_eHardyOp_rpow_mul_le hp hpq (aemeasurable_inv_mul_sq hh)
    ((aemeasurable_comp_inv_Ioi hω).mul
      (ENNReal.measurable_ofReal.comp (measurable_id.pow_const _)).aemeasurable)
    (aemeasurable_inv_mul_sq hf)
    (by rwa [hardyBradleyConst_inv_weights hp h ω])
    (by rwa [lintegral_Ioi_rpow_mul_inv_weight hp f ω])

/-- **Conjugate Bradley Theorem (1978), necessity (`eConjHardyOp`)**. -/
theorem conjHardyBradleyConst_le_of_eConjHardyOp_bound (hp : 1 < p) (hq : 0 < q)
    (hω : AEMeasurable ω (volume.restrict (Ioi 0))) {C : ℝ≥0∞}
    (hC : ∀ f : ℝ → ℝ≥0∞, Measurable f →
      (∫⁻ t in Ioi (0 : ℝ), (eConjHardyOp f t) ^ q * h t) ^ (1 / q) ≤
        C * (∫⁻ s in Ioi (0 : ℝ), f s ^ p * ω s) ^ (1 / p)) :
    conjHardyBradleyConst p q h ω ≤ C := by
  let h' := fun t ↦ h t⁻¹ * ENNReal.ofReal (t⁻¹ ^ 2)
  let ω' := fun t ↦ ω t⁻¹ * ENNReal.ofReal (t ^ (2 * (p - 1)))
  rw [← hardyBradleyConst_inv_weights hp h ω]
  refine hardyBradleyConst_le_of_eHardyOp_bound (ω := ω') hp hq ((aemeasurable_comp_inv_Ioi hω).mul
    (ENNReal.measurable_ofReal.comp (measurable_id.pow_const _)).aemeasurable) fun g hg ↦ ?_
  let f := fun u ↦ g u⁻¹ * ENNReal.ofReal (u⁻¹ ^ 2)
  have hf_inv (s : ℝ) (hs : 0 < s) : f s⁻¹ * ENNReal.ofReal (s⁻¹ ^ 2) = g s := by
    simp only [f, inv_inv, mul_assoc, ← ENNReal.ofReal_mul (sq_nonneg s)]
    rw [show s ^ 2 * s⁻¹ ^ 2 = 1 by field_simp [hs.ne'], ENNReal.ofReal_one, mul_one]
  rw [show ∫⁻ t in Ioi (0 : ℝ), (eHardyOp g t) ^ q * h' t =
      ∫⁻ u in Ioi (0 : ℝ), (eConjHardyOp f u) ^ q * h u by
    rw [← lintegral_Ioi_zero_inv_comp (fun u ↦ (eConjHardyOp f u) ^ q * h u)]
    exact setLIntegral_congr_fun measurableSet_Ioi fun t ht ↦ by
      rw [show eConjHardyOp f t⁻¹ = eHardyOp g t by
        rw [← eHardyOp_inv_mul_sq f ht]
        exact setLIntegral_congr_fun measurableSet_Ioo fun s hs ↦ hf_inv s hs.1]
      simp only [h', mul_assoc],
    show ∫⁻ s in Ioi (0 : ℝ), g s ^ p * ω' s = ∫⁻ u in Ioi (0 : ℝ), f u ^ p * ω u by
    rw [← lintegral_Ioi_rpow_mul_inv_weight hp f ω]
    exact setLIntegral_congr_fun measurableSet_Ioi fun s hs ↦ by rw [hf_inv s hs]]
  exact hC f ((hg.comp measurable_inv).mul
    (ENNReal.measurable_ofReal.comp (measurable_inv.pow_const 2)))

/-- **Conjugate Bradley Theorem (1978), exact characterization (`eConjHardyOp`)** for arbitrary a.e.
measurable weights `h, ω : ℝ → ℝ≥0∞` and `1 < p ≤ q < ∞`. -/
theorem exists_eConjHardyOp_bound_iff_conjHardyBradleyConst_lt_top (hp : 1 < p) (hpq : p ≤ q)
    (hh : AEMeasurable h (volume.restrict (Ioi 0)))
    (hω : AEMeasurable ω (volume.restrict (Ioi 0))) :
    (∃ C : ℝ≥0∞, C < ⊤ ∧ ∀ f : ℝ → ℝ≥0∞, AEMeasurable f (volume.restrict (Ioi 0)) →
      (∫⁻ t in Ioi (0 : ℝ), (eConjHardyOp f t) ^ q * h t) ^ (1 / q) ≤
        C * (∫⁻ s in Ioi (0 : ℝ), f s ^ p * ω s) ^ (1 / p)) ↔ conjHardyBradleyConst p q h ω < ⊤ :=
  ⟨fun ⟨_, hCtop, hC⟩ ↦ (conjHardyBradleyConst_le_of_eConjHardyOp_bound hp
      (zero_lt_one.trans (hp.trans_le hpq)) hω fun f hf ↦ hC f hf.aemeasurable).trans_lt hCtop,
    fun hB ↦ ⟨max (ENNReal.ofReal (p ^ (1 / q) * (p / (p - 1)) ^ (1 - 1 / p)) *
        conjHardyBradleyConst p q h ω) 1,
      max_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hB) ENNReal.one_lt_top,
      fun f hf ↦ by
        rcases eq_or_ne (∫⁻ s in Ioi (0 : ℝ), f s ^ p * ω s) ⊤ with htop | hfin
        · rw [htop, ENNReal.top_rpow_of_pos (one_div_pos.mpr (zero_lt_one.trans hp)),
            ENNReal.mul_top (pos_iff_ne_zero.mp (lt_of_lt_of_le zero_lt_one (le_max_right _ _)))]
          exact le_top
        · exact (lintegral_eConjHardyOp_rpow_mul_le hp hpq hh hω hf hB
            (lt_top_iff_ne_top.mpr hfin)).trans (mul_le_mul_left (le_max_left _ _) _)⟩⟩
end BradleyConj

/-! ### Section 7: Bochner / Real-Valued Corollaries -/

section Bochner
variable {p q : ℝ}
/-- Extended-norm Bradley inequality for the real-valued Hardy operator `hardyOp`. -/
theorem lintegral_enorm_hardyOp_rpow_mul_le (hp : 1 < p) (hpq : p ≤ q) {h ω : ℝ → ℝ≥0∞} {f : ℝ → ℝ}
    (hh : AEMeasurable h (volume.restrict (Ioi 0))) (hω : AEMeasurable ω (volume.restrict (Ioi 0)))
    (hf : AEStronglyMeasurable f (volume.restrict (Ioi 0)))
    (hB : hardyBradleyConst p q h ω < ⊤)
    (hf_fin : ∫⁻ s in Ioi (0 : ℝ), ‖f s‖ₑ ^ p * ω s < ⊤) :
    (∫⁻ t in Ioi (0 : ℝ), ‖hardyOp f t‖ₑ ^ q * h t) ^ (1 / q) ≤
      ENNReal.ofReal (p ^ (1 / q) * (p / (p - 1)) ^ (1 - 1 / p)) * hardyBradleyConst p q h ω *
        (∫⁻ s in Ioi (0 : ℝ), ‖f s‖ₑ ^ p * ω s) ^ (1 / p) := by
  refine le_trans ?_ (lintegral_eHardyOp_rpow_mul_le hp hpq hh hω hf.eNorm hB hf_fin)
  have hq0 := zero_lt_one.trans (hp.trans_le hpq); gcongr with t
  exact enorm_hardyOp_le_eHardyOp_enorm f t

/-- Extended-norm Bradley inequality for the real-valued conjugate Hardy operator `conjHardyOp`. -/
theorem lintegral_enorm_conjHardyOp_rpow_mul_le (hp : 1 < p) (hpq : p ≤ q) {h ω : ℝ → ℝ≥0∞}
    {f : ℝ → ℝ} (hh : AEMeasurable h (volume.restrict (Ioi 0)))
    (hω : AEMeasurable ω (volume.restrict (Ioi 0)))
    (hf : AEStronglyMeasurable f (volume.restrict (Ioi 0)))
    (hB : conjHardyBradleyConst p q h ω < ⊤)
    (hf_fin : ∫⁻ s in Ioi (0 : ℝ), ‖f s‖ₑ ^ p * ω s < ⊤) :
    (∫⁻ t in Ioi (0 : ℝ), ‖conjHardyOp f t‖ₑ ^ q * h t) ^ (1 / q) ≤
      ENNReal.ofReal (p ^ (1 / q) * (p / (p - 1)) ^ (1 - 1 / p)) *
        conjHardyBradleyConst p q h ω * (∫⁻ s in Ioi (0 : ℝ), ‖f s‖ₑ ^ p * ω s) ^ (1 / p) := by
  refine le_trans ?_ (lintegral_eConjHardyOp_rpow_mul_le hp hpq hh hω hf.eNorm hB hf_fin)
  have hq0 := zero_lt_one.trans (hp.trans_le hpq); gcongr with t
  exact enorm_conjHardyOp_le_eConjHardyOp_enorm f t

private lemma lintegral_enorm_rpow_mul_ofReal_eq {r : ℝ} (hr : 0 < r) {u v : ℝ → ℝ}
    (hv0 : ∀ᵐ t ∂volume.restrict (Ioi 0), 0 ≤ v t)
    (hint : IntegrableOn (fun t ↦ |u t| ^ r * v t) (Ioi 0)) :
    ∫⁻ t in Ioi (0 : ℝ), ‖u t‖ₑ ^ r * ENNReal.ofReal (v t) =
      ENNReal.ofReal (∫ t in Ioi (0 : ℝ), |u t| ^ r * v t) := by
  rw [ofReal_integral_eq_lintegral_ofReal hint
    (hv0.mono fun _ ht ↦ mul_nonneg (Real.rpow_nonneg (abs_nonneg _) _) ht)]
  exact lintegral_congr_ae (hv0.mono fun _ _ ↦ by
    dsimp only; rw [Real.eNorm_eq_ofReal_abs, ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) hr.le,
      ENNReal.ofReal_mul (Real.rpow_nonneg (abs_nonneg _) _)])

private lemma integral_abs_rpow_mul_le_of_lintegral (hp : 1 < p) (hpq : p ≤ q)
    {h ω f T : ℝ → ℝ} {B : ℝ≥0∞} (hh : AEMeasurable h (volume.restrict (Ioi 0)))
    (hh0 : ∀ᵐ t ∂volume.restrict (Ioi 0), 0 ≤ h t) (hω0 : ∀ᵐ t ∂volume.restrict (Ioi 0), 0 ≤ ω t)
    (hfin_f : IntegrableOn (fun s ↦ |f s| ^ p * ω s) (Ioi 0)) (hB : B < ⊤)
    (hmeas_T : AEMeasurable T (volume.restrict (Ioi 0)))
    (hmain : (∫⁻ t in Ioi (0 : ℝ), ‖T t‖ₑ ^ q * ENNReal.ofReal (h t)) ^ (1 / q) ≤
      ENNReal.ofReal (p ^ (1 / q) * (p / (p - 1)) ^ (1 - 1 / p)) * B *
        (∫⁻ s in Ioi (0 : ℝ), ‖f s‖ₑ ^ p * ENNReal.ofReal (ω s)) ^ (1 / p)) :
    IntegrableOn (fun t ↦ |T t| ^ q * h t) (Ioi 0) ∧
      (∫ t in Ioi (0 : ℝ), |T t| ^ q * h t) ^ (1 / q) ≤
        (p ^ (1 / q) * (p / (p - 1)) ^ (1 - 1 / p)) * B.toReal *
          (∫ s in Ioi (0 : ℝ), |f s| ^ p * ω s) ^ (1 / p) := by
  have hp0 := zero_lt_one.trans hp; have hq0 := zero_lt_one.trans (hp.trans_le hpq)
  have hF_eq := lintegral_enorm_rpow_mul_ofReal_eq hp0 hω0 hfin_f
  have hint : IntegrableOn (fun t ↦ |T t| ^ q * h t) (Ioi 0) :=
    ⟨((hmeas_T.norm.pow_const q).mul hh).aestronglyMeasurable, by
      rw [HasFiniteIntegral, show ∫⁻ t in Ioi (0 : ℝ), ‖|T t| ^ q * h t‖ₑ =
          ∫⁻ t in Ioi (0 : ℝ), ‖T t‖ₑ ^ q * ENNReal.ofReal (h t) from
        lintegral_congr_ae (hh0.mono fun _ ht ↦ by
          dsimp only; rw [Real.eNorm_eq_ofReal (mul_nonneg (Real.rpow_nonneg (abs_nonneg _) _) ht),
            ENNReal.ofReal_mul (Real.rpow_nonneg (abs_nonneg _) _), Real.eNorm_eq_ofReal_abs,
            ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) hq0.le])]
      exact lt_top_iff_ne_top.mpr <| (ENNReal.rpow_eq_top_iff_of_pos (one_div_pos.mpr hq0)).not.mp
        (hmain.trans_lt (by rw [hF_eq]; exact ENNReal.mul_lt_top (ENNReal.mul_lt_top
          ENNReal.ofReal_lt_top hB) (ENNReal.rpow_lt_top_of_nonneg (one_div_pos.mpr hp0).le
          ENNReal.ofReal_ne_top))).ne⟩
  refine ⟨hint, ?_⟩
  have hI_nn : 0 ≤ ∫ t in Ioi (0 : ℝ), |T t| ^ q * h t := setIntegral_nonneg_ae measurableSet_Ioi
    ((ae_restrict_iff' measurableSet_Ioi).mp
      (hh0.mono fun _ ht ↦ mul_nonneg (Real.rpow_nonneg (abs_nonneg _) _) ht))
  have hF_nn : 0 ≤ ∫ s in Ioi (0 : ℝ), |f s| ^ p * ω s := setIntegral_nonneg_ae measurableSet_Ioi
    ((ae_restrict_iff' measurableSet_Ioi).mp
      (hω0.mono fun _ hs ↦ mul_nonneg (Real.rpow_nonneg (abs_nonneg _) _) hs))
  have hc_nn : 0 ≤ p ^ (1 / q) * (p / (p - 1)) ^ (1 - 1 / p) :=
    mul_nonneg (Real.rpow_nonneg hp0.le _) (Real.rpow_nonneg (div_pos hp0 (sub_pos.mpr hp)).le _)
  rw [lintegral_enorm_rpow_mul_ofReal_eq hq0 hh0 hint, hF_eq,
    ENNReal.ofReal_rpow_of_nonneg hI_nn (one_div_pos.mpr hq0).le,
    ENNReal.ofReal_rpow_of_nonneg hF_nn (one_div_pos.mpr hp0).le, ← ENNReal.ofReal_toReal hB.ne,
    ← ENNReal.ofReal_mul hc_nn, ← ENNReal.ofReal_mul (mul_nonneg hc_nn ENNReal.toReal_nonneg)]
    at hmain
  exact (ENNReal.ofReal_le_ofReal_iff (mul_nonneg (mul_nonneg hc_nn ENNReal.toReal_nonneg)
    (Real.rpow_nonneg hF_nn _))).mp hmain

/-- Real-valued Bochner Bradley inequality for `hardyOp` under nonnegative weights `h, ω`. -/
theorem integral_abs_hardyOp_rpow_mul_le (hp : 1 < p) (hpq : p ≤ q) {h ω f : ℝ → ℝ}
    (hh : AEMeasurable h (volume.restrict (Ioi 0))) (hh0 : ∀ᵐ t ∂volume.restrict (Ioi 0), 0 ≤ h t)
    (hω : AEMeasurable ω (volume.restrict (Ioi 0))) (hω0 : ∀ᵐ t ∂volume.restrict (Ioi 0), 0 ≤ ω t)
    (hf : AEStronglyMeasurable f (volume.restrict (Ioi 0)))
    (hfin_f : IntegrableOn (fun s ↦ |f s| ^ p * ω s) (Ioi 0))
    (hB : hardyBradleyConst p q (fun t ↦ ENNReal.ofReal (h t)) (fun t ↦ ENNReal.ofReal (ω t)) < ⊤)
    (hmeas_H : AEMeasurable (hardyOp f) (volume.restrict (Ioi 0))) :
    IntegrableOn (fun t ↦ |hardyOp f t| ^ q * h t) (Ioi 0) ∧
      (∫ t in Ioi (0 : ℝ), |hardyOp f t| ^ q * h t) ^ (1 / q) ≤
        (p ^ (1 / q) * (p / (p - 1)) ^ (1 - 1 / p)) *
          (hardyBradleyConst p q (fun t ↦ ENNReal.ofReal (h t))
            (fun t ↦ ENNReal.ofReal (ω t))).toReal *
          (∫ s in Ioi (0 : ℝ), |f s| ^ p * ω s) ^ (1 / p) :=
  integral_abs_rpow_mul_le_of_lintegral hp hpq hh hh0 hω0 hfin_f hB hmeas_H
    (lintegral_enorm_hardyOp_rpow_mul_le hp hpq hh.ennreal_ofReal hω.ennreal_ofReal hf hB
      ((lintegral_enorm_rpow_mul_ofReal_eq (zero_lt_one.trans hp) hω0 hfin_f).symm ▸
        ENNReal.ofReal_lt_top))

/-- Real-valued Bochner Bradley inequality for `conjHardyOp` under nonnegative weights `h, ω`. -/
theorem integral_abs_conjHardyOp_rpow_mul_le (hp : 1 < p) (hpq : p ≤ q) {h ω f : ℝ → ℝ}
    (hh : AEMeasurable h (volume.restrict (Ioi 0))) (hh0 : ∀ᵐ t ∂volume.restrict (Ioi 0), 0 ≤ h t)
    (hω : AEMeasurable ω (volume.restrict (Ioi 0))) (hω0 : ∀ᵐ t ∂volume.restrict (Ioi 0), 0 ≤ ω t)
    (hf : AEStronglyMeasurable f (volume.restrict (Ioi 0)))
    (hfin_f : IntegrableOn (fun s ↦ |f s| ^ p * ω s) (Ioi 0))
    (hB : conjHardyBradleyConst p q (fun t ↦ ENNReal.ofReal (h t))
      (fun t ↦ ENNReal.ofReal (ω t)) < ⊤)
    (hmeas_H : AEMeasurable (conjHardyOp f) (volume.restrict (Ioi 0))) :
    IntegrableOn (fun t ↦ |conjHardyOp f t| ^ q * h t) (Ioi 0) ∧
      (∫ t in Ioi (0 : ℝ), |conjHardyOp f t| ^ q * h t) ^ (1 / q) ≤
        (p ^ (1 / q) * (p / (p - 1)) ^ (1 - 1 / p)) *
          (conjHardyBradleyConst p q (fun t ↦ ENNReal.ofReal (h t))
            (fun t ↦ ENNReal.ofReal (ω t))).toReal *
          (∫ s in Ioi (0 : ℝ), |f s| ^ p * ω s) ^ (1 / p) :=
  integral_abs_rpow_mul_le_of_lintegral hp hpq hh hh0 hω0 hfin_f hB hmeas_H
    (lintegral_enorm_conjHardyOp_rpow_mul_le hp hpq hh.ennreal_ofReal hω.ennreal_ofReal hf hB
      ((lintegral_enorm_rpow_mul_ofReal_eq (zero_lt_one.trans hp) hω0 hfin_f).symm ▸
        ENNReal.ofReal_lt_top))
end Bochner

/-! ### Section 8: Concrete `p = q = 2` Witnesses -/

/-- For `p = q = 2`, `h = 1`, and `ω(t) = t^2`, the Bradley product equals `1` at every `t > 0`. -/
theorem conjHardyBradleyConst_two_two_one_sq_apply {t : ℝ} (ht : 0 < t) :
    (∫⁻ _ in Ioo 0 t, (1 : ℝ≥0∞)) ^ (1 / 2 : ℝ) *
      (∫⁻ s in Ioi t, (ENNReal.ofReal (s ^ 2)) ^ (-1 : ℝ)) ^ (1 / 2 : ℝ) = 1 := by
  have h2 : ∫⁻ s in Ioi t, (ENNReal.ofReal (s ^ 2)) ^ (-1 : ℝ) = ENNReal.ofReal t⁻¹ := by
    rw [show ∫⁻ s in Ioi t, (ENNReal.ofReal (s ^ 2)) ^ (-1 : ℝ) =
        ∫⁻ s in Ioi t, (1 : ℝ≥0∞) * ENNReal.ofReal (s⁻¹ ^ 2) from
      setLIntegral_congr_fun measurableSet_Ioi fun s hs ↦ by
        rw [one_mul, ENNReal.rpow_neg_one,
          ← ENNReal.ofReal_inv_of_pos (sq_pos_of_pos (ht.trans hs)), inv_pow],
      lintegral_Ioi_inv_comp ht (fun _ ↦ (1 : ℝ≥0∞))]; simp [Real.volume_Ioo]
  rw [show ∫⁻ _ in Ioo 0 t, (1 : ℝ≥0∞) = ENNReal.ofReal t by simp [Real.volume_Ioo], h2,
    ← ENNReal.mul_rpow_of_nonneg _ _ (by norm_num : (0 : ℝ) ≤ 1 / 2),
    ← ENNReal.ofReal_mul ht.le, mul_inv_cancel₀ ht.ne', ENNReal.ofReal_one, ENNReal.one_rpow]

/-- Concrete witness: `conjHardyBradleyConst 2 2 1 (fun t ↦ ENNReal.ofReal (t ^ 2)) = 1`. -/
theorem conjHardyBradleyConst_two_two_one_sq :
    conjHardyBradleyConst 2 2 1 (fun t ↦ ENNReal.ofReal (t ^ 2)) = 1 := by
  rw [conjHardyBradleyConst_def]; have : Nonempty (Ioi (0 : ℝ)) := ⟨⟨1, one_pos⟩⟩
  rw [show (fun t : Ioi (0 : ℝ) ↦ (∫⁻ s in Ioo 0 (t : ℝ), (1 : ℝ → ℝ≥0∞) s) ^ (1 / 2 : ℝ) *
      (∫⁻ s in Ioi (t : ℝ), (ENNReal.ofReal (s ^ 2)) ^ (-(1 / ((2 : ℝ) - 1)))) ^ (1 - 1 / 2 : ℝ))
      = fun _ ↦ 1 from funext fun ⟨_, ht⟩ ↦ by
        rw [show -(1 / ((2 : ℝ) - 1)) = (-1 : ℝ) by norm_num,
          show (1 - 1 / 2 : ℝ) = 1 / 2 by norm_num]
        exact conjHardyBradleyConst_two_two_one_sq_apply ht]
  exact ciSup_const

/-- Forward witness: `hardyBradleyConst 2 2 (fun t ↦ ENNReal.ofReal (t⁻¹ ^ 2)) 1 = 1`. -/
theorem hardyBradleyConst_two_two_inv_sq_one :
    hardyBradleyConst 2 2 (fun t ↦ ENNReal.ofReal (t⁻¹ ^ 2)) 1 = 1 := by
  have h := hardyBradleyConst_inv_weights (p := 2) (q := 2) one_lt_two
    (1 : ℝ → ℝ≥0∞) (fun t ↦ ENNReal.ofReal (t ^ 2))
  rw [conjHardyBradleyConst_two_two_one_sq] at h
  rw [← h, hardyBradleyConst_def, hardyBradleyConst_def]
  refine iSup_congr fun ⟨_, _⟩ ↦ by
    congr 2
    · exact setLIntegral_congr_fun measurableSet_Ioi fun _ _ ↦ by simp
    · exact setLIntegral_congr_fun measurableSet_Ioo fun s hs ↦ by
        rw [show 2 * ((2 : ℝ) - 1) = (2 : ℝ) by norm_num, Real.rpow_two,
          ← ENNReal.ofReal_mul (sq_nonneg _), show s⁻¹ ^ 2 * s ^ 2 = 1 by field_simp [hs.1.ne'],
          ENNReal.ofReal_one]; simp

end MeasureTheory
