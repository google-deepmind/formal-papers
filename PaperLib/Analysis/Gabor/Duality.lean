module

public import PaperLib.Analysis.Gabor.ZakTransform

import PaperLib.Analysis.Gabor.RonShen
import TauCeti.MeasureTheory.Function.Lp.CompMeasurePreserving.Equiv
import TauCeti.MeasureTheory.Function.Lp.Multiplication.Basic
import TauCeti.MeasureTheory.Function.Lp.Multiplication.Commutant
import TauCeti.MeasureTheory.Function.Lp.Multiplication.Eigenspace
import TauCeti.MeasureTheory.Function.Lp.Norm

/-!
# Gabor Analysis: Optimal Frame Bounds, Canonical Dual Windows, and Scaled Zak Diagonalization

Optimal Gabor frame bounds, frame-bound invariances, the Gabor frame operator and canonical dual
window, the unitary scaled Zak transform on $\alpha \beta = 1$, Parseval diagonalization, and
non-vacuity and sharpness witnesses.

## Main declarations
- Optimal bounds & invariances (`Gabor`): `gaborAnalysisEnergy`, `lowerFrameBoundLp`,
  `upperFrameBoundLp`, `lowerFrameBound`, `upperFrameBound`,
  `IsGaborFrameLp.isHilbertFrame_optimal`, `lowerFrameBoundLp_smul`,
  `lowerFrameBoundLp_translateLp`, `lowerFrameBound_star`,
  `lowerFrameBoundLp_dilateLinearIsometryEquiv`, `lowerFrameBound_comp_div`,
  `lowerFrameBoundLp_fourierTransform` (and `upperFrameBound*` counterparts).
- Dual, scaled Zak & witnesses (`Gabor`): `gaborFrameCLM`, `gaborFrameEquiv`,
  `canonicalDualWindowLp`, `commute_gaborFrameCLM_timeFreqShiftLp`,
  `isGaborFrameLp_canonicalDualWindowLp`, `hasSum_canonicalDualWindowLp_reconstruct`,
  `norm_analysisCLM_canonicalDualWindowLp_le`, `rectMeasure`, `zakTransformScaled`,
  `zakTransformScaledLp`, `coeFn_zakTransformScaledLp_timeFreqShiftLp`,
  `gaborAnalysisEnergy_eq_integral_zakTransformScaledLp`, `upperFrameBoundLp_critical_eq_norm_sq`,
  `isGaborFrameLp_critical_iff`, `lowerFrameBoundLp_critical_eq_of_continuousOn`,
  `upperFrameBoundLp_critical_eq_of_continuousOn`, `lowerFrameBound_indicator_Ico_one_one`,
  `upperFrameBound_indicator_Ico_one_one`, `canonicalDualWindowLp_indicator_Ico_one_one`,
  `lowerFrameBound_indicator_Ico_two_one`, `stepWindow`, `lowerFrameBound_stepWindow`,
  `upperFrameBound_stepWindow`.

## References

* Yurii Belov, Aleksei Kulikov, Yurii Lyubarskii, *Gabor frame operator for the Cauchy kernel*,
  arXiv:2212.08915 (2022) (source licensed under CC0 1.0).
-/

public section
noncomputable section

open MeasureTheory Set Filter Topology
open scoped ENNReal FourierTransform InnerProductSpace ComplexConjugate

namespace Gabor

/-! ### 1. Gabor analysis energy and optimal frame bounds -/
private def unitBoxLp : Lp ℂ 2 (volume : Measure ℝ) :=
  indicatorConstLp 2 (s := Set.Ico (0 : ℝ) 1) measurableSet_Ico
    (by rw [Real.volume_Ico, sub_zero]; exact ENNReal.ofReal_ne_top) (1 : ℂ)
private lemma norm_unitBoxLp : ‖unitBoxLp‖ = 1 := by
  rw [unitBoxLp, norm_indicatorConstLp two_ne_zero ENNReal.ofNat_ne_top]
  simp [Measure.real, Real.volume_Ico]
/-- Gabor analysis energy `∑' km : ℤ × ℤ, ‖⟪gaborSystemLp g α β km, f⟫_ℂ‖ ^ 2`. -/
def gaborAnalysisEnergy (g : Lp ℂ 2 (volume : Measure ℝ)) (α β : ℝ)
    (f : Lp ℂ 2 (volume : Measure ℝ)) : ℝ :=
  ∑' km : ℤ × ℤ, ‖⟪gaborSystemLp g α β km, f⟫_ℂ‖ ^ 2
theorem gaborAnalysisEnergy_def (g : Lp ℂ 2 (volume : Measure ℝ)) (α β : ℝ)
    (f : Lp ℂ 2 (volume : Measure ℝ)) : gaborAnalysisEnergy g α β f =
      ∑' km : ℤ × ℤ, ‖⟪gaborSystemLp g α β km, f⟫_ℂ‖ ^ 2 := by rfl
@[simp, grind =] theorem gaborAnalysisEnergy_apply (g : Lp ℂ 2 (volume : Measure ℝ)) (α β : ℝ)
    (f : Lp ℂ 2 (volume : Measure ℝ)) : gaborAnalysisEnergy g α β f =
      ∑' km : ℤ × ℤ, ‖⟪gaborSystemLp g α β km, f⟫_ℂ‖ ^ 2 := by rfl
/-- The Gabor analysis energy of the zero signal vanishes. -/
theorem gaborAnalysisEnergy_eq_zero_of_zero (g : Lp ℂ 2 (volume : Measure ℝ)) (α β : ℝ) :
    gaborAnalysisEnergy g α β 0 = 0 := by simp
/-- Quadratic scaling of `gaborAnalysisEnergy` in the signal `f`. -/
theorem gaborAnalysisEnergy_smul (g : Lp ℂ 2 (volume : Measure ℝ)) (α β : ℝ) (c : ℂ)
    (f : Lp ℂ 2 (volume : Measure ℝ)) : gaborAnalysisEnergy g α β (c • f) =
      ‖c‖ ^ 2 * gaborAnalysisEnergy g α β f := by
  simp only [gaborAnalysisEnergy_apply, inner_smul_right, norm_mul, mul_pow, tsum_mul_left]
/-- Quadratic scaling of `gaborAnalysisEnergy` in the window `g`. -/
theorem gaborAnalysisEnergy_smul_left (c : ℂ) (g : Lp ℂ 2 (volume : Measure ℝ)) (α β : ℝ)
    (f : Lp ℂ 2 (volume : Measure ℝ)) : gaborAnalysisEnergy (c • g) α β f =
      ‖c‖ ^ 2 * gaborAnalysisEnergy g α β f := by
  simp only [gaborAnalysisEnergy_apply, gaborSystemLp_apply, map_smul, inner_smul_left, norm_mul,
    RCLike.norm_conj, mul_pow, tsum_mul_left]
/-- Optimal lower Gabor frame bound on `L²(ℝ, ℂ)` (guarded to `0` off frames). -/
def lowerFrameBoundLp (g : Lp ℂ 2 (volume : Measure ℝ)) (α β : ℝ) : ℝ := by
  classical exact (if IsGaborFrameLp g α β then
    sSup {A : ℝ | ∀ f : Lp ℂ 2 (volume : Measure ℝ), A * ‖f‖ ^ 2 ≤ gaborAnalysisEnergy g α β f}
  else 0)
/-- Optimal upper Gabor frame bound on `L²(ℝ, ℂ)` (guarded to `0` off frames). -/
def upperFrameBoundLp (g : Lp ℂ 2 (volume : Measure ℝ)) (α β : ℝ) : ℝ := by
  classical exact (if IsGaborFrameLp g α β then
    sInf {B : ℝ | ∀ f : Lp ℂ 2 (volume : Measure ℝ), gaborAnalysisEnergy g α β f ≤ B * ‖f‖ ^ 2}
  else 0)
/-- Unfolding `lowerFrameBoundLp` when `IsGaborFrameLp g α β` holds. -/
theorem lowerFrameBoundLp_of_isGaborFrameLp {g : Lp ℂ 2 (volume : Measure ℝ)} {α β : ℝ}
    (hf : IsGaborFrameLp g α β) : lowerFrameBoundLp g α β = sSup {A : ℝ |
      ∀ f : Lp ℂ 2 (volume : Measure ℝ), A * ‖f‖ ^ 2 ≤ gaborAnalysisEnergy g α β f} := by
  classical rw [lowerFrameBoundLp]; split_ifs; rfl
/-- Unfolding `upperFrameBoundLp` when `IsGaborFrameLp g α β` holds. -/
theorem upperFrameBoundLp_of_isGaborFrameLp {g : Lp ℂ 2 (volume : Measure ℝ)} {α β : ℝ}
    (hf : IsGaborFrameLp g α β) : upperFrameBoundLp g α β = sInf {B : ℝ |
      ∀ f : Lp ℂ 2 (volume : Measure ℝ), gaborAnalysisEnergy g α β f ≤ B * ‖f‖ ^ 2} := by
  classical rw [upperFrameBoundLp]; split_ifs; rfl
/-- Guard value `lowerFrameBoundLp g α β = 0` when `¬ IsGaborFrameLp g α β`. -/
theorem lowerFrameBoundLp_of_not_isGaborFrameLp {g : Lp ℂ 2 (volume : Measure ℝ)} {α β : ℝ}
    (hf : ¬ IsGaborFrameLp g α β) : lowerFrameBoundLp g α β = 0 := by
  classical rw [lowerFrameBoundLp]; split_ifs; rfl
/-- Guard value `upperFrameBoundLp g α β = 0` when `¬ IsGaborFrameLp g α β`. -/
theorem upperFrameBoundLp_of_not_isGaborFrameLp {g : Lp ℂ 2 (volume : Measure ℝ)} {α β : ℝ}
    (hf : ¬ IsGaborFrameLp g α β) : upperFrameBoundLp g α β = 0 := by
  classical rw [upperFrameBoundLp]; split_ifs; rfl
/-- Optimal lower Gabor frame bound for a function `g : ℝ → ℂ` (guarded to `0` off frames). -/
def lowerFrameBound (g : ℝ → ℂ) (α β : ℝ) : ℝ := by
  classical exact if h : IsGaborFrame g α β then lowerFrameBoundLp (h.memLp_two.toLp g) α β else 0
/-- Optimal upper Gabor frame bound for a function `g : ℝ → ℂ` (guarded to `0` off frames). -/
def upperFrameBound (g : ℝ → ℂ) (α β : ℝ) : ℝ := by
  classical exact if h : IsGaborFrame g α β then upperFrameBoundLp (h.memLp_two.toLp g) α β else 0
/-- `lowerFrameBound` agrees with `lowerFrameBoundLp (hg.toLp g) α β` independently of `hg`. -/
theorem lowerFrameBound_eq_lowerFrameBoundLp {g : ℝ → ℂ} (hg : MemLp g 2 volume) (α β : ℝ) :
    lowerFrameBound g α β = lowerFrameBoundLp (hg.toLp g) α β := by
  classical rw [lowerFrameBound]; split_ifs with h
  · rw [MemLp.toLp_congr h.memLp_two hg .rfl]
  · exact (lowerFrameBoundLp_of_not_isGaborFrameLp fun hl ↦ h (isGaborFrame_iff.mpr ⟨hg, hl⟩)).symm
/-- `upperFrameBound` agrees with `upperFrameBoundLp (hg.toLp g) α β` independently of `hg`. -/
theorem upperFrameBound_eq_upperFrameBoundLp {g : ℝ → ℂ} (hg : MemLp g 2 volume) (α β : ℝ) :
    upperFrameBound g α β = upperFrameBoundLp (hg.toLp g) α β := by
  classical rw [upperFrameBound]; split_ifs with h
  · rw [MemLp.toLp_congr h.memLp_two hg .rfl]
  · exact (upperFrameBoundLp_of_not_isGaborFrameLp fun hl ↦ h (isGaborFrame_iff.mpr ⟨hg, hl⟩)).symm
/-- Guard value `lowerFrameBound g α β = 0` when `¬ IsGaborFrame g α β`. -/
theorem lowerFrameBound_of_not_isGaborFrame {g : ℝ → ℂ} {α β : ℝ} (hf : ¬ IsGaborFrame g α β) :
    lowerFrameBound g α β = 0 := by classical rw [lowerFrameBound]; split_ifs; rfl
/-- Guard value `upperFrameBound g α β = 0` when `¬ IsGaborFrame g α β`. -/
theorem upperFrameBound_of_not_isGaborFrame {g : ℝ → ℂ} {α β : ℝ} (hf : ¬ IsGaborFrame g α β) :
    upperFrameBound g α β = 0 := by classical rw [upperFrameBound]; split_ifs; rfl
private lemma bddAbove_lowerFrameSet {g : Lp ℂ 2 (volume : Measure ℝ)} {α β : ℝ}
    (hf : IsGaborFrameLp g α β) : BddAbove {A : ℝ | ∀ f : Lp ℂ 2 (volume : Measure ℝ),
      A * ‖f‖ ^ 2 ≤ gaborAnalysisEnergy g α β f} := by
  obtain ⟨_, B, hframe⟩ := isGaborFrameLp_iff.mp hf; refine ⟨B, fun A hA ↦ ?_⟩
  have h1 := hA unitBoxLp
  have h2 := ((InnerProductSpace.isHilbertFrame_iff.mp hframe).2.2 unitBoxLp).2.2
  rw [norm_unitBoxLp, one_pow, mul_one] at h1 h2; exact h1.trans h2
private lemma bddBelow_upperFrameSet (g : Lp ℂ 2 (volume : Measure ℝ)) (α β : ℝ) :
    BddBelow {B : ℝ | ∀ f : Lp ℂ 2 (volume : Measure ℝ),
      gaborAnalysisEnergy g α β f ≤ B * ‖f‖ ^ 2} := by
  refine ⟨0, fun B hB ↦ ?_⟩
  have h1 := hB unitBoxLp; rw [norm_unitBoxLp, one_pow, mul_one] at h1
  exact (tsum_nonneg fun _ ↦ sq_nonneg _).trans h1
/-- Any uniform lower bound on a Gabor frame lies at most `lowerFrameBoundLp g α β`. -/
theorem le_lowerFrameBoundLp_of_forall {g : Lp ℂ 2 (volume : Measure ℝ)} {α β A : ℝ}
    (hf : IsGaborFrameLp g α β)
    (hA : ∀ f : Lp ℂ 2 (volume : Measure ℝ), A * ‖f‖ ^ 2 ≤ gaborAnalysisEnergy g α β f) :
    A ≤ lowerFrameBoundLp g α β := by
  rw [lowerFrameBoundLp_of_isGaborFrameLp hf]; exact le_csSup (bddAbove_lowerFrameSet hf) hA
/-- `lowerFrameBoundLp g α β ≤ B` whenever every admissible lower bound `A` satisfies `A ≤ B`. -/
theorem lowerFrameBoundLp_le_of_forall {g : Lp ℂ 2 (volume : Measure ℝ)} {α β B : ℝ}
    (hB : ∀ A : ℝ, (∀ f : Lp ℂ 2 (volume : Measure ℝ),
      A * ‖f‖ ^ 2 ≤ gaborAnalysisEnergy g α β f) → A ≤ B) : lowerFrameBoundLp g α β ≤ B := by
  by_cases hf : IsGaborFrameLp g α β
  · obtain ⟨A₀, _, hframe⟩ := isGaborFrameLp_iff.mp hf
    rw [lowerFrameBoundLp_of_isGaborFrameLp hf]
    exact csSup_le ⟨A₀, fun f ↦ ((InnerProductSpace.isHilbertFrame_iff.mp hframe).2.2 f).2.1⟩ hB
  · rw [lowerFrameBoundLp_of_not_isGaborFrameLp hf]
    exact hB 0 fun f ↦ by rw [zero_mul]; exact tsum_nonneg fun _ ↦ sq_nonneg _
/-- Any uniform upper bound dominates `upperFrameBoundLp g α β`. -/
theorem upperFrameBoundLp_le_of_forall {g : Lp ℂ 2 (volume : Measure ℝ)} {α β B : ℝ}
    (hB : ∀ f : Lp ℂ 2 (volume : Measure ℝ), gaborAnalysisEnergy g α β f ≤ B * ‖f‖ ^ 2) :
    upperFrameBoundLp g α β ≤ B := by
  by_cases hf : IsGaborFrameLp g α β
  · rw [upperFrameBoundLp_of_isGaborFrameLp hf]; exact csInf_le (bddBelow_upperFrameSet g α β) hB
  · rw [upperFrameBoundLp_of_not_isGaborFrameLp hf]
    have h1 := hB unitBoxLp; rw [norm_unitBoxLp, one_pow, mul_one] at h1
    exact (tsum_nonneg fun _ ↦ sq_nonneg _).trans h1
/-- Optimality of `lowerFrameBoundLp`: any `(A, B)`-Gabor frame has `A ≤ lowerFrameBoundLp`. -/
theorem le_lowerFrameBoundLp_of_isHilbertFrame {g : Lp ℂ 2 (volume : Measure ℝ)} {α β A B : ℝ}
    (h : InnerProductSpace.IsHilbertFrame ℂ (gaborSystemLp g α β) A B) :
    A ≤ lowerFrameBoundLp g α β :=
  le_lowerFrameBoundLp_of_forall (isGaborFrameLp_iff.mpr ⟨A, B, h⟩) fun f ↦
    ((InnerProductSpace.isHilbertFrame_iff.mp h).2.2 f).2.1
/-- Optimality of `upperFrameBoundLp`: any `(A, B)`-Gabor frame has `upperFrameBoundLp ≤ B`. -/
theorem upperFrameBoundLp_le_of_isHilbertFrame {g : Lp ℂ 2 (volume : Measure ℝ)} {α β A B : ℝ}
    (h : InnerProductSpace.IsHilbertFrame ℂ (gaborSystemLp g α β) A B) :
    upperFrameBoundLp g α β ≤ B :=
  upperFrameBoundLp_le_of_forall fun f ↦ ((InnerProductSpace.isHilbertFrame_iff.mp h).2.2 f).2.2
/-- Strict positivity of the optimal lower frame bound of a Gabor frame. -/
theorem IsGaborFrameLp.lowerFrameBoundLp_pos {g : Lp ℂ 2 (volume : Measure ℝ)} {α β : ℝ}
    (hf : IsGaborFrameLp g α β) : 0 < lowerFrameBoundLp g α β := by
  obtain ⟨A, _, h⟩ := isGaborFrameLp_iff.mp hf
  exact (InnerProductSpace.isHilbertFrame_iff.mp h).1.trans_le
    (le_lowerFrameBoundLp_of_isHilbertFrame h)
/-- Ordering `lowerFrameBoundLp ≤ upperFrameBoundLp` for every Gabor frame. -/
theorem IsGaborFrameLp.lowerFrameBoundLp_le_upperFrameBoundLp {g : Lp ℂ 2 (volume : Measure ℝ)}
    {α β : ℝ} (hf : IsGaborFrameLp g α β) :
    lowerFrameBoundLp g α β ≤ upperFrameBoundLp g α β := by
  obtain ⟨_, B₀, hframe⟩ := isGaborFrameLp_iff.mp hf
  rw [upperFrameBoundLp_of_isGaborFrameLp hf]
  refine le_csInf ⟨B₀, fun f ↦ ((InnerProductSpace.isHilbertFrame_iff.mp hframe).2.2 f).2.2⟩
    fun B hB ↦ lowerFrameBoundLp_le_of_forall fun A hA ↦ ?_
  have h1 := hA unitBoxLp; have h2 := hB unitBoxLp
  rw [norm_unitBoxLp, one_pow, mul_one] at h1 h2; exact h1.trans h2
/-- Every Gabor frame is a Hilbert frame with its optimal frame bounds. -/
theorem IsGaborFrameLp.isHilbertFrame_optimal {g : Lp ℂ 2 (volume : Measure ℝ)} {α β : ℝ}
    (hf : IsGaborFrameLp g α β) : InnerProductSpace.IsHilbertFrame ℂ (gaborSystemLp g α β)
      (lowerFrameBoundLp g α β) (upperFrameBoundLp g α β) := by
  obtain ⟨_, B₀, hframe⟩ := isGaborFrameLp_iff.mp hf
  refine InnerProductSpace.isHilbertFrame_iff.mpr
    ⟨hf.lowerFrameBoundLp_pos, hf.lowerFrameBoundLp_le_upperFrameBoundLp, fun f ↦ ?_⟩
  refine ⟨((InnerProductSpace.isHilbertFrame_iff.mp hframe).2.2 f).1, ?_, ?_⟩
  · by_cases hf0 : f = 0
    · subst hf0; simp
    · have hn : 0 < ‖f‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hf0)
      rw [← le_div_iff₀ hn]
      exact lowerFrameBoundLp_le_of_forall fun A hA ↦ (le_div_iff₀ hn).mpr (hA f)
  · by_cases hf0 : f = 0
    · subst hf0; simp
    · have hn : 0 < ‖f‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hf0)
      rw [← div_le_iff₀ hn, upperFrameBoundLp_of_isGaborFrameLp hf]
      exact le_csInf ⟨B₀, fun u ↦ ((InnerProductSpace.isHilbertFrame_iff.mp hframe).2.2 u).2.2⟩
        fun B hB ↦ (div_le_iff₀ hn).mpr (hB f)
private lemma norm_inv_smul_eq_one {f : Lp ℂ 2 (volume : Measure ℝ)} (hf0 : f ≠ 0) :
    ‖(‖f‖⁻¹ : ℂ) • f‖ = 1 := by
  simp [norm_smul, Complex.norm_real, inv_mul_cancel₀ (norm_pos_iff.mpr hf0).ne']
private lemma gaborAnalysisEnergy_inv_norm_smul {g : Lp ℂ 2 (volume : Measure ℝ)} {α β : ℝ}
    (f : Lp ℂ 2 (volume : Measure ℝ)) :
    gaborAnalysisEnergy g α β ((‖f‖⁻¹ : ℂ) • f) = gaborAnalysisEnergy g α β f / ‖f‖ ^ 2 := by
  rw [gaborAnalysisEnergy_smul, norm_inv, Complex.norm_real,
    Real.norm_of_nonneg (norm_nonneg f), inv_pow, div_eq_inv_mul]
/-- Unit-vector lower bound characterization for `lowerFrameBoundLp`. -/
theorem le_lowerFrameBoundLp_of_norm_one {g : Lp ℂ 2 (volume : Measure ℝ)} {α β A : ℝ}
    (hf : IsGaborFrameLp g α β)
    (hA : ∀ f : Lp ℂ 2 (volume : Measure ℝ), ‖f‖ = 1 → A ≤ gaborAnalysisEnergy g α β f) :
    A ≤ lowerFrameBoundLp g α β := by
  refine le_lowerFrameBoundLp_of_forall hf fun f ↦ ?_
  by_cases hf0 : f = 0
  · subst hf0; simp
  · rw [← le_div_iff₀ (sq_pos_of_pos (norm_pos_iff.mpr hf0)),
      ← gaborAnalysisEnergy_inv_norm_smul f]; exact hA _ (norm_inv_smul_eq_one hf0)
/-- Unit-vector upper bound characterization for `upperFrameBoundLp`. -/
theorem upperFrameBoundLp_le_of_norm_one {g : Lp ℂ 2 (volume : Measure ℝ)} {α β B : ℝ}
    (hB : ∀ f : Lp ℂ 2 (volume : Measure ℝ), ‖f‖ = 1 → gaborAnalysisEnergy g α β f ≤ B) :
    upperFrameBoundLp g α β ≤ B := by
  refine upperFrameBoundLp_le_of_forall fun f ↦ ?_
  by_cases hf0 : f = 0
  · subst hf0; simp
  · rw [← div_le_iff₀ (sq_pos_of_pos (norm_pos_iff.mpr hf0)),
      ← gaborAnalysisEnergy_inv_norm_smul f]; exact hB _ (norm_inv_smul_eq_one hf0)
/-- Sharpness of `lowerFrameBoundLp`: for `ε > 0`, some unit vector has energy `< lower + ε`. -/
theorem exists_norm_one_gaborAnalysisEnergy_lt_add {g : Lp ℂ 2 (volume : Measure ℝ)} {α β ε : ℝ}
    (hf : IsGaborFrameLp g α β) (hε : 0 < ε) : ∃ f : Lp ℂ 2 (volume : Measure ℝ),
      ‖f‖ = 1 ∧ gaborAnalysisEnergy g α β f < lowerFrameBoundLp g α β + ε := by
  by_contra h; push Not at h; linarith [le_lowerFrameBoundLp_of_norm_one hf h]
/-- Sharpness of `upperFrameBoundLp`: for `B < upper`, some unit vector has energy `> B`. -/
theorem exists_norm_one_lt_gaborAnalysisEnergy {g : Lp ℂ 2 (volume : Measure ℝ)} {α β B : ℝ}
    (hB : B < upperFrameBoundLp g α β) :
    ∃ f : Lp ℂ 2 (volume : Measure ℝ), ‖f‖ = 1 ∧ B < gaborAnalysisEnergy g α β f := by
  by_contra h; push Not at h; linarith [upperFrameBoundLp_le_of_norm_one h]
/-! ### 2. Frame-bound invariances -/

private lemma frameBoundsLp_eq_of_energy_map {g₁ g₂ : Lp ℂ 2 (volume : Measure ℝ)}
    {α₁ β₁ α₂ β₂ c : ℝ} (hc : 0 < c)
    (e : Lp ℂ 2 (volume : Measure ℝ) → Lp ℂ 2 (volume : Measure ℝ))
    (he_norm : ∀ f, ‖e f‖ = ‖f‖) (he_surj : Function.Surjective e)
    (hframe : IsGaborFrameLp g₂ α₂ β₂ ↔ IsGaborFrameLp g₁ α₁ β₁)
    (henergy : ∀ f, gaborAnalysisEnergy g₂ α₂ β₂ f = c * gaborAnalysisEnergy g₁ α₁ β₁ (e f)) :
    lowerFrameBoundLp g₂ α₂ β₂ = c * lowerFrameBoundLp g₁ α₁ β₁ ∧
      upperFrameBoundLp g₂ α₂ β₂ = c * upperFrameBoundLp g₁ α₁ β₁ := by
  by_cases hf₁ : IsGaborFrameLp g₁ α₁ β₁
  · have hf₂ := hframe.mpr hf₁
    have hlow : ∀ A, (∀ f, A * ‖f‖ ^ 2 ≤ gaborAnalysisEnergy g₂ α₂ β₂ f) ↔
        (∀ h, (A / c) * ‖h‖ ^ 2 ≤ gaborAnalysisEnergy g₁ α₁ β₁ h) := fun A ↦
      ⟨fun hA u ↦ by obtain ⟨f, rfl⟩ := he_surj u; have h := hA f; rw [henergy, ← he_norm f] at h
                     rwa [div_mul_eq_mul_div, div_le_iff₀ hc, mul_comm _ c],
       fun hA f ↦ by have h := hA (e f); rw [he_norm f, div_mul_eq_mul_div, div_le_iff₀ hc,
                       mul_comm _ c] at h; rwa [henergy]⟩
    have hup : ∀ B, (∀ f, gaborAnalysisEnergy g₂ α₂ β₂ f ≤ B * ‖f‖ ^ 2) ↔
        (∀ h, gaborAnalysisEnergy g₁ α₁ β₁ h ≤ (B / c) * ‖h‖ ^ 2) := fun B ↦
      ⟨fun hB u ↦ by obtain ⟨f, rfl⟩ := he_surj u; have h := hB f; rw [henergy, ← he_norm f] at h
                     rwa [div_mul_eq_mul_div, le_div_iff₀ hc, mul_comm _ c],
       fun hB f ↦ by have h := hB (e f); rw [he_norm f, div_mul_eq_mul_div, le_div_iff₀ hc,
                       mul_comm _ c] at h; rwa [henergy]⟩
    have hopt := (InnerProductSpace.isHilbertFrame_iff.mp hf₁.isHilbertFrame_optimal).2.2
    refine ⟨le_antisymm (lowerFrameBoundLp_le_of_forall fun A hA ↦ ?_)
        (le_lowerFrameBoundLp_of_forall hf₂ ((hlow _).mpr fun u ↦ ?_)),
      le_antisymm (upperFrameBoundLp_le_of_forall ((hup _).mpr fun u ↦ ?_)) ?_⟩
    · have h := le_lowerFrameBoundLp_of_forall hf₁ ((hlow A).mp hA)
      rwa [div_le_iff₀ hc, mul_comm _ c] at h
    · rw [mul_div_cancel_left₀ _ hc.ne']; exact (hopt u).2.1
    · rw [mul_div_cancel_left₀ _ hc.ne']; exact (hopt u).2.2
    · obtain ⟨_, B₀, hframe₂⟩ := isGaborFrameLp_iff.mp hf₂
      rw [upperFrameBoundLp_of_isGaborFrameLp hf₂]
      refine le_csInf ⟨B₀, fun u ↦ ((InnerProductSpace.isHilbertFrame_iff.mp hframe₂).2.2 u).2.2⟩
        fun B hB ↦ ?_
      have h := upperFrameBoundLp_le_of_forall ((hup B).mp hB)
      rwa [le_div_iff₀ hc, mul_comm _ c] at h
  · have hf₂ := mt hframe.mp hf₁
    simp [lowerFrameBoundLp_of_not_isGaborFrameLp hf₁, lowerFrameBoundLp_of_not_isGaborFrameLp hf₂,
      upperFrameBoundLp_of_not_isGaborFrameLp hf₁, upperFrameBoundLp_of_not_isGaborFrameLp hf₂]
/-- Scalar invariance of the optimal lower Gabor frame bound on `L²(ℝ, ℂ)`. -/
theorem lowerFrameBoundLp_smul {c : ℂ} (hc : c ≠ 0) (g : Lp ℂ 2 (volume : Measure ℝ)) (α β : ℝ) :
    lowerFrameBoundLp (c • g) α β = ‖c‖ ^ 2 * lowerFrameBoundLp g α β :=
  (frameBoundsLp_eq_of_energy_map (pow_pos (norm_pos_iff.mpr hc) 2) id (fun _ ↦ rfl)
    Function.surjective_id (isGaborFrameLp_smul_iff hc g α β)
    (fun f ↦ gaborAnalysisEnergy_smul_left c g α β f)).1
/-- Scalar invariance of the optimal upper Gabor frame bound on `L²(ℝ, ℂ)`. -/
theorem upperFrameBoundLp_smul {c : ℂ} (hc : c ≠ 0) (g : Lp ℂ 2 (volume : Measure ℝ)) (α β : ℝ) :
    upperFrameBoundLp (c • g) α β = ‖c‖ ^ 2 * upperFrameBoundLp g α β :=
  (frameBoundsLp_eq_of_energy_map (pow_pos (norm_pos_iff.mpr hc) 2) id (fun _ ↦ rfl)
    Function.surjective_id (isGaborFrameLp_smul_iff hc g α β)
    (fun f ↦ gaborAnalysisEnergy_smul_left c g α β f)).2
private lemma frameBounds_const_mul {c : ℂ} (hc : c ≠ 0) (g : ℝ → ℂ) (α β : ℝ) :
    lowerFrameBound (fun x ↦ c * g x) α β = ‖c‖ ^ 2 * lowerFrameBound g α β ∧
      upperFrameBound (fun x ↦ c * g x) α β = ‖c‖ ^ 2 * upperFrameBound g α β := by
  by_cases hf : IsGaborFrame g α β
  · have hg := hf.memLp_two; have hcg : MemLp (fun x ↦ c * g x) 2 volume := hg.const_smul c
    have hto : hcg.toLp (fun x ↦ c * g x) = c • hg.toLp g := Lp.ext (by
      filter_upwards [hcg.coeFn_toLp, Lp.coeFn_smul c (hg.toLp g), hg.coeFn_toLp] with x h1 h2 h3
      simp only [Pi.smul_apply, smul_eq_mul] at h2; rw [h1, h2, h3])
    rw [lowerFrameBound_eq_lowerFrameBoundLp hcg, lowerFrameBound_eq_lowerFrameBoundLp hg,
      upperFrameBound_eq_upperFrameBoundLp hcg, upperFrameBound_eq_upperFrameBoundLp hg, hto,
      lowerFrameBoundLp_smul hc, upperFrameBoundLp_smul hc]; exact ⟨rfl, rfl⟩
  · have hnf : ¬ IsGaborFrame (fun x ↦ c * g x) α β := by rwa [isGaborFrame_const_mul_iff hc]
    simp [lowerFrameBound_of_not_isGaborFrame hf, lowerFrameBound_of_not_isGaborFrame hnf,
      upperFrameBound_of_not_isGaborFrame hf, upperFrameBound_of_not_isGaborFrame hnf]
/-- Scalar invariance of `lowerFrameBound` for functions `g : ℝ → ℂ`. -/
theorem lowerFrameBound_const_mul {c : ℂ} (hc : c ≠ 0) (g : ℝ → ℂ) (α β : ℝ) :
    lowerFrameBound (fun x ↦ c * g x) α β = ‖c‖ ^ 2 * lowerFrameBound g α β :=
  (frameBounds_const_mul hc g α β).1
/-- Scalar invariance of `upperFrameBound` for functions `g : ℝ → ℂ`. -/
theorem upperFrameBound_const_mul {c : ℂ} (hc : c ≠ 0) (g : ℝ → ℂ) (α β : ℝ) :
    upperFrameBound (fun x ↦ c * g x) α β = ‖c‖ ^ 2 * upperFrameBound g α β :=
  (frameBounds_const_mul hc g α β).2

private lemma norm_exp_two_pi_I (a b : ℝ) :
    ‖Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (a : ℂ) * (b : ℂ))‖ = 1 := by
  rw [show 2 * (Real.pi : ℂ) * Complex.I * (a : ℂ) * (b : ℂ) =
      ((2 * Real.pi * a * b : ℝ) : ℂ) * Complex.I by push_cast; ring,
    Complex.norm_exp_ofReal_mul_I]
private lemma timeFreqShiftLp_translateLp (a x y : ℝ) (g : Lp ℂ 2 (volume : Measure ℝ)) :
    timeFreqShiftLp x y (translateLp a g) =
      Complex.exp (2 * Real.pi * Complex.I * a * y) • translateLp a (timeFreqShiftLp x y g) := by
  have hmul := congrArg (Complex.exp (2 * Real.pi * Complex.I * a * y) • ·)
    (translateLp_modulateLp_comm a y (translateLp x g))
  rw [smul_smul, ← Complex.exp_add,
    show 2 * (Real.pi : ℂ) * Complex.I * (a : ℂ) * (y : ℂ) +
      -2 * (Real.pi : ℂ) * Complex.I * (a : ℂ) * (y : ℂ) = 0 by ring,
    Complex.exp_zero, one_smul, timeFreqShiftLp_apply] at hmul
  rw [timeFreqShiftLp_apply, timeFreqShiftLp_apply, ← translateLp_add, add_comm x a,
    translateLp_add]; exact hmul.symm
private lemma norm_inner_gaborSystemLp_translateLp (a : ℝ) (g : Lp ℂ 2 (volume : Measure ℝ))
    (α β : ℝ) (f : Lp ℂ 2 (volume : Measure ℝ)) (km : ℤ × ℤ) :
    ‖⟪gaborSystemLp (translateLp a g) α β km, f⟫_ℂ‖ =
      ‖⟪gaborSystemLp g α β km, translateLp (-a) f⟫_ℂ‖ := by
  rw [gaborSystemLp_apply, gaborSystemLp_apply, timeFreqShiftLp_translateLp, inner_smul_left,
    norm_mul, RCLike.norm_conj, norm_exp_two_pi_I, one_mul]
  nth_rw 1 [← LinearIsometryEquiv.apply_symm_apply (translateLp a) f]
  rw [(translateLp a).inner_map_map, translateLp_symm]
/-- Translation invariance of Gabor analysis energy. -/
theorem gaborAnalysisEnergy_translateLp (a : ℝ) (g : Lp ℂ 2 (volume : Measure ℝ)) (α β : ℝ)
    (f : Lp ℂ 2 (volume : Measure ℝ)) : gaborAnalysisEnergy (translateLp a g) α β f =
      gaborAnalysisEnergy g α β (translateLp (-a) f) := by
  simp only [gaborAnalysisEnergy_apply]
  exact tsum_congr fun km ↦ congrArg (· ^ 2) (norm_inner_gaborSystemLp_translateLp a g α β f km)
/-- Translation invariance of `IsGaborFrameLp`. -/
theorem isGaborFrameLp_translateLp_iff (a : ℝ) (g : Lp ℂ 2 (volume : Measure ℝ)) (α β : ℝ) :
    IsGaborFrameLp (translateLp a g) α β ↔ IsGaborFrameLp g α β := by
  have heq : ∀ f, (fun km : ℤ × ℤ ↦ ‖⟪gaborSystemLp (translateLp a g) α β km, f⟫_ℂ‖ ^ 2) =
      fun km : ℤ × ℤ ↦ ‖⟪gaborSystemLp g α β km, translateLp (-a) f⟫_ℂ‖ ^ 2 :=
    fun f ↦ funext fun km ↦ congrArg (· ^ 2) (norm_inner_gaborSystemLp_translateLp a g α β f km)
  simp only [isGaborFrameLp_iff, InnerProductSpace.isHilbertFrame_iff]
  refine exists₂_congr fun A B ↦ and_congr_right fun _ ↦ and_congr_right fun _ ↦
    ⟨fun h f ↦ ?_, fun h f ↦ ?_⟩
  · have hf := h (translateLp a f); have heq' := heq (translateLp a f)
    rw [← translateLp_symm, LinearIsometryEquiv.symm_apply_apply] at heq'
    rw [heq'] at hf; simpa only [(translateLp a).norm_map] using hf
  · have hf := h (translateLp (-a) f); rw [heq f]
    simpa only [(translateLp (-a)).norm_map] using hf
/-- Translation invariance of `IsGaborFrame`. -/
theorem isGaborFrame_translateFun_iff (a : ℝ) (g : ℝ → ℂ) (α β : ℝ) :
    IsGaborFrame (translateFun a g) α β ↔ IsGaborFrame g α β := by
  have hmem : MemLp (translateFun a g) 2 volume ↔ MemLp g 2 volume :=
    ⟨fun htr ↦ (htr.comp_measurePreserving (measurePreserving_sub_right volume (-a))).ae_eq
        (.of_forall fun x ↦ by simp [translateFun_apply]),
      fun hg ↦ by simpa only [translateFun_def, Function.comp_def] using
        hg.comp_measurePreserving (measurePreserving_sub_right volume a)⟩
  have htoLp : ∀ (hg : MemLp g 2 volume) (htr : MemLp (translateFun a g) 2 volume),
      htr.toLp (translateFun a g) = translateLp a (hg.toLp g) := fun hg htr ↦ Lp.ext (by
    filter_upwards [htr.coeFn_toLp, coeFn_translateLp_toLp a hg] with x h1 h2
    exact h1.trans h2.symm)
  simp only [isGaborFrame_iff]
  exact ⟨fun ⟨htr, hf⟩ ↦ ⟨hmem.mp htr, by rwa [htoLp (hmem.mp htr) htr,
      isGaborFrameLp_translateLp_iff] at hf⟩,
    fun ⟨hg, hf⟩ ↦ ⟨hmem.mpr hg, by rwa [htoLp hg (hmem.mpr hg), isGaborFrameLp_translateLp_iff]⟩⟩
private lemma frameBoundsLp_translateLp (a : ℝ) (g : Lp ℂ 2 (volume : Measure ℝ)) (α β : ℝ) :
    lowerFrameBoundLp (translateLp a g) α β = lowerFrameBoundLp g α β ∧
      upperFrameBoundLp (translateLp a g) α β = upperFrameBoundLp g α β := by
  simpa only [one_mul] using frameBoundsLp_eq_of_energy_map one_pos (translateLp (-a))
    (fun f ↦ (translateLp (-a)).norm_map f) (translateLp (-a)).surjective
    (isGaborFrameLp_translateLp_iff a g α β)
    (fun f ↦ by simpa only [one_mul] using gaborAnalysisEnergy_translateLp a g α β f)
/-- Translation invariance of the optimal lower Gabor frame bound on `L²(ℝ, ℂ)`. -/
theorem lowerFrameBoundLp_translateLp (a : ℝ) (g : Lp ℂ 2 (volume : Measure ℝ)) (α β : ℝ) :
    lowerFrameBoundLp (translateLp a g) α β = lowerFrameBoundLp g α β :=
  (frameBoundsLp_translateLp a g α β).1
/-- Translation invariance of the optimal upper Gabor frame bound on `L²(ℝ, ℂ)`. -/
theorem upperFrameBoundLp_translateLp (a : ℝ) (g : Lp ℂ 2 (volume : Measure ℝ)) (α β : ℝ) :
    upperFrameBoundLp (translateLp a g) α β = upperFrameBoundLp g α β :=
  (frameBoundsLp_translateLp a g α β).2
private lemma frameBounds_translateFun (a : ℝ) (g : ℝ → ℂ) (α β : ℝ) :
    lowerFrameBound (translateFun a g) α β = lowerFrameBound g α β ∧
      upperFrameBound (translateFun a g) α β = upperFrameBound g α β := by
  by_cases hf : IsGaborFrame g α β
  · have hg := hf.memLp_two
    have htr : MemLp (translateFun a g) 2 volume := by
      simpa only [translateFun_def, Function.comp_def] using
        hg.comp_measurePreserving (measurePreserving_sub_right volume a)
    have heq : htr.toLp (translateFun a g) = translateLp a (hg.toLp g) :=
      Lp.ext (htr.coeFn_toLp.trans (coeFn_translateLp_toLp a hg).symm)
    rw [lowerFrameBound_eq_lowerFrameBoundLp htr, lowerFrameBound_eq_lowerFrameBoundLp hg,
      upperFrameBound_eq_upperFrameBoundLp htr, upperFrameBound_eq_upperFrameBoundLp hg, heq,
      lowerFrameBoundLp_translateLp, upperFrameBoundLp_translateLp]; exact ⟨rfl, rfl⟩
  · have hnf : ¬ IsGaborFrame (translateFun a g) α β := by rwa [isGaborFrame_translateFun_iff]
    simp [lowerFrameBound_of_not_isGaborFrame hf, lowerFrameBound_of_not_isGaborFrame hnf,
      upperFrameBound_of_not_isGaborFrame hf, upperFrameBound_of_not_isGaborFrame hnf]
/-- Translation invariance of `lowerFrameBound` for functions `g : ℝ → ℂ`. -/
theorem lowerFrameBound_translateFun (a : ℝ) (g : ℝ → ℂ) (α β : ℝ) :
    lowerFrameBound (translateFun a g) α β = lowerFrameBound g α β :=
  (frameBounds_translateFun a g α β).1
/-- Translation invariance of `upperFrameBound` for functions `g : ℝ → ℂ`. -/
theorem upperFrameBound_translateFun (a : ℝ) (g : ℝ → ℂ) (α β : ℝ) :
    upperFrameBound (translateFun a g) α β = upperFrameBound g α β :=
  (frameBounds_translateFun a g α β).2
private def conjLp (f : Lp ℂ 2 (volume : Measure ℝ)) : Lp ℂ 2 (volume : Measure ℝ) :=
  ((Lp.memLp f).norm.mono' (continuous_star.comp_aestronglyMeasurable (Lp.aestronglyMeasurable f))
    (.of_forall fun _ ↦ by simp)).toLp (fun x ↦ star ((⇑f : ℝ → ℂ) x))
private lemma coeFn_conjLp (f : Lp ℂ 2 (volume : Measure ℝ)) :
    (⇑(conjLp f) : ℝ → ℂ) =ᵐ[volume] fun x ↦ star ((⇑f : ℝ → ℂ) x) := MemLp.coeFn_toLp _
private lemma norm_conjLp (f : Lp ℂ 2 (volume : Measure ℝ)) : ‖conjLp f‖ = ‖f‖ := by
  rw [Lp.norm_def, Lp.norm_def, eLpNorm_congr_ae (coeFn_conjLp f)]
  exact congrArg ENNReal.toReal (eLpNorm_congr_norm_ae
    (continuous_star.comp_aestronglyMeasurable (Lp.aestronglyMeasurable f))
    (Lp.aestronglyMeasurable f) (.of_forall fun _ ↦ norm_star _))
private lemma conjLp_invol (f : Lp ℂ 2 (volume : Measure ℝ)) : conjLp (conjLp f) = f := Lp.ext (by
  filter_upwards [coeFn_conjLp (conjLp f), coeFn_conjLp f] with x h1 h2; rw [h1, h2, star_star])
private lemma gaborAnalysisEnergy_conj {g₁ g₂ : Lp ℂ 2 (volume : Measure ℝ)}
    (hconj : (⇑g₂ : ℝ → ℂ) =ᵐ[volume] fun x ↦ star ((⇑g₁ : ℝ → ℂ) x)) (α β : ℝ)
    (f : Lp ℂ 2 (volume : Measure ℝ)) :
    gaborAnalysisEnergy g₂ α β f = gaborAnalysisEnergy g₁ α β (conjLp f) := by
  let σ : ℤ × ℤ ≃ ℤ × ℤ := Equiv.prodCongr (Equiv.refl ℤ) (Equiv.neg ℤ)
  rw [gaborAnalysisEnergy_def, gaborAnalysisEnergy_def, ← σ.tsum_eq]
  refine tsum_congr fun ⟨k, m⟩ ↦ ?_
  have hinner : ⟪gaborSystemLp g₁ α β (k, m), conjLp f⟫_ℂ =
      starRingEnd ℂ ⟪gaborSystemLp g₂ α β (k, -m), f⟫_ℂ := by
    rw [L2.inner_def, L2.inner_def, ← integral_conj]; refine integral_congr_ae ?_
    filter_upwards [coeFn_timeFreqShiftLp (α * k) (β * m) g₁,
      coeFn_timeFreqShiftLp (α * k) (β * (-m : ℤ)) g₂,
      (measurePreserving_sub_right volume (α * k)).quasiMeasurePreserving.ae_eq_comp hconj,
      coeFn_conjLp f] with x h1 h2 hc hJf
    simp only [gaborSystemLp_apply, RCLike.inner_apply, h1, h2, hJf, timeFreqShiftFun_apply,
      Function.comp_apply] at hc ⊢
    rw [hc]; simp only [Complex.star_def, map_mul, RingHomCompTriple.comp_apply, RingHom.id_apply,
      ← Complex.exp_conj, Int.cast_neg, map_neg, Complex.conj_ofReal, Complex.conj_I, map_ofNat,
      mul_neg, neg_neg]; congr 2; congr 1; push_cast; ring
  have hnorm : ‖⟪gaborSystemLp g₂ α β (k, -m), f⟫_ℂ‖ =
      ‖⟪gaborSystemLp g₁ α β (k, m), conjLp f⟫_ℂ‖ := by rw [hinner, RCLike.norm_conj]
  simpa only [σ, Equiv.prodCongr_apply, Prod.map_apply, Equiv.refl_apply, Equiv.neg_apply,
    Function.comp_apply] using congrArg (· ^ 2) hnorm
private lemma frameBounds_star (g : ℝ → ℂ) (α β : ℝ) :
    lowerFrameBound (fun x ↦ star (g x)) α β = lowerFrameBound g α β ∧
      upperFrameBound (fun x ↦ star (g x)) α β = upperFrameBound g α β := by
  by_cases hf : IsGaborFrame g α β
  · have hg := hf.memLp_two; have hsg : MemLp (fun x ↦ star (g x)) 2 volume :=
      hg.norm.mono' (continuous_star.comp_aestronglyMeasurable hg.aestronglyMeasurable)
        (.of_forall fun _ ↦ by simp)
    have hconj : (⇑(hsg.toLp (fun x ↦ star (g x))) : ℝ → ℂ) =ᵐ[volume]
        fun x ↦ star ((⇑(hg.toLp g) : ℝ → ℂ) x) :=
      hsg.coeFn_toLp.trans (hg.coeFn_toLp.mono fun x h ↦ congrArg star h.symm)
    have hframe : IsGaborFrameLp (hsg.toLp (fun x ↦ star (g x))) α β ↔
        IsGaborFrameLp (hg.toLp g) α β := by
      have heq := isGaborFrame_star_iff g α β; simp only [isGaborFrame_iff] at heq
      exact ⟨fun h ↦ let ⟨hg', h'⟩ := heq.mp ⟨hsg, h⟩; by rwa [MemLp.toLp_congr hg' hg .rfl] at h',
        fun h ↦ let ⟨hsg', h'⟩ := heq.mpr ⟨hg, h⟩; by rwa [MemLp.toLp_congr hsg' hsg .rfl] at h'⟩
    rw [lowerFrameBound_eq_lowerFrameBoundLp hsg, lowerFrameBound_eq_lowerFrameBoundLp hg,
      upperFrameBound_eq_upperFrameBoundLp hsg, upperFrameBound_eq_upperFrameBoundLp hg]
    simpa only [one_mul] using frameBoundsLp_eq_of_energy_map one_pos conjLp norm_conjLp
      (Function.LeftInverse.surjective conjLp_invol) hframe
      (fun f ↦ by simpa only [one_mul] using gaborAnalysisEnergy_conj hconj α β f)
  · have hnf : ¬ IsGaborFrame (fun x ↦ star (g x)) α β := by rwa [isGaborFrame_star_iff]
    rw [lowerFrameBound_of_not_isGaborFrame hf, lowerFrameBound_of_not_isGaborFrame hnf,
      upperFrameBound_of_not_isGaborFrame hf, upperFrameBound_of_not_isGaborFrame hnf]
    exact ⟨rfl, rfl⟩
/-- Complex conjugation invariance of `lowerFrameBound`. -/
theorem lowerFrameBound_star (g : ℝ → ℂ) (α β : ℝ) :
    lowerFrameBound (fun x ↦ star (g x)) α β = lowerFrameBound g α β := (frameBounds_star g α β).1
/-- Complex conjugation invariance of `upperFrameBound`. -/
theorem upperFrameBound_star (g : ℝ → ℂ) (α β : ℝ) :
    upperFrameBound (fun x ↦ star (g x)) α β = upperFrameBound g α β := (frameBounds_star g α β).2
private lemma gaborAnalysisEnergy_dilate {c : ℝ} (hc : c ≠ 0)
    (g : Lp ℂ 2 (volume : Measure ℝ)) (α β : ℝ) (f : Lp ℂ 2 (volume : Measure ℝ)) :
    gaborAnalysisEnergy (Lp.dilateLinearIsometryEquiv ℝ ℂ c hc g) α β f =
      gaborAnalysisEnergy g (c * α) (β / c) ((Lp.dilateLinearIsometryEquiv ℝ ℂ c hc).symm f) := by
  simp only [gaborAnalysisEnergy_apply]; refine tsum_congr fun ⟨k, m⟩ ↦ ?_
  have hmap : gaborSystemLp (Lp.dilateLinearIsometryEquiv ℝ ℂ c hc g) α β (k, m) =
      Lp.dilateLinearIsometryEquiv ℝ ℂ c hc (gaborSystemLp g (c * α) (β / c) (k, m)) := by
    simp only [gaborSystemLp_apply, dilateLinearIsometryEquiv_timeFreqShiftLp hc]
    rw [show c * α * (k : ℝ) / c = α * (k : ℝ) by field_simp [hc],
      show c * (β / c * (m : ℝ)) = β * (m : ℝ) by field_simp [hc]]
  rw [hmap, ← (Lp.dilateLinearIsometryEquiv ℝ ℂ c hc).inner_map_map _
    ((Lp.dilateLinearIsometryEquiv ℝ ℂ c hc).symm f), LinearIsometryEquiv.apply_symm_apply]
private lemma frameBoundsLp_dilate {c : ℝ} (hc : c ≠ 0) (g : Lp ℂ 2 (volume : Measure ℝ))
    (α β : ℝ) : lowerFrameBoundLp (Lp.dilateLinearIsometryEquiv ℝ ℂ c hc g) α β =
      lowerFrameBoundLp g (c * α) (β / c) ∧
      upperFrameBoundLp (Lp.dilateLinearIsometryEquiv ℝ ℂ c hc g) α β =
        upperFrameBoundLp g (c * α) (β / c) := by
  let D := Lp.dilateLinearIsometryEquiv ℝ ℂ c hc
  simpa only [one_mul] using frameBoundsLp_eq_of_energy_map one_pos D.symm D.symm.norm_map
    D.symm.surjective (isGaborFrameLp_dilate_iff hc g α β)
    (fun f ↦ by simpa only [one_mul] using gaborAnalysisEnergy_dilate hc g α β f)
/-- Unitary dilation invariance of the optimal lower Gabor frame bound on `L²(ℝ, ℂ)`. -/
theorem lowerFrameBoundLp_dilateLinearIsometryEquiv {c : ℝ} (hc : c ≠ 0)
    (g : Lp ℂ 2 (volume : Measure ℝ)) (α β : ℝ) :
    lowerFrameBoundLp (Lp.dilateLinearIsometryEquiv ℝ ℂ c hc g) α β =
      lowerFrameBoundLp g (c * α) (β / c) := (frameBoundsLp_dilate hc g α β).1
/-- Unitary dilation invariance of the optimal upper Gabor frame bound on `L²(ℝ, ℂ)`. -/
theorem upperFrameBoundLp_dilateLinearIsometryEquiv {c : ℝ} (hc : c ≠ 0)
    (g : Lp ℂ 2 (volume : Measure ℝ)) (α β : ℝ) :
    upperFrameBoundLp (Lp.dilateLinearIsometryEquiv ℝ ℂ c hc g) α β =
      upperFrameBoundLp g (c * α) (β / c) := (frameBoundsLp_dilate hc g α β).2
private lemma frameBounds_comp_div {β : ℝ} (hβ : 0 < β) (g : ℝ → ℂ) (α : ℝ) :
    lowerFrameBound g α β = β⁻¹ * lowerFrameBound (fun x ↦ g (x / β)) (α * β) 1 ∧
      upperFrameBound g α β = β⁻¹ * upperFrameBound (fun x ↦ g (x / β)) (α * β) 1 := by
  by_cases hf : IsGaborFrame g α β
  · have hg := hf.memLp_two; have hgd := ((isGaborFrame_comp_div_iff hβ g α).mp hf).memLp_two
    let s : ℂ := ((|β⁻¹| ^ ((1 : ℝ) / 2) : ℝ) : ℂ)
    have hs : s ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.rpow_pos_of_pos (abs_pos.mpr
      (inv_ne_zero hβ.ne')) _).ne'
    have hs2 : ‖s‖ ^ 2 = β⁻¹ := by
      rw [Complex.norm_real, Real.norm_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _),
        ← Real.rpow_natCast, ← Real.rpow_mul (abs_nonneg _),
        show (1 / 2 : ℝ) * (2 : ℕ) = 1 by norm_num, Real.rpow_one, abs_of_pos (inv_pos.mpr hβ)]
    have heq : Lp.dilateLinearIsometryEquiv ℝ ℂ β⁻¹ (inv_ne_zero hβ.ne') (hg.toLp g) =
        s • hgd.toLp (fun x ↦ g (x / β)) := Lp.ext (by
      have hfin : (Module.finrank ℝ ℝ : ℝ) = 1 := by simp
      filter_upwards [Lp.coeFn_dilateLinearIsometryEquiv β⁻¹ (inv_ne_zero hβ.ne') (hg.toLp g),
        (Measure.quasiMeasurePreserving_smul volume (inv_ne_zero hβ.ne')).ae_eq_comp hg.coeFn_toLp,
        Lp.coeFn_smul s (hgd.toLp (fun x ↦ g (x / β))), hgd.coeFn_toLp] with x h1 h2 h3 h4
      simp only [Function.comp_apply, Pi.smul_apply, smul_eq_mul, Complex.real_smul, hfin, s,
        inv_mul_eq_div] at h1 h2 h3 h4 ⊢; rw [h1, h2, h3, h4])
    have hd := frameBoundsLp_dilate (inv_ne_zero hβ.ne') (hg.toLp g) (α * β) 1
    rw [show β⁻¹ * (α * β) = α by field_simp [hβ.ne'], show 1 / β⁻¹ = β by field_simp [hβ.ne'],
      heq, lowerFrameBoundLp_smul hs, upperFrameBoundLp_smul hs, hs2] at hd
    rw [lowerFrameBound_eq_lowerFrameBoundLp hg, lowerFrameBound_eq_lowerFrameBoundLp hgd,
      upperFrameBound_eq_upperFrameBoundLp hg, upperFrameBound_eq_upperFrameBoundLp hgd]
    exact ⟨hd.1.symm, hd.2.symm⟩
  · have hnf : ¬ IsGaborFrame (fun x ↦ g (x / β)) (α * β) 1 := by
      rwa [← isGaborFrame_comp_div_iff hβ]
    simp [lowerFrameBound_of_not_isGaborFrame hf, lowerFrameBound_of_not_isGaborFrame hnf,
      upperFrameBound_of_not_isGaborFrame hf, upperFrameBound_of_not_isGaborFrame hnf]
/-- Dilation normalization of `lowerFrameBound` for `0 < β`. -/
theorem lowerFrameBound_comp_div {β : ℝ} (hβ : 0 < β) (g : ℝ → ℂ) (α : ℝ) :
    lowerFrameBound g α β = β⁻¹ * lowerFrameBound (fun x ↦ g (x / β)) (α * β) 1 :=
  (frameBounds_comp_div hβ g α).1
/-- Dilation normalization of `upperFrameBound` for `0 < β`. -/
theorem upperFrameBound_comp_div {β : ℝ} (hβ : 0 < β) (g : ℝ → ℂ) (α : ℝ) :
    upperFrameBound g α β = β⁻¹ * upperFrameBound (fun x ↦ g (x / β)) (α * β) 1 :=
  (frameBounds_comp_div hβ g α).2
private lemma gaborAnalysisEnergy_fourier (g : Lp ℂ 2 (volume : Measure ℝ)) (α β : ℝ)
    (f : Lp ℂ 2 (volume : Measure ℝ)) : gaborAnalysisEnergy (Lp.fourierTransformₗᵢ ℝ ℂ g) β α f =
      gaborAnalysisEnergy g α β ((Lp.fourierTransformₗᵢ ℝ ℂ).symm f) := by
  let σ : ℤ × ℤ ≃ ℤ × ℤ := ⟨fun km ↦ (km.2, -km.1), fun km ↦ (-km.2, km.1),
    fun ⟨_, _⟩ ↦ by simp, fun ⟨_, _⟩ ↦ by simp⟩
  rw [gaborAnalysisEnergy_def, gaborAnalysisEnergy_def, ← σ.tsum_eq]
  refine tsum_congr fun ⟨k, m⟩ ↦ ?_
  have hmap : Lp.fourierTransformₗᵢ ℝ ℂ (gaborSystemLp g α β (k, m)) =
      Complex.exp (2 * Real.pi * Complex.I * (α * k) * (β * m)) •
        gaborSystemLp (Lp.fourierTransformₗᵢ ℝ ℂ g) β α (m, -k) := by
    simp only [gaborSystemLp_apply, fourierTransform_timeFreqShiftLp, Int.cast_neg, mul_neg]
    push_cast; rfl
  have hexp : ‖Complex.exp (2 * Real.pi * Complex.I * (α * k) * (β * m))‖ = 1 := by
    simpa only [Complex.ofReal_mul, Complex.ofReal_intCast] using norm_exp_two_pi_I (α * k) (β * m)
  have hnorm : ‖⟪gaborSystemLp (Lp.fourierTransformₗᵢ ℝ ℂ g) β α (m, -k), f⟫_ℂ‖ =
      ‖⟪gaborSystemLp g α β (k, m), (Lp.fourierTransformₗᵢ ℝ ℂ).symm f⟫_ℂ‖ := by
    rw [← (Lp.fourierTransformₗᵢ ℝ ℂ).inner_map_map _ ((Lp.fourierTransformₗᵢ ℝ ℂ).symm f),
      LinearIsometryEquiv.apply_symm_apply, hmap, inner_smul_left, norm_mul, RCLike.norm_conj,
      hexp, one_mul]
  simpa only [σ, Equiv.coe_fn_mk, Function.comp_apply] using congrArg (· ^ 2) hnorm
private lemma frameBoundsLp_fourier (g : Lp ℂ 2 (volume : Measure ℝ)) (α β : ℝ) :
    lowerFrameBoundLp (Lp.fourierTransformₗᵢ ℝ ℂ g) β α = lowerFrameBoundLp g α β ∧
      upperFrameBoundLp (Lp.fourierTransformₗᵢ ℝ ℂ g) β α = upperFrameBoundLp g α β := by
  let F := Lp.fourierTransformₗᵢ ℝ ℂ
  simpa only [one_mul] using frameBoundsLp_eq_of_energy_map one_pos F.symm F.symm.norm_map
    F.symm.surjective (isGaborFrameLp_fourier_iff g α β).symm
    (fun f ↦ by simpa only [one_mul] using gaborAnalysisEnergy_fourier g α β f)
/-- Fourier duality of the optimal lower Gabor frame bound on `L²(ℝ, ℂ)`. -/
theorem lowerFrameBoundLp_fourierTransform (g : Lp ℂ 2 (volume : Measure ℝ)) (α β : ℝ) :
    lowerFrameBoundLp (Lp.fourierTransformₗᵢ ℝ ℂ g) β α = lowerFrameBoundLp g α β :=
  (frameBoundsLp_fourier g α β).1
/-- Fourier duality of the optimal upper Gabor frame bound on `L²(ℝ, ℂ)`. -/
theorem upperFrameBoundLp_fourierTransform (g : Lp ℂ 2 (volume : Measure ℝ)) (α β : ℝ) :
    upperFrameBoundLp (Lp.fourierTransformₗᵢ ℝ ℂ g) β α = upperFrameBoundLp g α β :=
  (frameBoundsLp_fourier g α β).2

/-! ### 3. Gabor frame operator and canonical dual window -/

/-- Bounded linear Gabor frame operator `S_{g, α, β}` attached to `hf : IsGaborFrameLp g α β`. -/
def gaborFrameCLM {g : Lp ℂ 2 (volume : Measure ℝ)} {α β : ℝ} (hf : IsGaborFrameLp g α β) :
    Lp ℂ 2 (volume : Measure ℝ) →L[ℂ] Lp ℂ 2 (volume : Measure ℝ) :=
  hf.isHilbertFrame_optimal.isBesselFamily.frameCLM
theorem gaborFrameCLM_def {g : Lp ℂ 2 (volume : Measure ℝ)} {α β : ℝ} (hf : IsGaborFrameLp g α β) :
    gaborFrameCLM hf = hf.isHilbertFrame_optimal.isBesselFamily.frameCLM := by rfl
/-- Topological linear automorphism `L²(ℝ, ℂ) ≃L[ℂ] L²(ℝ, ℂ)` induced by `gaborFrameCLM hf`. -/
def gaborFrameEquiv {g : Lp ℂ 2 (volume : Measure ℝ)} {α β : ℝ} (hf : IsGaborFrameLp g α β) :
    Lp ℂ 2 (volume : Measure ℝ) ≃L[ℂ] Lp ℂ 2 (volume : Measure ℝ) :=
  hf.isHilbertFrame_optimal.frameEquiv
theorem gaborFrameEquiv_def {g : Lp ℂ 2 (volume : Measure ℝ)} {α β : ℝ}
    (hf : IsGaborFrameLp g α β) : gaborFrameEquiv hf = hf.isHilbertFrame_optimal.frameEquiv := by
  rfl
@[simp] theorem coe_gaborFrameEquiv {g : Lp ℂ 2 (volume : Measure ℝ)} {α β : ℝ}
    (hf : IsGaborFrameLp g α β) :
    (gaborFrameEquiv hf : Lp ℂ 2 (volume : Measure ℝ) →L[ℂ] Lp ℂ 2 (volume : Measure ℝ)) =
      gaborFrameCLM hf := hf.isHilbertFrame_optimal.coe_frameEquiv
@[simp] theorem gaborFrameEquiv_apply {g : Lp ℂ 2 (volume : Measure ℝ)} {α β : ℝ}
    (hf : IsGaborFrameLp g α β) (f : Lp ℂ 2 (volume : Measure ℝ)) :
    gaborFrameEquiv hf f = gaborFrameCLM hf f := by rw [← coe_gaborFrameEquiv]; rfl
/-- Canonical dual Gabor window `g̃ = S_{g, α, β}⁻¹ g ∈ L²(ℝ, ℂ)`. -/
def canonicalDualWindowLp {g : Lp ℂ 2 (volume : Measure ℝ)} {α β : ℝ} (hf : IsGaborFrameLp g α β) :
    Lp ℂ 2 (volume : Measure ℝ) := (gaborFrameEquiv hf).symm g
theorem canonicalDualWindowLp_def {g : Lp ℂ 2 (volume : Measure ℝ)} {α β : ℝ}
    (hf : IsGaborFrameLp g α β) : canonicalDualWindowLp hf = (gaborFrameEquiv hf).symm g := by rfl
/-- Unconditional series expansion of the Gabor frame operator. -/
theorem hasSum_gaborFrameCLM {g : Lp ℂ 2 (volume : Measure ℝ)} {α β : ℝ}
    (hf : IsGaborFrameLp g α β) (f : Lp ℂ 2 (volume : Measure ℝ)) :
    HasSum (fun km : ℤ × ℤ ↦ ⟪gaborSystemLp g α β km, f⟫_ℂ • gaborSystemLp g α β km)
      (gaborFrameCLM hf f) := by
  simpa only [gaborFrameCLM_def, InnerProductSpace.IsBesselFamily.frameCLM_apply,
    InnerProductSpace.IsBesselFamily.analysisCLM_apply] using
    hf.isHilbertFrame_optimal.isBesselFamily.hasSum_synthesisCLM
      (hf.isHilbertFrame_optimal.isBesselFamily.analysisCLM f)
/-- Quadratic form identity `⟪gaborFrameCLM hf f, f⟫_ℂ = (gaborAnalysisEnergy g α β f : ℂ)`. -/
theorem inner_gaborFrameCLM_self {g : Lp ℂ 2 (volume : Measure ℝ)} {α β : ℝ}
    (hf : IsGaborFrameLp g α β) (f : Lp ℂ 2 (volume : Measure ℝ)) :
    ⟪gaborFrameCLM hf f, f⟫_ℂ = (gaborAnalysisEnergy g α β f : ℂ) :=
  hf.isHilbertFrame_optimal.isBesselFamily.inner_frameCLM_self f
/-- **Weyl commutation of the Gabor frame operator** with `timeFreqShiftLp (α * k) (β * m)`. -/
theorem commute_gaborFrameCLM_timeFreqShiftLp {g : Lp ℂ 2 (volume : Measure ℝ)} {α β : ℝ}
    (hf : IsGaborFrameLp g α β) (k m : ℤ) (f : Lp ℂ 2 (volume : Measure ℝ)) :
    gaborFrameCLM hf (timeFreqShiftLp (α * k) (β * m) f) =
      timeFreqShiftLp (α * k) (β * m) (gaborFrameCLM hf f) := by
  let U := timeFreqShiftLp (α * k) (β * m)
  have hS_U : HasSum (fun jn : ℤ × ℤ ↦ ⟪gaborSystemLp g α β jn, f⟫_ℂ •
      U (gaborSystemLp g α β jn)) (U (gaborFrameCLM hf f)) := by
    simpa only [Function.comp_def, LinearIsometry.coe_toContinuousLinearMap,
      LinearIsometryEquiv.coe_toLinearIsometry, map_smul] using
      (hasSum_gaborFrameCLM hf f).map U.toLinearIsometry.toContinuousLinearMap U.continuous
  let σ : ℤ × ℤ ≃ ℤ × ℤ := ⟨fun p ↦ (k + p.1, m + p.2), fun p ↦ (p.1 - k, p.2 - m),
    fun ⟨_, _⟩ ↦ by simp, fun ⟨_, _⟩ ↦ by simp⟩
  have hterm : ∀ j n : ℤ, ⟪gaborSystemLp g α β (j, n), f⟫_ℂ • U (gaborSystemLp g α β (j, n)) =
      ⟪gaborSystemLp g α β (σ (j, n)), U f⟫_ℂ • gaborSystemLp g α β (σ (j, n)) := by
    intro j n; let ζ : ℂ := Complex.exp (-2 * Real.pi * Complex.I * (α * k) * (β * n))
    have hζ : ‖ζ‖ = 1 := by
      rw [show ζ = Complex.exp (2 * (Real.pi : ℂ) * Complex.I * ((-(α * k) : ℝ) : ℂ) *
        ((β * n : ℝ) : ℂ)) from congrArg Complex.exp (by push_cast; ring), norm_exp_two_pi_I]
    have hUatom : U (gaborSystemLp g α β (j, n)) = ζ • gaborSystemLp g α β (σ (j, n)) := by
      change U (gaborSystemLp g α β (j, n)) = ζ • gaborSystemLp g α β (k + j, m + n)
      simp only [U, gaborSystemLp_apply, timeFreqShiftLp_apply]
      rw [translateLp_modulateLp_comm (α * k) (β * n), timeFreqShiftLp_apply, map_smul,
        ← modulateLp_add, ← translateLp_add]; push_cast; simp only [ζ, mul_add]
    have hζ_mul : star ζ * ζ = 1 := by
      rw [Complex.star_def, Complex.conj_mul', hζ, Complex.ofReal_one, one_pow]
    rw [← U.inner_map_map _ f, hUatom, inner_smul_left, smul_smul]; congr 1
    rw [mul_assoc, mul_comm _ ζ, ← mul_assoc, show (starRingEnd ℂ) ζ = star ζ from rfl, hζ_mul,
      one_mul]
  exact (hasSum_gaborFrameCLM hf (U f)).unique ((σ.hasSum_iff (f := fun pq : ℤ × ℤ ↦
    ⟪gaborSystemLp g α β pq, U f⟫_ℂ • gaborSystemLp g α β pq)).mp
      (hS_U.congr_fun fun ⟨j, n⟩ ↦ (hterm j n).symm))
/-- `(gaborFrameEquiv hf).symm` commutes with lattice time-frequency shifts. -/
theorem gaborFrameEquiv_symm_timeFreqShiftLp {g : Lp ℂ 2 (volume : Measure ℝ)} {α β : ℝ}
    (hf : IsGaborFrameLp g α β) (k m : ℤ) (f : Lp ℂ 2 (volume : Measure ℝ)) :
    (gaborFrameEquiv hf).symm (timeFreqShiftLp (α * k) (β * m) f) =
      timeFreqShiftLp (α * k) (β * m) ((gaborFrameEquiv hf).symm f) := by
  apply (gaborFrameEquiv hf).injective
  rw [ContinuousLinearEquiv.apply_symm_apply, gaborFrameEquiv_apply,
    commute_gaborFrameCLM_timeFreqShiftLp hf k m, ← gaborFrameEquiv_apply,
    ContinuousLinearEquiv.apply_symm_apply]
/-- Applying the inverse frame operator to a Gabor atom yields the canonical dual atom. -/
theorem gaborFrameEquiv_symm_gaborSystemLp {g : Lp ℂ 2 (volume : Measure ℝ)} {α β : ℝ}
    (hf : IsGaborFrameLp g α β) (km : ℤ × ℤ) :
    (gaborFrameEquiv hf).symm (gaborSystemLp g α β km) =
      gaborSystemLp (canonicalDualWindowLp hf) α β km := by
  rw [gaborSystemLp_apply, gaborFrameEquiv_symm_timeFreqShiftLp hf km.1 km.2 g,
    ← canonicalDualWindowLp_def, ← gaborSystemLp_apply]
private lemma dualFamily_optimal_eq {g : Lp ℂ 2 (volume : Measure ℝ)} {α β : ℝ}
    (hf : IsGaborFrameLp g α β) :
    hf.isHilbertFrame_optimal.dualFamily = gaborSystemLp (canonicalDualWindowLp hf) α β :=
  funext fun km ↦ by
    rw [InnerProductSpace.IsHilbertFrame.dualFamily_apply, ← gaborFrameEquiv_def hf,
      gaborFrameEquiv_symm_gaborSystemLp hf km]
/-- The canonical dual Gabor system is a Hilbert frame with reciprocal optimal bounds. -/
theorem isHilbertFrame_canonicalDualWindowLp {g : Lp ℂ 2 (volume : Measure ℝ)} {α β : ℝ}
    (hf : IsGaborFrameLp g α β) :
    InnerProductSpace.IsHilbertFrame ℂ (gaborSystemLp (canonicalDualWindowLp hf) α β)
      (upperFrameBoundLp g α β)⁻¹ (lowerFrameBoundLp g α β)⁻¹ := by
  have hdual := hf.isHilbertFrame_optimal.isHilbertFrame_dualFamily
  rwa [dualFamily_optimal_eq hf] at hdual
/-- The canonical dual window `canonicalDualWindowLp hf` generates a Gabor frame at `(α, β)`. -/
theorem isGaborFrameLp_canonicalDualWindowLp {g : Lp ℂ 2 (volume : Measure ℝ)} {α β : ℝ}
    (hf : IsGaborFrameLp g α β) : IsGaborFrameLp (canonicalDualWindowLp hf) α β :=
  isGaborFrameLp_iff.mpr ⟨(upperFrameBoundLp g α β)⁻¹, (lowerFrameBoundLp g α β)⁻¹,
    isHilbertFrame_canonicalDualWindowLp hf⟩
/-- Unconditional frame reconstruction using the canonical dual Gabor system. -/
theorem hasSum_canonicalDualWindowLp_reconstruct {g : Lp ℂ 2 (volume : Measure ℝ)} {α β : ℝ}
    (hf : IsGaborFrameLp g α β) (f : Lp ℂ 2 (volume : Measure ℝ)) :
    HasSum (fun km : ℤ × ℤ ↦ ⟪gaborSystemLp g α β km, f⟫_ℂ •
      gaborSystemLp (canonicalDualWindowLp hf) α β km) f := by
  have hdual := isHilbertFrame_canonicalDualWindowLp hf
  have hsyn : hdual.isBesselFamily.synthesisCLM =
      hf.isHilbertFrame_optimal.isHilbertFrame_dualFamily.isBesselFamily.synthesisCLM := by
    refine ContinuousLinearMap.ext fun c ↦ ext_inner_right ℂ fun y ↦ ?_
    rw [InnerProductSpace.IsBesselFamily.inner_synthesisCLM_left,
      InnerProductSpace.IsBesselFamily.inner_synthesisCLM_left]
    exact congrArg (⟪c, ·⟫_ℂ) (by
      ext km
      simp [InnerProductSpace.IsBesselFamily.analysisCLM_apply, dualFamily_optimal_eq hf])
  have hs := hdual.isBesselFamily.hasSum_synthesisCLM
    (hf.isHilbertFrame_optimal.isBesselFamily.analysisCLM f)
  rw [hsyn, hf.isHilbertFrame_optimal.dualFamily_synthesisCLM_analysisCLM] at hs
  simpa only [InnerProductSpace.IsBesselFamily.analysisCLM_apply] using hs
/-- Minimal `ℓ²`-norm property of the canonical dual Gabor analysis coefficients. -/
theorem norm_analysisCLM_canonicalDualWindowLp_le {g : Lp ℂ 2 (volume : Measure ℝ)} {α β : ℝ}
    (hf : IsGaborFrameLp g α β) {f : Lp ℂ 2 (volume : Measure ℝ)}
    {c : lp (fun _ : ℤ × ℤ ↦ ℂ) 2}
    (hc : hf.isHilbertFrame_optimal.isBesselFamily.synthesisCLM c = f) :
    ‖(isGaborFrameLp_canonicalDualWindowLp hf).isHilbertFrame_optimal.isBesselFamily.analysisCLM
        f‖ ≤ ‖c‖ := by
  have heq :
      (isGaborFrameLp_canonicalDualWindowLp hf).isHilbertFrame_optimal.isBesselFamily.analysisCLM
          f = hf.isHilbertFrame_optimal.isHilbertFrame_dualFamily.isBesselFamily.analysisCLM f := by
    ext km
    simp [InnerProductSpace.IsBesselFamily.analysisCLM_apply, dualFamily_optimal_eq hf]
  rw [heq]; exact hf.isHilbertFrame_optimal.norm_dualFamily_analysisCLM_le hc

/-! ### 4. Scaled Zak transform and critical-hyperbola diagonalization -/

/-- The restricted Lebesgue measure on the fundamental rectangle `[0, α) × [0, α⁻¹)`. -/
def rectMeasure (α : ℝ) : Measure (ℝ × ℝ) :=
  (volume.restrict (Set.Ico 0 α)).prod (volume.restrict (Set.Ico 0 α⁻¹))
theorem rectMeasure_def (α : ℝ) : rectMeasure α =
    (volume.restrict (Set.Ico 0 α)).prod (volume.restrict (Set.Ico 0 α⁻¹)) := by rfl
private lemma isFiniteMeasure_Ico_right (b : ℝ) :
    IsFiniteMeasure (volume.restrict (Set.Ico (0 : ℝ) b)) :=
  ⟨by rw [Measure.restrict_apply_univ, Real.volume_Ico]; exact ENNReal.ofReal_lt_top⟩
private lemma isFiniteMeasure_rectMeasure (α : ℝ) : IsFiniteMeasure (rectMeasure α) := by
  have := isFiniteMeasure_Ico_right α; have := isFiniteMeasure_Ico_right α⁻¹
  rw [rectMeasure_def]; infer_instance
/-- For `0 < α`, `rectMeasure α` is a probability measure (`rectMeasure α Set.univ = 1`). -/
theorem rectMeasure_univ {α : ℝ} (hα : 0 < α) : rectMeasure α Set.univ = 1 := by
  rw [rectMeasure_def, ← Set.univ_prod_univ, Measure.prod_prod, Measure.restrict_apply_univ,
    Measure.restrict_apply_univ, Real.volume_Ico, Real.volume_Ico, sub_zero, sub_zero,
    ← ENNReal.ofReal_mul hα.le, mul_inv_cancel₀ hα.ne', ENNReal.ofReal_one]
/-- Pointwise `α`-scaled Zak transform `(Z_α g)(t, ω)`. -/
def zakTransformScaled (α : ℝ) (g : ℝ → ℂ) (t ω : ℝ) : ℂ :=
  ∑' k : ℤ, g (t - α * k) * Complex.exp (2 * Real.pi * Complex.I * α * k * ω)
theorem zakTransformScaled_def (α : ℝ) (g : ℝ → ℂ) (t ω : ℝ) : zakTransformScaled α g t ω =
    ∑' k : ℤ, g (t - α * k) * Complex.exp (2 * Real.pi * Complex.I * α * k * ω) := by rfl
@[simp, grind =] theorem zakTransformScaled_apply (α : ℝ) (g : ℝ → ℂ) (t ω : ℝ) :
    zakTransformScaled α g t ω =
      ∑' k : ℤ, g (t - α * k) * Complex.exp (2 * Real.pi * Complex.I * α * k * ω) := by rfl
/-- Relation between `zakTransformScaled` and `zakTransform` for `α ≠ 0`. -/
theorem zakTransformScaled_eq_zakTransform {α : ℝ} (hα : α ≠ 0) (g : ℝ → ℂ) (t ω : ℝ) :
    zakTransformScaled α g t ω = zakTransform (fun y ↦ g (α * y)) (t / α) (α * ω) := by
  simp only [zakTransformScaled_apply, zakTransform_apply]; refine tsum_congr fun k ↦ ?_
  rw [show α * (t / α - (k : ℝ)) = t - α * (k : ℝ) by field_simp [hα]]; congr 2; push_cast; ring
private lemma map_mul_restrict_Ico {a b : ℝ} (ha : 0 < a) :
    Measure.map (fun x : ℝ ↦ a * x) (volume.restrict (Set.Ico 0 b)) =
      ENNReal.ofReal a⁻¹ • volume.restrict (Set.Ico 0 (a * b)) := by
  ext s hs; rw [Measure.map_apply (measurable_const_mul a) hs,
    Measure.restrict_apply (measurable_const_mul a hs), smul_apply, Measure.restrict_apply hs,
    smul_eq_mul]
  have hpre : ((fun x : ℝ ↦ a * x) ⁻¹' s) ∩ Set.Ico 0 b =
      (fun x : ℝ ↦ a * x) ⁻¹' (s ∩ Set.Ico 0 (a * b)) := by
    ext x; simp only [mem_inter_iff, mem_preimage, mem_Ico]
    exact ⟨fun ⟨h1, h2, h3⟩ ↦ ⟨h1, mul_nonneg ha.le h2, (mul_lt_mul_iff_of_pos_left ha).mpr h3⟩,
      fun ⟨h1, h2, h3⟩ ↦ ⟨h1, (mul_nonneg_iff_of_pos_left ha).mp h2,
        (mul_lt_mul_iff_of_pos_left ha).mp h3⟩⟩
  have hmap : Measure.map (fun x : ℝ ↦ a * x) volume =
      ENNReal.ofReal |a⁻¹| • (volume : Measure ℝ) := by
    simpa only [smul_eq_mul, Module.finrank_self, pow_one] using
      Measure.map_addHaar_smul (volume : Measure ℝ) ha.ne'
  rw [hpre, ← Measure.map_apply (measurable_const_mul a) (hs.inter measurableSet_Ico), hmap,
    smul_apply, smul_eq_mul, abs_of_pos (inv_pos.mpr ha)]
private lemma measurePreserving_mul_Ico {a b : ℝ} (ha : 0 < a) :
    MeasurePreserving (fun x : ℝ ↦ a * x) (volume.restrict (Set.Ico 0 b))
      (ENNReal.ofReal a⁻¹ • volume.restrict (Set.Ico 0 (a * b))) :=
  ⟨measurable_const_mul a, map_mul_restrict_Ico ha⟩
private lemma measurePreserving_div_Ico {a b : ℝ} (ha : 0 < a) :
    MeasurePreserving (fun x : ℝ ↦ x / a) (volume.restrict (Set.Ico 0 b))
      (ENNReal.ofReal a • volume.restrict (Set.Ico 0 (a⁻¹ * b))) := by
  have hm : Measure.map (fun x : ℝ ↦ x / a) (volume.restrict (Set.Ico 0 b)) =
      ENNReal.ofReal a • volume.restrict (Set.Ico 0 (a⁻¹ * b)) := by
    simpa only [div_eq_mul_inv, mul_comm _ a⁻¹, inv_inv] using
      map_mul_restrict_Ico (b := b) (inv_pos.mpr ha)
  exact ⟨measurable_id.div_const a, hm⟩
private lemma measurePreserving_rectToUnit {α : ℝ} (hα : 0 < α) :
    MeasurePreserving (fun p : ℝ × ℝ ↦ (p.1 / α, α * p.2)) (rectMeasure α) unitSquareMeasure := by
  have := isFiniteMeasure_Ico_right α; have := isFiniteMeasure_Ico_right α⁻¹
  have := isFiniteMeasure_Ico_right 1
  have hm1 := measurePreserving_div_Ico (a := α) (b := α) hα; rw [inv_mul_cancel₀ hα.ne'] at hm1
  have hm2 := measurePreserving_mul_Ico (a := α) (b := α⁻¹) hα; rw [mul_inv_cancel₀ hα.ne'] at hm2
  have hprod := hm1.prod hm2
  rw [← rectMeasure_def, Measure.prod_smul_left, Measure.prod_smul_right, smul_smul,
    ← ENNReal.ofReal_mul hα.le, mul_inv_cancel₀ hα.ne', ENNReal.ofReal_one, one_smul,
    ← unitSquareMeasure_def] at hprod; exact hprod
private lemma measurePreserving_unitToRect {α : ℝ} (hα : 0 < α) :
    MeasurePreserving (fun p : ℝ × ℝ ↦ (α * p.1, p.2 / α)) unitSquareMeasure (rectMeasure α) := by
  have := isFiniteMeasure_Ico_right α; have := isFiniteMeasure_Ico_right α⁻¹
  have := isFiniteMeasure_Ico_right 1
  have hm1 := measurePreserving_mul_Ico (a := α) (b := 1) hα; rw [mul_one] at hm1
  have hm2 := measurePreserving_div_Ico (a := α) (b := 1) hα; rw [mul_one] at hm2
  have hprod := hm1.prod hm2
  rw [← unitSquareMeasure_def, Measure.prod_smul_left, Measure.prod_smul_right, smul_smul,
    ← ENNReal.ofReal_mul (inv_nonneg.mpr hα.le), inv_mul_cancel₀ hα.ne', ENNReal.ofReal_one,
    one_smul, ← rectMeasure_def] at hprod; exact hprod
private lemma rectToUnit_comp_unitToRect {α : ℝ} (hα : 0 < α) :
    (fun p : ℝ × ℝ ↦ (p.1 / α, α * p.2)) ∘ (fun p : ℝ × ℝ ↦ (α * p.1, p.2 / α)) =ᵐ[
      unitSquareMeasure] id :=
  .of_forall fun p ↦ Prod.ext (mul_div_cancel_left₀ p.1 hα.ne') (mul_div_cancel₀ p.2 hα.ne')
/-- Unitary `α`-scaled `L²` Zak transform `L²(ℝ, ℂ) ≃ₗᵢ[ℂ] L²([0, α) × [0, α⁻¹), ℂ)`. -/
def zakTransformScaledLp (α : ℝ) (hα : 0 < α) :
    Lp ℂ 2 (volume : Measure ℝ) ≃ₗᵢ[ℂ] Lp ℂ 2 (rectMeasure α) :=
  ((Lp.dilateLinearIsometryEquiv ℝ ℂ α hα.ne').trans zakTransformLp).trans
    (Lp.compMeasurePreservingₗᵢEquiv ℂ (measurePreserving_rectToUnit hα)
      (measurePreserving_unitToRect hα) (rectToUnit_comp_unitToRect hα))
/-- Almost-everywhere agreement of `zakTransformScaledLp α hα` on `g ∈ W(L∞, ℓ¹)`. -/
theorem coeFn_zakTransformScaledLp_toLp {α : ℝ} (hα : 0 < α) {g : ℝ → ℂ}
    (hg : MemWienerShiftSpace g) :
    (⇑(zakTransformScaledLp α hα (hg.memLp_two.toLp g)) : ℝ × ℝ → ℂ) =ᵐ[rectMeasure α]
      fun p ↦ (Real.sqrt α : ℂ) * zakTransformScaled α g p.1 p.2 := by
  have hgα : MemWienerShiftSpace (fun y ↦ g (α * y)) := hg.comp_mul_left hα.ne'
  have hdil : Lp.dilateLinearIsometryEquiv ℝ ℂ α hα.ne' (hg.memLp_two.toLp g) =
      (Real.sqrt α : ℂ) • hgα.memLp_two.toLp (fun y ↦ g (α * y)) := Lp.ext (by
    have hfin : (Module.finrank ℝ ℝ : ℝ) = 1 := by simp
    filter_upwards [Lp.coeFn_dilateLinearIsometryEquiv α hα.ne' (hg.memLp_two.toLp g),
      (Measure.quasiMeasurePreserving_smul volume hα.ne').ae_eq_comp hg.memLp_two.coeFn_toLp,
      Lp.coeFn_smul (Real.sqrt α : ℂ) (hgα.memLp_two.toLp (fun y ↦ g (α * y))),
      hgα.memLp_two.coeFn_toLp] with y h1 h2 h3 h4
    simp only [Function.comp_apply, Pi.smul_apply, smul_eq_mul, Complex.real_smul, hfin,
      abs_of_pos hα, ← Real.sqrt_eq_rpow] at h1 h2 h3 h4 ⊢; rw [h1, h2, h3, h4])
  have hzak : (⇑(zakTransformLp (Lp.dilateLinearIsometryEquiv ℝ ℂ α hα.ne'
      (hg.memLp_two.toLp g))) : ℝ × ℝ → ℂ) =ᵐ[unitSquareMeasure]
      fun u ↦ (Real.sqrt α : ℂ) * zakTransform (fun y ↦ g (α * y)) u.1 u.2 := by
    rw [hdil, map_smul]; filter_upwards [Lp.coeFn_smul (Real.sqrt α : ℂ)
      (zakTransformLp (hgα.memLp_two.toLp (fun y ↦ g (α * y)))),
      coeFn_zakTransformLp_toLp hgα] with u h1 h2
    simp only [Pi.smul_apply, smul_eq_mul] at h1; rw [h1, h2]
  have hmp := measurePreserving_rectToUnit hα
  filter_upwards [Lp.coeFn_compMeasurePreservingₗᵢEquiv ℂ hmp (measurePreserving_unitToRect hα)
      (rectToUnit_comp_unitToRect hα)
      (zakTransformLp (Lp.dilateLinearIsometryEquiv ℝ ℂ α hα.ne' (hg.memLp_two.toLp g))),
    hmp.quasiMeasurePreserving.ae_eq_comp hzak] with p h1 h2
  simp only [Function.comp_apply] at h1 h2
  rw [zakTransformScaledLp, LinearIsometryEquiv.trans_apply, LinearIsometryEquiv.trans_apply,
    h1, h2, zakTransformScaled_eq_zakTransform hα.ne']
/-- Critical-hyperbola time-frequency intertwining under `zakTransformScaledLp`. -/
theorem coeFn_zakTransformScaledLp_timeFreqShiftLp {α : ℝ} (hα : 0 < α) (k m : ℤ)
    (f : Lp ℂ 2 (volume : Measure ℝ)) :
    (⇑(zakTransformScaledLp α hα (timeFreqShiftLp (α * k) (α⁻¹ * m) f)) : ℝ × ℝ → ℂ) =ᵐ[
      rectMeasure α] fun p ↦
      Complex.exp (2 * Real.pi * Complex.I * (α⁻¹ * m * p.1 - α * k * p.2)) *
        zakTransformScaledLp α hα f p := by
  let D := Lp.dilateLinearIsometryEquiv ℝ ℂ α hα.ne'
  have hD : D (timeFreqShiftLp (α * k) (α⁻¹ * m) f) = timeFreqShiftLp (k : ℝ) (m : ℝ) (D f) := by
    rw [dilateLinearIsometryEquiv_timeFreqShiftLp hα.ne',
      show α * (k : ℝ) / α = k by field_simp [hα.ne'],
      show α * (α⁻¹ * (m : ℝ)) = m by field_simp [hα.ne']]
  have hzak := coeFn_zakTransformLp_timeFreqShiftLp_int k m (D f); rw [← hD] at hzak
  have hmp := measurePreserving_rectToUnit hα
  filter_upwards [Lp.coeFn_compMeasurePreservingₗᵢEquiv ℂ hmp (measurePreserving_unitToRect hα)
      (rectToUnit_comp_unitToRect hα) (zakTransformLp (D (timeFreqShiftLp (α * k) (α⁻¹ * m) f))),
    hmp.quasiMeasurePreserving.ae_eq_comp hzak,
    Lp.coeFn_compMeasurePreservingₗᵢEquiv ℂ hmp (measurePreserving_unitToRect hα)
      (rectToUnit_comp_unitToRect hα) (zakTransformLp (D f))] with p h1 h2 h3
  simp only [zakTransformScaledLp, LinearIsometryEquiv.trans_apply, Function.comp_apply]
    at h1 h2 h3 ⊢
  rw [h1, h2, h3]; congr 1; congr 1; push_cast; field_simp [hα.ne']
private lemma integral_Ico_exp_two_pi_I_int' (k : ℤ) :
    ∫ x in Set.Ico (0 : ℝ) 1, Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (k : ℂ) * (x : ℂ))
      ∂volume = if k = 0 then 1 else 0 := by
  rw [Measure.restrict_congr_set Ico_ae_eq_Ioc,
    ← intervalIntegral.integral_of_le (zero_le_one : (0 : ℝ) ≤ 1)]
  by_cases hk : k = 0
  · subst hk; simp
  · simp only [hk, ↓reduceIte]
    have hc : (2 * (Real.pi : ℂ) * Complex.I * (k : ℂ)) ≠ 0 :=
      mul_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero
        (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)) Complex.I_ne_zero) (Int.cast_ne_zero.mpr hk)
    rw [integral_exp_mul_complex hc, Complex.ofReal_one, Complex.ofReal_zero, mul_one, mul_zero,
      show 2 * (Real.pi : ℂ) * Complex.I * (k : ℂ) = (k : ℂ) * (2 * Real.pi * Complex.I) by ring,
      Complex.exp_int_mul_two_pi_mul_I k, Complex.exp_zero, sub_self, zero_div]
private def unitIndicatorLp : Lp ℂ 2 (volume : Measure ℝ) :=
  memWienerShiftSpace_indicator_Ico.memLp_two.toLp
    (Set.indicator (Set.Ico (0 : ℝ) 1) (fun _ ↦ (1 : ℂ)))
private lemma zakTransformLp_unitBox_ae_one :
    (⇑(zakTransformLp unitIndicatorLp) : ℝ × ℝ → ℂ) =ᵐ[unitSquareMeasure] fun _ ↦ (1 : ℂ) := by
  have hIco : ∀ᵐ u ∂unitSquareMeasure, u.1 ∈ Set.Ico (0 : ℝ) 1 := by
    rw [unitSquareMeasure_def]
    exact Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Ico)
  filter_upwards [coeFn_zakTransformLp_toLp memWienerShiftSpace_indicator_Ico, hIco] with u h1 hu
  rw [unitIndicatorLp, h1, zakTransform_indicator_Ico hu]
private lemma orthonormal_indicator_Ico_one_one :
    Orthonormal ℂ (gaborSystemLp unitIndicatorLp 1 1) := by
  rw [orthonormal_iff_ite]; intro ⟨k₁, m₁⟩ ⟨k₂, m₂⟩
  rw [← zakTransformLp.inner_map_map, L2.inner_def]
  have hcongr : ∫ u : ℝ × ℝ, ⟪zakTransformLp (gaborSystemLp unitIndicatorLp 1 1 (k₁, m₁)) u,
      zakTransformLp (gaborSystemLp unitIndicatorLp 1 1 (k₂, m₂)) u⟫_ℂ ∂unitSquareMeasure =
      ∫ u : ℝ × ℝ, Complex.exp (2 * Real.pi * Complex.I * ((m₂ - m₁ : ℤ) : ℂ) * (u.1 : ℂ)) *
        Complex.exp (2 * Real.pi * Complex.I * ((k₁ - k₂ : ℤ) : ℂ) * (u.2 : ℂ))
        ∂unitSquareMeasure := by
    refine integral_congr_ae ?_
    filter_upwards [coeFn_zakTransformLp_timeFreqShiftLp_int k₁ m₁ unitIndicatorLp,
      coeFn_zakTransformLp_timeFreqShiftLp_int k₂ m₂ unitIndicatorLp, zakTransformLp_unitBox_ae_one]
      with u h1 h2 h0
    simp only [gaborSystemLp_apply, one_mul]
    rw [RCLike.inner_apply, h1, h2, h0, mul_one, mul_one, ← Complex.exp_conj, ← Complex.exp_add]
    simp only [map_mul, map_sub, Complex.conj_ofReal, Complex.conj_I, map_ofNat, map_intCast]
    rw [← Complex.exp_add]; congr 1; push_cast; ring
  rw [hcongr, unitSquareMeasure_def, integral_prod_mul (μ := volume.restrict (Set.Ico (0 : ℝ) 1))
      (ν := volume.restrict (Set.Ico (0 : ℝ) 1))
      (fun t : ℝ ↦ Complex.exp (2 * Real.pi * Complex.I * ((m₂ - m₁ : ℤ) : ℂ) * (t : ℂ)))
      (fun x : ℝ ↦ Complex.exp (2 * Real.pi * Complex.I * ((k₁ - k₂ : ℤ) : ℂ) * (x : ℂ))),
    integral_Ico_exp_two_pi_I_int', integral_Ico_exp_two_pi_I_int']
  by_cases h : (k₁, m₁) = (k₂, m₂)
  · rcases Prod.mk.inj h with ⟨rfl, rfl⟩; simp
  · simp only [h, ↓reduceIte]; by_cases hk : k₁ = k₂
    · subst hk; simp [sub_ne_zero.mpr (fun hm : m₂ = m₁ ↦ h (Prod.ext rfl hm.symm))]
    · simp [sub_ne_zero.mpr hk]
private lemma isHilbertFrame_indicator_Ico_one_one :
    InnerProductSpace.IsHilbertFrame ℂ (gaborSystemLp unitIndicatorLp 1 1) 1 1 := by
  have hbot : (Submodule.span ℂ (Set.range (gaborSystemLp unitIndicatorLp 1 1)))ᗮ = ⊥ := by
    rw [Submodule.eq_bot_iff]; intro f hf
    obtain ⟨hg, hframeLp⟩ := isGaborFrame_iff.mp isGaborFrame_indicator_Ico_one_one
    obtain ⟨_, _, hframe⟩ := isGaborFrameLp_iff.mp hframeLp
    exact hframe.eq_zero_of_forall_inner_eq_zero fun km ↦ by
      rw [MemLp.toLp_congr hg memWienerShiftSpace_indicator_Ico.memLp_two .rfl]
      exact hf _ (Submodule.subset_span ⟨km, rfl⟩)
  simpa only [HilbertBasis.coe_mkOfOrthogonalEqBot] using InnerProductSpace.isParsevalFrame_iff.mp
    (HilbertBasis.mkOfOrthogonalEqBot orthonormal_indicator_Ico_one_one hbot).isParsevalFrame
private lemma exists_parseval_frame_rectMeasure {α : ℝ} (hα : 0 < α) :
    ∃ e : ℤ × ℤ → Lp ℂ 2 (rectMeasure α), InnerProductSpace.IsHilbertFrame ℂ e 1 1 ∧
      ∀ k m : ℤ, (⇑(e (k, m)) : ℝ × ℝ → ℂ) =ᵐ[rectMeasure α]
        fun p ↦ Complex.exp (2 * Real.pi * Complex.I * (α⁻¹ * m * p.1 - α * k * p.2)) := by
  let hmp := measurePreserving_rectToUnit hα
  let U : Lp ℂ 2 (volume : Measure ℝ) ≃ₗᵢ[ℂ] Lp ℂ 2 (rectMeasure α) := zakTransformLp.trans
    (Lp.compMeasurePreservingₗᵢEquiv ℂ hmp (measurePreserving_unitToRect hα)
      (rectToUnit_comp_unitToRect hα))
  refine ⟨fun km ↦ U (gaborSystemLp unitIndicatorLp 1 1 km),
    (InnerProductSpace.isHilbertFrame_map_linearIsometryEquiv_iff U).mpr
      isHilbertFrame_indicator_Ico_one_one, fun k m ↦ ?_⟩
  have hzak : (⇑(zakTransformLp (gaborSystemLp unitIndicatorLp 1 1 (k, m))) : ℝ × ℝ → ℂ) =ᵐ[
      unitSquareMeasure] fun u ↦ Complex.exp (2 * Real.pi * Complex.I * (m * u.1 - k * u.2)) := by
    filter_upwards [coeFn_zakTransformLp_timeFreqShiftLp_int k m unitIndicatorLp,
      zakTransformLp_unitBox_ae_one] with u h1 h0
    rw [gaborSystemLp_apply, one_mul, one_mul, h1, h0, mul_one]
  filter_upwards [Lp.coeFn_compMeasurePreservingₗᵢEquiv ℂ hmp (measurePreserving_unitToRect hα)
      (rectToUnit_comp_unitToRect hα) (zakTransformLp (gaborSystemLp unitIndicatorLp 1 1 (k, m))),
    hmp.quasiMeasurePreserving.ae_eq_comp hzak] with p h1 h2
  simp only [U, LinearIsometryEquiv.trans_apply, Function.comp_apply] at h1 h2 ⊢
  rw [h1, h2]; congr 1; congr 1; push_cast; field_simp [hα.ne']
private lemma inner_gaborSystemLp_critical_eq_parseval {α : ℝ} (hα : 0 < α)
    {g : Lp ℂ 2 (volume : Measure ℝ)} {Z_g : Lp ℂ ∞ (rectMeasure α)}
    (hZ : (Z_g : ℝ × ℝ → ℂ) =ᵐ[rectMeasure α] zakTransformScaledLp α hα g)
    (f : Lp ℂ 2 (volume : Measure ℝ)) (e : ℤ × ℤ → Lp ℂ 2 (rectMeasure α))
    (he_ae : ∀ k m : ℤ, (⇑(e (k, m)) : ℝ × ℝ → ℂ) =ᵐ[rectMeasure α]
      fun p ↦ Complex.exp (2 * Real.pi * Complex.I * (α⁻¹ * m * p.1 - α * k * p.2)))
    (km : ℤ × ℤ) : ⟪gaborSystemLp g α α⁻¹ km, f⟫_ℂ =
      ⟪e km, Lp.multiplicationOperator (E := ℂ) (star Z_g) (zakTransformScaledLp α hα f)⟫_ℂ := by
  rcases km with ⟨k, m⟩
  rw [← (zakTransformScaledLp α hα).inner_map_map, gaborSystemLp_apply, L2.inner_def, L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [coeFn_zakTransformScaledLp_timeFreqShiftLp hα k m g, hZ, he_ae k m,
    Lp.multiplicationOperator_ae (star Z_g) (zakTransformScaledLp α hα f),
    Lp.coeFn_star Z_g] with p h1 h2 h3 h4 h5
  rw [RCLike.inner_apply, RCLike.inner_apply, h1, ← h2, h3, h4, smul_eq_mul, h5, Pi.star_apply,
    map_mul, ← Complex.star_def]; ring
private lemma mul_op_norm_sq_ae {α : ℝ} (hα : 0 < α) (Z_g : Lp ℂ ∞ (rectMeasure α))
    (f : Lp ℂ 2 (volume : Measure ℝ)) :
    (fun p ↦ ‖(Lp.multiplicationOperator (E := ℂ) (star Z_g)
        (zakTransformScaledLp α hα f) : ℝ × ℝ → ℂ) p‖ ^ 2) =ᵐ[rectMeasure α]
      fun p ↦ ‖(Z_g : ℝ × ℝ → ℂ) p‖ ^ 2 * ‖(zakTransformScaledLp α hα f : ℝ × ℝ → ℂ) p‖ ^ 2 := by
  filter_upwards [Lp.multiplicationOperator_ae (star Z_g) (zakTransformScaledLp α hα f),
    Lp.coeFn_star Z_g] with p h1 h2
  rw [h1, smul_eq_mul, h2, Pi.star_apply, norm_mul, norm_star, mul_pow]
/-- On `α * β = 1`, if `zakTransformScaledLp α hα g` has an `L^∞` representative `Z_g`, then
`km ↦ ‖⟪gaborSystemLp g α α⁻¹ km, f⟫_ℂ‖ ^ 2` is summable. -/
theorem summable_norm_inner_gaborSystemLp_critical {α : ℝ} (hα : 0 < α)
    {g : Lp ℂ 2 (volume : Measure ℝ)} {Z_g : Lp ℂ ∞ (rectMeasure α)}
    (hZ : (Z_g : ℝ × ℝ → ℂ) =ᵐ[rectMeasure α] zakTransformScaledLp α hα g)
    (f : Lp ℂ 2 (volume : Measure ℝ)) :
    Summable (fun km : ℤ × ℤ ↦ ‖⟪gaborSystemLp g α α⁻¹ km, f⟫_ℂ‖ ^ 2) := by
  obtain ⟨e, he_frame, he_ae⟩ := exists_parseval_frame_rectMeasure hα
  simp_rw [inner_gaborSystemLp_critical_eq_parseval hα hZ f e he_ae]
  exact ((InnerProductSpace.isHilbertFrame_iff.mp he_frame).2.2
    (Lp.multiplicationOperator (E := ℂ) (star Z_g) (zakTransformScaledLp α hα f))).1
/-- **Scaled Zak Parseval diagonalization** on the critical hyperbola `α * β = 1`. -/
theorem gaborAnalysisEnergy_eq_integral_zakTransformScaledLp {α : ℝ} (hα : 0 < α)
    {g : Lp ℂ 2 (volume : Measure ℝ)} {Z_g : Lp ℂ ∞ (rectMeasure α)}
    (hZ : (Z_g : ℝ × ℝ → ℂ) =ᵐ[rectMeasure α] zakTransformScaledLp α hα g)
    (f : Lp ℂ 2 (volume : Measure ℝ)) :
    gaborAnalysisEnergy g α α⁻¹ f = ∫ p, ‖(Z_g : ℝ × ℝ → ℂ) p‖ ^ 2 *
      ‖(zakTransformScaledLp α hα f : ℝ × ℝ → ℂ) p‖ ^ 2 ∂(rectMeasure α) := by
  obtain ⟨e, he_frame, he_ae⟩ := exists_parseval_frame_rectMeasure hα
  let F := Lp.multiplicationOperator (E := ℂ) (star Z_g) (zakTransformScaledLp α hα f)
  have h := (InnerProductSpace.isHilbertFrame_iff.mp he_frame).2.2 F; rw [one_mul] at h
  rw [gaborAnalysisEnergy_def]; simp_rw [inner_gaborSystemLp_critical_eq_parseval hα hZ f e he_ae]
  rw [le_antisymm h.2.2 h.2.1, ← Lp.integral_norm_sq_eq_norm_sq F]
  exact integral_congr_ae (mul_op_norm_sq_ae hα Z_g f)
private lemma integrable_mul_zakTransformScaledLp_sq {α : ℝ} (hα : 0 < α)
    (Z_g : Lp ℂ ∞ (rectMeasure α)) (f : Lp ℂ 2 (volume : Measure ℝ)) :
    Integrable (fun p ↦ ‖(Z_g : ℝ × ℝ → ℂ) p‖ ^ 2 *
      ‖(zakTransformScaledLp α hα f : ℝ × ℝ → ℂ) p‖ ^ 2) (rectMeasure α) :=
  ((Lp.memLp (Lp.multiplicationOperator (E := ℂ) (star Z_g)
    (zakTransformScaledLp α hα f))).norm.integrable_sq).congr (mul_op_norm_sq_ae hα Z_g f)
/-- Sufficient Hilbert-frame condition on the critical hyperbola `α * β = 1`. -/
theorem isHilbertFrame_critical_of_ae_bounds {α m M : ℝ} (hα : 0 < α) (hm : 0 < m)
    (hmM : m ≤ M) {g : Lp ℂ 2 (volume : Measure ℝ)} {Z_g : Lp ℂ ∞ (rectMeasure α)}
    (hZ : (Z_g : ℝ × ℝ → ℂ) =ᵐ[rectMeasure α] zakTransformScaledLp α hα g)
    (hbounds : ∀ᵐ p ∂(rectMeasure α),
      m ≤ ‖(Z_g : ℝ × ℝ → ℂ) p‖ ∧ ‖(Z_g : ℝ × ℝ → ℂ) p‖ ≤ M) :
    InnerProductSpace.IsHilbertFrame ℂ (gaborSystemLp g α α⁻¹) (m ^ 2) (M ^ 2) := by
  refine InnerProductSpace.isHilbertFrame_iff.mpr
    ⟨sq_pos_of_pos hm, pow_le_pow_left₀ hm.le hmM 2, fun f ↦ ?_⟩
  have hnorm_int : ∀ c : ℝ, c ^ 2 * ‖f‖ ^ 2 = ∫ p, c ^ 2 *
      ‖(zakTransformScaledLp α hα f : ℝ × ℝ → ℂ) p‖ ^ 2 ∂(rectMeasure α) := fun c ↦ by
    rw [integral_const_mul, Lp.integral_norm_sq_eq_norm_sq, (zakTransformScaledLp α hα).norm_map]
  refine ⟨summable_norm_inner_gaborSystemLp_critical hα hZ f, ?_, ?_⟩
  · rw [← gaborAnalysisEnergy_def, gaborAnalysisEnergy_eq_integral_zakTransformScaledLp hα hZ f,
      hnorm_int m]
    exact integral_mono_ae ((Lp.memLp (zakTransformScaledLp α hα f)).norm.integrable_sq.const_mul _)
      (integrable_mul_zakTransformScaledLp_sq hα Z_g f) (hbounds.mono fun p hp ↦
        mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hm.le hp.1 2) (sq_nonneg _))
  · rw [← gaborAnalysisEnergy_def, gaborAnalysisEnergy_eq_integral_zakTransformScaledLp hα hZ f,
      hnorm_int M]
    exact integral_mono_ae (integrable_mul_zakTransformScaledLp_sq hα Z_g f)
      ((Lp.memLp (zakTransformScaledLp α hα f)).norm.integrable_sq.const_mul _)
      (hbounds.mono fun p hp ↦
        mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) hp.2 2) (sq_nonneg _))
/-- On `α * β = 1`, uniform a.e. bounds `0 < m ≤ ‖Z_g p‖ ≤ M` imply `IsGaborFrameLp g α α⁻¹`. -/
theorem isGaborFrameLp_critical_of_ae_bounds {α m M : ℝ} (hα : 0 < α) (hm : 0 < m)
    (hmM : m ≤ M) {g : Lp ℂ 2 (volume : Measure ℝ)} {Z_g : Lp ℂ ∞ (rectMeasure α)}
    (hZ : (Z_g : ℝ × ℝ → ℂ) =ᵐ[rectMeasure α] zakTransformScaledLp α hα g)
    (hbounds : ∀ᵐ p ∂(rectMeasure α),
      m ≤ ‖(Z_g : ℝ × ℝ → ℂ) p‖ ∧ ‖(Z_g : ℝ × ℝ → ℂ) p‖ ≤ M) : IsGaborFrameLp g α α⁻¹ :=
  isGaborFrameLp_iff.mpr ⟨m ^ 2, M ^ 2, isHilbertFrame_critical_of_ae_bounds hα hm hmM hZ hbounds⟩
/-- Lower frame bound `m ^ 2 ≤ lowerFrameBoundLp g α α⁻¹` on the critical hyperbola. -/
theorem le_lowerFrameBoundLp_critical_of_ae_bounds {α m M : ℝ} (hα : 0 < α) (hm : 0 < m)
    (hmM : m ≤ M) {g : Lp ℂ 2 (volume : Measure ℝ)} {Z_g : Lp ℂ ∞ (rectMeasure α)}
    (hZ : (Z_g : ℝ × ℝ → ℂ) =ᵐ[rectMeasure α] zakTransformScaledLp α hα g)
    (hbounds : ∀ᵐ p ∂(rectMeasure α),
      m ≤ ‖(Z_g : ℝ × ℝ → ℂ) p‖ ∧ ‖(Z_g : ℝ × ℝ → ℂ) p‖ ≤ M) : m ^ 2 ≤ lowerFrameBoundLp g α α⁻¹ :=
  le_lowerFrameBoundLp_of_isHilbertFrame (isHilbertFrame_critical_of_ae_bounds hα hm hmM hZ hbounds)
/-- Upper frame bound `upperFrameBoundLp g α α⁻¹ ≤ M ^ 2` on the critical hyperbola. -/
theorem upperFrameBoundLp_critical_le_of_ae_bounds {α m M : ℝ} (hα : 0 < α) (hm : 0 < m)
    (hmM : m ≤ M) {g : Lp ℂ 2 (volume : Measure ℝ)} {Z_g : Lp ℂ ∞ (rectMeasure α)}
    (hZ : (Z_g : ℝ × ℝ → ℂ) =ᵐ[rectMeasure α] zakTransformScaledLp α hα g)
    (hbounds : ∀ᵐ p ∂(rectMeasure α),
      m ≤ ‖(Z_g : ℝ × ℝ → ℂ) p‖ ∧ ‖(Z_g : ℝ × ℝ → ℂ) p‖ ≤ M) : upperFrameBoundLp g α α⁻¹ ≤ M ^ 2 :=
  upperFrameBoundLp_le_of_isHilbertFrame (isHilbertFrame_critical_of_ae_bounds hα hm hmM hZ hbounds)
private lemma test_indicator_critical_energy {α : ℝ} (hα : 0 < α)
    {g : Lp ℂ 2 (volume : Measure ℝ)} {Z_g : Lp ℂ ∞ (rectMeasure α)}
    (hZ : (Z_g : ℝ × ℝ → ℂ) =ᵐ[rectMeasure α] zakTransformScaledLp α hα g)
    {E : Set (ℝ × ℝ)} (hEm : MeasurableSet E) (hEpos : 0 < rectMeasure α E) :
    ∃ f : Lp ℂ 2 (volume : Measure ℝ), 0 < ‖f‖ ^ 2 ∧ ‖f‖ ^ 2 = (rectMeasure α).real E ∧
      IntegrableOn (fun p ↦ ‖(Z_g : ℝ × ℝ → ℂ) p‖ ^ 2) E (rectMeasure α) ∧
      gaborAnalysisEnergy g α α⁻¹ f = ∫ p in E, ‖(Z_g : ℝ × ℝ → ℂ) p‖ ^ 2 ∂(rectMeasure α) := by
  have := isFiniteMeasure_rectMeasure α
  let F : Lp ℂ 2 (rectMeasure α) := indicatorConstLp 2 hEm (measure_ne_top _ E) (1 : ℂ)
  let f : Lp ℂ 2 (volume : Measure ℝ) := (zakTransformScaledLp α hα).symm F
  have hf_norm : ‖f‖ ^ 2 = (rectMeasure α).real E := by
    rw [show ‖f‖ = ‖F‖ from (zakTransformScaledLp α hα).symm.norm_map F,
      norm_indicatorConstLp two_ne_zero ENNReal.ofNat_ne_top, norm_one, one_mul,
      ENNReal.toReal_ofNat, ← Real.rpow_natCast, ← Real.rpow_mul MeasureTheory.measureReal_nonneg,
      show (1 / 2 : ℝ) * (2 : ℕ) = 1 by norm_num, Real.rpow_one]
  refine ⟨f, by rw [hf_norm, Measure.real]; exact ENNReal.toReal_pos hEpos.ne' (measure_ne_top _ E),
    hf_norm, (integrable_const (‖Z_g‖ ^ 2)).mono'
      (((Lp.aestronglyMeasurable Z_g).norm.pow 2).restrict)
      (ae_restrict_of_ae ((Lp.ae_norm_le_norm_top Z_g).mono fun p hp ↦ by
        rw [Real.norm_of_nonneg (sq_nonneg _)]; exact pow_le_pow_left₀ (norm_nonneg _) hp 2)), ?_⟩
  rw [gaborAnalysisEnergy_eq_integral_zakTransformScaledLp hα hZ f, ← integral_indicator hEm]
  refine integral_congr_ae ?_
  filter_upwards [indicatorConstLp_coeFn (p := 2) (hs := hEm) (hμs := measure_ne_top _ E)
      (c := (1 : ℂ))] with p hp
  have hFp : (zakTransformScaledLp α hα f : ℝ × ℝ → ℂ) p = F p := by simp [f]
  rw [hFp, hp]; by_cases hmem : p ∈ E <;> simp [hmem]
private lemma critical_lower_contradiction {α A : ℝ} (hα : 0 < α) (hA_nn : 0 ≤ A)
    {g : Lp ℂ 2 (volume : Measure ℝ)} {Z_g : Lp ℂ ∞ (rectMeasure α)}
    (hZ : (Z_g : ℝ × ℝ → ℂ) =ᵐ[rectMeasure α] zakTransformScaledLp α hα g)
    (hf : IsGaborFrameLp g α α⁻¹) (hAlt : A < lowerFrameBoundLp g α α⁻¹)
    (hpos : 0 < rectMeasure α {p | ‖(Z_g : ℝ × ℝ → ℂ) p‖ < Real.sqrt A}) : False := by
  have := isFiniteMeasure_rectMeasure α
  let E : Set (ℝ × ℝ) := {p | ‖(Z_g : ℝ × ℝ → ℂ) p‖ < Real.sqrt A}
  have hEm : MeasurableSet E :=
    measurableSet_lt (Lp.stronglyMeasurable Z_g).norm.measurable measurable_const
  obtain ⟨f, hf_pos, hf_norm, hint_Z, henergy⟩ := test_indicator_critical_energy hα hZ hEm hpos
  have hle_A := ((InnerProductSpace.isHilbertFrame_iff.mp hf.isHilbertFrame_optimal).2.2 f).2.1
  have hint_le : ∫ p in E, ‖(Z_g : ℝ × ℝ → ℂ) p‖ ^ 2 ∂(rectMeasure α) ≤ A * ‖f‖ ^ 2 :=
    (integral_mono_ae hint_Z (integrableOn_const (measure_ne_top _ E))
      ((ae_restrict_mem hEm).mono fun p hp ↦
        pow_le_pow_left₀ (norm_nonneg _) (le_of_lt hp) 2)).trans_eq
      (by rw [setIntegral_const, smul_eq_mul, mul_comm, Real.sq_sqrt hA_nn, hf_norm])
  rw [← henergy] at hint_le
  exact (not_lt_of_ge (hle_A.trans hint_le)) (mul_lt_mul_of_pos_right hAlt hf_pos)
/-- If `{p | ‖Z_g p‖ < c + ε}` has positive `rectMeasure α`-measure for all `ε > 0`, then
`lowerFrameBoundLp g α α⁻¹ ≤ c ^ 2`. -/
theorem lowerFrameBoundLp_critical_le_of_pos_measure {α c : ℝ} (hα : 0 < α) (hc : 0 ≤ c)
    {g : Lp ℂ 2 (volume : Measure ℝ)} {Z_g : Lp ℂ ∞ (rectMeasure α)}
    (hZ : (Z_g : ℝ × ℝ → ℂ) =ᵐ[rectMeasure α] zakTransformScaledLp α hα g)
    (hpos : ∀ ε : ℝ, 0 < ε → 0 < rectMeasure α {p | ‖(Z_g : ℝ × ℝ → ℂ) p‖ < c + ε}) :
    lowerFrameBoundLp g α α⁻¹ ≤ c ^ 2 := by
  by_cases hf : IsGaborFrameLp g α α⁻¹
  · by_contra hlt; push Not at hlt; let A : ℝ := (c ^ 2 + lowerFrameBoundLp g α α⁻¹) / 2
    have hA_gt : c ^ 2 < A := by dsimp only [A]; linarith
    have hA_lt : A < lowerFrameBoundLp g α α⁻¹ := by dsimp only [A]; linarith
    have hε : 0 < Real.sqrt A - c := by rw [sub_pos, Real.lt_sqrt hc]; exact hA_gt
    exact critical_lower_contradiction hα ((sq_nonneg c).trans hA_gt.le) hZ hf hA_lt
      (by simpa only [add_sub_cancel] using hpos (Real.sqrt A - c) hε)
  · rw [lowerFrameBoundLp_of_not_isGaborFrameLp hf]; exact sq_nonneg c
/-- If `IsGaborFrameLp g α α⁻¹` and `{p | c - ε < ‖Z_g p‖}` has positive measure for all `ε > 0`,
then `c ^ 2 ≤ upperFrameBoundLp g α α⁻¹`. -/
theorem le_upperFrameBoundLp_critical_of_pos_measure {α c : ℝ} (hα : 0 < α) (hc : 0 ≤ c)
    {g : Lp ℂ 2 (volume : Measure ℝ)} {Z_g : Lp ℂ ∞ (rectMeasure α)}
    (hZ : (Z_g : ℝ × ℝ → ℂ) =ᵐ[rectMeasure α] zakTransformScaledLp α hα g)
    (hf : IsGaborFrameLp g α α⁻¹)
    (hpos : ∀ ε : ℝ, 0 < ε → 0 < rectMeasure α {p | c - ε < ‖(Z_g : ℝ × ℝ → ℂ) p‖}) :
    c ^ 2 ≤ upperFrameBoundLp g α α⁻¹ := by
  by_contra hlt; push Not at hlt; have := isFiniteMeasure_rectMeasure α
  have hup_pos : 0 < upperFrameBoundLp g α α⁻¹ :=
    hf.lowerFrameBoundLp_pos.trans_le hf.lowerFrameBoundLp_le_upperFrameBoundLp
  let B : ℝ := (upperFrameBoundLp g α α⁻¹ + c ^ 2) / 2
  have hB_pos : 0 < B := by dsimp only [B]; linarith [sq_nonneg c]
  have hB_gt : upperFrameBoundLp g α α⁻¹ < B := by dsimp only [B]; linarith
  have hB_lt : B < c ^ 2 := by dsimp only [B]; linarith
  let ε : ℝ := c - Real.sqrt B
  have hε : 0 < ε := by rw [sub_pos, Real.sqrt_lt' (by nlinarith)]; exact hB_lt
  let E : Set (ℝ × ℝ) := {p | c - ε < ‖(Z_g : ℝ × ℝ → ℂ) p‖}
  have hEm : MeasurableSet E :=
    measurableSet_lt measurable_const (Lp.stronglyMeasurable Z_g).norm.measurable
  obtain ⟨f, hf_pos, hf_norm, hint_Z, henergy⟩ :=
    test_indicator_critical_energy hα hZ hEm (hpos ε hε)
  have hle_B := ((InnerProductSpace.isHilbertFrame_iff.mp hf.isHilbertFrame_optimal).2.2 f).2.2
  have hce : c - ε = Real.sqrt B := by simp [ε]
  have hint_ge : B * ‖f‖ ^ 2 ≤ ∫ p in E, ‖(Z_g : ℝ × ℝ → ℂ) p‖ ^ 2 ∂(rectMeasure α) :=
    (by rw [setIntegral_const, smul_eq_mul, mul_comm, hce, Real.sq_sqrt hB_pos.le, hf_norm] :
      B * ‖f‖ ^ 2 = ∫ _ in E, (c - ε) ^ 2 ∂(rectMeasure α)).trans_le
      (integral_mono_ae (integrableOn_const (measure_ne_top _ E)) hint_Z
        ((ae_restrict_mem hEm).mono fun p (hp : c - ε < ‖(Z_g : ℝ × ℝ → ℂ) p‖) ↦
          pow_le_pow_left₀ (by rw [hce]; exact Real.sqrt_nonneg B) hp.le 2))
  rw [← henergy] at hint_ge
  exact (not_lt_of_ge (hint_ge.trans hle_B)) (mul_lt_mul_of_pos_right hB_gt hf_pos)
/-- Exact optimal lower frame bound on the critical hyperbola via positive-measure approach. -/
theorem lowerFrameBoundLp_critical_eq_of_pos_measure {α m M : ℝ} (hα : 0 < α) (hm : 0 < m)
    (hmM : m ≤ M) {g : Lp ℂ 2 (volume : Measure ℝ)} {Z_g : Lp ℂ ∞ (rectMeasure α)}
    (hZ : (Z_g : ℝ × ℝ → ℂ) =ᵐ[rectMeasure α] zakTransformScaledLp α hα g)
    (hbounds : ∀ᵐ p ∂(rectMeasure α), m ≤ ‖(Z_g : ℝ × ℝ → ℂ) p‖ ∧ ‖(Z_g : ℝ × ℝ → ℂ) p‖ ≤ M)
    (hpos : ∀ ε : ℝ, 0 < ε → 0 < rectMeasure α {p | ‖(Z_g : ℝ × ℝ → ℂ) p‖ < m + ε}) :
    lowerFrameBoundLp g α α⁻¹ = m ^ 2 :=
  le_antisymm (lowerFrameBoundLp_critical_le_of_pos_measure hα hm.le hZ hpos)
    (le_lowerFrameBoundLp_critical_of_ae_bounds hα hm hmM hZ hbounds)
/-- Exact optimal upper frame bound on the critical hyperbola via positive-measure approach. -/
theorem upperFrameBoundLp_critical_eq_of_pos_measure {α m M : ℝ} (hα : 0 < α) (hm : 0 < m)
    (hmM : m ≤ M) {g : Lp ℂ 2 (volume : Measure ℝ)} {Z_g : Lp ℂ ∞ (rectMeasure α)}
    (hZ : (Z_g : ℝ × ℝ → ℂ) =ᵐ[rectMeasure α] zakTransformScaledLp α hα g)
    (hbounds : ∀ᵐ p ∂(rectMeasure α), m ≤ ‖(Z_g : ℝ × ℝ → ℂ) p‖ ∧ ‖(Z_g : ℝ × ℝ → ℂ) p‖ ≤ M)
    (hpos : ∀ ε : ℝ, 0 < ε → 0 < rectMeasure α {p | M - ε < ‖(Z_g : ℝ × ℝ → ℂ) p‖}) :
    upperFrameBoundLp g α α⁻¹ = M ^ 2 :=
  le_antisymm (upperFrameBoundLp_critical_le_of_ae_bounds hα hm hmM hZ hbounds)
    (le_upperFrameBoundLp_critical_of_pos_measure hα (hm.le.trans hmM) hZ
      (isGaborFrameLp_critical_of_ae_bounds hα hm hmM hZ hbounds) hpos)
/-- For any Gabor frame on `α * β = 1` with `Z_g ∈ L^∞`, `upperFrameBoundLp g α α⁻¹ = ‖Z_g‖ ^ 2`. -/
theorem upperFrameBoundLp_critical_eq_norm_sq {α : ℝ} (hα : 0 < α)
    {g : Lp ℂ 2 (volume : Measure ℝ)} {Z_g : Lp ℂ ∞ (rectMeasure α)}
    (hZ : (Z_g : ℝ × ℝ → ℂ) =ᵐ[rectMeasure α] zakTransformScaledLp α hα g)
    (hf : IsGaborFrameLp g α α⁻¹) : upperFrameBoundLp g α α⁻¹ = ‖Z_g‖ ^ 2 := by
  refine le_antisymm (upperFrameBoundLp_le_of_forall fun f ↦ ?_) ?_
  · rw [gaborAnalysisEnergy_eq_integral_zakTransformScaledLp hα hZ f,
      show ‖Z_g‖ ^ 2 * ‖f‖ ^ 2 = ∫ p, ‖Z_g‖ ^ 2 *
        ‖(zakTransformScaledLp α hα f : ℝ × ℝ → ℂ) p‖ ^ 2 ∂(rectMeasure α) by
          rw [integral_const_mul, Lp.integral_norm_sq_eq_norm_sq,
            (zakTransformScaledLp α hα).norm_map]]
    exact integral_mono_ae (integrable_mul_zakTransformScaledLp_sq hα Z_g f)
      ((Lp.memLp (zakTransformScaledLp α hα f)).norm.integrable_sq.const_mul (‖Z_g‖ ^ 2))
      ((Lp.ae_norm_le_norm_top Z_g).mono fun p hp ↦
        mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) hp 2) (sq_nonneg _))
  · by_cases hZ0 : ‖Z_g‖ = 0
    · rw [hZ0, zero_pow two_ne_zero]
      exact hf.lowerFrameBoundLp_pos.le.trans hf.lowerFrameBoundLp_le_upperFrameBoundLp
    · have hZ_pos : 0 < ‖Z_g‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hZ0)
      refine le_upperFrameBoundLp_critical_of_pos_measure hα (norm_nonneg Z_g) hZ hf fun ε hε ↦ ?_
      have hsub : {p | ‖Z_g‖ - min ε (‖Z_g‖ / 2) < ‖(Z_g : ℝ × ℝ → ℂ) p‖} ⊆
          {p | ‖Z_g‖ - ε < ‖(Z_g : ℝ × ℝ → ℂ) p‖} := fun p hp ↦ by
        rw [Set.mem_ofPred_eq] at hp ⊢; linarith [min_le_left ε (‖Z_g‖ / 2)]
      exact (pos_iff_ne_zero.mpr (Lp.measure_lt_norm_ne_zero
        (by linarith [min_le_right ε (‖Z_g‖ / 2)])
        (sub_lt_self _ (lt_min hε (half_pos hZ_pos))))).trans_le (measure_mono hsub)
/-- Failure of the frame property on `α * β = 1` when `‖Z_g‖` is arbitrarily small. -/
theorem not_isGaborFrameLp_critical_of_pos_measure {α : ℝ} (hα : 0 < α)
    {g : Lp ℂ 2 (volume : Measure ℝ)} {Z_g : Lp ℂ ∞ (rectMeasure α)}
    (hZ : (Z_g : ℝ × ℝ → ℂ) =ᵐ[rectMeasure α] zakTransformScaledLp α hα g)
    (hpos : ∀ ε : ℝ, 0 < ε → 0 < rectMeasure α {p | ‖(Z_g : ℝ × ℝ → ℂ) p‖ < ε}) :
    ¬ IsGaborFrameLp g α α⁻¹ := fun hf ↦ by
  have hle := lowerFrameBoundLp_critical_le_of_pos_measure hα le_rfl hZ (by simpa using hpos)
  rw [zero_pow two_ne_zero] at hle; exact (not_lt_of_ge hle) hf.lowerFrameBoundLp_pos
/-- Complete critical-hyperbola frame characterization when `zakTransformScaledLp α hα g` is
essentially bounded. -/
theorem isGaborFrameLp_critical_iff {α : ℝ} (hα : 0 < α)
    {g : Lp ℂ 2 (volume : Measure ℝ)} {Z_g : Lp ℂ ∞ (rectMeasure α)}
    (hZ : (Z_g : ℝ × ℝ → ℂ) =ᵐ[rectMeasure α] zakTransformScaledLp α hα g) :
    IsGaborFrameLp g α α⁻¹ ↔ ∃ m : ℝ, 0 < m ∧ ∀ᵐ p ∂(rectMeasure α), m ≤ ‖(Z_g : ℝ × ℝ → ℂ) p‖ := by
  refine ⟨fun hf ↦ ⟨Real.sqrt (lowerFrameBoundLp g α α⁻¹) / 2,
      div_pos (Real.sqrt_pos.mpr hf.lowerFrameBoundLp_pos) two_pos, ?_⟩,
    fun ⟨m, hm, hlow⟩ ↦ isGaborFrameLp_critical_of_ae_bounds hα hm (le_max_left m ‖Z_g‖) hZ
      ((hlow.and (Lp.ae_norm_le_norm_top Z_g)).mono fun p hp ↦
        ⟨hp.1, hp.2.trans (le_max_right m ‖Z_g‖)⟩)⟩
  by_contra hnot; let A : ℝ := lowerFrameBoundLp g α α⁻¹ / 4
  have hA_pos : 0 < A := div_pos hf.lowerFrameBoundLp_pos (by norm_num)
  have hA_lt : A < lowerFrameBoundLp g α α⁻¹ := by
    dsimp only [A]; linarith [hf.lowerFrameBoundLp_pos]
  have hpos_set : 0 < rectMeasure α {p | ‖(Z_g : ℝ × ℝ → ℂ) p‖ < Real.sqrt A} := by
    rw [pos_iff_ne_zero]; intro hz
    exact hnot ((measure_eq_zero_iff_ae_notMem.mp hz).mono fun p hp ↦ by
      rw [show Real.sqrt A = Real.sqrt (lowerFrameBoundLp g α α⁻¹) / 2 by
        simp only [A, Real.sqrt_div hf.lowerFrameBoundLp_pos.le, show (4 : ℝ) = 2 ^ 2 by norm_num,
          Real.sqrt_sq two_pos.le]] at hp; exact le_of_not_gt hp)
  exact critical_lower_contradiction hα hA_pos.le hZ hf hA_lt hpos_set
private lemma rectMeasure_ball_inter_pos {α : ℝ} (hα : 0 < α) {p₀ : ℝ × ℝ}
    (hp₀ : p₀ ∈ Set.Icc (0 : ℝ) α ×ˢ Set.Icc (0 : ℝ) α⁻¹) {δ : ℝ} (hδ : 0 < δ) :
    0 < rectMeasure α (Metric.ball p₀ δ ∩ (Set.Ico (0 : ℝ) α ×ˢ Set.Ico (0 : ℝ) α⁻¹)) := by
  let a₁ := max 0 (p₀.1 - δ / 2); let b₁ := min α (p₀.1 + δ / 2)
  let a₂ := max 0 (p₀.2 - δ / 2); let b₂ := min α⁻¹ (p₀.2 + δ / 2)
  have h1 : a₁ < b₁ :=
    max_lt (lt_min hα (by linarith [hp₀.1.1])) (lt_min (by linarith [hp₀.1.2]) (by linarith))
  have h2 : a₂ < b₂ := max_lt (lt_min (inv_pos.mpr hα) (by linarith [hp₀.2.1]))
    (lt_min (by linarith [hp₀.2.2]) (by linarith))
  refine lt_of_lt_of_le ?_ (measure_mono (s := Set.Ico a₁ b₁ ×ˢ Set.Ico a₂ b₂)
      fun p ⟨hp1, hp2⟩ ↦ ?_)
  · rw [rectMeasure_def, Measure.prod_prod, Measure.restrict_apply measurableSet_Ico,
      Measure.restrict_apply measurableSet_Ico,
      Set.inter_eq_left.mpr (Set.Ico_subset_Ico (le_max_left _ _) (min_le_left _ _)),
      Set.inter_eq_left.mpr (Set.Ico_subset_Ico (le_max_left _ _) (min_le_left _ _)),
      Real.volume_Ico, Real.volume_Ico, ← ENNReal.ofReal_mul (sub_nonneg.mpr h1.le),
      ENNReal.ofReal_pos]; exact mul_pos (sub_pos.mpr h1) (sub_pos.mpr h2)
  · refine ⟨Metric.mem_ball.mpr ?_,
      ⟨⟨(le_max_left _ _).trans hp1.1, hp1.2.trans_le (min_le_left _ _)⟩,
       ⟨(le_max_left _ _).trans hp2.1, hp2.2.trans_le (min_le_left _ _)⟩⟩⟩
    rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq, max_lt_iff]
    exact ⟨abs_lt.mpr ⟨by linarith [le_max_right 0 (p₀.1 - δ / 2), hp1.1],
        by linarith [min_le_right α (p₀.1 + δ / 2), hp1.2]⟩,
      abs_lt.mpr ⟨by linarith [le_max_right 0 (p₀.2 - δ / 2), hp2.1],
        by linarith [min_le_right α⁻¹ (p₀.2 + δ / 2), hp2.2]⟩⟩
private lemma critical_continuousOn_setup {α : ℝ} (hα : 0 < α)
    {φ : ℝ × ℝ → ℝ} {Z_g : Lp ℂ ∞ (rectMeasure α)}
    (hcont : ContinuousOn φ (Set.Icc (0 : ℝ) α ×ˢ Set.Icc (0 : ℝ) α⁻¹))
    (hφ : ∀ᵐ p ∂(rectMeasure α), ‖(Z_g : ℝ × ℝ → ℂ) p‖ = φ p)
    (hpos : ∀ p ∈ Set.Icc (0 : ℝ) α ×ˢ Set.Icc (0 : ℝ) α⁻¹, 0 < φ p) :
    let K := Set.Icc (0 : ℝ) α ×ˢ Set.Icc (0 : ℝ) α⁻¹
    let m := sInf (φ '' K); let M := sSup (φ '' K)
    0 < m ∧ m ≤ M ∧
      (∀ᵐ p ∂(rectMeasure α), m ≤ ‖(Z_g : ℝ × ℝ → ℂ) p‖ ∧ ‖(Z_g : ℝ × ℝ → ℂ) p‖ ≤ M) ∧
      (∀ ε > 0, 0 < rectMeasure α {p | ‖(Z_g : ℝ × ℝ → ℂ) p‖ < m + ε}) ∧
      (∀ ε > 0, 0 < rectMeasure α {p | M - ε < ‖(Z_g : ℝ × ℝ → ℂ) p‖}) := by
  intro K m M; have hK_comp : IsCompact K := isCompact_Icc.prod isCompact_Icc
  have hK_ne : K.Nonempty := ⟨(0, 0), ⟨le_rfl, hα.le⟩, ⟨le_rfl, (inv_pos.mpr hα).le⟩⟩
  obtain ⟨p_min, hp_min, hmin⟩ := hK_comp.exists_isMinOn hK_ne hcont
  obtain ⟨p_max, hp_max, hmax⟩ := hK_comp.exists_isMaxOn hK_ne hcont
  have hm_eq : m = φ p_min := le_antisymm (csInf_le (hK_comp.image_of_continuousOn hcont).bddBelow
    ⟨p_min, hp_min, rfl⟩) (le_csInf (hK_ne.image φ) fun y ⟨p, hp, hpy⟩ ↦ hpy ▸ hmin hp)
  have hM_eq : M = φ p_max := le_antisymm (csSup_le (hK_ne.image φ)
    fun y ⟨p, hp, hpy⟩ ↦ hpy ▸ hmax hp) (le_csSup (hK_comp.image_of_continuousOn hcont).bddAbove
      ⟨p_max, hp_max, rfl⟩)
  have hrect_ae : ∀ᵐ p ∂(rectMeasure α), p ∈ Set.Ico (0 : ℝ) α ×ˢ Set.Ico (0 : ℝ) α⁻¹ := by
    rw [rectMeasure_def, Measure.prod_restrict]
    exact ae_restrict_mem (measurableSet_Ico.prod measurableSet_Ico)
  refine ⟨hm_eq ▸ hpos p_min hp_min, hm_eq ▸ hM_eq ▸ hmin hp_max, ?_, fun ε hε ↦ ?_, fun ε hε ↦ ?_⟩
  · filter_upwards [hφ, hrect_ae] with p hp1 hp2; rw [hp1, hm_eq, hM_eq]
    exact ⟨hmin ⟨Ico_subset_Icc_self hp2.1, Ico_subset_Icc_self hp2.2⟩,
      hmax ⟨Ico_subset_Icc_self hp2.1, Ico_subset_Icc_self hp2.2⟩⟩
  · obtain ⟨δ, hδ, hδ_lt⟩ := Metric.continuousWithinAt_iff.mp (hcont p_min hp_min) ε hε
    refine (rectMeasure_ball_inter_pos hα hp_min hδ).trans_le
      (measure_mono_ae (hφ.mono fun p hp hm ↦ ?_))
    have hd := hδ_lt ⟨Ico_subset_Icc_self hm.2.1, Ico_subset_Icc_self hm.2.2⟩ hm.1
    change ‖(Z_g : ℝ × ℝ → ℂ) p‖ < m + ε; rw [hp, hm_eq]
    linarith [abs_lt.mp (Real.dist_eq (φ p) (φ p_min) ▸ hd)]
  · obtain ⟨δ, hδ, hδ_lt⟩ := Metric.continuousWithinAt_iff.mp (hcont p_max hp_max) ε hε
    refine (rectMeasure_ball_inter_pos hα hp_max hδ).trans_le
      (measure_mono_ae (hφ.mono fun p hp hm ↦ ?_))
    have hd := hδ_lt ⟨Ico_subset_Icc_self hm.2.1, Ico_subset_Icc_self hm.2.2⟩ hm.1
    change M - ε < ‖(Z_g : ℝ × ℝ → ℂ) p‖; rw [hp, hM_eq]
    linarith [abs_lt.mp (Real.dist_eq (φ p) (φ p_max) ▸ hd)]
/-- On `α * β = 1`, if `‖Z_g‖` equals a positive continuous function `φ` on `[0, α] × [0, α⁻¹]`,
then `IsGaborFrameLp g α α⁻¹`. -/
theorem isGaborFrameLp_critical_of_continuousOn {α : ℝ} (hα : 0 < α)
    {g : Lp ℂ 2 (volume : Measure ℝ)} {Z_g : Lp ℂ ∞ (rectMeasure α)}
    (hZ : (Z_g : ℝ × ℝ → ℂ) =ᵐ[rectMeasure α] zakTransformScaledLp α hα g)
    {φ : ℝ × ℝ → ℝ} (hcont : ContinuousOn φ (Set.Icc (0 : ℝ) α ×ˢ Set.Icc (0 : ℝ) α⁻¹))
    (hφ : ∀ᵐ p ∂(rectMeasure α), ‖(Z_g : ℝ × ℝ → ℂ) p‖ = φ p)
    (hpos : ∀ p ∈ Set.Icc (0 : ℝ) α ×ˢ Set.Icc (0 : ℝ) α⁻¹, 0 < φ p) : IsGaborFrameLp g α α⁻¹ := by
  obtain ⟨hm, hmM, hbounds, _, _⟩ := critical_continuousOn_setup hα hcont hφ hpos
  exact isGaborFrameLp_critical_of_ae_bounds hα hm hmM hZ hbounds
/-- Exact optimal lower frame bound on `α * β = 1` for a continuous Zak modulus `φ`. -/
theorem lowerFrameBoundLp_critical_eq_of_continuousOn {α : ℝ} (hα : 0 < α)
    {g : Lp ℂ 2 (volume : Measure ℝ)} {Z_g : Lp ℂ ∞ (rectMeasure α)}
    (hZ : (Z_g : ℝ × ℝ → ℂ) =ᵐ[rectMeasure α] zakTransformScaledLp α hα g)
    {φ : ℝ × ℝ → ℝ} (hcont : ContinuousOn φ (Set.Icc (0 : ℝ) α ×ˢ Set.Icc (0 : ℝ) α⁻¹))
    (hφ : ∀ᵐ p ∂(rectMeasure α), ‖(Z_g : ℝ × ℝ → ℂ) p‖ = φ p)
    (hpos : ∀ p ∈ Set.Icc (0 : ℝ) α ×ˢ Set.Icc (0 : ℝ) α⁻¹, 0 < φ p) :
    lowerFrameBoundLp g α α⁻¹ = (sInf (φ '' (Set.Icc (0 : ℝ) α ×ˢ Set.Icc (0 : ℝ) α⁻¹))) ^ 2 := by
  obtain ⟨hm, hmM, hbounds, hlow, _⟩ := critical_continuousOn_setup hα hcont hφ hpos
  exact lowerFrameBoundLp_critical_eq_of_pos_measure hα hm hmM hZ hbounds hlow
/-- Exact optimal upper frame bound on `α * β = 1` for a continuous Zak modulus `φ`. -/
theorem upperFrameBoundLp_critical_eq_of_continuousOn {α : ℝ} (hα : 0 < α)
    {g : Lp ℂ 2 (volume : Measure ℝ)} {Z_g : Lp ℂ ∞ (rectMeasure α)}
    (hZ : (Z_g : ℝ × ℝ → ℂ) =ᵐ[rectMeasure α] zakTransformScaledLp α hα g)
    {φ : ℝ × ℝ → ℝ} (hcont : ContinuousOn φ (Set.Icc (0 : ℝ) α ×ˢ Set.Icc (0 : ℝ) α⁻¹))
    (hφ : ∀ᵐ p ∂(rectMeasure α), ‖(Z_g : ℝ × ℝ → ℂ) p‖ = φ p)
    (hpos : ∀ p ∈ Set.Icc (0 : ℝ) α ×ˢ Set.Icc (0 : ℝ) α⁻¹, 0 < φ p) :
    upperFrameBoundLp g α α⁻¹ = (sSup (φ '' (Set.Icc (0 : ℝ) α ×ˢ Set.Icc (0 : ℝ) α⁻¹))) ^ 2 := by
  obtain ⟨hm, hmM, hbounds, _, hup⟩ := critical_continuousOn_setup hα hcont hφ hpos
  exact upperFrameBoundLp_critical_eq_of_pos_measure hα hm hmM hZ hbounds hup
/-- Every window `g ∈ W(L∞, ℓ¹)` has an `L^∞(rectMeasure α)` scaled Zak transform. -/
theorem MemWienerShiftSpace.memLp_top_zakTransformScaled {g : ℝ → ℂ}
    (hg : MemWienerShiftSpace g) {α : ℝ} (hα : 0 < α) :
    MemLp (fun p : ℝ × ℝ ↦ (Real.sqrt α : ℂ) * zakTransformScaled α g p.1 p.2) ⊤
      (rectMeasure α) := by
  obtain ⟨C, _, hC⟩ := hg.summable_shift_scaled hα
  refine memLp_top_of_bound ((Lp.aestronglyMeasurable
    (zakTransformScaledLp α hα (hg.memLp_two.toLp g))).congr
      (coeFn_zakTransformScaledLp_toLp hα hg)) (Real.sqrt α * C) (.of_forall fun p ↦ ?_)
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg α)]
  refine mul_le_mul_of_nonneg_left ?_ (Real.sqrt_nonneg α)
  have hphase : ∀ k : ℤ, ‖g (p.1 - α * k) *
      Complex.exp (2 * Real.pi * Complex.I * α * k * p.2)‖ = ‖g (p.1 - α * k)‖ := fun k ↦ by
    rw [norm_mul, show 2 * (Real.pi : ℂ) * Complex.I * (α : ℂ) * (k : ℂ) * (p.2 : ℂ) =
      2 * (Real.pi : ℂ) * Complex.I * ((α * k : ℝ) : ℂ) * (p.2 : ℂ) by push_cast; ring,
      norm_exp_two_pi_I, mul_one]
  have hnorm_sum : Summable (fun k : ℤ ↦ ‖g (p.1 - α * k)‖) := by
    simpa only [Function.comp_def, Equiv.neg_apply, Int.cast_neg, mul_neg, ← sub_eq_add_neg] using
      (Equiv.neg ℤ).summable_iff.mpr (hC p.1).1
  refine (norm_tsum_le_tsum_norm (hnorm_sum.congr fun k ↦ (hphase k).symm)).trans ?_
  rw [tsum_congr hphase, ← (Equiv.neg ℤ).tsum_eq]
  simpa [sub_eq_add_neg, mul_neg] using (hC p.1).2
/-! ### 5. Non-vacuity and sharpness witnesses -/

/-- Optimal lower frame bound witness: `lowerFrameBound 1_{[0, 1)} 1 1 = 1`. -/
theorem lowerFrameBound_indicator_Ico_one_one :
    lowerFrameBound (Set.indicator (Set.Ico (0 : ℝ) 1) (fun _ ↦ (1 : ℂ))) 1 1 = 1 := by
  rw [lowerFrameBound_eq_lowerFrameBoundLp memWienerShiftSpace_indicator_Ico.memLp_two]
  refine le_antisymm (lowerFrameBoundLp_le_of_forall fun A hA ↦ ?_)
    (le_lowerFrameBoundLp_of_isHilbertFrame isHilbertFrame_indicator_Ico_one_one)
  have h1 := hA unitBoxLp; have h2 :=
    ((InnerProductSpace.isHilbertFrame_iff.mp isHilbertFrame_indicator_Ico_one_one).2.2
      unitBoxLp).2.2
  rw [norm_unitBoxLp, one_pow, mul_one] at h1 h2; exact h1.trans h2
/-- Optimal upper frame bound witness: `upperFrameBound 1_{[0, 1)} 1 1 = 1`. -/
theorem upperFrameBound_indicator_Ico_one_one :
    upperFrameBound (Set.indicator (Set.Ico (0 : ℝ) 1) (fun _ ↦ (1 : ℂ))) 1 1 = 1 := by
  rw [upperFrameBound_eq_upperFrameBoundLp memWienerShiftSpace_indicator_Ico.memLp_two]
  refine le_antisymm (upperFrameBoundLp_le_of_isHilbertFrame isHilbertFrame_indicator_Ico_one_one)
    ?_
  have hfr := (isGaborFrame_iff.mp isGaborFrame_indicator_Ico_one_one).2
  obtain ⟨_, B₀, hframe⟩ := isGaborFrameLp_iff.mp hfr; rw [upperFrameBoundLp_of_isGaborFrameLp hfr]
  refine le_csInf ⟨B₀, fun u ↦ ((InnerProductSpace.isHilbertFrame_iff.mp hframe).2.2 u).2.2⟩
    fun B hB ↦ ?_
  have h1 := hB unitBoxLp; have h2 :=
    ((InnerProductSpace.isHilbertFrame_iff.mp isHilbertFrame_indicator_Ico_one_one).2.2
      unitBoxLp).2.1
  rw [norm_unitBoxLp, one_pow, mul_one] at h1 h2; exact h2.trans h1
/-- Canonical dual window witness: `1_{[0, 1)}` at `(1, 1)` is self-dual. -/
theorem canonicalDualWindowLp_indicator_Ico_one_one
    (hf : IsGaborFrameLp (memWienerShiftSpace_indicator_Ico.memLp_two.toLp
      (Set.indicator (Set.Ico (0 : ℝ) 1) (fun _ ↦ (1 : ℂ)))) 1 1) :
    canonicalDualWindowLp hf = memWienerShiftSpace_indicator_Ico.memLp_two.toLp
        (Set.indicator (Set.Ico (0 : ℝ) 1) (fun _ ↦ (1 : ℂ))) := by
  change IsGaborFrameLp unitIndicatorLp 1 1 at hf
  change canonicalDualWindowLp hf = unitIndicatorLp
  have hS : gaborFrameCLM hf unitIndicatorLp = unitIndicatorLp := by
    have horth : ∀ km : ℤ × ℤ, ⟪gaborSystemLp unitIndicatorLp 1 1 km, unitIndicatorLp⟫_ℂ =
        if km = (0, 0) then 1 else 0 := fun km ↦ by
      have h0 : unitIndicatorLp = gaborSystemLp unitIndicatorLp 1 1 (0, 0) := by
        simp [gaborSystemLp_apply]
      nth_rw 2 [h0]
      exact (orthonormal_iff_ite.mp orthonormal_indicator_Ico_one_one) km (0, 0)
    have hs := hasSum_gaborFrameCLM hf unitIndicatorLp
    rw [show (fun km : ℤ × ℤ ↦ ⟪gaborSystemLp unitIndicatorLp 1 1 km, unitIndicatorLp⟫_ℂ •
        gaborSystemLp unitIndicatorLp 1 1 km) =
        fun km ↦ if km = (0, 0) then unitIndicatorLp else 0 from funext fun km ↦ by
      rw [horth km]; split_ifs with h
      · subst h; simp [gaborSystemLp_apply]
      · simp] at hs
    exact hs.unique (hasSum_ite_eq (0, 0) unitIndicatorLp)
  rw [canonicalDualWindowLp_def]; apply (gaborFrameEquiv hf).injective
  rw [ContinuousLinearEquiv.apply_symm_apply, gaborFrameEquiv_apply, hS]
/-- Non-frame guarded optimal lower bound witness: `lowerFrameBound 1_{[0, 1)} 2 1 = 0`. -/
theorem lowerFrameBound_indicator_Ico_two_one :
    lowerFrameBound (Set.indicator (Set.Ico (0 : ℝ) 1) (fun _ ↦ (1 : ℂ))) 2 1 = 0 :=
  lowerFrameBound_of_not_isGaborFrame not_isGaborFrame_indicator_Ico_two_one
/-- Non-frame guarded optimal upper bound witness: `upperFrameBound 1_{[0, 1)} 2 1 = 0`. -/
theorem upperFrameBound_indicator_Ico_two_one :
    upperFrameBound (Set.indicator (Set.Ico (0 : ℝ) 1) (fun _ ↦ (1 : ℂ))) 2 1 = 0 :=
  upperFrameBound_of_not_isGaborFrame not_isGaborFrame_indicator_Ico_two_one
/-- Non-tight step window `1_{[0, 1/2)} + 2 • 1_{[1/2, 1)}`. -/
def stepWindow (x : ℝ) : ℂ :=
  if x ∈ Set.Ico (0 : ℝ) (1 / 2) then 1 else if x ∈ Set.Ico (1 / 2 : ℝ) 1 then 2 else 0
private lemma notMem_Ico_zero_one_of_add {x : ℝ} {k : ℤ} (hx : x ∈ Set.Ico (0 : ℝ) 1) (hk : k ≠ 0) :
    x + (k : ℝ) ∉ Set.Ico (0 : ℝ) 1 := fun ⟨h1, h2⟩ ↦ by
  have : (-1 : ℤ) < k := by exact_mod_cast (show (-1 : ℝ) < (k : ℝ) by linarith [hx.2])
  have : k < 1 := by exact_mod_cast (show (k : ℝ) < 1 by linarith [hx.1])
  omega
private lemma stepWindow_eq_zero_of_notMem {x : ℝ} (hx : x ∉ Set.Ico (0 : ℝ) 1) :
    stepWindow x = 0 := by
  have h1 : x ∉ Set.Ico (0 : ℝ) (1 / 2) := fun hm ↦ hx ⟨hm.1, hm.2.trans (by norm_num)⟩
  have h2 : x ∉ Set.Ico (1 / 2 : ℝ) 1 := fun hm ↦ hx ⟨by linarith [hm.1], hm.2⟩
  simp only [stepWindow, h1, h2, ↓reduceIte]
private lemma memWienerShiftSpace_stepWindow : MemWienerShiftSpace stepWindow := by
  have hmeas : Measurable stepWindow := Measurable.ite measurableSet_Ico measurable_const
    (Measurable.ite measurableSet_Ico measurable_const measurable_const)
  refine memWienerShiftSpace_iff.mpr ⟨hmeas.aestronglyMeasurable, fun k ↦ if k = 0 then 2 else 0,
    fun k ↦ by dsimp only; split_ifs <;> norm_num,
    summable_of_ne_finset_zero (s := {0}) fun k hk ↦ by simp_all, fun k x hx ↦ ?_⟩
  by_cases hk : k = 0
  · subst hk; simp only [↓reduceIte, stepWindow]; split_ifs <;> norm_num
  · simp only [hk, ↓reduceIte, stepWindow_eq_zero_of_notMem (notMem_Ico_zero_one_of_add hx hk),
      norm_zero, le_refl]
private lemma zakTransformScaled_stepWindow {t : ℝ} (ht : t ∈ Set.Ico (0 : ℝ) 1) (ω : ℝ) :
    zakTransformScaled 1 stepWindow t ω = stepWindow t := by
  rw [zakTransformScaled_def]
  have hterm : ∀ k : ℤ, stepWindow (t - (1 : ℝ) * k) *
      Complex.exp (2 * Real.pi * Complex.I * (1 : ℝ) * k * ω) =
      if k = 0 then stepWindow t else 0 := fun k ↦ by
    by_cases hk : k = 0
    · subst hk; simp
    · have hnot : t - (k : ℝ) ∉ Set.Ico (0 : ℝ) 1 := by
        simpa [sub_eq_add_neg] using notMem_Ico_zero_one_of_add ht (neg_ne_zero.mpr hk)
      simp only [hk, ↓reduceIte, one_mul, stepWindow_eq_zero_of_notMem hnot, zero_mul]
  simp_rw [hterm, tsum_ite_eq]
private lemma rectMeasure_one_Ico_pos {a b : ℝ} (ha : 0 ≤ a) (hab : a < b) (hb : b ≤ 1) :
    0 < rectMeasure 1 (Set.Ico a b ×ˢ Set.Ico (0 : ℝ) 1) := by
  rw [rectMeasure_def, inv_one, Measure.prod_prod, Measure.restrict_apply measurableSet_Ico,
    Measure.restrict_apply measurableSet_Ico, Set.inter_eq_left.mpr (Ico_subset_Ico ha hb),
    Set.inter_self, Real.volume_Ico, Real.volume_Ico, sub_zero, ENNReal.ofReal_one, mul_one,
    ENNReal.ofReal_pos]; exact sub_pos.mpr hab
private lemma frameBounds_stepWindow :
    lowerFrameBound stepWindow 1 1 = 1 ∧ upperFrameBound stepWindow 1 1 = 4 := by
  have hg := memWienerShiftSpace_stepWindow; let hmem := hg.memLp_top_zakTransformScaled zero_lt_one
  let Z_g := hmem.toLp (fun p : ℝ × ℝ ↦ (Real.sqrt 1 : ℂ) * zakTransformScaled 1 stepWindow p.1 p.2)
  have hZ : (Z_g : ℝ × ℝ → ℂ) =ᵐ[rectMeasure 1]
      zakTransformScaledLp 1 zero_lt_one (hg.memLp_two.toLp stepWindow) :=
    hmem.coeFn_toLp.trans (coeFn_zakTransformScaledLp_toLp zero_lt_one hg).symm
  have hrect : ∀ᵐ p ∂(rectMeasure 1), p ∈ Set.Ico (0 : ℝ) 1 ×ˢ Set.Ico (0 : ℝ) 1 := by
    rw [rectMeasure_def, inv_one, Measure.prod_restrict]
    exact ae_restrict_mem (measurableSet_Ico.prod measurableSet_Ico)
  have hZ_val : ∀ᵐ p ∂(rectMeasure 1), (Z_g : ℝ × ℝ → ℂ) p = stepWindow p.1 := by
    filter_upwards [hmem.coeFn_toLp, hrect] with p hp hm
    rw [hp, zakTransformScaled_stepWindow hm.1, Real.sqrt_one, Complex.ofReal_one, one_mul]
  have h1 : ∀ (x : ℝ), x ∈ Set.Ico (0 : ℝ) (1 / 2) → stepWindow x = 1 := fun x hx ↦ by
    simp only [stepWindow, hx, ↓reduceIte]
  have h2 : ∀ (x : ℝ), x ∈ Set.Ico (1 / 2 : ℝ) 1 → stepWindow x = 2 := fun x hx ↦ by
    have hnot : x ∉ Set.Ico (0 : ℝ) (1 / 2) := fun h ↦ by linarith [h.2, hx.1]
    simp only [stepWindow, hnot, ↓reduceIte, hx]
  have hbounds : ∀ᵐ p ∂(rectMeasure 1), 1 ≤ ‖(Z_g : ℝ × ℝ → ℂ) p‖ ∧ ‖(Z_g : ℝ × ℝ → ℂ) p‖ ≤ 2 := by
    filter_upwards [hZ_val, hrect] with p hp hm; rw [hp]
    by_cases hp1 : p.1 < 1 / 2
    · rw [h1 p.1 ⟨hm.1.1, hp1⟩]; norm_num
    · rw [h2 p.1 ⟨not_lt.mp hp1, hm.1.2⟩]; norm_num
  have hlow : ∀ ε > 0, 0 < rectMeasure 1 {p | ‖(Z_g : ℝ × ℝ → ℂ) p‖ < 1 + ε} := fun ε hε ↦
    (rectMeasure_one_Ico_pos (a := 0) (b := 1 / 2) le_rfl (by norm_num) (by norm_num)).trans_le
      (measure_mono_ae (hZ_val.mono fun p hp hm ↦ by
        change ‖(Z_g : ℝ × ℝ → ℂ) p‖ < 1 + ε; rw [hp, h1 p.1 hm.1, norm_one]; linarith))
  have hup : ∀ ε > 0, 0 < rectMeasure 1 {p | 2 - ε < ‖(Z_g : ℝ × ℝ → ℂ) p‖} := fun ε hε ↦
    (rectMeasure_one_Ico_pos (a := 1 / 2) (b := 1) (by norm_num) (by norm_num) le_rfl).trans_le
      (measure_mono_ae (hZ_val.mono fun p hp hm ↦ by
        change 2 - ε < ‖(Z_g : ℝ × ℝ → ℂ) p‖; rw [hp, h2 p.1 hm.1]; norm_num; linarith))
  rw [lowerFrameBound_eq_lowerFrameBoundLp hg.memLp_two,
    upperFrameBound_eq_upperFrameBoundLp hg.memLp_two]
  constructor
  · simpa [inv_one] using lowerFrameBoundLp_critical_eq_of_pos_measure zero_lt_one
      zero_lt_one (by norm_num : (1 : ℝ) ≤ 2) hZ hbounds hlow
  · simpa [inv_one, show (2 : ℝ) ^ 2 = 4 by norm_num] using
      upperFrameBoundLp_critical_eq_of_pos_measure zero_lt_one zero_lt_one
        (by norm_num : (1 : ℝ) ≤ 2) hZ hbounds hup
/-- Non-tight sharpness witness: `lowerFrameBound stepWindow 1 1 = 1`. -/
theorem lowerFrameBound_stepWindow : lowerFrameBound stepWindow 1 1 = 1 := frameBounds_stepWindow.1
/-- Non-tight sharpness witness: `upperFrameBound stepWindow 1 1 = 4`. -/
theorem upperFrameBound_stepWindow : upperFrameBound stepWindow 1 1 = 4 := frameBounds_stepWindow.2
end Gabor
