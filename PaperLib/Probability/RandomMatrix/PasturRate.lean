/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Probability.RandomMatrix.SpectralConcentration
public import TauCeti.Probability.Distributions.Semicircle.ResolventTransform

import TauCeti.Algebra.BigOperators.Finset.Pairs
import TauCeti.Analysis.Matrix.DotProduct
import TauCeti.Analysis.Matrix.L2OpNorm
import TauCeti.Analysis.Matrix.MeasurableSpace
import TauCeti.Analysis.Matrix.Resolvent.LeaveOneOut
import TauCeti.Analysis.Matrix.Resolvent.NormalizedTrace
import TauCeti.Analysis.Matrix.Resolvent.SelfConsistency
import TauCeti.MeasureTheory.Function.L2Space
import TauCeti.Probability.Independence.Integration
import TauCeti.Probability.Moments.QuadraticForm.SecondMoment

/-!
# Herglotz Quadratic Stability and Pastur's Wigner Stieltjes Convergence Rate

Global Herglotz stability for the semicircle quadratic self-consistent equation on the upper
half-plane and Pastur's non-asymptotic $O((n + 1)^{-1/2})$ expected and root-mean-square
Stieltjes-transform convergence rates for normalized Wigner random matrices.

## Main declarations

* `PaperLib.Probability.im_le_im_sub_add_mul_resolventTransform_semicircleReal`,
  `PaperLib.Probability.im_lt_im_sub_add_mul_resolventTransform_semicircleReal`,
  `PaperLib.Probability.sub_add_mul_ne_zero_of_im_pos`,
  `PaperLib.Probability.norm_inv_sub_add_mul_le_of_im_pos`,
  `PaperLib.Probability.norm_sub_resolventTransform_semicircleReal_le_fixedPoint`.
* `PaperLib.Probability`:
  `norm_integral_resolventTransform_wignerMatrix_sub_semicircleReal_le`,
  `sqrt_integral_norm_resolventTransform_wignerMatrix_sub_semicircleReal_sq_le`,
  `integral_norm_resolventTransform_wignerMatrix_sub_semicircleReal_sq_le`.
-/

public section

noncomputable section

open Filter Function MeasureTheory ProbabilityTheory Matrix TauCeti TauCeti.Probability
open scoped ComplexConjugate ENNReal InnerProductSpace NNReal Topology

namespace PaperLib.Probability

/-! ### Global Herglotz stability of the semicircle quadratic equation -/

section HerglotzStability

variable {a : ℝ} {v : ℝ≥0} {z w : ℂ}

/-- For `0 < z.im` and `0 ≤ w.im`, `z - a + v * (w + resolventTransform (semicircleReal a v) z)`
has imaginary part at least `z.im`. -/
theorem im_le_im_sub_add_mul_resolventTransform_semicircleReal (hz : 0 < z.im) (hw : 0 ≤ w.im) :
    z.im ≤ (z - a + (v : ℂ) * (w + resolventTransform (semicircleReal a v) z)).im := by
  have hm := im_resolventTransform_pos (μ := semicircleReal a v) (IsProbabilityMeasure.ne_zero _) hz
  simp only [Complex.add_im, Complex.sub_im, Complex.ofReal_im, sub_zero, Complex.im_ofReal_mul]
  nlinarith [v.coe_nonneg]

/-- For `0 < v`, `0 < z.im`, and `0 ≤ w.im`, the imaginary part of
`z - a + v * (w + resolventTransform (semicircleReal a v) z)` strictly exceeds `z.im`. -/
theorem im_lt_im_sub_add_mul_resolventTransform_semicircleReal (hz : 0 < z.im) (hw : 0 ≤ w.im)
    (hv : 0 < v) :
    z.im < (z - a + (v : ℂ) * (w + resolventTransform (semicircleReal a v) z)).im := by
  have hm := im_resolventTransform_pos (μ := semicircleReal a v) (IsProbabilityMeasure.ne_zero _) hz
  simp only [Complex.add_im, Complex.sub_im, Complex.ofReal_im, sub_zero, Complex.im_ofReal_mul]
  nlinarith [NNReal.coe_pos.2 hv]

/-- For `0 < z.im` and `0 ≤ w.im`, the Pastur denominator `z - a + v * w` is nonzero. -/
theorem sub_add_mul_ne_zero_of_im_pos (hz : 0 < z.im) (hw : 0 ≤ w.im) :
    z - a + (v : ℂ) * w ≠ 0 := fun h0 ↦ by
  have him : 0 < (z - a + (v : ℂ) * w).im := by
    simp only [Complex.add_im, Complex.sub_im, Complex.ofReal_im, sub_zero, Complex.im_ofReal_mul]
    nlinarith [v.coe_nonneg]
  simp [h0] at him

/-- For `0 < z.im` and `0 ≤ w.im`, `‖(z - a + v * w)⁻¹‖ ≤ z.im⁻¹`. -/
theorem norm_inv_sub_add_mul_le_of_im_pos (hz : 0 < z.im) (hw : 0 ≤ w.im) :
    ‖(z - a + (v : ℂ) * w)⁻¹‖ ≤ z.im⁻¹ := by
  rw [norm_inv]; refine inv_anti₀ hz ?_
  have him : z.im ≤ (z - a + (v : ℂ) * w).im := by
    simp only [Complex.add_im, Complex.sub_im, Complex.ofReal_im, sub_zero, Complex.im_ofReal_mul]
    nlinarith [v.coe_nonneg]
  exact him.trans ((le_abs_self _).trans (Complex.abs_im_le_norm _))

/-- **Pastur fixed-point residual bound.** For `0 < z.im`, `0 ≤ w.im`, and `‖w‖ ≤ z.im⁻¹`,
`‖w - resolventTransform (semicircleReal a v) z‖` is at most
`(‖z - a‖ + v / z.im) / z.im * ‖w + (z - a + v * w)⁻¹‖`. -/
theorem norm_sub_resolventTransform_semicircleReal_le_fixedPoint (hz : 0 < z.im) (hw : 0 ≤ w.im)
    (hw_norm : ‖w‖ ≤ z.im⁻¹) :
    ‖w - resolventTransform (semicircleReal a v) z‖ ≤
      (‖z - a‖ + (v : ℝ) / z.im) / z.im * ‖w + (z - a + (v : ℂ) * w)⁻¹‖ := by
  have hfac : (v : ℂ) * w ^ 2 + (z - a) * w + 1 =
      (z - a + (v : ℂ) * w) * (w + (z - a + (v : ℂ) * w)⁻¹) := by
    linear_combination -(mul_inv_cancel₀ (sub_add_mul_ne_zero_of_im_pos (a := a) (v := v) hz hw))
  have hnorm_le : ‖z - a + (v : ℂ) * w‖ ≤ ‖z - a‖ + (v : ℝ) / z.im :=
    (norm_add_le _ _).trans (add_le_add_right (by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg v.coe_nonneg, div_eq_mul_inv]
      exact mul_le_mul_of_nonneg_left hw_norm v.coe_nonneg) _)
  refine (TauCeti.Probability.norm_sub_resolventTransform_semicircleReal_le hz hw).trans ?_
  rw [← sq, hfac, norm_mul, mul_div_right_comm]
  exact mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hnorm_le hz.le) (norm_nonneg _)

end HerglotzStability

/-! ### Non-asymptotic Pastur–semicircle Stieltjes convergence rate -/

section PasturRateHelpers

private lemma integral_norm_le_sqrt_integral_norm_sq {Ω E : Type*} [MeasurableSpace Ω]
    [NormedAddCommGroup E] {P : Measure Ω} [IsProbabilityMeasure P] {f : Ω → E}
    (hf : MemLp f 2 P) : ∫ ω, ‖f ω‖ ∂P ≤ Real.sqrt (∫ ω, ‖f ω‖ ^ 2 ∂P) := by
  have hvar := variance_nonneg (fun ω ↦ ‖f ω‖) P; rw [variance_eq_sub hf.norm] at hvar
  exact Real.le_sqrt_of_sq_le (by simpa only [Pi.pow_apply, sub_nonneg] using hvar)

private lemma sqrt_integral_norm_add_sq_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {f : Ω → ℂ} (hf : MemLp f 2 P) (c : ℂ) :
    Real.sqrt (∫ ω, ‖f ω + c‖ ^ 2 ∂P) ≤ Real.sqrt (∫ ω, ‖f ω‖ ^ 2 ∂P) + ‖c‖ := by
  set s := Real.sqrt (∫ ω, ‖f ω‖ ^ 2 ∂P)
  have hs_nonneg : 0 ≤ s := Real.sqrt_nonneg _
  have h1 : Integrable (fun ω ↦ ‖f ω‖) P := (hf.integrable one_le_two).norm
  have h2 : Integrable (fun ω ↦ ‖f ω‖ ^ 2) P :=
    (memLp_two_iff_integrable_sq_norm hf.aestronglyMeasurable).1 hf
  have hsum_int : Integrable (fun ω ↦ ‖f ω + c‖ ^ 2) P :=
    (memLp_two_iff_integrable_sq_norm (hf.add (memLp_const c)).aestronglyMeasurable).1
      (hf.add (memLp_const c))
  have h12 : Integrable (fun ω ↦ ‖f ω‖ ^ 2 + 2 * ‖c‖ * ‖f ω‖) P := h2.add (h1.const_mul (2 * ‖c‖))
  have hmaj : Integrable (fun ω ↦ (‖f ω‖ ^ 2 + 2 * ‖c‖ * ‖f ω‖) + ‖c‖ ^ 2) P :=
    h12.add (integrable_const (‖c‖ ^ 2))
  refine Real.sqrt_le_iff.2 ⟨by positivity, (integral_mono hsum_int hmaj fun ω ↦ ?_).trans ?_⟩
  · dsimp only; linarith [pow_le_pow_left₀ (norm_nonneg _) (norm_add_le (f ω) c) 2]
  · rw [integral_add (f := fun ω ↦ ‖f ω‖ ^ 2 + 2 * ‖c‖ * ‖f ω‖) h12 (integrable_const (‖c‖ ^ 2)),
      integral_add (f := fun ω ↦ ‖f ω‖ ^ 2) h2 (h1.const_mul (2 * ‖c‖)),
      integral_const_mul, integral_const, probReal_univ, one_smul]
    have hcs := integral_norm_le_sqrt_integral_norm_sq hf
    have hs_sq : s ^ 2 = ∫ ω, ‖f ω‖ ^ 2 ∂P := Real.sq_sqrt (integral_nonneg fun _ ↦ sq_nonneg _)
    nlinarith [norm_nonneg c]

private def wignerMinorFinset (n : ℕ) (i : Fin (n + 1)) : Finset (StrictUpper ⊕ ℕ) :=
  (((Finset.range (n + 1) ×ˢ Finset.range (n + 1)).subtype fun ij ↦ ij.1 < ij.2).filter
    fun ij ↦ ij.val.1 ≠ i.val ∧ ij.val.2 ≠ i.val).disjSum ((Finset.range (n + 1)).erase i.val)

private lemma inl_mem_wignerMinorFinset_iff {n : ℕ} {i : Fin (n + 1)} {ij : StrictUpper} :
    Sum.inl ij ∈ wignerMinorFinset n i ↔
      ij.val.2 < n + 1 ∧ ij.val.1 ≠ i.val ∧ ij.val.2 ≠ i.val := by
  simp only [wignerMinorFinset, Finset.inl_mem_disjSum, Finset.mem_filter, Finset.mem_subtype,
    Finset.mem_product, Finset.mem_range]
  exact ⟨fun ⟨⟨_, h2⟩, hne⟩ ↦ ⟨h2, hne⟩, fun ⟨h2, hne⟩ ↦ ⟨⟨ij.property.trans h2, h2⟩, hne⟩⟩

private lemma inr_mem_wignerMinorFinset_iff {n : ℕ} {i : Fin (n + 1)} {a : ℕ} :
    Sum.inr a ∈ wignerMinorFinset n i ↔ a ≠ i.val ∧ a < n + 1 := by simp [wignerMinorFinset]

private def wignerOffDiagIndex {n : ℕ} (i : Fin (n + 1)) (k : {k : Fin (n + 1) // k ≠ i}) :
    StrictUpper :=
  if h : k.val.val < i.val then ⟨(k.val.val, i.val), h⟩
  else ⟨(i.val, k.val.val), lt_of_le_of_ne (not_lt.1 h) (Fin.val_ne_of_ne k.property).symm⟩

private lemma wignerOffDiagIndex_incident {n : ℕ} (i : Fin (n + 1))
    (k : {k : Fin (n + 1) // k ≠ i}) :
    (wignerOffDiagIndex i k).val = (k.val.val, i.val) ∨
      (wignerOffDiagIndex i k).val = (i.val, k.val.val) := by
  dsimp only [wignerOffDiagIndex]; split_ifs <;> [exact .inl rfl; exact .inr rfl]

private lemma wignerOffDiagIndex_injective {n : ℕ} (i : Fin (n + 1)) :
    Function.Injective (wignerOffDiagIndex i) := by
  intro k₁ k₂ heq; apply Subtype.ext; apply Fin.ext; have hval := congrArg Subtype.val heq
  rcases wignerOffDiagIndex_incident i k₁ with h1 | h1 <;>
    rcases wignerOffDiagIndex_incident i k₂ with h2 | h2 <;> rw [h1, h2, Prod.mk.injEq] at hval
  · exact hval.1
  · exact absurd hval.1 (Fin.val_ne_of_ne k₁.property)
  · exact absurd hval.2 (Fin.val_ne_of_ne k₁.property)
  · exact hval.2

private def wignerLeaveOutBlock (n : ℕ) (i : Fin (n + 1)) :
    Unit ⊕ {k : Fin (n + 1) // k ≠ i} → Finset (StrictUpper ⊕ ℕ)
  | .inl _ => wignerMinorFinset n i | .inr k => {Sum.inl (wignerOffDiagIndex i k)}

private lemma pairwise_disjoint_wignerLeaveOutBlock (n : ℕ) (i : Fin (n + 1)) :
    Pairwise (Disjoint on wignerLeaveOutBlock n i) := by
  rintro (u₁ | k₁) (u₂ | k₂) hne
  · exact absurd (congrArg Sum.inl (Subsingleton.elim u₁ u₂)) hne
  · rw [Function.onFun, wignerLeaveOutBlock, wignerLeaveOutBlock, Finset.disjoint_singleton_right,
      inl_mem_wignerMinorFinset_iff]
    rcases wignerOffDiagIndex_incident i k₂ with h | h <;> rw [h] <;> simp
  · rw [Function.onFun, wignerLeaveOutBlock, wignerLeaveOutBlock, Finset.disjoint_singleton_left,
      inl_mem_wignerMinorFinset_iff]
    rcases wignerOffDiagIndex_incident i k₁ with h | h <;> rw [h] <;> simp
  · rw [Function.onFun, wignerLeaveOutBlock, wignerLeaveOutBlock, Finset.disjoint_singleton]
    exact fun h ↦ hne (congrArg Sum.inr (wignerOffDiagIndex_injective i (Sum.inl.inj h)))

private def minorOfBlock {n : ℕ} (i : Fin (n + 1)) (u : wignerMinorFinset n i → ℂ) :
    Matrix {k : Fin (n + 1) // k ≠ i} {k : Fin (n + 1) // k ≠ i} ℂ :=
  Matrix.of fun a b ↦ (Real.sqrt (n + 1 : ℕ) : ℂ)⁻¹ *
    if h : a.val.val < b.val.val then
      u ⟨Sum.inl ⟨(a.val.val, b.val.val), h⟩,
        inl_mem_wignerMinorFinset_iff.2
          ⟨b.val.isLt, Fin.val_ne_of_ne a.property, Fin.val_ne_of_ne b.property⟩⟩
    else if h' : b.val.val < a.val.val then
      star (u ⟨Sum.inl ⟨(b.val.val, a.val.val), h'⟩,
        inl_mem_wignerMinorFinset_iff.2
          ⟨a.val.isLt, Fin.val_ne_of_ne b.property, Fin.val_ne_of_ne a.property⟩⟩)
    else ((u ⟨Sum.inr a.val.val,
        inr_mem_wignerMinorFinset_iff.2 ⟨Fin.val_ne_of_ne a.property, a.val.isLt⟩⟩).re : ℂ)

private lemma measurable_minorOfBlock {n : ℕ} (i : Fin (n + 1)) : Measurable (minorOfBlock i) := by
  refine Measurable.of_eval_matrix _ fun a b ↦ ?_; dsimp only [minorOfBlock, of_apply]
  rcases lt_trichotomy a.val.val b.val.val with h | h | h
  · simp only [dite_eq_left h]; exact measurable_const.mul (measurable_pi_apply _)
  · simp only [h, lt_irrefl, ↓reduceDIte]; exact measurable_const.mul <|
      Complex.measurable_ofReal.comp (Complex.continuous_re.measurable.comp (measurable_pi_apply _))
  · simp only [dite_eq_right h.not_gt, dite_eq_left h]
    exact measurable_const.mul (continuous_star.measurable.comp (measurable_pi_apply _))

private lemma minorOfBlock_eq_submatrix {Ω : Type*} (ξ : StrictUpper → Ω → ℂ) (η : ℕ → Ω → ℝ)
    (n : ℕ) (i : Fin (n + 1)) (ω : Ω) :
    minorOfBlock i (fun u ↦ Sum.elim ξ (fun m ω' ↦ (η m ω' : ℂ)) u.val ω) =
      ((wignerMatrix ξ η (n + 1) ω).submatrix (↑) (↑) :
        Matrix {k : Fin (n + 1) // k ≠ i} {k : Fin (n + 1) // k ≠ i} ℂ) := by
  ext a b; rw [minorOfBlock, of_apply, submatrix_apply]
  rcases lt_trichotomy a.val.val b.val.val with h | h | h
  · simp [dite_eq_left h, wignerMatrix_apply_of_lt _ _ _ h]
  · simp [Fin.ext h, wignerMatrix_apply_self]
  · simp [dite_eq_right h.not_gt, dite_eq_left h, wignerMatrix_apply_of_gt _ _ _ h]

private def colEntryOfSingleton {n : ℕ} (i : Fin (n + 1)) (k : {k : Fin (n + 1) // k ≠ i})
    (u : ({Sum.inl (wignerOffDiagIndex i k)} : Finset (StrictUpper ⊕ ℕ)) → ℂ) : ℂ :=
  (Real.sqrt (n + 1 : ℕ) : ℂ)⁻¹ *
    if k.val.val < i.val then u ⟨Sum.inl (wignerOffDiagIndex i k), Finset.mem_singleton_self _⟩
    else star (u ⟨Sum.inl (wignerOffDiagIndex i k), Finset.mem_singleton_self _⟩)

private lemma colEntryOfSingleton_def {n : ℕ} (i : Fin (n + 1)) (k : {k : Fin (n + 1) // k ≠ i}) :
    colEntryOfSingleton i k = fun u ↦ (Real.sqrt (n + 1 : ℕ) : ℂ)⁻¹ *
      if k.val.val < i.val then u ⟨Sum.inl (wignerOffDiagIndex i k), Finset.mem_singleton_self _⟩
      else star (u ⟨Sum.inl (wignerOffDiagIndex i k), Finset.mem_singleton_self _⟩) := rfl

private lemma measurable_colEntryOfSingleton {n : ℕ} (i : Fin (n + 1))
    (k : {k : Fin (n + 1) // k ≠ i}) : Measurable (colEntryOfSingleton i k) := by
  rw [colEntryOfSingleton_def]; by_cases h : k.val.val < i.val
  · simp only [ite_eq_left h]; exact measurable_const.mul (measurable_pi_apply _)
  · simp only [ite_eq_right h]
    exact measurable_const.mul (continuous_star.measurable.comp (measurable_pi_apply _))

private lemma colEntryOfSingleton_eq_wignerMatrix {Ω : Type*} (ξ : StrictUpper → Ω → ℂ)
    (η : ℕ → Ω → ℝ) (n : ℕ) (i : Fin (n + 1)) (k : {k : Fin (n + 1) // k ≠ i}) (ω : Ω) :
    colEntryOfSingleton i k (fun u ↦ Sum.elim ξ (fun m ω' ↦ (η m ω' : ℂ)) u.val ω) =
      wignerMatrix ξ η (n + 1) ω k.val i := by
  dsimp only [colEntryOfSingleton]; by_cases h : k.val.val < i.val
  · rw [ite_eq_left h, wignerMatrix_apply_of_lt _ _ _ h]; simp [wignerOffDiagIndex, h]
  · have hgt : i.val < k.val.val := lt_of_le_of_ne (not_lt.1 h) (Fin.val_ne_of_ne k.property).symm
    rw [ite_eq_right h, wignerMatrix_apply_of_gt _ _ _ hgt]; simp [wignerOffDiagIndex, h]

private lemma indep_minor_and_col_wignerMatrix {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {ξ : StrictUpper → Ω → ℂ} {η : ℕ → Ω → ℝ}
    (hξ : ∀ ij, AEMeasurable (ξ ij) P) (hη : ∀ m, AEMeasurable (η m) P)
    (hindep : iIndepFun (fun k : StrictUpper ⊕ ℕ ↦ Sum.elim ξ (fun m ω ↦ (η m ω : ℂ)) k) P)
    (n : ℕ) (i : Fin (n + 1)) :
    IndepFun (fun ω ↦ ((wignerMatrix ξ η (n + 1) ω).submatrix (↑) (↑) :
        Matrix {k : Fin (n + 1) // k ≠ i} {k : Fin (n + 1) // k ≠ i} ℂ))
      (fun ω (k : {k : Fin (n + 1) // k ≠ i}) ↦ wignerMatrix ξ η (n + 1) ω k.val i) P ∧
    iIndepFun (fun (k : {k : Fin (n + 1) // k ≠ i}) ω ↦ wignerMatrix ξ η (n + 1) ω k.val i) P := by
  classical
  have hZ := aemeasurable_sumElim_ofReal hξ hη
  have hblk := hindep.finsets_comp hZ (wignerLeaveOutBlock n i)
    (pairwise_disjoint_wignerLeaveOutBlock n i)
  refine ⟨?_, ((hblk.precomp Sum.inr_injective).comp (fun k ↦ colEntryOfSingleton i k)
    (fun k ↦ measurable_colEntryOfSingleton i k)).congr fun k ↦
      .of_forall (colEntryOfSingleton_eq_wignerMatrix ξ η n i k)⟩
  have htwo := hblk.indepFun_finset₀ {Sum.inl ()} (Finset.univ.map ⟨Sum.inr, Sum.inr_injective⟩)
    (by simp) (fun _ ↦ iIndepFun.aemeasurable_finset_comp hZ _)
  let φ₁ : ((j : ({Sum.inl ()} : Finset (Unit ⊕ {k : Fin (n + 1) // k ≠ i}))) →
      wignerLeaveOutBlock n i j.val → ℂ) →
      Matrix {k : Fin (n + 1) // k ≠ i} {k : Fin (n + 1) // k ≠ i} ℂ :=
    fun g ↦ minorOfBlock i (g ⟨Sum.inl (), Finset.mem_singleton_self _⟩)
  let φ₂ : ((j : (Finset.univ.map ⟨Sum.inr, Sum.inr_injective⟩ :
      Finset (Unit ⊕ {k : Fin (n + 1) // k ≠ i}))) → wignerLeaveOutBlock n i j.val → ℂ) →
      ({k : Fin (n + 1) // k ≠ i} → ℂ) :=
    fun g k ↦ colEntryOfSingleton i k (g ⟨Sum.inr k, Finset.mem_map.2 ⟨k, Finset.mem_univ k, rfl⟩⟩)
  exact (htwo.comp (φ := φ₁) (ψ := φ₂) ((measurable_minorOfBlock i).comp (measurable_pi_apply _))
    (measurable_pi_iff.2 fun k ↦
      (measurable_colEntryOfSingleton i k).comp (measurable_pi_apply _))).congr
    (.of_forall fun ω : Ω ↦ minorOfBlock_eq_submatrix ξ η n i ω)
    (.of_forall fun ω : Ω ↦ funext fun k ↦ colEntryOfSingleton_eq_wignerMatrix ξ η n i k ω)

private lemma wigner_col_moments {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {v : ℝ≥0} {M4 : ℝ}
    {ξ : StrictUpper → Ω → ℂ} {η : ℕ → Ω → ℝ} (hξ_mem : ∀ ij, MemLp (ξ ij) 4 P)
    (hξ_mean : ∀ ij, ∫ ω, ξ ij ω ∂P = 0) (hξ_var : ∀ ij, ∫ ω, ‖ξ ij ω‖ ^ 2 ∂P = v)
    (hξ_m4 : ∀ ij, ∫ ω, ‖ξ ij ω‖ ^ 4 ∂P ≤ M4) (n : ℕ) (i : Fin (n + 1))
    (k : {k : Fin (n + 1) // k ≠ i}) :
    MemLp (fun ω ↦ wignerMatrix ξ η (n + 1) ω k.val i) 4 P ∧
      (∫ ω, wignerMatrix ξ η (n + 1) ω k.val i ∂P = 0) ∧
      (∫ ω, ‖wignerMatrix ξ η (n + 1) ω k.val i‖ ^ 2 ∂P = (v : ℝ) / (n + 1 : ℝ)) ∧
      (∫ ω, ‖wignerMatrix ξ η (n + 1) ω k.val i‖ ^ 4 ∂P ≤ M4 / (n + 1 : ℝ) ^ 2) := by
  have hn_sq : ‖(Real.sqrt (n + 1 : ℕ) : ℂ)⁻¹‖ ^ 2 = (n + 1 : ℝ)⁻¹ := by
    rw [norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _),
      inv_pow, Real.sq_sqrt (by positivity), Nat.cast_add, Nat.cast_one]
  have hn_pow4 : ‖(Real.sqrt (n + 1 : ℕ) : ℂ)⁻¹‖ ^ 4 = ((n + 1 : ℝ) ^ 2)⁻¹ := by
    rw [show (4 : ℕ) = 2 * 2 from rfl, pow_mul, hn_sq, inv_pow]
  by_cases h : k.val.val < i.val
  · simp only [wignerMatrix_apply_of_lt _ _ _ h]
    refine ⟨(hξ_mem _).const_mul _, by rw [integral_const_mul, hξ_mean, mul_zero],
      by simp_rw [norm_mul, mul_pow, hn_sq, integral_const_mul, hξ_var, div_eq_inv_mul], ?_⟩
    simp_rw [norm_mul, mul_pow, hn_pow4, integral_const_mul, div_eq_inv_mul]
    exact mul_le_mul_of_nonneg_left (hξ_m4 _) (by positivity)
  · have hgt : i.val < k.val.val := lt_of_le_of_ne (not_lt.1 h) (Fin.val_ne_of_ne k.property).symm
    simp only [wignerMatrix_apply_of_gt _ _ _ hgt]
    refine ⟨(hξ_mem _).star.const_mul _,
      by simp_rw [RCLike.star_def, integral_const_mul, integral_conj, hξ_mean, map_zero, mul_zero],
      by simp_rw [norm_mul, norm_star, mul_pow, hn_sq, integral_const_mul, hξ_var, div_eq_inv_mul],
      ?_⟩
    simp_rw [norm_mul, norm_star, mul_pow, hn_pow4, integral_const_mul, div_eq_inv_mul]
    exact mul_le_mul_of_nonneg_left (hξ_m4 _) (by positivity)

private lemma norm_diag_resolvent_wigner_add_inv_le
    {ι : Type*} [Fintype ι] [DecidableEq ι] {A : Matrix ι ι ℂ} (hA : A.IsHermitian)
    (i : ι) {z mbar : ℂ} {v : ℝ≥0} {N : ℝ} (hz : 0 < z.im) (hN_pos : 0 < N)
    (hw_ne : z + (v : ℂ) * mbar ≠ 0) (hw_inv_le : ‖(z + (v : ℂ) * mbar)⁻¹‖ ≤ z.im⁻¹) :
    let A_minor : Matrix {k : ι // k ≠ i} {k : ι // k ≠ i} ℂ := A.submatrix (↑) (↑)
    let a_col : {k : ι // k ≠ i} → ℂ := fun k ↦ A k.val i
    let m : ℂ := (N : ℂ)⁻¹ * (A - z • 1)⁻¹.trace
    let Q_diff : ℂ := star a_col ⬝ᵥ ((A_minor - z • 1)⁻¹ *ᵥ a_col) -
      (((v : ℝ) / N : ℝ) : ℂ) * (A_minor - z • 1)⁻¹.trace
    ‖(A - z • 1)⁻¹ i i + (z + (v : ℂ) * mbar)⁻¹‖ ≤
      (z.im ^ 2)⁻¹ * (‖A i i‖ + ‖Q_diff‖ + 3 * (v : ℝ) / (z.im * N) + (v : ℝ) * ‖m - mbar‖) := by
  intro A_minor a_col m Q_diff
  have hdiag_norm : ‖(A - z • 1)⁻¹ i i‖ ≤ z.im⁻¹ := by
    open scoped Matrix.Norms.L2Operator in
    have hb := (Matrix.norm_apply_le_l2_opNorm (A - z • 1)⁻¹ i i).trans
      (hA.l2_opNorm_inv_sub_smul_one_le (by simpa using hz.ne'))
    rwa [RCLike.im_to_complex, abs_of_pos hz] at hb
  set q := star a_col ⬝ᵥ ((A_minor - z • 1)⁻¹ *ᵥ a_col)
  set u := A i i - z - q
  have hloo : (A - z • 1)⁻¹ i i = u⁻¹ := by
    simpa only [u, q, A_minor, a_col, Matrix.minorResolvent_def] using
      hA.inv_sub_smul_one_apply_self_eq (by simpa using hz.ne') i
  have hu_ne : u ≠ 0 := fun hu0 ↦ by
    have him_pos := hA.im_inv_sub_smul_one_apply_self_pos (by simpa using hz) i
    rw [hloo, hu0, _root_.inv_zero] at him_pos; simp at him_pos
  have halg : u⁻¹ + (z + (v : ℂ) * mbar)⁻¹ =
      u⁻¹ * (A i i - (q - (v : ℂ) * mbar)) * (z + (v : ℂ) * mbar)⁻¹ := by
    calc u⁻¹ + (z + (v : ℂ) * mbar)⁻¹
        = u⁻¹ * ((z + (v : ℂ) * mbar) * (z + (v : ℂ) * mbar)⁻¹) +
            (u⁻¹ * u) * (z + (v : ℂ) * mbar)⁻¹ := by
            rw [mul_inv_cancel₀ hw_ne, inv_mul_cancel₀ hu_ne, mul_one, one_mul]
      _ = u⁻¹ * (A i i - (q - (v : ℂ) * mbar)) * (z + (v : ℂ) * mbar)⁻¹ := by dsimp only [u]; ring
  rw [hloo, halg, norm_mul, norm_mul, ← hloo, mul_right_comm]
  have hprod_inv : ‖(A - z • 1)⁻¹ i i‖ * ‖(z + (v : ℂ) * mbar)⁻¹‖ ≤ (z.im ^ 2)⁻¹ := by
    rw [sq, mul_inv]; exact mul_le_mul hdiag_norm hw_inv_le (norm_nonneg _) (by positivity)
  refine (mul_le_mul_of_nonneg_right hprod_inv (norm_nonneg _)).trans
    (mul_le_mul_of_nonneg_left ?_ (by positivity))
  have hsplit : A i i - (q - (v : ℂ) * mbar) =
      A i i - Q_diff - (v : ℂ) * ((N : ℂ)⁻¹ * (A_minor - z • 1)⁻¹.trace - m) -
        (v : ℂ) * (m - mbar) := by dsimp only [Q_diff]; push_cast; ring
  have hv_norm (x : ℂ) : ‖(v : ℂ) * x‖ = (v : ℝ) * ‖x‖ := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg v.coe_nonneg]
  have hE3 : (v : ℝ) * ‖(N : ℂ)⁻¹ * (A_minor - z • 1)⁻¹.trace - m‖ ≤ 3 * (v : ℝ) / (z.im * N) := by
    dsimp only [m]
    rw [← mul_sub, norm_mul, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hN_pos,
      norm_sub_rev]
    have htr := hA.norm_trace_inv_sub_smul_one_sub_trace_minorResolvent_le i hz.ne'
    rw [Matrix.minorResolvent_def, abs_of_pos hz] at htr
    exact (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left htr (by positivity)) v.coe_nonneg).trans_eq (by ring)
  have htri1 := norm_sub_le
    (A i i - Q_diff - (v : ℂ) * ((N : ℂ)⁻¹ * (A_minor - z • 1)⁻¹.trace - m)) ((v : ℂ) * (m - mbar))
  have htri2 := norm_sub_le (A i i - Q_diff) ((v : ℂ) * ((N : ℂ)⁻¹ * (A_minor - z • 1)⁻¹.trace - m))
  have htri3 := norm_sub_le (A i i) Q_diff
  rw [hsplit]; rw [hv_norm] at htri1 htri2; linarith

private lemma measurable_submatrix_ne {ι : Type*} (i : ι) :
    Measurable (fun M : Matrix ι ι ℂ ↦
      (M.submatrix (↑) (↑) : Matrix {k : ι // k ≠ i} {k : ι // k ≠ i} ℂ)) :=
  Measurable.of_eval_matrix _ fun a b ↦ Matrix.measurable_apply (i := a.val) (j := b.val)

private lemma measurable_inv_sub_smul_one {ι : Type*} [Fintype ι] [DecidableEq ι] (z : ℂ) :
    Measurable (fun B : Matrix ι ι ℂ ↦ (B - z • 1)⁻¹) :=
  TauCeti.measurable_matrix_inv.comp <|
    Measurable.of_eval_matrix (fun B : Matrix ι ι ℂ ↦ B - z • 1) fun _ _ ↦ by
      simp only [Matrix.sub_apply]; exact Matrix.measurable_apply.sub measurable_const

private lemma measurable_inv_sub_smul_one_apply {ι : Type*} [Fintype ι] [DecidableEq ι]
    (z : ℂ) (i j : ι) : Measurable (fun B : Matrix ι ι ℂ ↦ (B - z • 1)⁻¹ i j) :=
  Matrix.measurable_apply.comp (measurable_inv_sub_smul_one z)

open scoped Matrix.Norms.L2Operator in
private lemma integrable_and_integral_norm_star_dotProduct_mulVec_sub_trace_le
    {Ω ι : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    [Fintype ι] [DecidableEq ι] {X : ι → Ω → ℂ} {s M4 : ℝ}
    (hindep : iIndepFun X P) (hmem : ∀ i, MemLp (X i) 4 P)
    (hmean : ∀ i, ∫ ω, X i ω ∂P = 0) (hvar : ∀ i, ∫ ω, ‖X i ω‖ ^ 2 ∂P = s)
    (hm4 : ∀ i, ∫ ω, ‖X i ω‖ ^ 4 ∂P ≤ M4) (hM4 : 0 ≤ M4) (B : Matrix ι ι ℂ) :
    let Q := fun ω ↦ star (fun i ↦ X i ω) ⬝ᵥ (B *ᵥ fun i ↦ X i ω) - (s : ℂ) * B.trace
    Integrable Q P ∧ ∫ ω, ‖Q ω‖ ∂P ≤ ‖B‖ * Real.sqrt (2 * M4 * Fintype.card ι) := by
  intro Q
  cases isEmpty_or_nonempty ι
  · have hQ0 : Q = 0 := funext fun ω ↦ by simp [Q, dotProduct, Matrix.trace, Matrix.diag]
    simp [hQ0]
  obtain ⟨i₀⟩ := ‹Nonempty ι›
  have hmem2 (i : ι) : MemLp (X i) 2 P := (hmem i).mono_exponent (by norm_num)
  have hX_aem (i : ι) : AEMeasurable (X i) P := (hmem i).aestronglyMeasurable.aemeasurable
  have hnorm4_int (i : ι) : Integrable (fun ω ↦ ‖X i ω‖ ^ 4) P :=
    (hmem i).integrable_norm_pow (by norm_num)
  have hnorm2_lp2 (i : ι) : MemLp (fun ω ↦ ‖X i ω‖ ^ 2) 2 P :=
    (memLp_two_iff_integrable_sq_norm ((hmem i).aestronglyMeasurable.norm.pow 2)).2 <| by
      simpa only [Pi.pow_apply, Real.norm_of_nonneg (sq_nonneg _), ← pow_mul] using hnorm4_int i
  have hnorm2_int (i : ι) : Integrable (fun ω ↦ ‖X i ω‖ ^ 2) P :=
    (hnorm2_lp2 i).integrable one_le_two
  have hdiag_sq (i : ι) :
      ∫ ω, (‖X i ω‖ ^ 2 - s) ^ 2 ∂P = (∫ ω, ‖X i ω‖ ^ 4 ∂P) - s ^ 2 := by
    have h1 : Integrable (fun ω ↦ ‖X i ω‖ ^ 4 - 2 * s * ‖X i ω‖ ^ 2) P :=
      (hnorm4_int i).sub ((hnorm2_int i).const_mul (2 * s))
    have heq : (fun ω ↦ (‖X i ω‖ ^ 2 - s) ^ 2) =
        fun ω ↦ (‖X i ω‖ ^ 4 - 2 * s * ‖X i ω‖ ^ 2) + s ^ 2 := funext fun ω ↦ by ring
    rw [heq, integral_add h1 (integrable_const _), integral_sub (hnorm4_int i)
      ((hnorm2_int i).const_mul _), integral_const_mul, hvar i, integral_const, probReal_univ,
      one_smul]
    ring
  have hs_sq_le : s ^ 2 ≤ M4 := by
    linarith [integral_nonneg (μ := P) fun ω ↦ sq_nonneg (‖X i₀ ω‖ ^ 2 - s), hdiag_sq i₀, hm4 i₀]
  let Y (p : ι × ι) (ω : Ω) : ℂ := B p.1 p.2 * (star (X p.1 ω) * X p.2 ω)
  let O (ω : Ω) : ℂ := ∑ p ∈ (Finset.univ : Finset ι).offDiag, Y p ω
  let Di (i : ι) (ω : Ω) : ℂ := B i i * ((‖X i ω‖ ^ 2 - s : ℝ) : ℂ)
  let D (ω : Ω) : ℂ := ∑ i : ι, Di i ω
  have hQ_eq (ω : Ω) : Q ω = O ω + D ω := by
    have h := Matrix.star_dotProduct_mulVec_sub_sum_diag_eq B (fun i ↦ X i ω) (fun _ ↦ s)
    have htr : ∑ i : ι, B i i * (s : ℂ) = (s : ℂ) * B.trace := by
      rw [Matrix.trace, Finset.mul_sum]; simp_rw [Matrix.diag_apply, mul_comm (s : ℂ)]
    change ((star fun i ↦ X i ω) ⬝ᵥ B *ᵥ fun i ↦ X i ω) - ∑ i, B i i * (s : ℂ) = O ω + D ω at h
    rwa [htr] at h
  have hY_lp2 (p : ι × ι) : MemLp (Y p) 2 P := by
    have hmeas : AEStronglyMeasurable (Y p) P :=
      ((hmem p.1).aestronglyMeasurable.star.mul (hmem p.2).aestronglyMeasurable).const_mul _
    refine (memLp_two_iff_integrable_sq_norm hmeas).2 ?_
    have hint : Integrable (fun ω ↦ ‖B p.1 p.2‖ ^ 2 * (‖X p.1 ω‖ ^ 2 * ‖X p.2 ω‖ ^ 2)) P :=
      ((hnorm2_lp2 p.1).integrable_mul (hnorm2_lp2 p.2)).const_mul _
    simpa only [Y, norm_mul, norm_star, mul_pow] using hint
  have hDi_lp2 (i : ι) : MemLp (Di i) 2 P :=
    ((hnorm2_lp2 i).sub (memLp_const s)).ofReal.const_mul (B i i)
  have hO_lp2 : MemLp O 2 P := memLp_finsetSum _ fun p _ ↦ hY_lp2 p
  have hD_lp2 : MemLp D 2 P := memLp_finsetSum _ fun i _ ↦ hDi_lp2 i
  have hQ_lp2 : MemLp Q 2 P := (hO_lp2.add hD_lp2).ae_eq (.of_forall fun ω ↦ (hQ_eq ω).symm)
  let _ := LinearOrder.lift' (Fintype.equivFin ι) (Fintype.equivFin ι).injective
  let t : Finset (ι × ι) := Finset.univ.filter fun p ↦ p.1 < p.2
  let u : Finset (ι × ι) := t.map (Equiv.prodComm ι ι).toEmbedding
  have ht_lt (p : ι × ι) (hp : p ∈ t) : p.1 < p.2 := (Finset.mem_filter.mp hp).2
  have hu_lt (p : ι × ι) (hp : p ∈ u) : p.2 < p.1 := by
    obtain ⟨q, hq, rfl⟩ := Finset.mem_map.mp hp; exact ht_lt q hq
  have ht' : ∀ p ∈ t, p.swap ∉ t := fun p hp hswap ↦ (ht_lt p hp).not_gt (ht_lt p.swap hswap)
  have hu' : ∀ p ∈ u, p.swap ∉ u := fun p hp hswap ↦ (hu_lt p hp).not_gt (hu_lt p.swap hswap)
  have hO_split (ω : Ω) : O ω = (∑ p ∈ t, Y p ω) + ∑ p ∈ u, Y p ω := by
    simp only [O, t, u, TauCeti.sum_offDiag_eq_sum_lt_add_swap, Finset.univ_product_univ,
      Finset.sum_add_distrib, Finset.sum_map, Equiv.coe_toEmbedding, Equiv.prodComm_apply]
  have hind_sub := hindep.precomp (Subtype.val_injective (p := (· ∈ (Set.univ : Set ι))))
  have hOt_sq : ∫ ω, ‖∑ p ∈ t, Y p ω‖ ^ 2 ∂P = s ^ 2 * ∑ p ∈ t, ‖B p.1 p.2‖ ^ 2 := by
    have h := hind_sub.integral_norm_sum_mul_star_mul_sq_of_distinct_unordered_pairs
      (fun i ↦ hmem2 i) (fun i ↦ hmean i) B t (fun _ _ ↦ by simp)
      (fun p hp ↦ (ht_lt p hp).ne) ht'
    simpa only [Y, hvar, ← sq, mul_comm _ (s ^ 2), ← Finset.mul_sum] using h
  have hOu_sq : ∫ ω, ‖∑ p ∈ u, Y p ω‖ ^ 2 ∂P = s ^ 2 * ∑ p ∈ u, ‖B p.1 p.2‖ ^ 2 := by
    have h := hind_sub.integral_norm_sum_mul_star_mul_sq_of_distinct_unordered_pairs
      (fun i ↦ hmem2 i) (fun i ↦ hmean i) B u (fun _ _ ↦ by simp)
      (fun p hp ↦ (hu_lt p hp).ne') hu'
    simpa only [Y, hvar, ← sq, mul_comm _ (s ^ 2), ← Finset.mul_sum] using h
  have hOt_lp2 : MemLp (fun ω ↦ ∑ p ∈ t, Y p ω) 2 P := memLp_finsetSum t fun p _ ↦ hY_lp2 p
  have hOu_lp2 : MemLp (fun ω ↦ ∑ p ∈ u, Y p ω) 2 P := memLp_finsetSum u fun p _ ↦ hY_lp2 p
  have hO_sq_le :
      ∫ ω, ‖O ω‖ ^ 2 ∂P ≤ 2 * s ^ 2 * ∑ p ∈ (Finset.univ : Finset ι).offDiag, ‖B p.1 p.2‖ ^ 2 := by
    have hintO : Integrable (fun ω ↦ ‖O ω‖ ^ 2) P :=
      (memLp_two_iff_integrable_sq_norm hO_lp2.aestronglyMeasurable).1 hO_lp2
    have hint_t : Integrable (fun ω ↦ ‖∑ p ∈ t, Y p ω‖ ^ 2) P :=
      (memLp_two_iff_integrable_sq_norm hOt_lp2.aestronglyMeasurable).1 hOt_lp2
    have hint_u : Integrable (fun ω ↦ ‖∑ p ∈ u, Y p ω‖ ^ 2) P :=
      (memLp_two_iff_integrable_sq_norm hOu_lp2.aestronglyMeasurable).1 hOu_lp2
    have hpt (ω : Ω) : ‖O ω‖ ^ 2 ≤ 2 * ‖∑ p ∈ t, Y p ω‖ ^ 2 + 2 * ‖∑ p ∈ u, Y p ω‖ ^ 2 := by
      rw [hO_split ω]
      have htri := norm_add_le (∑ p ∈ t, Y p ω) (∑ p ∈ u, Y p ω)
      nlinarith [sq_nonneg (‖∑ p ∈ t, Y p ω‖ - ‖∑ p ∈ u, Y p ω‖),
        pow_le_pow_left₀ (norm_nonneg _) htri 2]
    have hsum_off : (∑ p ∈ t, ‖B p.1 p.2‖ ^ 2) + ∑ p ∈ u, ‖B p.1 p.2‖ ^ 2 =
        ∑ p ∈ (Finset.univ : Finset ι).offDiag, ‖B p.1 p.2‖ ^ 2 := by
      simp only [t, u, TauCeti.sum_offDiag_eq_sum_lt_add_swap, Finset.univ_product_univ,
        Finset.sum_add_distrib, Finset.sum_map, Equiv.coe_toEmbedding, Equiv.prodComm_apply]
    refine (integral_mono hintO ((hint_t.const_mul 2).add (hint_u.const_mul 2)) hpt).trans ?_
    simp only [Pi.add_apply]
    rw [integral_add (hint_t.const_mul 2) (hint_u.const_mul 2), integral_const_mul,
      integral_const_mul, hOt_sq, hOu_sq, ← hsum_off]
    linarith
  have hinner_int {f g : Ω → ℂ} (hf : MemLp f 2 P) (hg : MemLp g 2 P) :
      Integrable (fun ω ↦ ⟪f ω, g ω⟫_ℝ) P := by
    have h := Complex.reCLM.integrable_comp (hg.integrable_mul hf.star)
    simpa only [Function.comp_def, Complex.reCLM_apply, Pi.mul_apply, Pi.star_apply,
      RCLike.star_def, ← Complex.inner] using h
  have hφ : Measurable (fun c : ℂ ↦ ‖c‖ ^ 2 - s) :=
    ((continuous_norm.pow 2).sub continuous_const).measurable
  have hD_sq_le : ∫ ω, ‖D ω‖ ^ 2 ∂P ≤ (M4 - s ^ 2) * ∑ i : ι, ‖B i i‖ ^ 2 := by
    have hD_eq : ∫ ω, ‖D ω‖ ^ 2 ∂P = ∑ i : ι, ∫ ω, ‖Di i ω‖ ^ 2 ∂P := by
      refine TauCeti.integral_norm_sum_sq_of_pairwise_integral_inner_eq_zero
        (fun i _ j _ ↦ hinner_int (hDi_lp2 i) (hDi_lp2 j)) fun i _ j _ hij ↦ ?_
      have hprod := hindep.integral_fun_prod_comp_eq_zero hX_aem (e := ![i, j])
        (g := fun _ c ↦ ‖c‖ ^ 2 - s) (fun _ ↦ hφ) (t := 0)
        (fun k hk ↦ by fin_cases k <;> simp_all [hij.symm]) (by
          simpa using by
            rw [integral_sub (hnorm2_int i) (integrable_const _), hvar i, integral_const,
              probReal_univ, one_smul, sub_self])
      have hinner_eq (ω : Ω) : ⟪Di i ω, Di j ω⟫_ℝ =
          (B j j * star (B i i)).re * ((‖X i ω‖ ^ 2 - s) * (‖X j ω‖ ^ 2 - s)) := by
        rw [Complex.inner, ← RCLike.star_def]
        have hmul : Di j ω * star (Di i ω) =
            (B j j * star (B i i)) * (((‖X i ω‖ ^ 2 - s) * (‖X j ω‖ ^ 2 - s) : ℝ) : ℂ) := by
          simp only [Di, star_mul', RCLike.star_def, Complex.conj_ofReal]; push_cast; ring
        rw [hmul, Complex.re_mul_ofReal]
      simp_rw [hinner_eq, integral_const_mul]
      simpa only [Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, mul_zero] using
        congrArg ((B j j * star (B i i)).re * ·) hprod
    rw [hD_eq, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    have hDi_norm (ω : Ω) : ‖Di i ω‖ ^ 2 = ‖B i i‖ ^ 2 * (‖X i ω‖ ^ 2 - s) ^ 2 := by
      dsimp only [Di]; rw [norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs]
    simp_rw [hDi_norm, integral_const_mul, hdiag_sq i, mul_comm (M4 - s ^ 2)]
    exact mul_le_mul_of_nonneg_left (sub_le_sub_right (hm4 i) _) (sq_nonneg _)
  have hOD_orth : ∫ ω, ⟪O ω, D ω⟫_ℝ ∂P = 0 := by
    have hpt (ω : Ω) : ⟪O ω, D ω⟫_ℝ =
        ∑ p ∈ (Finset.univ : Finset ι).offDiag, ∑ i : ι, ⟪Y p ω, Di i ω⟫_ℝ := by
      simp only [O, D, sum_inner, inner_sum]; rw [Finset.sum_comm]
    simp_rw [hpt]
    rw [integral_finsetSum _ fun p _ ↦
      integrable_finsetSum _ fun i _ ↦ hinner_int (hY_lp2 p) (hDi_lp2 i)]
    refine Finset.sum_eq_zero fun p hp ↦ ?_
    rw [integral_finsetSum _ fun i _ ↦ hinner_int (hY_lp2 p) (hDi_lp2 i)]
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    have hp_ne : p.1 ≠ p.2 := (Finset.mem_offDiag.mp hp).2.2
    have hc_int : Integrable (fun ω ↦ Di i ω * star (Y p ω)) P :=
      (hDi_lp2 i).integrable_mul (hY_lp2 p).star
    have hre : ∫ ω, ⟪Y p ω, Di i ω⟫_ℝ ∂P = (∫ ω, Di i ω * star (Y p ω) ∂P).re := by
      simpa only [Complex.reCLM_apply, RCLike.star_def, ← Complex.inner] using
        (Complex.reCLM.integral_comp_comm hc_int)
    rw [hre]
    have hfac (ω : Ω) : Di i ω * star (Y p ω) =
        (B i i * star (B p.1 p.2)) *
          (((‖X i ω‖ ^ 2 - s : ℝ) : ℂ) * X p.1 ω * star (X p.2 ω)) := by
      simp only [Di, Y, star_mul', star_star]; ring
    simp_rw [hfac, integral_const_mul]
    let e : Fin 3 → ι
      | 0 => i | 1 => p.1 | 2 => p.2
    let g : Fin 3 → ℂ → ℂ
      | 0 => fun c ↦ ((‖c‖ ^ 2 - s : ℝ) : ℂ) | 1 => id | 2 => star
    have hg : ∀ k : Fin 3, Measurable (g k) := by
      intro k; fin_cases k
      · exact Complex.measurable_ofReal.comp hφ
      · exact measurable_id
      · exact continuous_star.measurable
    have hzero : ∫ ω, (((‖X i ω‖ ^ 2 - s : ℝ) : ℂ) * X p.1 ω * star (X p.2 ω)) ∂P = 0 := by
      by_cases h1 : p.1 = i
      · have h2i : p.2 ≠ i := h1 ▸ hp_ne.symm
        have h := hindep.integral_fun_prod_comp_eq_zero hX_aem (e := e) (g := g) hg (t := 2)
          (fun k hk ↦ by
            fin_cases k
            · exact (h2i hk.symm).elim
            · exact (hp_ne hk).elim
            · rfl)
          (by simp only [e, g, RCLike.star_def, integral_conj, hmean, map_zero])
        simpa only [Fin.prod_univ_three, e, g, id_eq, mul_assoc] using h
      · have h := hindep.integral_fun_prod_comp_eq_zero hX_aem (e := e) (g := g) hg (t := 1)
          (fun k hk ↦ by
            fin_cases k
            · exact (h1 hk.symm).elim
            · rfl
            · exact (hp_ne hk.symm).elim)
          (by simpa only [e, g, id_eq] using hmean p.1)
        simpa only [Fin.prod_univ_three, e, g, id_eq, mul_assoc] using h
    rw [hzero, mul_zero, Complex.zero_re]
  have hQ_sq_eq : ∫ ω, ‖Q ω‖ ^ 2 ∂P = (∫ ω, ‖O ω‖ ^ 2 ∂P) + ∫ ω, ‖D ω‖ ^ 2 ∂P := by
    have hintO : Integrable (fun ω ↦ ‖O ω‖ ^ 2) P :=
      (memLp_two_iff_integrable_sq_norm hO_lp2.aestronglyMeasurable).1 hO_lp2
    have hintD : Integrable (fun ω ↦ ‖D ω‖ ^ 2) P :=
      (memLp_two_iff_integrable_sq_norm hD_lp2.aestronglyMeasurable).1 hD_lp2
    have hintOD : Integrable (fun ω ↦ 2 * ⟪O ω, D ω⟫_ℝ) P :=
      (hinner_int hO_lp2 hD_lp2).const_mul 2
    have hpt (ω : Ω) : ‖Q ω‖ ^ 2 = (‖O ω‖ ^ 2 + 2 * ⟪O ω, D ω⟫_ℝ) + ‖D ω‖ ^ 2 := by
      rw [hQ_eq ω, norm_add_sq_real]
    simp_rw [hpt]
    rw [integral_add (f := fun ω ↦ ‖O ω‖ ^ 2 + 2 * ⟪O ω, D ω⟫_ℝ) (hintO.add hintOD) hintD,
      integral_add hintO hintOD, integral_const_mul, hOD_orth, mul_zero, add_zero]
  have hQ_sq_le : ∫ ω, ‖Q ω‖ ^ 2 ∂P ≤ ‖B‖ ^ 2 * (2 * M4 * Fintype.card ι) := by
    have hsum_all :
        (∑ p ∈ (Finset.univ : Finset ι).offDiag, ‖B p.1 p.2‖ ^ 2) + ∑ i : ι, ‖B i i‖ ^ 2 =
        ∑ p : ι × ι, ‖B p.1 p.2‖ ^ 2 := by
      rw [add_comm, ← Finset.sum_diag (f := fun p : ι × ι ↦ ‖B p.1 p.2‖ ^ 2),
        ← Finset.sum_union (Finset.disjoint_diag_offDiag _), Finset.diag_union_offDiag,
        Finset.univ_product_univ]
    have h1 : ∫ ω, ‖O ω‖ ^ 2 ∂P ≤
        2 * M4 * ∑ p ∈ (Finset.univ : Finset ι).offDiag, ‖B p.1 p.2‖ ^ 2 :=
      hO_sq_le.trans (mul_le_mul_of_nonneg_right (by linarith)
        (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _))
    have h2 : ∫ ω, ‖D ω‖ ^ 2 ∂P ≤ 2 * M4 * ∑ i : ι, ‖B i i‖ ^ 2 :=
      hD_sq_le.trans (mul_le_mul_of_nonneg_right (by nlinarith [sq_nonneg s])
        (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _))
    have h3 := B.sum_norm_sq_le_card_mul_l2_opNorm_sq Finset.univ
    calc ∫ ω, ‖Q ω‖ ^ 2 ∂P
        ≤ 2 * M4 * ∑ p : ι × ι, ‖B p.1 p.2‖ ^ 2 := by
          rw [hQ_sq_eq, ← hsum_all, mul_add]; exact add_le_add h1 h2
      _ ≤ 2 * M4 * (Fintype.card ι * ‖B‖ ^ 2) := mul_le_mul_of_nonneg_left h3 (by positivity)
      _ = ‖B‖ ^ 2 * (2 * M4 * Fintype.card ι) := by ring
  refine ⟨hQ_lp2.integrable one_le_two, (integral_norm_le_sqrt_integral_norm_sq hQ_lp2).trans ?_⟩
  exact (Real.sqrt_le_sqrt hQ_sq_le).trans_eq
    (by rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (norm_nonneg _)])

open scoped Matrix.Norms.L2Operator in
private lemma integrable_and_integral_norm_star_dotProduct_inv_sub_smul_one_mulVec_sub_trace_le
    {Ω ι : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    [Fintype ι] [DecidableEq ι] {X : ι → Ω → ℂ} {A : Ω → Matrix ι ι ℂ} {z : ℂ} {s M4 : ℝ}
    (hA_meas : AEMeasurable A P) (hA_herm : ∀ ω, (A ω).IsHermitian)
    (hAX : IndepFun A (fun ω i ↦ X i ω) P) (hz : z.im ≠ 0) (hindep : iIndepFun X P)
    (hmem : ∀ i, MemLp (X i) 4 P) (hmean : ∀ i, ∫ ω, X i ω ∂P = 0)
    (hvar : ∀ i, ∫ ω, ‖X i ω‖ ^ 2 ∂P = s) (hm4 : ∀ i, ∫ ω, ‖X i ω‖ ^ 4 ∂P ≤ M4) (hM4 : 0 ≤ M4) :
    let Q := fun ω ↦ star (fun i ↦ X i ω) ⬝ᵥ ((A ω - z • 1)⁻¹ *ᵥ fun i ↦ X i ω) -
      (s : ℂ) * (A ω - z • 1)⁻¹.trace
    Integrable Q P ∧ ∫ ω, ‖Q ω‖ ∂P ≤ Real.sqrt (2 * M4 * Fintype.card ι) / |z.im| := by
  intro Q
  let B (ω : Ω) : Matrix ι ι ℂ := (A ω - z • 1)⁻¹
  have hB_meas : AEMeasurable B P := (measurable_inv_sub_smul_one z).comp_aemeasurable hA_meas
  have hBX : IndepFun B (fun ω i ↦ X i ω) P :=
    hAX.comp (measurable_inv_sub_smul_one z) measurable_id
  have hZ : AEMeasurable (fun ω i ↦ X i ω) P :=
    aemeasurable_pi_iff.mpr fun i ↦ (hmem i).aestronglyMeasurable.aemeasurable
  have hB_norm_le (ω : Ω) : ‖B ω‖ ≤ |z.im|⁻¹ := by
    simpa [B] using (hA_herm ω).l2_opNorm_inv_sub_smul_one_le (by simpa using hz)
  have hBnorm : Integrable (fun ω ↦ ‖B ω‖) P :=
    (integrable_const |z.im|⁻¹).mono'
      (measurable_norm.comp_aemeasurable hB_meas).aestronglyMeasurable
      (ae_of_all _ fun ω ↦ by rw [Real.norm_of_nonneg (norm_nonneg _)]; exact hB_norm_le ω)
  let f (p : Matrix ι ι ℂ × (ι → ℂ)) : ℂ := star p.2 ⬝ᵥ (p.1 *ᵥ p.2) - (s : ℂ) * p.1.trace
  have hf : Measurable f := by
    simp only [f, dotProduct, mulVec, Pi.star_apply, Matrix.trace, Matrix.diag_apply]
    fun_prop
  let K : ℝ := Real.sqrt (2 * M4 * Fintype.card ι)
  let g (M : Matrix ι ι ℂ) : ℝ := ‖M‖ * K
  have hg : Measurable g := measurable_norm.mul_const K
  have hgi : Integrable g (P.map B) :=
    (integrable_map_measure hg.aestronglyMeasurable hB_meas).2 (hBnorm.mul_const K)
  have h := hBX.integrable_and_integral_norm_comp_prodMk_le_of_sections hB_meas hZ hf hgi
    (.of_forall fun M ↦ integrable_and_integral_norm_star_dotProduct_mulVec_sub_trace_le
      hindep hmem hmean hvar hm4 hM4 M)
  rw [integral_map hB_meas hg.aestronglyMeasurable, integral_mul_const] at h
  refine ⟨h.1, h.2.trans ?_⟩
  have hB_int_le : ∫ ω, ‖B ω‖ ∂P ≤ |z.im|⁻¹ :=
    (integral_mono hBnorm (integrable_const _) hB_norm_le).trans_eq (by simp)
  exact (mul_le_mul_of_nonneg_right hB_int_le (Real.sqrt_nonneg _)).trans_eq (by ring)

private lemma norm_fixedPoint_residual_wignerMatrix_le {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {v : ℝ≥0} {M2 M4 : ℝ} (hM2 : 0 ≤ M2) (hM4 : 0 ≤ M4)
    {ξ : StrictUpper → Ω → ℂ} {η : ℕ → Ω → ℝ}
    (hindep : iIndepFun (fun k : StrictUpper ⊕ ℕ ↦ Sum.elim ξ (fun m ω ↦ (η m ω : ℂ)) k) P)
    (hξ_mem : ∀ ij, MemLp (ξ ij) 4 P) (hξ_mean : ∀ ij, ∫ ω, ξ ij ω ∂P = 0)
    (hξ_var : ∀ ij, ∫ ω, ‖ξ ij ω‖ ^ 2 ∂P = v) (hξ_m4 : ∀ ij, ∫ ω, ‖ξ ij ω‖ ^ 4 ∂P ≤ M4)
    (hη_mem : ∀ m, MemLp (η m) 2 P) (hη_m2 : ∀ m, ∫ ω, η m ω ^ 2 ∂P ≤ M2) (n : ℕ)
    {z : ℂ} (hz : 0 < z.im) :
    let m : Ω → ℂ := fun ω ↦ resolventTransform ((wignerMatrix ξ η (n + 1) ω).spectralMeasure
      (wignerMatrix_isHermitian ξ η ω (n + 1)) : Measure ℝ) z
    let mbar : ℂ := ∫ ω, m ω ∂P
    0 ≤ mbar.im ∧ ‖mbar‖ ≤ z.im⁻¹ ∧ ‖mbar + (z + (v : ℂ) * mbar)⁻¹‖ ≤
      (z.im ^ 2 * Real.sqrt (n + 1 : ℝ))⁻¹ *
        (Real.sqrt M2 + (Real.sqrt (2 * M4) + 3 * (v : ℝ) + Real.sqrt 2 * (v : ℝ)) / z.im) := by
  intro m mbar
  have hξ_aem : ∀ ij, AEMeasurable (ξ ij) P :=
    fun ij ↦ (hξ_mem ij).aestronglyMeasurable.aemeasurable
  have hη_aem : ∀ j, AEMeasurable (η j) P := fun j ↦ (hη_mem j).aestronglyMeasurable.aemeasurable
  have hm_int : Integrable m P :=
    integrable_resolventTransform_spectralMeasure_wignerMatrix hξ_aem hη_aem n hz.ne'
  have hm_lp2 : MemLp m 2 P :=
    memLp_resolventTransform_spectralMeasure_wignerMatrix hξ_aem hη_aem n hz.ne' 2
  have hmbar_im : 0 ≤ mbar.im := by
    have him_eq : mbar.im = ∫ ω, (m ω).im ∂P := (Complex.imCLM.integral_comp_comm hm_int).symm
    exact him_eq ▸ integral_nonneg fun _ ↦
      (im_resolventTransform_pos (IsProbabilityMeasure.ne_zero _) hz).le
  have hmbar_norm : ‖mbar‖ ≤ z.im⁻¹ :=
    (norm_integral_le_of_norm_le_const (C := z.im⁻¹) (ae_of_all _ fun ω ↦ by
      simpa [abs_of_pos hz] using norm_resolventTransform_le (μ :=
        ((wignerMatrix ξ η (n + 1) ω).spectralMeasure
          (wignerMatrix_isHermitian ξ η ω (n + 1)) : Measure ℝ)) hz.ne')).trans_eq (by simp)
  refine ⟨hmbar_im, hmbar_norm, ?_⟩
  let N : ℝ := n + 1; have hN_cast : ((n + 1 : ℕ) : ℝ) = N := by simp [N]
  have hN_pos : 0 < N := by positivity
  have hsqrtN_le_N : Real.sqrt N ≤ N := Real.sqrt_le_iff.2 ⟨hN_pos.le, by dsimp only [N]; nlinarith⟩
  have hw_ne : z + (v : ℂ) * mbar ≠ 0 := by
    simpa using sub_add_mul_ne_zero_of_im_pos (a := 0) (v := v) hz hmbar_im
  have hw_inv_le : ‖(z + (v : ℂ) * mbar)⁻¹‖ ≤ z.im⁻¹ := by
    simpa using norm_inv_sub_add_mul_le_of_im_pos (a := 0) (v := v) hz hmbar_im
  let C_err : ℝ := (z.im ^ 2 * Real.sqrt N)⁻¹ *
    (Real.sqrt M2 + (Real.sqrt (2 * M4) + 3 * (v : ℝ) + Real.sqrt 2 * (v : ℝ)) / z.im)
  have hrow (i : Fin (n + 1)) :
      Integrable (fun ω ↦ (wignerMatrix ξ η (n + 1) ω - z • 1)⁻¹ i i + (z + (v : ℂ) * mbar)⁻¹) P ∧
      ∫ ω, ‖(wignerMatrix ξ η (n + 1) ω - z • 1)⁻¹ i i + (z + (v : ℂ) * mbar)⁻¹‖ ∂P ≤ C_err := by
    let H (ω : Ω) := wignerMatrix ξ η (n + 1) ω
    let H_minor (ω : Ω) : Matrix {k : Fin (n + 1) // k ≠ i} {k : Fin (n + 1) // k ≠ i} ℂ :=
      (H ω).submatrix (↑) (↑)
    let a_col (k : {k : Fin (n + 1) // k ≠ i}) (ω : Ω) : ℂ := H ω k.val i
    have hH_meas : AEMeasurable H P :=
      aemeasurable_wignerMatrix (fun ij _ ↦ hξ_aem ij) (fun j _ ↦ hη_aem j)
    have hminor_meas : AEMeasurable H_minor P :=
      (measurable_submatrix_ne i).comp_aemeasurable hH_meas
    have hdiag_res_meas : AEMeasurable (fun ω ↦ (H ω - z • 1)⁻¹ i i) P :=
      (measurable_inv_sub_smul_one_apply z i i).comp_aemeasurable hH_meas
    have hdiag_res_norm (ω : Ω) : ‖(H ω - z • 1)⁻¹ i i‖ ≤ z.im⁻¹ := by
      open scoped Matrix.Norms.L2Operator in
      simpa [abs_of_pos hz] using (Matrix.norm_apply_le_l2_opNorm _ i i).trans
        ((wignerMatrix_isHermitian ξ η ω (n + 1)).l2_opNorm_inv_sub_smul_one_le hz.ne')
    have hrow_int : Integrable (fun ω ↦ (H ω - z • 1)⁻¹ i i + (z + (v : ℂ) * mbar)⁻¹) P :=
      (MemLp.of_bound hdiag_res_meas.aestronglyMeasurable z.im⁻¹
        (ae_of_all _ hdiag_res_norm) (p := 1)).integrable le_rfl |>.add (integrable_const _)
    refine ⟨hrow_int, ?_⟩
    let E1 (ω : Ω) : ℝ := ‖H ω i i‖
    let Q_diff (ω : Ω) : ℂ :=
      star (fun k ↦ a_col k ω) ⬝ᵥ ((H_minor ω - z • 1)⁻¹ *ᵥ fun k ↦ a_col k ω) -
        (((v : ℝ) / N : ℝ) : ℂ) * (H_minor ω - z • 1)⁻¹.trace
    let E2 (ω : Ω) : ℝ := ‖Q_diff ω‖
    let c3 : ℝ := 3 * (v : ℝ) / (z.im * Real.sqrt N); let E4 (ω : Ω) : ℝ := (v : ℝ) * ‖m ω - mbar‖
    have hpoint' (ω : Ω) : ‖(H ω - z • 1)⁻¹ i i + (z + (v : ℂ) * mbar)⁻¹‖ ≤
        (z.im ^ 2)⁻¹ * (E1 ω + E2 ω + c3 + E4 ω) := by
      have hH_herm := wignerMatrix_isHermitian ξ η ω (n + 1)
      have hm_eq : m ω = (N : ℂ)⁻¹ * (H ω - z • 1)⁻¹.trace := by
        dsimp only [m]
        rw [resolventTransform_spectralMeasure (H ω) hH_herm
          (hH_herm.notMem_spectrum_of_im_ne_zero hz.ne'),
          Matrix.normalizedResolventTrace_def, Fintype.card_fin]
        simp [N]
      have hpt := norm_diag_resolvent_wigner_add_inv_le hH_herm i hz hN_pos hw_ne hw_inv_le
      rw [← hm_eq] at hpt; have : 3 * (v : ℝ) / (z.im * N) ≤ c3 := by dsimp only [c3]; gcongr
      exact hpt.trans (mul_le_mul_of_nonneg_left (by linarith) (by positivity))
    have hE1_lp2 : MemLp (fun ω ↦ H ω i i) 2 P :=
      memLp_wignerMatrix_apply
        (fun ij _ ↦ (hξ_mem ij).mono_exponent (by norm_num)) (fun j _ ↦ hη_mem j) i i
    have hE1_int : Integrable E1 P := (hE1_lp2.integrable one_le_two).norm
    have hE1_bound : ∫ ω, E1 ω ∂P ≤ Real.sqrt M2 / Real.sqrt N := by
      refine (integral_norm_le_sqrt_integral_norm_sq hE1_lp2).trans ?_
      have hn_sq : ‖(Real.sqrt (n + 1 : ℕ) : ℂ)⁻¹‖ ^ 2 = N⁻¹ := by
        rw [norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _),
          inv_pow, hN_cast, Real.sq_sqrt hN_pos.le]
      have hsq : ∫ ω, ‖H ω i i‖ ^ 2 ∂P ≤ M2 / N := by
        simp_rw [H, wignerMatrix_apply_self, norm_mul, mul_pow, hn_sq,
          Complex.norm_real, Real.norm_eq_abs, sq_abs, integral_const_mul, div_eq_inv_mul]
        exact mul_le_mul_of_nonneg_left (hη_m2 i.val) (by positivity)
      exact (Real.sqrt_le_sqrt hsq).trans_eq (Real.sqrt_div hM2 N)
    obtain ⟨hind_minor_col, hind_col⟩ := indep_minor_and_col_wignerMatrix hξ_aem hη_aem hindep n i
    have hcol_mom := wigner_col_moments (η := η) hξ_mem hξ_mean hξ_var hξ_m4 n i
    obtain ⟨hQ_int, hQ_bound⟩ :=
      integrable_and_integral_norm_star_dotProduct_inv_sub_smul_one_mulVec_sub_trace_le
        hminor_meas (fun ω ↦ (wignerMatrix_isHermitian ξ η ω (n + 1)).submatrix _)
        hind_minor_col hz.ne' hind_col (fun k ↦ (hcol_mom k).1) (fun k ↦ (hcol_mom k).2.1)
        (fun k ↦ (hcol_mom k).2.2.1) (fun k ↦ (hcol_mom k).2.2.2) (by positivity)
    have hE2_int : Integrable E2 P := hQ_int.norm
    have hE2_bound : ∫ ω, E2 ω ∂P ≤ Real.sqrt (2 * M4) / (z.im * Real.sqrt N) := by
      have hcard_le : (Fintype.card {k : Fin (n + 1) // k ≠ i} : ℝ) ≤ N := by
        have hle := Fintype.card_subtype_le (fun k : Fin (n + 1) ↦ k ≠ i)
        rw [Fintype.card_fin] at hle; rw [← hN_cast]; exact_mod_cast hle
      rw [abs_of_pos hz] at hQ_bound
      refine hQ_bound.trans ?_
      have hnum : 2 * (M4 / (n + 1 : ℝ) ^ 2) * (Fintype.card {k : Fin (n + 1) // k ≠ i} : ℝ) ≤
          2 * M4 / N := by
        have : 2 * (M4 / N ^ 2) * (Fintype.card {k : Fin (n + 1) // k ≠ i} : ℝ) ≤
            2 * (M4 / N ^ 2) * N := by gcongr
        exact this.trans_eq (by field_simp)
      refine (div_le_div_of_nonneg_right (Real.sqrt_le_sqrt hnum) hz.le).trans_eq ?_
      rw [Real.sqrt_div (by positivity), div_div, mul_comm (Real.sqrt N) z.im]
    have hE4_int : Integrable E4 P :=
      ((hm_lp2.sub (memLp_const mbar)).integrable one_le_two).norm.const_mul (v : ℝ)
    have hE4_bound : ∫ ω, E4 ω ∂P ≤ Real.sqrt 2 * (v : ℝ) / (z.im * Real.sqrt N) := by
      dsimp only [E4]; rw [integral_const_mul]
      have hconc := integral_norm_resolventTransform_spectralMeasure_wignerMatrix_sub_mean_sq_le
        hξ_aem hη_aem hindep n hz.ne'
      have hcs := integral_norm_le_sqrt_integral_norm_sq (hm_lp2.sub (memLp_const mbar))
      have hsqrt_conc : Real.sqrt (∫ ω, ‖m ω - mbar‖ ^ 2 ∂P) ≤
          Real.sqrt 2 / (z.im * Real.sqrt N) := by
        refine (Real.sqrt_le_sqrt hconc).trans_eq ?_
        rw [show (n + 1 : ℝ) * z.im ^ 2 = z.im ^ 2 * N by dsimp only [N]; ring,
          Real.sqrt_div zero_le_two, Real.sqrt_mul (sq_nonneg z.im), Real.sqrt_sq hz.le]
      exact (mul_le_mul_of_nonneg_left (hcs.trans hsqrt_conc) v.coe_nonneg).trans_eq (by ring)
    have hmaj_int : Integrable (fun ω ↦ (z.im ^ 2)⁻¹ * (E1 ω + E2 ω + c3 + E4 ω)) P :=
      (((hE1_int.add hE2_int).add (integrable_const c3)).add hE4_int).const_mul _
    refine (integral_mono hrow_int.norm hmaj_int hpoint').trans ?_
    rw [integral_const_mul,
      integral_add (f := fun ω ↦ E1 ω + E2 ω + c3)
        ((hE1_int.add hE2_int).add (integrable_const c3)) hE4_int,
      integral_add (f := fun ω ↦ E1 ω + E2 ω) (hE1_int.add hE2_int) (integrable_const c3),
      integral_add hE1_int hE2_int, integral_const, probReal_univ, one_smul]
    have hsum_le : (∫ ω, E1 ω ∂P) + (∫ ω, E2 ω ∂P) + c3 + (∫ ω, E4 ω ∂P) ≤
        (Real.sqrt N)⁻¹ * (Real.sqrt M2 +
          (Real.sqrt (2 * M4) + 3 * (v : ℝ) + Real.sqrt 2 * (v : ℝ)) / z.im) := by
      refine (show _ ≤ Real.sqrt M2 / Real.sqrt N + Real.sqrt (2 * M4) / (z.im * Real.sqrt N) +
        c3 + Real.sqrt 2 * (v : ℝ) / (z.im * Real.sqrt N) by
          linarith [hE1_bound, hE2_bound, hE4_bound]).trans_eq ?_
      dsimp only [c3]; field_simp; ring
    exact (mul_le_mul_of_nonneg_left hsum_le (by positivity)).trans_eq
      (by dsimp only [C_err]; field_simp)
  have havg_eq : mbar + (z + (v : ℂ) * mbar)⁻¹ =
      (N : ℂ)⁻¹ * ∑ i : Fin (n + 1),
        ∫ ω, ((wignerMatrix ξ η (n + 1) ω - z • 1)⁻¹ i i + (z + (v : ℂ) * mbar)⁻¹) ∂P := by
    have hsum_eq := (integral_finsetSum Finset.univ fun i _ ↦ (hrow i).1).symm
    have hNc : (N : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hN_pos.ne'
    have hcast_c : ((n + 1 : ℕ) : ℂ) = (N : ℂ) := by simp [N]
    have hpt (ω : Ω) : (∑ i : Fin (n + 1),
        ((wignerMatrix ξ η (n + 1) ω - z • 1)⁻¹ i i + (z + (v : ℂ) * mbar)⁻¹)) =
        (N : ℂ) * (m ω + (z + (v : ℂ) * mbar)⁻¹) := by
      have hH_herm := wignerMatrix_isHermitian ξ η ω (n + 1)
      rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul, mul_add, hcast_c]; congr 1; dsimp only [m]
      rw [resolventTransform_spectralMeasure _ hH_herm
        (hH_herm.notMem_spectrum_of_im_ne_zero hz.ne'),
        Matrix.normalizedResolventTrace_def, Fintype.card_fin, hcast_c,
        mul_inv_cancel_left₀ hNc, Matrix.trace]; rfl
    rw [hsum_eq, integral_congr_ae (.of_forall hpt), integral_const_mul,
      inv_mul_cancel_left₀ hNc, integral_add hm_int (integrable_const _),
      integral_const, Complex.real_smul, probReal_univ, Complex.ofReal_one, one_mul]
  rw [havg_eq, norm_mul, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hN_pos]
  refine (mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans
    (Finset.sum_le_sum fun i _ ↦ (norm_integral_le_integral_norm _).trans (hrow i).2))
    (by positivity)).trans_eq ?_
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [hN_cast, inv_mul_cancel_left₀ hN_pos.ne']

end PasturRateHelpers

section PasturStieltjesRate

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {v : ℝ≥0} {M2 M4 : ℝ} {ξ : StrictUpper → Ω → ℂ} {η : ℕ → Ω → ℝ}

/-- **Expected Stieltjes-transform convergence rate for Wigner matrices.** Under independent
centered `L⁴(P)` off-diagonal entries of variance `v` and fourth moment `≤ M4`, and independent
`L²(P)` diagonal entries of second moment `≤ M2` (without requiring centered diagonals), for every
`n : ℕ` and `0 < z.im`, the expected empirical Stieltjes transform of `wignerMatrix ξ η (n + 1)`
lies within `O((n + 1)^{-1/2})` of `resolventTransform (semicircleReal 0 v) z`. -/
theorem norm_integral_resolventTransform_wignerMatrix_sub_semicircleReal_le
    (hM2 : 0 ≤ M2) (hM4 : 0 ≤ M4)
    (hindep : iIndepFun (fun k : StrictUpper ⊕ ℕ ↦ Sum.elim ξ (fun i ω ↦ (η i ω : ℂ)) k) P)
    (hξ_mem : ∀ ij, MemLp (ξ ij) 4 P) (hξ_mean : ∀ ij, ∫ ω, ξ ij ω ∂P = 0)
    (hξ_var : ∀ ij, ∫ ω, ‖ξ ij ω‖ ^ 2 ∂P = v) (hξ_m4 : ∀ ij, ∫ ω, ‖ξ ij ω‖ ^ 4 ∂P ≤ M4)
    (hη_mem : ∀ i, MemLp (η i) 2 P) (hη_m2 : ∀ i, ∫ ω, η i ω ^ 2 ∂P ≤ M2) (n : ℕ)
    {z : ℂ} (hz : 0 < z.im) :
    ‖(∫ ω, resolventTransform ((wignerMatrix ξ η (n + 1) ω).spectralMeasure
          (wignerMatrix_isHermitian ξ η ω (n + 1)) : Measure ℝ) z ∂P) -
        resolventTransform (semicircleReal 0 v) z‖ ≤
      (‖z‖ + (v : ℝ) / z.im) / (z.im ^ 3 * Real.sqrt (n + 1 : ℝ)) *
        (Real.sqrt M2 + (Real.sqrt (2 * M4) + 3 * (v : ℝ) + Real.sqrt 2 * (v : ℝ)) / z.im) := by
  obtain ⟨hmbar_im, hmbar_norm, hres⟩ := norm_fixedPoint_residual_wignerMatrix_le
    hM2 hM4 hindep hξ_mem hξ_mean hξ_var hξ_m4 hη_mem hη_m2 n hz
  have hstab := norm_sub_resolventTransform_semicircleReal_le_fixedPoint
    (a := 0) (v := v) hz hmbar_im hmbar_norm
  simp only [Complex.ofReal_zero, sub_zero] at hstab
  exact hstab.trans ((mul_le_mul_of_nonneg_left hres (by positivity)).trans_eq (by field_simp))

/-- **Root-mean-square Stieltjes-transform convergence rate for Wigner matrices.** Under the
hypotheses of `norm_integral_resolventTransform_wignerMatrix_sub_semicircleReal_le`, for every
`n : ℕ` and `0 < z.im`, the `L²(P)` root-mean-square error of the empirical Stieltjes transform
around `resolventTransform (semicircleReal 0 v) z` decays at rate `O((n + 1)^{-1/2})`. -/
theorem sqrt_integral_norm_resolventTransform_wignerMatrix_sub_semicircleReal_sq_le
    (hM2 : 0 ≤ M2) (hM4 : 0 ≤ M4)
    (hindep : iIndepFun (fun k : StrictUpper ⊕ ℕ ↦ Sum.elim ξ (fun i ω ↦ (η i ω : ℂ)) k) P)
    (hξ_mem : ∀ ij, MemLp (ξ ij) 4 P) (hξ_mean : ∀ ij, ∫ ω, ξ ij ω ∂P = 0)
    (hξ_var : ∀ ij, ∫ ω, ‖ξ ij ω‖ ^ 2 ∂P = v) (hξ_m4 : ∀ ij, ∫ ω, ‖ξ ij ω‖ ^ 4 ∂P ≤ M4)
    (hη_mem : ∀ i, MemLp (η i) 2 P) (hη_m2 : ∀ i, ∫ ω, η i ω ^ 2 ∂P ≤ M2) (n : ℕ)
    {z : ℂ} (hz : 0 < z.im) :
    Real.sqrt (∫ ω, ‖resolventTransform ((wignerMatrix ξ η (n + 1) ω).spectralMeasure
          (wignerMatrix_isHermitian ξ η ω (n + 1)) : Measure ℝ) z -
        resolventTransform (semicircleReal 0 v) z‖ ^ 2 ∂P) ≤
      (Real.sqrt (n + 1 : ℝ))⁻¹ * (Real.sqrt 2 / z.im +
        (‖z‖ + (v : ℝ) / z.im) / z.im ^ 3 *
          (Real.sqrt M2 + (Real.sqrt (2 * M4) + 3 * (v : ℝ) + Real.sqrt 2 * (v : ℝ)) / z.im)) := by
  let m : Ω → ℂ := fun ω ↦ resolventTransform ((wignerMatrix ξ η (n + 1) ω).spectralMeasure
    (wignerMatrix_isHermitian ξ η ω (n + 1)) : Measure ℝ) z
  let mbar : ℂ := ∫ ω, m ω ∂P; let msc : ℂ := resolventTransform (semicircleReal 0 v) z
  have hm_lp2 : MemLp m 2 P := memLp_resolventTransform_spectralMeasure_wignerMatrix
    (fun ij ↦ (hξ_mem ij).aestronglyMeasurable.aemeasurable)
    (fun i ↦ (hη_mem i).aestronglyMeasurable.aemeasurable) n hz.ne' 2
  have htri : Real.sqrt (∫ ω, ‖m ω - msc‖ ^ 2 ∂P) ≤
      Real.sqrt (∫ ω, ‖m ω - mbar‖ ^ 2 ∂P) + ‖mbar - msc‖ := by
    rw [show (fun ω ↦ ‖m ω - msc‖ ^ 2) = fun ω ↦ ‖(m ω - mbar) + (mbar - msc)‖ ^ 2 from
      funext fun ω ↦ by rw [sub_add_sub_cancel]]
    exact sqrt_integral_norm_add_sq_le (hm_lp2.sub (memLp_const mbar)) (mbar - msc)
  have hfluc : Real.sqrt (∫ ω, ‖m ω - mbar‖ ^ 2 ∂P) ≤
      (Real.sqrt (n + 1 : ℝ))⁻¹ * (Real.sqrt 2 / z.im) := by
    refine (Real.sqrt_le_sqrt
      (integral_norm_resolventTransform_spectralMeasure_wignerMatrix_sub_mean_sq_le
        (fun ij ↦ (hξ_mem ij).aestronglyMeasurable.aemeasurable)
        (fun i ↦ (hη_mem i).aestronglyMeasurable.aemeasurable) hindep n hz.ne')).trans_eq ?_
    rw [Real.sqrt_div zero_le_two, Real.sqrt_mul (by positivity), Real.sqrt_sq hz.le]; field_simp
  exact htri.trans ((add_le_add hfluc
    (norm_integral_resolventTransform_wignerMatrix_sub_semicircleReal_le
      hM2 hM4 hindep hξ_mem hξ_mean hξ_var hξ_m4 hη_mem hη_m2 n hz)).trans_eq (by field_simp))

/-- **Mean-square Stieltjes-transform convergence rate for Wigner matrices.** Squared `L²(P)` form
of `sqrt_integral_norm_resolventTransform_wignerMatrix_sub_semicircleReal_sq_le`. -/
theorem integral_norm_resolventTransform_wignerMatrix_sub_semicircleReal_sq_le
    (hM2 : 0 ≤ M2) (hM4 : 0 ≤ M4)
    (hindep : iIndepFun (fun k : StrictUpper ⊕ ℕ ↦ Sum.elim ξ (fun i ω ↦ (η i ω : ℂ)) k) P)
    (hξ_mem : ∀ ij, MemLp (ξ ij) 4 P) (hξ_mean : ∀ ij, ∫ ω, ξ ij ω ∂P = 0)
    (hξ_var : ∀ ij, ∫ ω, ‖ξ ij ω‖ ^ 2 ∂P = v) (hξ_m4 : ∀ ij, ∫ ω, ‖ξ ij ω‖ ^ 4 ∂P ≤ M4)
    (hη_mem : ∀ i, MemLp (η i) 2 P) (hη_m2 : ∀ i, ∫ ω, η i ω ^ 2 ∂P ≤ M2) (n : ℕ)
    {z : ℂ} (hz : 0 < z.im) :
    ∫ ω, ‖resolventTransform ((wignerMatrix ξ η (n + 1) ω).spectralMeasure
          (wignerMatrix_isHermitian ξ η ω (n + 1)) : Measure ℝ) z -
        resolventTransform (semicircleReal 0 v) z‖ ^ 2 ∂P ≤
      (n + 1 : ℝ)⁻¹ * (Real.sqrt 2 / z.im + (‖z‖ + (v : ℝ) / z.im) / z.im ^ 3 *
        (Real.sqrt M2 + (Real.sqrt (2 * M4) + 3 * (v : ℝ) +
          Real.sqrt 2 * (v : ℝ)) / z.im)) ^ 2 := by
  have hsq := pow_le_pow_left₀ (Real.sqrt_nonneg _)
    (sqrt_integral_norm_resolventTransform_wignerMatrix_sub_semicircleReal_sq_le
      hM2 hM4 hindep hξ_mem hξ_mean hξ_var hξ_m4 hη_mem hη_m2 n hz) 2
  rwa [Real.sq_sqrt (integral_nonneg fun _ ↦ sq_nonneg _), mul_pow, inv_pow,
    Real.sq_sqrt (by positivity)] at hsq

end PasturStieltjesRate

-- Unconditional Rademacher non-vacuity check for Pastur's Wigner Stieltjes convergence rate.
example :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (_ : Nontrivial Ω)
      (P : Measure Ω) (_ : IsProbabilityMeasure P) (ξ : StrictUpper → Ω → ℂ) (η : ℕ → Ω → ℝ),
      iIndepFun (fun k : StrictUpper ⊕ ℕ ↦ Sum.elim ξ (fun i ω ↦ (η i ω : ℂ)) k) P ∧
      (∀ ij, MemLp (ξ ij) 4 P) ∧ (∀ ij, ∫ ω, ξ ij ω ∂P = 0) ∧
      (∀ ij, ∫ ω, ‖ξ ij ω‖ ^ 2 ∂P = ((1 : ℝ≥0) : ℝ)) ∧ (∀ ij, ∫ ω, ‖ξ ij ω‖ ^ 4 ∂P ≤ 1) ∧
      (∀ i, MemLp (η i) 2 P) ∧ (∀ i, ∫ ω, η i ω ^ 2 ∂P ≤ 1) ∧
      ∀ (n : ℕ) {z : ℂ}, 0 < z.im →
        ‖(∫ ω, resolventTransform ((wignerMatrix ξ η (n + 1) ω).spectralMeasure
              (wignerMatrix_isHermitian ξ η ω (n + 1)) : Measure ℝ) z ∂P) -
            resolventTransform (semicircleReal 0 1) z‖ ≤
          (‖z‖ + 1 / z.im) / (z.im ^ 3 * Real.sqrt (n + 1 : ℝ)) *
            (1 + (Real.sqrt 2 + 3 + Real.sqrt 2) / z.im) := by
  let ν : Measure Bool := (2 : ℝ≥0)⁻¹ • Measure.dirac true + (2 : ℝ≥0)⁻¹ • Measure.dirac false
  let _ : IsProbabilityMeasure ν := ⟨by simp [ν, ENNReal.coe_inv, ENNReal.inv_two_add_inv_two]⟩
  let P : Measure ((StrictUpper ⊕ ℕ) → Bool) := Measure.infinitePi fun _ ↦ ν
  let rad : Bool → ℝ := fun b ↦ if b then 1 else -1
  let ξ : StrictUpper → ((StrictUpper ⊕ ℕ) → Bool) → ℂ := fun ij ω ↦ (rad (ω (Sum.inl ij)) : ℂ)
  let η : ℕ → ((StrictUpper ⊕ ℕ) → Bool) → ℝ := fun i ω ↦ rad (ω (Sum.inr i))
  have hrad_c : Measurable fun b : Bool ↦ (rad b : ℂ) := measurable_of_finite _
  have hindep : iIndepFun (fun k : StrictUpper ⊕ ℕ ↦ Sum.elim ξ (fun i ω ↦ (η i ω : ℂ)) k) P :=
    (iIndepFun_infinitePi (P := fun _ : StrictUpper ⊕ ℕ ↦ ν)
      (X := fun _ (b : Bool) ↦ (rad b : ℂ)) fun _ ↦ hrad_c).congr
      fun k ↦ .of_forall fun _ ↦ by cases k <;> rfl
  have hξ_norm (ij) (ω) : ‖ξ ij ω‖ = 1 := by dsimp only [ξ, rad]; cases ω (Sum.inl ij) <;> simp
  have hη_sq (i) (ω) : η i ω ^ 2 = 1 := by dsimp only [η, rad]; cases ω (Sum.inr i) <;> norm_num
  have hξ_mem (ij : StrictUpper) : MemLp (ξ ij) 4 P := MemLp.of_bound
    (hrad_c.comp (measurable_pi_apply (Sum.inl ij))).aestronglyMeasurable 1
    (ae_of_all _ fun ω ↦ (hξ_norm ij ω).le)
  have hη_mem (i : ℕ) : MemLp (η i) 2 P := MemLp.of_bound
    ((measurable_of_finite rad).comp (measurable_pi_apply (Sum.inr i))).aestronglyMeasurable 1
    (ae_of_all _ fun ω ↦ by dsimp only [η, rad]; cases ω (Sum.inr i) <;> norm_num)
  have hξ_mean (ij : StrictUpper) : ∫ ω, ξ ij ω ∂P = 0 := by
    have hmp := measurePreserving_eval_infinitePi (fun _ : StrictUpper ⊕ ℕ ↦ ν) (Sum.inl ij)
    have hmap := integral_map (μ := P) hmp.measurable.aemeasurable hrad_c.aestronglyMeasurable
    rw [hmp.map_eq, integral_add_measure Integrable.of_finite Integrable.of_finite] at hmap
    simpa [ξ, ν, rad] using hmap.symm
  let _ : Nonempty (StrictUpper ⊕ ℕ) := ⟨Sum.inr 0⟩
  have hξ_var (ij : StrictUpper) : ∫ ω, ‖ξ ij ω‖ ^ 2 ∂P = ((1 : ℝ≥0) : ℝ) := by simp [hξ_norm]
  refine ⟨(StrictUpper ⊕ ℕ) → Bool, inferInstance, inferInstance, P, inferInstance, ξ, η, hindep,
    hξ_mem, hξ_mean, hξ_var, fun ij ↦ by simp [hξ_norm], hη_mem, fun i ↦ by simp [hη_sq],
    fun n z hz ↦ ?_⟩
  simpa using norm_integral_resolventTransform_wignerMatrix_sub_semicircleReal_le (v := 1)
    zero_le_one zero_le_one hindep hξ_mem hξ_mean hξ_var (fun ij ↦ by simp [hξ_norm]) hη_mem
    (fun i ↦ by simp [hη_sq]) n hz

end PaperLib.Probability

end
