/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.Harmonic.Basic
public import Mathlib.MeasureTheory.Function.LpSpace.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import TauCeti.Analysis.Fourier.RieszTransform.Basic
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Complex.Harmonic.Analytic
import Mathlib.Analysis.InnerProductSpace.Harmonic.Constructions
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import TauCeti.Analysis.Fourier.ExpNegAbs
import TauCeti.Analysis.Fourier.L2Multiplier.Basic
import TauCeti.Analysis.Fourier.L2Multiplier.DilationLimit
import TauCeti.Analysis.Fourier.L2Multiplier.L1
import TauCeti.Analysis.Fourier.L2Multiplier.Operator
import TauCeti.Analysis.Fourier.L2Multiplier.SquareIntegrableSymbol
import TauCeti.Analysis.Fourier.RieszTransform.Kernel
import TauCeti.Analysis.InnerProductSpace.Laplacian.WeakMaximumPrinciple

/-!
# Upper Half-Plane Poisson/Cauchy Kernels, $L^2$ Boundary Values, and Harmonic Representation

This module defines the upper half-plane Poisson and conjugate Poisson kernels, harmonic measure,
Carleson tents and Carleson measures, and the one-dimensional Hilbert transform on
$L^2(\mathbb{R}, \mathbb{C})$, and establishes under standard Lean axioms:

- Basic kernel bounds, integrability, total mass, tail decay, and off-support singular integral
  representation of the 1D Hilbert transform
  (`PaperLib.Analysis.Complex.poissonKernelUHP_nonneg`,
  `PaperLib.Analysis.Complex.poissonKernelUHP_le`,
  `PaperLib.Analysis.Complex.integrable_poissonKernelUHP`,
  `PaperLib.Analysis.Complex.integral_poissonKernelUHP`,
  `PaperLib.Analysis.Complex.poissonKernelUHP_tail_bound`,
  `PaperLib.Analysis.Complex.harmonicMeasureUHP_nonneg`,
  `PaperLib.Analysis.Complex.harmonicMeasureUHP_le_one`,
  `PaperLib.Analysis.Complex.ae_hilbertTransform1D_eq_integral`,
  `PaperLib.Analysis.Complex.ae_im_hilbertTransform1D_eq_zero`).
- $L^2$ membership and vertical boundary-value convergence for the Poisson, conjugate Poisson,
  and upper/lower Cauchy integrals (`PaperLib.Analysis.Complex.poissonConv_memLp`,
  `PaperLib.Analysis.Complex.conjPoissonConv_memLp`,
  `PaperLib.Analysis.Complex.cauchyReal_upper_memLp`,
  `PaperLib.Analysis.Complex.cauchyReal_lower_memLp`,
  `PaperLib.Analysis.Complex.tendsto_poissonConv_L2`,
  `PaperLib.Analysis.Complex.tendsto_conjPoissonConv_L2`,
  `PaperLib.Analysis.Complex.tendsto_cauchyReal_L2_upper`,
  `PaperLib.Analysis.Complex.tendsto_cauchyReal_L2_lower`).
- The Poisson integral representation of bounded harmonic functions on $\mathbb{C}_+$
  (`PaperLib.Analysis.Complex.harmonic_eq_poissonIntegral_of_bounded`).

## Main definitions

- `PaperLib.Analysis.Complex.poissonKernelUHP`, `PaperLib.Analysis.Complex.conjPoissonKernelUHP`,
  `PaperLib.Analysis.Complex.harmonicMeasureUHP`, `PaperLib.Analysis.Complex.carlesonTent`,
  `PaperLib.Analysis.Complex.IsCarlesonMeasureUHP`, `PaperLib.Analysis.Complex.hilbertTransform1D`,
  and their `*_def` equational lemmas.

## Main results

- `PaperLib.Analysis.Complex.tendsto_poissonConv_L2`,
  `PaperLib.Analysis.Complex.tendsto_conjPoissonConv_L2`,
  `PaperLib.Analysis.Complex.tendsto_cauchyReal_L2_upper`,
  `PaperLib.Analysis.Complex.tendsto_cauchyReal_L2_lower`,
  `PaperLib.Analysis.Complex.ae_hilbertTransform1D_eq_integral`,
  `PaperLib.Analysis.Complex.ae_im_hilbertTransform1D_eq_zero`,
  `PaperLib.Analysis.Complex.harmonic_eq_poissonIntegral_of_bounded`.

## References

- J. B. Garnett and D. E. Marshall, *Harmonic Measure*, Cambridge University Press, 2005,
  ISBN 978-0-521-47018-6, doi:10.1017/cbo9780511546617.
- J. Mashreghi, *Representation Theorems in Hardy Spaces*, Cambridge University Press, 2009,
  ISBN 978-0-521-51768-3, doi:10.1017/cbo9780511814525.
-/

open MeasureTheory Filter Topology Set Metric InnerProductSpace
open scoped ENNReal NNReal RealInnerProductSpace FourierTransform SchwartzMap

namespace PaperLib.Analysis.Complex

public section

noncomputable section

/-- Upper half-plane Poisson kernel
$P_w(t) = \frac{1}{\pi} \frac{\mathrm{Im}\, w}{(\mathrm{Re}\, w - t)^2 + (\mathrm{Im}\, w)^2}$. -/
@[expose] def poissonKernelUHP (w : ℂ) (t : ℝ) : ℝ :=
  (1 / Real.pi) * (w.im / ((w.re - t) ^ 2 + w.im ^ 2))

/-- Equational lemma for `PaperLib.Analysis.Complex.poissonKernelUHP`. -/
theorem poissonKernelUHP_def (w : ℂ) (t : ℝ) :
    poissonKernelUHP w t = (1 / Real.pi) * (w.im / ((w.re - t) ^ 2 + w.im ^ 2)) := rfl

/-- Upper half-plane conjugate Poisson kernel
$Q_w(t) = \frac{1}{\pi} \frac{\mathrm{Re}\, w - t}{(\mathrm{Re}\, w - t)^2 + (\mathrm{Im}\, w)^2}$.
-/
@[expose] def conjPoissonKernelUHP (w : ℂ) (t : ℝ) : ℝ :=
  (1 / Real.pi) * ((w.re - t) / ((w.re - t) ^ 2 + w.im ^ 2))

/-- Equational lemma for `PaperLib.Analysis.Complex.conjPoissonKernelUHP`. -/
theorem conjPoissonKernelUHP_def (w : ℂ) (t : ℝ) :
    conjPoissonKernelUHP w t = (1 / Real.pi) * ((w.re - t) / ((w.re - t) ^ 2 + w.im ^ 2)) := rfl

/-- Harmonic measure of a boundary set $E \subseteq \mathbb{R}$ in $\mathbb{C}_+$ at $w$. -/
@[expose] def harmonicMeasureUHP (E : Set ℝ) (w : ℂ) : ℝ :=
  ∫ t in E, poissonKernelUHP w t

/-- Equational lemma for `PaperLib.Analysis.Complex.harmonicMeasureUHP`. -/
theorem harmonicMeasureUHP_def (E : Set ℝ) (w : ℂ) :
    harmonicMeasureUHP E w = ∫ t in E, poissonKernelUHP w t := rfl

/-- Carleson tent over $[a, b] \subset \mathbb{R}$ in $\mathbb{C}_+$. -/
@[expose] def carlesonTent (a b : ℝ) : Set ℂ :=
  {z : ℂ | a ≤ z.re ∧ z.re ≤ b ∧ 0 < z.im ∧ z.im ≤ b - a}

/-- Equational lemma for `PaperLib.Analysis.Complex.carlesonTent`. -/
theorem carlesonTent_def (a b : ℝ) :
    carlesonTent a b = {z : ℂ | a ≤ z.re ∧ z.re ≤ b ∧ 0 < z.im ∧ z.im ≤ b - a} := rfl

/-- Carleson measure condition on $\mathbb{C}_+$ with constant $C \ge 0$. -/
@[expose] def IsCarlesonMeasureUHP (μ : Measure ℂ) (C : ℝ) : Prop :=
  0 ≤ C ∧ μ {z : ℂ | z.im ≤ 0} = 0 ∧
    ∀ a b : ℝ, a < b → μ (carlesonTent a b) ≤ ENNReal.ofReal (C * (b - a))

/-- Equational lemma for `PaperLib.Analysis.Complex.IsCarlesonMeasureUHP`. -/
theorem isCarlesonMeasureUHP_def (μ : Measure ℂ) (C : ℝ) :
    IsCarlesonMeasureUHP μ C ↔
      0 ≤ C ∧ μ {z : ℂ | z.im ≤ 0} = 0 ∧
        ∀ a b : ℝ, a < b → μ (carlesonTent a b) ≤ ENNReal.ofReal (C * (b - a)) := Iff.rfl

/-- The one-dimensional Hilbert transform on $L^2(\mathbb{R}, \mathbb{C})$, realized as the
1D Riesz transform `TauCeti.rieszTransform ℂ (1 : ℝ)`. -/
@[expose] def hilbertTransform1D :
    Lp ℂ 2 (volume : Measure ℝ) →L[ℂ] Lp ℂ 2 (volume : Measure ℝ) :=
  TauCeti.rieszTransform ℂ (1 : ℝ)

/-- Equational lemma for `PaperLib.Analysis.Complex.hilbertTransform1D`. -/
theorem hilbertTransform1D_def :
    hilbertTransform1D = TauCeti.rieszTransform ℂ (1 : ℝ) := rfl

end

end

/-! ### Section 1: Basic kernel facts and 1D Hilbert kernel representation -/

private lemma poissonKernelUHP_pos {w : ℂ} (hw : 0 < w.im) (t : ℝ) :
    0 < poissonKernelUHP w t := by
  unfold poissonKernelUHP; positivity

public section

/-- Pointwise upper bound $P_w(t) \le 1 / (\pi \,\mathrm{Im}\, w)$ on $\mathbb{C}_+$. -/
theorem poissonKernelUHP_le {w : ℂ} (hw : 0 < w.im) (t : ℝ) :
    poissonKernelUHP w t ≤ 1 / (Real.pi * w.im) := by
  unfold poissonKernelUHP
  have hdiv : w.im / ((w.re - t) ^ 2 + w.im ^ 2) ≤ w.im / w.im ^ 2 :=
    div_le_div_of_nonneg_left hw.le (sq_pos_of_pos hw) (by nlinarith [sq_nonneg (w.re - t)])
  calc (1 / Real.pi) * (w.im / ((w.re - t) ^ 2 + w.im ^ 2))
      ≤ (1 / Real.pi) * (w.im / w.im ^ 2) := by gcongr
    _ = 1 / (Real.pi * w.im) := by field_simp

end

private lemma poissonKernelUHP_eq_scaled (w : ℂ) (hw : 0 < w.im) (t : ℝ) :
    poissonKernelUHP w t = (1 / (Real.pi * w.im)) * (1 + (w.im⁻¹ * (t - w.re)) ^ 2)⁻¹ := by
  unfold poissonKernelUHP
  have hne : w.im ≠ 0 := hw.ne'
  field_simp; ring

public section

/-- Integrability of the upper half-plane Poisson kernel. -/
theorem integrable_poissonKernelUHP {w : ℂ} (hw : 0 < w.im) :
    Integrable (poissonKernelUHP w) := by
  have h1 : Integrable (fun t : ℝ ↦ (1 + (w.im⁻¹ * (t - w.re)) ^ 2)⁻¹) :=
    ((integrable_inv_one_add_sq.comp_mul_left' (inv_ne_zero hw.ne')).comp_sub_right w.re)
  exact (h1.const_mul (1 / (Real.pi * w.im))).congr
    (.of_forall fun t ↦ (poissonKernelUHP_eq_scaled w hw t).symm)

/-- Membership characterization for `PaperLib.Analysis.Complex.carlesonTent`. -/
@[simp]
theorem mem_carlesonTent {a b : ℝ} {z : ℂ} :
    z ∈ carlesonTent a b ↔ a ≤ z.re ∧ z.re ≤ b ∧ 0 < z.im ∧ z.im ≤ b - a := Iff.rfl

/-- Harmonic measure of the empty set vanishes. -/
@[simp]
theorem harmonicMeasureUHP_empty (w : ℂ) : harmonicMeasureUHP ∅ w = 0 := by
  simp [harmonicMeasureUHP]

/-- Nonnegativity of the upper half-plane Poisson kernel. -/
theorem poissonKernelUHP_nonneg {w : ℂ} (hw : 0 < w.im) (t : ℝ) :
    0 ≤ poissonKernelUHP w t :=
  (poissonKernelUHP_pos hw t).le

/-- The upper half-plane Poisson kernel has total mass $1$. -/
theorem integral_poissonKernelUHP {w : ℂ} (hw : 0 < w.im) :
    ∫ t : ℝ, poissonKernelUHP w t = 1 := by
  simp_rw [poissonKernelUHP_eq_scaled w hw]
  rw [integral_const_mul, integral_sub_right_eq_self (fun t ↦ (1 + (w.im⁻¹ * t) ^ 2)⁻¹),
    Measure.integral_comp_mul_left (fun t ↦ (1 + t ^ 2)⁻¹) w.im⁻¹,
    integral_univ_inv_one_add_sq, inv_inv, abs_of_pos hw, smul_eq_mul]
  field_simp

/-- Harmonic measure in $\mathbb{C}_+$ is nonnegative. -/
theorem harmonicMeasureUHP_nonneg (E : Set ℝ) {w : ℂ} (hw : 0 < w.im) :
    0 ≤ harmonicMeasureUHP E w :=
  setIntegral_nonneg_of_ae (.of_forall fun t ↦ poissonKernelUHP_nonneg hw t)

/-- Harmonic measure in $\mathbb{C}_+$ is at most $1$. -/
theorem harmonicMeasureUHP_le_one (E : Set ℝ) {w : ℂ} (hw : 0 < w.im) :
    harmonicMeasureUHP E w ≤ 1 := by
  calc harmonicMeasureUHP E w
      = ∫ t in E, poissonKernelUHP w t := rfl
    _ ≤ ∫ t : ℝ, poissonKernelUHP w t :=
        setIntegral_le_integral (integrable_poissonKernelUHP hw)
          (.of_forall fun t ↦ poissonKernelUHP_nonneg hw t)
    _ = 1 := integral_poissonKernelUHP hw

/-- Singular integral representation of the 1D Hilbert transform away from a compact support. -/
theorem ae_hilbertTransform1D_eq_integral (f : Lp ℂ 2 (volume : Measure ℝ)) {s : Set ℝ}
    (hs : IsCompact s) (hf : ∀ᵐ x, x ∉ s → f x = 0) :
    ∀ᵐ x, x ∉ s → hilbertTransform1D f x = (1 / Real.pi : ℂ) * ∫ y : ℝ, f y / ((x : ℂ) - y) := by
  have hconst : TauCeti.rieszConst ℝ = 1 / Real.pi := by
    rw [TauCeti.rieszConst_def, Module.finrank_self]; norm_num [Real.Gamma_one]
  filter_upwards [TauCeti.ae_rieszTransform_eq_integral (E := ℝ) (F := ℂ) (1 : ℝ) f hs hf]
    with x hx hxs
  rw [hilbertTransform1D, hx hxs, ← integral_const_mul]
  refine integral_congr_ae (.of_forall fun y ↦ ?_)
  dsimp only
  rw [TauCeti.rieszKernel_apply, hconst, Module.finrank_self, Complex.real_smul]
  simp only [RCLike.inner_apply, conj_trivial, Real.norm_eq_abs, one_mul]
  rw [show (1 : ℕ) + 1 = 2 by rfl, sq_abs]
  by_cases hxy : x = y
  · subst hxy; simp
  · have hne : (x : ℂ) - (y : ℂ) ≠ 0 := sub_ne_zero.2 (Complex.ofReal_injective.ne hxy)
    push_cast; field_simp

end

public section

/-- Tail integral bound for the upper half-plane Poisson kernel outside
$[\mathrm{Re}\, w - K\,\mathrm{Im}\, w, \mathrm{Re}\, w + K\,\mathrm{Im}\, w]$. -/
theorem poissonKernelUHP_tail_bound {w : ℂ} (hw : 0 < w.im) {K : ℝ} (hK : 0 < K) :
    ∫ t in (Set.Icc (w.re - K * w.im) (w.re + K * w.im))ᶜ, poissonKernelUHP w t ≤
      2 / (Real.pi * K) := by
  set a := w.re - K * w.im
  set b := w.re + K * w.im
  have hab : a ≤ b := by dsimp [a, b]; nlinarith
  have hderiv : ∀ t ∈ Set.uIcc a b,
      HasDerivAt (fun x : ℝ ↦ (1 / Real.pi) * Real.arctan ((x - w.re) / w.im))
        (poissonKernelUHP w t) t := fun t _ ↦ by
    have h1 : HasDerivAt (fun x : ℝ ↦ (x - w.re) / w.im) (1 / w.im) t :=
      ((hasDerivAt_id t).sub_const w.re).div_const w.im
    have h2 : HasDerivAt (fun x : ℝ ↦ Real.arctan ((x - w.re) / w.im))
        ((1 + ((t - w.re) / w.im) ^ 2)⁻¹ * (1 / w.im)) t := by
      simpa only [Function.comp_def, one_div] using
        (Real.hasDerivAt_arctan ((t - w.re) / w.im)).comp t h1
    convert h2.const_mul (1 / Real.pi) using 1
    rw [poissonKernelUHP_eq_scaled w hw t, div_eq_inv_mul]; ring
  have hint_all := integrable_poissonKernelUHP hw
  have hIcc : ∫ t in Set.Icc a b, poissonKernelUHP w t = (2 / Real.pi) * Real.arctan K := by
    rw [MeasureTheory.integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hab,
      intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
        (hint_all.integrableOn.intervalIntegrable)]
    rw [show (b - w.re) / w.im = K by dsimp [b]; field_simp; ring,
      show (a - w.re) / w.im = -K by dsimp [a]; field_simp; ring, Real.arctan_neg]
    ring
  have hsplit := integral_add_compl (s := Set.Icc a b) measurableSet_Icc hint_all
  have hcompl : ∫ t in (Set.Icc a b)ᶜ, poissonKernelUHP w t = (2 / Real.pi) * Real.arctan K⁻¹ := by
    rw [Real.arctan_inv_of_pos hK,
      show ∫ t in (Set.Icc a b)ᶜ, poissonKernelUHP w t = 1 - (2 / Real.pi) * Real.arctan K by
        linarith [integral_poissonKernelUHP hw]]
    field_simp
  rw [hcompl]
  calc (2 / Real.pi) * Real.arctan K⁻¹
      ≤ (2 / Real.pi) * K⁻¹ := by gcongr; exact Real.arctan_le_self (inv_nonneg.2 hK.le)
    _ = 2 / (Real.pi * K) := by rw [div_eq_mul_inv, div_eq_mul_inv, mul_inv, mul_assoc]

end

/-! ### Section 2: Fourier–Poisson–Hilbert $L^2$ convergence bridge -/

private noncomputable def expDecaySymbol (y : ℝ) (ξ : ℝ) : ℂ :=
  (Real.exp (-(2 * Real.pi * y * |ξ|)) : ℂ)

private noncomputable def conjDecaySymbol (y : ℝ) (ξ : ℝ) : ℂ :=
  TauCeti.rieszSymbol (1 : ℝ) ξ * expDecaySymbol y ξ

private lemma norm_expDecaySymbol_le {y : ℝ} (hy : 0 < y) (ξ : ℝ) :
    ‖expDecaySymbol y ξ‖ ≤ 1 := by
  rw [expDecaySymbol, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
  exact Real.exp_le_one_iff.2 (neg_nonpos.2 (by positivity))

private lemma integrable_expDecaySymbol {y : ℝ} (hy : 0 < y) :
    Integrable (expDecaySymbol y) := by
  refine (TauCeti.integrable_exp_mul_I_mul_exp_neg_mul_abs
      (a := 2 * Real.pi * y) (by positivity) 0).congr
    (.of_forall fun ξ ↦ ?_)
  simp [expDecaySymbol, mul_assoc]

private lemma memLp_top_expDecaySymbol {y : ℝ} (hy : 0 < y) :
    MemLp (expDecaySymbol y) ∞ (volume : Measure ℝ) :=
  memLp_top_of_bound (by unfold expDecaySymbol; fun_prop) 1 (.of_forall (norm_expDecaySymbol_le hy))

private lemma integrable_conjDecaySymbol {y : ℝ} (hy : 0 < y) :
    Integrable (conjDecaySymbol y) := by
  refine (integrable_expDecaySymbol hy).norm.mono'
    ((TauCeti.measurable_rieszSymbol (1 : ℝ)).aestronglyMeasurable.mul
      (integrable_expDecaySymbol hy).aestronglyMeasurable) (.of_forall fun ξ ↦ ?_)
  rw [conjDecaySymbol, norm_mul]
  have h1 := TauCeti.norm_rieszSymbol_le (1 : ℝ) ξ
  rw [Real.norm_eq_abs, abs_one] at h1
  exact mul_le_of_le_one_left (norm_nonneg _) h1

private lemma memLp_top_conjDecaySymbol {y : ℝ} (hy : 0 < y) :
    MemLp (conjDecaySymbol y) ∞ (volume : Measure ℝ) := by
  refine memLp_top_of_bound
    ((TauCeti.measurable_rieszSymbol (1 : ℝ)).aestronglyMeasurable.mul
      (integrable_expDecaySymbol hy).aestronglyMeasurable) 1 (.of_forall fun ξ ↦ ?_)
  rw [conjDecaySymbol, norm_mul]
  have h1 := TauCeti.norm_rieszSymbol_le (1 : ℝ) ξ
  rw [Real.norm_eq_abs, abs_one] at h1
  exact (mul_le_of_le_one_left (norm_nonneg _) h1).trans (norm_expDecaySymbol_le hy ξ)

private lemma fourierInv_expDecaySymbol {y : ℝ} (hy : 0 < y) (u : ℝ) :
    𝓕⁻ (expDecaySymbol y) u = (((1 / Real.pi) * (y / (u ^ 2 + y ^ 2)) : ℝ) : ℂ) := by
  rw [Real.fourierInv_eq']
  have h1 : (∫ v : ℝ, Complex.exp ((↑(2 * Real.pi * inner ℝ v u) : ℂ) * Complex.I) •
      expDecaySymbol y v) =
      ∫ ξ : ℝ, Complex.exp (((2 * Real.pi * u : ℝ) : ℂ) * ξ * Complex.I) *
        (Real.exp (-(2 * Real.pi * y * |ξ|)) : ℂ) := by
    refine integral_congr_ae (.of_forall fun ξ ↦ ?_)
    dsimp only; rw [smul_eq_mul, expDecaySymbol]
    congr 2; simp only [RCLike.inner_apply, conj_trivial]; push_cast; ring
  rw [h1, TauCeti.integral_exp_mul_I_mul_exp_neg_mul_abs (a := 2 * Real.pi * y) (by positivity)]
  congr 1; field_simp; ring

private lemma fourierInv_conjDecaySymbol {y : ℝ} (hy : 0 < y) (u : ℝ) :
    𝓕⁻ (conjDecaySymbol y) u = (((1 / Real.pi) * (u / (u ^ 2 + y ^ 2)) : ℝ) : ℂ) := by
  rw [Real.fourierInv_eq']
  set a : ℝ := 2 * Real.pi * y
  set b : ℝ := 2 * Real.pi * u
  have ha : 0 < a := by dsimp [a]; positivity
  set g : ℝ → ℂ := fun ξ ↦ TauCeti.rieszSymbol (1 : ℝ) ξ *
      (Complex.exp ((b : ℂ) * ξ * Complex.I) * (Real.exp (-(a * |ξ|)) : ℂ))
  have hrew : (fun v : ℝ ↦ Complex.exp ((↑(2 * Real.pi * inner ℝ v u) : ℂ) * Complex.I) •
      conjDecaySymbol y v) = g := by
    funext ξ
    rw [smul_eq_mul, conjDecaySymbol, expDecaySymbol]
    dsimp [g]
    have hexp : ((↑(2 * Real.pi * (u * starRingEnd ℝ ξ)) : ℂ) * Complex.I) =
        (b : ℂ) * (ξ : ℂ) * Complex.I := by
      simp only [conj_trivial, b]; push_cast; ring
    rw [hexp]; simp only [a]; ring
  rw [hrew]
  have hg_int : Integrable g := by
    refine (integrable_expDecaySymbol hy).norm.mono'
      ((TauCeti.measurable_rieszSymbol (1 : ℝ)).aestronglyMeasurable.mul
        (by fun_prop : Measurable fun ξ : ℝ ↦
          Complex.exp ((b : ℂ) * ξ * Complex.I) * (Real.exp (-(a * |ξ|)) : ℂ)).aestronglyMeasurable)
      (.of_forall fun ξ ↦ ?_)
    dsimp [g, expDecaySymbol]
    rw [norm_mul, norm_mul,
      show (b : ℂ) * (ξ : ℂ) * Complex.I = ((b * ξ : ℝ) : ℂ) * Complex.I by push_cast; rfl,
      Complex.norm_exp_ofReal_mul_I (b * ξ), one_mul]
    have h1 := TauCeti.norm_rieszSymbol_le (1 : ℝ) ξ
    rw [Real.norm_eq_abs, abs_one] at h1
    rw [show -(a * |ξ|) = -(2 * Real.pi * y * |ξ|) by dsimp [a]]
    exact mul_le_of_le_one_left (norm_nonneg _) h1
  rw [← intervalIntegral.integral_Iic_add_Ioi (b := (0 : ℝ))
    hg_int.integrableOn hg_int.integrableOn]
  have hIic : ∫ ξ in Iic (0 : ℝ), g ξ =
      Complex.I * ∫ ξ in Iic (0 : ℝ), Complex.exp (((a : ℂ) + b * Complex.I) * ξ) := by
    rw [← integral_const_mul]
    refine setIntegral_congr_ae measurableSet_Iic ?_
    filter_upwards [Measure.ae_ne volume (0 : ℝ)] with ξ hξ0 hξ
    have hneg : ξ < 0 := lt_of_le_of_ne (mem_Iic.1 hξ) hξ0
    have hrs : TauCeti.rieszSymbol (1 : ℝ) ξ = Complex.I := by
      rw [TauCeti.rieszSymbol_apply]
      simp only [RCLike.inner_apply, conj_trivial, one_mul, Real.norm_eq_abs, abs_of_neg hneg,
        div_neg, div_self hneg.ne, Complex.ofReal_neg, Complex.ofReal_one]
      ring
    dsimp [g]
    rw [hrs, abs_of_neg hneg, Complex.ofReal_exp, ← Complex.exp_add]
    congr 2; push_cast; ring
  have hIoi : ∫ ξ in Ioi (0 : ℝ), g ξ =
      (-Complex.I) * ∫ ξ in Ioi (0 : ℝ), Complex.exp ((-(a : ℂ) + b * Complex.I) * ξ) := by
    rw [← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun ξ hξ ↦ ?_
    have hpos : 0 < ξ := mem_Ioi.1 hξ
    have hrs : TauCeti.rieszSymbol (1 : ℝ) ξ = -Complex.I := by
      rw [TauCeti.rieszSymbol_apply]
      simp only [RCLike.inner_apply, conj_trivial, one_mul, Real.norm_eq_abs, abs_of_pos hpos,
        div_self hpos.ne', Complex.ofReal_one, mul_one]
    dsimp [g]
    rw [hrs, abs_of_pos hpos, Complex.ofReal_exp, ← Complex.exp_add]
    congr 2; push_cast; ring
  have hre₁ : 0 < ((a : ℂ) + b * Complex.I).re := by simp [ha]
  have hre₂ : (-(a : ℂ) + b * Complex.I).re < 0 := by simp [ha]
  rw [hIic, hIoi, integral_exp_mul_complex_Iic hre₁, integral_exp_mul_complex_Ioi hre₂]
  have hne₁ : (a : ℂ) + b * Complex.I ≠ 0 := fun h ↦ hre₁.ne' (by rw [h]; simp)
  have hne₂ : -(a : ℂ) + b * Complex.I ≠ 0 := fun h ↦ hre₂.ne (by rw [h]; simp)
  have hprod : ((a : ℂ) + b * Complex.I) * (-(a : ℂ) + b * Complex.I) =
      -((a : ℂ) ^ 2 + (b : ℂ) ^ 2) := by
    linear_combination ((b : ℂ) ^ 2) * Complex.I_sq
  have hsum : Complex.I * (1 / ((a : ℂ) + b * Complex.I)) +
      (-Complex.I) * (-1 / (-(a : ℂ) + b * Complex.I)) =
      (2 * (b : ℂ)) / ((a : ℂ) ^ 2 + (b : ℂ) ^ 2) := by
    have hden : (a : ℂ) ^ 2 + (b : ℂ) ^ 2 ≠ 0 := by
      have hpos : (0 : ℝ) < a ^ 2 + b ^ 2 := by positivity
      exact_mod_cast hpos.ne'
    have h1 : Complex.I * (1 / ((a : ℂ) + b * Complex.I)) +
        (-Complex.I) * (-1 / (-(a : ℂ) + b * Complex.I)) =
        Complex.I / ((a : ℂ) + b * Complex.I) + Complex.I / (-(a : ℂ) + b * Complex.I) := by ring
    rw [h1, div_add_div _ _ hne₁ hne₂, hprod, div_eq_div_iff (neg_ne_zero.2 hden) hden]
    linear_combination (2 * (b : ℂ) * ((a : ℂ) ^ 2 + (b : ℂ) ^ 2)) * Complex.I_sq
  have hsim : (2 * (b : ℂ)) / ((a : ℂ) ^ 2 + (b : ℂ) ^ 2) =
      (((1 / Real.pi) * (u / (u ^ 2 + y ^ 2)) : ℝ) : ℂ) := by
    have hpos : (0 : ℝ) < u ^ 2 + y ^ 2 := by positivity
    have hden : (u : ℂ) ^ 2 + (y : ℂ) ^ 2 ≠ 0 := by exact_mod_cast hpos.ne'
    have hsqab : (a : ℂ) ^ 2 + (b : ℂ) ^ 2 =
        (4 * (Real.pi : ℂ) ^ 2) * ((u : ℂ) ^ 2 + (y : ℂ) ^ 2) := by
      dsimp [a, b]; push_cast; ring
    have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 Real.pi_ne_zero
    rw [hsqab]; dsimp [b]; push_cast; field_simp; ring
  convert hsum.trans hsim using 2 <;> simp

private lemma continuous_kernel_profile {y : ℝ} (hy : 0 < y) {num : ℝ → ℝ} (hnum : Continuous num) :
    Continuous (fun u : ℝ ↦ (((1 / Real.pi) * (num u / (u ^ 2 + y ^ 2)) : ℝ) : ℂ)) :=
  Complex.continuous_ofReal.comp
    (continuous_const.mul (hnum.div
      ((continuous_pow 2).add continuous_const) fun u ↦ (by positivity : u ^ 2 + y ^ 2 ≠ 0)))

private lemma memLp_two_kernel_profile {y : ℝ} (hy : 0 < y) {num : ℝ → ℝ}
    (hnum : Continuous num) (hsq : ∀ u : ℝ, num u ^ 2 ≤ u ^ 2 + y ^ 2) :
    MemLp (fun u : ℝ ↦ (((1 / Real.pi) * (num u / (u ^ 2 + y ^ 2)) : ℝ) : ℂ)) 2
      (volume : Measure ℝ) := by
  have hcont := continuous_kernel_profile hy hnum
  refine (memLp_two_iff_integrable_sq_norm hcont.aestronglyMeasurable).2 ?_
  have hint : Integrable (fun u : ℝ ↦ (1 + (y⁻¹ * u) ^ 2)⁻¹) :=
    integrable_inv_one_add_sq.comp_mul_left' (inv_ne_zero hy.ne')
  refine (hint.const_mul (1 / (Real.pi * y) ^ 2)).mono'
    (hcont.norm.pow 2).aestronglyMeasurable (.of_forall fun u ↦ ?_)
  rw [Real.norm_of_nonneg (sq_nonneg _), Complex.norm_real, Real.norm_eq_abs, sq_abs]
  have hpos : 0 < u ^ 2 + y ^ 2 := by positivity
  have h1 : (num u / (u ^ 2 + y ^ 2)) ^ 2 ≤ (u ^ 2 + y ^ 2)⁻¹ := by
    rw [div_pow, inv_eq_one_div, div_le_div_iff₀ (sq_pos_of_pos hpos) hpos]
    nlinarith [hsq u]
  have h2 : (u ^ 2 + y ^ 2)⁻¹ = (y ^ 2)⁻¹ * (1 + (y⁻¹ * u) ^ 2)⁻¹ := by
    have hne : y ≠ 0 := hy.ne'; field_simp; ring
  calc (1 / Real.pi * (num u / (u ^ 2 + y ^ 2))) ^ 2
      = (1 / Real.pi) ^ 2 * (num u / (u ^ 2 + y ^ 2)) ^ 2 := by ring
    _ ≤ (1 / Real.pi) ^ 2 * (u ^ 2 + y ^ 2)⁻¹ := by gcongr
    _ = 1 / (Real.pi * y) ^ 2 * (1 + (y⁻¹ * u) ^ 2)⁻¹ := by rw [h2]; ring

private lemma coeFn_fourierMultiplierCLM_eq_conv_schwartz {m K : ℝ → ℂ}
    (hm_int : Integrable m) (hm_top : MemLp m ∞ (volume : Measure ℝ))
    (hK : ∀ u, K u = 𝓕⁻ m u) (hK_cont : Continuous K) (hK_two : MemLp K 2 (volume : Measure ℝ))
    (φ : 𝓢(ℝ, ℂ)) :
    Lp.fourierMultiplierCLM ℂ (hm_top.toLp m) (φ.toLp 2) =ᵐ[volume]
      fun x : ℝ ↦ ∫ t : ℝ, K (x - t) * φ t := by
  have hF_ae : ∀ ψ : 𝓢(ℝ, ℂ),
      (𝓕 (ψ.toLp 2) : Lp ℂ 2 (volume : Measure ℝ)) =ᵐ[volume] ⇑(𝓕 ψ : 𝓢(ℝ, ℂ)) := fun ψ ↦ by
    rw [SchwartzMap.toLp_fourier_eq]
    exact (𝓕 ψ).coeFn_toLp (p := 2) (by norm_num) volume
  set c : ℝ → ℂ := fun x ↦ ∫ t : ℝ, K (x - t) * φ t
  have hc_fourier : ∀ x : ℝ, c x = ∫ ξ : ℝ,
      Complex.exp (((2 * Real.pi * x * ξ : ℝ) : ℂ) * Complex.I) * (m ξ * 𝓕 φ ξ) := by
    intro x
    have hFub : Integrable (fun p : ℝ × ℝ ↦
        Complex.exp (((2 * Real.pi * (x - p.1) * p.2 : ℝ) : ℂ) * Complex.I) *
          (m p.2 * φ p.1)) (volume.prod volume) := by
      refine (φ.integrable.norm.mul_prod hm_int.norm).mono'
        ((by fun_prop : Measurable fun p : ℝ × ℝ ↦
          Complex.exp
            (((2 * Real.pi * (x - p.1) * p.2 : ℝ) : ℂ) * Complex.I)).aestronglyMeasurable.mul
          (hm_int.aestronglyMeasurable.comp_snd.mul φ.integrable.aestronglyMeasurable.comp_fst))
        (.of_forall fun p ↦ by
          rw [norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul, norm_mul, mul_comm])
    have h1 : c x = ∫ t : ℝ, ∫ ξ : ℝ,
        Complex.exp (((2 * Real.pi * (x - t) * ξ : ℝ) : ℂ) * Complex.I) * (m ξ * φ t) := by
      refine integral_congr_ae (.of_forall fun t ↦ ?_)
      dsimp only
      rw [hK (x - t), Real.fourierInv_eq', ← integral_mul_const]
      refine integral_congr_ae (.of_forall fun ξ ↦ ?_)
      dsimp only; rw [smul_eq_mul]
      have hmul : (2 * Real.pi * (inner ℝ ξ (x - t) : ℝ) : ℝ) = 2 * Real.pi * (x - t) * ξ := by
        simp only [RCLike.inner_apply, conj_trivial]; ring
      rw [hmul, mul_assoc]
    rw [h1, integral_integral_swap hFub]
    refine integral_congr_ae (.of_forall fun ξ ↦ ?_)
    dsimp only
    rw [SchwartzMap.fourier_coe, Real.fourier_eq', ← mul_assoc, ← integral_const_mul]
    refine integral_congr_ae (.of_forall fun t ↦ ?_)
    dsimp only; rw [smul_eq_mul]
    have hexp : Complex.exp (((2 * Real.pi * (x - t) * ξ : ℝ) : ℂ) * Complex.I) =
        Complex.exp (((2 * Real.pi * x * ξ : ℝ) : ℂ) * Complex.I) *
          Complex.exp ((↑(-2 * Real.pi * inner ℝ t ξ) : ℂ) * Complex.I) := by
      rw [← Complex.exp_add]; congr 1
      simp only [RCLike.inner_apply, conj_trivial]; push_cast; ring
    rw [hexp]; ring
  have hKm_cont : Continuous (fun p : ℝ × ℝ ↦ K (p.1 - p.2) * φ p.2) :=
    (hK_cont.comp (continuous_fst.sub continuous_snd)).mul (φ.continuous.comp continuous_snd)
  have hc_meas : AEStronglyMeasurable c (volume : Measure ℝ) :=
    hKm_cont.aestronglyMeasurable.integral_prod_right'
  have hc_memLp : MemLp c 2 (volume : Measure ℝ) := by
    rw [memLp_iff_eLpNorm_of_ne_zero (by norm_num),
      eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) (by norm_num) hc_meas]
    have hphi1 : ∫⁻ t : ℝ, ‖φ t‖ₑ < ⊤ := hasFiniteIntegral_iff_eNorm.1 φ.integrable.2
    have hK2 : ∫⁻ u : ℝ, ‖K u‖ₑ ^ (2 : ℝ) < ⊤ := by
      have h := hK_two.eLpNorm_lt_top
      rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) (by norm_num)
        hK_two.aestronglyMeasurable] at h
      exact (ENNReal.rpow_lt_top_iff_of_pos (by norm_num : (0 : ℝ) < 1 / 2)).1 (by simpa using h)
    have hK_aem : AEMeasurable (fun p : ℝ × ℝ ↦ ‖K (p.1 - p.2)‖ₑ ^ (2 : ℝ) * ‖φ p.2‖ₑ)
        (volume.prod volume) :=
      (((hK_cont.comp
          (continuous_fst.sub continuous_snd)).aestronglyMeasurable.eNorm).pow_const _).mul
        (φ.continuous.comp continuous_snd).aestronglyMeasurable.eNorm
    have hpt : ∀ x : ℝ, ‖c x‖ₑ ^ (2 : ℝ) ≤
        (∫⁻ t : ℝ, ‖K (x - t)‖ₑ ^ (2 : ℝ) * ‖φ t‖ₑ) * (∫⁻ t : ℝ, ‖φ t‖ₑ) := fun x ↦ by
      have h1 : ‖c x‖ₑ ≤ ∫⁻ t : ℝ, ‖K (x - t)‖ₑ * ‖φ t‖ₑ :=
        (eNorm_integral_le_lintegral_eNorm _).trans_eq (by simp_rw [eNorm_mul])
      have hhc : (2 : ℝ).HolderConjugate 2 := Real.holderConjugate_iff.2 ⟨by norm_num, by norm_num⟩
      have hcs : ∫⁻ t : ℝ, ‖K (x - t)‖ₑ * ‖φ t‖ₑ ≤
          (∫⁻ t : ℝ, ‖K (x - t)‖ₑ ^ (2 : ℝ) * ‖φ t‖ₑ) ^ ((1 : ℝ) / 2) *
            (∫⁻ t : ℝ, ‖φ t‖ₑ) ^ ((1 : ℝ) / 2) := by
        have hKa : AEMeasurable (fun t : ℝ ↦ ‖K (x - t)‖ₑ * ‖φ t‖ₑ ^ ((1 : ℝ) / 2)) volume :=
          ((hK_cont.comp (continuous_const.sub continuous_id)).aestronglyMeasurable.eNorm).mul
            (φ.continuous.aestronglyMeasurable.eNorm.pow_const ((1 : ℝ) / 2))
        have hKb : AEMeasurable (fun t : ℝ ↦ ‖φ t‖ₑ ^ ((1 : ℝ) / 2)) volume :=
          φ.continuous.aestronglyMeasurable.eNorm.pow_const ((1 : ℝ) / 2)
        have hmul := ENNReal.lintegral_mul_le_Lp_mul_Lq volume hhc hKa hKb
        refine (lintegral_mono fun t ↦ ?_).trans (hmul.trans_eq ?_)
        · rw [Pi.mul_apply, mul_assoc,
            ← ENNReal.rpow_add_of_nonneg (x := ‖φ t‖ₑ) ((1 : ℝ) / 2) ((1 : ℝ) / 2)
              (by norm_num) (by norm_num)]
          norm_num
        · congr 1
          · congr 1; refine lintegral_congr fun t ↦ ?_
            rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num), ← ENNReal.rpow_mul]; norm_num
          · congr 1; refine lintegral_congr fun t ↦ ?_
            rw [← ENNReal.rpow_mul]; norm_num
      calc ‖c x‖ₑ ^ (2 : ℝ)
          ≤ ((∫⁻ t : ℝ, ‖K (x - t)‖ₑ ^ (2 : ℝ) * ‖φ t‖ₑ) ^ ((1 : ℝ) / 2) *
              (∫⁻ t : ℝ, ‖φ t‖ₑ) ^ ((1 : ℝ) / 2)) ^ (2 : ℝ) :=
            ENNReal.rpow_le_rpow (h1.trans hcs) (by norm_num)
        _ = (∫⁻ t : ℝ, ‖K (x - t)‖ₑ ^ (2 : ℝ) * ‖φ t‖ₑ) * (∫⁻ t : ℝ, ‖φ t‖ₑ) := by
            rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num), ← ENNReal.rpow_mul,
              ← ENNReal.rpow_mul]
            norm_num
    have hbound : ∫⁻ x : ℝ, ‖c x‖ₑ ^ (2 : ℝ) ≤
        (∫⁻ t : ℝ, ‖φ t‖ₑ) ^ 2 * ∫⁻ u : ℝ, ‖K u‖ₑ ^ (2 : ℝ) := by
      calc ∫⁻ x : ℝ, ‖c x‖ₑ ^ (2 : ℝ)
          ≤ ∫⁻ x : ℝ, (∫⁻ t : ℝ, ‖K (x - t)‖ₑ ^ (2 : ℝ) * ‖φ t‖ₑ) * (∫⁻ t : ℝ, ‖φ t‖ₑ) :=
            lintegral_mono hpt
        _ = (∫⁻ x : ℝ, ∫⁻ t : ℝ, ‖K (x - t)‖ₑ ^ (2 : ℝ) * ‖φ t‖ₑ) * (∫⁻ t : ℝ, ‖φ t‖ₑ) :=
            lintegral_mul_const'' _ hK_aem.lintegral_prod_right'
        _ = (∫⁻ t : ℝ, ∫⁻ x : ℝ, ‖K (x - t)‖ₑ ^ (2 : ℝ) * ‖φ t‖ₑ) * (∫⁻ t : ℝ, ‖φ t‖ₑ) := by
            congr 1; exact lintegral_lintegral_swap hK_aem
        _ = (∫⁻ t : ℝ, (∫⁻ u : ℝ, ‖K u‖ₑ ^ (2 : ℝ)) * ‖φ t‖ₑ) * (∫⁻ t : ℝ, ‖φ t‖ₑ) := by
            congr 1; refine lintegral_congr fun t ↦ ?_
            have hKt : AEMeasurable (fun x : ℝ ↦ ‖K (x - t)‖ₑ ^ (2 : ℝ)) volume :=
              ((hK_cont.comp (continuous_sub_right t)).aestronglyMeasurable.eNorm).pow_const (2 : ℝ)
            rw [lintegral_mul_const'' _ hKt]
            congr 1; exact lintegral_sub_right_eq_self (fun u ↦ ‖K u‖ₑ ^ (2 : ℝ)) t
        _ = (∫⁻ t : ℝ, ‖φ t‖ₑ) ^ 2 * ∫⁻ u : ℝ, ‖K u‖ₑ ^ (2 : ℝ) := by
            rw [lintegral_const_mul'' _ φ.continuous.aestronglyMeasurable.eNorm, sq]
            ac_rfl
    have hlt : ∫⁻ x : ℝ, ‖c x‖ₑ ^ (2 : ℝ) < ⊤ :=
      lt_of_le_of_lt hbound (ENNReal.mul_lt_top (ENNReal.pow_lt_top hphi1) hK2)
    simpa only [ENNReal.toReal_ofNat, one_div] using
      ENNReal.rpow_lt_top_of_nonneg (by norm_num : (0 : ℝ) ≤ (2 : ℝ)⁻¹) hlt.ne
  have hinner : ∀ g : 𝓢(ℝ, ℂ),
      inner ℂ (g.toLp 2) (Lp.fourierMultiplierCLM ℂ (hm_top.toLp m) (φ.toLp 2)) =
        inner ℂ (g.toLp 2) (hc_memLp.toLp c) := fun g ↦ by
    rw [Lp.inner_fourierMultiplierCLM_apply, L2.inner_def]
    have hFg_ae : (𝓕 (g.toLp 2) : Lp ℂ 2 (volume : Measure ℝ)) =ᵐ[volume] ⇑(𝓕 g : 𝓢(ℝ, ℂ)) :=
      hF_ae g
    have hFφ_ae : (𝓕 (φ.toLp 2) : Lp ℂ 2 (volume : Measure ℝ)) =ᵐ[volume] ⇑(𝓕 φ : 𝓢(ℝ, ℂ)) :=
      hF_ae φ
    have hLHS : ∫ ξ : ℝ, hm_top.toLp m ξ *
        inner ℂ ((𝓕 (g.toLp 2) : Lp ℂ 2 (volume : Measure ℝ)) ξ)
          ((𝓕 (φ.toLp 2) : Lp ℂ 2 (volume : Measure ℝ)) ξ) =
        ∫ ξ : ℝ, m ξ * (star (𝓕 g ξ) * 𝓕 φ ξ) := by
      refine integral_congr_ae ?_
      filter_upwards [hm_top.coeFn_toLp, hFg_ae, hFφ_ae] with ξ h1 h2 h3
      rw [h1, h2, h3, RCLike.inner_apply, starRingEnd_apply, mul_comm (𝓕 φ ξ)]
    have hRHS : ∫ x : ℝ, inner ℂ ((g.toLp 2 : Lp ℂ 2 (volume : Measure ℝ)) x)
        ((hc_memLp.toLp c : Lp ℂ 2 (volume : Measure ℝ)) x) =
        ∫ x : ℝ, star (g x) * c x := by
      refine integral_congr_ae ?_
      filter_upwards [g.coeFn_toLp (p := 2) (by norm_num), hc_memLp.coeFn_toLp] with x h1 h2
      rw [h1, h2, RCLike.inner_apply, starRingEnd_apply, mul_comm (c x)]
    rw [hLHS, hRHS]
    have hB : ∀ᵐ ξ ∂(volume : Measure ℝ), ‖m ξ‖ ≤ (eLpNorm m ∞ volume).toReal := by
      have hne : eLpNorm m ∞ volume ≠ ⊤ := hm_top.eLpNorm_lt_top.ne
      rw [eLpNorm_exponent_top hm_top.aestronglyMeasurable] at hne ⊢
      filter_upwards [ae_le_eLpNormEssSup (f := m) (μ := volume)] with ξ hξ
      have h1 : ‖m ξ‖ₑ ≤ eLpNormEssSup m volume := hξ
      rw [← ofReal_norm] at h1
      exact (ENNReal.ofReal_le_iff_le_toReal hne).1 h1
    have hFub2 : Integrable (fun p : ℝ × ℝ ↦
        star (g p.1) * (Complex.exp (((2 * Real.pi * p.1 * p.2 : ℝ) : ℂ) * Complex.I) *
          (m p.2 * 𝓕 φ p.2))) (volume.prod volume) := by
      have hmφ : Integrable (fun ξ : ℝ ↦ m ξ * 𝓕 φ ξ) := by
        refine ((𝓕 φ).integrable.norm.const_mul (eLpNorm m ∞ volume).toReal).mono'
          (hm_top.aestronglyMeasurable.mul (𝓕 φ).integrable.aestronglyMeasurable) ?_
        filter_upwards [hB] with ξ hξ
        rw [norm_mul]; exact mul_le_mul_of_nonneg_right hξ (norm_nonneg _)
      refine (g.integrable.norm.mul_prod hmφ.norm).mono'
        ((continuous_star.measurable.comp g.continuous.measurable).aestronglyMeasurable.comp_fst.mul
          ((by fun_prop : Measurable fun p : ℝ × ℝ ↦
            Complex.exp (((2 * Real.pi * p.1 * p.2 : ℝ) : ℂ) * Complex.I)).aestronglyMeasurable.mul
            hmφ.aestronglyMeasurable.comp_snd))
        (.of_forall fun p ↦ by
          rw [norm_mul, norm_star, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul])
    calc ∫ ξ : ℝ, m ξ * (star (𝓕 g ξ) * 𝓕 φ ξ)
        = ∫ ξ : ℝ, (∫ x : ℝ, star (g x) *
            (Complex.exp (((2 * Real.pi * x * ξ : ℝ) : ℂ) * Complex.I) * (m ξ * 𝓕 φ ξ))) := by
          refine integral_congr_ae (.of_forall fun ξ ↦ ?_)
          dsimp only
          have hfg : star (𝓕 g ξ) = ∫ x : ℝ, star (g x) *
              Complex.exp (((2 * Real.pi * x * ξ : ℝ) : ℂ) * Complex.I) := by
            rw [SchwartzMap.fourier_coe, Real.fourier_eq', ← starRingEnd_apply, ← integral_conj]
            refine integral_congr_ae (.of_forall fun x ↦ ?_)
            dsimp only; rw [smul_eq_mul, map_mul, ← Complex.exp_conj]
            simp only [RCLike.inner_apply, conj_trivial, map_mul, Complex.conj_ofReal,
              Complex.conj_I]
            rw [starRingEnd_apply, mul_comm]; congr 2; push_cast; ring
          rw [hfg, show m ξ * ((∫ x : ℝ, star (g x) *
              Complex.exp (((2 * Real.pi * x * ξ : ℝ) : ℂ) * Complex.I)) * 𝓕 φ ξ) =
              (∫ x : ℝ, star (g x) *
                Complex.exp (((2 * Real.pi * x * ξ : ℝ) : ℂ) * Complex.I)) * (m ξ * 𝓕 φ ξ) by ring,
            ← integral_mul_const]
          exact integral_congr_ae (.of_forall fun x ↦ by ring)
      _ = ∫ x : ℝ, ∫ ξ : ℝ, star (g x) *
            (Complex.exp (((2 * Real.pi * x * ξ : ℝ) : ℂ) * Complex.I) * (m ξ * 𝓕 φ ξ)) :=
          (integral_integral_swap hFub2).symm
      _ = ∫ x : ℝ, star (g x) * c x :=
          integral_congr_ae
            (.of_forall fun x ↦ by dsimp only; rw [integral_const_mul, hc_fourier x])
  have heq : Lp.fourierMultiplierCLM ℂ (hm_top.toLp m) (φ.toLp 2) = hc_memLp.toLp c := by
    refine ext_inner_left ℂ fun w ↦
      DenseRange.induction_on (SchwartzMap.denseRange_toLpCLM (E := ℝ) (F := ℂ) (p := 2)
        ENNReal.ofNat_ne_top) w
        (isClosed_eq (continuous_id.inner continuous_const) (continuous_id.inner continuous_const))
        hinner
  exact heq ▸ hc_memLp.coeFn_toLp

private lemma coeFn_fourierMultiplierCLM_eq_conv {m K : ℝ → ℂ}
    (hm_int : Integrable m) (hm_top : MemLp m ∞ (volume : Measure ℝ))
    (hK : ∀ u, K u = 𝓕⁻ m u) (hK_cont : Continuous K) (hK_two : MemLp K 2 (volume : Measure ℝ))
    (f : Lp ℂ 2 (volume : Measure ℝ)) :
    Lp.fourierMultiplierCLM ℂ (hm_top.toLp m) f =ᵐ[volume]
      fun x : ℝ ↦ ∫ t : ℝ, K (x - t) * f t := by
  have hKx : ∀ x : ℝ, MemLp (fun t : ℝ ↦ K (x - t)) 2 (volume : Measure ℝ) := fun x ↦
    hK_two.comp_measurePreserving (volume.measurePreserving_sub_left x)
  obtain ⟨u, hu⟩ : ∃ u : ℕ → 𝓢(ℝ, ℂ), Tendsto (fun n ↦ (u n).toLp 2) atTop (𝓝 f) := by
    have hmem : f ∈ closure (Set.range (SchwartzMap.toLpCLM ℂ (E := ℝ) ℂ 2 volume)) :=
      (SchwartzMap.denseRange_toLpCLM (E := ℝ) (F := ℂ) (p := 2) (μ := volume)
        ENNReal.ofNat_ne_top).closure_range ▸ Set.mem_univ f
    obtain ⟨v, hv, hvf⟩ := mem_closure_iff_seq_limit.1 hmem
    choose u hu using hv
    refine ⟨u, ?_⟩
    convert hvf using 2 with n; exact hu n
  obtain ⟨ns, hns, hae⟩ := (tendstoInMeasure_of_tendsto_Lp
    (((Lp.fourierMultiplierCLM ℂ (hm_top.toLp m)).continuous.tendsto f).comp
      hu)).exists_seq_tendsto_ae
  have hsch : ∀ᵐ x ∂(volume : Measure ℝ), ∀ n : ℕ,
      Lp.fourierMultiplierCLM ℂ (hm_top.toLp m) ((u n).toLp 2) x =
        ∫ t : ℝ, K (x - t) * ((u n).toLp 2 : ℝ → ℂ) t :=
    ae_all_iff.2 fun n ↦ by
      filter_upwards [coeFn_fourierMultiplierCLM_eq_conv_schwartz hm_int hm_top hK hK_cont hK_two
        (u n)] with x hx
      rw [hx]
      refine integral_congr_ae ?_
      filter_upwards [(u n).coeFn_toLp (p := 2) (by norm_num) volume] with t ht
      rw [ht]
  filter_upwards [hae, hsch] with x hx hxs
  refine tendsto_nhds_unique hx ?_
  have hpair : ∀ g : Lp ℂ 2 (volume : Measure ℝ),
      (ContinuousLinearMap.lsmul ℂ ℂ : ℂ →L[ℂ] ℂ →L[ℂ] ℂ).lpPairing volume 2 2
        ((hKx x).toLp _) g = ∫ t : ℝ, K (x - t) * g t := fun g ↦ by
    rw [ContinuousLinearMap.lpPairing_eq_integral]
    refine integral_congr_ae ?_
    filter_upwards [(hKx x).coeFn_toLp] with t ht
    rw [ContinuousLinearMap.lsmul_apply, ht, smul_eq_mul]
  simp only [Function.comp_apply, hxs, ← hpair]
  exact ((((ContinuousLinearMap.lsmul ℂ ℂ : ℂ →L[ℂ] ℂ →L[ℂ] ℂ).lpPairing volume 2 2
    ((hKx x).toLp _)).continuous.tendsto f).comp hu).comp hns.tendsto_atTop

private lemma ae_poissonConv_eq_multiplier (f : Lp ℂ 2 (volume : Measure ℝ)) {y : ℝ} (hy : 0 < y) :
    Lp.fourierMultiplierCLM ℂ ((memLp_top_expDecaySymbol hy).toLp _) f =ᵐ[volume]
      fun x : ℝ ↦ ∫ t : ℝ, (poissonKernelUHP ((x : ℂ) + (y : ℂ) * Complex.I) t : ℂ) * f t := by
  have h := coeFn_fourierMultiplierCLM_eq_conv (integrable_expDecaySymbol hy)
    (memLp_top_expDecaySymbol hy) (fun u ↦ (fourierInv_expDecaySymbol hy u).symm)
    (continuous_kernel_profile hy continuous_const)
    (memLp_two_kernel_profile hy continuous_const fun u ↦ by nlinarith [sq_nonneg u]) f
  filter_upwards [h] with x hx
  rw [hx]
  exact integral_congr_ae (.of_forall fun t ↦ by simp [poissonKernelUHP])

private lemma ae_conjPoissonConv_eq_multiplier (f : Lp ℂ 2 (volume : Measure ℝ))
    {y : ℝ} (hy : 0 < y) :
    Lp.fourierMultiplierCLM ℂ ((memLp_top_conjDecaySymbol hy).toLp _) f =ᵐ[volume]
      fun x : ℝ ↦ ∫ t : ℝ, (conjPoissonKernelUHP ((x : ℂ) + (y : ℂ) * Complex.I) t : ℂ) * f t := by
  have h := coeFn_fourierMultiplierCLM_eq_conv (integrable_conjDecaySymbol hy)
    (memLp_top_conjDecaySymbol hy) (fun u ↦ (fourierInv_conjDecaySymbol hy u).symm)
    (continuous_kernel_profile hy continuous_id)
    (memLp_two_kernel_profile hy continuous_id fun u ↦ le_add_of_nonneg_right (sq_nonneg y)) f
  filter_upwards [h] with x hx
  rw [hx]
  exact integral_congr_ae (.of_forall fun t ↦ by simp [conjPoissonKernelUHP])

private lemma integrable_poissonKernel_mul_Lp (f : Lp ℂ 2 (volume : Measure ℝ))
    (x : ℝ) {y : ℝ} (hy : 0 < y) :
    Integrable (fun t : ℝ ↦
      (poissonKernelUHP ((x : ℂ) + (y : ℂ) * Complex.I) t : ℂ) * f t) := by
  have hK : MemLp (fun t : ℝ ↦ (poissonKernelUHP ((x : ℂ) + (y : ℂ) * Complex.I) t : ℂ)) 2 volume :=
    ((memLp_two_kernel_profile hy continuous_const
        fun u ↦ le_add_of_nonneg_left (sq_nonneg u)).comp_measurePreserving
      (volume.measurePreserving_sub_left x)).ae_eq (.of_forall fun t ↦ by simp [poissonKernelUHP])
  exact hK.integrable_mul (Lp.memLp f)

private lemma integrable_conjKernel_mul_Lp (f : Lp ℂ 2 (volume : Measure ℝ))
    (x : ℝ) {y : ℝ} (hy : 0 < y) :
    Integrable (fun t : ℝ ↦
      (conjPoissonKernelUHP ((x : ℂ) + (y : ℂ) * Complex.I) t : ℂ) * f t) := by
  have hK : MemLp (fun t : ℝ ↦ (conjPoissonKernelUHP ((x : ℂ) + (y : ℂ) * Complex.I) t : ℂ)) 2
      volume :=
    ((memLp_two_kernel_profile hy continuous_id
        fun u ↦ le_add_of_nonneg_right (sq_nonneg y)).comp_measurePreserving
      (volume.measurePreserving_sub_left x)).ae_eq
      (.of_forall fun t ↦ by simp [conjPoissonKernelUHP])
  exact hK.integrable_mul (Lp.memLp f)

private lemma cauchyReal_sign_eq (f : Lp ℂ 2 (volume : Measure ℝ)) (x : ℝ) {y : ℝ} (hy : 0 < y)
    (s : ℝ) (hs : s ^ 2 = 1) :
    -(∫ t : ℝ, (conjPoissonKernelUHP ((x : ℂ) + (y : ℂ) * Complex.I) t : ℂ) * f t) +
      (s : ℂ) * Complex.I *
        ∫ t : ℝ, (poissonKernelUHP ((x : ℂ) + (y : ℂ) * Complex.I) t : ℂ) * f t =
      (1 / Real.pi : ℂ) * ∫ t : ℝ, f t / ((t : ℂ) - ((x : ℂ) + (s : ℂ) * (y : ℂ) * Complex.I)) := by
  rw [add_comm, ← sub_eq_add_neg, ← integral_const_mul, ← integral_sub
    ((integrable_poissonKernel_mul_Lp f x hy).const_mul ((s : ℂ) * Complex.I))
    (integrable_conjKernel_mul_Lp f x hy), ← integral_const_mul]
  refine integral_congr_ae (.of_forall fun t ↦ ?_)
  have hsq : (0 : ℝ) < (x - t) ^ 2 + y ^ 2 := by positivity
  have hden : (x - t : ℂ) ^ 2 + (y : ℂ) ^ 2 ≠ 0 := by exact_mod_cast hsq.ne'
  have hs0 : s ≠ 0 := fun h ↦ by simp [h] at hs
  have hne : (t : ℂ) - ((x : ℂ) + (s : ℂ) * (y : ℂ) * Complex.I) ≠ 0 := fun h ↦ by
    have him : -(s * y) = 0 := by simpa using congrArg Complex.im h
    rcases mul_eq_zero.mp (neg_eq_zero.mp him) with rfl | rfl <;> [exact hs0 rfl; exact hy.ne' rfl]
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 Real.pi_ne_zero
  have hsC : (s : ℂ) ^ 2 = 1 := by exact_mod_cast hs
  simp only [conjPoissonKernelUHP, poissonKernelUHP, Complex.add_re, Complex.ofReal_re,
    Complex.mul_re, Complex.I_re, mul_zero, Complex.ofReal_im, Complex.I_im, mul_one, sub_self,
    add_zero, Complex.add_im, Complex.mul_im, zero_add]
  have hk : ((s : ℂ) * Complex.I *
        ((1 / (Real.pi : ℂ)) * ((y : ℂ) / (((x : ℂ) - t) ^ 2 + (y : ℂ) ^ 2))) -
      (1 / (Real.pi : ℂ)) * (((x : ℂ) - t) / (((x : ℂ) - t) ^ 2 + (y : ℂ) ^ 2))) *
      ((t : ℂ) - ((x : ℂ) + (s : ℂ) * (y : ℂ) * Complex.I)) = 1 / (Real.pi : ℂ) := by
    field_simp
    linear_combination (-(s : ℂ) ^ 2 * (y : ℂ) ^ 2) * Complex.I_sq + ((y : ℂ) ^ 2) * hsC
  have hk' := (eq_div_iff hne).2 hk
  push_cast
  calc (s : ℂ) * Complex.I *
          (1 / (Real.pi : ℂ) * ((y : ℂ) / (((x : ℂ) - t) ^ 2 + (y : ℂ) ^ 2)) * f t) -
        1 / (Real.pi : ℂ) * (((x : ℂ) - t) / (((x : ℂ) - t) ^ 2 + (y : ℂ) ^ 2)) * f t
      = ((s : ℂ) * Complex.I * (1 / (Real.pi : ℂ) * ((y : ℂ) / (((x : ℂ) - t) ^ 2 + (y : ℂ) ^ 2))) -
          1 / (Real.pi : ℂ) * (((x : ℂ) - t) / (((x : ℂ) - t) ^ 2 + (y : ℂ) ^ 2))) * f t := by ring
    _ = ((1 / (Real.pi : ℂ)) /
          ((t : ℂ) - ((x : ℂ) + (s : ℂ) * (y : ℂ) * Complex.I))) * f t := by rw [hk']
    _ = 1 / (Real.pi : ℂ) * (f t / ((t : ℂ) - ((x : ℂ) + (s : ℂ) * (y : ℂ) * Complex.I))) := by ring

private lemma cauchyReal_upper_eq (f : Lp ℂ 2 (volume : Measure ℝ)) (x : ℝ) {y : ℝ} (hy : 0 < y) :
    -(∫ t : ℝ, (conjPoissonKernelUHP ((x : ℂ) + (y : ℂ) * Complex.I) t : ℂ) * f t) +
      Complex.I * ∫ t : ℝ, (poissonKernelUHP ((x : ℂ) + (y : ℂ) * Complex.I) t : ℂ) * f t =
      (1 / Real.pi : ℂ) * ∫ t : ℝ, f t / ((t : ℂ) - ((x : ℂ) + (y : ℂ) * Complex.I)) := by
  simpa using cauchyReal_sign_eq f x hy 1 (by norm_num)

private lemma cauchyReal_lower_eq (f : Lp ℂ 2 (volume : Measure ℝ)) (x : ℝ) {y : ℝ} (hy : 0 < y) :
    -(∫ t : ℝ, (conjPoissonKernelUHP ((x : ℂ) + (y : ℂ) * Complex.I) t : ℂ) * f t) -
      Complex.I * ∫ t : ℝ, (poissonKernelUHP ((x : ℂ) + (y : ℂ) * Complex.I) t : ℂ) * f t =
      (1 / Real.pi : ℂ) * ∫ t : ℝ, f t / ((t : ℂ) - ((x : ℂ) - (y : ℂ) * Complex.I)) := by
  simpa [sub_eq_add_neg, neg_mul] using cauchyReal_sign_eq f x hy (-1) (by norm_num)

private lemma tendsto_fourierMultiplier_expDecay
    {m₀ : ℝ → ℂ} {m₀Lp : Lp ℂ ∞ (volume : Measure ℝ)}
    (hm₀_ae : m₀Lp =ᵐ[volume] m₀) (hm₀_le : ∀ ξ, ‖m₀ ξ‖ ≤ 1)
    {m : ∀ {y : ℝ}, 0 < y → Lp ℂ ∞ (volume : Measure ℝ)}
    (hm_ae : ∀ {y : ℝ} (hy : 0 < y), m hy =ᵐ[volume] fun ξ ↦ m₀ ξ * expDecaySymbol y ξ)
    (f : Lp ℂ 2 (volume : Measure ℝ)) :
    Tendsto (fun y : ℝ ↦ if hy : 0 < y then Lp.fourierMultiplierCLM ℂ (m hy) f else 0)
      (𝓝[>] (0 : ℝ)) (𝓝 (Lp.fourierMultiplierCLM ℂ m₀Lp f)) := by
  refine tendsto_iff_seq_tendsto.2 fun s hs ↦ ?_
  have hs_pos : ∀ᶠ n : ℕ in atTop, 0 < s n := hs.eventually self_mem_nhdsWithin
  have hs_zero : Tendsto s atTop (𝓝 (0 : ℝ)) := hs.mono_right nhdsWithin_le_nhds
  let ms : ℕ → Lp ℂ ∞ (volume : Measure ℝ) := fun n ↦ if hn : 0 < s n then m hn else 0
  have hC : ∀ᶠ n : ℕ in atTop, ‖ms n‖ ≤ 1 := by
    filter_upwards [hs_pos] with n hn
    dsimp [ms]
    rw [dite_eq_left hn, Lp.norm_def, eLpNorm_exponent_top (Lp.aestronglyMeasurable _)]
    refine ENNReal.toReal_le_of_le_ofReal zero_le_one (eLpNormEssSup_le_of_ae_bound ?_)
    filter_upwards [hm_ae hn] with ξ hξ
    rw [hξ, norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) (hm₀_le ξ)).trans (norm_expDecaySymbol_le hn ξ)
  have hae_m : ∀ᵐ ξ ∂(volume : Measure ℝ), ∀ n : ℕ, 0 < s n →
      ms n ξ = m₀ ξ * expDecaySymbol (s n) ξ :=
    ae_all_iff.2 fun n ↦ by
      by_cases hn : 0 < s n
      · filter_upwards [hm_ae hn] with ξ hξ _; simp [ms, hn, hξ]
      · exact .of_forall fun _ h ↦ (hn h).elim
  have hlim : ∀ᵐ ξ ∂(volume : Measure ℝ), Tendsto (fun n : ℕ ↦ ms n ξ) atTop (𝓝 (m₀Lp ξ)) := by
    filter_upwards [hae_m, hm₀_ae] with ξ hξ hm0
    rw [hm0]
    have harg : Tendsto (fun n : ℕ ↦ -(2 * Real.pi * s n * |ξ|)) atTop (𝓝 (0 : ℝ)) := by
      simpa using (((hs_zero.const_mul (2 * Real.pi)).mul_const |ξ|).neg)
    have hexp : Tendsto (fun n : ℕ ↦ expDecaySymbol (s n) ξ) atTop (𝓝 (1 : ℂ)) := by
      have h1 : Tendsto (fun n : ℕ ↦ (Real.exp (-(2 * Real.pi * s n * |ξ|)) : ℂ)) atTop
          (𝓝 ((Real.exp 0 : ℝ) : ℂ)) :=
        Complex.continuous_ofReal.continuousAt.tendsto.comp
          (Real.continuous_exp.continuousAt.tendsto.comp harg)
      simpa only [expDecaySymbol, Real.exp_zero, Complex.ofReal_one] using h1
    have hmul := hexp.const_mul (m₀ ξ)
    rw [mul_one] at hmul
    refine hmul.congr' ?_
    filter_upwards [hs_pos] with n hn
    exact (hξ n hn).symm
  refine (Lp.tendsto_fourierMultiplierCLM_apply hC hlim f).congr' ?_
  filter_upwards [hs_pos] with n hn
  simp [ms, hn]

public section

/-- The Poisson convolution of an $L^2(\mathbb{R}, \mathbb{C})$ function at height $y > 0$ lies in
$L^2(\mathbb{R}, \mathbb{C})$. -/
theorem poissonConv_memLp (f : Lp ℂ 2 (volume : Measure ℝ)) {y : ℝ} (hy : 0 < y) :
    MemLp (fun x : ℝ ↦ ∫ t : ℝ, (poissonKernelUHP ((x : ℂ) + (y : ℂ) * Complex.I) t : ℂ) * f t)
      2 (volume : Measure ℝ) :=
  (Lp.memLp _).ae_eq (ae_poissonConv_eq_multiplier f hy)

/-- The conjugate Poisson convolution of an $L^2(\mathbb{R}, \mathbb{C})$ function at height $y > 0$
lies in $L^2(\mathbb{R}, \mathbb{C})$. -/
theorem conjPoissonConv_memLp (f : Lp ℂ 2 (volume : Measure ℝ)) {y : ℝ} (hy : 0 < y) :
    MemLp (fun x : ℝ ↦
      ∫ t : ℝ, (conjPoissonKernelUHP ((x : ℂ) + (y : ℂ) * Complex.I) t : ℂ) * f t)
      2 (volume : Measure ℝ) :=
  (Lp.memLp _).ae_eq (ae_conjPoissonConv_eq_multiplier f hy)

/-- The upper half-plane Cauchy slice $x \mapsto \frac{1}{\pi}\int \frac{f(t)}{t - (x + iy)}\,dt$
lies in $L^2(\mathbb{R}, \mathbb{C})$. -/
theorem cauchyReal_upper_memLp (f : Lp ℂ 2 (volume : Measure ℝ)) {y : ℝ} (hy : 0 < y) :
    MemLp (fun x : ℝ ↦
      (1 / Real.pi : ℂ) * ∫ t : ℝ, f t / ((t : ℂ) - ((x : ℂ) + (y : ℂ) * Complex.I)))
      2 (volume : Measure ℝ) :=
  ((conjPoissonConv_memLp f hy).neg.add ((poissonConv_memLp f hy).const_mul Complex.I)).ae_eq
    (.of_forall fun x ↦ cauchyReal_upper_eq f x hy)

/-- The lower half-plane Cauchy slice $x \mapsto \frac{1}{\pi}\int \frac{f(t)}{t - (x - iy)}\,dt$
lies in $L^2(\mathbb{R}, \mathbb{C})$. -/
theorem cauchyReal_lower_memLp (f : Lp ℂ 2 (volume : Measure ℝ)) {y : ℝ} (hy : 0 < y) :
    MemLp (fun x : ℝ ↦
      (1 / Real.pi : ℂ) * ∫ t : ℝ, f t / ((t : ℂ) - ((x : ℂ) - (y : ℂ) * Complex.I)))
      2 (volume : Measure ℝ) :=
  ((conjPoissonConv_memLp f hy).neg.sub ((poissonConv_memLp f hy).const_mul Complex.I)).ae_eq
    (.of_forall fun x ↦ cauchyReal_lower_eq f x hy)

/-- The Poisson convolution converges to $f$ in $L^2(\mathbb{R}, \mathbb{C})$ as $y \to 0^+$. -/
theorem tendsto_poissonConv_L2 (f : Lp ℂ 2 (volume : Measure ℝ)) :
    Tendsto (fun y : ℝ ↦ if hy : 0 < y then (poissonConv_memLp f hy).toLp _ else 0)
      (𝓝[>] (0 : ℝ)) (𝓝 f) := by
  let m₀Lp : Lp ℂ ∞ (volume : Measure ℝ) :=
    (memLp_top_const (1 : ℂ) : MemLp (fun _ : ℝ ↦ (1 : ℂ)) ∞ volume).toLp _
  have hm₀ : Lp.fourierMultiplierCLM ℂ m₀Lp f = f := by
    simpa using congrArg (fun T ↦ T f) (Lp.fourierMultiplierCLM_of_ae_eq_const (E := ℝ) (F := ℂ)
      (m := m₀Lp) (c := 1) (memLp_top_const (1 : ℂ)).coeFn_toLp)
  have ht := tendsto_fourierMultiplier_expDecay (m₀ := fun _ ↦ (1 : ℂ)) (m₀Lp := m₀Lp)
    (memLp_top_const (1 : ℂ)).coeFn_toLp (fun _ ↦ by simp)
    (m := fun hy ↦ (memLp_top_expDecaySymbol hy).toLp _)
    (fun hy ↦ (memLp_top_expDecaySymbol hy).coeFn_toLp.mono fun ξ hξ ↦ by simp [hξ]) f
  rw [hm₀] at ht
  refine ht.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with y (hy : 0 < y)
  simp only [dite_eq_left hy]
  exact Lp.ext ((ae_poissonConv_eq_multiplier f hy).trans (poissonConv_memLp f hy).coeFn_toLp.symm)

/-- The conjugate Poisson convolution converges to `PaperLib.Analysis.Complex.hilbertTransform1D f`
in $L^2(\mathbb{R}, \mathbb{C})$ as $y \to 0^+$. -/
theorem tendsto_conjPoissonConv_L2 (f : Lp ℂ 2 (volume : Measure ℝ)) :
    Tendsto (fun y : ℝ ↦ if hy : 0 < y then (conjPoissonConv_memLp f hy).toLp _ else 0)
      (𝓝[>] (0 : ℝ)) (𝓝 (hilbertTransform1D f)) := by
  have ht := tendsto_fourierMultiplier_expDecay (m₀ := TauCeti.rieszSymbol (1 : ℝ))
    (m₀Lp := TauCeti.rieszSymbolLp (1 : ℝ)) (TauCeti.coeFn_rieszSymbolLp (1 : ℝ))
    (fun ξ ↦ by simpa [Real.norm_eq_abs] using TauCeti.norm_rieszSymbol_le (1 : ℝ) ξ)
    (m := fun hy ↦ (memLp_top_conjDecaySymbol hy).toLp _)
    (fun hy ↦ (memLp_top_conjDecaySymbol hy).coeFn_toLp) f
  have hriesz :
      Lp.fourierMultiplierCLM ℂ (TauCeti.rieszSymbolLp (1 : ℝ)) f = hilbertTransform1D f := by
    rw [hilbertTransform1D, TauCeti.rieszTransform_def]
  rw [hriesz] at ht
  refine ht.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with y (hy : 0 < y)
  simp only [dite_eq_left hy]
  exact Lp.ext ((ae_conjPoissonConv_eq_multiplier f hy).trans
    (conjPoissonConv_memLp f hy).coeFn_toLp.symm)

/-- Upper half-plane $L^2$ boundary limit of the real-line Cauchy integral:
$\frac{1}{\pi}\int \frac{f(t)}{t - (x + iy)}\,dt \to -H f + i f$ in $L^2(\mathbb{R}, \mathbb{C})$
as $y \to 0^+$. -/
theorem tendsto_cauchyReal_L2_upper (f : Lp ℂ 2 (volume : Measure ℝ)) :
    Tendsto (fun y : ℝ ↦ if hy : 0 < y then (cauchyReal_upper_memLp f hy).toLp _ else 0)
      (𝓝[>] (0 : ℝ)) (𝓝 (-hilbertTransform1D f + Complex.I • f)) := by
  refine ((tendsto_conjPoissonConv_L2 f).neg.add
    ((tendsto_poissonConv_L2 f).const_smul Complex.I)).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with y (hy : 0 < y)
  simp only [dite_eq_left hy]
  refine Lp.ext ?_
  filter_upwards [Lp.coeFn_add (-((conjPoissonConv_memLp f hy).toLp _))
      (Complex.I • (poissonConv_memLp f hy).toLp _),
    Lp.coeFn_neg ((conjPoissonConv_memLp f hy).toLp _),
    Lp.coeFn_smul Complex.I ((poissonConv_memLp f hy).toLp _),
    (conjPoissonConv_memLp f hy).coeFn_toLp,
    (poissonConv_memLp f hy).coeFn_toLp,
    (cauchyReal_upper_memLp f hy).coeFn_toLp] with x h1 h2 h3 h4 h5 h6
  rw [h1, Pi.add_apply, h2, Pi.neg_apply, h3, Pi.smul_apply, smul_eq_mul, h4, h5, h6]
  exact cauchyReal_upper_eq f x hy

/-- Lower half-plane $L^2$ boundary limit of the real-line Cauchy integral:
$\frac{1}{\pi}\int \frac{f(t)}{t - (x - iy)}\,dt \to -H f - i f$ in $L^2(\mathbb{R}, \mathbb{C})$
as $y \to 0^+$. -/
theorem tendsto_cauchyReal_L2_lower (f : Lp ℂ 2 (volume : Measure ℝ)) :
    Tendsto (fun y : ℝ ↦ if hy : 0 < y then (cauchyReal_lower_memLp f hy).toLp _ else 0)
      (𝓝[>] (0 : ℝ)) (𝓝 (-hilbertTransform1D f - Complex.I • f)) := by
  refine ((tendsto_conjPoissonConv_L2 f).neg.sub
    ((tendsto_poissonConv_L2 f).const_smul Complex.I)).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with y (hy : 0 < y)
  simp only [dite_eq_left hy]
  refine Lp.ext ?_
  filter_upwards [Lp.coeFn_sub (-((conjPoissonConv_memLp f hy).toLp _))
      (Complex.I • (poissonConv_memLp f hy).toLp _),
    Lp.coeFn_neg ((conjPoissonConv_memLp f hy).toLp _),
    Lp.coeFn_smul Complex.I ((poissonConv_memLp f hy).toLp _),
    (conjPoissonConv_memLp f hy).coeFn_toLp,
    (poissonConv_memLp f hy).coeFn_toLp,
    (cauchyReal_lower_memLp f hy).coeFn_toLp] with x h1 h2 h3 h4 h5 h6
  rw [h1, Pi.sub_apply, h2, Pi.neg_apply, h3, Pi.smul_apply, smul_eq_mul, h4, h5, h6]
  exact cauchyReal_lower_eq f x hy

end

public section

/-- A real-valued $L^2$ function has a.e. real-valued 1D Hilbert transform. -/
theorem ae_im_hilbertTransform1D_eq_zero {f : Lp ℂ 2 (volume : Measure ℝ)}
    (hf : ∀ᵐ t ∂(volume : Measure ℝ), (f t).im = 0) :
    ∀ᵐ x ∂(volume : Measure ℝ), (hilbertTransform1D f x).im = 0 := by
  let y : ℕ → ℝ := fun n ↦ 1 / ((n : ℝ) + 1)
  have hy_pos : ∀ n : ℕ, 0 < y n := fun _ ↦ by positivity
  have hy_lim : Tendsto y atTop (𝓝[>] (0 : ℝ)) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
      tendsto_one_div_add_atTop_nhds_zero_nat (.of_forall hy_pos)
  have ht : Tendsto (fun n : ℕ ↦ (conjPoissonConv_memLp f (hy_pos n)).toLp _)
      atTop (𝓝 (hilbertTransform1D f)) := by
    simpa only [Function.comp_def, dite_eq_left (hy_pos _)] using
      (tendsto_conjPoissonConv_L2 f).comp hy_lim
  obtain ⟨ns, -, hae⟩ := (tendstoInMeasure_of_tendsto_Lp ht).exists_seq_tendsto_ae
  have hreal : ∀ᵐ x ∂(volume : Measure ℝ), ∀ n : ℕ,
      (((conjPoissonConv_memLp f (hy_pos n)).toLp _ : Lp ℂ 2 (volume : Measure ℝ)) x).im = 0 :=
    ae_all_iff.2 fun n ↦ by
      filter_upwards [(conjPoissonConv_memLp f (hy_pos n)).coeFn_toLp] with x hx
      rw [hx, ← Complex.imCLM_apply,
        ← Complex.imCLM.integral_comp_comm (integrable_conjKernel_mul_Lp f x (hy_pos n))]
      exact integral_eq_zero_of_ae (hf.mono fun t ht0 ↦ by simp [ht0])
  filter_upwards [hae, hreal] with x hx hrx
  have him : Tendsto (fun k : ℕ ↦
      (((conjPoissonConv_memLp f (hy_pos (ns k))).toLp _ : Lp ℂ 2 (volume : Measure ℝ)) x).im)
      atTop (𝓝 (hilbertTransform1D f x).im) :=
    Complex.continuous_im.continuousAt.tendsto.comp hx
  exact tendsto_nhds_unique him (by simp [hrx (ns _)])

end

/-! ### Section 3: Bounded harmonic Poisson representation -/

private lemma norm_sub_sq_ge_one_add_sq {w₀ w : ℂ} (hw₀ : 0 < w₀.im)
    (hw : w ∈ Metric.ball w₀ (w₀.im / 2)) (x : ℝ) :
    1 + x ^ 2 ≤ max 8 ((1 + 4 * (‖w₀‖ + w₀.im / 2 + 1) ^ 2) / (w₀.im / 2) ^ 2) *
      ‖(x : ℂ) - w‖ ^ 2 := by
  set r : ℝ := w₀.im / 2
  set M : ℝ := ‖w₀‖ + r + 1
  have hr : 0 < r := by dsimp [r]; linarith
  have hM : 1 ≤ M := by dsimp [M]; linarith [norm_nonneg w₀]
  have hdist : ‖w - w₀‖ < r := by simpa [Metric.mem_ball, dist_eq_norm] using hw
  have hw_im : r < w.im := by
    have h1 : |w.im - w₀.im| ≤ ‖w - w₀‖ := by
      simpa [Complex.sub_im] using Complex.abs_im_le_norm (w - w₀)
    have h2 : w₀.im - w.im ≤ |w.im - w₀.im| := by rw [abs_sub_comm]; exact le_abs_self _
    dsimp [r] at hdist ⊢; linarith
  have hw_norm : ‖w‖ ≤ M := by
    have h1 : ‖w‖ ≤ ‖w₀‖ + ‖w - w₀‖ := by simpa [add_comm] using norm_add_le (w - w₀) w₀
    dsimp [M]; linarith
  by_cases hx : |x| ≤ 2 * M
  · have hnorm : r ≤ ‖(x : ℂ) - w‖ := by
      have h1 : |(x - w).im| ≤ ‖(x : ℂ) - w‖ := Complex.abs_im_le_norm _
      simp only [Complex.sub_im, Complex.ofReal_im, zero_sub, abs_neg] at h1
      exact hw_im.le.trans ((le_abs_self _).trans h1)
    have hx2 : 1 + x ^ 2 ≤ 1 + 4 * M ^ 2 := by
      have : x ^ 2 ≤ (2 * M) ^ 2 := by rw [← sq_abs]; nlinarith [abs_nonneg x]
      nlinarith
    have hK := le_max_right (8 : ℝ) ((1 + 4 * M ^ 2) / r ^ 2)
    calc 1 + x ^ 2 ≤ (1 + 4 * M ^ 2) / r ^ 2 * r ^ 2 := by field_simp; exact hx2
      _ ≤ max 8 ((1 + 4 * M ^ 2) / r ^ 2) * ‖(x : ℂ) - w‖ ^ 2 := by gcongr
  · push Not at hx
    have hnorm : |x| / 2 ≤ ‖(x : ℂ) - w‖ := by
      have h1 := norm_sub_norm_le (x : ℂ) w
      rw [Complex.norm_real, Real.norm_eq_abs] at h1; linarith
    have hK := le_max_left (8 : ℝ) ((1 + 4 * M ^ 2) / r ^ 2)
    have hx1 : 1 ≤ x ^ 2 := by rw [← sq_abs]; nlinarith
    have hsq : x ^ 2 / 4 ≤ ‖(x : ℂ) - w‖ ^ 2 := by
      have := sq_le_sq' (by linarith [abs_nonneg x, norm_nonneg ((x : ℂ) - w)]) hnorm
      rw [div_pow, sq_abs] at this; linarith
    calc 1 + x ^ 2 ≤ 8 * (x ^ 2 / 4) := by linarith
      _ ≤ max 8 ((1 + 4 * M ^ 2) / r ^ 2) * ‖(x : ℂ) - w‖ ^ 2 := by gcongr

private lemma integrable_cauchySub {v : ℝ → ℝ} {B : ℝ}
    (hv_cont : Continuous v) (hv_bdd : ∀ x : ℝ, |v x| ≤ B) {w : ℂ} (hw : 0 < w.im) :
    Integrable (fun x : ℝ ↦ (1 / (Real.pi * Complex.I)) *
      ((((x : ℂ) - w)⁻¹ - (x : ℂ) / ((x : ℂ) ^ 2 + 1)) * (v x : ℂ))) (volume : Measure ℝ) := by
  have hB : 0 ≤ B := (abs_nonneg (v 0)).trans (hv_bdd 0)
  set M : ℝ := ‖w‖ + 1
  have hM : 1 ≤ M := by dsimp [M]; linarith [norm_nonneg w]
  set C₁ : ℝ := max ((1 + 2 * M ^ 2) / w.im) (2 * (1 + M))
  have hne_w : ∀ x : ℝ, (x : ℂ) - w ≠ 0 := fun x h ↦ by
    have him := congrArg Complex.im h; simp at him; linarith
  have hmeas : AEStronglyMeasurable (fun x : ℝ ↦ (1 / (Real.pi * Complex.I)) *
      ((((x : ℂ) - w)⁻¹ - (x : ℂ) / ((x : ℂ) ^ 2 + 1)) * (v x : ℂ))) volume := by
    refine Continuous.aestronglyMeasurable (continuous_const.mul ?_)
    have h1 : Continuous (fun x : ℝ ↦ ((x : ℂ) - w)⁻¹) :=
      (Complex.continuous_ofReal.sub continuous_const).inv₀ hne_w
    have h2 : Continuous (fun x : ℝ ↦ (x : ℂ) / ((x : ℂ) ^ 2 + 1)) :=
      Complex.continuous_ofReal.div ((Complex.continuous_ofReal.pow 2).add continuous_const)
        fun x ↦ by
          change (x : ℂ) ^ 2 + 1 ≠ 0
          exact_mod_cast (by positivity : (0 : ℝ) < x ^ 2 + 1).ne'
    exact (h1.sub h2).mul (Complex.continuous_ofReal.comp hv_cont)
  refine (integrable_inv_one_add_sq.const_mul (C₁ * B / Real.pi)).mono' hmeas
    (.of_forall fun x ↦ ?_)
  have hx2 : (x : ℂ) ^ 2 + 1 ≠ 0 := by exact_mod_cast (by positivity : (0 : ℝ) < x ^ 2 + 1).ne'
  have hx0 : (x : ℂ) - w ≠ 0 := hne_w x
  have hid : ((x : ℂ) - w)⁻¹ - (x : ℂ) / ((x : ℂ) ^ 2 + 1) =
      (1 + (x : ℂ) * w) / (((x : ℂ) - w) * ((x : ℂ) ^ 2 + 1)) := by field_simp; ring
  have hnorm_id : ‖((x : ℂ) - w)⁻¹ - (x : ℂ) / ((x : ℂ) ^ 2 + 1)‖ ≤ C₁ * (1 + x ^ 2)⁻¹ := by
    rw [hid, norm_div, norm_mul,
      show (x : ℂ) ^ 2 + 1 = ((1 + x ^ 2 : ℝ) : ℂ) by push_cast; ring,
      Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    have hw_le : ‖w‖ ≤ M := by dsimp [M]; linarith
    by_cases hx : |x| ≤ 2 * M
    · have hnum : ‖1 + (x : ℂ) * w‖ ≤ 1 + 2 * M ^ 2 := by
        have h1 := norm_add_le (1 : ℂ) ((x : ℂ) * w)
        rw [norm_one, norm_mul, Complex.norm_real, Real.norm_eq_abs] at h1
        nlinarith [norm_nonneg w, abs_nonneg x]
      have hden : w.im ≤ ‖(x : ℂ) - w‖ := by
        have h1 := Complex.abs_im_le_norm ((x : ℂ) - w)
        simp only [Complex.sub_im, Complex.ofReal_im, zero_sub, abs_neg, abs_of_pos hw] at h1
        exact h1
      calc ‖1 + (x : ℂ) * w‖ / (‖(x : ℂ) - w‖ * (1 + x ^ 2))
          ≤ (1 + 2 * M ^ 2) / (w.im * (1 + x ^ 2)) := by gcongr
        _ = ((1 + 2 * M ^ 2) / w.im) * (1 + x ^ 2)⁻¹ := by rw [div_mul_eq_div_div, div_eq_mul_inv]
        _ ≤ C₁ * (1 + x ^ 2)⁻¹ := by gcongr; exact le_max_left _ _
    · push Not at hx
      have hnum : ‖1 + (x : ℂ) * w‖ ≤ |x| * (1 + M) := by
        have h1 := norm_add_le (1 : ℂ) ((x : ℂ) * w)
        rw [norm_one, norm_mul, Complex.norm_real, Real.norm_eq_abs] at h1
        nlinarith [norm_nonneg w]
      have hden : |x| / 2 ≤ ‖(x : ℂ) - w‖ := by
        have h1 := norm_sub_norm_le (x : ℂ) w
        rw [Complex.norm_real, Real.norm_eq_abs] at h1; linarith
      have hxpos : 0 < |x| := by linarith
      calc ‖1 + (x : ℂ) * w‖ / (‖(x : ℂ) - w‖ * (1 + x ^ 2))
          ≤ (|x| * (1 + M)) / ((|x| / 2) * (1 + x ^ 2)) := by gcongr
        _ = (2 * (1 + M)) * (1 + x ^ 2)⁻¹ := by field_simp
        _ ≤ C₁ * (1 + x ^ 2)⁻¹ := by gcongr; exact le_max_right _ _
  rw [norm_mul, norm_mul, one_div, norm_inv, norm_mul, Complex.norm_real,
    Real.norm_of_nonneg Real.pi_pos.le, Complex.norm_I, mul_one, Complex.norm_real,
    Real.norm_eq_abs]
  calc Real.pi⁻¹ * (‖((x : ℂ) - w)⁻¹ - (x : ℂ) / ((x : ℂ) ^ 2 + 1)‖ * |v x|)
      ≤ Real.pi⁻¹ * (C₁ * (1 + x ^ 2)⁻¹ * B) := by gcongr; exact hv_bdd x
    _ = C₁ * B / Real.pi * (1 + x ^ 2)⁻¹ := by ring

private lemma harmonicOnNhd_poissonIntegral {v : ℝ → ℝ} {B : ℝ}
    (hv_cont : Continuous v) (hv_bdd : ∀ x : ℝ, |v x| ≤ B) :
    HarmonicOnNhd (fun w : ℂ ↦ ∫ x : ℝ, poissonKernelUHP w x * v x) {z : ℂ | 0 < z.im} := by
  have hB : 0 ≤ B := (abs_nonneg (v 0)).trans (hv_bdd 0)
  let F : ℂ → ℝ → ℂ := fun w x ↦
    (1 / (Real.pi * Complex.I)) * ((((x : ℂ) - w)⁻¹ - (x : ℂ) / ((x : ℂ) ^ 2 + 1)) * (v x : ℂ))
  let F' : ℂ → ℝ → ℂ := fun w x ↦
    (1 / (Real.pi * Complex.I)) * ((((x : ℂ) - w) ^ 2)⁻¹ * (v x : ℂ))
  let H : ℂ → ℂ := fun w ↦ ∫ x : ℝ, F w x
  have hdiff : DifferentiableOn ℂ H {z : ℂ | 0 < z.im} := by
    intro w₀ (hw₀ : 0 < w₀.im)
    set r : ℝ := w₀.im / 2
    set M : ℝ := ‖w₀‖ + r + 1
    have hr : 0 < r := by dsimp [r]; linarith
    have hw_im_ball : ∀ w ∈ Metric.ball w₀ r, 0 < w.im := fun w hw ↦ by
      have hdist : ‖w - w₀‖ < r := by simpa [Metric.mem_ball, dist_eq_norm] using hw
      have h1 : |w.im - w₀.im| ≤ ‖w - w₀‖ := by
        simpa [Complex.sub_im] using Complex.abs_im_le_norm (w - w₀)
      have h2 : w₀.im - w.im ≤ |w.im - w₀.im| := by rw [abs_sub_comm]; exact le_abs_self _
      dsimp [r] at hdist; linarith
    have hne : ∀ w ∈ Metric.ball w₀ r, ∀ x : ℝ, (x : ℂ) - w ≠ 0 := fun w hw x h ↦ by
      have him := congrArg Complex.im h; simp at him; linarith [hw_im_ball w hw]
    set K₀ : ℝ := max 8 ((1 + 4 * M ^ 2) / r ^ 2)
    have hF_meas : ∀ᶠ w in 𝓝 w₀, AEStronglyMeasurable (F w) (volume : Measure ℝ) := by
      filter_upwards [Metric.ball_mem_nhds w₀ hr] with w hw
      exact (integrable_cauchySub hv_cont hv_bdd (hw_im_ball w hw)).aestronglyMeasurable
    have hF'_meas : AEStronglyMeasurable (F' w₀) (volume : Measure ℝ) :=
      Continuous.aestronglyMeasurable (continuous_const.mul
        ((((Complex.continuous_ofReal.sub continuous_const).pow 2).inv₀
          fun x ↦ pow_ne_zero 2 (hne w₀ (Metric.mem_ball_self hr) x)).mul
          (Complex.continuous_ofReal.comp hv_cont)))
    have hbound : ∀ᵐ x ∂(volume : Measure ℝ), ∀ w ∈ Metric.ball w₀ r,
        ‖F' w x‖ ≤ (K₀ * B / Real.pi) * (1 + x ^ 2)⁻¹ := .of_forall fun x w hw ↦ by
      have hsq : 1 + x ^ 2 ≤ K₀ * ‖(x : ℂ) - w‖ ^ 2 := norm_sub_sq_ge_one_add_sq hw₀ hw x
      have hne_w : 0 < ‖(x : ℂ) - w‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.2 (hne w hw x))
      have hinv : (‖(x : ℂ) - w‖ ^ 2)⁻¹ ≤ K₀ * (1 + x ^ 2)⁻¹ := by
        rw [inv_eq_one_div, inv_eq_one_div, mul_one_div, div_le_div_iff₀ hne_w (by positivity)]
        linarith
      dsimp [F']
      rw [norm_mul, norm_mul, one_div, norm_inv, norm_mul, Complex.norm_real,
        Real.norm_of_nonneg Real.pi_pos.le, Complex.norm_I, mul_one, norm_inv, norm_pow,
        Complex.norm_real, Real.norm_eq_abs]
      calc Real.pi⁻¹ * ((‖(x : ℂ) - w‖ ^ 2)⁻¹ * |v x|)
          ≤ Real.pi⁻¹ * (K₀ * (1 + x ^ 2)⁻¹ * B) := by gcongr; exact hv_bdd x
        _ = K₀ * B / Real.pi * (1 + x ^ 2)⁻¹ := by ring
    have hderiv : ∀ᵐ x ∂(volume : Measure ℝ), ∀ w ∈ Metric.ball w₀ r,
        HasDerivAt (F · x) (F' w x) w := .of_forall fun x w hw ↦ by
      have h1 : HasDerivAt (fun z : ℂ ↦ (x : ℂ) - z) (-1) w := (hasDerivAt_id w).const_sub (x : ℂ)
      have h2 := h1.inv (hne w hw x)
      have h3 : HasDerivAt (fun z : ℂ ↦ ((x : ℂ) - z)⁻¹ - (x : ℂ) / ((x : ℂ) ^ 2 + 1))
          ((((x : ℂ) - w) ^ 2)⁻¹) w := by
        simpa [one_div] using h2.sub_const ((x : ℂ) / ((x : ℂ) ^ 2 + 1))
      exact (h3.mul_const (v x : ℂ)).const_mul (1 / (Real.pi * Complex.I))
    exact ((hasDerivAt_integral_of_dominated_loc_of_deriv_le (Metric.ball_mem_nhds w₀ hr)
      hF_meas (integrable_cauchySub hv_cont hv_bdd hw₀) hF'_meas hbound
      (integrable_inv_one_add_sq.const_mul
        (K₀ * B / Real.pi)) hderiv).2.differentiableAt).differentiableWithinAt
  have hre : ∀ w : ℂ, 0 < w.im → (H w).re = ∫ x : ℝ, poissonKernelUHP w x * v x := fun w hw ↦ by
    dsimp [H]
    rw [← Complex.reCLM_apply,
      ← Complex.reCLM.integral_comp_comm (integrable_cauchySub hv_cont hv_bdd hw)]
    refine integral_congr_ae (.of_forall fun x ↦ ?_)
    dsimp only [F, Complex.reCLM_apply]
    have hsq : (0 : ℝ) < (w.re - x) ^ 2 + w.im ^ 2 := by positivity
    have hinv : ((x : ℂ) - w)⁻¹ =
        (((x - w.re) / ((w.re - x) ^ 2 + w.im ^ 2) : ℝ) : ℂ) +
          (((w.im / ((w.re - x) ^ 2 + w.im ^ 2) : ℝ) : ℂ)) * Complex.I := by
      refine (eq_inv_of_mul_eq_one_right ?_).symm
      apply Complex.ext <;>
        (simp only [Complex.mul_re, Complex.mul_im, Complex.sub_re, Complex.sub_im,
          Complex.add_re, Complex.add_im, Complex.ofReal_re, Complex.ofReal_im,
          Complex.I_re, Complex.I_im, Complex.one_re, Complex.one_im, zero_sub,
          mul_zero, mul_one, add_zero, zero_add]; field_simp; ring)
    have hreal_part : ((x : ℂ) / ((x : ℂ) ^ 2 + 1)) = ((x / (x ^ 2 + 1) : ℝ) : ℂ) := by
      push_cast; rfl
    have hpiI : (1 : ℂ) / (Real.pi * Complex.I) = ((-Real.pi⁻¹ : ℝ) : ℂ) * Complex.I := by
      have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 Real.pi_ne_zero
      rw [div_eq_iff (mul_ne_zero hpi Complex.I_ne_zero)]
      push_cast
      calc (1 : ℂ) = -(Complex.I * Complex.I) := by rw [Complex.I_mul_I]; ring
        _ = -(Real.pi : ℂ)⁻¹ * Complex.I * ((Real.pi : ℂ) * Complex.I) := by field_simp
    rw [hinv, hreal_part, hpiI]
    simp only [poissonKernelUHP, Complex.mul_re, Complex.mul_im, Complex.add_re, Complex.add_im,
      Complex.sub_re, Complex.sub_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re,
      Complex.I_im]
    ring
  intro w (hw : 0 < w.im)
  have hopen : IsOpen {z : ℂ | 0 < z.im} := isOpen_lt continuous_const Complex.continuous_im
  refine (harmonicAt_congr_nhds ?_).1 ((hdiff.analyticOnNhd hopen) w hw).harmonicAt_re
  filter_upwards [hopen.mem_nhds hw] with z hz
  exact hre z hz

private lemma tendsto_poissonIntegral_boundary {v : ℝ → ℝ} {B : ℝ}
    (hv_cont : Continuous v) (hv_bdd : ∀ x : ℝ, |v x| ≤ B) (x₀ : ℝ) :
    Tendsto (fun w : ℂ ↦ ∫ x : ℝ, poissonKernelUHP w x * v x)
      (𝓝[{z : ℂ | 0 < z.im}] (x₀ : ℂ)) (𝓝 (v x₀)) := by
  have hB : 0 ≤ B := (abs_nonneg (v 0)).trans (hv_bdd 0)
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨δ, hδ, hcont⟩ :=
    Metric.continuousAt_iff.1 (hv_cont.continuousAt (x := x₀)) (ε / 2) (by linarith)
  set η : ℝ := min (δ / 2) (Real.pi * δ * ε / (16 * (B + 1)))
  have hη : 0 < η := lt_min (by positivity) (by positivity)
  filter_upwards [inter_mem_nhdsWithin {z : ℂ | 0 < z.im} (Metric.ball_mem_nhds (x₀ : ℂ) hη)]
    with w ⟨(hw_im : 0 < w.im), hw_ball⟩
  have hdist : ‖w - (x₀ : ℂ)‖ < η := by simpa [Metric.mem_ball, dist_eq_norm] using hw_ball
  have hre_dist : |w.re - x₀| < δ / 2 :=
    lt_of_le_of_lt (by simpa [Complex.sub_re] using Complex.abs_re_le_norm (w - (x₀ : ℂ)))
      (lt_of_lt_of_le hdist (min_le_left _ _))
  have him_lt : w.im < Real.pi * δ * ε / (16 * (B + 1)) :=
    lt_of_le_of_lt
      (by simpa [Complex.sub_im, abs_of_pos hw_im] using Complex.abs_im_le_norm (w - (x₀ : ℂ)))
      (lt_of_lt_of_le hdist (min_le_right _ _))
  have hint_P := integrable_poissonKernelUHP hw_im
  have hint_Pv : Integrable (fun x : ℝ ↦ poissonKernelUHP w x * v x) :=
    (hint_P.const_mul B).mono' (hint_P.aestronglyMeasurable.mul hv_cont.aestronglyMeasurable)
      (.of_forall fun x ↦ by
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (poissonKernelUHP_nonneg hw_im x), mul_comm]
        exact mul_le_mul_of_nonneg_right (hv_bdd x) (poissonKernelUHP_nonneg hw_im x))
  have hsub : (∫ x : ℝ, poissonKernelUHP w x * v x) - v x₀ =
      ∫ x : ℝ, poissonKernelUHP w x * (v x - v x₀) := by
    have hconst : ∫ x : ℝ, poissonKernelUHP w x * v x₀ = v x₀ := by
      rw [integral_mul_const, integral_poissonKernelUHP hw_im, one_mul]
    conv_lhs => rw [← hconst]
    rw [← integral_sub hint_Pv (hint_P.mul_const (v x₀))]
    exact integral_congr_ae (.of_forall fun x ↦ by ring)
  rw [Real.dist_eq, hsub]
  set I := Set.Icc (w.re - (δ / (2 * w.im)) * w.im) (w.re + (δ / (2 * w.im)) * w.im)
  have hint_diff : Integrable (fun x : ℝ ↦ poissonKernelUHP w x * (v x - v x₀)) :=
    (hint_Pv.sub (hint_P.mul_const (v x₀))).congr
      (.of_forall fun x ↦ by simp only [Pi.sub_apply]; ring)
  have hsplit := integral_add_compl (s := I) measurableSet_Icc hint_diff
  have hnear : ‖∫ x in I, poissonKernelUHP w x * (v x - v x₀)‖ ≤ ε / 2 := by
    calc ‖∫ x in I, poissonKernelUHP w x * (v x - v x₀)‖
        ≤ ∫ x in I, ‖poissonKernelUHP w x * (v x - v x₀)‖ := norm_integral_le_integral_norm _
      _ ≤ ∫ x in I, poissonKernelUHP w x * (ε / 2) := by
          refine setIntegral_mono_on hint_diff.norm.integrableOn
            (hint_P.mul_const (ε / 2)).integrableOn measurableSet_Icc fun x hx ↦ ?_
          rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (poissonKernelUHP_nonneg hw_im x)]
          have hx_near : dist x x₀ < δ := by
            rw [Real.dist_eq]
            have h1 : |x - w.re| ≤ δ / 2 := by
              rw [abs_le]; have hsimp : δ / (2 * w.im) * w.im = δ / 2 := by field_simp
              dsimp [I] at hx; rw [hsimp] at hx; constructor <;> linarith [hx.1, hx.2]
            have htri := abs_add_le (x - w.re) (w.re - x₀)
            rw [sub_add_sub_cancel] at htri; linarith
          exact mul_le_mul_of_nonneg_left (le_of_lt (by simpa [Real.dist_eq] using hcont hx_near))
            (poissonKernelUHP_nonneg hw_im x)
      _ = (∫ x in I, poissonKernelUHP w x) * (ε / 2) := integral_mul_const _ _
      _ ≤ 1 * (ε / 2) := by gcongr; exact harmonicMeasureUHP_le_one I hw_im
      _ = ε / 2 := one_mul _
  have hfar : ‖∫ x in Iᶜ, poissonKernelUHP w x * (v x - v x₀)‖ < ε / 2 := by
    have htail := poissonKernelUHP_tail_bound hw_im (by positivity : 0 < δ / (2 * w.im))
    have hbound : ‖∫ x in Iᶜ, poissonKernelUHP w x * (v x - v x₀)‖ ≤
        (2 * (B + 1)) * (2 / (Real.pi * (δ / (2 * w.im)))) := by
      calc ‖∫ x in Iᶜ, poissonKernelUHP w x * (v x - v x₀)‖
          ≤ ∫ x in Iᶜ, ‖poissonKernelUHP w x * (v x - v x₀)‖ := norm_integral_le_integral_norm _
        _ ≤ ∫ x in Iᶜ, poissonKernelUHP w x * (2 * (B + 1)) := by
            refine setIntegral_mono_on hint_diff.norm.integrableOn
              (hint_P.mul_const _).integrableOn measurableSet_Icc.compl fun x _ ↦ ?_
            rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (poissonKernelUHP_nonneg hw_im x)]
            exact mul_le_mul_of_nonneg_left
              (by linarith [abs_sub (v x) (v x₀), hv_bdd x, hv_bdd x₀])
              (poissonKernelUHP_nonneg hw_im x)
        _ = (2 * (B + 1)) * ∫ x in Iᶜ, poissonKernelUHP w x := by rw [integral_mul_const, mul_comm]
        _ ≤ (2 * (B + 1)) * (2 / (Real.pi * (δ / (2 * w.im)))) := by gcongr
    have hlt : (2 * (B + 1)) * (2 / (Real.pi * (δ / (2 * w.im)))) < ε / 2 := by
      have hsimp : (2 * (B + 1)) * (2 / (Real.pi * (δ / (2 * w.im)))) =
          8 * (B + 1) * w.im / (Real.pi * δ) := by field_simp; ring
      rw [hsimp, div_lt_iff₀ (by positivity : 0 < Real.pi * δ)]
      linarith [(lt_div_iff₀ (by positivity : 0 < 16 * (B + 1))).1 him_lt]
    exact lt_of_le_of_lt hbound hlt
  calc |∫ x : ℝ, poissonKernelUHP w x * (v x - v x₀)|
      = ‖(∫ x in I, poissonKernelUHP w x * (v x - v x₀)) +
          ∫ x in Iᶜ, poissonKernelUHP w x * (v x - v x₀)‖ := by rw [hsplit, Real.norm_eq_abs]
    _ ≤ ‖∫ x in I, poissonKernelUHP w x * (v x - v x₀)‖ +
          ‖∫ x in Iᶜ, poissonKernelUHP w x * (v x - v x₀)‖ := norm_add_le _ _
    _ < ε / 2 + ε / 2 := add_lt_add_of_le_of_lt hnear hfar
    _ = ε := add_halves ε

public section

/-- Every bounded continuous function on $\overline{\mathbb{C}_+}$ that is harmonic on
$\mathbb{C}_+$ equals the Poisson integral of its boundary trace. -/
theorem harmonic_eq_poissonIntegral_of_bounded {v : ℂ → ℝ} {B : ℝ}
    (hv_harm : HarmonicOnNhd v {z : ℂ | 0 < z.im})
    (hv_cont : ContinuousOn v {z : ℂ | 0 ≤ z.im})
    (hv_bdd : ∀ z : ℂ, 0 ≤ z.im → |v z| ≤ B)
    {w : ℂ} (hw : 0 < w.im) :
    v w = ∫ x : ℝ, poissonKernelUHP w x * v x := by
  have hB : 0 ≤ B := (abs_nonneg (v 0)).trans (hv_bdd 0 (by simp))
  have hv_real_cont : Continuous (fun x : ℝ ↦ v x) :=
    hv_cont.comp_continuous Complex.continuous_ofReal fun x ↦ by simp
  have hv_real_bdd : ∀ x : ℝ, |v x| ≤ B := fun x ↦ hv_bdd x (by simp)
  let P : ℂ → ℝ := fun z ↦ if 0 < z.im then ∫ x : ℝ, poissonKernelUHP z x * v x else v z.re
  have hP_harm : HarmonicOnNhd P {z : ℂ | 0 < z.im} := by
    have hopen : IsOpen {z : ℂ | 0 < z.im} := isOpen_lt continuous_const Complex.continuous_im
    intro z (hz : 0 < z.im)
    refine (harmonicAt_congr_nhds ?_).1
      (harmonicOnNhd_poissonIntegral hv_real_cont hv_real_bdd z hz)
    filter_upwards [hopen.mem_nhds hz] with u hu; simp [P, hu]
  have hP_bdd : ∀ z : ℂ, 0 ≤ z.im → |P z| ≤ B := fun z _ ↦ by
    dsimp [P]; split_ifs with him
    · have hint_P := integrable_poissonKernelUHP him
      have hint_Pv : Integrable (fun x : ℝ ↦ poissonKernelUHP z x * v x) :=
        (hint_P.const_mul B).mono'
          (hint_P.aestronglyMeasurable.mul hv_real_cont.aestronglyMeasurable)
          (.of_forall fun x ↦ by
            rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (poissonKernelUHP_nonneg him x), mul_comm]
            exact mul_le_mul_of_nonneg_right (hv_real_bdd x) (poissonKernelUHP_nonneg him x))
      calc |∫ x : ℝ, poissonKernelUHP z x * v x|
          = ‖∫ x : ℝ, poissonKernelUHP z x * v x‖ := (Real.norm_eq_abs _).symm
        _ ≤ ∫ x : ℝ, ‖poissonKernelUHP z x * v x‖ := norm_integral_le_integral_norm _
        _ ≤ ∫ x : ℝ, poissonKernelUHP z x * B := by
            refine integral_mono hint_Pv.norm (hint_P.mul_const B) fun x ↦ ?_
            rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (poissonKernelUHP_nonneg him x)]
            exact mul_le_mul_of_nonneg_left (hv_real_bdd x) (poissonKernelUHP_nonneg him x)
        _ = B := by rw [integral_mul_const, integral_poissonKernelUHP him, one_mul]
    · exact hv_real_bdd z.re
  have hP_cont : ContinuousOn P {z : ℂ | 0 ≤ z.im} := by
    intro z (hz : 0 ≤ z.im)
    by_cases hpos : 0 < z.im
    · exact (hP_harm z hpos).1.continuousAt.continuousWithinAt
    · have hzero : z.im = 0 := le_antisymm (not_lt.1 hpos) hz
      have hz_eq : z = (z.re : ℂ) := Complex.ext rfl (by simp [hzero])
      have hsplit : {u : ℂ | 0 ≤ u.im} = {u : ℂ | 0 < u.im} ∪ {u : ℂ | u.im = 0} := by
        ext u; change 0 ≤ u.im ↔ 0 < u.im ∨ u.im = 0; exact le_iff_lt_or_eq.trans (by tauto)
      rw [hsplit]
      refine ContinuousWithinAt.union ?_ ?_
      · have ht := tendsto_poissonIntegral_boundary hv_real_cont hv_real_bdd z.re
        rw [ContinuousWithinAt, show P z = v z.re by simp [P, hzero], hz_eq]
        exact ht.congr'
          (by filter_upwards [self_mem_nhdsWithin] with u (hu : 0 < u.im); simp [P, hu])
      · rw [ContinuousWithinAt, show P z = v z.re by simp [P, hzero]]
        refine ((hv_real_cont.comp Complex.continuous_re).continuousAt.continuousWithinAt).congr' ?_
        filter_upwards [self_mem_nhdsWithin] with u (hu : u.im = 0); simp [P, hu]
  have hdiff_le : ∀ η : ℝ, 0 < η → |v w - P w| ≤ η * Real.log ‖w + Complex.I‖ := fun η hη ↦ by
    set R : ℝ := max (‖w‖ + 1) (1 + Real.exp (2 * B / η))
    have hRw : ‖w‖ ≤ R := le_trans (by linarith) (le_max_left _ _)
    set K : Set ℂ := {z : ℂ | 0 ≤ z.im ∧ ‖z‖ ≤ R}
    have hK_compact : IsCompact K := by
      have hKeq : K = {z : ℂ | 0 ≤ z.im} ∩ Metric.closedBall (0 : ℂ) R := by
        ext z; simp [K, Metric.mem_closedBall, dist_eq_norm]
      rw [hKeq]
      exact (isCompact_closedBall (0 : ℂ) R).inter_left
        (isClosed_le continuous_const Complex.continuous_im)
    have hK_int : interior K ⊆ {z : ℂ | 0 < z.im} := by
      intro z hz
      by_contra hle
      have hle' : z.im ≤ 0 := not_lt.1 hle
      obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.1 (mem_interior_iff_mem_nhds.1 hz)
      have hmem : z - ((δ / 2 : ℝ) : ℂ) * Complex.I ∈ Metric.ball z δ := by
        rw [Metric.mem_ball, dist_eq_norm, sub_sub_cancel_left, norm_neg, norm_mul,
          Complex.norm_real, Real.norm_of_nonneg (by positivity), Complex.norm_I, mul_one]; linarith
      have hKmem := (hball hmem).1
      simp only [Complex.sub_im, Complex.mul_im, Complex.ofReal_re, Complex.I_im, mul_one,
        Complex.ofReal_im, Complex.I_re, mul_zero, add_zero] at hKmem
      linarith
    have hK_fr : frontier K ⊆ {z : ℂ | z.im = 0} ∪ {z : ℂ | ‖z‖ = R} := by
      intro z ⟨hz_cl, hz_nint⟩
      have hzK : z ∈ K := hK_compact.isClosed.closure_eq ▸ hz_cl
      by_contra hneither
      have hz_im : 0 < z.im := lt_of_le_of_ne hzK.1 (Ne.symm fun h ↦ hneither (Or.inl h))
      have hz_n : ‖z‖ < R := lt_of_le_of_ne hzK.2 fun h ↦ hneither (Or.inr h)
      exact hz_nint (mem_interior.2 ⟨{u : ℂ | 0 < u.im} ∩ Metric.ball (0 : ℂ) R,
        fun u ⟨hu1, hu2⟩ ↦
          ⟨hu1.le, (by simpa [Metric.mem_ball, dist_eq_norm] using hu2 : ‖u‖ < R).le⟩,
        (isOpen_lt continuous_const Complex.continuous_im).inter Metric.isOpen_ball,
        hz_im, by simpa [Metric.mem_ball, dist_eq_norm] using hz_n⟩)
    let g : ℂ → ℝ := fun z ↦ η * Real.log ‖z + Complex.I‖
    have hg_harm : HarmonicOnNhd g {z : ℂ | 0 < z.im} := fun z (hz : 0 < z.im) ↦
      ((analyticAt_id.add analyticAt_const).harmonicAt_log_norm fun h ↦ by
        have him := congrArg Complex.im h; simp at him; linarith).const_smul (c := η)
    have hg_cont : ContinuousOn g K := fun z hz ↦ by
      have hne : z + Complex.I ≠ 0 := fun h ↦ by
        have him := congrArg Complex.im h; simp at him; linarith [hz.1]
      have h1 : ContinuousAt (fun u : ℂ ↦ ‖u + Complex.I‖) z :=
        (continuous_id.add continuous_const).norm.continuousAt
      exact (continuousAt_const.mul ((Real.continuousAt_log (norm_ne_zero_iff.2 hne)).comp
        (f := fun u : ℂ ↦ ‖u + Complex.I‖) h1)).continuousWithinAt
    have hg_nonneg : ∀ z ∈ K, 0 ≤ g z := fun z hz ↦ by
      have h1 := Complex.abs_im_le_norm (z + Complex.I)
      have hnn : 0 ≤ z.im + 1 := by linarith [hz.1]
      simp only [Complex.add_im, Complex.I_im, abs_of_nonneg hnn] at h1
      exact mul_nonneg hη.le (Real.log_nonneg (by linarith [hz.1]))
    have happly : ∀ s ∈ ({1, -1} : Set ℝ), s * (v w - P w) - g w ≤ 0 := fun s hs ↦ by
      refine TauCeti.le_of_laplacian_nonneg_le_frontier hK_compact
        (f := fun z ↦ s * (v z - P z) - g z)
        (m := 0) ?_ ?_ ?_ ?_ ⟨hw.le, hRw⟩
      · exact (continuousOn_const.mul ((hv_cont.mono fun z (hz : z ∈ K) ↦ hz.1).sub
          (hP_cont.mono fun z (hz : z ∈ K) ↦ hz.1))).sub hg_cont
      · intro z hz
        exact ((((hv_harm z (hK_int hz)).sub (hP_harm z (hK_int hz))).const_smul (c := s)).sub
          (hg_harm z (hK_int hz))).1
      · intro z hz
        have hh := (((hv_harm z (hK_int hz)).sub (hP_harm z (hK_int hz))).const_smul (c := s)).sub
          (hg_harm z (hK_int hz))
        exact le_of_eq (hh.2.self_of_nhds).symm
      · intro z hz
        have hzK : z ∈ K := hK_compact.isClosed.closure_eq ▸ hz.1
        rcases hK_fr hz with (hz0 : z.im = 0) | (hzR : ‖z‖ = R)
        · have hz_eq : z = (z.re : ℂ) := Complex.ext rfl (by simp [hz0])
          rw [show v z - P z = 0 by simp [P, hz0, ← hz_eq], mul_zero, zero_sub, neg_nonpos]
          exact hg_nonneg z hzK
        · have hs1 : |s| = 1 := by rcases hs with rfl | rfl <;> norm_num
          have habs : |s * (v z - P z)| ≤ 2 * B := by
            rw [abs_mul, hs1, one_mul]
            linarith [abs_sub (v z) (P z), hv_bdd z hzK.1, hP_bdd z hzK.1]
          have hnorm : Real.exp (2 * B / η) ≤ ‖z + Complex.I‖ := by
            have h1 : ‖z‖ - ‖Complex.I‖ ≤ ‖z + Complex.I‖ := by
              simpa [sub_neg_eq_add] using norm_sub_norm_le z (-Complex.I)
            rw [hzR, Complex.norm_I] at h1
            linarith [le_max_right (‖w‖ + 1) (1 + Real.exp (2 * B / η))]
          have hg_ge : 2 * B ≤ g z := by
            have hlog := Real.log_le_log (Real.exp_pos _) hnorm
            rw [Real.log_exp] at hlog
            calc 2 * B = η * (2 * B / η) := by field_simp
              _ ≤ η * Real.log ‖z + Complex.I‖ := by gcongr
          linarith [le_abs_self (s * (v z - P z))]
    rw [abs_le]; constructor <;> linarith [happly 1 (by simp), happly (-1) (by simp)]
  rw [show ∫ x : ℝ, poissonKernelUHP w x * v x = P w by simp [P, hw]]
  have hzero : |v w - P w| = 0 := by
    by_contra hne
    have hpos : 0 < |v w - P w| := lt_of_le_of_ne (abs_nonneg _) (Ne.symm hne)
    set L := Real.log ‖w + Complex.I‖
    have hL : 0 ≤ L := Real.log_nonneg (by
      have h1 := Complex.abs_im_le_norm (w + Complex.I)
      simp only [Complex.add_im, Complex.I_im, abs_of_nonneg (by linarith : 0 ≤ w.im + 1)] at h1
      linarith)
    have hle := hdiff_le (|v w - P w| / (2 * (L + 1))) (by positivity)
    have hlt : |v w - P w| / (2 * (L + 1)) * L < |v w - P w| := by
      have h1 : L / (2 * (L + 1)) < 1 := by rw [div_lt_one (by positivity)]; linarith
      calc |v w - P w| / (2 * (L + 1)) * L = |v w - P w| * (L / (2 * (L + 1))) := by ring
        _ < |v w - P w| * 1 := by gcongr
        _ = |v w - P w| := mul_one _
    linarith
  exact sub_eq_zero.1 (abs_eq_zero.1 hzero)

end


end PaperLib.Analysis.Complex
